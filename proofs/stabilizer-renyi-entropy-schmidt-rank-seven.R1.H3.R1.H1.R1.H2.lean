import OMAReductions.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H1_R1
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
theorem qubitIndicesLength (n : Nat) : (qubitIndices n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (productIndices [false, true] (qubitIndices n)).length = 2 ^ (n + 1)
    simp [productIndices]
    rw [ih, Nat.pow_succ]
    omega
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
abbrev Direction := Fin 7
abbrev Column := Point × Direction
def points : List Point := List.finRange 8
def directions : List Direction := List.finRange 7
def columns : List Column := points.flatMap (fun z => directions.map (fun n => (z,n)))
def side (n : Direction) (z : Point) : Bool :=
  let word := z.val &&& (n.val + 1)
  (word == 1) || (word == 2) || (word == 4) || (word == 7)
def inPlane (c : Column) (z : Point) : Bool := side c.2 z == side c.2 c.1
def planePoints (c : Column) : List Point := points.filter (inPlane c)
def rowMask (c : Column) : Nat :=
  ((planePoints c).filter (fun x => x != c.1)).foldl (fun b x => b.lor (2^x.val)) 0
def negative (c : Column) : Bool :=
  ((planePoints c).filter (fun x => x < c.1)).length % 2 == 1
def active (m : Nat) : List Point := points.filter (fun x => m.testBit x.val)
def three (m : Nat) : Bool := m < 256 && (active m).length == 3
def findColumn (m : Nat) : Option Column := columns.find? (fun c => rowMask c == m)
def cosetMask (n : Direction) (b : Bool) : Nat :=
  (points.filter (fun z => side n z == b)).foldl (fun m x => m.lor (2^x.val)) 0
def planeWave (n : Direction) (m : Nat) : Int :=
  if m == cosetMask n false || m == cosetMask n true then 1 else 0
def annihilationEntry (z : Point) (n : Direction) (m : Nat) : Int :=
  if m.testBit z.val then 0
  else
    let amplitude := planeWave n (m.lor (2^z.val))
    let below := (active m).filter (fun t => t < z)
    if below.length % 2 == 1 then -amplitude else amplitude
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coordinate_annihilation_entry :
    ∀ z : Point, ∀ n : Direction, ∀ m : Fin 256,
      annihilationEntry z n m.val =
        if rowMask (z,n) = m.val then (if negative (z,n) then -1 else 1) else 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem findColumn_rowMask :
    ∀ z : Point, ∀ n : Direction, findColumn (rowMask (z,n)) = some (z,n) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem findColumn_covers_triples :
    ∀ m : Fin 256, (findColumn m.val).isSome = three m.val := by
  decide +kernel
theorem findColumn_spec {m : Nat} {c : Column} (h : findColumn m = some c) :
    rowMask c = m := by
  have := List.find?_some h
  simpa using this
def signed {C : Type} [Neg C] (c : Column) (x : C) : C :=
  if negative c then -x else x
def contraction {C : Type} [Zero C] [Neg C] (f : Column → C) (m : Nat) : C :=
  match findColumn m with
  | none => 0
  | some c => signed c (f c)
open Lean.Grind
open RankSeven.Pauli
def tripleMasks : List Nat := (List.range 256).filter three
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rowMasks_perm_triples : (columns.map rowMask).Perm tripleMasks := by
  decide +kernel
private theorem pairedSum_perm {C α : Type} [Lean.Grind.CommRing C] {xs ys : List α}
    (p : xs.Perm ys) (f : α → C) : sumOver xs f = sumOver ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver, List.map_cons, List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver, List.map_cons, List.sum_cons]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem contraction_on_column {C : Type} [Lean.Grind.CommRing C] (f : Column → C) (c : Column) :
    contraction f (rowMask c) = signed c (f c) := by
  rcases c with ⟨z,n⟩
  simp [contraction, findColumn_rowMask]
theorem signed_product {C : Type} [Lean.Grind.CommRing C] (c : Column) (x y : C) :
    signed c x * signed c y = x*y := by
  unfold signed
  split <;> grind
theorem contraction_pairing {C : Type} [Lean.Grind.CommRing C] (f g : Column → C) :
    sumOver tripleMasks (fun m => contraction f m * contraction g m) =
      sumOver columns (fun c => f c * g c) := by
  rw [← pairedSum_perm rowMasks_perm_triples]
  unfold sumOver
  simp only [List.map_map, Function.comp_def, contraction_on_column, signed_product]
theorem uniform_occupation_pairing {C : Type} [Lean.Grind.CommRing C]
    (leftScale rightScale : C) (u v : Point → C) (a b : Direction → C) :
    sumOver tripleMasks (fun m =>
      (leftScale * contraction (fun c => u c.1 * a c.2) m) *
      (rightScale * contraction (fun c => v c.1 * b c.2) m)) =
    (leftScale * rightScale) *
      (sumOver points (fun z => u z * v z) * sumOver directions (fun n => a n * b n)) := by
  calc
    _ = sumOver tripleMasks (fun m => (leftScale*rightScale) *
      (contraction (fun c => u c.1 * a c.2) m *
       contraction (fun c => v c.1 * b c.2) m)) := by
      apply sumOverCongr
      intro m
      grind
    _ = (leftScale*rightScale) * sumOver columns (fun c =>
      (u c.1 * a c.2) * (v c.1 * b c.2)) := by
      rw [← sumOverMulLeft, contraction_pairing]
    _ = (leftScale*rightScale) * sumOver (productIndices points directions)
      (fun c => (u c.1 * v c.1) * (a c.2 * b c.2)) := by
      congr 1
      apply sumOverCongr
      intro c
      grind
    _ = _ := by
      rw [factorProductSum points directions (fun z => u z * v z) (fun n => a n * b n)]
end RankSeven.ExteriorOccupation
end
section
namespace RankSeven.ExteriorOperators
open RankSeven.Pauli RankSeven.ExteriorOccupation Lean.Grind
abbrev Mask := Fin 256
abbrev Form (C : Type) := Mask → C
def toggle (i : Point) (m : Mask) : Mask := Fin.ofNat 256 (m.val ^^^ (2^i.val))
def occupied (i : Point) (m : Mask) : Bool := m.val.testBit i.val
def degree (m : Mask) : Nat := (active m.val).length
def signBelow (i : Point) (m : Mask) : Int :=
  let below := m.val % (2^i.val)
  let half := below ^^^ (below >>> 4)
  let pair := half ^^^ (half >>> 2)
  if (pair ^^^ (pair >>> 1)).testBit 0 then -1 else 1
def lowerCoeff (i : Point) (m : Mask) : Int := if occupied i m then 0 else signBelow i m
def raiseCoeff (i : Point) (m : Mask) : Int := if occupied i m then signBelow i m else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem toggle_data : ∀ (i : Point) (m : Mask),
    toggle i (toggle i m) = m ∧ lowerCoeff i (toggle i m) = raiseCoeff i m ∧
    raiseCoeff i (toggle i m) = lowerCoeff i m ∧
    (lowerCoeff i m ≠ 0 → degree (toggle i m) = degree m + 1) ∧
    (raiseCoeff i m ≠ 0 → degree m = degree (toggle i m) + 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem toggle_commutes : ∀ (i j : Point) (m : Mask),
    toggle i (toggle j m) = toggle j (toggle i m) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coordinate_coefficients : ∀ (i j : Point) (m : Mask),
    (lowerCoeff i m * raiseCoeff j (toggle i m) +
      raiseCoeff j m * lowerCoeff i (toggle j m) = (if i = j then 1 else 0)) ∧
    (lowerCoeff i m * lowerCoeff j (toggle i m) +
      lowerCoeff j m * lowerCoeff i (toggle j m) = 0) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lower_planeWave : ∀ (i : Point) (n : Direction) (m : Mask),
    lowerCoeff i m * planeWave n (toggle i m).val = annihilationEntry i n m.val := by decide +kernel
local instance {C : Type} [Lean.Grind.CommRing C] : IntCast C := Lean.Grind.Ring.intCast
def site {C : Type} [Lean.Grind.CommRing C] (coef : Point → Mask → Int) (i : Point)
    (f : Form C) (m : Mask) : C := Int.cast (coef i m) * f (toggle i m)
def combine {C : Type} [Lean.Grind.CommRing C] (coef : Point → Mask → Int)
    (u : Point → C) (f : Form C) (m : Mask) : C :=
  sumOver points fun i => u i * site coef i f m
abbrev annihilate {C : Type} [Lean.Grind.CommRing C] := @combine C _ lowerCoeff
abbrev create {C : Type} [Lean.Grind.CommRing C] := @combine C _ raiseCoeff
def pairing {C : Type} [Lean.Grind.CommRing C] (u v : Point → C) : C :=
  sumOver points fun i => u i * v i
theorem site_car {C : Type} [Lean.Grind.CommRing C] (i j : Point) (f : Form C) (m : Mask) :
    site lowerCoeff i (site raiseCoeff j f) m + site raiseCoeff j (site lowerCoeff i f) m =
      if i = j then f m else 0 := by
  have hc := congrArg (Int.cast (R := C)) (coordinate_coefficients i j m).1
  rw [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_mul] at hc
  unfold site
  rw [toggle_commutes i j m]
  by_cases h : i = j
  · subst j
    simp only [ite_true, (toggle_data i m).1] at *
    grind
  · simp only [h, ite_false] at *
    grind
theorem site_lower_lower {C : Type} [Lean.Grind.CommRing C] (i j : Point) (f : Form C) (m : Mask) :
    site lowerCoeff i (site lowerCoeff j f) m + site lowerCoeff j (site lowerCoeff i f) m = 0 := by
  have hc := congrArg (Int.cast (R := C)) (coordinate_coefficients i j m).2
  rw [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_ofNat] at hc
  unfold site
  rw [toggle_commutes i j m]
  grind
private theorem expand_composite {C : Type} [Lean.Grind.CommRing C]
    (co ci : Point → Mask → Int) (u v : Point → C) (f : Form C) (m : Mask) :
    combine co u (combine ci v f) m =
      sumOver points (fun i => sumOver points (fun j =>
        (u i * v j) * site co i (site ci j f) m)) := by
  unfold combine site
  apply sumOverCongr
  intro i
  rw [← Lean.Grind.Semiring.mul_assoc, sumOverMulLeft]
  apply sumOverCongr
  intro j
  grind
private theorem sum_anticommutator {C : Type} [Lean.Grind.CommRing C]
    (co ci : Point → Mask → Int) (u v : Point → C) (f : Form C) (m : Mask) :
    combine co u (combine ci v f) m + combine ci v (combine co u f) m =
      sumOver points (fun i => sumOver points (fun j =>
        (u i * v j) * (site co i (site ci j f) m + site ci j (site co i f) m))) := by
  rw [expand_composite, expand_composite,
    sumOverSwap points points (fun i j => (v i * u j) * site ci i (site co j f) m),
    ← sumOverAdd]
  apply sumOverCongr
  intro i
  rw [← sumOverAdd]
  apply sumOverCongr
  intro j
  grind
private theorem sum_delta {C : Type} [Lean.Grind.CommRing C] (i : Point) (w : Point → C) :
    sumOver points (fun j => if i = j then w j else 0) = w i := by
  have locate (i : Point) :
      ((points.filter (fun j => i == j)) = [i]) := by revert i; decide +kernel
  have filtered (xs : List Point) :
      sumOver xs (fun j => if i = j then w j else 0) =
        sumOver (xs.filter (fun j => i == j)) w := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      by_cases eq : i = j <;> simp [sumOver, eq] at *
      all_goals grind
  rw [filtered, locate]
  simp [sumOver]
  grind
theorem annihilate_create_car {C : Type} [Lean.Grind.CommRing C] (u v : Point → C) (f : Form C) (m : Mask) :
    annihilate u (create v f) m + create v (annihilate u f) m = pairing u v * f m := by
  rw [sum_anticommutator]
  unfold pairing
  rw [sumOverMulRight]
  apply sumOverCongr
  intro i
  calc
    _ = sumOver points (fun j => if i = j then (u i * v j) * f m else 0) := by
      apply sumOverCongr
      intro j
      rw [site_car]
      split <;> grind
    _ = (u i * v i) * f m := sum_delta i (fun j => (u i * v j) * f m)
theorem annihilate_anticommutes {C : Type} [Lean.Grind.CommRing C] (u v : Point → C) (f : Form C) (m : Mask) :
    annihilate u (annihilate v f) m + annihilate v (annihilate u f) m = 0 := by
  rw [sum_anticommutator]
  simp only [site_lower_lower]
  have innerZero (x : Point) : sumOver points (fun j => (u x * v j) * 0) = 0 := by
    simp [points, sumOver, List.finRange, Lean.Grind.Semiring.mul_zero] <;> grind
  simp only [innerZero]
  simp [points, sumOver, List.finRange] <;> grind
private theorem zeroSum {C α : Type} [Lean.Grind.CommRing C] (xs : List α) (f : α → C)
    (h : ∀ x, f x = 0) : sumOver xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change f x + sumOver xs f = 0; rw [h, ih]; grind
theorem combine_zero {C : Type} [Lean.Grind.CommRing C] (co : Point → Mask → Int) (u : Point → C) :
    combine co u (fun _ => (0 : C)) = fun _ => 0 := by
  funext m
  apply zeroSum
  intro i
  unfold site
  grind
theorem annihilate_square_zero {C : Type} [Lean.Grind.CommRing C] (half : C) (hhalf : 2*half = 1)
    (u : Point → C) (f : Form C) : annihilate u (annihilate u f) = fun _ => 0 := by
  funext m
  have h := annihilate_anticommutes u u f m
  have hscale := congrArg (fun t => half*t) h
  grind
private theorem create_zero {C : Type} [Lean.Grind.CommRing C] (v : Point → C) :
    create v (fun _ => (0:C)) = fun _ => 0 := combine_zero raiseCoeff v
def occupation {C : Type} [Lean.Grind.CommRing C] (x xDual : Point → C) (f : Form C) : Form C :=
  create x (annihilate xDual f)
def homogeneous {C : Type} [Lean.Grind.CommRing C] (k : Nat) (f : Form C) : Prop :=
  ∀ m, degree m ≠ k → f m = 0
theorem annihilate_grade {C : Type} [Lean.Grind.CommRing C] {k : Nat} {f : Form C}
    (u : Point → C) (hf : homogeneous (k+1) f) : homogeneous k (annihilate u f) := by
  intro m hm
  apply zeroSum
  intro i
  unfold site
  by_cases h : lowerCoeff i m = 0
  · rw [h, Lean.Grind.Ring.intCast_ofNat]; grind
  · have hd := (toggle_data i m).2.2.2.1 h
    rw [hf _ (by omega)]
    grind
theorem create_grade {C : Type} [Lean.Grind.CommRing C] {k : Nat} {f : Form C}
    (v : Point → C) (hf : homogeneous k f) : homogeneous (k+1) (create v f) := by
  intro m hm
  apply zeroSum
  intro i
  unfold site
  by_cases h : raiseCoeff i m = 0
  · rw [h, Lean.Grind.Ring.intCast_ofNat]; grind
  · have hd := (toggle_data i m).2.2.2.2 h
    rw [hf _ (by omega)]
    grind
def vacuum {C : Type} [Lean.Grind.CommRing C] (m : Mask) : C := if m.val = 0 then 1 else 0
set_option maxRecDepth 100000 in
private theorem no_vacuum_input : ∀ (i : Point) (m : Mask),
    (toggle i m).val = 0 → lowerCoeff i m = 0 := by decide +kernel
theorem annihilate_vacuum {C : Type} [Lean.Grind.CommRing C] (u : Point → C) :
    annihilate u vacuum = fun _ => 0 := by
  funext m
  apply zeroSum
  intro i
  unfold site vacuum
  split
  next h => rw [no_vacuum_input _ _ h, Lean.Grind.Ring.intCast_ofNat]; grind
  next => grind
def exteriorProduct {C : Type} [Lean.Grind.CommRing C] (vs : List (Point → C)) : Form C :=
  vs.foldr create vacuum
theorem exteriorProduct_grade {C : Type} [Lean.Grind.CommRing C] (vs : List (Point → C)) :
    homogeneous vs.length (exteriorProduct vs) := by
  induction vs with
  | nil =>
    intro m hm
    by_cases h : m.val = 0
    · have e : m = 0 := Fin.ext h
      subst m
      exact False.elim (hm (show degree (0 : Mask) = 0 from rfl))
    · simp [exteriorProduct, vacuum, h]
  | cons v vs ih => exact create_grade v ih
theorem annihilate_exteriorProduct {C : Type} [Lean.Grind.CommRing C] (u : Point → C)
    (vs : List (Point → C)) (orthogonal : ∀ v ∈ vs, pairing u v = 0) :
    annihilate u (exteriorProduct vs) = fun _ => 0 := by
  induction vs with
  | nil => exact annihilate_vacuum u
  | cons v vs ih =>
    have hv := orthogonal v (by simp)
    have ht := ih (by intro w hw; exact orthogonal w (by simp [hw]))
    funext m
    change annihilate u (create v (exteriorProduct vs)) m = 0
    have h := annihilate_create_car u v (exteriorProduct vs) m
    rw [hv, ht, create_zero] at h
    grind
def masks : List Mask := List.finRange 256
def formPairing {C : Type} [Lean.Grind.CommRing C] (g f : Form C) : C := sumOver masks fun m => g m * f m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem toggle_perm : ∀ (i : Point), (masks.map (toggle i)).Perm masks := by decide +kernel
private theorem sumPerm {C α : Type} [Lean.Grind.CommRing C] {xs ys : List α} (p : xs.Perm ys) (f : α → C) :
    sumOver xs f = sumOver ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver, List.map_cons, List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver, List.map_cons, List.sum_cons]; grind
  | trans _ _ a b => exact a.trans b
private theorem reindex_toggle {C : Type} [Lean.Grind.CommRing C] (i : Point) (f : Mask → C) :
    sumOver masks (fun m => f (toggle i m)) = sumOver masks f := by
  simpa [sumOver, List.map_map, Function.comp_def] using sumPerm (toggle_perm i) f
theorem site_adjoint {C : Type} [Lean.Grind.CommRing C] (i : Point) (g f : Form C) :
    formPairing g (site lowerCoeff i f) = formPairing (site raiseCoeff i g) f := by
  unfold formPairing
  rw [← reindex_toggle i (fun m => g m * site lowerCoeff i f m)]
  apply sumOverCongr
  intro m
  unfold site
  rw [(toggle_data i m).2.1, (toggle_data i m).1]
  grind
private theorem pair_combine {C : Type} [Lean.Grind.CommRing C] (co : Point → Mask → Int)
    (u : Point → C) (g f : Form C) :
    formPairing g (combine co u f) = sumOver points fun i => u i * formPairing g (site co i f) := by
  unfold formPairing combine
  simp only [sumOverMulLeft]
  rw [sumOverSwap masks points]
  apply sumOverCongr
  intro i
  apply sumOverCongr
  intro m
  grind
theorem formPairing_symm {C : Type} [Lean.Grind.CommRing C] (g f : Form C) :
    formPairing g f = formPairing f g :=
  sumOverCongr masks (fun _ => Lean.Grind.CommSemiring.mul_comm _ _)
theorem annihilate_adjoint {C : Type} [Lean.Grind.CommRing C] (u : Point → C) (g f : Form C) :
    formPairing g (annihilate u f) = formPairing (create u g) f := by
  rw [formPairing_symm (create u g), pair_combine, pair_combine]
  apply sumOverCongr
  intro i
  rw [site_adjoint, formPairing_symm (site raiseCoeff i g)]
theorem occupation_dual_adjoint {C : Type} [Lean.Grind.CommRing C] (x xDual : Point → C) (g f : Form C) :
    formPairing g (occupation x xDual f) = formPairing (occupation xDual x g) f := by
  unfold occupation
  rw [formPairing_symm g, ← annihilate_adjoint, formPairing_symm (annihilate xDual f), annihilate_adjoint]
structure ScalarConjugation (C : Type) [Lean.Grind.CommRing C] where
  star : C → C
  involutive : ∀ t, star (star t) = t
  fixesInteger : ∀ (n : Int), star (Int.cast n) = Int.cast n
  mapAdd : ∀ a b, star (a+b) = star a + star b
  mapMul : ∀ a b, star (a*b) = star a * star b
def waveForm {C : Type} [Lean.Grind.CommRing C] (v : Direction → C) (m : Mask) : C :=
  sumOver directions fun n => v n * Int.cast (planeWave n m.val)
set_option maxRecDepth 100000 in
private theorem wave_support : ∀ (m : Mask) (n : Direction),
    degree m ≠ 4 → planeWave n m.val = 0 := by decide +kernel
theorem waveForm_grade_four {C : Type} [Lean.Grind.CommRing C] (v : Direction → C) :
    homogeneous 4 (waveForm v) := by
  intro m hm
  apply zeroSum
  intro n
  rw [wave_support _ _ hm, Lean.Grind.Ring.intCast_ofNat]
  grind
theorem annihilate_waveForm {C : Type} [Lean.Grind.CommRing C] (u : Point → C) (v : Direction → C) (m : Mask) :
    annihilate u (waveForm v) m =
      sumOver columns (fun c => u c.1 * v c.2 * Int.cast (annihilationEntry c.1 c.2 m.val)) := by
  unfold annihilate combine site waveForm columns
  rw [sumOverFlatMap]
  apply sumOverCongr
  intro i
  rw [← Lean.Grind.Semiring.mul_assoc, sumOverMulLeft]
  change sumOver directions _ = sumOver (directions.map (fun n => (i,n))) _
  unfold sumOver
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro n _
  have h := congrArg (Int.cast (R := C)) (lower_planeWave i n m)
  rw [Lean.Grind.Ring.intCast_mul] at h
  grind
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
abbrev Wedge := Fin 70
abbrev Permutation := Four (Fin 4)
def fourMasks : List Nat :=
  (List.range 256).filter (fun m => (active m).length == 4)
def maskOf (w : Wedge) : Nat := fourMasks[w.val]?.getD 0
def tupleOf (w : Wedge) : Four Point :=
  let xs := active (maskOf w)
  ((xs[0]?.getD 0, xs[1]?.getD 0), (xs[2]?.getD 0, xs[3]?.getD 0))
def qubitBits (z : Point) : Basis 3 :=
  (z.val.testBit 2, z.val.testBit 1, z.val.testBit 0, ())
def pointBits (u : Four Point) : Four (Basis 3) :=
  ((qubitBits u.1.1, qubitBits u.1.2), (qubitBits u.2.1, qubitBits u.2.2))
def distinct (p : Permutation) : Bool :=
  p.1.1 != p.1.2 && p.1.1 != p.2.1 && p.1.1 != p.2.2 &&
    p.1.2 != p.2.1 && p.1.2 != p.2.2 && p.2.1 != p.2.2
def permutations : List Permutation := (fourIndices (List.finRange 4)).filter distinct
def oddPermutation (p : Permutation) : Bool :=
  let inversions := [(p.1.1 > p.1.2 : Bool), (p.1.1 > p.2.1 : Bool),
    (p.1.1 > p.2.2 : Bool), (p.1.2 > p.2.1 : Bool),
    (p.1.2 > p.2.2 : Bool), (p.2.1 > p.2.2 : Bool)]
  inversions.count true % 2 == 1
def atPosition (u : Four Point) (j : Fin 4) : Point :=
  match j.val with
  | 0 => u.1.1
  | 1 => u.1.2
  | 2 => u.2.1
  | _ => u.2.2
def permuted (u : Four Point) (p : Permutation) : Four Point :=
  ((atPosition u p.1.1, atPosition u p.1.2), (atPosition u p.2.1, atPosition u p.2.2))
theorem complete_basis_counts :
    fourMasks.length = 70 ∧ fourMasks.Nodup ∧
    permutations.length = 24 ∧ permutations.Nodup := by decide +kernel
def physicalExteriorSum {C : Type} [Lean.Grind.CommRing C] (i : C) (u v : Wedge) : C :=
  sumOver permutations fun p =>
    let e := unnormalizedTwirl i (pointBits (tupleOf u)) (pointBits (permuted (tupleOf v) p))
    if oddPermutation p then -e else e
def allowedEntry (u v : Wedge) (p : Permutation) : Bool :=
  allowedTwirlEntry 3 (pointBits (tupleOf u)) (pointBits (permuted (tupleOf v) p))
def signedAllowed (u v : Wedge) (p : Permutation) : Int :=
  if allowedEntry u v p then (if oddPermutation p then -8 else 8) else 0
def planeGram (u v : Wedge) : Int :=
  sumOver directions fun n => planeWave n (maskOf u) * planeWave n (maskOf v)
private def evenBit (u : Four Bool) : Bool :=
  !(Bool.xor (Bool.xor u.1.1 u.1.2) (Bool.xor u.2.1 u.2.2))
private def evenBits : (n : Nat) → Four (Basis n) → Bool
  | 0, _ => true
  | n+1, u => evenBit (firstBits u) && evenBits n (remainingBits u)
private theorem allowedBit_even :
    ∀ u v : Four Bool, allowedBit u v = true → evenBit u = true ∧ evenBit v = true := by
  rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨e,f⟩,g,h⟩
  revert a b c d e f g h
  decide +kernel
private theorem allowed_even {n : Nat} (u v : Four (Basis n)) (h : allowedTwirlEntry n u v = true) :
    evenBits n u = true ∧ evenBits n v = true := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u₀, v₀⟩ := allowedBit_even _ _ head
    obtain ⟨u₁, v₁⟩ := ih _ _ tail
    simp [evenBits, u₀, v₀, u₁, v₁]
private def affine (w : Wedge) : Bool := evenBits 3 (pointBits (tupleOf w))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
private theorem affine_permuted : ∀ (v : Wedge) (p : Permutation),
    distinct p = true → evenBits 3 (pointBits (permuted (tupleOf v) p)) = affine v := by
  rintro v ⟨⟨a,b⟩,c,d⟩
  revert v a b c d
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
private theorem nonplane_wave : ∀ (v : Wedge) (n : Direction),
    affine v = false → planeWave n (maskOf v) = 0 := by decide +kernel
private theorem zero_sum {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ x ∈ xs, f x = 0) : sumOver xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumOver xs f = 0
    rw [h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]
    rfl
private theorem nonplane_count (u v : Wedge) (h : affine u = false ∨ affine v = false) :
    sumOver permutations (signedAllowed u v) = 32 * planeGram u v := by
  have hGram : planeGram u v = 0 := by
    apply zero_sum
    intro n _
    rcases h with hu | hv
    · rw [nonplane_wave _ _ hu, Int.zero_mul]
    · rw [nonplane_wave _ _ hv, Int.mul_zero]
  rw [hGram, Int.mul_zero]
  apply zero_sum
  intro p hp
  have hd := (List.mem_filter.mp hp).2
  cases he : allowedEntry u v p with
  | false => simp [signedAllowed, he]
  | true =>
    obtain ⟨hu, hv⟩ := allowed_even _ _ he
    rw [affine_permuted v p hd] at hv
    change affine u = true at hu
    rcases h with h | h <;> simp_all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem parallel_plane_count : ∀ u v : Wedge, affine u = true → affine v = true →
    sumOver permutations (signedAllowed u v) = 32 * planeGram u v := by
  decide +kernel
theorem signed_translation_count (u v : Wedge) :
    sumOver permutations (signedAllowed u v) = 32 * planeGram u v := by
  cases hu : affine u <;> cases hv : affine v
  · exact nonplane_count _ _ (Or.inl hu)
  · exact nonplane_count _ _ (Or.inl hu)
  · exact nonplane_count _ _ (Or.inr hv)
  · exact parallel_plane_count _ _ hu hv
local instance {C : Type} [Lean.Grind.CommRing C] : IntCast C := Lean.Grind.Ring.intCast
private theorem cast_sumOver {C α : Type} [Lean.Grind.CommRing C] (xs : List α) (f : α → Int) :
    Int.cast (R := C) (sumOver xs f) = sumOver xs (fun x => Int.cast (f x)) := by
  induction xs with
  | nil => exact Lean.Grind.Ring.intCast_ofNat 0
  | cons x xs ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at *
    rw [Lean.Grind.Ring.intCast_add, ih]
theorem raw_physical_plane_gram {C : Type} [Lean.Grind.CommRing C] (i : C) (hi : i^4 = 1)
    (u v : Wedge) :
    physicalExteriorSum i u v =
      32 * sumOver directions (fun n => Int.cast (planeWave n (maskOf u)) *
        Int.cast (planeWave n (maskOf v))) := by
  have each (p : Permutation) :
      (let e := unnormalizedTwirl i (pointBits (tupleOf u)) (pointBits (permuted (tupleOf v) p))
       if oddPermutation p then -e else e) = Int.cast (R := C) (signedAllowed u v p) := by
    rw [unnormalizedTwirlEntry i hi]
    change (if oddPermutation p then -(if allowedEntry u v p then (2:C)^3 else 0)
              else (if allowedEntry u v p then (2:C)^3 else 0)) = _
    unfold signedAllowed
    cases allowedEntry u v p <;> cases oddPermutation p <;>
      simp <;> grind [Lean.Grind.Ring.intCast_ofNat, Lean.Grind.Ring.intCast_neg]
  unfold physicalExteriorSum
  rw [sumOverCongr permutations each, ← cast_sumOver, signed_translation_count,
    Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_ofNat, planeGram, cast_sumOver]
  congr 1
  apply sumOverCongr
  intro n
  exact Lean.Grind.Ring.intCast_mul _ _
theorem normalized_physical_plane_gram {C : Type} [Lean.Grind.CommRing C] (i half : C)
    (hi : i^4 = 1) (unitHalf : 2 * half = 1) (u v : Wedge) :
    half^6 * physicalExteriorSum i u v =
      half * sumOver directions (fun n => Int.cast (planeWave n (maskOf u)) *
        Int.cast (planeWave n (maskOf v))) := by
  rw [raw_physical_plane_gram i hi]
  have scale : half^6 * (32 : C) = half := by
    calc
      _ = (2 * half)^5 * half := by grind
      _ = _ := by rw [unitHalf]; grind
  rw [← Lean.Grind.Semiring.mul_assoc, scale]
def pauliMinor {C : Type} [Lean.Grind.CommRing C] (i : C) (w : Word 3) (u v : Wedge) : C :=
  sumOver permutations fun p =>
    let e := tensorFour (wordEntry i w) (pointBits (tupleOf u))
      (pointBits (permuted (tupleOf v) p))
    if oddPermutation p then -e else e
private theorem signed_sum {C α : Type} [Lean.Grind.CommRing C] (b : Bool) (xs : List α) (f : α → C) :
    (if b then -sumOver xs f else sumOver xs f) =
      sumOver xs (fun x => if b then -(f x) else f x) := by
  induction xs with
  | nil => cases b <;> simp [sumOver] <;> grind
  | cons x xs ih =>
    cases b <;> simp [sumOver] at * <;> grind
theorem physicalExteriorSum_eq_pauli_minors {C : Type} [Lean.Grind.CommRing C] (i : C) (u v : Wedge) :
    physicalExteriorSum i u v = sumOver (words 3) (fun w => pauliMinor i w u v) := by
  unfold physicalExteriorSum unnormalizedTwirl pauliMinor
  simp only [signed_sum]
  rw [sumOverSwap permutations (words 3)]
end RankSeven.ExteriorPauliBase
end
section
namespace RankSeven.ExteriorPauliBase
open RankSeven.Pauli RankSeven.ExteriorOccupation Lean.Grind
variable {C : Type} [Lean.Grind.CommRing C]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
def wedgeIndices : List Wedge := List.finRange 70
def wave (normal : Direction) (w : Wedge) : C := Int.cast (planeWave normal (maskOf w))
def expandWaves (coeff : Direction → C) (w : Wedge) : C :=
  sumOver directions fun n => coeff n * wave n w
def waveCoordinates (u : Wedge → C) (n : Direction) : C :=
  sumOver wedgeIndices fun w => wave n w * u w
def wedgePairing (u v : Wedge → C) : C :=
  sumOver wedgeIndices fun w => u w * v w
def projectWaves (half : C) (u : Wedge → C) : Wedge → C :=
  expandWaves fun n => half * waveCoordinates u n
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem waveGramInt :
    ∀ n m : Direction,
      sumOver wedgeIndices (fun w => planeWave n (maskOf w) * planeWave m (maskOf w)) =
        if n = m then (2 : Int) else 0 := by
  decide +kernel
private theorem castSum {α : Type} (xs : List α) (f : α → Int) :
    (Int.cast (sumOver xs f) : C) = sumOver xs fun x => Int.cast (f x) := by
  induction xs with
  | nil => exact Lean.Grind.Ring.intCast_ofNat 0
  | cons a rest ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at *
    rw [Lean.Grind.Ring.intCast_add, ih]
theorem waveGram (n m : Direction) :
    sumOver wedgeIndices (fun w => (wave n w : C) * wave m w) = if n = m then 2 else 0 := by
  unfold wave
  simp only [← Lean.Grind.Ring.intCast_mul]
  rw [← castSum, waveGramInt]
  split
  · exact Lean.Grind.Ring.intCast_ofNat 2
  · exact Lean.Grind.Ring.intCast_ofNat 0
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
theorem waveCoordinates_expand (coeff : Direction → C) (n : Direction) :
    waveCoordinates (expandWaves coeff) n = 2 * coeff n := by
  unfold waveCoordinates expandWaves
  simp only [sumOverMulLeft]
  rw [sumOverSwap wedgeIndices directions]
  have reduction (m : Direction) :
      sumOver wedgeIndices (fun w => wave n w * (coeff m * wave m w)) =
        if n = m then 2 * coeff m else 0 := by
    have entry (w : Wedge) :
        wave n w * (coeff m * wave m w) = (wave n w * wave m w) * coeff m := by grind
    rw [sumOverCongr _ entry, ← sumOverMulRight, waveGram n m]
    split <;> grind
  rw [sumOverCongr _ reduction]
  have distinct : directions.Nodup := by decide +kernel
  have present : n ∈ directions := by simp [directions]
  exact sumOnIndex directions n (fun m => 2 * coeff m) distinct present
theorem expandWaves_adjoint (coeff : Direction → C) (v : Wedge → C) :
    wedgePairing (expandWaves coeff) v =
      sumOver directions (fun n => coeff n * waveCoordinates v n) := by
  unfold wedgePairing expandWaves waveCoordinates
  simp only [sumOverMulRight, sumOverMulLeft]
  rw [sumOverSwap wedgeIndices directions]
  apply sumOverCongr
  intro n
  apply sumOverCongr
  intro w
  grind
theorem projectWaves_idempotent (half : C) (unitHalf : 2*half = 1) (u : Wedge → C) :
    projectWaves half (projectWaves half u) = projectWaves half u := by
  funext w
  unfold projectWaves
  have coeff (n : Direction) :
      waveCoordinates (expandWaves (fun m => half * waveCoordinates u m)) n =
        waveCoordinates u n := by
    rw [waveCoordinates_expand]
    grind
  simp only [coeff]
theorem projectWaves_selfAdjoint (half : C) (u v : Wedge → C) :
    wedgePairing (projectWaves half u) v = wedgePairing u (projectWaves half v) := by
  have symmetric (a b : Wedge → C) : wedgePairing a b = wedgePairing b a := by
    apply sumOverCongr
    intro w
    exact Lean.Grind.CommSemiring.mul_comm _ _
  rw [symmetric u (projectWaves half v)]
  simp only [projectWaves, expandWaves_adjoint]
  apply sumOverCongr
  intro n
  grind
theorem physicalExteriorAction (i half : C) (fourth : i^4 = 1) (unitHalf : 2*half = 1)
    (v : Wedge → C) (w : Wedge) :
    projectWaves half v w =
      sumOver wedgeIndices (fun z => (half^6 * physicalExteriorSum i w z) * v z) := by
  simp only [normalized_physical_plane_gram i half fourth unitHalf]
  unfold projectWaves expandWaves waveCoordinates
  simp only [sumOverMulLeft, sumOverMulRight]
  rw [sumOverSwap wedgeIndices directions]
  apply sumOverCongr
  intro n
  apply sumOverCongr
  intro z
  simp only [wave]
  grind
def annihilateWaves (hole : Point → C) (coeff : Direction → C) (m : Nat) : C :=
  sumOver columns fun c =>
    hole c.1 * coeff c.2 * Int.cast (annihilationEntry c.1 c.2 m)
theorem annihilateWaves_eq_tensor (hole : Point → C) (coeff : Direction → C)
    {m : Nat} (present : m ∈ tripleMasks) :
    annihilateWaves hole coeff m = contraction (fun c => hole c.1 * coeff c.2) m := by
  have valid : m ∈ List.range 256 ∧ three m = true := List.mem_filter.mp present
  let index : Fin 256 := ⟨m, List.mem_range.mp valid.1⟩
  have has := findColumn_covers_triples index
  change (findColumn m).isSome = three m at has
  cases located : findColumn m with
  | none => rw [located, valid.2] at has; cases has
  | some winner =>
    have winnerMask := findColumn_spec located
    let f (c : Column) := signed c (hole c.1 * coeff c.2)
    have singleton (c : Column) :
        hole c.1 * coeff c.2 * Int.cast (annihilationEntry c.1 c.2 m) =
          if winner = c then f c else 0 := by
      have entry := coordinate_annihilation_entry c.1 c.2 index
      change annihilationEntry c.1 c.2 m =
        (if rowMask c = m then (if negative c then -1 else 1) else 0) at entry
      have maskIndicator : rowMask c = m ↔ winner = c := by
        constructor
        · intro matchMask
          have named : findColumn (rowMask c) = some c := findColumn_rowMask c.1 c.2
          rw [matchMask, located] at named
          exact Option.some.inj named
        · intro eq
          rw [← eq]
          exact winnerMask
      rw [entry]
      by_cases matchColumn : winner = c
      · rw [if_pos (maskIndicator.mpr matchColumn), if_pos matchColumn]
        unfold f signed
        cases negative c <;> simp <;> grind
      · rw [if_neg (fun h => matchColumn (maskIndicator.mp h)), if_neg matchColumn]
        grind
    unfold annihilateWaves contraction
    rw [located, sumOverCongr columns singleton]
    have winnerPresent : winner ∈ columns := by
      apply List.mem_flatMap.mpr
      exact ⟨winner.1, by simp [points], List.mem_map.mpr ⟨winner.2, by simp [directions], rfl⟩⟩
    exact sumOnIndex columns winner f (by decide) winnerPresent
theorem annihilateWavesPairing (hole dualHole : Point → C) (a b : Direction → C) :
    sumOver tripleMasks (fun m => annihilateWaves hole a m * annihilateWaves dualHole b m) =
      sumOver points (fun z => hole z * dualHole z) * sumOver directions (fun n => a n * b n) := by
  have actual :
      sumOver tripleMasks (fun m => annihilateWaves hole a m * annihilateWaves dualHole b m) =
        sumOver tripleMasks (fun m =>
          contraction (fun c => hole c.1 * a c.2) m * contraction (fun c => dualHole c.1 * b c.2) m) := by
    unfold sumOver
    congr 1
    apply List.map_congr_left
    intro m present
    rw [annihilateWaves_eq_tensor hole a present, annihilateWaves_eq_tensor dualHole b present]
  rw [actual]
  have h := uniform_occupation_pairing (1 : C) 1 hole dualHole a b
  simpa only [Lean.Grind.Semiring.one_mul] using h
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
namespace RankSeven.ExteriorPauliBase
open Lean.Grind RankSeven.Pauli RankSeven.ExteriorOccupation RankSeven.ExteriorOperators
variable {C : Type} [Lean.Grind.CommRing C]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
def maskIndex (w : Wedge) : Mask := Fin.ofNat 256 (maskOf w)
theorem maskIndexVal : ∀ w : Wedge, (maskIndex w).val = maskOf w := by decide
theorem wedgeMasksOrdered :
    wedgeIndices.map maskIndex = masks.filter (fun m => degree m == 4) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem waveOnlyDegreeFour :
    ∀ n : Direction, ∀ m : Mask, degree m ≠ 4 → planeWave n m.val = 0 := by decide
def restrictFour (f : Form C) (w : Wedge) : C := f (maskIndex w)
def projectMaskWaves (half : C) (u : Form C) : Form C :=
  waveForm fun n => half * waveCoordinates (restrictFour u) n
theorem restrict_waveForm (coeff : Direction → C) :
    restrictFour (waveForm coeff) = expandWaves coeff := by
  funext w
  unfold restrictFour waveForm expandWaves wave
  simp only [maskIndexVal]
theorem restrict_projectMaskWaves (half : C) (u : Form C) :
    restrictFour (projectMaskWaves half u) = projectWaves half (restrictFour u) :=
  restrict_waveForm _
private theorem sumOverFilterZero {α : Type} (xs : List α) (keep : α → Bool) (f : α → C)
    (supported : ∀ i, keep i = false → f i = 0) :
    sumOver xs f = sumOver (xs.filter keep) f := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    cases hi : keep i
    · rw [List.filter_cons, hi]
      change f i + sumOver tail f = sumOver (tail.filter keep) f
      rw [supported i hi, ih]
      grind
    · rw [List.filter_cons, hi]
      change f i + sumOver tail f = f i + sumOver (tail.filter keep) f
      rw [ih]
theorem waveForm_pairing (coeff : Direction → C) (f : Form C) :
    formPairing (waveForm coeff) f =
      sumOver directions fun n => coeff n * waveCoordinates (restrictFour f) n := by
  have normalSum (n : Direction) :
      sumOver masks (fun m => Int.cast (planeWave n m.val) * f m) =
        waveCoordinates (restrictFour f) n := by
    let e (m : Mask) := Int.cast (planeWave n m.val) * f m
    have support (m : Mask) (outside : (degree m == 4) = false) : e m = 0 := by
      have hm : degree m ≠ 4 := by simpa using outside
      dsimp [e]
      rw [waveOnlyDegreeFour n m hm]
      grind
    rw [sumOverFilterZero masks (fun m : Mask => degree m == 4) e support, ← wedgeMasksOrdered]
    unfold sumOver waveCoordinates restrictFour wave
    simp only [List.map_map, Function.comp_def, e, maskIndexVal]
    rfl
  unfold formPairing waveForm
  simp only [sumOverMulRight]
  rw [sumOverSwap masks directions]
  apply sumOverCongr
  intro n
  rw [← normalSum n, sumOverMulLeft]
  apply sumOverCongr
  intro m
  grind
theorem projectMaskWaves_idempotent (half : C) (unitHalf : 2*half = 1) (u : Form C) :
    projectMaskWaves half (projectMaskWaves half u) = projectMaskWaves half u := by
  unfold projectMaskWaves
  rw [restrict_waveForm]
  have each (n : Direction) :
      waveCoordinates (expandWaves (fun m => half * waveCoordinates (restrictFour u) m)) n =
        waveCoordinates (restrictFour u) n := by
    rw [waveCoordinates_expand]
    grind
  simp only [each]
theorem projectMaskWaves_selfAdjoint (half : C) (u v : Form C) :
    formPairing (projectMaskWaves half u) v = formPairing u (projectMaskWaves half v) := by
  rw [formPairing_symm u (projectMaskWaves half v)]
  simp only [projectMaskWaves, waveForm_pairing]
  apply sumOverCongr
  intro n
  grind
theorem waveForm_normPair (a b : Direction → C) :
    formPairing (waveForm a) (waveForm b) =
      2 * sumOver directions (fun n => a n * b n) := by
  rw [waveForm_pairing, restrict_waveForm, sumOverMulLeft]
  apply sumOverCongr
  intro n
  rw [waveCoordinates_expand]
  grind
private theorem tripleValues :
    (masks.filter (fun m => degree m == 3)).map Fin.val = tripleMasks := by decide
theorem actualAnnihilationOnWaves (x dual : Point → C) (a b : Direction → C) :
    2 * formPairing (annihilate x (waveForm a)) (annihilate dual (waveForm b)) =
      ExteriorOperators.pairing x dual * formPairing (waveForm a) (waveForm b) := by
  have grade := annihilate_grade (k := 3) x (waveForm_grade_four a)
  let term (m : Mask) := annihilate x (waveForm a) m * annihilate dual (waveForm b) m
  have support (m : Mask) (outside : (degree m == 3) = false) : term m = 0 := by
    have d : degree m ≠ 3 := by simpa using outside
    dsimp [term]
    rw [grade m d]
    grind
  unfold formPairing
  change 2 * sumOver masks term = _
  rw [sumOverFilterZero masks (fun m => degree m == 3) term support]
  have lower (m : Mask) : term m = annihilateWaves x a m.val * annihilateWaves dual b m.val := by
    unfold term annihilateWaves
    rw [annihilate_waveForm, annihilate_waveForm]
  rw [sumOverCongr _ lower]
  have filtered :
      sumOver (masks.filter (fun m => degree m == 3))
          (fun m => annihilateWaves x a m.val * annihilateWaves dual b m.val) =
        sumOver tripleMasks (fun m => annihilateWaves x a m * annihilateWaves dual b m) := by
    rw [← tripleValues]
    simp [sumOver, List.map_map, Function.comp_def]
  rw [filtered]
  change _ = ExteriorOperators.pairing x dual * formPairing (waveForm a) (waveForm b)
  rw [waveForm_normPair, annihilateWavesPairing]
  unfold ExteriorOperators.pairing
  grind
theorem maskedOccupationPairingWithMass (x dual : Point → C) (half : C) (u v : Form C) :
    2 * formPairing (projectMaskWaves half u)
      (occupation x dual (projectMaskWaves half v)) =
      ExteriorOperators.pairing x dual * formPairing (projectMaskWaves half u) (projectMaskWaves half v) := by
  have transpose :
      formPairing (projectMaskWaves half u) (occupation x dual (projectMaskWaves half v)) =
        formPairing (annihilate x (projectMaskWaves half u))
          (annihilate dual (projectMaskWaves half v)) := by
    unfold occupation
    rw [formPairing_symm (projectMaskWaves half u), ← annihilate_adjoint, formPairing_symm]
  rw [transpose]
  exact actualAnnihilationOnWaves x dual _ _
private theorem pairingSubRight (g u v : Form C) :
    formPairing g (fun m => u m - v m) = formPairing g u - formPairing g v := by
  unfold formPairing
  rw [← Compression.sumOverSub]
  apply sumOverCongr
  intro m
  grind
private theorem pairingSubLeft (g u v : Form C) :
    formPairing (fun m => g m - u m) v = formPairing g v - formPairing u v := by
  rw [formPairing_symm (fun m => g m - u m), pairingSubRight,
    formPairing_symm v g, formPairing_symm v u]
private theorem pairingScaleRight (g u : Form C) (c : C) :
    formPairing g (fun m => c * u m) = c * formPairing g u := by
  unfold formPairing
  rw [sumOverMulLeft]
  apply sumOverCongr
  intro m
  grind
private theorem pairingScaleLeft (g u : Form C) (c : C) :
    formPairing (fun m => c * g m) u = c * formPairing g u := by
  rw [formPairing_symm (fun m => c*g m), pairingScaleRight, formPairing_symm u g]
private theorem pairingZero (g : Form C) : formPairing g (fun _ => 0) = 0 := by
  simpa only [Lean.Grind.Semiring.zero_mul] using pairingScaleRight g g (0 : C)
theorem holePairingSymmetric (x dual : Point → C) :
    ExteriorOperators.pairing dual x = ExteriorOperators.pairing x dual := by
  unfold ExteriorOperators.pairing
  apply sumOverCongr
  intro i
  exact Lean.Grind.CommSemiring.mul_comm _ _
theorem occupationScaledSquare (x dual : Point → C) (half : C) (f : Form C) (hhalf : 2*half = 1) :
    occupation x dual (occupation x dual f) =
      fun m => ExteriorOperators.pairing x dual * occupation x dual f m := by
  let mass := ExteriorOperators.pairing x dual
  let lowered := annihilate dual f
  have car : annihilate dual (create x lowered) = fun m => mass * lowered m := by
    funext m
    have h := annihilate_create_car dual x lowered m
    have double : annihilate dual lowered = fun _ => 0 :=
      annihilate_square_zero half hhalf dual f
    have zeroCreated : create x (fun _ => (0 : C)) = fun _ => 0 :=
      combine_zero raiseCoeff x
    rw [double, zeroCreated, holePairingSymmetric x dual] at h
    grind
  change create x (annihilate dual (create x lowered)) =
    (fun m => mass * create x lowered m)
  rw [car]
  funext m
  unfold create combine site
  rw [sumOverMulLeft]
  apply sumOverCongr
  intro i
  grind
def scaledHoleResidual (x dual : Point → C) (half : C) (f : Form C) : Form C :=
  let mass := ExteriorOperators.pairing x dual
  fun m => mass * f m -
    2 * (mass * projectMaskWaves half f m - occupation x dual (projectMaskWaves half f) m)
theorem eightPointCompressionCertificateOfMass (x dual : Point → C) (half : C) (g f : Form C)
    (unitHalf : 2*half = 1)
    (leftKernel : annihilate x g = fun _ => 0) (rightKernel : annihilate dual f = fun _ => 0) :
    formPairing (scaledHoleResidual dual x half g) (scaledHoleResidual x dual half f) =
      ExteriorOperators.pairing x dual ^ 2 *
        (formPairing g f - 2 * formPairing (projectMaskWaves half g) (projectMaskWaves half f)) := by
  let mass := ExteriorOperators.pairing x dual
  let p := projectMaskWaves half g
  let q := projectMaskWaves half f
  let np := occupation dual x p
  let nq := occupation x dual q
  have annihilatedLeft : occupation dual x g = fun _ => 0 := by
    unfold occupation
    rw [leftKernel]
    exact combine_zero raiseCoeff dual
  have annihilatedRight : occupation x dual f = fun _ => 0 := by
    unfold occupation
    rw [rightKernel]
    exact combine_zero raiseCoeff x
  have zeroL : formPairing g nq = 0 := by
    change formPairing g (occupation x dual q) = 0
    rw [occupation_dual_adjoint, annihilatedLeft, formPairing_symm, pairingZero]
  have zeroR : formPairing np f = 0 := by
    change formPairing (occupation dual x p) f = 0
    rw [← occupation_dual_adjoint, annihilatedRight, pairingZero]
  have pairG : formPairing g q = formPairing p q := by
    change _ = formPairing (projectMaskWaves half g) (projectMaskWaves half f)
    rw [projectMaskWaves_selfAdjoint half, projectMaskWaves_idempotent half unitHalf]
  have pairF : formPairing p f = formPairing p q := by
    rw [← pairG]
    exact projectMaskWaves_selfAdjoint half g f
  have adjoint : formPairing np q = formPairing p nq :=
    (occupation_dual_adjoint x dual p q).symm
  have normN : formPairing np nq = mass * formPairing p nq := by
    change formPairing (occupation dual x p) (occupation x dual q) = _
    rw [← occupation_dual_adjoint, occupationScaledSquare x dual half q unitHalf, pairingScaleRight]
  have halfN : 2 * formPairing p nq = mass * formPairing p q :=
    maskedOccupationPairingWithMass x dual half g f
  have scaledHalf := congrArg (fun v => mass * v) halfN
  unfold scaledHoleResidual
  rw [holePairingSymmetric x dual]
  change formPairing (fun m => mass*g m - 2*(mass*p m - np m))
      (fun m => mass*f m - 2*(mass*q m - nq m)) =
    mass ^ 2 * (formPairing g f - 2 * formPairing p q)
  simp only [pairingSubLeft, pairingSubRight, pairingScaleLeft, pairingScaleRight]
  grind
section Real
variable [LE C] [LT C] [Std.IsLinearOrder C] [Std.LawfulOrderLT C] [Lean.Grind.OrderedRing C]
end Real
end RankSeven.ExteriorPauliBase
end
section
namespace RankSeven.ComplexExterior
open Lean.Grind
open Pauli (sumOver sumOverCongr)
open ExteriorOccupation (Point Direction)
open ExteriorOperators (Mask Form masks formPairing combine site waveForm annihilate create occupation)
open ExteriorPauliBase (projectMaskWaves restrictFour waveCoordinates wave)
open ComplexScalar (star normSq ofReal)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
def starForm (f : Form (ComplexScalar R)) : Form (ComplexScalar R) :=
  fun m => star (f m)
private theorem starIntCast (i : Int) :
    star (Int.cast (R := ComplexScalar R) i) = Int.cast i :=
  (ComplexScalar.scalarConjugation (R := R)).fixesInteger i
theorem starSumOver {α : Type} (indices : List α) (f : α → ComplexScalar R) :
    star (sumOver indices f) = sumOver indices (fun i => star (f i)) := by
  induction indices with
  | nil =>
    change star (ofReal (0 : R)) = ofReal 0
    exact ComplexScalar.star_ofReal 0
  | cons i rest ih =>
    unfold sumOver at *
    simp only [List.map_cons, List.sum_cons, ComplexScalar.star_add, ih]
private theorem reSumOver {α : Type} (indices : List α) (f : α → ComplexScalar R) :
    (sumOver indices f).re = sumOver indices (fun i => (f i).re) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    unfold sumOver at *
    simp only [List.map_cons, List.sum_cons, ComplexScalar.re_add, ih]
theorem formPairingStarSelf_re (f : Form (ComplexScalar R)) :
    (formPairing (starForm f) f).re = sumOver masks (fun m => normSq (f m)) := by
  unfold formPairing
  rw [reSumOver]
  simp only [starForm, ComplexScalar.re_star_mul_self]
private theorem starCombine (coef : Point → Mask → Int) (x : Point → ComplexScalar R)
    (f : Form (ComplexScalar R)) :
    starForm (combine coef x f) = combine coef (fun i => star (x i)) (starForm f) := by
  funext m
  unfold starForm combine site
  rw [starSumOver]
  apply sumOverCongr
  intro i
  rw [ComplexScalar.star_mul, ComplexScalar.star_mul, starIntCast]
theorem starAnnihilate (x : Point → ComplexScalar R) (f : Form (ComplexScalar R)) :
    starForm (annihilate x f) = annihilate (fun i => star (x i)) (starForm f) :=
  starCombine _ x f
theorem starCreate (x : Point → ComplexScalar R) (f : Form (ComplexScalar R)) :
    starForm (create x f) = create (fun i => star (x i)) (starForm f) :=
  starCombine _ x f
theorem starOccupation (x dual : Point → ComplexScalar R) (f : Form (ComplexScalar R)) :
    starForm (occupation x dual f) =
      occupation (fun i => star (x i)) (fun i => star (dual i)) (starForm f) := by
  unfold occupation
  rw [starCreate, starAnnihilate]
theorem starWaveForm (coeff : Direction → ComplexScalar R) :
    starForm (waveForm coeff) = waveForm (fun n => star (coeff n)) := by
  funext m
  unfold starForm waveForm
  rw [starSumOver]
  apply sumOverCongr
  intro n
  rw [ComplexScalar.star_mul, starIntCast]
private theorem starRestrictedWaveCoordinates (f : Form (ComplexScalar R)) (n : Direction) :
    star (waveCoordinates (restrictFour f) n) =
      waveCoordinates (restrictFour (starForm f)) n := by
  unfold waveCoordinates
  rw [starSumOver]
  apply sumOverCongr
  intro w
  unfold wave restrictFour starForm
  rw [ComplexScalar.star_mul, starIntCast]
theorem starProjectMaskWaves (weight : ComplexScalar R) (f : Form (ComplexScalar R)) :
    starForm (projectMaskWaves weight f) = projectMaskWaves (star weight) (starForm f) := by
  unfold projectMaskWaves
  rw [starWaveForm]
  simp only [ComplexScalar.star_mul, starRestrictedWaveCoordinates]
theorem starProjectMaskWavesReal (weight : R) (f : Form (ComplexScalar R)) :
    starForm (projectMaskWaves (ofReal weight) f) =
      projectMaskWaves (ofReal weight) (starForm f) := by
  rw [starProjectMaskWaves, ComplexScalar.star_ofReal]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem formPairingStarSelf_nonnegative (f : Form (ComplexScalar R)) :
    0 ≤ (formPairing (starForm f) f).re := by
  rw [formPairingStarSelf_re]
  exact Compression.sumOverNonnegative masks _ (fun m _ => ComplexScalar.normSq_nonnegative (f m))
theorem sumPositiveAt {α : Type} (indices : List α) (f : α → R)
    (nonnegative : ∀ i, 0 ≤ f i) (i : α) (member : i ∈ indices) (positive : 0 < f i) :
    0 < sumOver indices f := by
  induction indices with
  | nil => cases member
  | cons j rest ih =>
    change 0 < f j + sumOver rest f
    rcases List.mem_cons.mp member with same | memberTail
    · subst j
      have tail := Compression.sumOverNonnegative rest f (fun k _ => nonnegative k)
      grind
    · have tail := ih memberTail
      have head := nonnegative j
      grind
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
def isZero : (n : Nat) → Basis n → Bool
  | 0, _ => true
  | n+1, (b,v) => !b && isZero n v
theorem isZero_iff (n : Nat) (v : Basis n) : isZero n v = true ↔ v = zero n := by
  induction n with
  | zero => cases v; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    rcases v with ⟨b,v⟩
    cases b
    · change isZero k v = true ↔ (false,v)=(false,zero k)
      rw [ih]
      exact ⟨fun h => h ▸ rfl, fun h => congrArg Prod.snd h⟩
    · change false = true ↔ (true,v) = (false,zero k)
      exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg Prod.fst h)⟩
def dot : (n : Nat) → Basis n → Basis n → Bool
  | 0, _, _ => false
  | n+1, (a,x), (b,y) => (a && b) ^^ dot n x y
private theorem dotComm (n : Nat) (x y : Basis n) : dot n x y = dot n y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a,x⟩; rcases y with ⟨b,y⟩
    simp only [dot, ih x y, Bool.and_comm a b]
theorem dotZero (n : Nat) (v : Basis n) : dot n (zero n) v = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨b,v⟩
    simp [dot,zero,ih]
private theorem dotXorBit (a b c p q : Bool) :
    (((a ^^ b) && c) ^^ (p ^^ q)) = (((a && c) ^^ p) ^^ ((b && c) ^^ q)) := by
  revert a b c p q; decide
theorem dotXor (n : Nat) (a b c : Basis n) :
    dot n (xorBasis n a b) c = (dot n a c ^^ dot n b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨a,v⟩; rcases b with ⟨b,w⟩; rcases c with ⟨c,t⟩
    simp only [dot,xorBasis,ih,dotXorBit]
def sign : Bool → Int | false => 1 | true => -1
private theorem signXor (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  revert b c; decide
private theorem twoHeadSum {α : Type} (xs : List α) (p : Bool × α → Int) :
    sumOver (productIndices [false,true] xs) p =
      sumOver xs (fun x => p (false,x)) + sumOver xs (fun x => p (true,x)) := by
  simp [productIndices, sumOver, List.map_map, Function.comp_def]
private theorem sumHeads (n : Nat) (p : Basis (n+1) → Int) :
    sumOver (qubitIndices (n+1)) p =
    sumOver (qubitIndices n) (fun x => p (false,x)) +
    sumOver (qubitIndices n) (fun x => p (true,x)) := by
  exact twoHeadSum (qubitIndices n) p
theorem characterSum (n : Nat) (y : Basis n) :
    sumOver (qubitIndices n) (fun x => sign (dot n x y)) =
      (2:Int)^n * (if isZero n y then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases y with ⟨b,y⟩
    rw [sumHeads]
    cases b <;> simp only [dot, Bool.false_and, Bool.true_and, Bool.false_xor, signXor]
    · simp [isZero, ih, Int.pow_succ]; grind
    · change sumOver (qubitIndices n) (fun x => sign (dot n x y)) +
        sumOver (qubitIndices n) (fun x => (-1 : Int)*sign (dot n x y)) = _
      rw [←sumOverMulLeft]
      simp [isZero]
private theorem sumIndicator {α : Type} (ls : List α) (p : α → Bool) :
    sumOver ls (fun a => if p a then (1:Int) else 0) = (ls.countP p : Int) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    change (if p x then (1:Int) else 0) + sumOver xs _ = _
    rw [ih,List.countP_cons]; cases p x <;> simp <;> omega
private theorem sumZeros {α : Type} (xs : List α) : sumOver xs (fun _ => (0:Int)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change 0 + sumOver xs _ = 0; rw [ih]; rfl
private theorem zeroCount (n : Nat) :
    sumOver (qubitIndices n) (fun x => if isZero n x then (1:Int) else 0) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumHeads]
    change sumOver (qubitIndices n) (fun x => if isZero n x then (1:Int) else 0) +
      sumOver (qubitIndices n) (fun _ => (0:Int)) = 1
    rw [ih,sumZeros]; rfl
def Rows (n : Nat) : Nat → Type
  | 0 => Unit
  | r+1 => Basis n × Rows n r
def combination {n : Nat} : (r : Nat) → Rows n r → Basis r → Basis n
  | 0, _, _ => zero n
  | r+1, (a,rs), (b,t) =>
    if b then xorBasis n a (combination r rs t) else combination r rs t
def syndrome {n : Nat} : (r : Nat) → Rows n r → Basis n → Basis r
  | 0, _, _ => ()
  | r+1, (a,rs), y => (dot n a y, syndrome r rs y)
theorem combinationZero {n : Nat} (r : Nat) (rows : Rows n r) :
    combination r rows (zero r) = zero n := by
  induction r with
  | zero => rfl
  | succ r ih => rcases rows with ⟨a,rs⟩; simp [combination,zero,ih]
theorem pairing {n : Nat} (r : Nat) (rows : Rows n r) (c : Basis r) (x : Basis n) :
    dot r c (syndrome r rows x) = dot n (combination r rows c) x := by
  induction r with
  | zero => exact (dotZero n x).symm
  | succ r ih =>
    rcases rows with ⟨a,rs⟩; rcases c with ⟨b,c⟩
    cases b <;> simp [syndrome,combination,dot,dotXor,ih]
def Independent {n r : Nat} (rows : Rows n r) : Prop :=
  ∀ c : Basis r, combination r rows c = zero n → c = zero r
private theorem independentIndicator {n r : Nat} (rows : Rows n r) (lin : Independent rows)
    (c : Basis r) : isZero n (combination r rows c) = isZero r c := by
  have eq : isZero n (combination r rows c) = true ↔ isZero r c = true := by
    rw [isZero_iff, isZero_iff]
    exact ⟨lin c, fun h => h ▸ combinationZero r rows⟩
  revert eq; cases isZero n (combination r rows c) <;> cases isZero r c <;> decide
def normalCount {n r : Nat} (rows : Rows n r) : Nat :=
  (qubitIndices n).countP (fun x => isZero r (syndrome r rows x))
theorem homogeneousProduct {n r : Nat} (rows : Rows n r) (lin : Independent rows) :
    2^r * normalCount rows = 2^n := by
  have eq : (2:Int)^r * (normalCount rows : Int) = (2:Int)^n := by
    calc
      _ = sumOver (qubitIndices n) (fun x => (2:Int)^r *
            (if isZero r (syndrome r rows x) then 1 else 0)) := by
        rw [←sumOverMulLeft, sumIndicator]; rfl
      _ = sumOver (qubitIndices n) (fun x => sumOver (qubitIndices r)
            (fun c => sign (dot r c (syndrome r rows x)))) := by
        exact sumOverCongr _ (fun x => (characterSum r _).symm)
      _ = sumOver (qubitIndices r) (fun c => sumOver (qubitIndices n)
            (fun x => sign (dot n x (combination r rows c)))) := by
        rw [sumOverSwap]
        apply sumOverCongr; intro c; apply sumOverCongr; intro x
        rw [pairing,dotComm]
      _ = sumOver (qubitIndices r) (fun c => (2:Int)^n *
            (if isZero r c then 1 else 0)) := by
        apply sumOverCongr; intro c
        rw [characterSum, independentIndicator rows lin]
      _ = _ := by rw [←sumOverMulLeft,zeroCount]; grind
  apply Int.ofNat_inj.mp
  have cast : ((2:Nat) : Int) = 2 := rfl
  simpa only [Int.natCast_pow,Int.natCast_mul,cast] using eq
theorem independentRankLe {n r : Nat} (rows : Rows n r) (lin : Independent rows) : r ≤ n := by
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  apply Nat.le_of_dvd (Nat.pow_pos (by decide))
  exact ⟨_,(homogeneousProduct rows lin).symm⟩
theorem homogeneousCount {n r : Nat} (rows : Rows n r) (lin : Independent rows) :
    normalCount rows = 2^(n-r) := by
  apply Nat.eq_of_mul_eq_mul_left (n:=2^r) (Nat.pow_pos (by decide))
  rw [homogeneousProduct rows lin, ←Nat.pow_add]
  have := independentRankLe rows lin
  congr 1; omega
private theorem dotRightZero (n : Nat) (v : Basis n) : dot n v (zero n) = false := by
  rw [dotComm,dotZero]
private theorem syndromeZero {n : Nat} (r : Nat) (rows : Rows n r) :
    syndrome r rows (zero n) = zero r := by
  induction r with
  | zero => rfl
  | succ r ih => rcases rows with ⟨a,rs⟩; simp [syndrome,zero,dotRightZero,ih]; rfl
private theorem dotRightXor (n : Nat) (v x y : Basis n) :
    dot n v (xorBasis n x y) = (dot n v x ^^ dot n v y) := by
  rw [dotComm n v, dotXor, dotComm n x v,dotComm n y v]
private theorem xorFix (b t : Bool) : (b ^^ t) = b ↔ t = false := by revert b t; decide
private theorem countSplit {α : Type} (xs : List α) (p z : α → Bool) :
    xs.countP p = xs.countP (fun a => z a && p a) + xs.countP (fun a => !z a && p a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.countP_cons]
    cases p a <;> cases z a <;> simp <;> omega
private theorem uniqueZero (n : Nat) : (qubitIndices n).countP (isZero n) = 1 := by
  have h := zeroCount n
  rw [sumIndicator] at h
  omega
def allowedNormal {n r : Nat} (rows : Rows n r) (v : Basis n) : Bool :=
  !isZero n v && isZero r (syndrome r rows v)
theorem nonzeroNormalCount {n r : Nat} (rows : Rows n r) (lin : Independent rows) :
    (qubitIndices n).countP (allowedNormal rows) = 2^(n-r)-1 := by
  let eqs v := isZero r (syndrome r rows v)
  have h := countSplit (qubitIndices n) eqs (isZero n)
  have hz : (qubitIndices n).countP (fun v => isZero n v && eqs v) =
      (qubitIndices n).countP (isZero n) := by
    apply List.countP_congr; intro v _
    cases hv : isZero n v
    · simp
    · have h' := (isZero_iff n v).mp hv
      subst v
      simp [eqs,syndromeZero,isZero_iff]
  rw [hz,uniqueZero] at h
  change normalCount rows = 1 + (qubitIndices n).countP (allowedNormal rows) at h
  rw [homogeneousCount rows lin] at h
  omega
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
abbrev HyperplaneCode (n : Nat) := Basis n × Bool
def contains {n : Nat} (H : HyperplaneCode n) (x : Basis n) : Bool := dot n H.1 x == H.2
def hyperplanesThrough {n r : Nat} (rows : Rows n r) (origin : Basis n) :
    List (HyperplaneCode n) :=
  ((qubitIndices n).filter (allowedNormal rows)).map (fun v => (v,dot n v origin))
theorem hyperplanesNodup {n r : Nat} (rows : Rows n r) (origin : Basis n) :
    (hyperplanesThrough rows origin).Nodup :=
  List.Pairwise.map _ (fun _ _ ne he => ne (congrArg Prod.fst he))
    (List.Pairwise.filter _ (normalsNodup n))
theorem affineSpanHyperplaneCount {n r : Nat} (rows : Rows n r) (origin : Basis n)
    (lin : Independent rows) : (hyperplanesThrough rows origin).length = 2^(n-r)-1 := by
  unfold hyperplanesThrough
  rw [List.length_map, ←List.countP_eq_length_filter, nonzeroNormalCount rows lin]
private theorem xorZeroRight (n : Nat) (a : Basis n) : xorBasis n a (zero n) = a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih => rcases a with ⟨b,t⟩; change (b ^^ false, xorBasis n t (zero n)) = _
                 rw [Bool.xor_false,ih]
private theorem xorZeroIff (n : Nat) (a b : Basis n) : xorBasis n a b = zero n ↔ a=b := by
  induction n with
  | zero => cases a; cases b; exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    rcases a with ⟨i,x⟩; rcases b with ⟨j,y⟩
    change (i^^j, xorBasis n x y) = (false,zero n) ↔ (i,x)=(j,y)
    constructor
    · intro h
      have hb := congrArg Prod.fst h
      have ht := (ih x y).mp (congrArg Prod.snd h)
      cases i <;> cases j <;> simp_all
    · intro h
      have hb := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      change i=j at hb; change x=y at ht
      subst j; subst y
      rw [(ih x x).mpr rfl]; cases i <;> rfl
theorem independentExtend {n r : Nat} (a : Basis n) (rs : Rows n r)
    (base : Independent rs) (fresh : ∀ t, a ≠ combination r rs t) :
    Independent (n:=n) (r:=r+1) (a,rs) := by
  rintro ⟨b,t⟩ h
  cases b
  · change combination r rs t = zero n at h
    exact congrArg (fun u => (false,u)) (base t h)
  · change xorBasis n a (combination r rs t) = zero n at h
    exact False.elim (fresh t ((xorZeroIff _ _ _).mp h))
def row0 (n : Nat) : Rows n 0 := ()
def row1 {n : Nat} (a : Basis n) : Rows n 1 := (a,row0 n)
def row2 {n : Nat} (a b : Basis n) : Rows n 2 := (a,row1 b)
def row3 {n : Nat} (a b c : Basis n) : Rows n 3 := (a,row2 b c)
private theorem independentOne {n : Nat} (a : Basis n) (ha : a ≠ zero n) :
    Independent (row1 a) := by
  apply independentExtend (n:=n) (r:=0)
  · intro c _; cases c; rfl
  · intro t; exact ha
private theorem independentTwo {n : Nat} (a b : Basis n)
    (ha : a ≠ zero n) (hb : b ≠ zero n) (hab : a ≠ b) : Independent (row2 a b) := by
  apply independentExtend (n:=n) (r:=1) _ _ (independentOne b hb)
  rintro ⟨t,rest⟩
  cases rest
  cases t
  · exact ha
  · change a ≠ xorBasis n b (zero n)
    rwa [xorZeroRight]
theorem planeIncidence {n : Nat} (origin a b : Basis n)
    (ha : a ≠ zero n) (hb : b ≠ zero n) (hab : a ≠ b) :
    (hyperplanesThrough (row2 a b) origin).length = 2^(n-2)-1 :=
  affineSpanHyperplaneCount _ _ (independentTwo a b ha hb hab)
private theorem independentThree {n : Nat} (a b c : Basis n)
    (ha : a ≠ zero n) (hb : b ≠ zero n) (hc : c ≠ zero n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (notPlane : a ≠ xorBasis n b c) :
    Independent (row3 a b c) := by
  apply independentExtend (n:=n) (r:=2) _ _ (independentTwo b c hb hc hbc)
  rintro ⟨s,t,rest⟩
  cases rest
  cases s <;> cases t
  · exact ha
  · change a ≠ xorBasis n c (zero n)
    rwa [xorZeroRight]
  · change a ≠ xorBasis n b (zero n)
    rwa [xorZeroRight]
  · change a ≠ xorBasis n b (xorBasis n c (zero n))
    rwa [xorZeroRight]
private theorem tripleZero {a b : Bool} :
    ((! (a ^^ b)) && (!a && (!b && true))) = (!a && (!b && true)) := by revert a b; decide
theorem fourPointIncidence {n : Nat} (origin a b c : Basis n)
    (ha : a ≠ zero n) (hb : b ≠ zero n) (hc : c ≠ zero n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (hyperplanesThrough (row3 a b c) origin).length =
      if isZero n (xorBasis n a (xorBasis n b c)) then 2^(n-2)-1 else 2^(n-3)-1 := by
  cases hz : isZero n (xorBasis n a (xorBasis n b c))
  · have ne : a ≠ xorBasis n b c := by
      intro h
      have h' := (isZero_iff _ _).mpr ((xorZeroIff _ _ _).mpr h)
      simp [h'] at hz
    exact affineSpanHyperplaneCount _ _ (independentThree a b c ha hb hc hab hac hbc ne)
  · have h' := (xorZeroIff _ _ _).mp ((isZero_iff _ _).mp hz)
    subst a
    have equiv (v : Basis n) :
        allowedNormal (row3 (xorBasis n b c) b c) v = allowedNormal (row2 b c) v := by
      unfold allowedNormal
      simp only [row3,row2,row1,syndrome,isZero,dotXor,tripleZero]
    have equal : hyperplanesThrough (row3 (xorBasis n b c) b c) origin =
        hyperplanesThrough (row2 b c) origin := by
      unfold hyperplanesThrough
      rw [funext equiv]
    rw [equal]
    exact planeIncidence origin b c hb hc hbc
theorem fourPointMembership {n : Nat} (p a b c : Basis n) (H : HyperplaneCode n) :
    H ∈ hyperplanesThrough (row3 a b c) p ↔ H.1 ≠ zero n ∧ contains H p = true ∧
      contains H (xorBasis n p a) = true ∧ contains H (xorBasis n p b) = true ∧
      contains H (xorBasis n p c) = true := by
  rcases H with ⟨v,t⟩
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := List.mem_map.mp h
    cases he
    have ok := (List.mem_filter.mp hu).2
    change (!isZero n v && (!dot n a v && (!dot n b v && (!dot n c v && true)))) = true at ok
    have hn : isZero n v = false := by simp_all
    have ha : dot n a v = false := by simp_all
    have hb : dot n b v = false := by simp_all
    have hc : dot n c v = false := by simp_all
    have hn' : v ≠ zero n := fun eq => by
      have h' := (isZero_iff n v).mpr eq
      rw [hn] at h'
      contradiction
    refine ⟨hn',?_,?_,?_,?_⟩ <;>
      simp [contains,dotRightXor,dotComm n v a,dotComm n v b,dotComm n v c,ha,hb,hc]
  · rintro ⟨hn,hp,ha,hb,hc⟩
    change (dot n v p == t) = true at hp
    have ht := beq_iff_eq.mp hp
    subst t
    have annihilate (d : Basis n)
        (h : contains (v,dot n v p) (xorBasis n p d) = true) : dot n d v = false := by
      change (dot n v (xorBasis n p d) == dot n v p) = true at h
      have eq := beq_iff_eq.mp h
      rw [dotRightXor,xorFix,dotComm n v d] at eq
      exact eq
    have nz : isZero n v = false := by
      cases hz : isZero n v
      · rfl
      · exact False.elim (hn ((isZero_iff n v).mp hz))
    apply List.mem_map.mpr
    refine ⟨v,List.mem_filter.mpr ⟨qubitIndicesComplete v,?_⟩,rfl⟩
    change (!isZero n v && (!dot n a v && (!dot n b v && (!dot n c v && true)))) = true
    rw [nz,annihilate a ha,annihilate b hb,annihilate c hc]; rfl
private theorem xorCancelBit (a b : Bool) : (a ^^ (a ^^ b)) = b := by revert a b; decide
theorem xorCancelLeft (n : Nat) (a b : Basis n) : xorBasis n a (xorBasis n a b) = b := by
  induction n with
  | zero => cases b; rfl
  | succ n ih =>
    rcases a with ⟨a,x⟩; rcases b with ⟨b,y⟩
    simp only [xorBasis,xorCancelBit,ih]; rfl
private theorem xorLeftInjective (n : Nat) (p x y : Basis n)
    (h : xorBasis n p x = xorBasis n p y) : x=y := by
  have h' := congrArg (xorBasis n p) h
  simpa only [xorCancelLeft] using h'
def fourPointHyperplanes {n : Nat} (p x y z : Basis n) : List (HyperplaneCode n) :=
  hyperplanesThrough (row3 (xorBasis n p x) (xorBasis n p y) (xorBasis n p z)) p
theorem memFourPointHyperplanes {n : Nat} (p x y z : Basis n) (H : HyperplaneCode n) :
    H ∈ fourPointHyperplanes p x y z ↔ H.1 ≠ zero n ∧ contains H p = true ∧
      contains H x = true ∧ contains H y = true ∧ contains H z = true := by
  unfold fourPointHyperplanes
  rw [fourPointMembership]
  simp only [xorCancelLeft]
theorem actualFourPointIncidence {n : Nat} (p x y z : Basis n)
    (px : p ≠ x) (py : p ≠ y) (pz : p ≠ z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    let a := xorBasis n p x
    let b := xorBasis n p y
    let c := xorBasis n p z
    (fourPointHyperplanes p x y z).length =
      if isZero n (xorBasis n a (xorBasis n b c)) then 2^(n-2)-1 else 2^(n-3)-1 :=
  fourPointIncidence p _ _ _ (fun h => px ((xorZeroIff _ _ _).mp h))
    (fun h => py ((xorZeroIff _ _ _).mp h)) (fun h => pz ((xorZeroIff _ _ _).mp h))
    (fun h => xy (xorLeftInjective _ _ _ _ h)) (fun h => xz (xorLeftInjective _ _ _ _ h))
    (fun h => yz (xorLeftInjective _ _ _ _ h))
end RankSeven.HyperplaneIncidence
end

section
namespace RankSeven.HyperplaneResolution
open RankSeven.Pauli RankSeven.HyperplaneIncidence Lean.Grind
private theorem dotRightXor (n : Nat) (v x y : Basis n) :
    dot n v (xorBasis n x y) = (dot n v x ^^ dot n v y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨s,v⟩; rcases x with ⟨b,x⟩; rcases y with ⟨c,y⟩
    simp only [dot,xorBasis,ih]
    generalize dot n v x = q
    generalize dot n v y = t
    revert s b c q t
    decide
def hasPlane {n : Nat} (H : HyperplaneCode n) (p a b : Basis n) : Prop :=
  contains H p = true ∧ contains H (xorBasis n p a) = true ∧
  contains H (xorBasis n p b) = true ∧ contains H (xorBasis n (xorBasis n p a) b) = true
private theorem planeEquations {n : Nat} (H : HyperplaneCode n) (p a b : Basis n) :
    hasPlane H p a b ↔ dot n H.1 p = H.2 ∧ dot n H.1 a = false ∧ dot n H.1 b = false := by
  unfold hasPlane contains
  simp only [beq_iff_eq,dotRightXor]
  generalize dot n H.1 p = t
  generalize dot n H.1 a = x
  generalize dot n H.1 b = y
  generalize H.2 = s
  revert t x y s
  decide
def jointSupport {n : Nat} (p a b d : Basis n) :=
  hyperplanesThrough (row3 d a b) p
theorem memJointSupport {n : Nat} (p a b d : Basis n) (H : HyperplaneCode n) :
    H ∈ jointSupport p a b d ↔
      H.1 ≠ zero n ∧ hasPlane H p a b ∧ hasPlane H (xorBasis n p d) a b := by
  unfold jointSupport
  rw [fourPointMembership,planeEquations,planeEquations]
  unfold contains
  simp only [beq_iff_eq,dotRightXor]
  generalize dot n H.1 p = x
  generalize dot n H.1 a = y
  generalize dot n H.1 b = z
  generalize dot n H.1 d = v
  generalize H.2 = t
  cases x <;> cases y <;> cases z <;> cases v <;> cases t <;> simp
theorem jointSupportNodup {n : Nat} (p a b d : Basis n) : (jointSupport p a b d).Nodup :=
  hyperplanesNodup _ _
private theorem xorZeroIff (n : Nat) (a b : Basis n) : xorBasis n a b = zero n ↔ a=b := by
  induction n with
  | zero => cases a; cases b; exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    rcases a with ⟨i,x⟩; rcases b with ⟨j,y⟩
    change (i^^j, xorBasis n x y) = (false,zero n) ↔ (i,x)=(j,y)
    constructor
    · intro h
      have hb := congrArg Prod.fst h
      have ht := (ih x y).mp (congrArg Prod.snd h)
      cases i <;> cases j <;> simp_all
    · intro h
      have hb := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      change i=j at hb; change x=y at ht
      subst j; subst y
      rw [(ih x x).mpr rfl]; cases i <;> rfl
theorem parallelPairCount {n : Nat} (p a b d : Basis n)
    (ha : a ≠ zero n) (hb : b ≠ zero n) (hab : a ≠ b)
    (hd : d ≠ zero n) (hda : d ≠ a) (hdb : d ≠ b) (hdab : d ≠ xorBasis n a b) :
    (jointSupport p a b d).length = 2^(n-3)-1 := by
  have h := fourPointIncidence p d a b hd ha hb hda hdb hab
  have test : isZero n (xorBasis n d (xorBasis n a b)) = false := by
    cases hz : isZero n (xorBasis n d (xorBasis n a b))
    · rfl
    · exact False.elim (hdab ((xorZeroIff _ _ _).mp ((isZero_iff _ _).mp hz)))
  rw [test] at h
  exact h
theorem restrictionDiagonal {k : Nat} (p x y z : Basis (k+3))
    (px : p ≠ x) (py : p ≠ y) (pz : p ≠ z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    let n := k+3
    let test := isZero n (xorBasis n (xorBasis n p x) (xorBasis n (xorBasis n p y) (xorBasis n p z)))
    (fourPointHyperplanes p x y z).length = (2^k-1) + (if test then 2^k else 0) := by
  dsimp only
  rw [actualFourPointIncidence p x y z px py pz xy xz yz]
  have h₂ : k+3-2=k+1 := by omega
  have h₃ : k+3-3=k := by omega
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  rw [h₂,h₃,Nat.pow_succ]
  split <;> omega
variable {R : Type} [Lean.Grind.CommRing R]
local instance : NatCast R := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
private theorem sumConstant {α : Type} (xs : List α) (value : R) :
    sumOver xs (fun _ => value) = (xs.length : R)*value := by
  induction xs with
  | nil => simp [sumOver]; grind
  | cons x xs ih =>
    change value + sumOver xs _ = ((xs.length+1 : Nat) : R)*value
    rw [ih,Lean.Grind.Semiring.natCast_succ]; grind
private theorem castMinusOne (m : Nat) (hm : 0 < m) :
    ((m-1 : Nat) : R) = (m:R)-1 := by
  have h : m-1+1=m := by omega
  have hc := congrArg (fun a : Nat => (a:R)) h
  rw [Lean.Grind.Semiring.natCast_succ] at hc
  grind
private theorem twiceDirections (k : Nat) :
    ((2^(k+1) : Nat) : R) = 2*((2^k : Nat) : R) := by
  rw [Nat.pow_succ,Lean.Grind.Semiring.natCast_mul]
  have h : ((2:Nat):R) = 2 := by grind
  rw [h]; grind
theorem parallelDefectOffDiagonal {k : Nat} (p a b d : Basis (k+3))
    (ha : a ≠ zero _) (hb : b ≠ zero _) (hab : a ≠ b)
    (hd : d ≠ zero _) (hda : d ≠ a) (hdb : d ≠ b) (hdab : d ≠ xorBasis _ a b)
    (q : R) :
    sumOver (jointSupport p a b d) (fun _ => 0-2*q) = (((2^(k+1):Nat):R)-2)*(0-q) := by
  rw [sumConstant,parallelPairCount p a b d ha hb hab hd hda hdb hdab]
  have h : k+3-3=k := by omega
  rw [h,castMinusOne _ (Nat.pow_pos (by decide)),twiceDirections]; grind
theorem nonplaneDefectDiagonal {k : Nat} (p x y z : Basis (k+3))
    (px : p ≠ x) (py : p ≠ y) (pz : p ≠ z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (nonplane : isZero (k+3) (xorBasis _ (xorBasis _ p x)
      (xorBasis _ (xorBasis _ p y) (xorBasis _ p z))) = false) (q : R) :
    sumOver (fourPointHyperplanes p x y z) (fun _ => 2*q-0) =
      (((2^(k+1):Nat):R)-2)*(q-0) := by
  rw [sumConstant,restrictionDiagonal p x y z px py pz xy xz yz]
  simp only [nonplane,Bool.false_eq_true,ite_false,Nat.add_zero]
  rw [castMinusOne _ (Nat.pow_pos (by decide)),twiceDirections]; grind
end RankSeven.HyperplaneResolution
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
theorem wedgesNodup : wedges.Nodup := by decide
theorem memWedges (w : Wedge7) : w ∈ wedges := by
  rcases w with ⟨i,j,k,m,ij,jk,km⟩
  let labels := List.ofFn fun v : Fin 7 => v
  have hm (v : Fin 7) : v ∈ labels := by simp [labels]; omega
  apply List.mem_flatMap.mpr; refine ⟨i,hm _,?_⟩
  apply List.mem_flatMap.mpr; refine ⟨j,hm _,?_⟩
  apply List.mem_flatMap.mpr; refine ⟨k,hm _,?_⟩
  apply List.mem_flatMap.mpr; refine ⟨m,hm _,?_⟩
  simp [ij,jk,km]
end RankSeven.ExteriorCuts
end
section
namespace RankSeven.HyperplaneInduction
open Lean.Grind RankSeven.Pauli RankSeven.HyperplaneIncidence RankSeven.HyperplaneResolution
open ExteriorPauliBase (sumOnIndex)
def cubeDecEq : (n : Nat) → DecidableEq (Basis n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    letI : DecidableEq (Basis n) := cubeDecEq n
    inferInstanceAs (DecidableEq (Bool × Basis n))
local instance {n : Nat} : DecidableEq (Basis n) := cubeDecEq n
def hyperplanes (n : Nat) : List (HyperplaneCode n) :=
  let normals := (qubitIndices n).filter fun v => !isZero n v
  normals.map (fun v => (v,false)) ++ normals.map (fun v => (v,true))
theorem hyperplanesComplete {n : Nat} (H : HyperplaneCode n) (proper : H.1 ≠ zero n) :
    H ∈ hyperplanes n := by
  rcases H with ⟨v,b⟩
  have nz : isZero n v = false := by
    cases hz : isZero n v
    · rfl
    · exact False.elim (proper ((isZero_iff _ _).mp hz))
  have mem : v ∈ (qubitIndices n).filter (fun v => !isZero n v) :=
    List.mem_filter.mpr ⟨qubitIndicesComplete _,by simp [nz]⟩
  unfold hyperplanes
  cases b
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨v,mem,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨v,mem,rfl⟩)
theorem hyperplanesNodup (n : Nat) : (hyperplanes n).Nodup := by
  unfold hyperplanes
  apply List.nodup_append.mpr
  have h := List.Pairwise.filter (fun v => !isZero n v) (normalsNodup n)
  refine ⟨List.Pairwise.map _ (fun _ _ ne e => ne (congrArg Prod.fst e)) h,
    List.Pairwise.map _ (fun _ _ ne e => ne (congrArg Prod.fst e)) h,?_⟩
  intro x hx y hy eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact Bool.noConfusion (congrArg Prod.snd eq)
inductive EntryCase (n : Nat) where
  | silent
  | nonplane (p x y z : Basis n) (px : p≠x) (py : p≠y) (pz : p≠z)
      (xy : x≠y) (xz : x≠z) (yz : y≠z)
      (notPlane : isZero n (xorBasis n (xorBasis n p x)
        (xorBasis n (xorBasis n p y) (xorBasis n p z))) = false)
  | parallel (p a b d : Basis n) (ha : a≠zero n) (hb : b≠zero n) (hab : a≠b)
      (hd : d≠zero n) (hda : d≠a) (hdb : d≠b) (hdab : d≠xorBasis n a b)
def support {n : Nat} : EntryCase n → List (HyperplaneCode n)
  | .silent => []
  | .nonplane p x y z .. => fourPointHyperplanes p x y z
  | .parallel p a b d .. => jointSupport p a b d
private theorem properSupport {n : Nat} (c : EntryCase n) (H : HyperplaneCode n)
    (h : H ∈ support c) : H ∈ hyperplanes n := by
  apply hyperplanesComplete
  cases c with
  | silent => cases h
  | nonplane p x y z _ _ _ _ _ _ _ => exact ((memFourPointHyperplanes p x y z H).mp h).1
  | parallel p a b d _ _ _ _ _ _ _ => exact ((memJointSupport p a b d H).mp h).1
variable {R α β : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
def entry {n : Nat} (q : R) : EntryCase n → R
  | .silent => 0
  | .nonplane .. => q
  | .parallel .. => -q
def deposit {α β : Type} [DecidableEq α] (ys : List β) (map : β → α) (v : β → R) (x : α) : R :=
  sumOver ys fun y => if map y=x then v y else 0
private theorem sumCongrMember (xs : List α) {f g : α → R} (h : ∀ x ∈ xs, f x = g x) :
    sumOver xs f = sumOver xs g := congrArg List.sum (List.map_congr_left h)
private theorem depositPairing [DecidableEq α] (xs : List α) (ys : List β) (map : β → α)
    (v : β → R) (f : α → R) (nd : xs.Nodup) (contained : ∀ y ∈ ys, map y ∈ xs) :
    sumOver xs (fun x => f x * deposit ys map v x) =
      sumOver ys (fun y => f (map y)*v y) := by
  unfold deposit
  simp only [sumOverMulLeft]
  rw [sumOverSwap xs ys]
  apply sumCongrMember
  intro y hy
  calc
    _ = sumOver xs (fun x => if map y=x then f x * v y else 0) := by
      apply sumOverCongr; intro x
      by_cases h : map y=x <;> simp [h] <;> grind
    _ = _ := sumOnIndex xs (map y) (fun x => f x*v y) nd (contained y hy)
def localEntry {n : Nat} (q : R) (c : EntryCase n) (H : HyperplaneCode n) : R :=
  deposit (support c) id (fun _ => entry (2*q) c) H
theorem entryResolution (k : Nat) (q : R) (c : EntryCase (k+4)) :
    sumOver (hyperplanes (k+4)) (localEntry q c) =
      (((2^(k+2):Nat):R)-2) * entry q c := by
  have h := depositPairing (hyperplanes (k+4)) (support c) id (fun _ => entry (2*q) c)
    (fun _ => (1:R)) (hyperplanesNodup _) (properSupport c)
  simp only [Lean.Grind.Semiring.one_mul] at h
  change sumOver _ (deposit _ _ _) = _
  rw [h]
  cases c with
  | silent => change (0:R)=_ * 0; grind
  | nonplane p x y z px py pz xy xz yz ng =>
    have g := nonplaneDefectDiagonal (k:=k+1) p x y z px py pz xy xz yz ng q
    have zeroSub (v : R) : v-0=v := by grind
    simpa only [entry,support,zeroSub] using g
  | parallel p a b d ha hb hab hd hda hdb hdab =>
    have g := parallelDefectOffDiagonal (k:=k+1) p a b d ha hb hab hd hda hdb hdab q
    have subZero (v : R) : 0-v= -v := by grind
    simpa only [entry,support,subZero] using g
def realWeight (z : α → ComplexScalar R) (ij : α × α) : R :=
  (z ij.1).re * (z ij.2).re + (z ij.1).im * (z ij.2).im
def quadratic (xs : List α) (K : α × α → R) (z : α → ComplexScalar R) : R :=
  sumOver (productIndices xs xs) fun ij => realWeight z ij * K ij
def pairMap (e : β → α) (xy : β × β) : α × α := (e xy.1,e xy.2)
def embeddedKernel [DecidableEq α] (ys : List β) (e : β → α) (K : β × β → R) : α × α → R :=
  deposit (productIndices ys ys) (pairMap e) K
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
theorem coordinateCongruence [DecidableEq α] (xs : List α) (ys : List β) (e : β → α)
    (K : β × β → R) (z : α → ComplexScalar R) (nd : xs.Nodup)
    (contained : ∀ y ∈ ys, e y ∈ xs) :
    quadratic xs (embeddedKernel ys e K) z = quadratic ys K (fun y => z (e y)) := by
  apply depositPairing (productIndices xs xs) (productIndices ys ys) (pairMap e) K
    (realWeight z) (pairsNodup _ _ nd nd)
  intro xy hxy
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hxy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  exact pairMember (contained u hu) (contained v hv)
theorem quadraticResolution (k : Nat) (q : R) (xs : List α)
    (caseOf : α × α → EntryCase (k+4)) (z : α → ComplexScalar R) :
    sumOver (hyperplanes (k+4)) (fun H => quadratic xs (fun ij => localEntry q (caseOf ij) H) z) =
      (((2^(k+2):Nat):R)-2) * quadratic xs (fun ij => entry q (caseOf ij)) z := by
  unfold quadratic
  rw [sumOverSwap, sumOverMulLeft]
  apply sumOverCongr; intro ij
  rw [←sumOverMulLeft, entryResolution]
  grind
def sourceSite (w : ExteriorCuts.Wedge7) (j : Fin 4) : Fin 7 :=
  match j.val with | 0 => w.i | 1 => w.j | 2 => w.k | _ => w.m
def minor4 {C S : Type} [Lean.Grind.CommRing C] (A : S → Fin 7 → C) (row : Fin 4 → S)
    (w : ExteriorCuts.Wedge7) : C := sumOver ExteriorPauliBase.permutations fun perm =>
  let v := A (row 0) (sourceSite w perm.1.1) * A (row 1) (sourceSite w perm.1.2) *
           A (row 2) (sourceSite w perm.2.1) * A (row 3) (sourceSite w perm.2.2)
  if ExteriorPauliBase.oddPermutation perm then -v else v
def exteriorLift {C S : Type} [Lean.Grind.CommRing C] (rows : α → Fin 4 → S)
    (A : S → Fin 7 → C) (v : ExteriorCuts.Wedge7 → C) (i : α) : C :=
  sumOver ExteriorCuts.wedges fun w => minor4 A (rows i) w * v w
theorem exteriorLiftRestriction {C S T : Type} [Lean.Grind.CommRing C] (rows : α → Fin 4 → S)
    (childRows : β → Fin 4 → T) (sites : T → S) (embed : β → α)
    (coordinate : ∀ i j, rows (embed i) j = sites (childRows i j))
    (A : S → Fin 7 → C) (v : ExteriorCuts.Wedge7 → C) (i : β) :
    exteriorLift rows A v (embed i) =
      exteriorLift childRows (fun t => A (sites t)) v i := by
  unfold exteriorLift
  apply sumOverCongr; intro w
  unfold minor4
  simp only [coordinate]
structure Charts (W : Nat → Type) [∀ k, DecidableEq (W k)] (R : Type) [Lean.Grind.CommRing R] where
  coords : (k : Nat) → List (W k)
  nodup : ∀ k, (coords k).Nodup
  rows : (k : Nat) → W k → Fin 4 → Basis (k+3)
  K : (k : Nat) → W k × W k → R
  q : Nat → R
  site : (k : Nat) → HyperplaneCode (k+4) → Basis (k+3) → Basis (k+4)
  embed : (k : Nat) → HyperplaneCode (k+4) → W k → W (k+1)
  present : ∀ k H i, i ∈ coords k → embed k H i ∈ coords (k+1)
  coordinate : ∀ k H i j, rows (k+1) (embed k H i) j = site k H (rows k i j)
  caseOf : (k : Nat) → W (k+1) × W (k+1) → EntryCase (k+4)
  parentEntry : ∀ k ij, K (k+1) ij = entry (q (k+1)) (caseOf k ij)
  childEntry : ∀ k H, H ∈ hyperplanes (k+4) → ∀ ij,
    ij ∈ productIndices (coords (k+1)) (coords (k+1)) →
    embeddedKernel (coords k) (embed k H) (K k) ij = localEntry (q (k+1)) (caseOf k ij) H
theorem restrictedResolution {W : Nat → Type} [∀ k, DecidableEq (W k)]
    (charts : Charts W R) (k : Nat) (A : Basis (k+4) → Fin 7 → ComplexScalar R)
    (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    sumOver (hyperplanes (k+4)) (fun H => quadratic (charts.coords k) (charts.K k)
      (exteriorLift (charts.rows k) (fun t => A (charts.site k H t)) v)) =
    (((2^(k+2):Nat):R)-2) * quadratic (charts.coords (k+1)) (charts.K (k+1))
      (exteriorLift (charts.rows (k+1)) A v) := by
  let z := exteriorLift (charts.rows (k+1)) A v
  have sub (H) (present : H ∈ hyperplanes (k+4)) :
      quadratic (charts.coords k) (charts.K k)
        (exteriorLift (charts.rows k) (fun t => A (charts.site k H t)) v) =
      quadratic (charts.coords (k+1))
        (fun ij => localEntry (charts.q (k+1)) (charts.caseOf k ij) H) z := by
    have hl := exteriorLiftRestriction (charts.rows (k+1)) (charts.rows k)
      (charts.site k H) (charts.embed k H) (charts.coordinate k H) A v
    have hv : exteriorLift (charts.rows k) (fun t => A (charts.site k H t)) v =
        (fun x => z (charts.embed k H x)) := funext (fun x => (hl x).symm)
    rw [hv, ←coordinateCongruence (charts.coords (k+1)) (charts.coords k)
      (charts.embed k H) (charts.K k) z (charts.nodup _) (charts.present k H)]
    unfold quadratic
    apply sumCongrMember; intro ij hij
    rw [charts.childEntry k H present ij hij]
  rw [sumCongrMember _ sub,quadraticResolution]
  have eqK : charts.K (k+1) = (fun ij => entry (charts.q (k+1)) (charts.caseOf k ij)) :=
    funext (charts.parentEntry k)
  rw [eqK]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem castNonnegative (k : Nat) : 0 ≤ (k:R) := by
  induction k with
  | zero =>
    have h : ((0:Nat):R)=0 := by grind
    rw [h]; grind
  | succ k ih => rw [Lean.Grind.Semiring.natCast_succ]; grind
private theorem scalePositive (k : Nat) : (0:R) < ((2^(k+2):Nat):R)-2 := by
  have p : 4 ≤ 2^(k+2) := Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ k+2 by omega)
  have h : 2^(k+2) = (2^(k+2)-4)+4 := by omega
  have ht := congrArg (fun a : Nat => (a:R)) h
  rw [Lean.Grind.Semiring.natCast_add] at ht
  have h4 : ((4:Nat):R)=4 := by grind
  rw [h4] at ht
  have := castNonnegative (R:=R) (2^(k+2)-4)
  grind
theorem allDimensions {W : Nat → Type} [∀ k, DecidableEq (W k)]
    (charts : Charts W R)
    (base : ∀ (A : Basis 3 → Fin 7 → ComplexScalar R) (v : ExteriorCuts.Wedge7 → ComplexScalar R),
      0 ≤ quadratic (charts.coords 0) (charts.K 0) (exteriorLift (charts.rows 0) A v))
    (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R) (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    0 ≤ quadratic (charts.coords k) (charts.K k) (exteriorLift (charts.rows k) A v) := by
  induction k with
  | zero => exact base A v
  | succ k ih =>
    have s := Compression.sumOverNonnegative (hyperplanes (k+4))
      (fun H => quadratic (charts.coords k) (charts.K k)
        (exteriorLift (charts.rows k) (fun t => A (charts.site k H t)) v)) (fun H _ => ih _)
    rw [restrictedResolution] at s
    let val := quadratic (charts.coords (k+1)) (charts.K (k+1)) (exteriorLift (charts.rows (k+1)) A v)
    change 0 ≤ val
    change 0 ≤ (((2^(k+2):Nat):R)-2)*val at s
    have h := scalePositive (R:=R) k
    by_cases neg : val < 0
    · have hv : 0 < -val := by grind
      have := Lean.Grind.OrderedRing.mul_pos h hv
      grind
    · grind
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
private theorem xorAssoc (n : Nat) (a b c : Basis n) :
    xorBasis n (xorBasis n a b) c = xorBasis n a (xorBasis n b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨a,x⟩; rcases b with ⟨b,y⟩; rcases c with ⟨c,z⟩
    simp only [xorBasis,Bool.xor_assoc,ih]; rfl
theorem translateGeneratorFrame {n : Nat} (t p a b : Basis n) :
    translate t (affinePlaneFrame p a b) = affinePlaneFrame (xorBasis n t p) a b := by
  simp only [translate,affinePlaneFrame,xorAssoc]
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
private theorem permutation_onto (p : Permutation) (hp : p ∈ permutations) :
    ∀ k : Fin 4, ∃ j : Fin 4, position p j = k := by
  have all : ∀ a b c d : Fin 4, distinct ((a,b),(c,d)) = true →
      ∀ k : Fin 4, ∃ j : Fin 4, position ((a,b),(c,d)) j = k := by decide
  exact all _ _ _ _ (List.mem_filter.mp hp).2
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
private theorem simultaneous_reorder {n : Nat} (u v : Four (Basis n)) (p : Permutation)
    (hp : p ∈ permutations) :
    allowedTwirlEntry n (reorder u p) (reorder v p) = allowedTwirlEntry n u v := by
  apply Bool.eq_iff_iff.mpr
  rw [allowed_iff_translation,allowed_iff_translation,parity_reorder u p hp]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s,fun k => ?_⟩
    obtain ⟨j,e⟩ := permutation_onto p hp k
    simpa only [position_reorder,e] using hs j
  · rintro ⟨s,hs⟩
    exact ⟨s,fun k => by simpa only [position_reorder] using hs (position p k)⟩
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
theorem kernel_reorder_left {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i half : C) (hi : i^4=1)
    (hhalf : 2*half=1) (u v : Four (Basis n)) (s : Permutation) (hs : s ∈ permutations) :
    exteriorKernel i half (reorder u s) v = signed (oddPermutation s) (exteriorKernel i half u v) := by
  rw [kernel_weight _ _ hi hhalf,kernel_weight _ _ hi hhalf,← sumSigned,
    reindex (fun p => reorder p s) (perm_facts s hs).2.1 (weight (half^n) (reorder u s) v)]
  apply sum_congr_mem
  intro p hp
  unfold weight
  rw [← reorder_compose, simultaneous_reorder _ _ _ hs,
    (perm_facts p hp).2.2 s hs, Bool.xor_comm, signed_xor]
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
theorem kernel_reorder_equal_signs {C : Type} [Lean.Grind.CommRing C] {n : Nat} (i half : C) (hi : i^4=1)
    (hhalf : 2*half=1) (u v : Four (Basis n)) (s t : Permutation)
    (hs : s ∈ permutations) (ht : t ∈ permutations) (equalSigns : oddPermutation s = oddPermutation t) :
    exteriorKernel i half (reorder u s) (reorder v t) = exteriorKernel i half u v := by
  rw [kernel_reorder_left _ _ hi hhalf _ _ _ hs,kernel_reorder_right _ _ hi hhalf _ _ _ ht,equalSigns]
  cases oddPermutation t <;> simp [signed] <;> grind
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
local instance {n : Nat} : DecidableEq (Basis n) := cubeDecEq n
instance (n : Nat) : DecidableEq (Coordinate n) :=
  inferInstanceAs (DecidableEq {u : Four (Basis n) // Increasing u})
local instance {n : Nat} (u : Four (Basis n)) : Decidable (Increasing u) := by
  unfold Increasing
  infer_instance
private def increasingOnly {n : Nat} (u : Four (Basis n)) : Option (Coordinate n) :=
  if h : Increasing u then some ⟨u, h⟩ else none
def coords (n : Nat) : List (Coordinate n) :=
  (fourIndices (qubitIndices n)).filterMap increasingOnly
theorem memCoords {n : Nat} (w : Coordinate n) : w ∈ coords n := by
  apply List.mem_filterMap.mpr
  let h (a b : Basis n) :=
    pairMember (qubitIndicesComplete a) (qubitIndicesComplete b)
  refine ⟨w.val, pairMember (h w.val.1.1 w.val.1.2) (h w.val.2.1 w.val.2.2), ?_⟩
  unfold increasingOnly
  rw [dif_pos w.property]
theorem coordsNodup (n : Nat) : (coords n).Nodup := by
  unfold coords
  have two := pairsNodup (qubitIndices n) (qubitIndices n) (normalsNodup n) (normalsNodup n)
  have four : (fourIndices (qubitIndices n)).Nodup :=
    pairsNodup _ _ two two
  apply List.Pairwise.filterMap increasingOnly _ four
  intro a b distinct va hva vb hvb h
  subst vb
  unfold increasingOnly at hva hvb
  split at hva <;> split at hvb <;> try contradiction
  exact distinct (congrArg Subtype.val ((Option.some.inj hva).trans (Option.some.inj hvb).symm))
def mapFourSites {α β : Type} (f : α → β) (u : Four α) : Four β :=
  ((f u.1.1, f u.1.2), (f u.2.1, f u.2.2))
theorem mapFourPosition {α β : Type} (f : α → β) (u : Four α) (i : Fin 4) :
    position (mapFourSites f u) i = f (position u i) := by
  have possibilities : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases possibilities with rfl | rfl | rfl | rfl <;> rfl
theorem fourExt {α : Type} {u v : Four α} (pointwise : ∀ j, position u j = position v j) : u = v :=
  Prod.ext (Prod.ext (pointwise 0) (pointwise 1)) (Prod.ext (pointwise 2) (pointwise 3))
theorem coordinateExt {n : Nat} {u v : Coordinate n}
    (pointwise : ∀ j, position u.val j = position v.val j) : u = v :=
  Subtype.ext (fourExt pointwise)
def mapCoordinate {n m : Nat} (site : Basis n → Basis m)
    (increasingSite : ∀ a b, label n a < label n b → label m (site a) < label m (site b))
    (w : Coordinate n) : Coordinate m :=
  ⟨mapFourSites site w.val,
    ⟨increasingSite _ _ w.property.1, increasingSite _ _ w.property.2.1, increasingSite _ _ w.property.2.2⟩⟩
theorem mapCoordinatePosition {n m : Nat} (site : Basis n → Basis m)
    (increasingSite : ∀ a b, label n a < label n b → label m (site a) < label m (site b))
    (w : Coordinate n) (j : Fin 4) :
    position (mapCoordinate site increasingSite w).val j = site (position w.val j) :=
  mapFourPosition site w.val j
theorem mapCoordinateInjective {n m : Nat} (site : Basis n → Basis m)
    (increasingSite : ∀ a b, label n a < label n b → label m (site a) < label m (site b))
    (injectiveSite : ∀ {a b}, site a = site b → a = b) {u v : Coordinate n}
    (equal : mapCoordinate site increasingSite u = mapCoordinate site increasingSite v) : u = v := by
  apply coordinateExt
  intro j
  apply injectiveSite
  exact (mapCoordinatePosition site increasingSite u j).symm.trans
    ((congrArg (fun w : Coordinate m => position w.val j) equal).trans
      (mapCoordinatePosition site increasingSite v j))
theorem leftInverseCoordinate {n m : Nat} (site : Basis n → Basis m) (unsite : Basis m → Basis n)
    (increasingSite : ∀ a b,
      label n a < label n b ↔ label m (site a) < label m (site b))
    (w : Coordinate m) (back : ∀ j, site (unsite (position w.val j)) = position w.val j) :
    ∃ v : Coordinate n, mapCoordinate site (fun a b => (increasingSite a b).mp) v = w := by
  have sorted :
      Increasing (mapFourSites unsite w.val) := by
    have hop (i j : Fin 4)
        (increase : label m (position w.val i) < label m (position w.val j)) :
        label n (unsite (position w.val i)) < label n (unsite (position w.val j)) := by
      apply (increasingSite _ _).mpr
      rw [back i, back j]
      exact increase
    exact ⟨hop 0 1 w.property.1, hop 1 2 w.property.2.1, hop 2 3 w.property.2.2⟩
  refine ⟨⟨mapFourSites unsite w.val, sorted⟩, ?_⟩
  apply coordinateExt
  intro j
  rw [mapCoordinatePosition]
  change site (position (mapFourSites unsite w.val) j) = _
  rw [mapFourPosition, back]
section Kernels
variable {R α β : Type} [Lean.Grind.CommRing R] [DecidableEq α] [DecidableEq β]
theorem embeddedKernel_image (xs : List β) (embed : β → α)
    (injective : ∀ {x y}, embed x = embed y → x = y) (unique : xs.Nodup)
    (K : β × β → R) (i j : β) (hi : i ∈ xs) (hj : j ∈ xs) :
    embeddedKernel xs embed K (embed i, embed j) = K (i,j) := by
  unfold embeddedKernel deposit
  have term (uv : β × β) :
      (if pairMap embed uv = (embed i, embed j) then K uv else 0) =
        if (i,j) = uv then K uv else 0 := by
    by_cases matchPair : (i,j) = uv
    · subst uv
      simp [pairMap]
    · have apart : pairMap embed uv ≠ (embed i, embed j) := by
        intro same
        have left := injective (congrArg Prod.fst same)
        have right := injective (congrArg Prod.snd same)
        exact matchPair (Prod.ext left.symm right.symm)
      simp [apart, matchPair]
  rw [sumOverCongr _ term]
  exact ExteriorPauliBase.sumOnIndex _ (i,j) K (pairsNodup xs xs unique unique) (pairMember hi hj)
omit [DecidableEq β] in
theorem embeddedKernel_absent (xs : List β) (embed : β → α) (K : β × β → R) (ij : α × α)
    (absent : ∀ p : β × β, pairMap embed p ≠ ij) :
    embeddedKernel xs embed K ij = 0 := by
  unfold embeddedKernel deposit
  simp only [if_neg (absent _)]
  have zeroSum (terms : List (β × β)) : sumOver terms (fun _ => (0 : R)) = 0 := by
    induction terms with
    | nil => rfl
    | cons a rest ih =>
      change 0 + sumOver rest (fun _ => (0 : R)) = 0
      rw [ih]
      grind
  exact zeroSum _
end Kernels
section Base
open ExteriorPauliBase (Wedge wedgeIndices pointBits qubitBits tupleOf atPosition)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem baseIncreasing : ∀ w : Wedge, Increasing (pointBits (tupleOf w)) := by
  decide
def baseCoordinate (w : Wedge) : Coordinate 3 :=
  ⟨pointBits (tupleOf w), baseIncreasing w⟩
theorem baseCoordinateAt (w : Wedge) (j : Fin 4) :
    position (baseCoordinate w).val j = qubitBits (atPosition (tupleOf w) j) := by
  have possibilities : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases possibilities with rfl | rfl | rfl | rfl <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem baseCoordinatePermutation : (wedgeIndices.map baseCoordinate).Perm (coords 3) := by
  decide
theorem baseCoordinateInjective {u v : Wedge} (equal : baseCoordinate u = baseCoordinate v) : u = v := by
  have injOn {α β : Type} (xs : List α) (f : α → β) (unique : (xs.map f).Nodup)
      {a b : α} (inA : a ∈ xs) (inB : b ∈ xs) (eq : f a = f b) : a = b := by
    induction xs with
    | nil => cases inA
    | cons c xs ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
      rcases List.mem_cons.mp inA with headA | memA <;>
        rcases List.mem_cons.mp inB with headB | memB
      · exact headA.trans headB.symm
      · subst a
        exact False.elim (fresh (List.mem_map.mpr ⟨b, memB, eq.symm⟩))
      · subst b
        exact False.elim (fresh (List.mem_map.mpr ⟨a, memA, eq⟩))
      · exact ih tail memA memB
  exact injOn _ baseCoordinate (baseCoordinatePermutation.symm.nodup (coordsNodup 3))
    (by simp [wedgeIndices]) (by simp [wedgeIndices]) equal
theorem baseSums {R : Type} [Lean.Grind.CommRing R] (f : Coordinate 3 → R) :
    sumOver (coords 3) f = sumOver wedgeIndices (fun w => f (baseCoordinate w)) := by
  have byPerm {α : Type} {xs ys : List α} (perm : xs.Perm ys) (g : α → R) :
      sumOver xs g = sumOver ys g := by
    induction perm with
    | nil => rfl
    | cons a perm ih =>
      simp only [sumOver, List.map_cons, List.sum_cons] at *
      rw [ih]
    | swap a b xs =>
      simp only [sumOver, List.map_cons, List.sum_cons]
      grind
    | trans perm₁ perm₂ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [byPerm baseCoordinatePermutation.symm f]
  simp [sumOver, List.map_map, Function.comp_def]
end Base
end RankSeven.PhysicalWedges
end
section
namespace RankSeven.OrderedHyperplaneChart
open RankSeven.Pauli RankSeven.HyperplaneIncidence RankSeven.PlaneOrientation
def site : {n : Nat} → HyperplaneCode (n+1) → Basis n → Basis (n+1)
  | 0, (_,b), _ => (b,())
  | n+1, ((a,v),b), x =>
    if isZero (n+1) v then (b,x)
    else (x.1, site (v, b ^^ (a && x.1)) x.2)
def unsite : {n : Nat} → HyperplaneCode (n+1) → Basis (n+1) → Basis n
  | 0, _, _ => ()
  | n+1, ((_,v),b), (c,x) =>
    if isZero (n+1) v then x else (c, unsite (v,b) x)
private theorem unsiteOffset {n : Nat} (v : Basis (n+1)) (b t : Bool) (x : Basis (n+1)) :
    unsite (v,b) x = unsite (v,t) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨a,v⟩; rcases x with ⟨c,x⟩
    simp only [unsite]
    cases hv : isZero (n+1) v
    · exact congrArg (fun w => (c,w)) (ih v x)
    · rfl
theorem unsiteSite {n : Nat} (H : HyperplaneCode (n+1)) (x : Basis n) :
    unsite H (site H x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases H with ⟨⟨a,v⟩,b⟩; rcases x with ⟨c,x⟩
    cases hv : isZero (n+1) v
    · simp [site,unsite,hv]
      exact congrArg (fun w => (c,w)) ((unsiteOffset v b (b ^^ (a && c)) _).trans (ih _ x))
    · simp [site,unsite,hv] <;> rfl
theorem siteInjective {n : Nat} (H : HyperplaneCode (n+1)) {x y : Basis n}
    (e : site H x = site H y) : x=y := by
  simpa only [unsiteSite] using congrArg (unsite H) e
private theorem cancelBit (a b : Bool) : (a ^^ (b ^^ a)) = b := by revert a b; decide
theorem siteIn {n : Nat} (H : HyperplaneCode (n+1)) (proper : H.1 ≠ zero (n+1))
    (x : Basis n) : contains H (site H x) = true := by
  apply beq_iff_eq.mpr
  change dot (n+1) H.1 (site H x) = H.2
  induction n with
  | zero =>
    rcases H with ⟨⟨a,⟨⟩⟩,b⟩
    cases a
    · exact False.elim (proper rfl)
    · simp [site,dot]
  | succ n ih =>
    rcases H with ⟨⟨a,v⟩,b⟩; rcases x with ⟨c,x⟩
    cases hv : isZero (n+1) v
    · have ne : v ≠ zero (n+1) := by
        intro e; have := (isZero_iff _ v).mpr e; simp_all
      simp [site,hv,dot]
      have sub := ih (v,b ^^ (a && c)) ne x
      change dot (n+1) v (site (v,b ^^ (a && c)) x) = (b ^^ (a && c)) at sub
      rw [sub]; exact cancelBit _ _
    · obtain rfl := (isZero_iff _ v).mp hv
      cases a
      · exact False.elim (proper rfl)
      · simp [site,hv,dot]
        rw [dotZero (n+1) (c,x),Bool.xor_false]
theorem siteUnsite {n : Nat} (H : HyperplaneCode (n+1)) (proper : H.1 ≠ zero (n+1))
    (y : Basis (n+1)) (inside : contains H y = true) :
    site H (unsite H y) = y := by
  have e := beq_iff_eq.mp inside
  change dot (n+1) H.1 y = H.2 at e
  clear inside
  induction n with
  | zero =>
    rcases H with ⟨⟨a,⟨⟩⟩,b⟩; rcases y with ⟨c,⟨⟩⟩
    cases a
    · exact False.elim (proper rfl)
    · simp [dot] at e; subst b; rfl
  | succ n ih =>
    rcases H with ⟨⟨a,v⟩,b⟩; rcases y with ⟨c,y⟩
    cases hv : isZero (n+1) v
    · have ne : v ≠ zero (n+1) := by
        intro h; have := (isZero_iff _ v).mpr h; simp_all
      change ((a && c) ^^ dot (n+1) v y) = b at e
      have e' : dot (n+1) v y = (b ^^ (a && c)) := by
        rw [← e]; cases (a && c) <;> cases dot (n+1) v y <;> rfl
      simp [site,unsite,hv]
      rw [unsiteOffset v b (b ^^ (a && c))]
      exact congrArg (fun w => (c,w)) (ih (v,b ^^ (a && c)) ne y e')
    · obtain rfl := (isZero_iff _ v).mp hv
      cases a
      · exact False.elim (proper rfl)
      · simp [dot,dotZero] at e; subst b; simp [site,unsite,hv] <;> rfl
private theorem siteInverted {n : Nat} (H : HyperplaneCode (n+1)) (x y : Basis n) :
    inverted (n+1) (site H x) (site H y) = inverted n x y := by
  induction n with
  | zero => rcases H with ⟨v,b⟩; simp [site,inverted]
  | succ n ih =>
    rcases H with ⟨⟨a,v⟩,b⟩; rcases x with ⟨c,x⟩; rcases y with ⟨d,y⟩
    cases hv : isZero (n+1) v
    · cases e : c == d
      · have ne : c ≠ d := by simpa using e
        simp [site,hv,inverted,ne]
      · obtain rfl := beq_iff_eq.mp e
        simpa [site,hv,inverted] using ih (v,b ^^ (a && c)) x y
    · simp [site,hv,inverted] <;> rfl
theorem siteLtIff {n : Nat} (H : HyperplaneCode (n+1)) (x y : Basis n) :
    label (n+1) (site H x) < label (n+1) (site H y) ↔ label n x < label n y := by
  rw [←inverted_iff,←inverted_iff,siteInverted]
private theorem offsetBit (a b c s t : Bool) :
    (s != (t != (a && (b ^^ c)))) = ((s ^^ (a && b)) ^^ (t ^^ (a && c))) := by
  revert a b c s t; decide
theorem siteXorOffsets {n : Nat} (v : Basis (n+1)) (s t : Bool) (x y : Basis n) :
    site (v,s ^^ t) (xorBasis n x y) =
      xorBasis (n+1) (site (v,s) x) (site (v,t) y) := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨a,v⟩; rcases x with ⟨b,x⟩; rcases y with ⟨c,y⟩
    cases hv : isZero (n+1) v
    · simp [site,hv,xorBasis]
      rw [offsetBit]
      exact congrArg (fun w : Basis (n+1) => (b ^^ c,w))
        (ih v (s ^^ (a && b)) (t ^^ (a && c)) x y)
    · simp [site,hv,xorBasis] <;> rfl
def direction {n : Nat} (H : HyperplaneCode (n+1)) (x : Basis n) : Basis (n+1) :=
  site (H.1,false) x
theorem siteDifference {n : Nat} (H : HyperplaneCode (n+1)) (x y : Basis n) :
    xorBasis (n+1) (site H x) (site H y) = direction H (xorBasis n x y) := by
  rcases H with ⟨v,b⟩
  simpa [direction] using (siteXorOffsets v b b x y).symm
theorem directionEqIff {n : Nat} (H : HyperplaneCode (n+1)) (x y : Basis n) :
    direction H x = direction H y ↔ x=y :=
  ⟨siteInjective (H.1,false),congrArg (direction H)⟩
private theorem xorSelf (n : Nat) (x : Basis n) : xorBasis n x x = zero n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨b,x⟩; simp [xorBasis,zero,ih] <;> rfl
theorem directionZero {n : Nat} (H : HyperplaneCode (n+1)) :
    direction H (zero n) = zero (n+1) := by
  have e := siteDifference H (zero n) (zero n)
  simpa only [xorSelf] using e.symm
def siteFour {n : Nat} (H : HyperplaneCode (n+1)) (u : Four (Basis n)) :
    Four (Basis (n+1)) :=
  ((site H u.1.1,site H u.1.2),(site H u.2.1,site H u.2.2))
theorem siteVectorParity {n : Nat} (H : HyperplaneCode (n+1)) (u : Four (Basis n)) :
    GenericExteriorKernel.parity (siteFour H u) =
      direction H (GenericExteriorKernel.parity u) := by
  simp only [GenericExteriorKernel.parity,siteFour,siteDifference]
  exact (siteXorOffsets H.1 false false _ _).symm
theorem siteSameShiftIff {n : Nat} (H : HyperplaneCode (n+1)) (u v : Four (Basis n)) :
    GenericExteriorKernel.sameShift (siteFour H u) (siteFour H v) ↔
      GenericExteriorKernel.sameShift u v := by
  simp only [GenericExteriorKernel.sameShift,siteFour,siteDifference,directionEqIff]
theorem siteAllowed {n : Nat} (H : HyperplaneCode (n+1)) (u v : Four (Basis n)) :
    allowedTwirlEntry (n+1) (siteFour H u) (siteFour H v) = allowedTwirlEntry n u v := by
  have eq : allowedTwirlEntry (n+1) (siteFour H u) (siteFour H v) = true ↔
      allowedTwirlEntry n u v = true := by
    rw [GenericExteriorKernel.allowed_iff_parity_shift,GenericExteriorKernel.allowed_iff_parity_shift,
      siteSameShiftIff,siteVectorParity,←directionZero H,directionEqIff]
  cases p : allowedTwirlEntry (n+1) (siteFour H u) (siteFour H v) <;>
    cases q : allowedTwirlEntry n u v <;> simp_all
theorem siteReorder {n : Nat} (H : HyperplaneCode (n+1)) (u : Four (Basis n))
    (p : ExteriorPauliBase.Permutation) :
    GenericExteriorKernel.reorder (siteFour H u) p = siteFour H (GenericExteriorKernel.reorder u p) := by
  have pos (j : Fin 4) : GenericExteriorKernel.position (siteFour H u) j =
      site H (GenericExteriorKernel.position u j) := by
    rcases j with ⟨j,h⟩
    cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => cases j <;> rfl
  simp only [GenericExteriorKernel.reorder,siteFour] at pos ⊢
  simp only [pos]
theorem siteSupportedPair {n : Nat} (H : HyperplaneCode (n+1)) (u v : Four (Basis n)) :
    GenericExteriorKernel.supportedPair (siteFour H u) (siteFour H v) =
      GenericExteriorKernel.supportedPair u v := by
  simp only [GenericExteriorKernel.supportedPair,siteReorder,siteAllowed]
end RankSeven.OrderedHyperplaneChart
end

section
namespace RankSeven.PhysicalChartRestriction
open Lean.Grind Pauli HyperplaneIncidence HyperplaneInduction
open GenericExteriorKernel (position supportedPair)
open OrderedHyperplaneChart (site unsite siteIn siteUnsite siteLtIff siteInjective siteSupportedPair siteFour)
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
def defect {n : Nat} {R : Type} [Lean.Grind.CommRing R] (q : R) (uv : Coordinate n × Coordinate n) : R :=
  (if uv.1 = uv.2 then q else 0) -
    (if supportedPair uv.1.val uv.2.val then q else 0)
def embed {n : Nat} (H : HyperplaneCode (n+1)) : Coordinate n → Coordinate (n+1) :=
  mapCoordinate (site H) (fun a b => (siteLtIff H a b).mpr)
theorem embedPosition {n : Nat} (H : HyperplaneCode (n+1)) (w : Coordinate n) (j : Fin 4) :
    position (embed H w).val j = site H (position w.val j) :=
  mapCoordinatePosition _ _ w j
theorem embedInjective {n : Nat} (H : HyperplaneCode (n+1)) {u v : Coordinate n}
    (same : embed H u = embed H v) : u = v :=
  mapCoordinateInjective _ _ (siteInjective H) same
def inside {n : Nat} (H : HyperplaneCode n) (w : Coordinate n) : Prop :=
  ∀ j : Fin 4, contains H (position w.val j) = true
theorem embedInside {n : Nat} (H : HyperplaneCode (n+1)) (proper : H.1 ≠ zero (n+1)) (w : Coordinate n) :
    inside H (embed H w) := by
  intro j
  rw [embedPosition]
  exact siteIn H proper _
theorem insideHasPreimage {n : Nat} (H : HyperplaneCode (n+1))
    (proper : H.1 ≠ zero (n+1)) (w : Coordinate (n+1)) (h : inside H w) :
    ∃ v, embed H v = w :=
  leftInverseCoordinate (site H) (unsite H) (fun a b => (siteLtIff H a b).symm)
    w (fun j => siteUnsite H proper _ (h j))
theorem defectEmbedded {n : Nat} {R : Type} [Lean.Grind.CommRing R] (q : R)
    (H : HyperplaneCode (n+1)) (u v : Coordinate n) :
    defect q (embed H u, embed H v) = defect q (u,v) := by
  have hs : supportedPair (embed H u).val (embed H v).val = supportedPair u.val v.val :=
    siteSupportedPair H u.val v.val
  simp only [defect, hs]
  by_cases same : u=v
  · subst v
    simp
  · have different : embed H u ≠ embed H v := fun h => same (embedInjective H h)
    rw [if_neg different, if_neg same]
theorem properOfMem {n : Nat} (H : HyperplaneCode n) (mem : H ∈ hyperplanes n) :
    H.1 ≠ zero n := by
  unfold hyperplanes at mem
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨a, valid, rfl⟩ := List.mem_map.mp left
    have hv := (List.mem_filter.mp valid).2
    intro zeroEq
    change a = zero n at zeroEq
    have hz := (isZero_iff n a).mpr zeroEq
    simp [hz] at hv
  · obtain ⟨a, valid, rfl⟩ := List.mem_map.mp right
    have hv := (List.mem_filter.mp valid).2
    intro zeroEq
    change a = zero n at zeroEq
    have hz := (isZero_iff n a).mpr zeroEq
    simp [hz] at hv
theorem actualChildEntry {n : Nat} {R : Type} [Lean.Grind.CommRing R] (q : R)
    (H : HyperplaneCode (n+1)) (proper : H.1 ≠ zero (n+1))
    (u v : Coordinate (n+1)) [Decidable (inside H u ∧ inside H v)] :
    embeddedKernel (coords n) (embed H) (defect q) (u,v) =
      if inside H u ∧ inside H v then defect q (u,v) else 0 := by
  by_cases insideBoth : inside H u ∧ inside H v
  · rw [if_pos insideBoth]
    obtain ⟨a, ha⟩ := insideHasPreimage H proper u insideBoth.1
    obtain ⟨b, hb⟩ := insideHasPreimage H proper v insideBoth.2
    rw [← ha, ← hb, embeddedKernel_image (coords n) (embed H) (embedInjective H) (coordsNodup n)
      _ a b (memCoords a) (memCoords b), defectEmbedded]
  · rw [if_neg insideBoth]
    apply embeddedKernel_absent
    intro uv eq
    have first : embed H uv.1 = u := congrArg Prod.fst eq
    have second : embed H uv.2 = v := congrArg Prod.snd eq
    exact insideBoth ⟨first ▸ embedInside H proper uv.1, second ▸ embedInside H proper uv.2⟩
end RankSeven.PhysicalChartRestriction
end
section
namespace RankSeven.PhysicalExteriorSupport
open Lean.Grind RankSeven.Pauli RankSeven.HyperplaneIncidence RankSeven.HyperplaneResolution
open RankSeven.HyperplaneInduction RankSeven.GenericExteriorKernel RankSeven.ExteriorPauliBase
open PlaneOrientation (Increasing)
private theorem fourCases : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
private theorem xorSelf {n : Nat} (x : Basis n) : xorBasis n x x = zero n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorBasis,zero,ih]; rfl
private theorem xorZero {n : Nat} (x : Basis n) : xorBasis n x (zero n) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => simp [xorBasis,zero,ih]; rfl
private theorem xorComm {n : Nat} (a b : Basis n) : xorBasis n a b = xorBasis n b a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorBasis,Bool.xor_comm a.1 b.1,ih a.2 b.2]; rfl
private theorem xorEqZero {n : Nat} (x y : Basis n) : xorBasis n x y = zero n ↔ x=y := by
  constructor
  · intro h
    have e := congrArg (xorBasis n x) h
    simpa only [xorCancelLeft,xorZero] using e.symm
  · rintro rfl; exact xorSelf _
def sites {α : Type} (v : Four α) : List α := [v.1.1,v.1.2,v.2.1,v.2.2]
private theorem sites_reorder {α : Type} (v : Four α) (p : Permutation) (hp : p∈permutations) :
    (sites (reorder v p)).Perm (sites v) := by
  have t : permutations.all (fun p => decide ((sites p).Perm ([0,1,2,3] : List (Fin 4)))) = true := by decide
  exact (_root_.of_decide_eq_true (List.all_eq_true.mp t p hp)).map (position v)
private theorem sorted_unique {n : Nat} (u v : Four (Basis n)) (ordU : Increasing u) (ordV : Increasing v)
    (h : (sites u).Perm (sites v)) : u=v := by
  let r (x y : Basis n) := PlaneOrientation.label n x < PlaneOrientation.label n y
  have sorted (w : Four (Basis n)) (ord : Increasing w) : (sites w).Pairwise r := by
    obtain ⟨a,b,c⟩ := ord
    simp [sites,r,List.pairwise_cons]; omega
  have eq := List.Perm.eq_of_pairwise (le:=r) (fun _ _ _ _ hab hba => by unfold r at *; omega)
    (sorted u ordU) (sorted v ordV) h
  rcases u with ⟨⟨u₀,u₁⟩,u₂,u₃⟩
  rcases v with ⟨⟨v₀,v₁⟩,v₂,v₃⟩
  simp only [sites,List.cons.injEq] at eq
  grind
def inside {n : Nat} (H : HyperplaneCode n) (u : Four (Basis n)) : Bool :=
  (sites u).all (contains H)
private theorem inside_reorder {n : Nat} (H : HyperplaneCode n) (v : Four (Basis n))
    (p : Permutation) (hp : p∈permutations) : inside H (reorder v p) = inside H v := by
  have mem (a : Basis n) : a ∈ sites (reorder v p) ↔ a ∈ sites v := (sites_reorder v p hp).mem_iff
  unfold inside
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro h a ha
  · exact h a ((mem a).mpr ha)
  · exact h a ((mem a).mp ha)
private theorem inside_frame {n : Nat} (H : HyperplaneCode n) (x a b : Basis n) :
    inside H (affinePlaneFrame x a b) = true ↔ hasPlane H x a b := by
  simp [inside,sites,affinePlaneFrame,hasPlane,Bool.and_eq_true]
theorem supported_witness {n : Nat} (u v : Four (Basis n)) (h : supportedPair u v=true) :
    ∃ p∈permutations, ∃ t : Basis n,
      parity u = zero n ∧ reorder v p = PlaneOrientation.translate t u := by
  obtain ⟨p,hp,he⟩ := List.any_eq_true.mp h
  obtain ⟨plane,t,aligned⟩ := (allowed_iff_translation _ _).mp he
  exact ⟨p,hp,t,plane,Prod.ext (Prod.ext (aligned 0) (aligned 1)) (Prod.ext (aligned 2) (aligned 3))⟩
theorem supported_diagonal {n : Nat} (u : Four (Basis n)) :
    supportedPair u u = true ↔ parity u = zero n := by
  constructor
  · intro h
    obtain ⟨_,_,_,plane,_⟩ := supported_witness u u h
    exact plane
  · intro h
    have ident : ((0,1),(2,3)) ∈ permutations := by decide
    apply List.any_eq_true.mpr
    refine ⟨_,ident,(allowed_iff_translation _ _).mpr ⟨h,zero n,?_⟩⟩
    intro i
    rw [xorComm,xorZero]; rfl
private theorem point_ext {α : Type} {u v : Four α} (h : ∀ j, position u j = position v j) : u=v :=
  Prod.ext (Prod.ext (h 0) (h 1)) (Prod.ext (h 2) (h 3))
private theorem position_trans {n : Nat} (u : Four (Basis n)) (t : Basis n) (k : Fin 4) :
    position (PlaneOrientation.translate t u) k = xorBasis n t (position u k) := by
  rcases fourCases k with h|h|h|h <;> subst k <;> rfl
private theorem repeatedXor {n : Nat} (p y z : Basis n) :
    xorBasis n (xorBasis n p y) (xorBasis n p z) = xorBasis n y z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bit : ∀ a b c : Bool, ((a^^b)^^(a^^c))=(b^^c) := by decide
    simp only [xorBasis,bit,ih p.2 y.2 z.2]; rfl
private theorem span_translate_perm {n : Nat} (p a b t : Basis n)
    (ht : t = zero n ∨ t=a ∨ t=b ∨ t=xorBasis n a b) :
    (sites (PlaneOrientation.translate t (affinePlaneFrame p a b))).Perm (sites (affinePlaneFrame p a b)) := by
  have coords : ∃ j, t = planePoint n (zero n) a b j := by
    have za : xorBasis n (zero n) a = a := (xorComm _ _).trans (xorZero _)
    have zb : xorBasis n (zero n) b = b := (xorComm _ _).trans (xorZero _)
    rcases ht with h|h|h|h <;> rw [h]
    · exact ⟨0,position_planeFrame (zero n) a b 0⟩
    · exact ⟨1,za.symm.trans (position_planeFrame (zero n) a b 1)⟩
    · exact ⟨2,zb.symm.trans (position_planeFrame (zero n) a b 2)⟩
    · exact ⟨3,(congrArg (fun x => xorBasis n x b) za.symm).trans (position_planeFrame (zero n) a b 3)⟩
  obtain ⟨j,hj⟩ := coords
  have shift_mem : ∀ j : Fin 4, shiftPermutation j ∈ permutations := by decide
  have pi : ∀ i j : Fin 4, position (shiftPermutation j) i = indexXor j i := by decide
  have eq : PlaneOrientation.translate t (affinePlaneFrame p a b) = reorder (affinePlaneFrame p a b) (shiftPermutation j) := by
    apply point_ext
    intro k
    rw [position_trans,position_reorder,pi,position_planeFrame,position_planeFrame,hj,
      planePoint_difference,xorComm (zero n),xorZero]
  rw [eq]; exact sites_reorder _ _ (shift_mem j)
private theorem site_separations {n : Nat} (u : Four (Basis n)) (ord : Increasing u) :
    u.1.1≠u.1.2 ∧ u.1.1≠u.2.1 ∧ u.1.1≠u.2.2 ∧ u.1.2≠u.2.1 ∧ u.1.2≠u.2.2 ∧ u.2.1≠u.2.2 := by
  obtain ⟨a,b,c⟩ := ord
  constructor
  · intro h; rw [h] at a; omega
  constructor
  · intro h; rw [h] at a; omega
  constructor
  · intro h; rw [h] at a; omega
  constructor
  · intro h; rw [h] at b; omega
  constructor
  · intro h; rw [h] at b; omega
  · intro h; rw [h] at c; omega
structure ParallelData {n : Nat} (u v : Four (Basis n)) where
  a : Basis n
  b : Basis n
  d : Basis n
  perm : Permutation
  perm_mem : perm ∈ permutations
  row : u=affinePlaneFrame u.1.1 a b
  col : reorder v perm=affinePlaneFrame (xorBasis n u.1.1 d) a b
  ha : a≠zero n
  hb : b≠zero n
  hab : a≠b
  hd : d≠zero n
  hda : d≠a
  hdb : d≠b
  hdab : d≠xorBasis n a b
theorem supported_offdiag {n : Nat} (u v : Four (Basis n)) (ordU : Increasing u) (ordV : Increasing v)
    (ne : u≠v) (yes : supportedPair u v=true) : Nonempty (ParallelData u v) := by
  obtain ⟨perm,hperm,d,hpar,aligned⟩ := supported_witness u v yes
  let p := u.1.1
  let a := xorBasis n p u.1.2
  let b := xorBasis n p u.2.1
  have row : u=affinePlaneFrame p a b := parity_zero_frame _ hpar
  have col : reorder v perm=affinePlaneFrame (xorBasis n p d) a b := by
    calc
      _ = PlaneOrientation.translate d (affinePlaneFrame p a b) := aligned.trans (congrArg (PlaneOrientation.translate d) row)
      _ = _ := by rw [PlaneOrientation.translateGeneratorFrame,xorComm d p]
  obtain ⟨e₁,e₂,_,e₄,_,_⟩ := site_separations u ordU
  have ha : a≠zero n := fun h => e₁ ((xorEqZero _ _).mp h)
  have hb : b≠zero n := fun h => e₂ ((xorEqZero _ _).mp h)
  have hab : a≠b := by
    intro h
    have e := congrArg (xorBasis n p) h
    change xorBasis n p (xorBasis n p u.1.2)=xorBasis n p (xorBasis n p u.2.1) at e
    rw [xorCancelLeft,xorCancelLeft] at e; contradiction
  have outside : ¬ (d=zero n ∨ d=a ∨ d=b ∨ d=xorBasis n a b) := by
    intro h
    have permuted := span_translate_perm p a b d h
    rw [←row] at permuted
    rw [←aligned] at permuted
    have both : (sites v).Perm (sites u) :=
      (sites_reorder v perm hperm).symm.trans permuted
    exact ne (sorted_unique _ _ ordU ordV both.symm)
  exact ⟨⟨a,b,d,perm,hperm,row,col,ha,hb,hab,
    fun h => outside (.inl h),fun h => outside (.inr (.inl h)),
    fun h => outside (.inr (.inr (.inl h))),fun h => outside (.inr (.inr (.inr h)))⟩⟩
private def cubeEq : (n : Nat) → DecidableEq (Basis n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    letI : DecidableEq (Basis n) := cubeEq n
    inferInstanceAs (DecidableEq (Bool × Basis n))
local instance {n : Nat} : DecidableEq (Basis n) := cubeEq n
def coefficient {R : Type} [Lean.Grind.CommRing R] {n : Nat} (q : R) (u v : Four (Basis n)) : R :=
  (if u=v then q else 0) - (if supportedPair u v then q else 0)
private def nonplaneCase {n : Nat} (u : Four (Basis n)) (ord : Increasing u)
    (unsupported : supportedPair u u ≠ true) : EntryCase n :=
  let h := site_separations u ord
  .nonplane u.1.1 u.1.2 u.2.1 u.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 (by
    rw [repeatedXor]
    change isZero n (parity u)=false
    cases e : isZero n (parity u)
    · rfl
    · exact False.elim (unsupported ((supported_diagonal _).mpr ((isZero_iff _ _).mp e))))
private def parallelCase {n : Nat} {u v : Four (Basis n)} (d : ParallelData u v) : EntryCase n :=
  .parallel u.1.1 d.a d.b d.d d.ha d.hb d.hab d.hd d.hda d.hdb d.hdab
noncomputable def pairCase {n : Nat} (u v : Four (Basis n)) (ou : Increasing u) (ov : Increasing v) :
    EntryCase n :=
  if eq : u=v then
    if h : supportedPair u u=true then .silent else nonplaneCase u ou h
  else if h : supportedPair u v=true then
    parallelCase (Classical.choice (supported_offdiag u v ou ov eq h))
  else .silent
theorem parentEntry {R : Type} [Lean.Grind.CommRing R] {n : Nat} (q : R) (u v : Four (Basis n))
    (ou : Increasing u) (ov : Increasing v) : coefficient q u v = HyperplaneInduction.entry q (pairCase u v ou ov) := by
  by_cases e : u=v
  · subst v
    cases h : supportedPair u u <;> simp [h,pairCase,coefficient,HyperplaneInduction.entry,nonplaneCase] <;> grind
  · cases h : supportedPair u v <;> simp [e,h,pairCase,coefficient,HyperplaneInduction.entry,parallelCase] <;> grind
def commonHyperplanes {n : Nat} (u v : Four (Basis n)) : List (HyperplaneCode n) :=
  let code (z : Basis n) := (z,dot n z u.1.1)
  ((qubitIndices n).filter (fun z => !isZero n z && inside (code z) u && inside (code z) v)).map code
private theorem validNormal {n : Nat} (z : Basis n) : (!isZero n z) = true ↔ z≠zero n := by
  cases h : isZero n z
  · simp only [Bool.not_false, true_iff]
    intro e
    have := (isZero_iff _ _).mpr e
    simp_all
  · have eq := (isZero_iff _ _).mp h
    simp [eq]
theorem commonHyperplanes_mem {n : Nat} (u v : Four (Basis n)) (H : HyperplaneCode n) :
    H∈commonHyperplanes u v ↔ H.1≠zero n ∧ inside H u=true ∧ inside H v=true := by
  unfold commonHyperplanes
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := List.mem_map.mp h
    subst H
    have := (List.mem_filter.mp hz).2
    simp only [Bool.and_eq_true,validNormal] at this
    exact ⟨this.1.1,this.1.2,this.2⟩
  · rintro ⟨hn,hu,hv⟩
    have first : contains H u.1.1=true := List.all_eq_true.mp hu _ (by simp [sites])
    have he : (H.1,dot n H.1 u.1.1) = H := Prod.ext rfl (beq_iff_eq.mp first)
    apply List.mem_map.mpr
    refine ⟨H.1,List.mem_filter.mpr ⟨qubitIndicesComplete _,?_⟩,he⟩
    simp only [he,hu,hv,(validNormal _).mpr hn,Bool.and_self]
private theorem support_as_list {n r : Nat} (u v : Four (Basis n)) (rows : Rows n r)
    (h : ∀ H, H∈hyperplanesThrough rows u.1.1 ↔ H.1≠zero n ∧ inside H u=true ∧ inside H v=true) :
    hyperplanesThrough rows u.1.1 = commonHyperplanes u v := by
  unfold hyperplanesThrough commonHyperplanes
  apply congrArg (List.map _)
  apply List.filter_congr
  intro z hz
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,validNormal]
  let H : HyperplaneCode n := (z,dot n z u.1.1)
  have hm : H∈hyperplanesThrough rows u.1.1 ↔ allowedNormal rows z = true := by
    constructor
    · intro he
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp he
      have yz : y=z := congrArg Prod.fst eq
      exact yz ▸ (List.mem_filter.mp hy).2
    · intro he
      exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,he⟩,rfl⟩
  have spec := hm.symm.trans (h H)
  change allowedNormal rows z=true ↔ (_ ∧ inside H u = true) ∧ inside H v = true
  exact spec.trans (and_assoc.symm)
private theorem nonplane_support {n : Nat} (u : Four (Basis n)) (ou : Increasing u)
    (h : supportedPair u u≠true) : support (nonplaneCase u ou h)=commonHyperplanes u u := by
  apply support_as_list
  intro H
  change H ∈ fourPointHyperplanes u.1.1 u.1.2 u.2.1 u.2.2 ↔ _
  rw [memFourPointHyperplanes]
  simp only [inside,sites,List.all_cons,List.all_nil,Bool.and_eq_true]
  grind only
private theorem parallel_support {n : Nat} {u v : Four (Basis n)} (d : ParallelData u v) :
    support (parallelCase d)=commonHyperplanes u v := by
  apply support_as_list
  intro H
  have hu : inside H u = true ↔ hasPlane H u.1.1 d.a d.b :=
    (congrArg (inside H) d.row ▸ inside_frame H u.1.1 d.a d.b)
  have hvc : inside H v = inside H (affinePlaneFrame (xorBasis n u.1.1 d.d) d.a d.b) :=
    (inside_reorder H _ _ d.perm_mem).symm.trans (congrArg (inside H) d.col)
  have hv := inside_frame H (xorBasis n u.1.1 d.d) d.a d.b
  change H ∈ jointSupport u.1.1 d.a d.b d.d ↔ _
  rw [memJointSupport,hu,hvc,hv]
theorem support_list {n : Nat} (u v : Four (Basis n)) (ou : Increasing u) (ov : Increasing v)
    (active : pairCase u v ou ov≠.silent) : support (pairCase u v ou ov) = commonHyperplanes u v := by
  by_cases h : u=v
  · subst v
    by_cases yes : supportedPair u u = true
    · simp [pairCase,yes] at active
    · simpa [pairCase,yes] using nonplane_support u ou yes
  · by_cases yes : supportedPair u v=true
    · simpa [pairCase,h,yes] using parallel_support (Classical.choice (supported_offdiag u v ou ov h yes))
    · simp [pairCase,h,yes] at active
private theorem supportNodup {n : Nat} (c : EntryCase n) : (support c).Nodup := by
  cases c with
  | silent => exact List.Pairwise.nil
  | nonplane p x y z _ _ _ _ _ _ _ => exact HyperplaneIncidence.hyperplanesNodup _ _
  | parallel p a b d _ _ _ _ _ _ _ => exact jointSupportNodup _ _ _ _
private theorem absent {R α : Type} [Lean.Grind.CommRing R] [DecidableEq α] (xs : List α) (x : α) (q : R)
    (missing : x ∉ xs) : sumOver xs (fun j => if j=x then q else 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    have ne : a≠x := fun e => missing (e ▸ List.mem_cons_self)
    have nt : x∉tail := fun h => missing (List.mem_cons_of_mem a h)
    change (if a=x then q else 0) + sumOver tail _ = 0
    rw [if_neg ne,ih nt]
    grind
theorem localEntry_formula {R : Type} [Lean.Grind.CommRing R] {n : Nat} (q : R) (u v : Four (Basis n))
    (ou : Increasing u) (ov : Increasing v) (H : HyperplaneCode n) (proper : H.1≠zero n) :
    localEntry q (pairCase u v ou ov) H =
      if inside H u && inside H v then coefficient (2*q) u v else 0 := by
  rw [parentEntry (2*q) u v ou ov]
  by_cases silent : pairCase u v ou ov = .silent
  · rw [silent]
    simp only [localEntry,deposit,support,HyperplaneInduction.entry,sumOver,List.map_nil,List.sum_nil,ite_self]
  have membership : H∈support (pairCase u v ou ov) ↔ (inside H u && inside H v)=true := by
    rw [support_list u v ou ov silent,commonHyperplanes_mem,Bool.and_eq_true]
    simp [proper]
  unfold localEntry deposit
  simp only [id_eq]
  by_cases contained : (inside H u && inside H v)=true
  · simp only [contained,ite_true]
    have ev := sumOnIndex (support (pairCase u v ou ov)) H
      (fun _ => HyperplaneInduction.entry (2*q) (pairCase u v ou ov))
      (supportNodup _) (membership.mpr contained)
    calc
      _ = sumOver (support (pairCase u v ou ov)) (fun j =>
            if H=j then HyperplaneInduction.entry (2*q) (pairCase u v ou ov) else 0) := by
        apply sumOverCongr; intro j
        by_cases eq : H=j
        · subst j; simp
        · simp [eq,Ne.symm eq]
      _ = _ := ev
  · simp only [contained]
    exact absent _ _ _ (fun h => contained (membership.mp h))
end RankSeven.PhysicalExteriorSupport
end
section
namespace RankSeven
open Lean.Grind Pauli
variable {C α : Type} [Lean.Grind.CommRing C]
private theorem sumOverCongrMem (xs : List α) {f g : α → C}
    (entries : ∀ x ∈ xs, f x = g x) : sumOver xs f = sumOver xs g := by
  unfold sumOver
  rw [List.map_congr_left entries]
private theorem sumOfZeros (xs : List α) : sumOver xs (fun _ => (0 : C)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change 0 + sumOver xs (fun _ => (0 : C)) = 0
    rw [ih]
    grind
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
theorem shortRowsHaveKernel [DecidableEq α]
    (oneNonzero : (1 : C) ≠ 0)
    (mulNonzero : ∀ a b : C, a ≠ 0 → b ≠ 0 → a * b ≠ 0)
    (rows : List (α → C)) (cols : List α)
    (distinct : cols.Nodup) (short : rows.length < cols.length) :
    ∃ x : α → C, (∃ i ∈ cols, x i ≠ 0) ∧
      ∀ r ∈ rows, sumOver cols (fun i => r i * x i) = 0 := by
  suffices all : ∀ n : Nat, ∀ (rows : List (α → C)) (cols : List α),
      rows.length = n → cols.Nodup → rows.length < cols.length →
      ∃ x : α → C, (∃ i ∈ cols, x i ≠ 0) ∧
        ∀ r ∈ rows, sumOver cols (fun i => r i * x i) = 0 by
    exact all rows.length rows cols rfl distinct short
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro rows cols lengthEq distinct short
    cases rows with
    | nil =>
      cases cols with
      | nil => exact False.elim (by simp at short)
      | cons i cols =>
        refine ⟨fun _ => 1, ⟨i, List.mem_cons_self, oneNonzero⟩, ?_⟩
        intro _ member
        cases member
    | cons first rows =>
      by_cases nonzero : ∃ p ∈ cols, first p ≠ 0
      · obtain ⟨pivot, inCols, pivotNonzero⟩ := nonzero
        let free := deleteColumn cols pivot
        let eliminate (r : α → C) (i : α) := first pivot * r i - r pivot * first i
        have smaller : (rows.map eliminate).length < free.length := by
          have size := (columnSplit cols pivot first distinct inCols).1
          change free.length + 1 = cols.length at size
          simp only [List.length_map]
          simp only [List.length_cons] at short
          omega
        have freeDistinct : free.Nodup := List.Pairwise.filter _ distinct
        obtain ⟨y, ⟨j, freeJ, yNonzero⟩, solvesFree⟩ :=
          ih (rows.map eliminate).length (by rw [← lengthEq, List.length_map, List.length_cons]; omega)
            (rows.map eliminate) free rfl freeDistinct smaller
        let head := sumOver free (fun i => first i * y i)
        let x (i : α) := if i = pivot then -head else first pivot * y i
        have someNonzero : ∃ i ∈ cols, x i ≠ 0 := by
          have jData := deleteColumn_mem.mp freeJ
          refine ⟨j, jData.1, ?_⟩
          unfold x
          rw [if_neg jData.2]
          exact mulNonzero _ _ pivotNonzero yNonzero
        refine ⟨x, someNonzero, ?_⟩
        intro r inRows
        have restSum (r : α → C) :
            sumOver free (fun i => r i * x i) = first pivot * sumOver free (fun i => r i * y i) := by
          rw [sumOverMulLeft]
          apply sumOverCongrMem
          intro i member
          have nei := (deleteColumn_mem.mp member).2
          unfold x
          rw [if_neg nei]
          grind
        rw [(columnSplit cols pivot (fun i => r i * x i) distinct inCols).2, restSum]
        change r pivot * x pivot + first pivot * sumOver free (fun i => r i * y i) = 0
        rcases List.mem_cons.mp inRows with rfl | inTail
        · unfold x
          rw [if_pos rfl]
          grind
        · have eliminated := solvesFree (eliminate r) (List.mem_map.mpr ⟨r, inTail, rfl⟩)
          have combine :
              sumOver free (fun i => eliminate r i * y i) =
                first pivot * sumOver free (fun i => r i * y i) - r pivot * head := by
            change _ = _ - r pivot * sumOver free (fun i => first i * y i)
            rw [sumOverMulLeft, sumOverMulLeft, ← Compression.sumOverSub]
            apply sumOverCongr
            intro i
            unfold eliminate
            grind
          rw [combine] at eliminated
          unfold x
          rw [if_pos rfl]
          grind
      · have tailShort : rows.length < cols.length := by simp only [List.length_cons] at short; omega
        have fewer : rows.length < n := by rw [← lengthEq, List.length_cons]; omega
        obtain ⟨x, witness, solves⟩ := ih rows.length fewer rows cols rfl distinct tailShort
        refine ⟨x, witness, ?_⟩
        intro r member
        rcases List.mem_cons.mp member with eq | inTail
        · subst r
          have vanish : ∀ i ∈ cols, first i * x i = 0 := by
            intro i member
            have zero : first i = 0 := Classical.byContradiction (fun h => nonzero ⟨i, member, h⟩)
            rw [zero]
            grind
          rw [sumOverCongrMem cols vanish, sumOfZeros]
        · exact solves r inTail
theorem sevenRowsHaveHole (oneNonzero : (1 : C) ≠ 0)
    (mulNonzero : ∀ a b : C, a ≠ 0 → b ≠ 0 → a * b ≠ 0)
    (rows : List (ExteriorOccupation.Point → C)) (rankBound : rows.length ≤ 7) :
    ∃ hole : ExteriorOccupation.Point → C, (∃ i, hole i ≠ 0) ∧
      ∀ row ∈ rows, ExteriorOperators.pairing hole row = 0 := by
  have short : rows.length < ExteriorOccupation.points.length := by
    simp [ExteriorOccupation.points]
    omega
  obtain ⟨hole, ⟨i, _, hi⟩, vanishes⟩ :=
    shortRowsHaveKernel oneNonzero mulNonzero rows ExteriorOccupation.points
      (List.nodup_finRange _) short
  refine ⟨hole, ⟨i, hi⟩, ?_⟩
  intro row present
  rw [ExteriorOperators.pairing, sumOverCongr _ (fun i => Lean.Grind.CommSemiring.mul_comm (hole i) (row i))]
  exact vanishes row present
end RankSeven
end
section
namespace RankSeven.ComplexExterior
open Lean.Grind Pauli ExteriorOccupation ExteriorOperators ExteriorPauliBase
open ComplexScalar (star ofReal normSq)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
private theorem starSub (a b : ComplexScalar R) : star (a-b) = star a-star b := by
  apply ComplexScalar.ext <;> simp <;> grind
private theorem ofRealMul (a b : R) : ofReal (a*b) = ofReal a * ofReal b := by
  apply ComplexScalar.ext <;> simp <;> grind
private theorem ofRealSum {α : Type} (xs : List α) (f : α → R) :
    ofReal (sumOver xs f) = sumOver xs (fun i => ofReal (f i)) := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    change ofReal (f i + sumOver rest f) = ofReal (f i) + sumOver rest (fun i => ofReal (f i))
    rw [← ih]
    apply ComplexScalar.ext <;> simp <;> grind
def holeMass (x : Point → ComplexScalar R) : R :=
  sumOver points (fun i => normSq (x i))
theorem holePairing_eq_real_mass (x : Point → ComplexScalar R) :
    ExteriorOperators.pairing x (fun i => star (x i)) = ofReal (holeMass x) := by
  unfold ExteriorOperators.pairing holeMass
  rw [ofRealSum]
  apply sumOverCongr
  intro i
  rw [Lean.Grind.CommSemiring.mul_comm, ComplexScalar.star_mul_self]
theorem starScaledResidual (x : Point → ComplexScalar R) (half : R) (u : Form (ComplexScalar R)) :
    starForm (scaledHoleResidual x (fun i => star (x i)) (ofReal half) u) =
      scaledHoleResidual (fun i => star (x i)) x (ofReal half) (starForm u) := by
  let dual := fun i => star (x i)
  have mass : star (ExteriorOperators.pairing x dual) = ExteriorOperators.pairing dual x := by
    have massReal : ExteriorOperators.pairing x dual = ofReal (holeMass x) := holePairing_eq_real_mass x
    rw [holePairingSymmetric x dual, massReal, ComplexScalar.star_ofReal]
  have proj (m : Mask) : star (projectMaskWaves (ofReal half) u m) =
      projectMaskWaves (ofReal half) (starForm u) m :=
    congrFun (starProjectMaskWavesReal half u) m
  have occ (m : Mask) :
      star (occupation x dual (projectMaskWaves (ofReal half) u) m) =
        occupation dual x (projectMaskWaves (ofReal half) (starForm u)) m := by
    have h := congrFun (starOccupation x dual (projectMaskWaves (ofReal half) u)) m
    rw [starProjectMaskWavesReal] at h
    simpa only [starForm, dual, ComplexScalar.star_star] using h
  have starTwo : star (2 : ComplexScalar R) = 2 := ComplexScalar.star_ofReal (2 : R)
  funext m
  change star (ExteriorOperators.pairing x dual * u m -
      2 * (ExteriorOperators.pairing x dual * projectMaskWaves (ofReal half) u m -
        occupation x dual (projectMaskWaves (ofReal half) u) m)) = _
  rw [starSub, ComplexScalar.star_mul, ComplexScalar.star_mul, starSub, ComplexScalar.star_mul,
    starTwo, mass, proj m, occ m]
  rfl
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem holeMassPositive (x : Point → ComplexScalar R) (nonzero : ∃ i, x i ≠ 0) :
    0 < holeMass x := by
  obtain ⟨i, hi⟩ := nonzero
  exact sumPositiveAt points _ (fun j => ComplexScalar.normSq_nonnegative (x j)) i (by simp [points])
    (ComplexScalar.normSq_positive (x i) hi)
def squaredNorm (u : Form (ComplexScalar R)) : R := (formPairing (starForm u) u).re
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem reRealMul (a : R) (b : ComplexScalar R) : (ofReal a * b).re = a * b.re := by
  simp <;> grind
theorem eightPointComplexCompression (x : Point → ComplexScalar R) (half : R) (f : Form (ComplexScalar R))
    (unitHalf : 2 * half = 1) (nonzero : ∃ i, x i ≠ 0)
    (kernel : annihilate (fun i => star (x i)) f = fun _ => 0) :
    2 * squaredNorm (projectMaskWaves (ofReal half) f) ≤ squaredNorm f := by
  let dual := fun i => star (x i)
  have halfComplex : 2 * ofReal half = (1 : ComplexScalar R) := by
    change ofReal (2 : R) * ofReal half = ofReal 1
    rw [← ofRealMul, unitHalf]
  have kernelLeft : annihilate x (starForm f) = fun _ => 0 := by
    have h := starAnnihilate dual f
    change annihilate dual f = (fun _ => (0 : ComplexScalar R)) at kernel
    rw [kernel] at h
    have starZero : star (0 : ComplexScalar R) = 0 := ComplexScalar.star_ofReal (0 : R)
    have starZeroForm : starForm (fun _ => (0 : ComplexScalar R)) = fun _ => 0 := funext (fun _ => starZero)
    rw [starZeroForm] at h
    simpa only [dual, ComplexScalar.star_star] using h.symm
  have cert := eightPointCompressionCertificateOfMass x dual (ofReal half) (starForm f) f
    halfComplex kernelLeft kernel
  have nneg := formPairingStarSelf_nonnegative (scaledHoleResidual x dual (ofReal half) f)
  rw [starScaledResidual, cert, holePairing_eq_real_mass] at nneg
  have massSquare : (ofReal (holeMass x))^2 = ofReal ((holeMass x)^2) := by
    simp only [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_mul, ← ofRealMul]
  rw [massSquare, reRealMul, ComplexScalar.re_sub] at nneg
  have projStar := starProjectMaskWavesReal half f
  rw [← projStar] at nneg
  change 0 ≤ (holeMass x)^2 *
    (squaredNorm f - ((ofReal (2 : R)) * formPairing (starForm (projectMaskWaves (ofReal half) f))
      (projectMaskWaves (ofReal half) f)).re) at nneg
  rw [reRealMul] at nneg
  change 0 ≤ (holeMass x)^2 * (squaredNorm f - 2 * squaredNorm (projectMaskWaves (ofReal half) f)) at nneg
  have pos := holeMassPositive x nonzero
  have scale := Lean.Grind.OrderedRing.mul_pos pos pos
  by_cases le : 2 * squaredNorm (projectMaskWaves (ofReal half) f) ≤ squaredNorm f
  · exact le
  · have opposite : 0 < 2 * squaredNorm (projectMaskWaves (ofReal half) f) - squaredNorm f := by grind
    have contra := Lean.Grind.OrderedRing.mul_pos scale opposite
    grind
def wedgeLinearCombination (terms : List (ComplexScalar R × List (Point → ComplexScalar R))) :
    Form (ComplexScalar R) :=
  fun m => sumOver terms (fun term => term.1 * exteriorProduct term.2 m)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem annihilateCombination
    (dual : Point → ComplexScalar R)
    (terms : List (ComplexScalar R × List (Point → ComplexScalar R)))
    (orthogonal : ∀ term ∈ terms, ∀ v ∈ term.2, ExteriorOperators.pairing dual v = 0) :
    annihilate dual (wedgeLinearCombination terms) = fun _ => 0 := by
  funext m
  unfold annihilate combine site wedgeLinearCombination
  simp only [sumOverMulLeft]
  rw [sumOverSwap points terms]
  have one (t : ComplexScalar R × List (Point → ComplexScalar R)) (present : t ∈ terms) :
      sumOver points (fun i => dual i * (Int.cast (lowerCoeff i m) *
        (t.1 * exteriorProduct t.2 (toggle i m)))) = 0 := by
    have each (i : Point) :
        dual i * (Int.cast (lowerCoeff i m) * (t.1 * exteriorProduct t.2 (toggle i m))) =
          t.1 * (dual i * (Int.cast (lowerCoeff i m) * exteriorProduct t.2 (toggle i m))) := by grind
    rw [sumOverCongr _ each, ← sumOverMulLeft]
    change t.1 * annihilate dual (exteriorProduct t.2) m = 0
    rw [annihilate_exteriorProduct dual t.2 (orthogonal t present)]
    grind
  change (terms.map (fun t => sumOver points (fun i => dual i * (Int.cast (lowerCoeff i m) *
    (t.1 * exteriorProduct t.2 (toggle i m)))))).sum = 0
  rw [List.map_congr_left one]
  have zeros (xs : List (ComplexScalar R × List (Point → ComplexScalar R))) :
      (xs.map (fun _ => (0 : ComplexScalar R))).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      grind
  exact zeros terms
theorem eightPointComplexCompressionOfRows (half : R) (unitHalf : 2 * half = 1)
    (rows : List (Point → ComplexScalar R)) (rankBound : rows.length ≤ 7)
    (terms : List (ComplexScalar R × List (Point → ComplexScalar R)))
    (insideSpan : ∀ term ∈ terms, term.2.length = 4 ∧ ∀ v ∈ term.2, v ∈ rows) :
    2 * squaredNorm (projectMaskWaves (ofReal half) (wedgeLinearCombination terms)) ≤
      squaredNorm (wedgeLinearCombination terms) := by
  have one : (1 : ComplexScalar R) ≠ 0 := by
    intro same
    have re := congrArg ComplexScalar.re same
    have positive : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    simp only [ComplexScalar.re_one, ComplexScalar.re_zero] at re
    grind
  obtain ⟨dual, ⟨i, nonzero⟩, annihilates⟩ :=
    sevenRowsHaveHole one ComplexScalar.mul_ne_zero rows rankBound
  let x := fun i => star (dual i)
  have xNonzero : x i ≠ 0 := by
    intro same
    have h := congrArg ComplexScalar.star same
    have starZero : star (0 : ComplexScalar R) = 0 := ComplexScalar.star_ofReal (0 : R)
    exact nonzero (by simpa only [x, ComplexScalar.star_star, starZero] using h)
  have dualEq : (fun i => star (x i)) = dual := by funext j; exact ComplexScalar.star_star (dual j)
  apply eightPointComplexCompression x half _ unitHalf ⟨i, xNonzero⟩
  rw [dualEq]
  exact annihilateCombination dual terms (fun term present v member =>
    annihilates v ((insideSpan term present).2 v member))
end Order
end RankSeven.ComplexExterior
end
section
namespace RankSeven.ExteriorDeterminantBridge
open Lean.Grind Pauli ExteriorOccupation ExteriorOperators ExteriorPauliBase
open HyperplaneInduction (sourceSite minor4 exteriorLift)
variable {C R : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
def baseRows (u : Wedge) (j : Fin 4) : Point := atPosition (tupleOf u) j
def columnsOf (A : Point → Fin 7 → C) (w : ExteriorCuts.Wedge7) : List (Point → C) :=
  [fun i => A i w.i, fun i => A i w.j, fun i => A i w.k, fun i => A i w.m]
private abbrev Factor := Point × Fin 4
private abbrev Term := Bool × List Factor
private def insertFactor (a : Factor) : List Factor → List Factor
  | [] => [a]
  | b :: tail => if a.1 ≤ b.1 then a :: b :: tail else b :: insertFactor a tail
private def prefixFactor (i : Point) (j : Fin 4) (m : Mask) (t : Term) : Term :=
  ((decide (signBelow i m < 0)) ^^ t.1, insertFactor (i,j) t.2)
private def paths : List (Fin 4) → Mask → List Term
  | [], m => if m.val = 0 then [(false, [])] else []
  | j :: js, m => (points.filter (fun i => occupied i m)).flatMap fun i =>
      (paths js (toggle i m)).map (prefixFactor i j m)
private def determinantTerm (r : Fin 4 → Point) (p : Permutation) : Term :=
  (oddPermutation p, [(r 0,p.1.1), (r 1,p.1.2), (r 2,p.2.1), (r 3,p.2.2)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem fourPathTable : ∀ u : Wedge,
    (paths [0,1,2,3] (maskIndex u)).Perm
      (permutations.map (determinantTerm (baseRows u))) := by decide
private def factorsValue (x : Fin 4 → Point → C) : List Factor → C
  | [] => 1
  | (i,j) :: fs => x j i * factorsValue x fs
private def value (x : Fin 4 → Point → C) (t : Term) : C :=
  if t.1 then -(factorsValue x t.2) else factorsValue x t.2
private theorem insert_value (x : Fin 4 → Point → C) (a : Factor) (fs : List Factor) :
    factorsValue x (insertFactor a fs) = x a.2 a.1 * factorsValue x fs := by
  induction fs with
  | nil => rfl
  | cons b fs ih =>
    simp only [insertFactor]
    split
    · rfl
    · simp only [factorsValue, ih]
      grind
set_option maxRecDepth 100000 in
private theorem signCases : ∀ (i : Point) (m : Mask),
    signBelow i m = (if signBelow i m < 0 then -1 else 1) := by decide
private theorem prefix_value (x : Fin 4 → Point → C) (i : Point) (j : Fin 4)
    (m : Mask) (t : Term) :
    value x (prefixFactor i j m t) =
      (x j i * Int.cast (signBelow i m)) * value x t := by
  rcases t with ⟨s,fs⟩
  have h := signCases i m
  by_cases neg : signBelow i m < 0 <;>
    simp [neg] at h <;>
    cases s <;> simp [value, prefixFactor, insert_value, h] <;> grind
private theorem sumMap {α β : Type} (xs : List α) (g : α → β) (f : β → C) :
    sumOver (xs.map g) f = sumOver xs (fun a => f (g a)) := by
  simp only [sumOver, List.map_map, Function.comp_def]
private theorem sumFilterZero {α : Type} (xs : List α) (keep : α → Bool) (f : α → C)
    (zero : ∀ i, keep i = false → f i = 0) :
    sumOver xs f = sumOver (xs.filter keep) f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ha : keep a
    · rw [List.filter_cons, ha]
      change f a + sumOver xs f = sumOver (xs.filter keep) f
      rw [zero a ha, ih]
      grind
    · rw [List.filter_cons, ha]
      change f a + sumOver xs f = f a + sumOver (xs.filter keep) f
      rw [ih]
private theorem paths_value (x : Fin 4 → Point → C) (js : List (Fin 4)) (m : Mask) :
    exteriorProduct (js.map x) m = sumOver (paths js m) (value x) := by
  induction js generalizing m with
  | nil =>
    simp [exteriorProduct, vacuum, paths, sumOver]
    split <;> simp [value, factorsValue, Lean.Grind.Semiring.add_zero]
  | cons j js ih =>
    change sumOver points (fun i => x j i * site raiseCoeff i (exteriorProduct (js.map x)) m) =
      sumOver ((points.filter (fun i => occupied i m)).flatMap (fun i =>
        (paths js (toggle i m)).map (prefixFactor i j m))) (value x)
    rw [sumOverFlatMap, sumFilterZero points (fun i => occupied i m) _ (by
      intro i hi
      simp [site, raiseCoeff, hi]
      grind)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have occ := (List.mem_filter.mp hi).2
    rw [sumMap]
    simp only [site, raiseCoeff, occ, ite_true, ih, ← Lean.Grind.Semiring.mul_assoc, sumOverMulLeft,
      prefix_value]
private theorem sumPerm {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → C) :
    sumOver xs f = sumOver ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
theorem exteriorProduct_eq_minor4 (A : Point → Fin 7 → C) (w : ExteriorCuts.Wedge7)
    (u : Wedge) :
    restrictFour (exteriorProduct (columnsOf A w)) u = minor4 A (baseRows u) w := by
  let x (j : Fin 4) (i : Point) := A i (sourceSite w j)
  change exteriorProduct (([0,1,2,3] : List (Fin 4)).map x) (maskIndex u) = _
  rw [paths_value, sumPerm (fourPathTable u), sumMap]
  apply sumOverCongr
  intro p
  simp only [value, determinantTerm, factorsValue, x, Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.mul_assoc]
def liftTerms (A : Point → Fin 7 → ComplexScalar R) (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    List (ComplexScalar R × List (Point → ComplexScalar R)) :=
  ExteriorCuts.wedges.map fun w => (v w, columnsOf A w)
theorem restrict_wedgeLinearCombination (A : Point → Fin 7 → ComplexScalar R)
    (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    restrictFour (ComplexExterior.wedgeLinearCombination (liftTerms A v)) =
      exteriorLift baseRows A v := by
  funext u
  unfold restrictFour ComplexExterior.wedgeLinearCombination liftTerms exteriorLift
  rw [sumMap]
  apply sumOverCongr
  intro w
  change v w * restrictFour (exteriorProduct (columnsOf A w)) u = _
  rw [exteriorProduct_eq_minor4, Lean.Grind.CommSemiring.mul_comm]
theorem compression_of_exteriorLift [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] (half : R) (unitHalf : 2 * half = 1)
    (A : Point → Fin 7 → ComplexScalar R) (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    2 * ComplexExterior.squaredNorm (projectMaskWaves (ComplexScalar.ofReal half)
      (ComplexExterior.wedgeLinearCombination (liftTerms A v))) ≤
      ComplexExterior.squaredNorm (ComplexExterior.wedgeLinearCombination (liftTerms A v)) := by
  let cols := (List.finRange 7).map (fun j => fun i => A i j)
  apply ComplexExterior.eightPointComplexCompressionOfRows half unitHalf cols (by simp [cols])
  intro t ht
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht
  refine ⟨rfl, ?_⟩
  intro col hc
  apply List.mem_map.mpr
  rcases (show col = (fun i => A i w.i) ∨ col = (fun i => A i w.j) ∨
      col = (fun i => A i w.k) ∨ col = (fun i => A i w.m) from by simpa [columnsOf] using hc) with
      h|h|h|h
  all_goals exact ⟨_, List.mem_finRange _, h.symm⟩
private theorem sumZero {α : Type} (xs : List α) (f : α → C) (zero : ∀ i, f i = 0) :
    sumOver xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change f a + sumOver xs f = 0
    rw [zero, ih, Lean.Grind.Semiring.add_zero]
theorem liftTerms_grade (A : Point → Fin 7 → ComplexScalar R)
    (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    homogeneous 4 (ComplexExterior.wedgeLinearCombination (liftTerms A v)) := by
  intro m hm
  unfold ComplexExterior.wedgeLinearCombination liftTerms
  rw [sumMap]
  apply sumZero
  intro w
  have vanish := exteriorProduct_grade (columnsOf A w) m hm
  change v w * exteriorProduct (columnsOf A w) m = 0
  rw [vanish, Lean.Grind.Semiring.mul_zero]
theorem squaredNorm_grade_four (f : Form (ComplexScalar R)) (hf : homogeneous 4 f) :
    ComplexExterior.squaredNorm f = sumOver wedgeIndices (fun u => ComplexScalar.normSq (restrictFour f u)) := by
  rw [ComplexExterior.squaredNorm, ComplexExterior.formPairingStarSelf_re,
    sumFilterZero masks (fun m => degree m == 4) _ (by
      intro m outside
      rw [hf m (by simpa using outside), ComplexScalar.normSq_zero]),
    ← wedgeMasksOrdered, sumMap]
  rfl
theorem coordinate_compression [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] (half : R) (unitHalf : 2 * half = 1)
    (A : Point → Fin 7 → ComplexScalar R) (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    2 * sumOver wedgeIndices (fun u => ComplexScalar.normSq
      (projectWaves (ComplexScalar.ofReal half) (exteriorLift baseRows A v) u)) ≤
    sumOver wedgeIndices (fun u => ComplexScalar.normSq (exteriorLift baseRows A v u)) := by
  have bound := compression_of_exteriorLift half unitHalf A v
  rw [squaredNorm_grade_four (projectMaskWaves (ComplexScalar.ofReal half)
    (ComplexExterior.wedgeLinearCombination (liftTerms A v))) (waveForm_grade_four _),
    squaredNorm_grade_four _ (liftTerms_grade A v), restrict_projectMaskWaves,
    restrict_wedgeLinearCombination] at bound
  exact bound
private theorem castSum {α : Type} (xs : List α) (f : α → Int) :
    Int.cast (R := C) (sumOver xs f) = sumOver xs (fun x => Int.cast (f x)) := by
  induction xs with
  | nil => exact Lean.Grind.Ring.intCast_ofNat 0
  | cons a xs ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at *
    rw [Lean.Grind.Ring.intCast_add, ih]
theorem normalized_physical_eq_gram (i half : C) (hi : i^4 = 1) (unitHalf : 2*half = 1)
    (u v : Wedge) :
    half^6 * physicalExteriorSum i u v = half * Int.cast (planeGram u v) := by
  rw [normalized_physical_plane_gram _ _ hi unitHalf, planeGram, castSum]
  simp only [Lean.Grind.Ring.intCast_mul]
private theorem complexHalf (half : R) (hh : 2*half = 1) :
    2 * ComplexScalar.ofReal half = (1 : ComplexScalar R) := by
  apply ComplexScalar.ext
  · change 2 * half - 0 * 0 = 1
    grind
  · change 2 * 0 + 0 * half = 0
    grind
private theorem projectWavesEntries (half : R) (hh : 2*half = 1) (z : Wedge → ComplexScalar R)
    (u : Wedge) :
    projectWaves (ComplexScalar.ofReal half) z u = sumOver wedgeIndices (fun v =>
      ComplexScalar.ofReal (half * Int.cast (planeGram u v)) * z v) := by
  have one : (1 : ComplexScalar R)^4 = 1 := by grind
  rw [physicalExteriorAction _ _ one (complexHalf half hh)]
  apply sumOverCongr
  intro v
  rw [normalized_physical_eq_gram _ _ one (complexHalf half hh)]
  congr 1
  change ComplexScalar.ofReal half * ComplexScalar.ofReal (Int.cast (planeGram u v)) =
    ComplexScalar.ofReal (half * Int.cast (planeGram u v))
  apply ComplexScalar.ext <;> simp <;> grind
private theorem starSum {α : Type} (xs : List α) (f : α → ComplexScalar R) :
    ComplexScalar.star (sumOver xs f) = sumOver xs (fun i => ComplexScalar.star (f i)) := by
  induction xs with
  | nil => exact ComplexScalar.star_ofReal (0 : R)
  | cons i xs ih =>
    change ComplexScalar.star (f i + sumOver xs f) =
      ComplexScalar.star (f i) + sumOver xs (fun j => ComplexScalar.star (f j))
    rw [ComplexScalar.star_add, ih]
private theorem reSum {α : Type} (xs : List α) (f : α → ComplexScalar R) :
    (sumOver xs f).re = sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (f i + sumOver xs f).re = (f i).re + sumOver xs (fun j => (f j).re)
    rw [ComplexScalar.re_add, ih]
private theorem starProjection (half : R) (hh : 2*half = 1) (z : Wedge → ComplexScalar R) :
    (fun u => ComplexScalar.star (projectWaves (ComplexScalar.ofReal half) z u)) =
      projectWaves (ComplexScalar.ofReal half) (fun u => ComplexScalar.star (z u)) := by
  funext u
  rw [projectWavesEntries _ hh, starSum, projectWavesEntries _ hh]
  simp only [ComplexScalar.star_mul, ComplexScalar.star_ofReal]
private theorem wedgeNormPairing (z : Wedge → ComplexScalar R) :
    sumOver wedgeIndices (fun u => ComplexScalar.normSq (z u)) =
      (wedgePairing (fun u => ComplexScalar.star (z u)) z).re := by
  rw [wedgePairing, reSum]
  simp only [ComplexScalar.re_star_mul_self]
private theorem projectionQuadratic (half : R) (hh : 2*half = 1) (z : Wedge → ComplexScalar R) :
    sumOver wedgeIndices (fun u => ComplexScalar.normSq (projectWaves (ComplexScalar.ofReal half) z u)) =
      HyperplaneInduction.quadratic wedgeIndices (fun uv => half * Int.cast (planeGram uv.1 uv.2)) z := by
  rw [wedgeNormPairing, starProjection _ hh, projectWaves_selfAdjoint,
    projectWaves_idempotent _ (complexHalf half hh)]
  unfold wedgePairing HyperplaneInduction.quadratic productIndices
  rw [reSum, sumOverFlatMap]
  apply sumOverCongr
  intro u
  rw [projectWavesEntries _ hh, sumOverMulLeft, reSum, sumMap]
  apply sumOverCongr
  intro v
  unfold HyperplaneInduction.realWeight
  simp only [ComplexScalar.re_mul, ComplexScalar.im_mul, ComplexScalar.re_star, ComplexScalar.im_star,
    ComplexScalar.re_ofReal, ComplexScalar.im_ofReal]
  grind
private theorem diagonalQuadratic (half : R) (z : Wedge → ComplexScalar R) :
    HyperplaneInduction.quadratic wedgeIndices (fun uv => if uv.1 = uv.2 then half else 0) z =
      half * sumOver wedgeIndices (fun u => ComplexScalar.normSq (z u)) := by
  unfold HyperplaneInduction.quadratic productIndices
  rw [sumOverFlatMap, sumOverMulLeft]
  apply sumOverCongr
  intro u
  rw [sumMap]
  calc
    _ = sumOver wedgeIndices (fun v => if u=v then half * ComplexScalar.normSq (z v) else 0) := by
      apply sumOverCongr
      intro v
      by_cases h : u = v <;> simp [h, HyperplaneInduction.realWeight, ComplexScalar.normSq] <;> grind
    _ = _ := sumOnIndex wedgeIndices u _ (by decide) (List.mem_finRange _)
def baseDefect (half : R) (uv : Wedge × Wedge) : R :=
  (if uv.1 = uv.2 then half else 0) - half * Int.cast (planeGram uv.1 uv.2)
theorem baseDefect_quadratic (half : R) (hh : 2*half = 1) (z : Wedge → ComplexScalar R) :
    HyperplaneInduction.quadratic wedgeIndices (baseDefect half) z =
      half * sumOver wedgeIndices (fun u => ComplexScalar.normSq (z u)) -
        sumOver wedgeIndices (fun u => ComplexScalar.normSq (projectWaves (ComplexScalar.ofReal half) z u)) := by
  rw [← diagonalQuadratic, projectionQuadratic _ hh]
  unfold HyperplaneInduction.quadratic baseDefect
  rw [← Compression.sumOverSub]
  apply sumOverCongr
  intro uv
  grind
theorem base_quadratic_nonnegative [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
    [Lean.Grind.OrderedRing R] (half : R) (unitHalf : 2 * half = 1) (A : Point → Fin 7 → ComplexScalar R)
    (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    0 ≤ HyperplaneInduction.quadratic wedgeIndices (baseDefect half) (exteriorLift baseRows A v) := by
  rw [baseDefect_quadratic _ unitHalf]
  have h := coordinate_compression half unitHalf A v
  let total := sumOver wedgeIndices (fun u => ComplexScalar.normSq (exteriorLift baseRows A v u))
  let proj := sumOver wedgeIndices (fun u => ComplexScalar.normSq
    (projectWaves (ComplexScalar.ofReal half) (exteriorLift baseRows A v) u))
  change 2 * proj ≤ total at h
  change 0 ≤ half * total - proj
  have slack : 0 ≤ total - 2 * proj := by grind
  have mul := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ half by grind) slack
  have factor := congrArg (fun t => t * proj) unitHalf
  grind
end RankSeven.ExteriorDeterminantBridge
end

section
namespace RankSeven.PhysicalExteriorCompression
open Lean.Grind Pauli PhysicalWedges PhysicalChartRestriction HyperplaneInduction
open ExteriorPauliBase (Wedge wedgeIndices qubitBits physicalExteriorSum)
open ExteriorDeterminantBridge (baseRows baseDefect)
open GenericExteriorKernel (position supportedPair exteriorKernel)
open HyperplaneIncidence (HyperplaneCode)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
theorem coefficientEq {n : Nat} (q : R) (u v : Coordinate n) :
    PhysicalExteriorSupport.coefficient q u.val v.val = defect q (u,v) := by
  unfold PhysicalExteriorSupport.coefficient defect
  by_cases same : u=v
  · subst v
    simp
  · have distinct : u.val ≠ v.val := fun h => same (Subtype.ext h)
    simp [same, distinct]
private theorem insideIff {n : Nat} (H : HyperplaneCode n) (w : Coordinate n) :
    PhysicalExteriorSupport.inside H w.val = true ↔ inside H w := by
  simp only [PhysicalExteriorSupport.inside, PhysicalExteriorSupport.sites,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  constructor
  · intro h j
    have four : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
    rcases four with rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩
def wedgeRows {n : Nat} (w : Coordinate n) (j : Fin 4) : Basis n := position w.val j
noncomputable def charts (half : R) (halfUnit : 2*half = 1) :
    Charts (fun k => Coordinate (k+3)) R where
  coords k := coords (k+3)
  nodup k := coordsNodup (k+3)
  rows _ := wedgeRows
  K k := defect (weight half (k+3))
  q k := weight half (k+3)
  site _ := OrderedHyperplaneChart.site
  embed _ := embed
  present _ _ i _ := memCoords (embed _ i)
  coordinate _ H i j := embedPosition H i j
  caseOf _ ij := PhysicalExteriorSupport.pairCase ij.1.val ij.2.val ij.1.property ij.2.property
  parentEntry k ij := by
    rw [← coefficientEq, PhysicalExteriorSupport.parentEntry]
  childEntry k H hH ij _ := by
    classical
    obtain ⟨u,v⟩ := ij
    have proper := properOfMem H hH
    rw [PhysicalExteriorSupport.localEntry_formula _ _ _ _ _ H proper]
    simp only [Bool.and_eq_true_iff, insideIff, coefficientEq]
    rw [← weightDouble half halfUnit (k+3)]
    exact actualChildEntry (weight half (k+3)) H proper u v
theorem baseKernel (i half : R) (u v : Wedge) :
    exteriorKernel i half (baseCoordinate u).val (baseCoordinate v).val =
      half^6 * physicalExteriorSum i u v := by
  unfold exteriorKernel
  rw [ExteriorPauliBase.physicalExteriorSum_eq_pauli_minors]
  congr 1
theorem baseDefectEntry (half : R) (halfUnit : 2*half = 1) (u v : Wedge) :
    defect (weight half 3) (baseCoordinate u,baseCoordinate v) = baseDefect half (u,v) := by
  have h1 : (1 : R)^4 = 1 := by grind
  have kernel := GenericExteriorKernel.sorted_kernel_entry (1 : R) half h1 halfUnit
    (baseCoordinate u).val (baseCoordinate v).val (baseCoordinate u).property (baseCoordinate v).property
  rw [baseKernel, ExteriorDeterminantBridge.normalized_physical_eq_gram _ _ h1 halfUnit] at kernel
  change half * Int.cast (ExteriorPauliBase.planeGram u v) =
    (if supportedPair (baseCoordinate u).val (baseCoordinate v).val then weight half 3 else 0) at kernel
  unfold defect baseDefect
  simp only [weightThree half halfUnit] at kernel ⊢
  rw [← kernel]
  by_cases same : u=v
  · subst v
    simp
  · have distinct : baseCoordinate u ≠ baseCoordinate v := fun e => same (baseCoordinateInjective e)
    simp only [if_neg distinct, if_neg same]
private theorem sumProduct {α β : Type} (xs : List α) (ys : List β) (f : α × β → R) :
    sumOver (productIndices xs ys) f = sumOver xs (fun x => sumOver ys (fun y => f (x,y))) := by
  unfold productIndices
  rw [sumOverFlatMap]
  apply sumOverCongr
  intro x
  simp [sumOver, List.map_map, Function.comp_def]
theorem reindexBase (half : R) (halfUnit : 2*half = 1)
    (A : Basis 3 → Fin 7 → ComplexScalar R) (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    quadratic (coords 3) (defect (weight half 3)) (exteriorLift wedgeRows A v) =
      quadratic wedgeIndices (baseDefect half) (exteriorLift baseRows (fun i => A (qubitBits i)) v) := by
  have liftAt (w : Wedge) :
      exteriorLift wedgeRows A v (baseCoordinate w) =
      exteriorLift baseRows (fun i => A (qubitBits i)) v w := by
    simp only [exteriorLift, minor4, wedgeRows, baseRows, baseCoordinateAt]
  simp only [quadratic, sumProduct, baseSums, realWeight, liftAt, baseDefectEntry half halfUnit]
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
theorem defectQuadratic (half : R) (halfUnit : 2*half = 1) {n : Nat}
    (z : Coordinate n → ComplexScalar R) :
    quadratic (coords n) (defect (weight half n)) z =
      weight half n * sumOver (coords n) (fun u => ComplexScalar.normSq (z u)) -
        quadratic (coords n) (physicalKernel half) z := by
  let q := weight half n
  let I (uv : Coordinate n × Coordinate n) := if uv.1 = uv.2 then q else 0
  have diagonal : quadratic (coords n) I z = q * sumOver (coords n) (fun u => ComplexScalar.normSq (z u)) := by
    unfold quadratic
    rw [sumProduct, sumOverMulLeft]
    apply sumOverCongr
    intro u
    have term (v : Coordinate n) :
        realWeight z (u,v) * I (u,v) = if u=v then q * ComplexScalar.normSq (z v) else 0 := by
      unfold I
      by_cases same : u=v
      · subst v
        simp only [realWeight, ComplexScalar.normSq]
        grind
      · simp only [if_neg same]
        grind
    rw [sumOverCongr _ term]
    exact ExteriorPauliBase.sumOnIndex _ u _ (coordsNodup n) (memCoords u)
  have difference :
      quadratic (coords n) (defect q) z =
        quadratic (coords n) I z - quadratic (coords n) (physicalKernel half) z := by
    unfold quadratic
    rw [← Compression.sumOverSub]
    apply sumOverCongr
    intro uv
    rw [physicalKernel_eq half halfUnit]
    unfold defect I
    grind
  rw [difference, diagonal]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem rankSevenPhysicalExteriorCompression (half : R) (halfUnit : 2*half = 1)
    (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R) (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    0 ≤ quadratic (coords (k+3)) (defect (weight half (k+3))) (exteriorLift wedgeRows A v) := by
  exact allDimensions (charts half halfUnit)
    (fun A v => by
      change 0 ≤ quadratic (coords 3) (defect (weight half 3)) (exteriorLift wedgeRows A v)
      rw [reindexBase half halfUnit]
      exact ExteriorDeterminantBridge.base_quadratic_nonnegative half halfUnit _ v)
    k A v
theorem rankSevenPauliKernelUpper (half : R) (halfUnit : 2*half = 1) (k : Nat)
    (A : Basis (k+3) → Fin 7 → ComplexScalar R) (v : ExteriorCuts.Wedge7 → ComplexScalar R) :
    let z := exteriorLift wedgeRows A v
    quadratic (coords (k+3)) (physicalKernel half) z ≤
      weight half (k+3) * sumOver (coords (k+3)) (fun w => ComplexScalar.normSq (z w)) := by
  have h := rankSevenPhysicalExteriorCompression half halfUnit k A v
  rw [defectQuadratic half halfUnit] at h
  grind
end Order
end RankSeven.PhysicalExteriorCompression
end
section
namespace RankSeven.PhysicalExteriorPositivity
open Lean.Grind Pauli HyperplaneIncidence GenericExteriorKernel ExteriorPauliBase
open HyperplaneInduction PhysicalWedges
private theorem composition (p s : Permutation) (hp : p∈permutations) (hs : s∈permutations) :
    reorder s p ∈ permutations := by
  have table : permutations.all (fun s => permutations.all (fun p => decide (reorder s p ∈ permutations))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table s hs) p hp)
private theorem inverse (p : Permutation) (hp : p∈permutations) :
    ∃ s∈permutations, ∀ k : Fin 4, position p (position s k)=k := by
  have table : permutations.all (fun p => permutations.any (fun s =>
    decide (∀ k : Fin 4, position p (position s k)=k))) = true := by decide
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp table p hp)
  exact ⟨s,hs,of_decide_eq_true h⟩
private theorem xorAssoc {n : Nat} (a b c : Basis n) :
    xorBasis n a (xorBasis n b c) = xorBasis n (xorBasis n a b) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bit : ∀ a b c : Bool, (a^^(b^^c))=((a^^b)^^c) := by decide
    simp only [xorBasis,bit,ih a.2 b.2 c.2]; rfl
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
theorem supportedTrans {n : Nat} {u v w : Four (Basis n)}
    (uv : supportedPair u v=true) (vw : supportedPair v w=true) : supportedPair u w=true := by
  obtain ⟨plane,p,hp,t,ht⟩ := (supported_iff _ _).mp uv
  obtain ⟨_,s,hs,r,hr⟩ := (supported_iff _ _).mp vw
  refine (supported_iff _ _).mpr ⟨plane,reorder s p,composition p s hp hs,xorBasis n r t,fun k => ?_⟩
  rw [position_reorder,hr,ht,xorAssoc]
def classLabels {α β : Type} [DecidableEq β] (tag : α → β) : List α → List β
  | [] => []
  | x::xs => let ks := classLabels tag xs
             if tag x ∈ ks then ks else tag x :: ks
private theorem labelFacts {α β : Type} [DecidableEq β] (tag : α → β) (xs : List α) :
    (classLabels tag xs).Nodup ∧ ∀ x∈xs, tag x ∈ classLabels tag xs := by
  induction xs with
  | nil => exact ⟨List.Pairwise.nil,fun _ h => by cases h⟩
  | cons a xs ih =>
    by_cases h : tag a ∈ classLabels tag xs
    · simp only [classLabels,if_pos h]
      exact ⟨ih.1,fun x hx => (List.mem_cons.mp hx).elim (fun he => he ▸ h) (ih.2 x)⟩
    · simp only [classLabels,if_neg h]
      refine ⟨List.nodup_cons.mpr ⟨h,ih.1⟩,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with eq|mem
      · subst x; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.2 x mem)
variable {R α β : Type} [Lean.Grind.CommRing R]
def classComponent [DecidableEq β] (tag : α → β) (active : α → Bool)
    (z : α → ComplexScalar R) (k : β) (u : α) : ComplexScalar R :=
  if active u=true ∧ tag u=k then z u else 0
private theorem splitWeight [DecidableEq β] (xs : List α) (tag : α → β) (active : α → Bool)
    (q : R) (z : α → ComplexScalar R) (u v : α) (hu : u∈xs) :
    realWeight z (u,v) * (if active u=true ∧ active v=true ∧ tag u=tag v then q else 0) =
      sumOver (classLabels tag xs) (fun k => realWeight (classComponent tag active z k) (u,v)*q) := by
  let f (k : β) := realWeight (classComponent tag active z k) (u,v)*q
  have value : sumOver (classLabels tag xs) f = f (tag u) := by
    calc
      _ = sumOver (classLabels tag xs) (fun k => if tag u=k then f k else 0) := by
        apply sumOverCongr
        intro k
        by_cases e : tag u=k
        · simp [e]
        · simp [f,realWeight,classComponent,e] <;> grind
      _ = _ := sumOnIndex _ _ f (labelFacts tag xs).1 ((labelFacts tag xs).2 u hu)
  change _ = sumOver _ f
  rw [value]
  by_cases eu : active u=true <;> by_cases ev : active v=true <;> by_cases eq : tag u=tag v
  all_goals first | (have reverse := Ne.symm eq; simp [eu,ev,eq,reverse,f,realWeight,classComponent] <;> grind) | (simp [eu,ev,eq,f,realWeight,classComponent] <;> grind)
private theorem factorClass (xs : List α) (z : α → ComplexScalar R) (q : R) :
    sumOver (productIndices xs xs) (fun uv => realWeight z uv*q) =
      ((sumOver xs (fun u => (z u).re))^2 + (sumOver xs (fun u => (z u).im))^2)*q := by
  rw [← sumOverMulRight]
  unfold realWeight
  rw [sumOverAdd,factorProductSum xs xs (fun u => (z u).re) (fun u => (z u).re),
    factorProductSum xs xs (fun u => (z u).im) (fun u => (z u).im)]
  grind
theorem classSquareSum [DecidableEq β] (xs : List α) (tag : α → β) (active : α → Bool)
    (q : R) (z : α → ComplexScalar R) :
    quadratic xs (fun uv => if active uv.1=true ∧ active uv.2=true ∧ tag uv.1=tag uv.2 then q else 0) z =
      sumOver (classLabels tag xs) (fun k =>
        ((sumOver xs (fun u => (classComponent tag active z k u).re))^2 +
         (sumOver xs (fun u => (classComponent tag active z k u).im))^2)*q) := by
  unfold quadratic
  calc
    _ = sumOver (productIndices xs xs) (fun uv => sumOver (classLabels tag xs)
        (fun k => realWeight (classComponent tag active z k) uv*q)) := by
      apply congrArg List.sum; apply List.map_congr_left
      rintro ⟨u,v⟩ member
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp member
      obtain ⟨_,_,he⟩ := List.mem_map.mp hm
      have eq : a=u := congrArg Prod.fst he
      exact splitWeight xs tag active q z u v (eq ▸ ha)
    _ = _ := by
      rw [sumOverSwap]; apply sumOverCongr; intro k; exact factorClass xs _ q
def planeClass {n : Nat} (u v : Coordinate n) : Bool := supportedPair u.val v.val
def activePlane {n : Nat} (u : Coordinate n) : Bool := planeClass u u
theorem supportedClass {n : Nat} (u v : Coordinate n) :
    supportedPair u.val v.val = true ↔ activePlane u=true ∧ activePlane v=true ∧ planeClass u=planeClass v := by
  constructor
  · intro yes
    have rev := supportedSymm yes
    refine ⟨supportedTrans yes rev,supportedTrans rev yes,?_⟩
    funext w
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => supportedTrans rev h,fun h => supportedTrans yes h⟩
  · rintro ⟨_,av,eq⟩
    exact (congrFun eq v).trans av
noncomputable local instance {n : Nat} : DecidableEq (Coordinate n → Bool) := Classical.typeDecidableEq _
theorem physicalClassSquareSum {n : Nat} (xs : List (Coordinate n)) (q : R)
    (z : Coordinate n → ComplexScalar R) :
    quadratic xs (fun uv => if supportedPair uv.1.val uv.2.val then q else 0) z =
      sumOver (classLabels planeClass xs) (fun k =>
        ((sumOver xs (fun u => (classComponent planeClass activePlane z k u).re))^2 +
         (sumOver xs (fun u => (classComponent planeClass activePlane z k u).im))^2)*q) := by
  have e : (fun uv : Coordinate n × Coordinate n => if supportedPair uv.1.val uv.2.val then q else 0) =
      (fun uv => if activePlane uv.1=true ∧ activePlane uv.2=true ∧ planeClass uv.1=planeClass uv.2 then q else 0) := by
    funext uv; simp only [supportedClass]
  rw [e]
  exact classSquareSum xs planeClass activePlane q z
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem sumNonnegative (xs : List α) (f : α → R) (h : ∀ x, 0 ≤ f x) : 0 ≤ sumOver xs f := by
  induction xs with
  | nil => change 0 ≤ (0:R); grind
  | cons x xs ih => change 0 ≤ f x + sumOver xs f; have := h x; grind
theorem supportedKernel_nonnegative {n : Nat} (xs : List (Coordinate n)) (q : R) (hq : 0 ≤ q)
    (z : Coordinate n → ComplexScalar R) :
    0 ≤ quadratic xs (fun uv => if supportedPair uv.1.val uv.2.val then q else 0) z := by
  rw [physicalClassSquareSum]
  apply sumNonnegative; intro k
  apply Lean.Grind.OrderedRing.mul_nonneg _ hq
  have hr := squareNonnegative (sumOver xs (fun u => (classComponent planeClass activePlane z k u).re))
  have hi := squareNonnegative (sumOver xs (fun u => (classComponent planeClass activePlane z k u).im))
  grind
theorem weightNonnegative (half : R) (unit : 2*half=1) (n : Nat) :
    0 ≤ PhysicalChartRestriction.weight half n := by
  have pos : 0 ≤ half := by grind
  have power : ∀ k : Nat, 0 ≤ half^k := by
    intro k; induction k with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_le_one
    | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih pos
  exact Lean.Grind.OrderedRing.mul_nonneg (by grind : 0 ≤ (4:R)) (power n)
theorem normalizedPauliKernel_nonnegative {n : Nat} (half : R) (unit : 2*half=1)
    (xs : List (Coordinate n)) (z : Coordinate n → ComplexScalar R) :
    0 ≤ quadratic xs (fun uv => (exteriorKernel ComplexScalar.imaginaryUnit (ComplexScalar.ofReal half)
      uv.1.val uv.2.val).re) z := by
  simp only [PhysicalExteriorCompression.normalizedComplexEntry half unit,ComplexScalar.re_ofReal]
  exact supportedKernel_nonnegative xs _ (weightNonnegative half unit n) z
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem physicalKernel_symmetric {n : Nat} (half : R) (unit : 2*half=1) (u v : Coordinate n) :
    PhysicalExteriorCompression.physicalKernel half (u,v) =
      PhysicalExteriorCompression.physicalKernel half (v,u) := by
  have eq : supportedPair u.val v.val = supportedPair v.val u.val :=
    Bool.eq_iff_iff.mpr ⟨supportedSymm,supportedSymm⟩
  simp only [PhysicalExteriorCompression.physicalKernel_eq half unit,eq]
theorem physicalKernel_nonnegative {n : Nat} (half : R) (unit : 2*half=1)
    (xs : List (Coordinate n)) (z : Coordinate n → ComplexScalar R) :
    0 ≤ quadratic xs (PhysicalExteriorCompression.physicalKernel half) z :=
  normalizedPauliKernel_nonnegative half unit xs z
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
private def mask (r : Four (Fin 7)) : Nat :=
  2^r.1.1.val+2^r.1.2.val+2^r.2.1.val+2^r.2.2.val
private def maskW (w : Wedge7) : Nat :=
  2^w.i.val+2^w.j.val+2^w.k.val+2^w.m.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem columnMaskTable :
    wedges.all (fun w => permutations.all (fun p => mask (columns w p) == maskW w)) = true ∧
    (wedges.map maskW).Nodup := by decide
private theorem map_inj_on {α β : Type} (xs : List α) (f : α → β) (nodup : (xs.map f).Nodup)
    {a b : α} (ha : a∈xs) (hb : b∈xs) (eq : f a = f b) : a=b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact False.elim (hx (eq ▸ List.mem_map.mpr ⟨b,hb,rfl⟩))
    · exact False.elim (hx (List.mem_map.mpr ⟨a,List.mem_cons.mp ha |>.resolve_left (by
        intro h; subst a; exact hx (List.mem_map.mpr ⟨_,by assumption,rfl⟩)),eq⟩))
    · exact ih hn ha hb
private theorem sourceInj (w : Wedge7) (i j : Fin 4) (h : sourceSite w i = sourceSite w j) : i=j := by
  have indices : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  have h1 := w.ij; have h2 := w.jk; have h3 := w.km
  rcases indices i with rfl|rfl|rfl|rfl <;> rcases indices j with rfl|rfl|rfl|rfl <;>
    first | rfl | change (_ : Fin 7) = (_ : Fin 7) at h; simp [sourceSite] at h; omega
private theorem columnsInj (w v : Wedge7) (p q : Permutation)
    (hp : p∈permutations) (hq : q∈permutations) (h : columns w p = columns v q) :
    w=v ∧ p=q := by
  have hm (a : Wedge7) (s : Permutation) (hs : s∈permutations) :
      mask (columns a s) = maskW a :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp columnMaskTable.1 a (memWedges a)) s hs)
  have eq : maskW w = maskW v := (hm w p hp).symm.trans ((congrArg mask h).trans (hm v q hq))
  obtain rfl := map_inj_on _ _ columnMaskTable.2 (memWedges w) (memWedges v) eq
  exact ⟨rfl,Prod.ext (Prod.ext (sourceInj w _ _ (congrArg (fun u => u.1.1) h))
    (sourceInj w _ _ (congrArg (fun u => u.1.2) h))) (Prod.ext
    (sourceInj w _ _ (congrArg (fun u => u.2.1) h)) (sourceInj w _ _ (congrArg (fun u => u.2.2) h)))⟩
private def delta {α : Type} [DecidableEq α] (i j : α) : C := if i=j then 1 else 0
private theorem deltaFour (u v : Four (Fin 7)) :
    tensorFour (delta (C:=C)) u v = delta u v := by
  rcases u with ⟨⟨a,b⟩,c,d⟩; rcases v with ⟨⟨e,f⟩,g,h⟩
  simp [tensorFour,tensor,delta,Prod.mk.injEq]
  split <;> split <;> split <;> split <;> simp_all <;> grind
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
theorem orderedOrthonormal (xs : List S) (A B : S → Fin 7 → C)
    (orth : ∀ i j, columnGram xs A B i j = if i=j then 1 else 0) (w v : Wedge7) :
    sumOver (fourIndices xs) (fun r => minor4 A (position r) w * minor4 B (position r) v) =
      24*(if w=v then 1 else 0) := by
  rw [orderedMinorGram]
  have gram : columnGram xs A B = delta := funext (fun i => funext (orth i))
  simp only [gram,deltaFour]
  calc
    _ = sumOver permutations (fun _ => if w=v then (1:C) else 0) := by
      apply sumCongrMem; intro p hp
      calc
        _ = sumOver permutations (fun q => if p=q then (if w=v then (1:C) else 0) else 0) := by
          apply sumCongrMem; intro q hq
          by_cases e : columns w p = columns v q
          · obtain ⟨rfl,rfl⟩ := columnsInj _ _ _ _ hp hq e
            simp [delta,sg]; cases oddPermutation p <;> simp <;> grind
          · by_cases h : p=q
            · subst q; have ne : w≠v := by intro hw; subst v; exact e rfl
              simp [delta,e,ne] <;> grind
            · simp [delta,e,h] <;> grind
        _ = _ := sumOnIndex permutations p (fun _ => if w=v then (1:C) else 0)
          complete_basis_counts.2.2.2 hp
    _ = _ := sumConst24 _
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
theorem orderedComplexGram (xs : List S) (A : S → Fin 7 → ComplexScalar R)
    (orth : ∀ i j, sumOver xs (fun s => ComplexScalar.star (A s i) * A s j) = if i=j then 1 else 0)
    (w v : Wedge7) :
    sumOver (fourIndices xs) (fun r => ComplexScalar.star (minor4 A (position r) w) * minor4 A (position r) v) =
      24*(if w=v then 1 else 0) := by
  simp only [starMinor]
  exact orderedOrthonormal xs _ A orth w v
theorem exteriorPairing {α : Type} (rs : List α) (rows : α → Fin 4 → S)
    (A : S → Fin 7 → ComplexScalar R) (u v : Wedge7 → ComplexScalar R) :
    sumOver rs (fun r => ComplexScalar.star (exteriorLift rows A u r) * exteriorLift rows A v r) =
      sumOver wedges (fun i => sumOver wedges (fun j => (ComplexScalar.star (u i) * v j) *
        sumOver rs (fun r => ComplexScalar.star (minor4 A (rows r) i) * minor4 A (rows r) j))) := by
  simp only [exteriorLift,starSum,ComplexScalar.star_mul,sumProduct]
  rw [sumOverSwap]
  apply sumOverCongr; intro i
  rw [sumOverSwap]
  apply sumOverCongr; intro j
  rw [sumOverMulLeft]
  apply sumOverCongr; intro r; grind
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
theorem sortedComplexGram [DecidableEq S] (sites : List S) (complete : ∀ s, s∈sites)
    (unique : sites.Nodup) (key : S → Nat) (inj : ∀ a b, key a = key b → a=b)
    (A : S → Fin 7 → ComplexScalar R)
    (orth : ∀ i j, sumOver sites (fun s => ComplexScalar.star (A s i) * A s j) = if i=j then 1 else 0)
    (w v : Wedge7) :
    sumOver ((fourIndices sites).filter (increasing key))
      (fun r => ComplexScalar.star (minor4 A (position r) w) * minor4 A (position r) v) = if w=v then 1 else 0 := by
  have eq := orderedComplexGram sites A orth w v
  simp only [starMinor] at eq ⊢
  rw [signedMinorSorted sites complete unique key inj complexNoTwo] at eq
  exact cancelComplex24 eq
theorem exteriorIsometry [DecidableEq S] (sites : List S) (complete : ∀ s, s∈sites)
    (unique : sites.Nodup) (key : S → Nat) (inj : ∀ a b, key a = key b → a=b)
    (A : S → Fin 7 → ComplexScalar R)
    (orth : ∀ i j, sumOver sites (fun s => ComplexScalar.star (A s i) * A s j) = if i=j then 1 else 0)
    (u v : Wedge7 → ComplexScalar R) :
    sumOver ((fourIndices sites).filter (increasing key))
      (fun r => ComplexScalar.star (exteriorLift position A u r) * exteriorLift position A v r) =
      sumOver wedges (fun w => ComplexScalar.star (u w) * v w) := by
  rw [exteriorPairing]; apply sumOverCongr; intro i
  simp only [sortedComplexGram sites complete unique key inj A orth]
  calc
    _ = sumOver wedges (fun j => if i=j then ComplexScalar.star (u i)*v j else 0) := by
      apply sumOverCongr; intro j
      by_cases e : i=j <;> simp [e] <;> grind
    _ = _ := sumOnIndex _ i (fun j => ComplexScalar.star (u i)*v j) wedgesNodup (memWedges i)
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
private theorem physicalEnumeration (n : Nat) :
    ((PhysicalWedges.coords n).map Subtype.val).Perm
      ((fourIndices (qubitIndices n)).filter (increasing (PlaneOrientation.label n))) := by
  letI : DecidableEq (Basis n) := cubeDecEq n
  have left : ((PhysicalWedges.coords n).map Subtype.val).Nodup :=
    List.Pairwise.map Subtype.val (fun _ _ ne e => ne (Subtype.ext e)) (PhysicalWedges.coordsNodup _)
  have nd := HyperplaneIncidence.normalsNodup n
  have tw := pairsNodup (qubitIndices n) (qubitIndices n) nd nd
  have four : (fourIndices (qubitIndices n)).Nodup := pairsNodup _ _ tw tw
  have right : ((fourIndices (qubitIndices n)).filter (increasing (PlaneOrientation.label n))).Nodup :=
    four.filter (increasing (PlaneOrientation.label n))
  apply List.perm_iff_count.mpr
  intro r
  rw [left.count,right.count]
  have full : r ∈ fourIndices (qubitIndices n) :=
    pairMember (pairMember (qubitIndicesComplete _) (qubitIndicesComplete _))
      (pairMember (qubitIndicesComplete _) (qubitIndicesComplete _))
  by_cases hs : PlaneOrientation.Increasing r
  · let u : PhysicalWedges.Coordinate n := ⟨r,hs⟩
    have l : r ∈ (PhysicalWedges.coords n).map Subtype.val :=
      List.mem_map.mpr ⟨u,PhysicalWedges.memCoords u,rfl⟩
    have b : increasing (PlaneOrientation.label n) r = true := decide_eq_true hs
    have h := List.mem_filter.mpr ⟨full,b⟩
    simp only [if_pos l,if_pos h]
  · have l : r ∉ (PhysicalWedges.coords n).map Subtype.val := by
      rintro h; obtain ⟨u,_,rfl⟩ := List.mem_map.mp h; exact hs u.property
    have b : increasing (PlaneOrientation.label n) r = false := decide_eq_false hs
    simp [l,b]
theorem physicalIsometry (n : Nat) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : ∀ i j, sumOver (qubitIndices n) (fun s => ComplexScalar.star (A s i) * A s j) = if i=j then 1 else 0)
    (u v : Wedge7 → ComplexScalar R) :
    sumOver (PhysicalWedges.coords n) (fun r =>
      ComplexScalar.star (exteriorLift (fun t : PhysicalWedges.Coordinate n => position t.val) A u r) *
        exteriorLift (fun t : PhysicalWedges.Coordinate n => position t.val) A v r) =
      sumOver wedges (fun w => ComplexScalar.star (u w) * v w) := by
  letI : DecidableEq (Basis n) := cubeDecEq n
  let f (r : Four (Basis n)) := ComplexScalar.star (exteriorLift position A u r) * exteriorLift position A v r
  have transport := sumPerm (physicalEnumeration n) f
  calc
    _ = sumOver ((fourIndices (qubitIndices n)).filter (increasing (PlaneOrientation.label n))) f := by
      simpa only [f,exteriorLift,sumOver,List.map_map,Function.comp_def] using transport
    _ = _ := exteriorIsometry (qubitIndices n) qubitIndicesComplete (HyperplaneIncidence.normalsNodup n)
      (PlaneOrientation.label n) (PlaneOrientation.labelInjective n) A orth u v
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem reSum {α : Type} (xs : List α) (f : α → ComplexScalar R) :
    (sumOver xs f).re = sumOver xs (fun x => (f x).re) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change (f a + sumOver xs f).re = _; rw [ComplexScalar.re_add,ih]; rfl
theorem physicalNormIsometry (n : Nat) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : ∀ i j, sumOver (qubitIndices n) (fun s => ComplexScalar.star (A s i) * A s j) = if i=j then 1 else 0)
    (v : Wedge7 → ComplexScalar R) :
    sumOver (PhysicalWedges.coords n) (fun r =>
      normSq (exteriorLift (fun t : PhysicalWedges.Coordinate n => position t.val) A v r)) =
    sumOver wedges (fun w => normSq (v w)) := by
  have h := congrArg ComplexScalar.re (physicalIsometry n A orth v v)
  simpa only [reSum,ComplexScalar.re_star_mul_self] using h
end OrderedComplex
end RankSeven.ExteriorIsometry
end

section
namespace RankSeven.Compression
open Lean.Grind
open Pauli (sumOver sumOverCongr sumOverAdd sumOverMulLeft sumOverMulRight sumOverSwap)
variable {R α : Type} [Lean.Grind.CommRing R]
structure ComplexCoordinates (α R : Type) where
  realPart : α → R
  imagPart : α → R
namespace ComplexCoordinates
def inner (indices : List α) (v w : ComplexCoordinates α R) : R :=
  sumOver indices fun i => v.realPart i * w.realPart i + v.imagPart i * w.imagPart i
def basis [DecidableEq α] (i : α) : ComplexCoordinates α R :=
  ⟨fun j => if i = j then 1 else 0, fun _ => 0⟩
private theorem sumZero (indices : List α) : sumOver indices (fun _ => (0 : R)) = 0 := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
    change (0 : R) + sumOver rest (fun _ => 0) = 0
    grind
private theorem sumSelect [DecidableEq α] (indices : List α) (i : α) (f : α → R)
    (unique : indices.Nodup) (member : i ∈ indices) :
    sumOver indices (fun j => if i = j then f j else 0) = f i := by
  induction indices with
  | nil => cases member
  | cons j rest ih =>
    obtain ⟨fresh, uniqueTail⟩ := List.nodup_cons.mp unique
    by_cases equal : i = j
    · subst j
      have zeroTail : sumOver rest (fun j => if i = j then f j else 0) = (0 : R) := by
        have terms : (rest.map fun j => if i = j then f j else 0) = rest.map (fun _ => 0) := by
          apply List.map_congr_left
          intro j inRest
          have unequal : ¬ i = j := fun same => fresh (same ▸ inRest)
          simp [unequal]
        calc
          _ = sumOver rest (fun _ => (0 : R)) := by
            unfold sumOver
            rw [terms]
          _ = 0 := sumZero rest
      change (if i = i then f i else 0) + sumOver rest (fun j => if i = j then f j else 0) = f i
      rw [if_pos rfl, zeroTail]
      grind
    · have inTail : i ∈ rest := by
        rcases List.mem_cons.mp member with same | tail
        · exact False.elim (equal same)
        · exact tail
      change (if i = j then f j else 0) + sumOver rest (fun j => if i = j then f j else 0) = f i
      rw [if_neg equal, ih uniqueTail inTail]
      grind
theorem innerBasisLeft [DecidableEq α] (indices : List α) (unique : indices.Nodup)
    (i : α) (member : i ∈ indices) (v : ComplexCoordinates α R) :
    inner indices (basis i) v = v.realPart i := by
  unfold inner
  rw [← sumSelect indices i v.realPart unique member]
  apply sumOverCongr
  intro j
  unfold basis
  by_cases equal : i = j <;> simp [equal] <;> grind
theorem basisNorm [DecidableEq α] (indices : List α) (unique : indices.Nodup)
    (i : α) (member : i ∈ indices) :
    inner indices (basis (R := R) i) (basis i) = 1 := by
  rw [innerBasisLeft indices unique i member]
  simp [basis]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end ComplexCoordinates
def HermitianEntries.act (entries : HermitianEntries α R) (indices : List α)
    (v : ComplexCoordinates α R) : ComplexCoordinates α R :=
  ⟨fun i => sumOver indices fun j =>
      entries.realPart i j * v.realPart j - entries.imagPart i j * v.imagPart j,
    fun i => sumOver indices fun j =>
      entries.realPart i j * v.imagPart j + entries.imagPart i j * v.realPart j⟩
theorem HermitianEntries.actBasis [DecidableEq α] (entries : HermitianEntries α R)
    (indices : List α) (unique : indices.Nodup) (i : α) (member : i ∈ indices) :
    entries.act indices (ComplexCoordinates.basis i) =
      ⟨fun j => entries.realPart j i, fun j => entries.imagPart j i⟩ := by
  have realColumn (j : α) :
      (entries.act indices (ComplexCoordinates.basis i)).realPart j =
        entries.realPart j i := by
    unfold act
    simp only [ComplexCoordinates.basis]
    rw [← ComplexCoordinates.sumSelect indices i (entries.realPart j) unique member]
    apply sumOverCongr
    intro k
    by_cases equal : i = k <;> simp [equal] <;> grind
  have imagColumn (j : α) :
      (entries.act indices (ComplexCoordinates.basis i)).imagPart j =
        entries.imagPart j i := by
    unfold act
    simp only [ComplexCoordinates.basis]
    rw [← ComplexCoordinates.sumSelect indices i (entries.imagPart j) unique member]
    apply sumOverCongr
    intro k
    by_cases equal : i = k <;> simp [equal] <;> grind
  cases output : entries.act indices (ComplexCoordinates.basis i) with
  | mk re im =>
    congr
    · funext j
      simpa [output] using (realColumn j)
    · funext j
      simpa [output] using (imagColumn j)
theorem HermitianEntries.basisQuadratic [DecidableEq α] (entries : HermitianEntries α R)
    (indices : List α) (unique : indices.Nodup) (i : α) (member : i ∈ indices) :
    ComplexCoordinates.inner indices (ComplexCoordinates.basis i)
      (entries.act indices (ComplexCoordinates.basis i)) = entries.realPart i i := by
  rw [ComplexCoordinates.innerBasisLeft indices unique i member, entries.actBasis indices unique i member]
variable [LE R]
def HermitianEntries.IsCoordinateEffect (entries : HermitianEntries α R) (indices : List α) : Prop :=
  ∀ v : ComplexCoordinates α R,
    0 ≤ ComplexCoordinates.inner indices v (entries.act indices v) ∧
      ComplexCoordinates.inner indices v (entries.act indices v) ≤
        ComplexCoordinates.inner indices v v
theorem HermitianEntries.effectDiagonalBounds [DecidableEq α] (entries : HermitianEntries α R)
    (indices : List α) (unique : indices.Nodup) (effect : entries.IsCoordinateEffect indices)
    (i : α) (member : i ∈ indices) :
    0 ≤ entries.realPart i i ∧ entries.realPart i i ≤ 1 := by
  have bound := effect (ComplexCoordinates.basis i)
  rw [entries.basisQuadratic indices unique i member,
    ComplexCoordinates.basisNorm indices unique i member] at bound
  exact bound
variable [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
open ExteriorCuts (Wedge7 wedges)
end RankSeven.Compression
end
section
namespace RankSeven.ExteriorCompressionEffect
open Lean.Grind Pauli Compression HyperplaneInduction
open ComplexScalar (star ofReal normSq)
open ExteriorCuts (Wedge7 wedges)
variable {R α β γ ι : Type} [Lean.Grind.CommRing R]
def applyMatrix (xs : List β) (A : α → β → ComplexScalar R) (v : β → ComplexScalar R) (a : α) :
    ComplexScalar R := sumOver xs (fun b => A a b * v b)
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
private theorem reSum (xs : List α) (f : α → ComplexScalar R) :
    (sumOver xs f).re = sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a + sumOver xs f).re = (f a).re + sumOver xs (fun i => (f i).re)
    rw [ComplexScalar.re_add, ih]
private theorem imSum (xs : List α) (f : α → ComplexScalar R) :
    (sumOver xs f).im = sumOver xs (fun i => (f i).im) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a + sumOver xs f).im = (f a).im + sumOver xs (fun i => (f i).im)
    rw [ComplexScalar.im_add, ih]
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
private def innerC (xs : List α) (u v : α → ComplexScalar R) : ComplexScalar R :=
  sumOver xs (fun i => ComplexScalar.star (u i) * v i)
private theorem applyProduct (source : List γ) (middle : List β)
    (A : α → β → ComplexScalar R) (B : β → γ → ComplexScalar R) (v : γ → ComplexScalar R) :
    applyMatrix source (matMul middle A B) v = applyMatrix middle A (applyMatrix source B v) := by
  funext a
  exact congrFun (congrFun (matMulAssoc middle source A B (fun i (_ : Unit) => v i)) a) ()
private theorem innerDagger (source : List β) (ambient : List α) (L : α → β → ComplexScalar R)
    (v : β → ComplexScalar R) (u : α → ComplexScalar R) :
    innerC source v (applyMatrix ambient (dagger L) u) = innerC ambient (applyMatrix source L v) u := by
  unfold innerC applyMatrix dagger
  simp only [sumOverMulLeft, starSum, sumOverMulRight]
  rw [sumOverSwap source ambient]
  apply sumOverCongr
  intro a
  apply sumOverCongr
  intro i
  rw [ComplexScalar.star_mul]
  grind
private theorem innerScale (xs : List α) (scale : R) (v u : α → ComplexScalar R) :
    innerC xs v (fun i => ofReal scale * u i) = ofReal scale * innerC xs v u := by
  unfold innerC
  rw [sumOverMulLeft]
  apply sumOverCongr
  intro i
  grind
private theorem applyNormalized (source : List ι) (ambient : List α) (K : α × α → R)
    (L : α → ι → ComplexScalar R) (scale : R) (v : ι → ComplexScalar R) :
    applyMatrix source (normalizedMatrix ambient K L scale) v =
      fun i => ofReal scale * applyMatrix source (pullback ambient K L) v i := by
  funext i
  unfold applyMatrix normalizedMatrix
  rw [sumOverMulLeft]
  apply sumOverCongr
  intro j
  grind
private theorem ambientInner (xs : List α) (K : α × α → R) (z : α → ComplexScalar R) :
    (innerC xs z (applyMatrix xs (realMatrix K) z)).re = quadratic xs K z := by
  unfold innerC applyMatrix quadratic productIndices
  rw [reSum, sumOverFlatMap]
  apply sumOverCongr
  intro a
  rw [sumOverMulLeft, reSum]
  simp only [sumOver, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp only [realWeight,realMatrix,ComplexScalar.re_mul,ComplexScalar.im_mul,
    ComplexScalar.re_star, ComplexScalar.im_star, ComplexScalar.re_ofReal, ComplexScalar.im_ofReal]
  grind
def asColumn (v : ComplexCoordinates ι R) (i : ι) : ComplexScalar R :=
  ⟨v.realPart i, v.imagPart i⟩
private theorem entriesAct (source : List ι) (ambient : List α) (K : α × α → R)
    (symm : ∀ a b, K (a,b) = K (b,a)) (L : α → ι → ComplexScalar R) (scale : R)
    (v : ComplexCoordinates ι R) :
    asColumn ((normalizedEntries ambient K symm L scale).act source v) =
      applyMatrix source (normalizedMatrix ambient K L scale) (asColumn v) := by
  funext i
  apply ComplexScalar.ext
  · unfold applyMatrix
    rw [reSum]
    rfl
  · unfold applyMatrix
    rw [imSum]
    rfl
private theorem innerCoordinates (source : List ι) (v w : ComplexCoordinates ι R) :
    ComplexCoordinates.inner source v w = (innerC source (asColumn v) (asColumn w)).re := by
  unfold ComplexCoordinates.inner innerC
  rw [reSum]
  apply sumOverCongr
  intro i
  simp only [asColumn, ComplexScalar.re_mul, ComplexScalar.re_star, ComplexScalar.im_star]
  grind
theorem normalizedEntries_quadratic (source : List ι) (ambient : List α) (K : α × α → R)
    (symm : ∀ a b, K (a,b) = K (b,a)) (L : α → ι → ComplexScalar R) (scale : R)
    (v : ComplexCoordinates ι R) :
    ComplexCoordinates.inner source v ((normalizedEntries ambient K symm L scale).act source v) =
      scale * quadratic ambient K (applyMatrix source L (asColumn v)) := by
  rw [innerCoordinates, entriesAct, applyNormalized, innerScale]
  unfold pullback
  rw [applyProduct, applyProduct, innerDagger]
  rw [ComplexScalar.re_mul, ComplexScalar.re_ofReal, ComplexScalar.im_ofReal, ambientInner]
  grind
theorem innerSelf_eq_norm (xs : List ι) (v : ComplexCoordinates ι R) :
    ComplexCoordinates.inner xs v v = sumOver xs (fun i => normSq (asColumn v i)) := by
  apply sumOverCongr
  intro i
  simp [asColumn, ComplexScalar.normSq]
  grind
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem normalizedEntries_effect (source : List ι) (ambient : List α) (K : α × α → R)
    (symm : ∀ a b, K (a,b) = K (b,a)) (L : α → ι → ComplexScalar R) (scale q : R)
    (scaleNonnegative : 0 ≤ scale) (inverse : scale * q = 1)
    (isometry : ∀ v : ι → ComplexScalar R, sumOver ambient (fun a => normSq (applyMatrix source L v a)) =
        sumOver source (fun i => normSq (v i)))
    (positive : ∀ v : ι → ComplexScalar R, 0 ≤ quadratic ambient K (applyMatrix source L v))
    (bounded : ∀ v : ι → ComplexScalar R, quadratic ambient K (applyMatrix source L v) ≤
      q * sumOver ambient (fun a => normSq (applyMatrix source L v a))) :
    (normalizedEntries ambient K symm L scale).IsCoordinateEffect source := by
  intro v
  rw [normalizedEntries_quadratic, innerSelf_eq_norm]
  refine ⟨Lean.Grind.OrderedRing.mul_nonneg scaleNonnegative (positive _), ?_⟩
  have hi := bounded (asColumn v)
  rw [isometry] at hi
  have prod := Lean.Grind.OrderedRing.mul_nonneg scaleNonnegative
    (show 0 ≤ q * sumOver source (fun i => normSq (asColumn v i)) -
      quadratic ambient K (applyMatrix source L (asColumn v)) by grind)
  have cancel := congrArg (fun t => t * sumOver source (fun i => normSq (asColumn v i))) inverse
  grind
theorem normalizedExteriorEffect {S : Type} (ambient : List α) (rows : α → Fin 4 → S)
    (K : α × α → R) (symm : ∀ a b, K (a,b) = K (b,a)) (A : S → Fin 7 → ComplexScalar R)
    (scale q : R) (scaleNonnegative : 0 ≤ scale) (inverse : scale * q = 1)
    (isometry : ∀ v : Wedge7 → ComplexScalar R,
      sumOver ambient (fun a => normSq (exteriorLift rows A v a)) = sumOver wedges (fun i => normSq (v i)))
    (positive : ∀ v : Wedge7 → ComplexScalar R, 0 ≤ quadratic ambient K (exteriorLift rows A v))
    (bounded : ∀ v : Wedge7 → ComplexScalar R, quadratic ambient K (exteriorLift rows A v) ≤
      q * sumOver ambient (fun a => normSq (exteriorLift rows A v a))) :
    (normalizedEntries ambient K symm (fun a w => minor4 A (rows a) w) scale).IsCoordinateEffect wedges :=
  normalizedEntries_effect wedges ambient K symm _ scale q scaleNonnegative inverse isometry positive bounded
end Order
end RankSeven.ExteriorCompressionEffect
end
section
namespace RankSeven.PhysicalCompressionEffect
open Lean.Grind Pauli Compression HyperplaneInduction PhysicalWedges
open ExteriorCuts (Wedge7 wedges)
open ExteriorCompressionEffect (normalizedEntries normalizedExteriorEffect)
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
theorem inverseWeightNonnegative (k : Nat) : 0 ≤ inverseWeight R k := by
  have two : 0 ≤ (2:R) := by grind
  have power (j : Nat) : 0 ≤ (2:R)^j := by
    induction j with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_le_one
    | succ j ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih two
  exact power (k+1)
theorem rankSevenPhysicalEffect (half : R) (halfUnit : 2*half = 1)
    (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R) (orth : OrthonormalFrame A) :
    (physicalEntries half halfUnit k A).IsCoordinateEffect wedges := by
  apply normalizedExteriorEffect (coords (k+3)) wedgeRows (physicalKernel half)
    (PhysicalExteriorPositivity.physicalKernel_symmetric half halfUnit) A (inverseWeight R k)
    (weight half (k+3))
    (inverseWeightNonnegative k) (inverseWeight_mul_weight half halfUnit k)
  · intro v
    exact ExteriorIsometry.physicalNormIsometry (k+3) A orth v
  · intro v
    exact PhysicalExteriorPositivity.physicalKernel_nonnegative half halfUnit _ _
  · exact PhysicalExteriorCompression.rankSevenPauliKernelUpper half halfUnit k A
end Order
end RankSeven.PhysicalCompressionEffect
end

section
namespace RankSeven.RectangularPairedReduction
open Lean.Grind Pauli PhysicalPairedReduction ComplexPauliMoment
open ComplexScalar (star ofReal imaginaryUnit)
variable {R α β ι : Type} [Lean.Grind.CommRing R]
def scaleMatrix (c : ComplexScalar R) (A : α → β → ComplexScalar R) : α → β → ComplexScalar R :=
  fun i j => c * A i j
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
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
theorem alternatingColumn (K : Four α → Four β → C) (eqv : Equivariant K) (x : Four α) (y : Four β)
    (p : Perm) (hp : p∈permutations) :
    rawBlock .antisymmetric K x (reorder y p) = Int.cast (R:=C) (coefficient .antisymmetric p) *
      rawBlock .antisymmetric K x y := by
  rw [alternatingRight K eqv,alternatingRight K eqv,alternatingRow _ p hp]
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
open FourCopySectors
open ExteriorPauliBase (permutations oddPermutation)
open GenericExteriorKernel (reorder position position_reorder)
end RankSeven.SymmetricDefect
end

section
namespace RankSeven.MixedDefect
open Lean.Grind Pauli ComplexScalar
variable {R α : Type} [Lean.Grind.CommRing R]
def idEntry [DecidableEq α] (i j : α) : ComplexScalar R := if i=j then 1 else 0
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
theorem oddWordsNodup (n : Nat) : (oddWords n).Nodup :=
  (allWordsNodup n).filter oddWord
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
section Sectors
open FourCopySectors ExteriorPauliBase
open RectangularPairedReduction (scaleMatrix)
end Sectors
end RankSeven.PhysicalMixedFrame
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
private def mapSites (f : α → β) (x : Four α) : Four β :=
  ((f x.1.1,f x.1.2),(f x.2.1,f x.2.2))
private theorem mapReorder (f : α → β) (x : Four α) (p : Permutation) :
    mapSites f (reorder x p) = reorder (mapSites f x) p := by
  have h (j : Fin 4) : f (position x j) = position (mapSites f x) j := by
    have four : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
    rcases four j with h|h|h|h <;> subst j <;> rfl
  unfold mapSites reorder
  simp only [h]; rfl
private theorem sumPairs (xs : List α) (ys : List β) (f : α × β → C) :
    sumOver (productIndices xs ys) f = sumOver xs (fun a => sumOver ys (fun b => f (a,b))) := by
  unfold productIndices; rw [sumOverFlatMap]
  apply sumOverCongr; intro a; simp [sumOver,List.map_map,Function.comp_def]
private theorem sumFour (xs : List α) (f : Four α → C) :
    sumOver (fourIndices xs) f = sumOver xs (fun a => sumOver xs (fun b =>
      sumOver xs (fun c => sumOver xs (fun d => f ((a,b),(c,d)))))) := by
  simp only [fourIndices,sumPairs]
private theorem fourFactor (xs : List α) (ys : List β) (f : Four α → C) (g : Four β → C) :
    sumOver (fourIndices (productIndices xs ys)) (fun x => f (mapSites Prod.fst x)*g (mapSites Prod.snd x)) =
      sumOver (fourIndices xs) f * sumOver (fourIndices ys) g := by
  simp only [sumFour,mapSites]
  let F (a b c : α) := sumOver xs (fun d => f ((a,b),(c,d)))
  let G (a b c : β) := sumOver ys (fun d => g ((a,b),(c,d)))
  have last (a b c : α×β) := factorProductSum xs ys (fun d => f ((a.1,b.1),(c.1,d))) (fun d => g ((a.2,b.2),(c.2,d)))
  simp only [last]
  have prev (a b : α×β) := factorProductSum xs ys (F a.1 b.1) (G a.2 b.2)
  simp only [F,G] at prev
  simp only [prev]
  have second (a : α×β) := factorProductSum xs ys (fun b => sumOver xs (F a.1 b)) (fun b => sumOver ys (G a.2 b))
  simp only [F,G] at second
  simp only [second]
  exact factorProductSum xs ys (fun a => sumOver xs (fun b => sumOver xs (F a b))) (fun a => sumOver ys (fun b => sumOver ys (G a b)))
private def axisDouble (a : Axis) (x : Four Bool) : Int :=
  axisSign a * entry 1 a x.1.1 x.1.2 * entry 1 a x.2.1 x.2.2
private def wordDouble : {n : Nat} → Word n → Four (Basis n) → Int
  | _, .empty, _ => 1
  | _, .cons a w, x => axisDouble a (firstBits x) * wordDouble w (remainingBits x)
private theorem axisDoubleEntry (a : Axis) (x : Four Bool) :
    Int.cast (R:=ComplexScalar R) (axisDouble a x) =
      entry imaginaryUnit a x.1.1 x.1.2 * entry imaginaryUnit a x.2.1 x.2.2 := by
  rcases x with ⟨⟨x,y⟩,z,t⟩
  cases a <;> cases x <;> cases y <;> cases z <;> cases t <;>
    simp [axisDouble,entry,axisSign] <;> grind only [imaginaryUnit_sq]
private theorem wordDoubleEntry {n : Nat} (a : Word n) (x : Four (Basis n)) :
    Int.cast (R:=ComplexScalar R) (wordDouble a x) = doubledWord a x := by
  induction a with
  | empty => simp [wordDouble,doubledWord,PhysicalMixedFrame.form,wordEntry,Lean.Grind.Ring.intCast_one] <;> grind only
  | cons a w ih =>
    rw [wordDouble,Lean.Grind.Ring.intCast_mul,axisDoubleEntry,ih]
    have reorderFactors (j k l m : ComplexScalar R) : (j*k)*(l*m) = (j*l)*(k*m) := by grind only
    exact reorderFactors _ _ _ _
private def paired (p : Permutation) : Bool := p.1.1.val/2 == p.1.2.val/2
private def bitGram (p : Permutation) (a b : Axis) : Int :=
  sumOver (fourIndices [false,true]) (fun x => axisDouble a x * axisDouble b (reorder x p))
private def flipA (p : Permutation) : Bool :=
  if paired p then oddPermutation p else decide (bitGram p .y .identity < 0)
private def flipB (p : Permutation) : Bool := !paired p && decide (bitGram p .identity .y < 0)
private def orient (reverse : Bool) (z : Int) : Int := if reverse then z else 1
private def localGram (p : Permutation) (a b : Axis) : Int :=
  orient (flipA p) (axisSign a) * orient (flipB p) (axisSign b) *
    (if paired p then (if a=b then 4 else 0) else 2 * phase (axisAnti a b))
private def axes : List Axis := [.identity,.x,.y,.z]
private theorem bitGramTable : permutations.all (fun p => axes.all (fun a => axes.all (fun b =>
    bitGram p a b == localGram p a b))) = true := by decide
private theorem gramBit (p : Permutation) (hp : p∈permutations) (a b : Axis) :
    bitGram p a b = localGram p a b := by
  have mem (s : Axis) : s∈axes := by cases s <;> decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp bitGramTable p hp) a (mem a)) b (mem b))
private def gramAt {n : Nat} (p : Permutation) (a b : Word n) : Int :=
  sumOver (fourIndices (qubitIndices n)) (fun x => wordDouble a x * wordDouble b (reorder x p))
private theorem gramAtCons {n : Nat} (p : Permutation) (a b : Axis) (v w : Word n) :
    gramAt p (.cons a v) (.cons b w) = bitGram p a b * gramAt p v w := by
  unfold gramAt bitGram
  rw [qubitIndices,←fourFactor]
  apply sumOverCongr; intro x
  have left : firstBits (reorder x p) = reorder (firstBits x) p := mapReorder Prod.fst x p
  have right : remainingBits (reorder x p) = reorder (remainingBits x) p := mapReorder Prod.snd x p
  simp only [wordDouble,left,right]
  have reorderFactors (j k l m : Int) : (j*k)*(l*m) = (j*l)*(k*m) := by grind only
  exact reorderFactors _ _ _ _
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
private theorem orientMul (b : Bool) (v w : Int) : orient b (v*w) = orient b v * orient b w := by
  cases b <;> simp [orient]
private theorem gramPermutation {n : Nat} (p : Permutation) (hp : p∈permutations) (v w : Word n) :
    gramAt p v w = orient (flipA p) (wordSign v) * orient (flipB p) (wordSign w) *
      (if paired p then (if v=w then 4^n else 0) else 2^n * chi v w) := by
  induction v with
  | empty =>
    cases w; unfold gramAt
    cases h : paired p <;> cases ha : flipA p <;> cases hb : flipB p <;>
      simp [wordDouble,wordSign,chi,anti,phase,orient,fourIndices,qubitIndices,productIndices,sumOver] <;> rfl
  | cons a v ih =>
    cases w with | cons b w =>
      rw [gramAtCons,gramBit p hp,ih w]
      simp only [localGram,wordSign,orientMul,SymmetricDefect.chiCons]
      cases h : paired p <;> by_cases ab : a=b <;> by_cases vw : v=w <;>
        simp [ab,vw,Int.pow_succ] <;> grind only
private theorem castSum (xs : List α) (f : α → Int) :
    Int.cast (R:=C) (sumOver xs f) = sumOver xs (fun x => Int.cast (R:=C) (f x)) := by
  induction xs with
  | nil => exact Lean.Grind.Ring.intCast_zero
  | cons x xs ih =>
    change Int.cast (f x + sumOver xs f) = (Int.cast (f x) : C) + sumOver xs _
    rw [Lean.Grind.Ring.intCast_add,ih]
private theorem realInt (j : Int) : ComplexScalar.star (Int.cast (R:=ComplexScalar R) j) = Int.cast j :=
  (scalarConjugation (R:=R)).fixesInteger _
private theorem castDimension (n : Nat) :
    Int.cast (R:=C) ((2:Int)^n) = (2:C)^n ∧
    Int.cast (R:=C) ((4:Int)^n) = (2:C)^n*(2:C)^n := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.one_mul]; trivial
  | succ n ih =>
    simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Ring.intCast_mul,ih.1,ih.2,
      show Int.cast (R:=C) (2:Int) = (2:C) from Lean.Grind.Ring.intCast_ofNat 2,
      show Int.cast (R:=C) (4:Int) = (4:C) from Lean.Grind.Ring.intCast_ofNat 4]
    constructor <;> grind only
theorem doubledWordOrthogonal {n : Nat} (a b : Word n) :
    sumOver (fourIndices (qubitIndices n)) (fun x => ComplexScalar.star (doubledWord (R:=R) a x) * doubledWord b x) =
      (2:ComplexScalar R)^n*(2:ComplexScalar R)^n * MixedDefect.idEntry a b := by
  have table := gramPermutation ident (by decide) a b
  have p0 : paired ident=true := by decide
  have p1 : flipA ident=false := by decide
  have p2 : flipB ident=false := by decide
  simp only [p0,p1,p2,orient,ite_true,Bool.false_eq_true,ite_false,Int.one_mul] at table
  have result := congrArg (Int.cast (R:=ComplexScalar R)) table
  rw [gramAt,castSum] at result
  have term (x : Four (Basis n)) : Int.cast (R:=ComplexScalar R) (wordDouble a x * wordDouble b (reorder x ident)) =
      ComplexScalar.star (doubledWord a x)*doubledWord b x := by
    rw [Lean.Grind.Ring.intCast_mul,←wordDoubleEntry,realInt,←wordDoubleEntry]
    rfl
  rw [sumOverCongr _ term] at result
  rw [result]
  by_cases e : a=b <;> simp [e,MixedDefect.idEntry,castDimension] <;> grind only
end PauliGram
end RankSeven.WedgeSquareIntertwiner
end

section
namespace RankSeven.AntiPairIncidence
open Lean.Grind Pauli
open SymmetricDefect (anti)
variable {R : Type} [Lean.Grind.CommRing R]
theorem wordsComplete {n : Nat} (a : Word n) : a∈words n := by
  induction a with
  | empty => exact List.mem_cons_self
  | cons a w ih =>
    apply List.mem_flatMap.mpr; refine ⟨w,ih,?_⟩; cases a <;> simp
end RankSeven.AntiPairIncidence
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
private theorem sumLe {α : Type} [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (xs : List α) (f g : α → R) (h : ∀ i,f i≤ g i) : sumOver xs f≤ sumOver xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons a xs ih => change f a+sumOver xs f≤ g a+sumOver xs g; have eq := h a; grind only
theorem rowMassCapacity [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (half : R) (unit : 2*half=1) {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (u : Triple (Fin 7)) (du : distinct u) :
    2*sumOver (List.finRange 7) (fun j => rowMass half A (extend u j)) ≤ 3*(4*half^n) := by
  rw [←oneHoleFrameMass half unit A orth u du]; unfold rowMass
  rw [sumOverSwap]; simp only [coefficientFromLeg]
  have bound (p : Word n) := frameBessel (List.finRange 7) (qubitIndices n) (List.nodup_finRange 7)
    (fun j => List.mem_finRange j) A orth (fun t => leg half A u t p)
  have e := sumLe (MixedDefect.oddWords n) _ _ bound
  grind only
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
theorem massReorder {n : Nat} (half : R) (unit : 2*half=1)
    (A : Basis n → Fin 7 → ComplexScalar R) (v : Four (Fin 7)) (p : Perm) (hp : p∈permutations) :
    2*rowMass half A (reorder v p)=2*rowMass half A v := by
  rw [rowMass_eq_raw half unit,rowMass_eq_raw half unit]
  let T := FrameExteriorSector.frameTwirl half A
  let s : ComplexScalar R := Int.cast (coefficient .antisymmetric p)
  have h := AlternatingTrace.alternatingRow (fun z => T z (reorder v p)) p hp v
  change rawBlock .antisymmetric T (reorder v p) (reorder v p)=s*rawBlock .antisymmetric T v (reorder v p) at h
  rw [AlternatingTrace.alternatingColumn T (frameEquiv half A) v v p hp] at h
  have sq : s*s=1 := by unfold s coefficient; cases oddPermutation p <;> simp <;> grind only
  change _=s*(s*_) at h
  rw [←Lean.Grind.Semiring.mul_assoc,sq,Lean.Grind.Semiring.one_mul] at h
  exact congrArg (fun z : ComplexScalar R => 3*z.re) h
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
def occupied (w : Wedge7) (i : Fin 7) := w.i==i || w.j==i || w.k==i || w.m==i
def covers (u : Triple (Fin 7)) (w : Wedge7) := occupied w u.1.1 && occupied w u.1.2 && occupied w u.2
def outside (u : Triple (Fin 7)) (j : Fin 7) := j != u.1.1 && j != u.1.2 && j != u.2
def extra (u : Triple (Fin 7)) (w : Wedge7) : Fin 7 :=
  if outside u w.i then w.i else if outside u w.j then w.j else if outside u w.k then w.k else w.m
private def insertPermutation (u : Triple (Fin 7)) (j : Fin 7) : Perm :=
  if j< u.1.1 then ((3,0),(1,2)) else if j< u.1.2 then ((0,3),(1,2)) else if j< u.2 then ((0,1),(3,2)) else ((0,1),(2,3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3500000 in
private theorem incidence : ∀ a b c : Fin 7, a< b → b< c →
    let u : Triple (Fin 7) := ((a,b),c)
    ((wedges.filter (covers u)).map (extra u)).Perm ((List.finRange 7).filter (outside u)) ∧
      (wedges.filter (covers u)).all (fun w => decide (insertPermutation u (extra u w)∈permutations) &&
        decide (reorder (extend u (extra u w)) (insertPermutation u (extra u w))=sourceTuple w))=true := by decide
private theorem filtered {α : Type} (xs : List α) (p : α → Bool) (f : α → R) :
    sumOver (xs.filter p) f=sumOver xs (fun a => if p a then f a else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons]; cases h : p a <;> simp [h,sumOver] at ih ⊢ <;> grind only
theorem physicalTripleCapacity [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (half : R) (unit : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (a b c : Fin 7) (ab : a< b) (bc : b< c) :
    sumOver wedges (fun w => if covers ((a,b),c) w then (PhysicalCompressionEffect.physicalEntries half unit k A).realPart w w else 0) ≤ 1 := by
  let u : Triple (Fin 7) := ((a,b),c)
  let ws := wedges.filter (covers u)
  let f (w : Wedge7) := (PhysicalCompressionEffect.physicalEntries half unit k A).realPart w w
  let q := 4*half^(k+3)
  let m (i : Fin 7) := 2*rowMass half A (extend u i)
  have du : distinct u := by change a≠b ∧ a≠c ∧ b≠c; omega
  have inc := incidence a b c ab bc
  have each (w : Wedge7) (hw : w∈ws) : 3*q*f w=m (extra u w) := by
    have e := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inc.2 w hw)
    have z := massReorder half unit A (extend u (extra u w)) _ (_root_.of_decide_eq_true e.1)
    rw [_root_.of_decide_eq_true e.2,coordinateMass half unit k A] at z; exact z
  have eq : (3*q)*sumOver ws f=sumOver ((List.finRange 7).filter (outside u)) m := by
    rw [sumOverMulLeft]
    refine (congrArg List.sum (List.map_congr_left each)).trans ?_
    simpa only [sumOver,List.map_map,Function.comp_def] using (sumPerm inc.1 m)
  have pos (i : Fin 7) : 0≤ m i := by
    have h := Compression.sumOverNonnegative (MixedDefect.oddWords (k+3)) (fun p => normSq (columnCoef half A (extend u i) p))
      (fun _ _ => normSq_nonnegative _)
    change 0≤2*_ ; unfold rowMass; grind only
  have le : sumOver ((List.finRange 7).filter (outside u)) m≤ sumOver (List.finRange 7) m := by
    rw [filtered]; apply sumLe; intro j; cases outside u j <;> simp <;> exact pos j
  have cap := rowMassCapacity half unit A orth u du
  rw [sumOverMulLeft] at cap
  change sumOver (List.finRange 7) m≤3*q at cap
  have bound := Std.le_trans le cap
  rw [←eq] at bound
  have hp : 0< half := by grind only
  have power (j : Nat) : 0< half^j := by
    induction j with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_lt_one
    | succ j ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_pos ih hp
  have qp : 0< q := Lean.Grind.OrderedRing.mul_pos (by grind) (power _)
  have sp : 0<3*q := Lean.Grind.OrderedRing.mul_pos (by grind) qp
  change sumOver wedges (fun w => if covers u w then f w else 0)≤1
  rw [←filtered]; change sumOver ws f≤1
  by_cases h : sumOver ws f≤1
  · exact h
  · have bad := Lean.Grind.OrderedRing.mul_pos sp (show 0< sumOver ws f-1 by grind)
    grind only
end Frame
end RankSeven.PhysicalCutCapacities
end

section
namespace RankSeven.FiveShuffleCAR
open Lean.Grind Pauli ComplexScalar HyperplaneIncidence
abbrev Five (α : Type) := (α × α) × ((α × α) × α)
abbrev Perm := Five (Fin 5)
def atSlot {α : Type} (u : Five α) (i : Fin 5) : α :=
  if i=0 then u.1.1 else if i=1 then u.1.2 else if i=2 then u.2.1.1 else if i=3 then u.2.1.2 else u.2.2
def act {α : Type} (p : Perm) (u : Five α) : Five α :=
  ((atSlot u p.1.1,atSlot u p.1.2),(atSlot u p.2.1.1,atSlot u p.2.1.2),atSlot u p.2.2)
def ident : Perm := ((0,1),(2,3),4)
def firstSwap : Perm := ((0,2),(1,3),4)
def secondSwap : Perm := ((2,3),(0,1),4)
private theorem slots (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide
theorem actAt {α : Type} (u : Five α) (p : Perm) (i : Fin 5) : atSlot (act p u) i=atSlot u (atSlot p i) := by
  rcases slots i with rfl|rfl|rfl|rfl|rfl <;> rfl
theorem actCompose {α : Type} (p q : Perm) (u : Five α) : act q (act p u) = act (act q p) u := by
  apply Prod.ext
  · exact Prod.ext (actAt u p q.1.1) (actAt u p q.1.2)
  · exact Prod.ext (Prod.ext (actAt u p q.2.1.1) (actAt u p q.2.1.2)) (actAt u p q.2.2)
theorem actIdent {α : Type} (u : Five α) : act ident u=u := by rfl
def indices {α : Type} (xs : List α) : List (Five α) :=
  productIndices (productIndices xs xs) (productIndices (productIndices xs xs) xs)
private theorem permuteSum {α C : Type} [Lean.Grind.CommRing C] {xs ys : List α} (h : xs.Perm ys) (f : α → C) :
    sumOver xs f=sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e1 e2 => exact e1.trans e2
theorem changeVariables {α C : Type} [DecidableEq α] [Lean.Grind.CommRing C] (xs : List α) (nd : xs.Nodup) (full : ∀x,x∈xs)
    (p q : Perm) (pq : act q p=ident) (qp : act p q=ident) (f : Five α → C) :
    sumOver (indices xs) (fun u => f (act p u))=sumOver (indices xs) f := by
  have pair {A B : Type} {as : List A} {bs : List B} {a : A} {b : B} (ha : a∈as) (hb : b∈bs) :
      (a,b)∈productIndices as bs := List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
  have complete (u : Five α) : u∈indices xs := pair (pair (full _) (full _)) (pair (pair (full _) (full _)) (full _))
  have two := HyperplaneInduction.pairsNodup xs xs nd nd
  have five : (indices xs).Nodup := HyperplaneInduction.pairsNodup _ _ two (HyperplaneInduction.pairsNodup _ _ two nd)
  have inj (u v : Five α) (e : act p u=act p v) : u=v := by
    have h := congrArg (act q) e; simpa only [actCompose,pq,actIdent] using h
  have pn : ((indices xs).map (act p)).Nodup := List.Pairwise.map _ (fun u v (ne : u≠v) e => ne (inj u v e)) five
  have perm : ((indices xs).map (act p)).Perm (indices xs) := by
    apply List.perm_iff_count.mpr; intro u
    have mem : u∈(indices xs).map (act p) := List.mem_map.mpr ⟨act q u,complete _,by rw [actCompose,qp,actIdent]⟩
    rw [pn.count,five.count]; simp [mem,complete]
  simpa only [sumOver,List.map_map,Function.comp_def] using permuteSum perm f
def blocks : List Perm := [((0,1),(2,3),4),
  ((0,1),(2,4),3),
  ((0,1),(3,2),4),
  ((0,1),(3,4),2),
  ((0,1),(4,2),3),
  ((0,1),(4,3),2),
  ((1,0),(2,3),4),
  ((1,0),(2,4),3),
  ((1,0),(3,2),4),
  ((1,0),(3,4),2),
  ((1,0),(4,2),3),
  ((1,0),(4,3),2)]
def choices : List (Fin 10) := List.finRange 10
def shuffle (i : Fin 10) : Perm := [((0,1),(2,3),4),
  ((0,2),(1,3),4),
  ((0,3),(1,2),4),
  ((0,4),(1,2),3),
  ((1,2),(0,3),4),
  ((1,3),(0,2),4),
  ((1,4),(0,2),3),
  ((2,3),(0,1),4),
  ((2,4),(0,1),3),
  ((3,4),(0,1),2)].getD i.val ident
private def inverseShuffle (i : Fin 10) : Perm := [((0,1),(2,3),4),
  ((0,2),(1,3),4),
  ((0,2),(3,1),4),
  ((0,2),(3,4),1),
  ((2,0),(1,3),4),
  ((2,0),(3,1),4),
  ((2,0),(3,4),1),
  ((2,3),(0,1),4),
  ((2,3),(0,4),1),
  ((2,3),(4,0),1)].getD i.val ident
private def inverseSlot (p : Perm) (k : Fin 5) : Fin 5 :=
  if p.1.1=k then 0 else if p.1.2=k then 1 else if p.2.1.1=k then 2 else if p.2.1.2=k then 3 else 4
private def inverse (p : Perm) : Perm := ((inverseSlot p 0,inverseSlot p 1),(inverseSlot p 2,inverseSlot p 3),inverseSlot p 4)
private def helper (i j : Fin 10) : Perm :=
  let selector : List (List Nat) := [[0,0,2,3,6,8,9,0,1,4],
    [0,0,2,3,6,0,1,8,9,4],
    [0,2,0,3,0,6,1,8,4,9],
    [0,2,3,0,0,1,6,4,8,9],
    [0,6,0,1,0,2,3,8,9,4],
    [0,0,6,1,2,0,3,8,4,9],
    [0,0,1,6,2,3,0,4,8,9],
    [0,0,6,1,2,8,4,0,3,9],
    [0,0,1,6,2,4,8,3,0,9],
    [0,1,0,6,4,2,8,3,9,0]]
  blocks.getD ((selector.getD i.val []).getD j.val 0) ident
private def change (i j : Fin 10) := act (inverseShuffle i) (helper i j)
private def rep (i j : Fin 10) :=
  if i=j then ident else if (shuffle i).1.1=(shuffle j).1.1 ∨ (shuffle i).1.1=(shuffle j).1.2 ∨
    (shuffle i).1.2=(shuffle j).1.1 ∨ (shuffle i).1.2=(shuffle j).1.2 then firstSwap else secondSwap
private def rightBlock (i j : Fin 10) := act (act (shuffle j) (change i j)) (rep i j)
def odd (p : Perm) : Bool :=
  (((List.finRange 5).flatMap (fun i => (List.finRange 5).filter (fun j => i< j && atSlot p j< atSlot p i))).length % 2)==1
private def neg (i j : Fin 10) := decide (rep i j=firstSwap)
set_option synthInstance.maxSize 200 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 40000 in
private theorem table : choices.all (fun i => choices.all (fun j => decide (
    act (inverse (change i j)) (change i j)=ident ∧ act (change i j) (inverse (change i j))=ident ∧
    act (shuffle i) (change i j)=helper i j ∧ helper i j∈blocks ∧ rightBlock i j∈blocks ∧
    act (shuffle j) (change i j)=act (rightBlock i j) (rep i j) ∧
    (((odd (shuffle i) ^^ odd (shuffle j)) ^^ odd (helper i j)) ^^ odd (rightBlock i j))=neg i j )))=true := by decide
def BlockAlternating {α R : Type} [Lean.Grind.CommRing R] (Z : Five α → ComplexScalar R) : Prop :=
  ∀ p∈blocks, ∀ u, Z (act p u)=GenericExteriorKernel.signed (odd p) (Z u)
def merge {α R : Type} [Lean.Grind.CommRing R] (Z : Five α → ComplexScalar R) (u : Five α) :=
  sumOver choices (fun i => GenericExteriorKernel.signed (odd (shuffle i)) (Z (act (shuffle i) u)))
variable {R α : Type} [Lean.Grind.CommRing R]
private def corr (xs : List α) (Z : Five α → ComplexScalar R) (p : Perm) :=
  sumOver (indices xs) (fun u => (ComplexScalar.star (Z u)*Z (act p u)).re)
private def term (Z : Five α → ComplexScalar R) (i : Fin 10) (u : Five α) :=
  GenericExteriorKernel.signed (odd (shuffle i)) (Z (act (shuffle i) u))
private theorem signs (a b c d : Bool) (z w : ComplexScalar R) :
    (ComplexScalar.star (GenericExteriorKernel.signed a (GenericExteriorKernel.signed c z))*
        GenericExteriorKernel.signed b (GenericExteriorKernel.signed d w)).re =
      GenericExteriorKernel.signed (((a^^b)^^c)^^d) (ComplexScalar.star z*w).re := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [GenericExteriorKernel.signed,re_mul] <;> grind only
private theorem sumNeg {I : Type} (xs : List I) (f : I → R) :
    sumOver xs (fun i => -f i) = -sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]; grind only
  | cons i xs ih => change -f i+sumOver xs _= -(f i+sumOver xs _); rw [ih]; grind only
set_option synthInstance.maxSize 200 in
private theorem shufflePair [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀ x,x∈xs)
    (Z : Five α → ComplexScalar R) (hz : BlockAlternating Z) (i j : Fin 10) (memi : i∈choices) (memj : j∈choices) :
    sumOver (indices xs) (fun u => (ComplexScalar.star (term Z i u)*term Z j u).re)=
      GenericExteriorKernel.signed (neg i j) (corr xs Z (rep i j)) := by
  obtain ⟨inv1,inv2,hl,hin,rin,hr,sgn⟩ := _root_.of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp table i memi) j memj)
  let k := change i j
  have e := changeVariables xs nd full k (inverse k) inv1 inv2 (fun u => (ComplexScalar.star (term Z i u)*term Z j u).re)
  rw [←e]
  have row (u : Five α) :
      (ComplexScalar.star (term Z i (act k u))*term Z j (act k u)).re =
        GenericExteriorKernel.signed (neg i j) (ComplexScalar.star (Z u)*Z (act (rep i j) u)).re := by
    unfold term; rw [actCompose,actCompose]; change _=_
    rw [hl,hr,←actCompose,hz _ hin,hz _ rin,signs,sgn]
  rw [sumOverCongr _ row]; unfold GenericExteriorKernel.signed corr
  cases neg i j <;> simp only [Bool.false_eq_true,ite_false,ite_true]; apply sumNeg
private def matchRep (p : Perm) (i j : Fin 10) : Bool := decide (rep i j=p)
set_option maxRecDepth 40000 in
private theorem countTable : choices.all (fun i => decide (
    (choices.filter (matchRep ident i)).length=1 ∧
    (choices.filter (matchRep firstSwap i)).length=6 ∧
    (choices.filter (matchRep secondSwap i)).length=3))=true := by decide
local instance : NatCast R := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
private theorem sumIndicator {I : Type} (xs : List I) (p : I → Bool) (z : R) :
    sumOver xs (fun i => if p i then z else 0)=((xs.filter p).length:R)*z := by
  induction xs with
  | nil => simp [sumOver]; grind only
  | cons i xs ih =>
    change (if p i then z else 0)+sumOver xs _=_
    rw [List.filter_cons,ih]; cases p i <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.length_cons,Lean.Grind.Semiring.natCast_succ] <;> grind only
private theorem sumClasses (f : Perm → R) (i : Fin 10) (hi : i∈choices) :
    sumOver choices (fun j => GenericExteriorKernel.signed (neg i j) (f (rep i j))) =
    f ident-6*f firstSwap+3*f secondSwap := by
  have clas (j : Fin 10) :
      GenericExteriorKernel.signed (neg i j) (f (rep i j)) =
      ((if matchRep ident i j then f ident else 0)+(if matchRep firstSwap i j then -(f firstSwap) else 0))+
        (if matchRep secondSwap i j then f secondSwap else 0) := by
    have kinds : rep i j=ident ∨ rep i j=firstSwap ∨ rep i j=secondSwap := by
      unfold rep; split
      · exact Or.inl rfl
      · split; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
    rcases kinds with h|h|h <;> simp [neg,matchRep,h,GenericExteriorKernel.signed,ident,firstSwap,secondSwap] <;> grind only
  obtain ⟨a,b,c⟩ := _root_.of_decide_eq_true (List.all_eq_true.mp countTable i hi)
  rw [sumOverCongr _ clas,sumOverAdd,sumOverAdd,sumIndicator,sumIndicator,sumIndicator,a,b,c]
  have one : ((1:Nat):R)=1 := Lean.Grind.Semiring.natCast_one
  have two : ((2:Nat):R)=2 := by change ((1+1:Nat):R)=2; rw [Lean.Grind.Semiring.natCast_succ,one]; grind only
  have three : ((3:Nat):R)=3 := by change ((2+1:Nat):R)=3; rw [Lean.Grind.Semiring.natCast_succ,two]; grind only
  have six : ((6:Nat):R)=6 := by change ((2*3:Nat):R)=6; rw [Lean.Grind.Semiring.natCast_mul,two,three]; grind only
  rw [one,three,six]; grind only
private theorem reSum {I : Type} (xs : List I) (f : I → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=(f i).re+_; rw [re_add,ih]; rfl
theorem fiveShuffleCAR [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀ x,x∈xs)
    (Z : Five α → ComplexScalar R) (hz : BlockAlternating Z) :
    sumOver (indices xs) (fun u => normSq (merge Z u)) =
    10 * (sumOver (indices xs) (fun u => normSq (Z u)) -
      6*sumOver (indices xs) (fun u => (ComplexScalar.star (Z u)*Z (act firstSwap u)).re) +
      3*sumOver (indices xs) (fun u => (ComplexScalar.star (Z u)*Z (act secondSwap u)).re)) := by
  have exp (u : Five α) : normSq (merge Z u)=sumOver choices (fun i => sumOver choices (fun j =>
      (ComplexScalar.star (term Z i u)*term Z j u).re)) := by
    change normSq (sumOver choices (fun i => term Z i u))=_
    rw [←re_star_mul_self,ComplexExterior.starSumOver,sumOverMulRight]; simp only [sumOverMulLeft,reSum]
  rw [sumOverCongr _ exp,sumOverSwap]
  conv => lhs; arg 2; intro i; rw [sumOverSwap]
  have row (i : Fin 10) (hi : i∈choices) :
      sumOver choices (fun j => sumOver (indices xs) (fun u => (ComplexScalar.star (term Z i u)*term Z j u).re)) =
        corr xs Z ident-6*corr xs Z firstSwap+3*corr xs Z secondSwap := by
    exact (congrArg List.sum (List.map_congr_left (fun j hj => shufflePair xs nd full Z hz i j hi hj))).trans
      (sumClasses (corr xs Z) i hi)
  refine (congrArg List.sum (List.map_congr_left row)).trans ?_
  change sumOver choices (fun _ => corr xs Z ident-6*corr xs Z firstSwap+3*corr xs Z secondSwap)=_
  have scale (v : R) : sumOver choices (fun _ => v)=10*v := by
    change v+(v+(v+(v+(v+(v+(v+(v+(v+(v+0)))))))))=10*v; grind only
  rw [scale]; unfold corr; simp only [actIdent,re_star_mul_self]
end RankSeven.FiveShuffleCAR
end
section
namespace RankSeven.PhysicalPairExchange
open Lean.Grind Pauli GenericExteriorKernel HyperplaneIncidence ExteriorPauliBase PlaneOrientation
open PhysicalWedges (mapFourSites fourExt mapFourPosition)
variable {C : Type} [Lean.Grind.CommRing C]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
private theorem translatePerm {n : Nat} (t : Basis n) :
    ((qubitIndices n).map (xorBasis n t)).Perm (qubitIndices n) := by
  have nd := HyperplaneIncidence.normalsNodup n
  have inj (a b : Basis n) (e : xorBasis n t a=xorBasis n t b) : a=b := by
    have eq := congrArg (xorBasis n t) e; simpa only [xorCancelLeft] using eq
  have mapped : ((qubitIndices n).map (xorBasis n t)).Nodup :=
    List.Pairwise.map _ (fun a b (ne : a≠b) e => ne (inj a b e)) nd
  apply List.perm_iff_count.mpr; intro a
  have mem : a∈(qubitIndices n).map (xorBasis n t) :=
    List.mem_map.mpr ⟨xorBasis n t a,qubitIndicesComplete _,xorCancelLeft n t a⟩
  rw [mapped.count,nd.count]; simp [mem,qubitIndicesComplete]
private theorem sumPerm {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → C) :
    sumOver xs f=sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e₁ e₂ => exact e₁.trans e₂
theorem sumTranslate {n : Nat} (t : Basis n) (f : Basis n → C) :
    sumOver (qubitIndices n) (fun a => f (xorBasis n t a))=sumOver (qubitIndices n) f := by
  simpa only [sumOver,List.map_map,Function.comp_def] using sumPerm (translatePerm t) f
abbrev Edge (n : Nat) := Basis n × Basis n
def dir {n : Nat} (e : Edge n) := xorBasis n e.1 e.2
def shift {n : Nat} (d : Basis n) (e : Edge n) : Edge n := (xorBasis n d e.1,xorBasis n d e.2)
end RankSeven.PhysicalPairExchange
end
section
namespace RankSeven.PhysicalHopping
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel ExteriorPauliBase HyperplaneIncidence
open PhysicalPairExchange (Edge dir shift sumTranslate)
open PhysicalWedges (mapFourSites fourExt mapFourPosition)
variable {C R : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
structure PlaneField {n : Nat} (f : Four (Basis n) → C) : Prop where
  invariant (d : Basis n) (u : Four (Basis n)) : f (PlaneOrientation.translate d u) = f u
  supported (u : Four (Basis n)) (h : GenericExteriorKernel.parity u ≠ zero n) : f u = 0
private theorem sumEqMem {I : Type} (xs : List I) (f g : I → C)
    (h : ∀ i∈xs, f i = g i) : sumOver xs f=sumOver xs g := by
  unfold sumOver; rw [List.map_congr_left h]
private theorem sum0 {I : Type} (xs : List I) : sumOver xs (fun _ => (0:C))=0 := by
  induction xs <;> simp_all [sumOver,List.map,AddCommMonoid.zero_add]
theorem fieldCombination {n : Nat} {I : Type} (xs : List I) (c : I → C) (f : I → Four (Basis n) → C)
    (hf : ∀ i∈xs, PlaneField (f i)) : PlaneField (fun u => sumOver xs (fun i => c i*f i u)) := by
  constructor
  · intro d u; apply sumEqMem; intro i hi; rw [(hf i hi).invariant]
  · intro u h; rw [←sum0 (C:=C) xs]; apply sumEqMem; intro i hi; rw [(hf i hi).supported u h,Lean.Grind.Semiring.mul_zero]
private def doubled {n : Nat} (i : C) (p : Word n) (x : Four (Basis n)) : C :=
  wordEntry i p x.1.1 x.1.2*wordEntry i p x.2.1 x.2.2
private theorem doubleBit (i : C) (p : Axis) (a b c d e : Bool) :
    entry i p (e^^a) (e^^b)*entry i p (e^^c) (e^^d)=entry i p a b*entry i p c d := by
  cases p <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [entry] <;> grind only
private theorem doubleOff (i : C) (p : Axis) (a b c d : Bool)
    (h : ((a^^b)^^(c^^d))≠false) : entry i p a b*entry i p c d=0 := by
  cases p <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [entry] <;> grind only
private theorem doubleCons {n : Nat} (i : C) (p : Axis) (t : Word n) (u : Four (Basis (n+1))) :
    doubled i (.cons p t) u =
    (entry i p u.1.1.1 u.1.2.1*entry i p u.2.1.1 u.2.2.1) * doubled i t (remainingBits u) := by
  rcases u with ⟨⟨⟨a,a'⟩,b,b'⟩,⟨c,c'⟩,d,d'⟩
  simp only [doubled,remainingBits,wordEntry]; grind only
private theorem doubledField {n : Nat} (i : C) (p : Word n) : PlaneField (doubled i p) := by
  induction p with
  | empty => constructor; intros; rfl; intro u h; exact False.elim (h rfl)
  | cons p t ih =>
    constructor
    · intro d u
      rw [doubleCons,doubleCons]
      change (entry i p (d.1 ^^ u.1.1.1) (d.1 ^^ u.1.2.1)*entry i p (d.1 ^^ u.2.1.1) (d.1 ^^ u.2.2.1)) *
        doubled i t (PlaneOrientation.translate d.2 (remainingBits u))=_
      rw [doubleBit,ih.invariant]
    · intro u h
      rw [doubleCons]
      by_cases e : ((u.1.1.1^^u.1.2.1)^^(u.2.1.1^^u.2.2.1))=false
      · have ht : GenericExteriorKernel.parity (remainingBits u) ≠ zero _ := by
          intro hz; apply h; exact Prod.ext e hz
        rw [ih.supported _ ht,Lean.Grind.Semiring.mul_zero]
      · rw [doubleOff i p _ _ _ _ e,Lean.Grind.Semiring.zero_mul]
private theorem moveTranslate {n} (d : Basis n) (u : Four (Basis n)) (p : Permutation) :
    reorder (PlaneOrientation.translate d u) p=PlaneOrientation.translate d (reorder u p) := by
  change reorder (mapFourSites (xorBasis n d) u) p=mapFourSites (xorBasis n d) (reorder u p)
  apply fourExt; intro j; rw [position_reorder,mapFourPosition,mapFourPosition,position_reorder]
theorem pauliColumnField (half : R) {n} (p : Word n) : PlaneField (WedgeSquareIntertwiner.wedgeSquareColumn half p) := by
  have hd := doubledField (imaginaryUnit (R:=R)) p
  change PlaneField (fun u => _ * FourCopySectors.act _ (doubled imaginaryUnit p) u)
  constructor
  · intro d u; unfold FourCopySectors.act; simp only [moveTranslate,hd.invariant]
  · intro u ne; unfold FourCopySectors.act
    have z : ∀ w∈permutations, doubled (imaginaryUnit (R:=R)) p (reorder u w)=0 := fun w hw =>
      hd.supported _ (by rw [parity_reorder u w hw]; exact ne)
    have hzero (k : Permutation → ComplexScalar R) :
        sumOver permutations (fun w => k w * doubled imaginaryUnit p (reorder u w))=0 := by
      rw [←sum0 (C:=ComplexScalar R) permutations]; apply sumEqMem
      intro i hi; rw [z i hi,Lean.Grind.Semiring.mul_zero]
    rw [hzero,Lean.Grind.Semiring.mul_zero]
private theorem xorEqZero {n : Nat} (a b : Basis n) : xorBasis n a b=zero n ↔ a=b := by
  induction n with
  | zero => cases a; cases b; simp [zero,xorBasis]
  | succ n ih =>
    rcases a with ⟨a,x⟩; rcases b with ⟨b,y⟩
    change (a ^^ b,xorBasis n x y)=(false,zero n) ↔ (a,x)=(b,y)
    simp only [Prod.mk.injEq,ih]
    cases a <;> cases b <;> simp
private theorem align {n : Nat} (p q : Edge n) (eq : dir p=dir q) :
    shift (xorBasis n p.1 q.1) p=q ∧ shift (xorBasis n p.1 q.1) q=p := by
  induction n with
  | zero => rcases p with ⟨⟨⟩,⟨⟩⟩; rcases q with ⟨⟨⟩,⟨⟩⟩; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rcases p with ⟨⟨a,x⟩,b,y⟩; rcases q with ⟨⟨c,z⟩,d,w⟩
    change (a ^^ b,dir (x,y))=(c ^^ d,dir (z,w)) at eq
    obtain ⟨h,t⟩ := Prod.mk.inj eq
    obtain ⟨u,v⟩ := ih (x,y) (z,w) t
    simp only [shift,Prod.mk.injEq] at u v
    simp only [shift,xorBasis]
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all
private def entryProduct {n} (f g : Four (Basis n) → C) (p q : Edge n) (s t : Basis n) :=
  f (p,(s,t))*g (q,(s,t))
private theorem vanishes {n} {f g : Four (Basis n) → C} (hf : PlaneField f) (hg : PlaneField g)
    (p q : Edge n) (ne : dir p≠dir q) (s t : Basis n) : entryProduct f g p q s t=0 := by
  unfold entryProduct
  by_cases e : dir p=dir (s,t)
  · have bad : GenericExteriorKernel.parity (q,(s,t))≠zero n := fun z => ne (e.trans ((xorEqZero _ _).mp z).symm)
    rw [hg.supported _ bad,Lean.Grind.Semiring.mul_zero]
  · have bad : GenericExteriorKernel.parity (p,(s,t))≠zero n := fun z => e ((xorEqZero _ _).mp z)
    rw [hf.supported _ bad,Lean.Grind.Semiring.zero_mul]
theorem coordinateExchange {n} {f g : Four (Basis n) → C} (hf : PlaneField f) (hg : PlaneField g) (p q : Edge n) :
    sumOver (qubitIndices n) (fun s => sumOver (qubitIndices n) (fun t => entryProduct f g p q s t)) =
    sumOver (qubitIndices n) (fun s => sumOver (qubitIndices n) (fun t => entryProduct f g q p s t)) := by
  by_cases eq : dir p=dir q
  · let d := xorBasis n p.1 q.1
    have pe := (align p q eq).1
    have qe := (align p q eq).2
    have row (s t : Basis n) : entryProduct f g p q s t =
        entryProduct f g q p (xorBasis n d s) (xorBasis n d t) := by
      unfold entryProduct
      have l := hf.invariant d (p,(s,t))
      have r := hg.invariant d (q,(s,t))
      change f (shift d p,shift d (s,t))=_ at l
      change g (shift d q,shift d (s,t))=_ at r
      rw [pe] at l; rw [qe] at r; rw [←l,←r]; rfl
    simp only [row,sumTranslate]
    exact sumTranslate d (fun s => sumOver (qubitIndices n) (entryProduct f g q p s))
  · simp only [vanishes hf hg p q eq,vanishes hf hg q p (Ne.symm eq)]
def edges (n : Nat) := productIndices (qubitIndices n) (qubitIndices n)
private theorem byEdges {n} (f : Edge n → C) :
    sumOver (edges n) f=sumOver (qubitIndices n) (fun i => sumOver (qubitIndices n) (fun j => f (i,j))) := by
  unfold edges productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i
  simp [sumOver,List.map_map,Function.comp_def]
def contract {n} (a : Edge n → C) (f : Four (Basis n) → C) (r : Edge n) : C :=
  sumOver (edges n) (fun p => a p*f (p,r))
def pairing {n} (f g : Edge n → ComplexScalar R) :=
  sumOver (edges n) (fun r => ComplexScalar.star (f r)*g r)
private theorem transpose3 {I J K : Type} (xs : List I) (ys : List J) (zs : List K) (f : I → J → K → C) :
    sumOver xs (fun x => sumOver ys (fun y => sumOver zs (f x y))) =
    sumOver ys (fun y => sumOver zs (fun z => sumOver xs (fun x => f x y z))) := by
  rw [sumOverSwap]; apply sumOverCongr; intro y; rw [sumOverSwap]
private theorem gramExpansion {n} (a b : Edge n → ComplexScalar R) (f g : Four (Basis n) → ComplexScalar R) :
    pairing (contract a f) (contract b g)=sumOver (edges n) (fun p => sumOver (edges n) (fun q =>
      (ComplexScalar.star (a p)*b q) * sumOver (edges n) (fun r => ComplexScalar.star (f (p,r))*g (q,r)))) := by
  unfold pairing contract
  simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,sumOverMulRight,sumOverMulLeft]
  rw [transpose3,sumOverSwap]; apply sumOverCongr; intro p; apply sumOverCongr; intro q; apply sumOverCongr; intro r
  grind only
private theorem starField {n} {f : Four (Basis n) → ComplexScalar R} (hf : PlaneField f) :
    PlaneField (fun u => ComplexScalar.star (f u)) := by
  constructor
  · intro d u; rw [hf.invariant]
  · intro u ne; rw [hf.supported u ne]; exact ComplexScalar.star_ofReal (0:R)
theorem complexPairExchange {n} {f g : Four (Basis n) → ComplexScalar R}
    (hf : PlaneField f) (hg : PlaneField g) (a b : Edge n → ComplexScalar R) :
    pairing (contract a f) (contract b g) =
    pairing (contract (fun p => ComplexScalar.star (b p)) f) (contract (fun p => ComplexScalar.star (a p)) g) := by
  have cross (p q : Edge n) :
      sumOver (edges n) (fun r => ComplexScalar.star (f (p,r))*g (q,r)) =
      sumOver (edges n) (fun r => ComplexScalar.star (f (q,r))*g (p,r)) := by
    rw [byEdges,byEdges]; exact coordinateExchange (starField hf) hg p q
  rw [gramExpansion,gramExpansion,sumOverSwap]
  apply sumOverCongr; intro q; apply sumOverCongr; intro p
  rw [ComplexScalar.star_star,cross]; grind only
private theorem squareExpansion {I S : Type} (xs : List I) (rs : List S) (z : I → S → ComplexScalar R) :
    sumOver xs (fun i => sumOver xs (fun j => sumOver rs (fun t => ComplexScalar.star (z j t)*z i t))) =
    sumOver rs (fun t => ofReal (normSq (sumOver xs (fun i => z i t)))) := by
  simp only [←ComplexScalar.star_mul_self,ComplexExterior.starSumOver,sumOverMulRight,sumOverMulLeft]
  rw [←transpose3]
theorem hoppingSquare {n} {I : Type} (xs : List I) (a : I → Edge n → ComplexScalar R)
    (f : I → Four (Basis n) → ComplexScalar R) (hf : ∀ i, PlaneField (f i)) :
    sumOver xs (fun i => sumOver xs (fun j => pairing (contract (a i) (f j)) (contract (a j) (f i)))) =
    sumOver (edges n) (fun r => ofReal (normSq (sumOver xs (fun j =>
      contract (fun p => ComplexScalar.star (a j p)) (f j) r)))) := by
  have row (i j : I) := complexPairExchange (hf j) (hf i) (a i) (a j)
  exact (sumOverCongr xs (fun i => sumOverCongr xs (row i))).trans (squareExpansion xs (edges n)
    (fun i r => contract (fun p => ComplexScalar.star (a i p)) (f i) r))
theorem physicalHoppingSquare {n} {I : Type} (half : R) (xs : List I)
    (a : I → Edge n → ComplexScalar R) (c : I → Word n → ComplexScalar R) :
    let f := fun j u => sumOver (MixedDefect.oddWords n) (fun p => c j p*WedgeSquareIntertwiner.wedgeSquareColumn half p u)
    sumOver xs (fun i => sumOver xs (fun j => pairing (contract (a i) (f j)) (contract (a j) (f i)))) =
    sumOver (edges n) (fun r => ofReal (normSq (sumOver xs (fun j =>
      contract (fun p => ComplexScalar.star (a j p)) (f j) r)))) := by
  apply hoppingSquare; intro j; apply fieldCombination; intro p _; exact pauliColumnField half p
end RankSeven.PhysicalHopping
end
section
namespace RankSeven.PhysicalCompressedSwap
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel ExteriorPauliBase HyperplaneIncidence
open PhysicalCutCapacities (Triple triplePerms extend head permute tripleAlt triples tensorThree leg)
open FourCopySectors (Perm)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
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
private theorem triplesNodup {α : Type} (xs : List α) (nd : xs.Nodup) : (triples xs).Nodup :=
  HyperplaneInduction.pairsNodup _ _ (HyperplaneInduction.pairsNodup _ _ nd nd) nd
private theorem triplesFull {α : Type} (xs : List α) (full : ∀ a,a∈xs) (u : Triple α) : u∈triples xs := by
  change u∈(productIndices xs xs).flatMap (fun a => xs.map (fun b => (a,b)))
  exact List.mem_flatMap.mpr ⟨u.1,HyperplaneInduction.pairMember (full _) (full _),List.mem_map.mpr ⟨u.2,full _,rfl⟩⟩
private def bilinear {α : Type} (xs : List α) (z v : α → ComplexScalar R) (K : α → α → ComplexScalar R) :=
  sumOver xs (fun a => sumOver xs (fun b => ComplexScalar.star (z a)*K a b*v b))
private theorem threeGram {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (nd : xs.Nodup) (full : ∀ x,x∈xs)
    (A : α → β → ComplexScalar R)
    (orth : ∀ i j,sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0)
    (u v : Triple β) :
    bilinear (triples xs) (fun x => tensorThree A x u) (fun x => tensorThree A x v) tripleAlt=
    sumOver triplePerms (fun p => (signed (oddPermutation p) 1 : ComplexScalar R) *
      (if permute u (FourCopySectors.inverse p)=v then 1 else 0)) := by
  let ts := triples xs
  let z (x : Triple α) := tensorThree A x u
  let w (x : Triple α) := tensorThree A x v
  let c (p : Perm) : ComplexScalar R := signed (oddPermutation p) 1
  let δ (a b : Triple α) (p : Perm) : ComplexScalar R := if a=permute b p then c p else 0
  change sumOver ts (fun a => sumOver ts (fun b => ComplexScalar.star (z a)*(sumOver triplePerms (δ a b))*w b))=_
  simp only [sumOverMulLeft,sumOverMulRight]
  rw [sumOverSwap ts ts]
  conv => lhs; arg 2; intro b; rw [sumOverSwap ts triplePerms]
  rw [sumOverSwap ts triplePerms]
  have select (p : Perm) (b : Triple α) :
      sumOver ts (fun a => ComplexScalar.star (z a)*δ a b p*w b)=c p*(ComplexScalar.star (z (permute b p))*w b) := by
    refine (sumOverCongr ts (g:=fun a => if permute b p=a then c p*(ComplexScalar.star (z a)*w b) else 0) (fun a => ?_)).trans
      (ExteriorPauliBase.sumOnIndex ts _ _ (triplesNodup xs nd) (triplesFull xs full _))
    by_cases eq : a=permute b p <;> simp [δ,eq,Ne.symm] <;> grind only
  simp only [select,←sumOverMulLeft]
  have rows (p : Perm) (hp : p∈triplePerms) :
      sumOver ts (fun b => ComplexScalar.star (z (permute b p))*w b)=(if permute u (FourCopySectors.inverse p)=v then 1 else 0) := by
    unfold z w; simp only [mapPermThree A _ u p hp]; exact tripleTensorGram xs A orth _ v
  refine (congrArg List.sum (List.map_congr_left (g:=fun p => c p*
    (if permute u (FourCopySectors.inverse p)=v then 1 else 0)) (fun p hp => congrArg (fun w => c p*w) (rows p hp))))
private def sourceProjection {α β : Type} (xs : List α) (z : α → ComplexScalar R) (F : α → β → ComplexScalar R) (p : β) :=
  sumOver xs (fun a => ComplexScalar.star (z a)*F a p)
private theorem pullGram {α β : Type} (xs : List α) (os : List β)
    (z v : α → ComplexScalar R) (F : α → β → ComplexScalar R) (K : α → α → ComplexScalar R)
    (rel : ∀ a b,2*sumOver os (fun p => F a p*ComplexScalar.star (F b p))=3*K a b) :
    2*sumOver os (fun p => sourceProjection xs z F p*ComplexScalar.star (sourceProjection xs v F p))=3*bilinear xs z v K := by
  unfold sourceProjection bilinear
  simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulRight,sumOverMulLeft]
  conv => lhs; arg 2; intro p; rw [sumOverSwap xs xs]
  rw [sumOverSwap os xs]
  apply sumOverCongr; intro a
  rw [sumOverSwap os xs]; apply sumOverCongr; intro b
  have g := congrArg (fun w => ComplexScalar.star (z a)*w*v b) (rel a b)
  change ComplexScalar.star (z a)*(2*sumOver os _)*v b=_ at g
  rw [sumOverMulLeft,sumOverMulLeft,sumOverMulRight] at g
  refine (sumOverCongr os (g:=fun p => ComplexScalar.star (z a)*(2*(F a p*ComplexScalar.star (F b p)))*v b) (fun p => ?_)).trans ?_
  · grind only
  · rw [g]; grind only
def signedOverlap (u v : Triple (Fin 7)) : ComplexScalar R :=
  sumOver triplePerms (fun p => signed (oddPermutation p) 1 *
    (if permute u (FourCopySectors.inverse p)=v then 1 else 0))
theorem physicalLegGram (half : R) (unit : 2*half=1) {n : Nat}
    (A : Basis n → Fin 7 → ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (u v : Triple (Fin 7)) :
    2*sumOver (MixedDefect.oddWords n) (fun p => sumOver (qubitIndices n) (fun t => leg half A u t p * ComplexScalar.star (leg half A v t p))) =
      (3*(4*ofReal half^n)) * signedOverlap u v := by
  let xs := qubitIndices n
  let ts := triples xs
  let os := MixedDefect.oddWords n
  let z (a : Triple (Basis n)) := tensorThree A a u
  let w (a : Triple (Basis n)) := tensorThree A a v
  let T := exteriorKernel (n:=n) (imaginaryUnit (R:=R)) (ofReal half)
  have h2 : 2*ofReal half=(1:ComplexScalar R) := by
    change ofReal (2:R)*ofReal half=ofReal 1; apply ComplexScalar.ext <;> simp <;> grind only
  have occ (t : Basis n) : 2*sumOver os (fun p => leg half A u t p * ComplexScalar.star (leg half A v t p)) =
      3*bilinear ts z w (fun a b => T (extend a t) (extend b t)) :=
    pullGram ts os z w _ _ (fun a b => WedgeSquareIntertwiner.physicalWedgeSquareGram half unit _ _)
  have total : sumOver xs (fun t => bilinear ts z w (fun a b => T (extend a t) (extend b t)))=
      (4*ofReal half^n)*signedOverlap u v := by
    unfold bilinear
    rw [sumOverSwap xs ts]
    conv => lhs; arg 2; intro a; rw [sumOverSwap xs ts]
    simp only [←sumOverMulRight,←sumOverMulLeft]
    have marginal (a b : Triple (Basis n)) : sumOver xs (fun t => T (extend a t) (extend b t))=
        4*ofReal half^n*tripleAlt a b := PhysicalCutCapacities.oneHoleResolution imaginaryUnit (ofReal half) imaginaryUnit_fourth h2 a b
    simp only [marginal]
    have factor (a b : Triple (Basis n)) :
        ComplexScalar.star (z a)*(4*ofReal half^n*tripleAlt a b)*w b=(4*ofReal half^n)*(ComplexScalar.star (z a)*tripleAlt a b*w b) := by grind only
    simp only [factor,←sumOverMulLeft]
    exact congrArg ((4*ofReal half^n)* ·) (threeGram xs (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n) A orth u v)
  rw [sumOverSwap,sumOverMulLeft,sumOverCongr xs occ,←sumOverMulLeft,total]; grind only
def ascending (u : Triple (Fin 7)) := u.1.1< u.1.2 ∧ u.1.2< u.2
theorem sortedOverlap (u v : Triple (Fin 7)) (hu : ascending u) (hv : ascending v) :
    signedOverlap (R:=R) u v=if u=v then 1 else 0 := by
  rcases u with ⟨⟨a,b⟩,c⟩
  have elim (T : Triple (Fin 7)) (h : ¬ ascending T) : T≠v := fun eq => h (eq ▸ hv)
  obtain ⟨h1,h2⟩ := hu
  change a< b at h1; change b< c at h2
  have e1 := elim ((a,c),b) (by unfold ascending; dsimp only; omega)
  have e2 := elim ((b,a),c) (by unfold ascending; dsimp only; omega)
  have e3 := elim ((b,c),a) (by unfold ascending; dsimp only; omega)
  have e4 := elim ((c,a),b) (by unfold ascending; dsimp only; omega)
  have e5 := elim ((c,b),a) (by unfold ascending; dsimp only; omega)
  simp [signedOverlap,triplePerms,permute,FourCopySectors.inverse,extend,head,reorder,position,oddPermutation,signed,
    sumOver,e1,e2,e3,e4,e5]; split <;> grind only
def swapFiber {n : Nat} (half : R) (A : Basis n → Fin 7 → ComplexScalar R)
    (ts : List (Triple (Fin 7))) (c : Triple (Fin 7) → Word n → ComplexScalar R) (t : Basis n) (p q : Word n) :=
  sumOver ts (fun u => leg half A u t p*c u q)
private theorem sumPermute3 {C I J K : Type} [Lean.Grind.CommRing C] (xs : List I) (ys : List J) (zs : List K) (f : I → J → K → C) :
    sumOver xs (fun x => sumOver ys (fun y => sumOver zs (f x y))) =
    sumOver ys (fun y => sumOver zs (fun z => sumOver xs (fun x => f x y z))) := by
  rw [sumOverSwap]; apply sumOverCongr; intro y; rw [sumOverSwap]
private theorem reSum {I : Type} (xs : List I) (f : I → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=(f i).re+_; rw [re_add,ih]; rfl
private theorem productSum {I J C : Type} [Lean.Grind.CommRing C] (xs : List I) (ys : List J) (f : I × J → C) :
    sumOver (productIndices xs ys) f=sumOver xs (fun i => sumOver ys (fun j => f (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
private theorem scaledIsometry {I J : Type} [DecidableEq I] (xs : List I) (nd : xs.Nodup) (rs : List J)
    (M : J → I → ComplexScalar R) (k : R)
    (orth : ∀ i∈xs, ∀ j∈xs, 2 * sumOver rs (fun r => M r i * ComplexScalar.star (M r j)) =
      if i=j then ofReal k else 0) (y : I → ComplexScalar R) :
    2 * sumOver rs (fun r => normSq (sumOver xs (fun i => M r i*y i))) = k*sumOver xs (fun i => normSq (y i)) := by
  have pull :
    2*sumOver rs (fun r => (sumOver xs (fun i => M r i*y i))*ComplexScalar.star (sumOver xs (fun i => M r i*y i))) =
      ofReal k * sumOver xs (fun i => y i*ComplexScalar.star (y i)) := by
    simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,sumOverMulLeft,sumOverMulRight]
    rw [sumPermute3]
    apply congrArg List.sum; apply List.map_congr_left; intro j hj
    refine (sumOverCongr xs (g:=fun i => ((2:ComplexScalar R)*sumOver rs (fun r => M r i* ComplexScalar.star (M r j)))*(y i*ComplexScalar.star (y j))) (fun i => ?_)).trans ?_
    · simp only [sumOverMulRight,sumOverMulLeft]; apply sumOverCongr; intro r; grind only
    · refine (congrArg List.sum (List.map_congr_left (g:=fun i => if j=i then ofReal k*(y i*ComplexScalar.star (y i)) else 0) (fun i hi => ?_))).trans
        (ExteriorPauliBase.sumOnIndex xs j _ nd hj)
      rw [orth i hi j hj]; by_cases e : i=j <;> simp [e,Ne.symm] <;> grind only
  have eq := congrArg ComplexScalar.re pull
  have scale (v : ComplexScalar R) (a : R) : (ofReal a*v).re=a*v.re := by simp [re_mul,ofReal]; grind only
  change (ofReal (2:R)*_).re=(ofReal k*_).re at eq
  simp only [scale,reSum] at eq
  have self (z : ComplexScalar R) : (z*ComplexScalar.star z).re=normSq z := by rw [Lean.Grind.CommSemiring.mul_comm,re_star_mul_self]
  simpa only [self] using eq
theorem physicalSwapIsometry (half : R) (unit : 2*half=1) {n : Nat}
    (A : Basis n → Fin 7 → ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (ts : List (Triple (Fin 7))) (nd : ts.Nodup) (hs : ∀ u∈ts, ascending u)
    (c : Triple (Fin 7) → Word n → ComplexScalar R) (q : Word n) :
    2 * sumOver (MixedDefect.oddWords n) (fun p => sumOver (qubitIndices n) (fun t => normSq (swapFiber half A ts c t p q))) =
      (3*(4*half^n))*sumOver ts (fun u => normSq (c u q)) := by
  let os := MixedDefect.oddWords n
  let bs := qubitIndices n
  rw [←productSum os bs (fun r => normSq (swapFiber half A ts c r.2 r.1 q))]
  refine scaledIsometry ts nd (productIndices os bs) (fun r u => leg half A u r.2 r.1) (3*(4*half^n)) ?_ (fun u => c u q)
  intro u hu v hv; rw [productSum,physicalLegGram half unit A orth u v,sortedOverlap u v (hs u hu) (hs v hv)]
  by_cases e : u=v
  · simp only [if_pos e,Lean.Grind.Semiring.mul_one,←PhysicalPairedReduction.realEmbeddingPow]
    change ofReal (3:R) * (ofReal (4:R)*ofReal (half^n))=ofReal _
    apply ComplexScalar.ext <;> simp [re_mul,im_mul,ofReal] <;> grind only
  · simp [e,Lean.Grind.Semiring.mul_zero]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem sumLe {I : Type} (xs : List I) (f g : I → R) (h : ∀ i∈xs, f i≤ g i) :
    sumOver xs f≤ sumOver xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i is ih =>
    have a := h i List.mem_cons_self
    have b := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    change f i+sumOver is f ≤ g i+sumOver is g; grind only
private theorem swapEstimate {I : Type} (xs : List I) (S : I → I → ComplexScalar R) :
    sumOver xs (fun i => sumOver xs (fun j => (ComplexScalar.star (S i j)*S j i).re)) ≤
    sumOver xs (fun i => sumOver xs (fun j => normSq (S i j))) := by
  have pair (i j : I) : 2*(ComplexScalar.star (S i j)*S j i).re ≤ normSq (S i j)+normSq (S j i) := by
    have h := normSq_nonnegative (S i j - S j i)
    simp only [normSq,re_sub,im_sub,re_mul,re_star,im_star] at h ⊢; grind only
  have all := sumLe xs _ _ (fun i _ => sumLe xs _ _ (fun j _ => pair i j))
  simp only [←sumOverMulLeft,sumOverAdd] at all
  have symm := sumOverSwap xs xs (fun i j => normSq (S i j))
  grind only
theorem physicalCompressedSwapBound (half : R) (unit : 2*half=1) {n : Nat}
    (A : Basis n → Fin 7 → ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (ts : List (Triple (Fin 7))) (nd : ts.Nodup) (hs : ∀ u∈ts, ascending u)
    (c : Triple (Fin 7) → Word n → ComplexScalar R) :
    let os := MixedDefect.oddWords n
    let S := swapFiber half A ts c
    2*sumOver (qubitIndices n) (fun t => sumOver os (fun p => sumOver os (fun q => (ComplexScalar.star (S t p q) * S t q p).re))) ≤
      (3*(4*half^n))*sumOver os (fun q => sumOver ts (fun u => normSq (c u q))) := by
  intro os S
  have localbound := sumLe (qubitIndices n) _ _ (fun t _ => swapEstimate os (S t))
  have row (f : Basis n → Word n → Word n → R) :
      sumOver (qubitIndices n) (fun t => sumOver os (fun p => sumOver os (fun q => f t p q))) =
        sumOver os (fun q => sumOver os (fun p => sumOver (qubitIndices n) (fun t => f t p q))) := by
    rw [sumPermute3,sumOverSwap]
  have e := row (fun t p q => normSq (S t p q))
  have total : 2*sumOver (qubitIndices n) (fun t => sumOver os (fun p => sumOver os (fun q => normSq (S t p q)))) =
      (3*(4*half^n))*sumOver os (fun q => sumOver ts (fun u => normSq (c u q))) := by
    rw [e,sumOverMulLeft,sumOverMulLeft]
    exact sumOverCongr os (physicalSwapIsometry half unit A orth ts nd hs c)
  grind only
end Order
end RankSeven.PhysicalCompressedSwap
end
section
namespace RankSeven.PhysicalUniformOccupation
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel ExteriorPauliBase HyperplaneIncidence
open PhysicalCutCapacities (Triple triples extend complete)
open PhysicalHopping (PlaneField)
variable {R C : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
local instance {C : Type} [Lean.Grind.CommRing C] : NatCast C := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
private theorem completeIff {n} (x : Triple (Basis n)) (t : Basis n) :
    GenericExteriorKernel.parity (extend x t)=zero n ↔ t=complete x := by
  induction n with
  | zero => rcases t with ⟨⟩; rcases x with ⟨⟨⟨⟩,⟨⟩⟩,⟨⟩⟩; exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    rcases t with ⟨t,z⟩
    rcases x with ⟨⟨⟨a,x⟩,b,y⟩,c,w⟩
    change (((a^^b)^^(c^^t)),GenericExteriorKernel.parity (extend ((x,y),w) z))=(false,zero n) ↔
      (t,z)=(((a^^b)^^c),complete ((x,y),w))
    simp only [Prod.mk.injEq,ih]
    cases a <;> cases b <;> cases c <;> cases t <;> simp
private theorem moveShift {n} (a b : Basis n) : xorBasis n (xorBasis n a b) a=b := by
  induction n with
  | zero => cases b; rfl
  | succ n ih => rcases a with ⟨a,v⟩; rcases b with ⟨b,w⟩; simp only [xorBasis,ih]; cases a <;> cases b <;> rfl
private theorem productSum {I J : Type} (xs : List I) (ys : List J) (f : I × J → C) :
    sumOver (productIndices xs ys) f=sumOver xs (fun i => sumOver ys (fun j => f (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
private theorem tripleSum {n} (f : Triple (Basis n) → C) :
    sumOver (triples (qubitIndices n)) f=sumOver (qubitIndices n) (fun i => sumOver (qubitIndices n)
      (fun j => sumOver (qubitIndices n) (fun k => f ((i,j),k)))) := by
  unfold triples; rw [productSum,productSum]
private def G {n} (f g : Four (Basis n) → C) (a b : Basis n) :=
  sumOver (triples (qubitIndices n)) (fun u => f (extend u a)*g (extend u b))
private theorem gramUniform {n} {f g : Four (Basis n) → C} (hf : PlaneField f) (hg : PlaneField g) (a b : Basis n) :
    G f g a a=G f g b b := by
  let d := xorBasis n a b
  have row (i j k : Basis n) : f (extend ((i,j),k) a)*g (extend ((i,j),k) a) =
      f (extend ((xorBasis n d i,xorBasis n d j),xorBasis n d k) b)*g (extend ((xorBasis n d i,xorBasis n d j),xorBasis n d k) b) := by
    have hf0 := hf.invariant d (extend ((i,j),k) a)
    have hg0 := hg.invariant d (extend ((i,j),k) a)
    change f ((xorBasis n d i,xorBasis n d j),xorBasis n d k,xorBasis n d a)=_ at hf0
    change g ((xorBasis n d i,xorBasis n d j),xorBasis n d k,xorBasis n d a)=_ at hg0
    rw [moveShift] at hf0 hg0
    change _=f ((xorBasis n d i,xorBasis n d j),xorBasis n d k,b)*g ((xorBasis n d i,xorBasis n d j),xorBasis n d k,b)
    rw [hf0,hg0]
  let xs := qubitIndices n
  have tr (F : Basis n → Basis n → Basis n → C) :
      sumOver xs (fun i => sumOver xs (fun j => sumOver xs (fun k => F (xorBasis n d i) (xorBasis n d j) (xorBasis n d k))))=
      sumOver xs (fun i => sumOver xs (fun j => sumOver xs (F i j))) := by
    have e2 (i j) := PhysicalPairExchange.sumTranslate d (F (xorBasis n d i) (xorBasis n d j))
    have e1 (i) := PhysicalPairExchange.sumTranslate d (fun j => sumOver xs (F (xorBasis n d i) j))
    exact (sumOverCongr xs (fun i => (sumOverCongr xs (e2 i)).trans (e1 i))).trans
      (PhysicalPairExchange.sumTranslate d (fun i => sumOver xs (fun j => sumOver xs (F i j))))
  unfold G; rw [tripleSum,tripleSum]; simp only [row]
  exact tr (fun i j k => f (extend ((i,j),k) b)*g (extend ((i,j),k) b))
private theorem sum0 {I : Type} (xs : List I) : sumOver xs (fun _ => (0:C))=0 := by
  induction xs <;> simp_all [sumOver,List.map,AddCommMonoid.zero_add]
theorem slices {n} {f g : Four (Basis n) → C} (hf : PlaneField f) (hg : PlaneField g) (a b : Basis n) :
    G f g a b = if a=b then G f g (zero n) (zero n) else 0 := by
  by_cases e : a=b
  · subst b; simp only [ite_true]; exact gramUniform hf hg a _
  · rw [if_neg e,←sum0 (C:=C) (triples (qubitIndices n))]
    apply sumOverCongr; intro u
    by_cases ea : a=complete u
    · have eb : b≠complete u := fun eb => e (ea.trans eb.symm)
      rw [hg.supported _ (fun h => eb ((completeIff u b).mp h)),Lean.Grind.Semiring.mul_zero]
    · rw [hf.supported _ (fun h => ea ((completeIff u a).mp h)),Lean.Grind.Semiring.zero_mul]
private theorem sumConst {I : Type} (xs : List I) (v : C) : sumOver xs (fun _ => v)=(xs.length:C)*v := by
  induction xs with
  | nil => simp [sumOver]; grind only
  | cons i xs ih => change v+sumOver xs _=((xs.length+1:Nat):C)*v; rw [ih,Lean.Grind.Semiring.natCast_succ]; grind only
private theorem total {n} (f g : Four (Basis n) → C) :
    sumOver (fourIndices (qubitIndices n)) (fun u => f u*g u)=sumOver (qubitIndices n) (fun a => G f g a a) := by
  unfold G fourIndices
  simp only [productSum,tripleSum]
  symm; rw [sumOverSwap]; apply sumOverCongr; intro i; rw [sumOverSwap]
  apply sumOverCongr; intro j; rw [sumOverSwap]; rfl
def oneHole {n} (x : Basis n → C) (f : Four (Basis n) → C) (u : Triple (Basis n)) :=
  sumOver (qubitIndices n) (fun a => x a*f (extend u a))
private theorem expansion {n} (x y : Basis n → C) (f g : Four (Basis n) → C) :
    sumOver (triples (qubitIndices n)) (fun u => oneHole x f u*oneHole y g u)=
    sumOver (qubitIndices n) (fun a => sumOver (qubitIndices n) (fun b => x a*y b*G f g a b)) := by
  unfold oneHole G
  simp only [sumOverMulRight,sumOverMulLeft]
  conv => rhs; rw [sumOverSwap]
  rw [sumOverSwap]
  apply sumOverCongr; intro a; rw [sumOverSwap]
  apply sumOverCongr; intro b; apply sumOverCongr; intro u; grind only
theorem uniformOccupation {n} (x y : Basis n → C) {f g : Four (Basis n) → C}
    (hf : PlaneField f) (hg : PlaneField g) :
    (2:C)^n * sumOver (triples (qubitIndices n)) (fun u => oneHole x f u*oneHole y g u)=
    sumOver (qubitIndices n) (fun a => x a*y a)*sumOver (fourIndices (qubitIndices n)) (fun u => f u*g u) := by
  let bs := qubitIndices n
  let m := G f g (zero n) (zero n)
  have dim := congrArg (fun t : Nat => (t:C)) (qubitIndicesLength n)
  have cast (k : Nat) : ((2^k:Nat):C)=(2:C)^k := by
    induction k with
    | zero => simp only [Lean.Grind.Semiring.natCast_one,Lean.Grind.Semiring.pow_zero]
    | succ k ih =>
      have two : ((2:Nat):C)=2 := by change ((1+1:Nat):C)=2; rw [Lean.Grind.Semiring.natCast_succ,Lean.Grind.Semiring.natCast_one]; grind only
      rw [Nat.pow_succ,Lean.Grind.Semiring.natCast_mul,ih,two,Lean.Grind.Semiring.pow_succ]
  have mass : sumOver (fourIndices bs) (fun u => f u*g u)=(2:C)^n*m := by
    rw [total]
    rw [sumOverCongr bs (fun a => gramUniform hf hg a (zero n)),sumConst]; exact congrArg (·*m) (dim.trans (cast n))
  have row (a : Basis n) :
      sumOver bs (fun b => x a*y b*G f g a b)=x a*y a*m := by
    refine (sumOverCongr bs (g:=fun b => if a=b then x a*y b*m else 0) (fun b => ?_)).trans
      (ExteriorPauliBase.sumOnIndex bs a _ (normalsNodup n) (qubitIndicesComplete _))
    rw [slices hf hg]; by_cases e : a=b <;> simp [e,m] <;> grind only
  rw [expansion,sumOverCongr bs row,←sumOverMulRight,mass]; grind only
private theorem starField {n} {f : Four (Basis n) → ComplexScalar R} (hf : PlaneField f) : PlaneField (fun u => ComplexScalar.star (f u)) := by
  constructor
  · intro d u; rw [hf.invariant]
  · intro u ne; rw [hf.supported u ne]; exact ComplexScalar.star_ofReal 0
private theorem reSum {I : Type} (xs : List I) (f : I → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=(f i).re+_; rw [re_add,ih]; rfl
theorem unitModeOccupation {n} (x : Basis n → ComplexScalar R) (hx : sumOver (qubitIndices n) (fun a => ComplexScalar.star (x a)*x a)=1)
    {f : Four (Basis n) → ComplexScalar R} (hf : PlaneField f) :
    (2:R)^n * sumOver (triples (qubitIndices n)) (fun u => normSq (oneHole x f u))=
      sumOver (fourIndices (qubitIndices n)) (fun u => normSq (f u)) := by
  have h := uniformOccupation (fun a => ComplexScalar.star (x a)) x (starField hf) hf
  change (2:ComplexScalar R)^n * _=sumOver _ (fun a => ComplexScalar.star (x a)*x a)*_ at h
  rw [hx,Lean.Grind.Semiring.one_mul] at h
  have conj (u : Triple (Basis n)) : oneHole (fun a => ComplexScalar.star (x a)) (fun u => ComplexScalar.star (f u)) u=ComplexScalar.star (oneHole x f u) := by
    unfold oneHole; rw [ComplexExterior.starSumOver]; simp only [ComplexScalar.star_mul]
  simp only [conj] at h
  change ofReal (2:R)^n * _=_ at h; rw [←PhysicalPairedReduction.realEmbeddingPow] at h
  have he := congrArg ComplexScalar.re h
  have e (r : R) (z : ComplexScalar R) : (ofReal r*z).re=r*z.re := by simp [re_mul,ofReal]; grind only
  simpa only [e,reSum,re_star_mul_self] using he
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
private theorem sumLe {I : Type} (xs : List I) (f g : I → R) (h : ∀ i∈xs, f i≤ g i) :
    sumOver xs f≤ sumOver xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i is ih =>
    have a := h i List.mem_cons_self
    have b := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    change f i+sumOver is f ≤ g i+sumOver is g; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem sum24 (v : R) : sumOver permutations (fun _ => v)=24*v := by
  have e : permutations.length=24 := by decide
  rw [sumConst,e]; change ((24:Nat):R)*v=24*v
  have two : ((2:Nat):R)=2 := by change ((1+1:Nat):R)=2; rw [Lean.Grind.Semiring.natCast_succ,Lean.Grind.Semiring.natCast_one]; grind only
  change ((((2+1)*2*2*2:Nat):R)*v)=24*v
  simp only [Lean.Grind.Semiring.natCast_mul,Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one,two]; grind only
private theorem squareSum24 (z : Permutation → ComplexScalar R) :
    normSq (sumOver permutations z)≤24*sumOver permutations (fun p => normSq (z p)) := by
  have e (p q : Permutation) : 2*(ComplexScalar.star (z p)*z q).re ≤ normSq (z p)+normSq (z q) := by
    have h := normSq_nonnegative (z p - z q)
    simp only [normSq,re_sub,im_sub,re_mul,re_star,im_star] at h ⊢; grind only
  have b := sumLe permutations _ _ (fun p _ => sumLe permutations _ _ (fun q _ => e p q))
  simp only [←sumOverMulLeft,sumOverAdd,sum24] at b
  have total : normSq (sumOver permutations z)=sumOver permutations (fun q => sumOver permutations (fun p => (ComplexScalar.star (z p)*z q).re)) := by
    rw [←re_star_mul_self,ComplexExterior.starSumOver,sumOverMulRight]
    simp only [sumOverMulLeft,reSum]; rw [sumOverSwap]
  rw [total,sumOverSwap]; grind only
private theorem sumPerm {I : Type} {xs ys : List I} (h : xs.Perm ys) (f : I → C) :
    sumOver xs f=sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e1 e2 => exact e1.trans e2
private theorem altBound {n} (F : Four (Basis n) → ComplexScalar R) :
    sumOver (fourIndices (qubitIndices n)) (fun u => normSq (FourCopySectors.act (FourCopySectors.coefficient .antisymmetric) F u))≤
      576*sumOver (fourIndices (qubitIndices n)) (fun u => normSq (F u)) := by
  let xs := fourIndices (qubitIndices n)
  have op (u : Four (Basis n)) : normSq (FourCopySectors.act (FourCopySectors.coefficient .antisymmetric) F u)
      ≤24*sumOver permutations (fun p => normSq (F (reorder u p))) := by
    have h := squareSum24 (fun p => Int.cast (R:=ComplexScalar R) (FourCopySectors.coefficient .antisymmetric p)*F (reorder u p))
    have e (p : Permutation) : normSq (Int.cast (R:=ComplexScalar R) (FourCopySectors.coefficient .antisymmetric p)*F (reorder u p))=normSq (F (reorder u p)) := by
      unfold FourCopySectors.coefficient
      cases oddPermutation p <;> simp only [ite_false,ite_true,Bool.false_eq_true,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_neg,Lean.Grind.Semiring.one_mul] <;>
        simp [normSq,re_mul,im_mul] <;> grind only
    unfold FourCopySectors.act; rw [sumOverCongr permutations e] at h; exact h
  have bound := sumLe xs _ _ (fun u _ => op u)
  have perm := FourCopySectors.fullPermuted (qubitIndices n) (normalsNodup n) (@qubitIndicesComplete n)
  have invariant (p : Permutation) (hp : p∈permutations) :
      sumOver xs (fun u => normSq (F (reorder u p)))=sumOver xs (fun u => normSq (F u)) := by
    simpa only [sumOver,List.map_map,Function.comp_def] using sumPerm (perm p hp) (fun u => normSq (F u))
  rw [←sumOverMulLeft,sumOverSwap] at bound
  rw [show sumOver permutations (fun p => sumOver xs (fun u => normSq (F (reorder u p))))=
      sumOver permutations (fun _ => sumOver xs (fun u => normSq (F u))) from congrArg List.sum (List.map_congr_left invariant),sum24] at bound
  change sumOver xs _≤576*sumOver xs _; grind only
def wave {n} (half : R) (c : Word n → ComplexScalar R) (u : Four (Basis n)) :=
  sumOver (MixedDefect.oddWords n) (fun p => c p*WedgeSquareIntertwiner.wedgeSquareColumn half p u)
private def rawWave {n} (c : Word n → ComplexScalar R) (u : Four (Basis n)) :=
  sumOver (MixedDefect.oddWords n) (fun p => PhysicalMixedFrame.doubledWord p u*c p)
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem waveEq {n} (half : R) (c : Word n → ComplexScalar R) (u : Four (Basis n)) :
    wave half c u=(ofReal half)^(n+2)*FourCopySectors.act (FourCopySectors.coefficient .antisymmetric) (rawWave c) u := by
  unfold wave WedgeSquareIntertwiner.wedgeSquareColumn WedgeSquareIntertwiner.alternatingWord FourCopySectors.act rawWave
  simp only [sumOverMulLeft]; rw [sumOverSwap]
  apply sumOverCongr; intro w; apply sumOverCongr; intro p; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem scaledIsometry {I J : Type} [DecidableEq I] (xs : List I) (nd : xs.Nodup) (rs : List J)
    (M : J → I → ComplexScalar R) (k : R)
    (orth : ∀ i∈xs, ∀ j∈xs, 2 * sumOver rs (fun r => M r i * ComplexScalar.star (M r j)) =
      if i=j then ofReal k else 0) (y : I → ComplexScalar R) :
    2 * sumOver rs (fun r => normSq (sumOver xs (fun i => M r i*y i))) = k*sumOver xs (fun i => normSq (y i)) := by
  have pull :
    2*sumOver rs (fun r => (sumOver xs (fun i => M r i*y i))*ComplexScalar.star (sumOver xs (fun i => M r i*y i))) =
      ofReal k * sumOver xs (fun i => y i*ComplexScalar.star (y i)) := by
    simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,sumOverMulLeft,sumOverMulRight]
    rw [sumOverSwap]
    conv => lhs; arg 2; intro j; rw [sumOverSwap]
    apply congrArg List.sum; apply List.map_congr_left; intro j hj
    refine (sumOverCongr xs (g:=fun i => ((2:ComplexScalar R)*sumOver rs (fun r => M r i* ComplexScalar.star (M r j)))*(y i*ComplexScalar.star (y j))) (fun i => ?_)).trans ?_
    · simp only [sumOverMulRight,sumOverMulLeft]; apply sumOverCongr; intro r; grind only
    · refine (congrArg List.sum (List.map_congr_left (g:=fun i => if j=i then ofReal k*(y i*ComplexScalar.star (y i)) else 0) (fun i hi => ?_))).trans
        (ExteriorPauliBase.sumOnIndex xs j _ nd hj)
      rw [orth i hi j hj]; by_cases e : i=j <;> simp [e,Ne.symm] <;> grind only
  have eq := congrArg ComplexScalar.re pull
  have scale (v : ComplexScalar R) (a : R) : (ofReal a*v).re=a*v.re := by simp [re_mul,ofReal]; grind only
  change (ofReal (2:R)*_).re=(ofReal k*_).re at eq
  simp only [scale,reSum] at eq
  have self (z : ComplexScalar R) : (z*ComplexScalar.star z).re=normSq z := by rw [Lean.Grind.CommSemiring.mul_comm,re_star_mul_self]
  simpa only [self] using eq
private theorem rawNorm {n} (c : Word n → ComplexScalar R) :
    sumOver (fourIndices (qubitIndices n)) (fun u => normSq (rawWave c u))=
    ((2:R)^n*(2:R)^n)*sumOver (MixedDefect.oddWords n) (fun p => normSq (c p)) := by
  let D := (2:R)^n
  classical
  let bs := fourIndices (qubitIndices n)
  let os := MixedDefect.oddWords n
  have orth (p:Word n) (_ : p∈os) (q:Word n) (_ : q∈os) :
      2*sumOver bs (fun u => PhysicalMixedFrame.doubledWord (R:=R) p u * ComplexScalar.star (PhysicalMixedFrame.doubledWord q u))=
      if p=q then ofReal (2*(D*D)) else 0 := by
    rw [sumOverCongr bs (fun u => Lean.Grind.CommSemiring.mul_comm _ _),WedgeSquareIntertwiner.doubledWordOrthogonal]
    by_cases e : p=q
    · simp only [e,ite_true,MixedDefect.idEntry,Lean.Grind.Semiring.mul_one]
      change ofReal (2:R)*(ofReal (2:R)^n*ofReal (2:R)^n)=ofReal _
      rw [←PhysicalPairedReduction.realEmbeddingPow]
      apply ComplexScalar.ext <;> simp [D,re_mul,im_mul,ofReal] <;> grind only
    · simp [e,Ne.symm,MixedDefect.idEntry,Lean.Grind.Semiring.mul_zero]
  have h := scaledIsometry os (MixedDefect.oddWordsNodup n) bs (fun u p => PhysicalMixedFrame.doubledWord p u) (2*(D*D)) orth c
  change 2*sumOver bs (fun u => normSq (rawWave c u))=_ at h
  change sumOver bs (fun u => normSq (rawWave c u))=(D*D)*sumOver os _; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem dimCancel (half : R) (h2 : 2*half=1) (n : Nat) : half^n*(2:R)^n=1 := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  | succ n ih =>
    simp only [Lean.Grind.Semiring.pow_succ]
    calc half^n*half*((2:R)^n*2) = (half^n*(2:R)^n)*(2*half) := by grind only
      _ = 1 := by rw [ih,h2,Lean.Grind.Semiring.one_mul]
theorem physicalWaveBound (half : R) (unit : 2*half=1) {n} (c : Word n → ComplexScalar R) :
    sumOver (fourIndices (qubitIndices n)) (fun u => normSq (wave half c u))≤
      36*sumOver (MixedDefect.oddWords n) (fun p => normSq (c p)) := by
  let xs := fourIndices (qubitIndices n)
  let os := MixedDefect.oddWords n
  let F := rawWave c
  let G := FourCopySectors.act (FourCopySectors.coefficient .antisymmetric) F
  have bound := altBound F
  have scalar := dimCancel half unit n
  have sc (u) : normSq (wave half c u)=(half^(n+2))^2*normSq (G u) := by
    rw [waveEq,normSq_mul,←PhysicalPairedReduction.realEmbeddingPow,normSq_ofReal]
  rw [sumOverCongr xs sc,←sumOverMulLeft]
  change (half^(n+2))^2*sumOver xs (fun u => normSq (G u))≤36*sumOver os _
  change sumOver xs (fun u => normSq (G u))≤576*sumOver xs (fun u => normSq (F u)) at bound
  rw [rawNorm] at bound
  have pos := squareNonnegative (half^(n+2))
  have factor : (half^(n+2))^2 * (576*((2:R)^n*(2:R)^n))=36 := by
    rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ]
    calc _ = 36*(half^n*(2:R)^n)^2 * (2*half)^4 := by grind only
      _ = 36 := by rw [scalar,unit]; grind only
  refine Std.le_trans (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left bound pos) (Std.le_of_eq ?_)
  calc _ = ((half^(n+2))^2*(576*((2:R)^n*(2:R)^n)))*sumOver os (fun p => normSq (c p)) := by grind only
    _ = _ := by rw [factor]
theorem physicalOneHoleBound (half : R) (unit : 2*half=1) {n} (x : Basis n → ComplexScalar R)
    (hx : sumOver (qubitIndices n) (fun a => ComplexScalar.star (x a)*x a)=1) (c : Word n → ComplexScalar R) :
    sumOver (triples (qubitIndices n)) (fun u => normSq (oneHole x (wave half c) u))≤
      (36*half^n)*sumOver (MixedDefect.oddWords n) (fun p => normSq (c p)) := by
  have field := PhysicalHopping.fieldCombination (MixedDefect.oddWords n) c
    (WedgeSquareIntertwiner.wedgeSquareColumn half) (fun p _ => PhysicalHopping.pauliColumnField half p)
  have occ := unitModeOccupation x hx field
  change (2:R)^n*sumOver _ (fun u => normSq (oneHole x (wave half c) u))=sumOver _ (fun u => normSq (wave half c u)) at occ
  have h := physicalWaveBound half unit c
  have hn : 0≤ half := by grind only
  have hp (k : Nat) : 0≤ half^k := by
    induction k with
    | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind only
    | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih hn
  have dim := dimCancel half unit n
  have bound := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h (hp n)
  rw [←occ,←Lean.Grind.Semiring.mul_assoc,dim,Lean.Grind.Semiring.one_mul] at bound
  exact Std.le_trans bound (Std.le_of_eq (by grind only))
end Order
end RankSeven.PhysicalUniformOccupation
end

section
namespace RankSeven.FiveFrameContractions
open Lean.Grind Pauli ComplexScalar
open FiveShuffleCAR (Five indices act ident firstSwap secondSwap merge)
open PhysicalCutCapacities (Triple triples)
variable {R α I J : Type} [Lean.Grind.CommRing R]
private theorem productSum {A B C : Type} [Lean.Grind.CommRing C] (xs : List A) (ys : List B) (F : A × B → C) :
    sumOver (productIndices xs ys) F=sumOver xs (fun i => sumOver ys (fun j => F (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
private theorem fiveSum {C : Type} [Lean.Grind.CommRing C] (xs : List α) (F : Five α → C) :
    sumOver (indices xs) F = sumOver xs (fun a => sumOver xs (fun b => sumOver xs (fun c => sumOver xs (fun d =>
      sumOver xs (fun e => F ((a,b),(c,d),e)))))) := by unfold indices; simp only [productSum]
def slotPair (A : α → I → ComplexScalar R) (i j : I) (Y : Triple α → ComplexScalar R) (u : Five α) :=
  A u.1.1 i*A u.1.2 j*Y u.2
def modeDot (xs : List α) (A : α → I → ComplexScalar R) (i j : I) :=
  sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)
def cutOne (xs : List α) (A : α → I → ComplexScalar R) (i : I) (Y : Triple α → ComplexScalar R) (d e : α) :=
  sumOver xs (fun c => ComplexScalar.star (A c i)*Y ((c,d),e))
def cutTwo (xs : List α) (A : α → I → ComplexScalar R) (i j : I) (Y : Triple α → ComplexScalar R) (e : α) :=
  sumOver xs (fun c => sumOver xs (fun d => (ComplexScalar.star (A c i)*ComplexScalar.star (A d j))*Y ((c,d),e)))
def pairing {B : Type} (xs : List B) (F G : B → ComplexScalar R) := sumOver xs (fun u => ComplexScalar.star (F u)*G u)
theorem zeroEntry (xs : List α) (A : α → I → ComplexScalar R) (i j k l : I) (Y W : Triple α → ComplexScalar R) :
    pairing (indices xs) (slotPair A i j Y) (slotPair A k l W) =
      modeDot xs A i k * modeDot xs A j l * pairing (triples xs) Y W := by
  unfold pairing modeDot; rw [fiveSum]; unfold triples
  simp only [slotPair,ComplexScalar.star_mul,productSum,sumOverMulRight,sumOverMulLeft]
  conv => lhs; arg 2; intro a; rw [sumOverSwap]
  conv => lhs; rw [sumOverSwap]
  conv => lhs; arg 2; intro c; arg 2; intro a; rw [sumOverSwap]
  conv => lhs; arg 2; intro c; rw [sumOverSwap]
  conv => lhs; arg 2; intro c; arg 2; intro d; arg 2; intro a; rw [sumOverSwap]
  conv => lhs; arg 2; intro c; arg 2; intro d; rw [sumOverSwap]
  conv => lhs; arg 2; intro c; arg 2; intro d; arg 2; intro e; rw [sumOverSwap]
  apply sumOverCongr; intro c; apply sumOverCongr; intro d; apply sumOverCongr; intro e; apply sumOverCongr; intro b; apply sumOverCongr; intro a
  grind only
theorem oneEntry (xs : List α) (A : α → I → ComplexScalar R) (i j k l : I) (Y W : Triple α → ComplexScalar R) :
    pairing (indices xs) (slotPair A i j Y) (fun u => slotPair A k l W (act firstSwap u)) =
      modeDot xs A i k * sumOver xs (fun d => sumOver xs (fun e => ComplexScalar.star (cutOne xs A l Y d e)*cutOne xs A j W d e)) := by
  unfold pairing modeDot cutOne; rw [fiveSum]
  simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulRight,sumOverMulLeft]
  conv => lhs; arg 2; intro a; arg 2; intro b; rw [sumOverSwap]
  conv => lhs; arg 2; intro a; rw [sumOverSwap]
  conv => lhs; rw [sumOverSwap]
  conv => lhs; arg 2; intro d; arg 2; intro a; arg 2; intro b; rw [sumOverSwap]
  conv => lhs; arg 2; intro d; arg 2; intro a; rw [sumOverSwap]
  conv => lhs; arg 2; intro d; rw [sumOverSwap]
  conv => lhs; arg 2; intro d; arg 2; intro e; rw [sumOverSwap]
  conv => lhs; arg 2; intro d; arg 2; intro e; arg 2; intro b; rw [sumOverSwap]
  apply sumOverCongr; intro d; apply sumOverCongr; intro e; apply sumOverCongr; intro b; apply sumOverCongr; intro c; apply sumOverCongr; intro a
  change ComplexScalar.star (A a i*A b j*Y ((c,d),e))*(A a k*A c l*W ((b,d),e))=_
  simp only [ComplexScalar.star_mul]; grind only
theorem twoEntry (xs : List α) (A : α → I → ComplexScalar R) (i j k l : I) (Y W : Triple α → ComplexScalar R) :
    pairing (indices xs) (slotPair A i j Y) (fun u => slotPair A k l W (act secondSwap u)) =
      sumOver xs (fun e => ComplexScalar.star (cutTwo xs A k l Y e)*cutTwo xs A i j W e) := by
  unfold pairing cutTwo; rw [fiveSum]
  simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulRight,sumOverMulLeft]
  conv => lhs; arg 2; intro a; arg 2; intro b; arg 2; intro c; rw [sumOverSwap]
  conv => lhs; arg 2; intro a; arg 2; intro b; rw [sumOverSwap]
  conv => lhs; arg 2; intro a; rw [sumOverSwap]
  conv => lhs; rw [sumOverSwap]
  apply sumOverCongr; intro e; apply sumOverCongr; intro a; apply sumOverCongr; intro b; apply sumOverCongr; intro c; apply sumOverCongr; intro d
  change ComplexScalar.star (A a i*A b j*Y ((c,d),e))*(A c k*A d l*W ((a,b),e))=_
  simp only [ComplexScalar.star_mul]; grind only
def source (ys : List I) (A : α → I → ComplexScalar R) (Y : I → I → Triple α → ComplexScalar R) (u : Five α) :=
  sumOver (productIndices ys ys) (fun e => slotPair A e.1 e.2 (Y e.1 e.2) u)
private theorem pairingExpand {E T : Type} (es : List E) (xs : List T) (F H : E → T → ComplexScalar R) :
    pairing xs (fun t => sumOver es (fun i => F i t)) (fun t => sumOver es (fun j => H j t)) =
      sumOver es (fun i => sumOver es (fun j => pairing xs (F i) (H j))) := by
  unfold pairing; simp only [ComplexExterior.starSumOver,sumOverMulRight,sumOverMulLeft]
  conv => rhs; rw [sumOverSwap]
  rw [sumOverSwap]; apply sumOverCongr; intro j; rw [sumOverSwap]
private theorem collapse {T : Type} [DecidableEq T] (ys : List T) (nd : ys.Nodup) (i : T) (hi : i∈ys) (F : T → ComplexScalar R) :
    sumOver ys (fun k => (if i=k then 1 else 0)*F k)=F i := by
  refine (sumOverCongr ys (g:=fun k => if i=k then F k else 0) (fun k => ?_)).trans
    (ExteriorPauliBase.sumOnIndex ys i F nd hi)
  by_cases e : i=k <;> simp [e,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul]
private theorem sumCongr {E C : Type} [Lean.Grind.CommRing C] (es : List E) {f g : E → C} (h : ∀i∈es, f i=g i) :
    sumOver es f=sumOver es g := congrArg List.sum (List.map_congr_left h)
theorem sourceZero [DecidableEq I] (xs : List α) (ys : List I) (nd : ys.Nodup)
    (A : α → I → ComplexScalar R) (orth : ∀ i j,modeDot xs A i j=if i=j then 1 else 0)
    (Y : I → I → Triple α → ComplexScalar R) :
    pairing (indices xs) (source ys A Y) (source ys A Y)=
      sumOver ys (fun i => sumOver ys (fun j => pairing (triples xs) (Y i j) (Y i j))) := by
  unfold source; rw [pairingExpand]; simp only [productSum,zeroEntry,orth]
  apply sumCongr; intro i hi; apply sumCongr; intro j hj
  have eq (k l : I) : (if i=k then (1:ComplexScalar R) else 0)*(if j=l then 1 else 0)*pairing (triples xs) (Y i j) (Y k l)=
      (if i=k then 1 else 0)*((if j=l then 1 else 0)*pairing (triples xs) (Y i j) (Y k l)) := by grind only
  simp only [eq,←sumOverMulLeft]
  rw [collapse ys nd i hi,collapse ys nd j hj]
theorem sourceOne [DecidableEq I] (xs : List α) (ys : List I) (nd : ys.Nodup)
    (A : α → I → ComplexScalar R) (orth : ∀ i j,modeDot xs A i j=if i=j then 1 else 0)
    (Y : I → I → Triple α → ComplexScalar R) :
    pairing (indices xs) (source ys A Y) (fun u => source ys A Y (act firstSwap u))=
      sumOver ys (fun i => sumOver ys (fun j => sumOver ys (fun l => sumOver xs (fun d => sumOver xs (fun e =>
        ComplexScalar.star (cutOne xs A l (Y i j) d e)*cutOne xs A j (Y i l) d e))))) := by
  unfold source; rw [pairingExpand]; simp only [productSum,oneEntry,orth]
  apply sumCongr; intro i hi; apply sumOverCongr; intro j
  let h (k l : I) := sumOver xs (fun d => sumOver xs (fun e =>
    ComplexScalar.star (cutOne xs A l (Y i j) d e)*cutOne xs A j (Y k l) d e))
  refine (sumOverCongr ys (fun k => (sumOverMulLeft ys (h k) (if i=k then 1 else 0)).symm)).trans ?_
  exact collapse ys nd i hi (fun k => sumOver ys (h k))
theorem sourceTwo (xs : List α) (ys : List I)
    (A : α → I → ComplexScalar R) (Y : I → I → Triple α → ComplexScalar R) :
    pairing (indices xs) (source ys A Y) (fun u => source ys A Y (act secondSwap u))=
      sumOver (productIndices ys ys) (fun b => sumOver (productIndices ys ys) (fun c => sumOver xs (fun e =>
        ComplexScalar.star (cutTwo xs A c.1 c.2 (Y b.1 b.2) e)*cutTwo xs A b.1 b.2 (Y c.1 c.2) e))) := by
  unfold source; rw [pairingExpand]; simp only [twoEntry]
open PhysicalUniformOccupation (wave)
open PhysicalCutCapacities (leg)
open GenericExteriorKernel (position reorder)
def anchored {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (x : Fin 7)
    (c : Word n → ComplexScalar R) (u : Triple (Basis n)) :=
  sumOver (qubitIndices n) (fun t => ComplexScalar.star (A t x)*wave half c ((t,u.1.1),(u.1.2,u.2)))
def modeEdge {n} (A : Basis n → Fin 7 → ComplexScalar R) (x i : Fin 7) (p : PhysicalPairExchange.Edge n) :=
  ComplexScalar.star (A p.1 x)*ComplexScalar.star (A p.2 i)
theorem anchoredCutOne {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (x i : Fin 7)
    (c : Word n → ComplexScalar R) (d e : Basis n) :
    cutOne (qubitIndices n) A i (anchored half A x c) d e =
      PhysicalHopping.contract (modeEdge A x i) (wave half c) (d,e) := by
  unfold cutOne anchored PhysicalHopping.contract PhysicalHopping.edges modeEdge
  rw [productSum]; simp only [sumOverMulLeft]; rw [sumOverSwap]
  apply sumOverCongr; intro a; apply sumOverCongr; intro b; grind only
theorem anchoredCutTwo {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (x i j : Fin 7)
    (c : Word n → ComplexScalar R) (e : Basis n) :
    cutTwo (qubitIndices n) A i j (anchored half A x c) e =
    sumOver (MixedDefect.oddWords n) (fun p => c p*leg half A ((x,i),j) e p) := by
  let xs := qubitIndices n
  let os := MixedDefect.oddWords n
  change sumOver xs (fun v => sumOver xs (fun w => (ComplexScalar.star (A v i)*ComplexScalar.star (A w j))*
    sumOver xs (fun t => ComplexScalar.star (A t x)*sumOver os (fun p => c p*WedgeSquareIntertwiner.wedgeSquareColumn half p ((t,v),w,e))))) =
    sumOver os (fun p => c p*sumOver (triples xs) (fun a => ComplexScalar.star (PhysicalCutCapacities.tensorThree A a ((x,i),j))*
      WedgeSquareIntertwiner.wedgeSquareColumn half p (PhysicalCutCapacities.extend a e)))
  unfold triples; simp only [productSum,sumOverMulLeft]
  conv => lhs; arg 2; intro v; arg 2; intro w; rw [sumOverSwap]
  conv => lhs; arg 2; intro v; rw [sumOverSwap]
  rw [sumOverSwap]; apply sumOverCongr; intro p
  conv => lhs; arg 2; intro v; rw [sumOverSwap]
  rw [sumOverSwap]; apply sumOverCongr; intro t; apply sumOverCongr; intro v; apply sumOverCongr; intro w
  unfold PhysicalCutCapacities.tensorThree PhysicalCutCapacities.extend; simp only [ComplexScalar.star_mul]; grind only
private theorem starModeUnit {n} (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (x : Fin 7) :
    sumOver (qubitIndices n) (fun t => ComplexScalar.star (ComplexScalar.star (A t x))*ComplexScalar.star (A t x))=1 := by
  simp only [ComplexScalar.star_star]
  rw [sumOverCongr _ (fun t => Lean.Grind.CommSemiring.mul_comm (A t x) (ComplexScalar.star (A t x))),orth,if_pos rfl]
theorem waveReorder {n} (half : R) (c : Word n → ComplexScalar R) (u : Four (Basis n))
    (p : ExteriorPauliBase.Permutation) (hp : p∈ExteriorPauliBase.permutations) :
    wave half c (reorder u p)=GenericExteriorKernel.signed (ExteriorPauliBase.oddPermutation p) (wave half c u) := by
  unfold wave WedgeSquareIntertwiner.wedgeSquareColumn WedgeSquareIntertwiner.alternatingWord
  simp only [AlternatingTrace.alternatingRow _ p hp]
  unfold GenericExteriorKernel.signed FourCopySectors.coefficient
  cases ExteriorPauliBase.oddPermutation p <;> simp only [Bool.false_eq_true,ite_false,ite_true,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_neg,Lean.Grind.Semiring.one_mul]
  · rfl
  have neg (p : Word n) (z : ComplexScalar R) : c p*(ofReal half^(n+2)*(-1*z))=(-1)*(c p*(ofReal half^(n+2)*z)) := by grind only
  rw [sumOverCongr _ (fun q => neg q _),←sumOverMulLeft]
  change (-1)*wave half c u= -wave half c u; grind only
theorem anchoredLast {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (x : Fin 7) (c : Word n → ComplexScalar R)
    (u : Triple (Basis n)) :
    anchored half A x c u= -PhysicalUniformOccupation.oneHole (fun t => ComplexScalar.star (A t x)) (wave half c) u := by
  let p : ExteriorPauliBase.Permutation := ((3,0),(1,2))
  have hp : p∈ExteriorPauliBase.permutations := by decide
  have sign : ExteriorPauliBase.oddPermutation p=true := by decide
  have row (t) : ComplexScalar.star (A t x)*wave half c ((t,u.1.1),(u.1.2,u.2))=
      (-1)*(ComplexScalar.star (A t x)*wave half c (PhysicalCutCapacities.extend u t)) := by
    have h := waveReorder half c (PhysicalCutCapacities.extend u t) p hp
    rw [sign] at h; change wave half c ((t,u.1.1),(u.1.2,u.2))= -wave half c (PhysicalCutCapacities.extend u t) at h
    rw [h]; grind only
  unfold anchored PhysicalUniformOccupation.oneHole; rw [sumOverCongr _ row,←sumOverMulLeft]; grind only
private theorem reSum {B : Type} (xs : List B) (f : B → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=(f i).re+_; rw [re_add,ih]; rfl
theorem physicalOneExchange {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (x : Fin 7) (ys : List (Fin 7)) (nd : ys.Nodup)
    (c : Fin 7 → Fin 7 → Word n → ComplexScalar R) :
    let Y := fun i j => anchored half A x (c i j)
    let Z := source ys A Y
    pairing (indices (qubitIndices n)) Z (fun u => Z (act firstSwap u)) =
      sumOver ys (fun i => sumOver (PhysicalHopping.edges n) (fun r => ofReal (normSq (sumOver ys (fun j =>
        PhysicalHopping.contract (fun p => ComplexScalar.star (modeEdge A x j p)) (wave half (c i j)) r))))) := by
  intro Y Z
  rw [show pairing (indices (qubitIndices n)) Z (fun u => Z (act firstSwap u))=_ from sourceOne _ ys nd A orth Y]
  apply sumOverCongr; intro i
  change sumOver ys (fun j => sumOver ys (fun l => sumOver (qubitIndices n) (fun d => sumOver (qubitIndices n) (fun e =>
    ComplexScalar.star (cutOne _ A l (anchored half A x (c i j)) d e)*cutOne _ A j (anchored half A x (c i l)) d e))))=_
  simp only [anchoredCutOne]; rw [sumOverSwap]
  refine Eq.trans ?_ (PhysicalHopping.physicalHoppingSquare half ys (modeEdge A x) (c i))
  apply sumOverCongr; intro l; apply sumOverCongr; intro j
  exact (productSum (C:=ComplexScalar R) (qubitIndices n) (qubitIndices n) (fun r =>
    ComplexScalar.star (PhysicalHopping.contract (modeEdge A x l) (wave half (c i j)) r)*PhysicalHopping.contract (modeEdge A x j) (wave half (c i l)) r)).symm
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem sumLe {E : Type} (xs : List E) (f g : E → R) (h : ∀ i∈xs, f i≤ g i) :
    sumOver xs f≤ sumOver xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i is ih =>
    have a := h i List.mem_cons_self
    have b := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    change f i+sumOver is f ≤ g i+sumOver is g; grind only
theorem physicalZeroExchange {n} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (x : Fin 7) (ys : List (Fin 7)) (nd : ys.Nodup)
    (c : Fin 7 → Fin 7 → Word n → ComplexScalar R) :
    let Z := source ys A (fun i j => anchored half A x (c i j))
    sumOver (indices (qubitIndices n)) (fun u => normSq (Z u)) ≤
      (36*half^n)*sumOver ys (fun i => sumOver ys (fun j => sumOver (MixedDefect.oddWords n) (fun p => normSq (c i j p)))) := by
  intro Z
  have eq := congrArg ComplexScalar.re (sourceZero (qubitIndices n) ys nd A orth (fun i j => anchored half A x (c i j)))
  simp only [pairing,reSum,re_star_mul_self] at eq
  change sumOver _ (fun u => normSq (Z u))=_ at eq; rw [eq,sumOverMulLeft]
  apply sumLe; intro i _; rw [sumOverMulLeft]; apply sumLe; intro j _
  have one := PhysicalUniformOccupation.physicalOneHoleBound half unit (fun t => ComplexScalar.star (A t x)) (starModeUnit A orth x) (c i j)
  have neg (v : ComplexScalar R) : normSq (-v)=normSq v := by simp [normSq]; grind only
  simpa only [anchoredLast,neg] using one
end Order
end RankSeven.FiveFrameContractions
end
section
namespace RankSeven.PhysicalTwoLinkBound
open Lean.Grind Pauli ComplexScalar
open PhysicalCutCapacities (Triple leg triples extend tensorThree)
open FiveShuffleCAR (Five indices act ident firstSwap secondSwap merge)
open FiveFrameContractions (anchored source pairing)
variable {R C : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
abbrev Edge := Fin 7 × Fin 7
def modes : List (Fin 7) := [1,2,3,4,5]
def edges : List Edge := [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def edgeTriple (e : Edge) : Triple (Fin 7) := ((0,e.1),e.2)
def frameTriples := edges.map edgeTriple
private theorem sorted : frameTriples.Nodup ∧ frameTriples.all (fun u => decide (u.1.1< u.1.2 ∧ u.1.2< u.2))=true := by decide
private theorem edgeOrder : edges.all (fun e => decide (e.1< e.2))=true := by decide
private theorem bothOrders : (productIndices modes modes).Perm ((modes.map (fun x => (x,x)))++edges++edges.map Prod.swap) := by decide
def extendEdges {B : Type} (c : Triple (Fin 7) → B → ComplexScalar R) (i j : Fin 7) (p : B) :=
  if i< j then c ((0,i),j) p else if j< i then -c ((0,j),i) p else 0
private theorem skew {B : Type} (c : Triple (Fin 7) → B → ComplexScalar R) (i j : Fin 7) (p : B) :
    extendEdges c j i p = -extendEdges c i j p := by
  unfold extendEdges; by_cases a : i< j <;> by_cases b : j< i <;> simp [a,b] <;> grind only
private theorem onDiag {B : Type} (c : Triple (Fin 7) → B → ComplexScalar R) (i : Fin 7) (p : B) :
    extendEdges c i i p=0 := by simp [extendEdges]
private theorem onEdges {B : Type} (c : Triple (Fin 7) → B → ComplexScalar R) (e : Edge) (he : e∈edges) (p : B) :
    extendEdges c e.1 e.2 p=c (edgeTriple e) p := by
  have h := _root_.of_decide_eq_true (List.all_eq_true.mp edgeOrder e he)
  simp only [extendEdges,if_pos h,edgeTriple]
private theorem sumPerm {I : Type} {xs ys : List I} (h : xs.Perm ys) (f : I → C) :
    sumOver xs f=sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e1 e2 => exact e1.trans e2
private theorem sumAppend {I : Type} (xs ys : List I) (f : I → C) :
    sumOver (xs++ys) f=sumOver xs f+sumOver ys f := by
  induction xs with
  | nil => simp [sumOver]; grind only
  | cons i xs ih => change f i+sumOver (xs++ys) f=(f i+sumOver xs f)+_; rw [ih]; grind only
private theorem sum0 {I : Type} (xs : List I) : sumOver xs (fun _ => (0:C))=0 := by
  induction xs <;> simp_all [sumOver,List.map,AddCommMonoid.zero_add]
private theorem edgesTwice (f : Edge → C) (diag : ∀i, f (i,i)=0) (sw : ∀e∈edges, f e.swap=f e) :
    sumOver (productIndices modes modes) f = 2*sumOver edges f := by
  rw [sumPerm bothOrders,sumAppend,sumAppend]
  have mapped {A B : Type} (xs : List A) (F : B → C) (T : A → B) :
      sumOver (xs.map T) F=sumOver xs (fun i => F (T i)) := by simp [sumOver,List.map_map,Function.comp_def]
  rw [mapped,mapped,sumOverCongr _ diag,sum0]
  have e : sumOver edges (fun i => f i.swap)=sumOver edges f := congrArg List.sum (List.map_congr_left sw)
  rw [e]; grind only
private theorem productSum {A B : Type} (xs : List A) (ys : List B) (F : A × B → C) :
    sumOver (productIndices xs ys) F=sumOver xs (fun i => sumOver ys (fun j => F (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
private theorem reSum {B : Type} (xs : List B) (f : B → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=(f i).re+_; rw [re_add,ih]; rfl
private theorem column12 {n} (half : R) (p : Word n) (a b c d : Basis n) :
    WedgeSquareIntertwiner.wedgeSquareColumn half p ((a,c),b,d)= -WedgeSquareIntertwiner.wedgeSquareColumn half p ((a,b),c,d) := by
  let s : ExteriorPauliBase.Permutation := ((0,2),(1,3))
  have hs : s∈ExteriorPauliBase.permutations := by decide
  have neg : FourCopySectors.coefficient .antisymmetric s=(-1:Int) := by decide
  have h := AlternatingTrace.alternatingRow (PhysicalMixedFrame.doubledWord (R:=R) p) s hs ((a,b),c,d)
  rw [neg] at h
  change (ofReal half)^(n+2)*WedgeSquareIntertwiner.alternatingWord p (GenericExteriorKernel.reorder ((a,b),c,d) s)=_
  change WedgeSquareIntertwiner.alternatingWord p (GenericExteriorKernel.reorder ((a,b),c,d) s)=
    Int.cast (R:=ComplexScalar R) (-1:Int) * WedgeSquareIntertwiner.alternatingWord p ((a,b),c,d) at h
  rw [h,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]; unfold WedgeSquareIntertwiner.wedgeSquareColumn; grind only
theorem legFlip {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (i j : Fin 7) (t : Basis n) (p : Word n) :
    leg half A ((0,j),i) t p= -leg half A ((0,i),j) t p := by
  let xs := qubitIndices n
  let Z := fun u : Triple (Basis n) => WedgeSquareIntertwiner.wedgeSquareColumn half p (extend u t)
  change sumOver (triples xs) (fun u => ComplexScalar.star (tensorThree A u ((0,j),i))*Z u)=
    -sumOver (triples xs) (fun u => ComplexScalar.star (tensorThree A u ((0,i),j))*Z u)
  have minus {B : Type} (ys : List B) (f : B → ComplexScalar R) : -sumOver ys f=sumOver ys (fun k => -f k) := by
    have e := sumOverMulLeft ys f (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at e; exact e
  unfold triples; simp only [productSum,minus]
  apply sumOverCongr; intro a; rw [sumOverSwap]; apply sumOverCongr; intro b; apply sumOverCongr; intro c
  unfold Z tensorThree extend; rw [column12]; simp only [ComplexScalar.star_mul]; grind only
private def contracted {B T O : Type} (es : List B) (L : B → T → O → ComplexScalar R) (c : B → O → ComplexScalar R) (t : T) (p q : O) :=
  sumOver es (fun e => L e t p * ComplexScalar.star (c e q))
private theorem reshape {B T O : Type} (es : List B) (xs : List T) (os : List O)
    (L : B → T → O → ComplexScalar R) (c : B → O → ComplexScalar R) :
    sumOver es (fun b => sumOver es (fun e => sumOver xs (fun t =>
      ComplexScalar.star (sumOver os (fun p => c b p*L e t p)) * sumOver os (fun q => c e q*L b t q)))) =
    sumOver xs (fun t => sumOver os (fun p => sumOver os (fun q =>
      ComplexScalar.star (contracted es L c t p q)*contracted es L c t q p))) := by
  unfold contracted; simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulRight,sumOverMulLeft]
  conv => lhs; arg 2; intro b; rw [sumOverSwap]
  conv => lhs; rw [sumOverSwap]
  conv => lhs; arg 2; intro t; arg 2; intro b; arg 2; intro e; rw [sumOverSwap]
  conv => lhs; arg 2; intro t; arg 2; intro b; rw [sumOverSwap]
  conv => lhs; arg 2; intro t; rw [sumOverSwap]
  conv => lhs; arg 2; intro t; arg 2; intro p; arg 2; intro b; rw [sumOverSwap]
  conv => lhs; arg 2; intro t; arg 2; intro p; rw [sumOverSwap]
  apply sumOverCongr; intro t; apply sumOverCongr; intro p; apply sumOverCongr; intro q; apply sumOverCongr; intro b; apply sumOverCongr; intro e
  grind only
private theorem contractedTwice {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R)
    (c : Triple (Fin 7) → Word n → ComplexScalar R) (t : Basis n) (p q : Word n) :
    contracted (productIndices modes modes) (fun e t p => leg half A (edgeTriple e) t p) (fun e => extendEdges c e.1 e.2) t p q=
      2*PhysicalCompressedSwap.swapFiber half A frameTriples (fun e p => ComplexScalar.star (c e p)) t p q := by
  let f (e : Edge) := leg half A (edgeTriple e) t p * ComplexScalar.star (extendEdges c e.1 e.2 q)
  have d (i : Fin 7) : f (i,i)=0 := by unfold f; rw [onDiag,show ComplexScalar.star (0:ComplexScalar R)=0 from ComplexScalar.star_ofReal 0,Lean.Grind.Semiring.mul_zero]
  have s (e : Edge) (_ : e∈edges) : f e.swap=f e := by
    rcases e with ⟨i,j⟩; unfold f; change leg half A ((0,j),i) t p*ComplexScalar.star (extendEdges c j i q)=_
    rw [legFlip,skew c i j q]
    have h (z : ComplexScalar R) : ComplexScalar.star (-z)= -ComplexScalar.star z := by apply ComplexScalar.ext <;> simp
    rw [h]; change _=leg half A ((0,i),j) t p*ComplexScalar.star (extendEdges c i j q); grind only
  change sumOver _ f=_
  rw [edgesTwice f d s]; apply congrArg (2*·)
  change sumOver edges f=sumOver (edges.map edgeTriple) _
  simp only [sumOver,List.map_map,Function.comp_def]; apply congrArg List.sum; apply List.map_congr_left
  intro e he; unfold f; rw [onEdges c e he]
def edgeMass {n} (c : Triple (Fin 7) → Word n → ComplexScalar R) :=
  sumOver (MixedDefect.oddWords n) (fun p => sumOver frameTriples (fun u => normSq (c u p)))
def physicalSource {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R)
    (c : Triple (Fin 7) → Word n → ComplexScalar R) : Five (Basis n) → ComplexScalar R :=
  source modes A (fun i j => anchored half A 0 (extendEdges c i j))
private theorem massTwice {n} (c : Triple (Fin 7) → Word n → ComplexScalar R) :
    sumOver modes (fun i => sumOver modes (fun j => sumOver (MixedDefect.oddWords n) (fun p => normSq (extendEdges c i j p))))=2*edgeMass c := by
  let os := MixedDefect.oddWords n
  let f (e : Edge) := sumOver os (fun p => normSq (extendEdges c e.1 e.2 p))
  have d (i : Fin 7) : f (i,i)=0 := by unfold f; simp only [onDiag,normSq_zero,sum0]
  have s (e : Edge) (_ : e∈edges) : f e.swap=f e := by
    rcases e with ⟨i,j⟩
    apply sumOverCongr; intro p
    change normSq (extendEdges c j i p)=normSq (extendEdges c i j p); rw [skew c i j]; simp [normSq]; grind only
  rw [←productSum modes modes f,edgesTwice f d s]; apply congrArg (2*·)
  unfold edgeMass; rw [sumOverSwap]; apply sumOverCongr; intro p
  change sumOver edges _=sumOver (edges.map edgeTriple) _
  unfold sumOver; rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro e he
  exact congrArg normSq (onEdges c e he p)
private theorem realFactor (a : R) (z : ComplexScalar R) : (ofReal a*z).re=a*z.re := by simp [re_mul,ofReal]; grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem secondLayer {n} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (c : Triple (Fin 7) → Word n → ComplexScalar R) :
    let Z := physicalSource half A c
    2*sumOver (indices (qubitIndices n)) (fun u => (ComplexScalar.star (Z u)*Z (act secondSwap u)).re)≤
      12*(4*half^n)*edgeMass c := by
  intro Z
  let xs := qubitIndices n
  let os := MixedDefect.oddWords n
  let S := PhysicalCompressedSwap.swapFiber half A frameTriples (fun u p => ComplexScalar.star (c u p))
  have v := FiveFrameContractions.sourceTwo (qubitIndices n) modes A (fun i j => anchored half A 0 (extendEdges c i j))
  simp only [FiveFrameContractions.anchoredCutTwo] at v
  have x := reshape (productIndices modes modes) xs os (fun e t p => leg half A (edgeTriple e) t p) (fun e => extendEdges c e.1 e.2)
  have eq := congrArg ComplexScalar.re (v.trans x)
  unfold FiveFrameContractions.pairing at eq; simp only [reSum,contractedTwice] at eq
  have scale (f g : ComplexScalar R) : (ComplexScalar.star (2*f)*(2*g)).re=4*(ComplexScalar.star f*g).re := by
    have e : ComplexScalar.star (2:ComplexScalar R)=2 := ComplexScalar.star_ofReal (2:R)
    rw [ComplexScalar.star_mul,e]
    have b : (2:ComplexScalar R)*ComplexScalar.star f*(2*g)=ofReal (4:R)*(ComplexScalar.star f*g) := by change _=4*_; grind only
    rw [b,realFactor]
  simp only [scale,←sumOverMulLeft] at eq
  change sumOver (indices xs) (fun u => (ComplexScalar.star (Z u)*Z (act secondSwap u)).re)=
    4*sumOver xs (fun t => sumOver os (fun p => sumOver os (fun q => (ComplexScalar.star (S t p q)*S t q p).re))) at eq
  have cap := PhysicalCompressedSwap.physicalCompressedSwapBound half unit A orth frameTriples sorted.1
    (fun u hu => _root_.of_decide_eq_true (p:=u.1.1< u.1.2 ∧ u.1.2< u.2) (List.all_eq_true.mp sorted.2 u hu)) (fun u p => ComplexScalar.star (c u p))
  simp only [normSq_star] at cap
  change 2*sumOver xs (fun t => sumOver os (fun p => sumOver os (fun q => (ComplexScalar.star (S t p q)*S t q p).re)))≤(3*(4*half^n))*edgeMass c at cap
  rw [eq]; grind only
theorem zeroLayer {n} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (c : Triple (Fin 7) → Word n → ComplexScalar R) :
    sumOver (indices (qubitIndices n)) (fun u => normSq (physicalSource half A c u))≤(72*half^n)*edgeMass c := by
  have h := FiveFrameContractions.physicalZeroExchange half unit A orth 0 modes (by decide) (extendEdges c)
  dsimp only at h; rw [massTwice] at h; change sumOver _ _≤_ at h
  exact Std.le_trans h (Std.le_of_eq (by grind only))
theorem firstLayer {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (c : Triple (Fin 7) → Word n → ComplexScalar R) :
    let Z := physicalSource half A c
    0≤ sumOver (indices (qubitIndices n)) (fun u => (ComplexScalar.star (Z u)*Z (act firstSwap u)).re) := by
  intro Z
  have h := congrArg ComplexScalar.re (FiveFrameContractions.physicalOneExchange half A orth 0 modes (by decide) (extendEdges c))
  unfold FiveFrameContractions.pairing at h; simp only [reSum,re_ofReal] at h
  change 0≤ sumOver (indices (qubitIndices n)) (fun u => (ComplexScalar.star (Z u)*Z (act firstSwap u)).re)
  rw [show sumOver (indices (qubitIndices n)) (fun u => (ComplexScalar.star (Z u)*Z (act firstSwap u)).re)=_ from h]
  apply Compression.sumOverNonnegative; intro i _; apply Compression.sumOverNonnegative; intro r _; apply normSq_nonnegative
end Order
private theorem genAlternating {A : Type} (Z : Five A → ComplexScalar R)
    (h0 : ∀ a b c d e,Z ((b,a),(c,d),e)= -Z ((a,b),(c,d),e))
    (h1 : ∀ a b c d e,Z ((a,b),(d,c),e)= -Z ((a,b),(c,d),e))
    (h2 : ∀ a b c d e,Z ((a,b),(c,e),d)= -Z ((a,b),(c,d),e)) :
    FiveShuffleCAR.BlockAlternating Z := by
  intro p hp u; rcases u with ⟨⟨a,b⟩,⟨c,d⟩,e⟩
  simp only [FiveShuffleCAR.blocks,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · change Z ((a,b),(c,e),d)=-Z ((a,b),(c,d),e); rw [h2 a b c d e]
  · change Z ((a,b),(d,c),e)=-Z ((a,b),(c,d),e); rw [h1 a b c d e]
  · change Z ((a,b),(d,e),c)=Z ((a,b),(c,d),e); rw [h2 a b d c e,h1 a b c d e]; grind only
  · change Z ((a,b),(e,c),d)=Z ((a,b),(c,d),e); rw [h1 a b c e d,h2 a b c d e]; grind only
  · change Z ((a,b),(e,d),c)=-Z ((a,b),(c,d),e); rw [h1 a b d e c,h2 a b d c e,h1 a b c d e]; grind only
  · change Z ((b,a),(c,d),e)=-Z ((a,b),(c,d),e); rw [h0 a b c d e]
  · change Z ((b,a),(c,e),d)=Z ((a,b),(c,d),e); rw [h2 b a c d e,h0 a b c d e]; grind only
  · change Z ((b,a),(d,c),e)=Z ((a,b),(c,d),e); rw [h1 b a c d e,h0 a b c d e]; grind only
  · change Z ((b,a),(d,e),c)=-Z ((a,b),(c,d),e); rw [h2 b a d c e,h1 b a c d e,h0 a b c d e]; grind only
  · change Z ((b,a),(e,c),d)=-Z ((a,b),(c,d),e); rw [h1 b a c e d,h2 b a c d e,h0 a b c d e]; grind only
  · change Z ((b,a),(e,d),c)=Z ((a,b),(c,d),e); rw [h1 b a d e c,h2 b a d c e,h1 b a c d e,h0 a b c d e]; grind only
private theorem minusSum {I : Type} (xs : List I) (v : I → C) : sumOver xs (fun i => -v i)= -sumOver xs v := by
  have e := sumOverMulLeft xs v (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at e; exact e.symm
private theorem waveSkew {n} (half : R) (c : Triple (Fin 7) → Word n → ComplexScalar R) (i j : Fin 7)
    (u : Four (Basis n)) :
    PhysicalUniformOccupation.wave half (extendEdges c j i) u= -PhysicalUniformOccupation.wave half (extendEdges c i j) u := by
  unfold PhysicalUniformOccupation.wave
  refine (sumOverCongr _ (fun p => ?_)).trans (minusSum _ _)
  rw [skew c i j p,Lean.Grind.Ring.neg_mul]
theorem sourceSkew {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R)
    (c : Triple (Fin 7) → Word n → ComplexScalar R) :
    FiveShuffleCAR.BlockAlternating (physicalSource half A c) := by
  let Z := physicalSource half A c
  let Y := fun i j => anchored half A 0 (extendEdges c i j)
  have head (i j : Fin 7) (u : Triple (Basis n)) : Y j i u = -Y i j u := by
    unfold Y anchored; simp only [waveSkew half c i j,Lean.Grind.Ring.mul_neg,minusSum]
  have tail (i j : Fin 7) (a b d : Basis n) :
      Y i j ((b,a),d)= -Y i j ((a,b),d) ∧ Y i j ((a,d),b)= -Y i j ((a,b),d) := by
    let W := PhysicalUniformOccupation.wave half (extendEdges c i j)
    have e1 (t : Basis n) : W ((t,b),a,d)= -W ((t,a),b,d) := by
      exact FiveFrameContractions.waveReorder half (extendEdges c i j) ((t,a),b,d) ((0,2),(1,3)) (by decide)
    have e2 (t : Basis n) : W ((t,a),d,b)= -W ((t,a),b,d) := by
      exact FiveFrameContractions.waveReorder half (extendEdges c i j) ((t,a),b,d) ((0,1),(3,2)) (by decide)
    change (sumOver _ (fun t => ComplexScalar.star (A t 0)*W ((t,b),a,d))= -sumOver _ (fun t => ComplexScalar.star (A t 0)*W ((t,a),b,d))) ∧
      sumOver _ (fun t => ComplexScalar.star (A t 0)*W ((t,a),d,b))= -sumOver _ (fun t => ComplexScalar.star (A t 0)*W ((t,a),b,d))
    constructor
    · simp only [e1,Lean.Grind.Ring.mul_neg,minusSum]
    · simp only [e2,Lean.Grind.Ring.mul_neg,minusSum]
  have expand (a b d e f : Basis n) :
    Z ((a,b),(d,e),f) = sumOver modes (fun i => sumOver modes (fun j => (A a i*A b j)*Y i j ((d,e),f))) :=
    productSum modes modes (fun r => (A a r.1*A b r.2)*Y r.1 r.2 ((d,e),f))
  apply genAlternating Z
  · intro a b d e f; rw [expand,expand,sumOverSwap,←minusSum]; apply sumOverCongr; intro i
    rw [←minusSum]; apply sumOverCongr; intro j; rw [head i j]; grind only
  · intro a b d e f; rw [expand,expand,←minusSum]; apply sumOverCongr; intro i
    rw [←minusSum]; apply sumOverCongr; intro j; rw [(tail i j d e f).1,Lean.Grind.Ring.mul_neg]
  · intro a b d e f; rw [expand,expand,←minusSum]; apply sumOverCongr; intro i
    rw [←minusSum]; apply sumOverCongr; intro j; rw [(tail i j d e f).2,Lean.Grind.Ring.mul_neg]
section Norm
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
theorem physicalTwoLinkBound {n} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) (c : Triple (Fin 7) → Word n → ComplexScalar R) :
    sumOver (indices (qubitIndices n)) (fun u => normSq (merge (physicalSource half A c) u))≤
      1440*half^n * edgeMass c := by
  let Z := physicalSource half A c
  let xs := indices (qubitIndices n)
  let N := edgeMass c
  have car := FiveShuffleCAR.fiveShuffleCAR (qubitIndices n) (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n) Z (sourceSkew half A c)
  have z := zeroLayer half unit A orth c
  have one := firstLayer half A orth c
  have two := secondLayer half unit A orth c
  change sumOver xs (fun u => normSq (Z u))≤72*half^n*N at z
  change 0≤ sumOver xs (fun u => (ComplexScalar.star (Z u)*Z (act firstSwap u)).re) at one
  change 2*sumOver xs (fun u => (ComplexScalar.star (Z u)*Z (act secondSwap u)).re)≤12*(4*half^n)*N at two
  change sumOver xs (fun u => normSq (merge Z u))≤1440*half^n*N
  rw [car]; grind only
end Norm
end RankSeven.PhysicalTwoLinkBound
end
section
namespace RankSeven.FiveVolumeBessel
open Lean.Grind Pauli ComplexScalar FiveShuffleCAR
variable {R C α I : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
def adjacent (g : Fin 4) : Perm := [((1,0),(2,3),4),((0,2),(1,3),4),((0,1),(3,2),4),((0,1),(2,4),3)].getD g.val ident
private def inverseAt (p : Perm) (k : Fin 5) : Fin 5 :=
  if p.1.1=k then 0 else if p.1.2=k then 1 else if p.2.1.1=k then 2 else if p.2.1.2=k then 3 else 4
private def inverse (p : Perm) : Perm := ((inverseAt p 0,inverseAt p 1),(inverseAt p 2,inverseAt p 3),inverseAt p 4)
private def choiceChange (g : Fin 4) (i : Fin 10) : Fin 10 :=
  let changes : List (List (Fin 10)) := [[0,4,5,6,1,2,3,7,8,9],
    [1,0,2,3,4,7,8,5,6,9],
    [0,2,1,3,5,4,6,7,9,8],
    [0,1,3,2,4,6,5,8,7,9]]
  ((changes.getD g.val []).getD i.val 0)
private def innerBlock (g : Fin 4) (i : Fin 10) := act (act (shuffle i) (adjacent g)) (inverse (shuffle (choiceChange g i)))
private theorem signs : ∀ g : Fin 4, act (adjacent g) (adjacent g)=ident ∧ (choices.map (choiceChange g)).Perm choices := by decide
set_option synthInstance.maxSize 200 in
set_option maxRecDepth 40000 in
private theorem rowTable : ∀ g : Fin 4, ∀ i : Fin 10, innerBlock g i∈blocks ∧
    act (shuffle i) (adjacent g)=act (innerBlock g i) (shuffle (choiceChange g i)) ∧
    (odd (shuffle i) ^^ odd (innerBlock g i))= !odd (shuffle (choiceChange g i)) := by decide
private theorem sumPerm {A : Type} {xs ys : List A} (h : xs.Perm ys) (f : A → C) :
    sumOver xs f=sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e1 e2 => exact e1.trans e2
private theorem minusSum {A : Type} (xs : List A) (F : A → C) : sumOver xs (fun i => -F i)= -sumOver xs F := by
  have e := sumOverMulLeft xs F (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at e; exact e.symm
private theorem signJoin (a b c : Bool) (h : (a^^b)= !c) (z : C) :
    GenericExteriorKernel.signed a (GenericExteriorKernel.signed b z)= -GenericExteriorKernel.signed c z := by
  cases a <;> cases b <;> cases c <;> simp_all [GenericExteriorKernel.signed] <;> grind only
theorem mergeAdjacent (Z : Five α → ComplexScalar R) (hz : BlockAlternating Z) (g : Fin 4) (u : Five α) :
    merge Z (act (adjacent g) u)= -merge Z u := by
  let term (i : Fin 10) := GenericExteriorKernel.signed (odd (shuffle i)) (Z (act (shuffle i) u))
  have row (i : Fin 10) : GenericExteriorKernel.signed (odd (shuffle i)) (Z (act (shuffle i) (act (adjacent g) u)))= -term (choiceChange g i) := by
    obtain ⟨hin,hc,hs⟩ := rowTable g i
    rw [actCompose,hc,←actCompose,hz _ hin]; exact signJoin _ _ _ hs _
  unfold merge; rw [sumOverCongr _ row,minusSum]; apply congrArg Neg.neg
  simpa only [sumOver,List.map_map,Function.comp_def] using sumPerm (signs g).2 term
def steps (k : Fin 120) : List (Fin 4) :=
  let stage (last count : Nat) := (List.range count).map (fun j => Fin.ofNat 4 (last-j))
  stage 0 (k.val%2) ++ stage 1 ((k.val/2)%3) ++ stage 2 ((k.val/6)%4) ++ stage 3 ((k.val/24)%5)
def applySteps {α : Type} (w : List (Fin 4)) (u : Five α) := w.foldl (fun v g => act (adjacent g) v) u
def orderedModes : Five (Fin 7) := ((1,2),(3,4),5)
def labels (k : Fin 120) := applySteps (steps k) orderedModes
set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem labelsNodup : ((List.finRange 120).map labels).Nodup := by decide
private theorem labelInjective (k l : Fin 120) (h : labels k=labels l) : k=l := by
  have inject (xs : List (Fin 120)) (nd : (xs.map labels).Nodup) (hk : k∈xs) (hl : l∈xs) : k=l := by
    induction xs with
    | nil => simp at hk
    | cons a xs ih =>
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp hk with ka|kt <;> rcases List.mem_cons.mp hl with la|lt
      · exact ka.trans la.symm
      · exact False.elim (absent (List.mem_map.mpr ⟨l,lt,h.symm.trans (congrArg labels ka)⟩))
      · exact False.elim (absent (List.mem_map.mpr ⟨k,kt,h.trans (congrArg labels la)⟩))
      · exact ih tail kt lt
  exact inject _ labelsNodup (List.mem_finRange k) (List.mem_finRange l)
def productColumn (A : α → I → ComplexScalar R) (v : Five I) (u : Five α) :=
  ((A u.1.1 v.1.1*A u.1.2 v.1.2)*(A u.2.1.1 v.2.1.1*A u.2.1.2 v.2.1.2))*A u.2.2 v.2.2
private theorem productGram [DecidableEq I] (xs : List α) (A : α → I → ComplexScalar R)
    (orth : ∀ i j, sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0)
    (u v : Five I) :
    sumOver (indices xs) (fun t => ComplexScalar.star (productColumn A u t)*productColumn A v t)=if u=v then 1 else 0 := by
  let h (i j : I) (a : α) := ComplexScalar.star (A a i)*A a j
  let es := productIndices xs xs
  let f (a : α × α) := h u.1.1 v.1.1 a.1*h u.1.2 v.1.2 a.2
  let g (a : α × α) := h u.2.1.1 v.2.1.1 a.1*h u.2.1.2 v.2.1.2 a.2
  let last := h u.2.2 v.2.2
  have eqGram := factorProductSum es (productIndices es xs) f (fun y => g y.1*last y.2)
  rw [factorProductSum,factorProductSum,factorProductSum] at eqGram
  refine (sumOverCongr (indices xs) (g:=fun a => f a.1*(g a.2.1*last a.2.2)) (fun a => ?_)).trans (eqGram.trans ?_)
  · unfold productColumn f g last h; simp only [ComplexScalar.star_mul]; grind only
  · unfold last h; simp only [orth]
    rcases u with ⟨⟨a,b⟩,⟨c,d⟩,e⟩; rcases v with ⟨⟨i,j⟩,⟨k,l⟩,m⟩
    by_cases a0 : a=i <;> by_cases b0 : b=j <;> by_cases c0 : c=k <;> by_cases d0 : d=l <;> by_cases e0 : e=m <;>
      simp [a0,b0,c0,d0,e0] <;> grind only
private theorem productAdjacent (A : α → I → ComplexScalar R) (v : Five I) (u : Five α) (g : Fin 4) :
    productColumn A (act (adjacent g) v) (act (adjacent g) u)=productColumn A v u := by
  have gg : g=0 ∨ g=1 ∨ g=2 ∨ g=3 := by revert g; decide
  rcases u with ⟨⟨a,b⟩,⟨c,d⟩,e⟩; rcases v with ⟨⟨i,j⟩,⟨k,l⟩,m⟩
  rcases gg with rfl|rfl|rfl|rfl
  · change ((A b j*A a i)*(A c k*A d l))*A e m=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A a i*A c k)*(A b j*A d l))*A e m=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A a i*A b j)*(A d l*A c k))*A e m=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A a i*A b j)*(A c k*A e m))*A d l=((A a i*A b j)*(A c k*A d l))*A e m; grind only
def productAmplitude (xs : List α) (A : α → I → ComplexScalar R) (v : Five I) (Z : Five α → ComplexScalar R) :=
  sumOver (indices xs) (fun u => ComplexScalar.star (productColumn A v u)*merge Z u)
theorem amplitudeAdjacent [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀ a,a∈xs)
    (A : α → I → ComplexScalar R) (v : Five I) (Z : Five α → ComplexScalar R) (hz : BlockAlternating Z) (g : Fin 4) :
    productAmplitude xs A (act (adjacent g) v) Z= -productAmplitude xs A v Z := by
  unfold productAmplitude
  rw [←changeVariables xs nd full _ _ (signs g).1 (signs g).1 (fun u => ComplexScalar.star (productColumn A (act (adjacent g) v) u)*merge Z u)]
  simp only [productAdjacent,mergeAdjacent Z hz,Lean.Grind.Ring.mul_neg,minusSum]
private theorem amplitudeNorm [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀ a,a∈xs)
    (A : α → I → ComplexScalar R) (v : Five I) (Z : Five α → ComplexScalar R) (hz : BlockAlternating Z) (w : List (Fin 4)) :
    normSq (productAmplitude xs A (applySteps w v) Z)=normSq (productAmplitude xs A v Z) := by
  induction w generalizing v with
  | nil => rfl
  | cons g w ih =>
    change normSq (productAmplitude xs A (applySteps w (act (adjacent g) v)) Z)=_
    rw [ih,amplitudeAdjacent xs nd full A v Z hz g]; simp [normSq]; grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
set_option maxRecDepth 20000 in
theorem volumeBessel [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀ a,a∈xs)
    (A : α → Fin 7 → ComplexScalar R)
    (orth : ∀ i j,sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0)
    (Z : Five α → ComplexScalar R) (hz : BlockAlternating Z) :
    120*normSq (productAmplitude xs A orderedModes Z)≤ sumOver (indices xs) (fun u => normSq (merge Z u)) := by
  let ks := List.finRange 120
  have gram (i j : Fin 120) :
      sumOver (indices xs) (fun u => ComplexScalar.star (productColumn A (labels i) u)*productColumn A (labels j) u)=if i=j then 1 else 0 := by
    rw [productGram xs A orth]
    by_cases h : i=j
    · simp [h]
    · have ne : labels i≠labels j := fun e => h (labelInjective i j e)
      simp [h,ne]
  have b := PhysicalCutCapacities.frameBessel ks (indices xs) (List.nodup_finRange 120) List.mem_finRange
    (fun u i => productColumn A (labels i) u) gram (merge Z)
  change sumOver ks (fun i => normSq (productAmplitude xs A (labels i) Z))≤_ at b
  have h (i : Fin 120) : normSq (productAmplitude xs A (labels i) Z)=normSq (productAmplitude xs A orderedModes Z) :=
    amplitudeNorm xs nd full A orderedModes Z hz (steps i)
  rw [sumOverCongr ks h] at b
  have many (z : R) : sumOver ks (fun _ => z)=120*z := by
    have sumInt {B : Type} (is : List B) (f : B → Int) :
        Int.cast (R:=R) (sumOver is f)=sumOver is (fun i => Int.cast (R:=R) (f i)) := by
      induction is with
      | nil => exact Lean.Grind.Ring.intCast_zero
      | cons i is ih => change Int.cast (f i+sumOver is f)=_; rw [Lean.Grind.Ring.intCast_add,ih]; rfl
    have e : sumOver ks (fun _ => (1:Int))=120 := by decide
    have hc := congrArg (Int.cast (R:=R)) e
    rw [sumInt] at hc
    simp only [Lean.Grind.Ring.intCast_one,show Int.cast (R:=R) (120:Int)=(120:R) from Lean.Grind.Ring.intCast_ofNat 120] at hc
    rw [←hc,sumOverMulRight]; apply sumOverCongr; intro i; rw [Lean.Grind.Semiring.one_mul]
  rw [many] at b; exact b
end Order
end RankSeven.FiveVolumeBessel
end
section
namespace RankSeven.PackingDual
open Lean.Grind Pauli ExteriorCuts
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
def occupied (w : Wedge7) (i : Fin 7) : Bool :=
  w.i==i || w.j==i || w.k==i || w.m==i
inductive Row
  | directed (ignored fixed : Fin 7)
  | triple (a b c : Fin 7)
  | omitPair (a b : Fin 7)
  deriving DecidableEq, Repr
def Row.legal : Row → Bool
  | .directed i j => i != j
  | .triple i j k => decide (i< j ∧ j< k)
  | .omitPair i j => decide (i< j)
def Row.covers (row : Row) (w : Wedge7) : Bool :=
  match row with
  | .directed i j => !occupied w i && occupied w j
  | .triple i j k => occupied w i && occupied w j && occupied w k
  | .omitPair i j => !occupied w i && !occupied w j
def Row.cap : Row → Nat | .directed .. => 2 | _ => 1
variable {R : Type} [Lean.Grind.CommRing R]
def rowMass (x : Wedge7 → R) (r : Row) := sumOver wedges fun w => if r.covers w then x w else 0
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def RowsHold (x : Wedge7 → R) : Prop := ∀ r : Row, r.legal=true → rowMass x r≤ Nat.cast r.cap
end RankSeven.PackingDual
end

section
namespace RankSeven.PhysicalDirectedCapacity
open Lean.Grind Pauli ComplexScalar FiveShuffleCAR FiveVolumeBessel PhysicalTwoLinkBound
open PhysicalCutCapacities (Triple triples columnCoef rowMass)
open FiveFrameContractions (anchored source)
open GenericExteriorKernel (signed)
variable {R C α I : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
private def inverseShuffle (i : Fin 10) : Perm := [((0,1),(2,3),4),
  ((0,2),(1,3),4),
  ((0,2),(3,1),4),
  ((0,2),(3,4),1),
  ((2,0),(1,3),4),
  ((2,0),(3,1),4),
  ((2,0),(3,4),1),
  ((2,3),(0,1),4),
  ((2,3),(0,4),1),
  ((2,3),(4,0),1)].getD i.val ident
private theorem twoSided : ∀ i : Fin 10, act (shuffle i) (inverseShuffle i)=ident ∧ act (inverseShuffle i) (shuffle i)=ident := by decide
private theorem choiceCases (i : Fin 10) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by revert i; decide
private theorem productShuffle (A : α → I → ComplexScalar R) (v : Five I) (u : Five α) (s : Fin 10) :
    productColumn A (act (shuffle s) v) (act (shuffle s) u)=productColumn A v u := by
  rcases v with ⟨⟨i,j⟩,⟨k,l⟩,m⟩; rcases u with ⟨⟨a,b⟩,⟨c,d⟩,e⟩
  rcases choiceCases s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change ((A a i*A b j)*(A c k*A d l))*A e m=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A a i*A c k)*(A b j*A d l))*A e m=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A a i*A d l)*(A b j*A c k))*A e m=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A a i*A e m)*(A b j*A c k))*A d l=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A b j*A c k)*(A a i*A d l))*A e m=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A b j*A d l)*(A a i*A c k))*A e m=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A b j*A e m)*(A a i*A c k))*A d l=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A c k*A d l)*(A a i*A b j))*A e m=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A c k*A e m)*(A a i*A b j))*A d l=((A a i*A b j)*(A c k*A d l))*A e m; grind only
  · change ((A d l*A e m)*(A a i*A b j))*A c k=((A a i*A b j)*(A c k*A d l))*A e m; grind only
private theorem shuffleMove [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀a,a∈xs)
    (A : α → I → ComplexScalar R) (v : Five I) (Z : Five α → ComplexScalar R) (s : Fin 10) :
    sumOver (indices xs) (fun u => ComplexScalar.star (productColumn A v u)*Z (act (shuffle s) u)) =
      sumOver (indices xs) (fun u => ComplexScalar.star (productColumn A (act (shuffle s) v) u)*Z u) := by
  rw [←changeVariables xs nd full (inverseShuffle s) (shuffle s) (twoSided s).1 (twoSided s).2
    (fun u => ComplexScalar.star (productColumn A v u)*Z (act (shuffle s) u))]
  apply sumOverCongr; intro u
  have h := productShuffle A v (act (inverseShuffle s) u) s
  rw [actCompose,(twoSided s).1,actIdent] at h ⊢; rw [h]
private theorem signSum {B : Type} (xs : List B) (b : Bool) (F : B → C) :
    sumOver xs (fun i => signed b (F i))=signed b (sumOver xs F) := by
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true]
  have e := sumOverMulLeft xs F (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at e; exact e.symm
private theorem mulSign (b : Bool) (z w : C) : z*signed b w=signed b (z*w) := by
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,Lean.Grind.Ring.mul_neg]
private theorem productSum {A B : Type} (xs : List A) (ys : List B) (F : A × B → C) :
    sumOver (productIndices xs ys) F=sumOver xs (fun i => sumOver ys (fun j => F (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
def physicalLabels (i : Fin 10) := act (shuffle i) orderedModes
def frameTriple (i : Fin 10) := edgeTriple (physicalLabels i).1
def complement (i : Fin 10) : Four (Fin 7) := ((0,(physicalLabels i).2.1.1),(physicalLabels i).2.1.2,(physicalLabels i).2.2)
def select (u : Triple (Fin 7)) := (choices.find? (fun i => decide (frameTriple i=u))).getD 0
def witness {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (u : Triple (Fin 7)) (p : Word n) :=
  signed (odd (shuffle (select u))) (ComplexScalar.star (columnCoef half A (complement (select u)) p))
private theorem labelFacts : ∀ i : Fin 10, (physicalLabels i).1.1∈modes ∧ (physicalLabels i).1.2∈modes ∧
    (physicalLabels i).1.1<(physicalLabels i).1.2 ∧ select (frameTriple i)=i := by decide
private theorem enumerates : frameTriples=choices.map frameTriple := by decide
def tailProduct (A : α → Fin 7 → ComplexScalar R) (v : Triple (Fin 7)) (u : Triple α) :=
  A u.1.1 v.1.1*A u.1.2 v.1.2*A u.2 v.2
private theorem evalPair (xs : List α) (A : α → Fin 7 → ComplexScalar R)
    (orth : ∀ i j,sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0)
    (v : Five (Fin 7)) (i j : Fin 7) (Y : Triple α → ComplexScalar R) :
    sumOver (indices xs) (fun u => ComplexScalar.star (productColumn A v u)*FiveFrameContractions.slotPair A i j Y u) =
      (if v.1.1=i then (1:ComplexScalar R) else 0)*((if v.1.2=j then 1 else 0)*
        sumOver (triples xs) (fun t => ComplexScalar.star (tailProduct A v.2 t)*Y t)) := by
  let f (a : α) := ComplexScalar.star (A a v.1.1)*A a i
  let g (b : α) := ComplexScalar.star (A b v.1.2)*A b j
  let h (t : Triple α) := ComplexScalar.star (tailProduct A v.2 t)*Y t
  have value := factorProductSum (productIndices xs xs) (triples xs) (fun ab => f ab.1*g ab.2) h
  rw [factorProductSum] at value
  have eq := sumOverCongr (indices xs) (g:=fun u => (f u.1.1*g u.1.2)*h u.2)
    (fun u => show ComplexScalar.star (productColumn A v u)*FiveFrameContractions.slotPair A i j Y u=(f u.1.1*g u.1.2)*h u.2 by
      unfold productColumn FiveFrameContractions.slotPair f g h tailProduct; simp only [ComplexScalar.star_mul]; grind only)
  refine eq.trans (value.trans ?_)
  unfold f g h; rw [orth,orth]; grind only
private theorem collapse {B : Type} [DecidableEq B] (xs : List B) (nd : xs.Nodup) (i : B) (hi : i∈xs) (F : B → ComplexScalar R) :
    sumOver xs (fun j => (if i=j then 1 else 0)*F j)=F i := by
  refine (sumOverCongr xs (g:=fun j => if i=j then F j else 0) (fun j => ?_)).trans
    (ExteriorPauliBase.sumOnIndex xs i F nd hi)
  by_cases h : i=j <;> simp [h,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul]
private theorem productSource (xs : List α) (A : α → Fin 7 → ComplexScalar R)
    (orth : ∀ i j,sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0)
    (v : Five (Fin 7)) (h1 : v.1.1∈modes) (h2 : v.1.2∈modes) (Y : Fin 7 → Fin 7 → Triple α → ComplexScalar R) :
    sumOver (indices xs) (fun u => ComplexScalar.star (productColumn A v u)*source modes A Y u)=
      sumOver (triples xs) (fun t => ComplexScalar.star (tailProduct A v.2 t)*Y v.1.1 v.1.2 t) := by
  unfold source; simp only [sumOverMulLeft]; rw [sumOverSwap]; simp only [evalPair xs A orth]
  rw [productSum]
  let H (i j : Fin 7) := sumOver (triples xs) (fun t => ComplexScalar.star (tailProduct A v.2 t)*Y i j t)
  have h (i) := collapse modes (by decide) v.1.2 h2 (H i)
  have k := collapse modes (by decide) v.1.1 h1 (fun i => H i v.1.2)
  change sumOver modes (fun i => sumOver modes (fun j => (if v.1.1=i then 1 else 0)*((if v.1.2=j then 1 else 0)*H i j)))=_
  have move (i : Fin 7) := (sumOverMulLeft modes (fun j => (if v.1.2=j then 1 else 0)*H i j)
    (if v.1.1=i then (1:ComplexScalar R) else 0)).symm
  rw [sumOverCongr modes move]; simp only [h]; exact k
private theorem tailEval {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (v : Triple (Fin 7)) (c : Word n → ComplexScalar R) :
    sumOver (triples (qubitIndices n)) (fun t => ComplexScalar.star (tailProduct A v t)*anchored half A 0 c t) =
      sumOver (MixedDefect.oddWords n) (fun p => c p*columnCoef half A ((0,v.1.1),v.1.2,v.2) p) := by
  let xs := qubitIndices n
  let os := MixedDefect.oddWords n
  change sumOver (triples xs) (fun t => ComplexScalar.star (tailProduct A v t)*sumOver xs (fun a => ComplexScalar.star (A a 0)*
    sumOver os (fun p => c p*WedgeSquareIntertwiner.wedgeSquareColumn half p ((a,t.1.1),t.1.2,t.2)))) =
    sumOver os (fun p => c p*sumOver (fourIndices xs) (fun t => ComplexScalar.star (tensorFour A t ((0,v.1.1),v.1.2,v.2))*
      WedgeSquareIntertwiner.wedgeSquareColumn half p t))
  unfold triples fourIndices; simp only [productSum,sumOverMulLeft]
  conv => lhs; arg 2; intro b; arg 2; intro c; arg 2; intro d; rw [sumOverSwap]
  conv => lhs; arg 2; intro b; arg 2; intro c; rw [sumOverSwap]
  conv => lhs; arg 2; intro b; rw [sumOverSwap]
  conv => lhs; rw [sumOverSwap]
  conv => lhs; arg 2; intro p; arg 2; intro b; arg 2; intro c; rw [sumOverSwap]
  conv => lhs; arg 2; intro p; arg 2; intro b; rw [sumOverSwap]
  conv => lhs; arg 2; intro p; rw [sumOverSwap]
  apply sumOverCongr; intro p; apply sumOverCongr; intro e; apply sumOverCongr; intro b; apply sumOverCongr; intro c; apply sumOverCongr; intro d
  unfold tailProduct tensorFour tensor; simp only [ComplexScalar.star_mul]; grind only
private theorem signNorm (b : Bool) (z : ComplexScalar R) : normSq (signed b (ComplexScalar.star z))=normSq z := by
  cases b <;> simp only [signed,Bool.false_eq_true,ite_true,ite_false,normSq_star]
  simp [normSq]; grind only
private theorem toRealSum {B : Type} (xs : List B) (f : B → R) :
    sumOver xs (fun i => ofReal (f i))=ofReal (sumOver xs f) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change ofReal (f i)+sumOver xs _=ofReal (f i+sumOver xs f); rw [ih]; apply ComplexScalar.ext <;> simp <;> grind only
def targetMass {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) :=
  sumOver choices (fun i => rowMass half A (complement i))
theorem witnessNorm {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) :
    edgeMass (witness half A)=targetMass half A := by
  unfold edgeMass targetMass; rw [sumOverSwap,enumerates]
  simp only [sumOver,List.map_map,Function.comp_def]; apply congrArg List.sum; apply List.map_congr_left
  intro i _; unfold rowMass witness; rw [(labelFacts i).2.2.2]
  exact sumOverCongr (MixedDefect.oddWords n) (fun p => signNorm _ _)
theorem witnessAmplitude {n} (half : R) (A : Basis n → Fin 7 → ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    productAmplitude (qubitIndices n) A orderedModes (physicalSource half A (witness half A))=ofReal (targetMass half A) := by
  let xs := qubitIndices n
  let Z := physicalSource half A (witness half A)
  unfold productAmplitude merge
  simp only [sumOverMulLeft,mulSign]; rw [sumOverSwap]; simp only [signSum]
  unfold targetMass; rw [←toRealSum]; apply sumOverCongr; intro i
  rw [shuffleMove (qubitIndices n) (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n)]
  let v := physicalLabels i
  change signed (odd (shuffle i)) (sumOver (indices xs) (fun u => ComplexScalar.star (productColumn A v u)*
    source modes A (fun a b => anchored half A 0 (extendEdges (witness half A) a b)) u))=_
  rw [productSource xs A orth v (labelFacts i).1 (labelFacts i).2.1,tailEval]
  have coeff (p : Word n) : extendEdges (witness half A) v.1.1 v.1.2 p=
      signed (odd (shuffle i)) (ComplexScalar.star (columnCoef half A (complement i) p)) := by
    unfold extendEdges; rw [if_pos (labelFacts i).2.2.1]
    change signed (odd (shuffle (select (frameTriple i)))) (ComplexScalar.star (columnCoef half A (complement (select (frameTriple i))) p))=_
    rw [(labelFacts i).2.2.2]
  let f (p : Word n) := columnCoef half A (complement i) p
  change signed (odd (shuffle i)) (sumOver (MixedDefect.oddWords n) (fun p => extendEdges (witness half A) v.1.1 v.1.2 p*f p))=
    ofReal (sumOver (MixedDefect.oddWords n) (fun p => normSq (f p)))
  have row (p : Word n) :
      extendEdges (witness half A) v.1.1 v.1.2 p*f p = signed (odd (shuffle i)) (ofReal (normSq (f p))) := by
    rw [coeff,←ComplexScalar.star_mul_self]; change signed _ (ComplexScalar.star (f p))*f p=signed _ _
    cases odd (shuffle i) <;> simp only [signed,Bool.false_eq_true,ite_true,ite_false,Lean.Grind.Ring.neg_mul]
  rw [sumOverCongr _ row,signSum,toRealSum]; cases odd (shuffle i) <;> simp only [signed,Bool.false_eq_true,ite_true,ite_false] <;> grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem directedPauliMass {n} (half : R) (unit : 2*half=1) (A : Basis n → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) : targetMass half A≤12*half^n := by
  let c := witness half A
  let Z := physicalSource half A c
  let N := targetMass half A
  let xs := qubitIndices n
  have b := FiveVolumeBessel.volumeBessel xs (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n) A orth Z
    (PhysicalTwoLinkBound.sourceSkew half A c)
  have upper := PhysicalTwoLinkBound.physicalTwoLinkBound half unit A orth c
  have mass := witnessNorm half A
  have amplitude := witnessAmplitude half A orth
  change productAmplitude xs A orderedModes Z=ofReal N at amplitude
  rw [amplitude,normSq_ofReal] at b; change edgeMass c=N at mass
  rw [mass] at upper
  have both := Std.le_trans b upper
  have hnon (m : Nat) : 0≤ half^m := by
    induction m with
    | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind only
    | succ m ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih (by grind only)
  by_cases h : N≤12*half^n
  · exact h
  · have positive : 0< N := by have hn := hnon n; grind only
    have strict := Lean.Grind.OrderedRing.mul_pos (show 0< N-12*half^n by grind only) positive
    grind only
def relabel (ignored fixed : Fin 7) (i : Fin 7) : Fin 7 :=
  ([fixed]++(List.finRange 7).filter (fun j => j != ignored && j != fixed)++[ignored]).getD i.val 0
private def unsorted (ignored fixed : Fin 7) (i : Fin 10) :=
  PhysicalWedges.mapFourSites (relabel ignored fixed) (complement i)
private def sortPerm (u : Four (Fin 7)) : ExteriorPauliBase.Permutation :=
  if u.1.1< u.1.2 then ((0,1),(2,3))
  else if u.1.1< u.2.1 then ((1,0),(2,3))
  else if u.1.1< u.2.2 then ((1,2),(0,3))
  else ((1,2),(3,0))
private theorem sortPermLegal (u : Four (Fin 7)) : sortPerm u∈ExteriorPauliBase.permutations := by
  unfold sortPerm; split
  · decide
  · split
    · decide
    · split <;> decide
private def sortedTuple (ignored fixed : Fin 7) (i : Fin 10) :=
  let u := unsorted ignored fixed i
  GenericExteriorKernel.reorder u (sortPerm u)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem enumeration : ∀ i j : Fin 7, i≠j →
    (choices.map (sortedTuple i j)).Perm ((ExteriorCuts.wedges.filter (PackingDual.Row.directed i j).covers).map FrameExteriorSector.sourceTuple) := by decide
set_option maxRecDepth 20000 in
private theorem relabelInjective : ∀ i j : Fin 7, i≠j → ∀ a b : Fin 7, relabel i j a=relabel i j b → a=b := by decide
private theorem sumPerm {B : Type} {xs ys : List B} (h : xs.Perm ys) (f : B → C) :
    sumOver xs f=sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e1 e2 => exact e1.trans e2
private theorem filterSum {B : Type} (xs : List B) (keep : B → Bool) (f : B → C) :
    sumOver (xs.filter keep) f=sumOver xs (fun i => if keep i then f i else 0) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filter_cons]; cases h : keep i
    · change sumOver (xs.filter keep) f = (if keep i then f i else 0)+_; rw [h,ih]; simp only [Bool.false_eq_true,ite_false,AddCommMonoid.zero_add]; rfl
    · change f i+sumOver (xs.filter keep) f=(if keep i then f i else 0)+_; rw [h,ih]; rfl
theorem physicalDirectedCapacity (half : R) (unit : 2*half=1) (k : Nat)
    (A : Basis (k+3) → Fin 7 → ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (ignored fixed : Fin 7) (ne : ignored≠fixed) :
    PackingDual.rowMass (fun w => (PhysicalCompressionEffect.physicalEntries half unit k A).realPart w w)
      (.directed ignored fixed)≤2 := by
  let p := relabel ignored fixed
  let B := fun t i => A t (p i)
  have orthB : PhysicalCompressionEffect.OrthonormalFrame B := by
    intro i j; change sumOver _ (fun t => ComplexScalar.star (A t (p i))*A t (p j))=_
    rw [orth]; by_cases eq : i=j
    · simp [eq]
    · have pe : p i≠p j := fun z => eq (relabelInjective ignored fixed ne i j z)
      simp [eq,pe]
  let f := fun w => (PhysicalCompressionEffect.physicalEntries half unit k A).realPart w w
  let ws := ExteriorCuts.wedges.filter (PackingDual.Row.directed ignored fixed).covers
  let q := 4*half^(k+3)
  let M := fun v => 2*rowMass half A v
  have eqS (i : Fin 10) : M (sortedTuple ignored fixed i)=2*rowMass half B (complement i) := by
    exact PhysicalCutCapacities.massReorder half unit A (unsorted ignored fixed i) _ (sortPermLegal _)
  have eqW (w : ExteriorCuts.Wedge7) : M (FrameExteriorSector.sourceTuple w)=(3*q)*f w :=
    PhysicalCutCapacities.coordinateMass half unit k A w
  have eq := sumPerm (enumeration ignored fixed ne) M
  have mapS {U V : Type} (xs : List U) (F : V → R) (map : U → V) :
      sumOver (xs.map map) F=sumOver xs (fun i => F (map i)) := by simp [sumOver,List.map_map,Function.comp_def]
  change sumOver (choices.map (sortedTuple ignored fixed)) M=sumOver (ws.map FrameExteriorSector.sourceTuple) M at eq
  rw [mapS,mapS,sumOverCongr choices eqS,sumOverCongr ws eqW,←sumOverMulLeft,←sumOverMulLeft] at eq
  change 2*targetMass half B=(3*q)*sumOver ws f at eq
  have cap := directedPauliMass half unit B orthB
  have hpos (m : Nat) : 0< half^m := by
    induction m with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_lt_one
    | succ m ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_pos ih (by grind only)
  have pos : 0<3*q := Lean.Grind.OrderedRing.mul_pos (by grind only) (Lean.Grind.OrderedRing.mul_pos (by grind only) (hpos _))
  change sumOver ExteriorCuts.wedges (fun w => if (PackingDual.Row.directed ignored fixed).covers w then f w else 0)≤2
  rw [←filterSum]; change sumOver ws f≤2
  by_cases h : sumOver ws f≤2
  · exact h
  · have bad := Lean.Grind.OrderedRing.mul_pos pos (show 0< sumOver ws f-2 by grind only)
    change 2*targetMass half B=(3*(4*half^(k+3)))*sumOver ws f at eq
    change 0<(3*(4*half^(k+3)))*(sumOver ws f-2) at bad
    grind only
end Order
end RankSeven.PhysicalDirectedCapacity
end
section
namespace RankSeven.PhysicalTwoHoleOccupancy
open Lean.Grind Pauli ComplexScalar
open PhysicalCutCapacities (Triple triples extend)
open PhysicalUniformOccupation (oneHole wave)
variable {R : Type} [Lean.Grind.CommRing R] {I : Type}
private theorem sum0 {C : Type} [Lean.Grind.CommRing C] (xs : List I) : sumOver xs (fun _ => (0:C))=0 := by
  induction xs with | nil => rfl | cons i xs ih => change 0+sumOver xs _=0; rw [ih]; grind
private theorem sumNeg {C : Type} [Lean.Grind.CommRing C] (xs : List I) (f : I→ C) :
    sumOver xs (fun i => -f i) = -sumOver xs f := by
  induction xs with | nil => change 0=-(0:C); grind | cons i xs ih => change -f i+sumOver xs _= -(f i+sumOver xs _); rw [ih]; grind
private theorem starNeg (z : ComplexScalar R) : ComplexScalar.star (-z)= -ComplexScalar.star z := by apply ComplexScalar.ext <;> simp <;> grind
private theorem starSub (z w : ComplexScalar R) : ComplexScalar.star (z-w)=ComplexScalar.star z-ComplexScalar.star w := by apply ComplexScalar.ext <;> simp <;> grind
private theorem star0 : ComplexScalar.star (0:ComplexScalar R)=0 := ComplexScalar.star_ofReal (0:R)
def sum3 {C : Type} [Lean.Grind.CommRing C] (L : List I) (f : I→ I→ I→ C) := sumOver L fun a => sumOver L fun b => sumOver L (f a b)
def sum2 {C : Type} [Lean.Grind.CommRing C] (L : List I) (f : I→ I→ C) := sumOver L fun a => sumOver L (f a)
def gram3 (L : List I) (h k : I→ I→ I→ ComplexScalar R) := sum3 L fun a b c => ComplexScalar.star (h a b c)*k a b c
def gram2 (L : List I) (h k : I→ I→ ComplexScalar R) := sum2 L fun a b => ComplexScalar.star (h a b)*k a b
def lower3 (L : List I) (x : I → ComplexScalar R) (h : I→ I→ I→ ComplexScalar R) (a b : I) :=
  sumOver L (fun c => x c*h a b c)
def lower2 (L : List I) (x : I → ComplexScalar R) (h : I→ I→ ComplexScalar R) (a : I) :=
  sumOver L (fun c => x c*h a c)
def raise3 (x : I → ComplexScalar R) (e : I→ I→ ComplexScalar R) (a b c : I) :=
  ComplexScalar.star (x a)*e b c - ComplexScalar.star (x b)*e a c +ComplexScalar.star (x c)*e a b
def Alt3 (h : I→ I→ I→ ComplexScalar R) : Prop :=
    (∀a b c,h b a c= -h a b c) ∧ (∀a b c,h a c b= -h a b c)
def Alt2 (h : I→ I→ ComplexScalar R) : Prop := ∀a b,h b a= -h a b
private theorem sum3Rotate {C : Type} [Lean.Grind.CommRing C] (L : List I) (f : I→ I→ I→ C) :
    sum3 L f=sum3 L (fun a b c => f c a b) := by
  unfold sum3
  rw [sumOverSwap]; apply sumOverCongr; intro a; rw [sumOverSwap]
private theorem sum3Swap23 {C : Type} [Lean.Grind.CommRing C] (L : List I) (f : I→ I→ I→ C) :
    sum3 L f=sum3 L (fun a b c => f a c b) := by
  unfold sum3; apply sumOverCongr; intro a; rw [sumOverSwap]
private theorem sum3Congr {C : Type} [Lean.Grind.CommRing C] (L : List I) {f g : I→ I→ I→ C} (h : ∀a b c,f a b c=g a b c) :
    sum3 L f=sum3 L g := by
  apply sumOverCongr; intro a; apply sumOverCongr; intro b; apply sumOverCongr; exact h a b
theorem creationAdjoint (L : List I) (x : I→ ComplexScalar R) (h : I→ I→ I→ ComplexScalar R)
    (e : I→ I→ ComplexScalar R) (alt : Alt3 h) : gram3 L h (raise3 x e)=3*gram2 L (lower3 L x h) e := by
  let p (a b c : I) := ComplexScalar.star (h a b c)*(ComplexScalar.star (x a)*e b c)
  let q (a b c : I) := ComplexScalar.star (h a b c)*(ComplexScalar.star (x b)*e a c)
  let r (a b c : I) := ComplexScalar.star (h a b c)*(ComplexScalar.star (x c)*e a b)
  have exp : gram3 L h (raise3 x e)=sum3 L p-sum3 L q+sum3 L r := by
    have each (a b c : I) : ComplexScalar.star (h a b c)*raise3 x e a b c=p a b c-q a b c+r a b c := by dsimp only [p,q,r,raise3]; grind only
    unfold gram3 sum3; simp only [each,sumOverAdd,Compression.sumOverSub]
  have first : sum3 L p=sum3 L r := by
    rw [sum3Rotate L p]; apply sum3Congr; intro a b c
    have rot : h c a b=h a b c := by rw [alt.1 a c b,alt.2 a b c]; grind only
    unfold p r; rw [rot]
  have second : sum3 L q= -sum3 L r := by
    rw [sum3Swap23 L q]
    calc
      _ = sum3 L (fun a b c => -r a b c) := by apply sum3Congr; intro a b c; unfold q r; rw [alt.2 a b c,starNeg]; grind only
      _ = _ := by simp only [sum3,sumNeg]
  have rt : sum3 L r=gram2 L (lower3 L x h) e := by
    unfold sum3 gram2 sum2; apply sumOverCongr; intro a; apply sumOverCongr; intro b
    simp only [lower3,ComplexExterior.starSumOver,sumOverMulRight,ComplexScalar.star_mul]; apply sumOverCongr; intro c; unfold r; grind only
  rw [exp,first,second,rt]; grind only
private theorem adjoint3 (L : List I) (u v : I→ I→ I→ ComplexScalar R) :
    ComplexScalar.star (gram3 L u v)=gram3 L v u := by
  simp only [gram3,sum3,ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star]
  apply sum3Congr; intro a b c; grind only
private theorem adjoint2 (L : List I) (u v : I→ I→ ComplexScalar R) :
    ComplexScalar.star (gram2 L u v)=gram2 L v u := by
  simp only [gram2,sum2,ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star]
  apply sumOverCongr; intro a; apply sumOverCongr; intro b; grind only
theorem creationAdjointLeft (L : List I) (x : I→ ComplexScalar R) (h : I→ I→ I→ ComplexScalar R)
    (e : I→ I→ ComplexScalar R) (alt : Alt3 h) : gram3 L (raise3 x e) h=3*gram2 L e (lower3 L x h) := by
  rw [←adjoint3,creationAdjoint _ _ _ _ alt,ComplexScalar.star_mul,adjoint2]
  have three : ComplexScalar.star (3:ComplexScalar R)=3 := ComplexScalar.star_ofReal (3:R)
  rw [three]
theorem lowerRaise (L : List I) (x y : I→ ComplexScalar R) (e : I→ I→ ComplexScalar R) (a b : I) :
    lower3 L x (raise3 y e) a b =
      ComplexScalar.star (y a)*lower2 L x e b -ComplexScalar.star (y b)*lower2 L x e a +sumOver L (fun c => x c*ComplexScalar.star (y c))*e a b := by
  unfold lower3 lower2 raise3
  simp only [sumOverMulLeft,sumOverMulRight,←sumOverAdd,←Compression.sumOverSub]
  apply sumOverCongr; intro c; grind only
def residual (L : List I) (y : I→ ComplexScalar R) (h : I→ I→ I→ ComplexScalar R) (a b c : I) :=
  h a b c-raise3 y (lower3 L y h) a b c
private theorem quadrupleSkew (L : List I) (x y : I→ ComplexScalar R) (H : I→ I→ ComplexScalar R)
    (skew : ∀a b,H b a= -H a b) :
    sum2 L (fun a b => x a*(y b*H a b))= -sum2 L (fun a b => y a*(x b*H a b)) := by
  unfold sum2; rw [sumOverSwap,←sumNeg]; apply sumOverCongr; intro a
  rw [←sumNeg]; apply sumOverCongr; intro b; rw [skew a b]; grind only
theorem fromTwice (half : R) (unit : 2*half=1) {z : ComplexScalar R} (h : z= -z) : z=0 := by
  apply ComplexScalar.ext
  · have d := congrArg re h; change z.re= -z.re at d; change z.re=0; have sc := congrArg (fun t => half*t) d; grind only
  · have d := congrArg im h; change z.im= -z.im at d; change z.im=0; have sc := congrArg (fun t => half*t) d; grind only
theorem lowerSquared (half : R) (unit : 2*half=1) (L : List I) (x : I→ ComplexScalar R)
    (h : I→ I→ I→ ComplexScalar R) (alt : Alt3 h) (a : I) : lower2 L x (lower3 L x h) a=0 := by
  unfold lower2 lower3; simp only [sumOverMulLeft]
  exact fromTwice half unit (quadrupleSkew L x x _ (alt.2 a))
theorem lowerAlt (L : List I) (x : I→ ComplexScalar R) {h : I→ I→ I→ ComplexScalar R} (alt : Alt3 h) :
    Alt2 (lower3 L x h) := by
  intro a b; simp only [lower3,alt.1 a b,Lean.Grind.Ring.mul_neg,sumNeg]
theorem raiseAlt (x : I→ ComplexScalar R) {e : I→ I→ ComplexScalar R} (alt : Alt2 e) : Alt3 (raise3 x e) := by
  constructor
  · intro a b c; unfold raise3; rw [alt a b]; grind only
  · intro a b c; unfold raise3; rw [alt b c]; grind only
private theorem residualAlt (L : List I) (y : I→ ComplexScalar R) {h : I→ I→ I→ ComplexScalar R} (alt : Alt3 h) :
    Alt3 (residual L y h) := by
  have g := raiseAlt y (lowerAlt L y alt)
  constructor
  · intro a b c; unfold PhysicalTwoHoleOccupancy.residual; rw [alt.1 a b c,g.1 a b c]; grind only
  · intro a b c; unfold PhysicalTwoHoleOccupancy.residual; rw [alt.2 a b c,g.2 a b c]; grind only
private theorem lowerResidual (L : List I) (x y : I→ ComplexScalar R) (h : I→ I→ I→ ComplexScalar R) (a b : I) :
    lower3 L x (residual L y h) a b=lower3 L x h a b-lower3 L x (raise3 y (lower3 L y h)) a b := by
  change sumOver L (fun c => x c*(h a b c-raise3 y (lower3 L y h) a b c))=sumOver L (fun c => x c*h a b c)-sumOver L (fun c => x c*raise3 y (lower3 L y h) a b c)
  rw [←Compression.sumOverSub]; apply sumOverCongr; intro c; grind only
private theorem residualZero (half : R) (unit : 2*half=1) (L : List I) (x : I→ ComplexScalar R)
    (hx : sumOver L (fun c => x c*ComplexScalar.star (x c))=1) (h : I→ I→ I→ ComplexScalar R) (alt : Alt3 h) (a b : I) :
    lower3 L x (residual L x h) a b=0 := by
  rw [lowerResidual,lowerRaise,hx,lowerSquared half unit L x h alt,lowerSquared half unit L x h alt]; grind only
theorem subtractLeft (L : List I) (y : I→ ComplexScalar R) (h k : I→ I→ I→ ComplexScalar R) :
    gram3 L (residual L y h) k=gram3 L h k-gram3 L (raise3 y (lower3 L y h)) k := by
  have eq (a b c : I) : ComplexScalar.star (residual L y h a b c)*k a b c=ComplexScalar.star (h a b c)*k a b c-ComplexScalar.star (raise3 y (lower3 L y h) a b c)*k a b c := by rw [residual,starSub]; grind only
  unfold gram3 sum3; simp only [eq,Compression.sumOverSub]
private theorem subtractRight (L : List I) (y : I→ ComplexScalar R) (h k : I→ I→ I→ ComplexScalar R) :
    gram3 L h (residual L y k)=gram3 L h k-gram3 L h (raise3 y (lower3 L y k)) := by
  have eq (a b c : I) : ComplexScalar.star (h a b c)*residual L y k a b c=ComplexScalar.star (h a b c)*k a b c-ComplexScalar.star (h a b c)*raise3 y (lower3 L y k) a b c := by rw [residual]; grind only
  unfold gram3 sum3; simp only [eq,Compression.sumOverSub]
private theorem zeroGramLeft (L : List I) {h : I→ I→ ComplexScalar R} (hzero : ∀a b,h a b=0) (e : I→ I→ ComplexScalar R) :
    gram2 L h e=0 := by simp only [gram2,sum2,hzero,star0,Lean.Grind.Semiring.zero_mul,sum0]
theorem zeroGramRight (L : List I) {h : I→ I→ ComplexScalar R} (hzero : ∀a b,h a b=0) (e : I→ I→ ComplexScalar R) :
    gram2 L e h=0 := by simp only [gram2,sum2,hzero,Lean.Grind.Semiring.mul_zero,sum0]
theorem occupationSplit (half : R) (unit : 2*half=1) (L : List I) (y : I→ ComplexScalar R)
    (hy : sumOver L (fun c => y c*ComplexScalar.star (y c))=1) (h k : I→ I→ I→ ComplexScalar R) (ah : Alt3 h) (ak : Alt3 k) :
    gram3 L (residual L y h) (residual L y k)+3*gram2 L (lower3 L y h) (lower3 L y k)=gram3 L h k := by
  rw [subtractRight,creationAdjoint _ _ _ _ (residualAlt L y ah),
    zeroGramLeft L (residualZero half unit L y hy h ah),subtractLeft,creationAdjointLeft _ _ _ _ ak]
  grind only
def anchored {n : Nat} (half : R) (x : Basis n→ ComplexScalar R) (c : Word n→ ComplexScalar R)
    (a b d : Basis n) := oneHole x (wave half c) ((a,b),d)
theorem anchoredAlternating {n : Nat} (half : R) (x : Basis n→ ComplexScalar R) (f : Word n→ ComplexScalar R) :
    Alt3 (anchored half x f) := by
  have s1 (a b c t : Basis n) : wave half f ((b,a),(c,t))= -wave half f ((a,b),(c,t)) :=
    FiveFrameContractions.waveReorder half f ((a,b),(c,t)) ((1,0),(2,3)) (by decide)
  have s2 (a b c t : Basis n) : wave half f ((a,c),(b,t))= -wave half f ((a,b),(c,t)) :=
    FiveFrameContractions.waveReorder half f ((a,b),(c,t)) ((0,2),(1,3)) (by decide)
  constructor
  · intro a b c; simp only [anchored,oneHole,extend,s1 a b c,Lean.Grind.Ring.mul_neg,sumNeg]
  · intro a b c; simp only [anchored,oneHole,extend,s2 a b c,Lean.Grind.Ring.mul_neg,sumNeg]
theorem physicalTwoHoleSkew {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (f : Word n→ ComplexScalar R) (a b : Basis n) :
    lower3 (qubitIndices n) x (anchored half y f) a b= -lower3 (qubitIndices n) y (anchored half x f) a b := by
  unfold lower3 anchored oneHole; simp only [sumOverMulLeft]
  apply quadrupleSkew
  intro c t; exact FiveFrameContractions.waveReorder half f ((a,b),(c,t)) ((0,1),(3,2)) (by decide)
def modeGram (L : List I) (x y : I→ ComplexScalar R) := sumOver L (fun a => ComplexScalar.star (x a)*y a)
def waveGram {n : Nat} (half : R) (f g : Word n→ ComplexScalar R) :=
    sumOver (fourIndices (qubitIndices n)) (fun u => ComplexScalar.star (wave half f u)*wave half g u)
theorem modeFlip (L : List I) (x y : I→ ComplexScalar R) :
    sumOver L (fun a => x a*ComplexScalar.star (y a))=modeGram L y x := by
  apply sumOverCongr; intro a; grind only
private theorem modeStar (L : List I) (x y : I→ ComplexScalar R) : ComplexScalar.star (modeGram L x y)=modeGram L y x := by
  simp only [modeGram,ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star]; apply sumOverCongr; intro a; grind only
private theorem productSum {α β C : Type} [Lean.Grind.CommRing C] (xs : List α) (ys : List β) (f : α×β→ C) :
    sumOver (productIndices xs ys) f=sumOver xs (fun x => sumOver ys (fun y => f (x,y))) := by
  rw [productIndices,sumOverFlatMap]; apply sumOverCongr; intro a; simp only [sumOver,List.map_map,Function.comp_def]
private theorem polarizedPhysicalOccupation {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (f g : Word n→ ComplexScalar R) :
    (2:ComplexScalar R)^n*gram3 (qubitIndices n) (anchored half x f) (anchored half y g)=modeGram (qubitIndices n) x y * waveGram half f g := by
  have wf (c : Word n→ ComplexScalar R) : PhysicalHopping.PlaneField (wave half c) :=
    PhysicalHopping.fieldCombination _ _ _ (fun p _ => PhysicalHopping.pauliColumnField half p)
  have starred : PhysicalHopping.PlaneField (fun t => ComplexScalar.star (wave half f t)) := by
    constructor
    · intro d t; rw [(wf f).invariant]
    · intro t h; rw [(wf f).supported _ h,star0]
  have raw := PhysicalUniformOccupation.uniformOccupation (fun a => ComplexScalar.star (x a)) y starred (wf g)
  have cj (t : Triple (Basis n)) :
      oneHole (fun a => ComplexScalar.star (x a)) (fun u => ComplexScalar.star (wave half f u)) t= ComplexScalar.star (oneHole x (wave half f) t) := by
    simp only [oneHole,ComplexExterior.starSumOver,ComplexScalar.star_mul]
  simpa only [cj,triples,productSum,modeGram,waveGram,gram3,sum3,anchored] using raw
def oneOccupied {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (f : Word n→ ComplexScalar R) :=
    residual (qubitIndices n) y (anchored half x f)
def twoOccupied {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (f : Word n→ ComplexScalar R) :=
    lower3 (qubitIndices n) y (anchored half x f)
private theorem earlyZero {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (xy : modeGram (qubitIndices n) x y=0) (f : Word n→ ComplexScalar R) (a b : Basis n) :
    lower3 (qubitIndices n) x (oneOccupied half x y f) a b=0 := by
  let L := qubitIndices n
  have swap (a b : Basis n) : lower3 L y (anchored half x f) a b= -lower3 L x (anchored half y f) a b :=
    physicalTwoHoleSkew _ _ _ _ _ _
  have zero (a : Basis n) : lower2 L x (lower3 L y (anchored half x f)) a=0 := by
    change sumOver L (fun b => x b*lower3 L y (anchored half x f) a b)=0
    simp only [swap,Lean.Grind.Ring.mul_neg,sumNeg]
    have d := lowerSquared half unit L x (anchored half y f) (anchoredAlternating _ _ _) a
    change -lower2 L x (lower3 L x (anchored half y f)) a=0; rw [d]; grind only
  have nil := fromTwice half unit (physicalTwoHoleSkew half x x f a b)
  have yx : modeGram L y x=0 := by rw [←modeStar,xy,star0]
  change lower3 L x (residual L y (anchored half x f)) a b=0
  rw [lowerResidual,lowerRaise,zero,zero,modeFlip,yx,nil]; grind only
private theorem splitCross {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (xy : modeGram (qubitIndices n) x y=0) (f g : Word n→ ComplexScalar R) :
    gram3 (qubitIndices n) (oneOccupied half x y f) (oneOccupied half y x g)=
      gram3 (qubitIndices n) (anchored half x f) (anchored half y g) := by
  let L := qubitIndices n
  change gram3 L (oneOccupied half x y f) (residual L x (anchored half y g))=_
  have alt : Alt3 (oneOccupied half x y f) := residualAlt L y (anchoredAlternating _ _ _)
  rw [subtractRight,creationAdjoint L x (oneOccupied half x y f) _ alt,
    zeroGramLeft L (earlyZero half unit x y xy f)]
  change gram3 L (residual L y (anchored half x f)) (anchored half y g)-3*0=_
  rw [subtractLeft,creationAdjointLeft L _ _ _ (anchoredAlternating _ _ _)]
  have nil (a b : Basis n) := fromTwice half unit (physicalTwoHoleSkew half y y g a b)
  rw [zeroGramRight L nil]; grind only
private theorem reverseTwoGram {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (f g : Word n→ ComplexScalar R) :
    gram2 (qubitIndices n) (twoOccupied half y x f) (twoOccupied half y x g)=
      gram2 (qubitIndices n) (twoOccupied half x y f) (twoOccupied half x y g) := by
  unfold gram2 sum2; apply sumOverCongr; intro a; apply sumOverCongr; intro b
  change ComplexScalar.star (lower3 (qubitIndices n) x (anchored half y f) a b)*lower3 (qubitIndices n) x (anchored half y g) a b=_
  rw [physicalTwoHoleSkew half x y f,physicalTwoHoleSkew half x y g,starNeg]; dsimp only [twoOccupied]; grind only
theorem physicalOccupationGrams {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (xx : modeGram (qubitIndices n) x x=1) (yy : modeGram (qubitIndices n) y y=1)
    (xy : modeGram (qubitIndices n) x y=0) (f g : Word n→ ComplexScalar R) :
    let L := qubitIndices n
    let d := (2:ComplexScalar R)^n
    let Q := gram2 L (twoOccupied half x y f) (twoOccupied half x y g)
    d*(gram3 L (oneOccupied half x y f) (oneOccupied half x y g)+3*Q)=waveGram half f g ∧
    d*(gram3 L (oneOccupied half y x f) (oneOccupied half y x g)+3*Q)=waveGram half f g ∧
    d*gram3 L (oneOccupied half x y f) (oneOccupied half y x g)=0 := by
  dsimp only
  have first (x y : Basis n→ ComplexScalar R) (hx : modeGram (qubitIndices n) x x=1) (hy : modeGram (qubitIndices n) y y=1) :
      (2:ComplexScalar R)^n*(gram3 (qubitIndices n) (oneOccupied half x y f) (oneOccupied half x y g)+
        3*gram2 (qubitIndices n) (twoOccupied half x y f) (twoOccupied half x y g))=waveGram half f g := by
    unfold oneOccupied twoOccupied
    rw [occupationSplit half unit _ y ((modeFlip _ y y).trans hy) _ _ (anchoredAlternating _ _ _) (anchoredAlternating _ _ _),
      polarizedPhysicalOccupation,hx]; grind only
  refine ⟨first x y xx yy,?_,?_⟩
  · rw [←reverseTwoGram half x y f g]; exact first y x yy xx
  · rw [splitCross half unit x y xy f g,polarizedPhysicalOccupation,xy]; grind only
private theorem inverseDimension (half : R) (unit : 2*half=1) (n : Nat) :
    (ofReal half)^n*(2:ComplexScalar R)^n=1 := by
  have base : ofReal half*(2:ComplexScalar R)=1 := by
    change ofReal half*ofReal (2:R)=ofReal (1:R)
    apply ComplexScalar.ext
    · change half*2-0*0=1; grind only
    · change half*0+0*2=0; grind only
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ]; grind only
theorem physicalOccupation209 {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (xx : modeGram (qubitIndices n) x x=1) (yy : modeGram (qubitIndices n) y y=1)
    (xy : modeGram (qubitIndices n) x y=0) (f g : Word n→ ComplexScalar R) :
    let L := qubitIndices n
    let target := (ofReal half)^n*waveGram half f g -
      3*gram2 L (twoOccupied half x y f) (twoOccupied half x y g)
    gram3 L (oneOccupied half x y f) (oneOccupied half x y g)=target ∧
    gram3 L (oneOccupied half y x f) (oneOccupied half y x g)=target ∧
    gram3 L (oneOccupied half x y f) (oneOccupied half y x g)=0 := by
  obtain ⟨ex,ey,z⟩ := physicalOccupationGrams half unit x y xx yy xy f g
  have inv := inverseDimension half unit n
  have h1 := congrArg (fun t => (ofReal half)^n*t) ex
  have h2 := congrArg (fun t => (ofReal half)^n*t) ey
  have hz := congrArg (fun t => (ofReal half)^n*t) z
  dsimp only at h1 h2 hz ⊢
  constructor
  · rw [←Lean.Grind.Semiring.mul_assoc,inv,Lean.Grind.Semiring.one_mul] at h1; grind only
  constructor
  · rw [←Lean.Grind.Semiring.mul_assoc,inv,Lean.Grind.Semiring.one_mul] at h2; grind only
  · rw [←Lean.Grind.Semiring.mul_assoc,inv,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.mul_zero] at hz; exact hz
end RankSeven.PhysicalTwoHoleOccupancy
end
section
namespace RankSeven.ComplexFiniteRangeBound
open Lean.Grind ComplexScalar
variable {R V : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem scalarCancel {q : R} (pos : 0< q) (z : ComplexScalar R) (eq : ofReal q*z=0) : z=0 := by
  have component (r : R) (hz : q*r=0) : r=0 := by
    by_cases pp : 0< r
    · have h := Lean.Grind.OrderedRing.mul_pos pos pp; grind only
    · by_cases nn : r<0
      · have h := Lean.Grind.OrderedRing.mul_pos pos (show 0< -r by grind); grind only
      · grind
  have re0 := congrArg re eq; have im0 := congrArg im eq
  apply ComplexScalar.ext
  · apply component; simp only [re_mul,ofReal] at re0; change q*z.re-0*z.im=0 at re0; grind only
  · apply component; simp only [im_mul,ofReal] at im0; change q*z.im+0*z.re=0 at im0; grind only
theorem boundFromColumns (H E : V→ V→ ComplexScalar R) (N : V→ R) (P : V→ Prop) (comb : V→ V→ V)
    (nnonneg : ∀a,0≤ N a) (nself : ∀a,H a a=ofReal (N a)) (nnull : ∀a,N a=0 → ∀w,H a w=0)
    (hRight : ∀a c w,H c (comb a w)=ofReal (N a)*H c w-H a w*H c a)
    (hLeft : ∀a c w,H (comb a c) w=ofReal (N a)*H c w-ComplexScalar.star (H a c)*H a w)
    (eRight : ∀a c w,E c (comb a w)=ofReal (N a)*E c w-H a w*E c a)
    (eLeft : ∀a c w,E (comb a c) w=ofReal (N a)*E c w-ComplexScalar.star (H a c)*E a w)
    (eSym : ∀a w,E w a=ComplexScalar.star (E a w))
    (pComb : ∀a w,P a → P w → P (comb a w))
    (cols : List V) (inside : ∀a∈cols,P a) (null : ∀a∈cols,∀w,P w → E a w=0)
    (complement : ∀w,P w → (∀a∈cols,H a w=0) → 0≤(E w w).re) (v : V) (inV : P v) : 0≤(E v v).re := by
  let perp (prev : List V) (w : V) := ∀a∈prev,H a w=0
  have clean (prev : List V) (a w : V) (ha : perp prev a) (hw : perp prev w) : perp (a::prev) (comb a w) := by
    intro c hc; rcases List.mem_cons.mp hc with rfl|hh <;> rw [hRight]
    · rw [nself]; grind only
    · rw [ha c hh,hw c hh]; grind only
  have eliminate (k : Nat) (rows prior : List V) (len : rows.length=k)
      (hin : ∀a∈rows,P a ∧ perp prior a) (hn : ∀a∈rows,∀w,P w→ E a w=0)
      (bound : ∀w,P w→ perp prior w→ perp rows w→0≤(E w w).re) :
      ∀w,P w→ perp prior w→0≤(E w w).re := by
    induction k generalizing rows prior with
    | zero =>
      have e := List.length_eq_zero_iff.mp len; subst rows
      intro w pw pr; exact bound w pw pr (by intro a h; cases h)
    | succ k ih =>
      cases rows with
      | nil => simp at len
      | cons a others =>
        have kl : others.length=k := by simpa using len
        obtain ⟨pa,ha⟩ := hin a (by simp)
        have na := hn a (by simp)
        intro w pw hw
        by_cases az : N a=0
        · apply ih others prior kl (fun c hc => hin c (by simp [hc])) (fun c hc => hn c (by simp [hc])) _ w pw hw
          intro t pt pr rs; apply bound t pt pr; intro c h
          rcases List.mem_cons.mp h with rfl|ht
          · exact nnull _ az _
          · exact rs c ht
        · have pos : 0< N a := by have h := nnonneg a; grind
          let rest := others.map (comb a)
          let prev := a::prior
          have lin : rest.length=k := by simpa only [rest,List.length_map] using kl
          have in' (c : V) (hc : c∈rest) : P c ∧ perp prev c := by
            obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
            obtain ⟨pj,hprior⟩ := hin j (by simp [hj]); exact ⟨pComb a j pa pj,clean prior a j ha hprior⟩
          have n' (c : V) (hc : c∈rest) (z : V) (pz : P z) : E c z=0 := by
            obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
            rw [eLeft,na z pz,hn j (by simp [hj]) z pz]; grind only
          have b' (z : V) (pz : P z) (pr : perp prev z) (rs : perp rest z) : 0≤(E z z).re := by
            have za := pr a (by simp [prev])
            apply bound z pz (fun t ht => pr t (by simp [prev,ht])); intro t ht
            rcases List.mem_cons.mp ht with rfl|tm
            · exact za
            · have zt := rs (comb a t) (List.mem_map.mpr ⟨t,tm,rfl⟩)
              rw [hLeft,za] at zt; apply scalarCancel pos _; grind only
          have lower := ih rest prev lin in' n' b' (comb a w) (pComb a w pa pw) (clean prior a w ha hw)
          have zeroA : E w a=0 := by rw [eSym,na w pw]; exact ComplexScalar.star_ofReal (0:R)
          have level : E (comb a w) (comb a w)=ofReal (N a)*(ofReal (N a)*E w w) := by
            rw [eLeft,na _ (pComb a w pa pw),eRight,zeroA]; grind only
          have rp (q : R) (u : ComplexScalar R) : (ofReal q*u).re=q*u.re := by simp [re_mul,ofReal]; grind only
          rw [level,rp,rp] at lower
          by_cases z : 0≤(E w w).re
          · exact z
          · have h := Lean.Grind.OrderedRing.mul_pos pos (Lean.Grind.OrderedRing.mul_pos pos (show 0< -(E w w).re by grind)); grind only
  exact eliminate cols.length cols [] rfl (fun a ha => ⟨inside a ha,by intro c hc; cases hc⟩) null
    (fun w pw _ hs => complement w pw hs) v inV (by intro c hc; cases hc)
open Pauli (sumOver sumOverCongr sumOverMulLeft sumOverMulRight)
def mass (H : V→ V→ ComplexScalar R) (rows : List V) (u v : V) :=
  sumOver rows (fun a => H u a*H a v)
def costs (H : V→ V→ ComplexScalar R) (rows : List V) (v : V) :=
  sumOver rows (fun a => normSq (H a v))
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem scalarStarSub (a b : ComplexScalar R) : ComplexScalar.star (a-b)=ComplexScalar.star a-ComplexScalar.star b := by
  apply ComplexScalar.ext <;> simp <;> grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem massSym (H : V→ V→ ComplexScalar R) (hs : ∀a w,H w a=ComplexScalar.star (H a w)) (rows : List V) (u v : V) :
    mass H rows v u=ComplexScalar.star (mass H rows u v) := by
  rw [mass,mass,ComplexExterior.starSumOver]; apply sumOverCongr; intro a; rw [ComplexScalar.star_mul,←hs,←hs]; grind only
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem massSelf (H : V→ V→ ComplexScalar R) (hs : ∀a w,H w a=ComplexScalar.star (H a w)) (rows : List V) (u : V) :
    mass H rows u u=ofReal (costs H rows u) := by
  unfold mass costs
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    change H u x*H x u+sumOver xs _=ofReal (normSq (H x u)+sumOver xs _)
    rw [hs x u,ComplexScalar.star_mul_self,ih]; apply ComplexScalar.ext <;> simp <;> grind
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem costsZero (H : V→ V→ ComplexScalar R) (rows : List V) (w : V) (zero : ∀a∈rows,H a w=0) :
    costs H rows w=0 := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    change normSq (H a w)+costs H rows w=0
    rw [zero a (by simp),normSq_zero,ih (fun t ht => zero t (by simp [ht]))]; grind only
theorem besselFromEigenRows (H : V→ V→ ComplexScalar R) (N : V→ R) (P : V→ Prop) (comb : V→ V→ V)
    (hSym : ∀a w,H w a=ComplexScalar.star (H a w))
    (nnonneg : ∀a,0≤ N a) (nself : ∀a,H a a=ofReal (N a)) (nnull : ∀a,N a=0 → ∀w,H a w=0)
    (hRight : ∀a c w,H c (comb a w)=ofReal (N a)*H c w-H a w*H c a)
    (hLeft : ∀a c w,H (comb a c) w=ofReal (N a)*H c w-ComplexScalar.star (H a c)*H a w)
    (pComb : ∀a w,P a→ P w→ P (comb a w))
    (rows others : List V) (q : R) (inside : ∀t∈rows,P t)
    (eigen : ∀a∈rows,∀w,P w→ mass H rows a w+mass H others a w=ofReal q*H a w)
    (upper : ∀w,P w→ costs H others w≤ q*N w) (v : V) (pv : P v) :
    costs H rows v+costs H others v≤ q*N v := by
  let E (a b : V) := ofReal q*H a b-mass H rows a b-mass H others a b
  have mr (ls : List V) (a c w : V) : mass H ls c (comb a w)=ofReal (N a)*mass H ls c w-H a w*mass H ls c a := by
    unfold mass; rw [sumOverMulLeft,sumOverMulLeft,←Compression.sumOverSub]; apply sumOverCongr; intro t; rw [hRight]; grind only
  have ml (ls : List V) (a c w : V) : mass H ls (comb a c) w=ofReal (N a)*mass H ls c w-ComplexScalar.star (H a c)*mass H ls a w := by
    unfold mass; rw [sumOverMulLeft,sumOverMulLeft,←Compression.sumOverSub]; apply sumOverCongr; intro t; rw [hLeft]; grind only
  have er (a c w : V) : E c (comb a w)=ofReal (N a)*E c w-H a w*E c a := by unfold E; rw [hRight,mr,mr]; grind only
  have el (a c w : V) : E (comb a c) w=ofReal (N a)*E c w-ComplexScalar.star (H a c)*E a w := by unfold E; rw [hLeft,ml,ml]; grind only
  have sym (a w : V) : E w a=ComplexScalar.star (E a w) := by
    unfold E; rw [scalarStarSub,scalarStarSub,ComplexScalar.star_mul,ComplexScalar.star_ofReal,←hSym,←massSym H hSym,←massSym H hSym]
  have diag (w : V) : (E w w).re = q*N w-costs H rows w-costs H others w := by
    unfold E; rw [nself,massSelf H hSym,massSelf H hSym]
    change (q*N w-0*0)-costs H rows w-costs H others w= _; grind only
  have result := boundFromColumns H E N P comb nnonneg nself nnull hRight hLeft er el sym pComb rows inside
    (by intro a ha w pw; unfold E; rw [←eigen a ha w pw]; grind only)
    (by intro w pw hw; rw [diag,costsZero H rows w hw]; have h := upper w pw; grind only) v pv
  rw [diag] at result; grind only
end RankSeven.ComplexFiniteRangeBound
end
section
namespace RankSeven.SingleCreationCAR
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel ExteriorPauliBase
variable {R C α : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
def ident : Permutation := ((0,1),(2,3))
def swap : Permutation := ((1,0),(2,3))
def swaps (i : Fin 4) : Permutation := [((0,1),(2,3)),((1,0),(2,3)),((2,1),(0,3)),((3,1),(2,0))].getD i.val ident
def blocks : List Permutation := [((0,1),(2,3)),((0,1),(3,2)),((0,2),(1,3)),((0,2),(3,1)),((0,3),(1,2)),((0,3),(2,1))]
private def choose (i j : Fin 4) : Permutation :=
  let choices : List (List Nat) := [[0,0,2,3],[0,0,2,3],[2,0,0,3],[3,0,2,0]]
  blocks.getD ((choices.getD i.val []).getD j.val 0) ident
private def shift (i j : Fin 4) := reorder (choose i j) (swaps i)
private def rep (i j : Fin 4) := if i=j then ident else swap
private def rest (i j : Fin 4) := reorder (rep i j) (reorder (shift i j) (swaps j))
set_option synthInstance.maxSize 1000 in
private theorem table : ∀ i j : Fin 4, shift i j∈permutations ∧ choose i j∈blocks ∧ rest i j∈blocks ∧
    reorder (shift i j) (swaps i)=choose i j ∧ reorder (shift i j) (swaps j)=reorder (rep i j) (rest i j) ∧
    (((oddPermutation (swaps i) ^^ oddPermutation (swaps j)) ^^ oddPermutation (choose i j)) ^^ oddPermutation (rest i j))=decide (i≠j) := by decide
theorem compose {B : Type} (v : Four B) (p q : Permutation) : reorder (reorder v p) q=reorder v (reorder p q) := by
  change ((position (reorder v p) _,position (reorder v p) _),(position (reorder v p) _,position (reorder v p) _))=_
  simp only [position_reorder]; rfl
private theorem permSum {B : Type} {xs ys : List B} (p : xs.Perm ys) (f : B → C) :
    sumOver xs f=sumOver ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e1 e2 => exact e1.trans e2
def AlternatingTail (Z : Four α → ComplexScalar R) := ∀ p∈blocks,∀ u,Z (reorder u p)=signed (oddPermutation p) (Z u)
def merged (Z : Four α → ComplexScalar R) (u : Four α) :=
  sumOver (List.finRange 4) (fun i => signed (oddPermutation (swaps i)) (Z (reorder u (swaps i))))
private def term (Z : Four α → ComplexScalar R) (u : Four α) (i : Fin 4) := signed (oddPermutation (swaps i)) (Z (reorder u (swaps i)))
private def corr (xs : List α) (Z : Four α → ComplexScalar R) (q : Permutation) :=
  sumOver (fourIndices xs) (fun u => (ComplexScalar.star (Z u)*Z (reorder u q)).re)
private theorem signs (a b c d : Bool) (z w : ComplexScalar R) :
    (ComplexScalar.star (signed a (signed c z))*signed b (signed d w)).re=signed (((a^^b)^^c)^^d) (ComplexScalar.star z*w).re := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [signed,re_mul] <;> grind only
private theorem minusSum {A : Type} (xs : List A) (F : A → C) : sumOver xs (fun i => -F i)= -sumOver xs F := by
  have e := sumOverMulLeft xs F (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at e; exact e.symm
private theorem paired [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀a,a∈xs)
    (Z : Four α → ComplexScalar R) (hz : AlternatingTail Z) (i j : Fin 4) :
    sumOver (fourIndices xs) (fun u => (ComplexScalar.star (term Z u i)*term Z u j).re)=if i=j then corr xs Z ident else -corr xs Z swap := by
  let p := shift i j
  let F (u : Four α) := (ComplexScalar.star (term Z u i)*term Z u j).re
  obtain ⟨leg,hl,hr,comp1,comp2,sg⟩ := table i j
  have perm := FourCopySectors.fullPermuted xs nd full p leg
  have ee : sumOver (fourIndices xs) (fun u => F (reorder u p))=sumOver (fourIndices xs) F := by
    simpa only [sumOver,List.map_map,Function.comp_def] using permSum perm F
  change sumOver (fourIndices xs) F=_; rw [←ee]
  have e (u : Four α) : F (reorder u p)=signed (decide (i≠j)) (ComplexScalar.star (Z u)*Z (reorder u (rep i j))).re := by
    unfold F term; rw [compose,compose,comp1,comp2,←compose,hz _ hl,hz _ hr,signs,sg]
  rw [sumOverCongr _ e]; by_cases h : i=j <;> simp [h,signed,rep,corr,minusSum]
private theorem reSum {B : Type} (xs : List B) (f : B → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=(f i).re+_; rw [re_add,ih]; rfl
theorem singleCreationCAR [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀a,a∈xs)
    (Z : Four α → ComplexScalar R) (hz : AlternatingTail Z) :
    sumOver (fourIndices xs) (fun u => normSq (merged Z u))=
    4*(sumOver (fourIndices xs) (fun u => normSq (Z u)) -
      3*sumOver (fourIndices xs) (fun u => (ComplexScalar.star (Z u)*Z (reorder u swap)).re)) := by
  have ex (u : Four α) : normSq (merged Z u)=sumOver (List.finRange 4) (fun i => sumOver (List.finRange 4) (fun j =>
      (ComplexScalar.star (term Z u i)*term Z u j).re)) := by
    change normSq (sumOver (List.finRange 4) (term Z u))=_
    rw [←re_star_mul_self,ComplexExterior.starSumOver,sumOverMulRight]; simp only [sumOverMulLeft,reSum]
  rw [sumOverCongr _ ex,sumOverSwap]
  conv => lhs; arg 2; intro i; rw [sumOverSwap]
  simp only [paired xs nd full Z hz]
  let x := corr xs Z ident
  let y := corr xs Z swap
  have four (A : Fin 4 → R) : sumOver (List.finRange 4) A=A 0+(A 1+(A 2+(A 3+0))) := by rfl
  have sum (a b : R) : sumOver (List.finRange 4) (fun i => sumOver (List.finRange 4) (fun j => if i=j then a else -b))=4*(a-3*b) := by
    simp only [four]; change a+(-b+(-b+(-b+0)))+((-b+(a+(-b+(-b+0))))+((-b+(-b+(a+(-b+0))))+((-b+(-b+(-b+(a+0))))+0)))=_; grind only
  rw [sum]; unfold corr
  have fixed (u : Four α) : reorder u ident=u := by rfl
  simp only [fixed,re_star_mul_self]
end RankSeven.SingleCreationCAR
end
section
namespace RankSeven.PhysicalOccupationBound
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel ExteriorPauliBase
open PhysicalCutCapacities (Triple triples)
open PhysicalUniformOccupation (wave)
open SingleCreationCAR (AlternatingTail merged swap)
variable {C R α I : Type} [Lean.Grind.CommRing C] [Lean.Grind.CommRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
def tail {α : Type} (u : Four α) : Triple α := ((u.1.2,u.2.1),u.2.2)
def insert {α : Type} (a : α) (u : Triple α) : Four α := ((a,u.1.1),u.1.2,u.2)
def slice {n} (half : R) (x : Basis n → ComplexScalar R) (c : Word n → ComplexScalar R) (u : Triple (Basis n)) :=
  sumOver (qubitIndices n) (fun t => x t * wave half c (insert t u))
def atom (A : α → I → ComplexScalar R) (i : I) (Y : Triple α → ComplexScalar R) (u : Four α) := A u.1.1 i*Y (tail u)
def source (ys : List I) (A : α → I → ComplexScalar R) (Y : I → Triple α → ComplexScalar R) (u : Four α) :=
  sumOver ys (fun i => atom A i (Y i) u)
def physicalSource {n} (half : R) (ys : List I) (A : Basis n → I → ComplexScalar R)
    (x : Basis n → ComplexScalar R) (c : I → Word n → ComplexScalar R) := source ys A (fun i => slice half x (c i))
private theorem productSum {A B : Type} (xs : List A) (ys : List B) (F : A × B → C) :
    sumOver (productIndices xs ys) F=sumOver xs (fun i => sumOver ys (fun j => F (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
private theorem signSum {B : Type} (xs : List B) (b : Bool) (F : B → C) :
    sumOver xs (fun i => signed b (F i))=signed b (sumOver xs F) := by
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true]
  have e := sumOverMulLeft xs F (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at e; exact e.symm
private theorem mulSign (b : Bool) (z w : C) : z*signed b w=signed b (z*w) := by
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,Lean.Grind.Ring.mul_neg]
private theorem reSum {B : Type} (xs : List B) (f : B → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=(f i).re+_; rw [re_add,ih]; rfl
theorem physicalAlternating {n} (half : R) (ys : List I) (A : Basis n → I → ComplexScalar R)
    (x : Basis n → ComplexScalar R) (c : I → Word n → ComplexScalar R) :
    AlternatingTail (physicalSource half ys A x c) := by
  intro p hp u
  have loc (a : Basis n) : insert a (tail (reorder u p))=reorder (insert a (tail u)) p ∧ (reorder u p).1.1=u.1.1 := by
    simp only [SingleCreationCAR.blocks,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  have legal : p∈permutations := by
    simp only [SingleCreationCAR.blocks,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  unfold physicalSource source atom slice
  simp only [(loc (HyperplaneIncidence.zero n)).2,(loc _).1,FiveFrameContractions.waveReorder half _ _ p legal,mulSign,signSum]
private theorem expandPair {E T : Type} (es : List E) (xs : List T) (F H : E → T → ComplexScalar R) :
    sumOver xs (fun t => ComplexScalar.star (sumOver es (fun i => F i t))*sumOver es (fun j => H j t))=
      sumOver es (fun i => sumOver es (fun j => sumOver xs (fun t => ComplexScalar.star (F i t)*H j t))) := by
  simp only [ComplexExterior.starSumOver,sumOverMulRight,sumOverMulLeft]
  conv => rhs; rw [sumOverSwap]
  rw [sumOverSwap]; apply sumOverCongr; intro j; rw [sumOverSwap]
private theorem zeroEntry (xs : List α) (A : α → I → ComplexScalar R) (i j : I) (Y W : Triple α → ComplexScalar R) :
    sumOver (fourIndices xs) (fun u => ComplexScalar.star (atom A i Y u)*atom A j W u)=
      sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)*sumOver (triples xs) (fun r => ComplexScalar.star (Y r)*W r) := by
  unfold fourIndices triples; simp only [productSum,sumOverMulRight,sumOverMulLeft]
  conv => lhs; rw [sumOverSwap]; arg 2; intro b; rw [sumOverSwap]; arg 2; intro c; rw [sumOverSwap]
  apply sumOverCongr; intro b; apply sumOverCongr; intro c; apply sumOverCongr; intro d; apply sumOverCongr; intro a
  unfold atom tail; simp only [ComplexScalar.star_mul]; grind only
private theorem crossEntry (xs : List α) (A : α → I → ComplexScalar R) (i j : I) (Y W : Triple α → ComplexScalar R) :
    sumOver (fourIndices xs) (fun u => ComplexScalar.star (atom A i Y u)*atom A j W (reorder u swap))=
      sumOver (productIndices xs xs) (fun r => ComplexScalar.star (FiveFrameContractions.cutOne xs A j Y r.1 r.2) * FiveFrameContractions.cutOne xs A i W r.1 r.2) := by
  unfold fourIndices FiveFrameContractions.cutOne; simp only [productSum,ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulRight,sumOverMulLeft]
  conv => lhs; arg 2; intro a; rw [sumOverSwap]
  conv => lhs; rw [sumOverSwap]
  conv => lhs; arg 2; intro c; arg 2; intro a; rw [sumOverSwap]
  conv => lhs; arg 2; intro c; rw [sumOverSwap]
  apply sumOverCongr; intro c; apply sumOverCongr; intro d; apply sumOverCongr; intro a; apply sumOverCongr; intro b
  change ComplexScalar.star (A a i*Y ((b,c),d))*(A b j*W ((a,c),d))=_
  simp only [ComplexScalar.star_mul]; grind only
private theorem cutSlice {n} (half : R) (A : Basis n → I → ComplexScalar R) (x : Basis n → ComplexScalar R) (i : I)
    (c : Word n → ComplexScalar R) (r : PhysicalPairExchange.Edge n) :
    FiveFrameContractions.cutOne (qubitIndices n) A i (slice half x c) r.1 r.2 =
      PhysicalHopping.contract (fun p => x p.1*ComplexScalar.star (A p.2 i)) (wave half c) r := by
  unfold FiveFrameContractions.cutOne slice PhysicalHopping.contract PhysicalHopping.edges
  rw [productSum]; simp only [sumOverMulLeft]; rw [sumOverSwap]
  apply sumOverCongr; intro a; apply sumOverCongr; intro b; unfold insert; grind only
theorem hoppingLayer {n} (half : R) (ys : List I) (A : Basis n → I → ComplexScalar R)
    (x : Basis n → ComplexScalar R) (c : I → Word n → ComplexScalar R) :
    let Z := physicalSource half ys A x c
    sumOver (fourIndices (qubitIndices n)) (fun u => ComplexScalar.star (Z u)*Z (reorder u swap))=
      sumOver (PhysicalHopping.edges n) (fun r => ofReal (normSq (sumOver ys (fun i =>
        PhysicalHopping.contract (fun p => ComplexScalar.star (x p.1*ComplexScalar.star (A p.2 i))) (wave half (c i)) r)))) := by
  intro Z
  change sumOver _ (fun u => ComplexScalar.star (sumOver ys (fun a => atom A a (slice half x (c a)) u))*sumOver ys (fun b => atom A b (slice half x (c b)) (reorder u swap)))=_
  rw [expandPair]; simp only [crossEntry,cutSlice]; rw [sumOverSwap]
  exact PhysicalHopping.physicalHoppingSquare half ys (fun i p => x p.1*ComplexScalar.star (A p.2 i)) c
theorem sliceLast {n} (half : R) (x : Basis n → ComplexScalar R) (c : Word n → ComplexScalar R) (r : Triple (Basis n)) :
    slice half x c r= -PhysicalUniformOccupation.oneHole x (wave half c) r := by
  let p : ExteriorPauliBase.Permutation := ((3,0),(1,2))
  have hp : p∈permutations := by decide
  have sign : oddPermutation p=true := by decide
  have row (t) : x t*wave half c (insert t r)=signed true (x t*wave half c (PhysicalCutCapacities.extend r t)) := by
    have h := FiveFrameContractions.waveReorder half c (PhysicalCutCapacities.extend r t) p hp
    rw [sign] at h; change wave half c (insert t r)= -wave half c (PhysicalCutCapacities.extend r t) at h
    rw [h]; exact Lean.Grind.Ring.mul_neg _ _
  unfold slice PhysicalUniformOccupation.oneHole; rw [sumOverCongr _ row,signSum]; rfl
private theorem collapse {B : Type} [DecidableEq B] (xs : List B) (nd : xs.Nodup) (i : B) (hi : i∈xs) (F : B → ComplexScalar R) :
    sumOver xs (fun j => (if i=j then 1 else 0)*F j)=F i := by
  refine (sumOverCongr xs (g:=fun j => if i=j then F j else 0) (fun j => ?_)).trans
    (ExteriorPauliBase.sumOnIndex xs i F nd hi)
  by_cases h : i=j <;> simp [h,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul]
theorem sourceNorm [DecidableEq I] (xs : List α) (ys : List I) (nd : ys.Nodup)
    (A : α → I → ComplexScalar R) (orth : ∀i j,sumOver xs (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0)
    (Y : I → Triple α → ComplexScalar R) :
    sumOver (fourIndices xs) (fun u => normSq (source ys A Y u))=
    sumOver ys (fun i => sumOver (triples xs) (fun u => normSq (Y i u))) := by
  have h : sumOver (fourIndices xs) (fun u => ComplexScalar.star (source ys A Y u)*source ys A Y u)=
    sumOver ys (fun i => sumOver (triples xs) (fun u => ComplexScalar.star (Y i u)*Y i u)) := by
    unfold source; rw [expandPair]; simp only [zeroEntry,orth]
    apply congrArg List.sum; apply List.map_congr_left; intro i hi
    exact collapse ys nd i hi (fun j => sumOver (triples xs) (fun u => ComplexScalar.star (Y i u)*Y j u))
  simpa only [reSum,re_star_mul_self] using congrArg ComplexScalar.re h
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem sumLe {E : Type} (xs : List E) (f g : E → R) (h : ∀i∈xs,f i≤ g i) :
    sumOver xs f≤ sumOver xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i is ih =>
    have a := h i List.mem_cons_self
    have b := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    change f i+sumOver is f≤ g i+sumOver is g; grind only
theorem physicalOccupation [DecidableEq I] {n} (half : R) (unit : 2*half=1)
    (ys : List I) (nd : ys.Nodup) (A : Basis n → I → ComplexScalar R)
    (orth : ∀i j,sumOver (qubitIndices n) (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0)
    (x : Basis n → ComplexScalar R) (hx : sumOver (qubitIndices n) (fun a => ComplexScalar.star (x a)*x a)=1)
    (c : I → Word n → ComplexScalar R) :
    sumOver (fourIndices (qubitIndices n)) (fun u => normSq (merged (physicalSource half ys A x c) u))≤
    144*half^n * sumOver ys (fun i => sumOver (MixedDefect.oddWords n) (fun p => normSq (c i p))) := by
  let xs := qubitIndices n
  let os := MixedDefect.oddWords n
  let Z := physicalSource half ys A x c
  have car := SingleCreationCAR.singleCreationCAR xs (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n) Z (physicalAlternating half ys A x c)
  have occ := sourceNorm xs ys nd A orth (fun i => slice half x (c i))
  have hc : 0≤ sumOver (fourIndices xs) (fun u => (ComplexScalar.star (Z u)*Z (reorder u swap)).re) := by
    have z := congrArg ComplexScalar.re (hoppingLayer half ys A x c); simp only [reSum,re_ofReal] at z
    rw [show sumOver (fourIndices xs) (fun u => (ComplexScalar.star (Z u)*Z (reorder u swap)).re)=_ from z]
    apply Compression.sumOverNonnegative; intro i _; apply normSq_nonnegative
  have li (i : I) : sumOver (triples xs) (fun u => normSq (slice half x (c i) u))≤36*half^n*sumOver os (fun p => normSq (c i p)) := by
    have neg (w : ComplexScalar R) : normSq (-w)=normSq w := by simp [normSq]; grind only
    simp only [sliceLast,neg]; exact PhysicalUniformOccupation.physicalOneHoleBound half unit x hx (c i)
  have total := sumLe ys _ _ (fun i _ => li i)
  rw [←sumOverMulLeft] at total; change sumOver (fourIndices xs) (fun u => normSq (Z u))=_ at occ
  rw [←occ] at total; change sumOver (fourIndices xs) (fun u => normSq (merged Z u))≤_
  rw [car]; grind only
end Order
end RankSeven.PhysicalOccupationBound
end

section
namespace RankSeven.PhysicalDoubleHoleNorm
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel ExteriorPauliBase
open SingleCreationCAR (AlternatingTail merged swaps blocks swap)
open PhysicalOccupationBound (tail insert)
open PhysicalCutCapacities (Triple triples)
variable {R C α I : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
def Alternating (F : Four α → ComplexScalar R) := ∀ p∈permutations, ∀ u,F (reorder u p)=signed (oddPermutation p) (F u)
private def adjust (p : Permutation) (i : Fin 4) := reorder (swaps (position p i)) (reorder p (swaps i))
set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 20000 in
private theorem square : permutations.all (fun p => decide (
    ((List.finRange 4).map (position p)).Perm (List.finRange 4) ∧ ∀ i : Fin 4,
    adjust p i∈blocks ∧ reorder p (swaps i)=reorder (swaps (position p i)) (adjust p i) ∧
    (oddPermutation (swaps i) ^^ oddPermutation (adjust p i))=
      (oddPermutation p ^^ oddPermutation (swaps (position p i)))))=true := by decide
private theorem permSum {B : Type} {xs ys : List B} (p : xs.Perm ys) (f : B → C) :
    sumOver xs f=sumOver ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e1 e2 => exact e1.trans e2
private theorem signSum {B : Type} (xs : List B) (b : Bool) (F : B → C) :
    sumOver xs (fun i => signed b (F i))=signed b (sumOver xs F) := by
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true]
  have e := sumOverMulLeft xs F (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at e; exact e.symm
private theorem mulSign (b : Bool) (z w : C) : z*signed b w=signed b (z*w) := by
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,Lean.Grind.Ring.mul_neg]
private theorem signGroup (a b c d : Bool) (eq : (a^^b)=(c^^d)) (z : C) : signed a (signed b z)=signed c (signed d z) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [signed] <;> grind only
set_option synthInstance.maxSize 1000 in
theorem fullyAlternates (Z : Four α → ComplexScalar R) (hz : AlternatingTail Z) : Alternating (merged Z) := by
  intro p hp u
  obtain ⟨perm,tab⟩ := _root_.of_decide_eq_true (List.all_eq_true.mp square p hp)
  let term (i : Fin 4) := signed (oddPermutation (swaps i)) (Z (reorder u (swaps i)))
  have row (i : Fin 4) : signed (oddPermutation (swaps i)) (Z (reorder (reorder u p) (swaps i)))=
      signed (oddPermutation p) (term (position p i)) := by
    obtain ⟨nin,cp,sg⟩ := tab i
    rw [SingleCreationCAR.compose,cp,←SingleCreationCAR.compose,hz _ nin]
    exact signGroup _ _ _ _ sg _
  unfold merged; rw [sumOverCongr _ row,signSum]; apply congrArg (signed _)
  simpa only [sumOver,List.map_map,Function.comp_def] using permSum perm term
def contraction (xs : List α) (y : α → ComplexScalar R) (F : Four α → ComplexScalar R) (r : Triple α) :=
  sumOver xs (fun a => ComplexScalar.star (y a)*F (insert a r))
private def lifted (y : α → ComplexScalar R) (G : Triple α → ComplexScalar R) (u : Four α) :=
  y u.1.1 * G (tail u)
private theorem productSum {A B : Type} (xs : List A) (ys : List B) (F : A × B → C) :
    sumOver (productIndices xs ys) F=sumOver xs (fun i => sumOver ys (fun j => F (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
private theorem reSum {B : Type} (xs : List B) (f : B → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change (f i+sumOver xs f).re=(f i).re+_; rw [re_add,ih]; rfl
private theorem sliceFactor (xs : List α) (F : Four α → C) :
    sumOver (fourIndices xs) F=sumOver xs (fun a => sumOver (triples xs) (fun r => F (insert a r))) := by
  unfold fourIndices triples; simp only [productSum]; rfl
private theorem normLift (xs : List α) (y : α → ComplexScalar R) (unit : sumOver xs (fun t => ComplexScalar.star (y t)*y t)=1)
    (G : Triple α → ComplexScalar R) :
    sumOver (fourIndices xs) (fun u => normSq (lifted y G u))=sumOver (triples xs) (fun r => normSq (G r)) := by
  have h := congrArg ComplexScalar.re unit
  change (sumOver xs (fun t => ComplexScalar.star (y t)*y t)).re=(1:ComplexScalar R).re at h; rw [reSum] at h
  simp only [re_star_mul_self,re_one] at h
  rw [sliceFactor]; unfold lifted; change sumOver xs (fun a => sumOver (triples xs) (fun r => normSq (y a*G r)))=_
  simp only [normSq_mul,←sumOverMulLeft,←sumOverMulRight,h,Lean.Grind.Semiring.one_mul]
private theorem adjoint (xs : List α) (y : α → ComplexScalar R) (F : Four α → ComplexScalar R) (G : Triple α → ComplexScalar R) :
    sumOver (fourIndices xs) (fun u => ComplexScalar.star (F u)*lifted y G u)=
    sumOver (triples xs) (fun r => ComplexScalar.star (contraction xs y F r)*G r) := by
  rw [sliceFactor]; unfold contraction
  change sumOver xs (fun a => sumOver (triples xs) (fun r => ComplexScalar.star (F (insert a r))*(y a*G r)))=_
  rw [sumOverSwap]; simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulRight]
  apply sumOverCongr; intro r; apply sumOverCongr; intro a; grind only
private def innerCut (xs : List α) (y : α → ComplexScalar R) (G : Triple α → ComplexScalar R) (b c : α) :=
  sumOver xs (fun a => ComplexScalar.star (y a)*G ((a,b),c))
private theorem liftSwap (xs : List α) (y : α → ComplexScalar R) (G : Triple α → ComplexScalar R) :
    sumOver (fourIndices xs) (fun u => (ComplexScalar.star (lifted y G u)*lifted y G (reorder u swap)).re)=
    sumOver xs (fun b => sumOver xs (fun c => normSq (innerCut xs y G b c))) := by
  have eq : sumOver (fourIndices xs) (fun u => ComplexScalar.star (lifted y G u)*lifted y G (reorder u swap))=
      sumOver xs (fun b => sumOver xs (fun c => ComplexScalar.star (innerCut xs y G b c)*innerCut xs y G b c)) := by
    unfold fourIndices innerCut; simp only [productSum,ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star,sumOverMulRight,sumOverMulLeft]
    conv => lhs; arg 2; intro a; rw [sumOverSwap]
    conv => lhs; rw [sumOverSwap]
    conv => lhs; arg 2; intro c; arg 2; intro a; rw [sumOverSwap]
    conv => lhs; arg 2; intro c; rw [sumOverSwap]
    apply sumOverCongr; intro c; apply sumOverCongr; intro d; apply sumOverCongr; intro a; apply sumOverCongr; intro b
    change ComplexScalar.star (y a*G ((b,c),d))*(y b*G ((a,c),d))=_
    simp only [ComplexScalar.star_mul]; grind only
  simpa only [reSum,re_star_mul_self] using congrArg ComplexScalar.re eq
private theorem swapTable : ∀ i : Fin 4, swaps i∈permutations ∧ reorder (swaps i) (swaps i)=SingleCreationCAR.ident := by decide
private theorem reBased {C : Type} [Lean.Grind.CommRing C] [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀a,a∈xs)
    (i : Fin 4) (F : Four α → C) :
    sumOver (fourIndices xs) (fun u => F (reorder u (swaps i)))=sumOver (fourIndices xs) F := by
  simpa only [sumOver,List.map_map,Function.comp_def] using permSum (FourCopySectors.fullPermuted xs nd full (swaps i) (swapTable i).1) F
private theorem adjointFour [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀a,a∈xs)
    (y : α → ComplexScalar R) (F : Four α → ComplexScalar R) (hF : Alternating F) (G : Triple α → ComplexScalar R) :
    sumOver (fourIndices xs) (fun u => ComplexScalar.star (F u)*merged (lifted y G) u)=
      4*sumOver (triples xs) (fun r => ComplexScalar.star (contraction xs y F r)*G r) := by
  unfold merged; simp only [sumOverMulLeft]; rw [sumOverSwap]
  have row (i : Fin 4) :
      sumOver (fourIndices xs) (fun u => ComplexScalar.star (F u)*signed (oddPermutation (swaps i)) (lifted y G (reorder u (swaps i))))=
      sumOver (fourIndices xs) (fun u => ComplexScalar.star (F u)*lifted y G u) := by
    rw [←reBased xs nd full i (fun u => ComplexScalar.star (F u)*signed (oddPermutation (swaps i)) (lifted y G (reorder u (swaps i))))]
    simp only [SingleCreationCAR.compose,(swapTable i).2,show ∀u : Four α,reorder u SingleCreationCAR.ident=u from fun _ => rfl,hF _ (swapTable i).1]
    apply sumOverCongr; intro u; cases oddPermutation (swaps i) <;> simp [signed]
    have h (z : ComplexScalar R) : ComplexScalar.star (-z)= -ComplexScalar.star z := by apply ComplexScalar.ext <;> simp
    rw [h]; grind only
  rw [sumOverCongr _ row,adjoint]; conv => rhs; rw [←sumOverMulLeft]
  let z := sumOver (triples xs) (fun r => ComplexScalar.star (contraction xs y F r)*G r)
  change z+(z+(z+(z+0)))=4*z; grind only
private theorem liftAlternates (xs : List α) (y : α → ComplexScalar R) (F : Four α → ComplexScalar R) (hF : Alternating F) :
    AlternatingTail (lifted y (contraction xs y F)) := by
  intro p hp u
  have fixed (t : α) : insert t (tail (reorder u p))=reorder (insert t (tail u)) p ∧ (reorder u p).1.1=u.1.1 := by
    simp only [SingleCreationCAR.blocks,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  have leg : p∈permutations := by
    simp only [SingleCreationCAR.blocks,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  unfold lifted contraction
  simp only [(fixed u.1.1).2,(fixed _).1,hF _ leg,mulSign,signSum]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem contractionNorm [DecidableEq α] (xs : List α) (nd : xs.Nodup) (full : ∀a,a∈xs)
    (y : α → ComplexScalar R) (unit : sumOver xs (fun a => ComplexScalar.star (y a)*y a)=1)
    (F : Four α → ComplexScalar R) (hF : Alternating F) :
    4*sumOver (triples xs) (fun r => normSq (contraction xs y F r))≤ sumOver (fourIndices xs) (fun u => normSq (F u)) := by
  let G := contraction xs y F
  let T := lifted y G
  let M := merged T
  let xs4 := fourIndices xs
  let N := sumOver (triples xs) (fun r => normSq (G r))
  have car := SingleCreationCAR.singleCreationCAR xs nd full T (liftAlternates xs y F hF)
  have nn := normLift xs y unit G
  have swap := liftSwap xs y G
  have pos := Compression.sumOverNonnegative xs _ (fun b _ => Compression.sumOverNonnegative xs _ (fun c _ => normSq_nonnegative (innerCut xs y G b c)))
  have upper : sumOver xs4 (fun u => normSq (M u))≤4*N := by
    change sumOver xs4 (fun u => normSq (M u)) = 4*(sumOver xs4 (fun u => normSq (T u))-3*_) at car
    change sumOver xs4 (fun u => normSq (T u))=N at nn
    rw [car,nn,swap]; grind only
  have adj := congrArg ComplexScalar.re (adjointFour xs nd full y F hF G)
  change (sumOver xs4 (fun u => ComplexScalar.star (F u)*M u)).re=(ofReal (4:R)*sumOver (triples xs) (fun r => ComplexScalar.star (G r)*G r)).re at adj
  have factor (z : ComplexScalar R) : (ofReal (4:R)*z).re=4*z.re := by simp [re_mul,ofReal]; grind only
  simp only [factor,reSum,re_star_mul_self] at adj
  have dif (u) : normSq (F u-M u)=normSq (F u)+normSq (M u)-2*(ComplexScalar.star (F u)*M u).re := by
    simp only [normSq,re_sub,im_sub,re_mul,re_star,im_star]; grind only
  have nonnegative := Compression.sumOverNonnegative xs4 (fun u => normSq (F u-M u)) (fun _ _ => normSq_nonnegative _)
  rw [sumOverCongr _ dif,Compression.sumOverSub,sumOverAdd,←sumOverMulLeft,adj] at nonnegative
  change 4*N≤ sumOver xs4 (fun u => normSq (F u)); grind only
theorem physicalSecondContraction [DecidableEq I] {n} (half : R) (unit : 2*half=1)
    (ys : List I) (nd : ys.Nodup) (A : Basis n → I → ComplexScalar R)
    (orth : ∀i j,sumOver (qubitIndices n) (fun a => ComplexScalar.star (A a i)*A a j)=if i=j then 1 else 0)
    (x y : Basis n → ComplexScalar R) (hx : sumOver (qubitIndices n) (fun a => ComplexScalar.star (x a)*x a)=1)
    (hy : sumOver (qubitIndices n) (fun a => ComplexScalar.star (y a)*y a)=1) (c : I → Word n → ComplexScalar R) :
    sumOver (triples (qubitIndices n)) (fun r => normSq (contraction (qubitIndices n) y
      (merged (PhysicalOccupationBound.physicalSource half ys A x c)) r))≤
    36*half^n * sumOver ys (fun i => sumOver (MixedDefect.oddWords n) (fun p => normSq (c i p))) := by
  letI : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
  have h := contractionNorm (qubitIndices n) (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n)
    y hy _ (fullyAlternates _ (PhysicalOccupationBound.physicalAlternating half ys A x c))
  have g := Std.le_trans h (PhysicalOccupationBound.physicalOccupation half unit ys nd A orth x hx c)
  grind only
end Order
end RankSeven.PhysicalDoubleHoleNorm
end
section
namespace RankSeven.PhysicalC2Synthesis
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel ExteriorPauliBase
open PhysicalCutCapacities (Triple triples)
open PhysicalOccupationBound (tail insert atom source slice physicalSource)
open PhysicalDoubleHoleNorm (contraction)
open SingleCreationCAR (merged)
open PhysicalUniformOccupation (wave)
variable {R C α I : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
def wedge3 (v : α → ComplexScalar R) (E : α → α → ComplexScalar R) (r : Triple α) :=
  v r.1.1*E r.1.2 r.2-v r.1.2*E r.1.1 r.2+v r.2*E r.1.1 r.1.2
def twoHole {n} (half : R) (x y : Basis n → ComplexScalar R) (f : Word n → ComplexScalar R)
    (a b : Basis n) := sumOver (qubitIndices n) (fun c => y c * sumOver (qubitIndices n)
      (fun t => x t * wave half f ((a,b),(c,t))))
def physicalC2 {n} (half : R) (ys : List I) (A : Basis n → I → ComplexScalar R) (x y : Basis n → ComplexScalar R)
    (f : I → Word n → ComplexScalar R) (r : Triple (Basis n)) :=
  sumOver ys (fun i => wedge3 (fun t => A t i) (twoHole half x y (f i)) r)
private theorem mergeAt (Z : Four α → ComplexScalar R) (t a b c : α) :
    merged Z ((t,a),(b,c))=Z ((t,a),(b,c))-Z ((a,t),(b,c))-Z ((b,a),(t,c))-Z ((c,a),(b,t)) := by
  change Z ((t,a),(b,c))+(-Z ((a,t),(b,c))+(-Z ((b,a),(t,c))+(-Z ((c,a),(b,t))+0)))=_
  grind only
private theorem negativeSum {B : Type} (xs : List B) (F : B → ComplexScalar R) :
    sumOver xs (fun i => -F i)= -sumOver xs F := by
  have e := sumOverMulLeft xs F (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at e; exact e.symm
private theorem signedSite {n} (half : R) (x : Basis n → ComplexScalar R) (f : Word n → ComplexScalar R)
    (a b c : Basis n) :
    slice half x f ((b,a),c)= -slice half x f ((a,b),c) ∧
    slice half x f ((b,c),a)=slice half x f ((a,b),c) := by
  let p : Permutation := ((0,2),(1,3))
  let q : Permutation := ((0,2),(3,1))
  have hp : p∈permutations := by decide
  have hq : q∈permutations := by decide
  have sp : oddPermutation p=true := by decide
  have sq : oddPermutation q=false := by decide
  have sign (t : Basis n) := FiveFrameContractions.waveReorder half f (insert t ((a,b),c)) p hp
  have cyc (t : Basis n) := FiveFrameContractions.waveReorder half f (insert t ((a,b),c)) q hq
  simp only [sp,sq,signed,ite_true,Bool.false_eq_true,ite_false] at sign cyc
  change ∀t,wave half f (insert t ((b,a),c))= -wave half f (insert t ((a,b),c)) at sign
  change ∀t,wave half f (insert t ((b,c),a))=wave half f (insert t ((a,b),c)) at cyc
  unfold slice; simp only [sign,cyc,Lean.Grind.Ring.mul_neg,negativeSum]; exact ⟨True.intro,True.intro⟩
private theorem orderTwo {n} (half : R) (x y : Basis n → ComplexScalar R) (f : Word n → ComplexScalar R)
    (a b : Basis n) :
    sumOver (qubitIndices n) (fun t => y t*slice half x f ((t,a),b))= -twoHole half x y f a b := by
  let p : Permutation := ((3,2),(0,1))
  have hp : p∈permutations := by decide
  have sg : oddPermutation p=true := by decide
  have h (t c : Basis n) := FiveFrameContractions.waveReorder half f ((a,b),(t,c)) p hp
  simp only [sg,signed,ite_true] at h
  change ∀ t c,wave half f (insert c ((t,a),b))= -wave half f ((a,b),(t,c)) at h
  unfold slice twoHole; simp only [h,Lean.Grind.Ring.mul_neg,negativeSum]
private theorem mergeSource (ys : List I) (A : α → I → ComplexScalar R)
    (Y : I → Triple α → ComplexScalar R) (a b c d : α) :
    merged (source ys A Y) ((a,b),(c,d))=sumOver ys (fun i => merged (atom A i (Y i)) ((a,b),(c,d))) := by
  simp only [mergeAt,source,Compression.sumOverSub]
theorem physicalC2Identity {n} (half : R) (ys : List I) (A : Basis n → I → ComplexScalar R)
    (x y : Basis n → ComplexScalar R) (orthY : ∀i,sumOver (qubitIndices n) (fun a => ComplexScalar.star (y a)*A a i)=0)
    (f : I → Word n → ComplexScalar R) (r : Triple (Basis n)) :
    contraction (qubitIndices n) y (merged (physicalSource half ys A x f)) r=
    physicalC2 half ys A x (fun t => ComplexScalar.star (y t)) f r := by
  rcases r with ⟨⟨a,b⟩,c⟩
  unfold contraction physicalSource PhysicalOccupationBound.insert physicalC2
  simp only [mergeSource,sumOverMulLeft]; rw [sumOverSwap]
  apply sumOverCongr; intro i
  let s := slice half x (f i)
  let v := fun t => A t i
  let z := fun t => ComplexScalar.star (y t)
  have point (t : Basis n) : z t*merged (atom A i s) ((t,a),(b,c))=
      (z t*v t)*s ((a,b),c)-v a*(z t*s ((t,b),c))+v b*(z t*s ((t,a),c))-v c*(z t*s ((t,a),b)) := by
    rw [mergeAt]; change z t*(v t*s ((a,b),c)-v a*s ((t,b),c)-v b*s ((a,t),c)-v c*s ((a,b),t))=_
    rw [show s ((a,t),c)= -s ((t,a),c) from (signedSite half x (f i) t a c).1,
      show s ((a,b),t)=s ((t,a),b) from (signedSite half x (f i) t a b).2]; grind only
  rw [show sumOver (qubitIndices n) (fun t => ComplexScalar.star (y t)*merged (atom A i (slice half x (f i))) ((t,a),(b,c)))=_
    from sumOverCongr _ point]
  simp only [Compression.sumOverSub,sumOverAdd,←sumOverMulRight,←sumOverMulLeft]
  change sumOver (qubitIndices n) (fun t => ComplexScalar.star (y t)*A t i)*s ((a,b),c)
    -v a*sumOver _ (fun t => z t*slice half x (f i) ((t,b),c))
    +v b*sumOver _ (fun t => z t*slice half x (f i) ((t,a),c))
    -v c*sumOver _ (fun t => z t*slice half x (f i) ((t,a),b))=_
  rw [orthY,orderTwo,orderTwo,orderTwo]; unfold wedge3; grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.PhysicalC2Synthesis
end
section
namespace RankSeven.PhysicalC2Adjoint
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel
open PhysicalCutCapacities (Triple triples)
open PhysicalTwoHoleOccupancy (raise3 twoOccupied gram3 modeGram)
variable {R C I J U W : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
def synth (is : List I) (ps : List J) (G : I → J → U → ComplexScalar R)
    (c : I → J → ComplexScalar R) (u : U) := sumOver is (fun i => sumOver ps (fun p => c i p *G i p u))
def readout (us : List U) (G : I → J → U → ComplexScalar R) (F : U → ComplexScalar R)
    (i : I) (p : J) := sumOver us (fun u => ComplexScalar.star (G i p u)*F u)
private theorem realSum (xs : List U) (f : U → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun u => (f u).re) := by
  induction xs with
  | nil => rfl
  | cons a as ih => change (f a+sumOver as f).re=(f a).re+_; rw [re_add,ih]; rfl
theorem finiteAdjoint (is : List I) (ps : List J) (us : List U) (G : I → J → U → ComplexScalar R)
    (c : I → J → ComplexScalar R) (F : U → ComplexScalar R) :
    sumOver us (fun u => ComplexScalar.star (synth is ps G c u)*F u)=
    sumOver is (fun i => sumOver ps (fun p => ComplexScalar.star (c i p)*readout us G F i p)) := by
  unfold synth readout; simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,sumOverMulRight,sumOverMulLeft]
  rw [sumOverSwap]; apply sumOverCongr; intro i; rw [sumOverSwap]
  apply sumOverCongr; intro p; apply sumOverCongr; intro u; grind only
def twoColumn {n} (half : R) (x y : Basis n → ComplexScalar R) (p : Word n) (a b : Basis n) :=
  sumOver (qubitIndices n) (fun c => y c* sumOver (qubitIndices n)
    (fun t => x t*WedgeSquareIntertwiner.wedgeSquareColumn half p ((a,b),(c,t))))
def column {n} (half : R) (r : I → Basis n → ComplexScalar R) (x y : Basis n → ComplexScalar R)
    (i : I) (p : Word n) (u : Triple (Basis n)) := raise3 (r i) (twoColumn half x y p) u.1.1 u.1.2 u.2
theorem twoExpansion {n} (half : R) (x y : Basis n → ComplexScalar R) (f : Word n → ComplexScalar R) (a b : Basis n) :
    twoOccupied half x y f a b=sumOver (MixedDefect.oddWords n) (fun p => f p*twoColumn half x y p a b) := by
  unfold twoOccupied PhysicalTwoHoleOccupancy.lower3 PhysicalTwoHoleOccupancy.anchored PhysicalUniformOccupation.oneHole
    PhysicalUniformOccupation.wave twoColumn
  simp only [sumOverMulLeft]
  conv => lhs; arg 2; intro c; rw [sumOverSwap]
  rw [sumOverSwap]; apply sumOverCongr; intro p; apply sumOverCongr; intro c; apply sumOverCongr; intro t
  unfold PhysicalCutCapacities.extend; grind only
theorem c2Expansion {n} (half : R) (is : List I) (r : I → Basis n → ComplexScalar R)
    (x y : Basis n → ComplexScalar R) (f : I → Word n → ComplexScalar R) (u : Triple (Basis n)) :
    sumOver is (fun i => raise3 (r i) (twoOccupied half x y (f i)) u.1.1 u.1.2 u.2)=
    synth is (MixedDefect.oddWords n) (column half r x y) f u := by
  unfold synth; apply sumOverCongr; intro i; unfold column raise3
  simp only [twoExpansion,sumOverMulLeft]
  rw [←Compression.sumOverSub,←sumOverAdd]
  apply sumOverCongr; intro p; grind only
private theorem productSum {A B : Type} (xs : List A) (ys : List B) (F : A × B → C) :
    sumOver (productIndices xs ys) F=sumOver xs (fun i => sumOver ys (fun j => F (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
theorem gramReadout {n} (half : R) (r : I → Basis n → ComplexScalar R) (x y : Basis n → ComplexScalar R)
    (f : Basis n → Basis n → Basis n → ComplexScalar R) (i : I) (p : Word n) :
    readout (triples (qubitIndices n)) (column half r x y) (fun u => f u.1.1 u.1.2 u.2) i p=
    gram3 (qubitIndices n) (raise3 (r i) (twoColumn half x y p)) f := by
  simp only [readout,triples,productSum,column,gram3,PhysicalTwoHoleOccupancy.sum3]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem adjointNorm (is : List I) (ps : List J) (us : List U) (G : I → J → U → ComplexScalar R)
    (K : R) (hk : 0< K)
    (op : ∀c,sumOver us (fun u => normSq (synth is ps G c u))≤ K*sumOver is (fun i => sumOver ps (fun p => normSq (c i p))))
    (F : U → ComplexScalar R) :
    sumOver is (fun i => sumOver ps (fun p => normSq (readout us G F i p)))≤ K*sumOver us (fun u => normSq (F u)) := by
  let c := readout us G F
  let w := synth is ps G c
  let z := sumOver is (fun i => sumOver ps (fun p => normSq (c i p)))
  let d := sumOver us (fun u => normSq (F u))
  have adj := congrArg ComplexScalar.re (finiteAdjoint is ps us G c F)
  change (sumOver us (fun u => ComplexScalar.star (w u)*F u)).re=(sumOver is (fun i => sumOver ps (fun p => ComplexScalar.star (c i p)*c i p))).re at adj
  simp only [realSum,re_star_mul_self] at adj
  change sumOver us (fun u => (ComplexScalar.star (w u)*F u).re)=z at adj
  have dif (u) : normSq (w u-ofReal K*F u) =normSq (w u)+K^2*normSq (F u)- (2*K)*(ComplexScalar.star (w u)*F u).re := by
    simp only [normSq,re_sub,im_sub,re_mul,im_mul,re_ofReal,im_ofReal,re_star,im_star]; grind only
  have pos := Compression.sumOverNonnegative us (fun u => normSq (w u-ofReal K*F u)) (fun _ _ => normSq_nonnegative _)
  rw [sumOverCongr _ dif,Compression.sumOverSub,sumOverAdd,←sumOverMulLeft,←sumOverMulLeft,adj] at pos
  have bound := op c
  change sumOver us (fun u => normSq (w u))≤ K*z at bound
  change 0≤ sumOver us (fun u => normSq (w u))+K^2*d-2*K*z at pos
  change z≤ K*d
  by_cases e : z≤ K*d
  · exact e
  · have falsePos := Lean.Grind.OrderedRing.mul_pos hk (show 0< z-K*d by grind only); grind only
end Order
end RankSeven.PhysicalC2Adjoint
end
section
namespace RankSeven.PhysicalC2Projected
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel
open PhysicalCutCapacities (Triple triples)
open PhysicalTwoHoleOccupancy (modeGram gram3 raise3 twoOccupied)
open PhysicalC2Adjoint (synth readout column twoColumn)
open PhysicalOccupationBound (source physicalSource slice)
variable {R I J : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
def delta [DecidableEq I] (i t : I) : ComplexScalar R := if i=t then 1 else 0
def free [DecidableEq I] (x y : I → ComplexScalar R) (i t : I) :=
  delta i t - x t*ComplexScalar.star (x i) - y t*ComplexScalar.star (y i)
def dot (is : List I) (x f : I → ComplexScalar R) := sumOver is (fun i => x i*f i)
def remove (is : List I) (x f : I → ComplexScalar R) (t : I) := f t-ComplexScalar.star (x t)*dot is x f
def project (is : List I) (x y f : I → ComplexScalar R) (t : I) :=
  f t-ComplexScalar.star (x t)*dot is x f-ComplexScalar.star (y t)*dot is y f
private theorem starSub (a b : ComplexScalar R) : ComplexScalar.star (a-b)=ComplexScalar.star a-ComplexScalar.star b := by apply ComplexScalar.ext <;> simp <;> grind only
private theorem starDelta [DecidableEq I] (i t : I) : ComplexScalar.star (delta (R:=R) i t)=delta i t := by
  by_cases h : i=t <;> simp [h,delta] <;> exact ComplexScalar.star_ofReal _
private theorem pick [DecidableEq I] (is : List I) (nd : is.Nodup) (all : ∀i,i∈is)
    (t : I) (f : I → ComplexScalar R) :sumOver is (fun i => delta t i*f i)=f t := by
  refine (sumOverCongr is (g:=fun i => if t=i then f i else 0) (fun i => ?_)).trans (ExteriorPauliBase.sumOnIndex is t f nd (all t))
  by_cases h : t=i <;> simp [delta,h,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul]
private theorem symmetric [DecidableEq I] (i t : I) : delta (R:=R) i t=delta t i := by
  by_cases h : i=t
  · subst i; rfl
  · simp [delta,h,Ne.symm h]
theorem coefficientProjection [DecidableEq I] (is : List I) (nd : is.Nodup) (all : ∀i,i∈is)
    (x y f : I → ComplexScalar R) (t : I) :
    sumOver is (fun i => ComplexScalar.star (free x y i t)*f i)=project is x y f t := by
  have row (i) : ComplexScalar.star (free x y i t)*f i=
      delta t i*f i-ComplexScalar.star (x t)*(x i*f i)-ComplexScalar.star (y t)*(y i*f i) := by
    simp only [free,starSub,ComplexScalar.star_mul,ComplexScalar.star_star,starDelta,symmetric i t]; grind only
  rw [sumOverCongr _ row]; simp only [Compression.sumOverSub,pick is nd all,←sumOverMulLeft,dot,project]
theorem freeOrthogonal [DecidableEq I] (is : List I) (nd : is.Nodup) (all : ∀i,i∈is)
    (x y : I → ComplexScalar R) (xy : modeGram is x y=0) (hy : modeGram is y y=1) (i : I) :
    sumOver is (fun t => y t*ComplexScalar.star (free x y i t))=0 := by
  have row (t) : y t*ComplexScalar.star (free x y i t)=delta i t*y t-(ComplexScalar.star (x t)*y t)*x i-(ComplexScalar.star (y t)*y t)*y i := by
    simp only [free,starSub,ComplexScalar.star_mul,ComplexScalar.star_star,starDelta]; grind only
  unfold modeGram at xy hy
  rw [sumOverCongr _ row]; simp only [Compression.sumOverSub,pick is nd all,←sumOverMulRight,xy,hy,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.one_mul]; grind only
private theorem realSum {B : Type} (xs : List B) (f : B → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun t => (f t).re) := by
  induction xs with
  | nil => rfl
  | cons a as ih => change (f a+sumOver as f).re=(f a).re+_; rw [re_add,ih]; rfl
theorem singleEnergy (is : List I) (x f : I → ComplexScalar R) (hx : modeGram is x x=1) :
    sumOver is (fun t => normSq (remove is x f t))=sumOver is (fun t => normSq (f t))-normSq (dot is x f) := by
  let z := dot is x f
  have orth : sumOver is (fun t => ComplexScalar.star (remove is x f t)*remove is x f t)=
      sumOver is (fun t => ComplexScalar.star (f t)*f t)-ComplexScalar.star z*z := by
    have row (t) : ComplexScalar.star (remove is x f t)*remove is x f t=
        ComplexScalar.star (f t)*f t-ComplexScalar.star (x t*f t)*z -ComplexScalar.star z*(x t*f t)+(ComplexScalar.star (x t)*x t)*(ComplexScalar.star z*z) := by
      unfold remove; change ComplexScalar.star (f t-ComplexScalar.star (x t)*z)*(f t-ComplexScalar.star (x t)*z)=_
      simp only [starSub,ComplexScalar.star_mul,ComplexScalar.star_star]; grind only
    unfold modeGram at hx
    rw [sumOverCongr _ row]; simp only [sumOverAdd,Compression.sumOverSub,←sumOverMulRight,←sumOverMulLeft,
      ←ComplexExterior.starSumOver,hx]
    change _-ComplexScalar.star z*z-ComplexScalar.star z*z+1*(ComplexScalar.star z*z)=_; grind only
  simpa only [realSum,re_sub,re_star_mul_self] using congrArg ComplexScalar.re orth
theorem composeProjection (is : List I) (x y f : I → ComplexScalar R) (xy : modeGram is x y=0) :
    remove is y (remove is x f)=project is x y f := by
  have row (t) : y t*remove is x f t=y t*f t-(ComplexScalar.star (x t)*y t)*dot is x f := by unfold remove; grind only
  have elim : dot is y (remove is x f)=dot is y f := by
    unfold dot; rw [sumOverCongr is row,Compression.sumOverSub,←sumOverMulRight]
    change _- modeGram is x y*_=_
    rw [xy,Lean.Grind.Semiring.zero_mul]; grind only
  funext t; change remove is x f t-ComplexScalar.star (y t)*dot is y (remove is x f)=_; rw [elim]; rfl
private theorem baseOrtho [DecidableEq I] (is : List I) (nd : is.Nodup) (all : ∀i,i∈is) (i j : I) :
    sumOver is (fun t => ComplexScalar.star (delta (R:=R) i t)*delta j t)=if i=j then 1 else 0 := by
  rw [sumOverCongr is (g:=fun t => delta i t*delta j t) (by intro t; rw [starDelta]),
    pick is nd all i (delta j),symmetric j i]; rfl
private theorem sliceSum {n} (half : R) (x : Basis n → ComplexScalar R) (is : List I)
    (A : I → ComplexScalar R) (f : I → Word n → ComplexScalar R) (u : Triple (Basis n)) :
    slice half x (fun p => sumOver is (fun i => A i*f i p)) u=sumOver is (fun i => A i*slice half x (f i) u) := by
  unfold slice PhysicalUniformOccupation.wave; simp only [sumOverMulRight,sumOverMulLeft]
  conv => lhs; arg 2; intro t; rw [sumOverSwap]
  rw [sumOverSwap]; apply sumOverCongr; intro i; apply sumOverCongr; intro t; apply sumOverCongr; intro p; grind only
theorem absorb {n} (half : R) (x y : Basis n → ComplexScalar R) (f : Basis n → Word n → ComplexScalar R) :
    physicalSource half (qubitIndices n) (fun t i => ComplexScalar.star (free x y i t)) x f=
    physicalSource half (qubitIndices n) (fun t i => delta i t) x
      (fun i p => project (qubitIndices n) x y (fun j => f j p) i) := by
  have nd := HyperplaneIncidence.normalsNodup n
  have all := @qubitIndicesComplete n
  funext u; unfold physicalSource source PhysicalOccupationBound.atom
  simp only [symmetric _ u.1.1,pick _ nd all]
  simp only [←coefficientProjection _ nd all]; symm; exact sliceSum _ _ _ _ _ _
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem projectionEnergy (is : List I) (x y f : I → ComplexScalar R) (hx : modeGram is x x=1) (hy : modeGram is y y=1)
    (xy : modeGram is x y=0) : sumOver is (fun t => normSq (project is x y f t))≤ sumOver is (fun t => normSq (f t)) := by
  rw [←composeProjection is x y f xy,singleEnergy is y _ hy,singleEnergy is x f hx]
  have p := normSq_nonnegative (dot is x f)
  have q := normSq_nonnegative (dot is y (remove is x f)); grind only
private theorem sumLe (xs : List J) (f g : J → R) (h : ∀i,f i≤ g i) : sumOver xs f≤ sumOver xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i js ih => change f i+sumOver js f≤ g i+sumOver js g; have := h i; grind only
theorem physicalProjectedNorm {n} (half : R) (unit : 2*half=1) (x y : Basis n → ComplexScalar R)
    (hx : modeGram (qubitIndices n) x x=1) (hy : modeGram (qubitIndices n) y y=1)
    (xy : modeGram (qubitIndices n) x y=0) (f : Basis n → Word n → ComplexScalar R) :
    sumOver (triples (qubitIndices n)) (fun u => normSq (synth (qubitIndices n) (MixedDefect.oddWords n) (column half (free x y) x y) f u))≤
    36*half^n * sumOver (qubitIndices n) (fun i => sumOver (MixedDefect.oddWords n) (fun p => normSq (f i p))) := by
  let L := qubitIndices n
  let P := MixedDefect.oddWords n
  let d : Basis n → Basis n → ComplexScalar R := fun t i => delta i t
  let A := fun t i => ComplexScalar.star (free x y i t)
  let v := fun t => ComplexScalar.star (y t)
  let g := fun i p => project L x y (fun j => f j p) i
  have nd := HyperplaneIncidence.normalsNodup n
  have all := @qubitIndicesComplete n
  have nv : sumOver L (fun t => ComplexScalar.star (v t)*v t)=1 := by
    rw [←hy]; unfold modeGram; apply sumOverCongr; intro t; simp only [v,ComplexScalar.star_star]; exact Lean.Grind.CommSemiring.mul_comm _ _
  have orthA (i) : sumOver L (fun t => ComplexScalar.star (v t)*A t i)=0 := by
    simp only [A,v,ComplexScalar.star_star]; exact freeOrthogonal L nd all x y xy hy i
  have raw := PhysicalDoubleHoleNorm.physicalSecondContraction half unit L nd d (baseOrtho L nd all) x v hx nv g
  have eq : physicalSource half L A x f=physicalSource half L d x g := absorb half x y f
  rw [←eq] at raw
  have row (u : Triple (Basis n)) :
      PhysicalDoubleHoleNorm.contraction L v (SingleCreationCAR.merged (physicalSource half L A x f)) u=
      synth L P (column half (free x y) x y) f u := by
    rw [PhysicalC2Synthesis.physicalC2Identity half L A x v orthA,←PhysicalC2Adjoint.c2Expansion]
    unfold PhysicalC2Synthesis.physicalC2; apply sumOverCongr; intro i; simp only [v,ComplexScalar.star_star]; rfl
  rw [sumOverCongr _ (fun u => congrArg normSq (row u))] at raw
  have ens : sumOver L (fun i => sumOver P (fun p => normSq (g i p)))≤ sumOver L (fun i => sumOver P (fun p => normSq (f i p))) := by
    conv => lhs; rw [sumOverSwap]
    conv => rhs; rw [sumOverSwap]
    apply sumLe; intro p; exact projectionEnergy L x y (fun i => f i p) hx hy xy
  have hp (k : Nat) : 0< half^k := by
    induction k with
    | zero => simp [Lean.Grind.Semiring.pow_zero]; grind
    | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_pos ih (by grind)
  have pos : 0≤36*half^n := Std.le_of_lt (Lean.Grind.OrderedRing.mul_pos (by grind) (hp n))
  exact Std.le_trans raw (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left ens pos)
theorem physicalProjectedAdjoint {n} (half : R) (unit : 2*half=1) (x y : Basis n → ComplexScalar R)
    (hx : modeGram (qubitIndices n) x x=1) (hy : modeGram (qubitIndices n) y y=1)
    (xy : modeGram (qubitIndices n) x y=0) (F : Basis n → Basis n → Basis n → ComplexScalar R) :
    sumOver (qubitIndices n) (fun i => sumOver (MixedDefect.oddWords n) (fun p => normSq
      (gram3 (qubitIndices n) (raise3 (free x y i) (twoColumn half x y p)) F)))≤
    36*half^n * sumOver (triples (qubitIndices n)) (fun u => normSq (F u.1.1 u.1.2 u.2)) := by
  have hp (k : Nat) : 0< half^k := by
    induction k with
    | zero => simp [Lean.Grind.Semiring.pow_zero]; grind
    | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_pos ih (by grind)
  have pos : 0<36*half^n := Lean.Grind.OrderedRing.mul_pos (by grind) (hp n)
  simpa only [PhysicalC2Adjoint.gramReadout] using PhysicalC2Adjoint.adjointNorm (qubitIndices n) (MixedDefect.oddWords n)
    (triples (qubitIndices n)) (column half (free x y) x y) _ pos (physicalProjectedNorm half unit x y hx hy xy)
    (fun u => F u.1.1 u.1.2 u.2)
end Order
end RankSeven.PhysicalC2Projected
end
section
namespace RankSeven.PhysicalC2Canonical
open Lean.Grind Pauli ComplexScalar
open PhysicalCutCapacities (Triple triples)
open PhysicalTwoHoleOccupancy (modeGram gram3 raise3 lower3 Alt3)
open PhysicalC2Projected (free)
variable {R I : Type} [Lean.Grind.CommRing R]
def coordinate [DecidableEq I] (i t : I) : ComplexScalar R := if t=i then 1 else 0
theorem lowerFree [DecidableEq I] (is : List I) (x y : I → ComplexScalar R) (i : I)
    (F : I → I → I → ComplexScalar R) (xn : ∀a b,lower3 is x F a b=0) (yn : ∀a b,lower3 is y F a b=0) :
    lower3 is (free x y i) F=lower3 is (coordinate i) F := by
  funext a b
  have row (t : I) : free x y i t*F a b t=coordinate i t*F a b t-ComplexScalar.star (x i)*(x t*F a b t)-ComplexScalar.star (y i)*(y t*F a b t) := by
    have eq : PhysicalC2Projected.delta (R:=R) i t=coordinate i t := by
      by_cases h : i=t
      · subst t; rfl
      · simp [PhysicalC2Projected.delta,coordinate,h,Ne.symm h]
    unfold free; rw [eq]; grind only
  unfold lower3 at xn yn ⊢; rw [sumOverCongr is row]; simp only [Compression.sumOverSub,←sumOverMulLeft,xn,yn,Lean.Grind.Semiring.mul_zero]; grind only
theorem readoutFreeEqualsCoordinate [DecidableEq I] (is : List I) (x y : I → ComplexScalar R) (i : I)
    (E : I → I → ComplexScalar R) (F : I → I → I → ComplexScalar R) (alt : Alt3 F)
    (xn : ∀a b,lower3 is x F a b=0) (yn : ∀a b,lower3 is y F a b=0) :
    gram3 is (raise3 (free x y i) E) F=gram3 is (raise3 (coordinate i) E) F := by
  rw [PhysicalTwoHoleOccupancy.creationAdjointLeft _ _ _ _ alt,PhysicalTwoHoleOccupancy.creationAdjointLeft _ _ _ _ alt,lowerFree is x y i F xn yn]
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Order
end RankSeven.PhysicalC2Canonical
end
section
namespace RankSeven.PhysicalEightTransport
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel ExteriorPauliBase
open PhysicalCutCapacities (Triple extend)
open FiveShuffleCAR (Five atSlot)
variable {C α β : Type} [Lean.Grind.CommRing C]
abbrev Eight (α : Type) := Triple α × Five α
def boundarySwap (x : Eight α) : Eight α := ((x.1.1,x.2.1.1),((x.1.2,x.2.1.2),x.2.2))
def mapFive (F : α → β) (u : Five α) : Five β := ((F u.1.1,F u.1.2),(F u.2.1.1,F u.2.1.2),F u.2.2)
def mapEight (F : α → β) (u : Eight α) : Eight β := (((F u.1.1.1,F u.1.1.2),F u.1.2),mapFive F u.2)
def skip (j : Fin 5) (k : Fin 4) : Fin 5 := ⟨if k.val< j.val then k.val else k.val+1,by split <;> omega⟩
def drop (v : Five α) (j : Fin 5) : Four α :=
  ((atSlot v (skip j 0),atSlot v (skip j 1)),(atSlot v (skip j 2),atSlot v (skip j 3)))
abbrev Symbol := Fin 5 × ExteriorPauliBase.Permutation
private def directions : List Symbol := productIndices (List.finRange 5) ExteriorPauliBase.permutations
private def left (r : Symbol) (u : Eight α) := extend u.1 (atSlot u.2 r.1)
private def right (r : Symbol) (u : Eight α) := reorder (drop u.2 r.1) r.2
private def sign (r : Symbol) := (r.1.val%2==1) ^^ oddPermutation r.2
private def onBit (r : Symbol) (u : Eight Bool) := allowedBit (left r u) (right r u)
private def onSite {n} (r : Symbol) (u : Eight (Basis n)) := allowedTwirlEntry n (left r u) (right r u)
private theorem mapSlot (F : α → β) (v : Five α) (i : Fin 5) : atSlot (mapFive F v) i=F (atSlot v i) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide
  rcases e with rfl|rfl|rfl|rfl|rfl <;> rfl
private theorem mapLeft (F : α → β) (u : Eight α) (r : Symbol) :
    left r (mapEight F u)=PhysicalWedges.mapFourSites F (left r u) := by
  unfold left mapEight extend PhysicalWedges.mapFourSites; simp only [mapSlot]
private theorem mapRight (F : α → β) (u : Eight α) (r : Symbol) :
    right r (mapEight F u)=PhysicalWedges.mapFourSites F (right r u) := by
  have md : drop (mapFive F u.2) r.1=PhysicalWedges.mapFourSites F (drop u.2 r.1) := by
    unfold drop PhysicalWedges.mapFourSites; simp only [mapSlot]
  change reorder (drop (mapFive F u.2) r.1) r.2=_
  rw [md]; apply PhysicalWedges.fourExt; intro i
  simp only [position_reorder,PhysicalWedges.mapFourPosition,right]
private def wordSelector (k : Fin 120) : Symbol :=
  ((Fin.ofNat 5 (k.val/24)),[((0,1),(2,3)),
    ((0,1),(3,2)),
    ((0,2),(1,3)),
    ((0,2),(3,1)),
    ((0,3),(1,2)),
    ((0,3),(2,1)),
    ((1,0),(2,3)),
    ((1,0),(3,2)),
    ((1,2),(0,3)),
    ((1,2),(3,0)),
    ((1,3),(0,2)),
    ((1,3),(2,0)),
    ((2,0),(1,3)),
    ((2,0),(3,1)),
    ((2,1),(0,3)),
    ((2,1),(3,0)),
    ((2,3),(0,1)),
    ((2,3),(1,0)),
    ((3,0),(1,2)),
    ((3,0),(2,1)),
    ((3,1),(0,2)),
    ((3,1),(2,0)),
    ((3,2),(0,1)),
    ((3,2),(1,0))].getD (k.val%24) ((0,1),(2,3)))
private def mate (k : Fin 120) : Fin 120 :=
  [1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,
    14,17,16,19,18,21,20,23,22,48,49,72,73,96,97,
    54,55,103,102,79,78,89,88,113,112,64,65,118,119,94,
    95,70,71,24,25,74,75,98,99,30,31,106,107,82,83,
    84,85,108,109,40,41,116,117,92,93,46,47,26,27,50,
    51,100,101,35,34,104,105,58,59,60,61,110,111,37,36,
    114,115,68,69,44,45,28,29,52,53,76,77,33,32,80,
    81,56,57,62,63,86,87,39,38,90,91,66,67,42,43].getD k.val 0
private theorem labels : (List.finRange 120).map wordSelector=directions := by decide
private theorem matesPerm : ((List.finRange 120).map mate).Perm (List.finRange 120) := by decide
private def columns : Eight (BitVec 256) :=
  (((0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc),0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0),((0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000),0xffffffffffffffffffffffffffffffff00000000000000000000000000000000))
private def code (u : Eight Bool) : Fin 256 := Fin.ofNat 256 (
    u.1.1.1.toNat+2*u.1.1.2.toNat+4*u.1.2.toNat+8*u.2.1.1.toNat+
    16*u.2.1.2.toNat+32*u.2.2.1.1.toNat+64*u.2.2.1.2.toNat+128*u.2.2.2.toNat)
private def readAt (k : Fin 256) (v : BitVec 256) := v[k.val]
set_option maxRecDepth 40000 in
private theorem completeBits : ∀ a b c d e f g h : Bool,
    let u : Eight Bool := (((a,b),c),((d,e),(f,g),h))
    mapEight (readAt (code u)) columns=u := by decide
private def mask (r : Symbol) (u : Eight (BitVec 256)) : BitVec 256 :=
  let a := left r u
  let b := right r u
  let t := a.1.1 ^^^ b.1.1
  ~~~((t ^^^ (a.1.2 ^^^ b.1.2)) ||| (t ^^^ (a.2.1 ^^^ b.2.1)) |||
      (t ^^^ (a.2.2 ^^^ b.2.2)) ||| ((a.1.1 ^^^ a.1.2) ^^^ (a.2.1 ^^^ a.2.2)))
private theorem booleanForm (a b c d e f g h : Bool) :
    (!((((a^^e)^^(b^^f)) || ((a^^e)^^(c^^g)) || ((a^^e)^^(d^^h))) || ((a^^b)^^(c^^d)))) =
    allowedBit ((a,b),(c,d)) ((e,f),(g,h)) := by revert a b c d e f g h; decide
private theorem reflectMask (r : Symbol) (u : Eight (BitVec 256)) (k : Fin 256) :
    readAt k (mask r u)=onBit r (mapEight (readAt k) u) := by
  unfold onBit; rw [mapLeft,mapRight]; unfold readAt mask PhysicalWedges.mapFourSites
  simp only [BitVec.getElem_not,BitVec.getElem_or,BitVec.getElem_xor]
  exact booleanForm _ _ _ _ _ _ _ _
set_option maxRecDepth 40000 in
set_option maxHeartbeats 1600000 in
private theorem matchTable : ∀ k : Fin 120,
    mask (wordSelector k) (boundarySwap columns)=mask (wordSelector (mate k)) columns ∧
    sign (wordSelector k)= !sign (wordSelector (mate k)) := by decide
private theorem bitExchange (k : Fin 120) (u : Eight Bool) :
    onBit (wordSelector k) (boundarySwap u)=onBit (wordSelector (mate k)) u := by
  rcases u with ⟨⟨⟨a,b⟩,c⟩,⟨d,e⟩,⟨f,g⟩,h⟩
  let u : Eight Bool := (((a,b),c),((d,e),(f,g),h))
  have hu := completeBits a b c d e f g h
  change mapEight (readAt (code u)) columns=u at hu
  have eq := congrArg (readAt (code u)) (matchTable k).1
  rw [reflectMask,reflectMask,show mapEight (readAt (code u)) (boundarySwap columns)=boundarySwap (mapEight (readAt (code u)) columns) from rfl,hu] at eq
  exact eq
private theorem step {n} (r : Symbol) (u : Eight (Basis (n+1))) :
    onSite r u=(onBit r (mapEight Prod.fst u) && onSite r (mapEight Prod.snd u)) := by
  change Eight (Bool × Basis n) at u
  unfold onSite onBit; simp only [mapLeft,mapRight]; rfl
private theorem siteExchange {n} (k : Fin 120) (u : Eight (Basis n)) :
    onSite (wordSelector k) (boundarySwap u)=onSite (wordSelector (mate k)) u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step,step]
    change (onBit (wordSelector k) (boundarySwap (mapEight Prod.fst u)) && onSite (wordSelector k) (boundarySwap (mapEight Prod.snd u)))=_
    rw [bitExchange,ih]
def transportKernel {n} (i h : C) (u : Triple (Basis n)) (v : Five (Basis n)) :=
  sumOver (List.finRange 5) (fun j => signed (j.val%2==1) (exteriorKernel i h (extend u (atSlot v j)) (drop v j)))
private theorem productSum {A B : Type} (xs : List A) (ys : List B) (F : A × B → C) :
    sumOver (productIndices xs ys) F=sumOver xs (fun i => sumOver ys (fun j => F (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
private theorem minusSum {A : Type} (xs : List A) (F : A → C) : sumOver xs (fun i => -F i)= -sumOver xs F := by
  have e := sumOverMulLeft xs F (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at e; exact e.symm
private theorem signedSum {A : Type} (xs : List A) (a : Bool) (F : A → C) :
    signed a (sumOver xs F)=sumOver xs (fun i => signed a (F i)) := by
  cases a <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true]; exact (minusSum _ _).symm
private def entry {n} (h : C) (r : Symbol) (u : Eight (Basis n)) :=
  if onSite r u then signed (sign r) (h^n) else 0
private theorem expand {n} (i h : C) (hi : i^4=1) (hh : 2*h=1) (u : Eight (Basis n)) :
    transportKernel i h u.1 u.2=sumOver (List.finRange 120) (fun k => entry h (wordSelector k) u) := by
  have flat : sumOver directions (fun r => entry h r u)=sumOver (List.finRange 120) (fun k => entry h (wordSelector k) u) := by
    rw [←labels]; simp only [sumOver,List.map_map,Function.comp_def]
  refine Eq.trans ?_ flat
  unfold directions transportKernel; rw [productSum]; simp only [kernel_as_signed_translations i h hi hh,signedSum]
  apply sumOverCongr; intro j; apply sumOverCongr; intro p
  change signed (j.val%2==1) (if onSite (j,p) u then signed (oddPermutation p) (h^n) else 0)=entry h (j,p) u
  unfold entry sign
  cases (j.val%2==1) <;> cases (oddPermutation p) <;> cases (onSite (j,p) u) <;> simp [signed] <;> grind only
private theorem permSum {A : Type} {xs ys : List A} (p : xs.Perm ys) (f : A → C) :
    sumOver xs f=sumOver ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ e1 e2 => exact e1.trans e2
theorem transportCross {n} (i h : C) (hi : i^4=1) (hh : 2*h=1)
    (a b c d e f g j : Basis n) :
    transportKernel i h ((a,b),d) ((c,e),(f,g),j)=
      -transportKernel i h ((a,b),c) ((d,e),(f,g),j) := by
  let u : Eight (Basis n) := (((a,b),c),((d,e),(f,g),j))
  change transportKernel i h (boundarySwap u).1 (boundarySwap u).2= -transportKernel i h u.1 u.2
  rw [expand i h hi hh (boundarySwap u),expand i h hi hh u]
  have row (k : Fin 120) : entry h (wordSelector k) (boundarySwap u)= -entry h (wordSelector (mate k)) u := by
    unfold entry; rw [siteExchange,(matchTable k).2]
    cases onSite (wordSelector (mate k)) u <;> cases sign (wordSelector (mate k)) <;> simp [signed] <;> grind only
  rw [sumOverCongr _ row,minusSum]
  apply congrArg Neg.neg
  simpa only [sumOver,List.map_map,Function.comp_def] using permSum matesPerm (fun k => entry h (wordSelector k) u)
end RankSeven.PhysicalEightTransport
end
section
namespace RankSeven.PhysicalTwoHoleTransport
open Pauli GenericExteriorKernel Lean.Grind
open PhysicalCutCapacities (Triple extend)
open FiveShuffleCAR (Five atSlot)
variable {C : Type} [Lean.Grind.CommRing C]
private def remove {α : Type} (v : Five α) (p : Fin 5) : Four α :=
  let k (i : Fin 4) : Fin 5 := ⟨if i.val< p.val then i.val else i.val+1,by split <;> omega⟩
  ((atSlot v (k 0),atSlot v (k 1)),(atSlot v (k 2),atSlot v (k 3)))
def boundary {n : Nat} (i half : C) (u : Triple (Basis n)) (v : Five (Basis n)) : C :=
  sumOver (List.finRange 5) (fun j => signed (j.val%2==1)
    (exteriorKernel i half (extend u (atSlot v j)) (remove v j)))
def commonMode {n : Nat} (i half : C) (b : Basis n × Basis n) (s : Triple (Basis n)) (j k l : Basis n) :=
   exteriorKernel i half ((j,s.1.1),b) ((k,l),(s.1.2,s.2)) -
   exteriorKernel i half ((j,s.1.2),b) ((k,l),(s.1.1,s.2)) +
   exteriorKernel i half ((j,s.2),b) ((k,l),s.1)
def direct {n : Nat} (i half : C) (b : Basis n × Basis n) (s : Triple (Basis n)) (j k l : Basis n) :=
  exteriorKernel i half ((j,l),b) ((k,s.1.1),(s.1.2,s.2))
private theorem swapBlocks {n : Nat} (i half : C) (hi : i^4=1) (hh : 2*half=1)
    (a b : Basis n × Basis n) (v : Four (Basis n)) :
    exteriorKernel i half (a,b) v=exteriorKernel i half (b,a) v := by
  have h := kernel_reorder_left i half hi hh (b,a) v ((2,3),(0,1)) (by decide)
  exact h
private theorem antiPair {n : Nat} (i half : C) (hi : i^4=1) (hh : 2*half=1)
    (b : Basis n × Basis n) (v : Four (Basis n)) (j k : Basis n) :
    exteriorKernel i half ((k,j),b) v= -exteriorKernel i half ((j,k),b) v := by
  exact kernel_reorder_left i half hi hh ((j,k),b) v ((1,0),(2,3)) (by decide)
theorem physicalNormalOrder {n : Nat} (i half : C) (hi : i^4=1) (hh : 2*half=1)
    (b : Basis n × Basis n) (s : Triple (Basis n)) (j k l : Basis n) :
    commonMode i half b s j k l - direct i half b s j k l =
    boundary i half (b,j) ((k,l),s) - exteriorKernel i half ((j,k),b) ((l,s.1.1),(s.1.2,s.2)) := by
  let K := exteriorKernel i half (n:=n)
  change commonMode i half b s j k l - direct i half b s j k l =
      (K (b,(j,k)) ((l,s.1.1),(s.1.2,s.2)) +
      (-(K (b,(j,l)) ((k,s.1.1),(s.1.2,s.2))) +
      (K (b,(j,s.1.1)) ((k,l),(s.1.2,s.2)) +
      (-(K (b,(j,s.1.2)) ((k,l),(s.1.1,s.2))) +
      (K (b,(j,s.2)) ((k,l),s.1) + 0))))) - K ((j,k),b) ((l,s.1.1),(s.1.2,s.2))
  dsimp only [K,commonMode,direct]
  rw [swapBlocks i half hi hh b (j,k),swapBlocks i half hi hh b (j,l),
    swapBlocks i half hi hh b (j,s.1.1),swapBlocks i half hi hh b (j,s.1.2),swapBlocks i half hi hh b (j,s.2)]
  grind only
private theorem constantZero {I : Type} (xs : List I) : sumOver xs (fun _ => (0:C))=0 := by
  induction xs with | nil => rfl | cons x xs ih => change 0+sumOver xs _=0; rw [ih]; grind
private theorem pairSumZero {I : Type} (half : C) (hh : 2*half=1) (xs : List I)
    (u : I → C) (f : I → I → C) (skew : ∀j k,f k j= -f j k) :
    sumOver xs (fun j => sumOver xs (fun k => (u j*u k)*f j k))=0 := by
  let w (j k : I) := (u j*u k)*f j k
  let Z := sumOver xs (fun j => sumOver xs (w j))
  have h : Z+Z=0 := by
    change sumOver xs (fun j => sumOver xs (w j)) + sumOver xs (fun j => sumOver xs (w j)) = 0
    conv => lhs; arg 2; rw [sumOverSwap]
    rw [←sumOverAdd]
    have row (j : I) : sumOver xs (w j)+sumOver xs (fun k => w k j)=0 := by
      rw [←sumOverAdd]
      have eq (k : I) : w j k+w k j=0 := by unfold w; rw [skew k j]; grind only
      rw [sumOverCongr xs eq]; exact constantZero xs
    rw [sumOverCongr xs row]; exact constantZero xs
  change Z=0
  have sc := congrArg (fun t => half*t) h; grind only
theorem transportFromCross {n : Nat} (i half : C) (hi : i^4=1) (hh : 2*half=1)
    (b : Basis n × Basis n) (s : Triple (Basis n)) (u : Basis n→ C) (l : Basis n)
    (cross : ∀j k,boundary i half (b,k) ((j,l),s)= -boundary i half (b,j) ((k,l),s)) :
    sumOver (qubitIndices n) (fun j => sumOver (qubitIndices n) (fun k => (u j*u k)*commonMode i half b s j k l))=
    sumOver (qubitIndices n) (fun j => sumOver (qubitIndices n) (fun k => (u j*u k)*direct i half b s j k l)) := by
  let L := qubitIndices n
  let f (j k : Basis n) := commonMode i half b s j k l-direct i half b s j k l
  have skew (j k : Basis n) : f k j= -f j k := by
    unfold f; rw [physicalNormalOrder i half hi hh,physicalNormalOrder i half hi hh,cross,antiPair i half hi hh b _ j k]; grind only
  have d := pairSumZero half hh L u f skew
  have diff (j : Basis n) : sumOver L (fun k => (u j*u k)*f j k)=
    sumOver L (fun k => (u j*u k)*commonMode i half b s j k l)-sumOver L (fun k => (u j*u k)*direct i half b s j k l) := by
    rw [←Compression.sumOverSub]; apply sumOverCongr; intro k; unfold f; grind only
  rw [sumOverCongr L diff,Compression.sumOverSub] at d
  grind only
end RankSeven.PhysicalTwoHoleTransport
end

section
namespace RankSeven.PhysicalTwoHoleTransport
open Lean.Grind Pauli
open PhysicalCutCapacities (Triple)
variable {C : Type} [Lean.Grind.CommRing C]
theorem physicalTransportFixed {n : Nat} (i half : C) (hi : i^4=1) (hh : 2*half=1)
    (b : Basis n × Basis n) (s : Triple (Basis n)) (u : Basis n → C) (l : Basis n) :
    sumOver (qubitIndices n) (fun j => sumOver (qubitIndices n) (fun k => (u j*u k)*commonMode i half b s j k l))=
    sumOver (qubitIndices n) (fun j => sumOver (qubitIndices n) (fun k => (u j*u k)*direct i half b s j k l)) := by
  apply transportFromCross i half hi hh b s u l
  intro j k
  exact PhysicalEightTransport.transportCross i half hi hh b.1 b.2 j k l s.1.1 s.1.2 s.2
theorem physicalBilinearTransport {n : Nat} (i half : C) (hi : i^4=1) (hh : 2*half=1)
    (b : Basis n × Basis n) (s : Triple (Basis n)) (u v : Basis n → C) :
    sumOver (qubitIndices n) (fun l => v l*sumOver (qubitIndices n) (fun j =>
      sumOver (qubitIndices n) (fun k => (u j*u k)*commonMode i half b s j k l)))=
    sumOver (qubitIndices n) (fun l => v l*sumOver (qubitIndices n) (fun j =>
      sumOver (qubitIndices n) (fun k => (u j*u k)*direct i half b s j k l))) := by
  apply sumOverCongr; intro l; rw [physicalTransportFixed i half hi hh b s u l]
end RankSeven.PhysicalTwoHoleTransport
end
section
namespace RankSeven.PhysicalTwoHoleAdjointTransport
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel
open PhysicalCutCapacities (Triple extend)
open PhysicalUniformOccupation (oneHole)
open WedgeSquareIntertwiner (wedgeSquareColumn)
open PhysicalTwoHoleTransport (commonMode direct physicalBilinearTransport)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
private theorem halfC (half : R) (unit : 2*half=1) : 2*ofReal half=(1:ComplexScalar R) := by
  change ofReal (2:R)*ofReal half=ofReal (1:R)
  apply ComplexScalar.ext <;> simp <;> grind only
def columnGram {n : Nat} (half : R) (u v : Four (Basis n)) :=
    sumOver (MixedDefect.oddWords n) (fun p => wedgeSquareColumn half p u*ComplexScalar.star (wedgeSquareColumn half p v))
private theorem columnGramKernel {n : Nat} (half : R) (unit : 2*half=1) (u v : Four (Basis n)) :
    columnGram half u v=(3*ofReal half)*exteriorKernel imaginaryUnit (ofReal half) u v := by
  have weight := WedgeSquareIntertwiner.physicalWedgeSquareGram half unit u v
  change 2*columnGram half u v=_ at weight
  have scaled := congrArg (fun z => ofReal half*z) weight
  have hh := halfC half unit
  rw [←Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm (ofReal half) 2,hh,Lean.Grind.Semiring.one_mul] at scaled
  rw [scaled]; grind only
private def weighted {I : Type} (L : List I) (x y : I→ ComplexScalar R) (F : I→ I→ I→ ComplexScalar R) :=
  sumOver L (fun l => ComplexScalar.star (y l)*sumOver L (fun j => sumOver L (fun k => (ComplexScalar.star (x j)*ComplexScalar.star (x k))*F j k l)))
private theorem weightCongr {I : Type} (L : List I) (x y : I→ ComplexScalar R) (F G : I→ I→ I→ ComplexScalar R)
    (eq : ∀j k l,F j k l=G j k l) : weighted L x y F=weighted L x y G := by
  rw [show F=G from funext (fun j => funext (fun k => funext (eq j k)))]
private theorem weightScale {I : Type} (L : List I) (x y : I→ ComplexScalar R) (F : I→ I→ I→ ComplexScalar R)
    (q : ComplexScalar R) : weighted L x y (fun j k l => q*F j k l)=q*weighted L x y F := by
  unfold weighted; rw [sumOverMulLeft]; apply sumOverCongr; intro l
  have eq (j k : I) : (ComplexScalar.star (x j)*ComplexScalar.star (x k))*(q*F j k l) = q*((ComplexScalar.star (x j)*ComplexScalar.star (x k))*F j k l) := by grind only
  simp only [eq,←sumOverMulLeft]; grind only
private theorem weightThree {I : Type} (L : List I) (x y : I→ ComplexScalar R) (F G H : I→ I→ I→ ComplexScalar R) :
    weighted L x y F-weighted L x y G+weighted L x y H=weighted L x y (fun j k l => F j k l-G j k l+H j k l) := by
  unfold weighted
  have dist (a b c d : ComplexScalar R) : a*(b-c+d)=a*b-a*c+a*d := by grind only
  simp only [dist,sumOverAdd,Compression.sumOverSub]
private theorem orient {n : Nat} (half : R) (unit : 2*half=1) (b s : Basis n×Basis n) (z j k l : Basis n) :
    columnGram half (b,(z,j)) (s,(l,k))=(3*ofReal half)*exteriorKernel imaginaryUnit (ofReal half) ((j,z),b) ((k,l),s) := by
  rw [columnGramKernel half unit]
  have eq := kernel_reorder_equal_signs (n:=n) (imaginaryUnit (R:=R)) (ofReal half) imaginaryUnit_fourth (halfC half unit)
    (b,(z,j)) (s,(l,k)) ((3,2),(0,1)) ((3,2),(0,1)) (by decide) (by decide) rfl
  exact congrArg ((3*ofReal half)*·) eq.symm
private theorem orientDirect {n : Nat} (half : R) (unit : 2*half=1) (b : Basis n×Basis n) (s : Triple (Basis n)) (j k l : Basis n) :
    columnGram half (b,(l,j)) (s.1,(s.2,k))=(3*ofReal half)*direct imaginaryUnit (ofReal half) b s j k l := by
  rw [columnGramKernel half unit]
  have eq := kernel_reorder_equal_signs (n:=n) (imaginaryUnit (R:=R)) (ofReal half) imaginaryUnit_fourth (halfC half unit)
    (b,(l,j)) (s.1,(s.2,k)) ((3,2),(0,1)) ((3,0),(1,2)) (by decide) (by decide) (by decide)
  exact congrArg ((3*ofReal half)*·) eq.symm
private def columnLeg {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (b s : Basis n × Basis n) (z : Basis n) :=
  weighted (qubitIndices n) x y (fun j k l => columnGram half (b,(z,j)) (s,(l,k)))
private def columnDirect {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (b : Basis n × Basis n) (s : Triple (Basis n)) :=
  weighted (qubitIndices n) x y (fun j k l => columnGram half (b,(l,j)) (s.1,(s.2,k)))
private theorem threeLegs {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (b : Basis n × Basis n) (s : Triple (Basis n)) :
    columnLeg half x y b (s.1.2,s.2) s.1.1-columnLeg half x y b (s.1.1,s.2) s.1.2+
    columnLeg half x y b s.1 s.2=columnDirect half x y b s := by
  let L := qubitIndices n
  let h := ofReal half
  let K := exteriorKernel (imaginaryUnit (R:=R)) h (n:=n)
  unfold columnLeg columnDirect
  rw [weightThree,weightCongr _ _ _ _ (fun j k l => (3*h)*commonMode imaginaryUnit h b s j k l) (by
    intro j k l; simp only [orient half unit]; unfold commonMode; dsimp only [h]; grind only),
    weightCongr _ _ _ (fun j k l => columnGram half (b,(l,j)) (s.1,(s.2,k))) _ (orientDirect half unit b s),
    weightScale,weightScale]
  apply congrArg ((3*h)*·)
  exact physicalBilinearTransport imaginaryUnit h imaginaryUnit_fourth (halfC half unit) b s (fun t => ComplexScalar.star (x t)) (fun t => ComplexScalar.star (y t))
private theorem sink {P I C : Type} [Lean.Grind.CommRing C] (ps : List P) (L : List I) (f : P→ I→ I→ I→ C) :
    sumOver ps (fun p => sumOver L (fun a => sumOver L (fun b => sumOver L (f p a b))))=
    sumOver L (fun a => sumOver L (fun b => sumOver L (fun c => sumOver ps (fun p => f p a b c)))) := by
  rw [sumOverSwap]; apply sumOverCongr; intro a; rw [sumOverSwap]; apply sumOverCongr; intro b; rw [sumOverSwap]
def columnCut {n : Nat} (half : R) (x : Basis n→ ComplexScalar R) (p : Word n) (s : Triple (Basis n)) :=
  oneHole x (wedgeSquareColumn half p) s
def doubleCut {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (p : Word n) (s : Basis n × Basis n) :=
  sumOver (qubitIndices n) (fun l => y l*columnCut half x p (s,l))
def mixedAdjointEntry {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (b s : Basis n × Basis n) (z : Basis n) :=
  sumOver (MixedDefect.oddWords n) (fun p =>
    columnCut half (fun a => ComplexScalar.star (x a)) p (b,z)*ComplexScalar.star (doubleCut half x y p s))
def directAdjointEntry {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (b : Basis n × Basis n) (s : Triple (Basis n)) :=
  sumOver (MixedDefect.oddWords n) (fun p =>
    doubleCut half (fun a => ComplexScalar.star (x a)) (fun a => ComplexScalar.star (y a)) p b*ComplexScalar.star (columnCut half x p s))
private theorem mixedExpansion {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R)
    (b s : Basis n × Basis n) (z : Basis n) : mixedAdjointEntry half x y b s z=columnLeg half x y b s z := by
  unfold mixedAdjointEntry columnLeg weighted columnGram doubleCut columnCut oneHole
  simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,sumOverMulRight,sumOverMulLeft]
  rw [sink]; apply sumOverCongr; intro l; rw [sumOverSwap]; apply sumOverCongr; intro j; apply sumOverCongr; intro k; apply sumOverCongr; intro p
  simp only [extend]; grind only
private theorem directExpansion {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R)
    (b : Basis n × Basis n) (s : Triple (Basis n)) : directAdjointEntry half x y b s=columnDirect half x y b s := by
  unfold directAdjointEntry columnDirect weighted columnGram doubleCut columnCut oneHole
  simp only [ComplexExterior.starSumOver,ComplexScalar.star_mul,sumOverMulRight,sumOverMulLeft,←Lean.Grind.Semiring.mul_assoc]
  rw [sink,sumOverSwap]; apply sumOverCongr; intro l; rw [sumOverSwap]; apply sumOverCongr; intro j; apply sumOverCongr; intro k; apply sumOverCongr; intro p
  simp only [extend]; grind only
theorem physicalAdjointTransportEntry {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (b : Basis n × Basis n) (s : Triple (Basis n)) :
    mixedAdjointEntry half x y b (s.1.2,s.2) s.1.1-mixedAdjointEntry half x y b (s.1.1,s.2) s.1.2+
      mixedAdjointEntry half x y b s.1 s.2=directAdjointEntry half x y b s := by
  simp only [mixedExpansion,directExpansion]; exact threeLegs half unit x y b s
open PhysicalTwoHoleOccupancy (gram3 raise3 lower3 residual Alt3 sum3)
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
def coord {n : Nat} (z a : Basis n) : ComplexScalar R := if a=z then 1 else 0
private theorem scaleCoord {n : Nat} (s : Basis n) (F : Basis n→ ComplexScalar R) :
    sumOver (qubitIndices n) (fun z => coord z s*F z)=F s := by
  rw [←ExteriorPauliBase.sumOnIndex (qubitIndices n) s F (HyperplaneIncidence.normalsNodup n) (qubitIndicesComplete _)]
  apply sumOverCongr; intro z; unfold coord; split <;> grind only
def col2 {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (p : Word n) (a b : Basis n) :=
  doubleCut half x y p (a,b)
def col1 {n : Nat} (half : R) (x : Basis n→ ComplexScalar R) (p : Word n) (a b c : Basis n) :=
  columnCut half x p ((a,b),c)
def singleCol {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (p : Word n) :=
  residual (qubitIndices n) y (col1 half x p)
private theorem insertions {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (b : Basis n × Basis n) (s : Triple (Basis n)) :
    sumOver (qubitIndices n) (fun z => sumOver (MixedDefect.oddWords n) (fun p =>
      columnCut half (fun a => ComplexScalar.star (x a)) p (b,z) * ComplexScalar.star (raise3 (coord z) (col2 half x y p) s.1.1 s.1.2 s.2))) =
      directAdjointEntry half x y b s := by
  rw [←physicalAdjointTransportEntry half unit x y b s,sumOverSwap]
  unfold mixedAdjointEntry; rw [←Compression.sumOverSub,←sumOverAdd]
  apply sumOverCongr; intro p
  let E := col2 half x y p
  let H (z : Basis n) := columnCut half (fun a => ComplexScalar.star (x a)) p (b,z)
  let L := qubitIndices n
  have each (z : Basis n) : H z*ComplexScalar.star (raise3 (coord z) E s.1.1 s.1.2 s.2)=
      coord z s.1.1*(H z*ComplexScalar.star (E s.1.2 s.2))-coord z s.1.2*(H z*ComplexScalar.star (E s.1.1 s.2))+coord z s.2*(H z*ComplexScalar.star (E s.1.1 s.1.2)) := by
    have sub (u v : ComplexScalar R) : ComplexScalar.star (u-v)=ComplexScalar.star u-ComplexScalar.star v := by apply ComplexScalar.ext <;> simp <;> grind
    rw [raise3,ComplexScalar.star_add,sub,ComplexScalar.star_mul,ComplexScalar.star_mul,ComplexScalar.star_mul,ComplexScalar.star_star,ComplexScalar.star_star,ComplexScalar.star_star]; grind only
  change sumOver L (fun z => H z*ComplexScalar.star (raise3 (coord z) E s.1.1 s.1.2 s.2))=_
  rw [sumOverCongr L each,sumOverAdd,Compression.sumOverSub]
  dsimp only [L]; rw [scaleCoord,scaleCoord,scaleCoord]; rfl
def gAfterC {n : Nat} (half : R) (x y g : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (b : Basis n × Basis n) :=
  sumOver (qubitIndices n) (fun z => sumOver (MixedDefect.oddWords n) (fun p =>
    columnCut half (fun a => ComplexScalar.star (g a)) p (b,z) * gram3 (qubitIndices n) (raise3 (coord z) (col2 half x y p)) F))
def linkAfterSingle {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R)
    (Z : Word n→ Basis n→ Basis n→ Basis n→ ComplexScalar R) (F : Basis n→ Basis n→ Basis n→ ComplexScalar R)
    (b : Basis n × Basis n) :=
  sumOver (MixedDefect.oddWords n) (fun p => doubleCut half (fun a => ComplexScalar.star (x a)) (fun a => ComplexScalar.star (y a)) p b * gram3 (qubitIndices n) (Z p) F)
private theorem sumThroughThree {I U C : Type} [Lean.Grind.CommRing C] (is : List I) (L : List U)
    (H : I → U → U → U → C) :
    sumOver is (fun i => sum3 L (H i))=sum3 L (fun a b c => sumOver is (fun i => H i a b c)) := sink is L H
private theorem rawGramTransport {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (b : Basis n × Basis n) :
    gAfterC half x y x F b=linkAfterSingle half x y (col1 half x) F b := by
  unfold gAfterC linkAfterSingle gram3
  let L := qubitIndices n
  let P := MixedDefect.oddWords n
  have mul3 (c : ComplexScalar R) (G : Basis n→ Basis n→ Basis n→ ComplexScalar R) :
      c*sum3 L G=sum3 L (fun a b t => c*G a b t) := by simp only [sum3,sumOverMulLeft]
  change sumOver L (fun z => sumOver P (fun p => _ * sum3 L _))=sumOver P (fun p => _*sum3 L _)
  simp only [mul3,sumThroughThree]
  unfold sum3; apply sumOverCongr; intro a; apply sumOverCongr; intro c; apply sumOverCongr; intro d
  let s : Triple (Basis n) := ((a,c),d)
  have h := congrArg (fun t => t*F a c d) (insertions half unit x y b s)
  unfold directAdjointEntry at h
  simp only [sumOverMulRight] at h
  simpa only [s,col1,Lean.Grind.Semiring.mul_assoc] using h
private theorem minusSum {I C : Type} [Lean.Grind.CommRing C] (L : List I) (f : I→ C) :
    sumOver L (fun i => -f i)= -sumOver L f := by
  induction L with | nil => change 0= -0; grind only | cons a L ih => change -f a+sumOver L _= -(f a+sumOver L _); rw [ih]; grind only
private theorem starNeg (z : ComplexScalar R) : ComplexScalar.star (-z)= -ComplexScalar.star z := by apply ComplexScalar.ext <;> simp <;> grind only
private theorem doubleCutSkew {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (p : Word n) (b : Basis n × Basis n) :
    doubleCut half x y p b= -doubleCut half y x p b := by
  have flip (c d : Basis n) : wedgeSquareColumn (R:=R) half p (b,(d,c))= -wedgeSquareColumn half p (b,(c,d)) := by
    let perm : ExteriorPauliBase.Permutation := ((0,1),(3,2))
    have raw := AlternatingTrace.alternatingRow (PhysicalMixedFrame.doubledWord (R:=R) p) perm (by decide) (b,(c,d))
    change WedgeSquareIntertwiner.alternatingWord p (b,(d,c))=
      Int.cast (R:=ComplexScalar R) (-1)*WedgeSquareIntertwiner.alternatingWord p (b,(c,d)) at raw
    unfold wedgeSquareColumn; rw [raw]; grind only
  unfold doubleCut columnCut oneHole; simp only [extend,sumOverMulLeft]
  rw [sumOverSwap,←minusSum]; apply sumOverCongr; intro c; rw [←minusSum]; apply sumOverCongr; intro d
  rw [flip c d]; grind only
private theorem swapG {n : Nat} (half : R) (x y r : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (b : Basis n × Basis n) :
    gAfterC half x y r F b= -gAfterC half y x r F b := by
  let L := qubitIndices n
  have raised (z : Basis n) (p : Word n) (a c d : Basis n) :
      raise3 (coord z) (col2 half x y p) a c d= -raise3 (coord z) (col2 half y x p) a c d := by
    unfold raise3 col2
    rw [doubleCutSkew half x y p (c,d),doubleCutSkew half x y p (a,d),doubleCutSkew half x y p (a,c)]; grind only
  have gram (z : Basis n) (p : Word n) :
      gram3 L (raise3 (coord z) (col2 half x y p)) F= -gram3 L (raise3 (coord z) (col2 half y x p)) F := by
    simp only [gram3,sum3,raised,starNeg,Lean.Grind.Ring.neg_mul,minusSum]
  unfold gAfterC
  change (sumOver L (fun z => sumOver _ (fun p => _*gram3 L (raise3 (coord z) (col2 half x y p)) F)))=_
  simp only [gram,Lean.Grind.Ring.mul_neg,minusSum]; rfl
private theorem swapL {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R)
    (Z : Word n→ Basis n→ Basis n→ Basis n→ ComplexScalar R) (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (b : Basis n × Basis n) :
    linkAfterSingle half x y Z F b= -linkAfterSingle half y x Z F b := by
  unfold linkAfterSingle
  simp only [doubleCutSkew half (fun a => ComplexScalar.star (x a)) (fun a => ComplexScalar.star (y a)),Lean.Grind.Ring.neg_mul,minusSum]
private theorem readoutResidual {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (alt : Alt3 F)
    (yn : ∀a b,lower3 (qubitIndices n) y F a b=0) (p : Word n) :
    gram3 (qubitIndices n) (singleCol half x y p) F=gram3 (qubitIndices n) (col1 half x p) F := by
  unfold singleCol
  rw [PhysicalTwoHoleOccupancy.subtractLeft,PhysicalTwoHoleOccupancy.creationAdjointLeft _ _ _ _ alt,PhysicalTwoHoleOccupancy.zeroGramRight _ yn]
  grind only
theorem physicalAdjointIntertwinings {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (alt : Alt3 F)
    (xn : ∀a b,lower3 (qubitIndices n) x F a b=0) (yn : ∀a b,lower3 (qubitIndices n) y F a b=0)
    (b : Basis n × Basis n) :
    gAfterC half x y x F b=linkAfterSingle half x y (singleCol half x y) F b ∧
    gAfterC half x y y F b=linkAfterSingle half x y (singleCol half y x) F b := by
  have xh := rawGramTransport half unit x y F b
  have yh := rawGramTransport half unit y x F b
  constructor
  · simpa only [linkAfterSingle,readoutResidual half x y F alt yn] using xh
  · rw [swapG half x y y,swapL half x y,yh]
    simp only [linkAfterSingle,readoutResidual half y x F alt xn]
end RankSeven.PhysicalTwoHoleAdjointTransport
end
section
namespace RankSeven.PhysicalOmittedPair
open Lean.Grind Pauli ExteriorCuts HyperplaneInduction ComplexScalar PhysicalWedges
open GenericExteriorKernel (supportedPair)
open PhysicalCompressionEffect (physicalEntries OrthonormalFrame)
open PhysicalExteriorCompression (wedgeRows physicalKernel inverseWeight)
open PackingDual (occupied)
variable {R : Type} [Lean.Grind.CommRing R]
def fiveLabels (a b : Fin 7) := (List.finRange 7).filter fun i => (i != a) && (i != b)
open ExteriorOccupation (Point points)
open ExteriorOperators (Form exteriorProduct annihilate create pairing site lowerCoeff toggle Mask)
open ExteriorPauliBase (Wedge qubitBits)
open ExteriorPauliBase (wedgeIndices)
open ExteriorPauliBase (maskIndex restrictFour)
open ExteriorDeterminantBridge (columnsOf baseRows)
end RankSeven.PhysicalOmittedPair
end
section
namespace RankSeven.FiveFaceTest
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel
open PhysicalCutCapacities (Triple triples columnCoef)
open PhysicalTwoHoleOccupancy (modeGram gram3 gram2 raise3 lower3 Alt3 Alt2 sum3 sum2)
open PhysicalTwoHoleAdjointTransport (col1 col2 singleCol coord)
variable {R I : Type} [Lean.Grind.CommRing R]
def pair (u v : I→ ComplexScalar R) (a b : I) := u a*v b-u b*v a
def dual (u : I→ ComplexScalar R) (a : I) := ComplexScalar.star (u a)
def triple (u v w : I→ ComplexScalar R) := raise3 (dual u) (pair v w)
def form (A : I→ Fin 7→ ComplexScalar R) (i : Fin 7) := fun a => A a i
theorem tripleAlternating (u v w : I→ ComplexScalar R) : Alt3 (triple u v w) := by
  constructor <;> intro a b c <;> simp only [triple,raise3,dual,ComplexScalar.star_star,pair] <;> grind only
private theorem starSub (a b : ComplexScalar R) : ComplexScalar.star (a-b)=ComplexScalar.star a-ComplexScalar.star b := by apply ComplexScalar.ext <;> simp <;> grind only
private theorem negativeSum {B : Type} (xs : List B) (F : B→ ComplexScalar R) : sumOver xs (fun i => -F i)= -sumOver xs F := by
  have e := sumOverMulLeft xs F (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at e; exact e.symm
private theorem realSum {B : Type} (xs : List B) (f : B → ComplexScalar R) :
    (sumOver xs f).re=sumOver xs (fun t => (f t).re) := by
  induction xs with
  | nil => rfl
  | cons a as ih => change (f a+sumOver as f).re=(f a).re+_; rw [re_add,ih]; rfl
theorem lowerVolume (L : List I) (t u v w : I→ ComplexScalar R) (a b : I) :
    lower3 L (dual t) (triple u v w) a b=
    modeGram L t u*pair v w a b-modeGram L t v*pair u w a b+modeGram L t w*pair u v a b := by
  unfold lower3
  have row (c : I) : dual t c*triple u v w a b c=
      (ComplexScalar.star (t c)*u c)*pair v w a b-(ComplexScalar.star (t c)*v c)*pair u w a b+(ComplexScalar.star (t c)*w c)*pair u v a b := by
    simp only [triple,dual,raise3,ComplexScalar.star_star,pair]; grind only
  rw [sumOverCongr L row]; simp only [sumOverAdd,Compression.sumOverSub,←sumOverMulRight,modeGram]
private theorem pairTest (L : List I) (u v : I→ ComplexScalar R) (F : I→ I→ ComplexScalar R) (skew : Alt2 F) :
    gram2 L (pair u v) F=2*sum2 L (fun a b => ComplexScalar.star (u a)*ComplexScalar.star (v b)*F a b) := by
  unfold gram2 sum2
  have row (a b) : ComplexScalar.star (pair u v a b)*F a b=ComplexScalar.star (u a)*ComplexScalar.star (v b)*F a b-ComplexScalar.star (u b)*ComplexScalar.star (v a)*F a b := by
    unfold pair; rw [starSub,ComplexScalar.star_mul,ComplexScalar.star_mul]; grind only
  simp only [row,Compression.sumOverSub]
  have s : sumOver L (fun a => sumOver L (fun b => ComplexScalar.star (u b)*ComplexScalar.star (v a)*F a b))=
      -sumOver L (fun a => sumOver L (fun b => ComplexScalar.star (u a)*ComplexScalar.star (v b)*F a b)) := by
    rw [sumOverSwap,←negativeSum]; apply sumOverCongr; intro a; rw [←negativeSum]; apply sumOverCongr; intro b
    rw [skew a b,Lean.Grind.Ring.mul_neg]
  rw [s]; grind only
theorem pairGram (L : List I) (u v w z : I→ ComplexScalar R) :
    gram2 L (pair u v) (pair w z)=2*(modeGram L u w*modeGram L v z-modeGram L u z*modeGram L v w) := by
  have h (a b) : pair w z b a= -pair w z a b := by unfold pair; grind only
  rw [pairTest L u v _ h]; unfold sum2
  have row (a b) : ComplexScalar.star (u a)*ComplexScalar.star (v b)*pair w z a b=
    (ComplexScalar.star (u a)*w a)*(ComplexScalar.star (v b)*z b)-(ComplexScalar.star (u a)*z a)*(ComplexScalar.star (v b)*w b) := by unfold pair; grind only
  simp only [row,Compression.sumOverSub,←sumOverMulLeft,←sumOverMulRight,modeGram]
theorem gramSwap3 (L : List I) (u v : I→ I→ I→ ComplexScalar R) : ComplexScalar.star (gram3 L u v)=gram3 L v u := by
  simp only [gram3,sum3,ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star]; apply sumOverCongr; intro a
  apply sumOverCongr; intro b; apply sumOverCongr; intro c; grind only
theorem gramSwap2 (L : List I) (u v : I→ I→ ComplexScalar R) : ComplexScalar.star (gram2 L u v)=gram2 L v u := by
  simp only [gram2,sum2,ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star]; apply sumOverCongr; intro a
  apply sumOverCongr; intro b; grind only
private theorem productSum {C U V : Type} [Lean.Grind.CommRing C] (xs : List U) (ys : List V) (F : U × V → C) :
    sumOver (productIndices xs ys) F=sumOver xs (fun i => sumOver ys (fun j => F (i,j))) := by
  unfold productIndices; rw [sumOverFlatMap]; apply sumOverCongr; intro i; simp [sumOver,List.map_map,Function.comp_def]
def volume (A : I→ Fin 7→ ComplexScalar R) := triple (form A 2) (form A 3) (form A 4)
theorem volumeLower {n} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) (i : Fin 7) (a b : Basis n) :
    lower3 (qubitIndices n) (dual (form A i)) (volume A) a b=
    (if i=2 then 1 else 0)*pair (form A 3) (form A 4) a b-
    (if i=3 then 1 else 0)*pair (form A 2) (form A 4) a b+
    (if i=4 then 1 else 0)*pair (form A 2) (form A 3) a b := by
  change lower3 _ _ (triple _ _ _) _ _=_; rw [lowerVolume]; simp only [modeGram,form]; rw [orth,orth,orth]
theorem volumeEnergy {n} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    sumOver (triples (qubitIndices n)) (fun u => normSq (volume A u.1.1 u.1.2 u.2))=6 := by
  let L := qubitIndices n
  let F := volume A
  have lower : lower3 L (dual (form A 2)) F=pair (form A 3) (form A 4) := by
    funext a b; rw [volumeLower _ orth]; simp only [Fin.reduceEq,ite_false,ite_true]; grind only
  have norm : gram3 L F F=6 := by
    change gram3 L (raise3 _ _) F=6
    have alt : Alt3 F := tripleAlternating _ _ _
    rw [PhysicalTwoHoleOccupancy.creationAdjointLeft L _ F _ alt,lower,pairGram]
    simp only [modeGram,form,L]; rw [orth,orth,orth,orth]; simp only [Fin.reduceEq,ite_false,ite_true]; grind only
  have qr := congrArg ComplexScalar.re norm
  change (gram3 L F F).re=(ofReal (6:R)).re at qr
  simp only [gram3,sum3,realSum,re_star_mul_self,re_ofReal] at qr
  simpa only [triples,productSum,F,L] using qr
private theorem gPerm {n} (half : R) (p : Word n) (u : Four (Basis n)) (q : ExteriorPauliBase.Permutation)
    (hq : q∈ExteriorPauliBase.permutations) (sign : ExteriorPauliBase.oddPermutation q=true) :
    WedgeSquareIntertwiner.wedgeSquareColumn half p (reorder u q)= -WedgeSquareIntertwiner.wedgeSquareColumn half p u := by
  unfold WedgeSquareIntertwiner.wedgeSquareColumn WedgeSquareIntertwiner.alternatingWord
  simp only [AlternatingTrace.alternatingRow _ q hq,FourCopySectors.coefficient,sign,ite_true,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]; grind only
theorem oneSkew {n} (half : R) (x : Basis n→ ComplexScalar R) (p : Word n) : Alt3 (col1 half x p) := by
  have s (a b c t : Basis n) : WedgeSquareIntertwiner.wedgeSquareColumn half p ((b,a),(c,t))= -WedgeSquareIntertwiner.wedgeSquareColumn half p ((a,b),(c,t)) :=
    gPerm half p ((a,b),(c,t)) ((1,0),(2,3)) (by decide) (by decide)
  have t (a b c d : Basis n) : WedgeSquareIntertwiner.wedgeSquareColumn half p ((a,c),(b,d))= -WedgeSquareIntertwiner.wedgeSquareColumn half p ((a,b),(c,d)) :=
    gPerm half p ((a,b),(c,d)) ((0,2),(1,3)) (by decide) (by decide)
  constructor
  · intro a b c; unfold col1 PhysicalTwoHoleAdjointTransport.columnCut PhysicalUniformOccupation.oneHole PhysicalCutCapacities.extend
    rw [sumOverCongr _ (g:=fun d => -(x d*WedgeSquareIntertwiner.wedgeSquareColumn half p ((a,b),(c,d)))) (by intro d; rw [s]; exact Lean.Grind.Ring.mul_neg _ _),negativeSum]
  · intro a b c; unfold col1 PhysicalTwoHoleAdjointTransport.columnCut PhysicalUniformOccupation.oneHole PhysicalCutCapacities.extend
    rw [sumOverCongr _ (g:=fun d => -(x d*WedgeSquareIntertwiner.wedgeSquareColumn half p ((a,b),(c,d)))) (by intro d; rw [t]; exact Lean.Grind.Ring.mul_neg _ _),negativeSum]
theorem twoSkew {n} (half : R) (x y : Basis n→ ComplexScalar R) (p : Word n) : Alt2 (col2 half x y p) := by
  intro a b; change sumOver _ (fun t => y t* col1 half x p b a t)=_
  change sumOver _ (fun t => y t*col1 half x p b a t)= -sumOver _ (fun t => y t*col1 half x p a b t)
  rw [←negativeSum]; apply sumOverCongr; intro t; rw [(oneSkew half x p).1 a b t,Lean.Grind.Ring.mul_neg]
theorem twoExtract {n} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) (a b c d : Fin 7) (p : Word n) :
    gram2 (qubitIndices n) (pair (form A a) (form A b)) (col2 half (dual (form A d)) (dual (form A c)) p)=
    2*columnCoef half A ((a,b),(c,d)) p := by
  rw [pairTest _ _ _ _ (twoSkew _ _ _ _)]; apply congrArg (fun z : ComplexScalar R => 2*z)
  change sum2 _ (fun i j => ComplexScalar.star (A i a)*ComplexScalar.star (A j b)*(sumOver (qubitIndices n) (fun k => ComplexScalar.star (A k c)*sumOver _ (fun l => ComplexScalar.star (A l d)*WedgeSquareIntertwiner.wedgeSquareColumn half p ((i,j),(k,l))))))=
    sumOver (fourIndices (qubitIndices n)) (fun u => ComplexScalar.star (tensorFour A u ((a,b),(c,d)))*WedgeSquareIntertwiner.wedgeSquareColumn half p u)
  unfold sum2 fourIndices; simp only [productSum,sumOverMulLeft]
  apply sumOverCongr; intro i; apply sumOverCongr; intro j; apply sumOverCongr; intro k; apply sumOverCongr; intro l
  unfold tensorFour tensor; simp only [ComplexScalar.star_mul]; grind only
theorem oneExtract {n} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) (a b c d : Fin 7) (p : Word n) :
    gram3 (qubitIndices n) (triple (form A c) (form A a) (form A b)) (col1 half (dual (form A d)) p)=
    6*columnCoef half A ((a,b),(c,d)) p := by
  change gram3 _ (raise3 _ _) _=_
  rw [PhysicalTwoHoleOccupancy.creationAdjointLeft _ _ _ _ (oneSkew _ _ _)]
  change 3*gram2 _ _ (col2 half (dual (form A d)) (dual (form A c)) p)=_
  rw [twoExtract]; grind only
end RankSeven.FiveFaceTest
end
section
namespace RankSeven.FiveFaceCapacity
open Lean.Grind Pauli ComplexScalar GenericExteriorKernel FiveFaceTest
open PhysicalCutCapacities (Triple triples columnCoef)
open PhysicalTwoHoleOccupancy (gram3 gram2 raise3 lower3 modeGram Alt3)
open PhysicalTwoHoleAdjointTransport (col1 col2 singleCol coord)
variable {R I : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
private theorem minusSum (xs : List I) (f : I → ComplexScalar R) : sumOver xs (fun i => -f i)= -sumOver xs f := by
  have z := sumOverMulLeft xs f (-1); simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul] at z; exact z.symm
private theorem gramMinus (L : List I) (E G : I→ I→ ComplexScalar R) :
    gram2 L E (fun a b => -G a b)= -gram2 L E G := by
  simp only [gram2,PhysicalTwoHoleOccupancy.sum2,Lean.Grind.Ring.mul_neg,minusSum]
private theorem squareSix (z : ComplexScalar R) : normSq (6*z)=36*normSq z := by
  change normSq (ofReal 6*z)=_; rw [normSq_mul,normSq_ofReal]; grind only
private theorem signSquare (z : ComplexScalar R) : normSq (-z)=normSq z := by simp [normSq]; grind only
private theorem singletonNorm {n} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) (i j : Fin 7)
    (empty : ∀a b,lower3 (qubitIndices n) (dual (form A j)) (volume A) a b=0) (p : Word n) :
    normSq (gram3 (qubitIndices n) (singleCol half (dual (form A i)) (dual (form A j)) p) (volume A))=
    36*normSq (columnCoef half A ((3,4),(2,i)) p) := by
  let L := qubitIndices n
  let F := volume A
  have alt : Alt3 F := tripleAlternating _ _ _
  unfold singleCol; rw [PhysicalTwoHoleOccupancy.subtractLeft,
    PhysicalTwoHoleOccupancy.creationAdjointLeft _ _ _ _ alt,PhysicalTwoHoleOccupancy.zeroGramRight L empty]
  rw [show ∀ z : ComplexScalar R,z-3*0=z from fun z => by grind only,←gramSwap3,normSq_star]
  change normSq (gram3 L (triple (form A 2) (form A 3) (form A 4)) (col1 half (dual (form A i)) p))=_
  rw [oneExtract,squareSix]
def choosing (j : Fin 3) : Fin 7 := ⟨j.val+2,by omega⟩
def others (j : Fin 3) : Fin 7×Fin 7 := [(3,4),(2,4),(2,3)].getD j.val (0,0)
private theorem threeCases (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by revert j; decide
private theorem doubleNorm {n} (half : R) (A : Basis n→ Fin 7→ ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (p : Word n) (j : Fin 3) :
    normSq (gram3 (qubitIndices n) (raise3 (dual (form A (choosing j))) (col2 half (dual (form A 0)) (dual (form A 1)) p)) (volume A))=
    36*normSq (columnCoef half A (others j,(1,0)) p) := by
  let L := qubitIndices n
  let F := volume A
  let E := col2 half (dual (form A 0)) (dual (form A 1)) p
  have alt : Alt3 F := tripleAlternating _ _ _
  have vals (j : Fin 3) : lower3 L (dual (form A (choosing j))) F=(fun a b => if j=1 then -(pair (form A (others j).1) (form A (others j).2) a b) else pair (form A (others j).1) (form A (others j).2) a b) := by
    funext a b; rw [volumeLower _ orth]; rcases threeCases j with rfl|rfl|rfl <;>
      simp only [show choosing 0=2 from rfl,show choosing 1=3 from rfl,show choosing 2=4 from rfl,
        show others 0=(3,4) from rfl,show others 1=(2,4) from rfl,show others 2=(2,3) from rfl,
        Fin.reduceEq,ite_true,ite_false] <;> grind only
  rw [PhysicalTwoHoleOccupancy.creationAdjointLeft _ _ _ _ alt,vals j]
  have value : gram2 L E (pair (form A (others j).1) (form A (others j).2))= ComplexScalar.star (2*columnCoef half A (others j,(1,0)) p) := by
    rw [←gramSwap2,twoExtract]
  have three : ComplexScalar.star (2:ComplexScalar R)=2 := ComplexScalar.star_ofReal (2:R)
  by_cases h : j=1
  · simp only [if_pos h,gramMinus,Lean.Grind.Ring.mul_neg,signSquare]; rw [value,ComplexScalar.star_mul,three]
    rw [show ∀z : ComplexScalar R,3*(2*z)=6*z from fun _ => by grind only,squareSix,normSq_star]
  · simp only [if_neg h]; rw [value,ComplexScalar.star_mul,three]
    rw [show ∀z : ComplexScalar R,3*(2*z)=6*z from fun _ => by grind only,squareSix,normSq_star]
private theorem coordLower {n} (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (z a b) :
    lower3 (qubitIndices n) (coord z) F a b=F a b z := by
  unfold lower3
  rw [←ExteriorPauliBase.sumOnIndex (qubitIndices n) z (F a b) (HyperplaneIncidence.normalsNodup n) (qubitIndicesComplete _)]
  apply sumOverCongr; intro t; unfold coord; by_cases h : z=t <;> simp [h,Ne.symm,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul] <;> grind
theorem canonicalCombination {n} (h : Basis n→ ComplexScalar R) (E : Basis n→ Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (alt : Alt3 F) :
    gram3 (qubitIndices n) (raise3 h E) F=sumOver (qubitIndices n) (fun z => h z*gram3 (qubitIndices n) (raise3 (coord z) E) F) := by
  let L := qubitIndices n
  simp only [PhysicalTwoHoleOccupancy.creationAdjointLeft _ _ _ _ alt]
  have ce (z : Basis n) : lower3 (qubitIndices n) (coord z) F=(fun a b => F a b z) := by funext a b; exact coordLower F z a b
  simp only [ce]; unfold gram2 PhysicalTwoHoleOccupancy.sum2 lower3; simp only [sumOverMulLeft]
  conv => rhs; rw [sumOverSwap]; arg 2; intro a; rw [sumOverSwap]
  apply sumOverCongr; intro a; apply sumOverCongr; intro b; apply sumOverCongr; intro t; grind only
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem freeBessel {n} (A : Basis n→ Fin 7→ ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (E : Basis n→ Basis n→ ComplexScalar R) (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (alt : Alt3 F) :
    sumOver (List.finRange 3) (fun j => normSq (gram3 (qubitIndices n) (raise3 (dual (form A (choosing j))) E) F))≤
    sumOver (qubitIndices n) (fun z => normSq (gram3 (qubitIndices n) (raise3 (coord z) E) F)) := by
  let L := qubitIndices n
  let B := fun t j => A t (choosing j)
  have sep : ∀(i j : Fin 3),choosing i=choosing j→ i=j := by decide
  have or (i j) : sumOver L (fun t => ComplexScalar.star (B t i)*B t j)=if i=j then 1 else 0 := by
    change sumOver L (fun t => ComplexScalar.star (A t (choosing i))*A t (choosing j))=_
    rw [orth]; by_cases e : i=j
    · subst j; simp
    · rw [if_neg (fun z => e (sep _ _ z)),if_neg e]
  have bound := PhysicalCutCapacities.frameBessel (List.finRange 3) L (List.nodup_finRange 3) (fun _ => List.mem_finRange _) B or
    (fun z => gram3 L (raise3 (coord z) E) F)
  simp only [canonicalCombination (dual _) E F alt]; exact bound
def TwoHoleUpper (half : R) (n : Nat) : Prop := ∀(x y : Basis n→ ComplexScalar R),
  modeGram (qubitIndices n) x x=1 → modeGram (qubitIndices n) y y=1 → modeGram (qubitIndices n) x y=0 →
  ∀F : Basis n→ Basis n→ Basis n→ ComplexScalar R,Alt3 F →
  (∀a b,lower3 (qubitIndices n) x F a b=0) → (∀a b,lower3 (qubitIndices n) y F a b=0) →
  sumOver (MixedDefect.oddWords n) (fun p => normSq (gram3 (qubitIndices n) (singleCol half x y p) F))+
  sumOver (MixedDefect.oddWords n) (fun p => normSq (gram3 (qubitIndices n) (singleCol half y x p) F))+
  sumOver (qubitIndices n) (fun i => sumOver (MixedDefect.oddWords n) (fun p => normSq
    (gram3 (qubitIndices n) (raise3 (PhysicalC2Projected.free x y i) (col2 half x y p)) F)))≤
  36*half^n*sumOver (triples (qubitIndices n)) (fun u => normSq (F u.1.1 u.1.2 u.2))
def faces : List (Four (Fin 7)) := [((3,4),(2,0)),((3,4),(2,1)),((3,4),(1,0)),((2,4),(1,0)),((2,3),(1,0))]
private theorem sumLe {J} (js : List J) (f g : J→ R) (h : ∀i,f i≤ g i) : sumOver js f≤ sumOver js g := by
  induction js with
  | nil => exact Std.le_refl _
  | cons i js ih => change f i+sumOver js f≤ g i+sumOver js g; have hi := h i; grind only
theorem fiveFaceBound {n} (half : R) (joint : TwoHoleUpper half n) (A : Basis n→ Fin 7→ ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    sumOver faces (PhysicalCutCapacities.rowMass half A)≤6*half^n := by
  let L := qubitIndices n
  let P := MixedDefect.oddWords n
  let x := dual (form A 0)
  let y := dual (form A 1)
  let F := volume A
  have gram (i j : Fin 7) : modeGram L (dual (form A i)) (dual (form A j))=if j=i then 1 else 0 := by
    unfold modeGram dual form; simp only [ComplexScalar.star_star]; rw [←orth j i]
    apply sumOverCongr; intro t; exact Lean.Grind.CommSemiring.mul_comm _ _
  have hx : modeGram L x x=1 := gram 0 0
  have hy : modeGram L y y=1 := gram 1 1
  have xy : modeGram L x y=0 := gram 0 1
  have alt : Alt3 F := tripleAlternating _ _ _
  have xn (a b) : lower3 L x F a b=0 := by rw [volumeLower A orth]; simp only [Fin.reduceEq,ite_false]; grind only
  have yn (a b) : lower3 L y F a b=0 := by rw [volumeLower A orth]; simp only [Fin.reduceEq,ite_false]; grind only
  have mass := joint x y hx hy xy F alt xn yn
  rw [volumeEnergy _ orth] at mass
  have rX (p) : normSq (gram3 L (singleCol half x y p) F)=36*normSq (columnCoef half A ((3,4),(2,0)) p) := singletonNorm half A 0 1 yn p
  have rY (p) : normSq (gram3 L (singleCol half y x p) F)=36*normSq (columnCoef half A ((3,4),(2,1)) p) := singletonNorm half A 1 0 xn p
  have rF (i p) : gram3 L (raise3 (PhysicalC2Projected.free x y i) (col2 half x y p)) F=gram3 L (raise3 (coord i) (col2 half x y p)) F :=
    PhysicalC2Canonical.readoutFreeEqualsCoordinate L x y i _ F alt xn yn
  unfold L at rX rY rF
  simp only [rX,rY,rF,←sumOverMulLeft] at mass
  let N (a : Four (Fin 7)) := PhysicalCutCapacities.rowMass half A a
  let M (i : Basis n) (p : Word n) := normSq (gram3 L (raise3 (coord i) (col2 half x y p)) F)
  have sub (p : Word n) : sumOver (List.finRange 3) (fun j => 36*normSq (columnCoef half A (others j,(1,0)) p))≤ sumOver L (fun i => M i p) := by
    simpa only [x,y,F,doubleNorm half A orth] using freeBessel A orth (col2 half x y p) F alt
  have total := sumLe P _ _ sub
  rw [sumOverSwap,sumOverSwap P L] at total
  conv at total => lhs; arg 2; intro j; rw [←sumOverMulLeft]
  change sumOver (List.finRange 3) (fun j => 36*N (others j,(1,0)))≤ sumOver L (fun i => sumOver P (M i)) at total
  change 36*N ((3,4),(2,0))+36*N ((3,4),(2,1))+sumOver L (fun i => sumOver P (M i))≤36*half^n*6 at mass
  change 36*N ((3,4),(1,0))+(36*N ((2,4),(1,0))+(36*N ((2,3),(1,0))+0))≤_ at total
  change N ((3,4),(2,0))+(N ((3,4),(2,1))+(N ((3,4),(1,0))+(N ((2,4),(1,0))+(N ((2,3),(1,0))+0))))≤_
  grind only
def relabel (a b : Fin 7) (i : Fin 7) := (PhysicalOmittedPair.fiveLabels a b++[a,b]).getD i.val 0
def faceSort : ExteriorPauliBase.Permutation := ((3,2),(0,1))
def sorted (a b : Fin 7) (u : Four (Fin 7)) := reorder (PhysicalWedges.mapFourSites (relabel a b) u) faceSort
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem supportTable : ∀a b : Fin 7,a< b →
    (∀i j,relabel a b i=relabel a b j→ i=j) ∧
    (faces.map (sorted a b)).Perm ((ExteriorCuts.wedges.filter (PackingDual.Row.omitPair a b).covers).map FrameExteriorSector.sourceTuple) := by decide
private theorem permSum {S B : Type} [Lean.Grind.CommRing S] {xs ys : List B} (h : xs.Perm ys) (f : B→ S) :
    sumOver xs f=sumOver ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind only
  | trans _ _ h1 h2 => exact h1.trans h2
private theorem filterSum {S B : Type} [Lean.Grind.CommRing S] (xs : List B) (sel : B→ Bool) (f : B→ S) :
    sumOver (xs.filter sel) f=sumOver xs (fun x => if sel x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.filter_cons]; cases h : sel a <;> simp [h,sumOver] at ih ⊢ <;> grind only
theorem omittedPairOfTwoHole (half : R) (unit : 2*half=1) (k : Nat) (joint : TwoHoleUpper half (k+3))
    (A : Basis (k+3)→ Fin 7→ ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (a b : Fin 7) (ab : a< b) :
    PackingDual.rowMass (fun w => (PhysicalCompressionEffect.physicalEntries half unit k A).realPart w w) (.omitPair a b)≤1 := by
  let p := relabel a b
  let B := fun t i => A t (p i)
  obtain ⟨inj,enumeration⟩ := supportTable a b ab
  have orthB : PhysicalCompressionEffect.OrthonormalFrame B := by
    intro i j; change sumOver _ (fun t => ComplexScalar.star (A t (p i))*A t (p j))=_
    rw [orth]; by_cases e : i=j
    · subst j; simp
    · rw [if_neg (fun h => e (inj i j h)),if_neg e]
  let f := fun w => (PhysicalCompressionEffect.physicalEntries half unit k A).realPart w w
  let ws := ExteriorCuts.wedges.filter (PackingDual.Row.omitPair a b).covers
  let q := 4*half^(k+3)
  let M := fun u => 2*PhysicalCutCapacities.rowMass half A u
  have sortedMass (u : Four (Fin 7)) : M (sorted a b u)=2*PhysicalCutCapacities.rowMass half B u := by
    exact PhysicalCutCapacities.massReorder half unit A (PhysicalWedges.mapFourSites p u) faceSort (by decide)
  have weightMass (w : ExteriorCuts.Wedge7) : M (FrameExteriorSector.sourceTuple w)=(3*q)*f w :=
    PhysicalCutCapacities.coordinateMass half unit k A w
  have eq := permSum enumeration M
  have mapS {U V : Type} (xs : List U) (g : V→ R) (s : U→ V) :
      sumOver (xs.map s) g=sumOver xs (fun i => g (s i)) := by simp [sumOver,List.map_map,Function.comp_def]
  change sumOver (faces.map (sorted a b)) M=sumOver (ws.map FrameExteriorSector.sourceTuple) M at eq
  rw [mapS,mapS,sumOverCongr faces sortedMass,sumOverCongr ws weightMass,←sumOverMulLeft,←sumOverMulLeft] at eq
  have bound := fiveFaceBound half joint B orthB
  have posHalf (m : Nat) : 0< half^m := by
    induction m with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_lt_one
    | succ m ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_pos ih (by grind only)
  have pos : 0<3*q := Lean.Grind.OrderedRing.mul_pos (by grind only) (Lean.Grind.OrderedRing.mul_pos (by grind only) (posHalf _))
  change sumOver ExteriorCuts.wedges (fun w => if (PackingDual.Row.omitPair a b).covers w then f w else 0)≤1
  rw [←filterSum]; change sumOver ws f≤1
  by_cases h : sumOver ws f≤1
  · exact h
  · have bad := Lean.Grind.OrderedRing.mul_pos pos (show 0< sumOver ws f-1 by grind only)
    change 2*sumOver faces (PhysicalCutCapacities.rowMass half B)=(3*(4*half^(k+3)))*sumOver ws f at eq
    change 0<(3*(4*half^(k+3)))*(sumOver ws f-1) at bad
    grind only
end Order
end RankSeven.FiveFaceCapacity
end

section
namespace RankSeven.PhysicalWaveReproduction
open Lean.Grind Pauli GenericExteriorKernel HyperplaneIncidence
open ExteriorPauliBase (permutations oddPermutation)
open PhysicalHopping (PlaneField)
open PhysicalUniformOccupation (wave)
open WedgeSquareIntertwiner (wedgeSquareColumn)
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
variable {R C : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing C]
private theorem sumMem {I : Type} (xs : List I) {f g : I→ C} (h : ∀i∈xs,f i=g i) :
    sumOver xs f=sumOver xs g := by unfold sumOver; rw [List.map_congr_left h]
private theorem permSum {I : Type} {xs ys : List I} (p : xs.Perm ys) (f : I→ C) : sumOver xs f=sumOver ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumOver,List.map_cons,List.sum_cons]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
private theorem sum0 {I : Type} (xs : List I) : sumOver xs (fun _ => (0:C))=0 := by
  induction xs with | nil => rfl | cons a xs ih => change 0+sumOver xs _=0; rw [ih]; grind only
private theorem xcomm {n : Nat} (a b : Basis n) : xorBasis n a b=xorBasis n b a := by
  induction n with | zero => rfl | succ n ih => simp only [xorBasis,Bool.xor_comm a.1 b.1,ih a.2 b.2]; rfl
private theorem transInj {n : Nat} {a b : Basis n} {u : Four (Basis n)} (h : PlaneOrientation.translate a u=PlaneOrientation.translate b u) : a=b := by
  have e := congrArg (fun q : Four (Basis n) => xorBasis n u.1.1 q.1.1) h
  change xorBasis n u.1.1 (xorBasis n a u.1.1)=xorBasis n u.1.1 (xorBasis n b u.1.1) at e
  rw [xcomm a u.1.1,xcomm b u.1.1,xorCancelLeft,xorCancelLeft] at e; exact e
private theorem tabTranslate {n : Nat} (d : Basis n) (u : Four (Basis n)) (j : Fin 4) :
    position (PlaneOrientation.translate d u) j=xorBasis n d (position u j) := by
  have cases4 : ∀j : Fin 4,j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases cases4 j with rfl|rfl|rfl|rfl <;> rfl
private theorem allowedImage {n : Nat} (u v : Four (Basis n)) (hp : parity u=zero n) :
    allowedTwirlEntry n u v=true ↔ ∃d,PlaneOrientation.translate d u=v := by
  rw [allowed_iff_translation,and_iff_right hp]
  constructor
  · rintro ⟨d,h⟩; exact ⟨d,PhysicalWedges.fourExt (fun j => (tabTranslate d u j).trans (h j).symm)⟩
  · rintro ⟨d,rfl⟩; exact ⟨d,tabTranslate d u⟩
private theorem projectorScalar (h : C) (hh : 2*h=1) (n : Nat) : ((qubitIndices n).length:C)*h^n=1 := by
  rw [qubitIndicesLength]
  induction n with
  | zero => simp only [Lean.Grind.Semiring.natCast_one,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  | succ n ih =>
    rw [Nat.pow_succ,Lean.Grind.Semiring.natCast_mul,Lean.Grind.Semiring.pow_succ]
    have two : ((2:Nat):C)=2 := by change ((1+1:Nat):C)=2; rw [Lean.Grind.Semiring.natCast_succ,Lean.Grind.Semiring.natCast_one]; grind only
    rw [two]; calc
      _ = (((2^n : Nat):C)*h^n)*(2*h) := by grind only
      _ = 1 := by rw [ih,hh,Lean.Grind.Semiring.one_mul]
private theorem constantSum {I : Type} (xs : List I) (c : C) : sumOver xs (fun _ => c)=(xs.length:C)*c := by
  induction xs with
  | nil => change 0=((0:Nat):C)*c; rw [Lean.Grind.Semiring.natCast_zero]; grind only
  | cons a xs ih =>
    change c+sumOver xs _=((xs.length+1:Nat):C)*c
    rw [ih,Lean.Grind.Semiring.natCast_succ]; grind only
theorem translationProjection {n : Nat} (h : C) (hh : 2*h=1) {f : Four (Basis n)→ C} (hf : PlaneField f) (u : Four (Basis n)) :
    sumOver (fourIndices (qubitIndices n)) (fun v => if allowedTwirlEntry n u v then h^n*f v else 0)=f u := by
  let L := qubitIndices n
  let Q := fourIndices L
  by_cases hp : parity u=zero n
  · have each (v : Four (Basis n)) :
        (if allowedTwirlEntry n u v then h^n*f v else 0)=sumOver L (fun d => if PlaneOrientation.translate d u=v then h^n*f v else 0) := by
      by_cases act : allowedTwirlEntry n u v=true
      · obtain ⟨d,hd⟩ := (allowedImage u v hp).mp act
        rw [if_pos act]
        have ind (t : Basis n) : (if PlaneOrientation.translate t u=v then h^n*f v else 0)=(if d=t then h^n*f v else 0) := by
          by_cases eq : d=t
          · subst t; rw [if_pos hd,if_pos rfl]
          · have ne : PlaneOrientation.translate t u≠v := fun e => eq (transInj (hd.trans e.symm))
            rw [if_neg ne,if_neg eq]
        rw [sumOverCongr L ind,ExteriorPauliBase.sumOnIndex L d (fun _ => h^n*f v) (normalsNodup _) (qubitIndicesComplete _)]
      · rw [if_neg act]
        have ind (t : Basis n) : (if PlaneOrientation.translate t u=v then h^n*f v else 0)=0 :=
          if_neg (fun e => act ((allowedImage u v hp).mpr ⟨t,e⟩))
        rw [sumOverCongr L ind,sum0]
    have two := HyperplaneInduction.pairsNodup L L (normalsNodup n) (normalsNodup n)
    have nd : Q.Nodup := HyperplaneInduction.pairsNodup _ _ two two
    have full (z : Four (Basis n)) : z∈Q := HyperplaneInduction.pairMember
        (HyperplaneInduction.pairMember (qubitIndicesComplete _) (qubitIndicesComplete _))
        (HyperplaneInduction.pairMember (qubitIndicesComplete _) (qubitIndicesComplete _))
    rw [sumOverCongr Q each,sumOverSwap]
    have collapse (d : Basis n) : sumOver Q (fun v => if PlaneOrientation.translate d u=v then h^n*f v else 0)=h^n*f u := by
      rw [ExteriorPauliBase.sumOnIndex Q _ (fun v => h^n*f v) nd (full _),hf.invariant]
    rw [sumOverCongr L collapse,constantSum,←Lean.Grind.Semiring.mul_assoc,projectorScalar h hh,Lean.Grind.Semiring.one_mul]
  · have zeroes (v : Four (Basis n)) : (if allowedTwirlEntry n u v then h^n*f v else 0)=0 :=
      if_neg (fun e => hp ((allowed_iff_translation u v).mp e).1)
    rw [sumOverCongr Q zeroes,sum0,hf.supported _ hp]
theorem exteriorReproduces {n : Nat} (i h : C) (hi : i^4=1) (hh : 2*h=1)
    {f : Four (Basis n)→ C} (hf : PlaneField f) (alt : ∀p∈permutations,∀u,f (reorder u p)=signed (oddPermutation p) (f u)) (u : Four (Basis n)) :
    sumOver (fourIndices (qubitIndices n)) (fun v => exteriorKernel i h u v*f v)=24*f u := by
  let L := qubitIndices n
  let Q := fourIndices L
  have closed := FourCopySectors.fullPermuted L (normalsNodup n) (fun j => qubitIndicesComplete j)
  simp only [kernel_as_signed_translations i h hi hh,sumOverMulRight]
  rw [sumOverSwap]
  have each (p : ExteriorPauliBase.Permutation) (hp : p∈permutations) :
      sumOver Q (fun v => (if allowedTwirlEntry n u (reorder v p) then signed (oddPermutation p) (h^n) else 0)*f v)=f u := by
    let g (v : Four (Basis n)) := if allowedTwirlEntry n u v then h^n*f v else 0
    have b (v : Four (Basis n)) : (if allowedTwirlEntry n u (reorder v p) then signed (oddPermutation p) (h^n) else 0)*f v=g (reorder v p) := by
      unfold g; rw [alt p hp]; cases e : allowedTwirlEntry n u (reorder v p) <;> cases z : oddPermutation p <;> simp [signed] <;> grind only
    rw [sumOverCongr Q b]
    have reindex := permSum (closed p hp) g
    have normalized := translationProjection h hh hf u
    exact (show sumOver Q (fun v => g (reorder v p))=sumOver Q g by simpa only [sumOver,List.map_map,Function.comp_def] using reindex).trans normalized
  rw [sumMem permutations each,constantSum]
  have size : permutations.length=24 := by decide
  rw [size]; congr 1
  repeat rw [Lean.Grind.Semiring.natCast_succ]
  rw [Lean.Grind.Semiring.natCast_zero]; grind only
open ComplexScalar
private theorem halfC (half : R) (unit : 2*half=1) : 2*ofReal half=(1:ComplexScalar R) := by
  change ofReal (2:R)*ofReal half=ofReal (1:R); apply ComplexScalar.ext <;> simp <;> grind only
def gramFour {n : Nat} (f g : Four (Basis n)→ ComplexScalar R) :=
  sumOver (fourIndices (qubitIndices n)) (fun v => ComplexScalar.star (f v)*g v)
theorem physicalWaveReproduction {n : Nat} (half : R) (unit : 2*half=1) {f : Four (Basis n)→ ComplexScalar R}
    (hf : PlaneField f) (alt : ∀p∈permutations,∀u,f (reorder u p)=signed (oddPermutation p) (f u)) (u : Four (Basis n)) :
    sumOver (MixedDefect.oddWords n) (fun p => wedgeSquareColumn half p u*gramFour (wedgeSquareColumn half p) f)=36*f u := by
  let Q := fourIndices (qubitIndices n)
  let P := MixedDefect.oddWords n
  let H (v : Four (Basis n)) := sumOver P (fun p => wedgeSquareColumn half p u*ComplexScalar.star (wedgeSquareColumn half p v))
  let K := exteriorKernel (imaginaryUnit (R:=R)) (ofReal half) (n:=n)
  have hh := halfC half unit
  have wh (v : Four (Basis n)) : H v=(3*ofReal half)*K u v := by
    have e := WedgeSquareIntertwiner.physicalWedgeSquareGram half unit u v
    change 2*H v=3*K u v at e
    have s := congrArg (fun c => ofReal half*c) e
    rw [←Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm (ofReal half) 2,hh,Lean.Grind.Semiring.one_mul] at s; rw [s]; grind only
  have exp : sumOver P (fun p => wedgeSquareColumn half p u*gramFour (wedgeSquareColumn half p) f)=
      sumOver Q (fun v => H v*f v) := by
    unfold gramFour H; simp only [sumOverMulLeft,sumOverMulRight]; rw [sumOverSwap]
    apply sumOverCongr; intro v; apply sumOverCongr; intro p; grind only
  rw [exp]; simp only [wh,Lean.Grind.Semiring.mul_assoc,←sumOverMulLeft]
  have raw : sumOver Q (fun v => K u v*f v)=24*f u := exteriorReproduces _ _ imaginaryUnit_fourth hh hf alt u
  rw [raw]; calc
    _ = (2*ofReal half)*(36*f u) := by grind only
    _ = _ := by rw [hh,Lean.Grind.Semiring.one_mul]
theorem columnAlternating {n : Nat} (half : R) (p : Word n) (s : ExteriorPauliBase.Permutation)
    (hs : s∈permutations) (u : Four (Basis n)) : wedgeSquareColumn half p (reorder u s)=
      signed (oddPermutation s) (wedgeSquareColumn (R:=R) half p u) := by
  unfold wedgeSquareColumn WedgeSquareIntertwiner.alternatingWord
  rw [AlternatingTrace.alternatingRow _ s hs]
  let z := WedgeSquareIntertwiner.alternatingWord (R:=R) p u
  change ofReal half^(n+2)*(Int.cast (R:=ComplexScalar R) (FourCopySectors.coefficient .antisymmetric s)*z)=signed (oddPermutation s) (ofReal half^(n+2)*z)
  unfold signed FourCopySectors.coefficient
  cases oddPermutation s <;> simp only [Bool.false_eq_true,ite_false,ite_true,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_neg,Lean.Grind.Semiring.one_mul] <;> grind only
theorem columnReproduction {n : Nat} (half : R) (unit : 2*half=1) (p : Word n) (u : Four (Basis n)) :
    sumOver (MixedDefect.oddWords n) (fun r => wedgeSquareColumn half r u*gramFour (wedgeSquareColumn half r) (wedgeSquareColumn half p))
      =36*wedgeSquareColumn (R:=R) half p u :=
  physicalWaveReproduction half unit (PhysicalHopping.pauliColumnField half p) (columnAlternating half p) u
end RankSeven.PhysicalWaveReproduction
end
section
namespace RankSeven.PhysicalTwoHoleExchange
open Lean.Grind Pauli ComplexScalar
open PhysicalTwoHoleOccupancy
open PhysicalUniformOccupation (wave)
open PhysicalHopping (PlaneField)
variable {R : Type} [Lean.Grind.CommRing R]
def conjugate {I : Type} (x : I→ ComplexScalar R) (a : I) := ComplexScalar.star (x a)
private theorem productSum {I J C : Type} [Lean.Grind.CommRing C] (xs : List I) (ys : List J) (h : I×J→ C) :
    sumOver (productIndices xs ys) h=sumOver xs (fun a => sumOver ys (fun b => h (a,b))) := by
  rw [productIndices,sumOverFlatMap]; apply sumOverCongr; intro a; simp only [sumOver,List.map_map,Function.comp_def]
private theorem pairTerm {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (f : Word n→ ComplexScalar R) (a b : Basis n) :
    PhysicalHopping.contract (fun k => y k.1*x k.2) (wave half f) (a,b) = twoOccupied half x y f a b := by
  unfold PhysicalHopping.contract PhysicalHopping.edges twoOccupied lower3 anchored PhysicalUniformOccupation.oneHole
  rw [productSum]; apply sumOverCongr; intro c; rw [sumOverMulLeft]; apply sumOverCongr; intro d
  have eq : wave half f ((c,d),(a,b))=wave half f ((a,b),(c,d)) :=
    FiveFrameContractions.waveReorder half f ((a,b),(c,d)) ((2,3),(0,1)) (by decide)
  change y c*x d*wave half f ((c,d),(a,b))=y c*(x d*wave half f ((a,b),(c,d)))
  rw [eq]; grind only
theorem physicalPairGram {n : Nat} (half : R) (x y h k : Basis n→ ComplexScalar R) (f g : Word n→ ComplexScalar R) :
    gram2 (qubitIndices n) (twoOccupied half x y f) (twoOccupied half h k g)=
    gram2 (qubitIndices n) (twoOccupied half (conjugate h) (conjugate k) f)
      (twoOccupied half (conjugate x) (conjugate y) g) := by
  have field (c : Word n→ ComplexScalar R) : PlaneField (wave half c) :=
    PhysicalHopping.fieldCombination _ _ _ (fun p _ => PhysicalHopping.pauliColumnField half p)
  have eq := PhysicalHopping.complexPairExchange (field f) (field g) (fun p => y p.1*x p.2) (fun p => k p.1*h p.2)
  simp only [PhysicalHopping.pairing,PhysicalHopping.edges,productSum,gram2,sum2] at eq ⊢
  have ct (x y : Basis n→ ComplexScalar R) (k : Word n→ ComplexScalar R) (a b : Basis n) :
      PhysicalHopping.contract (fun p => ComplexScalar.star (y p.1*x p.2)) (wave half k) (a,b)=twoOccupied half (conjugate x) (conjugate y) k a b := by
    simp only [ComplexScalar.star_mul]; exact pairTerm half (conjugate x) (conjugate y) k a b
  simpa only [ct,pairTerm] using eq
theorem doubleGramConjugate {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (f g : Word n→ ComplexScalar R) :
    gram2 (qubitIndices n) (twoOccupied half (conjugate x) (conjugate y) f) (twoOccupied half (conjugate x) (conjugate y) g)=
    gram2 (qubitIndices n) (twoOccupied half x y f) (twoOccupied half x y g) := (physicalPairGram half x y x y f g).symm
private theorem gramZero3 {n : Nat} (half : R) (x y r : Basis n→ ComplexScalar R)
    (rh : modeGram (qubitIndices n) r y=0) (f : Word n→ ComplexScalar R)
    (e : Basis n→ Basis n→ ComplexScalar R) (alt : Alt2 e)
    (null : ∀a,lower2 (qubitIndices n) y e a=0) :
    gram3 (qubitIndices n) (oneOccupied half x y f) (raise3 r e)=
    3*gram2 (qubitIndices n) (twoOccupied half x r f) e := by
  let L := qubitIndices n
  have z (a b : Basis n) : lower3 L y (raise3 r e) a b=0 := by
    rw [lowerRaise,modeFlip,rh,null,null]; grind only
  change gram3 L (residual L y (anchored half x f)) (raise3 r e)=_
  rw [subtractLeft,creationAdjoint L r _ _ (anchoredAlternating _ _ _),creationAdjointLeft L y _ _ (raiseAlt r alt),zeroGramRight L z]
  change 3*gram2 L (twoOccupied half x r f) e-3*0=_; grind only
private theorem noX {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R) (g : Word n→ ComplexScalar R) (a : Basis n) :
    lower2 (qubitIndices n) x (twoOccupied half x y g) a=0 := by
  let L := qubitIndices n
  change sumOver L (fun b => x b*lower3 L y (anchored half x g) a b)=0
  have swap (b : Basis n) : lower3 L y (anchored half x g) a b= -lower3 L x (anchored half y g) a b := physicalTwoHoleSkew _ _ _ _ _ _
  simp only [swap,Lean.Grind.Ring.mul_neg]
  have z := lowerSquared half unit L x (anchored half y g) (anchoredAlternating _ _ _) a
  change sumOver L (fun b => -(x b*lower3 L x (anchored half y g) a b))=0
  have neg (xs : List (Basis n)) (v : Basis n→ ComplexScalar R) : sumOver xs (fun b => -v b)= -sumOver xs v := by
    induction xs with | nil => change 0= -0; grind only | cons b xs ih => change -v b+sumOver xs _= -(v b+sumOver xs _); rw [ih]; grind only
  rw [neg]; change -lower2 L x (lower3 L x (anchored half y g)) a=0; rw [z]; grind only
theorem physicalIntertwinings204 {n : Nat} (half : R) (unit : 2*half=1) (x y r : Basis n→ ComplexScalar R)
    (rx : modeGram (qubitIndices n) r x=0) (ry : modeGram (qubitIndices n) r y=0)
    (f g : Word n→ ComplexScalar R) :
    let L := qubitIndices n
    let C2 := raise3 r (twoOccupied half x y g)
    let link := twoOccupied half (conjugate x) (conjugate y) f
    gram3 L (oneOccupied half x y f) C2=3*gram2 L link (twoOccupied half (conjugate x) (conjugate r) g) ∧
    gram3 L (oneOccupied half y x f) C2=3*gram2 L link (twoOccupied half (conjugate y) (conjugate r) g) := by
  let L := qubitIndices n
  have alt := lowerAlt L y (anchoredAlternating half x g)
  constructor
  · rw [gramZero3 half x y r ry f (twoOccupied half x y g) alt (lowerSquared half unit L y _ (anchoredAlternating _ _ _)),
      physicalPairGram half x r x y f g]
  · rw [gramZero3 half y x r rx f (twoOccupied half x y g) alt (noX half unit x y g),
      physicalPairGram half y r x y f g]
end RankSeven.PhysicalTwoHoleExchange
end
section
namespace RankSeven.TwoHoleEigenInputs
open Lean.Grind Pauli ComplexScalar
open PhysicalTwoHoleOccupancy (gram3 gram2 raise3 lower3 modeGram Alt3 oneOccupied twoOccupied)
open PhysicalTwoHoleAdjointTransport (singleCol col1 col2)
open WedgeSquareIntertwiner (wedgeSquareColumn)
open PhysicalWaveReproduction (gramFour)
open PhysicalC2Projected (free)
variable {R I : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
noncomputable local instance {n} : DecidableEq (Word n) := Classical.typeDecidableEq _
def unitAt [DecidableEq I] (i j : I) : ComplexScalar R := if i=j then 1 else 0
theorem atomicWave {n} (half : R) (p : Word n) (hp : p∈MixedDefect.oddWords n) :
    PhysicalUniformOccupation.wave half (unitAt p)=wedgeSquareColumn half p := by
  funext u; unfold PhysicalUniformOccupation.wave
  refine (sumOverCongr _ (g:=fun j => if p=j then wedgeSquareColumn half j u else 0) (fun j => ?_)).trans
    (ExteriorPauliBase.sumOnIndex _ p _ (MixedDefect.oddWordsNodup n) hp)
  by_cases h : p=j <;> simp [unitAt,h,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul]
theorem atomicOne {n} (half : R) (x y : Basis n→ ComplexScalar R) (p : Word n) (hp : p∈MixedDefect.oddWords n) :
    oneOccupied half x y (unitAt p)=singleCol half x y p := by
  unfold oneOccupied PhysicalTwoHoleOccupancy.anchored; rw [atomicWave half p hp]; rfl
theorem atomicTwo {n} (half : R) (x y : Basis n→ ComplexScalar R) (p : Word n) (hp : p∈MixedDefect.oddWords n) :
    twoOccupied half x y (unitAt p)=col2 half x y p := by
  unfold twoOccupied PhysicalTwoHoleOccupancy.anchored; rw [atomicWave half p hp]; rfl
theorem gramWaveSwap {n} (f g : Four (Basis n)→ ComplexScalar R) :
    ComplexScalar.star (gramFour f g)=gramFour g f := by
  unfold gramFour; rw [ComplexExterior.starSumOver]; apply sumOverCongr; intro u; simp only [ComplexScalar.star_mul,ComplexScalar.star_star]; grind only
theorem covectorFlip (L : List I) (x y : I→ ComplexScalar R) (xy : modeGram L x y=0) : modeGram L y x=0 := by
  have eq : ComplexScalar.star (modeGram L x y)=modeGram L y x := by
    simp only [modeGram,ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star]; apply sumOverCongr; intro a; grind only
  rw [←eq,xy]; exact ComplexScalar.star_ofReal _
theorem projectedOrth {n} (x y : Basis n→ ComplexScalar R)
    (xx : modeGram (qubitIndices n) x x=1) (yy : modeGram (qubitIndices n) y y=1)
    (xy : modeGram (qubitIndices n) x y=0) (i : Basis n) :
    modeGram (qubitIndices n) (free x y i) x=0 ∧ modeGram (qubitIndices n) (free x y i) y=0 := by
  let L := qubitIndices n
  have one (u v : Basis n→ ComplexScalar R) (vv : modeGram L v v=1) (uv : modeGram L u v=0) :
      modeGram L (free u v i) v=0 := by
    have e := PhysicalC2Projected.freeOrthogonal L (HyperplaneIncidence.normalsNodup n) (@qubitIndicesComplete n) u v uv vv i
    unfold modeGram; rw [←e]; apply sumOverCongr; intro t; exact Lean.Grind.CommSemiring.mul_comm _ _
  have flip : free x y i=free y x i := by funext t; unfold free; grind only
  exact ⟨flip ▸ one y x xx (covectorFlip L x y xy),one x y yy xy⟩
theorem atomic209 {n} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (xx : modeGram (qubitIndices n) x x=1) (yy : modeGram (qubitIndices n) y y=1)
    (xy : modeGram (qubitIndices n) x y=0)
    (p q : Word n) (hp : p∈MixedDefect.oddWords n) (hq : q∈MixedDefect.oddWords n) :
    let L := qubitIndices n
    let target := (ofReal half)^n*gramFour (wedgeSquareColumn half p) (wedgeSquareColumn half q)-
      3*gram2 L (col2 half x y p) (col2 half x y q)
    gram3 L (singleCol half x y p) (singleCol half x y q)=target ∧
    gram3 L (singleCol half y x p) (singleCol half y x q)=target ∧
    gram3 L (singleCol half x y p) (singleCol half y x q)=0 ∧
    gram3 L (singleCol half y x p) (singleCol half x y q)=0 := by
  have a := PhysicalTwoHoleOccupancy.physicalOccupation209 half unit x y xx yy xy (unitAt p) (unitAt q)
  have b := PhysicalTwoHoleOccupancy.physicalOccupation209 half unit y x yy xx (covectorFlip _ _ _ xy) (unitAt p) (unitAt q)
  simp only [PhysicalTwoHoleOccupancy.waveGram,atomicWave _ _ hp,atomicWave _ _ hq,atomicOne _ _ _ _ hp,atomicOne _ _ _ _ hq,atomicTwo _ _ _ _ hp,atomicTwo _ _ _ _ hq] at a b
  exact ⟨a.1,a.2.1,a.2.2,b.2.2⟩
private theorem conjIs (x : I→ ComplexScalar R) : PhysicalTwoHoleExchange.conjugate x=(fun i => ComplexScalar.star (x i)) := rfl
theorem atomic204 {n} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (xx : modeGram (qubitIndices n) x x=1) (yy : modeGram (qubitIndices n) y y=1)
    (xy : modeGram (qubitIndices n) x y=0) (i : Basis n)
    (p q : Word n) (hp : p∈MixedDefect.oddWords n) (hq : q∈MixedDefect.oddWords n) :
    let L := qubitIndices n
    let r := free x y i
    let C2 := raise3 r (col2 half x y q)
    let link := col2 half (fun t => ComplexScalar.star (x t)) (fun t => ComplexScalar.star (y t)) p
    gram3 L (singleCol half x y p) C2=3*gram2 L link (col2 half (fun t => ComplexScalar.star (x t)) (fun t => ComplexScalar.star (r t)) q) ∧
    gram3 L (singleCol half y x p) C2=3*gram2 L link (col2 half (fun t => ComplexScalar.star (y t)) (fun t => ComplexScalar.star (r t)) q) := by
  obtain ⟨rx,ry⟩ := projectedOrth x y xx yy xy i
  have h := PhysicalTwoHoleExchange.physicalIntertwinings204 half unit x y _ rx ry (unitAt p) (unitAt q)
  simpa only [atomicOne _ _ _ _ hp,atomicTwo _ _ _ _ hp,atomicTwo _ _ _ _ hq,conjIs] using h
theorem conjugateLinkGram {n} (half : R) (x y : Basis n→ ComplexScalar R)
    (p q : Word n) (hp : p∈MixedDefect.oddWords n) (hq : q∈MixedDefect.oddWords n) :
    gram2 (qubitIndices n) (col2 half (fun t => ComplexScalar.star (x t)) (fun t => ComplexScalar.star (y t)) p)
      (col2 half (fun t => ComplexScalar.star (x t)) (fun t => ComplexScalar.star (y t)) q)=gram2 (qubitIndices n) (col2 half x y p) (col2 half x y q) := by
  have h := PhysicalTwoHoleExchange.doubleGramConjugate half x y (unitAt p) (unitAt q)
  simpa only [atomicTwo _ _ _ _ hp,atomicTwo _ _ _ _ hq,conjIs] using h
theorem residualReadout {n} (half : R) (x y : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (af : Alt3 F)
    (yn : ∀a b,lower3 (qubitIndices n) y F a b=0) (p : Word n) :
    gram3 (qubitIndices n) (singleCol half x y p) F=gram3 (qubitIndices n) (col1 half x p) F := by
  unfold singleCol; rw [PhysicalTwoHoleOccupancy.subtractLeft,
    PhysicalTwoHoleOccupancy.creationAdjointLeft _ _ _ _ af,PhysicalTwoHoleOccupancy.zeroGramRight _ yn]; grind only
private theorem reproduceOne {n} (half : R) (unit : 2*half=1) (x : Basis n→ ComplexScalar R) (p : Word n) (a b c : Basis n) :
    sumOver (MixedDefect.oddWords n) (fun q => gramFour (wedgeSquareColumn half q) (wedgeSquareColumn half p)*col1 half x q a b c)=36*col1 half x p a b c := by
  unfold col1 PhysicalTwoHoleAdjointTransport.columnCut PhysicalUniformOccupation.oneHole
  simp only [sumOverMulLeft]; rw [sumOverSwap]; apply sumOverCongr; intro t
  let w (q : Word n) := wedgeSquareColumn half q ((a,b),(c,t))
  let k (q : Word n) := gramFour (wedgeSquareColumn half q) (wedgeSquareColumn half p)
  have row (q) : k q*(x t*w q)=x t*(w q*k q) := by grind only
  change sumOver _ (fun q => k q*(x t*w q))=36*(x t*w p)
  rw [sumOverCongr _ row,←sumOverMulLeft]; have e := PhysicalWaveReproduction.columnReproduction half unit p ((a,b),(c,t))
  change sumOver _ (fun q => w q*k q)=36*w p at e; rw [e]; grind only
theorem reproduceReadout {n} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (af : Alt3 F) (yn : ∀a b,lower3 (qubitIndices n) y F a b=0) (p : Word n) :
    sumOver (MixedDefect.oddWords n) (fun q => gramFour (wedgeSquareColumn half p) (wedgeSquareColumn half q)*
      gram3 (qubitIndices n) (singleCol half x y q) F)=36*gram3 (qubitIndices n) (singleCol half x y p) F := by
  simp only [residualReadout half x y F af yn]; unfold gram3 PhysicalTwoHoleOccupancy.sum3
  simp only [sumOverMulLeft]; rw [sumOverSwap]; apply sumOverCongr; intro a; rw [sumOverSwap]; apply sumOverCongr; intro b; rw [sumOverSwap]; apply sumOverCongr; intro c
  let k (q : Word n) := gramFour (wedgeSquareColumn half q) (wedgeSquareColumn half p)
  let one (q : Word n) := col1 half x q a b c
  have eq (q) : gramFour (wedgeSquareColumn half p) (wedgeSquareColumn half q)*(ComplexScalar.star (one q)*F a b c)=
      ComplexScalar.star (k q*one q)*F a b c := by simp only [k,ComplexScalar.star_mul,gramWaveSwap]; grind only
  rw [sumOverCongr _ eq,←sumOverMulRight,←ComplexExterior.starSumOver]
  change ComplexScalar.star (sumOver _ (fun q => k q*one q))*F a b c=36*(ComplexScalar.star (one p)*F a b c)
  have e : sumOver _ (fun q => k q*one q)=36*one p := reproduceOne half unit x p a b c
  rw [e,ComplexScalar.star_mul,show ComplexScalar.star (36:ComplexScalar R)=36 from ComplexScalar.star_ofReal (36:R)]; grind only
end RankSeven.TwoHoleEigenInputs
end
section
namespace RankSeven.PhysicalProjectedTransport
open Lean.Grind Pauli ComplexScalar
open PhysicalTwoHoleOccupancy (gram3 gram2 Alt3 lower3 raise3)
open PhysicalTwoHoleAdjointTransport (coord col1 col2 singleCol doubleCut columnCut linkAfterSingle gAfterC)
open PhysicalC2Projected (free delta dot project)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {n : Nat} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
private theorem pick {n : Nat} (i : Basis n) (f : Basis n→ ComplexScalar R) :
    sumOver (qubitIndices n) (fun t => delta i t*f t)=f i := by
  rw [←ExteriorPauliBase.sumOnIndex _ i f (HyperplaneIncidence.normalsNodup _) (qubitIndicesComplete _)]
  apply sumOverCongr; intro t; unfold delta; split <;> grind only
private theorem deltaCoord {n : Nat} (i t : Basis n) : delta (R:=R) i t=coord i t := by
  by_cases e : i=t
  · subst t; simp [delta,coord]
  · simp [delta,coord,e,Ne.symm e]
private theorem zeroSum {I C : Type} [Lean.Grind.CommRing C] (ls : List I) : sumOver ls (fun _ => (0:C))=0 := by
  induction ls with | nil => rfl | cons x xs ih => change 0+sumOver xs _=0; rw [ih]; grind only
theorem lowerCanonical {n : Nat} (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (i a b : Basis n) :
    lower3 (qubitIndices n) (coord i) F a b=F a b i := by
  unfold lower3; rw [←pick i (F a b)]; apply sumOverCongr; intro t; rw [deltaCoord]
theorem lowerFree {n : Nat} (x y : Basis n→ ComplexScalar R) (F : Basis n→ Basis n→ Basis n→ ComplexScalar R)
    (xn : ∀a b,lower3 (qubitIndices n) x F a b=0) (yn : ∀a b,lower3 (qubitIndices n) y F a b=0) (i a b : Basis n) :
    lower3 (qubitIndices n) (free x y i) F a b=F a b i := by
  let L := qubitIndices n
  have term (t : Basis n) : free x y i t*F a b t = delta i t*F a b t -ComplexScalar.star (x i)*(x t*F a b t)-ComplexScalar.star (y i)*(y t*F a b t) := by unfold free; grind only
  unfold lower3; rw [sumOverCongr _ term,Compression.sumOverSub,Compression.sumOverSub,←sumOverMulLeft,←sumOverMulLeft,pick]
  change F a b i- ComplexScalar.star (x i)*lower3 L x F a b-ComplexScalar.star (y i)*lower3 L y F a b=F a b i
  rw [xn,yn]; grind only
def coordRead {n : Nat} (E : Basis n→ Basis n→ ComplexScalar R) (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (z : Basis n) :=
    gram3 (qubitIndices n) (raise3 (coord z) E) F
private theorem readCanonical {n : Nat} (E : Basis n→ Basis n→ ComplexScalar R) (F : Basis n→ Basis n→ Basis n→ ComplexScalar R)
    (af : Alt3 F) (z : Basis n) : coordRead E F z = 3*gram2 (qubitIndices n) E (fun a b => F a b z) := by
  rw [coordRead,PhysicalTwoHoleOccupancy.creationAdjointLeft _ _ _ _ af]
  rw [show lower3 (qubitIndices n) (coord z) F=(fun a b => F a b z) from funext (fun a => funext (lowerCanonical F z a))]
theorem readoutFreeEqualsCoordinate {n : Nat} (x y : Basis n→ ComplexScalar R) (E : Basis n→ Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (af : Alt3 F)
    (xn : ∀a b,lower3 (qubitIndices n) x F a b=0) (yn : ∀a b,lower3 (qubitIndices n) y F a b=0) (i : Basis n) :
    gram3 (qubitIndices n) (raise3 (free x y i) E) F=coordRead E F i := by
  rw [readCanonical E F af,PhysicalTwoHoleOccupancy.creationAdjointLeft _ _ _ _ af]
  rw [show lower3 (qubitIndices n) (free x y i) F=(fun a b => F a b i) from funext (fun a => funext (lowerFree x y F xn yn i a))]
private theorem readoutOrth {n : Nat} (x : Basis n→ ComplexScalar R) (E : Basis n→ Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (af : Alt3 F)
    (xn : ∀a b,lower3 (qubitIndices n) x F a b=0) : dot (qubitIndices n) x (coordRead E F)=0 := by
  let L := qubitIndices n
  have eq (z : Basis n) : x z*coordRead E F z=3*(x z*gram2 L E (fun a b => F a b z)) := by rw [readCanonical E F af]; grind only
  rw [dot,sumOverCongr _ eq,←sumOverMulLeft]
  apply Eq.trans (congrArg ((3:ComplexScalar R)*·) (a₂:=0) ?_)
  · grind only
  unfold gram2 PhysicalTwoHoleOccupancy.sum2
  simp only [sumOverMulLeft]
  rw [sumOverSwap]; have inner (a : Basis n) : sumOver L (fun z => sumOver L (fun b => x z*(ComplexScalar.star (E a b)*F a b z)))=0 := by
    rw [sumOverSwap]
    have each (b : Basis n) : sumOver L (fun z => x z*(ComplexScalar.star (E a b)*F a b z))=0 := by
      have term (z : Basis n) : x z*(ComplexScalar.star (E a b)*F a b z)=ComplexScalar.star (E a b)*(x z*F a b z) := by grind only
      rw [sumOverCongr _ term,←sumOverMulLeft]
      change ComplexScalar.star (E a b)*lower3 L x F a b=0; rw [xn]; grind only
    rw [sumOverCongr L each,zeroSum]
  change sumOver L (fun a => sumOver L (fun z => sumOver L (fun b => x z*(ComplexScalar.star (E a b)*F a b z))))=0
  rw [sumOverCongr L inner,zeroSum]
def projectedG {n : Nat} (half : R) (x y g : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (b : Basis n×Basis n) :=
  sumOver (qubitIndices n) (fun z => sumOver (MixedDefect.oddWords n) (fun p =>
    doubleCut half (fun a => ComplexScalar.star (g a)) (fun a => ComplexScalar.star (free x y z a)) p b*
      gram3 (qubitIndices n) (raise3 (free x y z) (col2 half x y p)) F))
theorem projectedComposition {n : Nat} (half : R) (x y g : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (af : Alt3 F)
    (xn : ∀a b,lower3 (qubitIndices n) x F a b=0) (yn : ∀a b,lower3 (qubitIndices n) y F a b=0)
    (b : Basis n×Basis n) : projectedG half x y g F b=gAfterC half x y g F b := by
  let L := qubitIndices n
  unfold projectedG gAfterC; rw [sumOverSwap,sumOverSwap L (MixedDefect.oddWords n)]
  apply sumOverCongr; intro p
  let E := col2 half x y p
  let W (z : Basis n) := columnCut half (fun a => ComplexScalar.star (g a)) p (b,z)
  change sumOver L (fun z => sumOver L (fun a => ComplexScalar.star (free x y z a)*W a)*gram3 L (raise3 (free x y z) E) F)=sumOver L (fun z => W z*coordRead E F z)
  have read (i : Basis n) : gram3 L (raise3 (free x y i) E) F=coordRead E F i := readoutFreeEqualsCoordinate x y E F af xn yn i
  simp only [read,sumOverMulRight]
  rw [sumOverSwap]; apply sumOverCongr; intro a
  have term (z : Basis n) : ComplexScalar.star (free x y z a)*W a*coordRead E F z=W a*(ComplexScalar.star (free x y z a)*coordRead E F z) := by grind only
  rw [sumOverCongr L term,←sumOverMulLeft,PhysicalC2Projected.coefficientProjection L (HyperplaneIncidence.normalsNodup _) (fun i => qubitIndicesComplete i) x y (coordRead E F)]
  rw [project,readoutOrth x E F af xn,readoutOrth y E F af yn]; grind only
theorem physicalProjectedIntertwinings {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (af : Alt3 F)
    (xn : ∀a b,lower3 (qubitIndices n) x F a b=0) (yn : ∀a b,lower3 (qubitIndices n) y F a b=0) (b : Basis n×Basis n) :
    projectedG half x y x F b=linkAfterSingle half x y (singleCol half x y) F b ∧
    projectedG half x y y F b=linkAfterSingle half x y (singleCol half y x) F b := by
  rw [projectedComposition half x y x F af xn yn,projectedComposition half x y y F af xn yn]
  exact PhysicalTwoHoleAdjointTransport.physicalAdjointIntertwinings half unit x y F af xn yn b
end RankSeven.PhysicalProjectedTransport
end
section
namespace RankSeven.PhysicalTwoHoleEigen
open Lean.Grind Pauli ComplexScalar TwoHoleEigenInputs
open PhysicalTwoHoleOccupancy (gram3 gram2 modeGram lower3 Alt3 raise3)
open PhysicalTwoHoleAdjointTransport (singleCol col2 doubleCut linkAfterSingle)
open PhysicalProjectedTransport (projectedG)
open PhysicalC2Projected (free)
open WedgeSquareIntertwiner (wedgeSquareColumn)
open PhysicalWaveReproduction (gramFour)
variable {R I J : Type} [Lean.Grind.CommRing R]
noncomputable local instance {n} : DecidableEq (Basis n) := HyperplaneInduction.cubeDecEq n
noncomputable def freeCol {n} (half : R) (x y : Basis n→ ComplexScalar R) (i : Basis n) (p : Word n) :=
  raise3 (free x y i) (col2 half x y p)
def readProduct (L : List I) (U H F : I→ I→ I→ ComplexScalar R) := gram3 L U H*gram3 L H F
noncomputable def totalGram {n} (half : R) (x y : Basis n→ ComplexScalar R) (U F : Basis n→ Basis n→ Basis n→ ComplexScalar R) :=
  let L := qubitIndices n
  let P := MixedDefect.oddWords n
  sumOver P (fun p => readProduct L U (singleCol half x y p) F)+
  sumOver P (fun p => readProduct L U (singleCol half y x p) F)+
  sumOver L (fun i => sumOver P (fun p => readProduct L U (freeCol half x y i p) F))
private theorem throughGram (L : List I) (js : List J) (E : I→ I→ ComplexScalar R) (H : J→ I→ I→ ComplexScalar R) (z : J→ ComplexScalar R) :
    sumOver js (fun j => gram2 L E (H j)*z j)=gram2 L E (fun a b => sumOver js (fun j => H j a b*z j)) := by
  unfold gram2 PhysicalTwoHoleOccupancy.sum2; simp only [sumOverMulRight,sumOverMulLeft]
  rw [sumOverSwap]; apply sumOverCongr; intro a; rw [sumOverSwap]; apply sumOverCongr; intro b
  apply sumOverCongr; intro j; grind only
private theorem throughTwice {K : Type} (L : List I) (js : List J) (ks : List K) (E : I→ I→ ComplexScalar R)
    (H : J→ K→ I→ I→ ComplexScalar R) (z : J→ K→ ComplexScalar R) :
    sumOver js (fun j => sumOver ks (fun k => 3*gram2 L E (H j k)*z j k))=
    3*gram2 L E (fun a b => sumOver js (fun j => sumOver ks (fun k => H j k a b*z j k))) := by
  have inner (j) : sumOver ks (fun k => 3*gram2 L E (H j k)*z j k)=
      3*gram2 L E (fun a b => sumOver ks (fun k => H j k a b*z j k)) := by
    rw [sumOverCongr ks (g:=fun k => 3*(gram2 L E (H j k)*z j k)) (fun _ => Lean.Grind.Semiring.mul_assoc _ _ _),←sumOverMulLeft,throughGram]
  rw [sumOverCongr js inner,←sumOverMulLeft]
  apply congrArg (fun u : ComplexScalar R => 3*u)
  simpa only [Lean.Grind.Semiring.mul_one] using
    throughGram L js E (fun j a b => sumOver ks (fun k => H j k a b*z j k)) (fun _ => (1:ComplexScalar R))
private theorem sumMember (xs : List I) (f g : I→ ComplexScalar R) (h : ∀i∈xs,f i=g i) : sumOver xs f=sumOver xs g := by
  exact congrArg List.sum (List.map_congr_left h)
private theorem zeroSum (xs : List I) : sumOver xs (fun _ => (0:ComplexScalar R))=0 := by
  induction xs with | nil => rfl | cons a as ih => change 0+sumOver as _=0; rw [ih]; grind only
private theorem freePayment {n} (half : R) (x y g h : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (p : Word n) (hp : p∈MixedDefect.oddWords n)
    (direct : ∀i q,q∈MixedDefect.oddWords n →
      gram3 (qubitIndices n) (singleCol half g h p) (freeCol half x y i q)=
      3*gram2 (qubitIndices n) (col2 half (fun a => ComplexScalar.star (x a)) (fun a => ComplexScalar.star (y a)) p)
        (col2 half (fun a => ComplexScalar.star (g a)) (fun a => ComplexScalar.star (free x y i a)) q))
    (adj : ∀b,projectedG half x y g F b=linkAfterSingle half x y (singleCol half g h) F b) :
    sumOver (qubitIndices n) (fun i => sumOver (MixedDefect.oddWords n) (fun q =>
      readProduct (qubitIndices n) (singleCol half g h p) (freeCol half x y i q) F))=
    3*sumOver (MixedDefect.oddWords n) (fun q => gram2 (qubitIndices n) (col2 half x y p) (col2 half x y q)*
      gram3 (qubitIndices n) (singleCol half g h q) F) := by
  let L := qubitIndices n
  let P := MixedDefect.oddWords n
  let Z (i : Basis n) (q : Word n) := gram3 L (freeCol half x y i q) F
  let E (q : Word n) := col2 half (fun t => ComplexScalar.star (x t)) (fun t => ComplexScalar.star (y t)) q
  let H (i : Basis n) (q : Word n) := col2 half (fun t => ComplexScalar.star (g t)) (fun t => ComplexScalar.star (free x y i t)) q
  let Single (q : Word n) := gram3 L (singleCol half g h q) F
  have sumRow (i : Basis n) : sumOver P (fun q => readProduct L (singleCol half g h p) (freeCol half x y i q) F)=
      sumOver P (fun q => 3*gram2 L (E p) (H i q)*Z i q) := by
    apply sumMember; intro q hq; unfold readProduct; rw [direct i q hq]
  rw [sumOverCongr L sumRow,throughTwice]
  have transposed : (fun a b => sumOver L (fun i => sumOver P (fun q => H i q a b*Z i q)))=
       (fun a b => sumOver P (fun q => E q a b*Single q)) := by funext a b; exact adj (a,b)
  rw [transposed,←throughGram]; apply congrArg (fun u : ComplexScalar R => 3*u)
  apply sumMember; intro q hq; apply congrArg (fun t : ComplexScalar R => t*Single q)
  exact conjugateLinkGram half x y p q hp hq
private theorem measured (js : List J) (h : ComplexScalar R) (D Q z : J→ ComplexScalar R) :
    sumOver js (fun j => (h*D j-3*Q j)*z j)+3*sumOver js (fun j => Q j*z j)=h*sumOver js (fun j => D j*z j) := by
  have eq (j) : (h*D j-3*Q j)*z j=h*(D j*z j)-3*(Q j*z j) := by grind only
  rw [sumOverCongr js eq,Compression.sumOverSub,←sumOverMulLeft,←sumOverMulLeft]; grind only
private theorem singlePayment {n} (half : R) (unit : 2*half=1) (x y g h : Basis n→ ComplexScalar R)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (af : Alt3 F) (hn : ∀a b,lower3 (qubitIndices n) h F a b=0)
    (p : Word n)
    (single : ∀q,q∈MixedDefect.oddWords n → gram3 (qubitIndices n) (singleCol half g h p) (singleCol half g h q)=
      (ofReal half)^n*gramFour (wedgeSquareColumn half p) (wedgeSquareColumn half q)-3*gram2 (qubitIndices n) (col2 half x y p) (col2 half x y q)) :
    sumOver (MixedDefect.oddWords n) (fun q => readProduct (qubitIndices n) (singleCol half g h p) (singleCol half g h q) F)+
    3*sumOver (MixedDefect.oddWords n) (fun q => gram2 (qubitIndices n) (col2 half x y p) (col2 half x y q)*gram3 (qubitIndices n) (singleCol half g h q) F)=
    ofReal (36*half^n)*gram3 (qubitIndices n) (singleCol half g h p) F := by
  let L := qubitIndices n
  let P := MixedDefect.oddWords n
  let D (q) := gramFour (wedgeSquareColumn half p) (wedgeSquareColumn half q)
  let Q (q) := gram2 L (col2 half x y p) (col2 half x y q)
  let z (q) := gram3 L (singleCol half g h q) F
  have eq : sumOver P (fun q => readProduct L (singleCol half g h p) (singleCol half g h q) F)=
      sumOver P (fun q => ((ofReal half)^n*D q-3*Q q)*z q) := by
    apply sumMember; intro q hq; unfold readProduct; rw [single q hq]
  rw [eq,measured]; have rep : sumOver P (fun q => D q*z q)=36*z p := reproduceReadout half unit g h F af hn p
  have emb (a b : R) : ofReal (a*b)= ofReal a*ofReal b := by apply ComplexScalar.ext <;> simp <;> grind only
  rw [rep,emb,PhysicalPairedReduction.realEmbeddingPow]
  change (ofReal half)^n*(36*z p)=((36:ComplexScalar R)*(ofReal half)^n)*z p; grind only
private theorem crossedZero {n} (U F : Basis n→ Basis n→ Basis n→ ComplexScalar R)
    (V : Word n→ Basis n→ Basis n→ Basis n→ ComplexScalar R) (zero : ∀q,q∈MixedDefect.oddWords n → gram3 (qubitIndices n) U (V q)=0) :
    sumOver (MixedDefect.oddWords n) (fun q => readProduct (qubitIndices n) U (V q) F)=0 := by
  rw [←zeroSum (R:=R) (MixedDefect.oddWords n)]; apply sumMember; intro q hq; unfold readProduct; rw [zero q hq,Lean.Grind.Semiring.zero_mul]
theorem physicalEigenX {n} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (xx : modeGram (qubitIndices n) x x=1) (yy : modeGram (qubitIndices n) y y=1) (xy : modeGram (qubitIndices n) x y=0)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (af : Alt3 F)
    (xn : ∀a b,lower3 (qubitIndices n) x F a b=0) (yn : ∀a b,lower3 (qubitIndices n) y F a b=0)
    (p : Word n) (hp : p∈MixedDefect.oddWords n) :
    totalGram half x y (singleCol half x y p) F=ofReal (36*half^n)*gram3 (qubitIndices n) (singleCol half x y p) F := by
  let s := atomic209 half unit x y xx yy xy p
  let d := atomic204 half unit x y xx yy xy
  have pr (b) := (PhysicalProjectedTransport.physicalProjectedIntertwinings half unit x y F af xn yn b).1
  dsimp only [totalGram]; rw [crossedZero _ F _ (fun q hq => (s q hp hq).2.2.1),Lean.Grind.Semiring.add_zero,
    freePayment half x y x y F p hp (fun i q hq => (d i p q hp hq).1) pr]
  exact singlePayment half unit x y x y F af yn p (fun q hq => (s q hp hq).1)
theorem physicalEigenY {n} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (xx : modeGram (qubitIndices n) x x=1) (yy : modeGram (qubitIndices n) y y=1) (xy : modeGram (qubitIndices n) x y=0)
    (F : Basis n→ Basis n→ Basis n→ ComplexScalar R) (af : Alt3 F)
    (xn : ∀a b,lower3 (qubitIndices n) x F a b=0) (yn : ∀a b,lower3 (qubitIndices n) y F a b=0)
    (p : Word n) (hp : p∈MixedDefect.oddWords n) :
    totalGram half x y (singleCol half y x p) F=ofReal (36*half^n)*gram3 (qubitIndices n) (singleCol half y x p) F := by
  let s := atomic209 half unit x y xx yy xy p
  let d := atomic204 half unit x y xx yy xy
  have pr (b) := (PhysicalProjectedTransport.physicalProjectedIntertwinings half unit x y F af xn yn b).2
  dsimp only [totalGram]; rw [crossedZero _ F _ (fun q hq => (s q hp hq).2.2.2),show ∀z : ComplexScalar R,0+z=z from fun _ => by grind only,
    freePayment half x y y x F p hp (fun i q hq => (d i p q hp hq).2) pr]
  exact singlePayment half unit x y y x F af xn p (fun q hq => (s q hp hq).2.1)
end RankSeven.PhysicalTwoHoleEigen
end
section
namespace RankSeven.PhysicalTwoHoleUpper
open Lean.Grind Pauli ComplexScalar
open PhysicalCutCapacities (Triple triples)
open PhysicalTwoHoleOccupancy (modeGram gram3 gram2 Alt3 lower3 lower2 raise3 residual sum3)
open PhysicalTwoHoleAdjointTransport (singleCol col2 col1)
open PhysicalUniformOccupation (wave)
open ComplexFiniteRangeBound (mass costs)
local instance {T : Type} [Lean.Grind.CommRing T] : IntCast T := Lean.Grind.Ring.intCast
noncomputable local instance {n : Nat} : DecidableEq (Word n) := Classical.typeDecidableEq _
variable {R : Type} [Lean.Grind.CommRing R]
abbrev Field3 (R : Type) (n : Nat) := Basis n→ Basis n→ Basis n→ ComplexScalar R
def slice {n : Nat} (x y : Basis n→ ComplexScalar R) (F : Field3 R n) :=
  Alt3 F ∧ (∀a b,lower3 (qubitIndices n) x F a b=0) ∧ (∀a b,lower3 (qubitIndices n) y F a b=0)
def energy {n : Nat} (F : Field3 R n) :=
  sumOver (triples (qubitIndices n)) (fun u => normSq (F u.1.1 u.1.2 u.2))
def combine {n : Nat} (a w : Field3 R n) (i j k : Basis n) :=
  ofReal (energy a)*w i j k-gram3 (qubitIndices n) a w*a i j k
private theorem productSum {I J C : Type} [Lean.Grind.CommRing C] (xs : List I) (ys : List J) (f : I×J→ C) :
    sumOver (productIndices xs ys) f=sumOver xs (fun a => sumOver ys (fun b => f (a,b))) := by
  rw [productIndices,sumOverFlatMap]; apply sumOverCongr; intro a; simp only [sumOver,List.map_map,Function.comp_def]
private theorem threeRows {n : Nat} (u v : Field3 R n) : gram3 (qubitIndices n) u v=
    sumOver (triples (qubitIndices n)) (fun t => ComplexScalar.star (u t.1.1 t.1.2 t.2)*v t.1.1 t.1.2 t.2) := by
  simp only [gram3,sum3,triples,productSum]
private theorem gramSym {n : Nat} (a b : Field3 R n) : gram3 (qubitIndices n) b a=ComplexScalar.star (gram3 (qubitIndices n) a b) := by
  rw [threeRows,threeRows,ComplexExterior.starSumOver]; apply sumOverCongr; intro t; simp only [ComplexScalar.star_mul,ComplexScalar.star_star]; grind only
private theorem realSum {I : Type} (L : List I) (f : I→ R) : sumOver L (fun i => ofReal (f i))=ofReal (sumOver L f) := by
  induction L with | nil => rfl | cons a L ih => change ofReal (f a)+sumOver L _=ofReal (f a+sumOver L _); rw [ih]; apply ComplexScalar.ext <;> simp <;> grind
private theorem gramSelf {n : Nat} (u : Field3 R n) : gram3 (qubitIndices n) u u=ofReal (energy u) := by
  simp only [threeRows,ComplexScalar.star_mul_self,realSum,energy]
private theorem gramCombination {n : Nat} (a c w : Field3 R n) :
    gram3 (qubitIndices n) c (combine a w)=ofReal (energy a)*gram3 (qubitIndices n) c w-
      gram3 (qubitIndices n) a w*gram3 (qubitIndices n) c a := by
  let H := gram3 (R:=R) (qubitIndices n)
  let A : ComplexScalar R := ofReal (energy a)
  let B := H a w
  change gram3 (qubitIndices n) c (fun i j k => A*w i j k-B*a i j k)=A*gram3 (qubitIndices n) c w-B*gram3 (qubitIndices n) c a
  simp only [threeRows]; rw [sumOverMulLeft,sumOverMulLeft,←Compression.sumOverSub]; apply sumOverCongr; intro t; grind only
private theorem starSub (a b : ComplexScalar R) : ComplexScalar.star (a-b)=ComplexScalar.star a-ComplexScalar.star b := by
  apply ComplexScalar.ext <;> simp <;> grind only
private theorem gramCombinationLeft {n : Nat} (a c w : Field3 R n) :
    gram3 (qubitIndices n) (combine a c) w=ofReal (energy a)*gram3 (qubitIndices n) c w-
      ComplexScalar.star (gram3 (qubitIndices n) a c)*gram3 (qubitIndices n) a w := by
  rw [gramSym w (combine a c),gramCombination,starSub,ComplexScalar.star_mul,ComplexScalar.star_mul,ComplexScalar.star_ofReal,←gramSym,←gramSym,←gramSym]
private theorem sliceCombination {n : Nat} (x y : Basis n→ ComplexScalar R) (a w : Field3 R n)
    (pa : slice x y a) (pw : slice x y w) : slice x y (combine a w) := by
  have cut (z : Basis n→ ComplexScalar R) (ca : ∀i j,lower3 (qubitIndices n) z a i j=0) (cw : ∀i j,lower3 (qubitIndices n) z w i j=0) (i j : Basis n) :
      lower3 (qubitIndices n) z (combine a w) i j=0 := by
    let A : ComplexScalar R := ofReal (energy a); let B := gram3 (qubitIndices n) a w
    have row (k : Basis n) : z k*combine a w i j k=A*(z k*w i j k)-B*(z k*a i j k) := by change z k*(A*_ - B*_)=_; grind only
    change sumOver (qubitIndices n) (fun k => z k*combine a w i j k)=0
    rw [sumOverCongr _ row,Compression.sumOverSub,←sumOverMulLeft,←sumOverMulLeft]
    change A*lower3 (qubitIndices n) z w i j-B*lower3 (qubitIndices n) z a i j=0
    rw [cw,ca]; grind only
  refine ⟨⟨?_,?_⟩,cut _ pa.2.1 pw.2.1,cut _ pa.2.2 pw.2.2⟩
  · intro i j k; unfold combine; rw [pa.1.1 i j k,pw.1.1 i j k]; grind only
  · intro i j k; unfold combine; rw [pa.1.2 i j k,pw.1.2 i j k]; grind only
noncomputable def unitWord {n : Nat} (p q : Word n) : ComplexScalar R := if p=q then 1 else 0
theorem unitWave {n : Nat} (half : R) (p : Word n) (hp : p∈MixedDefect.oddWords n) (u : Four (Basis n)) :
    wave half (unitWord p) u=WedgeSquareIntertwiner.wedgeSquareColumn half p u := by
  unfold wave; rw [←ExteriorPauliBase.sumOnIndex _ p (fun q => WedgeSquareIntertwiner.wedgeSquareColumn half q u) (MixedDefect.oddWordsNodup _) hp]
  apply sumOverCongr; intro q; unfold unitWord; split <;> grind only
theorem singleIsWave {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (p : Word n) (hp : p∈MixedDefect.oddWords n) :
    singleCol half x y p=PhysicalTwoHoleOccupancy.oneOccupied half x y (unitWord p) := by
  unfold singleCol PhysicalTwoHoleOccupancy.oneOccupied
  congr 1; funext a b c
  simp only [col1,PhysicalTwoHoleAdjointTransport.columnCut,PhysicalTwoHoleOccupancy.anchored,PhysicalUniformOccupation.oneHole,unitWave half p hp]
private theorem modeReverse {I : Type} (L : List I) (x y : I→ ComplexScalar R) : ComplexScalar.star (modeGram L x y)=modeGram L y x := by
  simp only [modeGram,ComplexExterior.starSumOver,ComplexScalar.star_mul,ComplexScalar.star_star]; apply sumOverCongr; intro a; grind only
private theorem innerSlice {n : Nat} (half : R) (unit : 2*half=1) (x y : Basis n→ ComplexScalar R)
    (hy : modeGram (qubitIndices n) y y=1) (xy : modeGram (qubitIndices n) x y=0) (f : Word n→ ComplexScalar R) :
    slice x y (PhysicalTwoHoleOccupancy.oneOccupied half x y f) := by
  let L := qubitIndices n
  let h := PhysicalTwoHoleOccupancy.anchored half x f
  let e := lower3 L y h
  have ah : Alt3 h := PhysicalTwoHoleOccupancy.anchoredAlternating _ _ _
  have ae : PhysicalTwoHoleOccupancy.Alt2 e := PhysicalTwoHoleOccupancy.lowerAlt L y ah
  have ar := PhysicalTwoHoleOccupancy.raiseAlt y ae
  have zerosY (a : Basis n) : lower2 L y e a=0 := PhysicalTwoHoleOccupancy.lowerSquared half unit L y h ah a
  have zerosX (a : Basis n) : lower2 L x e a=0 := by
    have swap (b : Basis n) : e a b= -lower3 L x (PhysicalTwoHoleOccupancy.anchored half y f) a b := PhysicalTwoHoleOccupancy.physicalTwoHoleSkew _ _ _ _ _ _
    have m := PhysicalTwoHoleOccupancy.lowerSquared half unit L x _ (PhysicalTwoHoleOccupancy.anchoredAlternating half y f) a
    change sumOver L (fun b => x b*e a b)=0
    have row (b : Basis n) : x b*e a b= -(x b*lower3 L x (PhysicalTwoHoleOccupancy.anchored half y f) a b) := by rw [swap]; grind only
    rw [sumOverCongr L row]; have neg (v : Basis n→ ComplexScalar R) (ls : List (Basis n)) : sumOver ls (fun i => -v i)= -sumOver ls v := by
      induction ls with | nil => change 0= -0; grind only | cons i ls ih => change -v i+sumOver ls _= -(v i+sumOver ls _); rw [ih]; grind only
    rw [neg]; change -lower2 L x (lower3 L x _) a=0; rw [m]; grind only
  have cut (z : Basis n→ ComplexScalar R) (a b : Basis n) : lower3 L z (residual L y h) a b=lower3 L z h a b-lower3 L z (raise3 y e) a b := by
    change sumOver L (fun t => z t*(h a b t-raise3 y e a b t))=sumOver L (fun t => z t*h a b t)-sumOver L (fun t => z t*raise3 y e a b t)
    rw [←Compression.sumOverSub]; apply sumOverCongr; intro t; grind only
  have yx : modeGram L y x=0 := by
    rw [←modeReverse,xy]; exact ComplexScalar.star_ofReal (0:R)
  change Alt3 (residual L y h) ∧ (∀a b,lower3 L x (residual L y h) a b=0) ∧ (∀a b,lower3 L y (residual L y h) a b=0)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro a b c; unfold PhysicalTwoHoleOccupancy.residual; change h b a c-raise3 y e b a c= -(h a b c-raise3 y e a b c)
    rw [ar.1 a b c,ah.1 a b c]; grind only
  · intro a b c; unfold PhysicalTwoHoleOccupancy.residual; change h a c b-raise3 y e a c b= -(h a b c-raise3 y e a b c)
    rw [ar.2 a b c,ah.2 a b c]; grind only
  · intro a b
    have self : lower3 L x h a b=0 := PhysicalTwoHoleOccupancy.fromTwice half unit (PhysicalTwoHoleOccupancy.physicalTwoHoleSkew half x x f a b)
    rw [cut,PhysicalTwoHoleOccupancy.lowerRaise,zerosX,zerosX,PhysicalTwoHoleOccupancy.modeFlip,yx,self]; grind only
  · intro a b
    rw [cut,PhysicalTwoHoleOccupancy.lowerRaise,zerosY,zerosY,PhysicalTwoHoleOccupancy.modeFlip,hy]
    change e a b-(_*0-_*0+1*e a b)=0; grind only
def singleRows {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) : List (Field3 R n) :=
  (MixedDefect.oddWords n).map (singleCol half x y)++(MixedDefect.oddWords n).map (singleCol half y x)
noncomputable def freeRows {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) : List (Field3 R n) :=
  (qubitIndices n).flatMap (fun i => (MixedDefect.oddWords n).map (PhysicalTwoHoleEigen.freeCol half x y i))
private theorem appendSum {I C : Type} [Lean.Grind.CommRing C] (xs ys : List I) (f : I→ C) :
    sumOver (xs++ys) f=sumOver xs f+sumOver ys f := by
  induction xs with
  | nil => simp [sumOver] <;> grind
  | cons x xs ih => change f x+sumOver (xs++ys) f=(f x+sumOver xs f)+sumOver ys f; rw [ih]; grind only
private theorem mappedSum {I J C : Type} [Lean.Grind.CommRing C] (xs : List I) (g : I→ J) (f : J→ C) :
    sumOver (xs.map g) f=sumOver xs (fun i => f (g i)) := by simp only [sumOver,List.map_map,Function.comp_def]
private theorem splitRows {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) {C : Type} [Lean.Grind.CommRing C] (f : Field3 R n→ C) :
    sumOver (singleRows half x y) f=
      sumOver (MixedDefect.oddWords n) (fun p => f (singleCol half x y p))+
      sumOver (MixedDefect.oddWords n) (fun p => f (singleCol half y x p)) := by
  simp only [singleRows,appendSum,mappedSum]
private theorem splitFree {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) {C : Type} [Lean.Grind.CommRing C] (f : Field3 R n→ C) :
    sumOver (freeRows half x y) f=sumOver (qubitIndices n) (fun i =>
      sumOver (MixedDefect.oddWords n) (fun p => f (PhysicalTwoHoleEigen.freeCol half x y i p))) := by
  simp only [freeRows,sumOverFlatMap,mappedSum]
private theorem onSingles {n : Nat} (half : R) (x y : Basis n→ ComplexScalar R) (G : Field3 R n→ Prop)
    (xyRows : ∀p∈MixedDefect.oddWords n,G (singleCol half x y p))
    (yxRows : ∀p∈MixedDefect.oddWords n,G (singleCol half y x p)) :
    ∀a∈singleRows half x y,G a := by
  intro a ha
  rcases List.mem_append.mp ha with l | r
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp l; exact xyRows p hp
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp r; exact yxRows p hp
section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
private theorem energyNonnegative {n : Nat} (F : Field3 R n) : 0≤ energy F :=
  Compression.sumOverNonnegative _ _ (fun _ _ => normSq_nonnegative _)
private theorem energyNull {n : Nat} (a : Field3 R n) (ha : energy a=0) (w : Field3 R n) : gram3 (qubitIndices n) a w=0 := by
  let L := qubitIndices n
  have atZero (i j k : Basis n) : a i j k=0 := by
    by_cases zero : a i j k=0
    · exact zero
    · have mem : ((i,j),k)∈triples L := List.mem_flatMap.mpr ⟨(i,j),HyperplaneInduction.pairMember (qubitIndicesComplete i) (qubitIndicesComplete j),List.mem_map.mpr ⟨k,qubitIndicesComplete k,rfl⟩⟩
      have pos : 0< energy a := ComplexExterior.sumPositiveAt (triples L) (fun t => normSq (a t.1.1 t.1.2 t.2))
        (fun _ => normSq_nonnegative _) ((i,j),k) mem (normSq_positive _ zero)
      grind only
  rw [threeRows]; simp only [atZero,show ComplexScalar.star (0:ComplexScalar R)=0 from ComplexScalar.star_ofReal (0:R),Lean.Grind.Semiring.zero_mul]
  have zs (ls : List (Triple (Basis n))) : sumOver ls (fun _ => (0:ComplexScalar R))=0 := by
    induction ls with
    | nil => rfl
    | cons t ls ih => change 0+sumOver ls _=0; rw [ih]; grind only
  exact zs _
theorem physicalTwoHoleUpper (half : R) (unit : 2*half=1) (n : Nat) : FiveFaceCapacity.TwoHoleUpper half n := by
  intro x y xx yy xy F af xn yn
  let L := qubitIndices n
  let H := gram3 (R:=R) L
  let first := singleRows half x y
  let other := freeRows half x y
  have yx : modeGram L y x=0 := by rw [←modeReverse,xy]; exact ComplexScalar.star_ofReal (0:R)
  have inside : ∀a∈first,slice x y a := by
    apply onSingles
    · intro p hp; rw [singleIsWave half x y p hp]; exact innerSlice half unit x y yy xy _
    · intro p hp; rw [singleIsWave half y x p hp]
      have h := innerSlice half unit y x xx yx (unitWord p)
      exact ⟨h.1,h.2.2,h.2.1⟩
  have observation (a w : Field3 R n) :
      mass H first a w+mass H other a w=PhysicalTwoHoleEigen.totalGram half x y a w := by
    unfold mass first other; rw [splitRows,splitFree]; rfl
  have eigen : ∀a∈first,∀w,slice x y w→ mass H first a w+mass H other a w=ofReal (36*half^n)*H a w := by
    apply onSingles
    · intro p hp w hw; rw [observation]; exact PhysicalTwoHoleEigen.physicalEigenX half unit x y xx yy xy w hw.1 hw.2.1 hw.2.2 p hp
    · intro p hp w hw; rw [observation]; exact PhysicalTwoHoleEigen.physicalEigenY half unit x y xx yy xy w hw.1 hw.2.1 hw.2.2 p hp
  have upper (w : Field3 R n) (_ : slice x y w) : costs H other w≤36*half^n*energy w := by
    unfold costs other; rw [splitFree]; exact PhysicalC2Projected.physicalProjectedAdjoint half unit x y xx yy xy w
  have result := ComplexFiniteRangeBound.besselFromEigenRows H energy (slice x y) combine gramSym energyNonnegative
    gramSelf energyNull gramCombination gramCombinationLeft (sliceCombination x y) first other (36*half^n)
    inside eigen upper F ⟨af,xn,yn⟩
  unfold costs first other at result; rw [splitRows,splitFree] at result
  exact result
theorem physicalOmittedPairCapacity (half : R) (unit : 2*half=1) (k : Nat)
    (A : Basis (k+3)→ Fin 7→ ComplexScalar R) (orth : PhysicalCompressionEffect.OrthonormalFrame A)
    (a b : Fin 7) (ab : a< b) :
    PackingDual.rowMass (fun w => (PhysicalCompressionEffect.physicalEntries half unit k A).realPart w w) (.omitPair a b)≤1 :=
  FiveFaceCapacity.omittedPairOfTwoHole half unit k (physicalTwoHoleUpper half unit (k+3)) A orth a b ab
end Order
end RankSeven.PhysicalTwoHoleUpper
end

section
namespace RankSeven.PackingPolynomial
open Lean.Grind Pauli ExteriorCuts PackingDual
local instance {T : Type} [Lean.Grind.CommRing T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 900) {Z : Type} [Lean.Grind.CommRing Z] (k : Nat) : OfNat Z k := Lean.Grind.Semiring.ofNat k
variable {R : Type} [Lean.Grind.CommRing R]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def physicalWeights (half : R) (unit : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R) (w : Wedge7) :=
  (PhysicalCompressionEffect.physicalEntries half unit k A).realPart w w
theorem physicalRows (half : R) (unit : 2*half=1) (k : Nat) (A : Basis (k+3) → Fin 7 → ComplexScalar R)
    (orth : PhysicalCompressionEffect.OrthonormalFrame A) :
    (∀ w, 0≤ physicalWeights half unit k A w) ∧ RowsHold (physicalWeights half unit k A) := by
  have effect := PhysicalCompressionEffect.rankSevenPhysicalEffect half unit k A orth
  refine ⟨fun w => (Compression.HermitianEntries.effectDiagonalBounds _ wedges wedgesNodup effect w (memWedges w)).1,?_⟩
  intro r legal; cases r with
  | directed i j =>
    have ne : i≠j := by intro e; subst j; simp [Row.legal] at legal
    have h := PhysicalDirectedCapacity.physicalDirectedCapacity half unit k A orth i j ne
    change _≤(Nat.cast 2:R)
    have two : (Nat.cast 2:R)=2 := by grind
    rw [two]; exact h
  | triple a b c =>
    have ord := _root_.of_decide_eq_true legal
    have h := PhysicalCutCapacities.physicalTripleCapacity half unit k A orth a b c ord.1 ord.2
    change _≤(Nat.cast 1:R)
    have one : (Nat.cast 1:R)=1 := by grind
    rw [one]; exact h
  | omitPair i j =>
    have h := PhysicalTwoHoleUpper.physicalOmittedPairCapacity half unit k A orth i j
      (_root_.of_decide_eq_true legal)
    change _≤(Nat.cast 1:R)
    have one : (Nat.cast 1:R)=1 := by grind
    rw [one]; exact h
end RankSeven.PackingPolynomial
end
section
namespace RankSeven.JointProbePayment
open Lean.Grind Pauli ComplexScalar
open MixedDefect (oddWords)
open SymmetricDefect (anti chi)
variable {R α : Type} [Lean.Grind.CommRing R]
section Ordered
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Ordered
section Physical
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Physical
section Fourier
variable {T C : Type} [Lean.Grind.CommRing C]
open PhysicalMixedFrame (pairs form dual)
section Ordered
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
end Ordered
end Fourier
section Assembly
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def pairAmplitude {n : Nat} (A : Basis n → Fin 7 → ComplexScalar R) (p : Word n) (i j : Fin 7) : ComplexScalar R :=
  sumOver (PhysicalMixedFrame.pairs n) (fun x => PhysicalMixedFrame.dual p x*(A x.1 i*A x.2 j))
end Assembly
end RankSeven.JointProbePayment
end

section
namespace RankSeven.UpperPairPfaffian
open Lean.Grind Pauli ComplexScalar ExteriorPauliBase GenericExteriorKernel FourCopySectors
open PhysicalCutCapacities JointProbePayment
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
end RankSeven.UpperPairPfaffian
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
namespace Seven.Translate
open RankSeven RankSeven.Pauli RankSeven.PackingDual
open RankSeven.ExteriorCuts (Wedge7 wedges)
noncomputable section
def faces := (List.sublistsLen 4 ([0,1,2,3,4,5,6] : Face)).reverse
def inside (a b e : Face) :=
  a.all (fun i => e.contains i) && b.all (fun i => !e.contains i)
def load (X : Face → ℝ) (a b : Face) :=
  (faces.filter (inside a b)).foldl (fun s e => s+X e) (0:ℝ)
set_option maxHeartbeats 3000000 in
lemma faces_eq : faces = wedges.map face := by decide +kernel
lemma compatibility (X : Face → ℝ) (x : Wedge7 → ℝ) (e : ∀ w, X (face w) = x w)
    (a b : Face) (r : Row) (eq : ∀ w, inside a b (face w) = r.covers w) :
    load X a b = rowMass x r := by
  have aux (l : List Wedge7) (z : ℝ) :
      ((l.map face).filter (inside a b)).foldl (fun s u => s+X u) z =
      z + sumOver l (fun w => if r.covers w then x w else 0) := by
    induction l generalizing z with
    | nil => change z = z + 0; rw [add_zero]
    | cons w l ih =>
      change _ = z + ((if r.covers w then x w else 0) + sumOver l _)
      rw [List.map_cons,List.filter_cons,eq]
      cases r.covers w <;> simp [ih,e,add_assoc]
  unfold load rowMass
  rw [faces_eq,aux,zero_add]
lemma hasFace (w : Wedge7) (i : Fin 7) : (face w).contains i = occupied w i := by
  apply Bool.eq_iff_iff.mpr
  simp [face,occupied,or_assoc] <;> grind only
lemma valid (k : ℕ) (U : UMat (k+3)) (hu : IsUnitary U) :
    (∀ e ∈ faces, 0 ≤ weight U e) ∧
    (∀ i j l, i < j → j < l → load (weight U) [i,j,l] [] ≤ 1) ∧
    (∀ i j, i < j → load (weight U) [] [i,j] ≤ 1) ∧
    (∀ i j, i ≠ j → load (weight U) [i] [j] ≤ 2) := by
  have h := PackingPolynomial.physicalRows (2:ℝ)⁻¹ (by norm_num) k (cols U)
    (colInner (by omega) U hu)
  have eq := compatibility (weight U) _ (weightEq k U)
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    rw [faces_eq] at he
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp he
    rw [weightEq]
    exact h.1 w
  · intro i j l ij jl
    rw [eq _ _ (.triple i j l) (fun w => by simp only [inside,List.all_cons,List.all_nil,Bool.and_true,Bool.true_and,hasFace,Row.covers,Bool.and_assoc])]
    simpa only [Row.cap,Nat.cast_one] using h.2 (.triple i j l) (by simp [Row.legal,ij,jl])
  · intro i j ij
    rw [eq _ _ (.omitPair i j) (fun w => by simp only [inside,List.all_cons,List.all_nil,Bool.and_true,Bool.true_and,hasFace,Row.covers])]
    simpa only [Row.cap,Nat.cast_one] using h.2 (.omitPair i j) (by simp [Row.legal,ij])
  · intro i j ne
    rw [eq _ _ (.directed j i) (fun w => by simp only [inside,List.all_cons,List.all_nil,Bool.and_true,Bool.true_and,hasFace,Row.covers,Bool.and_comm])]
    simpa [Row.cap] using h.2 (.directed j i) (by simp [Row.legal,Ne.symm ne])
end
end Seven.Translate
theorem OMA.solution : OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H1_R1.H2 := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Seven.Translate.valid k
