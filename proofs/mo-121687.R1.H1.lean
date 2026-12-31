import OMAReductions.R_mo_121687_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 10000000 in
section

-- Step mo-121687.R1.H1 of reduction mo-121687.R1.
-- The body below is the ACCEPTED root proof proofs/mo-121687.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_121687); the root inlines its OWN reworked copy of
-- OMA.R_mo_121687_R1, renamed here with the suffix _rootcopy so it does not collide with the imported module;
-- and its final theorem is renamed (OMA.solution -> oma_root_main_mo_121687). The step tail below refers to the
-- REAL imported OMA.R_mo_121687_R1.H1, whose text equals the root copy's. All credit for the proof goes to its authors.

/-!
# The multivariate coefficient inequality of Ewan Delanoy

047ae02d967a8e36b5385842d2f449944b844507. The two exponent levels were also
the rectangular rounding inequality, the top-group comparisons, and each finite
arithmetic certificate used by the final theorem.
-/

section

/-! Coefficientwise order and the exact top-block gain identity for MO 121687. -/
namespace MO121687.Full
open Finset MvPolynomial
abbrev Poly (σ : Type*) := MvPolynomial σ ℚ

/-- Pointwise comparison of rational coefficients in independent increments. -/
def Below {σ : Type*} (p q : Poly σ) : Prop := ∀ m, p.coeff m ≤ q.coeff m
def Positive {σ : Type*} (p : Poly σ) : Prop := ∀ m, 0 ≤ p.coeff m

namespace Positive
variable {σ : Type*} {p q : Poly σ}

theorem zero : Positive (0 : Poly σ) := by intro m; simp
theorem one : Positive (1 : Poly σ) := by classical intro m; simp [coeff_one]; split <;> norm_num
theorem var (i : σ) : Positive (X i : Poly σ) := by
  classical
  intro m
  rw [coeff_X]
  split <;> norm_num
theorem mul (hp : Positive p) (hq : Positive q) : Positive (p*q) := by
  classical
  intro m
  rw [coeff_mul]
  exact sum_nonneg fun j _ => mul_nonneg (hp _) (hq _)
theorem pow (hp : Positive p) (n : ℕ) : Positive (p^n) := by
  induction n with
  | zero => simpa using (one (σ := σ))
  | succ n ih => rw [pow_succ]; exact ih.mul hp
theorem sum {ι : Type*} (s : Finset ι) (f : ι → Poly σ) (h : ∀ i ∈ s, Positive (f i)) :
    Positive (∑ i ∈ s, f i) := by
  intro m
  rw [coeff_sum]
  exact sum_nonneg fun i hi => h i hi m
theorem prod {ι : Type*} (s : Finset ι) (f : ι → Poly σ) (h : ∀ i ∈ s, Positive (f i)) :
    Positive (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (σ := σ))
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
end Positive

theorem below_iff {σ : Type*} (p q : Poly σ) : Below p q ↔ Positive (q-p) := by
  simp only [Below,Positive,coeff_sub,sub_nonneg]

theorem Below.mul_right {σ : Type*} {p q z : Poly σ} (h : Below p q) (hz : Positive z) :
    Below (p*z) (q*z) := by
  rw [below_iff,← sub_mul]
  exact ((below_iff _ _).mp h).mul hz

/-- The local coefficient at degree d for a conditional law of the number
of slots assigned to the predecessor. -/
def gain {τ : Type*} (T : Finset τ) (law : τ → ℚ) (slots : τ → ℕ)
    (p : ℚ) (L d : ℕ) : ℚ :=
  (L.choose d : ℚ)*p^d - ∑ j ∈ T, law j*((L-slots j).choose d : ℚ)

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MvPolynomial

/-- Sum over k distinct positions, retaining multiplicities of equal input values. -/
def elem {A : Type*} [CommSemiring A] : List A → ℕ → A
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | x::xs, k+1 => elem xs (k+1)+x*elem xs k

@[simp] theorem elem_zero {A : Type*} [CommSemiring A] (xs : List A) : elem xs 0 = 1 := by
  cases xs <;> rfl

noncomputable def selector {A : Type*} [CommSemiring A] (xs : List A) : Polynomial A :=
  (xs.map (fun x => 1+Polynomial.C x*Polynomial.X)).prod

theorem selector_coeff {A : Type*} [CommSemiring A] (xs : List A) (k : ℕ) :
    (selector xs).coeff k = elem xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [selector,elem,Polynomial.coeff_one]
  | cons x xs ih =>
    have h : selector (x::xs) = selector xs + Polynomial.C x*(Polynomial.X*selector xs) := by
      simp [selector, add_mul, mul_assoc]
    cases k with
    | zero => simp [h,ih]
    | succ k => simp [h,ih,elem]

/-- The recursive elementary sum is exactly the uniform-subset numerator. -/
theorem elem_ofFn {A : Type*} [CommSemiring A] {n : ℕ} (x : Fin n → A) (k : ℕ) :
    elem (List.ofFn x) k = ∑ t ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ t, x i := by
  classical
  have h : selector (List.ofFn x) = ∏ i, (1+Polynomial.C (x i)*Polynomial.X) := by
    simp [selector, List.map_ofFn, List.prod_ofFn]
  rw [←selector_coeff,h,prod_one_add,Polynomial.finsetSum_coeff]
  have hh (t : Finset (Fin n)) :
      (∏ i ∈ t, (Polynomial.C (x i)*Polynomial.X)).coeff k =
      if t.card=k then ∏ i ∈ t,x i else 0 := by
    rw [Finset.prod_mul_distrib,←map_prod,prod_const,Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  simp_rw [hh]
  rw [←sum_filter]
  congr 1
  ext s
  simp

end MO121687.Full

end

section

/-! Discrete put decomposition and coefficientwise two-put sufficient criterion
for the top-block operation in MO 121687. The signed law is a finite list of
weighted atoms; no positivity assumption is made on its individual masses. -/

namespace MO121687.TopHinge

open Finset

section Linear

variable {K : Type*} [CommSemiring K]
variable {ι : Type*}

/-- The weighted binomial coefficient at a top-gap degree. -/
def gain (s : Finset ι) (w : ι → K) (atom : ι → ℕ) (L d : ℕ) : K :=
  ∑ t ∈ s, w t * ((L-atom t).choose d : K)

end Linear

end MO121687.TopHinge

end

section

namespace MO121687.TopHinge

open Finset

end MO121687.TopHinge

end

section

namespace MO121687.TopHinge

open Finset

/-- Rational mass of a selected/not-selected subset membership flag. -/
def bernMass (g k : ℕ) (i : Bool) : ℚ := if i then (k:ℚ)/g else 1-(k:ℚ)/g

def fourMass (g u v : ℕ) (i : Bool × Bool) : ℚ :=
  bernMass g u i.1 * bernMass g v i.2

def slots (q : ℕ) (i : Bool × Bool) : ℕ := q + 2*i.1.toNat + i.2.toNat

def hit (g : ℕ) : ℚ := 1/(g:ℚ)

def misses (g : ℕ) : ℚ := 1-hit g

def localGap (g L d q u v : ℕ) : ℚ :=
  (L.choose d : ℚ) * (misses g)^d - gain univ (fourMass g u v) (slots q) L d

end MO121687.TopHinge

end

section

namespace MO121687.Full
open Finset MvPolynomial
open MO121687.TopHinge (bernMass fourMass slots misses localGap)

end MO121687.Full

end

section

namespace MO121687.Full
open MvPolynomial

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MvPolynomial

theorem Below.refl {σ : Type*} (p : Poly σ) : Below p p := fun _ => le_rfl
theorem Below.trans {σ : Type*} {p q r : Poly σ} (h : Below p q) (g : Below q r) : Below p r :=
  fun m => (h m).trans (g m)

end MO121687.Full

end

section

/-! Finite upper-set comparisons for signed weight grids in MO 121687. -/

namespace MO121687.TopOrder

open scoped BigOperators

variable {α β 𝕜 : Type*} [Preorder α] [Preorder β]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Being an upper set is understood relative to a finite support. -/
def UpperIn (s t : Finset α) : Prop :=
  ∀ ⦃i j⦄, i ∈ t → j ∈ s → i ≤ j → j ∈ t

/-- Every relative upper set has nonnegative signed mass. -/
def UpperMass {R : Type*} [AddCommMonoid R] [Preorder R] (s : Finset α) (w : α → R) : Prop :=
  ∀ t ⊆ s, UpperIn s t → 0 ≤ ∑ i ∈ t, w i

/-- Remove the lowest level of a nonnegative increasing test to pass from upper
set indicators to every nonnegative increasing test. -/
theorem weighted_sum_nonneg {s : Finset α} {w f : α → 𝕜}
    (hw : UpperMass s w) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hmono : MonotoneOn f (s : Set α)) : 0 ≤ ∑ i ∈ s, f i * w i := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
      let t := s.filter (fun i => f a < f i)
      have hts : t ⊆ s := Finset.filter_subset _ _
      have hlt : t ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hts, ?_⟩
        intro heq
        have hat : a ∈ t := heq.symm ▸ ha
        simp [t] at hat
      have hut : UpperIn s t := by
        intro i j hi hj hij
        obtain ⟨his, hfi⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hj, hfi.trans_le (hmono his hj hij)⟩
      have hwt : UpperMass t w := by
        intro u hu huu
        apply hw u (hu.trans hts)
        intro i j hi hj hij
        exact huu hi (hut (hu hi) hj hij) hij
      have hsmall := ih t hlt hwt
        (f := fun i => f i - f a)
        (fun i hit => sub_nonneg.mpr (hmin i (hts hit)))
        (fun i hi j hj hij => sub_le_sub_right (hmono (hts hi) (hts hj) hij) _)
      have htotal : 0 ≤ ∑ i ∈ s, w i := hw s (by rfl) (by intro i j hi hj hij; exact hj)
      have hsame : (∑ i ∈ t, (f i - f a) * w i) =
          ∑ i ∈ s, (f i - f a) * w i := by
        apply Finset.sum_subset hts
        intro i his hit
        have heq : f i = f a := by
          apply le_antisymm _ (hmin i his)
          exact le_of_not_gt (fun h => hit (Finset.mem_filter.mpr ⟨his, h⟩))
        rw [heq, sub_self, zero_mul]
      rw [hsame] at hsmall
      calc
        0 ≤ (∑ i ∈ s, (f i - f a) * w i) + f a * ∑ i ∈ s, w i :=
          add_nonneg hsmall (mul_nonneg (hf a ha) htotal)
        _ = ∑ i ∈ s, f i * w i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

end MO121687.TopOrder

end

section

namespace MO121687.Full
open Finset MvPolynomial
open MO121687.TopHinge (fourMass slots misses localGap)
open MO121687.TopOrder (UpperMass weighted_sum_nonneg)

end MO121687.Full

end

section

namespace MO121687.Full
open MvPolynomial

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MvPolynomial

end MO121687.Full

end

section

namespace MO121687.TopHinge

open Finset

end MO121687.TopHinge

end

section

namespace MO121687.Full
open Finset MvPolynomial

theorem Below.sum {σ ι : Type*} (S : Finset ι) {f g : ι → Poly σ} (h : ∀ i∈S, Below (f i) (g i)) :
    Below (∑ i∈S,f i) (∑ i∈S,g i) := fun m => by
  simp only [coeff_sum]
  exact sum_le_sum fun i hi => h i hi m

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MvPolynomial

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MvPolynomial

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MvPolynomial

private theorem pow_below {σ : Type*} {x y : Poly σ} (hx : Positive x) (hy : Positive y)
    (h : Below x y) (k : ℕ) : Below (x^k) (y^k) := by
  induction k with
  | zero => exact Below.refl _
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (ih.mul_right hx).trans (by simpa [mul_comm] using h.mul_right (hy.pow k))

/-- Positive differences of two ordered powers prove one symmetric
degree-preserving transfer without any general Muirhead machinery. -/
theorem transfer_pair {σ : Type*} (x y : Poly σ) (l d : ℕ)
    (hx : Positive x) (hy : Positive y) (h : Below x y ∨ Below y x) :
    Below (x^(l+d+1)*y^(l+1)+y^(l+d+1)*x^(l+1))
      (x^(l+d+2)*y^l+y^(l+d+2)*x^l) := by
  have H (a b : Poly σ) (ha : Positive a) (hb : Positive b) (hab : Below a b) :
      Positive ((b-a)*(b^(d+1)-a^(d+1))) :=
    ((below_iff _ _).mp hab).mul ((below_iff _ _).mp (pow_below ha hb hab (d+1)))
  have hpos : Positive ((y-x)*(y^(d+1)-x^(d+1))) := by
    rcases h with h|h
    · exact H x y hx hy h
    · convert H y x hy hx h using 1; ring
  rw [below_iff]
  convert ((hx.mul hy).pow l).mul hpos using 1
  simp only [pow_add,pow_one,pow_two,mul_pow]
  ring

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
noncomputable def orbitTerm {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (e : Fin n → ℕ) (p : PermN n) := ∏ i, (A (p i))^(e i)

noncomputable def orbitSum {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (e : Fin n → ℕ) :=
  ∑ p : PermN n, orbitTerm A e p

def move {n : ℕ} (e : Fin n → ℕ) (i j : Fin n) :=
  Function.update (Function.update e i (e i-1)) j (e j+1)

private theorem pair_prod {n : ℕ} {R : Type*} [CommMonoid R] (f : Fin n → R)
    {i j : Fin n} (h : i≠j) :
    (∏ k,f k) = (∏ k ∈ (univ.erase i).erase j,f k) * (f i*f j) := by
  rw [← prod_erase_mul _ f (mem_univ i),
    ← prod_erase_mul _ f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  ac_rfl

private theorem sum_swap {n : ℕ} {R : Type*} [AddCommMonoid R] (f : PermN n → R)
    (i j : Fin n) : (∑ p : PermN n, f (p * Equiv.swap i j)) = ∑ p, f p := by
  exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f

theorem orbit_transfer {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤ j → Below (A i) (A j))
    (e : Fin n → ℕ) (i j : Fin n) (hgap : e j+2 ≤ e i) :
    Below (orbitSum A (move e i j)) (orbitSum A e) := by
  classical
  have hij : i≠j := by rintro rfl; omega
  let t := Equiv.swap i j
  let s : Finset (Fin n) := (univ.erase i).erase j
  have pair (p : PermN n) : Below
      (orbitTerm A (move e i j) p + orbitTerm A (move e i j) (p*t))
      (orbitTerm A e p + orbitTerm A e (p*t)) := by
    let x := A (p i)
    let y := A (p j)
    let l := e j
    let d := e i-e j-2
    let rest := ∏ k∈s,(A (p k))^(e k)
    have he : e i=l+d+2 := by dsimp [l,d]; omega
    have he' : e i-1=l+d+1 := by omega
    have hm : move e i j i=l+d+1 := by simp [move,hij,he']
    have hm' : move e i j j=l+1 := by simp [move,l]
    have H (v : Fin n → ℕ) (hv : ∀ k∈s, v k = e k) :
        orbitTerm A v p = rest*(x^(v i)*y^(v j)) ∧
        orbitTerm A v (p*t) = rest*(y^(v i)*x^(v j)) := by
      have hrest : (∏ k∈s,(A (p k))^(v k)) = rest :=
        prod_congr rfl fun k hk => by rw [hv k hk]
      have hswap : (∏ k∈s,(A ((p*t) k))^(v k)) = rest := by
        apply prod_congr rfl
        intro k hk
        obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
          by simpa only [s,mem_erase] using hk)
        simp [t,Equiv.swap_apply_of_ne_of_ne hki hkj,hv k hk]
      constructor
      · exact (pair_prod _ hij).trans (by rw [hrest])
      · exact (pair_prod _ hij).trans (by rw [hswap]; simp [t,x,y])
    have H₀ := H e (fun _ _ => rfl)
    have H₁ := H (move e i j) (fun k hk => by
      obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
        by simpa only [s,mem_erase] using hk)
      simp [move,hki,hkj])
    have hr : Positive rest := Positive.prod _ _ fun k _ => (hp _).pow _
    have ord : Below x y ∨ Below y x := (le_total (p i) (p j)).imp (hchain _ _) (hchain _ _)
    have B := (transfer_pair x y l d (hp _) (hp _) ord).mul_right hr
    rw [H₁.1,H₁.2,H₀.1,H₀.2,hm,hm',he]
    simpa only [add_mul,mul_comm rest] using B
  intro m
  have H := sum_le_sum (fun p (_ : p ∈ (univ:Finset (PermN n))) => pair p m)
  simp only [coeff_add,sum_add_distrib] at H
  rw [sum_swap (fun p => (orbitTerm A (move e i j) p).coeff m) i j,
    sum_swap (fun p => (orbitTerm A e p).coeff m) i j] at H
  simp only [orbitSum,coeff_sum]
  linarith

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MvPolynomial

private theorem sum_pair {n : ℕ} (f : Fin n → ℕ) {i j : Fin n} (h : i≠j) :
    (∑ k,f k) = (∑ k ∈ (univ.erase i).erase j,f k) + (f i+f j) := by
  rw [←sum_erase_add _ f (mem_univ i), ←sum_erase_add _ f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  omega

private theorem move_pair {n : ℕ} (f : ℕ → ℕ) (e : Fin n → ℕ) {i j : Fin n} (h : i≠j) :
    (∑ k, f (move e i j k)) =
      (∑ k∈(univ.erase i).erase j,f (e k)) + (f (e i-1) + f (e j+1)) := by
  rw [sum_pair _ h]
  congr 1
  · apply sum_congr rfl
    intro k hk
    obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
      by simpa only [mem_erase] using hk)
    simp [move,hki,hkj]
  · simp [move,h]

private theorem both_sides {n r : ℕ} (e : Fin n → ℕ) (hm : ∑ k,e k = n*r)
    (hne : ¬ ∀ i, e i = r) : (∃ i, r< e i) ∧ ∃ j, e j< r := by
  classical
  obtain ⟨k,hk⟩ := not_forall.mp hne
  have hconst : ∑ _ : Fin n, r = n*r := by simp
  constructor
  · by_contra! h
    have hs := sum_lt_sum (g:=fun _ : Fin n => r) (s:=univ) (fun i _ => h i)
      ⟨k,mem_univ k,lt_of_le_of_ne (h k) hk⟩
    omega
  · by_contra! h
    have hs := sum_lt_sum (f:=fun _ : Fin n => r) (s:=univ) (fun i _ => h i)
      ⟨k,mem_univ k,lt_of_le_of_ne (h k) (Ne.symm hk)⟩
    omega

/-- Any exponent vector with average r dominates the balanced orbit. -/
theorem orbit_balanced {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤ j → Below (A i) (A j))
    (r : ℕ) (e : Fin n → ℕ) (hm : ∑i,e i=n*r) :
    Below (orbitSum A (fun _=> r)) (orbitSum A e) := by
  classical
  by_cases he : ∀ i, e i=r
  · rw [show e=(fun _=> r) from funext he]; exact Below.refl _
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := both_sides e hm he
  have hij : i≠j := by rintro rfl; omega
  have hsum : ∑ k, move e i j k = n*r := by
    have h := move_pair id e hij
    simp only [id_eq] at h
    rw [h,←hm,sum_pair e hij]
    omega
  have hdec : (∑ k,(move e i j k-r)) < ∑ k,(e k-r) := by
    rw [move_pair (fun l=> l-r) e hij,sum_pair (fun k=> e k-r) hij]
    omega
  exact (orbit_balanced A hp hchain r (move e i j) hsum).trans
    (orbit_transfer A hp hchain e i j (by omega))
termination_by ∑ k,(e k-r)
decreasing_by exact hdec

private theorem elem_perm {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (p : PermN n) (r : ℕ) :
    elem (List.ofFn fun i => A (p i)) r = elem (List.ofFn A) r := by
  rw [←selector_coeff,←selector_coeff]
  congr 1
  simp only [selector,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  exact Equiv.prod_comp p (fun i => 1+Polynomial.C (A i)*Polynomial.X)

private theorem sym_const {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (r : ℕ) :
    orbitSum A (fun _ => r) = (Fintype.card (PermN n):Poly σ)*(∏ i,A i)^r := by
  have H (p : PermN n) : orbitTerm A (fun _ => r) p = (∏ i,A i)^r := by
    unfold orbitTerm
    rw [Finset.prod_pow,Equiv.prod_comp p A]
  simp only [orbitSum,H,sum_const,card_univ,nsmul_eq_mul]

private theorem orbit_rectangles {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (r : ℕ) :
    (∑ t∈(univ : Finset (Fin n)).powersetCard r, orbitSum A (fun i=> if i∈t then n else 0)) =
      (Fintype.card (PermN n):Poly σ) * elem (List.ofFn fun i=> A i^n) r := by
  classical
  unfold orbitSum
  rw [sum_comm]
  have H (p : PermN n) :
      (∑ t∈(univ : Finset (Fin n)).powersetCard r,
        orbitTerm A (fun i => if i∈t then n else 0) p) =
      elem (List.ofFn fun i=> A i^n) r := by
    rw [←elem_perm (fun i=> A i^n) p,elem_ofFn]
    apply sum_congr rfl
    intro t _
    unfold orbitTerm
    calc
      _ = ∏ i, if i∈t then A (p i)^n else 1 := by
        apply prod_congr rfl; intro i _; split <;> simp_all
      _ = _ := by rw [←prod_filter]; simp
  simp only [H,sum_const,card_univ,nsmul_eq_mul]

/-- Rectangular Muirhead inequality for arbitrary coefficientwise ordered
nonnegative polynomial inputs, in the exact normalization required by H1. -/
theorem rectangular {n r : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤ j → Below (A i) (A j)) (hr : r≤ n) :
    Below ((∏ i,A i)^r)
      (C (1/(n.choose r:ℚ)) * ∑ t∈(univ : Finset (Fin n)).powersetCard r, ∏ i∈t,A i^n) := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard r
  have H (t : Finset (Fin n)) (ht : t∈S) :
      Below (orbitSum A (fun _=> r)) (orbitSum A (fun i=> if i∈t then n else 0)) := by
    apply orbit_balanced A hp hchain
    rw [←sum_filter]
    simp [(mem_powersetCard.mp ht).2,Nat.mul_comm]
  have Htot (m) := sum_le_sum (fun t (ht : t∈S) => H t ht m)
  have Hpoly : Below (∑ _t∈S,orbitSum A (fun _=> r))
      (∑ t∈S,orbitSum A (fun i=> if i∈t then n else 0)) := by
    intro m; simpa only [coeff_sum] using Htot m
  rw [show S=(univ : Finset (Fin n)).powersetCard r from rfl,orbit_rectangles,sym_const,
    sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul] at Hpoly
  intro m
  have h := Hpoly m
  simp only [←MvPolynomial.C_eq_coe_nat,coeff_C_mul] at h
  rw [coeff_C_mul,←elem_ofFn]
  have hcard : (0:ℚ) < Fintype.card (PermN n) := by exact_mod_cast Fintype.card_pos
  have hchoose : (0:ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos hr
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ hchoose]
  apply le_of_mul_le_mul_right (a:= (Fintype.card (PermN n):ℚ)) _ hcard
  linarith only [h]

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MvPolynomial

/-- Coefficientwise rectangular rounding on the cumulative variables of the
original problem. Its type is definitionally the R1.H1 premise. -/
theorem h1_original (n r : ℕ) (_ : 4≤ n) (hr : r< n) :
    let x : Fin n → Poly (Fin n) := fun k => ∑ i ∈ univ.filter (fun i => i≤ k),X i
    ∀ m, ((∏ i,x i)^r).coeff m ≤
      (C (1/(n.choose r:ℚ))* ∑ t ∈ univ.powersetCard r, ∏ i∈t,(x i)^n).coeff m := by
  let x : Fin n → Poly (Fin n) := fun k => ∑ i ∈ univ.filter (fun i => i≤ k),X i
  have hp (i) : Positive (x i) := Positive.sum _ _ fun k _ => Positive.var k
  have hchain (i j : Fin n) (hij : i≤ j) : Below (x i) (x j) := by
    intro m
    simp only [x,coeff_sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans hij⟩
    · exact fun k _ _ => Positive.var k m
  exact rectangular x hp hchain hr.le

end MO121687.Full

end

section

/- Imported R1 proofs are from the existing  reduction, commit
047ae02. The type below is copied from the registered MO 121687 statement. -/

/-!
# Rounding the product exponents in Delanoy's coefficient conjecture

Choose the first summand in the factors indexed by a proper subset S. The resulting monomial
has a common exponent b = 2(n - 1 - |S|) and an extra 2n at each index of S.
Choosing every first summand gives the same monomial as choosing none.

Write b = nq + r. H1 is the rectangular Muirhead comparison that bounds the common
remainder by the average over r-subsets. The rounded product then has degree 2n - 2 in
the ordered inputs A_i = x_i^n. H2 compares this smaller polynomial with the ordinary
power of their arithmetic mean. In dimension three the rounded right side at A = (0, 1, 1)
is 5/24, exceeding the left side 16/81. The proof therefore expands the original polynomial
directly in that dimension.

Ewan Delanoy posed the original question at https://mathoverflow.net/questions/121687.
H1 uses the exponent comparison from R. F. Muirhead's symmetric-mean inequality.
See https://doi.org/10.1017/S001309150003460X.
-/

namespace OMA.R_mo_121687_R1_rootcopy
open MvPolynomial
open scoped BigOperators

/-- Round the equal exponents r to n on a uniformly chosen r-subset. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 4 ≤ n → r < n →
    let x : Fin n → MvPolynomial (Fin n) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
    ∀ m, ((∏ i, x i)^r).coeff m ≤
      (C (1 / (n.choose r : ℚ)) *
        ∑ T ∈ Finset.univ.powersetCard r, ∏ i ∈ T, (x i)^n).coeff m

end OMA.R_mo_121687_R1_rootcopy

namespace MO121687.Full

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

end MO121687.Full

end

section

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

end MO121687.Full

end

section

namespace MO121687.Full
open Finset

end MO121687.Full

end

section

namespace MO121687.Full
open Finset

end MO121687.Full

end

section

namespace MO121687.TopHinge

open Finset

end MO121687.TopHinge

end

section

namespace MO121687.TopHinge

open Finset

end MO121687.TopHinge

end

section

namespace MO121687.Full
open Finset
open MO121687.TopHinge

end MO121687.Full

end

section

namespace MO121687.Full

end MO121687.Full

end

section

namespace MO121687.Full
open MvPolynomial Finset

end MO121687.Full

end

section

namespace MO121687.TopHinge

end MO121687.TopHinge

namespace MO121687.Full
open MO121687.TopHinge

end MO121687.Full

end

section

namespace MO121687.Full

end MO121687.Full

end

section

/-! Integer certificates for signed upper-set mass on finite rectangular grids. -/

namespace MO121687.GridDP

open MO121687.TopOrder
open scoped BigOperators

abbrev Grid := ℕ → ℕ → ℤ

/-- Weight of a row suffix, including the empty suffix when the cutoff is the width. -/
def suffix (b : ℕ) (w : Grid) (i c : ℕ) : ℤ :=
  ∑ j ∈ Finset.range b, if c ≤ j then w i j else 0

/-- Local Bellman inequalities. A candidate potential can be computed or supplied. -/
def Valid (a b : ℕ) (w p : Grid) : Prop :=
  (∀ j ∈ Finset.range (b+1), p 0 j ≤ 0) ∧
  (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range b, p (i+1) j ≤ p (i+1) (j+1)) ∧
  (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range (b+1),
    p (i+1) j ≤ p i j + suffix b w i j) ∧
  0 ≤ p a 0

instance (a b : ℕ) (w p : Grid) : Decidable (Valid a b w p) := by
  unfold Valid
  infer_instance

end MO121687.GridDP

end

section

/-! Directly verified row scan for fast computation of an upper-set minimum. -/

namespace MO121687.GridDP.Fast

open MO121687.TopOrder
open Finset

def read (a : Array ℤ) (j : ℕ) := a[j]?.getD 0

structure State where
  cost : ℤ
  values : Array ℤ

end MO121687.GridDP.Fast

end

section

/-! Executable integer checks for the direct gaps in the two-subset top group. -/

namespace MO121687.TopBox

open MO121687.TopOrder MO121687.GridDP
open scoped BigOperators

def weight (a : Array ℕ) (i : ℕ) : ℕ := a[i]?.getD 0

end MO121687.TopBox

end

section

/-! Likelihood comparison of finite hypergeometric marginals with reference weights. -/

namespace MO121687.TopBox
open MO121687.TopOrder
open scoped BigOperators

/-- At each grid edge, check a linear inequality at the minimum dimension N
and its asymptotic slope. The success proportion lower bound is K / m. -/
def RefOK (N m K g : ℕ) (r : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.range (g+1), 0 < r i) ∧
  ∀ i ∈ Finset.range g,
    let A := r (i+1)*(i+1)
    let B := r i*(g-i)
    A*m ≤ (A+B)*K ∧ (A*N+B*i)*m ≤ (A+B)*(K*N) + A*(g-i-1)*m

instance (N m K g : ℕ) (r : ℕ → ℕ) : Decidable (RefOK N m K g r) := by
  unfold RefOK
  infer_instance

end MO121687.TopBox

end

section

namespace MO121687.TopBox
open MO121687.TopOrder MO121687.TopHinge MO121687.Full
open Finset

end MO121687.TopBox

end

section

namespace MO121687.CertifiedChoose

/-- Factorials at integral multiples of eight from 0 to 224. -/
private def anchors : Array ℕ := #[
  1,
  40320,
  20922789888000,
  620448401733239439360000,
  263130836933693530167218012160000000,
  815915283247897734345611269596115894272000000000,
  12413915592536072670862289047373375038521486354677760000000000,
  710998587804863451854045647463724949736497978881168458687447040000000000000,
  126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000,
  61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000000,
  71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000000,
  185482642257398439114796845645546284380220968949399346684421580986889562184028199319100141244804501828416633516851200000000000000000000,
  991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000,
  10299016745145627623848583864765044283053772454999072182325491776887871732475287174542709871683888003235965704141638377695179741979175588724736000000000000000000000000,
  197450685722107402353682037275992488341277868034975337796656295094902858969771811440894224355027779366597957338237853638272334919686385621811850780464277094400000000000000000000000000,
  6689502913449127057588118054090372586752746333138029810295671352301633557244962989366874165271984981308157637893214090552534408589408121859898481114389650005964960521256960000000000000000000000000000,
  385620482362580421735677065923463640617493109590223590278828403276373402575165543560686168588507361534030051833058916347592172932262498857766114955245039357760034644709279247692495585280000000000000000000000000000000,
  36590428819525486576897272205198933454286172951815726156123815101405189582089242773975735166401987907830880230417721361838572072126683305250473185240276110436058808776620558462614334914409164842205184000000000000000000000000000000000,
  5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000,
  1311335885683452545606724671234717114812066337360530535517850322123143438073451583919041137664075741408695380032997797693941515774560206746511801745944803272028082373781327597985875600530292778666649126180654062559672830333592535040000000000000000000000000000000000000,
  471472363599206132240694321176194377951192623045460204976904578317542573467421580346978030238114995699562728104819596262106947389303901748942909887857509625114880781313585012959529941660203611234871833992565791817698209861793313332044734813700096000000000000000000000000000000000000000,
  252607574497319838753801886917134114678628321660161899636045172255501630469951484784279524860515748677740723676917456344471493998101035608260664837215715659672830848592352788164518364067464570288846442542901808782229015393754650015551921726612213033664926565007360000000000000000000000000000000000000000,
  197903110431089593781523349201027948917123035651341137489024816374078433104458659211158835472420542693898110922165988275858968674058568071585243060450987108613508803599172370973670818494109816573853124770653833923665200268368491678853380911534764814405201861230320955810392309760000000000000000000000000000000000000000000,
  222838537954982745247605724535360168027834983462910692423250174342678484642385413049022198925438228887221917358693265932135721906864890352653834946279054097997205240028170467609365663179710268540256280194835590525207409333795988386246815815268464000063598852082447047816427717217400374445264076800000000000000000000000000000000000000000000,
  354996793146960497053355363383973425965094809743694491885455534984190204750249968830591340591162785093141951525209177997501478084577063512837513105442388103085116949108248219929177667335850225156399124325817472036634653562449665740610033707601842063277098323069015230061026956365247457276593902258859903874498560000000000000000000000000000000000000000000000,
  788657867364790503552363213932185062295135977687173263294742533244359449963403342920304284011984623904177212138919638830257642790242637105061926624952829931113462857270763317237396988943922445621451664240254033291864131227428294853277524242407573903240321257405579568660226031904170324062351700858796178922222789623703897374720000000000000000000000000000000000000000000000000,
  2411110054505276003287178952912926704433581813332627467813915186196046651455917296601717225147292639662070296572747608299698351018215565483049788700538864005230665237495666243134657872851199819242695279984073839546859936790286408694834076068837074389966872402587064994175352412260139989828878606080923918312486045985724785755863845341313263206400000000000000000000000000000000000000000000000000,
  10020433703146107793945530580431357292843659510789309313207995121373860606589847385945865560132189286729581631646771816292076748699480508994205891351735346846175840399711009180476263461053865430706302603038547814701315906976472960428480208333486967446000761264392925098038248675260009865190052218097905890960111329206361438189114736515107632937864524405156085760000000000000000000000000000000000000000000000000000,
  55971593537537760404604573101364593176499404892579159768377152549395149245330647483833277915864388784447820896631966823753514906972682973565755801329326510071918742943565354051665634790924674413411085992886622125541764634019891159167420086648483483701916733257620551762703648325379440730697875571890344334786574299450407459134155346330065961388198972801957484316615567463363379200000000000000000000000000000000000000000000000000000
]

private def anchor (i : ℕ) : ℕ := anchors[i]?.getD 0

/-- A cached factorial with at most seven residual factors through n=228. -/
def factorial (n : ℕ) : ℕ :=
  if n≤228 then anchor (n/8) * (8*(n/8)+1).ascFactorial (n%8) else Nat.factorial n

/-- An exact factorial-quotient binomial on every pair of naturals. -/
def choose (n k : ℕ) : ℕ :=
  if k≤ n then factorial n / (factorial k * factorial (n-k)) else 0

end MO121687.CertifiedChoose

end

section

namespace MO121687.TopBox
open MO121687.TopOrder MO121687.GridDP
open Finset

def cachedGap (g d u v : ℕ) : ℤ :=
  let L := 2*u+v
  let c := MO121687.CertifiedChoose.choose
  (((g-1)^d*g^2*c L d : ℕ) : ℤ) -
    ((g^d*((g-u)*(g-v)*c L d + u*(g-v)*c (L-2) d +
      (g-u)*v*c (L-1) d + u*v*c (L-3) d) : ℕ) : ℤ)

end MO121687.TopBox

end

section

end

section

end

section

end

section

end

section

end

section

namespace MO121687.TopBox

end MO121687.TopBox

end

section

namespace MO121687.TopBox

end MO121687.TopBox

end

section

namespace MO121687.TopBox

end MO121687.TopBox

end

section

namespace MO121687.TopBox
open MO121687.Full

end MO121687.TopBox

end

section

namespace MO121687.Full

end MO121687.Full

end

section

namespace MO121687.Full

end MO121687.Full

end

section

namespace MO121687.TopBox
open MO121687.TopOrder
open Finset

/-- A finite edge check with indices translated into the reference core. -/
def SliceOK (n s g a h : ℕ) (r : Array ℕ) : Prop :=
  (∀ j ∈ range h, 0 < weight r j) ∧ ∀ j ∈ range (h-1),
    let i := a+j
    g-i ≤ n-s → weight r (j+1)*((i+1)*(n-s-(g-i)+1)) ≤ weight r j*((s-i)*(g-i))

instance (n s g a h : ℕ) (r : Array ℕ) : Decidable (SliceOK n s g a h r) := by
  unfold SliceOK; infer_instance

end MO121687.TopBox

end

section

namespace MO121687.FiniteGrid

structure Record where
  g : ℕ
  a : ℕ
  c : ℕ
  h : ℕ
  w : ℕ
  capU : ℕ
  capV : ℕ
  us : Array ℕ
  vs : Array ℕ
  pointwise : Bool
  deriving Inhabited

end MO121687.FiniteGrid

end

section

namespace MO121687.FiniteGrid
open MO121687.TopBox

/-- Geometric support and ratio conditions on a reference rectangle. -/
structure License (n k g : ℕ) (r : Record) : Prop where
  group : r.g=g
  hpos : 0< r.h
  wpos : 0< r.w
  htop : r.a+r.h≤ g+1
  wtop : r.c+r.w≤ g+1
  lowU : r.a≤ g-k
  lowV : r.c≤ g-(n-(2*k-2))
  highU : min g (n-k)< r.a+r.h ∨ r.capU< r.a+r.h
  highV : min g (2*k-2)< r.c+r.w ∨ r.capV< r.c+r.w
  ratio : r.pointwise=false →
    SliceOK n (n-k) g r.a r.h r.us ∧ SliceOK n (2*k-2) g r.c r.w r.vs

structure Segment where
  idx : ℕ
  low : ℕ
  high : ℕ
  deriving Inhabited

end MO121687.FiniteGrid

end

section

namespace MO121687.FiniteGrid

/-- Local array indices of the reference rectangles that can occur below
the moderate-dimension threshold. -/
def Active (g i : ℕ) : Prop :=
  g≤34 ∨ (g=35 ∧ i<21) ∨ (g=36 ∧ i<18) ∨ (g=37 ∧ i<17)

instance (g i : ℕ) : Decidable (Active g i) := by unfold Active; infer_instance

end MO121687.FiniteGrid

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

end

section

namespace MO121687.Full
open Finset MvPolynomial

def weight (w : Array ℕ) (i j : ℕ) : ℕ := w[5*i+j]?.getD 0

abbrev Bits := ℕ×ℕ
def bits : Finset Bits := range 2 ×ˢ range 2
end MO121687.Full

end

section

/-!
An exact coefficient-extraction recurrence for a product of nested sums.
This is a research helper for MO 121687, not a proof of that conjecture.
The variables are peeled in the order that appears in only the first remaining sum.
-/

namespace MO121687.CoefficientKernel

open MvPolynomial
open scoped BigOperators

noncomputable section

def sumVars (n : ℕ) : MvPolynomial (Fin n) ℚ := ∑ i, X i

def tower : (n : ℕ) → (Fin n → ℕ) → MvPolynomial (Fin n) ℚ
  | 0, _ => 1
  | n + 1, e => sumVars (n + 1) ^ e 0 *
      rename Fin.succ (tower n (fun i => e i.succ))

end
end MO121687.CoefficientKernel

end

section

namespace MO121687.ThreeCoefficients
open MvPolynomial Finset
open MO121687.CoefficientKernel MO121687.Full

abbrev P3 := MvPolynomial (Fin 3) ℚ

noncomputable def index (k j l : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.cons k (Finsupp.cons j (Finsupp.cons l 0))

@[simp] theorem index_zero (k j l : ℕ) : index k j l 0 = k := by simp [index]
@[simp] theorem index_one (k j l : ℕ) : index k j l 1 = j := by
  change (Finsupp.cons k (Finsupp.cons j (Finsupp.cons l 0))) (0:Fin 2).succ = j
  rw [Finsupp.cons_succ,Finsupp.cons_zero]
@[simp] theorem index_two (k j l : ℕ) : index k j l 2 = l := by
  change (Finsupp.cons k (Finsupp.cons j (Finsupp.cons l 0))) (1:Fin 2).succ = l
  rw [Finsupp.cons_succ]
  change (Finsupp.cons j (Finsupp.cons l 0)) (0:Fin 1).succ = l
  rw [Finsupp.cons_succ,Finsupp.cons_zero]

theorem tower_three (a b c : ℕ) :
    tower 3 ![c,b,a] =
      (X (0:Fin 3)+X 1+X 2)^c * (X 1+X 2)^b * X 2^a := by
  simp [tower,sumVars,Fin.sum_univ_succ,map_sum,map_pow,mul_assoc,add_assoc]

noncomputable def linear (a b c : ℚ) : P3 := C a*X 0+C b*X 1+C c*X 2

end MO121687.ThreeCoefficients

end

section

namespace MO121687.Full
open Finset MvPolynomial
open MO121687.ThreeCoefficients (P3 tower_three linear)
open MO121687.CoefficientKernel (tower)

private abbrev degree (n : ℕ) := 2*n-2

end MO121687.Full

end

section

namespace MO121687.ThreeCertificate
open Finset
open scoped BigOperators

def degree (n : ℕ) : ℕ := 2*n-2
def weight (w : Array ℕ) (i j : ℕ) : ℕ := w[5*i+j]?.getD 0

end MO121687.ThreeCertificate

end

section

namespace MO121687.ThreeCertificate
open MvPolynomial Finset
open MO121687.CoefficientKernel MO121687.ThreeCoefficients MO121687.Full

end MO121687.ThreeCertificate

end

section

namespace MO121687.Full

end MO121687.Full

end

section

end

section

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open ThreeCertificate

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.ThreeData
open Finset

end MO121687.ThreeData

end

section

namespace MO121687.Full
open ThreeData

end MO121687.Full

end

section

namespace MO121687.FiniteGrid.Packed

/-- Wide radix packed integer costs for all degrees at once. -/
structure Param where
  bits : ℕ
  base : ℕ
  limit : ℕ
  guard : ℕ
  pad : ℕ

def wt (r : Record) (i j : ℕ) :=
  if r.pointwise then 1 else r.us[i]?.getD 0 * r.vs[j]?.getD 0

def atom (p : Param) (r : Record) (i j : ℕ) : ℕ × ℕ :=
  let g := r.g
  let u := r.a+i
  let v := r.c+j
  let L := 2*u+v
  let A := 1+(g-1)*p.base
  let B := 1+g*p.base
  let w := wt r i j
  (w*g^2*A^L, w*((g-u)*(g-v)*B^L+u*(g-v)*B^(L-2)+(g-u)*v*B^(L-1)+u*v*B^(L-3)))

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.GridDP.Fast

/-- Local cell equations for an externally suggested row. Values in both arrays
use reversed column order. Verification is linear in the width. -/
def CellRow (b : ℕ) (w : ℕ → ℤ) (prev next q : Array ℤ) : Prop :=
  next.size = b+1 ∧ read q 0 = 0 ∧ read next 0 = read prev 0 ∧
  ∀ k ∈ Finset.range b,
    read q (k+1) = read q k + w (b-1-k) ∧
    read next (k+1) = min (read next k) (read prev (k+1) + read q (k+1))

instance (b : ℕ) (w : ℕ → ℤ) (prev next q : Array ℤ) : Decidable (CellRow b w prev next q) := by
  unfold CellRow
  infer_instance

end MO121687.GridDP.Fast

end

section

end

section

namespace MO121687.FiniteGrid.Packed
open MO121687.GridDP

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.Radix

open Finset

end MO121687.Radix

end

section

namespace MO121687.FiniteGrid.Packed
open MO121687.Radix

abbrev slots (g : ℕ) := 3*g+1
end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed
open Finset
open MO121687.TopBox (cachedGap)

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed
open MO121687.Radix MO121687.TopBox Finset

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed
open MO121687.Radix MO121687.GridDP

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed
open MO121687.GridDP MO121687.Radix

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

namespace MO121687.FiniteGrid.Packed

end MO121687.FiniteGrid.Packed

end

section

end

section

namespace MO121687.Full

end MO121687.Full

end

/-- Step H1 is the root proof's own theorem `MO121687.Full.h1_original`, whose type the root documents as
definitionally the R1.H1 premise (its own copy of R1, whose H1 text equals the imported one, consumes it as H1). -/
theorem OMA.solution : OMA.R_mo_121687_R1.H1 :=
  MO121687.Full.h1_original
