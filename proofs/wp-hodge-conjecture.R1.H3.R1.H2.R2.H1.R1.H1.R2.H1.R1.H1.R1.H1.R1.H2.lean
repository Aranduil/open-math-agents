import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

noncomputable section
namespace Noeth06
open scoped Classical BigOperators Pointwise
open Submodule
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {W U V : Submodule ℂ A} {a b c : ℕ} {x y : A}

lemma mm {W' U' : Submodule ℂ A} (h : W ≤ W') (t : U ≤ U') : W * U ≤ W' * U' :=
  Submodule.mul_le.mpr fun _ hw _ hu => Submodule.mul_mem_mul (h hw) (t hu)

lemma pp (h : U ≤ W) (n : ℕ) : U ^ n ≤ W ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [_root_.pow_succ,_root_.pow_succ];exact mm ih h

lemma longer (hw : (1 : A) ∈ W) (h : a ≤ b) : W ^ a ≤ W ^ b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [_root_.pow_add]
  have m : 1 ≤ W ^ t := Submodule.one_le.mpr (by
    simpa using Submodule.pow_mem_pow W hw t)
  exact le_trans (mul_one _).ge (mm le_rfl m)

/-- Part of degree n containing a factor from the smaller space. -/
def low (W U : Submodule ℂ A) : ℕ → Submodule ℂ A
  | 0 => ⊥
  | n+1 => U * W ^ n

lemma low_one (W U : Submodule ℂ A) : low W U 1 = U := by simp [low]

lemma low_mul (W U : Submodule ℂ A) (a b : ℕ) :
    low W U a * W ^ b ≤ low W U (a+b) := by
  cases a with
  | zero => simp [low]
  | succ a =>
    rw [Nat.succ_add,low,low,_root_.pow_add,mul_assoc]

structure Leading (W U : Submodule ℂ A) (n : ℕ) (x y : A) : Prop where
  l : x ∈ W ^ n
  r : y ∈ W ^ n
  small : x - y ∈ low W U n

lemma Leading.one (W U : Submodule ℂ A) : Leading W U 0 1 1 := by
  have e : (1 : A) ∈ (1 : Submodule ℂ A) := Submodule.one_le.mp le_rfl
  exact ⟨by rw [_root_.pow_zero];exact e,by rw [_root_.pow_zero];exact e,by simp⟩

lemma Leading.step (l : x ∈ W) (r : y ∈ W) (h : x-y ∈ U) : Leading W U 1 x y :=
  ⟨by simpa,by simpa,by rwa [low_one]⟩

lemma Leading.mul {z w : A} (f : Leading W U a x y) (g : Leading W U b z w) :
    Leading W U (a+b) (x*z) (y*w) := by
  constructor
  · rw [_root_.pow_add]; exact Submodule.mul_mem_mul f.l g.l
  · rw [_root_.pow_add]; exact Submodule.mul_mem_mul f.r g.r
  rw [show x*z - y*w = (x-y)*z + (z-w)*y by ring]
  apply Submodule.add_mem
  · exact low_mul _ _ _ _ (Submodule.mul_mem_mul f.small g.l)
  rw [add_comm a b]
  exact low_mul _ _ _ _ (Submodule.mul_mem_mul g.small f.r)

lemma Leading.pow (f : Leading W U 1 x y) (n : ℕ) :
    Leading W U n (x^n) (y^n) := by
  induction n with
  | zero => simpa using Leading.one W U
  | succ n ih => rw [_root_.pow_succ,_root_.pow_succ];exact ih.mul f

lemma lead_product {ι : Type} (s : Finset ι) {n : ι → ℕ} {f g : ι → A}
    (h : ∀ i, Leading W U (n i) (f i) (g i)) :
    Leading W U (∑ i ∈ s, n i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => simpa using Leading.one W U
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

end Noeth06
end

noncomputable section
namespace Noeth06
open scoped Classical BigOperators Pointwise
open Submodule
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {W U V : Submodule ℂ A} {a b c : ℕ} {x y : A}

abbrev Box (k r : ℕ) := Fin (k+1) → Fin (r+1)
variable {k r : ℕ}

def wt (p : Box k r) := ∑ i, (p i).val
def mon (u : Fin (k+1) → A) (p : Box k r) : A := ∏ i, u i ^ (p i).val

lemma wt_bound (p : Box k r) : wt p ≤ (k+1)*r := by
  unfold wt
  calc
    _ ≤ ∑ _ : Fin (k+1), r := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (p i).isLt
    _ = _ := by simp

/-- A nonzero polynomial in the exponent box is nonzero in some direction
    whose pivot coordinate is nonzero as well. -/
lemma direction (c : Box k r → ℂ) (h : ∃ p, c p ≠ 0) :
    ∃ α : Fin (k+1) → ℂ, α 0 ≠ 0 ∧ ∑ p, c p * mon α p ≠ 0 := by
  obtain ⟨p,hp⟩ := h
  let e : Box k r → (Fin (k+1) →₀ ℕ) :=
    fun q => Finsupp.equivFunOnFinite.symm (fun i => (q i).val)
  have inj : Function.Injective e := by
    intro q t hqt
    funext i
    exact Fin.ext (congrArg (fun z : Fin (k+1) →₀ ℕ => z i) hqt)
  let P : MvPolynomial (Fin (k+1)) ℂ := ∑ q, MvPolynomial.monomial (e q) (c q)
  have nz : P ≠ 0 := by
    intro h0
    have hh : MvPolynomial.coeff (e p) P = c p := by
      simp [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,inj.eq_iff]
    exact hp (by simpa [h0] using hh.symm)
  by_contra! h0
  apply mul_ne_zero (MvPolynomial.X_ne_zero 0) nz
  apply MvPolynomial.funext
  intro α
  rw [map_mul,MvPolynomial.eval_X,map_zero]
  by_cases hz : α 0 = 0
  · exact mul_eq_zero_of_left hz _
  apply mul_eq_zero_of_right
  unfold P
  rw [map_sum]
  refine Eq.trans ?_ (h0 α hz)
  apply Finset.sum_congr rfl
  intro q _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun i => _root_.pow_zero _)]
  rfl

lemma lead_mon {u : Fin (k+1) → A} {α : Fin (k+1) → ℂ}
    (hu : ∀ i, u i ∈ W) (hx : x ∈ W) (herr : ∀ i, u i - α i • x ∈ U)
    (p : Box k r) :
    Leading W U (wt p) (mon u p) (mon α p • x ^ wt p) := by
  have h := lead_product Finset.univ
    (fun i => (Leading.step (hu i) (W.smul_mem _ hx) (herr i)).pow (p i).val)
  simpa only [wt,mon,smul_pow,Finset.prod_smul,Finset.prod_pow_eq_pow_sum] using h

end Noeth06
end

noncomputable section
namespace Noeth06
open scoped Classical BigOperators Pointwise
open Submodule
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {W U V : Submodule ℂ A} {a b c : ℕ} {x y : A}

variable {k r : ℕ}

def Depends (W : Submodule ℂ A) (k r : ℕ) : Prop :=
  ∀ u : Fin (k+1) → A, (∀ i, u i ∈ W) →
    ¬ LinearIndependent ℂ (fun p : Box k r => mon u p)

lemma below (hu : (1 : A) ∈ U) (hw : (1 : A) ∈ W) (hlt : a < b) :
    W ^ a ≤ low W U b := by
  cases b with
  | zero => omega
  | succ b =>
    rw [low]
    exact (longer hw (Nat.le_of_lt_succ hlt)).trans
      ((one_mul _).ge.trans (mm (Submodule.one_le.mpr hu) le_rfl))

/-- Use the highest total degree of an actual relation.  Lower degrees already
    have a factor from U because U contains the unit. -/
lemma relation (hw : (1 : A) ∈ W) (dep : Depends W k r)
    (u : Fin (k+1) → A) (hu : ∀ i, u i ∈ W) :
    ∃ (d : ℕ) (α : Fin (k+1) → ℂ), d ≤ (k+1)*r ∧ α 0 ≠ 0 ∧
      ∀ (U : Submodule ℂ A) (x : A), (1 : A) ∈ U → x ∈ W →
        (∀ i, u i - α i • x ∈ U) → x ^ d ∈ low W U d := by
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp (dep u hu)
  let S := Finset.univ.filter fun q => c q ≠ 0
  have ne : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image S wt ne
  let d := wt p
  let C : Box k r → ℂ := fun q => if wt q = d then c q else 0
  have hn : C p ≠ 0 := by simpa [C,d] using (Finset.mem_filter.mp hp).2
  obtain ⟨α,hα,he⟩ := direction C ⟨p,hn⟩
  refine ⟨d,α,wt_bound p,hα,?_⟩
  intro U x h1 hx herr
  let e := ∑ q, C q * mon α q
  have h : (∑ q, c q • mon u q) - e • x ^ d ∈ low W U d := by
    unfold e
    rw [Finset.sum_smul,← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro q _
    have l := lead_mon hu hx herr q
    by_cases hq : wt q = d
    · rw [show C q = c q by simp [C,hq],← hq]
      simpa only [smul_sub,mul_smul] using (low W U _).smul_mem (c q) l.small
    rw [show C q = 0 by simp [C,hq], zero_mul,zero_smul,sub_zero]
    by_cases hcq : c q = 0
    · simp [hcq]
    have lt : wt q < d := lt_of_le_of_ne
      (hm q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcq⟩)) hq
    exact (low W U d).smul_mem _ (below h1 hw lt l.l)
  rw [hc,zero_sub] at h
  simpa only [inv_smul_smul₀ (show e ≠ 0 from he)] using
    (low W U d).smul_mem e⁻¹ ((low W U d).neg_mem_iff.mp h)

end Noeth06
end

noncomputable section
namespace Noeth06
open scoped Classical BigOperators Pointwise
open Submodule
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {W U V : Submodule ℂ A} {a b c : ℕ} {x y : A}

/-- Reduction with a specified reduction number. -/
def Red (W U : Submodule ℂ A) (b : ℕ) : Prop := W ^ (b+1) ≤ U * W ^ b

lemma modulo_low (hx : x ∈ W) (h : W ≤ U ⊔ (ℂ ∙ x)) (n : ℕ) :
    W ^ n ≤ low W U n ⊔ (ℂ ∙ (x ^ n)) := by
  induction n with
  | zero => simp [low, Submodule.one_eq_span]
  | succ n ih =>
    rw [_root_.pow_succ W]
    refine le_trans (mm ih le_rfl) ?_
    rw [Submodule.sup_mul]
    apply sup_le
    · refine le_trans ?_ le_sup_left
      simpa only [_root_.pow_one] using low_mul W U n 1
    refine le_trans (mm le_rfl h) ?_
    rw [Submodule.mul_sup]
    apply sup_le
    · refine le_trans ?_ le_sup_left
      rw [_root_.mul_comm,low]
      exact mm le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr
        (Submodule.pow_mem_pow W hx n))
    refine le_trans ?_ le_sup_right
    rw [Submodule.span_mul_span,Set.singleton_mul_singleton,_root_.pow_succ]

lemma red_one (hx : x ∈ W) (h : W ≤ U ⊔ (ℂ ∙ x))
    (hpow : x ^ a ∈ low W U a) (hle : a ≤ b) : Red W U b := by
  have hp : W ^ a ≤ low W U a := (modulo_low hx h a).trans
    (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr hpow))
  suffices hw : W ^ (b+1) ≤ low W U (b+1) from hw
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show a ≤ b+1 by omega)
  rw [ht,_root_.pow_add]
  exact (mm hp le_rfl).trans (low_mul _ _ _ _)

lemma Red.iter (h : Red W U b) (t : ℕ) : W ^ (t+b) ≤ U ^ t * W ^ b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_add,_root_.pow_succ W (t+b)]
    refine le_trans (mm ih le_rfl) ?_
    rw [mul_assoc,← _root_.pow_succ,_root_.pow_succ U,mul_assoc]
    exact mm le_rfl h

lemma Red.trans (h : Red W U b) (g : Red U V c) (hu : U ≤ W) : Red W V (c+b) := by
  unfold Red
  rw [show c+b+1 = c+1+b by omega]
  refine (h.iter (c+1)).trans ?_
  refine (mm g le_rfl).trans ?_
  rw [mul_assoc,_root_.pow_add]
  exact mm le_rfl (mm (pp hu c) le_rfl)

end Noeth06
end

noncomputable section
namespace Noeth06
open scoped Classical BigOperators Pointwise
open Submodule
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {W U V : Submodule ℂ A} {a b c : ℕ} {x y : A}

variable {m k r : ℕ}

def letters (y : Fin m → A) (o : Option (Fin m)) := o.elim 1 y
def space (y : Fin m → A) : Submodule ℂ A := span ℂ (Set.range (letters y))

lemma unit_mem (y : Fin m → A) : (1 : A) ∈ space y := subset_span ⟨none,rfl⟩

lemma coord_mem (y : Fin m → A) (j : Fin m) : y j ∈ space y :=
  subset_span ⟨some j,rfl⟩

lemma space_le (y : Fin m → A) (h1 : (1 : A) ∈ W) (h : ∀ i, y i ∈ W) :
    space y ≤ W := by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  cases j with
  | none => exact h1
  | some i => exact h i

def incl (h : m ≤ k) (i : Fin m) : Fin k := ⟨i.val,lt_of_lt_of_le i.isLt h⟩
lemma incl_inj (h : m ≤ k) : Function.Injective (incl h) :=
  fun _ _ he => Fin.ext (congrArg (fun i : Fin k => i.val) he)

lemma pad (y : Fin m → A) (h : m ≤ k) (b : ℕ) :
    ∃ v : Fin k → A, Red (space y) (space v) b := by
  let v := Function.extend (incl h) y (fun _ => 0)
  have hv : space y ≤ space v := by
    apply space_le _ (unit_mem _)
    intro i
    simpa only [v,(incl_inj h).extend_apply] using coord_mem v (incl h i)
  refine ⟨v,?_⟩
  unfold Red
  rw [_root_.pow_succ']
  exact mm hv le_rfl

lemma eliminate (y : Fin (m+1) → A) (h : k+1 ≤ m+1) (dep : Depends (space y) k r) :
    ∃ z : Fin m → A, space z ≤ space y ∧ Red (space y) (space z) ((k+1)*r) := by
  let u : Fin (k+1) → A := fun i => y (incl h i)
  obtain ⟨d,α,hd,ha,hrel⟩ := relation (unit_mem y) dep u (fun i => coord_mem y _)
  let τ := Function.extend (incl h) α (fun _ => 0)
  let w := (α 0)⁻¹ • y 0
  let z : Fin m → A := fun j => y j.succ - τ j.succ • w
  have hw : w ∈ space y := (space y).smul_mem _ (coord_mem _ _)
  have hz : space z ≤ space y := space_le z (unit_mem _) (fun j =>
    (space y).sub_mem (coord_mem _ _) ((space y).smul_mem _ hw))
  have hτ : ∀ i, τ (incl h i) = α i := (incl_inj h).extend_apply _ _
  have hall : ∀ j, y j - τ j • w ∈ space z := by
    intro j
    refine Fin.cases ?_ (fun i => coord_mem z i) j
    have hh : τ 0 = α 0 := hτ 0
    simp only [hh,w,smul_inv_smul₀ ha,sub_self,zero_mem]
  have hp : w ^ d ∈ low (space y) (space z) d := by
    apply hrel _ _ (unit_mem _) hw
    intro i
    rw [← hτ i]
    exact hall (incl h i)
  refine ⟨z,hz,red_one hw ?_ hp hd⟩
  apply space_le _ (Submodule.mem_sup_left (unit_mem z))
  intro j
  exact Submodule.mem_sup.mpr ⟨_,hall j,_,Submodule.smul_mem _ (τ j)
    (Submodule.mem_span_singleton_self w),sub_add_cancel _ _⟩

/-- Repeated normalization, uniform in the ambient algebra and in the cloud. -/
lemma normalize_space (y : Fin m → A) (dep : Depends (space y) k r) :
    ∃ v : Fin k → A, Red (space y) (space v) (m*((k+1)*r)) := by
  induction m with
  | zero => exact pad y (Nat.zero_le _) _
  | succ m ih =>
    by_cases h : m+1 ≤ k
    · exact pad y h _
    obtain ⟨z,hz,red⟩ := eliminate y (by omega : k+1 ≤ m+1) dep
    obtain ⟨v,hv⟩ := ih z (fun u hu => dep u (fun i => hz (hu i)))
    rw [Nat.succ_mul]
    exact ⟨v,red.trans hv hz⟩

end Noeth06
end

noncomputable section
namespace Noeth06
open scoped Classical BigOperators Pointwise
open Submodule
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {W U V : Submodule ℂ A} {a b c : ℕ} {x y : A}

variable {I : Type} [Fintype I]

/-- Expand a product of two generating families on their Cartesian product. -/
lemma span_pairs {J : Type} (s : I → A) (t : J → A) :
    span ℂ (Set.range s) * span ℂ (Set.range t) =
      span ℂ (Set.range (fun q : I × J => s q.1 * t q.2)) := by
  rw [Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩

def word (s : I → A) (d : ℕ) (w : Fin d → I) : A := ∏ i, s (w i)

lemma span_words (s : I → A) (d : ℕ) :
    (span ℂ (Set.range s)) ^ d = span ℂ (Set.range (word s d)) := by
  induction d with
  | zero =>
    rw [_root_.pow_zero,Submodule.one_eq_span]
    congr 1
    ext x
    constructor
    · intro hx
      refine ⟨Fin.elim0,?_⟩
      rw [Set.mem_singleton_iff.mp hx]
      simp [word]
    · rintro ⟨w,rfl⟩
      simp [word]
  | succ d ih =>
    rw [_root_.pow_succ',ih,span_pairs]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨i,w⟩,rfl⟩
      refine ⟨Fin.cons i w,?_⟩
      simp [word,Fin.prod_univ_succ]
    · rintro ⟨w,rfl⟩
      refine ⟨(w 0,fun j => w j.succ),?_⟩
      simp [word,Fin.prod_univ_succ]

lemma row (b : I → A) (hx : x ∈ V * span ℂ (Set.range b)) :
    ∃ p : I → A, (∀ j, p j ∈ V) ∧ ∑ j, p j * b j = x := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro z hz t ht
    obtain ⟨q,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ht
    refine ⟨fun j => q j • z,fun j => V.smul_mem _ hz,?_⟩
    simp only [Finset.mul_sum,mul_smul_comm,smul_mul_assoc]
  · intro x y hx hy
    obtain ⟨p,hp,rfl⟩ := hx
    obtain ⟨q,hq,rfl⟩ := hy
    exact ⟨fun j => p j+q j,fun j => V.add_mem (hp j) (hq j),
      by simp only [add_mul,Finset.sum_add_distrib]⟩

end Noeth06
end

noncomputable section
namespace Noeth06
open scoped Classical BigOperators Pointwise
open Submodule
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {W U V : Submodule ℂ A} {a b c : ℕ} {x y : A}

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

lemma lead_det (J R : Matrix I I A) (h : ∀ i j, Leading W U 1 (J i j) (R i j)) :
    J.det - R.det ∈ low W U (Fintype.card I) := by
  rw [Matrix.det_apply,Matrix.det_apply,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro σ _
  have hh : (∏ i, J (σ i) i) - (∏ i, R (σ i) i) ∈ low W U (Fintype.card I) := by
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.cast_id,mul_one]
      using (lead_product Finset.univ (fun i => h (σ i) i)).small
  rw [← smul_sub]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa only [hs,one_smul] using hh
  · simpa [hs,Units.smul_def] using (low W U (Fintype.card I)).neg_mem hh

/-- Determinant trick over the function algebra, including a possibly empty
    cloud. A unit entry in the generating tuple makes the annihilator zero. -/
lemma determinant (b : I → A) (i : I) (hi : b i = 1)
    (h : ∀ j, x * b j ∈ V * span ℂ (Set.range b)) :
    x ^ Fintype.card I ∈ low (V ⊔ (ℂ ∙ x)) V (Fintype.card I) := by
  choose p hp he using fun j => row b (h j)
  let P : Matrix I I A := Matrix.of p
  let J := x • (1 : Matrix I I A)
  have ker : (J-P) *ᵥ b = 0 := by
    rw [Matrix.sub_mulVec,sub_eq_zero]
    unfold J
    rw [Matrix.smul_mulVec,Matrix.one_mulVec]
    ext j
    exact (he j).symm
  have dz : (J-P).det = 0 := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    ker (i := i) (by rw [hi]; exact one_mem _)
  have H : ∀ j t, Leading (V ⊔ (ℂ ∙ x)) V 1 (J j t) ((J-P) j t) := by
    intro j t
    have hj : J j t ∈ V ⊔ (ℂ ∙ x) := by
      by_cases ht : j = t
      · simpa [J,Matrix.one_apply,ht] using
          (show x ∈ V ⊔ (ℂ ∙ x) from Submodule.mem_sup_right
            (Submodule.mem_span_singleton_self x))
      · simp [J,Matrix.one_apply,ht]
    have hm : P j t ∈ V := hp j t
    rw [Matrix.sub_apply]
    exact Leading.step hj (Submodule.sub_mem _ hj (Submodule.mem_sup_left hm))
      (by rw [sub_sub_cancel];exact hm)
  have t := lead_det J (J-P) H
  rw [dz,sub_zero] at t
  simpa only [J,Matrix.det_smul,Matrix.det_one,mul_one] using t

end Noeth06
end

noncomputable section
namespace Noeth06
open scoped Classical BigOperators Pointwise
open Submodule
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {W U V : Submodule ℂ A} {a b c : ℕ} {x y : A}

variable {k d : ℕ}

/-- The first letter is from the smaller space.  For all subsequent letters
    allow one extra variable (encoded by the outer none). -/
abbrev Key (k d : ℕ) := Option (Fin k) × (Fin d → Option (Option (Fin k)))

def stringOf (t : Key k d) : Fin (d+1) → Option (Option (Fin k)) :=
  Fin.cons (some t.1) t.2

def nr (t : Key k d) (o : Option (Option (Fin k))) :=
  (Finset.univ.filter fun i => stringOf t i = o).card

lemma nr_bound (t : Key k d) : nr t none < d+1 := by
  have h : (Finset.univ.filter fun i => stringOf t i = none) ⊂ Finset.univ := by
    refine ⟨Finset.filter_subset _ _,?_⟩
    intro ht
    have h0 := (Finset.mem_filter.mp (ht (Finset.mem_univ (0 : Fin (d+1))))).2
    simp [stringOf] at h0
  simpa [nr] using Finset.card_lt_card h

def qOf (t : Key k d) : Fin (d+1) := ⟨nr t none,nr_bound t⟩
def pOf (t : Key k d) (i : Fin k) : ℕ := nr t (some (some i))

lemma combined_bound (t : Key k d) :
    (qOf t).val + ∑ i, pOf t i ≤ d+1 := by
  have h : nr t none + (nr t (some none) + ∑ i, pOf t i) = d+1 := by
    have hh : ∑ o, nr t o = d+1 := by
      unfold nr
      rw [← Finset.card_eq_sum_card_fiberwise (f := stringOf t)
        (fun i _ => Finset.mem_univ _)]
      simp
    rw [Fintype.sum_option,Fintype.sum_option] at hh
    exact hh
  change nr t none + ∑ i, pOf t i ≤ d+1
  omega

def alphabet (v : Fin k → A) (x : A) (o : Option (Option (Fin k))) :=
  o.elim x (letters v)

lemma word_exp (v : Fin k → A) (x : A) (t : Key k d) :
    letters v t.1 * word (alphabet v x) d t.2 =
      (∏ i, v i ^ pOf t i) * x ^ (qOf t).val := by
  have h : (∏ i, alphabet v x (stringOf t i)) =
      ∏ o, alphabet v x o ^ nr t o := by
    rw [← Finset.prod_fiberwise' Finset.univ (stringOf t) (alphabet v x)]
    simp only [nr,Finset.prod_const]
  rw [Fin.prod_univ_succ,Fintype.prod_option,Fintype.prod_option] at h
  simp only [stringOf,Fin.cons_zero,Fin.cons_succ,alphabet,Option.elim_some,
    Option.elim_none,letters,one_pow,one_mul] at h
  rw [_root_.mul_comm _ (x ^ _)]
  exact h

end Noeth06
end

noncomputable section
namespace Noeth06
open scoped Classical BigOperators Pointwise
open Submodule
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {W U V : Submodule ℂ A} {a b c : ℕ} {x y : A}

variable {k m d : ℕ}

abbrev BasisIndex (m b : ℕ) := Fin b → Option (Fin m)

lemma integral (y : Fin m → A) (v : Fin k → A)
    (red : Red (space y) (space v) b) (hx : x ∈ space y) :
    x ^ Fintype.card (BasisIndex m b) ∈
      low (space v ⊔ (ℂ ∙ x)) (space v) (Fintype.card (BasisIndex m b)) := by
  let f := word (letters y) b
  have hb : (space y) ^ b = span ℂ (Set.range f) := span_words (letters y) b
  apply determinant f (fun _ => none)
  · simp [f,word,letters]
  intro j
  rw [← hb]
  apply red
  rw [_root_.pow_succ']
  apply Submodule.mul_mem_mul hx
  rw [hb]
  exact subset_span ⟨j,rfl⟩

lemma alphabet_span (v : Fin k → A) (x : A) :
    space v ⊔ (ℂ ∙ x) = span ℂ (Set.range (alphabet v x)) := by
  apply le_antisymm
  · apply sup_le
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact subset_span ⟨some i,rfl⟩
    exact (Submodule.span_singleton_le_iff_mem ..).mpr (subset_span ⟨none,rfl⟩)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  cases i with
  | none => exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  | some j => exact Submodule.mem_sup_left (show letters v j ∈ space v from
      subset_span ⟨j,rfl⟩)

lemma coefficients (v : Fin k → A) (x : A)
    (h : x ^ (d+1) ∈ low (space v ⊔ (ℂ ∙ x)) (space v) (d+1)) :
    ∃ c : Key k d → ℂ, ∑ t, c t • ((∏ j, v j ^ pOf t j) * x ^ (qOf t).val) =
        x ^ (d+1) := by
  rw [low,alphabet_span,span_words] at h
  unfold space at h
  rw [span_pairs] at h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  refine ⟨c,?_⟩
  simpa only [word_exp] using hc

end Noeth06
end

open Noeth06 Submodule
open scoped Classical BigOperators

/-- Effective linear normalization.  The exponent is the number of words of
    length (n+1)(k+1)r on the unit and the n+1 given coordinates. -/
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro n k r
  let b := (n+1)*((k+1)*r)
  let M := Fintype.card (BasisIndex (n+1) b)
  let D := M-1
  have hM : D+1 = M := Nat.sub_add_cancel (show 1 ≤ M from
    Fintype.card_pos_iff.mpr ⟨fun _ => none⟩)
  refine ⟨D,?_⟩
  intro N y h
  let f : Fin (n+1) → Fin N → ℂ := fun l i => y i l
  have dep : Depends (space f) k r := by
    intro u hu
    choose a ha using fun i =>
      (Submodule.mem_span_range_iff_exists_fun ℂ (v := letters f)).mp (hu i)
    have E : (fun p : Box k r => mon u p) =
        (fun p : Box k r => ∏ j, (∑ t, a j t • letters f t) ^ (p j).val) := by
      simp only [ha,mon]
    rw [E]
    exact h a
  obtain ⟨v,hv⟩ := normalize_space f dep
  have eqn (l : Fin (n+1)) : f l ^ (D+1) ∈
      low (space v ⊔ (ℂ ∙ f l)) (space v) (D+1) := by
    rw [hM]
    exact integral f v hv (coord_mem f l)
  choose a ha using fun l => coefficients v (f l) (eqn l)
  let e := (Fintype.equivFin (Key k D)).symm
  refine ⟨Fintype.card (Key k D),fun i j => v j i,fun l j => a l (e j),
    fun j => qOf (e j),fun j => pOf (e j),fun j => combined_bound (e j),?_⟩
  intro i l
  have hc := congrFun (ha l) i
  rw [← e.sum_comp (fun t : Key k D =>
    a l t • ((∏ j, v j ^ pOf t j) * f l ^ (qOf t).val))] at hc
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,
    Finset.prod_apply,smul_eq_mul,f,mul_assoc] using hc.symm
