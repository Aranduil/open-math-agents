import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Max

/-!
# A weighted expansion test for the terminal hosts of the sparse-half problem

Write a = w(I) and b = w(N(I)) for an independent set. In a counterexample
a < 2/5, and if a ≥ 1/5 then 3 b > 1 + a. In particular each single site has
weight < 1/5 because its neighbourhood is independent. This works for real
probability weights, including zero fibres. We discard the isolated padding
labels and divide the remaining tests into four independent groups.

The main ingredient is a direct weighted three-quarter local-density proof.
When 3 b ≤ 1 + a, the anticomplete remainder has mass at least 4(1/2-a)/3.
Take the required mass from its three-quarter subset. The ordered energy is
at most 4((1/2-a)/3)^2 ≤ 1/25, with both cross terms zero.

The underlying unweighted three-quarter inequality is known (see for example
arXiv:2612.40887). The host list and target are from damred (#384102). The
independence bound is due to iskamag (#1798). Fractional rounding and the lift
are from therationalpie (#6706) as in #388152. The exact-size trimming lemma
is from #388152. These reused parts of lefttosolve2/open-math-agents are under
Apache-2.0, copyright 2026 Guillaume Baud and the Left to Solve contributors.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2

/-- Original zero-based model indices 8, 9. -/
def H1 : Prop :=
  ∀ k : Fin 2,
    let A := ((#[#[3840,3232,3168,2704,1352,774,660,330,177,105,23,15],#[3840,3712,3392,3264,2848,1232,556,298,149,83,47,31]] : Array (Array ℕ))[k.val]?).getD #[]
    let R := fun i j : Fin 12 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 12 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 12 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

/-- Original zero-based model indices 2, 6, 7. -/
def H2 : Prop :=
  ∀ k : Fin 3,
    let A := ((#[#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193],#[7680,7424,6784,5168,2632,2376,4272,1348,674,277,139,55,79],#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]] : Array (Array ℕ))[k.val]?).getD #[]
    let R := fun i j : Fin 13 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 13 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 13), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

/-- Original zero-based model indices 3, 4. -/
def H3 : Prop :=
  ∀ k : Fin 2,
    let A := ((#[#[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551],#[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63]] : Array (Array ℕ))[k.val]?).getD #[]
    let R := fun i j : Fin 14 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 14 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 14), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 14 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

/-- Original zero-based model indices 0, 1, 10, 11. -/
def H4 : Prop :=
  ∀ k : Fin 4,
    let A := ((#[#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279],#[300,312,593,579,1158,3587,3340,2832,4291,4268,4208,4320,3840],#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31],#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]] : Array (Array ℕ))[k.val]?).getD #[]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 16 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

section

lemma sandwich (a z e h : ℝ)
    (hu : a < 3) (hz : z = (3-a)/(4-a))
    (hh : 0 ≤ h) (hx : e ≤ a*a) (hy : e+h ≤ a*(4-a)) :
    2*z*e + z^2*h ≤ 4 := by
  have hd : 0 < 4-a := by linarith
  have hz0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) hd.le
  have hz1 : z ≤ 1 := by rw [hz]; exact (div_le_one hd).mpr (by linarith)
  have hze : 0 ≤ 2*z-z^2 := by nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz1)]
  rcases le_total a 2 with hl|hl
  · calc
      _ = (2*z-z^2)*e+z^2*(e+h) := by ring
      _ ≤ (2*z-z^2)*(a*a)+z^2*(a*(4-a)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx hze) (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
      _ ≤ 4 := by
        have h0 : 0 ≤ (2-a)*((2-a)*(7-a)+2) :=
          mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
        rw [hz]
        field_simp
        nlinarith only [h0]
  · calc
      _ ≤ 2*z*(e+h) := by nlinarith only [mul_nonneg hze hh]
      _ ≤ 2*z*(a*(4-a)) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 2*a*(3-a) := by rw [hz]; field_simp
      _ ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ a-1 by linarith)]

variable {W : Type} [Fintype W]

lemma cost_mix (R : W → W → Prop) [DecidableRel R] (x y : W → ℝ) (a b : ℝ) :
    let E := fun p q : W → ℝ => ∑ i, ∑ j, if R i j then p i*q j else 0
    let z := fun i => a*x i + b*y i
    E z z = a^2 * E x x + (a*b) * (E x y + E y x) + b^2 * E y y := by
  dsimp only
  simp only [mul_add, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases q : R i j <;> simp only [q, if_true, if_false] <;> ring

lemma cost_sym (R : W → W → Prop) [DecidableRel R] (sym : ∀ i j, R i j → R j i)
    (x y : W → ℝ) :
    (∑ i, ∑ j, if R i j then x i*y j else 0) =
      ∑ i, ∑ j, if R i j then y i*x j else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [show R i j ↔ R j i from ⟨sym _ _,sym _ _⟩, mul_comm]

lemma three_quarters (R : W → W → Prop) [DecidableRel R]
    (sym : ∀ i j, R i j → R j i)
    (tri : ∀ i j k, R i j → R i k → ¬R j k)
    (w : W → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : (∑ i, w i) = 4) :
    ∃ s : W → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 3 ∧ (∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 4 := by
  classical
  have hne : (univ : Finset W).Nonempty := by
    by_contra q
    rw [not_nonempty_iff_eq_empty.mp q, sum_empty] at hm
    norm_num at hm
  let d (i : W) := ∑ j, if R i j then w j else 0
  obtain ⟨v,_,hv⟩ := univ.exists_max_image d hne
  let p (i : W) := if R v i then w i else 0
  let q (i : W) := if R v i then 0 else w i
  let a := d v
  let E := fun x y : W → ℝ => ∑ i, ∑ j, if R i j then x i*y j else 0
  have hp (i) : 0 ≤ p i := by dsimp [p]; split <;> simp [hw]
  have hq (i) : 0 ≤ q i := by dsimp [q]; split <;> simp [hw]
  have hde (i) : p i + q i = w i := by dsimp [p,q]; split <;> ring
  have hpa : (∑ i, p i) = a := rfl
  have hqa : (∑ i, q i) = 4-a := by
    have h : (∑ i, (p i + q i)) = 4 := by simpa only [hde] using hm
    rw [sum_add_distrib,hpa] at h
    linarith
  -- The optimal neighbour score enters only through the next two inequalities.
  have hpp : E p p = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hi : R v i
    · by_cases hj : R v j
      · simp [tri _ _ _ hi hj]
      · simp [p,hj]
    · simp [p,hi]
  have hsym : E q p = E p q := cost_sym R sym q p
  have hbound (x : W → ℝ) (hx : ∀ i, 0 ≤ x i) :
      E x p + E x q ≤ (∑ i, x i)*a := by
    dsimp only [E]
    rw [← sum_add_distrib,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    have hh := mul_le_mul_of_nonneg_left (hv i (mem_univ _)) (hx i)
    change x i * (∑ j, if R i j then w j else 0) ≤ x i * a at hh
    rw [mul_sum] at hh
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) hh
    by_cases e : R i j <;> simp [e,← mul_add,hde]
  have hpos (x y : W → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) : 0 ≤ E x y := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (hx _) (hy _)
    · exact le_rfl
  have take (b c : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
      (tot : b*a+c*(4-a) = 3)
      (small : 2*(b*c)*E p q+c^2*E q q ≤ 4) :
      ∃ s : W → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 3 ∧ E s s ≤ 4 := by
    refine ⟨fun i => b*p i+c*q i,fun i => ⟨add_nonneg (mul_nonneg hb (hp i))
      (mul_nonneg hc (hq i)),?_⟩,?_,?_⟩
    · exact (add_le_add (mul_le_of_le_one_left (hp i) hb')
        (mul_le_of_le_one_left (hq i) hc')).trans_eq (hde i)
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hpa, hqa]
      exact tot
    · have h := cost_mix R p q b c
      change E (fun i => b*p i+c*q i) (fun i => b*p i+c*q i) =
        b^2*E p p + (b*c)*(E p q+E q p) + c^2*E q q at h
      rw [h,hpp,hsym]
      linarith only [small]
  rcases le_or_gt 3 a with h|h
  · have ha' : 0 < a := by linarith
    exact take (3/a) 0 (by positivity) ((div_le_one ha').mpr h) le_rfl zero_le_one
      (by field_simp; ring) (by norm_num)
  · let z := (3-a)/(4-a)
    have hd : 0 < 4-a := by linarith
    have hz : 0 ≤ z := div_nonneg (by linarith) hd.le
    have hz' : z ≤ 1 := (div_le_one hd).mpr (by linarith)
    have ht := hbound p hp
    have hu := hbound q hq
    rw [hpa,hpp,zero_add] at ht
    rw [hqa,hsym,mul_comm (4-a)] at hu
    refine take 1 z zero_le_one le_rfl hz hz' ?_ ?_
    · dsimp only [z]; field_simp; ring
    · rw [one_mul]
      exact sandwich a z _ _ h rfl (hpos _ _ hq hq) ht hu
end

section
variable {W : Type} [Fintype W] [DecidableEq W]

lemma anticomplete_fill (R : W → W → Prop) [DecidableRel R]
    (sym : ∀ i j, R i j → R j i)
    (tri : ∀ i j k, R i j → R i k → ¬R j k)
    (w : W → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : (∑ i, w i) = 1)
    (I : Finset W) (hi : ∀ i ∈ I, ∀ j ∈ I, ¬ R i j)
    (low : 1 ≤ 5*(∑ i ∈ I, w i)) (upper : 5*(∑ i ∈ I, w i) < 2)
    (small : 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j) ≤
      1 + ∑ i ∈ I, w i) :
    ∃ s : W → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1 := by
  classical
  let N := univ.filter (fun j => ∃ i ∈ I, R i j)
  let T := (I ∪ N)ᶜ
  let a := ∑ i ∈ I, w i
  let b := ∑ i ∈ N, w i
  let m := ∑ i ∈ T, w i
  let c := (1/2-a)/3
  change 1 ≤ 5*a at low
  change 5*a < 2 at upper
  change 3*b ≤ 1+a at small
  have dis : Disjoint I N := by
    refine disjoint_left.mpr fun j hj hn => ?_
    obtain ⟨i,hi',e⟩ := (mem_filter.mp hn).2
    exact hi i hi' j hj e
  have eq : a+b+m = 1 := by
    dsimp only [a,b,m,T]
    rw [← sum_union dis, sum_add_sum_compl, hm]
  have hm0 : 0 < m := by linarith only [eq,small,upper]
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith
  have hc1 : c ≤ 1/10 := by dsimp only [c]; linarith
  have hc2 : c*(4/m) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_one hm0).mpr (by dsimp only [c]; linarith)
  let v := fun i => if i ∈ T then (4/m)*w i else 0
  have hv (i) : 0 ≤ v i := by
    dsimp only [v]
    split
    · exact mul_nonneg (by positivity) (hw _)
    · exact le_rfl
  have hs : (∑ i, v i) = 4 := by
    dsimp only [v]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
    exact div_mul_cancel₀ _ hm0.ne'
  obtain ⟨u,hu,us,ue⟩ := three_quarters R sym tri v hv hs
  have uz (i) (h : i ∉ T) : u i = 0 :=
    le_antisymm ((hu i).2.trans (by simp [v,h])) (hu i).1
  let x := fun i => if i ∈ I then w i else 0
  let E := fun p q : W → ℝ => ∑ i, ∑ j, if R i j then p i*q j else 0
  have xx : E x x = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases ha : i ∈ I
    · by_cases hb : j ∈ I
      · simp [hi _ ha _ hb]
      · simp [x,hb]
    · simp [x,ha]
  have xu : E x u = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases ha : i ∈ I
    · by_cases e : R i j
      · have hj : j ∈ N := mem_filter.mpr ⟨mem_univ _,i,ha,e⟩
        have hz := uz j (by simp [T,hj])
        simp [hz]
      · simp [e]
    · simp [x,ha]
  have ux : E u x = 0 := (cost_sym R sym u x).trans xu
  have sx : (∑ i, x i) = a := by simp [x,a]
  refine ⟨fun i => 1 * x i + c * u i,?_,?_,?_⟩
  · intro i
    have hi0 : 0 ≤ c * u i := mul_nonneg hc0 (hu i).1
    by_cases h : i ∈ I
    · have u0 := uz i (by simp [T,h])
      simp [x,h,u0,hw]
    · simp only [x,if_neg h,mul_zero,zero_add]
      refine ⟨hi0,(mul_le_mul_of_nonneg_left (hu i).2 hc0).trans ?_⟩
      dsimp only [v]
      split
      · rw [← mul_assoc]
        exact mul_le_of_le_one_left (hw _) hc2
      · simpa using hw i
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sx, us]
    dsimp only [c]
    ring
  · have blend := cost_mix R x u 1 c
    change E (fun i => 1*x i+c*u i) (fun i => 1*x i+c*u i) =
        1^2*E x x + (1*c)*(E x u+E u x) + c^2*E u u at blend
    change 25 * E (fun i => 1*x i+c*u i) (fun i => 1*x i+c*u i) ≤ 1
    change E u u ≤ 4 at ue
    rw [blend,xx,xu,ux]
    have le := mul_le_mul_of_nonneg_left ue (sq_nonneg c)
    have bound : c^2 ≤ (1/10:ℝ)^2 := pow_le_pow_left₀ hc0 hc1 2
    linarith only [le,bound]
end

/- ### Part 1: Fractional-to-Integral Sparse-Half Rounding Lemma -/

lemma quad_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then f y else 0) ≤ (∑ y : V, if G.Adj v y then f y else 0)) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x = u then f u + t else if x = v then f v - t else f x) *
        (if y = u then f u + t else if y = v then f v - t else f y) else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0 := by
  let δ : V → ℝ := fun x => if x = u then t else if x = v then -t else 0
  have hf' : ∀ x, (if x = u then f u + t else if x = v then f v - t else f x) = f x + δ x := by
    intro x
    by_cases h1 : x = u
    · subst h1; simp only [δ, ite_true]
    · by_cases h2 : x = v
      · subst h2; simp only [δ, if_neg h1, ite_true]; ring
      · simp only [δ, if_neg h1, if_neg h2, add_zero]
  simp_rw [hf']
  have hexp : ∀ x y : V,
      (if G.Adj x y then (f x + δ x) * (f y + δ y) else 0) =
      (if G.Adj x y then f x * f y else 0) +
      (if G.Adj x y then δ x * f y else 0) +
      (if G.Adj x y then f x * δ y else 0) +
      (if G.Adj x y then δ x * δ y else 0) := by
    intro x y; split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hterm1 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * f y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) - (∑ y : V, if G.Adj v y then f y else 0)) := by
    have h1 : ∀ x : V, (∑ y : V, if G.Adj x y then δ x * f y else 0) =
        δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      intro x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; split_ifs <;> ring
    simp_rw [h1]
    have hsplit : ∑ x : V, δ x * (∑ y : V, if G.Adj x y then f y else 0) =
        ∑ x ∈ ({u, v} : Finset V), δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [δ, if_neg hx.1, if_neg hx.2, zero_mul]
    rw [hsplit, Finset.sum_pair huv]
    simp only [δ, ite_true, if_neg huv.symm]
    ring
  have hterm2 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * δ y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) - (∑ y : V, if G.Adj v y then f y else 0)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ y x : V, (if G.Adj x y then f x * δ y else 0) =
        (if G.Adj y x then δ y * f x else 0) := by
      intro y x
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h.symm, mul_comm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [hcomm]
    exact hterm1
  have hterm3 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * δ y else 0) ≤ 0 := by
    have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then δ x * δ y else 0) =
        ∑ x ∈ ({u, v} : Finset V), ∑ y ∈ ({u, v} : Finset V), (if G.Adj x y then δ x * δ y else 0) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ u ∧ x ≠ v := by simpa [Finset.mem_sdiff, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [δ, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [δ, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
    rw [hsplit, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
    simp only [G.loopless.irrefl, ite_false, zero_add, add_zero, δ, ite_true, if_neg huv.symm]
    by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h.symm]; nlinarith
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]; linarith
  nlinarith

lemma fractional_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hsum : (∑ x : V, f x) = (Fintype.card V : ℝ) / 2)
    (hquad : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤ (Fintype.card V : ℝ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      (∑ x : V, g x) = (Fintype.card V : ℝ) / 2 →
      25 * (∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0) ≤ (Fintype.card V : ℝ) ^ 2 →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 from
    h (Fintype.card V) f (Finset.card_filter_le _ _) hf01 hsum hquad
  intro m
  induction m with
  | zero =>
    intro g hcnt hg01 hgsum hgquad
    have hzero : ∀ x : V, g x = 0 ∨ g x = 1 := by
      intro x
      have hx : x ∉ Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1) := by
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcnt)]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hx
      have := hg01 x
      rcases hx with h1 | h2 <;> [left; right] <;> linarith
    let S : Finset V := Finset.univ.filter (fun x : V => g x = 1)
    refine ⟨(S : Set V), ?_, ?_⟩
    · have hScard : (S.card : ℝ) = (Fintype.card V : ℝ) / 2 := by
        rw [← hgsum]
        have h1 : (∑ x : V, g x) = ∑ x ∈ S, (1 : ℝ) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · exact Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          · intro x _ hx
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hzero x with h0 | h1
            · exact h0
            · exact (hx h1).elim
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Set.ncard_coe_finset]
      have h2S : (2 * (S.card : ℝ)) = (Fintype.card V : ℝ) := by linarith
      have h2Sn : 2 * S.card = Fintype.card V := by exact_mod_cast h2S
      omega
    · have h2e := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G S
      have hreal : ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤
          ∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0 := by
        rw [h2e, Nat.cast_sum]
        calc
          (∑ x ∈ S, (((S.filter (G.Adj x)).card : ℕ) : ℝ))
              = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.card_filter, Nat.cast_sum]
                exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
          _ = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then g x * g y else 0) := by
                refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
                rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, mul_one]
          _ ≤ ∑ x : V, ∑ y : V, (if G.Adj x y then g x * g y else 0) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_ |>.trans' ?_
                · intro x _ _
                  refine Finset.sum_nonneg fun y _ => ?_
                  split_ifs
                  · exact mul_nonneg (hg01 x).1 (hg01 y).1
                  · exact le_refl 0
                · refine Finset.sum_le_sum fun x _ => ?_
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ => ?_
                  split_ifs
                  · exact mul_nonneg (hg01 x).1 (hg01 y).1
                  · exact le_refl 0
      have h50r : ((50 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
        push_cast at hreal ⊢; linarith
      exact_mod_cast h50r
  | succ m ih =>
    intro g hcnt hg01 hgsum hgquad
    let F : Finset V := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1)
    by_cases hF1 : F.card ≤ 1
    · let S : Finset V := Finset.univ.filter (fun x : V => g x = 1)
      refine ⟨(S : Set V), ?_, ?_⟩
      · have hsum_le : (∑ x : V, g x) < (S.card : ℝ) + 1 := by
          have hdisj : Disjoint S F := by
            rw [Finset.disjoint_left]; intro x hxS hxF
            have := (Finset.mem_filter.mp hxS).2
            have := (Finset.mem_filter.mp hxF).2.2
            linarith
          have hsub : (∑ x : V, g x) = (∑ x ∈ S, g x) + ∑ x ∈ F, g x := by
            rw [← Finset.sum_union hdisj]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_union, S, F, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or, not_and_or, not_lt] at hx
            have := hg01 x
            rcases hx.2 with h0 | h1
            · linarith
            · exfalso; exact hx.1 (by linarith)
          have hSval : ∑ x ∈ S, g x = (S.card : ℝ) := by
            calc ∑ x ∈ S, g x = ∑ _x ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
              _ = (S.card : ℝ) := by simp
          have hFval : ∑ x ∈ F, g x < 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF1 with h0 | h1
            · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; norm_num
            · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
              rw [hw, Finset.sum_singleton]
              have hwm : w ∈ F := by rw [hw]; simp
              exact (Finset.mem_filter.mp hwm).2.2
          linarith
        rw [Set.ncard_coe_finset]
        have hlt : (Fintype.card V : ℝ) < 2 * (S.card : ℝ) + 2 := by linarith
        have hltn : Fintype.card V < 2 * S.card + 2 := by exact_mod_cast hlt
        omega
      · have h2e := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G S
        have hreal : ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤
            ∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0 := by
          rw [h2e, Nat.cast_sum]
          calc
            (∑ x ∈ S, (((S.filter (G.Adj x)).card : ℕ) : ℝ))
                = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.card_filter, Nat.cast_sum]
                  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
            _ = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then g x * g y else 0) := by
                  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
                  rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, mul_one]
            _ ≤ ∑ x : V, ∑ y : V, (if G.Adj x y then g x * g y else 0) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_ |>.trans' ?_
                  · intro x _ _
                    refine Finset.sum_nonneg fun y _ => ?_
                    split_ifs
                    · exact mul_nonneg (hg01 x).1 (hg01 y).1
                    · exact le_refl 0
                  · refine Finset.sum_le_sum fun x _ => ?_
                    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ => ?_
                    split_ifs
                    · exact mul_nonneg (hg01 x).1 (hg01 y).1
                    · exact le_refl 0
        have h50r : ((50 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
          push_cast at hreal ⊢; linarith
        exact_mod_cast h50r
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      have ha := (Finset.mem_filter.mp haF).2
      have hb := (Finset.mem_filter.mp hbF).2
      have hor : (∑ y : V, if G.Adj a y then g y else 0) ≤ (∑ y : V, if G.Adj b y then g y else 0) ∨
          (∑ y : V, if G.Adj b y then g y else 0) ≤ (∑ y : V, if G.Adj a y then g y else 0) :=
        le_total _ _
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then g y else 0) ≤ (∑ y : V, if G.Adj v y then g y else 0) := by
        rcases hor with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (1 - g u) (g v)
      have ht_pos : 0 < t := lt_min (by linarith) hv.1
      let g' : V → ℝ := fun x => if x = u then g u + t else if x = v then g v - t else g x
      have hg'01 : ∀ x, 0 ≤ g' x ∧ g' x ≤ 1 := by
        intro x
        by_cases h1 : x = u
        · subst h1; simp only [g', ite_true]
          have hle1 : t ≤ 1 - g x := min_le_left _ _
          constructor <;> linarith
        · by_cases h2 : x = v
          · subst h2; simp only [g', if_neg h1, ite_true]
            have hle2 : t ≤ g x := min_le_right _ _
            constructor <;> linarith
          · simp only [g', if_neg h1, if_neg h2]; exact hg01 x
      have hg'sum : (∑ x : V, g' x) = (Fintype.card V : ℝ) / 2 := by
        rw [← hgsum]
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) = ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hg'quad : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then g' x * g' y else 0) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have hle := quad_shift_le G g u v huv t (le_of_lt ht_pos) hdeg
        linarith
      have hF'sub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst h1; exact huF
          · by_cases h2 : x = v
            · subst h2; exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (1 - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have : u ∈ Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) := by rw [heq]; exact huF
            have hlt := (Finset.mem_filter.mp this).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt; linarith
          · have : v ∈ Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) := by rw [heq]; exact hvF
            have hgt := (Finset.mem_filter.mp this).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt; linarith
      have hcard_lt : (Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1)).card < F.card :=
        Finset.card_lt_card hF'sub
      dsimp only [F] at hcard_lt
      exact ih g' (by omega) hg'01 hg'sum hg'quad

/- ### Part 2: Homomorphism Lift from Weighted Vega Graph to G -/

lemma hom_lift_fractional {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : W → W → Prop) [DecidableRel R]
    (hn : 0 < Fintype.card V)
    (φ : V → W) (hφ : ∀ x y : V, G.Adj x y → R (φ x) (φ y))
    (s : W → ℝ)
    (hs01 : ∀ z : W, 0 ≤ s z ∧ s z ≤ ((Finset.univ.filter (fun x : V => φ x = z)).card : ℝ) / (Fintype.card V : ℝ))
    (hssum : (∑ z : W, s z) = 1 / 2)
    (hsquad : 25 * (∑ a : W, ∑ b : W, if R a b then s a * s b else 0) ≤ 1) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  let c : W → ℕ := fun z => (Finset.univ.filter (fun x : V => φ x = z)).card
  let f : V → ℝ := fun x => (Fintype.card V : ℝ) * s (φ x) / (c (φ x) : ℝ)
  have hc_pos : ∀ x : V, (0 : ℝ) < (c (φ x) : ℝ) := by
    intro x
    have hmem : x ∈ Finset.univ.filter (fun y : V => φ y = φ x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have : 0 < c (φ x) := Finset.card_pos.mpr ⟨x, hmem⟩
    exact_mod_cast this
  have hf01 : ∀ x : V, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    have hcx := hc_pos x
    have hsx := hs01 (φ x)
    dsimp only [f]
    constructor
    · exact div_nonneg (mul_nonneg (le_of_lt hnR) hsx.1) (le_of_lt hcx)
    · rw [div_le_one hcx]
      have hmul : s (φ x) * (Fintype.card V : ℝ) ≤ (c (φ x) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hsx.2 (le_of_lt hnR)
        rwa [div_mul_cancel₀ _ (ne_of_gt hnR)] at this
      linarith
  have hfiber_sum : ∀ z : W, (∑ x ∈ Finset.univ.filter (fun x : V => φ x = z), f x) =
      (Fintype.card V : ℝ) * s z := by
    intro z
    by_cases hcz : c z = 0
    · have hemp : Finset.univ.filter (fun x : V => φ x = z) = ∅ := Finset.card_eq_zero.mp hcz
      rw [hemp, Finset.sum_empty]
      have hsz := hs01 z
      have hczR : ((Finset.univ.filter (fun x : V => φ x = z)).card : ℝ) = 0 := by exact_mod_cast hcz
      rw [hczR, zero_div] at hsz
      have : s z = 0 := le_antisymm hsz.2 hsz.1
      rw [this, mul_zero]
    · have hczR : (c z : ℝ) ≠ 0 := by exact_mod_cast hcz
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : V => φ x = z),
          f x = (Fintype.card V : ℝ) * s z / (c z : ℝ) := by
        intro x hx; dsimp only [f]; rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      change (c z : ℝ) * ((Fintype.card V : ℝ) * s z / (c z : ℝ)) = (Fintype.card V : ℝ) * s z
      rw [mul_div_cancel₀ _ hczR]
  have hfsum : (∑ x : V, f x) = (Fintype.card V : ℝ) / 2 := by
    have hpart : (∑ x : V, f x) = ∑ z : W, ∑ x ∈ Finset.univ.filter (fun x : V => φ x = z), f x := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f
    rw [hpart]
    simp_rw [hfiber_sum, ← Finset.mul_sum, hssum]
    ring
  have hfquad : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have hstep1 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤
        ∑ x : V, ∑ y : V, if R (φ x) (φ y) then f x * f y else 0 := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases hG : G.Adj x y
      · rw [if_pos hG, if_pos (hφ x y hG)]
      · rw [if_neg hG]
        split_ifs
        · exact mul_nonneg (hf01 x).1 (hf01 y).1
        · exact le_refl 0
    have hstep2 : (∑ x : V, ∑ y : V, if R (φ x) (φ y) then f x * f y else 0) =
        (Fintype.card V : ℝ) ^ 2 * (∑ a : W, ∑ b : W, if R a b then s a * s b else 0) := by
      have hinner : ∀ x : V, (∑ y : V, if R (φ x) (φ y) then f x * f y else 0) =
          f x * ((Fintype.card V : ℝ) * ∑ b : W, if R (φ x) b then s b else 0) := by
        intro x
        have hpart : (∑ y : V, if R (φ x) (φ y) then f x * f y else 0) =
            ∑ b : W, ∑ y ∈ Finset.univ.filter (fun y : V => φ y = b),
              if R (φ x) (φ y) then f x * f y else 0 := by
          symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        rw [hpart, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hR : R (φ x) b
        · rw [if_pos hR]
          have h1 : ∀ y ∈ Finset.univ.filter (fun y : V => φ y = b),
              (if R (φ x) (φ y) then f x * f y else 0) = f x * f y := by
            intro y hy; rw [(Finset.mem_filter.mp hy).2, if_pos hR]
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hfiber_sum b]
        · rw [if_neg hR, mul_zero, mul_zero]
          refine Finset.sum_eq_zero fun y hy => ?_
          rw [(Finset.mem_filter.mp hy).2, if_neg hR]
      simp_rw [hinner]
      have hpart2 : (∑ x : V, f x * ((Fintype.card V : ℝ) * ∑ b : W, if R (φ x) b then s b else 0)) =
          ∑ a : W, ∑ x ∈ Finset.univ.filter (fun x : V => φ x = a),
            f x * ((Fintype.card V : ℝ) * ∑ b : W, if R (φ x) b then s b else 0) := by
        symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hpart2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : ∀ x ∈ Finset.univ.filter (fun x : V => φ x = a),
          f x * ((Fintype.card V : ℝ) * ∑ b : W, if R (φ x) b then s b else 0) =
          f x * ((Fintype.card V : ℝ) * ∑ b : W, if R a b then s b else 0) := by
        intro x hx; rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hfiber_sum a]
      have h2 : ∑ b : W, (if R a b then s a * s b else 0) = s a * ∑ b : W, (if R a b then s b else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> ring
      rw [h2]; ring
    have hmul : 25 * ((Fintype.card V : ℝ) ^ 2 * (∑ a : W, ∑ b : W, if R a b then s a * s b else 0)) ≤
        (Fintype.card V : ℝ) ^ 2 := by
      have hsq : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  exact fractional_round G f hf01 hfsum hfquad


section
variable {α : Type} [Fintype α]
lemma take_half (G : SimpleGraph α) (S : Set α) (hs : 2*S.ncard + 1 ≥ Fintype.card α)
    (hb : 50 * (G.induce S).edgeSet.ncard ≤ Fintype.card α ^ 2) :
    ∃ T : Finset α, T.card = Fintype.card α / 2 ∧
      50 * (G.induce (T : Set α)).edgeSet.ncard ≤ Fintype.card α ^ 2 := by
  classical
  have sheq : S.ncard = S.toFinset.card := by rw [← Set.ncard_coe_finset,Set.coe_toFinset]
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show Fintype.card α/2 ≤ S.toFinset.card by omega)
  refine ⟨T,hc,?_⟩
  have h' : 2 * (G.induce (T : Set α)).edgeSet.ncard ≤ 2 * (G.induce S).edgeSet.ncard := by
    rw [two_mul_induce_edgeSet_ncard G T, ← Set.coe_toFinset S, two_mul_induce_edgeSet_ncard G S.toFinset]
    exact (sum_le_sum (fun i _ => card_le_card (filter_subset_filter (G.Adj i) ht))).trans
      (sum_le_sum_of_subset ht)
  omega


/-- A graph obstruction yields an expanding probability measure on the host.
The argument controls all independent sets, including sets with many labels. -/
lemma transfer {m : ℕ} (l : ℕ)
    (R : Fin m → Fin m → Prop) [DecidableRel R]
    (sym : ∀ i j, R i j → R j i)
    (tri : ∀ i j k, R i j → R i k → ¬ R j k)
    (solve : ∀ w : Fin m → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, l ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin m), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin m → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1)
    (G : SimpleGraph α) (f : α → Fin m)
    (ok : ∀ x, (f x).val < l) (hg : ∀ x y, G.Adj x y → R (f x) (f y)) :
    ∃ T : Finset α, T.card = Fintype.card α / 2 ∧
      50 * (G.induce (T : Set α)).edgeSet.ncard ≤ Fintype.card α ^ 2 := by
  classical
  by_cases hzero : Fintype.card α = 0
  · refine ⟨∅, by simp [hzero], ?_⟩
    have hz := two_mul_induce_edgeSet_ncard G (∅ : Finset α)
    rw [sum_empty] at hz
    omega
  have hn : 0 < Fintype.card α := Nat.pos_of_ne_zero hzero
  have hnR : 0 < (Fintype.card α : ℝ) := by exact_mod_cast hn
  by_contra bad
  have hH : ∀ S : Set α, 2*S.ncard + 1 ≥ Fintype.card α →
      50 * (G.induce S).edgeSet.ncard > Fintype.card α ^ 2 := by
    intro S h
    exact lt_of_not_ge (fun h' => bad (take_half G S h h'))
  have ht : G.CliqueFree 3 := by
    intro S hS
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hS.2
    exact tri _ _ _ (hg i j (hS.1 (by simp) (by simp) hij))
      (hg i k (hS.1 (by simp) (by simp) hik)) (hg j k (hS.1 (by simp) (by simp) hjk))
  let w := fun i => ((univ.filter (fun x => f x = i)).card : ℝ) / Fintype.card α
  have hw (i) : 0 ≤ w i := div_nonneg (Nat.cast_nonneg _) hnR.le
  have hm : (∑ i, w i) = 1 := by
    simp only [w, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp [div_self hnR.ne']
  have supp (i : Fin m) (h : l ≤ i.val) : w i = 0 := by
    have e : (univ.filter (fun x => f x = i)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have hx' := ok x
      rw [(mem_filter.mp hx).2] at hx'
      exact Nat.not_lt_of_ge h hx'
    simp [w,e]
  have caps (I : Finset (Fin m)) (hi : ∀ i ∈ I, ∀ j ∈ I, ¬ R i j) :
      5*(∑ i ∈ I, w i) < 2 := by
    have cap : 5*(univ.filter (fun x => f x ∈ I)).card < 2*Fintype.card α := by
      rw [← Set.ncard_coe_finset]
      apply five_mul_indep_lt_two_mul_card G ht hH
      intro x hx y hy _ hxy
      exact hi _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (hg x y hxy)
    simp only [w, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    rw [← mul_div_assoc,div_lt_iff₀ hnR]
    exact_mod_cast cap
  have no : ¬∃ s : Fin m → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1 := by
    rintro ⟨s,hs,hsm,he⟩
    obtain ⟨S,htS,heS⟩ := hom_lift_fractional G R hn f hg s hs hsm he
    exact bad (take_half G S htS heS)
  have expand (I : Finset (Fin m)) (hi : ∀ i ∈ I, ∀ j ∈ I, ¬ R i j) :
      5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
        1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j)) :=
    ⟨caps I hi,fun low => lt_of_not_ge fun small =>
      no (anticomplete_fill R sym tri w hw hm I hi low (caps I hi) (by
        convert small using 1 <;> first | rfl | congr 6))⟩
  have atom (i : Fin m) : 5*w i < 1 := by
    by_contra! hb
    have hi : ∀ x ∈ ({i} : Finset (Fin m)), ∀ y ∈ ({i} : Finset (Fin m)), ¬ R x y := by
      intro x hx y hy
      rw [mem_singleton.mp hx,mem_singleton.mp hy]
      exact fun e => tri i i i e e e
    have he := (expand {i} hi).2 (by simpa only [sum_singleton] using hb)
    simp only [mem_singleton,exists_eq_left,sum_singleton] at he
    have hc := caps (univ.filter (fun j => R i j))
      (fun x hx y hy => tri i x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    linarith only [he,hc,hb]
  exact no (solve w (fun i => ⟨hw i,atom i⟩) hm supp expand)

/-- Remove isolated padding without presupposing any nonempty colour class. -/
lemma route {m : ℕ} (A : Array ℕ) (p : Fin 16 → Fin m)
    (ok : ∀ i, (p i).val < A.size)
    (edges : ∀ i j : Fin 16, ((A[i.val]?).getD 0).testBit j.val = true →
      ((A[(p i).val]?).getD 0).testBit (p j).val = true)
    (sym : ∀ i j : Fin m, ((A[i.val]?).getD 0).testBit j.val = true →
      ((A[j.val]?).getD 0).testBit i.val = true)
    (tri : ∀ i j k : Fin m, ((A[i.val]?).getD 0).testBit j.val = true →
      ((A[i.val]?).getD 0).testBit k.val = true → ¬ ((A[j.val]?).getD 0).testBit k.val = true)
    (solve : let R := fun i j : Fin m => ((A[i.val]?).getD 0).testBit j.val = true
             ∀ w : Fin m → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin m), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin m → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1)
    (G : SimpleGraph α) (f : α → Fin 16)
    (hf : ∀ x y, G.Adj x y → ((A[(f x).val]?).getD 0).testBit (f y).val = true) :
    ∃ T : Finset α, T.card = Fintype.card α / 2 ∧
      50 * (G.induce (T : Set α)).edgeSet.ncard ≤ Fintype.card α ^ 2 := by
  exact transfer A.size (fun i j : Fin m => ((A[i.val]?).getD 0).testBit j.val = true)
    sym tri solve G (p ∘ f) (fun x => ok (f x)) (fun x y e => edges _ _ (hf x y e))
end

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 k hk V inst G f hf
  fin_cases k
  · exact route (m := 16) #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
      ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h4 0) G f hf
  · exact route (m := 16) #[300,312,593,579,1158,3587,3340,2832,4291,4268,4208,4320,3840]
      ![0,1,2,3,4,5,6,7,8,9,10,11,12,0,0,0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h4 1) G f hf
  · exact route (m := 13) #[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]
      ![0,1,2,3,4,5,6,7,8,9,10,11,12,0,0,0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h2 0) G f hf
  · exact route (m := 14) #[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551]
      ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,0,0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h3 0) G f hf
  · exact route (m := 14) #[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63]
      ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,0,0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h3 1) G f hf
  · exact (hk rfl).elim
  · exact route (m := 13) #[7680,7424,6784,5168,2632,2376,4272,1348,674,277,139,55,79]
      ![0,1,2,3,4,5,6,7,8,9,10,11,12,0,0,0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h2 1) G f hf
  · exact route (m := 13) #[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]
      ![0,1,2,3,4,5,6,7,8,9,10,11,12,0,0,0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h2 2) G f hf
  · exact route (m := 12) #[3840,3232,3168,2704,1352,774,660,330,177,105,23,15]
      ![0,1,2,3,4,5,6,7,8,9,10,11,0,0,0,0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h1 0) G f hf
  · exact route (m := 12) #[3840,3712,3392,3264,2848,1232,556,298,149,83,47,31]
      ![0,1,2,3,4,5,6,7,8,9,10,11,0,0,0,0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h1 1) G f hf
  · exact route (m := 16) #[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]
      ![0,1,2,3,4,5,6,7,8,9,10,11,0,0,0,0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h4 2) G f hf
  · exact route (m := 16) #[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]
      ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (h4 3) G f hf

end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1
