import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @bigdegenenergy

/-!
Matomäki–Radziwiłł–Tao, arXiv:1503.05121, Appendix A, (A.7).
Two divisor sums as in Granville–Harper–Soundararajan, arXiv:1706.03749, §2.
-/

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ComplexConjugate FourierTransform
namespace ShortWindow

def gap (a : ℂ) : ℝ := ‖a - 1‖ / Real.sqrt ‖a‖
def spanR (v : ℝ) : ℝ := Real.sqrt v - (Real.sqrt v)⁻¹
def width (v : ℝ) : ℝ := Real.sqrt v + (Real.sqrt v)⁻¹

lemma width_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hl : 1 ≤ x*y) :
    width x ≤ width y := by
  have hy := hx.trans_le hxy
  have h := Real.sqrt_le_sqrt hxy
  have g := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_one, Real.sqrt_mul hx.le] at g
  unfold width
  have h₁ := Real.sqrt_pos.2 hx
  have h₂ := Real.sqrt_pos.2 hy
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]

lemma gap_mul {a b : ℂ} (ha : 0 < ‖a‖) (hb : 0 < ‖b‖) :
    2 * gap (a*b) ≤ gap a * width ‖b‖ + width ‖a‖ * gap b := by
  have h₁ := norm_add_le ((a-1)*b) (b-1)
  have h₂ := norm_add_le (a*(b-1)) (a-1)
  rw [show (a-1)*b+(b-1) = a*b-1 by ring, norm_mul] at h₁
  rw [show a*(b-1)+(a-1) = a*b-1 by ring, norm_mul] at h₂
  unfold gap width
  rw [norm_mul, Real.sqrt_mul ha.le]
  have hx := Real.sqrt_pos.2 ha
  have hy := Real.sqrt_pos.2 hb
  field_simp
  nlinarith only [h₁, h₂, congrArg (fun r => r * ‖a-1‖) (Real.sq_sqrt hb.le),
    congrArg (fun r => r * ‖b-1‖) (Real.sq_sqrt ha.le)]

structure Block (a : ℂ) (v : ℝ) : Prop where
  pos : 0 < ‖a‖
  upper : ‖a‖ ≤ v
  lower : 1 ≤ ‖a‖ * v
  dist : gap a ≤ spanR v

lemma Block.mul {a b : ℂ} {x y : ℝ} (ha : Block a x) (hb : Block b y) :
    Block (a*b) (x*y) := by
  have hx := ha.pos.trans_le ha.upper
  have hy := hb.pos.trans_le hb.upper
  refine ⟨by rw [norm_mul]; exact mul_pos ha.pos hb.pos, ?_, ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul ha.upper hb.upper (norm_nonneg _) hx.le
  · rw [norm_mul, mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le ha.lower hb.lower
  have wa := width_le ha.pos ha.upper ha.lower
  have wb := width_le hb.pos hb.upper hb.lower
  have e : spanR x * width y + width x * spanR y = 2 * spanR (x*y) := by
    unfold width spanR
    rw [Real.sqrt_mul hx.le, mul_inv]
    ring
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← e]
  exact (gap_mul ha.pos hb.pos).trans (add_le_add
    (mul_le_mul ha.dist wb (by unfold width; positivity)
      ((show 0 ≤ gap a by unfold gap; positivity).trans ha.dist))
    (mul_le_mul wa hb.dist (by unfold gap; positivity) (by unfold width; positivity)))

lemma local_block {z : ℂ} {q : ℝ} (hz : ‖z‖ ≤ q) (hq : q < 1) :
    Block (1-z)⁻¹ (1-q)⁻¹ := by
  have h0 := (norm_nonneg _).trans hz
  have hp : 0 < 1-q := sub_pos.mpr hq
  have hl : 1-q ≤ ‖1-z‖ := by
    have := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at this
    linarith
  have hu : ‖1-z‖ ≤ 1+q := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have ht := hp.trans_le hl
  have hn : 1-z ≠ 0 := norm_pos_iff.mp ht
  refine ⟨by rw [norm_inv]; positivity, ?_, ?_, ?_⟩
  · rw [norm_inv, ← one_div, ← one_div (1-q)]
    exact one_div_le_one_div_of_le hp hl
  · rw [norm_inv, ← mul_inv, one_le_inv₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu hp.le]
  unfold gap spanR
  rw [show (1-z)⁻¹-1 = z / (1-z) by field_simp; ring, norm_div, norm_inv,
    Real.sqrt_inv, Real.sqrt_inv, inv_inv]
  have hs := Real.sqrt_pos.mpr ht
  have hr := Real.sqrt_pos.mpr hp
  calc
    _ = ‖z‖ / Real.sqrt ‖1-z‖ := by field_simp; rw [Real.sq_sqrt ht.le]
    _ ≤ q / Real.sqrt (1-q) := div_le_div₀ h0 hz hr (Real.sqrt_le_sqrt hl)
    _ = _ := by field_simp; linarith [Real.sq_sqrt hp.le]

def euler (S : Finset ℕ) (z : ℕ → ℂ) : ℂ := ∏ p ∈ S, (1-z p)⁻¹
def major (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1-(p:ℝ)⁻¹)⁻¹
def PrimeSet (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

lemma inv_half {p : ℕ} (hp : p.Prime) : (p:ℝ)⁻¹ ≤ 1/2 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

lemma product_block (S : Finset ℕ) (z : ℕ → ℂ) (hs : PrimeSet S)
    (hz : ∀ p ∈ S, ‖z p‖ ≤ (p:ℝ)⁻¹) : Block (euler S z) (major S) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [euler, major, prod_empty]
    exact ⟨by simp, by simp, by simp, by simp [gap, spanR]⟩
  | @insert p S hp ih =>
    unfold euler major
    rw [prod_insert hp, prod_insert hp]
    exact (local_block (hz p (mem_insert_self ..))
      ((inv_half (hs p (mem_insert_self ..))).trans_lt (by norm_num))).mul
      (ih (fun i hi => hs i (mem_insert_of_mem hi)) (fun i hi => hz i (mem_insert_of_mem hi)))

lemma Block.sieved {a : ℂ} {v : ℝ} (h : Block a v) : ‖a-1‖ ≤ Real.sqrt (‖a‖*v) := by
  rw [Real.sqrt_mul (norm_nonneg _), mul_comm]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr h.pos)).mp
    (h.dist.trans (sub_le_self _ (by positivity)))

/- Removing a block means subtracting the series with all its primes forbidden. -/

def hits (B : ℕ → Finset ℕ) (J : Finset ℕ) (n : ℕ) :=
  ∀ j ∈ J, ∃ p ∈ B j, p ∣ n

def series (S : Finset ℕ) (B : ℕ → Finset ℕ) (J : Finset ℕ)
    (z : ℕ → ℂ) (n : ℕ) := if n ∈ Nat.factoredNumbers S ∧ hits B J n then z n else 0

lemma series_insert {S : Finset ℕ} {B : ℕ → Finset ℕ} {j : ℕ} (hb : PrimeSet (B j))
    (J : Finset ℕ) (z : ℕ → ℂ) :
    series S B (insert j J) z = series S B J z - series (S \ B j) B J z := by
  funext n
  have h : n ∈ Nat.factoredNumbers (S \ B j) ↔
      n ∈ Nat.factoredNumbers S ∧ ¬ ∃ p ∈ B j, p ∣ n := by
    rw [Nat.mem_factoredNumbers', Nat.mem_factoredNumbers']
    constructor
    · exact fun h => ⟨fun p hp hd => (mem_sdiff.mp (h p hp hd)).1,
        fun ⟨p, hp, hd⟩ => (mem_sdiff.mp (h p (hb p hp) hd)).2 hp⟩
    · exact fun h p hp hd => mem_sdiff.mpr ⟨h.1 p hp hd, fun H => h.2 ⟨p,H,hd⟩⟩
  have hi : hits B (insert j J) n ↔ (∃ p ∈ B j, p ∣ n) ∧ hits B J n := by
    simp only [hits, forall_mem_insert]
  simp only [Pi.sub_apply, series, h, hi]
  split_ifs <;> simp_all

lemma unsifted (S : Finset ℕ) (hs : PrimeSet S) (B : ℕ → Finset ℕ)
    (z : ℕ →* ℂ) (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹) :
    HasSum (series S B ∅ z) (euler S z) := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := z) (fun {p} hp => (hz p hp).trans_lt ((inv_half hp).trans_lt (by norm_num))) S).2
  rw [filter_true_of_mem hs] at h
  have he : series S B ∅ z = (Nat.factoredNumbers S).indicator z := by
    ext n
    simp [series, hits, Set.indicator]
  rw [he]
  exact hasSum_subtype_iff_indicator.mp h

def sift (S : Finset ℕ) (B : ℕ → Finset ℕ) (J : Finset ℕ) (z : ℕ → ℂ) :=
  euler (S \ J.biUnion B) z * ∏ j ∈ J, (euler (B j) z - 1)

def separated (S : Finset ℕ) (B : ℕ → Finset ℕ) (J : Finset ℕ) :=
  (∀ i ∈ J, B i ⊆ S) ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)

lemma split_off {S : Finset ℕ} {B : ℕ → Finset ℕ} {J : Finset ℕ} {i : ℕ}
    (hi : i ∉ J) (h : separated S B (insert i J)) :
    separated S B J ∧ separated (S \ B i) B J ∧ B i ⊆ S \ J.biUnion B := by
  have ho (j) (hj : j ∈ J) := mem_insert_of_mem (b := i) hj
  have hd (j) (hj : j ∈ J) := disjoint_left.mp
    (h.2 i (mem_insert_self ..) j (ho j hj) (by rintro rfl; contradiction))
  have hj : separated S B J :=
    ⟨fun j hj => h.1 j (ho j hj), fun j hj k hk => h.2 j (ho j hj) k (ho k hk)⟩
  refine ⟨hj, ⟨?_, hj.2⟩, ?_⟩
  · exact fun j hJ p hp => mem_sdiff.mpr ⟨hj.1 j hJ hp, fun hm => hd j hJ hm hp⟩
  · intro p hp
    refine mem_sdiff.mpr ⟨h.1 i (mem_insert_self ..) hp, ?_⟩
    intro hm
    obtain ⟨j,hJ,hp'⟩ := mem_biUnion.mp hm
    exact hd j hJ hp hp'

lemma sieve_sum (S : Finset ℕ) (B : ℕ → Finset ℕ) (J : Finset ℕ)
    (z : ℕ →* ℂ) (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹)
    (hs : PrimeSet S) (h : separated S B J) :
    HasSum (series S B J z) (sift S B J z) := by
  induction J using Finset.induction_on generalizing S with
  | empty => simpa [sift] using unsifted S hs B z hz
  | @insert i J hi ih =>
    obtain ⟨h₁,h₂,h₃⟩ := split_off hi h
    have hb : PrimeSet (B i) := fun p hp => hs p (h.1 i (mem_insert_self ..) hp)
    rw [series_insert hb]
    have H := (ih S hs h₁).sub (ih (S \ B i) (fun p hp => hs p (mem_sdiff.mp hp).1) h₂)
    have he : euler (S \ J.biUnion B) z =
        euler ((S \ J.biUnion B) \ B i) z * euler (B i) z :=
      (prod_sdiff h₃).symm
    have e : (S \ B i) \ J.biUnion B = (S \ J.biUnion B) \ B i := by
      ext p
      simp only [Finset.mem_sdiff]
      tauto
    unfold sift at H ⊢
    rw [he, e] at H
    have e' : S \ (B i ∪ J.biUnion B) = (S \ J.biUnion B) \ B i := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [biUnion_insert, prod_insert hi, e']
    have hsum : euler ((S \ J.biUnion B) \ B i) z *
        ((euler (B i) z - 1) * ∏ j ∈ J, (euler (B j) z - 1)) =
        euler ((S \ J.biUnion B) \ B i) z * euler (B i) z * ∏ j ∈ J, (euler (B j) z - 1) -
        euler ((S \ J.biUnion B) \ B i) z * ∏ j ∈ J, (euler (B j) z - 1) := by ring
    rw [hsum]
    exact H

lemma sieve_sq (S : Finset ℕ) (B : ℕ → Finset ℕ) (J : Finset ℕ)
    (z : ℕ → ℂ) (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹)
    (hs : PrimeSet S) (h : separated S B J) :
    ‖sift S B J z‖^2 ≤ ‖euler S z‖ * major S := by
  let C := J.biUnion B
  have hC : C ⊆ S := biUnion_subset.mpr h.1
  have hd : Set.PairwiseDisjoint (J : Set ℕ) B := fun i hi j hj => h.2 i hi j hj
  have hp (T : Finset ℕ) (ht : T ⊆ S) :=
    product_block T z (fun p hm => hs p (ht hm)) (fun p hm => hz p (hs p (ht hm)))
  have he : euler (S \ C) z * (∏ j ∈ J, euler (B j) z) = euler S z := by
    unfold euler
    rw [← prod_biUnion hd]
    exact prod_sdiff hC
  have hm : major (S \ C) * (∏ j ∈ J, major (B j)) = major S := by
    unfold major
    rw [← prod_biUnion hd]
    exact prod_sdiff hC
  unfold sift
  rw [← he, ← hm, norm_mul, norm_mul, norm_prod, norm_prod, mul_pow, ← prod_pow,
    mul_mul_mul_comm ‖euler (S \ C) z‖, ← prod_mul_distrib]
  have ht := hp (S \ C) sdiff_subset
  apply mul_le_mul _ _ (by positivity)
    (mul_nonneg ht.pos.le (ht.pos.trans_le ht.upper).le)
  · rw [sq]
    exact mul_le_mul_of_nonneg_left ht.upper ht.pos.le
  · refine prod_le_prod (fun i _ => sq_nonneg _) ?_
    intro i hi
    have hb := hp _ (h.1 i hi)
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hb.pos.le
      (hb.pos.trans_le hb.upper).le)).mp hb.sieved

lemma sieve_split {S T : Finset ℕ} (ht : T ⊆ S) (B : ℕ → Finset ℕ) (J : Finset ℕ)
    (z : ℕ → ℂ) (h : separated T B J) :
    sift S B J z = euler (S \ T) z * sift T B J z := by
  have h₁ : T \ J.biUnion B ⊆ S \ J.biUnion B :=
    fun _ hp => mem_sdiff.mpr ⟨ht (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  have h₂ : (S \ J.biUnion B) \ (T \ J.biUnion B) = S \ T := by
    have hb : J.biUnion B ⊆ T := biUnion_subset.mpr h.1
    ext p
    simp only [Finset.mem_sdiff]
    exact ⟨fun a => ⟨a.1.1, fun b => a.2 ⟨b,a.1.2⟩⟩,
      fun a => ⟨⟨a.1,fun b => a.2 (hb b)⟩,fun b => a.2 b.1⟩⟩
  unfold sift euler
  rw [← mul_assoc, ← h₂, prod_sdiff h₁]

def cost (z : ℕ → ℂ) (p : ℕ) :=
  Real.log (1-(p:ℝ)⁻¹)⁻¹ - Real.log ‖(1-z p)⁻¹‖

def loss (S : Finset ℕ) (z : ℕ → ℂ) := ∑ p ∈ S, cost z p

lemma single {z : ℕ → ℂ} (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹)
    {p : ℕ} (hp : p.Prime) : Block (1-z p)⁻¹ (1-(p:ℝ)⁻¹)⁻¹ :=
  local_block (hz p hp) ((inv_half hp).trans_lt (by norm_num))

lemma cost_bounds {z : ℕ → ℂ} (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹)
    {p : ℕ} (hp : p.Prime) :
    0 ≤ cost z p ∧ cost z p ≤ 2 * Real.log (1-(p:ℝ)⁻¹)⁻¹ := by
  have h := single hz hp
  have hl := Real.log_le_log one_pos h.lower
  rw [Real.log_one, Real.log_mul h.pos.ne' (h.pos.trans_le h.upper).ne'] at hl
  exact ⟨sub_nonneg.mpr (Real.log_le_log h.pos h.upper), by unfold cost; linarith⟩

lemma major_pos {S : Finset ℕ} (hs : PrimeSet S) : 0 < major S := by
  apply prod_pos
  intro p hp
  exact inv_pos.mpr (by linarith [inv_half (hs p hp)])

lemma major_log {S : Finset ℕ} (hs : PrimeSet S) :
    Real.log (major S) = ∑ p ∈ S, Real.log (1-(p:ℝ)⁻¹)⁻¹ := by
  apply Real.log_prod
  intro p hp
  exact (inv_pos.mpr (show 0 < 1-(p:ℝ)⁻¹ by linarith [inv_half (hs p hp)])).ne'

lemma loss_bounds {S : Finset ℕ} (hs : PrimeSet S) {z : ℕ → ℂ}
    (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹) :
    0 ≤ loss S z ∧ loss S z ≤ 2 * Real.log (major S) := by
  rw [major_log hs, mul_sum]
  exact ⟨sum_nonneg fun p hp => (cost_bounds hz (hs p hp)).1,
    sum_le_sum fun p hp => (cost_bounds hz (hs p hp)).2⟩

lemma euler_eq {S : Finset ℕ} (hs : PrimeSet S) {z : ℕ → ℂ}
    (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹) :
    ‖euler S z‖ = major S * Real.exp (-loss S z) := by
  have hp := (product_block S z hs fun p hm => hz p (hs p hm)).pos
  apply Real.log_injOn_pos hp (mul_pos (major_pos hs) (Real.exp_pos _))
  rw [Real.log_mul (major_pos hs).ne' (Real.exp_pos _).ne', Real.log_exp,
    major_log hs, show ‖euler S z‖ = ∏ p ∈ S, ‖(1-z p)⁻¹‖ from norm_prod _ _,
    Real.log_prod (fun p hm => (single hz (hs p hm)).pos.ne')]
  simp only [loss, cost, sum_sub_distrib]
  ring

lemma sieve_bound {S T : Finset ℕ} (ht : T ⊆ S) (B : ℕ → Finset ℕ) (J : Finset ℕ)
    {z : ℕ → ℂ} (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹)
    (hs : PrimeSet S) (h : separated T B J) :
    ‖sift S B J z‖ ≤ major S * Real.exp (-(loss T z)/2 - loss (S \ T) z) := by
  have ht' : PrimeSet T := fun _ hp => hs _ (ht hp)
  have hu : PrimeSet (S \ T) := fun _ hp => hs _ (mem_sdiff.mp hp).1
  have H := sieve_sq T B J z hz ht' h
  rw [euler_eq ht' hz] at H
  have h₁ : ‖sift T B J z‖ ≤ major T * Real.exp (-loss T z/2) := by
    apply le_of_sq_le_sq _ (mul_pos (major_pos ht') (Real.exp_pos _)).le
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show -loss T z/2 + -loss T z/2 =
      -loss T z by ring]
    exact H.trans_eq (by ring)
  have he : major (S \ T) * major T = major S := prod_sdiff ht
  rw [sieve_split ht B J z h, norm_mul]
  refine (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans_eq ?_
  rw [euler_eq hu hz, ← he, sub_eq_add_neg, Real.exp_add]
  ring

lemma loss_transfer {S T : Finset ℕ} (ht : T ⊆ S) (hs : PrimeSet S)
    {z : ℕ → ℂ} (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹) :
    loss S z ≤ loss T z + 2 * (Real.log (major S) - Real.log (major T)) := by
  have hu : PrimeSet (S \ T) := fun _ hp => hs _ (mem_sdiff.mp hp).1
  have he : major (S \ T) * major T = major S := prod_sdiff ht
  have hl : loss (S \ T) z + loss T z = loss S z := sum_sdiff ht
  rw [← he, Real.log_mul (major_pos hu).ne'
    (major_pos (fun p hp => hs p (ht hp) : PrimeSet T)).ne']
  linarith [(loss_bounds hu hz).2]

/- A finite double count of the logarithmic derivative. -/

open ArithmeticFunction
open scoped ArithmeticFunction

def initial (x : ℝ) : Finset ℕ := Icc 1 ⌊x⌋₊
def primes (x : ℝ) : Finset ℕ := (initial x).filter Nat.Prime

lemma initial_iff {x : ℝ} {n : ℕ} (hx : 0 ≤ x) :
    n ∈ initial x ↔ 0 < n ∧ (n:ℝ) ≤ x := by
  rw [initial, mem_Icc, Nat.le_floor_iff hx]
  rfl

lemma prime_set (x : ℝ) : PrimeSet (primes x) := fun _ h => (mem_filter.mp h).2

lemma prime_mono {x y : ℝ} (h : x ≤ y) : primes x ⊆ primes y :=
  filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.floor_mono h))

lemma divisor_swap {A : Type*} [AddCommMonoid A] {x : ℝ} (hx : 0 ≤ x)
    (F : ℕ → ℕ → A) :
    (∑ n ∈ initial x, ∑ d ∈ n.divisors, F d (n/d)) =
      ∑ d ∈ initial x, ∑ m ∈ initial (x/d), F d m := by
  rw [sum_sigma' (σ := fun _ : ℕ => ℕ), sum_sigma' (σ := fun _ : ℕ => ℕ)]
  refine sum_bij' (fun nd _ => ⟨nd.2, nd.1 / nd.2⟩)
    (fun dm _ => ⟨dm.1 * dm.2, dm.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n,d⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    have hdv := Nat.dvd_of_mem_divisors hd
    have hp := Nat.pos_of_mem_divisors hd
    have hn' := (initial_iff hx).mp hn
    have hl := Nat.le_of_dvd hn'.1 hdv
    refine mem_sigma.mpr ⟨(initial_iff hx).mpr ⟨hp,(Nat.cast_le.mpr hl).trans hn'.2⟩,
      (initial_iff (div_nonneg hx (Nat.cast_nonneg d))).mpr ⟨Nat.div_pos hl hp, ?_⟩⟩
    rw [le_div_iff₀ (by positivity : (0:ℝ) < d), ← Nat.cast_mul, Nat.div_mul_cancel hdv]
    exact hn'.2
  · rintro ⟨d,m⟩ h
    obtain ⟨hd,hm⟩ := mem_sigma.mp h
    have hp := ((initial_iff hx).mp hd).1
    obtain ⟨hmp,hle⟩ := (initial_iff (div_nonneg hx (Nat.cast_nonneg d))).mp hm
    refine mem_sigma.mpr ⟨(initial_iff hx).mpr ⟨Nat.mul_pos hp hmp, ?_⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hp hmp).ne'⟩⟩
    rw [Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < d)).mp hle
  · rintro ⟨n,d⟩ h
    simp [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h).2)]
  · rintro ⟨d,m⟩ h
    have hp := ((initial_iff hx).mp (mem_sigma.mp h).1).1
    simp [Nat.mul_div_cancel_left _ hp]

lemma initial_card (x : ℝ) : (initial x).card = ⌊x⌋₊ := by
  simp [initial, Nat.card_Icc]

lemma lambda_mass {x : ℝ} (hx : 1 ≤ x) :
    (∑ d ∈ initial x, vonMangoldt d / (d:ℝ)) ≤ 2 * Real.log x := by
  have xp : 0 < x := by linarith
  have H := divisor_swap xp.le (fun d _ => vonMangoldt d)
  simp only [vonMangoldt_sum, sum_const, nsmul_eq_mul, initial_card] at H
  apply le_of_mul_le_mul_left _ xp
  rw [mul_sum]
  calc
    _ ≤ 2 * ∑ d ∈ initial x, (⌊x / d⌋₊ : ℝ) * vonMangoldt d := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hp,hl⟩ := (initial_iff xp.le).mp hd
      have hm : (1:ℝ) ≤ x/d := (one_le_div₀ (by positivity)).mpr hl
      have hf : (1:ℝ) ≤ ⌊x/d⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).mpr hm
      rw [show x * (vonMangoldt d / d) = x / d * vonMangoldt d by ring, ← mul_assoc 2]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.lt_floor_add_one (x/d)])
        vonMangoldt_nonneg
    _ ≤ _ := by
      rw [← H, mul_left_comm x 2]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ ∑ _d ∈ initial x, Real.log x := by
          refine sum_le_sum fun n hn => ?_
          obtain ⟨hp,hle⟩ := (initial_iff xp.le).mp hn
          exact Real.log_le_log (by positivity) hle
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, initial_card]
          exact mul_le_mul_of_nonneg_right (Nat.floor_le xp.le) (Real.log_nonneg hx)

lemma prime_log_mass {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ primes x, Real.log p / p) ≤ 2 * Real.log x := by
  refine le_trans ?_ (lambda_mass hx)
  have he : (∑ p ∈ primes x, Real.log p / p) =
      ∑ p ∈ primes x, vonMangoldt p / (p:ℝ) := by
    exact sum_congr rfl fun p hp => by rw [vonMangoldt_apply_prime (prime_set x p hp)]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    fun _ _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)

def squareMass := ∑' n : ℕ, 1 / (n:ℝ)^2

lemma squares (S : Finset ℕ) : ∑ n ∈ S, 1 / (n:ℝ)^2 ≤ squareMass :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum S
    (fun _ _ => by positivity)

lemma squareMass_nn : 0 ≤ squareMass := tsum_nonneg fun _ => by positivity

lemma local_log {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : ‖z‖ ≤ (p:ℝ)⁻¹) :
    |Real.log ‖(1-z)⁻¹‖ - z.re| ≤ 1 / (p:ℝ)^2 := by
  have h := hz.trans (inv_half hp)
  have hl := Complex.norm_log_one_sub_inv_sub_self_le (z := z) (by linarith)
  have h₁ := (Complex.abs_re_le_norm (Complex.log (1-z)⁻¹-z)).trans hl
  rw [Complex.sub_re, Complex.log_re] at h₁
  refine h₁.trans ?_
  have h₂ : (1-‖z‖)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  rw [one_div, ← inv_pow]
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖z‖),
    pow_le_pow_left₀ (norm_nonneg z) hz 2]

lemma major_local {p : ℕ} (hp : p.Prime) :
    |Real.log (1-(p:ℝ)⁻¹)⁻¹ - (p:ℝ)⁻¹| ≤ 1 / (p:ℝ)^2 := by
  have h := local_log hp (z := ((p:ℝ)⁻¹:ℝ)) (by simp)
  have ht : 0 < 1-(p:ℝ)⁻¹ := by linarith [inv_half hp]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), Complex.ofReal_re] at h
  exact h

lemma major_sum {S : Finset ℕ} (hs : PrimeSet S) :
    |Real.log (major S) - ∑ p ∈ S, (p:ℝ)⁻¹| ≤ squareMass := by
  rw [major_log hs, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun p hp => major_local (hs p hp)).trans
    (squares S))

lemma euler_log {S : Finset ℕ} (hs : PrimeSet S) {z : ℕ → ℂ}
    (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹) :
    |Real.log ‖euler S z‖ - ∑ p ∈ S, (z p).re| ≤ squareMass := by
  unfold euler
  rw [norm_prod, Real.log_prod (fun p hp => (single hz (hs p hp)).pos.ne'),
    ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun p hp =>
    local_log (hs p hp) (hz p (hs p hp))).trans (squares S))

lemma approx_loss {S : Finset ℕ} (hs : PrimeSet S) {z : ℕ → ℂ}
    (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ (p:ℝ)⁻¹) :
    |loss S z - ∑ p ∈ S, ((p:ℝ)⁻¹ - (z p).re)| ≤ 2*squareMass := by
  have h := euler_log hs hz
  rw [euler_eq hs hz, Real.log_mul (major_pos hs).ne' (Real.exp_pos _).ne',
    Real.log_exp] at h
  rw [sum_sub_distrib]
  obtain ⟨a,b⟩ := abs_le.mp h
  obtain ⟨c,d⟩ := abs_le.mp (major_sum hs)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/- A telescoping comparison for zeta, including large imaginary parts. -/

lemma exp_remainder (w : ℂ) (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖^2 := by
  by_cases h : ‖w‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans (by nlinarith)
  have he : ‖Complex.exp w‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hw
  have hn := norm_sub_le (Complex.exp w) 1
  rw [norm_one] at hn
  exact (norm_sub_le _ _).trans (by nlinarith)

lemma short_log {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.log (1+x) ∧ Real.log (1+x) ≤ x ∧ |Real.log (1+x)-x| ≤ x^2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+x by linarith)
  have g := Real.one_sub_inv_le_log_of_pos (show 0 < 1+x by linarith)
  have b : (1+x)⁻¹ ≤ 1-x+x^2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    nlinarith [show 0 ≤ x^3 by positivity]
  exact ⟨Real.log_nonneg (by linarith), by linarith, abs_le.mpr ⟨by linarith, by nlinarith⟩⟩

lemma step_error (a : ℂ) (ha : a.re ≤ 0) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp ((Real.log (1+x):ℂ)*a) - 1 - (x:ℂ)*a‖ ≤
      (3 * ‖a‖^2 + ‖a‖) * x^2 := by
  obtain ⟨hl,hu,hd⟩ := short_log hx
  let y := Real.log (1+x)
  have h := exp_remainder ((y:ℂ)*a) (by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hl ha)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl, mul_pow] at h
  rw [show Complex.exp ((y:ℂ)*a)-1-(x:ℂ)*a =
      (Complex.exp ((y:ℂ)*a)-1-(y:ℂ)*a)+((y-x:ℝ):ℂ)*a by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith only [h, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2) (sq_nonneg ‖a‖),
    mul_le_mul_of_nonneg_right hd (norm_nonneg a)]

lemma power_small {a : ℂ} (ha : a.re ≤ 0) {n : ℕ} (hn : 0 < n) :
    ‖(n:ℂ)^a‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) ha

lemma power_step (s : ℂ) (hs : 1 < s.re) {n : ℕ} (hn : 0 < n) :
    ‖((n:ℂ)+1)^(1-s) - (n:ℂ)^(1-s) - (1-s)*(n:ℂ)^(-s)‖ ≤
      (3*‖1-s‖^2+‖1-s‖) * (1/(n:ℝ)^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : (1-s).re ≤ 0 := by simp; linarith
  have hr : 0 < 1+(n:ℝ)⁻¹ := by positivity
  have he : ((n:ℂ)+1)^(1-s) =
      (n:ℂ)^(1-s)*Complex.exp ((Real.log (1+(n:ℝ)⁻¹):ℂ)*(1-s)) := by
    rw [Complex.ofReal_log hr.le, ← Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_natCast,
      ← Complex.mul_cpow_ofReal_nonneg hp.le hr.le]
    congr 1
    push_cast
    field_simp
  have hq : (n:ℂ)^(-s) = (n:ℂ)^(1-s)*(n:ℂ)⁻¹ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hz, Complex.cpow_one]
    field_simp
  have h := step_error (1-s) ha (inv_nonneg.mpr hp.le)
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_pow, ← one_div ((n:ℝ)^2)] at h
  rw [he,hq, show ∀ b c d e : ℂ, b*c-b-d*(b*e) = b*(c-1-e*d) by intros; ring, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (power_small ha hn)).trans h

lemma zeta_partial (s : ℂ) (hs : 1 < s.re) (k : ℕ) :
    ‖(1-s) * ∑ n ∈ range k, ((n:ℂ)+1)^(-s)‖ ≤
      2 + (3*‖1-s‖^2+‖1-s‖)*squareMass := by
  let F (n : ℕ) := ((n:ℂ)+1)^(1-s)
  let G (n : ℕ) := (1-s)*((n:ℂ)+1)^(-s)
  let C := 3*‖1-s‖^2+‖1-s‖
  have hc : 0 ≤ C := by unfold C; positivity
  have h : ‖∑ n ∈ range k, (F (n+1)-F n-G n)‖ ≤ C*squareMass := by
    refine (norm_sum_le ..).trans ?_
    have H := squares ((range k).image Nat.succ)
    rw [sum_image (Nat.succ_injective.injOn)] at H
    refine le_trans ?_ (mul_le_mul_of_nonneg_left H hc)
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    simpa only [F,G,C,Nat.cast_add,Nat.cast_one,Nat.succ_eq_add_one] using
      power_step s hs (Nat.succ_pos n)
  rw [sum_sub_distrib, sum_range_sub] at h
  have h₁ : ‖F k‖ ≤ 1 := by
    simpa [F] using power_small (a := 1-s) (by simp; linarith) (Nat.succ_pos k)
  have h₂ : ‖F 0‖ = 1 := by simp [F]
  rw [mul_sum]
  change ‖∑ n ∈ range k, G n‖ ≤ 2 + C*squareMass
  have ht := norm_sub_le (F k-F 0) (F k-F 0-∑ n ∈ range k, G n)
  rw [sub_sub_cancel] at ht
  linarith only [ht,h,h₁,h₂,norm_sub_le (F k) (F 0)]

lemma zeta_bound {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 2/‖1-s‖ + (3*‖1-s‖+1)*squareMass := by
  have ht : Summable (fun n : ℕ => ((n:ℂ)+1)^(-s)) := by
    have h := (summable_riemannZetaSummand hs).of_norm.comp_injective Nat.succ_injective
    simpa [Function.comp_def, riemannZetaSummandHom] using h
  have hu := (ht.hasSum.tendsto_sum_nat.const_mul (1-s)).norm
  have hh := le_of_tendsto hu (Eventually.of_forall (zeta_partial s hs))
  have he : (∑' n : ℕ, ((n:ℂ)+1)^(-s)) = riemannZeta s := by
    simp only [zeta_eq_tsum_one_div_nat_add_one_cpow hs, one_div, Complex.cpow_neg]
  have hp : 0 < ‖1-s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro h
    rw [← h, Complex.one_re] at hs
    exact lt_irrefl _ hs))
  rw [he,norm_mul] at hh
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  nlinarith only [hh]

/- Comparison with shifted Euler products. -/

def phase (v : ℝ) (p : ℕ) : ℂ :=
  Complex.exp (-Complex.I * v * Real.log (p:ℝ))

lemma phase_norm (v : ℝ) (p : ℕ) : ‖phase v p‖ = 1 := by
  unfold phase
  rw [show -Complex.I * v * Real.log (p:ℝ) =
    ((-(v * Real.log (p:ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma phase_add (v w : ℝ) (p : ℕ) :
    phase (v+w) p = phase v p * phase w p := by
  simp only [phase, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

lemma phase_mul (v : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    phase v (m*n) = phase v m * phase v n := by
  simp only [phase, Nat.cast_mul, Real.log_mul (by positivity : (m:ℝ) ≠ 0)
    (by positivity : (n:ℝ) ≠ 0), Complex.ofReal_add, mul_add, Complex.exp_add]

def twist (f : ℕ → ℂ) (v : ℝ) (n : ℕ) := f n * phase v n / (n:ℂ)

lemma twist_norm (f : ℕ → ℂ) (v : ℝ) (n : ℕ) :
    ‖twist f v n‖ = ‖f n‖ / (n:ℝ) := by
  rw [twist,norm_div,norm_mul,phase_norm,mul_one,Complex.norm_natCast]

lemma twist_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (v : ℝ)
    (p : ℕ) (_hp : Nat.Prime p) : ‖twist f v p‖ ≤ (p:ℝ)⁻¹ := by
  rw [twist_norm, ← one_div]
  exact div_le_div_of_nonneg_right (hf p) (Nat.cast_nonneg _)

def twistHom (f : ℕ → ℂ) (hf : f 1 = 1) (hm : ∀ m n, f (m*n) = f m * f n)
    (v : ℝ) : ℕ →* ℂ where
  toFun := twist f v
  map_one' := by simp [twist,hf,phase]
  map_mul' m n := by
    by_cases h : m = 0
    · simp [twist,h]
    by_cases k : n = 0
    · simp [twist,k]
    rw [twist,hm,phase_mul _ (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero k),
      Nat.cast_mul,twist,twist,div_mul_div_comm,mul_mul_mul_comm]

def distance (S : Finset ℕ) (f : ℕ → ℂ) (v : ℝ) :=
  ∑ p ∈ S, (1 - (f p * phase v p).re) / (p:ℝ)

lemma distance_loss {S : Finset ℕ} (hs : PrimeSet S) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (v : ℝ) :
    |loss S (twist f v) - distance S f v| ≤ 2*squareMass := by
  have he : distance S f v = ∑ p ∈ S, ((p:ℝ)⁻¹ - (twist f v p).re) := by
    apply sum_congr rfl
    intro p _
    rw [twist, ← Complex.ofReal_natCast, Complex.div_ofReal_re, sub_div, one_div]
  rw [he]
  exact approx_loss hs (twist_le hf v)

lemma major_lower {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ major (primes x) := by
  let z : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)⁻¹
    map_one' := by simp
    map_mul' := by intro m n; rw [Nat.cast_mul, mul_inv_rev, mul_comm] }
  have hz {p : ℕ} (hp : p.Prime) : ‖z p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (inv_half hp).trans_lt (by norm_num)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := z) hz (primes x)).2
  rw [filter_true_of_mem (prime_set x)] at H
  have h : HasSum ((Nat.factoredNumbers (primes x)).indicator z) (major (primes x)) :=
    hasSum_subtype_iff_indicator.mp H
  have h₁ := h.summable.sum_le_tsum (initial x) (fun n _ => by
    simp only [Set.indicator]
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg n)
    · exact le_rfl)
  rw [h.tsum_eq] at h₁
  refine (log_le_harmonic_floor x hx).trans (le_trans ?_ h₁)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  refine sum_le_sum fun n hn => ?_
  have hn' := (initial_iff hx).mp hn
  have hmem : n ∈ Nat.factoredNumbers (primes x) := by
    refine Nat.mem_factoredNumbers'.mpr fun p hp hd => mem_filter.mpr ⟨?_,hp⟩
    exact (initial_iff hx).mpr ⟨hp.pos,(Nat.cast_le.mpr (Nat.le_of_dvd hn'.1 hd)).trans hn'.2⟩
  rw [Set.indicator_of_mem hmem,Rat.cast_inv,Rat.cast_natCast]
  exact le_rfl

def shift (N v : ℝ) : ℂ := 1 + ((N⁻¹:ℝ):ℂ) + (v:ℂ)*Complex.I
def shifted (N v : ℝ) (p : ℕ) : ℂ := (p:ℂ)^(-shift N v)

lemma shift_re {N : ℝ} (hn : 0 < N) (v : ℝ) : 1 < (shift N v).re := by
  simp [shift, hn]

lemma shifted_eq (N v : ℝ) {p : ℕ} (hp : 0 < p) :
    shifted N v p = (Real.exp (-(Real.log p / N)):ℂ) * (phase v p / (p:ℂ)) := by
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hlog : (Real.log p:ℂ) = Complex.log p := Complex.ofReal_log (by positivity)
  unfold shifted shift phase
  rw [Complex.cpow_def_of_ne_zero h, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_inv, hlog, div_eq_mul_inv (Complex.exp _) (p:ℂ),
    show (p:ℂ)⁻¹ = Complex.exp (-Complex.log p) by rw [Complex.exp_neg, Complex.exp_log h], ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

lemma shifted_norm {N : ℝ} (hn : 0 < N) (v : ℝ) (p : ℕ) (hp : p.Prime) :
    ‖shifted N v p‖ ≤ (p:ℝ)⁻¹ := by
  rw [shifted_eq N v hp.pos, norm_mul, norm_div, phase_norm, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),one_div]
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) hn.le)))

def cosine (x v : ℝ) := ∑ p ∈ primes x, (phase v p).re / p

lemma shift_sum {x : ℝ} (hx : 1 < x) (v : ℝ) :
    |cosine x v - ∑ p ∈ primes x, (shifted (Real.log x) v p).re| ≤ 2 := by
  have hn := Real.log_pos hx
  unfold cosine
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h := div_le_div_of_nonneg_right (prime_log_mass hx.le) hn.le
  rw [mul_div_cancel_right₀ _ hn.ne', sum_div] at h
  refine le_trans (sum_le_sum ?_) h
  intro p hp
  have hpp := (prime_set x p hp).pos
  let y := Real.log (p:ℝ)/Real.log x
  have hy : 0 ≤ y := div_nonneg (Real.log_nonneg (by exact_mod_cast hpp)) hn.le
  have hr : |1-Real.exp (-y)| ≤ y := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    linarith [Real.add_one_le_exp (-y)]
  rw [shifted_eq _ _ hpp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Complex.ofReal_natCast,
    Complex.div_ofReal_re, ← one_sub_mul,abs_mul,abs_div,abs_of_nonneg (a := (p:ℝ)) (Nat.cast_nonneg p)]
  refine (mul_le_mul hr (div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans_eq (phase_norm v p)) (Nat.cast_nonneg p))
    (by positivity) hy).trans_eq ?_
  unfold y
  ring

lemma cosine_zero (x : ℝ) : cosine x 0 = ∑ p ∈ primes x, (p:ℝ)⁻¹ := by
  simp [cosine, phase, one_div]

lemma two_products {x : ℝ} (hx : 1 < x) (v : ℝ) :
    Real.exp (cosine x 0 + cosine x v - 4 - 2*squareMass) ≤
      ‖riemannZeta (shift (Real.log x) 0)‖ * ‖riemannZeta (shift (Real.log x) v)‖ := by
  let N := Real.log x
  have hn : 0 < N := Real.log_pos hx
  have lim (w : ℝ) := (riemannZeta_eulerProduct (shift_re hn w)).norm
  refine ge_of_tendsto ((lim 0).mul (lim v)) ?_
  filter_upwards [eventually_ge_atTop (⌊x⌋₊+1)] with k hk
  let S := k.primesBelow
  have hs : PrimeSet S := fun _ hp => Nat.prime_of_mem_primesBelow hp
  have hsub : primes x ⊆ S := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    exact Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le
      (Nat.lt_succ_of_le (mem_Icc.mp h).2) hk, hp'⟩
  let U (w : ℝ) := ‖euler S (shifted N w)‖
  have pu (w : ℝ) : 0 < U w :=
    (product_block _ _ hs fun p hp => shifted_norm hn w p (hs p hp)).pos
  change _ ≤ U 0 * U v
  rw [← Real.log_le_log_iff (Real.exp_pos _) (mul_pos (pu _) (pu _)), Real.log_exp,
    Real.log_mul (pu 0).ne' (pu v).ne']
  have h : (∑ p ∈ primes x, (shifted N 0 p).re) +
      (∑ p ∈ primes x, (shifted N v p).re) ≤
      (∑ p ∈ S, (shifted N 0 p).re) + (∑ p ∈ S, (shifted N v p).re) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    have he : (shifted N 0 p).re = ‖shifted N v p‖ := by
      rw [shifted_eq N 0 (hs p hp).pos, shifted_eq N v (hs p hp).pos,
        norm_mul, norm_div, phase_norm, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        ← Complex.ofReal_natCast,Complex.div_ofReal_re]
      simp [phase]
    rw [he]
    linarith [(abs_le.mp (Complex.abs_re_le_norm (shifted N v p))).1]
  have h₁ (w : ℝ) : cosine x w - (∑ p ∈ primes x, (shifted N w p).re) ≤ 2 :=
    (abs_le.mp (shift_sum hx w)).2
  have h₂ (w : ℝ) : -squareMass ≤ Real.log (U w) - ∑ p ∈ S, (shifted N w p).re :=
    (abs_le.mp (euler_log hs (shifted_norm hn w))).1
  linarith only [h,h₁ v,h₁ 0,h₂ v,h₂ 0]

def zConst := 2 + 4*squareMass
def err := 4 + 5*squareMass + 2*Real.log zConst

lemma zConst_lb : 1 ≤ zConst := by unfold zConst; linarith [squareMass_nn]
lemma err_lb : 4 + 5*squareMass ≤ err := by
  unfold err
  linarith [Real.log_nonneg zConst_lb]

lemma zeta_real {N : ℝ} (h : 1 ≤ N) :
    ‖riemannZeta (shift N 0)‖ ≤ zConst * N := by
  have hn : 0 < N := by linarith
  refine (zeta_bound (shift_re hn 0)).trans ?_
  rw [show 1-shift N 0 = -((N⁻¹:ℝ):ℂ) by simp [shift],norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn), div_inv_eq_mul]
  have hl : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  unfold zConst
  nlinarith only [mul_le_mul_of_nonneg_right (show 3*N⁻¹+1 ≤ 4*N by linarith)
    squareMass_nn]

lemma zeta_im {N v : ℝ} (hn : 1 ≤ N) (hv : v ≠ 0) :
    ‖riemannZeta (shift N v)‖ ≤ zConst * (1+|v|+1/|v|) := by
  have hp : 0 < N := by linarith
  have h₁ : |v| ≤ ‖1-shift N v‖ := by
    simpa [shift] using Complex.abs_im_le_norm (1-shift N v)
  have h₂ : ‖1-shift N v‖ ≤ 1+|v| := by
    rw [show 1-shift N v = -((N⁻¹:ℝ):ℂ) - v*Complex.I by unfold shift; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    linarith [inv_le_one_of_one_le₀ hn]
  refine (zeta_bound (shift_re hp v)).trans ?_
  have h₃ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (abs_pos.mpr hv) h₁
  have hA : 3*‖1-shift N v‖+1 ≤ 4*(1+|v|+1/|v|) := by
    linarith [show 0 ≤ 1/|v| by positivity, abs_nonneg v]
  have hB : 2 / |v| ≤ 2*(1+|v|+1/|v|) := by
    rw [div_eq_mul_one_div]
    have hv0 := abs_nonneg v
    have hq : 0 ≤ 1/|v| := by positivity
    nlinarith
  have hC := mul_le_mul_of_nonneg_right hA squareMass_nn
  have hD := h₃.trans hB
  have hR : (2 + 4*squareMass)*(1+|v|+1/|v|) =
      2*(1+|v|+1/|v|) + 4*(1+|v|+1/|v|)*squareMass := by ring
  unfold zConst
  rw [hR]
  linarith only [hD, hC]

lemma mertens {x : ℝ} (hx : 1 < x) (h : 1 ≤ Real.log x) :
    |cosine x 0 - Real.log (Real.log x)| ≤ err := by
  have hn := Real.log_pos hx
  have hp := lt_of_lt_of_le zero_lt_one zConst_lb
  have ht := (two_products hx 0).trans (mul_self_le_mul_self (norm_nonneg _) (zeta_real h))
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_mul hp.ne' hn.ne'] at ht
  have he := major_sum (prime_set x)
  rw [← cosine_zero] at he
  have hl := Real.log_le_log hn (major_lower (by linarith : 0 ≤ x))
  unfold err
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp he).2, squareMass_nn, Real.log_nonneg zConst_lb]

lemma cosine_upper {x v : ℝ} (hx : 1 < x) (hn : 1 ≤ Real.log x) (hv : v ≠ 0) :
    cosine x v ≤ Real.log (1+|v|+1/|v|) + err := by
  have hp := lt_of_lt_of_le zero_lt_one zConst_lb
  have hh := Real.log_pos hx
  have hq : 0 < 1+|v|+1/|v| := by positivity
  have ht := (two_products hx v).trans (mul_le_mul (zeta_real hn)
    (zeta_im hn hv) (norm_nonneg _) (by positivity))
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_mul hp.ne' hh.ne',
    Real.log_mul hp.ne' hq.ne'] at ht
  have he := major_sum (prime_set x)
  rw [← cosine_zero] at he
  have hl := Real.log_le_log hh (major_lower (by linarith : 0 ≤ x))
  unfold err
  linarith [(abs_le.mp he).2, squareMass_nn]

/- Repulsion of two twists. -/

lemma phase_near {p : ℕ} (hp : 0 < p) (v : ℝ) :
    ‖phase v p - 1‖ ≤ |v| * Real.log p := by
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  unfold phase
  rw [show -Complex.I * v * Real.log p = Complex.I * ((-(v*Real.log p):ℝ):ℂ) by
    push_cast; ring]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hl]

lemma distance_near {x : ℝ} (hx : 1 ≤ x) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (u v : ℝ) :
    |distance (primes x) f (u+v) - distance (primes x) f u| ≤ 2 * |v| * Real.log x := by
  unfold distance
  rw [← sum_sub_distrib, mul_comm 2, mul_assoc]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (prime_log_mass hx) (abs_nonneg v)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_nonneg (a := (p:ℝ)) (Nat.cast_nonneg p),
    ← Complex.sub_re,phase_add,← mul_assoc,← mul_one_sub,← mul_div_assoc]
  gcongr
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,phase_norm,mul_one,norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf p)).trans
    (phase_near (prime_set x p hp).pos v)

lemma cosine_near {x : ℝ} (hx : 1 ≤ x) (v : ℝ) :
    |cosine x 0 - cosine x v| ≤ 2 * |v| * Real.log x := by
  have h := distance_near hx (f := fun _ => 1) (by simp) 0 v
  simp only [zero_add,distance,one_mul,sub_div,sum_sub_distrib,
    sub_sub_sub_cancel_left] at h
  exact h

lemma distance_nonneg {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (S : Finset ℕ) (v : ℝ) :
    0 ≤ distance S f v := by
  refine sum_nonneg fun p _ => div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg _)
  exact (Complex.re_le_norm _).trans (by rw [norm_mul,phase_norm,mul_one]; exact hf _)

lemma tangent {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ = 1) :
    7/12 - 2/3*b.re ≤ (1-a.re)+(1-(a*b).re) := by
  have h : a.re + (a*b).re ≤ ‖1+b‖ := by
    rw [← Complex.add_re, ← mul_one_add]
    exact (Complex.re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ha)
  have he : ‖1+b‖^2 = 2 + 2*b.re := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_eq_norm_sq b,hb]
    simp; ring
  nlinarith only [h,he,sq_nonneg (‖1+b‖-3/2)]

lemma repulsion {x : ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (u v : ℝ) (S : Finset ℕ) (hs : S ⊆ primes x) :
    7/12 * (∑ p ∈ S, (p:ℝ)⁻¹) - 2/3 * (∑ p ∈ S, (phase v p).re / p) ≤
      distance (primes x) f u + distance (primes x) f (u+v) := by
  have sub (w : ℝ) : distance S f w ≤ distance (primes x) f w := by
    have h : distance (primes x \ S) f w + distance S f w = distance (primes x) f w :=
      sum_sdiff hs
    rw [← h]
    exact le_add_of_nonneg_left (distance_nonneg hf _ _)
  refine le_trans ?_ (add_le_add (sub u) (sub (u+v)))
  unfold distance
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have ha : ‖f p*phase u p‖ ≤ 1 := by rw [norm_mul,phase_norm,mul_one]; exact hf _
  rw [phase_add,← mul_assoc]
  convert div_le_div_of_nonneg_right (tangent ha (phase_norm v p)) (Nat.cast_nonneg p)
    using 1 <;> ring

lemma repulsion_mid {x : ℝ} (hx : 1 < x) (hn : 1 ≤ Real.log x)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (u v : ℝ)
    (hv : 1 / Real.sqrt (Real.log x) < |v|) (hv' : |v| ≤ 1) :
    7/24 * Real.log (Real.log x) - 4*err - 4 ≤
      distance (primes x) f u + distance (primes x) f (u+v) := by
  let N := Real.log x
  let y := 1/|v|
  let Z := Real.exp y
  have hp : 0 < N := Real.log_pos hx
  have hvp : 0 < |v| := (one_div_pos.mpr (Real.sqrt_pos.mpr hp)).trans hv
  have hy : 1 ≤ y := (one_le_div₀ hvp).mpr hv'
  have hy' : y ≤ Real.sqrt N := (div_le_iff₀ hvp).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ (Real.sqrt_pos.2 hp)).mp hv |>.le)
  have hyN : y ≤ N := hy'.trans ((Real.sqrt_le_left hp.le).mpr (by
    change 1 ≤ N at hn; nlinarith))
  have hz : 1 < Z := Real.one_lt_exp_iff.mpr (by linarith)
  have hzl : Real.log Z = y := Real.log_exp _
  have hz' : Z ≤ x := (Real.log_le_log_iff (Real.exp_pos _) (by linarith)).mp
    (hzl.le.trans hyN)
  have ht := prime_mono hz'
  have h := repulsion (x := x) hf u v (primes x \ primes Z) sdiff_subset
  rw [sum_sdiff_eq_sub ht, sum_sdiff_eq_sub ht, ← cosine_zero, ← cosine_zero] at h
  change 7/12*(cosine x 0-cosine Z 0) - 2/3*(cosine x v-cosine Z v) ≤ _ at h
  have h₁ := abs_le.mp (mertens hx hn)
  have h₂ := abs_le.mp (mertens hz (by rwa [hzl]))
  have h₃ := (abs_le.mp (cosine_near hz.le v)).2
  rw [hzl] at h₂ h₃
  have he : 2 * |v| * y = 2 := by unfold y; field_simp
  have hl := Real.log_le_log (by linarith : 0 < y) hy'
  rw [Real.log_sqrt hp.le] at hl
  have hu := cosine_upper hx hn (abs_pos.mp hvp)
  have hlog := Real.log_le_log (by positivity : 0 < 1+|v|+1/|v|)
    (show 1+|v|+1/|v| ≤ 3*y by change 1+|v|+y ≤ 3*y; linarith)
  rw [Real.log_mul (by norm_num) (by linarith : y ≠ 0)] at hlog
  change Real.log y ≤ Real.log (Real.log x)/2 at hl
  linarith only [h,h₁.1,h₂.1,h₂.2,h₃,he,hl,hu,hlog,err_lb,squareMass_nn,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

lemma repulsion_far {x : ℝ} (hx : 1 < x) (hn : 1 ≤ Real.log x)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (u v : ℝ) (hv : 1 ≤ |v|) :
    7/12 * Real.log (Real.log x) - 2/3 * Real.log (1+|v|) - 4*err - 4 ≤
      distance (primes x) f u + distance (primes x) f (u+v) := by
  have h := repulsion (x := x) hf u v (primes x) Subset.rfl
  rw [← cosine_zero] at h
  change 7/12*cosine x 0 - 2/3*cosine x v ≤ _ at h
  have hp : 0 < |v| := by linarith
  have hl := Real.log_le_log (by positivity : 0 < 1+|v|+1/|v|)
    (show 1+|v|+1/|v| ≤ 2*(1+|v|) by linarith [one_div_le_one_div_of_le one_pos hv])
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  linarith only [h,hl,cosine_upper hx hn (abs_pos.mp hp),(abs_le.mp (mertens hx hn)).1,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),err_lb,squareMass_nn]

/- Smoothing in the log coordinate. Keep the Fourier variable in cycles. -/

open scoped Convolution

def box (a b : ℝ) : ℝ → ℂ := (Set.Icc a b).indicator (fun _ => 1)
def window (c e : ℝ) := box e (c-e) ⋆[ContinuousLinearMap.mul ℂ ℂ] box (-e) e
def height (c e x : ℝ) := max (min (c-e) (x+e) - max e (x-e)) 0

lemma window_eq (c e x : ℝ) : window c e x = (height c e x : ℂ) := by
  let I := Set.Icc (max e (x-e)) (min (c-e) (x+e))
  have he : (fun t => box e (c-e) t * box (-e) e (x-t)) =
      I.indicator (fun _ => (1:ℂ)) := by
    funext t
    have hi : t ∈ I ↔ t ∈ Set.Icc e (c-e) ∧ x-t ∈ Set.Icc (-e) e := by
      simp only [I,Set.mem_Icc,max_le_iff,le_min_iff]
      constructor
      · rintro ⟨⟨a,b⟩,d,g⟩
        exact ⟨⟨a,d⟩,by linarith,by linarith⟩
      · rintro ⟨⟨a,b⟩,d,g⟩
        exact ⟨⟨a,by linarith⟩,b,by linarith⟩
    simp only [box,Set.indicator,hi]
    split_ifs <;> simp_all
  change (∫ t, box e (c-e) t * box (-e) e (x-t)) = _
  rw [he,integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,
    Complex.real_smul,mul_one]
  rfl

lemma window_zero {c e x : ℝ} (h : x ≤ 0 ∨ c ≤ x) : window c e x = 0 := by
  rw [window_eq,height,max_eq_right,Complex.ofReal_zero]
  rcases h with h | h
  · linarith [min_le_right (c-e) (x+e), le_max_left e (x-e)]
  · linarith [min_le_left (c-e) (x+e), le_max_right e (x-e)]

lemma window_flat {c e x : ℝ} (he : 0 ≤ e) (hx : 2*e ≤ x) (hy : x ≤ c-2*e) :
    window c e x = ((2*e:ℝ):ℂ) := by
  have h₁ : min (c-e) (x+e) = x+e := min_eq_right (by linarith)
  have h₂ : max e (x-e) = x-e := max_eq_right (by linarith)
  rw [window_eq,height,h₁,h₂,max_eq_left (by linarith)]
  congr 1
  ring

lemma height_le (c x : ℝ) {e : ℝ} (he : 0 ≤ e) :
    0 ≤ height c e x ∧ height c e x ≤ 2*e :=
  ⟨le_max_right _ _,max_le (by
    linarith [min_le_right (c-e) (x+e),le_max_right e (x-e)]) (by linarith)⟩

lemma box_int (a b : ℝ) : Integrable (box a b) :=
  (show IntegrableOn (fun _ : ℝ => (1:ℂ)) (Set.Icc a b) volume from
    continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

lemma window_int (c e : ℝ) : Integrable (window c e) :=
  (box_int e (c-e)).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (box_int (-e) e)

lemma window_cont (c e : ℝ) : Continuous (window c e) := by
  rw [show window c e = fun x => (height c e x:ℂ) from funext (window_eq c e)]
  unfold height
  fun_prop

def ang (y : ℝ) := 2*Real.pi*y

lemma box_hat {a b : ℝ} (h : a ≤ b) (y : ℝ) :
    𝓕 (box a b) y = ∫ t in a..b, Complex.exp ((-ang y:ℂ)*Complex.I*t) := by
  rw [Real.fourier_real_eq_integral_exp_smul,intervalIntegral.integral_of_le h,
    ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Set.Icc a b
  · simp only [box,Set.indicator_of_mem ht,smul_eq_mul,mul_one,ang]
    congr 1
    push_cast
    ring
  · simp [box,ht]

lemma box_hat_bound {a b : ℝ} (h : a ≤ b) (y : ℝ) :
    ‖𝓕 (box a b) y‖ ≤ b-a ∧ |ang y| * ‖𝓕 (box a b) y‖ ≤ 2 := by
  have he (t : ℝ) : ‖Complex.exp ((-ang y:ℂ)*Complex.I*t)‖ = 1 := by
    rw [mul_right_comm, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  rw [box_hat h]
  constructor
  · have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t => Complex.exp ((-ang y:ℂ)*Complex.I*t)) (C := 1)
      (fun t _ => (he t).le)
    simpa [abs_of_nonneg (sub_nonneg.mpr h)] using H
  · by_cases hz : ang y = 0
    · simp [hz]
    have hne : (-ang y:ℂ)*Complex.I ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hz)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne,norm_div,norm_mul,Complex.norm_I,mul_one,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,mul_div_cancel₀ _ (abs_ne_zero.mpr hz)]
    exact (norm_sub_le _ _).trans (by rw [he,he]; norm_num)

lemma window_hat {c e : ℝ} (he : 0 ≤ e) (hc : 2*e ≤ c) (y : ℝ) :
    ‖𝓕 (window c e) y‖ ≤ c*(2*e) ∧
    |ang y| * ‖𝓕 (window c e) y‖ ≤ 4*e ∧
    |ang y|^2 * ‖𝓕 (window c e) y‖ ≤ 4 := by
  have ha : e ≤ c-e := by linarith
  have hb : -e ≤ e := by linarith
  obtain ⟨a,b⟩ := box_hat_bound ha y
  obtain ⟨d,g⟩ := box_hat_bound hb y
  unfold window
  rw [Real.fourier_mul_convolution_eq (box_int _ _) (box_int _ _),norm_mul]
  have h₁ := a.trans (by linarith : c-e-e ≤ c)
  have h₂ := d.trans (by linarith : e - -e ≤ 2*e)
  refine ⟨mul_le_mul h₁ h₂ (norm_nonneg _) (by linarith), ?_, ?_⟩
  · rw [← mul_assoc]
    exact (mul_le_mul b h₂ (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [sq,mul_mul_mul_comm]
    exact (mul_le_mul b g (by positivity) (by norm_num)).trans_eq (by norm_num)

lemma hat_int {c e : ℝ} (he : 0 ≤ e) (hc : 2*e ≤ c) : Integrable (𝓕 (window c e)) := by
  have hct : Continuous (𝓕 (window c e)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (window_int c e)
  refine (integrable_inv_one_add_sq.const_mul (c*(2*e)+4)).mono' hct.aestronglyMeasurable ?_
  filter_upwards with y
  obtain ⟨a,_,b⟩ := window_hat he hc y
  have h : y^2 ≤ |ang y|^2 := by
    rw [sq_abs,ang,mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [Real.pi_gt_three])
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith only [a,b,mul_le_mul_of_nonneg_right h (norm_nonneg (𝓕 (window c e) y))]

lemma inversion {c e : ℝ} (he : 0 ≤ e) (hc : 2*e ≤ c) (x : ℝ) :
    (∫ y : ℝ, Complex.exp (↑(ang y*x)*Complex.I) * 𝓕 (window c e) y) = window c e x := by
  have h := congrFun ((window_cont c e).fourierInv_fourier_eq (window_int c e)
    (hat_int he hc)) x
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at h
  simpa only [ang,mul_neg,neg_mul,neg_neg,smul_eq_mul] using h

def tone (x y : ℝ) := Complex.exp (↑(ang y*x)*Complex.I)
def poly (D : Finset ℕ) (a : ℕ → ℂ) (y : ℝ) :=
  ∑ n ∈ D, a n * tone (Real.log n) y
def spectrum (a : ℕ → ℂ) (y : ℝ) :=
  ∑' n : ℕ, a n * tone (Real.log n) y

lemma tone_norm (x y : ℝ) : ‖tone x y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma tone_cont (x : ℝ) : Continuous (tone x) := by unfold tone ang; fun_prop

lemma tone_add (x z y : ℝ) : tone (x+z) y = tone x y * tone z y := by
  simp only [tone,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma spectrum_sift {f : ℕ → ℂ} (hf : f 1 = 1)
    (hm : ∀ m n, f (m*n) = f m * f n) (hb : ∀ n, ‖f n‖ ≤ 1)
    {S : Finset ℕ} {B : ℕ → Finset ℕ} {J : Finset ℕ} (hs : PrimeSet S)
    (h : separated S B J) (t y : ℝ) :
    spectrum (series S B J (twist f t)) y = sift S B J (twist f (t-ang y)) := by
  have H := (sieve_sum S B J (twistHom f hf hm (t-ang y)) (twist_le hb _) hs h).tsum_eq
  refine Eq.trans (tsum_congr ?_) H
  intro n
  change series S B J (twist f t) n * tone (Real.log n) y =
    series S B J (twist f (t-ang y)) n
  have he : phase (t-ang y) n = phase t n * tone (Real.log n) y := by
    unfold phase tone
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [series,twist,he]
  split <;> ring

lemma tone_int {F : ℝ → ℂ} (h : Integrable F) (x : ℝ) :
    Integrable fun y => tone x y * F y :=
  h.bdd_mul (tone_cont x).aestronglyMeasurable
    (Eventually.of_forall fun y => (tone_norm x y).le)

lemma poly_int {F : ℝ → ℂ} (h : Integrable F) (D : Finset ℕ) (a : ℕ → ℂ) :
    Integrable fun y => F y * poly D a y := by
  simp only [poly,mul_sum]
  apply integrable_finsetSum
  intro n _
  simp only [← mul_assoc]
  exact (h.mul_const _).mul_bdd (tone_cont _).aestronglyMeasurable
    (Eventually.of_forall fun y => (tone_norm _ y).le)

lemma poly_integral {F : ℝ → ℂ} (h : Integrable F) (D : Finset ℕ) (a : ℕ → ℂ) :
    (∫ y, F y * poly D a y) =
      ∑ n ∈ D, a n * ∫ y, tone (Real.log n) y * F y := by
  simp only [poly,mul_sum]
  simp_rw [show ∀ n y, F y * (a n * tone (Real.log n) y) =
    a n * (tone (Real.log n) y * F y) by intros; ring]
  rw [integral_finsetSum D (f := fun n y => a n * (tone (Real.log n) y * F y))
    (fun n _ => (tone_int h _).const_mul _)]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

lemma spectrum_integral {F : ℝ → ℂ} (h : Integrable F) {r : ℕ → ℂ} (hr : Summable r) :
    (∫ y, F y * spectrum r y) =
      ∑' n : ℕ, r n * ∫ y, tone (Real.log n) y * F y := by
  let G (n : ℕ) (y : ℝ) := r n * (tone (Real.log n) y * F y)
  have hi (n : ℕ) : Integrable (G n) := (tone_int h _).const_mul _
  have hsum : Summable (fun n => ∫ y, ‖G n y‖) := by
    simp only [G,norm_mul,tone_norm,one_mul,integral_const_mul]
    exact hr.norm.mul_right _
  have he : (fun y => F y * spectrum r y) = fun y => ∑' n, G n y := by
    funext y
    rw [spectrum, ← tsum_mul_left]
    exact tsum_congr fun n => by unfold G; ring
  rw [he, ← integral_tsum_of_summable_integral_norm hi hsum]
  exact tsum_congr fun _ => integral_const_mul _ _

lemma poly_pair {F : ℝ → ℂ} (h : Integrable F) (D K : Finset ℕ) (a b : ℕ → ℂ) :
    (∫ y, F y * poly D a y * poly K b y) =
      ∑ d ∈ D, a d * ∑ k ∈ K, b k * ∫ y,
        tone (Real.log k) y * (tone (Real.log d) y * F y) := by
  simp_rw [show ∀ y, F y * poly D a y * poly K b y = F y * poly K b y * poly D a y
    from fun _ => mul_right_comm ..]
  rw [poly_integral (poly_int h K b) D a]
  refine sum_congr rfl fun d _ => ?_
  simp_rw [show ∀ y, tone (Real.log d) y * (F y * poly K b y) =
    tone (Real.log d) y * F y * poly K b y from fun _ => (mul_assoc ..).symm]
  rw [poly_integral (tone_int h _) K b]

lemma triple_inversion {c e : ℝ} (he : 0 ≤ e) (hc : 2*e ≤ c)
    (N : ℝ) (D K : Finset ℕ) (a b r : ℕ → ℂ) (hr : Summable r) :
    (∫ y, tone (-N) y * 𝓕 (window c e) y * poly D a y * poly K b y * spectrum r y) =
      ∑' n : ℕ, r n * ∑ d ∈ D, a d * ∑ k ∈ K, b k *
        window c e (Real.log k + (Real.log d + (Real.log n + -N))) := by
  have h := tone_int (hat_int he hc) (-N)
  rw [spectrum_integral (poly_int (poly_int h D a) K b) hr]
  refine tsum_congr fun n => ?_
  have move (y : ℝ) (u : ℂ) : tone (Real.log n) y * (u * poly D a y * poly K b y) =
      tone (Real.log n) y * u * poly D a y * poly K b y := by ring
  simp_rw [move]
  rw [poly_pair (tone_int h _) D K a b]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  congr 1
  refine sum_congr rfl fun k _ => ?_
  congr 1
  have join (x z y : ℝ) (a : ℂ) :
      tone x y * (tone z y * a) = tone (x+z) y * a := by rw [tone_add,mul_assoc]
  simp_rw [join]
  exact inversion he hc _

/- Two translated boxes, adapted from the parent reduction. -/
private def shiftBox (X : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∫ s in (-X)..X, ∫ t in (-(2*X))..(2*X), F (t + s)

private lemma shift_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hc : Continuous F) (a b : ℝ) :
    Continuous fun s : ℝ => ∫ t in a..b, F (t + s) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t : ℝ => F (t + s))
  change Continuous (fun p : ℝ × ℝ => F (p.2 + p.1))
  exact hc.comp (continuous_snd.add continuous_fst)

private lemma box_sum (X : ℝ) (S : Finset ℕ) (g : ℕ → ℝ → ℂ)
    (hg : ∀ i ∈ S, Continuous (g i)) :
    shiftBox X (fun t => ∑ i ∈ S, g i t) = ∑ i ∈ S, shiftBox X (g i) := by
  have h (s : ℝ) :
      (∫ t in (-(2*X))..(2*X), ∑ i ∈ S, g i (t + s)) =
        ∑ i ∈ S, ∫ t in (-(2*X))..(2*X), g i (t + s) :=
    intervalIntegral.integral_finsetSum (f := fun i t => g i (t + s))
      fun i hi => ((hg i hi).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  unfold shiftBox
  simp_rw [h]
  exact intervalIntegral.integral_finsetSum
    (f := fun i s => ∫ t in (-(2*X))..(2*X), g i (t + s))
    fun i hi => (shift_cont (hg i hi) _ _).intervalIntegrable _ _

private lemma box_lower {X T : ℝ} (hx : 0 < X) (ht : 0 ≤ T) (htx : T ≤ X)
    {F : ℝ → ℝ} (hc : Continuous F) (hp : ∀ t, 0 ≤ F t) :
    2 * X * (∫ t in (-T)..T, F t) ≤ ‖shiftBox X (fun t => (F t : ℂ))‖ := by
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun _ => ∫ t in (-T)..T, F t)
    (g := fun s => ∫ t in (-(2*X))..(2*X), F (t + s))
    (show -X ≤ X by linarith) intervalIntegrable_const
    ((shift_cont hc _ _).intervalIntegrable _ _) (by
      intro s hs
      rw [intervalIntegral.integral_comp_add_right F s]
      exact intervalIntegral.integral_mono_interval (by linarith [hs.2]) (by linarith)
        (by linarith [hs.1]) (Filter.Eventually.of_forall hp) (hc.intervalIntegrable _ _))
  rw [intervalIntegral.integral_const, smul_eq_mul, show X - -X = 2*X by ring] at h
  unfold shiftBox
  simp only [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact h.trans (le_abs_self _)

private def wave (d t : ℝ) := Complex.exp (((d : ℂ) * Complex.I) * (t : ℂ))

private lemma wave_norm (d t : ℝ) : ‖wave d t‖ = 1 := by
  unfold wave
  rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private lemma box_wave (X d : ℝ) (c : ℂ) :
    shiftBox X (fun t => c * wave d t) =
      c * (∫ t in (-(2*X))..(2*X), wave d t) * (∫ s in (-X)..X, wave d s) := by
  have ha (t s : ℝ) : c * wave d (t + s) = (c * wave d t) * wave d s := by
    simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  unfold shiftBox
  simp_rw [ha]
  rw [show (fun s : ℝ => ∫ t in (-(2*X))..(2*X), c * wave d t * wave d s) =
      fun s => (c * (∫ t in (-(2*X))..(2*X), wave d t)) * wave d s by
        funext s
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]]
  exact intervalIntegral.integral_const_mul _ _

private lemma wave_short (d Y : ℝ) (hy : 0 ≤ Y) :
    ‖∫ t in (-Y)..Y, wave d t‖ ≤ 2*Y := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Y) (b := Y)
    (f := wave d) (C := 1) (fun t _ => (wave_norm d t).le)
  rw [abs_of_nonneg (by linarith : 0 ≤ Y - -Y)] at h
  linarith

private lemma wave_gap {d : ℝ} (hd : d ≠ 0) (Y : ℝ) :
    ‖∫ t in (-Y)..Y, wave d t‖ ≤ 2 / |d| := by
  have hne : (d : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hd) Complex.I_ne_zero
  unfold wave
  rw [integral_exp_mul_complex hne, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  exact (norm_sub_le (wave d Y) (wave d (-Y))).trans (by rw [wave_norm, wave_norm]; norm_num)

private def weight (k : ℤ) : ℝ := (if k = 0 then 1 else 0) + 1 / (k : ℝ)^2

private lemma weight_nonneg (k : ℤ) : 0 ≤ weight k := by
  unfold weight
  split <;> positivity

private def mass : ℝ := ∑' k : ℤ, weight k

private lemma mass_nonneg : 0 ≤ mass := tsum_nonneg weight_nonneg

private lemma single_wave_bound {X Y d : ℝ} (_hx : 0 < X) (hy : 0 ≤ Y) (hy' : Y ≤ 2*X)
    (k : ℤ) (hk : |(k : ℝ)| ≤ 2*X * |d|) :
    ‖∫ t in (-Y)..Y, wave d t‖ ≤ 4*X / (if k = 0 then 1 else |(k : ℝ)|) := by
  by_cases he : k = 0
  · rw [if_pos he, div_one]
    exact (wave_short d Y hy).trans (by linarith)
  rw [if_neg he]
  have hp : 0 < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast he)
  have hd : d ≠ 0 := by
    intro h
    rw [h, abs_zero, mul_zero] at hk
    exact hp.not_ge hk
  refine (wave_gap hd Y).trans ?_
  rw [div_le_div_iff₀ (abs_pos.mpr hd) hp]
  linarith


def bin (x : ℝ) : ℤ := ⌊x+1/2⌋
def freq (n : ℕ) := 2*Real.pi*Real.log n

lemma bin_bounds (x : ℝ) : (bin x:ℝ)-1/2 ≤ x ∧ x ≤ (bin x:ℝ)+1/2 := by
  unfold bin
  constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

lemma bin_gap (x : ℝ) {T : ℝ} (ht : 1 ≤ T) :
    |(bin x:ℝ)| ≤ 2*T * |x| := by
  have h : |(bin x:ℝ)| ≤ 2*|x| := by
    by_cases he : bin x = 0
    · rw [he,Int.cast_zero,abs_zero]; positivity
    have hi : (bin x:ℝ) ≤ -1 ∨ 1 ≤ (bin x:ℝ) := by
      exact_mod_cast (show bin x ≤ -1 ∨ 1 ≤ bin x by clear * - he; omega)
    obtain ⟨ha,hb⟩ := bin_bounds x
    rcases hi with hi | hi
    · rw [abs_of_nonpos (by linarith : (bin x:ℝ) ≤ 0)]
      linarith [neg_le_abs x]
    · rw [abs_of_nonneg (by linarith : 0 ≤ (bin x:ℝ))]
      linarith [le_abs_self x]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

def binCost := (Real.log 4 + 4) * Real.exp 1

lemma binCost_pos : 0 < binCost := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 4)
  unfold binCost
  positivity

lemma lambda_band (S : Finset ℕ) (a : ℕ → ℂ)
    (ha : ∀ m ∈ S, 0 < m ∧ ‖a m‖ ≤ vonMangoldt m / (m:ℝ))
    (L : ℝ) (hl : ∀ m ∈ S, L ≤ Real.log m ∧ Real.log m ≤ L+1) :
    ∑ m ∈ S, ‖a m‖ ≤ binCost := by
  let x := Real.exp (L+1)
  have hx : 0 < x := Real.exp_pos _
  have hs : S ⊆ Ioc 0 ⌊x⌋₊ := by
    intro m hm
    have hp := (ha m hm).1
    exact mem_Ioc.mpr ⟨hp,(Nat.le_floor_iff hx.le).mpr
      ((Real.log_le_iff_le_exp (by positivity)).mp (hl m hm).2)⟩
  calc
    _ ≤ ∑ m ∈ S, vonMangoldt m / Real.exp L := by
      refine sum_le_sum fun m hm => (ha m hm).2.trans ?_
      have hp := (ha m hm).1
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (Real.exp_pos _)
        ((Real.le_log_iff_exp_le (by positivity)).mp (hl m hm).1)
    _ ≤ (Real.log 4+4)*x / Real.exp L := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
      exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)).trans
        (Chebyshev.psi_le_const_mul_self hx.le)
    _ = _ := by unfold x binCost; rw [Real.exp_add]; field_simp

lemma bin_band (S : Finset ℕ) (a : ℕ → ℂ)
    (ha : ∀ m ∈ S, 0 < m ∧ ‖a m‖ ≤ vonMangoldt m / (m:ℝ)) (u : ℝ) (j : ℤ) :
    ∑ m ∈ S with bin (u-freq m) = j, ‖a m‖ ≤ binCost := by
  apply lambda_band _ a (fun m hm => ha m (mem_filter.mp hm).1) ((u-j-1/2)/(2*Real.pi))
  intro m hm
  have he := (mem_filter.mp hm).2
  have h := bin_bounds (u-freq m)
  rw [he] at h
  unfold freq at h
  have hp : 0 < 2*Real.pi := by positivity
  constructor
  · rw [div_le_iff₀ hp]; linarith [h.2]
  · rw [← sub_le_iff_le_add,le_div_iff₀ hp]; linarith [h.1,Real.pi_gt_three]

private lemma bin_row (S : Finset ℕ) (a : ℕ → ℂ)
    (ha : ∀ m ∈ S, 0 < m ∧ ‖a m‖ ≤ vonMangoldt m / (m:ℝ)) (u : ℝ) :
    ∑ m ∈ S, ‖a m‖ * weight (bin (u-freq m)) ≤ binCost*mass := by
  let g (m : ℕ) := bin (u-freq m)
  have h0 : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    exact if_neg (by simpa using hk)
  have hw : Summable weight := h0.add (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.sum_le_tsum (S.image g)
    (fun k _ => weight_nonneg k)) binCost_pos.le)
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image g) (g := g)
    (fun m hm => mem_image_of_mem g hm) (fun m => ‖a m‖ * weight (g m)),mul_sum]
  refine sum_le_sum fun j hj => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bin_band S a ha u j) (weight_nonneg _))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun m hm => by rw [show g m = j from (mem_filter.mp hm).2])

private lemma pair_box {T : ℝ} (ht : 1 ≤ T) (d : ℝ) (c : ℂ) :
    ‖shiftBox T (fun t => c * wave d t)‖ ≤ 16*T^2*‖c‖*weight (bin d) := by
  have hp : 0 < T := by linarith
  have h1 := single_wave_bound hp (show 0 ≤ 2*T by positivity) le_rfl _ (bin_gap d ht)
  have h2 := single_wave_bound hp hp.le (by linarith) _ (bin_gap d ht)
  rw [box_wave,norm_mul,norm_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
    (norm_nonneg _) (mul_nonneg (norm_nonneg _)
      (div_nonneg (by positivity) (by split <;> positivity)))).trans_eq ?_
  by_cases h : bin d = 0
  · simp [h,weight]; ring
  · simp only [weight,if_neg h,zero_add]
    rw [show ∀ x y z : ℝ, x*(y/z)*(y/z) = x*y^2/z^2 by intros; ring,sq_abs]
    ring

def atom (a : ℕ → ℂ) (n : ℕ) (t : ℝ) := a n * wave (freq n) t

lemma atom_cont (a : ℕ → ℂ) (n : ℕ) : Continuous (atom a n) := by
  unfold atom wave
  fun_prop

lemma atom_pair (a : ℕ → ℂ) (n m : ℕ) :
    (fun t => atom a n t * conj (atom a m t)) =
      fun t => a n * conj (a m) * wave (freq n - freq m) t := by
  funext t
  unfold atom wave
  rw [map_mul, ← Complex.exp_conj, mul_mul_mul_comm, ← Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  congr 2
  ring

private lemma box_expand (X : ℝ) (a : ℕ → ℂ) (S : Finset ℕ) :
    shiftBox X (fun t => ((‖∑ n ∈ S, atom a n t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ S, ∑ m ∈ S, shiftBox X (fun t => atom a n t * conj (atom a m t)) := by
  have h (t : ℝ) : ((‖∑ n ∈ S, atom a n t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, atom a n t * conj (atom a m t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hc (n m : ℕ) : Continuous (fun t => atom a n t * conj (atom a m t)) := by
    exact (atom_cont a n).mul (Complex.continuous_conj.comp (atom_cont a m))
  simp_rw [h]
  rw [box_sum X S (fun n t => ∑ m ∈ S, atom a n t * conj (atom a m t))
    (fun n _ => continuous_finsetSum S fun m _ => hc n m)]
  exact Finset.sum_congr rfl fun n _ =>
    box_sum X S (fun m t => atom a n t * conj (atom a m t)) (fun m _ => hc n m)


def Controlled (S : Finset ℕ) (a : ℕ → ℂ) (H : ℝ) :=
  (∀ n ∈ S, 0 < n ∧ ‖a n‖ ≤ vonMangoldt n / (n:ℝ)) ∧
    ∑ n ∈ S, ‖a n‖ ≤ 8*binCost*H

lemma control_band {S : Finset ℕ} {a : ℕ → ℂ} {H : ℝ} (hh : 1 ≤ H)
    (ha : ∀ n ∈ S, 0 < n ∧ ‖a n‖ ≤ vonMangoldt n / (n:ℝ))
    (L : ℝ) (hl : ∀ m ∈ S, L ≤ Real.log m ∧ Real.log m ≤ L+2*H) :
    Controlled S a H := by
  refine ⟨ha,?_⟩
  let g (m : ℕ) := ⌊Real.log m - L⌋₊
  have hm (m) (h : m ∈ S) : g m ∈ range (⌊2*H⌋₊+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(hl m h).2])))
  rw [← sum_fiberwise_of_maps_to (g := g) hm]
  calc
    _ ≤ ∑ _j ∈ range (⌊2*H⌋₊+1), binCost := by
      refine sum_le_sum fun j _ => lambda_band _ _ (fun m h => ha m (mem_filter.mp h).1)
        (L+j) ?_
      intro m h
      obtain ⟨hmS,hgj⟩ := mem_filter.mp h
      rw [← hgj]
      unfold g
      have hb := Nat.floor_le (sub_nonneg.mpr (hl m hmS).1)
      have ht := Nat.lt_floor_add_one (Real.log m-L)
      constructor <;> linarith
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      nlinarith only [mul_le_mul_of_nonneg_right
        (show (⌊2*H⌋₊:ℝ)+1 ≤ 8*H by linarith [Nat.floor_le (by linarith : 0 ≤ 2*H)])
        binCost_pos.le]

def meanCost := 64*binCost^2*mass

lemma meanCost_nn : 0 ≤ meanCost := by
  have := mass_nonneg
  unfold meanCost
  positivity

lemma atom_mean {T H : ℝ} (ht : 1 ≤ T) {S : Finset ℕ} {a : ℕ → ℂ}
    (ha : Controlled S a H) :
    (∫ t in (-T)..T, ‖∑ n ∈ S, atom a n t‖^2) ≤ meanCost*T*H := by
  have hp : 0 < T := by linarith
  have hc : Continuous fun t => ‖∑ n ∈ S, atom a n t‖^2 :=
    (continuous_finsetSum _ (fun n _ => atom_cont a n)).norm.pow 2
  have h := box_lower hp hp.le le_rfl hc (fun t => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*T)
  refine h.trans ?_
  rw [box_expand]
  refine (norm_sum_le ..).trans ?_
  have hm := mass_nonneg
  have hb := binCost_pos
  calc
    _ ≤ ∑ n ∈ S, 16*T^2*‖a n‖*(binCost*mass) := by
      refine sum_le_sum fun n _ => (norm_sum_le ..).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (bin_row S a ha.1 (freq n)) (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun m _ => ?_
      rw [atom_pair]
      refine (pair_box ht _ _).trans_eq ?_
      rw [norm_mul,Complex.norm_conj]
      ring
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha.2 (by positivity : 0 ≤ 16*T^2))
        (by positivity : 0 ≤ binCost*mass)).trans_eq (by unfold meanCost; ring)

lemma poly_cont (S : Finset ℕ) (a : ℕ → ℂ) : Continuous (poly S a) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (tone_cont _)

lemma poly_mean {T H : ℝ} (ht : 1 ≤ T) {S : Finset ℕ} {a : ℕ → ℂ}
    (ha : Controlled S a H) (u : ℝ) :
    (∫ t in (-T+u)..(T+u), ‖poly S a t‖^2) ≤ meanCost*T*H := by
  let b (n : ℕ) := a n * tone (Real.log n) u
  have he (n : ℕ) : ‖b n‖ = ‖a n‖ := by unfold b; rw [norm_mul,tone_norm,mul_one]
  have hb : Controlled S b H := by
    simp only [Controlled,he]
    exact ha
  have h (t : ℝ) : poly S a (t+u) = ∑ n ∈ S, atom b n t := by
    refine sum_congr rfl fun n _ => ?_
    unfold atom b tone ang wave freq
    rw [mul_assoc (a n), ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  rw [← intervalIntegral.integral_comp_add_right (fun t => ‖poly S a t‖^2) u]
  simp_rw [h]
  exact atom_mean ht hb

lemma pair_mean {T H : ℝ} (ht : 1 ≤ T) {D K : Finset ℕ} {a b : ℕ → ℂ}
    (ha : Controlled D a H) (hb : Controlled K b H) (u : ℝ) :
    (∫ y in (-T+u)..(T+u), ‖poly D a y‖*‖poly K b y‖) ≤ meanCost*T*H := by
  have ac := (poly_cont D a).norm
  have bc := (poly_cont K b).norm
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun y => 2*(‖poly D a y‖*‖poly K b y‖))
    (g := fun y => ‖poly D a y‖^2+‖poly K b y‖^2)
    (show -T+u ≤ T+u by linarith)
    ((continuous_const.mul (ac.mul bc)).intervalIntegrable _ _)
    (((ac.pow 2).add (bc.pow 2)).intervalIntegrable _ _)
    (fun y _ => by nlinarith only [sq_nonneg (‖poly D a y‖-‖poly K b y‖)])
  have hg : (∫ y in (-T+u)..(T+u), ‖poly D a y‖^2 + ‖poly K b y‖^2) =
      (∫ y in (-T+u)..(T+u), ‖poly D a y‖^2) + (∫ y in (-T+u)..(T+u), ‖poly K b y‖^2) :=
    intervalIntegral.integral_add (f := fun y => ‖poly D a y‖^2)
      (g := fun y => ‖poly K b y‖^2)
      ((ac.pow 2).intervalIntegrable _ _) ((bc.pow 2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, hg] at h
  linarith only [h,poly_mean ht ha u,poly_mean ht hb u]

/- Absolute integration with a local peak and a summable tail. -/

def ballI (u T : ℝ) := Set.Ioc (-T+u) (T+u)

lemma ballI_meas (u T : ℝ) : MeasurableSet (ballI u T) := measurableSet_Ioc

lemma ballI_mono {T U : ℝ} (h : T ≤ U) (u : ℝ) : ballI u T ⊆ ballI u U :=
  Set.Ioc_subset_Ioc (by linarith) (by linarith)

lemma off_ball {y u T : ℝ} (hy : y ∉ ballI u T) : T ≤ |y-u| := by
  by_contra! h
  exact hy ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩

structure LocalMean (G : ℝ → ℝ) (A : ℝ) : Prop where
  cont : Continuous G
  nn : ∀ y, 0 ≤ G y
  bound : ∀ u T : ℝ, 1 ≤ T → (∫ y in ballI u T, G y) ≤ T*A

lemma pair_local {H : ℝ} {D K : Finset ℕ} {a b : ℕ → ℂ}
    (ha : Controlled D a H) (hb : Controlled K b H) :
    LocalMean (fun y => ‖poly D a y‖*‖poly K b y‖) (meanCost*H) := by
  refine ⟨(poly_cont _ _).norm.mul (poly_cont _ _).norm,fun _ => by positivity,?_⟩
  intro u T ht
  unfold ballI
  rw [← intervalIntegral.integral_of_le (by linarith : -T+u ≤ T+u)]
  exact (pair_mean ht ha hb u).trans_eq (by ring)

lemma LocalMean.restrict {G F : ℝ → ℝ} {A C u T : ℝ} (h : LocalMean G A)
    (hf : Integrable F) {s : Set ℝ} (hs : MeasurableSet s) (ht : 1 ≤ T)
    (hsub : s ⊆ ballI u T) (hc : 0 ≤ C) (hb : ∀ y ∈ s, F y ≤ C*G y) :
    (∫ y in s, F y) ≤ C*(T*A) := by
  have hi : IntegrableOn G (ballI u T) := h.cont.integrableOn_Ioc
  refine (setIntegral_mono_on hf.integrableOn ((hi.mono_set hsub).const_mul C) hs hb).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hi
    (Eventually.of_forall h.nn) hsub.eventuallyLE).trans (h.bound u T ht)) hc

lemma tail_integral {F G : ℝ → ℝ} {A R B M : ℝ}
    (hf : Integrable F) (hg : LocalMean G A) (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 1 ≤ R)
    (hmain : (∫ y in ballI 0 R, F y) ≤ M)
    (ht : ∀ T : ℝ, R ≤ T → ∀ y : ℝ, T ≤ |y| → |y| ≤ 4*T →
      F y ≤ B/(T*Real.sqrt T)*G y) :
    (∫ y, F y) ≤ M+8*B*A/Real.sqrt R := by
  let U (k : ℕ) := (4:ℝ)^k*R
  have rp : 0 < R := by linarith
  have hu (k) : R ≤ U k := le_mul_of_one_le_left rp.le
    (one_le_pow₀ (by norm_num))
  have hstep (k) : U (k+1) = 4*U k := by unfold U; rw [pow_succ]; ring
  have H (k) : (∫ y in ballI 0 (U k), F y) + 8*B*A/Real.sqrt (U k) ≤
      M+8*B*A/Real.sqrt R := by
    induction k with
    | zero => simpa [U] using add_le_add_left hmain (8*B*A/Real.sqrt R)
    | succ k ih =>
      rw [hstep]
      have hp := rp.trans_le (hu k)
      have hs := ballI_mono (show U k ≤ 4*U k by linarith) 0
      have hd := hg.restrict hf ((ballI_meas 0 (4*U k)).diff (ballI_meas 0 (U k)))
        (by linarith [hu k] : 1 ≤ 4*U k) Set.sdiff_subset
        (by positivity : 0 ≤ B/(U k*Real.sqrt (U k))) (by
          intro y hy
          have h₁ := off_ball hy.2
          rw [sub_zero] at h₁
          exact ht _ (hu k) y h₁ (abs_le.mpr ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩))
      rw [setIntegral_sdiff (ballI_meas _ _) hf.integrableOn hs] at hd
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]
      have he : B/(U k*Real.sqrt (U k))*(4*U k*A) + 8*B*A/(2*Real.sqrt (U k)) =
          8*B*A/Real.sqrt (U k) := by field_simp; ring
      linarith only [ih,hd,he]
  have hlim : Tendsto U atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const rp
  refine le_of_tendsto (intervalIntegral_tendsto_integral hf (tendsto_neg_atTop_atBot.comp hlim) hlim) ?_
  filter_upwards with k
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_of_le (by linarith [hu k] : -U k ≤ U k)]
  have h := H k
  simp only [ballI,add_zero] at h
  exact (le_add_of_nonneg_right (by positivity)).trans h

/- The three estimates for the sifted product. -/

def budget := 10*err + 10
def bigC := Real.exp budget

lemma budget_lb : 10*(4+5*squareMass)+10 ≤ budget := by
  unfold budget
  linarith [err_lb]

lemma major_upper {X : ℝ} (hx : 1 < X) (hn : 1 ≤ Real.log X) :
    Real.log (major (primes X)) ≤ Real.log (Real.log X) + err + squareMass := by
  have h := major_sum (prime_set X)
  rw [← cosine_zero] at h
  linarith only [(abs_le.mp h).2,(abs_le.mp (mertens hx hn)).2]

structure Data where
  X : ℝ
  u : ℝ
  t : ℝ
  f : ℕ → ℂ
  B : ℕ → Finset ℕ
  J : Finset ℕ
  hx : 1 < X
  hn : 1 ≤ Real.log X
  hf : f 1 = 1
  hm : ∀ m n, f (m*n) = f m * f n
  hb : ∀ n, ‖f n‖ ≤ 1
  hs : separated (primes (Real.exp (Real.sqrt (Real.log X)))) B J
  hmin : ∀ v, |v| ≤ 1 → distance (primes X) f u ≤ distance (primes X) f (u+v)
  hsmall : distance (primes X) f u < Real.log (Real.log X)/8
  hw : |t-u| ≤ Real.log X ^ (1/16:ℝ)

namespace Data
variable (d : Data)

def N := Real.log d.X
def Y := Real.exp (Real.sqrt d.N)
def R := d.N ^ (1/16:ℝ)
def w := d.t-d.u
def M := distance (primes d.X) d.f d.u
def m := distance (primes d.Y) d.f d.u
def K := d.N * Real.exp (-(d.M-d.m)/2)
def Z (H : ℝ) := min d.X (Real.exp (2*H))
def S (H v : ℝ) := sift (primes (d.Z H)) d.B d.J (twist d.f (d.u+v))
def peak (H : ℝ) := Real.exp (-d.m/2) * min H (d.K^2/H)

lemma np : 0 < d.N := Real.log_pos d.hx
lemma rp : 1 ≤ d.R := Real.one_le_rpow d.hn (by norm_num)
lemma kp : 0 < d.K := mul_pos d.np (Real.exp_pos _)

lemma y_le : d.Y ≤ d.X := by
  rw [Y,← Real.le_log_iff_exp_le (by linarith [d.hx] : 0 < d.X)]
  change Real.sqrt d.N ≤ d.N
  have hn : 1 ≤ d.N := d.hn
  exact (Real.sqrt_le_left d.np.le).mpr (by nlinarith)

lemma yz {H : ℝ} (hh : Real.sqrt d.N ≤ H) : d.Y ≤ d.Z H :=
  le_min d.y_le (Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg d.N]))

lemma y1 : 1 ≤ d.Y := Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)

lemma zlog {H : ℝ} (hh : Real.sqrt d.N ≤ H) (hu : H ≤ d.N) :
    H ≤ major (primes (d.Z H)) ∧ Real.log (d.Z H) ≤ 2*H := by
  have hp := d.y1.trans (d.yz hh)
  constructor
  · refine le_trans ?_ (major_lower (zero_le_one.trans hp))
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_min ((Real.le_log_iff_exp_le (by linarith [d.hx] : 0 < d.X)).mp hu)
      (Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg d.N]))
  · rw [Real.log_le_iff_le_exp (by linarith)]
    exact min_le_right _ _

lemma raw {H : ℝ} (hh : Real.sqrt d.N ≤ H) (v : ℝ) :
    ‖d.S H v‖ ≤ Real.exp (Real.log (major (primes (d.Z H))) -
      loss (primes (d.Z H)) (twist d.f (d.u+v)) +
      loss (primes d.Y) (twist d.f (d.u+v))/2) := by
  have ht := prime_mono (d.yz hh)
  refine (sieve_bound ht d.B d.J (twist_le d.hb (d.u+v)) (prime_set _) d.hs).trans_eq ?_
  have he : loss (primes (d.Z H) \ primes d.Y) (twist d.f (d.u+v)) +
      loss (primes d.Y) (twist d.f (d.u+v)) =
      loss (primes (d.Z H)) (twist d.f (d.u+v)) := sum_sdiff ht
  conv_lhs => rw [← Real.exp_log (major_pos (prime_set (d.Z H))), ← Real.exp_add]
  congr 1
  linarith only [he]

lemma all_freq {H : ℝ} (hh : Real.sqrt d.N ≤ H) (v : ℝ) :
    ‖d.S H v‖ ≤ Real.exp (Real.log d.N + 2*err -
      distance (primes d.X) d.f (d.u+v)/2) := by
  have hz := twist_le d.hb (d.u+v)
  have ht := prime_mono (d.yz hh)
  have hl : loss (primes d.Y) (twist d.f (d.u+v)) ≤
      loss (primes (d.Z H)) (twist d.f (d.u+v)) :=
    sum_le_sum_of_subset_of_nonneg ht fun p h _ => (cost_bounds hz (prime_set _ p h)).1
  have hsub : primes (d.Z H) ⊆ primes d.X := prime_mono (min_le_left _ _)
  refine (d.raw hh v).trans (Real.exp_le_exp.mpr ?_)
  unfold N
  linarith only [hl,loss_transfer hsub (prime_set _) hz,major_upper d.hx d.hn,
    (abs_le.mp (distance_loss (prime_set d.X) d.hb (d.u+v))).1,err_lb,squareMass_nn]

lemma mid {H : ℝ} (hh : Real.sqrt d.N ≤ H) (v : ℝ)
    (hv : 1/Real.sqrt d.N < |v|) (hv' : |v| ≤ 1) :
    ‖d.S H v‖ ≤ bigC*d.N*d.N^(-(1/12):ℝ) := by
  rw [bigC,Real.rpow_def_of_pos d.np,← Real.exp_log d.np,Real.log_exp,
    ← Real.exp_add,← Real.exp_add]
  refine (d.all_freq hh v).trans (Real.exp_le_exp.mpr ?_)
  unfold N budget
  linarith only [repulsion_mid d.hx d.hn d.hb d.u v hv hv',d.hsmall,err_lb,squareMass_nn]

lemma far {H : ℝ} (hh : Real.sqrt d.N ≤ H) (v : ℝ) (hv : 1 ≤ |v|) :
    ‖d.S H v‖ ≤ bigC*d.N*d.N^(-(11/48):ℝ)*Real.sqrt (1+|v|) := by
  rw [bigC,Real.rpow_def_of_pos d.np,Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (by positivity : 0 < 1+|v|),← Real.exp_log d.np,
    Real.log_exp,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  refine (d.all_freq hh v).trans (Real.exp_le_exp.mpr ?_)
  unfold N budget
  linarith only [repulsion_far d.hx d.hn d.hb d.u v hv,d.hsmall,err_lb,squareMass_nn,
    Real.log_nonneg (by linarith : 1 ≤ 1+|v|)]

lemma near_small (v : ℝ) (hv : |v| ≤ 1/Real.sqrt d.N) :
    |loss (primes d.Y) (twist d.f (d.u+v)) - d.m| ≤ 2*squareMass+2 := by
  have h := distance_near d.y1 d.hb d.u v
  rw [Y, Real.log_exp] at h
  have ht := (le_div_iff₀ (Real.sqrt_pos.mpr d.np)).mp hv
  have hh := distance_loss (prime_set d.Y) d.hb (d.u+v)
  refine (abs_sub_le _ (distance (primes d.Y) d.f (d.u+v)) _).trans (add_le_add hh ?_)
  exact h.trans (by linarith)

lemma near {H : ℝ} (hh : Real.sqrt d.N ≤ H) (hu : H ≤ d.N) (v : ℝ)
    (hv : |v| ≤ 1/Real.sqrt d.N) (hv' : |v| ≤ 1) :
    ‖d.S H v‖ ≤ bigC*d.peak H := by
  have hs : 1 ≤ Real.sqrt d.N := Real.one_le_sqrt.mpr d.hn
  have hp : 0 < H := by linarith
  have hz := twist_le d.hb (d.u+v)
  have ht := prime_mono (d.yz hh)
  have hl : loss (primes d.Y) (twist d.f (d.u+v)) ≤
      loss (primes (d.Z H)) (twist d.f (d.u+v)) :=
    sum_le_sum_of_subset_of_nonneg ht fun p h _ => (cost_bounds hz (prime_set _ p h)).1
  have hsub : primes (d.Z H) ⊆ primes d.X := prime_mono (min_le_left _ _)
  have h₁ := abs_le.mp (d.near_small v hv)
  have h₂ := (abs_le.mp (distance_loss (prime_set d.X) d.hb (d.u+v))).1
  have hm : d.M ≤ distance (primes d.X) d.f (d.u+v) := d.hmin v hv'
  obtain ⟨ha,hb⟩ := d.zlog hh hu
  have hZ : 1 ≤ Real.log (d.Z H) := by
    have h := Real.log_le_log (Real.exp_pos _) (d.yz hh)
    rw [Real.log_exp] at h
    exact hs.trans h
  have hy : 1 < d.Z H := (Real.one_lt_exp_iff.mpr (Real.sqrt_pos.mpr d.np)).trans_le (d.yz hh)
  have h₃ := major_upper hy hZ
  have h₄ := Real.log_le_log (zero_lt_one.trans_le hZ) hb
  rw [Real.log_mul (by norm_num) hp.ne'] at h₄
  have h₅ := Real.log_le_log hp ha
  have h₆ : Real.log (major (primes d.X)) ≤ Real.log d.N+err+squareMass :=
    major_upper d.hx d.hn
  refine (d.raw hh v).trans ?_
  rw [peak,← mul_assoc, mul_min_of_nonneg _ _ (by unfold bigC; positivity)]
  refine le_min ?_ ?_
  · conv_rhs => rw [bigC,← Real.exp_add,← Real.exp_log hp,← Real.exp_add]
    rw [Real.exp_le_exp]
    unfold budget
    linarith only [h₁.1,h₃,h₄,hl,err_lb,squareMass_nn,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · conv_rhs =>
      rw [bigC,K,← Real.exp_add,← Real.exp_log d.np,← Real.exp_add,sq,
        ← Real.exp_add,← Real.exp_log hp,← Real.exp_sub,← Real.exp_add]
    rw [Real.exp_le_exp]
    unfold budget
    linarith only [loss_transfer hsub (prime_set _) hz,h₁.2,h₂,hm,h₅,h₆,err_lb,squareMass_nn]

def eps := 1/(16*d.R)
def E := d.N*d.N^(-(1/12):ℝ)
def F := d.N*d.N^(-(11/48):ℝ)
def hat (y : ℝ) := 𝓕 (window (Real.log 2) d.eps) y
def env (H : ℝ) := d.peak H / (1+|d.w|) + d.E
def amp (H y : ℝ) := ‖d.hat y‖ * ‖d.S H (d.w-ang y)‖

lemma ep : 0 < d.eps := by
  have hr := d.rp
  unfold eps
  exact one_div_pos.mpr (by linarith)

lemma es : 2*d.eps ≤ Real.log 2 := by
  have hr := d.rp
  have h : d.eps ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith [Real.log_two_gt_d9]

lemma epos : 0 < d.E := mul_pos d.np (Real.rpow_pos_of_pos d.np _)
lemma fpos : 0 < d.F := mul_pos d.np (Real.rpow_pos_of_pos d.np _)

lemma far_scale : d.R^2*d.F ≤ d.E := by
  unfold R F E
  rw [← Real.rpow_mul_natCast d.np.le,mul_left_comm,← Real.rpow_add d.np]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le d.hn (by norm_num)) d.np.le

lemma peak_nn {H : ℝ} (hp : 0 < H) : 0 ≤ d.peak H := by
  unfold peak
  positivity

lemma env_pos {H : ℝ} (hp : 0 < H) : 0 < d.env H :=
  add_pos_of_nonneg_of_pos (div_nonneg (d.peak_nn hp) (by positivity)) d.epos

lemma kernel (y : ℝ) :
    ‖d.hat y‖ ≤ 2*d.eps ∧ |ang y| * ‖d.hat y‖ ≤ 4*d.eps ∧ |ang y|^2 * ‖d.hat y‖ ≤ 4 := by
  obtain ⟨a,b⟩ := window_hat d.ep.le d.es y
  exact ⟨a.trans (mul_le_of_le_one_left (by linarith [d.ep])
    (by linarith [Real.log_two_lt_d9])),b⟩

lemma ang_bounds (y : ℝ) : 6*|y| ≤ |ang y| ∧ |ang y| ≤ 8*|y| := by
  rw [ang,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (abs_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)⟩

lemma amp_local {H : ℝ} (hh : Real.sqrt d.N ≤ H) (hu : H ≤ d.N)
    (y : ℝ) (hv : |d.w-ang y| ≤ 1) :
    d.amp H y ≤ 8*d.eps*bigC*d.env H := by
  have hp := (Real.sqrt_pos.mpr d.np).trans_le hh
  have hc : 0 < bigC := Real.exp_pos _
  have he := d.ep
  obtain ⟨ha,hb,_⟩ := d.kernel y
  by_cases h : |d.w-ang y| ≤ 1/Real.sqrt d.N
  · have hk : ‖d.hat y‖ ≤ 8*d.eps/(1+|d.w|) := by
      rw [le_div_iff₀ (by positivity)]
      have hw := abs_sub_abs_le_abs_sub d.w (ang y)
      nlinarith only [ha,hb,mul_le_mul_of_nonneg_right (hw.trans hv) (norm_nonneg (d.hat y))]
    refine (mul_le_mul hk (d.near hh hu _ h hv) (norm_nonneg _) (by positivity)).trans ?_
    unfold env
    rw [mul_add]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (mul_nonneg (by positivity) d.epos.le)
  · have hm : ‖d.S H (d.w-ang y)‖ ≤ bigC*d.E := by
      rw [E,← mul_assoc]
      exact d.mid hh _ (lt_of_not_ge h) hv
    refine (mul_le_mul (ha.trans (by linarith : 2*d.eps ≤ 8*d.eps)) hm
      (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (div_nonneg (d.peak_nn hp) (by positivity))) (by positivity)

lemma amp_outer {H : ℝ} (hh : Real.sqrt d.N ≤ H) {y : ℝ} (hy : |y| ≤ d.R)
    (hv : 1 ≤ |d.w-ang y|) : d.amp H y ≤ 8*d.eps*bigC*d.R*d.F := by
  have hr := d.rp
  have hw : |d.w| ≤ d.R := d.hw
  have h : Real.sqrt (1+|d.w-ang y|) ≤ 4*d.R := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [abs_sub d.w (ang y),(ang_bounds y).2]
  have hf := d.far hh _ hv
  have hc : 0 < bigC := Real.exp_pos _
  have hn := d.np
  have he := d.ep
  exact (mul_le_mul (d.kernel y).1
    (hf.trans (mul_le_mul_of_nonneg_left h (by positivity))) (norm_nonneg _)
    (by positivity)).trans_eq (by unfold F; ring)

lemma amp_tail {H : ℝ} (hh : Real.sqrt d.N ≤ H) {T : ℝ} (ht : d.R ≤ T)
    (y : ℝ) (hy : T ≤ |y|) (hy' : |y| ≤ 4*T) :
    d.amp H y ≤ 32*bigC*d.F / (T*Real.sqrt T) := by
  have hw : |d.w| ≤ d.R := d.hw
  have hr := d.rp
  have hp : 0 < T := by linarith
  have hv : 1 ≤ |d.w-ang y| := by
    linarith [(ang_bounds y).1,abs_sub_abs_le_abs_sub (ang y) d.w,
      abs_sub_comm (ang y) d.w]
  have h : Real.sqrt (1+|d.w-ang y|) ≤ 8*Real.sqrt T := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt hp.le]
    linarith [abs_sub d.w (ang y),(ang_bounds y).2]
  have hk : ‖d.hat y‖ ≤ 4/T^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le
      (by linarith [(ang_bounds y).1] : T ≤ |ang y|) 2) (norm_nonneg _)).trans
      (d.kernel y).2.2
  have hc : 0 < bigC := Real.exp_pos _
  have hn := d.np
  refine (mul_le_mul hk ((d.far hh _ hv).trans
    (mul_le_mul_of_nonneg_left h (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold F
  field_simp; rw [Real.sq_sqrt hp.le]; ring

lemma small_support {y : ℝ} (hy : 1 ≤ |y - d.w/(2*Real.pi)|) :
    1 ≤ |d.w-ang y| := by
  have h := (ang_bounds (y-d.w/(2*Real.pi))).1
  have he : ang (y-d.w/(2*Real.pi)) = ang y - d.w := by
    unfold ang
    rw [mul_sub,mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
  rw [he,abs_sub_comm] at h
  have h' : 1 ≤ |d.w/(2*Real.pi) - y| := by rwa [abs_sub_comm] at hy
  rw [abs_sub_comm d.w (ang y)]
  linarith

lemma amp_bound {H A : ℝ} (hh : Real.sqrt d.N ≤ H) (hu : H ≤ d.N)
    {G : ℝ → ℝ} (hg : LocalMean G A) (ha : 0 ≤ A)
    (hi : Integrable (fun y => d.amp H y*G y)) :
    (∫ y, d.amp H y*G y) ≤ 5000*bigC*d.eps*d.env H*A := by
  let u := d.w/(2*Real.pi)
  have hp := (Real.sqrt_pos.mpr d.np).trans_le hh
  have he := d.ep
  have hc : 0 < bigC := Real.exp_pos _
  have hf := d.fpos
  have hr := d.rp
  have hj := d.env_pos hp
  have hv : d.R^2*d.F ≤ d.env H := d.far_scale.trans
    (le_add_of_nonneg_left (div_nonneg (d.peak_nn hp) (by positivity)))
  have ho : d.R*d.F ≤ d.env H :=
    (mul_le_mul_of_nonneg_right (by nlinarith : d.R ≤ d.R^2) hf.le).trans hv
  have h₁ := hg.restrict hi ((ballI_meas 0 d.R).inter (ballI_meas u 1))
    le_rfl Set.inter_subset_right (by positivity : 0 ≤ 8*d.eps*bigC*d.env H) (by
      intro y hy
      apply mul_le_mul_of_nonneg_right _ (hg.nn y)
      rcases le_total |d.w-ang y| 1 with h|h
      · exact d.amp_local hh hu y h
      · have h' : |y| ≤ d.R := abs_le.mpr ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩
        refine (d.amp_outer hh h' h).trans ?_
        rw [mul_assoc _ d.R]
        exact mul_le_mul_of_nonneg_left ho (by positivity))
  have h₂ := hg.restrict hi ((ballI_meas 0 d.R).diff (ballI_meas u 1))
    hr Set.sdiff_subset (by positivity : 0 ≤ 8*d.eps*bigC*d.R*d.F) (by
      intro y hy
      exact mul_le_mul_of_nonneg_right (d.amp_outer hh
        (abs_le.mpr ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩)
        (d.small_support (off_ball hy.2))) (hg.nn y))
  have h₃ : (∫ y in ballI 0 d.R, d.amp H y*G y) ≤ 16*d.eps*bigC*d.env H*A := by
    rw [← integral_inter_add_sdiff (ballI_meas u 1) hi.integrableOn]
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hv
      (by positivity : 0 ≤ 8*d.eps*bigC*A)]
  refine (tail_integral hi hg ha (by positivity : 0 ≤ 32*bigC*d.F) hr h₃
    (fun _ ht y h k => mul_le_mul_of_nonneg_right (d.amp_tail hh ht y h k) (hg.nn y))).trans ?_
  have h₄ : d.F ≤ 16*d.eps*d.env H := by
    unfold eps
    field_simp
    simpa [mul_comm] using ho
  have h₅ := div_le_self (by positivity : 0 ≤ 8*(32*bigC*d.F)*A)
    (Real.one_le_sqrt.mpr hr)
  nlinarith only [h₅,mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ bigC*A),
    show 0 ≤ bigC*d.eps*d.env H*A by positivity]

def residual (H : ℝ) := series (primes (d.Z H)) d.B d.J (twist d.f d.t)
def sm (n : ℕ) := window (Real.log 2) d.eps (Real.log n-d.N)
def convolutionSum (H : ℝ) (D K' : Finset ℕ) (a b : ℕ → ℂ) :=
  ∑' n : ℕ, d.residual H n * ∑ i ∈ D, a i * ∑ j ∈ K', b j * d.sm (i*(j*n))

lemma triple_bound {H : ℝ} (hh : Real.sqrt d.N ≤ H) (hu : H ≤ d.N)
    {D K' : Finset ℕ} {a b : ℕ → ℂ} (ha : Controlled D a H) (hb : Controlled K' b H) :
    ‖d.convolutionSum H D K' a b‖ ≤ 5000*bigC*d.eps*d.env H*(meanCost*H) := by
  have hsep : separated (primes (d.Z H)) d.B d.J :=
    ⟨fun j hj => (d.hs.1 j hj).trans (prime_mono (d.yz hh)), d.hs.2⟩
  have hs : Summable (d.residual H) := (sieve_sum _ _ _ (twistHom d.f d.hf d.hm d.t)
    (twist_le d.hb _) (prime_set _) hsep).summable
  let G := fun y => ‖poly D a y‖*‖poly K' b y‖
  let L := fun y => tone (-d.N) y * d.hat y * poly D a y * poly K' b y *
    spectrum (d.residual H) y
  have h : (∫ y, L y) = d.convolutionSum H D K' a b := by
    refine (triple_inversion d.ep.le d.es d.N D K' a b _ hs).trans ?_
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn,residual,series,twist]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hip := (ha.1 i hi).1
    have hjp := (hb.1 j hj).1
    have hnp := Nat.pos_of_ne_zero hn
    unfold sm
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    congr 2
    ring
  have he : (fun y => ‖L y‖) = fun y => d.amp H y*G y := by
    funext y
    unfold L G amp S residual
    rw [spectrum_sift d.hf d.hm d.hb (prime_set _) hsep,
      show d.u+(d.w-ang y) = d.t-ang y by unfold w; ring]
    simp only [norm_mul,tone_norm]
    ring
  have hp := (Real.sqrt_pos.mpr d.np).trans_le hh
  have hn := mul_nonneg meanCost_nn hp.le
  rw [← h]
  by_cases hi : Integrable L
  · have hi' := hi.norm
    rw [he] at hi'
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [he]
    exact d.amp_bound hh hu (pair_local ha hb) hn hi'
  rw [integral_undef hi,norm_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (Real.exp_pos _).le) d.ep.le) (d.env_pos hp).le) hn

end Data

/- Contribution of the excluded prime powers. -/

def smallBase (Y : ℝ) (m : ℕ) :=
  if (m.minFac:ℝ) ≤ Y then vonMangoldt m else 0

lemma small_nn (Y : ℝ) (m : ℕ) : 0 ≤ smallBase Y m := by
  unfold smallBase
  split
  · exact vonMangoldt_nonneg
  · exact le_rfl

lemma pp_mass {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hs : ∀ n ∈ S, IsPrimePow n ∧ n.minFac = p) :
    ∑ n ∈ S, vonMangoldt n / (n:ℝ) ≤ 2 * (Real.log p / p) := by
  let g (n : ℕ) := n.factorization p - 1
  have he (n : ℕ) (hn : n ∈ S) : n = p^(g n + 1) := by
    obtain ⟨h,e⟩ := hs n hn
    have h' := h.minFac_pow_factorization_eq
    rw [e] at h'
    have hp' : n.factorization p ≠ 0 := by
      intro hz
      rw [hz,pow_zero] at h'
      exact h.ne_one h'.symm
    have hg1 : g n + 1 = n.factorization p :=
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hp')
    rw [hg1,h']
  have hi : Set.InjOn g (S:Set ℕ) := by
    intro n hn m hm eq
    exact (he n hn).trans (by rw [eq]; exact (he m hm).symm)
  have h0 : 0 ≤ Real.log p / p :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)
  have hh := (inv_half hp).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have H := (summable_geometric_of_lt_one (by positivity) hh).sum_le_tsum
    (S.image g) (fun i _ => by positivity)
  rw [sum_image hi,tsum_geometric_of_lt_one (by positivity) hh] at H
  have hle : (1-(p:ℝ)⁻¹)⁻¹ ≤ 2 := by
    rw [← one_div,div_le_iff₀ (by linarith)]
    linarith [inv_half hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (H.trans hle) h0)
  rw [sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun n hn => ?_
  rw [vonMangoldt_apply,if_pos (hs n hn).1,(hs n hn).2]
  conv_lhs => rhs; rw [he n hn,Nat.cast_pow,pow_succ]
  ring

lemma small_mass {Y : ℝ} (hy : 1 ≤ Y) (x : ℝ) :
    ∑ n ∈ initial x, smallBase Y n / (n:ℝ) ≤ 4*Real.log Y := by
  let S := (initial x).filter (fun n => IsPrimePow n ∧ (n.minFac:ℝ) ≤ Y)
  have he : (∑ n ∈ initial x, smallBase Y n / (n:ℝ)) =
      ∑ n ∈ S, vonMangoldt n / (n:ℝ) := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : IsPrimePow n
    · simp [smallBase,h,ite_div]
    · simp [smallBase,h,vonMangoldt_eq_zero_iff.mpr h]
  have hm (n) (hn : n ∈ S) : n.minFac ∈ primes Y := by
    obtain ⟨_,h,hl⟩ := mem_filter.mp hn
    have hp := Nat.minFac_prime h.ne_one
    exact mem_filter.mpr ⟨(initial_iff (zero_le_one.trans hy)).mpr ⟨hp.pos,hl⟩,hp⟩
  rw [he,← sum_fiberwise_of_maps_to (g := Nat.minFac) hm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (prime_log_mass hy)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring : 2*(2*Real.log Y)=4*Real.log Y))
  rw [mul_sum]
  exact sum_le_sum fun p hp => pp_mass (prime_set Y p hp) _ fun n hn =>
    ⟨(mem_filter.mp (mem_filter.mp hn).1).2.1,(mem_filter.mp hn).2⟩

def bad (Y : ℝ) (n : ℕ) := ∑ i ∈ n.divisors, smallBase Y i
lemma bad_nn (Y : ℝ) (n : ℕ) : 0 ≤ bad Y n := sum_nonneg fun i _ => small_nn Y i

lemma bad_avg {Y x : ℝ} (hy : 1 ≤ Y) (hx : 0 ≤ x) :
    ∑ n ∈ initial x, (1 + bad Y n) ≤ x*(1+4*Real.log Y) := by
  unfold bad
  rw [sum_add_distrib,divisor_swap hx (fun i _ => smallBase Y i),mul_add]
  simp only [sum_const,nsmul_eq_mul,initial_card,mul_one]
  refine add_le_add (Nat.floor_le hx) (le_trans ?_ (mul_le_mul_of_nonneg_left
    (small_mass hy x) hx))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hx (Nat.cast_nonneg i)))
    (small_nn Y i)).trans_eq (by ring)

def large (Y : ℝ) (i : ℕ) := vonMangoldt i - smallBase Y i

lemma large_nonneg (Y : ℝ) (i : ℕ) : 0 ≤ large Y i := by
  unfold large smallBase
  split
  · simp
  · rw [sub_zero]; exact vonMangoldt_nonneg

lemma large_le (Y : ℝ) (i : ℕ) : large Y i ≤ vonMangoldt i :=
  sub_le_self _ (small_nn Y i)

lemma large_prime {Y : ℝ} {i : ℕ} (h : large Y i ≠ 0) :
    IsPrimePow i ∧ Y < i.minFac := by
  unfold large smallBase at h
  split at h
  · simp at h
  · rw [sub_zero] at h
    exact ⟨vonMangoldt_ne_zero_iff.mp h,lt_of_not_ge (by assumption)⟩

lemma large_identity {x : ℝ} (hx : 0 ≤ x) (Y : ℝ) (a : ℕ → ℂ) :
    (∑ n ∈ initial x, ((Real.log n - bad Y n : ℝ):ℂ) * a n) =
    ∑ i ∈ initial x, (large Y i:ℂ) * ∑ m ∈ initial (x/i), a (i*m) := by
  simp_rw [mul_sum]
  rw [← divisor_swap hx (fun i m => (large Y i:ℂ)*a (i*m))]
  refine sum_congr rfl fun n _ => ?_
  have he : Real.log n - bad Y n = ∑ i ∈ n.divisors, large Y i := by
    simp only [large,bad,sum_sub_distrib,vonMangoldt_sum]
  rw [he,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun i hi => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi)]

namespace Data
variable (d : Data)
def U := 2*d.X
def base (n : ℕ) := twist d.f d.t n
def coeff (n : ℕ) := if hits d.B d.J n then d.base n else 0
def smooth (n : ℕ) := d.coeff n * d.sm n
def gapD (i : ℕ) := d.N - Real.log i
def row (i : ℕ) := (large d.Y i:ℂ)*∑ m ∈ initial (d.U/i), d.smooth (i*m)
def cut (L : ℝ) := (initial d.U).filter fun i => L < d.gapD i
def band (H : ℝ) := d.cut (H/2) \ d.cut H
def first (i : ℕ) := (large d.Y i:ℂ) * d.base i / (d.gapD i:ℂ)
def second (j : ℕ) := (large d.Y j:ℂ) * d.base j
def midrow (i : ℕ) := ((large d.Y i:ℂ) / (d.gapD i:ℂ)) *
  ∑ m ∈ initial (d.U/i), ((Real.log m-bad d.Y m:ℝ):ℂ) * d.smooth (i*m)

lemma xp : 0 < d.X := zero_lt_one.trans d.hx
lemma up : 0 < d.U := mul_pos (by norm_num) d.xp
lemma lu : Real.log d.U = Real.log 2 + d.N := Real.log_mul (by norm_num) d.xp.ne'

lemma base_norm (n : ℕ) : ‖d.base n‖ ≤ 1/(n:ℝ) := by
  rw [base,twist_norm]
  exact div_le_div_of_nonneg_right (d.hb n) (by positivity)

lemma coeff_norm (n : ℕ) : ‖d.coeff n‖ ≤ 1/(n:ℝ) := by
  unfold coeff
  split
  · exact d.base_norm n
  · rw [norm_zero]; positivity

lemma sm_support {n : ℕ} (hp : 0 < n) (h : d.sm n ≠ 0) :
    d.X < n ∧ (n:ℝ) < d.U := by
  have hn : 0 < (n:ℝ) := by positivity
  constructor
  · by_contra! e
    exact h (window_zero (Or.inl (sub_nonpos.mpr (Real.log_le_log hn e))))
  · by_contra! e
    have hl := Real.log_le_log d.up e
    rw [d.lu] at hl
    exact h (window_zero (Or.inr (by linarith : Real.log 2 ≤ Real.log n-d.N)))

lemma smooth_norm {n : ℕ} (hp : 0 < n) : ‖d.smooth n‖ ≤ 2*d.eps/d.X := by
  have he := d.ep
  have hx := d.xp
  unfold smooth
  by_cases h : d.sm n = 0
  · rw [h,mul_zero,norm_zero]; positivity
  rw [norm_mul,sm,window_eq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (height_le _ _ he.le).1]
  have hc := (d.coeff_norm n).trans (one_div_le_one_div_of_le hx (d.sm_support hp h).1.le)
  exact (mul_le_mul hc (height_le _ _ he.le).2 (height_le _ _ he.le).1
    (by positivity)).trans_eq (by ring)

lemma coeff_mul {i m : ℕ} (hi : large d.Y i ≠ 0) (_hm : 0 < m) :
    d.coeff (i*m) = d.base i * d.coeff m := by
  obtain ⟨h,hy⟩ := large_prime hi
  have hp := Nat.minFac_prime h.ne_one
  have he : hits d.B d.J (i*m) ↔ hits d.B d.J m := by
    constructor
    · intro ht j hj
      obtain ⟨p,hh,hd⟩ := ht j hj
      obtain ⟨ht,hp'⟩ := mem_filter.mp (d.hs.1 j hj hh)
      refine ⟨p,hh,(hp'.dvd_mul.mp hd).resolve_left ?_⟩
      intro hd'
      have hd'' : p ∣ i.minFac ^ i.factorization i.minFac := by
        rwa [h.minFac_pow_factorization_eq]
      have he := (Nat.prime_dvd_prime_iff_eq hp' hp).mp (hp'.dvd_of_dvd_pow hd'')
      have hle := ((initial_iff (zero_le_one.trans d.y1)).mp ht).2
      exact hy.not_ge (he ▸ hle)
    · intro ht j hj
      obtain ⟨p,hh,hd⟩ := ht j hj
      exact ⟨p,hh,dvd_mul_of_dvd_right hd _⟩
  unfold coeff
  simp only [he]
  split
  · exact (twistHom d.f d.hf d.hm d.t).map_mul i m
  · rw [mul_zero]

lemma cut_mono {L H : ℝ} (h : L ≤ H) : d.cut H ⊆ d.cut L :=
  fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,h.trans_lt (mem_filter.mp hi).2⟩

lemma band_info {H : ℝ} {i : ℕ} (hi : i ∈ d.band H) :
    0 < i ∧ H/2 < d.gapD i ∧ d.gapD i ≤ H := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  obtain ⟨hm,hl⟩ := mem_filter.mp h
  exact ⟨((initial_iff d.up.le).mp hm).1,hl,le_of_not_gt
    (fun h => h' (mem_filter.mpr ⟨hm,h⟩))⟩

lemma second_norm (j : ℕ) : ‖d.second j‖ ≤ vonMangoldt j / (j:ℝ) := by
  rw [second,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (large_nonneg _ _)]
  exact (mul_le_mul (large_le _ _) (d.base_norm j) (norm_nonneg _)
    vonMangoldt_nonneg).trans_eq (by ring)

lemma controls {H : ℝ} (hp : 2 ≤ H) :
    Controlled (d.band H) (fun i => ((H/2:ℝ):ℂ)*d.first i) H ∧
    Controlled (initial (d.Z H)) d.second H := by
  constructor
  · refine control_band (by linarith) ?_ (d.N-H) ?_
    · intro i hi
      obtain ⟨h,h₁,_⟩ := d.band_info hi
      have hg : 0 < d.gapD i := by linarith
      refine ⟨h,le_trans ?_ (d.second_norm i)⟩
      rw [first,second,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hg,abs_of_pos (by linarith : 0 < H/2),
        ← mul_div_assoc,div_le_iff₀ hg,mul_comm]
      exact mul_le_mul_of_nonneg_left h₁.le (norm_nonneg _)
    · intro i hi
      obtain ⟨_,h₁,h₂⟩ := d.band_info hi
      unfold gapD at h₁ h₂
      constructor <;> linarith
  · have hz : 0 < d.Z H := lt_min d.xp (Real.exp_pos _)
    apply control_band (by linarith) (fun j hj => ⟨((initial_iff hz.le).mp hj).1,
      d.second_norm j⟩) 0
    intro j hj
    obtain ⟨h,h'⟩ := (initial_iff hz.le).mp hj
    rw [zero_add]
    exact ⟨Real.log_nonneg (by exact_mod_cast h),
      (Real.log_le_iff_le_exp (by positivity)).mpr (h'.trans (min_le_right ..))⟩

lemma band_cap {i : ℕ} {H : ℝ} (hh : 1 ≤ H) (hi : i ∈ d.band H)
    (ha : large d.Y i ≠ 0) : d.U/i ≤ d.Z H := by
  have hp := (d.band_info hi).1
  have h₂ : (2:ℝ) ≤ i := by exact_mod_cast (large_prime ha).1.one_lt
  have h₃ := (d.band_info hi).2.2
  unfold gapD at h₃
  refine le_min ((div_le_iff₀ (by positivity)).mpr ?_) ?_
  · unfold U
    nlinarith [mul_le_mul_of_nonneg_left h₂ d.xp.le]
  · rw [← Real.log_le_iff_le_exp (div_pos d.up (by positivity)),
      Real.log_div d.up.ne' (by positivity), d.lu]
    linarith [Real.log_two_lt_d9]

lemma residual_eq {H : ℝ} {n : ℕ} (hn : n ∈ initial (d.Z H)) :
    d.residual H n = d.coeff n := by
  have hz : 0 < d.Z H := lt_min d.xp (Real.exp_pos _)
  obtain ⟨hp,hl⟩ := (initial_iff hz.le).mp hn
  have h : n ∈ Nat.factoredNumbers (primes (d.Z H)) := by
    refine Nat.mem_factoredNumbers'.mpr fun p hq hd => mem_filter.mpr ⟨?_,hq⟩
    exact (initial_iff hz.le).mpr ⟨hq.pos,(Nat.cast_le.mpr (Nat.le_of_dvd hp hd)).trans hl⟩
  simp only [residual,series,h,true_and,coeff,base]

lemma expand_rectangle {x Z : ℝ} (hx : 0 < x) (hz : x ≤ Z) (a : ℕ → ℂ)
    (h : ∀ n : ℕ, x < n → a n = 0) :
    (∑ m ∈ initial x, ((Real.log m-bad d.Y m:ℝ):ℂ)*a m) =
      ∑ j ∈ initial Z, (large d.Y j:ℂ)*∑ n ∈ initial Z, a (j*n) := by
  have zp := hx.trans_le hz
  have sub {b : ℝ} (hb : b ≤ Z) : initial b ⊆ initial Z :=
    Icc_subset_Icc le_rfl (Nat.floor_mono hb)
  rw [large_identity hx.le]
  refine Eq.trans ?_ (sum_subset (sub hz) ?_)
  · refine sum_congr rfl fun j hj => ?_
    have hp := ((initial_iff hx.le).mp hj).1
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hp
    congr 1
    refine sum_subset (sub ((div_le_self hx.le hj1).trans hz)) ?_
    intro n hn h'
    have hnp := ((initial_iff zp.le).mp hn).1
    apply h
    rw [Nat.cast_mul,mul_comm]
    exact lt_of_not_ge fun hh => h' ((initial_iff (by positivity)).mpr
      ⟨hnp,(le_div_iff₀ (by positivity)).mpr hh⟩)
  · intro j hj he
    have hp := ((initial_iff zp.le).mp hj).1
    have ht : x < j := lt_of_not_ge fun hu => he ((initial_iff hx.le).mpr ⟨hp,hu⟩)
    rw [sum_eq_zero (fun n hn => h (j*n) (by
      rw [Nat.cast_mul]
      exact ht.trans_le (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by exact_mod_cast ((initial_iff zp.le).mp hn).1)))),mul_zero]

lemma midrow_eq {H : ℝ} (hh : 1 ≤ H) {i : ℕ} (hi : i ∈ d.band H) :
    d.midrow i = d.first i * ∑ j ∈ initial (d.Z H), d.second j *
      ∑ n ∈ initial (d.Z H), d.residual H n * d.sm (i*(j*n)) := by
  by_cases ha : large d.Y i = 0
  · simp [midrow,first,ha]
  have hip := (d.band_info hi).1
  have hz : 0 < d.Z H := lt_min d.xp (Real.exp_pos _)
  have h (n : ℕ) (hn : d.U/i < n) : d.smooth (i*n) = 0 := by
    have ht : d.U < (i:ℝ)*n := by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hn
    unfold smooth
    rw [show d.sm (i*n) = 0 by
      by_contra he
      have hp : 0 < n := Nat.cast_pos.mp ((div_pos d.up (by positivity)).trans hn)
      have hu := (d.sm_support (Nat.mul_pos hip hp) he).2
      rw [Nat.cast_mul] at hu
      exact ht.not_ge hu.le,mul_zero]
  rw [midrow,d.expand_rectangle (div_pos d.up (by positivity)) (d.band_cap hh hi ha) _ h,
    mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  by_cases hb : large d.Y j = 0
  · simp [hb,second]
  have hjp := ((initial_iff hz.le).mp hj).1
  simp_rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hnp := ((initial_iff hz.le).mp hn).1
  rw [smooth,d.coeff_mul ha (Nat.mul_pos hjp hnp),d.coeff_mul hb hnp,d.residual_eq hn,
    first,second]
  ring

lemma band_convolution {H : ℝ} (hh : 1 ≤ H) :
    d.convolutionSum H (d.band H) (initial (d.Z H))
      (fun i => ((H/2:ℝ):ℂ)*d.first i) d.second =
      ((H/2:ℝ):ℂ)*∑ i ∈ d.band H, d.midrow i := by
  let Z := d.Z H
  have hz : 0 < Z := lt_min d.xp (Real.exp_pos _)
  unfold convolutionSum
  rw [tsum_eq_sum (s := initial Z)]
  · simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [d.midrow_eq hh hi]
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · intro n hn
    by_cases hn0 : n = 0
    · simp [residual,series,twist,hn0]
    have hnp := Nat.pos_of_ne_zero hn0
    have hl : Z < n := lt_of_not_ge fun h => hn ((initial_iff hz.le).mpr ⟨hnp,h⟩)
    suffices (∑ i ∈ d.band H, ((H/2:ℝ):ℂ)*d.first i *
        ∑ j ∈ initial Z, d.second j * d.sm (i*(j*n))) = 0 by rw [this,mul_zero]
    refine sum_eq_zero fun i hi => ?_
    by_cases ha : large d.Y i = 0
    · simp [first,ha]
    have hp := (d.band_info hi).1
    rw [sum_eq_zero,mul_zero]
    intro j hj
    have hjp := ((initial_iff hz.le).mp hj).1
    suffices d.sm (i*(j*n)) = 0 by rw [this,mul_zero]
    by_contra he
    have hu := (d.sm_support (Nat.mul_pos hp (Nat.mul_pos hjp hnp)) he).2
    rw [Nat.cast_mul,mul_comm] at hu
    have ht := (lt_div_iff₀ (by positivity : (0:ℝ) < i)).mpr hu
    exact hl.not_ge ((Nat.cast_le.mpr (Nat.le_mul_of_pos_left n hjp)).trans
      (ht.le.trans (d.band_cap hh hi ha)))

def mainC := 10000*bigC*meanCost

lemma mid_bound {H : ℝ} (hh : Real.sqrt d.N ≤ H) (hu : H ≤ d.N) (ht : 2 ≤ H) :
    ‖∑ i ∈ d.band H, d.midrow i‖ ≤ mainC*d.eps*d.env H := by
  obtain ⟨ha,hb⟩ := d.controls ht
  have h := d.triple_bound hh hu ha hb
  rw [d.band_convolution (by linarith : 1 ≤ H),norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by linarith : 0 < H/2)] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by unfold mainC; ring)) (by linarith : 0 < H/2)

lemma weighted_error {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    ‖(((d.gapD i:ℂ) - ((Real.log n-bad d.Y n:ℝ):ℂ)) * d.smooth (i*n))‖ ≤
      (1+bad d.Y n)*(2*d.eps/d.X) := by
  have hx := d.xp
  have he := d.ep
  have hb := bad_nn d.Y n
  by_cases h : d.sm (i*n) = 0
  · rw [smooth,h,mul_zero,mul_zero,norm_zero]; positivity
  have hp := Nat.mul_pos hi hn
  obtain ⟨h₁,h₂⟩ := d.sm_support hp h
  have hl := Real.log_le_log hx h₁.le
  have hu := Real.log_le_log (by positivity : (0:ℝ) < ↑(i*n)) h₂.le
  rw [d.lu] at hu
  change d.N ≤ Real.log ↑(i*n) at hl
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hl hu
  rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul ?_ (d.smooth_norm hp) (norm_nonneg _) (by positivity)
  unfold gapD
  exact abs_le.mpr ⟨by linarith [Real.log_two_lt_d9],by linarith⟩

lemma row_error {H : ℝ} (hh : 0 < H) {i : ℕ} (hi : i ∈ d.band H) :
    ‖d.row i-d.midrow i‖ ≤ (8*d.eps*(1+4*Real.sqrt d.N)/H)*(vonMangoldt i/i) := by
  obtain ⟨hp,hl,_⟩ := d.band_info hi
  have ht : 0 < d.gapD i := by linarith
  have hx := d.xp
  have he := d.ep
  have hg : (d.gapD i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have eq : d.row i - d.midrow i = ((large d.Y i:ℂ)/(d.gapD i:ℂ)) *
      ∑ n ∈ initial (d.U/i),
        ((d.gapD i:ℂ) - ((Real.log n-bad d.Y n:ℝ):ℂ))*d.smooth (i*n) := by
    unfold row midrow
    simp_rw [sub_mul,sum_sub_distrib,← mul_sum]
    field_simp
  have h0 : 0 ≤ d.U/i := div_nonneg d.up.le (by positivity)
  rw [eq,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (large_nonneg _ _),abs_of_pos ht]
  have h₁ : large d.Y i/d.gapD i ≤ vonMangoldt i/(H/2) :=
    div_le_div₀ vonMangoldt_nonneg (large_le _ _) (by positivity) hl.le
  refine (mul_le_mul h₁ ((norm_sum_le ..).trans (sum_le_sum fun n hn =>
    d.weighted_error ((initial_iff h0).mp hn).1 hp)) (norm_nonneg _)
    (div_nonneg vonMangoldt_nonneg (by positivity))).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bad_avg d.y1 h0)
    (by positivity : 0 ≤ 2*d.eps/d.X)) (div_nonneg vonMangoldt_nonneg
      (by positivity : 0 ≤ H/2))).trans_eq ?_
  rw [Y,Real.log_exp,U]
  field_simp
  ring

lemma lambda_control {H : ℝ} (hh : 1 ≤ H) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i ∈ initial d.U ∧ d.gapD i ≤ H) :
    ∑ i ∈ S, vonMangoldt i/(i:ℝ) ≤ 8*binCost*H := by
  let a (i : ℕ) := ((vonMangoldt i/(i:ℝ):ℝ):ℂ)
  have he (i : ℕ) : ‖a i‖ = vonMangoldt i/(i:ℝ) := by
    unfold a
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg i))]
  have hp (i) (hi : i ∈ S) := (initial_iff d.up.le).mp (hs i hi).1
  have h := control_band (S := S) (a := a) hh
    (fun i hi => ⟨(hp i hi).1,(he i).le⟩) (d.N-H) (by
      intro i hi
      obtain ⟨h₁,h₂⟩ := hp i hi
      have ht := Real.log_le_log (by positivity) h₂
      rw [d.lu] at ht
      have hl := (hs i hi).2
      unfold gapD at hl
      constructor <;> linarith [Real.log_two_lt_d9])
  simpa only [he] using h.2

def bandCost := mainC+320*binCost
lemma main_nn : 0 ≤ mainC := by
  have := meanCost_nn
  unfold mainC bigC
  positivity

lemma bandCost_pos : 0 < bandCost :=
  add_pos_of_nonneg_of_pos main_nn (mul_pos (by norm_num) binCost_pos)

lemma sqrt_E : Real.sqrt d.N ≤ d.E := by
  rw [Real.sqrt_eq_rpow,E]
  conv_rhs => lhs; rw [← Real.rpow_one d.N]
  rw [← Real.rpow_add d.np]
  exact Real.rpow_le_rpow_of_exponent_le d.hn (by norm_num)

lemma band_bound {H : ℝ} (hh : Real.sqrt d.N ≤ H) (hu : H ≤ d.N) (ht : 2 ≤ H) :
    ‖∑ i ∈ d.band H, d.row i‖ ≤ bandCost*d.eps*d.env H := by
  have hp : 0 < H := by linarith
  have he := d.ep
  have hc := binCost_pos
  have hr : 1 ≤ Real.sqrt d.N := Real.one_le_sqrt.mpr d.hn
  have hm : 1+4*Real.sqrt d.N ≤ 5*d.env H := by
    unfold env
    linarith [d.sqrt_E,div_nonneg (d.peak_nn hp) (by positivity : 0 ≤ 1+|d.w|)]
  have hc' := d.lambda_control (show 1 ≤ H by linarith) (d.band H)
    (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).1,(d.band_info hi).2.2⟩)
  have h : ‖(∑ i ∈ d.band H, d.row i) - ∑ i ∈ d.band H, d.midrow i‖ ≤
      320*binCost*d.eps*d.env H := by
    rw [← sum_sub_distrib]
    refine ((norm_sum_le ..).trans (sum_le_sum fun i hi => d.row_error hp hi)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hc' (by positivity :
      0 ≤ 8*d.eps*(1+4*Real.sqrt d.N)/H)).trans ?_
    calc
      _ = 64*binCost*d.eps*(1+4*Real.sqrt d.N) := by field_simp; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity :
        0 ≤ 64*binCost*d.eps)).trans_eq (by ring)
  have g := norm_sub_norm_le (∑ i ∈ d.band H, d.row i) (∑ i ∈ d.band H, d.midrow i)
  unfold bandCost
  linarith only [g,h,d.mid_bound hh hu ht]

lemma last_rows {L : ℝ} (hl : 1 ≤ L) :
    ‖∑ i ∈ initial d.U \ d.cut L, d.row i‖ ≤ 32*d.eps*binCost*L := by
  have hx := d.xp
  have he := d.ep
  have hc := d.lambda_control hl (initial d.U \ d.cut L) (by
    intro i hi
    obtain ⟨h,h'⟩ := mem_sdiff.mp hi
    exact ⟨h,le_of_not_gt (fun ht => h' (mem_filter.mpr ⟨h,ht⟩))⟩)
  refine (norm_sum_le ..).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4*d.eps)).trans_eq
    (by ring : 4*d.eps*(8*binCost*L) = 32*d.eps*binCost*L)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hp := ((initial_iff d.up.le).mp (mem_sdiff.mp hi).1).1
  have hn : 0 ≤ d.U/i := div_nonneg d.up.le (Nat.cast_nonneg _)
  rw [row,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (large_nonneg _ _)]
  refine (mul_le_mul (large_le _ _) ((norm_sum_le ..).trans (sum_le_sum fun n h =>
    d.smooth_norm (Nat.mul_pos hp ((initial_iff hn).mp h).1))) (norm_nonneg _)
    vonMangoldt_nonneg).trans ?_
  rw [sum_const,nsmul_eq_mul,initial_card]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.floor_le hn)
    (by positivity : 0 ≤ 2*d.eps/d.X)) vonMangoldt_nonneg).trans_eq ?_
  unfold U
  field_simp
  ring

lemma smooth_comparison :
    ‖(d.N:ℂ)*(∑ n ∈ initial d.U, d.smooth n) - ∑ i ∈ initial d.U, d.row i‖ ≤
      20*d.eps*Real.sqrt d.N := by
  have hx := d.xp
  have he := d.ep
  have h₁ : 1 ≤ Real.sqrt d.N := Real.one_le_sqrt.mpr d.hn
  have h := large_identity d.up.le d.Y d.smooth
  unfold row
  rw [← h,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans (sum_le_sum (g := fun n =>
    (1+bad d.Y n)*(2*d.eps/d.X)) ?_) ?_)
  · intro n hn
    simpa only [gapD,Nat.cast_one,Real.log_one,sub_zero,one_mul,sub_mul] using
      d.weighted_error ((initial_iff d.up.le).mp hn).1 (Nat.zero_lt_one)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (bad_avg d.y1 d.up.le)
    (by positivity : 0 ≤ 2*d.eps/d.X)).trans ?_
  rw [Y,Real.log_exp,U]
  field_simp; nlinarith [mul_le_mul_of_nonneg_left h₁ he.le]

def potential (H : ℝ) := 8 * (d.K*H/(d.K+H))
def scale (k : ℕ) := d.N/2^k

lemma potential_step {H : ℝ} (hp : 0 < H) :
    min H (d.K^2/H) ≤ d.potential H - d.potential (H/2) := by
  have hk := d.kp
  have he : d.potential H - d.potential (H/2) =
      4*d.K^2*H / ((d.K+H)*(d.K+H/2)) := by
    unfold potential
    field_simp
    ring
  rw [he]
  rcases le_total H d.K with h | h
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ (by positivity),mul_comm _ H]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact (mul_le_mul (by linarith : d.K+H ≤ 2*d.K) (by linarith : d.K+H/2 ≤ 2*d.K)
      (by positivity) (by positivity)).trans_eq (by ring)
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ hp (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : d.K+H ≤ 2*H)
      (by linarith : d.K+H/2 ≤ 2*H) (by positivity) (by positivity))
      (sq_nonneg d.K)).trans_eq (by ring)

lemma scale_pos (k : ℕ) : 0 < d.scale k := div_pos d.np (by positivity)
lemma scale_succ (k : ℕ) : d.scale (k+1) = d.scale k/2 := by
  rw [scale,scale,pow_succ,div_div]

def charge (k : ℕ) :=
  (d.potential d.N - d.potential (d.scale k))*Real.exp (-d.m/2)/(1+|d.w|) + k*d.E

lemma charge_step (k : ℕ) :
    d.charge k + d.env (d.scale k) ≤ d.charge (k+1) := by
  have h := d.potential_step (d.scale_pos k)
  unfold charge env peak
  rw [d.scale_succ,Nat.cast_add,Nat.cast_one]
  have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (Real.exp_pos (-d.m/2)).le) (by positivity : 0 ≤ 1+|d.w|)
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

lemma cut_bound (k : ℕ) (hk : Real.sqrt d.N ≤ d.scale k) :
    ‖∑ i ∈ d.cut (d.scale k), d.row i‖ ≤ bandCost*d.eps*d.charge k := by
  have hc := bandCost_pos
  have he := d.ep
  induction k with
  | zero =>
    have h : d.cut d.N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hm,hl⟩ := mem_filter.mp hi
      have hp := ((initial_iff d.up.le).mp hm).1
      unfold gapD at hl
      linarith [Real.log_nonneg (show (1:ℝ) ≤ i by exact_mod_cast hp)]
    simp [charge,scale,h]
  | succ k ih =>
    rw [d.scale_succ] at hk
    have ht : 1 ≤ Real.sqrt d.N := Real.one_le_sqrt.mpr d.hn
    have h₁ : Real.sqrt d.N ≤ d.scale k := by linarith
    have hu : d.scale k ≤ d.N := div_le_self d.np.le (one_le_pow₀ (by norm_num))
    have hx := d.band_bound h₁ hu (by linarith)
    have hb : (∑ i ∈ d.band (d.scale k), d.row i) + (∑ i ∈ d.cut (d.scale k), d.row i) =
        ∑ i ∈ d.cut (d.scale (k+1)), d.row i := by
      rw [d.scale_succ]
      exact sum_sdiff (d.cut_mono (by linarith))
    rw [← hb]
    refine ((norm_add_le _ _).trans (add_le_add hx (ih h₁))).trans ?_
    rw [← mul_add,add_comm]
    exact mul_le_mul_of_nonneg_left (d.charge_step k) (by positivity)

def target := Real.exp (-d.M/2)/(1+|d.w|) + 1/d.R

lemma target_lb : 1/d.R ≤ d.target := le_add_of_nonneg_left (by positivity)
lemma target_pos : 0 < d.target :=
  lt_of_lt_of_le (one_div_pos.mpr (by linarith [d.rp])) d.target_lb

lemma scale_R {k : ℕ} (hk : (2:ℝ)^k ≤ d.R) :
    Real.sqrt d.N ≤ d.scale k ∧ (k:ℝ)*d.E ≤ 6*(d.N/d.R) := by
  have hp := d.np
  have hr : 0 < d.R := by linarith [d.rp]
  have h : Real.sqrt d.N ≤ d.N/d.R := by
    rw [le_div_iff₀ hr,R,Real.sqrt_eq_rpow,← Real.rpow_add hp]
    exact Real.rpow_le_self_of_one_le d.hn (by norm_num)
  refine ⟨h.trans (div_le_div_of_nonneg_left hp.le (by positivity) hk),?_⟩
  have hu := Real.log_le_log (by positivity) hk
  rw [Real.log_pow,R,Real.log_rpow hp] at hu
  have hl := Real.add_one_le_exp (Real.log d.N * (1/48))
  rw [← Real.rpow_def_of_pos hp] at hl
  have hb : (k:ℝ) ≤ 6*d.N^(1/48:ℝ) := by
    nlinarith only [hu,hl,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg k)]
  refine (mul_le_mul_of_nonneg_right hb d.epos.le).trans_eq ?_
  rw [E,R]
  have hpow : d.N ^ (1/48:ℝ) * d.N ^ (-(1/12):ℝ) = d.N ^ (-(1/16):ℝ) := by
    rw [← Real.rpow_add hp]; norm_num
  have hinv : d.N / d.N ^ (1/16:ℝ) = d.N * d.N ^ (-(1/16):ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hp.le]
  rw [hinv]
  calc
    _ = 6*(d.N*(d.N^(1/48:ℝ)*d.N^(-(1/12):ℝ))) := by ring
    _ = _ := by rw [hpow]

lemma charge_le {k : ℕ} (hk : (2:ℝ)^k ≤ d.R) : d.charge k ≤ 8*(d.N*d.target) := by
  have hp := d.np
  have hs := d.scale_pos k
  have hc := d.kp
  have hb : d.potential d.N - d.potential (d.scale k) ≤ 8*d.K := by
    unfold potential
    refine (sub_le_self _ (by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he : d.K * Real.exp (-d.m/2) = d.N * Real.exp (-d.M/2) := by
    rw [K,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (Real.exp_pos (-d.m/2)).le) (by positivity : 0 ≤ 1+|d.w|)
  rw [mul_assoc 8,he] at ht
  unfold charge target
  have hr : 0 < d.R := by linarith [d.rp]
  have hq := (d.scale_R hk).2
  have hd := div_pos hp hr
  simp only [div_eq_mul_inv] at ht hq hd ⊢
  linarith only [ht,hq,hd]

def totalCost := 8*bandCost + 64*binCost + 20

lemma totalCost_pos : 0 < totalCost := by
  have := bandCost_pos
  have := binCost_pos
  unfold totalCost
  positivity

lemma smooth_bound : ‖∑ n ∈ initial d.U, d.smooth n‖ ≤ totalCost*d.eps*d.target := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near d.rp (by norm_num : (1:ℝ) < 2)
  have hl := (d.scale_R hk).1
  have ht := d.cut_bound k hl
  have hb := d.last_rows ((Real.one_le_sqrt.mpr d.hn).trans hl)
  have he := d.ep
  have hc := binCost_pos
  have hd := bandCost_pos
  have hn := d.np
  have hr : 0 < d.R := by linarith [d.rp]
  have hs : d.scale k ≤ 2*(d.N*d.target) := by
    have h : d.scale k ≤ 2*(d.N/d.R) := by
      rw [scale,← mul_div_assoc,div_le_div_iff₀ (by positivity) hr]
      rw [pow_succ] at hk'
      nlinarith only [mul_le_mul_of_nonneg_left hk'.le hn.le]
    exact h.trans (mul_le_mul_of_nonneg_left (by
      rw [div_eq_mul_one_div d.N]
      exact mul_le_mul_of_nonneg_left d.target_lb hn.le) (by norm_num))
  have hr' : Real.sqrt d.N ≤ d.N*d.target := by
    have h' : Real.sqrt d.N ≤ d.N/d.R := by
      rw [le_div_iff₀ hr,R,Real.sqrt_eq_rpow,← Real.rpow_add hn]
      exact Real.rpow_le_self_of_one_le d.hn (by norm_num)
    refine h'.trans ?_
    rw [div_eq_mul_one_div d.N]
    exact mul_le_mul_of_nonneg_left d.target_lb hn.le
  have h₁ := d.smooth_comparison
  have h₂ := norm_sub_norm_le ((d.N:ℂ)*∑ n ∈ initial d.U, d.smooth n)
    (∑ i ∈ initial d.U, d.row i)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn] at h₂
  have h₃ : ‖∑ i ∈ initial d.U, d.row i‖ ≤ 32*d.eps*binCost*d.scale k +
      bandCost*d.eps*d.charge k := by
    rw [← sum_sdiff (show d.cut (d.scale k) ⊆ initial d.U from filter_subset ..)]
    exact (norm_add_le _ _).trans (add_le_add hb ht)
  apply le_of_mul_le_mul_left _ hn
  unfold totalCost
  nlinarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (d.charge_le hk)
    (by positivity : 0 ≤ bandCost*d.eps),mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 32*d.eps*binCost),mul_le_mul_of_nonneg_left hr'
    (by positivity : 0 ≤ 20*d.eps)]

private lemma log_spacing_aux {a b X : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*X) :
    b - a ≤ 2*X * (Real.log b - Real.log a) := by
  have bp := ha.trans_le hab
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos bp ha)
  rw [Real.log_div bp.ne' ha.ne', inv_div] at hl
  calc
    b - a = b * (1 - a / b) := by field_simp
    _ ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left hl bp.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (Real.log_le_log ha hab))


def interval : Finset ℕ := Icc ⌈d.X⌉₊ ⌊d.U⌋₊

lemma interval_mem {n : ℕ} (h : n ∈ d.interval) : d.X ≤ n ∧ (n:ℝ) ≤ d.U :=
  ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_Icc.mp h).1),
    (Nat.cast_le.mpr (mem_Icc.mp h).2).trans (Nat.floor_le d.up.le)⟩

lemma strip_card (S : Finset ℕ) (_hs : S ⊆ d.interval)
    (hw : ∀ n ∈ S, ∀ m ∈ S, (m:ℝ)-n ≤ 4*d.X*d.eps) :
    (S.card:ℝ) ≤ 4*d.X*d.eps+1 := by
  have hx := d.xp
  have he := d.ep
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]; positivity
  have h₁ : S ⊆ Icc (S.min' h) (S.max' h) :=
    fun n hn => mem_Icc.mpr ⟨min'_le S n hn, le_max' S n hn⟩
  have h₂ := card_le_card h₁
  rw [Nat.card_Icc] at h₂
  have hb : S.card + S.min' h ≤ S.max' h + 1 :=
    (Nat.le_sub_iff_add_le (Nat.le_succ_of_le (min'_le _ _ (max'_mem _ h)))).mp h₂
  have hc : (S.card:ℝ)+S.min' h ≤ S.max' h + (1:ℝ) := by exact_mod_cast hb
  linarith only [hc,hw _ (min'_mem _ h) _ (max'_mem _ h)]

def ends : Finset ℕ := d.interval.filter (fun n : ℕ =>
  Real.log n-d.N < 2*d.eps ∨ Real.log 2-2*d.eps < Real.log n-d.N)

lemma ends_card : (d.ends.card:ℝ) ≤ 8*d.X*d.eps+2 := by
  let A : Finset ℕ := d.interval.filter (fun n : ℕ => Real.log n-d.N < 2*d.eps)
  let B : Finset ℕ := d.interval.filter (fun n : ℕ => Real.log 2-2*d.eps < Real.log n-d.N)
  have ha : (A.card:ℝ) ≤ 4*d.X*d.eps+1 := by
    apply d.strip_card A (filter_subset ..)
    intro n hn m hm
    obtain ⟨h,g⟩ := mem_filter.mp hm
    obtain ⟨l,r⟩ := d.interval_mem h
    have h' := log_spacing_aux d.xp l r
    unfold N at g
    nlinarith only [h',(d.interval_mem (mem_filter.mp hn).1).1,
      mul_le_mul_of_nonneg_left g.le d.xp.le]
  have hb : (B.card:ℝ) ≤ 4*d.X*d.eps+1 := by
    apply d.strip_card B (filter_subset ..)
    intro n hn m hm
    obtain ⟨h,g⟩ := mem_filter.mp hn
    obtain ⟨l,r⟩ := d.interval_mem h
    have h' := log_spacing_aux (d.xp.trans_le l) r (le_refl (2*d.X))
    rw [d.lu] at h'
    nlinarith only [h',(d.interval_mem (mem_filter.mp hm).1).2,
      mul_le_mul_of_nonneg_left g.le d.xp.le]
  have hu : d.ends = A ∪ B := by ext; simp [ends,A,B,and_or_left]
  rw [hu]
  have h : ((A ∪ B).card:ℝ) ≤ A.card+(B.card:ℝ) := by exact_mod_cast card_union_le A B
  linarith

lemma endpoints :
    ‖((2*d.eps:ℝ):ℂ)*(∑ n ∈ d.interval, d.coeff n) -
      ∑ n ∈ initial d.U, d.smooth n‖ ≤ 2*d.eps*(8*d.eps+2/d.X) := by
  have hx := d.xp
  have he := d.ep
  have heq : ∑ n ∈ d.interval, d.smooth n = ∑ n ∈ initial d.U, d.smooth n := by
    refine sum_subset (Icc_subset_Icc (Nat.ceil_pos.mpr hx) le_rfl) ?_
    intro n hn h
    have hp := ((initial_iff d.up.le).mp hn).1
    suffices d.sm n = 0 by simp [smooth,this]
    by_contra ht
    exact h (mem_Icc.mpr ⟨Nat.ceil_le.mpr (d.sm_support hp ht).1.le,(mem_Icc.mp hn).2⟩)
  rw [← heq,mul_sum,← sum_sub_distrib]
  have hs : d.ends ⊆ d.interval := filter_subset ..
  rw [← sum_subset hs (f := fun n => ((2*d.eps:ℝ):ℂ)*d.coeff n-d.smooth n) (by
    intro n hn h
    have h' : ¬(Real.log n-d.N < 2*d.eps ∨ Real.log 2-2*d.eps < Real.log n-d.N) := by
      intro e
      apply h
      unfold ends
      exact mem_filter.mpr ⟨hn,e⟩
    rw [smooth,sm,window_flat he.le (le_of_not_gt fun g => h' (Or.inl g))
      (le_of_not_gt fun g => h' (Or.inr g)),mul_comm,sub_self])]
  refine (norm_sum_le ..).trans (le_trans (sum_le_sum (g := fun _ => 2*d.eps/d.X) ?_) ?_)
  · intro n hn
    rw [smooth,mul_comm (d.coeff n),← sub_mul,norm_mul,sm,window_eq,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨a,b⟩ := height_le (Real.log 2) (Real.log n-d.N) he.le
    rw [abs_of_nonneg (sub_nonneg.mpr b)]
    exact (mul_le_mul (sub_le_self _ a) ((d.coeff_norm n).trans
      (one_div_le_one_div_of_le hx (d.interval_mem (hs hn)).1)) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right d.ends_card (by positivity :
    0 ≤ 2*d.eps/d.X)).trans_eq (by field_simp)

lemma conclusion :
    ‖∑ n ∈ d.interval, d.coeff n‖ ≤ (totalCost+3)*d.target := by
  have hr : 0 < d.R := by linarith [d.rp]
  have hR : d.R ≤ d.X := (Real.rpow_le_self_of_one_le d.hn
    (by norm_num : (1:ℝ)/16 ≤ 1)).trans (Real.log_le_self d.xp.le)
  have ht : 8*d.eps+2/d.X ≤ 3*d.target := by
    have he : 8*d.eps = (1/d.R)/2 := by unfold eps; ring
    have hx1 : 2/d.X ≤ 2*(1/d.R) := by
      have hq := one_div_le_one_div_of_le hr hR
      calc
        2/d.X = 2*(1/d.X) := by rw [div_eq_mul_one_div]
        _ ≤ 2*(1/d.R) := mul_le_mul_of_nonneg_left hq (by norm_num)
    have hq := d.target_lb
    have hqpos : 0 ≤ 1/d.R := le_of_lt (one_div_pos.mpr hr)
    rw [he]
    linarith [hq, hx1, hqpos]
  have h := (norm_sub_norm_le (((2*d.eps:ℝ):ℂ)*(∑ n ∈ d.interval, d.coeff n))
    (∑ n ∈ initial d.U, d.smooth n)).trans d.endpoints
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos two_pos d.ep)] at h
  apply le_of_mul_le_mul_left _ (mul_pos two_pos d.ep)
  nlinarith only [h,d.smooth_bound,mul_le_mul_of_nonneg_left ht d.ep.le,
    mul_nonneg (mul_nonneg totalCost_pos.le d.ep.le) d.target_pos.le]
end Data

/- Specialization to the parent intervals. -/

def upper (h : ℝ) (j : ℕ) :=
  if j = 1 then h else Real.exp ((j:ℝ)^(4*j+2)*Real.log h^j)
def lower (h : ℝ) (j : ℕ) :=
  if j = 1 then Real.log h ^ (480:ℕ) else
    Real.exp ((j:ℝ)^(4*j)*Real.log h^(j-1)*Real.log (Real.log h ^ (480:ℕ)))
def active (h Y : ℝ) : Finset ℕ := (initial Y).filter fun j => upper h j ≤ Y
def blocks (h Y : ℝ) (j : ℕ) : Finset ℕ := (primes Y).filter fun p : ℕ =>
  lower h j ≤ (p:ℝ) ∧ (p:ℝ) ≤ upper h j
def passes (h Y : ℝ) (n : ℕ) := ∀ j : ℕ, 1 ≤ j → upper h j ≤ Y →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ lower h j ≤ p ∧ (p:ℝ) ≤ upper h j

lemma upper_eq {h : ℝ} (hp : 0 < h) (j : ℕ) :
    upper h j = Real.exp ((j:ℝ)^(4*j+2)*Real.log h^j) := by
  unfold upper
  split
  · subst j
    simp [Real.exp_log hp]
  · rfl

lemma block_gap {h : ℝ} (hh : Real.exp (Real.exp 1) ≤ h)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : upper h i < lower h j := by
  have hp := (Real.exp_pos _).trans_le hh
  have h₁ := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp] at h₁
  have h₂ : 1 ≤ Real.log h := by linarith [Real.add_one_le_exp 1]
  have hp' : 0 < Real.log h := by linarith
  have h₃ := Real.log_le_log (Real.exp_pos _) h₁
  rw [Real.log_exp] at h₃
  have h₄ : 1 ≤ Real.log (Real.log h ^ (480:ℕ)) := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hip : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hjp : (1:ℝ) ≤ j := by exact_mod_cast hi.trans hij.le
  rw [upper_eq hp,lower,if_neg (by clear * - hi hij; omega : j ≠ 1),Real.exp_lt_exp]
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (by positivity) h₄)
  have hl : (i:ℝ)^(4*i+2) < (j:ℝ)^(4*j) :=
    (pow_lt_pow_left₀ (by exact_mod_cast hij : (i:ℝ) < j)
      (Nat.cast_nonneg i) (by positivity : 4*i+2 ≠ 0)).trans_le
      (pow_le_pow_right₀ hjp (by clear * - hij; omega))
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hl
    (pow_le_pow_right₀ h₂ (by clear * - hij; omega)) (by positivity) (by positivity)

lemma blocks_sep {h : ℝ} (hh : Real.exp (Real.exp 1) ≤ h) (Y : ℝ) :
    separated (primes Y) (blocks h Y) (active h Y) := by
  refine ⟨fun _ _ => filter_subset ..,?_⟩
  have haux (i j : ℕ) (hi : i ∈ active h Y) (hij : i < j) :
      Disjoint (blocks h Y i) (blocks h Y j) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (block_gap hh (mem_Icc.mp (mem_filter.mp hi).1).1 hij).not_ge
      ((mem_filter.mp hq).2.1.trans (mem_filter.mp hp).2.2)
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact haux i j hi h
  · exact (haux j i hj h).symm

lemma hits_iff {h Y : ℝ} (hp : 0 < h) (hl : 1 ≤ Real.log h) (hy : 0 ≤ Y) (n : ℕ) :
    hits (blocks h Y) (active h Y) n ↔ passes h Y n := by
  constructor
  · intro ht j hj hu
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hj₁ : (j:ℝ) ≤ (j:ℝ)^(4*j+2) := by
      simpa only [pow_one] using pow_le_pow_right₀ hj' (show 1 ≤ 4*j+2 by omega)
    have hb : (j:ℝ) ≤ upper h j := by
      rw [upper_eq hp]
      exact (hj₁.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))).trans
        (by linarith [Real.add_one_le_exp ((j:ℝ)^(4*j+2)*Real.log h^j)])
    obtain ⟨p,hp',hd⟩ := ht j (mem_filter.mpr ⟨(initial_iff hy).mpr ⟨hj,hb.trans hu⟩,hu⟩)
    exact ⟨p,prime_set Y p (mem_filter.mp hp').1,hd,(mem_filter.mp hp').2⟩
  · intro ht j hj
    obtain ⟨hm,hu⟩ := mem_filter.mp hj
    obtain ⟨p,hp',hd,h₁,h₂⟩ := ht j ((initial_iff hy).mp hm).1 hu
    exact ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨(initial_iff hy).mpr
      ⟨hp'.pos,h₂.trans hu⟩,hp'⟩,h₁,h₂⟩,hd⟩

lemma original_power (f : ℕ → ℂ) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    f n * (n:ℂ)^(-(1+(t:ℂ)*Complex.I)) = twist f t n := by
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : (Real.log n:ℂ) = Complex.log n := Complex.ofReal_log (by positivity)
  rw [twist,phase,hlog,Complex.cpow_def_of_ne_zero hp,
    show Complex.log n * (-(1+(t:ℂ)*Complex.I)) =
      -Complex.I*t*Complex.log n + -Complex.log n by ring,
    Complex.exp_add,Complex.exp_neg,Complex.exp_log hp,div_eq_mul_inv]
  ring

lemma room {X h t u : ℝ} (hx : Real.exp (Real.exp 1) ≤ X) (hh : 10 ≤ h)
    (ht : |t| ≤ X/h) (hw : |t-u| ≤ Real.log X ^ (1/16:ℝ)) (v : ℝ) (hv : |v| ≤ 1) :
    |u+v| ≤ X := by
  have xp := (Real.exp_pos _).trans_le hx
  have hl := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hl
  have hn : 1 ≤ Real.log X := by linarith [Real.add_one_le_exp 1]
  have h₁ : X/h ≤ X/10 := div_le_div_of_nonneg_left xp.le (by norm_num) hh
  have h₂ := Real.rpow_le_self_of_one_le hn (by norm_num : (1:ℝ)/16 ≤ 1)
  have h₃ := Real.log_le_sub_one_of_pos (show 0 < X/2 by positivity)
  rw [Real.log_div xp.ne' (by norm_num)] at h₃
  have h₄ : 2 ≤ X := by linarith [Real.add_one_le_exp (Real.exp 1),Real.add_one_le_exp 1]
  have h₆ := abs_add_le t (-(t-u))
  rw [show t + -(t-u) = u by ring,abs_neg] at h₆
  linarith [abs_add_le u v,Real.log_two_lt_d9]

end ShortWindow
end

open ShortWindow

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine ⟨Data.totalCost+3, Real.exp (Real.exp 1), by linarith [Data.totalCost_pos], ?_⟩
  intro X h hX hh h10 _ _ f hf hm hb dist u _ hmin _ P Q a D R T hsmall t ht hw
  have xp := (Real.exp_pos _).trans_le hX
  have hp := (Real.exp_pos _).trans_le hh
  have hl {x : ℝ} (h : Real.exp (Real.exp 1) ≤ x) : 1 ≤ Real.log x := by
    have h' := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at h'
    linarith [Real.add_one_le_exp 1]
  let Y := Real.exp (Real.sqrt (Real.log X))
  let d : Data := {
    X := X, u := u, t := t, f := f, B := blocks h Y, J := active h Y
    hx := by linarith [Real.add_one_le_exp (Real.exp 1),Real.exp_pos 1]
    hn := hl hX, hf := hf, hm := hm, hb := hb, hs := blocks_sep hh Y
    hmin := fun v hv => hmin _ (room hX h10 ht hw v hv)
    hsmall := hsmall, hw := hw }
  have he : D t = ∑ n ∈ d.interval, d.coeff n := by
    apply Finset.sum_congr (show Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊ = d.interval from rfl)
    intro n hn
    have hm' : X ≤ n ∧ (n:ℝ) ≤ 2*X := d.interval_mem hn
    have hn' : 0 < n := Nat.cast_pos.mp (xp.trans_le hm'.1)
    have hiff := hits_iff hp (hl hh) (Real.exp_pos (Real.sqrt (Real.log X))).le n
    change (@ite ℂ (X ≤ n ∧ (n:ℝ) ≤ 2*X ∧ passes h Y n) (Classical.propDecidable _)
      (f n) 0) * (n:ℂ)^(-(1+(t:ℂ)*Complex.I)) = d.coeff n
    unfold Data.coeff
    by_cases h : passes h Y n
    · rw [if_pos ⟨hm'.1,hm'.2,h⟩,if_pos (hiff.mpr h)]
      exact original_power f t hn'
    · rw [if_neg (fun g => h g.2.2),if_neg (mt hiff.mp h),zero_mul]
  rw [he]
  exact d.conclusion
