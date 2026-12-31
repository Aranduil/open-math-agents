import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1
import Mathlib
/-!
小差集重装盒子前的整数坐标。改编自 Liam Price 的证明。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Apache-2.0
-/
/-!
根据 Liam Price 的 Planar89 形式化裁剪，Apache-2.0。
源版本 f5db245c234921822d8802248827f43d5d5d87d5。

-/
section
noncomputable section
open Real
namespace Erdos89
-- Cap
structure Cap (x a : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ exp a
namespace Cap
variable {x y a b c : ℝ}
theorem mono (h : Cap x a) (ha : a ≤ b) : Cap x b := ⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩
theorem lt (h : Cap x a) (ha : a < b) : x < exp b := h.le.trans_lt (exp_lt_exp.mpr ha)
theorem out (h : Cap x a) (ha : a ≤ b) : x ≤ exp b := (h.mono ha).le
theorem unit (x : ℝ) : Cap (exp x) x := ⟨(exp_pos x).le,le_rfl⟩
theorem one : Cap 1 0 := ⟨zero_le_one,by simp⟩
theorem small (hx : 0 ≤ x) (hx' : x ≤ 10^24) : Cap x 100 := by
  refine ⟨hx,hx'.trans ?_⟩
  calc
    (10:ℝ)^24 ≤ 2^100 := by norm_num
    _ ≤ exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9]) _
    _ = exp 100 := by rw [← Real.exp_nat_mul];norm_num
theorem mul (hx : Cap x a) (hy : Cap y b) : Cap (x*y) (a+b) :=
  ⟨mul_nonneg hx.nonneg hy.nonneg, (mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
    (exp_add _ _).symm⟩
theorem pow (hx : Cap x a) (n : ℕ) : Cap (x^n) (n*a) :=
  ⟨pow_nonneg hx.nonneg _, (pow_le_pow_left₀ hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
theorem neg (a : ℝ) : Cap (exp a)⁻¹ (-a) := by rw [← exp_neg];exact unit _
theorem div (hx : Cap x a) (b : ℝ) : Cap (x / exp b) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul (neg b)
theorem div_pow (hx : Cap x a) (b : ℝ) (n : ℕ) : Cap (x / exp b ^ n) (a-n*b) := by
  rw [← Real.exp_nat_mul]
  exact hx.div _
theorem sqrt (hx : Cap x a) : Cap (√x) (a/2) :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
theorem add (hx : Cap x a) (hy : Cap y b) : Cap (x+y) (max a b+1) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  apply (add_le_add (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
  rw [← mul_two,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
theorem ceil (hx : Cap x a) (ha : 0 ≤ a) : Cap (⌈x⌉₊:ℝ) (a+1) := by
  have h := hx.add one
  rw [max_eq_left ha] at h
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one hx.nonneg).le.trans h.le⟩
end Cap
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module MeasureTheory Metric
variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Finset α} {f : α → V} {R r : ℝ}
-- Volumetric
set_option maxHeartbeats 1600000 in
theorem packing (hr : 0 < r) (hrR : r ≤ R)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ R)
    (hs : (↑S : Set α).Pairwise (fun i j => r ≤ dist (f i) (f j))) :
    (S.card:ℝ) ≤ (6*R/r)^finrank ℝ V := by
  let := FiniteDimensional.proper ℝ V
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  let B := fun i => closedBall (f i) (r/3)
  have hd : (↑S : Set α).PairwiseDisjoint B := by
    intro i hi j hj hn
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have h₃ := mem_closedBall.mp h₁
    have h₄ := mem_closedBall.mp h₂
    linarith [dist_triangle_left (f i) (f j) x,dist_comm x (f i),dist_comm x (f j),
      hs hi hj hn]
  have hc : (⋃ i ∈ S, B i) ⊆ closedBall 0 (2*R) := by
    apply Set.iUnion₂_subset
    intro i hi
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith [hf i hi]
  have h := measureReal_mono (μ:=μ) hc (isCompact_closedBall _ _).measure_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
      (fun _ _ => (isCompact_closedBall _ _).measure_lt_top.ne)] at h
  have hR := hr.trans_le hrR
  simp only [B, Measure.addHaar_real_closedBall μ _ (show 0 ≤ r/3 by positivity),
    Measure.addHaar_real_closedBall μ _ (show 0 ≤ 2*R by positivity),sum_const,nsmul_eq_mul] at h
  have hp : 0 < μ.real (ball 0 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne'
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  rw [← mul_assoc] at h
  have ht := le_of_mul_le_mul_right h hp
  rw [show 6*R/r = 2*R/(r/3) by ring,div_pow,le_div_iff₀ (by positivity)]
  exact ht
set_option maxHeartbeats 1600000 in
theorem finite_net [DecidableEq α] {X : Type*} [PseudoMetricSpace X] (S : Finset α)
    (f : α → X) (hr : 0 < r) :
    ∃ B ⊆ S, (↑B : Set α).Pairwise (fun i j => r ≤ dist (f i) (f j)) ∧
      ∀ i ∈ S, ∃ j ∈ B, dist (f i) (f j) < r := by
  let D := fun i j => r ≤ dist (f i) (f j)
  let E := S.powerset.filter fun B : Finset α => (↑B : Set α).Pairwise D
  have h₀ : E.Nonempty := ⟨∅,by simp [E]⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image E card h₀
  obtain ⟨hB,hD⟩ := mem_filter.mp hB
  have hb := mem_powerset.mp hB
  refine ⟨B,hb,hD,?_⟩
  intro i hi
  by_contra! hn
  have he : i ∉ B := fun h => hr.not_ge ((hn i h).trans_eq (dist_self _))
  have hi' : insert i B ∈ E := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hi hb),?_⟩
    have : Std.Symm D := ⟨fun a b ha => by unfold D at ha ⊢; rwa [dist_comm]⟩
    rw [coe_insert,Set.pairwise_insert_of_symm]
    exact ⟨hD,fun j hj _ => hn j hj⟩
  have hlt := hmax _ hi'
  rw [card_insert_of_notMem he] at hlt
  omega
theorem volume_bound [DecidableEq α] (S : Finset α) (f : α → V) {m : ℕ}
    (hr : 0 < r) (hrR : r ≤ R) (hf : ∀ i ∈ S, ‖f i‖ ≤ R)
    (hm : ∀ j ∈ S, (S.filter fun i => dist (f i) (f j) < r).card ≤ m) :
    (S.card:ℝ) ≤ (6*R/r)^finrank ℝ V * m := by
  obtain ⟨B,hb,hsep,hcov⟩ := finite_net S f hr
  let F := fun j => S.filter fun i => dist (f i) (f j) < r
  have hs : S ⊆ B.biUnion F := by
    intro i hi
    obtain ⟨j,hj,h⟩ := hcov i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,h⟩⟩
  have h₀ := (card_le_card hs).trans (card_biUnion_le_card_mul B F m (fun j h => hm j (hb h)))
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr h₀
  rw [Nat.cast_mul] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (packing hr hrR (fun i h => hf i (hb h)) hsep) (Nat.cast_nonneg _))
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}
-- ShortBasis
def space (f : G → V) (A : Finset G) :=
  Submodule.span ℝ (f '' (↑A : Set G))
omit [FiniteDimensional ℝ V] in
theorem mem_space (f : G → V) {a : G} (ha : a ∈ A) : f a ∈ space f A :=
  Submodule.subset_span ⟨a,ha,rfl⟩
omit [FiniteDimensional ℝ V] in
theorem space_mono (f : G → V) {B : Finset G} (h : A ⊆ B) :
    space f A ≤ space f B :=
  Submodule.span_mono (Set.image_mono h)
omit [FiniteDimensional ℝ V] in
theorem space_le {W : Submodule ℝ V} (h : ∀ a ∈ A, f a ∈ W) : space f A ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨a,ha,rfl⟩; exact h _ ha)
variable [DecidableEq G]
omit [FiniteDimensional ℝ V] in
theorem space_insert (f : G → V) (A : Finset G) (a : G) :
    space f (insert a A) = space f A ⊔ ℝ ∙ f a := by
  unfold space
  rw [coe_insert,Set.image_insert_eq,Submodule.span_insert,sup_comm]
set_option maxHeartbeats 1600000 in
theorem step_basis (h : 0 < finrank ℝ (space f A)) :
    ∃ v ∈ A, ∃ B ⊆ A, f v ∉ space f B ∧
      finrank ℝ (space f B) + 1 = finrank ℝ (space f A) ∧
      (∀ a ∈ B, ‖f a‖ ≤ ‖f v‖) ∧
      ∀ x ∈ A, ‖f x‖ < ‖f v‖ → f x ∈ space f B := by
  let E := A.powerset.filter fun B => space f B = space f A
  let g := fun x => 1 + ‖f x‖
  obtain ⟨S,hS,hmin⟩ := exists_min_image E (fun B => ∑ a ∈ B, g a)
    (show E.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),rfl⟩⟩)
  obtain ⟨hs,he⟩ := mem_filter.mp hS
  have hs' := mem_powerset.mp hs
  have hn : S.Nonempty := by
    by_contra! h'
    rw [← he,h'] at h
    rw [space, Finset.coe_empty,Set.image_empty,Submodule.span_empty,finrank_bot] at h
    omega
  obtain ⟨v,hv,hmax⟩ := exists_max_image S (fun a => ‖f a‖) hn
  let B := S.erase v
  have hb : B ⊆ A := (erase_subset _ _).trans hs'
  have hS : space f B ⊔ ℝ ∙ f v = space f A := by
    rw [← space_insert, show insert v B = S from insert_erase hv,he]
  have hsum : ∑ i ∈ S, g i = g v + ∑ i ∈ B, g i := (add_sum_erase _ _ hv).symm
  have hv' : f v ∉ space f B := by
    intro ht
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ht)] at hS
    have e := hmin B (mem_filter.mpr ⟨mem_powerset.mpr hb,hS⟩)
    rw [hsum] at e
    have hg : 0 < g v := by unfold g; positivity
    linarith
  have hr : finrank ℝ (space f B)+1 = finrank ℝ (space f A) := by
    rw [← hS,Submodule.finrank_sup_span_singleton hv']
  refine ⟨v,hs' hv,B,hb,hv',hr,fun a ha => hmax _ (mem_erase.mp ha).2,?_⟩
  intro x hx hlt
  by_contra ht
  have hxb : x ∉ B := fun hx => ht (mem_space f hx)
  have hx' : insert x B ⊆ A := insert_subset hx hb
  have he' : space f (insert x B) = space f A := by
    apply Submodule.eq_of_le_of_finrank_le (space_mono f hx')
    rw [space_insert,Submodule.finrank_sup_span_singleton ht,hr]
  have hcmp := hmin (insert x B) (mem_filter.mpr ⟨mem_powerset.mpr hx',he'⟩)
  rw [hsum,sum_insert hxb] at hcmp
  unfold g at hcmp
  linarith
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}
variable [AddCommGroup G] [DecidableEq G] {R r : ℝ}
-- Phase
structure Phase (f : G → V) : Prop where
  zero : f 0 = 0
  norm : ∀ x, ‖f x‖ ≤ 4
  add : ∀ a b, ‖f a + f b‖ ≤ 1 → f (a+b) = f a + f b
  sub : ∀ a b, ‖f a - f b‖ ≤ 1 → f (a-b) = f a - f b
theorem cluster (hr : 0 < r) (hrR : r ≤ R)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R) {B : Finset G}
    (hB : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < r → a-b ∈ B) :
    (A.card:ℝ) ≤ (6*R/r)^finrank ℝ (space f A) * B.card := by
  let F : G → space f A := fun a => if h : a ∈ A then ⟨f a,mem_space f h⟩ else 0
  have he (a) (h : a ∈ A) : (F a:V) = f a := by simp [F,h]
  apply volume_bound A F hr hrR
  · intro a ha
    change ‖(F a:V)‖ ≤ R
    rw [he a ha]
    exact hA a ha
  intro b hb
  apply card_le_card_of_injOn (fun a => a-b)
  · intro a ha
    obtain ⟨ha',hd⟩ := mem_filter.mp ha
    have heq : ‖f a - f b‖ < r := by
      rw [← he a ha',← he b hb,← dist_eq_norm]
      exact hd
    exact hB a b ha' hb heq
  exact fun _ _ _ _ e => sub_left_inj.mp e
variable [Fintype G]
def smallBall (f : G → V) (r : ℝ) : Finset G := univ.filter fun x => ‖f x‖ ≤ r
theorem Phase.first (hf : Phase f) :
    (Fintype.card G:ℝ) ≤ 24^finrank ℝ V * (smallBall f 1).card := by
  have h : (Fintype.card G:ℝ) ≤ (6*4/1:ℝ)^finrank ℝ V * (smallBall f 1).card := by
    rw [← card_univ]
    apply volume_bound univ f (by norm_num) (by norm_num) (fun a _ => hf.norm a)
    intro b _
    apply card_le_card_of_injOn (fun a => a-b)
    · intro a ha
      have he := (mem_filter.mp ha).2
      rw [dist_eq_norm] at he
      exact mem_filter.mpr ⟨mem_univ _,by rw [hf.sub a b he.le]; exact he.le⟩
    exact fun _ _ _ _ e => sub_left_inj.mp e
  norm_num at h
  exact h
omit [Fintype G] in
set_option maxHeartbeats 1600000 in
theorem Phase.step (hf : Phase f) (h : 0 < finrank ℝ (space f A)) (hR : R ≤ 1)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R)
    (hc : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < R → a-b ∈ A) :
    ∃ v ∈ A, ∃ B ⊆ A, 0 < ‖f v‖ ∧ f v ∉ space f B ∧
      finrank ℝ (space f B) + 1 = finrank ℝ (space f A) ∧
      (∀ a ∈ B, ‖f a‖ ≤ ‖f v‖) ∧
      (∀ a b, a ∈ B → b ∈ B → ‖f a - f b‖ < ‖f v‖ → a-b ∈ B) ∧
      (A.card:ℝ) ≤ (6*R/‖f v‖)^finrank ℝ (space f A) * B.card := by
  obtain ⟨v,hv,S,hs,hn,he,hm,hh⟩ := step_basis h
  have hp := norm_pos_iff.mpr (show f v ≠ 0 from fun h => hn (h.symm ▸ (space f S).zero_mem))
  have hr := hA v hv
  let B := A.filter fun i => ‖f i‖ ≤ ‖f v‖ ∧ f i ∈ space f S
  have hb : B ⊆ A := filter_subset _ _
  have hsp : space f B = space f S := by
    apply le_antisymm
    · exact space_le (fun a ha => (mem_filter.mp ha).2.2)
    apply space_mono
    exact fun i hi => mem_filter.mpr ⟨hs hi,hm _ hi,mem_space f hi⟩
  have hmem (a b) (ha : a ∈ A) (hd : b ∈ A) (hab : ‖f a - f b‖ < ‖f v‖) :
      a-b ∈ B := by
    have hx := hc a b ha hd (hab.trans_le hr)
    have hy : ‖f (a-b)‖ < ‖f v‖ := by
      rw [hf.sub _ _ (hab.le.trans (hr.trans hR))]
      exact hab
    exact mem_filter.mpr ⟨hx,hy.le,hh _ hx hy⟩
  refine ⟨v,hv,B,hb,hp,by rw [hsp]; exact hn,by rw [hsp]; exact he,
    fun _ ha => (mem_filter.mp ha).2.1,fun a b ha hb' => hmem a b (hb ha) (hb hb'),?_⟩
  exact cluster hp hr hA hmem
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}
variable [AddCommGroup G] [DecidableEq G]
-- Progression
def interval (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)
@[simp] theorem interval_card (m : ℕ) : (interval m).card = 2*m+1 := by
  rw [interval,Int.card_Icc]
  omega
theorem interval_abs {m : ℕ} {i : ℤ} (hi : i ∈ interval m) : |(i:ℝ)| ≤ m := by
  have h := mem_Icc.mp hi
  exact_mod_cast (abs_le.mpr h : |i| ≤ (m:ℤ))
def extend (B : Finset G) (v : G) (m : ℕ) :=
  (interval m ×ˢ B).image fun p => p.1 • v + p.2
theorem mem_extend {B : Finset G} {v x : G} {m : ℕ} :
    x ∈ extend B v m ↔ ∃ i ∈ interval m, ∃ b ∈ B, i • v + b = x := by
  simp only [extend,mem_image,Prod.exists,mem_product]
  grind
inductive Boxed : ℕ → Finset G → Prop where
  | base {B : Finset G} (h₀ : 0 ∈ B) (hB : ∀ a ∈ B, ∀ b ∈ B, a-b ∈ B) : Boxed 0 B
  | step {k : ℕ} {B : Finset G} (v : G) (m : ℕ) (h : Boxed k B)
      (he : (extend B v m).card = (2*m+1)*B.card) : Boxed (k+1) (extend B v m)
theorem Boxed.zero_mem {B : Finset G} {k : ℕ} (h : Boxed k B) : 0 ∈ B := by
  induction h with
  | base h _ => exact h
  | step v m _ _ ih => exact mem_extend.mpr ⟨0,by simp [interval],0,ih,by simp⟩
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.nat (hf : Phase f) (v : G) (n : ℕ) (h : (n:ℝ)*‖f v‖ ≤ 1) :
    f (n • v) = n • f v := by
  induction n with
  | zero => simp [hf.zero]
  | succ n ih =>
    have h' : (n:ℝ) * ‖f v‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (norm_nonneg _)).trans h
    rw [succ_nsmul, hf.add, ih h',succ_nsmul]
    rw [ih h',← succ_nsmul]
    exact norm_nsmul_le.trans h
omit [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.int (hf : Phase f) (v : G) (n : ℤ) (h : |(n:ℝ)| *‖f v‖ ≤ 1) :
    f (n • v) = (n:ℝ) • f v := by
  rw [Int.cast_smul_eq_zsmul]
  obtain ⟨k,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [natCast_zsmul,natCast_zsmul]
    exact hf.nat v _ (by simpa using h)
  have h' : (k:ℝ)*‖f v‖ ≤ 1 := by simpa using h
  rw [neg_smul,natCast_zsmul,neg_smul,natCast_zsmul,← zero_sub,hf.sub]
  · rw [hf.zero,hf.nat v _ h',zero_sub]
  rw [hf.zero,hf.nat v _ h',zero_sub,norm_neg]
  exact norm_nsmul_le.trans h'
omit [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.inject {v : G} {W : Submodule ℝ V} (hn : f v ∉ W)
    {a b : G} (ha : f a ∈ W) (hb : f b ∈ W)
    {i j : ℤ} (h : i • v + a = j • v + b)
    (he : (i:ℝ) • f v + f a = (j:ℝ) • f v + f b) : (i,a) = (j,b) := by
  have he' : (i:ℝ) = j := by
    by_contra hi
    have hu : ((i:ℝ) - (j:ℝ)) • f v = f b - f a := by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm] using he
    exact hn ((W.smul_mem_iff (sub_ne_zero.mpr hi)).mp (hu.symm ▸ W.sub_mem hb ha))
  have hi : i = j := by exact_mod_cast he'
  subst i
  rw [add_left_cancel h]
omit [FiniteDimensional ℝ V] in
set_option maxHeartbeats 1600000 in
theorem Phase.extend_card (hf : Phase f) {B : Finset G} {W : Submodule ℝ V}
    {v : G} {δ : ℝ} {m k : ℕ} (hn : f v ∉ W)
    (hp : (k+1:ℝ)*δ ≤ 1) (hδ : 0 ≤ δ) (hm : m*‖f v‖ ≤ δ)
    (hb : ∀ b ∈ B, f b ∈ W ∧ ‖f b‖ ≤ k*δ) :
    (extend B v m).card = (2*m+1)*B.card ∧
      ∀ z ∈ extend B v m, ‖f z‖ ≤ (k+1:ℝ)*δ ∧ f z ∈ W ⊔ ℝ ∙ f v := by
  have he {i : ℤ} {b : G} (hi : i ∈ interval m) (hx : b ∈ B) :
      f (i • v+b) = (i:ℝ) • f v + f b ∧ ‖(i:ℝ) • f v + f b‖ ≤ (k+1:ℝ)*δ := by
    have h₁ := (mul_le_mul_of_nonneg_right (interval_abs hi) (norm_nonneg _)).trans hm
    have h₂ : ‖(i:ℝ) • f v + f b‖ ≤ (k+1:ℝ)*δ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs]
      linarith [(hb b hx).2]
    have h₃ := hf.int v i (h₁.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]))
    exact ⟨(hf.add _ _ (by rw [h₃]; exact h₂.trans hp)).trans (by rw [h₃]),h₂⟩
  constructor
  · unfold extend
    rw [← interval_card,← card_product,card_image_iff]
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb' e
    obtain ⟨hi,hx⟩ := mem_product.mp ha
    obtain ⟨hj,hy⟩ := mem_product.mp hb'
    exact Phase.inject hn (hb a hx).1 (hb b hy).1 e
      ((he hi hx).1.symm.trans ((congrArg f e).trans (he hj hy).1))
  intro z hz
  obtain ⟨i,hi,b,hx,rfl⟩ := mem_extend.mp hz
  rw [(he hi hx).1]
  refine ⟨(he hi hx).2,Submodule.mem_sup.mpr ⟨f b,(hb b hx).1,_,?_,add_comm _ _⟩⟩
  exact Submodule.smul_mem _ (i:ℝ) (Submodule.mem_span_singleton_self (f v))
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}
variable [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {δ R : ℝ}
-- Successive
theorem radius_product {s q : ℝ} (hs : 0 < s) (hR : 0 < R) (hd : 0 < δ)
    (hq : δ/s ≤ q) (k : ℕ) :
    (6*R/s)^(k+1) * (6^(k^2)*(s/δ)^k) ≤
      (6:ℝ)^((k+1)^2)*(R/δ)^(k+1)*q := by
  have hh : (6:ℝ)^(k+1+k^2) ≤ 6^((k+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  calc
    _ = 6^(k+1+k^2)*(R/δ)^(k+1)*(δ/s) := by
      rw [pow_add _ (k+1),div_pow,mul_pow,div_pow,div_pow]
      simp only [pow_succ]
      field_simp
    _ ≤ _ := by gcongr
set_option maxHeartbeats 1600000 in
theorem Phase.box_aux (hf : Phase f) (hd : 0 < δ)
    (hR : 0 < R) (hu : R ≤ 1)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R)
    (hc : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < R → a-b ∈ A)
    (k : ℕ) (hr : finrank ℝ (space f A) = k) (hk : (k:ℝ)*δ ≤ 1) :
    ∃ B : Finset G, Boxed k B ∧
      (∀ b ∈ B, f b ∈ space f A ∧ ‖f b‖ ≤ (k:ℝ)*δ) ∧
      (A.card:ℝ) ≤ 6^(k^2)*(R/δ)^k * B.card := by
  induction k generalizing A R with
  | zero =>
    let B := univ.filter fun x => f x = 0
    have hb : Boxed 0 B := by
      refine .base (mem_filter.mpr ⟨mem_univ _,hf.zero⟩) ?_
      intro x hx y hy
      have h₀ := (mem_filter.mp hx).2
      have h₁ := (mem_filter.mp hy).2
      apply mem_filter.mpr
      exact ⟨mem_univ _,by rw [hf.sub,h₀,h₁,sub_zero]; simp [h₀,h₁]⟩
    have hs : A ⊆ B := by
      intro a ha
      have h := mem_space f ha
      rw [Submodule.finrank_eq_zero.mp hr,Submodule.mem_bot] at h
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    refine ⟨B,hb,?_,?_⟩
    · intro b hb
      simp [(mem_filter.mp hb).2]
    simpa using (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs))
  | succ k ih =>
    obtain ⟨v,hv,S,hs,hp,hn,he,hs',hc',hm⟩ :=
      hf.step (by rw [hr]; omega) hu hA hc
    have hs'' : finrank ℝ (space f S) = k := by omega
    rw [Nat.cast_succ] at hk
    obtain ⟨B,hB,hb,hl⟩ := ih hp ((hA v hv).trans hu) hs' hc' hs'' (by linarith)
    let m := ⌊δ / ‖f v‖⌋₊
    have hm' : (m:ℝ) * ‖f v‖ ≤ δ := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
    obtain ⟨he',hx⟩ := hf.extend_card hn hk hd.le hm' hb
    refine ⟨extend B v m,.step v m hB he',?_,?_⟩
    · intro z hz
      rw [Nat.cast_succ]
      refine ⟨?_,(hx _ hz).1⟩
      have hh : space f S ⊔ ℝ ∙ f v ≤ space f A :=
        sup_le (space_mono f hs) ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_space f hv))
      exact hh (hx z hz).2
    rw [hr] at hm
    apply hm.trans
    rw [he',Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (6*R/‖f v‖)^(k+1))).trans
    have hh : δ/‖f v‖ ≤ 2*(m:ℝ)+1 := by
      have hi : δ/‖f v‖ < m+1 := Nat.lt_floor_add_one _
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    linarith [mul_le_mul_of_nonneg_right (radius_product hp hR hd hh k) (Nat.cast_nonneg B.card)]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {α : Type*} [Fintype α] {f : α → ℝ} {t : ℝ}
-- Sampling
theorem word_product {R : Type*} [CommSemiring R] (p : α → R) (k : ℕ) :
    ∑ w : Fin k → α, ∏ i, p (w i) = (∑ a, p a)^k := by
  simpa using (Fintype.prod_sum (κ := fun _ : Fin k => α) (fun _ x => p x)).symm
theorem exp_moment (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∑ a, Real.exp (t * f a) ≤ Fintype.card α * Real.exp (t^2) := by
  have h (a : α) : Real.exp (t * f a) ≤ Real.exp (t^2) + t*f a := by
    have ha : |t*f a| ≤ t := by
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht (hf a)
    have hh := le_abs_self (Real.exp (t*f a) - 1 - t*f a)
    have he := Real.abs_exp_sub_one_sub_id_le (ha.trans hu)
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at h₂
    linarith [Real.add_one_le_exp (t^2)]
  apply (sum_le_sum (s:=univ) (fun a _ => h a)).trans_eq
  simp [sum_add_distrib,← mul_sum,hs]
def highWords (f : α → ℝ) (k : ℕ) (t : ℝ) :=
  univ.filter fun w : Fin k → α => (k:ℝ) * t ≤ ∑ i, f (w i)
set_option maxHeartbeats 1600000 in
theorem highWords_bound (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    ((highWords f k t).card:ℝ) ≤ (Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4) := by
  let u := t / 2
  have h₀ : 0 ≤ u := by unfold u; positivity
  have hm := exp_moment hf hs h₀ (by unfold u; linarith)
  have h₁ (w : Fin k → α) (hw : w ∈ highWords f k t) :
      Real.exp (u*(k*t)) ≤ ∏ i, Real.exp (u*f (w i)) := by
    rw [← Real.exp_sum,← mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hw).2 h₀)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (u*(k*t)))
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum h₁).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => prod_nonneg
    (fun _ _ => (Real.exp_pos _).le))).trans
  rw [word_product (fun a => Real.exp (u*f a))]
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) hm k).trans_eq
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  unfold u
  ring_nf
def outliers (f : α → ℝ) (k : ℕ) (t : ℝ) :=
  univ.filter fun w : Fin k → α => (k:ℝ) * t < |∑ i, f (w i)|
theorem outliers_bound (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    ((outliers f k t).card:ℝ) ≤ 2 * ((Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4)) := by
  have h : outliers f k t ⊆ highWords f k t ∪ highWords (-f) k t := by
    intro w hw
    have hh := (mem_filter.mp hw).2
    simp only [mem_union,highWords,mem_filter,mem_univ,true_and,Pi.neg_apply,sum_neg_distrib]
    rcases lt_abs.mp hh with h|h
    · exact Or.inl h.le
    exact Or.inr (by linarith)
  have he := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card h).trans (card_union_le _ _))
  rw [Nat.cast_add] at he
  apply he.trans
  rw [two_mul]
  exact add_le_add (highWords_bound hf hs ht hu k)
    (highWords_bound (by simpa) (by simp [hs]) ht hu k)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {α β : Type*} [Fintype α] [Fintype β] {t m : ℝ} {k : ℕ}
-- Empirical
def err (f : β → α → ℝ) (w : Fin k → α) (x : β) : ℝ := ∑ i, f x (w i)
def badArgs (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) : Finset β :=
  univ.filter fun x => k*t < |err f w x|
def accurate (f : β → α → ℝ) (k : ℕ) (t m : ℝ) : Finset (Fin k → α) :=
  univ.filter fun w => ((badArgs f t w).card:ℝ) ≤ t*m
variable {f : β → α → ℝ}
theorem badArgs_sum (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a, f x a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    ∑ w : Fin k → α, ((badArgs f t w).card:ℝ) ≤
      Fintype.card β * (2 * ((Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4))) := by
  unfold badArgs
  simp_rw [← sum_boole]
  rw [sum_comm]
  conv_rhs => rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  exact outliers_bound (hf x) (hs x) ht hu k
set_option maxHeartbeats 1600000 in
theorem accurate_card (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a, f x a = 0)
    (ht : 0 < t) (hu : t ≤ 1) (hm : 0 < m)
    (h : 4 * Fintype.card β * Real.exp (-(k:ℝ)*t^2/4) ≤ t*m) :
    Fintype.card α ^ k ≤ 2 * (accurate f k t m).card := by
  let S := univ \ accurate f k t m
  have h₁ : (S.card:ℝ) * (t*m) ≤ ∑ w : Fin k → α, ((badArgs f t w).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.cast_nonneg _))
    apply sum_le_sum
    intro w hw
    exact le_of_not_ge fun h' => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have he := h₁.trans (badArgs_sum hf hs ht.le hu k)
  have hp := mul_le_mul_of_nonneg_right h (show 0 ≤ (Fintype.card α:ℝ)^k by positivity)
  have h₂ : 2*S.card ≤ Fintype.card α ^ k := by
    suffices (2:ℝ)*S.card ≤ (Fintype.card α:ℝ)^k by exact_mod_cast this
    apply le_of_mul_le_mul_left _ (show 0 < t*m by positivity)
    linarith
  have h₃ : S.card + (accurate f k t m).card = Fintype.card α ^ k := by
    rw [show S = univ \ accurate f k t m by rfl,
      card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_fin]
  omega
set_option maxHeartbeats 1600000 in
theorem accurate_error (hf : ∀ x a, |f x a| ≤ 1) (ht : 0 ≤ t)
    {w : Fin k → α} (hw : w ∈ accurate f k t m)
    {S : Finset β} (hS : (S.card:ℝ) = m) :
    |∑ x ∈ S, err f w x| ≤ 2*k*t*m := by
  have hba := (mem_filter.mp hw).2
  have he (x : β) : |err f w x| ≤ (k:ℝ)*t + (if x ∈ badArgs f t w then (k:ℝ) else 0) := by
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_card_nsmul univ (fun i => |f x (w i)|) 1 (fun _ _ => hf _ _)
    · rename_i h
      rw [add_zero]
      exact le_of_not_gt fun hx => h (mem_filter.mpr ⟨mem_univ _,hx⟩)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => he x)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hS,← sum_filter,sum_const,nsmul_eq_mul]
  have hle : S.filter (fun x => x ∈ badArgs f t w) ⊆ badArgs f t w := fun _ h => (mem_filter.mp h).2
  linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hle)).trans hba)
    (Nat.cast_nonneg k)]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
-- WordShifts
theorem large_fiber {α β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (S : Finset α) (f : α → β) :
    ∃ y, S.card ≤ (S.filter (fun x => f x = y)).card * Fintype.card β := by
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => (S.filter fun x => f x = y).card) univ_nonempty
  refine ⟨y,?_⟩
  rw [← card_univ]
  exact card_le_mul_card_image_of_maps_to (f:=f) (fun _ _ => mem_univ _) _ hy
set_option maxHeartbeats 1600000 in
theorem shifts_of_words (W : Finset (Fin k → A)) (hW : W.Nonempty) :
    ∃ (v : Fin k → A) (_ : v ∈ W) (T : Finset G),
      W.card * Fintype.card G ≤ T.card * Fintype.card G ^ k ∧
      ∀ u ∈ T, ∃ w ∈ W, ∀ i, (w i : G) = (v i : G) + u := by
  let f := fun z : (Fin k → A) × G => fun i => (z.1 i : G) + z.2
  let S := W ×ˢ (univ : Finset G)
  obtain ⟨y,hy⟩ := large_fiber S f
  let B := S.filter fun z => f z = y
  have he : W.card * Fintype.card G ≤ B.card * Fintype.card G ^ k := by
    simpa only [B,S,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] using hy
  have hp := card_pos.mpr hW
  obtain ⟨⟨v,t⟩,hv⟩ := card_pos.mp
    (Nat.pos_of_mul_pos_right ((show 0 < W.card * Fintype.card G by positivity).trans_le he))
  obtain ⟨hv,ht⟩ := mem_filter.mp hv
  let d := fun z : (Fin k → A) × G => t - z.2
  have hinj : Set.InjOn d (↑B : Set ((Fin k → A) × G)) := by
    rintro ⟨w,u⟩ hw ⟨w',u'⟩ hw' h
    have heq : u = u' := sub_right_inj.mp h
    subst u'
    refine Prod.ext ?_ rfl
    change w = w'
    funext i
    apply Subtype.ext
    have e := (mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm
    exact add_right_cancel (congrFun e i)
  refine ⟨v,(mem_product.mp hv).1,B.image d,by rw [card_image_iff.mpr hinj]; exact he,?_⟩
  intro u hu
  obtain ⟨⟨w,s⟩,hw,rfl⟩ := mem_image.mp hu
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  refine ⟨w,(mem_product.mp hw).1,?_⟩
  intro i
  have h : (w i : G) + s = (v i : G) + t := congrFun (hs.trans ht.symm) i
  change (w i : G) = (v i : G) + (t-s)
  rw [← add_sub_assoc,← h, add_sub_cancel_right]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
variable {h : G → ℝ}
-- AlmostPeriods
def correlate (A : Finset G) (h : G → ℝ) (x : G) :=
  ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)
def centered (A : Finset G) (h : G → ℝ) (x : G) (a : A) :=
  h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card
omit [DecidableEq G] [Fintype G] in
theorem centered_sum (ha : A.Nonempty) (h : G → ℝ) (x : G) :
    ∑ a, centered A h x a = 0 := by
  have hp : (A.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ha)).ne'
  simp only [centered,sum_sub_distrib,sum_coe_sort A (fun a => h (x-a)),sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,mul_div_cancel₀ _ hp,sub_self]
omit [DecidableEq G] [Fintype G] in
theorem centered_abs (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (x : G) (a : A) :
    |centered A h x a| ≤ 1 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have h₀ : (0:ℝ) ≤ ∑ b ∈ A, h (x-b) := sum_nonneg (fun _ _ => (hh _).1)
  have h₁ : (∑ b ∈ A, h (x-b)) / A.card ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    simpa using sum_le_card_nsmul A (fun b => h (x-b)) 1 (fun _ _ => (hh _).2)
  rw [centered,abs_le]
  constructor <;> linarith [(hh (x-(a:G))).1,(hh (x-(a:G))).2,div_nonneg h₀ hp.le]
def probeSum (h : G → ℝ) (w : Fin k → A) (x : G) :=
  ∑ a ∈ A, ∑ i, h (x+a-(w i:G))
omit [DecidableEq G] [Fintype G] in
theorem sum_err (A : Finset G) (w : Fin k → A) (h : G → ℝ) (x : G) :
    (∑ a ∈ A, err (centered A h) w (x+a)) =
      probeSum h w x - k * correlate A h x / A.card := by
  simp only [err,centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    probeSum,correlate,← mul_sum,← sum_div,mul_div_assoc]
theorem probe_approx (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (ht : 0 < t)
    {w : Fin k → A} (hw : w ∈ accurate (centered A h) k t A.card) (x : G) :
    |probeSum h w x - k * correlate A h x / A.card| ≤ 2*k*t*A.card := by
  let f := fun a => x+a
  have hi : Function.Injective f := fun _ _ e => add_left_cancel e
  have hc : ((A.image f).card : ℝ) = A.card := by rw [card_image_of_injective _ hi]
  have h' := accurate_error (centered_abs ha hh) ht.le hw hc
  rw [sum_image hi.injOn] at h'
  rw [← sum_err]
  exact h'
set_option maxHeartbeats 1600000 in
theorem shift_estimate (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hk : 0 < k) (ht : 0 < t) {v w : Fin k → A}
    (hv : v ∈ accurate (centered A h) k t A.card)
    (hw : w ∈ accurate (centered A h) k t A.card)
    {u : G} (hu : ∀ i, (w i:G) = (v i:G)+u) (x : G) :
    correlate A h x ≤ correlate A h (x+u) + 4*t*A.card^2 := by
  have h₀ := probe_approx ha hh ht hv x
  have h₁ := probe_approx ha hh ht hw (x+u)
  have h₂ : probeSum h w (x+u) = probeSum h v x := by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    rw [hu,add_right_comm x u a,add_sub_add_right_eq_sub]
  rw [h₂] at h₁
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have hk' := Nat.cast_pos (α:=ℝ) |>.mpr hk
  have he : (k:ℝ) * correlate A h x / A.card - k * correlate A h (x+u) / A.card ≤
      4*k*t*A.card := by linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
  rw [← sub_div,div_le_iff₀ hp] at he
  apply le_of_mul_le_mul_left _ hk'
  linarith
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
-- Shifts
def Dense (A : Finset G) (l : ℕ) : Prop :=
  (Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card
omit [DecidableEq G] in
theorem Dense.nonempty (h : Dense A l) : A.Nonempty := by
  by_contra! e
  have ha : A.card = 0 := card_eq_zero.mpr e
  unfold Dense at h
  rw [ha,Nat.cast_zero,mul_zero] at h
  exact (Nat.cast_pos (α:=ℝ) |>.mpr Fintype.card_pos).not_ge h
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem Dense.parameters (h : Dense A l) (hl : 64 ≤ l) :
    4 * Fintype.card G * Real.exp (-((↑(1024*l^3 : ℕ)):ℝ)*(1/(8*(l:ℝ)))^2/4) ≤
      1/(8*(l:ℝ)) * A.card := by
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 < (l:ℝ) := by linarith
  push_cast
  rw [show -(1024*(l:ℝ)^3)*(1/(8*(l:ℝ)))^2/4 = -(4*(l:ℝ)) by field_simp; ring,
    Real.exp_neg,← div_eq_mul_inv,one_div,inv_mul_eq_div, div_le_div_iff₀
      (Real.exp_pos _) (by positivity)]
  have hq : 32 * l ≤ Real.exp (3 * (l:ℝ)) := by
    have hh : Real.exp (3 * (l:ℝ)) = Real.exp (l:ℝ) ^ 3 := by
      simpa using Real.exp_nat_mul (l:ℝ) 3
    rw [hh]
    have hu : (l:ℝ) ≤ Real.exp l := by linarith [Real.add_one_le_exp (l:ℝ)]
    apply le_trans _ (pow_le_pow_left₀ hp.le hu 3)
    have hx : (32:ℝ) ≤ (l:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hx hp.le]
  calc
    _ = (32*(l:ℝ)) * Fintype.card G := by ring
    _ ≤ Real.exp (3*(l:ℝ)) * (Real.exp ((l:ℝ)/8) * A.card) :=
      mul_le_mul hq h (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc, ← Real.exp_add,mul_comm]
      gcongr
      linarith
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem Dense.transfer (h : Dense A l) (hl : 64 ≤ l) {w : ℕ} {T : Finset G}
    (hw : A.card ^ (1024*l^3) ≤ 2*w)
    (ht : w * Fintype.card G ≤ T.card * Fintype.card G ^ (1024*l^3)) :
    (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card := by
  let k := 1024*l^3
  have hc : (A.card:ℝ)^k ≤ 2*(w:ℝ) := by unfold k; exact_mod_cast hw
  have ht' : (w:ℝ)*Fintype.card G ≤ T.card*(Fintype.card G:ℝ)^k := by
    unfold k
    exact_mod_cast ht
  have ha := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr h.nonempty)
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hl₄ : (l:ℝ) ≤ (l:ℝ)^4 := by
    exact le_self_pow₀ (by linarith) (by decide)
  have he : 2 * Real.exp ((l:ℝ) / 8)^k ≤ Real.exp (1024 * (l:ℝ)^4) := by
    rw [← Real.exp_nat_mul]
    have he₀ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    apply (mul_le_mul_of_nonneg_right he₀ (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold k
    push_cast
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < (A.card:ℝ)^k by positivity)
  calc
    _ ≤ Fintype.card G * (2*(w:ℝ)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * ((w:ℝ)*Fintype.card G) := by ring
    _ ≤ 2 * (T.card * (Real.exp ((l:ℝ)/8)*A.card)^k) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h k)
        (by positivity))
    _ = 2 * Real.exp ((l:ℝ) / 8)^k * T.card * (A.card:ℝ)^k := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr
set_option maxHeartbeats 1600000 in
theorem Dense.walk (h : Dense A l) (hl : 64 ≤ l) {p : G → ℝ}
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ∃ T : Finset G, (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card ∧
      ∀ w : Fin l → T, correlate A p 0 ≤ correlate A p (∑ i, (w i:G)) + (A.card:ℝ)^2/2 := by
  let t : ℝ := 1/(8*(l:ℝ))
  let k := 1024*l^3
  let W := accurate (centered A p) k t A.card
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hl₀ : 0 < l := by omega
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  have hk : 0 < k := by unfold k; positivity
  have ha := card_pos.mpr h.nonempty
  have hw : A.card^k ≤ 2 * W.card := by
    rw [← Fintype.card_coe]
    exact accurate_card (centered_abs h.nonempty hp) (centered_sum h.nonempty p)
      ht hu (by positivity) (h.parameters hl)
  have hw' : 0 < W.card := Nat.pos_of_mul_pos_left ((by positivity : 0 < A.card^k).trans_le hw)
  obtain ⟨v,hv,T,hT,hsh⟩ := shifts_of_words W (card_pos.mp hw')
  refine ⟨T, h.transfer hl hw hT,?_⟩
  intro w
  have he (s : Finset (Fin l)) : correlate A p 0 ≤
      correlate A p (∑ i ∈ s, (w i:G)) + s.card * (4*t*A.card^2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨u,hu',he⟩ := hsh (w i) (w i).property
      have hh := shift_estimate h.nonempty hp hk ht hv hu' he (∑ j ∈ s, (w j:G))
      rw [sum_insert hi,add_comm (w i:G),card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith
  have e := he univ
  rw [card_univ,Fintype.card_fin] at e
  apply e.trans_eq
  congr 1
  unfold t
  field_simp
  ring
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
-- Frequencies
def charSum (A : Finset G) (χ : AddChar G ℂ) := ∑ a ∈ A, χ a
omit [DecidableEq G] in
theorem charSum_le (A : Finset G) (χ : AddChar G ℂ) : ‖charSum A χ‖ ≤ A.card := by
  apply (norm_sum_le _ _).trans
  simp [AddChar.norm_apply]
omit [DecidableEq G] in
theorem charSum_sq (A : Finset G) (χ : AddChar G ℂ) :
    (↑(‖charSum A χ‖ ^ 2) : ℂ) = ∑ a ∈ A, ∑ b ∈ A, χ (a-b) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [charSum,map_sum,sum_mul,mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]
  rw [sum_comm]
theorem charSum_energy (A : Finset G) :
    ∑ χ : AddChar G ℂ, ‖charSum A χ‖ ^ 2 = Fintype.card G * (A.card:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [charSum_sq]
  rw [sum_comm]
  have h (a : G) (ha : a ∈ A) :
      (∑ χ : AddChar G ℂ, ∑ b ∈ A, χ (a-b)) = (Fintype.card G:ℂ) := by
    rw [sum_comm]
    simp [AddChar.sum_apply_eq_ite,sub_eq_zero,ha]
  rw [sum_congr rfl h]
  simp [mul_comm]
def test (D : Finset G) (x : G) : ℝ := if x ∈ D then 1 else 0
omit [Fintype G] in
theorem test_zero (A : Finset G) : correlate A (test (A-A)) 0 = (A.card:ℝ)^2 := by
  unfold correlate
  have h (a : G) (ha : a ∈ A) : (∑ b ∈ A, test (A-A) (0+a-b)) = A.card := by
    have he (b : G) (hb : b ∈ A) : test (A-A) (0+a-b) = 1 := by
      rw [test,zero_add,if_pos (mem_sub.mpr ⟨a,ha,b,hb,rfl⟩)]
    rw [sum_congr rfl he]
    simp
  rw [sum_congr rfl h]
  simp [sq]
theorem test_expand (D : Finset G) (x : G) :
    (Fintype.card G:ℂ) * test D x =
      ∑ χ : AddChar G ℂ, χ x * conj (charSum D χ) := by
  simp only [charSum,map_sum,mul_sum,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg]
  rw [sum_comm]
  by_cases hx : x ∈ D <;> simp [AddChar.sum_apply_eq_ite,sub_eq_zero,test,hx]
def coeff (A D : Finset G) (χ : AddChar G ℂ) : ℂ :=
  (‖charSum A χ‖ ^ 2:ℝ) * conj (charSum D χ)
theorem correlate_expand (A D : Finset G) (x : G) :
    (Fintype.card G:ℂ) * correlate A (test D) x =
      ∑ χ : AddChar G ℂ, χ x * coeff A D χ := by
  simp only [correlate,Complex.ofReal_sum,mul_sum,test_expand,coeff,charSum_sq,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro χ _
  rw [add_sub_assoc,AddChar.map_add_eq_mul,mul_assoc]
theorem coeff_sum (A D : Finset G) :
    ∑ χ : AddChar G ℂ, ‖coeff A D χ‖ ≤
      (Fintype.card G:ℝ) * A.card * Fintype.card G := by
  rw [← charSum_energy,sum_mul]
  apply sum_le_sum
  intro χ _
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left ((charSum_le D χ).trans
    (Nat.cast_le.mpr (card_le_univ _))) (sq_nonneg _)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
-- Spectrum
def walkSum (w : Fin l → T) : G := ∑ i, (w i:G)
omit [Fintype G] [DecidableEq G] in
theorem apply_sum {ι : Type*} (s : Finset ι) (w : ι → G) (χ : AddChar G ℂ) :
    χ (∑ i ∈ s, w i) = ∏ i ∈ s, χ (w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
omit [Fintype G] [DecidableEq G] in
theorem walk_char (T : Finset G) (l : ℕ) (χ : AddChar G ℂ) :
    (∑ w : Fin l → T, χ (walkSum w)) = charSum T χ ^ l := by
  simp only [walkSum,apply_sum]
  rw [word_product (fun a : T => χ (a:G)),sum_coe_sort]
  rfl
def spec (T : Finset G) : Finset (AddChar G ℂ) :=
  univ.filter fun χ => (T.card:ℝ) ≤ 2 * ‖charSum T χ‖
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem walk_factor (hl : 64 ≤ l) {x : G}
    (hx : ∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4))
    (χ : AddChar G ℂ) :
    ‖(χ x - 1) * charSum T χ ^ l‖ ≤ Real.exp (-(l:ℝ)/4) * (T.card:ℝ)^l := by
  rw [norm_mul,norm_pow]
  by_cases h : χ ∈ spec T
  · exact mul_le_mul (hx χ h) (pow_le_pow_left₀ (norm_nonneg _) (charSum_le T χ) _)
      (by positivity) (by positivity)
  have hh : ‖charSum T χ‖ ≤ (T.card:ℝ)/2 := by
    simp only [spec,mem_filter,mem_univ,true_and,not_le] at h
    linarith
  have h₂ : ‖χ x - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [AddChar.norm_apply]; norm_num)
  apply (mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) hh l)
    (by positivity) (by positivity)).trans
  rw [div_eq_mul_inv,mul_comm _ ((2:ℝ)⁻¹),mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h' : (2:ℝ)⁻¹ ≤ Real.exp (-(1/2:ℝ)) := by
    rw [Real.exp_neg,← one_div,← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos (1/2)) (b:= (2:ℝ))
    ·
      apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (2:ℕ) ≠ 0)).mp
      rw [sq,← Real.exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
  have h₁ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  apply (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h' l)
    (by positivity) (by positivity)).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith [show (64:ℝ) ≤ l by exact_mod_cast hl]
def walkDiff (A D T : Finset G) (l : ℕ) (x : G) : ℝ :=
  ∑ w : Fin l → T, (correlate A (test D) (x+walkSum w) - correlate A (test D) (walkSum w))
theorem walk_expand (A D T : Finset G) (l : ℕ) (x : G) :
    (Fintype.card G:ℂ) * walkDiff A D T l x =
    ∑ χ : AddChar G ℂ, (χ x-1) * charSum T χ ^ l * coeff A D χ := by
  simp only [walkDiff,Complex.ofReal_sum,Complex.ofReal_sub,mul_sum,mul_sub,
    correlate_expand,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro χ _
  rw [← walk_char]
  simp only [mul_sum,sum_mul,AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro w _
  ring
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
-- SpectrumControl
set_option maxHeartbeats 1600000 in
theorem walk_bound (h : Dense A l) (hl : 64 ≤ l) {x : G}
    (hx : ∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) (D : Finset G) :
    |walkDiff A D T l x| ≤ (T.card:ℝ)^l * ((A.card:ℝ)^2 / 4) := by
  have h₀ : ‖(Fintype.card G:ℂ) * walkDiff A D T l x‖ ≤
      Real.exp (-(l:ℝ)/4) * (T.card:ℝ)^l * ((Fintype.card G:ℝ) * A.card * Fintype.card G) := by
    rw [walk_expand]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (coeff_sum A D) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro χ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (walk_factor hl hx χ) (norm_nonneg _)
  have h₁ : Real.exp (-(l:ℝ)/4) * Fintype.card G ≤ (A.card:ℝ)/4 := by
    apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
    rw [← mul_assoc, ← Real.exp_add,show -(l:ℝ)/4+l/8 = -((l:ℝ)/8) by ring, Real.exp_neg,
      inv_mul_eq_div]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith [Real.add_one_le_exp ((l:ℝ)/8),show (64:ℝ) ≤ l by exact_mod_cast hl]
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at h₀
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  linarith [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (Fintype.card G:ℝ)*A.card*(T.card:ℝ)^l by positivity)]
theorem pos_summand {ι : Type*} {S : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ S, f i) : ∃ i ∈ S, 0 < f i := by
  by_contra! h'
  exact h.not_ge (sum_nonpos h')
omit [Fintype G] in
theorem correlate_support {x : G} (h : 0 < correlate A (test (A-A)) x) :
    x ∈ 2 • A - 2 • A := by
  obtain ⟨a,ha,h⟩ := pos_summand h
  obtain ⟨b,hb,h⟩ := pos_summand h
  have hx : x + a - b ∈ A-A := by
    by_contra hn
    simp [test,hn] at h
  obtain ⟨c,hc,d,hd,e⟩ := mem_sub.mp hx
  rw [two_nsmul]
  exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
    mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a) = (c-d)+b-a by abel,e]; abel⟩
omit [Fintype G] in
theorem cancel_walk {x u : G} (h : 0 < correlate A (test (A-A)) u)
    (h' : 0 < correlate A (test (A-A)) (x+u)) :
    x ∈ 4 • A - 4 • A := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_sub.mp (correlate_support h)
  obtain ⟨c,hc,d,hd,hf⟩ := mem_sub.mp (correlate_support h')
  rw [show 4 • A = 2 • A + 2 • A by rw [← add_nsmul]]
  exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
    mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a) = (c-d)-(a-b) by abel,hf,he]; abel⟩
set_option maxHeartbeats 1600000 in
theorem Dense.spectrum (h : Dense A l) (hl : 64 ≤ l) :
    ∃ T : Finset G, (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card ∧
      ∀ x, (∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) → x ∈ 4 • A - 4 • A := by
  have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr h.nonempty)
  obtain ⟨T,hT,hw⟩ := h.walk hl (p := test (A-A)) (by intro x; unfold test; split <;> norm_num)
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right
    ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
  refine ⟨T,hT,?_⟩
  intro x hx
  by_contra he
  have h₀ := (abs_le.mp (walk_bound h hl hx (A-A))).1
  have h₁ (w : Fin l → T) :
      correlate A (test (A-A)) (x+walkSum w) - correlate A (test (A-A)) (walkSum w) ≤
        -((A.card:ℝ)^2/2) := by
    have hu := hw w
    rw [test_zero] at hu
    have hp : (A.card:ℝ)^2 ≤ correlate A (test (A-A)) (walkSum w) + (A.card:ℝ)^2/2 := hu
    have hq : correlate A (test (A-A)) (x+walkSum w) ≤ 0 :=
      le_of_not_gt fun hz => he (cancel_walk (by nlinarith) hz)
    linarith
  have h₂ := sum_le_sum (s:=univ) (fun w _ => h₁ w)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_pow] at h₂
  unfold walkDiff at h₀
  linarith [show 0 < (T.card:ℝ)^l * (A.card:ℝ)^2 by positivity]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
omit [DecidableEq G] in
-- Riesz
set_option maxHeartbeats 1600000 in
theorem eval_orth {ι : Type*} (s : Finset ι) (f : ι → AddChar G ℂ) (z : ι → ℂ)
    (hf : Set.InjOn f (↑s : Set ι)) :
    (∑ x, ‖∑ i ∈ s, z i * f i x‖^2) = (Fintype.card G:ℝ) * ∑ i ∈ s, ‖z i‖^2 := by
  have hh (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, ∑ x, z i * f i x * conj (z j * f j x)) =
        (Fintype.card G:ℂ) * (‖z i‖^2:ℝ) := by
    rw [sum_eq_single_of_mem i hi]
    · have he (x : G) : z i * f i x * conj (z i * f i x) = (↑(‖z i‖^2) : ℂ) := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,AddChar.norm_apply,mul_one]
      rw [sum_congr rfl (fun x _ => he x),sum_const,card_univ,nsmul_eq_mul]
    · intro j hj hji
      have hz : f i / f j ≠ 1 := div_ne_one.mpr fun e => hji (hf hj hi e.symm)
      have he (x : G) :
          z i * f i x * conj (z j * f j x) = (z i * conj (z j)) * (f i / f j) x := by
        rw [map_mul,AddChar.div_apply,AddChar.map_neg_eq_conj]
        ring
      rw [sum_congr rfl (fun x _ => he x),← mul_sum,AddChar.sum_eq_zero_of_ne_one hz,mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
    simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,hh i hi]
def riesz (S : Finset (AddChar G ℂ)) (z : AddChar G ℂ → ℂ) (x : G) :=
  ∏ χ ∈ S, (1 + z χ * χ x)
omit [DecidableEq G] in
theorem riesz_energy {S : Finset (AddChar G ℂ)} (z : AddChar G ℂ → ℂ)
    (hs : MulDissociated (↑S : Set (AddChar G ℂ))) :
    ∑ x, ‖riesz S z x‖^2 = (Fintype.card G:ℝ) * ∏ χ ∈ S, (1+‖z χ‖^2) := by
  have h : Set.InjOn (fun t : Finset (AddChar G ℂ) => ∏ χ ∈ t, χ) (↑S.powerset) := by
    intro x hx y hy he
    exact hs (show (↑x : Set (AddChar G ℂ)) ⊆ S from mem_powerset.mp hx)
      (show (↑y : Set (AddChar G ℂ)) ⊆ S from mem_powerset.mp hy) he
  have e := eval_orth S.powerset _ (fun t => ∏ χ ∈ t, z χ) h
  simp only [riesz,prod_one_add,prod_mul_distrib]
  simpa only [AddChar.prod_apply,norm_prod,prod_pow] using e
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
-- Tilt
def tilt (T : Finset G) (χ : AddChar G ℂ) :=
  conj (charSum T χ) / (32 * (T.card:ℂ))
omit [DecidableEq G] in
theorem tilt_norm (hT : T.Nonempty) (χ : AddChar G ℂ) : ‖tilt T χ‖ ≤ 1/32 := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  rw [tilt,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith [charSum_le T χ]
def slope (T : Finset G) (χ : AddChar G ℂ) (x : G) :=
  2 * (tilt T χ * χ x).re - 1/128
omit [DecidableEq G] in
theorem tilt_sum (hT : T.Nonempty) {χ : AddChar G ℂ} (hχ : χ ∈ spec T) :
    (T.card:ℝ)/128 ≤ ∑ x ∈ T, slope T χ x := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  have h₁ : (T.card:ℝ) ≤ 2 * ‖charSum T χ‖ := (mem_filter.mp hχ).2
  have h₂ := pow_le_pow_left₀ ht.le h₁ 2
  have h₃ : (T.card:ℝ)/128 ≤ (tilt T χ * charSum T χ).re := by
    rw [tilt,div_mul_eq_mul_div,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have h₀ : (32:ℂ)*T.card = ↑((32:ℝ)*T.card) := by push_cast; rfl
    rw [h₀,← Complex.ofReal_div,Complex.ofReal_re,le_div_iff₀ (by positivity)]
    linarith
  unfold slope
  rw [sum_sub_distrib,← mul_sum,← Complex.re_sum,← mul_sum,sum_const,nsmul_eq_mul]
  unfold charSum at h₃
  linarith
theorem tilt_exp {z : ℂ} (h : ‖z‖ ≤ 1/32) :
    Real.exp (2*z.re-1/128) ≤ ‖1+z‖^2 := by
  have hh := (Complex.abs_re_le_norm z).trans h
  let x := 2*z.re-1/128
  have h' : |x| ≤ 9/128 := by
    unfold x
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  have hs := pow_le_pow_left₀ (abs_nonneg x) h' 2
  rw [sq_abs] at hs
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h'.trans (by norm_num)))).2
  change Real.exp x ≤ _
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,
    Complex.one_im]
  unfold x at *
  nlinarith [sq_nonneg z.im]
theorem exp_sum_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : S.card * c ≤ ∑ i ∈ S, f i) :
    S.card * Real.exp c ≤ ∑ i ∈ S, Real.exp (f i) := by
  have h₀ (i : ι) : Real.exp c * ((f i - c) + 1) ≤ Real.exp (f i) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos c).le).trans_eq
    rw [← Real.exp_add,add_sub_cancel]
  apply le_trans _ (sum_le_sum fun i _ => h₀ i)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos c).le]
omit [DecidableEq G] in
theorem riesz_lower (hT : T.Nonempty) {S : Finset (AddChar G ℂ)} (hs : S ⊆ spec T) :
    T.card * Real.exp ((S.card:ℝ)/128) ≤ ∑ x ∈ T, ‖riesz S (tilt T) x‖^2 := by
  apply le_trans (b := ∑ x ∈ T, Real.exp (∑ χ ∈ S, slope T χ x))
  · apply exp_sum_lower
    rw [sum_comm]
    apply le_trans _ (sum_le_sum (s:=S) (fun χ h => tilt_sum hT (hs h)))
    rw [sum_const,nsmul_eq_mul]
    ring_nf
    exact le_rfl
  apply sum_le_sum
  intro x _
  rw [Real.exp_sum,riesz,norm_prod,← prod_pow]
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro χ _
  exact tilt_exp (by rw [norm_mul,AddChar.norm_apply,mul_one]; exact tilt_norm hT χ)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
omit [DecidableEq G] in
-- Chang
theorem dissociated_bound {S : Finset (AddChar G ℂ)} (hT : T.Nonempty) (hs : S ⊆ spec T)
    (h : MulDissociated (↑S : Set (AddChar G ℂ))) :
    T.card * Real.exp ((S.card:ℝ)/128) ≤
      Fintype.card G * Real.exp ((S.card:ℝ)/1024) := by
  apply (riesz_lower hT hs).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
  rw [riesz_energy _ h]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (Real.prod_one_add_le_exp_sum S (fun _ => sq_nonneg _)).trans
  apply Real.exp_le_exp.mpr
  apply le_trans (b := ∑ _ ∈ S, (1:ℝ)/1024)
  · exact sum_le_sum fun χ _ => (pow_le_pow_left₀ (norm_nonneg _) (tilt_norm hT χ) 2).trans_eq
      (by norm_num)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem chang (hT : (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 262144 * l^4 ∧ spec T ⊆ S.mulSpan := by
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right
    ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
  have h (S : Finset (AddChar G ℂ)) (hS : S ⊆ spec T) (hs : MulDissociated (↑S : Set (AddChar G ℂ))) :
      S.card ≤ 262144 * l^4 := by
    have ha := dissociated_bound (card_pos.mp (Nat.cast_pos.mp ht)) hS hs
    have hb := ha.trans (mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le)
    rw [mul_comm _ (T.card:ℝ),mul_assoc,← Real.exp_add] at hb
    have he := Real.exp_le_exp.mp (le_of_mul_le_mul_left hb ht)
    have hh : (S.card:ℝ) ≤ 262144 * (l:ℝ)^4 := by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
    exact_mod_cast hh
  obtain ⟨S,_,hs,hh⟩ := exists_subset_mulSpan_card_le_of_forall_mulDissociated h
  exact ⟨S,hs,hh⟩
omit [DecidableEq G] in
theorem prod_close {ι : Type*} (s : Finset ι) (f : ι → AddChar G ℂ) (x : G) :
    ‖(∏ i ∈ s, f i) x - 1‖ ≤ ∑ i ∈ s, ‖f i x - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,AddChar.mul_apply]
    let y := (∏ j ∈ s, f j) x
    have he : f i x * y - 1 = (f i x-1)*y+(y-1) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,show ‖y‖ = 1 from AddChar.norm_apply ..,mul_one]
    exact add_le_add le_rfl ih
omit [DecidableEq G] in
theorem span_close {S : Finset (AddChar G ℂ)} {χ : AddChar G ℂ} (h : χ ∈ S.mulSpan) (x : G) :
    ‖χ x - 1‖ ≤ ∑ γ ∈ S, ‖γ x - 1‖ := by
  obtain ⟨ε,hε,rfl⟩ := mem_mulSpan.mp h
  apply (prod_close S (fun i => i ^ ε i) x).trans
  apply sum_le_sum
  intro i _
  rw [AddChar.zpow_apply]
  rcases hε i with hh | hh | hh
  · rw [hh,zpow_neg_one,AddChar.inv_apply_eq_conj,← Complex.norm_conj (i x-1),map_sub,map_one]
  · rw [hh,zpow_zero,sub_self,norm_zero]
    exact norm_nonneg _
  rw [hh,zpow_one]
theorem Dense.bohr (h : Dense A l) (hl : 64 ≤ l) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 262144 * l^4 ∧
      ∀ x, (∑ χ ∈ S, ‖χ x-1‖) ≤ Real.exp (-(l:ℝ)/4) → x ∈ 4 • A - 4 • A := by
  obtain ⟨T,hT,hx⟩ := h.spectrum hl
  obtain ⟨S,hs,he⟩ := chang hT
  exact ⟨S,hs,fun x h => hx x (fun _ hχ => (span_close (he hχ) x).trans h)⟩
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
open Module
-- CharacterPhase
def args (S : Finset (AddChar G ℂ)) (x : G) : S → ℝ :=
  fun χ => Complex.arg (χ.val x)
omit [DecidableEq G] in
theorem exp_arg (χ : AddChar G ℂ) (x : G) :
    Complex.exp (↑(Complex.arg (χ x)) * Complex.I) = χ x := by
  simpa only [AddChar.norm_apply,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (χ x)
theorem arg_small {x : ℝ} (h : ‖x‖ ≤ 1) :
    (Complex.exp (x*Complex.I)).arg = x := by
  rw [Complex.arg_exp_mul_I,toIocMod_eq_self]
  rw [Real.norm_eq_abs,abs_le] at h
  constructor <;> linarith [Real.pi_gt_three]
omit [DecidableEq G] in
theorem args_phase (S : Finset (AddChar G ℂ)) : Phase (args S) := by
  constructor
  · funext χ
    simp [args]
  · intro x
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    exact fun χ => (Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le
  · intro a b h
    funext χ
    have h' := arg_small ((norm_le_pi_norm _ χ).trans h)
    simp only [Pi.add_apply,args,Complex.ofReal_add,add_mul,Complex.exp_add,exp_arg] at h'
    simp only [Pi.add_apply,args,AddChar.map_add_eq_mul]
    exact h'
  · intro a b h
    funext χ
    have h' := arg_small ((norm_le_pi_norm _ χ).trans h)
    simp only [Pi.sub_apply,args,Complex.ofReal_sub,sub_mul,Complex.exp_sub,exp_arg] at h'
    simp only [Pi.sub_apply,args,AddChar.map_sub_eq_div]
    exact h'
omit [DecidableEq G] in
theorem args_close (S : Finset (AddChar G ℂ)) (x : G) :
    (∑ χ ∈ S, ‖χ x-1‖) ≤ S.card * ‖args S x‖ := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro χ hχ
  apply le_trans _ (norm_le_pi_norm (args S x) (⟨χ,hχ⟩:S))
  have he := Complex.norm_exp_I_mul_ofReal_sub_one (Complex.arg (χ x))
  rw [mul_comm Complex.I, exp_arg] at he
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change _ ≤ |Complex.arg (χ x)|
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
open Module
-- DenseBox
private theorem costs {d L : ℝ} (hd : 1 ≤ d) (hL : L ≤ d) :
    d^2 * Real.exp (-(3*d)) ≤ Real.exp (-L/4) ∧ d * Real.exp (-(3*d)) ≤ 1 := by
  have h₀ : 0 < d := by linarith
  have h₁ : d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  constructor
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le h₁ 2) (Real.exp_pos _).le).trans
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith
set_option maxHeartbeats 1600000 in
private theorem volume_cost {r m d : ℕ} (hd : 1 ≤ d) (hr : r ≤ m) (hm : m ≤ d) :
    24^m * ((6:ℝ)^(r^2)*(1 / Real.exp (-(3*(d:ℝ))))^r) ≤ Real.exp (32 * (d:ℝ)^2) := by
  have h₁ : (24:ℝ) ≤ Real.exp 24 := by linarith [Real.add_one_le_exp 24]
  have h₂ : (6:ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  rw [Real.exp_neg,one_div,inv_inv]
  have h₃ : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply le_trans (b := Real.exp 24 ^ d * (Real.exp 5 ^ (d^2) * Real.exp (3*d)^d))
  · have h₄ : 1 ≤ Real.exp (3*(d:ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
    have hr' := hr.trans hm
    have ha := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 24) hm).trans
      (pow_le_pow_left₀ (by norm_num) h₁ d)
    have hb := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) (Nat.pow_le_pow_left hr' 2)).trans
      (pow_le_pow_left₀ (by norm_num) h₂ (d^2))
    have he := pow_le_pow_right₀ h₄ hr'
    exact mul_le_mul ha (mul_le_mul hb he (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp,Nat.cast_pow]
  nlinarith
set_option maxHeartbeats 1600000 in
theorem box_of_chars {d : ℕ} (hd : 1 ≤ d) (hl : l ≤ d) {S : Finset (AddChar G ℂ)}
    (hs : S.card ≤ d) (h : ∀ x, (∑ χ ∈ S, ‖χ x-1‖) ≤ Real.exp (-(l:ℝ)/4) → x ∈ A) :
    ∃ r ≤ d, ∃ B ⊆ A, Boxed r B ∧
      (Fintype.card G:ℝ) ≤ Real.exp (32 * (d:ℝ)^2) * B.card := by
  let f := args S
  let δ := Real.exp (-(3*(d:ℝ)))
  let X := smallBall f 1
  let r := finrank ℝ (space f X)
  have hf : Phase f := args_phase S
  have hfr : finrank ℝ (S → ℝ) = S.card := by rw [finrank_pi,Fintype.card_coe]
  have hr : r ≤ S.card := (Submodule.finrank_le (space f X)).trans_eq hfr
  have hc := costs (by exact_mod_cast hd : (1:ℝ) ≤ d) (by exact_mod_cast hl : (l:ℝ) ≤ d)
  have hp : 0 < δ := Real.exp_pos _
  have hδ : (r:ℝ)*δ ≤ 1 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hr.trans hs)) hp.le).trans hc.2
  have hX : ∀ a b, a ∈ X → b ∈ X → ‖f a - f b‖ < 1 → a-b ∈ X := by
    intro a b _ _ hab
    exact mem_filter.mpr ⟨mem_univ _, (hf.sub _ _ hab.le).symm ▸ hab.le⟩
  obtain ⟨B,hb,hB,he⟩ := hf.box_aux hp zero_lt_one le_rfl
    (fun _ hx => (mem_filter.mp hx).2) hX r rfl hδ
  refine ⟨r,hr.trans hs,B,?_,hb,?_⟩
  · intro b hbb
    apply h
    apply (args_close S b).trans
    apply le_trans _ hc.1
    rw [sq,mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hs) ((hB b hbb).2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr.trans hs)) hp.le))
      (norm_nonneg _) (Nat.cast_nonneg _)
  have h₀ := hf.first
  rw [hfr] at h₀
  apply h₀.trans
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (24:ℝ)^S.card)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (volume_cost hd hr hs) (Nat.cast_nonneg _)
theorem Dense.progression (h : Dense A l) (hl : 64 ≤ l) :
    ∃ r ≤ 262144 * l^4, ∃ B ⊆ 4 • A - 4 • A, Boxed r B ∧
      (Fintype.card G:ℝ) ≤ Real.exp (32 * (262144 * (l:ℝ)^4)^2) * B.card := by
  obtain ⟨S,hs,he⟩ := h.bohr hl
  have hd : l ≤ 262144*l^4 :=
    (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) l).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hp : 1 ≤ 262144*l^4 := by omega
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using box_of_chars hp hd hs he
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
-- Avoid
set_option maxHeartbeats 1600000 in
theorem avoid_one_choice {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hm : Fintype.card ι < m)
    (P : ι → (ι → Fin m) → Prop)
    (h : ∀ i v w, P i v → P i w → (∀ j, j ≠ i → v j = w j) → v i = w i) :
    ∃ w, ∀ i, ¬P i w := by
  have hm' : 0 < m := by omega
  have : NeZero m := ⟨hm'.ne'⟩
  let W := (univ : Finset (ι → Fin m))
  let E := fun i => W.filter (P i)
  have he (i) : (E i).card * m ≤ W.card := by
    have hh : (E i).card * (univ : Finset (Fin m)).card ≤ W.card := by
      rw [← card_product]
      apply card_le_card_of_injOn (fun p => Function.update p.1 i p.2)
      · exact fun _ _ => mem_univ _
      rintro ⟨v,a⟩ hv ⟨w,b⟩ hw e
      have hx : ∀ j, j ≠ i → v j = w j := by
        intro j hj
        simpa only [Function.update_of_ne hj] using congrFun e j
      refine Prod.ext (funext fun j => ?_) ?_
      · by_cases hj : j = i
        · subst j
          exact h i v w (mem_filter.mp (mem_product.mp hv).1).2
            (mem_filter.mp (mem_product.mp hw).1).2 hx
        exact hx j hj
      simpa using congrFun e i
    simpa using hh
  by_contra! hh
  have hS : W ⊆ univ.biUnion E := by
    intro w hw
    obtain ⟨i,hi⟩ := hh w
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw,hi⟩⟩
  have h₁ := Nat.mul_le_mul_right m ((card_le_card hS).trans card_biUnion_le)
  rw [sum_mul] at h₁
  have h₂ := h₁.trans (sum_le_sum (fun i _ => he i))
  rw [sum_const,smul_eq_mul,card_univ,mul_comm] at h₂
  exact (Nat.mul_lt_mul_of_pos_right hm (card_pos.mpr (show W.Nonempty from univ_nonempty))).not_ge h₂
theorem avoid_scalar {x : ℝ} {i j : Fin m} {a b : ℤ} (hm : 3*m ≤ M)
    (ha : |x + (i.val:ℝ)*3 - (M:ℝ)*a| ≤ 1)
    (hb : |x + (j.val:ℝ)*3 - (M:ℝ)*b| ≤ 1) : i = j := by
  have h₁ : (i.val:ℤ)*3 - j.val*3 - (M:ℤ)*(a-b) ≤ 2 := by
    suffices (i.val:ℝ)*3 - j.val*3 - (M:ℝ)*((a:ℝ)-(b:ℝ)) ≤ 2 by exact_mod_cast this
    linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]
  have h₂ : (j.val:ℤ)*3 - i.val*3 + (M:ℤ)*(a-b) ≤ 2 := by
    suffices (j.val:ℝ)*3 - i.val*3 + (M:ℝ)*((a:ℝ)-(b:ℝ)) ≤ 2 by exact_mod_cast this
    linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]
  apply Fin.ext
  rcases lt_trichotomy a b with h|rfl|h
  · have h' := mul_le_mul_of_nonneg_left (show a-b ≤ -1 by omega) (Int.ofNat_nonneg M)
    omega
  · simp only [sub_self,mul_zero] at h₁ h₂
    omega
  · have h' := mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega) (Int.ofNat_nonneg M)
    omega
def Detects (G : Type*) [AddCommGroup G] : Prop :=
  ∀ x : G, x ≠ 0 → ∃ f : G →+ ℝ, f x = 3
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem Detects.avoid (hg : Detects G) (D : Finset G)
    (hm : 3*(D.card+1) ≤ M) :
    ∃ u : G →+ ℝ, ∀ x ∈ D, x ≠ 0 → ∀ a : ℤ, 1 < |u x - M * (a:ℝ)| := by
  choose! F hF using hg
  let U := fun w : D → Fin (D.card+1) => fun x => ∑ i : D, ((w i).val:ℝ) * F i x
  let P := fun i : D => fun w => (i:G) ≠ 0 ∧ ∃ a : ℤ, |U w i - M * (a:ℝ)| ≤ 1
  have h : ∀ i v w, P i v → P i w → (∀ j, j ≠ i → v j = w j) → v i = w i := by
    intro i v w hv hw he
    obtain ⟨hn,a,ha⟩ := hv
    obtain ⟨_,b,hb⟩ := hw
    unfold U at ha hb
    rw [← sum_erase_add _ _ (mem_univ i), hF _ hn] at ha hb
    have hs : (∑ j ∈ univ.erase i, ((v j).val:ℝ) * F j i) =
        ∑ j ∈ univ.erase i, ((w j).val:ℝ) * F j i :=
      sum_congr rfl fun j hj => by rw [he j (mem_erase.mp hj).1]
    rw [hs] at ha
    exact avoid_scalar hm ha hb
  obtain ⟨w,hw⟩ := avoid_one_choice (by simp : Fintype.card D < D.card+1) P h
  have hadd : ∀ a b, U w (a+b) = U w a + U w b := by
    intro a b
    simp only [U,map_add,mul_add,sum_add_distrib]
  refine ⟨AddMonoidHom.mk' _ hadd,?_⟩
  intro x hx hn a
  exact lt_of_not_ge fun h => hw ⟨x,hx⟩ ⟨hn,a,h⟩
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
-- Rounding
def bucket (x : ℝ) : Fin 64 :=
  ⟨⌊64*Int.fract x⌋₊,(Nat.floor_lt (by positivity)).mpr
    (by have := Int.fract_lt_one x; push_cast; linarith)⟩
theorem bucket_error {x : ℝ} {i : Fin 64} (hi : bucket x = i) :
    |64*(x-⌊x⌋) - i.val| ≤ 1 := by
  subst i
  change |64 * Int.fract x - (⌊64*Int.fract x⌋₊:ℝ)| ≤ 1
  have ht : 0 ≤ 64 * Int.fract x := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
  linarith [Nat.lt_floor_add_one (64*Int.fract x)]
theorem round_fiber (A : Finset G) (u : G →+ ℝ) (M : ℕ) :
    ∃ C : Finset (G × ZMod M), C.image Prod.fst ⊆ A ∧
      A.card ≤ (C.image Prod.fst).card * 64 ∧
      ∃ y : ℝ, ∀ z ∈ C, ∃ k : ℤ, (k:ZMod M) = z.2 ∧
        |64*(u z.1-k)-y| ≤ 1 := by
  classical
  obtain ⟨i,hi⟩ := large_fiber A (fun x => bucket (u x))
  let B := A.filter (fun x => bucket (u x) = i)
  let C := B.image (fun x => (x,(⌊u x⌋:ZMod M)))
  have he : C.image Prod.fst = B := by simp [C,image_image,Function.comp_def]
  refine ⟨C,he ▸ ?_,?_,i.val,?_⟩
  · exact filter_subset _ _
  · rw [he]
    simpa [B] using hi
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨⌊u x⌋,rfl,bucket_error (mem_filter.mp hx).2⟩
theorem round_sum {C : Finset (G × ZMod M)} {u : G →+ ℝ} {y : ℝ}
    (h : ∀ z ∈ C, ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
    (n : ℕ) (z : G × ZMod M) (hz : z ∈ n • C) :
    ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-n*y| ≤ n := by
  induction n generalizing z with
  | zero =>
    rw [zero_smul,Finset.mem_zero] at hz
    subst z
    exact ⟨0, by simp⟩
  | succ n ih =>
    rw [succ_nsmul] at hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨k,hk,he⟩ := ih _ ha
    obtain ⟨l,hl,hf⟩ := h _ hb
    refine ⟨k+l,by simp [hk,hl],?_⟩
    rw [Prod.fst_add,map_add,Int.cast_add,Nat.cast_succ,abs_le]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]
theorem round_test {C : Finset (G × ZMod M)} {u : G →+ ℝ} {y : ℝ}
    (h : ∀ z ∈ C, ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
    (z : G × ZMod M) (hz : z ∈ 12 • C - 12 • C) :
    ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |u z.1-k| < 1 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
  obtain ⟨k,hk,he⟩ := round_sum h 12 _ ha
  obtain ⟨l,hl,hf⟩ := round_sum h 12 _ hb
  refine ⟨k-l,by simp [hk,hl],?_⟩
  push_cast at he hf
  rw [Prod.fst_sub,map_sub,Int.cast_sub,abs_lt]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
-- Graph
theorem diff_sum (A B : Finset G) (n : ℕ) : n • (A-B) = n • A - n • B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,ih,succ_nsmul,succ_nsmul]
    ext x
    constructor
    · intro hx
      obtain ⟨_,ha₀,_,hb₀,rfl⟩ := mem_add.mp hx
      obtain ⟨a,ha,b,hb',rfl⟩ := mem_sub.mp ha₀
      obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp hb₀
      exact mem_sub.mpr ⟨_,add_mem_add ha hc,_,add_mem_add hb' hd, by abel⟩
    intro hx
    obtain ⟨_,ha₀,_,hb₀,rfl⟩ := mem_sub.mp hx
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_add.mp ha₀
    obtain ⟨b,hb,d,hd,rfl⟩ := mem_add.mp hb₀
    exact mem_add.mpr ⟨_,sub_mem_sub ha hb,_,sub_mem_sub hc hd, by abel⟩
theorem image_diff (f : G →+ H) (A : Finset G) : (A-A).image f = A.image f - A.image f := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,ha₀,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ha₀
    rw [map_sub]
    exact sub_mem_sub (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  intro hx
  obtain ⟨_,ha₀,_,hb₀,rfl⟩ := mem_sub.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ha₀
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hb₀
  exact mem_image.mpr ⟨_,sub_mem_sub ha hb,map_sub f _ _⟩
theorem zero_diff (ha : A.Nonempty) : 0 ∈ A-A := by
  obtain ⟨a,ha⟩ := ha
  simpa using sub_mem_sub ha ha
theorem diff_comb {a b c : G} (ha : a ∈ n • (A-A)) (hb : b ∈ m • (A-A))
    (hc : c ∈ M • (A-A)) : a+b-c ∈ (n+m+M) • (A-A) := by
  rw [add_nsmul,add_nsmul,sub_eq_add_neg (a+b)]
  refine add_mem_add (add_mem_add ha hb) ?_
  rw [diff_sum] at hc ⊢
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hc
  rw [neg_sub]
  exact sub_mem_sub hy hx
set_option maxHeartbeats 1600000 in
theorem Detects.round_graph (hg : Detects G) (A : Finset G)
    (hm : 3*((12 • (A-A)).card+1) ≤ M) :
    ∃ C : Finset (G × ZMod M), C.image Prod.fst ⊆ A ∧
      A.card ≤ (C.image Prod.fst).card * 64 ∧
      ∀ z ∈ 12 • (C-C), z.1 = 0 ↔ z.2 = 0 := by
  obtain ⟨u,hu⟩ := hg.avoid _ hm
  obtain ⟨C,hc,hs,y,hy⟩ := round_fiber A u M
  refine ⟨C,hc,hs,?_⟩
  intro z hz
  have hz₁ : z.1 ∈ 12 • (A-A) := by
    have h₁ := mem_image_of_mem (AddMonoidHom.fst G (ZMod M)) hz
    rw [image_nsmul,image_diff] at h₁
    exact nsmul_subset_nsmul_left (sub_subset_sub hc hc) h₁
  rw [diff_sum] at hz
  obtain ⟨k,hk,he⟩ := round_test hy z hz
  constructor
  · intro e
    rw [e,map_zero,zero_sub,abs_neg] at he
    have hh : |k| < (1:ℤ) := by exact_mod_cast he
    have hk' : k = 0 := by have := abs_lt.mp hh; omega
    rw [← hk,hk',Int.cast_zero]
  intro e
  rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
  obtain ⟨a,rfl⟩ := hk
  push_cast at he
  by_contra hn
  exact he.asymm (hu _ hz₁ hn a)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
-- Model
structure PartialAdd (f : G → H) (A : Finset G) : Prop where
  zero : f 0 = 0
  inj : Set.InjOn f A
  add : ∀ a ∈ A, ∀ b ∈ A, a+b ∈ A → f (a+b) = f a + f b
theorem PartialAdd.mono {f : G → H} {B : Finset G} (h : PartialAdd f A)
    (hb : B ⊆ A) : PartialAdd f B :=
  ⟨h.zero,h.inj.mono (show (B:Set G) ⊆ A from hb),
    fun a ha b hb' hab => h.add a (hb ha) b (hb hb') (hb hab)⟩
theorem graph_projection {R : Finset (G × H)} (h₀ : 0 ∈ R)
    (h : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 + b.1 = c.1 ↔ a.2 + b.2 = c.2) :
    ∃ f : H → G, PartialAdd f (R.image Prod.snd) ∧ (R.image Prod.snd).image f ⊆ R.image Prod.fst := by
  have hs : ∀ y ∈ R.image Prod.snd, ∃ x, (x,y) ∈ R := by
    intro y hy
    obtain ⟨⟨x,z⟩,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx⟩
  choose! f hf using hs
  have hz : (0:H) ∈ R.image Prod.snd := mem_image_of_mem _ h₀
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · have he : f 0 + 0 = 0 := (h _ (hf _ hz) _ h₀ _ h₀).mpr (add_zero _)
    simpa using he
  · intro x hx y hy e
    have he : x+0 = y := (h _ (hf _ hx) _ h₀ _ (hf _ hy)).mp ((add_zero _).trans e)
    simpa using he
  · intro a ha b hb hab
    exact ((h _ (hf _ ha) _ (hf _ hb) _ (hf _ hab)).mpr rfl).symm
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem _ (hf _ hx)
set_option maxHeartbeats 1600000 in
theorem Detects.model (hg : Detects G) (ha : A.Nonempty)
    (hm : 3*((12 • (A-A)).card+1) ≤ M) :
    ∃ B : Finset (ZMod M), A.card ≤ B.card * 64 ∧
      ∃ f : ZMod M → G, PartialAdd f (4 • B - 4 • B) ∧
        (4 • B - 4 • B).image f ⊆ 4 • A - 4 • A := by
  obtain ⟨C,hc,hs,hk⟩ := hg.round_graph A hm
  have hn : C.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro e
    rw [e] at hs
    simp at hs
    exact ha.ne_empty hs
  let R := 4 • (C-C)
  have hz : (0:G × ZMod M) ∈ R := by simpa [R] using nsmul_mem_nsmul (n:=4) (zero_diff hn)
  have hr : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 + b.1 = c.1 ↔ a.2 + b.2 = c.2 := by
    intro a ha b hb c hc
    simpa only [Prod.fst_sub,Prod.fst_add,Prod.snd_sub,Prod.snd_add,sub_eq_zero] using
      hk _ (diff_comb ha hb hc)
  obtain ⟨f,hf,he⟩ := graph_projection hz hr
  let B := C.image Prod.snd
  have hb : R.image Prod.snd = 4 • B - 4 • B := by
    change R.image (AddMonoidHom.snd G (ZMod M)) = _
    unfold R
    rw [image_nsmul,image_diff,diff_sum]
    rfl
  have ha' : R.image Prod.fst ⊆ 4 • A - 4 • A := by
    change (4 • (C-C)).image (AddMonoidHom.fst G (ZMod M)) ⊆ _
    rw [image_nsmul,image_diff,diff_sum]
    exact sub_subset_sub (nsmul_subset_nsmul_left hc) (nsmul_subset_nsmul_left hc)
  rw [hb] at hf he
  refine ⟨B,?_,f,hf,he.trans ha'⟩
  have hinj : Set.InjOn Prod.snd (C : Set (G × ZMod M)) := by
    intro x hx y hy e
    have hv : x-y ∈ 12 • (C-C) := by
      apply nsmul_subset_nsmul_right (zero_diff hn) (show 1 ≤ 12 by decide)
      rw [one_smul]
      exact sub_mem_sub hx hy
    have hv' := (hk _ hv).mpr (sub_eq_zero.mpr e)
    exact Prod.ext (sub_eq_zero.mp hv') e
  exact hs.trans (Nat.mul_le_mul_right _ (card_image_le.trans_eq (card_image_iff.mpr hinj).symm))
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
variable {f : G → H} {v : G}
-- Transfer
theorem subset_extend (A : Finset G) (v : G) (m : ℕ) : A ⊆ extend A v m :=
  fun b hb => mem_extend.mpr ⟨0,by simp [interval],b,hb,by simp⟩
theorem PartialAdd.nat (h : PartialAdd f A) (hn : ∀ i : ℕ, i ≤ n → i • v ∈ A) :
    f (n • v) = n • f v := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    have hv : v ∈ A := by simpa using hn 1 (by omega)
    rw [succ_nsmul,h.add _ (hn _ (by omega)) _ hv,ih (fun i hi => hn _ (by omega)),succ_nsmul]
    simpa [← succ_nsmul] using hn (n+1) le_rfl
theorem PartialAdd.int (h : PartialAdd f A) {i : ℤ} (hi : i ∈ interval m)
    (hv : ∀ j ∈ interval m, j • v ∈ A) : f (i • v) = i • f v := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg i
  · rw [natCast_zsmul,natCast_zsmul]
    apply h.nat
    intro j hj
    rw [← natCast_zsmul]
    apply hv
    simp only [interval,mem_Icc] at hi ⊢
    omega
  have hz : (0:G) ∈ A := by simpa using hv 0 (by simp [interval])
  have hi' : ∀ j : ℕ, j ≤ n → j • v ∈ A := by
    intro j hj
    rw [← natCast_zsmul]
    apply hv
    simp only [interval,mem_Icc] at hi ⊢
    omega
  have hm := hv _ hi
  rw [neg_smul,natCast_zsmul] at hm
  rw [neg_smul,neg_smul,natCast_zsmul,natCast_zsmul,← h.nat hi']
  apply eq_neg_of_add_eq_zero_left
  rw [← h.add _ hm _ (hi' _ le_rfl) (by simpa),neg_add_cancel,h.zero]
theorem PartialAdd.extend_image (h : PartialAdd f (extend A v m)) (ha : 0 ∈ A) :
    (extend A v m).image f = extend (A.image f) (f v) m := by
  have hv : ∀ j ∈ interval m, j • v ∈ extend A v m :=
    fun j hj => mem_extend.mpr ⟨j,hj,0,ha,add_zero _⟩
  have he (i) (hi : i ∈ interval m) (a) (hx : a ∈ A) :
      f (i • v + a) = i • f v + f a := by
    rw [h.add _ (hv _ hi) _ (subset_extend _ _ _ hx)
      (mem_extend.mpr ⟨i,hi,a,hx,rfl⟩),h.int hi hv]
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_extend.mp hz
    exact mem_extend.mpr ⟨i,hi,f a,mem_image_of_mem _ ha,(he i hi a ha).symm⟩
  intro hx
  obtain ⟨i,hi,b,hb,rfl⟩ := mem_extend.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨_,mem_extend.mpr ⟨i,hi,a,ha,rfl⟩,he i hi a ha⟩
theorem Boxed.transport (hb : Boxed n A) (hf : PartialAdd f A) :
    Boxed n (A.image f) := by
  induction hb with
  | @base B hz h =>
    refine .base (by simpa [hf.zero] using mem_image_of_mem f hz) ?_
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨x-y,h x hx y hy,eq_sub_iff_add_eq.mpr ?_⟩
    rw [← hf.add _ (h x hx y hy) _ hy (by simpa),sub_add_cancel]
  | @step k B v m h he ih =>
    have hm := hf.mono (subset_extend _ _ _)
    rw [hf.extend_image h.zero_mem]
    refine .step _ _ (ih hm) ?_
    rw [← hf.extend_image h.zero_mem,card_image_iff.mpr hf.inj,card_image_iff.mpr hm.inj,he]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
open Real
-- Sanders
structure Small (A : Finset G) (k : ℕ) : Prop where
  pos : 0 < k
  nonempty : A.Nonempty
  diff : ((A-A).card:ℝ) ≤ exp k * A.card
variable {k : ℕ}
theorem Small.growth (h : Small A k) (m n : ℕ) :
    ((m • A - n • A).card:ℝ) ≤ exp (((m:ℝ)+n)*k) * A.card := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr h.nonempty
  have hh := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A m n)
  push_cast at hh
  apply hh.trans
  rw [← Nat.cast_add,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ ha).mpr h.diff) _) ha.le
set_option maxHeartbeats 1600000 in
theorem Small.model (h : Small A k) (hg : Detects G) :
    ∃ M : ℕ, ∃ _ : NeZero M, ∃ B : Finset (ZMod M), Dense B (512*k) ∧
      A.card ≤ B.card * 64 ∧ ∃ f : ZMod M → G, PartialAdd f (4 • B - 4 • B) ∧
        (4 • B - 4 • B).image f ⊆ 4 • A - 4 • A := by
  let D := 12 • (A-A)
  let M := 3*(D.card+1)
  have hM : NeZero M := ⟨by unfold M; omega⟩
  obtain ⟨B,hb,hf⟩ := hg.model h.nonempty (le_refl M)
  refine ⟨M,hM,B,?_,hb,hf⟩
  have hd : (D.card:ℝ) ≤ exp (24*k) * A.card := by
    simpa only [D,diff_sum,Nat.cast_ofNat,show (12:ℝ)+12 = 24 by norm_num]
      using h.growth 12 12
  have hh : (1:ℝ) ≤ D.card := by
    exact_mod_cast card_pos.mpr (show D.Nonempty from (h.nonempty.sub h.nonempty).nsmul)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.pos
  have hc : (384:ℝ) ≤ exp (40*k) := by
    have he : (41:ℝ) ≤ exp (20*k) * 2 := by linarith [add_one_le_exp (20*k)]
    rw [show 40*(k:ℝ) = 20*k + 20*k by ring,Real.exp_add]
    nlinarith
  unfold Dense
  rw [ZMod.card]
  calc
    (M:ℝ) ≤ 6 * D.card := by unfold M; push_cast; linarith
    _ ≤ 6 * (exp (24*k) * (B.card*64)) := by
      gcongr
      exact hd.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (exp_pos _).le)
    _ = 384 * exp (24*k) * B.card := by ring
    _ ≤ exp (40*k) * exp (24*k) * B.card := by gcongr
    _ = exp (((512*k:ℕ):ℝ)/8) * B.card := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
def rankBound (k : ℕ) : ℕ := 262144 * (512*k)^4
def loss (k : ℕ) : ℝ := 64 * (rankBound k:ℝ)^2
theorem rankBound_ge (k : ℕ) : k ≤ rankBound k := by
  unfold rankBound
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 512)).trans
    ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide)))
set_option maxHeartbeats 1600000 in
theorem Small.progression (h : Small A k) (hg : Detects G) :
    ∃ r ≤ rankBound k, ∃ U ⊆ 4 • A - 4 • A, Boxed r U ∧
      (A.card:ℝ) ≤ exp (loss k) * U.card := by
  obtain ⟨M,i,B,hd,hb,f,hf,he⟩ := h.model hg
  have hp := h.pos
  obtain ⟨r,hr,T,ht,hT,hc⟩ := hd.progression (by omega)
  have h₁ := hf.mono ht
  refine ⟨r,hr,T.image f,(image_mono f ht).trans he,hT.transport h₁,?_⟩
  rw [card_image_iff.mpr h₁.inj]
  have h₂ : (A.card:ℝ) ≤ (Fintype.card (ZMod M):ℝ)*64 := by
    exact_mod_cast hb.trans (Nat.mul_le_mul_right _ (card_le_univ B))
  have h₃ : (64:ℝ) ≤ exp (32 * (rankBound k:ℝ)^2) := by
    have ht : (1:ℝ) ≤ rankBound k := by exact_mod_cast hp.trans_le (rankBound_ge k)
    rw [show 32*(rankBound k:ℝ)^2 = 16*(rankBound k:ℝ)^2 + 16*(rankBound k:ℝ)^2 by ring,
      Real.exp_add]
    have hu := add_one_le_exp (16 * (rankBound k:ℝ)^2)
    have : 8 ≤ exp (16 * (rankBound k:ℝ)^2) := by nlinarith
    nlinarith
  apply h₂.trans
  apply (mul_le_mul hc h₃ (by norm_num) (by positivity)).trans
  rw [mul_right_comm,← Real.exp_add]
  unfold loss rankBound
  push_cast
  ring_nf
  exact le_rfl
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
open Real
variable {k : ℕ}
omit [DecidableEq G] in
-- LongSide
theorem Detects.of_hom (h : ∀ x : G, x ≠ 0 → ∃ f : G →+ ℝ, f x ≠ 0) :
    Detects G := by
  intro x hx
  obtain ⟨f,hf⟩ := h x hx
  refine ⟨(3 / f x) • f,?_⟩
  rw [AddMonoidHom.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hf]
theorem Detects.singleton (hg : Detects G) (hz : 0 ∈ A)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a-b ∈ A) : A = {0} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hz)
  intro x hx
  apply mem_singleton.mpr
  by_contra he
  obtain ⟨f,hf⟩ := hg _ he
  obtain ⟨y,hy,hm⟩ := exists_max_image A f ⟨0,hz⟩
  have hl := hm _ (hs _ hy _ (hs _ hz _ hx))
  rw [map_sub,map_sub,map_zero,hf] at hl
  linarith
theorem Small.cover (hg : Detects G) (h : Small A k) :
    ∃ r ≤ rankBound k, ∃ U ⊆ 4 • A - 4 • A, Boxed r U ∧
      (A.card:ℝ) ≤ exp (loss k) * U.card ∧
      ∃ F ⊆ A, (F.card:ℝ) ≤ exp (9*k + loss k) ∧ A ⊆ F + (U-U) := by
  obtain ⟨r,hr,U,hu,hU,hc⟩ := h.progression hg
  refine ⟨r,hr,U,hu,hU,hc,ruzsa_covering_add ⟨0,hU.zero_mem⟩ ?_⟩
  have hs : A + U ⊆ 5 • A - 4 • A := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨c,hc',d,hd,rfl⟩ := mem_sub.mp (hu hb)
    rw [← add_sub_assoc]
    apply sub_mem_sub _ hd
    rw [show 5 = 4+1 by decide, succ_nsmul,add_comm]
    exact add_mem_add ha hc'
  have hv : ((5 • A - 4 • A).card:ℝ) ≤ exp (9*k) * A.card := by
    simpa only [Nat.cast_ofNat,show (5:ℝ)+4 = 9 by norm_num] using h.growth 5 4
  rw [Real.exp_add,mul_assoc]
  exact ((Nat.cast_le.mpr (card_le_card hs)).trans hv).trans (mul_le_mul_of_nonneg_left hc (exp_pos _).le)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
-- UniformPlaces
def Rate (f : ℝ → ℝ) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
theorem grows (ha : 0 < a) (t : ℝ) :
    ∀ᶠ x in atTop, t ≤ exp (a*x) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
set_option maxHeartbeats 1600000 in
theorem Rate.lt (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x < exp (b*x) := by
  obtain ⟨c,ha,hc⟩ := exists_between hb
  filter_upwards [h c ha, eventually_gt_atTop 0] with x hx hx'
  exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
set_option maxHeartbeats 1600000 in
theorem Rate.le (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x ≤ exp (b*x) := (h.lt hb).mono fun _ h => h.le
set_option maxHeartbeats 1600000 in
theorem Rate.const (t : ℝ) : Rate (fun _ => t) 0 := fun _ h => grows h |t|
set_option maxHeartbeats 1600000 in
theorem Rate.self : Rate (fun x => x) 0 := by
  intro b hb
  filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg hx', show b*x = b/2*x + b/2*x by ring,exp_add]
  have ht : b/2*x ≤ exp (b/2*x) := by linarith [add_one_le_exp (b/2*x)]
  exact le_trans (le_of_eq (show x = 2/b*(b/2*x) by field_simp))
    (mul_le_mul hx ht (by positivity) (exp_pos _).le)
set_option maxHeartbeats 1600000 in
theorem Rate.power (a : ℝ) : Rate (fun x => exp (a*x)) a := by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)
set_option maxHeartbeats 1600000 in
theorem Rate.mul (h : Rate f a) (k : Rate g b) : Rate (fun x => f x * g x) (a+b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
  rw [abs_mul,show c*x = u*x+(c-u)*x by ring,exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le
set_option maxHeartbeats 1600000 in
theorem Rate.div (h : Rate f a) (b : ℝ) : Rate (fun x => f x / exp (b*x)) (a-b) := by
  simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
set_option maxHeartbeats 1600000 in
theorem Rate.pow (h : Rate f a) (n : ℕ) : Rate (fun x => f x ^ n) (n*a) := by
  induction n with
  | zero => simpa using Rate.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ,add_mul,one_mul] using ih.mul h
set_option maxHeartbeats 1600000 in
theorem Rate.add (h : Rate f a) (k : Rate g b) : Rate (fun x => f x + g x) (max a b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between hc
  filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
    grows (sub_pos.mpr hv) 2] with x hx hy hz
  calc
    _ ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ exp (u*x) + exp (u*x) := add_le_add hx hy
    _ ≤ exp (c*x) := by
      rw [← two_mul,show c*x = (c-u)*x+u*x by ring,exp_add]
      exact mul_le_mul_of_nonneg_right hz (exp_pos _).le
set_option maxHeartbeats 1600000 in
theorem Rate.mono (h : Rate f a) (hb : a ≤ b) : Rate f b :=
  fun c hc => h c (hb.trans_lt hc)
set_option maxHeartbeats 1600000 in
theorem Rate.ceil (h : Rate f 0) : Rate (fun x => (⌈f x⌉₊ : ℝ)) 0 := by
  intro c hc
  filter_upwards [h c hc, (Rate.const 2 |>.mul h).le (b := c) (by simpa),
    grows hc 2] with x hx hy hz
  rw [abs_of_nonneg (by positivity)]
  by_cases hf : f x ≤ 0
  · simp [Nat.ceil_eq_zero.mpr hf,(exp_pos _).le]
  · linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
set_option maxHeartbeats 1600000 in
theorem Rate.small (h : Rate f a) (ha : a < 0) (ht : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ b := by
  obtain ⟨c,ha,hc⟩ := exists_between ha
  filter_upwards [h.le ha,grows (neg_pos.mpr hc) b⁻¹] with x hx hy
  rw [neg_mul,exp_neg, inv_le_inv₀ ht (exp_pos _)] at hy
  exact hx.trans hy
set_option maxHeartbeats 1600000 in
theorem Rate.subpower (h : Rate f a) (hb : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ exp (exp (b*x)) := by
  filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b := b) (by simpa)]
    with x hx hy
  exact hx.trans (exp_le_exp.mpr hy)
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
open NumberField
variable {P U : Finset ℂ} {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
def big (δ x : ℝ) := exp (exp (δ*x))
end Erdos89.Growth
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {x y p t z : ℂ} {C H R J N X Y K : ℝ} {k m n r : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {β : ι → ℂ} {M : ι → ℕ}
-- FractionalModel
theorem detects : Detects ℂ := by
  apply Detects.of_hom
  intro x hx
  by_cases h : x.re = 0
  · exact ⟨Complex.imAddGroupHom,fun he => hx (Complex.ext h he)⟩
  · exact ⟨Complex.reAddGroupHom,h⟩
def sides (M : ι → ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun i => interval (M i)
def form (β : ι → ℂ) (u : ι → ℤ) : ℂ := ∑ i, (u i : ℂ) * β i
@[simp] theorem mem_sides {u : ι → ℤ} : u ∈ sides M ↔ ∀ i, u i ∈ interval (M i) :=
  Fintype.mem_piFinset
theorem card_sides (M : ι → ℕ) : (sides M).card = ∏ i, (2*M i+1) := by
  simp [sides,Fintype.card_piFinset]
theorem form_sub (β : ι → ℂ) (u v : ι → ℤ) :
    form β (u-v) = form β u - form β v := by
  simp [form,sub_mul,sum_sub_distrib]
structure Proper (B : Finset ℂ) (β : ι → ℂ) (M : ι → ℕ) : Prop where
  positive : ∀ i, 0 < M i
  image : (sides M).image (form β) = B
  size : (sides M).card = B.card
theorem Proper.base :
    Proper {0} (fun _ : Fin 0 => (0:ℂ)) (fun _ => 0) := by
  refine ⟨fun i => Fin.elim0 i,?_,?_⟩
  · ext x
    simp [form,eq_comm]
  · simp [card_sides]
set_option maxHeartbeats 1600000 in
theorem Proper.step {β : Fin r → ℂ} {M : Fin r → ℕ} (h : Proper B β M) (v : ℂ)
    (hm : 0 < m) (he : (extend B v m).card = (2*m+1)*B.card) :
    Proper (extend B v m) (Fin.cons (α := fun _ => ℂ) v β)
      (Fin.cons (α := fun _ => ℕ) m M) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hm
    | succ i => simpa using h.positive i
  · rw [← h.image]
    ext x
    simp only [mem_image,mem_extend,form,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rw [mem_sides] at hu
      exact ⟨u 0,hu 0,_,⟨fun i => u i.succ,mem_sides.mpr fun i =>
        by simpa using hu i.succ,rfl⟩,by simp [zsmul_eq_mul]⟩
    · rintro ⟨j,hj,_,⟨u,hu,rfl⟩,rfl⟩
      refine ⟨Fin.cons (α := fun _ => ℤ) j u,mem_sides.mpr ?_,by simp [zsmul_eq_mul]⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hj
      | succ i => simpa using mem_sides.mp hu i
  · rw [card_sides,Fin.prod_univ_succ,he,← h.size,card_sides]
    simp
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {x y p t z : ℂ} {C H R J N X Y K : ℝ} {k m n r : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {β : ι → ℂ} {M : ι → ℕ}
theorem unpack (h : Boxed k B) :
    ∃ r ≤ k, ∃ (β : Fin r → ℂ) (M : Fin r → ℕ), Proper B β M := by
  induction h with
  | base h₀ hB =>
    rw [detects.singleton h₀ hB]
    exact ⟨0,le_rfl,_,_,Proper.base⟩
  | @step k B v m hB he ih =>
    obtain ⟨r,hr,β,M,h⟩ := ih
    by_cases hm : m = 0
    · have h' := subset_extend B v m
      have : B = extend B v m := eq_of_subset_of_card_le h' (by rw [he,hm];simp)
      rw [← this]
      exact ⟨r,by omega,β,M,h⟩
    · exact ⟨r+1,by omega,_,_,h.step v (Nat.pos_of_ne_zero hm) he⟩
structure Chart (P : Finset ℂ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  β : ι → ℂ
  M : ι → ℕ
  U : Finset ℂ
  A : Finset ℂ
  proper : Proper U β M
  inside : U ⊆ 4 • P - 4 • P
  offsets : A ⊆ P
  label : ℂ → ℂ
  coeff : ℂ → ι → ℤ
  mem : ∀ p ∈ P, label p ∈ A
  bound : ∀ p ∈ P, ∀ i, |(coeff p i:ℝ)| ≤ 2 * M i
  value : ∀ p ∈ P, p = label p + form β (coeff p)
theorem chart (hp : Proper U β M) (hi : U ⊆ 4 • P - 4 • P)
    (ha : A ⊆ P) (hc : P ⊆ A + (U - U)) :
    ∃ a : Chart P ι, a.U = U ∧ a.A = A := by
  have h (p : ℂ) (h : p ∈ P) : ∃ (x : ℂ) (u : ι → ℤ),
      x ∈ A ∧ (∀ i, |(u i:ℝ)| ≤ 2 * M i) ∧ p = x + form β u := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (hc h)
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_sub.mp hy
    rw [← hp.image] at hv hw
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
    refine ⟨x,v-w,hx,?_,by rw [form_sub]⟩
    intro i
    rw [Pi.sub_apply,Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith [interval_abs (mem_sides.mp hv' i),interval_abs (mem_sides.mp hw' i)])
  choose! x u hx hu he using h
  exact ⟨⟨β,M,U,A,hp,hi,ha,x,u,hx,hu,he⟩,rfl,rfl⟩
theorem proper_cover (h : Additive.Small P k) :
    ∃ r ≤ rankBound k, ∃ a : Chart P (Fin r), (P.card:ℝ) ≤ exp (Additive.loss k)*a.U.card ∧
      (a.A.card:ℝ) ≤ exp (9*k+Additive.loss k) := by
  obtain ⟨m,hm,U,hU,hp,hs,A,ha,hb,hc⟩ := h.cover detects
  obtain ⟨r,hr,β,M,h⟩ := unpack hp
  obtain ⟨a,h₁,h₂⟩ := chart h hU ha hc
  exact ⟨r,hr.trans hm,a,h₁.symm ▸ hs,h₂.symm ▸ hb⟩
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {x y p t z : ℂ} {C H R J N X Y K : ℝ} {k m n r : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
-- HeightPass
def spreadIndex (b x : ℝ) := ⌈exp (b*x)+2⌉₊
theorem spread_pos (b x : ℝ) : 0 < spreadIndex b x := Nat.ceil_pos.mpr (by positivity)
theorem spread_large (b x : ℝ) : 2*big b x ≤ exp (spreadIndex b x) := by
  rw [big,mul_comm]
  exact (mul_le_mul_of_nonneg_left (show 2 ≤ exp 2 by linarith [add_one_le_exp 2])
    (exp_pos _).le).trans ((exp_add ..).symm.le.trans (exp_le_exp.mpr (Nat.le_ceil _)))
set_option maxHeartbeats 1600000 in
theorem spread_rate (hb : 0 < b) : Rate (fun x => (spreadIndex b x:ℝ)) b := by
  intro c hc
  have hx : ∀ᶠ x in atTop, exp (b*x)+2+1 ≤ exp (c*x) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals simp [hc,hb.trans hc]
  filter_upwards [hx] with x hx
  rw [abs_of_nonneg (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans hx
set_option maxHeartbeats 1600000 in
theorem rank_rate (hb : 0 < b) :
    Rate (fun x => (rankBound (spreadIndex b x):ℝ)) (4*b) := by
  unfold rankBound
  push_cast
  apply Rate.mono
  · exact (Rate.const _).mul (((Rate.const _).mul (spread_rate hb)).pow 4)
  simp
set_option maxHeartbeats 1600000 in
theorem loss_rate (hb : 0 < b) :
    Rate (fun x => 9*spreadIndex b x + Additive.loss (spreadIndex b x)) (8*b) := by
  unfold Additive.loss
  apply Rate.mono
  · exact ((Rate.const _).mul (spread_rate hb)).add ((Rate.const _).mul ((rank_rate hb).pow 2))
  push_cast
  exact max_le (by linarith) (by linarith)
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {x y p t z : ℂ} {C H R J N X Y K : ℝ} {k m n r : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
theorem spread_small (h : 0 < P.card) (hn : n ≤ 2*P.card)
    (hp : ((P-P).card:ℝ) ≤ n * big b W₀) :
    Additive.Small P (spreadIndex b W₀) := by
  refine ⟨spread_pos .., card_pos.mp h,hp.trans ?_⟩
  have ht : (n:ℝ) ≤ 2*P.card := by exact_mod_cast hn
  calc
    _ ≤ 2 * P.card * big b W₀ := mul_le_mul_of_nonneg_right ht (exp_pos _).le
    _ = 2 * big b W₀ * P.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (spread_large ..) (by positivity)
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {x y p t z : ℂ} {C H R J N X Y K : ℝ} {k m n r : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
-- WideField
structure Layout (P : Finset ℂ) (Y : ℝ) where
  k : ℕ
  r : ℕ
  chart : Chart P (Fin r)
  small : Additive.Small P k
  doubling : (k:ℝ) ≤ Y
  rank : (r:ℝ) ≤ Y
  cover : (chart.A.card:ℝ) ≤ exp Y
  size : (P.card:ℝ) ≤ exp Y * chart.U.card
  upper : (chart.U.card:ℝ) ≤ exp Y * P.card
theorem layout (h : Additive.Small P k) (hs : 9*k+Additive.loss k ≤ Y)
    (hr : (rankBound k:ℝ) ≤ Y) : Nonempty (Layout P Y) := by
  obtain ⟨r,hr',a,ht,ha⟩ := proper_cover h
  have hh : 0 ≤ Additive.loss k := by unfold Additive.loss; positivity
  refine ⟨k,r,a,h,by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)],
    (Nat.cast_le.mpr hr').trans hr,ha.trans (exp_le_exp.mpr hs),
    ht.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith
      [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])) (by positivity)),?_⟩
  refine (Nat.cast_le.mpr (card_le_card a.inside)).trans ((h.growth 4 4).trans ?_)
  gcongr
  push_cast
  linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors
namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox
open Erdos89.Progress Growth
variable {P Q V : Finset ℂ} {t d : ℝ}
-- BoxImprovement
def innerScale (t : ℝ) := (1/10000)*t
theorem layout_bound :
    ∀ᶠ t : ℝ in atTop, ∀ (V : Finset ℂ) (n : ℕ), 0 < V.card → n ≤ 2*V.card →
      ((V-V).card:ℝ) ≤ n*big 0.00000000001 t →
      Nonempty (Layout V (exp (0.00001 * innerScale t))) := by
  have hb : (0:ℝ) < 0.00000000001 := by norm_num
  filter_upwards [(loss_rate hb).le (b:=0.000000001) (by norm_num),
    (rank_rate hb).le (b:=0.000000001) (by norm_num)] with t hs hr V n hv hn hd
  rw [innerScale,← mul_assoc,show (0.00001:ℝ)*(1/10000) = 0.000000001 by norm_num]
  exact layout (spread_small hv hn hd) hs hr
end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
end
end
open Filter Finset Real NumberField EuclideanGeometry NumberField.hermiteTheorem
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

open Erdos89.Progress Erdos89.Growth Erdos89.Rotation.Signal.Wide.Terminal.Rebox

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1.H1 := by
  filter_upwards [layout_bound] with t ht P n hp hn hd
  obtain ⟨a⟩ := ht P n hp hn hd
  have he : (0.00001:ℝ)*innerScale t = 0.000000001*t := by
    unfold innerScale
    ring
  refine ⟨a.k,a.r,a.chart.β,a.chart.M,a.chart.U,a.chart.A,
    a.chart.label,a.chart.coeff,a.small.pos,a.small.nonempty,a.small.diff,?_,?_,
    a.chart.proper.positive,a.chart.proper.image,a.chart.proper.size,
    a.chart.inside,a.chart.offsets,a.chart.mem,a.chart.bound,a.chart.value,?_,?_,?_⟩
  · simpa only [he] using a.doubling
  · simpa only [he] using a.rank
  · simpa only [he] using a.cover
  · simpa only [he] using a.size
  · simpa only [he] using a.upper
