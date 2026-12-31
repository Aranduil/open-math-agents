import OMAStatements.S_mo_453086
import Mathlib
open Finset

open scoped BigOperators
open OMA.S_mo_453086

private theorem optimum {X : Type*} [Fintype X] [MetricSpace X] {a b : X → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (sa : ∑ x, a x = 1) (sb : ∑ x, b x = 1) :
    ∃ p : Plan X, Couples a b p ∧ ∀ q : Plan X, Couples a b q → Cost p ≤ Cost q := by
  let s : Set (Plan X) := {p | Couples a b p}
  have nn : s.Nonempty := by
    refine ⟨fun x y => a x * b y, ?_⟩
    exact ⟨fun x y => mul_nonneg (ha x) (hb y), fun x => by rw [← mul_sum, sb, mul_one],
      fun y => by rw [← sum_mul, sa, one_mul]⟩
  have ev (x y : X) : Continuous (fun p : Plan X => p x y) :=
    (continuous_apply y).comp (continuous_apply x)
  have closed : IsClosed s := by
    have hs : s = (⋂ x : X, ⋂ y : X, {p : Plan X | 0 ≤ p x y}) ∩
        (⋂ x : X, {p : Plan X | ∑ y, p x y = a x}) ∩
        (⋂ y : X, {p : Plan X | ∑ x, p x y = b y}) := by
      ext p
      simp only [s, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Couples]
      tauto
    rw [hs]
    exact ((isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le continuous_const (ev x y)).inter
      (isClosed_iInter fun x => isClosed_eq (continuous_finsetSum _ fun y _ => ev x y) continuous_const)).inter
      (isClosed_iInter fun y => isClosed_eq (continuous_finsetSum _ fun x _ => ev x y) continuous_const)
  have bound : s ⊆ Set.Icc (0 : Plan X) 1 := by
    intro p hp
    change Couples a b p at hp
    constructor
    · exact hp.1
    · intro x y
      change p x y ≤ 1
      calc
        p x y ≤ ∑ z, p x z := single_le_sum (fun z _ => hp.1 x z) (mem_univ y)
        _ = a x := hp.2.1 x
        _ ≤ ∑ z, a z := single_le_sum (fun z _ => ha z) (mem_univ x)
        _ = 1 := sa
  have cont : Continuous (Cost : Plan X → ℝ) := by
    unfold Cost
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => (ev x y).mul continuous_const
  exact (isCompact_Icc.of_isClosed_subset closed bound).exists_isMinOn nn cont.continuousOn

private theorem glued {X : Type*} [Fintype X] [MetricSpace X] {a b c : X → ℝ} {p q : Plan X}
    (hp : Couples a b p) (hq : Couples b c q) :
    ∃ r : Plan X, Couples a c r ∧ Cost r ≤ Cost p + Cost q := by
  classical
  have hb (y : X) : 0 ≤ b y := by rw [← hq.2.1 y]; exact sum_nonneg fun z _ => hq.1 y z
  let t (x y z : X) := p x y * q y z / b y
  have ht (x y z : X) : 0 ≤ t x y z := div_nonneg (mul_nonneg (hp.1 x y) (hq.1 y z)) (hb y)
  have left (x y : X) : ∑ z, t x y z = p x y := by
    simp only [t]
    rw [← sum_div, ← mul_sum, hq.2.1]
    by_cases h : b y = 0
    · have h' := (sum_eq_zero_iff_of_nonneg (fun i _ => hp.1 i y)).1 ((hp.2.2 y).trans h) x (mem_univ x)
      simp [h, h']
    · exact mul_div_cancel_right₀ _ h
  have right (y z : X) : ∑ x, t x y z = q y z := by
    simp only [t]
    rw [← sum_div, ← sum_mul, hp.2.2, mul_comm]
    by_cases h : b y = 0
    · have h' := (sum_eq_zero_iff_of_nonneg (fun i _ => hq.1 y i)).1 ((hq.2.1 y).trans h) z (mem_univ z)
      simp [h, h']
    · exact mul_div_cancel_right₀ _ h
  refine ⟨fun x z => ∑ y, t x y z, ⟨fun x z => sum_nonneg fun y _ => ht x y z, ?_, ?_⟩, ?_⟩
  · intro x
    rw [sum_comm]
    simp_rw [left]
    exact hp.2.1 x
  · intro z
    rw [sum_comm]
    simp_rw [right]
    exact hq.2.2 z
  · unfold Cost
    simp_rw [sum_mul]
    calc
      (∑ x, ∑ z, ∑ y, t x y z * dist x z) ≤
          ∑ x, ∑ z, ∑ y, (t x y z * dist x y + t x y z * dist y z) := by
        gcongr with x _ z _ y _
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (dist_triangle x y z) (ht x y z)
      _ = _ := by
        simp only [sum_add_distrib]
        congr 1
        · apply sum_congr rfl
          intro x _
          rw [sum_comm]
          simp_rw [← sum_mul, left]
        · calc
            (∑ x, ∑ z, ∑ y, t x y z * dist y z) =
                ∑ z, ∑ x, ∑ y, t x y z * dist y z := sum_comm
            _ = ∑ z, ∑ y, q y z * dist y z := by
              apply sum_congr rfl
              intro z _
              rw [sum_comm]
              simp_rw [← sum_mul, right]
            _ = ∑ y, ∑ z, q y z * dist y z := sum_comm

private theorem nonnegCost {X : Type*} [Fintype X] [MetricSpace X] {a b : X → ℝ} {p : Plan X}
    (h : Couples a b p) : 0 ≤ Cost p :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (h.1 x y) dist_nonneg

theorem OMA.solution : type_of% @OMA.S_mo_453086.main := by
  classical
  intro R C _ _ _
  have ex (M N : Heatmap R C) := optimum (a := mass M) (b := mass N)
    (fun x => M.property.1 x.1 x.2) (fun x => N.property.1 x.1 x.2) M.property.2 N.property.2
  choose p hp hm using ex
  refine ⟨fun M N => Cost (p M N), fun M N => ⟨p M N, hp M N, rfl, hm M N⟩,
    fun M N => nonnegCost (hp M N), ?_, ?_, ?_⟩
  · intro M N
    constructor
    · intro hzero
      have off (x y : R × C) (hne : x ≠ y) : p M N x y = 0 := by
        have nn (i j : R × C) : 0 ≤ p M N i j * dist i j := mul_nonneg ((hp M N).1 i j) dist_nonneg
        have hrow := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nn i j)).1 hzero x (mem_univ x)
        have hentry := (sum_eq_zero_iff_of_nonneg (fun j _ => nn x j)).1 hrow y (mem_univ y)
        exact (mul_eq_zero.1 hentry).resolve_right (ne_of_gt (dist_pos.2 hne))
      apply Subtype.ext
      funext i j
      change mass M (i,j) = mass N (i,j)
      rw [← (hp M N).2.1 (i,j), ← (hp M N).2.2 (i,j)]
      rw [sum_eq_single (i,j) (fun y _ hy => off _ _ (Ne.symm hy)) (by simp),
        sum_eq_single (i,j) (fun x _ hx => off _ _ hx) (by simp)]
    · rintro rfl
      let q : Plan (R × C) := fun x y => if x = y then mass M x else 0
      have hq : Couples (mass M) (mass M) q := by
        refine ⟨?_, ?_, ?_⟩
        · intro x y
          unfold q
          split_ifs
          · exact M.property.1 x.1 x.2
          · exact le_rfl
        · intro x
          simp [q]
        · intro y
          simp [q]
      have z : Cost q = 0 := by
        unfold Cost
        have h (x y : R × C) : q x y * dist x y = 0 := by
          by_cases e : x = y <;> simp [q, e]
        simp [h]
      exact le_antisymm (z ▸ hm M M q hq) (nonnegCost (hp M M))
  · have le (M N : Heatmap R C) : Cost (p M N) ≤ Cost (p N M) := by
      let q : Plan (R × C) := fun x y => p N M y x
      have hq : Couples (mass M) (mass N) q :=
        ⟨fun x y => (hp N M).1 y x, (hp N M).2.2, (hp N M).2.1⟩
      have eq : Cost q = Cost (p N M) := by
        unfold Cost
        rw [sum_comm]
        simp only [q]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        rw [dist_comm]
      exact eq ▸ hm M N q hq
    intro M N
    exact le_antisymm (le M N) (le N M)
  · intro L M N
    obtain ⟨r, hr, hcost⟩ := glued (hp L M) (hp M N)
    exact (hm L N r hr).trans hcost
