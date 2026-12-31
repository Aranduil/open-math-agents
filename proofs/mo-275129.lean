import OMAStatements.S_mo_275129
import Mathlib

-- Source: https://mathoverflow.net/questions/275129
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bba5b7f985d6708feea2d1193de6992aede58fdc/proofs/mo-275129.lean
-- Prefix sums recover each endpoint value, so differences give the weights of half-open cells.
open Finset OMA.S_mo_275129

private lemma weights (s : Finset ℝ) (f : ℝ → ℝ) : ∃ w : ℝ → ℝ, ∀ t ∈ s,
    (∑ x ∈ s, if x ≤ t then w x else 0) = f t := by
  classical
  induction s using induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨w,hw⟩ := ih
    let v (x : ℝ) := if x = a then f a - ∑ z ∈ s, w z else w x
    refine ⟨v, fun t ht => ?_⟩
    rw [sum_insert (fun h => lt_irrefl a (ha a h)),
      sum_congr rfl (fun x hx => show (if x ≤ t then v x else 0) =
        (if x ≤ t then w x else 0) by simp only [v, if_neg (ha x hx).ne])]
    rcases mem_insert.mp ht with rfl | ht
    · have hs : (∑ x ∈ s, if x ≤ t then w x else 0) = ∑ x ∈ s, w x :=
        sum_congr rfl fun x hx => if_pos (ha x hx).le
      simp [v, hs]
    · simpa [not_le.mpr (ha t ht)] using hw t ht

private lemma intervalWeights (s : Finset ℝ) (f : ℝ →ₗ[ℚ] ℝ) : ∃ w : ℝ → ℝ,
    ∀ l ∈ s, ∀ r ∈ s, l ≤ r → f (r-l) = ∑ x ∈ s, if l < x ∧ x ≤ r then w x else 0 := by
  obtain ⟨w,h⟩ := weights s f
  refine ⟨w, fun l hl r hr hle => ?_⟩
  rw [map_sub, ← h r hr, ← h l hl, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_275129.main := by
  intro R S h hs a b
  classical
  let D := R ∪ S
  let X := D.image Rect.l ∪ D.image Rect.r
  let Y := D.image Rect.b ∪ D.image Rect.t
  have invariant (f g : ℝ →ₗ[ℚ] ℝ) :
      (∑ c ∈ R, f (c.r-c.l) * g (c.t-c.b)) = ∑ c ∈ S, f (c.r-c.l) * g (c.t-c.b) := by
    obtain ⟨w,hw⟩ := intervalWeights X f
    obtain ⟨v,hv⟩ := intervalWeights Y g
    have key (T : Finset Rect) (ht : T ⊆ D) :
        (∑ c ∈ T, f (c.r-c.l) * g (c.t-c.b)) = ∑ x ∈ X, ∑ y ∈ Y, (cover T x y : ℝ) * (w x * v y) := by
      calc
        _ = ∑ c ∈ T, (∑ x ∈ X, if c.l < x ∧ x ≤ c.r then w x else 0) *
            (∑ y ∈ Y, if c.b < y ∧ y ≤ c.t then v y else 0) := by
          refine sum_congr rfl fun c hc => ?_
          rw [hw c.l ?_ c.r ?_ c.lr.le, hv c.b ?_ c.t ?_ c.bt.le]
          all_goals
            first
            | exact mem_union_left _ (mem_image_of_mem _ (ht hc))
            | exact mem_union_right _ (mem_image_of_mem _ (ht hc))
        _ = _ := by
          -- Interchange the sums so each endpoint pair contributes once per covering rectangle.
          simp_rw [sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          calc
            _ = ∑ c ∈ T, if c.contains x y then w x * v y else 0 := by
              refine sum_congr rfl fun c _ => ?_
              unfold Rect.contains
              split_ifs <;> simp_all
            _ = _ := by rw [← sum_filter]; simp [cover]
    rw [key R subset_union_left, key S subset_union_right]
    simp_rw [h]
  rw [sum_sub_distrib, invariant a b, invariant b a, ← sum_sub_distrib]
  exact sum_eq_zero fun c hc => by rw [hs c hc, mul_comm, sub_self]
