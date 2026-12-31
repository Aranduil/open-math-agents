import OMAReductions.R_wp_danzer_set_R2

-- Credit: @qixingyiguan
-- Dyadic assembly of independent finite piercing sets.

namespace OMA.R_wp_danzer_set_R2_H1_R1

open MeasureTheory Set

/-- Localization. A possible construction contracts toward a farthest
point by a factor of one quarter. Scale zero includes the entire core. -/
def H1 : Prop :=
  ∀ d : ℕ, d % 2 = 0 → 2 ≤ d → ∃ ε : ℝ, 0 < ε ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
      ∃ (j : ℕ) (L : Set (EuclideanSpace ℝ (Fin d))),
        L ⊆ K ∧ Convex ℝ L ∧ IsCompact L ∧ ENNReal.ofReal ε ≤ volume L ∧
        L ⊆ Metric.closedBall 0 (4 * 2 ^ j) ∧
        ∀ x ∈ L, j = 0 ∨ x ∉ Metric.ball 0 (2 ^ j)

/-- A single-window piercing estimate. Only the constant is uniform
over scales. No distribution constraints inside a window are imposed. -/
def H2 : Prop :=
  ∀ d : ℕ, d % 2 = 0 → 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ j : ℕ, ∃ A : Set (EuclideanSpace ℝ (Fin d)), A.Finite ∧
      (A.ncard : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ d ∧
      ∀ L : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ L → IsCompact L →
        ENNReal.ofReal ε ≤ volume L → L ⊆ Metric.closedBall 0 (4 * 2 ^ j) →
        (A ∩ L).Nonempty

theorem main : H1 → H2 → OMA.R_wp_danzer_set_R2.H1 := by
  intro localize nets d parity hd
  obtain ⟨ε,hε,loc⟩ := localize d parity hd
  obtain ⟨C,hC,windows⟩ := nets d parity hd ε hε
  choose A fin size pierce using windows
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := {x | ∃ j : ℕ, x ∈ A j ∧ (j = 0 ∨ x ∉ Metric.ball 0 (2 ^ j))}
  refine ⟨S, ?_, 2 * C, ?_⟩
  · intro K cv cp vol
    obtain ⟨j,L,sub,cl,pl,vl,wl,keep⟩ := loc K cv cp vol
    obtain ⟨x,hx,hl⟩ := pierce j L cl pl vl wl
    exact ⟨x,⟨j,hx,keep x hl⟩,sub hl⟩
  let U := fun n : ℕ => {x : E | ∃ j ≤ n, x ∈ A j}
  have bound (n : ℕ) : (U n).Finite ∧ ((U n).ncard : ℝ) ≤ 2 * C * ((2 : ℝ)^n)^d := by
    induction n with
    | zero =>
      have eq : U 0 = A 0 := by ext x; simp [U]
      rw [eq]
      exact ⟨fin 0, (size 0).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
    | succ n ih =>
      have sub : U (n+1) ⊆ U n ∪ A (n+1) := by
        rintro x ⟨j,hj,hx⟩
        rcases Nat.eq_or_lt_of_le hj with h|h
        · exact Or.inr (h ▸ hx)
        · exact Or.inl ⟨j,Nat.le_of_lt_succ h,hx⟩
      have f := ih.1.union (fin (n+1))
      have step : 2 * C * ((2 : ℝ)^n)^d ≤ C * ((2 : ℝ)^(n+1))^d := by
        rw [pow_succ, mul_pow]
        calc
          _ = C * ((2 : ℝ)^n)^d * 2 := by ring
          _ ≤ C * ((2 : ℝ)^n)^d * 2^d := mul_le_mul_of_nonneg_left
            (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
          _ = _ := mul_assoc _ _ _
      refine ⟨f.subset sub, ?_⟩
      calc
        _ ≤ ((U n).ncard : ℝ) + ((A (n+1)).ncard : ℝ) := by
          exact_mod_cast (ncard_le_ncard sub f).trans (ncard_union_le _ _)
        _ ≤ C * ((2 : ℝ)^(n+1))^d + C * ((2 : ℝ)^(n+1))^d :=
          add_le_add (ih.2.trans step) (size (n+1))
        _ = _ := by ring
  intro r hr
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near hr (show (1 : ℝ) < 2 by norm_num)
  have sub : S ∩ Metric.ball 0 r ⊆ U n := by
    rintro x ⟨⟨j,hj,keep⟩,hx⟩
    refine ⟨j,?_,hj⟩
    by_contra h
    have hnj : n+1 ≤ j := by omega
    have le : r ≤ (2 : ℝ)^j := hi.le.trans (pow_le_pow_right₀ (by norm_num) hnj)
    exact (keep.resolve_left (by omega)) (Metric.ball_subset_ball le hx)
  obtain ⟨fn,bn⟩ := bound n
  refine ⟨fn.subset sub, ?_⟩
  exact (Nat.cast_le.mpr (ncard_le_ncard sub fn)).trans
    (bn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo d) (by positivity)))

end OMA.R_wp_danzer_set_R2_H1_R1
