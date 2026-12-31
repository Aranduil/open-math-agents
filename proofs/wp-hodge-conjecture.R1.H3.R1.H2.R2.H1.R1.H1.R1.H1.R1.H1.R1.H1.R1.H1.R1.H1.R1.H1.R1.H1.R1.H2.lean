import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Root problem by @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413572
/-!
Cover the parameter ball of radius r/(8C) by sets indexed by the net
centres inside the corresponding open half-radius ball. For each index,
inverse control bounds the diameter of the parameter samples over it.
Using Lebesgue volume costs exactly the real dimension of the domain.
-/

open Metric MeasureTheory
namespace OneCover

private lemma volume_bound {k N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (T : Finset (Fin N)) (y : Fin N → Fin k → ℂ)
    (cov : ball (0 : Fin k → ℂ) a ⊆ ⋃ j ∈ T, ball (y j) b) :
    a^(2*k) ≤ T.card * b^(2*k) := by
  let μ : Measure (Fin k → ℂ) := volume
  have rank : Module.finrank ℝ (Fin k → ℂ) = 2*k := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, Nat.mul_comm]
  have scale (x : Fin k → ℂ) {r : ℝ} (hr : 0 < r) :
      μ.real (ball x r) = r^(2*k) * μ.real (ball 0 1) := by
    simp only [Measure.real, μ.addHaar_ball_of_pos x hr, rank, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have h : μ.real (ball 0 a) ≤ ∑ j ∈ T, μ.real (ball (y j) b) :=
    (measureReal_mono cov (by have hs := T.finite_toSet; finiteness)).trans (measureReal_biUnion_finset_le T _)
  have hpos : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  refine le_of_mul_le_mul_right ?_ hpos
  simpa only [scale _ ha, scale _ hb, Finset.sum_const, nsmul_eq_mul, mul_assoc] using h

private lemma local_count {k N : ℕ} {t C r : ℝ} (ht : 0 < t) (hC : 1 ≤ C)
    (tr : t ≤ r) (r1 : r ≤ 1)
    (q : Finset (Fin k → ℂ)) (h0 : 0 ∈ q)
    (net : ∀ u : Fin k → ℂ, ‖u‖ ≤ 1 → ∃ v ∈ q, dist u v < t)
    (x : Fin N → Fin N → ℝ) (T : Finset (Fin N))
    (cov : ∀ i, ∃ j ∈ T, dist (x i) (x j) ≤ t/8)
    (i : Fin N) (φ : (Fin k → ℂ) → Fin N) (e : φ 0 = i)
    (up : ∀ u ∈ q, dist (x i) (x (φ u)) ≤ C * ‖u‖ + t)
    (lo : ∀ u ∈ q, ∀ v ∈ q, ‖u-v‖ ≤ C * dist (x (φ u)) (x (φ v)) + t) :
    r^(2*k) ≤ (24*C^2)^(2*k) *
      ((T.filter fun j => dist (x i) (x j) < r/2).card * t^(2*k)) := by
  classical
  have rp := ht.trans_le tr
  have cp : 0 < C := by linarith
  let S := T.filter fun j => dist (x i) (x j) < r/2
  let W := fun j => ∃ v ∈ q, dist (x (φ v)) (x j) ≤ t/8
  let y := fun j => if h : W j then h.choose else 0
  have cover : ball (0 : Fin k → ℂ) (r/(8*C)) ⊆ ⋃ j ∈ S, ball (y j) (3*C*t) := by
    intro u hu
    rw [mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)] at hu
    have hu1 : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
    obtain ⟨v,hv,duv,mid⟩ : ∃ v ∈ q, dist u v < t ∧ dist (x i) (x (φ v)) < 3*r/8 := by
      by_cases small : ‖u‖ < t
      · exact ⟨0,h0,by simpa using small,by rw [e,dist_self]; positivity⟩
      obtain ⟨v,hv,h⟩ := net u hu1
      have hl : ‖v‖ ≤ 2*‖u‖ := by
        have ht' := dist_triangle_left v 0 u
        rw [dist_zero_right, dist_zero_right] at ht'
        linarith
      refine ⟨v,hv,h,(up v hv).trans_lt ?_⟩
      nlinarith [norm_nonneg u]
    obtain ⟨j,hj,dj⟩ := cov (φ v)
    have hx : j ∈ S := Finset.mem_filter.mpr ⟨hj,by
      linarith [dist_triangle (x i) (x (φ v)) (x j)]⟩
    refine Set.mem_iUnion₂.mpr ⟨j,hx,mem_ball.mpr ?_⟩
    have w : W j := ⟨v,hv,dj⟩
    have hrep : y j ∈ q ∧ dist (x (φ (y j))) (x j) ≤ t/8 := by
      simp only [y, w, ↓reduceDIte]
      exact w.choose_spec
    have d : dist (x (φ v)) (x (φ (y j))) ≤ t/4 := by
      linarith [dist_triangle_right (x (φ v)) (x (φ (y j))) (x j),hrep.2]
    have dd := lo v hv (y j) hrep.1
    rw [← dist_eq_norm] at dd
    refine (dist_triangle u v (y j)).trans_lt ?_
    nlinarith
  have h := volume_bound (by positivity) (by positivity) S y cover
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  change (S.card : ℝ) * (3*C*t)^(2*k) * (8*C)^(2*k) =
    (24*C^2)^(2*k) * (S.card * t^(2*k))
  rw [mul_assoc, ← mul_pow, show (3*C*t)*(8*C) = (24*C^2)*t by ring, mul_pow (24*C^2)]
  ring

end OneCover

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro k t C ht hC D
  obtain ⟨Q,hQ,fin,c⟩ := (isCompact_closedBall (0 : D) 1).finite_cover_balls ht
  let q := insert 0 fin.toFinset
  have net : ∀ u : D, ‖u‖ ≤ 1 → ∃ v ∈ q, dist u v < t := by
    intro u hu
    obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp (c (show u ∈ closedBall (0 : D) 1 by
      simpa [mem_closedBall] using hu))
    exact ⟨v,Finset.mem_insert_of_mem (fin.mem_toFinset.mpr hv),mem_ball.mp h⟩
  refine ⟨q,?_,?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact mem_ball_self (by norm_num)
    · exact closedBall_subset_ball (by norm_num : (1:ℝ) < 6) (hQ (fin.mem_toFinset.mp hu'))
  intro N x T cov chart S r good sep
  let U := fun i => T.filter fun j => dist (x i) (x j) < r i / 2
  have dis : (S : Set (Fin N)).PairwiseDisjoint U := by
    intro i hi j hj ij
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    have d := dist_triangle_right (x i) (x j) (x a)
    have d' := sep j hj i hi (Ne.symm ij)
    rw [dist_comm] at d'
    linarith [(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,sep i hi j hj ij]
  have count : (∑ i ∈ S, ((U i).card : ℝ)) ≤ T.card := by
    have incl : S.biUnion U ⊆ T := by
      intro j hj
      obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp h).1
    have d := Finset.card_le_card incl
    rw [Finset.card_biUnion dis] at d
    exact_mod_cast d
  calc
    _ ≤ ∑ i ∈ S, (24*C^2)^(2*k) * ((U i).card * t^(2*k)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      obtain ⟨φ,e,up,lo⟩ := chart i
      exact OneCover.local_count ht hC (good i hi).1 (good i hi).2 q
        (Finset.mem_insert_self _ _) net x T cov i φ e up lo
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      gcongr
