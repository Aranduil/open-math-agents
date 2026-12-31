import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2

/-! The endpoint comparison follows from the one-sided growth bounds
in the imported R1.H3.R2 reduction. Only two consecutive steps are needed. -/
open OMA.S_arxiv_2604_14639 OMA.R_arxiv_2604_14639_R1_H3_R2 Finset

namespace TwoSteps

lemma damp (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (hu' : u ≤ 1) (l : ℕ) :
    1+((1+a)^l-1)*u^l ≤ (1+a*u)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, pow_succ u, pow_succ (1+a*u)]
    have h : 1 ≤ (1+a)^l := one_le_pow₀ (by linarith)
    linarith only [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+a*u),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (pow_nonneg hu l)) (sub_nonneg.mpr hu'),
      mul_nonneg (mul_nonneg ha hu) (sub_nonneg.mpr (pow_le_one₀ (n:=l) hu hu'))]

lemma growth (a u N P Q : ℝ) (l : ℕ) (ha : 0 ≤ a) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hp : 0 ≤ P) (fall : P ≤ (1+a)^l*N)
    (step : Q-P ≤ ((1+a)*u)^l*(P-N)) : Q ≤ (1+a*u)^l*P := by
  rw [mul_pow] at step
  linarith only [step, mul_le_mul_of_nonneg_left fall (pow_nonneg hu l),
    mul_le_mul_of_nonneg_right (damp a u ha hu hu' l) hp]

end TwoSteps

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro l a m r hl ha _ _ tie
  by_cases hi : (r+1)*(a+1)+a*r ≤ a*m
  · exact (ascent l a m r hl (by omega) hi).le
  let D (k : ℕ) := ∑ i ∈ range (k+1), ((k.choose i:ℝ)*(a:ℝ)^i)^l
  let N (k : ℕ) := ∑ i ∈ range (k+1), ((m.choose i:ℝ)*(a:ℝ)^i)^l
  let u := (r:ℝ)/(r+2)
  have ha0 : (0:ℝ) < a := by positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have dp (k) : 0 < D k := tail_D_pos a ha0 l k
  have np (k) : 0 ≤ N k := by dsimp [N]; positivity
  change N r/D r = N (r+2)/D (r+2) at tie
  change N r/D r ≤ N (r+1)/D (r+1)
  by_contra! h
  have fall : N (r+1) ≤ (1+(a:ℝ))^l*N r := by
    have e := (div_lt_div_iff₀ (dp _) (dp _)).mp h
    have v : D (r+1) ≤ (1+(a:ℝ))^l*D r := D_step a ha0 l r hl
    apply le_of_mul_le_mul_right _ (dp r)
    linarith only [e,mul_le_mul_of_nonneg_left v (np r)]
  have step : N (r+2)-N (r+1) ≤ ((1+(a:ℝ))*u)^l*(N (r+1)-N r) := by
    have b : (m-(r+1))*a ≤ (1+a)*r := by
      rw [Nat.mul_comm, Nat.mul_sub]
      apply Nat.sub_le_iff_le_add.mpr
      nlinarith
    have b' : ((m-(r+1):ℕ):ℝ)*a ≤ (1+(a:ℝ))*r := by exact_mod_cast b
    have t : (m.choose (r+2):ℝ)*(a:ℝ)^(r+2) ≤
        (1+(a:ℝ))*u*((m.choose (r+1):ℝ)*(a:ℝ)^(r+1)) := by
      have c : (m.choose (r+2):ℝ)*((r:ℝ)+2) =
          (m.choose (r+1):ℝ)*((m-(r+1):ℕ):ℝ) := by
        rw [show (r:ℝ)+2=r+1+1 by ring]
        exact_mod_cast Nat.choose_succ_right_eq m (r+1)
      dsimp [u]
      rw [pow_succ (a:ℝ) (r+1), ← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right b' (by positivity :
        0 ≤ (m.choose (r+1):ℝ)*(a:ℝ)^(r+1)), congrArg (fun z => z*(a:ℝ)^(r+1)*a) c]
    dsimp [N]
    rw [sum_range_succ _ (r+2),add_sub_cancel_left,sum_range_succ _ (r+1),add_sub_cancel_left,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) t l
  have up := TwoSteps.growth a u (N r) (N (r+1)) (N (r+2)) l ha0.le hu hu' (np _) fall step
  have b : (1+(a:ℝ)*u)*((r:ℝ)+3) ≤ (1+a)*((r:ℝ)+2) := by
    dsimp [u]
    have a2 : (2:ℝ) ≤ a := by exact_mod_cast ha
    field_simp
    nlinarith
  have cmp := pow_le_pow_left₀ (by positivity) b l
  rw [mul_pow] at cmp
  have d : ((1+(a:ℝ))*((r:ℝ)+2))^l*D (r+1) ≤ ((r:ℝ)+3)^l*D (r+2) := by
    have p := tail_D_lower a ha0 l (r+1)
    push_cast at p
    rw [show (r:ℝ)+1+1=r+2 by ring,show (r:ℝ)+1+2=r+3 by ring] at p
    exact p
  have y : (1+(a:ℝ)*u)^l*D (r+1) ≤ D (r+2) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((r:ℝ)+3)^l)
    linarith only [d,mul_le_mul_of_nonneg_right cmp (dp (r+1)).le]
  rw [tie] at h
  have e := (div_lt_div_iff₀ (dp _) (dp _)).mp h
  linarith only [e,mul_le_mul_of_nonneg_right up (dp (r+1)).le,mul_le_mul_of_nonneg_left y (np (r+1))]
