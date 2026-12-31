import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Source: the three local vectors of @iKzN in the parent reduction.
/-
Write the three slices as a common matrix plus v_i b_i^t + b_i w_i^t.
Testing on the line perpendicular to each b_i fixes the two diagonal
entries and the sum H of the off-diagonal entries of the common matrix.
Its (1,0) entry z is determined by the skew difference. Finally three
transfers along b_i b_i^t set the remaining entries without changing
any local slice.
-/

private lemma solveEntry (d t : ℂ) (h : d ≠ 0) : ∃ a : ℂ, d*a = t :=
  ⟨t/d, mul_div_cancel₀ _ h⟩

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1
  intro b x p q hpq T
  have hn : (q : ℂ) - p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.symm)
  have hd : (2 : ℂ) + 3*p + 3*q ≠ 0 := by
    exact_mod_cast (show 2 + 3*p + 3*q ≠ 0 by omega)
  let A := T 1 0 0
  let B := T 0 1 1
  let H := A+B-T 2 0 0-T 2 1 1+T 2 0 1+T 2 1 0
  obtain ⟨z,hz⟩ := solveEntry _ (H -
    q*(T 1 0 1-H+T 2 0 0-A-T 2 1 0-T 0 1 0) -
    p*(T 0 0 1-H+T 2 1 1-B-T 1 1 0-T 2 1 0)) hd
  obtain ⟨c,hc⟩ := solveEntry _ (z-q*(T 0 1 0-z)-p*(T 1 1 0-z+T 2 1 0-z)) hn
  obtain ⟨a,ha⟩ := solveEntry _ (A-q*(T 2 0 0-A-T 2 1 0+z+c)-
    p*(T 0 0 0-A+T 2 1 0-z-c)) hn
  obtain ⟨e,he⟩ := solveEntry _ (B-q*c-p*(T 1 1 1-B+T 2 1 1-B-c)) hn
  let v : Fin 3 → Fin 2 → ℂ := fun i j =>
    if i = 0 then (if j = 0 then a else T 0 1 0-z)
    else if i = 1 then (if j = 0 then T 1 0 1-H+z else e)
    else if j = 0 then T 2 0 0-A-T 2 1 0+z+c else c
  let w : Fin 3 → Fin 2 → ℂ := fun i j =>
    if i = 0 then (if j = 0 then T 0 0 0-A-a else T 0 0 1-H+z)
    else if i = 1 then (if j = 0 then T 1 1 0-z else T 1 1 1-B-e)
    else if j = 0 then T 2 1 0-z-c else T 2 1 1-B-c
  refine ⟨v,w,?_⟩
  have three (f : Fin 3 → ℂ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  intro i j k
  dsimp [A,B,H] at ha he hz
  rw [three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [x,b,v,w,H,A,B,show (⟨2, by decide⟩ : Fin 3) = 2 by rfl,show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide,show (1 : Fin 3) ≠ 2 by decide,
      show (0 : Fin 3) ≠ 2 by decide]
  · linear_combination -ha
  · linear_combination -hc - hz
  · linear_combination -hc
  · linear_combination -he
  · linear_combination -ha
  · linear_combination -hc - hz
  · linear_combination -hc
  · linear_combination -he
  · linear_combination -ha
  · linear_combination -hc - hz
  · linear_combination -hc
  · linear_combination -he
