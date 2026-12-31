import OMAStatements.S_aist_erdos_squares_in_a_square

/- A slightly stronger rational packing for Erdős #106.
The seven groups follow Conner Silverstein and Claude Opus 5.
-- Source: https://github.com/Sprite143/erdos-106-counterexample/blob/main/CONSTRUCTION.md
-- Credit: @DanielZagaynov for the earlier Lean verification in PR #81851.
We change the half-angle parameter from 1/16 to 29/467 and solve the two
corner contact equations again. The new total exceeds 2190452873/547596200.
The two local coordinates of each point suffice for direct linear separation.
-/

open OMA.S_aist_erdos_squares_in_a_square

namespace OMA.Packing106

-- Combined width of the left columns, middle band height, top-right side.
noncomputable def a : ℝ := 37165561043266133 / 84482379384974192
noncomputable def u : ℝ := 8171075804780569 / 42241189692487096
noncomputable def b : ℝ := a - u

noncomputable def X : Fin 17 → ℝ :=
  ![0,0,0,0, 1/4,1/4,1/4, a,a,(1+a)/2,(1+a)/2, 1/4, 1-2*b,1-b, 1-2*u,1-u,
    9316889369708395/21120594846243548]

noncomputable def Y : Fin 17 → ℝ :=
  ![0,1/4,1/2,3/4, 0,a-1/4,2*a-1/2, 0,(1-a)/2,0,(1-a)/2, 1/4+2*b, 1-b,1-b,
    1-a,1-a,1-a]

noncomputable def length : Fin 17 → ℝ :=
  ![1/4,1/4,1/4,1/4, a-1/4,a-1/4,a-1/4, (1-a)/2,(1-a)/2,(1-a)/2,(1-a)/2,
    3/4-2*b, b,b, u,u, 7321509187999255/42241189692487096]

noncomputable def angle : Fin 17 → ℝ :=
  ![0,0,0,0, 0,0,0, 0,0,0,0, 0, 0,0, 0,0, Real.arcsin (13543/109465)]

set_option maxHeartbeats 10000000 in
theorem pack : IsPacking 17 (fun i => (X i,Y i)) length angle := by
  have hc : Real.cos (Real.arcsin (13543/109465)) = 108624/109465 := by
    rw [Real.cos_arcsin, show (1:ℝ) - (13543/109465)^2 = (108624/109465)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs := Real.sin_arcsin (x := 13543/109465) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [length, a, b, u]
  · rintro i _ ⟨r, ⟨hr,hr'⟩, t, ⟨ht,ht'⟩, rfl⟩
    fin_cases i <;>
      norm_num [unitSquare, sqPoint, X, Y, length, angle, hc, hs, a, b, u] <;>
      repeat' first | constructor | linarith
  · suffices h : ∀ i j, i < j →
        Disjoint (squareInterior (X i,Y i) (length i) (angle i))
          (squareInterior (X j,Y j) (length j) (angle j)) by
      intro i j hij
      exact (lt_or_gt_of_ne hij).elim (h i j) (fun e => (h j i e).symm)
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨r, ⟨hr,hr'⟩, t, ⟨ht,ht'⟩, rfl⟩ ⟨v, ⟨hv,hv'⟩, w, ⟨hw,hw'⟩, eq⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (norm_num [sqPoint, X, Y, length, angle, hc, hs, a, b, u, Prod.mk.injEq] at eq
         linarith)

theorem bound : 337940020793309495 / 84482379384974192 ≤ f 17 := by
  apply le_csSup
  · refine ⟨∑ _ : Fin 17, (2:ℝ), ?_⟩
    rintro _ ⟨c,s,θ,h,rfl⟩
    apply Finset.sum_le_sum
    intro i _
    have h0 := h.2.1 i (show sqPoint (c i) (s i) (θ i) 0 0 ∈ _ from
      ⟨0, ⟨le_rfl,zero_le_one⟩, 0, ⟨le_rfl,zero_le_one⟩, rfl⟩)
    have h1 := h.2.1 i (show sqPoint (c i) (s i) (θ i) 1 0 ∈ _ from
      ⟨1, ⟨zero_le_one,le_rfl⟩, 0, ⟨le_rfl,zero_le_one⟩, rfl⟩)
    simp [unitSquare, sqPoint] at h0 h1
    have hx : (s i * Real.cos (θ i)) ^ 2 ≤ 1 := by
      nlinarith [show -1 ≤ s i * Real.cos (θ i) by linarith,
        show s i * Real.cos (θ i) ≤ 1 by linarith]
    have hy : (s i * Real.sin (θ i)) ^ 2 ≤ 1 := by
      nlinarith [show -1 ≤ s i * Real.sin (θ i) by linarith,
        show s i * Real.sin (θ i) ≤ 1 by linarith]
    nlinarith [congrArg (fun x : ℝ => (s i)^2*x) (Real.cos_sq_add_sin_sq (θ i))]
  · refine ⟨_, _, _, pack, ?_⟩
    norm_num [Fin.sum_univ_succ, length, a, b, u]

theorem improvement : 2190452873 / 547596200 < f 17 :=
  lt_of_lt_of_le (by norm_num) bound

end OMA.Packing106

theorem OMA.disproof : ¬ (type_of% @OMA.S_aist_erdos_squares_in_a_square.main) := by
  intro h
  have e : f 17 = 4 := by simpa using h 4 (by decide)
  linarith [OMA.Packing106.improvement]
