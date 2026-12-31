import OMAReductions.R_mo_334162_R1_H2_R1_H2_R1_H1_R1

-- Credit: @artnoage
-- Source: https://mathoverflow.net/questions/334162
-- Round each coordinate down. The fibers lie in translated closed cubes.
open MeasureTheory Metric OMA.S_mo_334162 Filter Topology
open scoped ENNReal

theorem OMA.solution : OMA.R_mo_334162_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro d _
  let h (n : ℕ) := 1 / ((n:ℝ)+1)
  have hp (n) : 0 < h n := by unfold h; positivity
  let g (n : ℕ) (x : Space d) (i : Fin d) : ℤ := ⌊x i / h n⌋
  have box (n) (x : Space d) (i : Fin d) :
      h n * (g n x i : ℝ) ≤ x i ∧ x i ≤ h n * (g n x i : ℝ) + h n := by
    have l := (le_div_iff₀ (hp n)).mp (Int.floor_le (x i / h n))
    have r := (div_lt_iff₀ (hp n)).mp (Int.lt_floor_add_one (x i / h n))
    unfold g
    constructor <;> linarith
  refine ⟨g,?_,?_⟩
  · intro x
    have hh : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht : Tendsto (fun n i ↦ h n * (g n x i : ℝ)) atTop (𝓝 x.ofLp) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have hl : Tendsto (fun n ↦ x i - h n) atTop (𝓝 (x i)) := by
        simpa using (tendsto_const_nhds (x := x i)).sub hh
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
        (fun n ↦ by linarith [(box n x i).2]) (fun n ↦ (box n x i).1)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto x.ofLp).comp ht
  · intro n a
    let C (i : Fin d) := Set.Icc (h n * (a i:ℝ)) (h n * (a i:ℝ) + h n)
    have sub : {x : Space d | g n x = a} ⊆ WithLp.ofLp ⁻¹' (Set.univ.pi C) := by
      intro x hx
      change g n x = a at hx
      intro i _
      unfold C
      rw [← hx]
      exact box n x i
    have meas : MeasurableSet (Set.univ.pi C) :=
      MeasurableSet.pi Set.countable_univ (fun _ _ ↦ measurableSet_Icc)
    refine (measure_mono sub).trans ?_
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage meas.nullMeasurableSet,
      volume_pi_pi,ENNReal.ofReal_pow (hp n).le]
    simp [C,Real.volume_Icc]
