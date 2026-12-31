import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2

-- Reduction Mandelbrot.volume_frontier_multibrotSet_eq_zero.R1.H2.R2.H1.R1
-- Credit: @TheBeems
namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2_H1_R1

open MeasureTheory Mandelbrot Set
open scoped ENNReal

/-- Closedness and the quadratic escape-radius test. -/
def H1 : Prop :=
  IsClosed (multibrotSet 2) ∧
    ∀ c : ℂ, c ∈ multibrotSet 2 ↔
      ∀ j : ℕ, ‖(fun z : ℂ => z ^ 2 + c)^[j] 0‖ ≤ 2

/-- A finite-orbit area estimate. Keep the survival horizon and the
spatial radius fixed as the search for a nearby escape runs longer.
No attracting cycle or interior classification is used. -/
def H2 : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ m : ℕ,
    volume {c : ℂ | 0 ≤ c.im ∧
      (∀ j : ℕ, j ≤ N → ‖(fun z : ℂ => z ^ 2 + c)^[j] 0‖ ≤ 2) ∧
      ∃ w : ℂ, dist c w < r ∧ ∃ k : ℕ, k ≤ m ∧
        2 < ‖(fun z : ℂ => z ^ 2 + w)^[k] 0‖} ≤ ε

theorem main : H1 → H2 →
    OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2.H1 := by
  rintro ⟨closedM, orbit⟩ small
  unfold OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2.H1
  by_contra hn
  have hp : 0 < volume (frontier (multibrotSet 2) ∩ {x : ℂ | 0 ≤ x.im}) :=
    bot_lt_iff_ne_bot.mpr hn
  obtain ⟨ε, he, hlt⟩ := exists_between hp
  obtain ⟨N, r, hr, bound⟩ := small ε he
  let E : ℕ → Set ℂ := fun m => {c : ℂ | 0 ≤ c.im ∧
    (∀ j : ℕ, j ≤ N → ‖(fun z : ℂ => z ^ 2 + c)^[j] 0‖ ≤ 2) ∧
    ∃ w : ℂ, dist c w < r ∧ ∃ k : ℕ, k ≤ m ∧
      2 < ‖(fun z : ℂ => z ^ 2 + w)^[k] 0‖}
  have mono : Monotone E := by
    intro i j hij c hc
    obtain ⟨hu, hs, w, hw, k, hk, hp⟩ := hc
    exact ⟨hu, hs, w, hw, k, hk.trans hij, hp⟩
  have cover : frontier (multibrotSet 2) ∩ {c : ℂ | 0 ≤ c.im} ⊆ ⋃ m, E m := by
    rintro c ⟨hc, hu⟩
    have hm : c ∈ multibrotSet 2 := by
      rw [← closedM.closure_eq]
      exact frontier_subset_closure hc
    have hout : c ∈ closure ((multibrotSet 2)ᶜ) := by
      rw [closure_compl]
      exact hc.2
    obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hout r hr
    have hnot : w ∉ multibrotSet 2 := hw
    have fail : ¬ ∀ j : ℕ, ‖(fun z : ℂ => z ^ 2 + w)^[j] 0‖ ≤ 2 :=
      fun hall => hnot ((orbit w).mpr hall)
    obtain ⟨k, hk⟩ := not_forall.mp fail
    exact Set.mem_iUnion.mpr ⟨k, hu, fun j _ => (orbit c).mp hm j,
      w, hdist, k, le_rfl, lt_of_not_ge hk⟩
  apply (not_le_of_gt hlt)
  have hvol : volume (⋃ m, E m) ≤ ε := by
    rw [mono.measure_iUnion (μ := volume)]
    exact iSup_le bound
  exact (measure_mono cover).trans hvol

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2_H1_R1