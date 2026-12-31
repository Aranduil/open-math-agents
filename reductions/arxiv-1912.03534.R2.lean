import OMAStatements.S_arxiv_1912_03534

-- Reduction arxiv-1912.03534.R2
-- Credit: @TheBeems
-- H1 is motivated by Kojima, Sci. Rep. Kanazawa Univ. 24 (1979), 9-12.
-- https://scirep.w3.kanazawa-u.ac.jp/articles/24-01-002.pdf
-- H2 is a short oscillation estimate, not a consequence of localization.
namespace OMA.R_arxiv_1912_03534_R2

open MeasureTheory Filter Topology UnitAddTorus
open OMA.S_arxiv_1912_03534 (sphericalPartialSum)

def H1 : Prop :=
  ∀ (N : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))),
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin N))),
      Tendsto (fun j : ℕ => sphericalPartialSum N f ((2 : ℝ) ^ j) x) atTop (𝓝 (f x))

def H2 : Prop :=
  ∀ (N : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) (k : ℕ),
    (∑' j : ℕ, (volume : Measure (UnitAddTorus (Fin N)))
      {x | ∃ r : ℝ, 2 ^ j ≤ r ∧ r < 2 ^ (j + 1) ∧
        1 / ((k : ℝ) + 1) ≤ dist (sphericalPartialSum N f r x)
          (sphericalPartialSum N f (2 ^ j) x)}) ≠ ⊤

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1912_03534.main := by
  intro endpoints osc N f
  let bad := fun k j : ℕ => {x : UnitAddTorus (Fin N) | ∃ r : ℝ,
    2 ^ j ≤ r ∧ r < 2 ^ (j + 1) ∧
    1 / ((k : ℝ) + 1) ≤ dist (sphericalPartialSum N f r x)
      (sphericalPartialSum N f (2 ^ j) x)}
  have good : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin N))),
      ∀ k : ℕ, ∀ᶠ j : ℕ in atTop, x ∉ bad k j := by
    apply MeasureTheory.ae_all_iff.2
    intro k
    apply MeasureTheory.ae_eventually_notMem
    exact osc N f k
  filter_upwards [endpoints N f, good] with x hx gx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp hx (ε / 2) (half_pos hε)).and (gx k))
  refine eventually_atTop.2 ⟨(2 : ℝ) ^ J, ?_⟩
  intro r hr
  have one : (1 : ℝ) ≤ r := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hr
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near one (by norm_num : (1 : ℝ) < 2)
  have hj : J ≤ j := by
    by_contra! h
    have hj1 : j + 1 ≤ J := h
    have order : (2 : ℝ) ^ (j + 1) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hj1
    exact (not_lt_of_ge order) (hr.trans_lt hi)
  obtain ⟨close, ok⟩ := hJ j hj
  have small : dist (sphericalPartialSum N f r x) (sphericalPartialSum N f (2 ^ j) x)
      < 1 / ((k : ℝ) + 1) :=
    lt_of_not_ge fun h => ok ⟨r, lo, hi, h⟩
  exact lt_of_le_of_lt (dist_triangle _ (sphericalPartialSum N f (2 ^ j) x) _)
    ((add_lt_add (small.trans hk) close).trans_eq (add_halves ε))

end OMA.R_arxiv_1912_03534_R2
