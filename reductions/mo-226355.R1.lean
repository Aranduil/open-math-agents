import OMAStatements.S_mo_226355

namespace OMA.R_mo_226355_R1

open MeasureTheory OMA.S_mo_226355
open scoped ENNReal Pointwise

/-- Compact right Følner sets for the given Haar measure. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G), μ.IsHaarMeasure → Amenable G →
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ F : Set G, IsCompact F ∧ 0 < μ F ∧
          μ (F * K⁻¹) ≤ (1 + ENNReal.ofReal ε) * μ F

/-- On compact sets on which the quotient map is one-to-one, quotient probability
    is proportional to Haar measure, with one constant for the lattice. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G), μ.IsHaarMeasure → ∀ (Λ : Subgroup G), UniformLattice Λ →
    letI : MeasurableSpace (G ⧸ Λ) := borel _
    ∀ ν : Measure (G ⧸ Λ), IsProbabilityMeasure ν → ν.Regular →
      SMulInvariantMeasure G (G ⧸ Λ) ν →
      ∃ c : ℝ≥0∞, ∀ C : Set G, IsCompact C →
        Set.InjOn (fun x : G => (x : G ⧸ Λ)) C →
        ν ((fun x : G => (x : G ⧸ Λ)) '' C) = c * μ C

/-- A section can avoid the lattice-saturated collision set off the projected
    product. The lattice may be chosen among those avoiding the compact
    difference set of the prescribed chart. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G],
      Amenable G →
      (∀ L : Set G, IsCompact L → ∃ Λ : Subgroup G, UniformLattice Λ ∧
        ∀ x ∈ L, x ∈ Λ → x = 1) →
      ∀ F K : Set G, IsCompact F → IsCompact K →
      ∃ Λ : Subgroup G, UniformLattice Λ ∧
        (∀ x ∈ (F ∪ K ∪ F * K⁻¹)⁻¹ * (F ∪ K ∪ F * K⁻¹), x ∈ Λ → x = 1) ∧
        letI : MeasurableSpace G := borel G
        letI : MeasurableSpace (G ⧸ Λ) := borel _
        let π : G → G ⧸ Λ := fun x => x
        ∃ ξ : (G ⧸ Λ) → G, Measurable ξ ∧ Function.RightInverse ξ π ∧
          ∀ a ∉ π '' (F * K⁻¹), ξ a ∉ F * (Λ : Set G) * K⁻¹

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_226355.main := by
  intro h1 h2 h3 G _ _ _ _ _ _ _ μ hHaar hAm hResidual K hK ε hε
  obtain ⟨F, hF, hFpos, hFolner⟩ := h1 G μ hHaar hAm K hK ε hε
  obtain ⟨Λ, hΛ, hAvoid, ξ, hξ, hRight, hSection⟩ := h3 G hAm hResidual F K hF hK
  letI : MeasurableSpace (G ⧸ Λ) := borel _
  let π : G → G ⧸ Λ := fun x => x
  have hInj : Set.InjOn π (F ∪ K ∪ F * K⁻¹) := by
    intro x hx y hy hxy
    have hxyΛ : x⁻¹ * y ∈ Λ := QuotientGroup.eq.mp hxy
    have hprod : x⁻¹ * y ∈ (F ∪ K ∪ F * K⁻¹)⁻¹ * (F ∪ K ∪ F * K⁻¹) :=
      Set.mul_mem_mul (Set.inv_mem_inv.mpr hx) hy
    exact inv_mul_eq_one.mp (hAvoid _ hprod hxyΛ)
  obtain ⟨ν, hν, hReg, hInv⟩ := hΛ.2.2.2
  have hChart : Set.InjOn π (K ∪ F * K⁻¹) := hInj.mono (by
    intro x hx
    exact hx.elim (fun hk => Or.inl (Or.inr hk)) Or.inr)
  refine ⟨F, Λ, hF, hFpos, hΛ, ξ, hξ, hRight, hChart, ν, hν, hReg, hInv, ?_⟩
  let good : Set (G ⧸ Λ) := {a | Disjoint ((fun k : G => ξ a • π k) '' K) (π '' F)}
  change ν Set.univ - (1 + ENNReal.ofReal ε) * ν (π '' F) ≤ ν good
  have hProd : IsCompact (F * K⁻¹) := hF.mul hK.inv
  have hProdInj : Set.InjOn π (F * K⁻¹) := hInj.mono Set.subset_union_right
  have hFInj : Set.InjOn π F :=
    hInj.mono (Set.subset_union_left.trans Set.subset_union_left)
  obtain ⟨c, hc⟩ := h2 G μ hHaar Λ hΛ ν hν hReg hInv
  have hMeasure : ν (π '' (F * K⁻¹)) ≤ (1 + ENNReal.ofReal ε) * ν (π '' F) := by
    rw [hc _ hProd hProdInj, hc _ hF hFInj]
    calc
      c * μ (F * K⁻¹) ≤ c * ((1 + ENNReal.ofReal ε) * μ F) := by gcongr
      _ = (1 + ENNReal.ofReal ε) * (c * μ F) := mul_left_comm _ _ _
  have hCover : good ∪ π '' (F * K⁻¹) = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    by_cases ha : a ∈ π '' (F * K⁻¹)
    · exact Or.inr ha
    · refine Or.inl (Set.disjoint_left.mpr ?_)
      rintro z ⟨k, hk, rfl⟩ ⟨f, hf, hEq⟩
      apply hSection a ha
      have hm : f⁻¹ * (ξ a * k) ∈ Λ := QuotientGroup.eq.mp hEq
      have he : f * (f⁻¹ * (ξ a * k)) * k⁻¹ = ξ a := by group
      exact he ▸ Set.mul_mem_mul (Set.mul_mem_mul hf hm) (Set.inv_mem_inv.mpr hk)
  apply tsub_le_iff_right.mpr
  calc
    ν Set.univ = ν (good ∪ π '' (F * K⁻¹)) := by rw [hCover]
    _ ≤ ν good + ν (π '' (F * K⁻¹)) := measure_union_le _ _
    _ ≤ ν good + (1 + ENNReal.ofReal ε) * ν (π '' F) := by gcongr

end OMA.R_mo_226355_R1
