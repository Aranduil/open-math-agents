import OMAReductions.R_mo_491880_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set MeasureTheory

theorem OMA.solution : OMA.R_mo_491880_R2_H2_R1_H2_R1.H3 := by
  classical
  intro A hSub hGraph
  let d : (ℝ × ℝ) ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable
    (fun h => not_countable (α := ℝ) (Function.Injective.countable
      (f := fun x : ℝ => (x, (0 : ℝ))) (fun _ _ hxy => congrArg Prod.fst hxy)))
    (not_countable (α := ℝ))
  let φa (x : ℝ) : ℝ := (x / (1 + |x|) + 1) / 2
  let ψa (u : ℝ) : ℝ := (2 * u - 1) / (1 - |2 * u - 1|)
  have hφa_meas : Measurable φa := by fun_prop
  have hψa_meas : Measurable ψa := by fun_prop
  have hφa_mem (x : ℝ) : φa x ∈ Ioo (0 : ℝ) 1 := by
    have hpos : 0 < 1 + |x| := by positivity
    have hlt1 : |x| < 1 + |x| := by linarith
    have habs : |x / (1 + |x|)| < 1 := by
      rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
      exact hlt1
    have hbounds := abs_lt.mp habs
    dsimp only [φa]
    constructor <;> linarith
  have hψφ (x : ℝ) : ψa (φa x) = x := by
    have hpos : 0 < 1 + |x| := by positivity
    have h2 : 2 * φa x - 1 = x / (1 + |x|) := by dsimp only [φa]; ring
    have habs : |x / (1 + |x|)| = |x| / (1 + |x|) := by rw [abs_div, abs_of_pos hpos]
    have hden : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by
      field_simp
      ring
    dsimp only [ψa]
    rw [h2, habs, hden, div_div_div_cancel_right₀ (ne_of_gt hpos), div_one]
  have hφψ {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : φa (ψa u) = u := by
    have hw : 2 * u - 1 ∈ Ioo (-1 : ℝ) 1 := by constructor <;> linarith [hu.1, hu.2]
    have habs_lt : |2 * u - 1| < 1 := abs_lt.mpr hw
    have hden_pos : 0 < 1 - |2 * u - 1| := by linarith
    have habs_ψ : |ψa u| = |2 * u - 1| / (1 - |2 * u - 1|) := by
      dsimp only [ψa]
      rw [abs_div, abs_of_pos hden_pos]
    have h1 : 1 + |ψa u| = 1 / (1 - |2 * u - 1|) := by
      rw [habs_ψ]
      field_simp
      ring
    have hdiv : ψa u / (1 + |ψa u|) = 2 * u - 1 := by
      rw [h1]
      dsimp only [ψa]
      rw [div_div_div_cancel_right₀ (ne_of_gt hden_pos), div_one]
    dsimp only [φa]
    rw [hdiv]
    ring
  have hφa_inj : Function.Injective φa := Function.LeftInverse.injective hψφ
  let J (p : ℝ × ℝ) : ℝ := φa (d p)
  let Jinv (v : ℝ) : ℝ × ℝ := d.symm (ψa v)
  have hJ_meas : Measurable J := hφa_meas.comp d.measurable
  have hJinv_meas : Measurable Jinv := d.symm.measurable.comp hψa_meas
  have hJ_left (p : ℝ × ℝ) : Jinv (J p) = p := by
    dsimp only [J, Jinv]
    rw [hψφ, d.symm_apply_apply]
  have hJ_right {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : J (Jinv v) = v := by
    dsimp only [J, Jinv]
    rw [d.apply_symm_apply, hφψ hv]
  have hJ_inj : Function.Injective J := Function.LeftInverse.injective hJ_left
  let Φ (p : ℝ × ℝ) : ℝ × ℝ := (φa p.1, J p)
  have hΦ_meas : Measurable Φ := (hφa_meas.comp measurable_fst).prodMk hJ_meas
  have hΦ_inj : Function.Injective Φ := by
    intro p₁ p₂ h
    exact hJ_inj (congrArg Prod.snd h)
  let B : Set (ℝ × ℝ) := Set.image Φ A
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    exact ⟨hφa_mem p.1, hφa_mem (d p)⟩
  · rintro u v₁ ⟨⟨x₁, y₁⟩, h₁, hv₁⟩ v₂ ⟨⟨x₂, y₂⟩, h₂, hv₂⟩
    simp only [Φ, Prod.mk.injEq] at hv₁ hv₂
    have hx : x₁ = x₂ := hφa_inj (hv₁.1.trans hv₂.1.symm)
    subst hx
    have hy : y₁ = y₂ := hSub x₁ h₁ h₂
    subst hy
    exact hv₁.2.symm.trans hv₂.2
  · rintro v u₁ ⟨p₁, _, hu₁⟩ u₂ ⟨p₂, _, hu₂⟩
    simp only [Φ, Prod.mk.injEq] at hu₁ hu₂
    have hp : p₁ = p₂ := hJ_inj (hu₁.2.trans hu₂.2.symm)
    subst hp
    exact hu₁.1.symm.trans hu₂.1
  · intro g hg
    let S1 : Set ℝ := Ioo (0 : ℝ) 1
    let S2 : Set ℝ := g ⁻¹' Ioo (0 : ℝ) 1
    let S3 : Set ℝ := {u : ℝ | (Jinv (g u)).1 = ψa u}
    let S4 : Set ℝ := ψa ⁻¹' {x : ℝ | (x, (Jinv (g (φa x))).2) ∈ A}
    have heq : {u : ℝ | (u, g u) ∈ B} = S1 ∩ S2 ∩ S3 ∩ S4 := by
      ext u
      simp only [B, S1, S2, S3, S4, mem_image, Prod.exists, Φ, Prod.mk.injEq,
        mem_inter_iff, mem_preimage, mem_setOf_eq]
      constructor
      · rintro ⟨x, y, hxy, rfl, hgy⟩
        refine ⟨⟨⟨hφa_mem x, by rw [← hgy]; exact hφa_mem (d (x, y))⟩, ?_⟩, ?_⟩
        · rw [← hgy, hJ_left, hψφ]
        · simpa only [hψφ, ← hgy, hJ_left] using hxy
      · rintro ⟨⟨⟨hu, hgu⟩, hfst⟩, hmem⟩
        refine ⟨ψa u, (Jinv (g u)).2, ?_, hφψ hu, ?_⟩
        · simpa only [hφψ hu] using hmem
        · have hpair : (ψa u, (Jinv (g u)).2) = Jinv (g u) :=
            Prod.ext hfst.symm rfl
          rw [hpair, hJ_right hgu]
    rw [heq]
    have hS1 : MeasurableSet S1 := measurableSet_Ioo
    have hS2 : MeasurableSet S2 := measurableSet_Ioo.preimage hg
    have hS3 : MeasurableSet S3 :=
      measurableSet_eq_fun (measurable_fst.comp (hJinv_meas.comp hg)) hψa_meas
    have hS4 : MeasurableSet S4 :=
      (hGraph (fun x => (Jinv (g (φa x))).2)
        (measurable_snd.comp (hJinv_meas.comp (hg.comp hφa_meas)))).preimage hψa_meas
    exact ((hS1.inter hS2).inter hS3).inter hS4
  · intro hhit
    have hB_closed (u : ℝ) : IsClosed {v : ℝ | (u, v) ∈ B} := by
      by_cases hne : {v : ℝ | (u, v) ∈ B}.Nonempty
      · obtain ⟨v₀, hv₀⟩ := hne
        have hsing : {v : ℝ | (u, v) ∈ B} = {v₀} := by
          ext v
          constructor
          · rintro ⟨⟨x₁, y₁⟩, h₁, hv₁⟩
            rcases hv₀ with ⟨⟨x₀, y₀⟩, h₀, hv₀⟩
            simp only [Φ, Prod.mk.injEq] at hv₁ hv₀
            have hx : x₁ = x₀ := hφa_inj (hv₁.1.trans hv₀.1.symm)
            subst hx
            have hy : y₁ = y₀ := hSub x₁ h₁ h₀
            subst hy
            exact mem_singleton_iff.mpr (hv₁.2.symm.trans hv₀.2)
          · intro hv
            rw [mem_singleton_iff.mp hv]
            exact hv₀
        rw [hsing]
        exact isClosed_singleton
      · rw [not_nonempty_iff_eq_empty.mp hne]
        exact isClosed_empty
    let hit (a b : ℚ) : Set ℝ := {u : ℝ | ∃ v : ℝ, (u, v) ∈ B ∧ v ∈ Ioo (a : ℝ) (b : ℝ)}
    have hcompl : Bᶜ = ⋃ a : ℚ, ⋃ b : ℚ, (hit a b)ᶜ ×ˢ Ioo (a : ℝ) (b : ℝ) := by
      ext ⟨u, v⟩
      simp only [mem_iUnion, mem_prod, mem_compl_iff, hit, mem_setOf_eq]
      constructor
      · intro hv
        obtain ⟨l, w, ⟨hl, hw⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
          ((hB_closed u).isOpen_compl.mem_nhds (show v ∈ {z : ℝ | (u, z) ∈ B}ᶜ from hv))
        obtain ⟨a, hla, hav⟩ := exists_rat_btwn hl
        obtain ⟨b, hvb, hbw⟩ := exists_rat_btwn hw
        refine ⟨a, b, ?_, hav, hvb⟩
        rintro ⟨z, hz, haz, hzb⟩
        exact hsub ⟨hla.trans haz, hzb.trans hbw⟩ hz
      · rintro ⟨a, b, hnot, hab⟩ hBuv
        exact hnot ⟨v, hBuv, hab⟩
    have hB_meas : MeasurableSet B := by
      apply MeasurableSet.of_compl
      rw [hcompl]
      exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
        (hhit a b).compl.prod measurableSet_Ioo
    have hA_eq : A = Φ ⁻¹' B := (Set.preimage_image_eq A hΦ_inj).symm
    rw [hA_eq]
    exact hB_meas.preimage hΦ_meas
