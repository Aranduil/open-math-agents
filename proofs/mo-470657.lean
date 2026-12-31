import OMAStatements.S_mo_470657
open OMA.S_mo_470657

open ContinuousLinearMap renaming fst → fsL, snd → snL, compL → compLx, id → idL

noncomputable def YD (s : Section ℝ) : Form ℝ :=
  ⟨λ x ↦ fderiv ℝ s.val x + s.val x • idL ℝ ℝ,
    (s.2.fderiv_right (m:=↑(⊤:ℕ∞)) (le_of_eq rfl)).add (s.2.smul contDiff_const)⟩

lemma Ydiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : Section X) :
    Differentiable ℝ s.val := s.2.differentiable (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_470657.main := by
  constructor
  · refine ⟨YD, ⟨λ s t x v ↦ ?_, λ a s x v ↦ ?_⟩, λ ω ρstar h ↦ ?_⟩
    · simp only [YD]
      rw [fderiv_add (Ydiff s x) (Ydiff t x)]
      simp; ring
    · simp only [YD]
      rw [fderiv_mul (Ydiff a x) (Ydiff s x)]
      simp; ring
    · have := h ⟨λ _ ↦ 1, contDiff_const⟩ 0 1
      have hz : ω 0 1 = 0 := Subsingleton.elim _ _
      rw [hz, map_zero] at this
      simp [YD] at this
  · intro X _ _ D hD
    let one : Section X := ⟨λ _ ↦ 1, contDiff_const⟩
    let A := (D one).val
    have hA : ContDiff ℝ (↑(⊤ : ℕ∞)) A := (D one).2
    let ω : LineFrameForm X := λ p ↦
      (A p.1).comp (fsL ℝ X ℝ) + (p.2)⁻¹ • snL ℝ X ℝ
    have hω : ∀ x g v, ω (x, g) v = A x v.1 + g⁻¹ * v.2 := λ x g v ↦ by simp [ω]
    refine ⟨ω, ⟨?_, λ x g h v ↦ ?_, λ x g ξ ↦ ?_⟩, λ s x v ↦ ?_⟩
    · intro p hp
      apply ContDiffAt.contDiffWithinAt
      apply ContDiffAt.add
      · exact ((compLx ℝ (X × ℝ) X ℝ).flip (fsL ℝ X ℝ)).contDiff.contDiffAt.comp p
          (hA.contDiffAt.comp p contDiffAt_fst)
      · exact (contDiffAt_inv ℝ hp |>.comp p contDiffAt_snd).smul contDiffAt_const
    · rw [hω, hω]
      simp only [Units.val_mul]
      field_simp
    · rw [hω]; simp
    · have := hD.2 s one x v
      have he : (⟨s.val * one.val, s.property.mul one.property⟩ : Section X) = s :=
        Subtype.ext (funext λ y ↦ mul_one _)
      rw [he] at this
      rw [this, hω]
      simp [one]
      ring
