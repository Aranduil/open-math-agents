import OMAStatements.S_mo_244907_c2

open OMA.S_mo_244907_c2

theorem OMA.solution : type_of% @OMA.S_mo_244907_c2.main := by
  classical
  constructor
  · intro n ι v α b T hb hT
    let E := Fin n → ℝ
    let P : Submodule ℝ (E × E) :=
      Submodule.span ℝ (Set.range fun i => (v i, α i • v i))
    let Q : Submodule ℝ E :=
      Submodule.span ℝ (Set.range fun i => α i • v i - T (v i))
    let fst : E × E →ₗ[ℝ] E := LinearMap.fst ℝ E E
    let snd : E × E →ₗ[ℝ] E := LinearMap.snd ℝ E E
    let R : E × E →ₗ[ℝ] E := snd - T.comp fst
    let G : E →ₗ[ℝ] E × E := (LinearMap.id : E →ₗ[ℝ] E).prod T
    let J : E →ₗ[ℝ] E × E := (0 : E →ₗ[ℝ] E).prod (LinearMap.id : E →ₗ[ℝ] E)
    change P = ⊤ ↔ Q = ⊤
    have hv (i : ι) : (v i, α i • v i) ∈ P := Submodule.subset_span ⟨i, rfl⟩
    have hR : P ≤ Q.comap R := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change α i • v i - T (v i) ∈ Q
      exact Submodule.subset_span ⟨i, rfl⟩
    constructor
    · intro hp
      apply top_unique
      intro y _
      have hz : (0, y) ∈ P := by rw [hp]; trivial
      have hh := hR hz
      change y - T 0 ∈ Q at hh
      simpa using hh
    · intro hq
      have hB : Submodule.span ℝ (Set.range (v ∘ b)) = ⊤ :=
        hb.span_eq_top_of_card_eq_finrank' (by simp)
      have hG : Submodule.span ℝ (Set.range (v ∘ b)) ≤ P.comap G := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change (v (b j), T (v (b j))) ∈ P
        rw [hT]
        exact hv (b j)
      have hg (x : E) : (x, T x) ∈ P := by
        rw [hB] at hG
        exact hG (Submodule.mem_top : x ∈ ⊤)
      have hJ : Q ≤ P.comap J := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change (0, α i • v i - T (v i)) ∈ P
        simpa using P.sub_mem (hv i) (hg (v i))
      rw [hq] at hJ
      apply top_unique
      rintro ⟨x, y⟩ _
      have hj : (0, y - T x) ∈ P := hJ (Submodule.mem_top : y - T x ∈ ⊤)
      simpa [add_comm] using P.add_mem (hg x) hj
  · intro n V₁ V₂ α₁ α₂ h
    letI := Matrix.invertibleOfIsUnitDet V₁ h
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    exact ⟨fun hh => isUnit_of_mul_isUnit_right hh, fun hh => h.mul hh⟩
