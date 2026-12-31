import OMAStatements.S_tumour_immune_singular_transcritical_bt_unfolding

/-!
Reduction for periodic orbits near the origin of a tumour-immune model
(equation (3) of Lapuz and Wechselberger, 2026).
The parameters are split by whether β₁β₂ ≤ α₁γ₂ or α₁γ₂ < β₁β₂, that is, by the side
of the transcritical value α₁ = β₁β₂/γ₂. In the first case the reduction asks for no
non-constant periodic orbit, in the second for at most one.
It proves nothing by itself about the uniqueness problem.
-/

namespace OMA.R_tumour_immune_singular_transcritical_bt_unfolding_R1

open OMA.S_tumour_immune_singular_transcritical_bt_unfolding

/-- If β₁β₂ ≤ α₁γ₂, there is no non-constant periodic orbit in a small positive cube, uniformly for small positive (α₁, β₁, ε). -/
def H1 : Prop :=
  ∀ (β2 γ2 δ α2 γ1 : ℝ),
    0 < β2 → 0 < γ2 → 0 < δ → 0 < α2 → 0 < γ1 →
    0 < α2 / δ - γ1 →
    ∃ rU rV : ℝ,
      0 < rU ∧ 0 < rV ∧
      ∀ (α1 β1 ε : ℝ),
        0 < α1 → α1 < rV →
        0 < β1 → β1 < rV →
        0 < ε → ε < rV →
        β1 * β2 ≤ α1 * γ2 →
        ∀ γ : ℝ → State,
          IsNonConstPeriodicOrbit β2 γ2 δ α2 γ1 α1 β1 ε γ →
          ¬ ∀ t : ℝ, InPosCube rU (γ t)

/-- If α₁γ₂ < β₁β₂ and β₂ ≠ γ₂, there is at most one non-constant periodic orbit in a small positive cube, uniformly for small positive (α₁, β₁, ε). -/
def H2 : Prop :=
  ∀ (β2 γ2 δ α2 γ1 : ℝ),
    0 < β2 → 0 < γ2 → 0 < δ → 0 < α2 → 0 < γ1 →
    0 < α2 / δ - γ1 →
    β2 ≠ γ2 →
    ∃ rU rV : ℝ,
      0 < rU ∧ 0 < rV ∧
      ∀ (α1 β1 ε : ℝ),
        0 < α1 → α1 < rV →
        0 < β1 → β1 < rV →
        0 < ε → ε < rV →
        α1 * γ2 < β1 * β2 →
        ∀ (γa γb : ℝ → State),
          IsNonConstPeriodicOrbit β2 γ2 δ α2 γ1 α1 β1 ε γa →
          IsNonConstPeriodicOrbit β2 γ2 δ α2 γ1 α1 β1 ε γb →
          (∀ t : ℝ, InPosCube rU (γa t)) →
          (∀ t : ℝ, InPosCube rU (γb t)) →
          Set.range γa = Set.range γb

lemma cube_mono {r s : ℝ} (h : r ≤ s) {x : State} (hx : InPosCube r x) : InPosCube s x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  exact ⟨h1, h2.trans_le h, h3, h4.trans_le h, h5, h6.trans_le h⟩

theorem main : H1 → H2 → type_of% @OMA.S_tumour_immune_singular_transcritical_bt_unfolding.main := by
  intro h₁ h₂ β2 γ2 δ α2 γ1 hβ hγ hδ hα hg hK hne
  obtain ⟨u, v, hu, hv, h⟩ := h₁ β2 γ2 δ α2 γ1 hβ hγ hδ hα hg hK
  obtain ⟨u', v', hu', hv', h'⟩ := h₂ β2 γ2 δ α2 γ1 hβ hγ hδ hα hg hK hne
  refine ⟨min u u', min v v', lt_min hu hu', lt_min hv hv', ?_⟩
  intro α1 β1 ε ha ha' hb hb' he he' γa γb pa pb ca cb
  rcases le_or_gt (β1 * β2) (α1 * γ2) with hc | hc
  · exact absurd (fun t => cube_mono (min_le_left _ _) (ca t))
      (h α1 β1 ε ha (ha'.trans_le (min_le_left _ _)) hb (hb'.trans_le (min_le_left _ _))
        he (he'.trans_le (min_le_left _ _)) hc γa pa)
  · exact h' α1 β1 ε ha (ha'.trans_le (min_le_right _ _)) hb (hb'.trans_le (min_le_right _ _))
      he (he'.trans_le (min_le_right _ _)) hc γa γb pa pb
      (fun t => cube_mono (min_le_right _ _) (ca t))
      (fun t => cube_mono (min_le_right _ _) (cb t))

end OMA.R_tumour_immune_singular_transcritical_bt_unfolding_R1
