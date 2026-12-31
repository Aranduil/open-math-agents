import OMAReductions.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
open Finset
namespace OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1_H3
theorem h3 (N : ℕ) (X : Finset (Finset (Fin N))) (E : Finset (Fin N))
    (hcon : ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ})
    (hEX : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) :
    ∃ G : C(↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}, ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ}),
      ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1 := by
  set D := {x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E} with hD
  set R := {x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ} with hR
  have hoff : ∀ x : ↥D, ∀ u, u ∉ E → x.1 u = 0 := fun x u hu =>
    le_antisymm (not_lt.mp fun h => hu (x.2.2 u h)) (x.2.1.1 u)
  have hsumE : ∀ x : ↥D, ∑ u ∈ E, x.1 u = 1 := by
    intro x
    rw [← x.2.1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => hoff x u hu
  rcases E.eq_empty_or_nonempty with rfl | hE
  · have he : IsEmpty ↥D := ⟨fun x => by have := hsumE x; simp at this⟩
    exact ⟨⟨fun x => he.elim x, continuous_of_const fun x => he.elim x⟩, fun x => he.elim x⟩
  obtain ⟨p, ⟨F⟩⟩ := id_nullhomotopic ↥R
  let m : ↥D → ℝ := fun x => E.inf' hE fun u => x.1 u
  have hmc : Continuous m := Continuous.finset_inf'_apply hE fun u _ => (continuous_apply u).comp continuous_subtype_val
  have hm0 : ∀ x, 0 ≤ m x := fun x => (Finset.le_inf'_iff hE _).mpr fun u _ => x.2.1.1 u
  have hmle : ∀ x, ∀ u ∈ E, m x ≤ x.1 u := fun x u hu => Finset.inf'_le _ hu
  let l : ↥D → ℝ := fun x => E.card * m x
  have hlc : Continuous l := continuous_const.mul hmc
  let ρ : ↥D → Fin N → ℝ := fun x u => if u ∈ E then (x.1 u - m x) / max (1 - l x) (1 / 2) else 0
  have hρc : Continuous ρ := by
    refine continuous_pi fun u => ?_
    by_cases hu : u ∈ E
    · simp only [ρ, hu, if_true]
      refine Continuous.div (((continuous_apply u).comp continuous_subtype_val).sub hmc) ((continuous_const.sub hlc).max continuous_const) fun x => ?_
      exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
    · simp only [ρ, hu, if_false]; exact continuous_const
  have hρ : ∀ x, l x ≤ 1 / 2 → ρ x ∈ R := by
    intro x hx
    have hmax : max (1 - l x) (1 / 2) = 1 - l x := max_eq_left (by linarith)
    have hpos : 0 < 1 - l x := by linarith
    have h1 : ∑ u, ρ x u = 1 := by
      have h2 : ∑ u, ρ x u = ∑ u ∈ E, (x.1 u - m x) / (1 - l x) := by
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun u => u ∈ E)]
        have h3 : ∑ u ∈ univ.filter (fun u => ¬ u ∈ E), ρ x u = 0 :=
          Finset.sum_eq_zero fun u hu => by simp only [ρ, (Finset.mem_filter.mp hu).2, if_false]
        rw [h3, add_zero]
        refine Finset.sum_congr (by ext; simp) fun u hu => ?_
        simp only [ρ, hu, if_true, hmax]
      rw [h2, ← Finset.sum_div, Finset.sum_sub_distrib, hsumE, Finset.sum_const, nsmul_eq_mul]
      exact div_self hpos.ne'
    have h0 : ∀ u, 0 ≤ ρ x u := by
      intro u
      by_cases hu : u ∈ E
      · simp only [ρ, hu, if_true, hmax]; exact div_nonneg (sub_nonneg.mpr (hmle x u hu)) hpos.le
      · simp only [ρ, hu, if_false]; exact le_rfl
    refine ⟨⟨h0, h1⟩, univ.filter fun u => 0 < ρ x u, hEX _ ?_ ?_ ?_, fun u hu => by simpa using hu⟩
    · intro u hu
      by_contra hn
      have := (Finset.mem_filter.mp hu).2
      simp only [ρ, hn, if_false] at this; exact lt_irrefl _ this
    · by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hn
      have : ∑ u, ρ x u = 0 := Finset.sum_eq_zero fun u hu => le_antisymm (not_lt.mp (hn hu)) (h0 u)
      rw [h1] at this; exact one_ne_zero this
    · intro h
      obtain ⟨u, hu, h4⟩ := Finset.exists_mem_eq_inf' hE fun u => x.1 u
      have h5 : u ∈ univ.filter fun u => 0 < ρ x u := h.symm ▸ hu
      have h6 := (Finset.mem_filter.mp h5).2
      have h7 : x.1 u - m x = 0 := by change x.1 u - E.inf' hE (fun u => x.1 u) = 0; rw [h4]; ring
      simp only [ρ, hu, if_true, h7, zero_div] at h6; exact lt_irrefl _ h6
  let τ : ↥D → unitInterval := fun x => Set.projIcc 0 1 zero_le_one (2 * l x)
  have hτ : Continuous τ := continuous_projIcc.comp (continuous_const.mul hlc)
  let G : ↥D → ↥R := fun x => if h : l x ≤ 1 / 2 then F (τ x, ⟨ρ x, hρ x h⟩) else p
  have hGA : ContinuousOn G {x | l x ≤ 1 / 2} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Set.domRestrict {x | l x ≤ 1 / 2} G = fun x => F (τ x.1, ⟨ρ x.1, hρ x.1 x.2⟩) := by
      funext x; exact dif_pos x.2
    rw [this]
    exact F.continuous.comp ((hτ.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk (hρc.comp continuous_subtype_val) _))
  have hGB : ContinuousOn G {x | 1 / 2 ≤ l x} := by
    refine (continuousOn_const (c := p)).congr fun x hx => ?_
    by_cases h : l x ≤ 1 / 2
    · have h1 : τ x = 1 := Set.projIcc_of_right_le _ (by have : (1 : ℝ) / 2 ≤ l x := hx; linarith)
      change dite _ _ _ = _
      rw [dif_pos h, h1]
      exact F.apply_one _
    · exact dif_neg h
  have hG : Continuous G := by
    rw [← continuousOn_univ]
    have : (Set.univ : Set ↥D) = {x | l x ≤ 1 / 2} ∪ {x | 1 / 2 ≤ l x} := by
      ext x; simp [le_total]
    rw [this]
    exact hGA.union_of_isClosed hGB (isClosed_le hlc continuous_const) (isClosed_le continuous_const hlc)
  refine ⟨⟨G, hG⟩, ?_⟩
  rintro x ⟨u, hu, h0⟩
  have h1 : m x = 0 := le_antisymm (h0 ▸ hmle x u hu) (hm0 x)
  have h2 : l x = 0 := by simp only [l, h1, mul_zero]
  have h3 : l x ≤ 1 / 2 := by rw [h2]; norm_num
  have h4 : τ x = 0 := Set.projIcc_of_le_left _ (by rw [h2, mul_zero])
  change (G x).1 = x.1
  have h5 : G x = ⟨ρ x, hρ x h3⟩ := by
    change dite _ _ _ = _
    rw [dif_pos h3, h4]; exact F.apply_zero _
  rw [h5]
  funext w
  change ρ x w = x.1 w
  by_cases hw : w ∈ E
  · simp only [ρ, hw, if_true, h1, h2]; norm_num
  · simp only [ρ, hw, if_false]; exact (hoff x w hw).symm
end OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1.H3 := by
  intro N X E _ hcon hEX
  exact OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1_H3.h3 N X E hcon hEX
