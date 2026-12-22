import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G ω d hω _ hlt hd2
  by_cases hadj_ex : ∃ v w : V, G.Adj v w
  · exfalso
    obtain ⟨v, w, hadj⟩ := hadj_ex
    have hne : v ≠ w := G.ne_of_adj hadj
    let s : Finset V := {v, w}
    have hs : G.IsClique (s : Set V) := by
      intro x hx y hy hxy
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hxy
    have hcard : s.card = 2 := Finset.card_pair hne
    have h2le_e : (2 : ℕ∞) ≤ G.ecliqueNum := by
      unfold SimpleGraph.ecliqueNum
      refine le_iSup₂_of_le s hs ?_
      rw [hcard]
      rfl
    rw [hω] at h2le_e
    have h2le : 2 ≤ ω := by exact_mod_cast h2le_e
    omega
  · have hpos : 0 < (ω + d + 2) / 2 := by omega
    exact ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, hpos⟩)
      (fun {v w} hvw _ => False.elim (hadj_ex ⟨v, w, hvw⟩))⟩
