import OMAReductions.R_mo_161287_R1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace UnitClique161287

open OMA.S_mo_161287

theorem no_four_unit_points (p : Fin 4 → Plane)
    (h : Pairwise fun i j => dist (p i) (p j) = 1) : False := by
  let v (i : Fin 3) := p i.succ - p 0
  have hv (i : Fin 3) : ‖v i‖ = 1 := by
    rw [show ‖v i‖ = dist (p i.succ) (p 0) by rfl]
    exact h (Fin.succ_ne_zero i)
  have hi (i j : Fin 3) : inner ℝ (v i) (v j) = if i = j then 1 else (1 / 2 : ℝ) := by
    by_cases hij : i = j
    · subst j
      simp [real_inner_self_eq_norm_sq, hv]
    · have hdist : ‖v i - v j‖ = 1 := by
        dsimp [v]
        rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
        exact h (fun he => hij ((Fin.succ_injective 3) he))
      have hsq := norm_sub_sq_real (v i) (v j)
      rw [hdist, hv i, hv j] at hsq
      rw [if_neg hij]
      linarith
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hsum (j : Fin 3) : ∑ k, f k * inner ℝ (v j) (v k) = 0 := by
      have hh := congrArg (inner ℝ (v j)) hf
      simpa only [inner_sum, inner_smul_right, inner_zero_right, smul_eq_mul] using hh
    have h₀ := hsum 0
    have h₁ := hsum 1
    have h₂ := hsum 2
    norm_num [Fin.sum_univ_three, hi, Fin.ext_iff] at h₀ h₁ h₂
    fin_cases i
    · change f 0 = 0
      linarith
    · change f 1 = 0
      linarith
    · change f 2 = 0
      linarith
  have hrank := hli.fintype_card_le_finrank
  have hn : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [Fintype.card_fin, hn] at hrank
  omega

end UnitClique161287

open OMA.S_mo_161287 UnitClique161287

theorem OMA.solution : OMA.R_mo_161287_R1.H2 := by
  intro n G p hp
  rw [SimpleGraph.cliqueFree_iff]
  constructor
  intro e
  apply no_four_unit_points (fun i => p (e i))
  intro i j hij
  exact hp _ _ (e.toHom.map_adj (by simpa using hij))
