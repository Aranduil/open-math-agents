import OMAReductions.R_opg_erdos_szekeres_conjecture_R3_H2_R2_H1_R1
import Mathlib
-- Credit: @benfavre

namespace OMA.Esz33

abbrev Pt := EuclideanSpace ℝ (Fin 2)

noncomputable def key (v : Pt) : ℝ ×ₗ ℝ := toLex (v 0, v 1)

lemma key_inj : Function.Injective key := by
  intro v w h
  have h0 : v 0 = w 0 := congrArg (fun z => (ofLex z).1) h
  have h1 : v 1 = w 1 := congrArg (fun z => (ofLex z).2) h
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem key_thm : ∀ Z : Finset Pt, Z.card = 33 →
    ∃ (p : Fin 33 → Pt) (M : ℝ), 0 < M ∧ (∀ i, p i ∈ Z) ∧
      (∀ i j, i < j → p i 0 < p j 0 ∨ (p i 0 = p j 0 ∧ p i 1 < p j 1)) ∧
      StrictMono (fun i => M * p i 0 + p i 1) := by
  intro Z hZ
  classical
  letI : LinearOrder Pt := LinearOrder.lift' key key_inj
  set e := Z.orderIsoOfFin hZ with he
  set p : Fin 33 → Pt := fun i => (e i : Pt) with hp
  have hmem : ∀ i, p i ∈ Z := fun i => (e i).2
  have hlex : ∀ i j : Fin 33, i < j →
      p i 0 < p j 0 ∨ (p i 0 = p j 0 ∧ p i 1 < p j 1) := by
    intro i j hij
    have : p i < p j := e.strictMono hij
    have hk : key (p i) < key (p j) := this
    rw [key, key, Prod.Lex.lt_iff] at hk
    exact hk
  set C : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun ij : Fin 33 × Fin 33 =>
      if h : p ij.1 0 < p ij.2 0 then (p ij.1 1 - p ij.2 1) / (p ij.2 0 - p ij.1 0) else 0)
    with hC
  refine ⟨p, max 1 (C + 1), lt_of_lt_of_le one_pos (le_max_left _ _), hmem, hlex, ?_⟩
  intro i j hij
  rcases hlex i j hij with hx | ⟨hx, hy⟩
  · show max 1 (C + 1) * p i 0 + p i 1 < max 1 (C + 1) * p j 0 + p j 1
    have hgap : 0 < p j 0 - p i 0 := sub_pos.mpr hx
    have hle : (p i 1 - p j 1) / (p j 0 - p i 0) ≤ C := by
      have h2 := Finset.le_sup' (f := fun ij : Fin 33 × Fin 33 =>
        if h : p ij.1 0 < p ij.2 0 then (p ij.1 1 - p ij.2 1) / (p ij.2 0 - p ij.1 0) else 0)
        (Finset.mem_univ (i, j))
      rw [dif_pos hx] at h2
      rw [← hC] at h2
      exact h2
    have hM : (p i 1 - p j 1) / (p j 0 - p i 0) < max 1 (C + 1) :=
      lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith) (le_max_right 1 (C + 1)))
    rw [div_lt_iff₀ hgap] at hM
    nlinarith [hM]
  · show max 1 (C + 1) * p i 0 + p i 1 < max 1 (C + 1) * p j 0 + p j 1
    rw [hx]
    linarith

end OMA.Esz33

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2_H1_R1.H1 :=
  OMA.Esz33.key_thm
