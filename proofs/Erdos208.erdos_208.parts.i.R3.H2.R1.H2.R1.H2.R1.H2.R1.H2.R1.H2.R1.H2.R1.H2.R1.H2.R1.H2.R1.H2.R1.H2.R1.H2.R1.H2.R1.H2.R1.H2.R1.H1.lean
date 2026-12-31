import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Erdős 208 (i) — Apache-2.0. Ported and reorganized for Lean 4.33.1.
Short-interval argument adapted from Max Guillabert, max-otc/crx-erdos-208,
Solution.lean, following Granville. The statement and the squarefree sequence
are imported from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
Joint radical bound and its dependencies from OpenAI, openai/math, lean/OAI
@ 0a7d702ba75db81ba09de7600adeefcd637588c1, via the rational specialization
used in Peilin Liu's jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851
and the shared Erdos873 Lean 4.33.1 port. Arithmetic and tensor lemmas from
lefttosolve2/open-math-agents ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Original modules are indicated in the text.
-/

open NumberField MvPolynomial Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

-- Over the rationals every integral shift is an integer. A constant
-- polynomial at the zero shift has every prescribed higher jet zero.

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  by
    intro s hs
    let D : ℝ := 1 + (s : ℝ)
    have hD : 1 ≤ D := by unfold D; simp
    have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    have hB := one_le_mul_of_one_le_of_one_le hs' hD
    refine ⟨1, by decide, s * D, hB, ?_⟩
    intro y J hJ hy
    let a := Rat.ringOfIntegersEquiv y
    have ha : (a : ℚ) = y := Rat.ringOfIntegersEquiv_apply_coe y
    refine ⟨s, le_rfl, D, le_rfl, le_rfl, MvPolynomial.C a, ?_, ?_, fun _ => 0, ?_, ?_⟩
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    · obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
      rw [MvPolynomial.norm_C, ← v.map_intCast, ha]
      exact (hy v).trans (exp_le_exp.mpr (le_add_of_nonneg_right (zero_le_one.trans hB)))
    · intro i
      refine ⟨0, 1, one_ne_zero, by simp, fun v => ?_⟩
      change v 0 ≤ Real.exp D ∧ v 1 ≤ Real.exp D
      rw [map_zero, map_one]
      exact ⟨(exp_pos _).le, one_le_exp (zero_le_one.trans hD)⟩
    · intro α hα
      rw [hasse_C]
      split
      · rw [eval₂Hom_C]
        exact ha
      · exact map_zero _
