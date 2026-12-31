import OMAStatements.S_mo_232949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  refine ⟨?_, ?_⟩
  · intro D _ _ a b ha hb h
    have hm : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨Ideal.mem_span_singleton'.2 ⟨b, mul_comm _ _⟩, Ideal.mem_span_singleton'.2 ⟨a, rfl⟩⟩
    rw [h] at hm
    exact mul_ne_zero ha hb (by simpa using hm)
  · intro R _ _
    constructor
    · intro H
      refine ⟨?_, ?_⟩
      · intro hmax
        have h1 : (1 : R) ∈ (⊥ : Ideal R) := hmax (bot_le : (⊥ : Ideal R) ≤ ⊤) Submodule.mem_top
        simp at h1
      · intro I J hIJ
        by_contra hc
        rw [not_or] at hc
        obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc.1
        obtain ⟨b, hbJ, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc.2
        apply H a b ha hb
        rw [eq_bot_iff, ← hIJ]
        exact inf_le_inf ((Ideal.span_singleton_le_iff_mem _).2 haI) ((Ideal.span_singleton_le_iff_mem _).2 hbJ)
    · intro H a b ha hb h
      rcases H.2 h with h1 | h1
      · exact ha (by simpa using h1)
      · exact hb (by simpa using h1)
