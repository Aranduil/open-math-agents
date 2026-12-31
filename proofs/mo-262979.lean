import OMAStatements.S_mo_262979
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262979.main := by
  intro G L P Q G' L' P' _ _ _ _ _ _ _ r d e r' d' D D₀ D₁ H1 H2 H3 H4 H5 H6
  refine ⟨fun a l hl => ⟨(H2 _).2 ⟨l, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [H6, hl]; exact (H3 _).2 ⟨a, rfl⟩
  · intro m hm
    exact ⟨l - m, by simp [hl, hm], by simp⟩
  · constructor
    · rintro ⟨b, hb0, hb⟩
      obtain ⟨s, hs⟩ := (H1 (l - b)).1 (by simp [hb])
      refine ⟨s, H4 ?_⟩
      rw [← H5, hs, map_sub, hl, hb0, sub_zero]
    · rintro ⟨s, rfl⟩
      refine ⟨l - r s, by simp [hl, H5], ?_⟩
      rw [map_sub, (H1 _).2 ⟨s, rfl⟩, sub_zero]
  · intro p hp hD
    obtain ⟨l, rfl⟩ := (H2 p).1 hp
    obtain ⟨a, ha⟩ := (H3 _).1 (by rw [← H6]; exact hD)
    exact ⟨a, l, ha.symm, rfl⟩
