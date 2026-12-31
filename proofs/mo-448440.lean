import OMAStatements.S_mo_448440
import Mathlib

open OMA.S_mo_448440 in
theorem OMA.solution : type_of% @OMA.S_mo_448440.main := by
  intro G _ _ hb H hH r hr
  have hstep : ∀ k, k ∈ retractChainLengths H →
      k + 1 ∈ retractChainLengths (⊤ : Subgroup G) := by
    rintro k ⟨hk, L, hL0, hL⟩
    refine ⟨by omega, fun i => match i with | 0 => ⊤ | n + 1 => L n, rfl, ?_⟩
    intro i hi
    cases i with
    | zero =>
      show IsProperRetract (L 0) ⊤
      rw [hL0]
      exact ⟨hH, r.comp (Subgroup.subtype ⊤), fun x => hr x⟩
    | succ j => exact hL j (by omega)
  have hne : (retractChainLengths H).Nonempty :=
    ⟨1, le_refl 1, fun _ => H, rfl, fun i hi => by omega⟩
  have hbH : BddAbove (retractChainLengths H) := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun k hk => by have := hB (hstep k hk); omega⟩
  have hmem := Nat.sSup_mem hne hbH
  have hle := le_csSup hb (hstep _ hmem)
  unfold retractChainLength
  omega
