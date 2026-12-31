import OMAStatements.S_mo_136157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_136157.main := by
  intro H _ _ T
  constructor
  · intro h v hv
    set S := OMA.S_mo_136157.orbitSpan T v with hSdef
    have hS : S ≤ S.comap (T : H →ₗ[ℂ] H) := by
      refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun n => ?_)
      show T ((T : H → H)^[n] v) ∈ S
      exact Submodule.subset_span ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩
    have hcl : ∀ x ∈ S.topologicalClosure, T x ∈ S.topologicalClosure := by
      have hle : S ≤ S.topologicalClosure.comap (T : H →ₗ[ℂ] H) :=
        fun x hx => S.le_topologicalClosure (hS hx)
      have hclosed : IsClosed ((S.topologicalClosure.comap (T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
        S.isClosed_topologicalClosure.preimage T.continuous
      intro x hx
      exact Submodule.topologicalClosure_minimal S hle hclosed hx
    rcases h _ S.isClosed_topologicalClosure hcl with h0 | h1
    · exfalso
      apply hv
      have hvS : v ∈ S.topologicalClosure :=
        S.le_topologicalClosure (Submodule.subset_span ⟨0, rfl⟩)
      rw [h0] at hvS
      simpa using hvS
    · exact h1
  · intro h P hP hinv
    by_cases hb : P = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hvP, hv0⟩ := (Submodule.ne_bot_iff P).mp hb
    have hit : ∀ n : ℕ, (T : H → H)^[n] v ∈ P := by
      intro n
      induction n with
      | zero => simpa using hvP
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hinv _ ih
    have hle : OMA.S_mo_136157.orbitSpan T v ≤ P :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hit)
    have hc := Submodule.topologicalClosure_minimal _ hle hP
    rw [h v hv0] at hc
    exact eq_top_iff.mpr hc
