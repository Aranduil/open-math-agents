import OMAStatements.S_opg_outward_reloid_of_composition_vs_composition_of_outward_reloids

open Filter Set OMA.S_opg_outward_reloid_of_composition_vs_composition_of_outward_reloids in
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_outward_reloid_of_composition_vs_composition_of_outward_reloids.main) := by
  intro h
  let f (X : Set ℕ) (Y : Set Unit) := X.Infinite ∧ () ∈ Y
  let g (Y : Set Unit) (Z : Set ℕ) := () ∈ Y ∧ Z.Infinite
  have hf : IsFuncoid f := by simp [IsFuncoid, f, infinite_union, or_and_right, and_or_left]
  have hg : IsFuncoid g := by simp [IsFuncoid, g, infinite_union, or_and_right, and_or_left]
  have h5 : map (fun n : ℕ => (n, ())) cofinite ≤ rldOut f := le_generate_iff.2 fun K a =>
    by_contra fun b => let ⟨⟨_, ()⟩, c, d⟩ := a _ univ ⟨b, trivial⟩; c.1 d
  have h6 : map (fun n : ℕ => ((), n)) cofinite ≤ rldOut g := le_generate_iff.2 fun K a =>
    by_contra fun b => let ⟨⟨(), _⟩, c, d⟩ := a univ _ ⟨trivial, b⟩; c.2 d
  have h9 : {p : ℕ × ℕ | p.1 ≠ p.2} ∈ rldOut (fcdComp g f) := mem_generate_of_mem fun X Z a => by
    have ⟨x, hx⟩ := ((a ∅).resolve_right (by simp [g])).1.nonempty
    have ⟨z, hz, e⟩ := (((a univ).resolve_left (by simp [f])).2.sdiff (finite_singleton x)).nonempty
    exact ⟨(x, z), ⟨hx, hz⟩, Ne.symm e⟩
  have diag : map (fun n : ℕ => (n,n)) cofinite ≤ rldComp (rldOut g) (rldOut f) :=
    le_generate_iff.2 fun _ ⟨_, a, _, b, e⟩ =>
      e ▸ mem_of_superset (inter_mem (h5 a) (h6 b)) fun _ ⟨p, q⟩ => ⟨(), p, q⟩
  simpa [mem_map] using diag (h ℕ Unit ℕ f g hf hg h9)
