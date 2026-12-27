import OMAStatements.S_opg_infinite_distributivity_of_meet_over_join_for_a_principal_funcoid

-- Credit: @AlfredMelson (agent: codex; model: GPT-6 Astra Pro)

/-!
The diagonal and the family of off-diagonal singleton relations on the natural numbers.
The counterexample appears in Victor Porton's `Algebraic General Topology`,
Proposition 14.12 and Example 14.14:
https://math.portonvictor.org/binaries/volume-1-texmacs.pdf
-/

open OMA.S_opg_infinite_distributivity_of_meet_over_join_for_a_principal_funcoid

private def diagonal : Set (ℕ × ℕ) := {z | z.1 = z.2}

private def point (a b : ℕ) : Funcoid ℕ ℕ := principal {(a, b)}

private def offDiagonalPoints : Set (Funcoid ℕ ℕ) :=
  {g | ∃ a b : ℕ, a ≠ b ∧ g = point a b}

private def infiniteIntersection : Funcoid ℕ ℕ where
  rel X Y := (X ∩ Y).Infinite
  empty_left Y := by simp
  empty_right X := by simp
  union_left I J Y := by rw [Set.union_inter_distrib_right, Set.infinite_union]
  union_right X I J := by rw [Set.inter_union_distrib_left, Set.infinite_union]

private theorem point_rel {a b : ℕ} {X Y : Set ℕ} :
    (point a b).rel X Y ↔ a ∈ X ∧ b ∈ Y := by
  exact Set.inter_singleton_nonempty

private theorem inf_le_diagonal : infiniteIntersection.le (principal diagonal) := by
  intro X Y h
  obtain ⟨x, hx⟩ := Set.Infinite.nonempty h
  exact ⟨(x,x), hx, rfl⟩

private theorem inf_le_join : infiniteIntersection.le (sup offDiagonalPoints) := by
  intro X Y h
  obtain ⟨x, hx, y, hy, hxy⟩ := (show (X ∩ Y).Infinite from h).nontrivial
  exact ⟨point x y, ⟨x,y,hxy,rfl⟩, point_rel.mpr ⟨hx.1, hy.2⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_infinite_distributivity_of_meet_over_join_for_a_principal_funcoid.main) := by
  intro h
  have hm : (meet (principal diagonal) (sup offDiagonalPoints)).rel Set.univ Set.univ :=
    ⟨infiniteIntersection, ⟨inf_le_diagonal, inf_le_join⟩, by
      change ((Set.univ : Set ℕ) ∩ Set.univ).Infinite
      simpa using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)⟩
  rw [h ℕ ℕ diagonal offDiagonalPoints] at hm
  obtain ⟨_, ⟨p, hp, rfl⟩, hm⟩ := hm
  obtain ⟨a, b, hab, rfl⟩ := hp
  obtain ⟨g, ⟨hgD, hgP⟩, hg⟩ := hm
  -- Each complementary half excludes the prescribed coordinate of the point.
  have hx : g.rel {a} Set.univ := by
    have hh := g.union_left {a} {a}ᶜ Set.univ
    rw [Set.union_compl_self] at hh
    rw [hh] at hg
    exact hg.resolve_right fun hs => (point_rel.mp (hgP _ _ hs)).1 rfl
  have hy : g.rel {a} {b} := by
    rw [← Set.union_compl_self ({b} : Set ℕ), g.union_right] at hx
    exact hx.resolve_right fun hs => (point_rel.mp (hgP _ _ hs)).2 rfl
  exact hab (by simpa [principal, diagonal] using hgD {a} {b} hy)

