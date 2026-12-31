import OMAStatements.S_benzenoid_zero_flux_minimises_huckel_energy

/-!
A split by whether reflection cuts can cover a set of marked edges whose removal
leaves a forest. It proves nothing by itself.

Use one proper two-colouring and one symmetric marking of vertex pairs. For each
marked edge, a cut must separate its ends and pair the two sides, reversing colours
and preserving adjacency and marks within the sides. Crossing edges must join
partners and have the same colour on the left. On unmarked edges heights differ,
and each vertex has at most one lower unmarked neighbour.

The reflection method is due to E. H. Lieb (1994). Theorem 1.4 of N. Macris and
B. Nachtergaele (1996) already implies zero-flux optimality for six straight arms
of alternating positive lengths around a central cell. The geometric verification
for these examples is on paper only.
-/

namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R2

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

/-- Zero phase maximises traceAbs for benzenoids admitting such a marking and reflection cuts. -/
def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H →
    (∃ (s : verts H → Bool) (F : verts H → verts H → Prop) (h : verts H → ℕ),
      (∀ u v : verts H, IsEdge H u v → s u ≠ s v) ∧
      (∀ u v, F u v → F v u) ∧
      (∀ u v : verts H, IsEdge H u v → F u v →
        ∃ (n : ℕ) (e : Fin n ⊕ Fin n ≃ verts H),
          (∀ i j, IsEdge H (e (.inl i)) (e (.inl j)) ↔
            IsEdge H (e (.inr i)) (e (.inr j))) ∧
          (∀ i j, F (e (.inl i)) (e (.inl j)) ↔ F (e (.inr i)) (e (.inr j))) ∧
          (∀ i, s (e (.inr i)) = !(s (e (.inl i)))) ∧
          (∀ i j, IsEdge H (e (.inl i)) (e (.inr j)) →
            i = j ∧ s (e (.inl i)) = true) ∧
          (∃ i j, (u = e (.inl i) ∧ v = e (.inr j)) ∨
            (v = e (.inl i) ∧ u = e (.inr j)))) ∧
      (∀ u v : verts H, IsEdge H u v → ¬ F u v → h u ≠ h v) ∧
      (∀ u v w : verts H, IsEdge H u v → ¬ F u v → h v < h u →
        IsEdge H u w → ¬ F u w → h w < h u → v = w)) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

/-- Zero phase maximises traceAbs for benzenoids without such a marking and reflection cuts. -/
def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H →
    ¬ (∃ (s : verts H → Bool) (F : verts H → verts H → Prop) (h : verts H → ℕ),
      (∀ u v : verts H, IsEdge H u v → s u ≠ s v) ∧
      (∀ u v, F u v → F v u) ∧
      (∀ u v : verts H, IsEdge H u v → F u v →
        ∃ (n : ℕ) (e : Fin n ⊕ Fin n ≃ verts H),
          (∀ i j, IsEdge H (e (.inl i)) (e (.inl j)) ↔
            IsEdge H (e (.inr i)) (e (.inr j))) ∧
          (∀ i j, F (e (.inl i)) (e (.inl j)) ↔ F (e (.inr i)) (e (.inr j))) ∧
          (∀ i, s (e (.inr i)) = !(s (e (.inl i)))) ∧
          (∀ i j, IsEdge H (e (.inl i)) (e (.inr j)) →
            i = j ∧ s (e (.inl i)) = true) ∧
          (∃ i j, (u = e (.inl i) ∧ v = e (.inr j)) ∨
            (v = e (.inl i) ∧ u = e (.inr j)))) ∧
      (∀ u v : verts H, IsEdge H u v → ¬ F u v → h u ≠ h v) ∧
      (∀ u v w : verts H, IsEdge H u v → ¬ F u v → h v < h u →
        IsEdge H u w → ¬ F u w → h w < h u → v = w)) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

theorem main : H1 → H2 → type_of% @OMA.S_benzenoid_zero_flux_minimises_huckel_energy.main := by
  intro h₁ h₂ H hH
  exact Classical.byCases (h₁ H hH) (h₂ H hH)

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R2
