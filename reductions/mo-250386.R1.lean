import OMAStatements.S_mo_250386

-- Credit: @bigdegenenergy
namespace OMA.R_mo_250386_R1

open scoped Manifold ContDiff
open OMA.S_mo_250386 (OrientedAtlas HasSmoothDegree IsInflexible HasOnlyTrivialCircleAction)

/-- On a smooth circle product, rotations give a nontrivial action and doubling the
circle coordinate gives a self-map of absolute degree two. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : OrientedAtlas n M),
    (∃ (k : ℕ) (N : Type) (t : TopologicalSpace N),
      letI := t
      ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin k)) N,
        letI := c
        IsManifold (𝓡 k) ∞ N ∧ Nonempty (M ≃ₘ^∞⟮𝓡 n, (𝓡 1).prod (𝓡 k)⟯ (Circle × N))) →
    (¬ HasOnlyTrivialCircleAction n M) ∧
      ∃ (f : M → M) (d : ℤ), HasSmoothDegree n M A f d ∧ |d| = 2

/-- The two universal implications are now tested only on manifolds with no smooth
circle-product splitting. -/
def H2 : Prop :=
  (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : OrientedAtlas n M),
    (¬ ∃ (k : ℕ) (N : Type) (t : TopologicalSpace N),
      letI := t
      ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin k)) N,
        letI := c
        IsManifold (𝓡 k) ∞ N ∧ Nonempty (M ≃ₘ^∞⟮𝓡 n, (𝓡 1).prod (𝓡 k)⟯ (Circle × N))) →
    IsInflexible n M A → HasOnlyTrivialCircleAction n M) ∨
  (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : OrientedAtlas n M),
    (¬ ∃ (k : ℕ) (N : Type) (t : TopologicalSpace N),
      letI := t
      ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin k)) N,
        letI := c
        IsManifold (𝓡 k) ∞ N ∧ Nonempty (M ≃ₘ^∞⟮𝓡 n, (𝓡 1).prod (𝓡 k)⟯ (Circle × N))) →
    HasOnlyTrivialCircleAction n M → IsInflexible n M A)

theorem main : H1 → H2 → type_of% @OMA.S_mo_250386.main := by
  classical
  intro hSplit hRest
  unfold H2 at hRest
  rcases hRest with hab | hba
  · left
    intro n M _ _ _ _ _ _ _ A ha
    by_cases hns : ¬ ∃ (k : ℕ) (N : Type) (t : TopologicalSpace N),
      letI := t
      ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin k)) N,
        letI := c
        IsManifold (𝓡 k) ∞ N ∧ Nonempty (M ≃ₘ^∞⟮𝓡 n, (𝓡 1).prod (𝓡 k)⟯ (Circle × N))
    · exact hab n M A hns ha
    · obtain ⟨_, f, d, hd, hAbs⟩ := hSplit n M A (not_not.mp hns)
      rcases ha f hd.1 d hd with h | h | h <;> rw [h] at hAbs <;> norm_num at hAbs
  · right
    intro n M _ _ _ _ _ _ _ A hb
    by_cases hns : ¬ ∃ (k : ℕ) (N : Type) (t : TopologicalSpace N),
      letI := t
      ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin k)) N,
        letI := c
        IsManifold (𝓡 k) ∞ N ∧ Nonempty (M ≃ₘ^∞⟮𝓡 n, (𝓡 1).prod (𝓡 k)⟯ (Circle × N))
    · exact hba n M A hns hb
    · exact ((hSplit n M A (not_not.mp hns)).1 hb).elim

end OMA.R_mo_250386_R1
