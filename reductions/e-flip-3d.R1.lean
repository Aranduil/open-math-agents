import OMAStatements.S_e_flip_3d

-- Reduction e-flip-3d.R1 of Is the flip graph of tetrahedralisations of points in R³ connected?
-- Credit: @thatoneguy006
-- Source: https://topp.openproblem.net/p28 and TCS500, TCS-0381.
-- Statement by @TheBeems. Earlier scope notes by @SirMacke and @tygyh,
-- and small-instance and counting experiments by @Allknowingroger.

namespace OMA.R_e_flip_3d_R1

open OMA.S_e_flip_3d

/-- A local counting lemma. The two set differences in a forward flip
contain two and three distinct cells respectively. -/
def H1 : Prop :=
  ∀ (P : Vertices) (T U : Mesh), forwardFlip P T U → U.card = T.card + 1

/-- Connect only the triangulations admitting no legal three-to-two move.
Intermediate triangulations are free to increase or decrease in size. -/
def H2 : Prop :=
  ∀ P : Vertices, 4 ≤ P.card → generalPosition P →
    ∀ T U : Mesh, triangulates P T → triangulates P U →
      (∀ R : Mesh, triangulates P R → ¬ forwardFlip P R T) →
      (∀ R : Mesh, triangulates P R → ¬ forwardFlip P R U) →
      Relation.ReflTransGen (adjacent P) T U

/-- Follow reverse flips until none is available. Only the tetrahedron
count decreases, so this does not require a bound on the number of meshes. -/
lemma descend (step : H1) {P : Vertices} (m : ℕ) (T : Mesh)
    (size : T.card = m) (valid : triangulates P T) :
    ∃ S : Mesh, triangulates P S ∧
      (∀ R : Mesh, triangulates P R → ¬ forwardFlip P R S) ∧
      Relation.ReflTransGen (adjacent P) T S := by
  induction m using Nat.strong_induction_on generalizing T with
  | h m ih =>
    by_cases stop : ∀ R : Mesh, triangulates P R → ¬ forwardFlip P R T
    · exact ⟨T, valid, stop, .refl⟩
    push Not at stop
    obtain ⟨R, hR, move⟩ := stop
    have dec : R.card < m := by
      have count := step P R T move
      omega
    obtain ⟨S, hS, terminal, path⟩ := ih R.card dec R rfl hR
    have edge : adjacent P T R := ⟨valid, hR, Or.inr move⟩
    exact ⟨S, hS, terminal, path.head edge⟩

private lemma reverse_path {P : Vertices} {T U : Mesh}
    (path : Relation.ReflTransGen (adjacent P) T U) :
    Relation.ReflTransGen (adjacent P) U T := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    exact ih.head ⟨edge.2.1, edge.1, edge.2.2.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_e_flip_3d.main := by
  intro step connect P size gp T U hT hU
  obtain ⟨A, hA, stopA, pathA⟩ := descend step T.card T rfl hT
  obtain ⟨B, hB, stopB, pathB⟩ := descend step U.card U rfl hU
  have middle := connect P size gp A B hA hB stopA stopB
  exact (pathA.trans middle).trans (reverse_path pathB)

end OMA.R_e_flip_3d_R1
