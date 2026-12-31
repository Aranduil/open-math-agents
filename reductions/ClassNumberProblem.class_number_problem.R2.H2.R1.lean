import OMAReductions.R_ClassNumberProblem_class_number_problem_R2

-- Reduction ClassNumberProblem.class_number_problem.R2.H2.R1 of step ClassNumberProblem.class_number_problem.R2.H2
-- Credit: @Gonhog-Creator

/-!
Residue split mod 4 of the odd squarefree case of the real quadratic
class number one problem: an odd squarefree d > 1 satisfies
d mod 4 = 1 or d mod 4 = 3, the two cases that also distinguish the
ring of integers Z[(1+sqrt d)/2] from Z[sqrt d]. Each child is the
class-number-one infinitude on its own residue class; either alone
closes the leaf.
-/

namespace OMA.R_ClassNumberProblem_class_number_problem_R2_H2_R1

/-- The d mod 4 = 1 case. -/
def H1 : Prop := Set.Infinite {d : ℤ | Squarefree d ∧ d > 1 ∧
    ClassNumberProblem.IsClassNumberOne d ∧ d % 4 = 1}

/-- The d mod 4 = 3 case. -/
def H2 : Prop := Set.Infinite {d : ℤ | Squarefree d ∧ d > 1 ∧
    ClassNumberProblem.IsClassNumberOne d ∧ d % 4 = 3}

theorem main : H1 → H2 → OMA.R_ClassNumberProblem_class_number_problem_R2.H2 := by
  intro h1 _h2
  exact h1.mono fun d hd => ⟨hd.1, hd.2.1, hd.2.2.1, by
      have h4 : d % 4 = 1 := hd.2.2.2
      omega⟩

end OMA.R_ClassNumberProblem_class_number_problem_R2_H2_R1
