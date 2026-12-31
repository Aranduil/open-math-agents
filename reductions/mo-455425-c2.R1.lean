import OMAStatements.S_mo_455425_c2

/-!
# Reduction of decidability of rational polynomial bijections generating F_2

Extracts non-generativity when the first polynomial is the empty list (zero
map) and symmetry of GeneratesFree from the decidability statement.
-/

namespace OMA.R_mo_455425_c2_R1

open OMA.S_mo_455425_c2

def H1 : Prop := ∀ g : ℝ → ℝ, ¬ GeneratesFree (polyVal []) g

def H2 : Prop := ∀ f g : ℝ → ℝ, GeneratesFree f g → GeneratesFree g f

def H3 : Prop :=
  (∀ g : ℝ → ℝ, ¬ GeneratesFree (polyVal []) g) →
  (∀ f g : ℝ → ℝ, GeneratesFree f g → GeneratesFree g f) →
  ComputablePred
    (fun p : List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) => GeneratesFree (polyVal p.1) (polyVal p.2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_455425_c2.main := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_mo_455425_c2_R1
