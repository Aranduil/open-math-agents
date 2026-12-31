import OMAStatements.S_mo_152889_c2

namespace OMA.R_mo_152889_c2_R1

open OMA.S_mo_152889_c2

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] (q : Form), equivalentOver R q q

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] (q r : Form), equivalentOver R q r → equivalentOver R r q

def H3 : Prop :=
  ∃ s : Finset (Form × Form), ∀ q r : Form,
    primitivePositive q → primitivePositive r → sameGenus q r →
    ¬ equivalentOver ℤ q r → represented q = represented r →
    ∃ t ∈ s, equivalentOver ℤ q t.1 ∧ equivalentOver ℤ r t.2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_152889_c2.main := by
  intro _h1 _h2 h3
  exact h3

end OMA.R_mo_152889_c2_R1
