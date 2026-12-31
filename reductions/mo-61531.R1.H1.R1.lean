import OMAReductions.R_mo_61531_R1
import Mathlib

/-!
# Step `mo-61531.R1.H1`: membership in NP versus NP-hardness

`H1` of that reduction is `IsNPComplete` for the language of cubic graphs with a paired-factor structure.
Since `IsNPComplete L` unfolds to a **conclusion-conjunction**

    InNP L  ∧  ∀ K, InNP K → ∃ reduce, PolyTime id reduce ∧ ∀ x, x ∈ K ↔ reduce x ∈ L,

it splits into the two standard halves of an NP-completeness proof:

* `H1` — **membership**: `InNP L`, i.e. a polynomial-time verifier exists. Usually the easy half: guess the
  witness (here a paired-factor structure) and check it.
* `H2` — **hardness**: every `K ∈ NP` many-one reduces to `L`. This is where the gadget construction lives,
  and it says nothing about whether `L` is itself in NP.

Neither half implies the other: an NP-hard language outside NP satisfies `H2` and fails `H1`, and a language in
`P ⊆ NP` satisfies `H1` and fails `H2` unless `P = NP`. `main` is the pair constructor.
-/

-- Reduction mo-61531.R1.H1.R1 of step mo-61531.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_61531_R1_H1_R1

open OMA.S_mo_61531

/-- Membership half: the cubic paired-factor language is in NP. -/
def H1 : Prop :=
  InNP {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = graphCode G ∧ Regular G 3 ∧ PairedFactors G}

/-- Hardness half: every NP language many-one reduces to it. -/
def H2 : Prop :=
  ∀ K : Set (List Bool), InNP K →
    ∃ reduce : List Bool → List Bool, PolyTime id reduce ∧
      ∀ x, (x ∈ K ↔ reduce x ∈ {y | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        y = graphCode G ∧ Regular G 3 ∧ PairedFactors G})

theorem main : H1 → H2 → OMA.R_mo_61531_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_61531_R1_H1_R1
