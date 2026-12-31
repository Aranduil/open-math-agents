import OMAStatements.S_oeis_a095029

-- Reduction oeis-a095029.R1 of A095029: An example of a (v,k,lambda)=(21,5,1) cyclic difference set.
-- Credit: @adavidzh

namespace OMA.R_oeis_a095029_R1
open OMA.S_oeis_a095029

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (D : Finset G) (n : ℕ), Nonempty G → IsPlanarDifferenceSet D n → IsPrimePow n

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (D : Finset G) (n : ℕ), ¬ Nonempty G → IsPlanarDifferenceSet D n → IsPrimePow n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a095029.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 _inst2 D n
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 _inst2 D n hc
  · exact @h2 G _inst1 _inst2 D n hc

end OMA.R_oeis_a095029_R1
