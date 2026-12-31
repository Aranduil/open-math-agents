import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

open OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop := ∀ i, 10 ≤ i → i < 12 → indexedRefutations.choose i
def H2 : Prop := ∀ i, 12 ≤ i → i < 15 → indexedRefutations.choose i
def H3 : Prop := ∀ i, 15 ≤ i → i < 18 → indexedRefutations.choose i
def H4 : Prop := ∀ i, 18 ≤ i → i < 20 → indexedRefutations.choose i

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  exact (joinRanges (joinRanges (joinRanges h1 h2) h3) h4)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
