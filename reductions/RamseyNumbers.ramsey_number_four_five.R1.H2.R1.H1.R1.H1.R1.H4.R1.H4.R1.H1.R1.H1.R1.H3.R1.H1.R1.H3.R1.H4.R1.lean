import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1

open OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop := ∀ i, 116 ≤ i → i < 118 → indexedRefutations.choose i
def H2 : Prop := ∀ i, 118 ≤ i → i < 121 → indexedRefutations.choose i
def H3 : Prop := ∀ i, 121 ≤ i → i < 125 → indexedRefutations.choose i
def H4 : Prop := ∀ i, 125 ≤ i → i < 129 → indexedRefutations.choose i

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  exact (joinRanges (joinRanges (joinRanges h1 h2) h3) h4)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
