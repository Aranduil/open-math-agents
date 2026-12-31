import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1

open OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop := ∀ i, 346 ≤ i → i < 349 → indexedRefutations.choose i
def H2 : Prop := ∀ i, 349 ≤ i → i < 352 → indexedRefutations.choose i
def H3 : Prop := ∀ i, 352 ≤ i → i < 355 → indexedRefutations.choose i
def H4 : Prop := ∀ i, 355 ≤ i → i < 358 → indexedRefutations.choose i

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  exact (joinRanges (joinRanges (joinRanges h1 h2) h3) h4)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
