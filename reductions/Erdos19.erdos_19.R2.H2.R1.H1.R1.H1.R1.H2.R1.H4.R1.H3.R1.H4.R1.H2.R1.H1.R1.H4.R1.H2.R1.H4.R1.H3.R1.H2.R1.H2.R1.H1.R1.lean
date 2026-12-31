import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-! Split single heavy cid 5 into 2 balanced batch subsets. -/

open private getCanonH5 checkOneM0 checkCidEmpty CidCovered cidCovered_of_forall from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
open private sub1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
open E19H3VAL

private def CoveredKeys (ks : List (Nat × Nat)) : Prop :=
  ∀ p ∈ ks, ∃ ws : List Nat, let (s, _, _, adj5, auts) := getCanonH5 5; checkOneM0 s p.1 adj5 p.2 auts ws = true

private def ks1 : List (Nat × Nat) := [(5,51),(5,50),(5,49),(6,46),(6,45),(6,44),(6,43),(6,42),(6,41),(6,40),(6,39),(6,38),(6,37),(6,36),(6,35),(6,34),(6,33)]
def H1 : Prop := CoveredKeys ks1

private def ks2 : List (Nat × Nat) := [(4,60),(4,58),(4,57),(4,56),(4,54),(4,53),(4,52),(4,51),(4,50),(4,49),(4,48),(5,60),(5,58),(5,57),(5,56),(5,54),(5,53),(5,52),(5,48),(5,46),(5,45),(5,44),(5,43),(5,42),(5,41),(5,40),(5,39),(5,38),(5,37),(5,36),(5,35),(5,34),(5,33),(6,60),(6,58),(6,57),(6,56),(6,54),(6,53),(6,52),(6,51),(6,50),(6,49),(6,48)]
def H2 : Prop := CoveredKeys ks2

private def k_5 : List (Nat × Nat) := [(4,60),(4,58),(4,57),(4,56),(4,54),(4,53),(4,52),(4,51),(4,50),(4,49),(4,48),(5,60),(5,58),(5,57),(5,56),(5,54),(5,53),(5,52),(5,51),(5,50),(5,49),(5,48),(5,46),(5,45),(5,44),(5,43),(5,42),(5,41),(5,40),(5,39),(5,38),(5,37),(5,36),(5,35),(5,34),(5,33),(6,60),(6,58),(6,57),(6,56),(6,54),(6,53),(6,52),(6,51),(6,50),(6,49),(6,48),(6,46),(6,45),(6,44),(6,43),(6,42),(6,41),(6,40),(6,39),(6,38),(6,37),(6,36),(6,35),(6,34),(6,33)]
set_option maxHeartbeats 0 in
private lemma te_5 : checkCidEmpty 5 k_5 = true := by decide +kernel
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 cid hcid
  simp only [sub1, List.mem_cons, List.not_mem_nil, or_false] at hcid
  subst hcid
  refine cidCovered_of_forall 5 k_5 (fun p hp => ?_) te_5
  have hsub : k_5 ⊆ ks1 ++ ks2 := by decide +kernel
  have hpm := hsub hp
  simp only [List.mem_append] at hpm
  rcases hpm with h | h
  · exact h1 p h
  · exact h2 p h

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
