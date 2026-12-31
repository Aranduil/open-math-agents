import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-! Split subLeaves4 (leaf 4 split) into three memory-safe certificate batches. -/

open private State PackedStream checkStates c4HiLeaves from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
open private checkStates_append subLeaves4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
open E19K6Cert E19K6Split

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

private abbrev targetList : List State := subLeaves4

def H1 : Prop :=
  ∃ certs : List PackedStream, checkStates (targetList.take 4) certs = true

def H2 : Prop :=
  ∃ certs : List PackedStream, checkStates ((targetList.drop 4).take 10) certs = true

def H3 : Prop :=
  ∃ certs : List PackedStream, checkStates (targetList.drop 14) certs = true

private lemma targetList_split :
    targetList.take 4 ++ (targetList.drop 4).take 10 ++ targetList.drop 14 = targetList := by
  have h1 : targetList.take 4 ++ (targetList.drop 4).take 10 = targetList.take 14 := by
    have := List.take_append_drop 4 (targetList.take 14)
    simpa [List.take_take, List.drop_take] using this
  rw [h1, List.take_append_drop]

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨c1, h1⟩ ⟨c2, h2⟩ ⟨c3, h3⟩
  refine ⟨c1 ++ c2 ++ c3, ?_⟩
  change checkStates targetList (c1 ++ c2 ++ c3) = true; rw [← targetList_split]
  exact checkStates_append (checkStates_append h1 h2) h3

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
