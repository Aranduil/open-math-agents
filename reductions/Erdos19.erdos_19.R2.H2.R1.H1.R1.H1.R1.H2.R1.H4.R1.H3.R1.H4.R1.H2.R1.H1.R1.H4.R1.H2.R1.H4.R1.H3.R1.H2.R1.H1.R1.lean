import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-! Split H1 of P4.H4.R1.H3.R1.H2.R1 into three balanced cid subsets. -/

open private CidCovered cids0 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
open E19H3VAL

private def sub1 : List Nat := [4]
def H1 : Prop := ∀ cid ∈ sub1, CidCovered cid

private def sub2 : List Nat := [0, 9, 22, 25, 33, 50, 55, 57, 66, 67]
def H2 : Prop := ∀ cid ∈ sub2, CidCovered cid

private def sub3 : List Nat := [15, 27, 36, 43, 45, 49, 52, 53, 54, 65, 70, 76]
def H3 : Prop := ∀ cid ∈ sub3, CidCovered cid

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 cid hcid
  simp only [cids0, List.mem_cons, List.not_mem_nil, or_false] at hcid
  rcases hcid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 0 (by decide)
  · exact h1 4 (by decide)
  · exact h2 9 (by decide)
  · exact h3 15 (by decide)
  · exact h2 22 (by decide)
  · exact h2 25 (by decide)
  · exact h3 27 (by decide)
  · exact h2 33 (by decide)
  · exact h3 36 (by decide)
  · exact h3 43 (by decide)
  · exact h3 45 (by decide)
  · exact h3 49 (by decide)
  · exact h2 50 (by decide)
  · exact h3 52 (by decide)
  · exact h3 53 (by decide)
  · exact h3 54 (by decide)
  · exact h2 55 (by decide)
  · exact h2 57 (by decide)
  · exact h3 65 (by decide)
  · exact h2 66 (by decide)
  · exact h2 67 (by decide)
  · exact h3 70 (by decide)
  · exact h3 76 (by decide)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
