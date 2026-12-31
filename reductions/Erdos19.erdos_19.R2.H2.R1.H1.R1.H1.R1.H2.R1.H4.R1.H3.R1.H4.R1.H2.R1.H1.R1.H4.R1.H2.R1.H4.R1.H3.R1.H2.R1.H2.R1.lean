import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-! Split H2 of P4.H4.R1.H3.R1.H2.R1 into three balanced cid subsets. -/

open private CidCovered cids1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
open E19H3VAL

private def sub1 : List Nat := [5]
def H1 : Prop := ∀ cid ∈ sub1, CidCovered cid

private def sub2 : List Nat := [8, 11, 19, 31, 40, 47, 61, 73, 74]
def H2 : Prop := ∀ cid ∈ sub2, CidCovered cid

private def sub3 : List Nat := [7, 16, 24, 28, 32, 35, 38, 71, 72]
def H3 : Prop := ∀ cid ∈ sub3, CidCovered cid

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 cid hcid
  simp only [cids1, List.mem_cons, List.not_mem_nil, or_false] at hcid
  rcases hcid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 5 (by decide)
  · exact h3 7 (by decide)
  · exact h2 8 (by decide)
  · exact h2 11 (by decide)
  · exact h3 16 (by decide)
  · exact h2 19 (by decide)
  · exact h3 24 (by decide)
  · exact h3 28 (by decide)
  · exact h2 31 (by decide)
  · exact h3 32 (by decide)
  · exact h3 35 (by decide)
  · exact h3 38 (by decide)
  · exact h2 40 (by decide)
  · exact h2 47 (by decide)
  · exact h2 61 (by decide)
  · exact h3 71 (by decide)
  · exact h3 72 (by decide)
  · exact h2 73 (by decide)
  · exact h2 74 (by decide)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
