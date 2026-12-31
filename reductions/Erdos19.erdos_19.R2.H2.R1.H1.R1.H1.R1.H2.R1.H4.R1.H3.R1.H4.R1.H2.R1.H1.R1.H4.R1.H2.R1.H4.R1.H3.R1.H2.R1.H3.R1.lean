import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-! Split H3 of P4.H4.R1.H3.R1.H2.R1 into three balanced cid subsets. -/

open private CidCovered cids2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
open E19H3VAL

private def sub1 : List Nat := [10]
def H1 : Prop := ∀ cid ∈ sub1, CidCovered cid

private def sub2 : List Nat := [1, 12, 23, 48, 51, 60, 75]
def H2 : Prop := ∀ cid ∈ sub2, CidCovered cid

private def sub3 : List Nat := [2, 6, 30, 34, 37, 46, 56, 63, 69]
def H3 : Prop := ∀ cid ∈ sub3, CidCovered cid

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 cid hcid
  simp only [cids2, List.mem_cons, List.not_mem_nil, or_false] at hcid
  rcases hcid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 1 (by decide)
  · exact h3 2 (by decide)
  · exact h3 6 (by decide)
  · exact h1 10 (by decide)
  · exact h2 12 (by decide)
  · exact h2 23 (by decide)
  · exact h3 30 (by decide)
  · exact h3 34 (by decide)
  · exact h3 37 (by decide)
  · exact h3 46 (by decide)
  · exact h2 48 (by decide)
  · exact h2 51 (by decide)
  · exact h3 56 (by decide)
  · exact h2 60 (by decide)
  · exact h3 63 (by decide)
  · exact h3 69 (by decide)
  · exact h2 75 (by decide)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
