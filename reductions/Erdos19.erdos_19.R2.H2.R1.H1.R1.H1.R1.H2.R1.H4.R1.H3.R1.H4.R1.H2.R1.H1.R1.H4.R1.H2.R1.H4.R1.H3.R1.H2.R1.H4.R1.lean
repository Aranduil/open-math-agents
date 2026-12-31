import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-! Split H4 of P4.H4.R1.H3.R1.H2.R1 into three balanced cid subsets. -/

open private CidCovered cids3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
open E19H3VAL

private def sub1 : List Nat := [13]
def H1 : Prop := ∀ cid ∈ sub1, CidCovered cid

private def sub2 : List Nat := [3, 21, 42, 44, 64, 68]
def H2 : Prop := ∀ cid ∈ sub2, CidCovered cid

private def sub3 : List Nat := [14, 17, 18, 20, 26, 29, 39, 41, 58, 59, 62]
def H3 : Prop := ∀ cid ∈ sub3, CidCovered cid

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 cid hcid
  simp only [cids3, List.mem_cons, List.not_mem_nil, or_false] at hcid
  rcases hcid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 3 (by decide)
  · exact h1 13 (by decide)
  · exact h3 14 (by decide)
  · exact h3 17 (by decide)
  · exact h3 18 (by decide)
  · exact h3 20 (by decide)
  · exact h2 21 (by decide)
  · exact h3 26 (by decide)
  · exact h3 29 (by decide)
  · exact h3 39 (by decide)
  · exact h3 41 (by decide)
  · exact h2 42 (by decide)
  · exact h2 44 (by decide)
  · exact h3 58 (by decide)
  · exact h3 59 (by decide)
  · exact h3 62 (by decide)
  · exact h2 64 (by decide)
  · exact h2 68 (by decide)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
