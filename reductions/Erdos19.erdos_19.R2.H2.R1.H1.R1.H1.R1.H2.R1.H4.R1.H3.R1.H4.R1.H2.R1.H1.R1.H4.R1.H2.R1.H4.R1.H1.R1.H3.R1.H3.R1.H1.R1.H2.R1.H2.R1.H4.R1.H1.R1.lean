import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
open private CertTree checkBucket checkC0Child checkBucket_c0_14 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1

def H1 : Prop :=
  (∃ t : CertTree, checkC0Child 1 10 0 2 0 0 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 0 2 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 0 4 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 0 6 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 1 1 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 1 3 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 1 5 t = true)

def H2 : Prop :=
  (∃ t : CertTree, checkC0Child 1 10 0 2 2 0 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 2 2 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 2 4 t = true)

def H3 : Prop :=
  (∃ t : CertTree, checkC0Child 1 10 0 2 2 6 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 3 1 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 3 3 t = true) ∧ (∃ t : CertTree, checkC0Child 1 10 0 2 3 5 t = true)

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3
  rcases h1 with ⟨⟨t0, ht0⟩, ⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩, ⟨t4, ht4⟩, ⟨t5, ht5⟩, ⟨t6, ht6⟩⟩
  rcases h2 with ⟨⟨t7, ht7⟩, ⟨t8, ht8⟩, ⟨t9, ht9⟩⟩
  rcases h3 with ⟨⟨t10, ht10⟩, ⟨t11, ht11⟩, ⟨t12, ht12⟩, ⟨t13, ht13⟩⟩
  exact ⟨_, checkBucket_c0_14 1 10 0 2 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
