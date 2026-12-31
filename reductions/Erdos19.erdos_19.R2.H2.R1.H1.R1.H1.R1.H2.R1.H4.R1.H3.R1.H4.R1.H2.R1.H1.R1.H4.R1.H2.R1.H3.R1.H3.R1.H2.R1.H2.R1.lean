import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Split P4.H3.R1.H3.R1.H2.R1.H2 (k=6 C_4 low orbits 0..14) into three memory-safe certificate batches. -/

open private PackedStream checkOrbits orbits4Lo from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
open E19K6Cert

private lemma checkOrbits_append {m : Nat} {o1 o2 : List (Nat × Nat)}
    {c1 c2 : List PackedStream}
    (h1 : checkOrbits m o1 c1 = true)
    (h2 : checkOrbits m o2 c2 = true) :
    checkOrbits m (o1 ++ o2) (c1 ++ c2) = true := by
  unfold checkOrbits at h1 h2 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  rw [List.zip_append h1.1, List.all_append, h1.2, h2.2]; rfl

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ certs : List PackedStream, checkOrbits 4 (orbits4Lo.take 13) certs = true

def H2 : Prop :=
  ∃ certs : List PackedStream, checkOrbits 4 ((orbits4Lo.drop 13).take 1) certs = true

def H3 : Prop :=
  ∃ certs : List PackedStream, checkOrbits 4 (orbits4Lo.drop 14) certs = true

private lemma orbits4Lo_split3 :
    orbits4Lo.take 13 ++ (orbits4Lo.drop 13).take 1 ++ orbits4Lo.drop 14 = orbits4Lo := by
  decide +kernel

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨c1, h1⟩ ⟨c2, h2⟩ ⟨c3, h3⟩
  refine ⟨c1 ++ c2 ++ c3, ?_⟩
  rw [← orbits4Lo_split3]
  exact checkOrbits_append (checkOrbits_append h1 h2) h3

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
