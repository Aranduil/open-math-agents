import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
/-! Proof of H3.R1.H1: dpE0 and tbl4E0 soundness table checks. -/
open private DpE0Ok allUp dpE0 dpE0StepOk tbl4E0
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

namespace Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H1_Proof
open A0E0Decide

private theorem d_999 :
    allUp 2 2 (fun mc' => allUp 5 0 (fun mp' => allUp 5 0 (fun t' =>
      allUp 17 0 (fun P' => allUp 13 0 (fun R' => Nat.ble (dpE0 mc' mp' t' P' R') 999))))) = true := by
  decide +kernel
private theorem d_s0 : dpE0StepOk 0 = true := by decide +kernel
private theorem d_s1 : dpE0StepOk 1 = true := by decide +kernel
private theorem d_s2 : dpE0StepOk 2 = true := by decide +kernel
private theorem d_s3 : dpE0StepOk 3 = true := by decide +kernel
private theorem d_eq :
    allUp 2 2 (fun mc => allUp 5 0 (fun mp => allUp 17 0 (fun P => allUp 13 0 (fun R =>
      Nat.ble (tbl4E0 mc mp P R) (dpE0 mc mp 4 P R))))) = true := by decide +kernel
private theorem d_mR :
    allUp 2 2 (fun mc => allUp 5 0 (fun mp => allUp 17 0 (fun P => allUp 12 0 (fun R =>
      Nat.ble (tbl4E0 mc mp P (R + 1)) (tbl4E0 mc mp P R))))) = true := by decide +kernel
private theorem d_mM :
    allUp 5 0 (fun mp => allUp 17 0 (fun P => allUp 13 0 (fun R =>
      Nat.ble (tbl4E0 3 mp P R) (tbl4E0 2 mp P R)))) = true := by decide +kernel

end Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H1_Proof

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 :=
  ⟨Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H1_Proof.d_999, Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H1_Proof.d_s0, Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H1_Proof.d_s1,
   Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H1_Proof.d_s2, Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H1_Proof.d_s3, Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H1_Proof.d_eq,
   Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H1_Proof.d_mR, Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H1_Proof.d_mM⟩
