import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2 (G3 ∧ G4) into 4 balanced quarters. -/
open private G3 G4 cm01 cny2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
open B13Decide
private def qL1 : List (Nat × Nat × Nat × Nat) := [(18,17,0,0), (0,0,1,1), (0,1,0,2), (0,4,1,2), (0,17,1,1), (0,20,0,0), (0,21,2,0), (6,5,1,2), (6,9,2,2), (6,17,0,0), (6,21,1,2), (16,20,1,1), (18,20,1,2), (20,24,1,0), (20,25,0,2), (20,25,1,1), (0,0,1,2), (0,4,2,1), (0,17,1,2), (0,20,1,0), (0,21,2,1), (6,17,1,1), (6,21,2,0), (6,21,2,1), (16,5,0,0), (16,17,0,1), (16,20,1,2), (18,20,2,1), (20,24,0,1), (20,25,1,2), (0,0,2,0), (0,4,2,2), (0,16,2,0), (0,17,2,1), (0,21,2,2), (6,5,2,1), (6,9,0,0), (6,17,1,2), (6,21,2,2), (16,20,0,1), (16,20,2,1), (18,20,2,2), (18,21,0,0), (20,25,1,0), (20,25,2,1)]
private def qL2 : List (Nat × Nat × Nat × Nat) := [(0,0,2,1), (0,5,0,1), (0,17,2,2), (6,17,1,0), (6,24,1,1), (6,25,2,0), (16,5,1,1), (16,16,1,0), (16,17,0,0), (16,20,2,2), (18,21,0,1), (18,21,1,1), (20,25,2,2), (0,0,2,2), (0,5,1,1), (0,17,0,2), (0,20,0,1), (6,5,2,2), (6,9,0,2), (6,17,2,1), (6,21,0,2), (6,24,0,0), (6,24,1,2), (16,5,1,2), (16,20,1,0), (16,21,0,0), (16,21,0,1), (18,21,1,2), (22,25,0,1), (0,1,0,1), (0,5,1,2), (0,20,0,2), (0,21,0,0), (6,5,2,0), (6,17,2,2), (6,24,0,1), (6,24,0,2), (6,24,2,1), (6,25,0,1), (16,5,2,1), (16,16,0,0), (16,21,1,0), (18,21,2,1), (22,25,0,2), (0,1,1,0), (0,5,2,0), (0,5,2,1), (0,20,1,1), (6,5,0,0), (6,17,0,1), (6,24,2,0), (6,24,2,2), (16,5,2,2), (16,21,1,1), (18,20,2,0), (18,21,0,2), (18,21,2,2), (20,24,0,2), (22,25,1,0)]
private def qL3 : List (Nat × Nat × Nat × Nat) := [(0,1,1,1), (0,5,0,2), (0,5,2,2), (0,20,1,2), (6,5,0,2), (6,5,1,0), (6,9,1,1), (6,20,0,1), (6,20,0,2), (6,20,1,1), (6,21,1,0), (6,25,1,1), (16,16,1,1), (16,21,1,2), (18,20,0,0), (20,25,2,0), (22,25,1,1), (0,1,1,2), (0,16,0,1), (0,20,2,1), (6,20,0,0), (6,20,1,2), (6,21,0,1), (6,25,0,2), (6,25,1,2), (16,5,0,1), (16,16,1,2), (16,16,2,0), (16,21,0,2), (16,21,2,1), (18,17,0,2), (20,25,0,0), (22,25,1,2), (0,1,2,1), (0,5,1,0), (0,16,1,0), (0,20,2,2), (6,9,1,2), (6,20,2,0), (6,20,2,1), (6,25,2,1), (16,16,2,1), (16,17,0,2), (16,20,0,2), (16,21,2,2), (18,17,2,0), (18,20,1,0), (20,24,0,0), (22,25,0,0), (22,25,2,0), (0,1,2,2), (0,16,0,0), (0,16,1,1), (0,17,2,0), (0,21,0,1), (6,20,1,0), (6,21,0,0), (6,24,1,0), (6,25,2,2), (16,5,0,2), (16,16,2,2), (18,17,1,1), (18,21,1,0), (20,24,2,0), (22,25,2,1)]
private def qL4 : List (Nat × Nat × Nat × Nat) := [(0,0,0,0), (0,4,0,1), (0,16,1,2), (0,17,0,0), (0,21,0,2), (6,9,2,0), (6,17,0,2), (6,25,0,0), (16,17,1,1), (16,17,2,0), (18,17,1,2), (18,20,0,1), (18,21,2,0), (20,24,1,1), (22,25,2,2), (0,0,0,1), (0,1,2,0), (0,4,0,2), (0,5,0,0), (0,16,2,1), (0,20,2,0), (0,21,1,0), (6,5,1,1), (6,9,0,1), (6,9,2,1), (6,20,2,2), (16,17,1,0), (16,17,1,2), (16,20,0,0), (18,17,1,0), (18,17,2,1), (20,24,1,2), (20,25,0,1), (0,0,0,2), (0,1,0,0), (0,4,0,0), (0,4,1,0), (0,16,2,2), (0,21,1,1), (6,9,1,0), (6,21,1,1), (6,25,1,0), (16,16,0,1), (16,17,2,1), (16,20,2,0), (16,21,2,0), (18,17,0,1), (18,17,2,2), (20,24,2,1), (0,0,1,0), (0,4,1,1), (0,4,2,0), (0,16,0,2), (0,17,0,1), (0,17,1,0), (0,21,1,2), (6,5,0,1), (6,17,2,0), (16,5,1,0), (16,5,2,0), (16,16,0,2), (16,17,2,2), (18,20,0,2), (18,20,1,1), (20,24,2,2)]

def H1 : Prop := qL1.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H2 : Prop := qL2.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H3 : Prop := qL3.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H4 : Prop := qL4.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  have hq1 : ∀ t ∈ qL1, cm01 t.1 t.2.1 t.2.2.1 t.2.2.2 = false := fun t ht => by simpa using List.all_eq_true.mp h1 t ht
  have hq2 : ∀ t ∈ qL2, cm01 t.1 t.2.1 t.2.2.1 t.2.2.2 = false := fun t ht => by simpa using List.all_eq_true.mp h2 t ht
  have hq3 : ∀ t ∈ qL3, cm01 t.1 t.2.1 t.2.2.1 t.2.2.2 = false := fun t ht => by simpa using List.all_eq_true.mp h3 t ht
  have hq4 : ∀ t ∈ qL4, cm01 t.1 t.2.1 t.2.2.1 t.2.2.2 = false := fun t ht => by simpa using List.all_eq_true.mp h4 t ht
  have h_6_5 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 6 5 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq2 (6,5,0,0) (by decide)
    · exact hq4 (6,5,0,1) (by decide)
    · exact hq3 (6,5,0,2) (by decide)
    · exact hq3 (6,5,1,0) (by decide)
    · exact hq4 (6,5,1,1) (by decide)
    · exact hq1 (6,5,1,2) (by decide)
    · exact hq2 (6,5,2,0) (by decide)
    · exact hq1 (6,5,2,1) (by decide)
    · exact hq2 (6,5,2,2) (by decide)
  have h_6_9 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 6 9 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq1 (6,9,0,0) (by decide)
    · exact hq4 (6,9,0,1) (by decide)
    · exact hq2 (6,9,0,2) (by decide)
    · exact hq4 (6,9,1,0) (by decide)
    · exact hq3 (6,9,1,1) (by decide)
    · exact hq3 (6,9,1,2) (by decide)
    · exact hq4 (6,9,2,0) (by decide)
    · exact hq4 (6,9,2,1) (by decide)
    · exact hq1 (6,9,2,2) (by decide)
  have h_6_17 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 6 17 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq1 (6,17,0,0) (by decide)
    · exact hq2 (6,17,0,1) (by decide)
    · exact hq4 (6,17,0,2) (by decide)
    · exact hq2 (6,17,1,0) (by decide)
    · exact hq1 (6,17,1,1) (by decide)
    · exact hq1 (6,17,1,2) (by decide)
    · exact hq4 (6,17,2,0) (by decide)
    · exact hq2 (6,17,2,1) (by decide)
    · exact hq2 (6,17,2,2) (by decide)
  have h_6_20 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 6 20 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (6,20,0,0) (by decide)
    · exact hq3 (6,20,0,1) (by decide)
    · exact hq3 (6,20,0,2) (by decide)
    · exact hq3 (6,20,1,0) (by decide)
    · exact hq3 (6,20,1,1) (by decide)
    · exact hq3 (6,20,1,2) (by decide)
    · exact hq3 (6,20,2,0) (by decide)
    · exact hq3 (6,20,2,1) (by decide)
    · exact hq4 (6,20,2,2) (by decide)
  have h_6_21 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 6 21 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (6,21,0,0) (by decide)
    · exact hq3 (6,21,0,1) (by decide)
    · exact hq2 (6,21,0,2) (by decide)
    · exact hq3 (6,21,1,0) (by decide)
    · exact hq4 (6,21,1,1) (by decide)
    · exact hq1 (6,21,1,2) (by decide)
    · exact hq1 (6,21,2,0) (by decide)
    · exact hq1 (6,21,2,1) (by decide)
    · exact hq1 (6,21,2,2) (by decide)
  have h_6_24 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 6 24 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq2 (6,24,0,0) (by decide)
    · exact hq2 (6,24,0,1) (by decide)
    · exact hq2 (6,24,0,2) (by decide)
    · exact hq3 (6,24,1,0) (by decide)
    · exact hq2 (6,24,1,1) (by decide)
    · exact hq2 (6,24,1,2) (by decide)
    · exact hq2 (6,24,2,0) (by decide)
    · exact hq2 (6,24,2,1) (by decide)
    · exact hq2 (6,24,2,2) (by decide)
  have h_6_25 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 6 25 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq4 (6,25,0,0) (by decide)
    · exact hq2 (6,25,0,1) (by decide)
    · exact hq3 (6,25,0,2) (by decide)
    · exact hq4 (6,25,1,0) (by decide)
    · exact hq3 (6,25,1,1) (by decide)
    · exact hq3 (6,25,1,2) (by decide)
    · exact hq2 (6,25,2,0) (by decide)
    · exact hq3 (6,25,2,1) (by decide)
    · exact hq3 (6,25,2,2) (by decide)
  have h_20_24 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 20 24 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (20,24,0,0) (by decide)
    · exact hq1 (20,24,0,1) (by decide)
    · exact hq2 (20,24,0,2) (by decide)
    · exact hq1 (20,24,1,0) (by decide)
    · exact hq4 (20,24,1,1) (by decide)
    · exact hq4 (20,24,1,2) (by decide)
    · exact hq3 (20,24,2,0) (by decide)
    · exact hq4 (20,24,2,1) (by decide)
    · exact hq4 (20,24,2,2) (by decide)
  have h_20_25 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 20 25 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (20,25,0,0) (by decide)
    · exact hq4 (20,25,0,1) (by decide)
    · exact hq1 (20,25,0,2) (by decide)
    · exact hq1 (20,25,1,0) (by decide)
    · exact hq1 (20,25,1,1) (by decide)
    · exact hq1 (20,25,1,2) (by decide)
    · exact hq3 (20,25,2,0) (by decide)
    · exact hq1 (20,25,2,1) (by decide)
    · exact hq2 (20,25,2,2) (by decide)
  have h_22_25 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 22 25 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (22,25,0,0) (by decide)
    · exact hq2 (22,25,0,1) (by decide)
    · exact hq2 (22,25,0,2) (by decide)
    · exact hq2 (22,25,1,0) (by decide)
    · exact hq3 (22,25,1,1) (by decide)
    · exact hq3 (22,25,1,2) (by decide)
    · exact hq3 (22,25,2,0) (by decide)
    · exact hq3 (22,25,2,1) (by decide)
    · exact hq4 (22,25,2,2) (by decide)
  have h_0_0 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 0 0 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq4 (0,0,0,0) (by decide)
    · exact hq4 (0,0,0,1) (by decide)
    · exact hq4 (0,0,0,2) (by decide)
    · exact hq4 (0,0,1,0) (by decide)
    · exact hq1 (0,0,1,1) (by decide)
    · exact hq1 (0,0,1,2) (by decide)
    · exact hq1 (0,0,2,0) (by decide)
    · exact hq2 (0,0,2,1) (by decide)
    · exact hq2 (0,0,2,2) (by decide)
  have h_0_1 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 0 1 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq4 (0,1,0,0) (by decide)
    · exact hq2 (0,1,0,1) (by decide)
    · exact hq1 (0,1,0,2) (by decide)
    · exact hq2 (0,1,1,0) (by decide)
    · exact hq3 (0,1,1,1) (by decide)
    · exact hq3 (0,1,1,2) (by decide)
    · exact hq4 (0,1,2,0) (by decide)
    · exact hq3 (0,1,2,1) (by decide)
    · exact hq3 (0,1,2,2) (by decide)
  have h_0_4 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 0 4 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq4 (0,4,0,0) (by decide)
    · exact hq4 (0,4,0,1) (by decide)
    · exact hq4 (0,4,0,2) (by decide)
    · exact hq4 (0,4,1,0) (by decide)
    · exact hq4 (0,4,1,1) (by decide)
    · exact hq1 (0,4,1,2) (by decide)
    · exact hq4 (0,4,2,0) (by decide)
    · exact hq1 (0,4,2,1) (by decide)
    · exact hq1 (0,4,2,2) (by decide)
  have h_0_5 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 0 5 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq4 (0,5,0,0) (by decide)
    · exact hq2 (0,5,0,1) (by decide)
    · exact hq3 (0,5,0,2) (by decide)
    · exact hq3 (0,5,1,0) (by decide)
    · exact hq2 (0,5,1,1) (by decide)
    · exact hq2 (0,5,1,2) (by decide)
    · exact hq2 (0,5,2,0) (by decide)
    · exact hq2 (0,5,2,1) (by decide)
    · exact hq3 (0,5,2,2) (by decide)
  have h_0_16 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 0 16 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (0,16,0,0) (by decide)
    · exact hq3 (0,16,0,1) (by decide)
    · exact hq4 (0,16,0,2) (by decide)
    · exact hq3 (0,16,1,0) (by decide)
    · exact hq3 (0,16,1,1) (by decide)
    · exact hq4 (0,16,1,2) (by decide)
    · exact hq1 (0,16,2,0) (by decide)
    · exact hq4 (0,16,2,1) (by decide)
    · exact hq4 (0,16,2,2) (by decide)
  have h_0_17 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 0 17 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq4 (0,17,0,0) (by decide)
    · exact hq4 (0,17,0,1) (by decide)
    · exact hq2 (0,17,0,2) (by decide)
    · exact hq4 (0,17,1,0) (by decide)
    · exact hq1 (0,17,1,1) (by decide)
    · exact hq1 (0,17,1,2) (by decide)
    · exact hq3 (0,17,2,0) (by decide)
    · exact hq1 (0,17,2,1) (by decide)
    · exact hq2 (0,17,2,2) (by decide)
  have h_0_20 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 0 20 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq1 (0,20,0,0) (by decide)
    · exact hq2 (0,20,0,1) (by decide)
    · exact hq2 (0,20,0,2) (by decide)
    · exact hq1 (0,20,1,0) (by decide)
    · exact hq2 (0,20,1,1) (by decide)
    · exact hq3 (0,20,1,2) (by decide)
    · exact hq4 (0,20,2,0) (by decide)
    · exact hq3 (0,20,2,1) (by decide)
    · exact hq3 (0,20,2,2) (by decide)
  have h_0_21 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 0 21 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq2 (0,21,0,0) (by decide)
    · exact hq3 (0,21,0,1) (by decide)
    · exact hq4 (0,21,0,2) (by decide)
    · exact hq4 (0,21,1,0) (by decide)
    · exact hq4 (0,21,1,1) (by decide)
    · exact hq4 (0,21,1,2) (by decide)
    · exact hq1 (0,21,2,0) (by decide)
    · exact hq1 (0,21,2,1) (by decide)
    · exact hq1 (0,21,2,2) (by decide)
  have h_16_5 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 16 5 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq1 (16,5,0,0) (by decide)
    · exact hq3 (16,5,0,1) (by decide)
    · exact hq3 (16,5,0,2) (by decide)
    · exact hq4 (16,5,1,0) (by decide)
    · exact hq2 (16,5,1,1) (by decide)
    · exact hq2 (16,5,1,2) (by decide)
    · exact hq4 (16,5,2,0) (by decide)
    · exact hq2 (16,5,2,1) (by decide)
    · exact hq2 (16,5,2,2) (by decide)
  have h_16_16 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 16 16 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq2 (16,16,0,0) (by decide)
    · exact hq4 (16,16,0,1) (by decide)
    · exact hq4 (16,16,0,2) (by decide)
    · exact hq2 (16,16,1,0) (by decide)
    · exact hq3 (16,16,1,1) (by decide)
    · exact hq3 (16,16,1,2) (by decide)
    · exact hq3 (16,16,2,0) (by decide)
    · exact hq3 (16,16,2,1) (by decide)
    · exact hq3 (16,16,2,2) (by decide)
  have h_16_17 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 16 17 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq2 (16,17,0,0) (by decide)
    · exact hq1 (16,17,0,1) (by decide)
    · exact hq3 (16,17,0,2) (by decide)
    · exact hq4 (16,17,1,0) (by decide)
    · exact hq4 (16,17,1,1) (by decide)
    · exact hq4 (16,17,1,2) (by decide)
    · exact hq4 (16,17,2,0) (by decide)
    · exact hq4 (16,17,2,1) (by decide)
    · exact hq4 (16,17,2,2) (by decide)
  have h_16_20 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 16 20 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq4 (16,20,0,0) (by decide)
    · exact hq1 (16,20,0,1) (by decide)
    · exact hq3 (16,20,0,2) (by decide)
    · exact hq2 (16,20,1,0) (by decide)
    · exact hq1 (16,20,1,1) (by decide)
    · exact hq1 (16,20,1,2) (by decide)
    · exact hq4 (16,20,2,0) (by decide)
    · exact hq1 (16,20,2,1) (by decide)
    · exact hq2 (16,20,2,2) (by decide)
  have h_16_21 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 16 21 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq2 (16,21,0,0) (by decide)
    · exact hq2 (16,21,0,1) (by decide)
    · exact hq3 (16,21,0,2) (by decide)
    · exact hq2 (16,21,1,0) (by decide)
    · exact hq2 (16,21,1,1) (by decide)
    · exact hq3 (16,21,1,2) (by decide)
    · exact hq4 (16,21,2,0) (by decide)
    · exact hq3 (16,21,2,1) (by decide)
    · exact hq3 (16,21,2,2) (by decide)
  have h_18_17 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 18 17 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq1 (18,17,0,0) (by decide)
    · exact hq4 (18,17,0,1) (by decide)
    · exact hq3 (18,17,0,2) (by decide)
    · exact hq4 (18,17,1,0) (by decide)
    · exact hq3 (18,17,1,1) (by decide)
    · exact hq4 (18,17,1,2) (by decide)
    · exact hq3 (18,17,2,0) (by decide)
    · exact hq4 (18,17,2,1) (by decide)
    · exact hq4 (18,17,2,2) (by decide)
  have h_18_20 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 18 20 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (18,20,0,0) (by decide)
    · exact hq4 (18,20,0,1) (by decide)
    · exact hq4 (18,20,0,2) (by decide)
    · exact hq3 (18,20,1,0) (by decide)
    · exact hq4 (18,20,1,1) (by decide)
    · exact hq1 (18,20,1,2) (by decide)
    · exact hq2 (18,20,2,0) (by decide)
    · exact hq1 (18,20,2,1) (by decide)
    · exact hq1 (18,20,2,2) (by decide)
  have h_18_21 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 18 21 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq1 (18,21,0,0) (by decide)
    · exact hq2 (18,21,0,1) (by decide)
    · exact hq2 (18,21,0,2) (by decide)
    · exact hq3 (18,21,1,0) (by decide)
    · exact hq2 (18,21,1,1) (by decide)
    · exact hq2 (18,21,1,2) (by decide)
    · exact hq4 (18,21,2,0) (by decide)
    · exact hq2 (18,21,2,1) (by decide)
    · exact hq2 (18,21,2,2) (by decide)
  refine ⟨⟨?_, ?_, h_22_25⟩, ⟨?_, ?_, ?_⟩⟩
  · intro m1 p0 p1 hm1 hp0 hp1
    rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h_6_5 p0 p1 hp0 hp1
    · exact h_6_9 p0 p1 hp0 hp1
    · exact h_6_17 p0 p1 hp0 hp1
    · exact h_6_20 p0 p1 hp0 hp1
    · exact h_6_21 p0 p1 hp0 hp1
    · exact h_6_24 p0 p1 hp0 hp1
    · exact h_6_25 p0 p1 hp0 hp1
  · intro m1 p0 p1 hm1 hp0 hp1
    rcases hm1 with rfl | rfl
    · exact h_20_24 p0 p1 hp0 hp1
    · exact h_20_25 p0 p1 hp0 hp1
  · intro m1 p0 p1 hm1 hp0 hp1
    rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h_0_0 p0 p1 hp0 hp1
    · exact h_0_1 p0 p1 hp0 hp1
    · exact h_0_4 p0 p1 hp0 hp1
    · exact h_0_5 p0 p1 hp0 hp1
    · exact h_0_16 p0 p1 hp0 hp1
    · exact h_0_17 p0 p1 hp0 hp1
    · exact h_0_20 p0 p1 hp0 hp1
    · exact h_0_21 p0 p1 hp0 hp1
  · intro m1 p0 p1 hm1 hp0 hp1
    rcases hm1 with rfl | rfl | rfl | rfl | rfl
    · exact h_16_5 p0 p1 hp0 hp1
    · exact h_16_16 p0 p1 hp0 hp1
    · exact h_16_17 p0 p1 hp0 hp1
    · exact h_16_20 p0 p1 hp0 hp1
    · exact h_16_21 p0 p1 hp0 hp1
  · intro m1 p0 p1 hm1 hp0 hp1
    rcases hm1 with rfl | rfl | rfl
    · exact h_18_17 p0 p1 hp0 hp1
    · exact h_18_20 p0 p1 hp0 hp1
    · exact h_18_21 p0 p1 hp0 hp1
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
