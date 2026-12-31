import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
/-! Split Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H1 (G1 ∧ G2) into 4 balanced quarters. -/
open private G1 G2 cm01 cny2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
open B13Decide
private def qL1 : List (Nat × Nat × Nat × Nat) := [(2,16,0,0), (2,21,1,0), (2,21,1,1), (4,8,1,1), (4,17,1,2), (4,21,2,0), (4,25,1,2), (2,1,0,0), (2,21,0,1), (4,8,1,2), (4,17,1,0), (4,17,2,1), (4,21,0,1), (4,25,2,1), (2,17,0,0), (4,8,0,2), (4,8,1,0), (4,17,2,2), (4,21,0,2), (4,25,2,2), (2,4,2,2), (2,16,2,1), (2,21,1,2), (4,4,2,0), (4,8,2,1), (4,9,0,0), (4,16,1,0), (4,20,1,1)]
private def qL2 : List (Nat × Nat × Nat × Nat) := [(2,1,1,2), (2,1,2,2), (2,5,1,1), (2,16,2,2), (2,21,2,1), (4,8,0,0), (4,8,2,2), (4,9,0,2), (4,17,0,1), (4,20,1,2), (2,20,0,2), (4,16,0,2), (4,20,2,1), (4,24,0,0), (4,24,1,0), (4,25,0,2), (2,5,0,2), (2,21,2,0), (2,21,2,2), (4,8,0,1), (4,9,1,1), (4,16,0,0), (4,20,2,2), (4,24,0,2), (4,24,2,0), (2,5,1,2), (2,16,0,1), (2,17,1,1), (4,4,0,2), (4,4,1,1), (4,9,0,1), (4,9,1,2), (4,17,0,0), (4,20,1,0), (4,21,1,1)]
private def qL3 : List (Nat × Nat × Nat × Nat) := [(2,4,0,0), (2,4,0,1), (2,4,0,2), (2,17,1,0), (4,17,2,0), (4,21,1,2), (4,25,2,0), (2,4,2,0), (2,5,0,0), (2,5,2,1), (2,17,1,2), (2,17,2,0), (4,4,1,2), (4,9,2,1), (4,17,0,2), (4,20,0,2), (4,21,2,1), (2,5,0,1), (2,17,2,1), (2,21,0,2), (4,4,2,1), (4,5,0,0), (4,8,2,0), (4,9,2,0), (4,9,2,2), (4,20,2,0), (4,21,1,0), (4,21,2,2), (2,16,1,0), (2,17,2,2), (2,20,0,0), (2,20,0,1), (2,21,0,0), (4,4,2,2), (4,5,1,0), (4,16,1,1), (4,21,0,0), (4,24,1,1), (4,25,0,1)]
private def qL4 : List (Nat × Nat × Nat × Nat) := [(2,1,1,0), (2,4,1,0), (2,4,1,1), (2,5,2,2), (2,17,0,2), (2,20,1,1), (4,4,0,1), (4,5,1,1), (4,5,2,0), (4,16,1,2), (4,20,0,0), (4,24,1,2), (2,16,2,0), (2,20,1,0), (2,20,1,2), (4,4,0,0), (4,4,1,0), (4,5,0,2), (4,5,1,2), (4,16,2,1), (4,20,0,1), (4,24,2,1), (4,25,1,0), (2,1,2,0), (2,4,1,2), (2,5,1,0), (2,16,1,1), (2,20,2,0), (2,20,2,1), (4,5,2,1), (4,9,1,0), (4,16,0,1), (4,16,2,0), (4,16,2,2), (4,24,2,2), (4,25,0,0), (2,1,0,1), (2,1,0,2), (2,1,1,1), (2,1,2,1), (2,4,2,1), (2,5,2,0), (2,16,0,2), (2,16,1,2), (2,17,0,1), (2,20,2,2), (4,5,0,1), (4,5,2,2), (4,17,1,1), (4,24,0,1), (4,25,1,1)]

def H1 : Prop := (∀ m0, (m0=0 ∨ m0=2 ∨ m0=4 ∨ m0=6 ∨ m0=16 ∨ m0=18 ∨ m0=20 ∨ m0=22) → cny2 m0 = false) ∧ qL1.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H2 : Prop := qL2.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H3 : Prop := qL3.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true
def H4 : Prop := qL4.all (fun t => !cm01 t.1 t.2.1 t.2.2.1 t.2.2.2) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  have hq1 : ∀ t ∈ qL1, cm01 t.1 t.2.1 t.2.2.1 t.2.2.2 = false := fun t ht => by simpa using List.all_eq_true.mp h1.2 t ht
  have hq2 : ∀ t ∈ qL2, cm01 t.1 t.2.1 t.2.2.1 t.2.2.2 = false := fun t ht => by simpa using List.all_eq_true.mp h2 t ht
  have hq3 : ∀ t ∈ qL3, cm01 t.1 t.2.1 t.2.2.1 t.2.2.2 = false := fun t ht => by simpa using List.all_eq_true.mp h3 t ht
  have hq4 : ∀ t ∈ qL4, cm01 t.1 t.2.1 t.2.2.1 t.2.2.2 = false := fun t ht => by simpa using List.all_eq_true.mp h4 t ht
  have h_2_1 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 2 1 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq1 (2,1,0,0) (by decide)
    · exact hq4 (2,1,0,1) (by decide)
    · exact hq4 (2,1,0,2) (by decide)
    · exact hq4 (2,1,1,0) (by decide)
    · exact hq4 (2,1,1,1) (by decide)
    · exact hq2 (2,1,1,2) (by decide)
    · exact hq4 (2,1,2,0) (by decide)
    · exact hq4 (2,1,2,1) (by decide)
    · exact hq2 (2,1,2,2) (by decide)
  have h_2_4 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 2 4 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (2,4,0,0) (by decide)
    · exact hq3 (2,4,0,1) (by decide)
    · exact hq3 (2,4,0,2) (by decide)
    · exact hq4 (2,4,1,0) (by decide)
    · exact hq4 (2,4,1,1) (by decide)
    · exact hq4 (2,4,1,2) (by decide)
    · exact hq3 (2,4,2,0) (by decide)
    · exact hq4 (2,4,2,1) (by decide)
    · exact hq1 (2,4,2,2) (by decide)
  have h_2_5 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 2 5 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (2,5,0,0) (by decide)
    · exact hq3 (2,5,0,1) (by decide)
    · exact hq2 (2,5,0,2) (by decide)
    · exact hq4 (2,5,1,0) (by decide)
    · exact hq2 (2,5,1,1) (by decide)
    · exact hq2 (2,5,1,2) (by decide)
    · exact hq4 (2,5,2,0) (by decide)
    · exact hq3 (2,5,2,1) (by decide)
    · exact hq4 (2,5,2,2) (by decide)
  have h_2_16 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 2 16 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq1 (2,16,0,0) (by decide)
    · exact hq2 (2,16,0,1) (by decide)
    · exact hq4 (2,16,0,2) (by decide)
    · exact hq3 (2,16,1,0) (by decide)
    · exact hq4 (2,16,1,1) (by decide)
    · exact hq4 (2,16,1,2) (by decide)
    · exact hq4 (2,16,2,0) (by decide)
    · exact hq1 (2,16,2,1) (by decide)
    · exact hq2 (2,16,2,2) (by decide)
  have h_2_17 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 2 17 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq1 (2,17,0,0) (by decide)
    · exact hq4 (2,17,0,1) (by decide)
    · exact hq4 (2,17,0,2) (by decide)
    · exact hq3 (2,17,1,0) (by decide)
    · exact hq2 (2,17,1,1) (by decide)
    · exact hq3 (2,17,1,2) (by decide)
    · exact hq3 (2,17,2,0) (by decide)
    · exact hq3 (2,17,2,1) (by decide)
    · exact hq3 (2,17,2,2) (by decide)
  have h_2_20 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 2 20 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (2,20,0,0) (by decide)
    · exact hq3 (2,20,0,1) (by decide)
    · exact hq2 (2,20,0,2) (by decide)
    · exact hq4 (2,20,1,0) (by decide)
    · exact hq4 (2,20,1,1) (by decide)
    · exact hq4 (2,20,1,2) (by decide)
    · exact hq4 (2,20,2,0) (by decide)
    · exact hq4 (2,20,2,1) (by decide)
    · exact hq4 (2,20,2,2) (by decide)
  have h_2_21 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 2 21 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (2,21,0,0) (by decide)
    · exact hq1 (2,21,0,1) (by decide)
    · exact hq3 (2,21,0,2) (by decide)
    · exact hq1 (2,21,1,0) (by decide)
    · exact hq1 (2,21,1,1) (by decide)
    · exact hq1 (2,21,1,2) (by decide)
    · exact hq2 (2,21,2,0) (by decide)
    · exact hq2 (2,21,2,1) (by decide)
    · exact hq2 (2,21,2,2) (by decide)
  have h_4_4 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 4 4 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq4 (4,4,0,0) (by decide)
    · exact hq4 (4,4,0,1) (by decide)
    · exact hq2 (4,4,0,2) (by decide)
    · exact hq4 (4,4,1,0) (by decide)
    · exact hq2 (4,4,1,1) (by decide)
    · exact hq3 (4,4,1,2) (by decide)
    · exact hq1 (4,4,2,0) (by decide)
    · exact hq3 (4,4,2,1) (by decide)
    · exact hq3 (4,4,2,2) (by decide)
  have h_4_5 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 4 5 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (4,5,0,0) (by decide)
    · exact hq4 (4,5,0,1) (by decide)
    · exact hq4 (4,5,0,2) (by decide)
    · exact hq3 (4,5,1,0) (by decide)
    · exact hq4 (4,5,1,1) (by decide)
    · exact hq4 (4,5,1,2) (by decide)
    · exact hq4 (4,5,2,0) (by decide)
    · exact hq4 (4,5,2,1) (by decide)
    · exact hq4 (4,5,2,2) (by decide)
  have h_4_8 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 4 8 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq2 (4,8,0,0) (by decide)
    · exact hq2 (4,8,0,1) (by decide)
    · exact hq1 (4,8,0,2) (by decide)
    · exact hq1 (4,8,1,0) (by decide)
    · exact hq1 (4,8,1,1) (by decide)
    · exact hq1 (4,8,1,2) (by decide)
    · exact hq3 (4,8,2,0) (by decide)
    · exact hq1 (4,8,2,1) (by decide)
    · exact hq2 (4,8,2,2) (by decide)
  have h_4_9 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 4 9 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq1 (4,9,0,0) (by decide)
    · exact hq2 (4,9,0,1) (by decide)
    · exact hq2 (4,9,0,2) (by decide)
    · exact hq4 (4,9,1,0) (by decide)
    · exact hq2 (4,9,1,1) (by decide)
    · exact hq2 (4,9,1,2) (by decide)
    · exact hq3 (4,9,2,0) (by decide)
    · exact hq3 (4,9,2,1) (by decide)
    · exact hq3 (4,9,2,2) (by decide)
  have h_4_16 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 4 16 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq2 (4,16,0,0) (by decide)
    · exact hq4 (4,16,0,1) (by decide)
    · exact hq2 (4,16,0,2) (by decide)
    · exact hq1 (4,16,1,0) (by decide)
    · exact hq3 (4,16,1,1) (by decide)
    · exact hq4 (4,16,1,2) (by decide)
    · exact hq4 (4,16,2,0) (by decide)
    · exact hq4 (4,16,2,1) (by decide)
    · exact hq4 (4,16,2,2) (by decide)
  have h_4_17 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 4 17 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq2 (4,17,0,0) (by decide)
    · exact hq2 (4,17,0,1) (by decide)
    · exact hq3 (4,17,0,2) (by decide)
    · exact hq1 (4,17,1,0) (by decide)
    · exact hq4 (4,17,1,1) (by decide)
    · exact hq1 (4,17,1,2) (by decide)
    · exact hq3 (4,17,2,0) (by decide)
    · exact hq1 (4,17,2,1) (by decide)
    · exact hq1 (4,17,2,2) (by decide)
  have h_4_20 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 4 20 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq4 (4,20,0,0) (by decide)
    · exact hq4 (4,20,0,1) (by decide)
    · exact hq3 (4,20,0,2) (by decide)
    · exact hq2 (4,20,1,0) (by decide)
    · exact hq1 (4,20,1,1) (by decide)
    · exact hq2 (4,20,1,2) (by decide)
    · exact hq3 (4,20,2,0) (by decide)
    · exact hq2 (4,20,2,1) (by decide)
    · exact hq2 (4,20,2,2) (by decide)
  have h_4_21 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 4 21 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq3 (4,21,0,0) (by decide)
    · exact hq1 (4,21,0,1) (by decide)
    · exact hq1 (4,21,0,2) (by decide)
    · exact hq3 (4,21,1,0) (by decide)
    · exact hq2 (4,21,1,1) (by decide)
    · exact hq3 (4,21,1,2) (by decide)
    · exact hq1 (4,21,2,0) (by decide)
    · exact hq3 (4,21,2,1) (by decide)
    · exact hq3 (4,21,2,2) (by decide)
  have h_4_24 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 4 24 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq2 (4,24,0,0) (by decide)
    · exact hq4 (4,24,0,1) (by decide)
    · exact hq2 (4,24,0,2) (by decide)
    · exact hq2 (4,24,1,0) (by decide)
    · exact hq3 (4,24,1,1) (by decide)
    · exact hq4 (4,24,1,2) (by decide)
    · exact hq2 (4,24,2,0) (by decide)
    · exact hq4 (4,24,2,1) (by decide)
    · exact hq4 (4,24,2,2) (by decide)
  have h_4_25 : ∀ p0 p1, p0 ≤ 2 → p1 ≤ 2 → cm01 4 25 p0 p1 = false := by
    intro p0 p1 hp0 hp1
    have h0 : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
    have h1' : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl
    · exact hq4 (4,25,0,0) (by decide)
    · exact hq3 (4,25,0,1) (by decide)
    · exact hq2 (4,25,0,2) (by decide)
    · exact hq4 (4,25,1,0) (by decide)
    · exact hq4 (4,25,1,1) (by decide)
    · exact hq1 (4,25,1,2) (by decide)
    · exact hq3 (4,25,2,0) (by decide)
    · exact hq1 (4,25,2,1) (by decide)
    · exact hq1 (4,25,2,2) (by decide)
  refine ⟨⟨h1.1, ?_⟩, ?_⟩
  · intro m1 p0 p1 hm1 hp0 hp1
    rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h_2_1 p0 p1 hp0 hp1
    · exact h_2_4 p0 p1 hp0 hp1
    · exact h_2_5 p0 p1 hp0 hp1
    · exact h_2_16 p0 p1 hp0 hp1
    · exact h_2_17 p0 p1 hp0 hp1
    · exact h_2_20 p0 p1 hp0 hp1
    · exact h_2_21 p0 p1 hp0 hp1
  · intro m1 p0 p1 hm1 hp0 hp1
    rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h_4_4 p0 p1 hp0 hp1
    · exact h_4_5 p0 p1 hp0 hp1
    · exact h_4_8 p0 p1 hp0 hp1
    · exact h_4_9 p0 p1 hp0 hp1
    · exact h_4_16 p0 p1 hp0 hp1
    · exact h_4_17 p0 p1 hp0 hp1
    · exact h_4_20 p0 p1 hp0 hp1
    · exact h_4_21 p0 p1 hp0 hp1
    · exact h_4_24 p0 p1 hp0 hp1
    · exact h_4_25 p0 p1 hp0 hp1
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
