import OMAReductions.R_mo_191889_R3_H4_R1
import Mathlib

open private OMA.R_mo_191889_R3_H4_R1.valid
  OMA.R_mo_191889_R3_H4_R1.primes
  OMA.R_mo_191889_R3_H4_R1.qr
  OMA.R_mo_191889_R3_H4_R1.table
  OMA.R_mo_191889_R3_H4_R1.cover
  from OMAReductions.R_mo_191889_R3_H4_R1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v5 : OMA.R_mo_191889_R3_H4_R1.valid 5 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v7 : OMA.R_mo_191889_R3_H4_R1.valid 7 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v11 : OMA.R_mo_191889_R3_H4_R1.valid 11 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v13 : OMA.R_mo_191889_R3_H4_R1.valid 13 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v17 : OMA.R_mo_191889_R3_H4_R1.valid 17 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v19 : OMA.R_mo_191889_R3_H4_R1.valid 19 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v23 : OMA.R_mo_191889_R3_H4_R1.valid 23 = true := by
  unfold OMA.R_mo_191889_R3_H4_R1.valid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro t ht
  have h : ∀ u : Fin 24, (List.range 23).all (fun i =>
      let row := OMA.R_mo_191889_R3_H4_R1.table 23 >>> ((u.val*23+i)*23)
      (List.range 23).all fun j => row.testBit j || !OMA.R_mo_191889_R3_H4_R1.cover 23 u.val i j) = true := by
    intro u
    fin_cases u <;> decide +kernel
  exact h ⟨t,List.mem_range.mp ht⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v29 : OMA.R_mo_191889_R3_H4_R1.valid 29 = true := by
  unfold OMA.R_mo_191889_R3_H4_R1.valid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro t ht
  have h : ∀ u : Fin 30, (List.range 29).all (fun i =>
      let row := OMA.R_mo_191889_R3_H4_R1.table 29 >>> ((u.val*29+i)*29)
      (List.range 29).all fun j => row.testBit j || !OMA.R_mo_191889_R3_H4_R1.cover 29 u.val i j) = true := by
    intro u
    fin_cases u <;> decide +kernel
  exact h ⟨t,List.mem_range.mp ht⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v31 : OMA.R_mo_191889_R3_H4_R1.valid 31 = true := by
  unfold OMA.R_mo_191889_R3_H4_R1.valid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro t ht
  have h : ∀ u : Fin 32, (List.range 31).all (fun i =>
      let row := OMA.R_mo_191889_R3_H4_R1.table 31 >>> ((u.val*31+i)*31)
      (List.range 31).all fun j => row.testBit j || !OMA.R_mo_191889_R3_H4_R1.cover 31 u.val i j) = true := by
    intro u
    fin_cases u <;> decide +kernel
  exact h ⟨t,List.mem_range.mp ht⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v37 : OMA.R_mo_191889_R3_H4_R1.valid 37 = true := by
  unfold OMA.R_mo_191889_R3_H4_R1.valid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro t ht
  have h : ∀ u : Fin 38, (List.range 37).all (fun i =>
      let row := OMA.R_mo_191889_R3_H4_R1.table 37 >>> ((u.val*37+i)*37)
      (List.range 37).all fun j => row.testBit j || !OMA.R_mo_191889_R3_H4_R1.cover 37 u.val i j) = true := by
    intro u
    fin_cases u <;> decide +kernel
  exact h ⟨t,List.mem_range.mp ht⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v41 : OMA.R_mo_191889_R3_H4_R1.valid 41 = true := by
  unfold OMA.R_mo_191889_R3_H4_R1.valid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro t ht
  have h : ∀ u : Fin 42, (List.range 41).all (fun i =>
      let row := OMA.R_mo_191889_R3_H4_R1.table 41 >>> ((u.val*41+i)*41)
      (List.range 41).all fun j => row.testBit j || !OMA.R_mo_191889_R3_H4_R1.cover 41 u.val i j) = true := by
    intro u
    fin_cases u <;> decide +kernel
  exact h ⟨t,List.mem_range.mp ht⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v43 : OMA.R_mo_191889_R3_H4_R1.valid 43 = true := by
  unfold OMA.R_mo_191889_R3_H4_R1.valid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro t ht
  have h : ∀ u : Fin 44, (List.range 43).all (fun i =>
      let row := OMA.R_mo_191889_R3_H4_R1.table 43 >>> ((u.val*43+i)*43)
      (List.range 43).all fun j => row.testBit j || !OMA.R_mo_191889_R3_H4_R1.cover 43 u.val i j) = true := by
    intro u
    fin_cases u <;> decide +kernel
  exact h ⟨t,List.mem_range.mp ht⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v47 : OMA.R_mo_191889_R3_H4_R1.valid 47 = true := by
  unfold OMA.R_mo_191889_R3_H4_R1.valid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro t ht
  have h : ∀ u : Fin 48, (List.range 47).all (fun i =>
      let row := OMA.R_mo_191889_R3_H4_R1.table 47 >>> ((u.val*47+i)*47)
      (List.range 47).all fun j => row.testBit j || !OMA.R_mo_191889_R3_H4_R1.cover 47 u.val i j) = true := by
    intro u
    fin_cases u <;> decide +kernel
  exact h ⟨t,List.mem_range.mp ht⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem v53 : OMA.R_mo_191889_R3_H4_R1.valid 53 = true := by
  unfold OMA.R_mo_191889_R3_H4_R1.valid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro t ht
  have h : ∀ u : Fin 54, (List.range 53).all (fun i =>
      let row := OMA.R_mo_191889_R3_H4_R1.table 53 >>> ((u.val*53+i)*53)
      (List.range 53).all fun j => row.testBit j || !OMA.R_mo_191889_R3_H4_R1.cover 53 u.val i j) = true := by
    intro u
    fin_cases u <;> decide +kernel
  exact h ⟨t,List.mem_range.mp ht⟩

theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1.H1 := by
  intro p hp
  simp only [OMA.R_mo_191889_R3_H4_R1.primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact v5
  · exact v7
  · exact v11
  · exact v13
  · exact v17
  · exact v19
  · exact v23
  · exact v29
  · exact v31
  · exact v37
  · exact v41
  · exact v43
  · exact v47
  · exact v53
