import OMAReductions.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1_H2_R1
set_option maxHeartbeats 3000000 in
section
set_option maxRecDepth 16000 in
section

open OMA.S_oeis_a353313

private theorem reaches (n t v p : ℕ)
    (he : step^[p] v = v) (ht : step^[t] n = v := by decide +kernel) (hp : 0 < p := by decide) (hv : 3 ∣ v := by decide) :
    ∃ a b : ℕ, 0 < b ∧ 3 ∣ step^[a] n ∧ step^[b] (step^[a] n) = step^[a] n := by
  refine ⟨t,p,hp,?_⟩
  rw [ht]
  exact ⟨hv,he⟩

theorem OMA.solution : OMA.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hr
  have a : n = 1031 ∨ n = 1058 ∨ n = 1085 ∨ n = 1112 ∨ n = 1139 ∨ n = 1166 := by omega
  have c15 : step^[103] 15 = 15 := by decide +kernel
  have c60 : step^[3] 60 = 60 := by decide +kernel
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl
  · exact reaches 1031 60 60 3 c60
  · exact reaches 1058 141 15 103 c15
  · exact reaches 1085 51 60 3 c60
  · exact reaches 1112 243 60 3 c60
  · exact reaches 1139 227 15 103 c15
  · exact reaches 1166 44 60 3 c60
