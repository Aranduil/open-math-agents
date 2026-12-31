import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1

open CollatzConjecture

private lemma collatz_3099 :
    27 * 50 ≤ 44 * ((Finset.range 50).filter (fun i => collatzStep^[i] 3099 % 2 = 0)).card := by
  decide

private lemma collatz_3355 :
    27 * 34 ≤ 44 * ((Finset.range 34).filter (fun i => collatzStep^[i] 3355 % 2 = 0)).card := by
  decide

private lemma collatz_3391 :
    27 * 47 ≤ 44 * ((Finset.range 47).filter (fun i => collatzStep^[i] 3391 % 2 = 0)).card := by
  decide

private lemma collatz_3399 :
    27 * 78 ≤ 44 * ((Finset.range 78).filter (fun i => collatzStep^[i] 3399 % 2 = 0)).card := by
  decide

private lemma collatz_3631 :
    27 * 60 ≤ 44 * ((Finset.range 60).filter (fun i => collatzStep^[i] 3631 % 2 = 0)).card := by
  decide

private lemma collatz_3867 :
    27 * 37 ≤ 44 * ((Finset.range 37).filter (fun i => collatzStep^[i] 3867 % 2 = 0)).card := by
  decide

private lemma collatz_3871 :
    27 * 32 ≤ 44 * ((Finset.range 32).filter (fun i => collatzStep^[i] 3871 % 2 = 0)).card := by
  decide

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmem hbit h3
  have hcand : n ∈ ([2079, 2095, 2111, 2119, 2331, 2335, 2351, 2367, 2587, 2591, 2607, 2623, 2631,
      2843, 2847, 2863, 2879, 2887, 3099, 3103, 3119, 3135, 3143, 3355, 3359, 3375, 3391, 3399,
      3611, 3615, 3631, 3647, 3655, 3867, 3871, 3887, 3903, 3911] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcand
  rcases hcand with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | (exfalso; exact absurd hbit (by decide))
    | exact ⟨50, by omega, collatz_3099⟩
    | exact ⟨34, by omega, collatz_3355⟩
    | exact ⟨47, by omega, collatz_3391⟩
    | exact ⟨78, by omega, collatz_3399⟩
    | exact ⟨60, by omega, collatz_3631⟩
    | exact ⟨37, by omega, collatz_3867⟩
    | exact ⟨32, by omega, collatz_3871⟩
