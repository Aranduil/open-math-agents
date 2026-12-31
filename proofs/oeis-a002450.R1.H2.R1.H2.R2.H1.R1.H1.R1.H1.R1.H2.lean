import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a002450

private lemma iter_add {a b c m n k : ℕ} (hk : n + m = k)
    (h1 : collatz^[m] a = b) (h2 : collatz^[n] b = c) : collatz^[k] a = c := by
  subst hk
  rw [Function.iterate_add_apply, h1, h2]

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro n hlo hhi _ hmem _
  rw [Nat.mod_eq_of_lt (by omega)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hn : n = 155 := by omega
  subst hn
  have s1 : collatz^[10] 155 = 1186 := by decide
  have s2 : collatz^[10] 1186 = 251 := by decide
  have s3 : collatz^[10] 251 = 319 := by decide
  have s4 : collatz^[10] 319 = 2429 := by decide
  have s5 : collatz^[10] 2429 = 3077 := by decide
  have s6 : collatz^[10] 3077 = 650 := by decide
  have s7 : collatz^[5] 650 = 122 := by decide
  have h20 : collatz^[20] 155 = 251 := iter_add rfl s1 s2
  have h30 : collatz^[30] 155 = 319 := iter_add rfl h20 s3
  have h40 : collatz^[40] 155 = 2429 := iter_add rfl h30 s4
  have h50 : collatz^[50] 155 = 3077 := iter_add rfl h40 s5
  have h60 : collatz^[60] 155 = 650 := iter_add rfl h50 s6
  have h65 : collatz^[65] 155 = 122 := iter_add rfl h60 s7
  exact ⟨65, by rw [h65]; omega⟩
