import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a002450

private lemma iter_add {a b c m n k : ℕ} (hk : n + m = k)
    (h1 : collatz^[m] a = b) (h2 : collatz^[n] b = c) : collatz^[k] a = c := by
  subst hk
  rw [Function.iterate_add_apply, h1, h2]

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi _ hmem _
  rw [Nat.mod_eq_of_lt (by omega)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hn : n = 91 := by omega
  subst hn
  have s1 : collatz^[10] 91 = 700 := by decide
  have s2 : collatz^[10] 700 = 890 := by decide
  have s3 : collatz^[10] 890 = 1132 := by decide
  have s4 : collatz^[10] 1132 = 1438 := by decide
  have s5 : collatz^[10] 1438 = 1822 := by decide
  have s6 : collatz^[10] 1822 = 2308 := by decide
  have s7 : collatz^[10] 2308 = 488 := by decide
  have s8 : collatz^[3] 488 = 61 := by decide
  have h20 : collatz^[20] 91 = 890 := iter_add rfl s1 s2
  have h30 : collatz^[30] 91 = 1132 := iter_add rfl h20 s3
  have h40 : collatz^[40] 91 = 1438 := iter_add rfl h30 s4
  have h50 : collatz^[50] 91 = 1822 := iter_add rfl h40 s5
  have h60 : collatz^[60] 91 = 2308 := iter_add rfl h50 s6
  have h70 : collatz^[70] 91 = 488 := iter_add rfl h60 s7
  have h73 : collatz^[73] 91 = 61 := iter_add rfl h70 s8
  exact ⟨73, by rw [h73]; omega⟩
