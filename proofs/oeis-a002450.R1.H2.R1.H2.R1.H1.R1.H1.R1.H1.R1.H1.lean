import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

namespace OMA.A002450Band

def iter : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => iter t (OMA.S_oeis_a002450.collatz n)

theorem iter_eq : ∀ t n : ℕ, iter t n = OMA.S_oeis_a002450.collatz^[t] n := by
  intro t
  induction t with
  | zero => intro n; rfl
  | succ t ih =>
    intro n
    rw [iter, Function.iterate_succ_apply, ih]

end OMA.A002450Band

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  delta OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
  intro n hlo hhi hodd hmem _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
  · have hn : n = 91 := by omega
    subst hn
    refine ⟨73, ?_⟩
    rw [← OMA.A002450Band.iter_eq]
    decide +kernel
  · have hn : n = 103 := by omega
    subst hn
    refine ⟨68, ?_⟩
    rw [← OMA.A002450Band.iter_eq]
    decide +kernel
  · have hn : n = 111 := by omega
    subst hn
    refine ⟨50, ?_⟩
    rw [← OMA.A002450Band.iter_eq]
    decide +kernel
  · have hn : n = 127 := by omega
    subst hn
    refine ⟨24, ?_⟩
    rw [← OMA.A002450Band.iter_eq]
    decide +kernel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
