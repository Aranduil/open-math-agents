import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

private def allGt (b : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.blt b x && allGt b xs

private lemma allGt_spec (b : ℕ) : ∀ l : List ℕ, allGt b l = true → ∀ x ∈ l, b < x := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons a tl ih =>
    intro h x hx
    simp only [allGt, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.blt_eq.mp h.1
    · exact ih h.2 x htl

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi _ hmem
  exfalso
  rw [Nat.mod_eq_of_lt (by omega : n < 8388608)] at hmem
  have hgt := allGt_spec 602 _ (by rfl) n hmem
  omega
