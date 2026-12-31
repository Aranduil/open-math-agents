import OMAReductions.R_OeisA2426_conjecture_R1_H2_R4_H1_R1_H2_R1

namespace HS10_A2426

private def chkRange : Bool :=
  (List.range 303).all fun j =>
    let n := 304 + j
    !((n % 3 == 0) && !(2 ∈ Nat.digits 3 n) &&
      (((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0, 1) % 3 == 0))

private lemma chkRange_ok : chkRange = true := by decide +kernel

end HS10_A2426

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R4_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ h3 h2 hcnt
  have hchk := HS10_A2426.chkRange_ok
  simp only [HS10_A2426.chkRange, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne, decide_eq_true_eq,
    decide_eq_false_iff_not, ne_eq] at hchk
  have hres := hchk (n - 304) (by omega)
  have heq : 304 + (n - 304) = n := by omega
  rw [heq] at hres
  have h3m : n % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have hcm : ((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0, 1) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd hcnt
  rcases hres with (hne | h2in) | hne
  · exact absurd h3m hne
  · exact absurd h2in h2
  · exact absurd hcm hne
