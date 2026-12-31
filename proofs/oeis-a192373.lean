import OMAStatements.S_oeis_a192373

open Polynomial OMA.S_oeis_a192373 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192373.main := by
  rintro (_|_|_|_|m) h <;> try omega
  have E : p (m+4) %ₘ (X^2-X-1)=((2:ℤ) • p (m+3)+(10:ℤ) • p (m+2)-(6:ℤ) • p (m+1)-(9:ℤ) • p m) %ₘ (X^2-X-1) := by
    apply modByMonic_eq_of_dvd_sub (by monicity!)
    refine ⟨(4*X+2)*(pq m).1+(X^2+5*X+15)*(pq m).2,?_⟩
    simp [p,pq,zsmul_eq_mul];ring
  have L := congr(($E).coeff 0)
  simp only [sub_modByMonic,add_modByMonic,smul_modByMonic,coeff_add,coeff_sub,coeff_smul,smul_eq_mul] at L
  exact L
