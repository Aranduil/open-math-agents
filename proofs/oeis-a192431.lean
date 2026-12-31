import OMAStatements.S_oeis_a192431

open Polynomial OMA.S_oeis_a192431 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192431.main := by
  rintro (_|_|_|_|m) h <;> try omega
  have E : p (m+4) %ₘ (X^2-X-1)=((2:ℤ) • p (m+3)+(6:ℤ) • p (m+2)-(2:ℤ) • p (m+1)-p m) %ₘ (X^2-X-1) := by
    apply modByMonic_eq_of_dvd_sub (by monicity!)
    refine ⟨(X^2+9*X+9)*(pq m).1+(5*X^2+15*X+11)*(pq m).2,?_⟩
    simp [p,pq,zsmul_eq_mul];ring
  have L := congr(($E).coeff 1)
  simp only [sub_modByMonic,add_modByMonic,smul_modByMonic,coeff_add,coeff_sub,coeff_smul,smul_eq_mul] at L
  exact L
