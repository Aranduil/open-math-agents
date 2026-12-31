import OMAReductions.R_oeis_a388020_R1_H1_R1

namespace A388020OddPerfect

open OMA.S_oeis_a388020

private theorem odd_square_sigma {m : ℕ} (ho : Odd m) (hs : IsSquare m) : Odd (sigma m) := by
  obtain ⟨r, rfl⟩ := (isSquare_iff_exists_sq m).mp hs
  have hn : r ^ 2 ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hf : (r ^ 2).divisors.filter Odd = (r ^ 2).divisors :=
    Finset.filter_eq_self.mpr fun d hd => Odd.of_dvd_nat ho (Nat.mem_divisors.mp hd).1
  unfold sigma
  rw [Finset.odd_sum_iff_odd_card_odd, hf, Nat.card_divisors hn]
  refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by decide) ?_
  intro p _
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨r.factorization p, rfl⟩

theorem holds : OMA.R_oeis_a388020_R1_H1_R1.H1 := by
  intro m ho hshape he
  rcases hshape with hs | hp
  · have hh := Nat.odd_iff.mp (odd_square_sigma ho hs)
    omega
  · have hmod := Nat.odd_iff.mp ho
    have hm : 0 < m := by omega
    have hnot := ((Nat.deficient_iff_not_abundant_and_not_perfect hm.ne').mp hp.deficient).2
    exact hnot ((Nat.perfect_iff_sum_divisors_eq_two_mul hm).mpr he)

end A388020OddPerfect

theorem OMA.solution : OMA.R_oeis_a388020_R1_H1_R1.H1 := A388020OddPerfect.holds
