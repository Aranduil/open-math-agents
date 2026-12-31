import OMAReductions.R_oeis_a399797_R2_H1_R1_H2_R1_H2_R1

/-!
Eliminate 840 <= p <= 1200 by exhibiting for each p a composite term
2^j * (p + 1) - 1 with j < 4 and a prime divisor q <= 41.
-/

namespace Cunningham840To1200

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private def hasCompTerm (p : ℕ) : Bool :=
  [0, 1, 2, 3].any fun j =>
    let m := 2 ^ j * (p + 1) - 1
    smallPrimes.any fun q => decide (1 < q ∧ q < m ∧ m % q = 0)

private theorem all_have_comp : ∀ i : Fin 361, hasCompTerm (840 + i.val) = true := by
  decide +kernel

private theorem exists_not_prime {p : ℕ} (h : hasCompTerm p = true) :
    ∃ j < 9, ¬ (2 ^ j * (p + 1) - 1).Prime := by
  unfold hasCompTerm at h
  rw [List.any_eq_true] at h
  obtain ⟨j, hj, hq⟩ := h
  rw [List.any_eq_true] at hq
  obtain ⟨q, _, hcond⟩ := hq
  rw [decide_eq_true_eq] at hcond
  obtain ⟨hq1, hqm, hmod⟩ := hcond
  refine ⟨j, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  · intro hp
    have hdvd : q ∣ 2 ^ j * (p + 1) - 1 := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · omega
    · omega

end Cunningham840To1200

open Cunningham840To1200 in
theorem OMA.solution : OMA.R_oeis_a399797_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p r _ hle hge hr _ hchain _ _
  have hcomp := all_have_comp ⟨p - 840, by omega⟩
  have hpeq : 840 + (p - 840) = p := by omega
  rw [hpeq] at hcomp
  obtain ⟨j, hj, hnp⟩ := exists_not_prime hcomp
  exact absurd (hchain j (by omega)) hnp
