import OMAReductions.R_oeis_a185091_R1_H2_R1_H2_R2

/-!
# Proof of oeis-a185091.R1.H2.R1.H2.R2.H1

For every 
 with 600 < n ≤ 1000, we exhibit an explicit witness p from a 400-entry list
and verify by trial division up to 45 (since 2 * n - 1 ≤ 1999 < 46 ^ 2) that both p and
q = 2 * n - 1 - 2 * p are noncomposite (1 or prime) with 2 * n - 1 = 2 * p + q.
-/

namespace OMA.P_oeis_a185091_R1_H2_R1_H2_R2_H1

open OMA.S_oeis_a185091

private def isNoncomp (m : ℕ) : Bool :=
  m == 1 || (2 ≤ m && (List.range 44).all (fun i => decide (m ≤ i + 2 ∨ m % (i + 2) ≠ 0)))

private lemma noncomposite_of_isNoncomp {m : ℕ} (hm : m < 2116) (h : isNoncomp m = true) :
    noncomposite m := by
  unfold isNoncomp at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Or.inl rfl
  · right
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨h2, hall⟩ := h
    by_contra hnp
    have hmf := Nat.minFac_prime (by omega : m ≠ 1)
    have hle := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt h2).mp hnp
    have hbound : m.minFac ≤ 45 := by nlinarith
    have h2mf : 2 ≤ m.minFac := hmf.two_le
    have hchk := hall (m.minFac - 2) (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq, show m.minFac - 2 + 2 = m.minFac by omega] at hchk
    rcases hchk with hge | hnd
    · omega
    · exact hnd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

private def witnesses : List ℕ :=
  [7, 1, 2, 3, 11, 5, 13, 1, 2, 1, 2, 3, 1, 2, 3, 1, 1, 2, 3, 1, 2, 3, 7, 5, 13, 1, 2, 3, 13, 5, 1, 2, 3, 19, 5, 11, 7, 13, 23, 1, 1, 2, 1, 2, 3, 1, 1, 2, 3, 1, 2, 1, 1, 2, 1, 2, 3, 7, 5, 11, 1, 1, 2, 3, 1, 2, 3, 7, 5, 19, 7, 11, 13, 13, 11, 31, 13, 17, 19, 19, 17, 1, 2, 3, 1, 2, 3, 1, 2, 3, 7, 1, 2, 3, 11, 5, 13, 7, 47, 13, 1, 2, 3, 13, 5, 1, 2, 3, 67, 5, 11, 7, 1, 2, 1, 1, 2, 1, 2, 3, 1, 2, 3, 7, 1, 2, 1, 1, 2, 3, 1, 2, 3, 7, 5, 19, 1, 2, 3, 13, 5, 1, 1, 2, 1, 1, 2, 1, 2, 3, 1, 2, 3, 7, 5, 11, 1, 2, 3, 13, 5, 17, 1, 2, 3, 19, 1, 2, 3, 23, 5, 31, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 3, 7, 1, 2, 1, 2, 3, 13, 1, 2, 1, 2, 3, 19, 5, 23, 7, 1, 2, 1, 2, 3, 1, 1, 2, 1, 2, 3, 1, 1, 2, 3, 1, 2, 3, 7, 5, 1, 2, 3, 13, 5, 11, 7, 13, 17, 19, 1, 2, 3, 1, 2, 1, 1, 2, 3, 5, 5, 7, 7, 11, 37, 11, 11, 13, 1, 2, 1, 1, 2, 3, 5, 5, 1, 2, 3, 67, 5, 11, 1, 1, 2, 3, 5, 5, 1, 2, 3, 37, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 7, 5, 19, 7, 11, 79, 1, 2, 3, 1, 2, 1, 1, 2, 3, 5, 5, 7, 1, 2, 3, 11, 5, 1, 2, 3, 43, 5, 11, 1, 2, 3, 61, 1, 2, 3, 19, 5, 61, 7, 23, 1, 2, 3, 61, 5, 29, 7, 1, 2, 3, 1, 2, 1, 1, 2, 1, 1, 2, 3, 5, 5, 1, 2, 3, 13, 5, 11, 1, 2, 3, 1, 2, 3, 1, 2, 3, 7, 5, 23, 7, 11, 29, 1, 1, 2, 3, 5, 5, 7, 7, 41, 1, 1, 2, 3, 5, 5, 7, 7, 17, 19, 11, 11, 1, 2, 3, 1, 2, 3, 7, 1, 2, 3, 1, 2, 1]

private def checkAll : Bool :=
  (List.range 400).all fun k =>
    let n := k + 601
    let p := witnesses.getD k 0
    let N := 2 * n - 1
    decide (2 * p ≤ N) && isNoncomp p && isNoncomp (N - 2 * p)

private lemma checkAll_true : checkAll = true := by
  decide +kernel

end OMA.P_oeis_a185091_R1_H2_R1_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a185091_R1_H2_R1_H2_R2.H1 := by
  intro n hlo hhi
  have hk : n - 601 < 400 := by omega
  have hchk := List.all_eq_true.mp OMA.P_oeis_a185091_R1_H2_R1_H2_R2_H1.checkAll_true
    (n - 601) (List.mem_range.mpr hk)
  have hn : n - 601 + 601 = n := by omega
  simp only [hn, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hle, hp⟩, hq⟩ := hchk
  let p := OMA.P_oeis_a185091_R1_H2_R1_H2_R2_H1.witnesses.getD (n - 601) 0
  refine ⟨p, 2 * n - 1 - 2 * p, ?_, ?_, by omega⟩
  · exact OMA.P_oeis_a185091_R1_H2_R1_H2_R2_H1.noncomposite_of_isNoncomp (by omega) hp
  · exact OMA.P_oeis_a185091_R1_H2_R1_H2_R2_H1.noncomposite_of_isNoncomp (by omega) hq
