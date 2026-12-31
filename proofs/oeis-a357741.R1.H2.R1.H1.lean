import OMAReductions.R_oeis_a357741_R1_H2_R1

open OMA.S_oeis_a357741

private def isPrimeB (p : ℕ) : Bool := 2 ≤ p && Nat.minFac p == p

private lemma isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hp, hm⟩
    have h1 : p ≠ 1 := by omega
    rw [← hm]
    exact Nat.minFac_prime h1
  · intro hp
    exact ⟨hp.two_le, Nat.Prime.minFac_eq hp⟩

private def isSemiB (m : ℕ) : Bool :=
  2 ≤ m && isPrimeB (m / Nat.minFac m)

private lemma isSemiB_iff (m : ℕ) : isSemiB m = true ↔ IsSemiprime m := by
  simp only [isSemiB, Bool.and_eq_true, decide_eq_true_eq, isPrimeB_iff]
  constructor
  · rintro ⟨hm, hq⟩
    exact ⟨Nat.minFac m, m / Nat.minFac m, Nat.minFac_prime (by omega), hq,
      (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hge2 : 2 ≤ p * q := by
      have := hp.two_le; have := hq.two_le; nlinarith
    refine ⟨hge2, ?_⟩
    have hrp : (Nat.minFac (p * q)).Prime := Nat.minFac_prime (by omega)
    have hrdvd : Nat.minFac (p * q) ∣ p * q := Nat.minFac_dvd (p * q)
    rcases hrp.dvd_mul.mp hrdvd with h1 | h2
    · rcases hp.eq_one_or_self_of_dvd _ h1 with h | h
      · exact absurd h hrp.ne_one
      · rw [h, Nat.mul_div_cancel_left q hp.pos]; exact hq
    · rcases hq.eq_one_or_self_of_dvd _ h2 with h | h
      · exact absurd h hrp.ne_one
      · rw [h, Nat.mul_div_cancel p hq.pos]; exact hp

private def semiIdxB (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter fun m => isSemiB m = true).card

private lemma semiIdxB_eq (k : ℕ) : semiIdxB k = semiprimeIndex k := by
  unfold semiIdxB semiprimeIndex
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq, isSemiB_iff,
    Nat.lt_succ_iff]

private def checkAll : Bool :=
  (List.range 301).all fun x =>
    !(isSemiB x && decide (semiIdxB x ∣ x)) ||
      x == 4 || x == 6 || x == 9 || x == 21 || x == 33 || x == 129 || x == 159

private lemma checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a357741_R1_H2_R1.H1 := by
  intro x hle _ hsemi hdvd
  have hs : isSemiB x = true := (isSemiB_iff x).mpr hsemi
  rw [← semiIdxB_eq x] at hdvd
  have hc := List.all_eq_true.mp checkAll_ok x (List.mem_range.mpr (by omega))
  simp only [hs, hdvd, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
