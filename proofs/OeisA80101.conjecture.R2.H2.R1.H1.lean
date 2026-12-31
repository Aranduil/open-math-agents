import OMAReductions.R_OeisA80101_conjecture_R2_H2_R1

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

private lemma count_2000 : 300 ≤ ((Finset.range 2000).filter fun p => isPrimeB p = true).card := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA80101_conjecture_R2_H2_R1.H1 := by
  intro n hle hbig
  exfalso
  have hcount : 300 ≤ Nat.count Nat.Prime 2000 := by
    rw [Nat.count_eq_card_filter_range]
    convert count_2000 using 2
    ext p
    simp [isPrimeB_iff]
  have hmono : Nat.count Nat.Prime 2000 ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) :=
    Nat.count_monotone Nat.Prime (by omega)
  rw [Nat.count_nth_of_infinite Nat.infinite_setOf_prime] at hmono
  omega
