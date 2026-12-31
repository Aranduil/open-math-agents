import OMAReductions.R_oeis_a060324_R2_H1_R1_H4_R1_H1_R1

/-!
Prime witnesses for the even integers from 11502 through 12000.

The entry at index i is the proposed q for 11502 + 2i. Its least prime
factor is checked directly. Each larger candidate lies below 1200 squared,
so any nontrivial divisor at most its square root would also divide 1200
factorial. A single gcd calculation rules out all such divisors at once.
-/

private def witnesses : List ℕ :=
  [5, 2, 11, 23, 23, 11, 7, 11, 7, 5, 23, 5, 3, 2, 2, 5, 5, 2, 2, 5,
   23, 2, 3, 7, 2, 23, 7, 2, 2, 2, 5, 5, 13, 2, 3, 5, 2, 17, 5, 2,
   3, 7, 2, 2, 5, 13, 2, 7, 37, 3, 41, 5, 17, 7, 3, 3, 2, 2, 3, 7,
   19, 2, 2, 2, 5, 13, 41, 29, 2, 2, 3, 7, 19, 3, 2, 5, 2, 11, 7, 3,
   11, 11, 3, 13, 3, 3, 17, 2, 5, 5, 3, 2, 7, 3, 2, 23, 2, 11, 13, 2,
   3, 2, 2, 3, 2, 5, 2, 13, 2, 2, 11, 2, 17, 13, 3, 29, 2, 7, 17, 5,
   5, 71, 7, 5, 17, 11, 17, 2, 7, 2, 5, 2, 23, 5, 5, 3, 17, 2, 3, 2,
   23, 19, 3, 2, 13, 23, 2, 11, 2, 7, 3, 5, 7, 2, 11, 13, 11, 2, 7, 3,
   3, 19, 3, 17, 5, 5, 11, 2, 3, 5, 43, 2, 2, 2, 29, 3, 37, 7, 2, 11,
   5, 2, 2, 2, 17, 13, 29, 23, 23, 11, 3, 7, 3, 5, 5, 13, 5, 73, 3, 3,
   5, 7, 3, 19, 2, 5, 5, 2, 2, 2, 11, 2, 11, 3, 11, 13, 2, 3, 17, 13,
   41, 2, 2, 3, 5, 3, 47, 19, 103, 2, 23, 11, 2, 5, 17, 23, 5, 3, 2, 5,
   13, 2, 11, 2, 2, 13, 5, 17, 2, 2]

private lemma largePrime {p : ℕ} (lo : 2 ≤ p) (hi : p < 1200 ^ 2)
    (hc : Nat.gcd p (Nat.factorial 1200) = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro d hd hs hdiv
  have bound : Nat.sqrt p < 1200 := Nat.sqrt_lt.mpr hi
  have hfac : d ∣ Nat.factorial 1200 := Nat.dvd_factorial (by omega) (by omega)
  have h := Nat.dvd_gcd hdiv hfac
  rw [hc] at h
  have := Nat.dvd_one.mp h
  omega

set_option maxRecDepth 4096 in
private lemma verified : ∀ i : Fin 250,
    let q := witnesses.getD i.val 0
    let p := (11502 + 2 * i.val) * (q + 1) - 1
    (2 ≤ q ∧ q.minFac = q) ∧ 2 ≤ p ∧ p < 1200 ^ 2 ∧ Nat.gcd p (Nat.factorial 1200) = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a060324_R2_H1_R1_H4_R1_H1_R1.H2 := by
  rintro n hlo hhi ⟨k, hk⟩
  let i : Fin 250 := ⟨k - 5751, by omega⟩
  have hn : n = 11502 + 2 * i.val := by
    dsimp [i]
    omega
  obtain ⟨hq, hp, hb, hc⟩ := verified i
  rw [hn]
  exact ⟨witnesses.getD i.val 0, Nat.prime_def_minFac.mpr hq, largePrime hp hb hc⟩
