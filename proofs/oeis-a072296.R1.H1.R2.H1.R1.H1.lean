import OMAReductions.R_oeis_a072296_R1_H1_R2_H1_R1

/-!
Use two triples of possible first summands for @Sovexe's rough-pair sieve.
One triple avoids m modulo 3. Its elements are pairwise incongruent both
modulo 5 and modulo 7, so those moduli can eliminate at most two choices.
This gives the uniform cutoff 10 for all even m >= 33 without an upper
bound. Only the small cases and the choice of threshold use finite bounds.
-/

namespace RoughPairs210
open Finset

private lemma small_factor (x : ℕ) (hx : 2 ≤ x) (h : x.minFac ≤ 10) :
    2 ∣ x ∨ 3 ∣ x ∨ 5 ∣ x ∨ 7 ∣ x := by
  have primes : ∀ p : Fin 11, Nat.Prime p.val →
      p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 := by decide +kernel
  have hprime := Nat.minFac_prime (show x ≠ 1 by omega)
  have hc : x.minFac = 2 ∨ x.minFac = 3 ∨ x.minFac = 5 ∨ x.minFac = 7 :=
    primes ⟨x.minFac,by omega⟩ hprime
  have hd := Nat.minFac_dvd x
  rcases hc with e | e | e | e <;> rw [e] at hd <;> tauto

set_option maxHeartbeats 900000 in
private lemma first (m : ℕ) (h : 33 ≤ m) (he : m % 2 = 0) (hr : m % 3 ≠ 2) :
    10 < (m-11).minFac ∨ 10 < (m-17).minFac ∨ 10 < (m-23).minFac := by
  by_contra! hbad
  have a := small_factor (m-11) (by omega) hbad.1
  have b := small_factor (m-17) (by omega) hbad.2.1
  have c := small_factor (m-23) (by omega) hbad.2.2
  omega

set_option maxHeartbeats 900000 in
private lemma second (m : ℕ) (h : 33 ≤ m) (he : m % 2 = 0) (hr : m % 3 = 2) :
    10 < (m-13).minFac ∨ 10 < (m-19).minFac ∨ 10 < (m-31).minFac := by
  by_contra! hbad
  have a := small_factor (m-13) (by omega) hbad.1
  have b := small_factor (m-19) (by omega) hbad.2.1
  have c := small_factor (m-31) (by omega) hbad.2.2
  omega

theorem uniform (m : ℕ) (h : 33 ≤ m) (hm : Even m) :
    ∃ p : ℕ, 2 ≤ p ∧ p ≤ m-2 ∧ 10 < p.minFac ∧ 10 < (m-p).minFac := by
  have he := Nat.even_iff.mp hm
  by_cases hr : m % 3 = 2
  · rcases second m h he hr with a | a | a
    · exact ⟨13, by decide, by omega, by decide +kernel, a⟩
    · exact ⟨19, by decide, by omega, by decide +kernel, a⟩
    · exact ⟨31, by decide, by omega, by decide +kernel, a⟩
  · rcases first m h he hr with a | a | a
    · exact ⟨11, by decide, by omega, by decide +kernel, a⟩
    · exact ⟨17, by decide, by omega, by decide +kernel, a⟩
    · exact ⟨23, by decide, by omega, by decide +kernel, a⟩

private lemma threshold (m : ℕ) (hm : m ≤ 316) :
    ∃ z : ℕ, (z-1)^5 ≤ m^2 ∧ m^2 < z^5 ∧ m < z^3 ∧ z ≤ 10 := by
  have top : m^2 < 10^5 := lt_of_le_of_lt (Nat.pow_le_pow_left hm 2) (by decide)
  have ex : ∃ z : ℕ, m^2 < z^5 := ⟨10,top⟩
  let z := Nat.find ex
  have high : m^2 < z^5 := Nat.find_spec ex
  have pos : 0 < z := by
    by_contra! hn
    rw [show z = 0 by omega] at high
    simp at high
  refine ⟨z, le_of_not_gt (Nat.find_min ex (show z-1 < z by omega)), high, ?_,
    Nat.find_min' ex top⟩
  by_contra! h
  have h6 := Nat.pow_le_pow_right pos (show 5 ≤ 6 by decide)
  have hle := Nat.pow_le_pow_left h 2
  rw [← pow_mul] at hle
  exact (not_lt_of_ge (h6.trans hle)) high

private lemma short : ∀ m : Fin 33, m.val % 2 = 0 → 10 ≤ m.val →
    ∃ z : Fin 6, ∃ p : Fin 17,
      (z.val-1)^5 ≤ m.val^2 ∧ m.val^2 < z.val^5 ∧ m.val < z.val^3 ∧
      2 ≤ p.val ∧ p.val ≤ m.val-2 ∧ z.val < p.val.minFac ∧
      z.val < (m.val-p.val).minFac := by decide +kernel

theorem through316 (m : ℕ) (hi : m ≤ 316) (he : Even m) (lo : 10 ≤ m) :
    ∃ z : ℕ, (z-1)^5 ≤ m^2 ∧ m^2 < z^5 ∧ m < z^3 ∧
      ((Icc 2 (m-2)).filter fun p => z < p.minFac ∧ z < (m-p).minFac).Nonempty := by
  by_cases h : 33 ≤ m
  · obtain ⟨z,h₁,h₂,h₃,hz⟩ := threshold m hi
    obtain ⟨p,hp,hp',ha,hb⟩ := uniform m h he
    exact ⟨z,h₁,h₂,h₃,p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hp'⟩,
      lt_of_le_of_lt hz ha,lt_of_le_of_lt hz hb⟩⟩
  · obtain ⟨z,p,h₁,h₂,h₃,hp,hp',ha,hb⟩ :=
      short ⟨m,by omega⟩ (Nat.even_iff.mp he) lo
    exact ⟨z.val,h₁,h₂,h₃,p.val,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hp'⟩,ha,hb⟩⟩

end RoughPairs210

theorem OMA.solution : OMA.R_oeis_a072296_R1_H1_R2_H1_R1.H1 := by
  intro m hi
  exact RoughPairs210.through316 m (by omega)
