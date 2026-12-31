import OMAReductions.R_oeis_a339883_R3_H1_R1_H2_R1

/-!
Four equal totients six apart. We prove a finite classification and
both conclusions of the original problem throughout the same interval.
The preceding interval through 300 was checked by OreKouNeko in
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a339883.R3.H1.R1.H1.lean
-/

namespace FourTotients
open OMA.S_oeis_a339883

-- Strip one prime at a time. The coefficient is p for a repeated
-- prime, p-1 otherwise. Falling back to the definition at depth zero
-- makes correctness independent of the choice of depth.
private def phi : ℕ → ℕ → ℕ
  | 0, n => n.totient
  | k+1, n =>
    if n < 2 then n else
      let p := n.minFac
      let m := n / p
      (if m % p = 0 then p else p-1) * phi k m

private lemma phi_eq (k n : ℕ) : phi k n = n.totient := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [phi]
    split
    · interval_cases n <;> decide
    · have hp := Nat.minFac_prime (n := n) (by omega)
      have hm := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      dsimp only
      rw [ih]
      split
      · next h =>
          exact (Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero h)).symm.trans
            (congrArg Nat.totient hm)
      · next h =>
          exact (Nat.totient_mul_of_prime_of_not_dvd hp (mt Nat.mod_eq_zero_of_dvd h)).symm.trans
            (congrArg Nat.totient hm)

private abbrev test (x : ℕ) : Prop :=
  phi 16 (x+6) = phi 16 x →
  phi 16 (x+12) = phi 16 x →
  phi 16 (x+18) = phi 16 x →
  x = 72 ∨ x = 216

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private lemma checked (x : ℕ) (bound : x < 4096) : test x := by
  have blocks : ∀ b : Fin 16, ∀ j : Fin 256, test (b.val*256 + j.val) := by
    intro b
    fin_cases b <;> decide +kernel
  have z := blocks ⟨x/256, by omega⟩ ⟨x%256, by omega⟩
  dsimp only at z
  rwa [show x/256*256+x%256 = x by omega] at z

theorem classify {x : ℕ} (bound : x < 4096) :
    IsStart x ↔ x = 72 ∨ x = 216 := by
  constructor
  · intro h
    have t := checked x bound
    simp only [test, phi_eq] at t
    exact t h.2.1 h.2.2.1 h.2.2.2
  · rintro (rfl | rfl) <;> unfold IsStart <;> decide +kernel

theorem consequences {x : ℕ} (bound : x < 4096) (h : IsStart x) :
    6 ∣ x ∧ 24 ∣ x.totient ∧ (x+24).totient ≠ x.totient := by
  rcases (classify bound).mp h with rfl | rfl <;> decide +kernel

end FourTotients

theorem OMA.solution : OMA.R_oeis_a339883_R3_H1_R1_H2_R1.H1 := by
  intro x _ hi h
  exact dvd_trans (by decide : 2 ∣ 6) (FourTotients.consequences (by omega) h).1
