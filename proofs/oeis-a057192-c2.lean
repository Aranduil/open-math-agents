import OMAStatements.S_oeis_a057192_c2
import Mathlib

namespace OMA.OEISA057192C2

open OMA.S_oeis_a057192_c2

open OMA.S_oeis_a057192_c2

theorem two_pow_mod_three (m : ℕ) : 2 ^ m % 3 = if m % 2 = 0 then 1 else 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega

theorem mod_three_formula (p q : ℕ) : (1 + p * q) % 3 = (1 + (p % 3) * (q % 3)) % 3 := by
  have h : p * q ≡ (p % 3) * (q % 3) [MOD 3] :=
    Nat.ModEq.mul (Nat.mod_modEq p 3).symm (Nat.mod_modEq q 3).symm
  exact Nat.ModEq.add_left 1 h

theorem main' : 
    ∀ n : ℕ, 1 < n → a n ≠ -1 →
    (Even (a n) ↔ Nat.nth Nat.Prime (n - 1) % 3 = 1)
    := by
  intro n hn ha
  unfold a at ha ⊢
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime (n - 1)
  have hp3 : 3 ≤ Nat.nth Nat.Prime (n - 1) := by
    have h0 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n - 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    rw [Nat.nth_prime_zero_eq_two] at h0
    omega
  generalize Nat.nth Nat.Prime (n - 1) = p at *
  split_ifs at ha ⊢ with h
  swap
  · exact absurd rfl ha
  rw [Int.even_coe_nat]
  have hs := Nat.find_spec h
  have hmin : ∀ m, (1 + p * 2 ^ m).Prime → Nat.find h ≤ m := fun m hm => Nat.find_min' h hm
  generalize Nat.find h = m0 at *
  have h2 := two_pow_mod_three m0
  have key : (1 + p * 2 ^ m0) % 3 = 0 → False := by
    intro hmod
    have h3 : 3 = 1 + p * 2 ^ m0 :=
      (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp (Nat.dvd_of_mod_eq_zero hmod)
    have hpos : 1 ≤ 2 ^ m0 := Nat.one_le_two_pow
    have hmul : 3 * 1 ≤ p * 2 ^ m0 := Nat.mul_le_mul hp3 hpos
    omega
  have e := mod_three_formula p (2 ^ m0)
  constructor
  · intro he
    have hev : m0 % 2 = 0 := Nat.even_iff.mp he
    have h2' : 2 ^ m0 % 3 = 1 := by
      rw [if_pos hev] at h2
      exact h2
    by_contra hne
    have hcases : p % 3 = 0 ∨ p % 3 = 2 := by omega
    rcases hcases with h0 | h2p
    · have hp3' : 3 = p :=
        (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
      subst hp3'
      have hle : m0 ≤ 1 := hmin 1 (by norm_num)
      have hm0 : m0 = 0 := by omega
      subst hm0
      norm_num at hs
    · apply key
      rw [h2p, h2'] at e
      omega
  · intro hp1
    by_contra hne
    have hodd : ¬ m0 % 2 = 0 := fun h' => hne (Nat.even_iff.mpr h')
    have h2' : 2 ^ m0 % 3 = 2 := by
      rw [if_neg hodd] at h2
      exact h2
    apply key
    rw [hp1, h2'] at e
    omega

end OMA.OEISA057192C2

theorem OMA.solution : type_of% @OMA.S_oeis_a057192_c2.main := by
  exact OMA.OEISA057192C2.main'
