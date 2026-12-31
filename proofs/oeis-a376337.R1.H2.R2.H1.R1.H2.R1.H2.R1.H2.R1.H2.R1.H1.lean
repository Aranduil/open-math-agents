import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Source: https://oeis.org/A376337, step H1 of @walterreade's reduction.
/-! For the given prime bases, the condition modulo 64 forces the
exponent to be 4 modulo 8. Thus a divisor of p^4 + 1 also divides the
larger power plus one. A prime divisor equal to 1 modulo 5 contradicts
the proposed product formula. We verify the larger prime by Lucas's test. -/

private def residue (m a e : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => ((residue m a (e / 2) k)^2 * a^(e%2)) % m

private lemma cast_residue (m a e k : ℕ) (h : e < 2^k) :
    (residue m a e k : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, residue]
  | succ k ih =>
    have h' : e / 2 < 2^k := by rw [pow_succ] at h; omega
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ h',
        Nat.cast_pow, ← pow_mul, ← pow_add]
    congr 1
    omega

private lemma bigPrime : Nat.Prime 37409056921 := by
  apply lucas_primality _ (7 : ZMod 37409056921)
  · have h := cast_residue 37409056921 7 (37409056921 - 1) 36 (by decide)
    have h₁ : residue 37409056921 7 (37409056921 - 1) 36 = 1 := by decide +kernel
    rw [h₁, Nat.cast_one] at h
    norm_num only [Nat.cast_ofNat] at h
    exact h.symm
  intro q hq hd
  have hfac : 37409056921 - 1 = (2 * 2 * 2 * 3 * 3 * 5 * 17 * 29 * 131 * 1609 : ℕ) := by decide
  rw [hfac] at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1609)] at hd
  have hcast := cast_residue 37409056921 7 ((37409056921 - 1) / q) 36
    (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))
  norm_num only [Nat.cast_ofNat] at hcast
  rw [← hcast]
  intro h
  have hh := congrArg ZMod.val h
  rw [ZMod.val_natCast] at hh
  rcases hd with (((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    revert hh <;> decide +kernel

private lemma stripCycles {p m d e : ℕ} (h : p ^ d ≡ 1 [MOD m]) :
    p ^ e * (p - 1) + 2 ≡ p ^ (e % d) * (p - 1) + 2 [MOD m] := by
  have hs : p ^ e ≡ p ^ (e % d) [MOD m] := by
    have ht := (h.pow (e / d)).mul_right (p ^ (e % d))
    rwa [← pow_mul, ← pow_add, Nat.div_add_mod e d, one_pow, one_mul] at ht
  exact (hs.mul_right _).add_right _

private lemma block {p q e : ℕ}
    (hq : q.Prime) (hqd : q ∣ p^4 + 1) (h5 : 5 ∣ q - 1)
    (hcyc : p^8 ≡ 1 [MOD 5]) (hbad : ¬5 ∣ p^3 * (p-1) + 2)
    (he : e % 8 = 3) :
    p^e * (p - 1) + 2 ≠ 2 * ∏ r ∈ (p^(e+1)+1).primeFactors, (r-1) := by
  have hd : p^4 + 1 ∣ p^(e+1) + 1 := by
    have hodd : Odd (2*(e / 8) + 1) := ⟨_, rfl⟩
    have h := hodd.nat_add_dvd_pow_add_pow (p^4) 1
    rwa [one_pow, ← pow_mul, show 4 * (2 * (e / 8) + 1) = e + 1 by omega] at h
  have hqmem : q ∈ (p^(e+1)+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqd.trans hd, by omega⟩
  have hmod := stripCycles (e := e) hcyc
  rw [he] at hmod
  intro heq
  apply hbad
  apply (hmod.dvd_iff (dvd_refl 5)).mp
  rw [heq]
  exact dvd_mul_of_dvd_right (h5.trans (Finset.dvd_prod_of_mem (fun r => r - 1) hqmem)) _

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p b hlo hhi hp hr _ h4 _ h2 _
  have hn : p ≠ 427 := by intro h; subst p; norm_num at hp
  have hps : p = 331 ∨ p = 379 ∨ p = 475 ∨ p = 523 ∨ p = 571 := by omega
  have hcyc : p^16 ≡ 1 [MOD 64] := by
    rcases hps with rfl | rfl | rfl | rfl | rfl <;> decide
  have hc : 64 ∣ p^((2*b+1) % 16) * (p-1) + 2 :=
    ((stripCycles (e := 2*b+1) hcyc).dvd_iff (dvd_refl 64)).mp
      (dvd_trans (by decide : 64 ∣ 8192) h2)
  have hexp : (2*b+1) % 16 = 3 ∨ (2*b+1) % 16 = 7 ∨
      (2*b+1) % 16 = 11 ∨ (2*b+1) % 16 = 15 := by omega
  have hshape : (p = 331 ∨ p = 523) ∧ (2*b+1) % 8 = 3 := by
    rcases hexp with h | h | h | h <;> rw [h] at hc <;>
      rcases hps with rfl | rfl | rfl | rfl | rfl <;>
      omega
  rcases hshape with ⟨rfl | rfl, he⟩
  · exact block (by norm_num : Nat.Prime 41) (by decide) (by decide) (by decide) (by decide) he
  · exact block bigPrime (by decide) (by decide) (by decide) (by decide) he
