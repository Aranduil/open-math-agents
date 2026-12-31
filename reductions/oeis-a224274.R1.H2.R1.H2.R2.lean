import OMAReductions.R_oeis_a224274_R1_H2_R1

/-
# Odd prime stripping to full local precision for OEIS A224274

Credit: @retiredrats
Source: https://oeis.org/A224274
Following the prime-stripping goal in @teamwong111's note:
-- Source: https://lefttosolve.com/p/oeis-a224274 (via LTS Wiki)

The p-power obstruction for every exponent e >= 2 is equivalent,
for each odd p, to testing a(p) modulo p^6. For mixed indices one
can omit the prime at full local precision and also remove its
entire power at cubic precision. The p=3 case is included.
-/

namespace OMA.R_oeis_a224274_R1_H2_R1_H2_R2
open OMA.S_oeis_a224274

def H1 : Prop :=
  ∀ p k e : ℕ, p.Prime → p ≠ 2 → 0 < k → Odd k → p^e ∣ p*k →
    a (p*k) ≡ a k [MOD (p^e)^3]

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → (p ≤ 2048 ∨ p=16843 ∨ p=2124679) →
    ¬ (a p ≡ 1 [MOD p^6])

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2048 < p → p ≠ 16843 → p ≠ 2124679 → ¬ (a p ≡ 1 [MOD p^6])

def H4 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ n.Prime →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬p ∣ m → n=p^e*m → 0 < j →
       (m-1)%p^j + (3*m)%p^j < p^j) →
    (∀ p e : ℕ, p.Prime → 2 ≤ e → n ≠ p^e) →
    (∀ p e m : ℕ, p.Prime → 0 < e → n=p^e*m →
      a m ≡ 1 [MOD p^3] ∧ a (p^(e-1)*m) ≡ 1 [MOD (p^e)^3]) →
    ¬ (a n ≡ 1 [MOD n^3])

theorem local_step (strip : H1) {p e m : ℕ} (hp : p.Prime) (ne : p ≠ 2)
    (em : 0 < m) (odd : Odd m) :
    a (p^(e+1)*m) ≡ a (p^e*m) [MOD (p^(e+1))^3] := by
  have t := hp.pos
  rw [show p^(e+1)*m=p*(p^e*m) by rw [pow_succ',mul_assoc]]
  exact strip p _ (e+1) hp ne (by positivity) (((hp.odd_of_ne_two ne).pow).mul odd)
    (by rw [← mul_assoc,← pow_succ'];exact dvd_mul_right _ _)

theorem stable (strip : H1) (p e m : ℕ) (hp : p.Prime) (ne : p ≠ 2)
    (em : 0 < m) (odd : Odd m) :
    a (p^e*m) ≡ a m [MOD p^3] := by
  induction e with
  | zero => rw [pow_zero,one_mul]
  | succ k ih =>
    exact ((local_step strip hp ne em odd).of_dvd
      (pow_dvd_pow_of_dvd (dvd_pow_self p (by omega : k+1 ≠ 0)) 3)).trans ih

theorem stabilization (strip : H1) (p e : ℕ) (hp : p.Prime) (ne : p ≠ 2) (he : 1 ≤ e) :
    a (p^e) ≡ a p [MOD p^6] := by
  induction e,he using Nat.le_induction with
  | base => rw [pow_one]
  | succ k hk ih =>
    have h := local_step (e:=k) (m:=1) strip hp ne (by decide) (by decide)
    rw [mul_one,mul_one] at h
    have dv : p^6 ∣ (p^(k+1))^3 := by
      rw [← pow_mul]
      exact pow_dvd_pow p (by omega)
    exact (h.of_dvd dv).trans ih

theorem power_iff (strip : H1) (p : ℕ) (hp : p.Prime) (ne : p ≠ 2) :
    (∀ e : ℕ, 2 ≤ e → ¬ (a (p^e) ≡ 1 [MOD (p^e)^3])) ↔ ¬ (a p ≡ 1 [MOD p^6]) := by
  constructor
  · intro all bad
    apply all 2 le_rfl
    rw [← pow_mul]
    exact (stabilization strip p 2 hp ne (by decide)).trans bad
  · intro no e he bad
    have dv : p^6 ∣ (p^e)^3 := by rw [← pow_mul];exact pow_dvd_pow p (by omega)
    exact no ((stabilization strip p e hp ne (by omega)).symm.trans (bad.of_dvd dv))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a224274_R1_H2_R1.H2 := by
  intro strip finite beyond mixed n hn odd composite carry accepted
  have nodiv : ¬ 2 ∣ n := by have := Nat.odd_iff.mp odd;omega
  have powerfree (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e) (eq : n=p^e) : False := by
    have ne : p ≠ 2 := fun h => nodiv (eq.symm ▸ h ▸ dvd_pow_self p (by omega : e ≠ 0))
    have no : ¬ (a p ≡ 1 [MOD p^6]) := by
      by_cases test : p ≤ 2048 ∨ p=16843 ∨ p=2124679
      · exact finite p hp ne test
      · exact beyond p hp (by omega) (by omega) (by omega)
    exact (power_iff strip p hp ne).mpr no e he (eq ▸ accepted)
  apply mixed n hn odd composite carry powerfree _ accepted
  intro p e m hp he eq
  have ne : p ≠ 2 := by
    intro h
    apply nodiv
    rw [eq,← h]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _
  have em : 0 < m := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at eq;omega)
  have om : Odd m := by
    rw [Nat.odd_iff]
    by_contra! bad
    exact nodiv (eq.symm ▸ dvd_mul_of_dvd_right
      (Nat.dvd_of_mod_eq_zero (show m%2=0 by omega)) _)
  rw [eq] at accepted
  have dvd : p^e ∣ p^e*m := dvd_mul_right _ _
  have full := accepted.of_dvd (pow_dvd_pow_of_dvd dvd 3)
  constructor
  · exact (stable strip p e m hp ne em om).symm.trans
      (full.of_dvd (pow_dvd_pow_of_dvd (dvd_pow_self _ he.ne') 3))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  exact (local_step strip hp ne em om).symm.trans full

end OMA.R_oeis_a224274_R1_H2_R1_H2_R2
