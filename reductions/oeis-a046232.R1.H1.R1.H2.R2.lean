import OMAReductions.R_oeis_a046232_R1_H1_R1
import Mathlib

/-
# A valuation gap around powers of four

Credit: @retiredrats
Source: https://oeis.org/A046232

For k = 1 + 4^t b with 4 not dividing b, reflection of its
cube pins the error above the leading 4^L to a factor-four band.
When L=3m, a nonstandard solution has 2t ≤ m. Write w=m-2t.
If 4^t > 100 (4^w)^3, the cube has widely spaced blocks.
The first two interior blocks would give two smaller palindromes
whose values satisfy a quadratic equation. H3 excludes them.
The last step only has the complementary range and the other two
lengths modulo three, always with the factor-four constraint.
-/

namespace OMA.R_oeis_a046232_R1_H1_R1_H2_R2

def H1 : Prop :=
  ∀ k t b : ℕ, 1 < k → 0 < t → ¬ 4 ∣ b → k = 1 + 4^t*b →
    (Nat.digits 4 (k^3)).reverse = Nat.digits 4 (k^3) →
    ∃ L : ℕ, 4^L ≤ k^3 ∧ k^3 < 4^(L+1) ∧ (∀ i ≤ L, (k^3) / 4^i % 4 = (k^3) / 4^(L-i) % 4) ∧
      4^L*(4^t+1) ≤ 4^t*k^3 ∧ 4^t*k^3 < 4^L*(4^t+4)

def H2 : Prop :=
  ∀ t w c : ℕ, 100*(4^w)^3 < 4^t → 3*c < 4*4^w →
    (∀ i ≤ (3*(2*t+w)), ((1+c*4^t+4^w*(4^t)^2)^3) / 4^i % 4 = ((1+c*4^t+4^w*(4^t)^2)^3) / 4^((3*(2*t+w))-i) % 4) →
    (∀ i ≤ w, (3*c) / 4^i % 4 = (3*c) / 4^(w-i) % 4) ∧ (∀ i ≤ (2*w), (3*(c^2+4^w)) / 4^i % 4 = (3*(c^2+4^w)) / 4^((2*w)-i) % 4) ∧ 3*(c^2+4^w) < 4*(4^w)^2

def H3 : Prop :=
  ∀ w c : ℕ, ¬ 4 ∣ c → 3*c < 4*4^w → (∀ i ≤ w, (3*c) / 4^i % 4 = (3*c) / 4^(w-i) % 4) →
    (∀ i ≤ (2*w), (3*(c^2+4^w)) / 4^i % 4 = (3*(c^2+4^w)) / 4^((2*w)-i) % 4) → 3*(c^2+4^w) < 4*(4^w)^2 → False

def H4 : Prop :=
  ∀ k t b L : ℕ, 301 < k → 0 < t → ¬ 4 ∣ b → k = 1 + 4^t*b →
    4^L ≤ k^3 → k^3 < 4^(L+1) →
    4^L*(4^t+1) ≤ 4^t*k^3 → 4^t*k^3 < 4^L*(4^t+4) →
    (∀ m : ℕ, L = 3*m → 2*t ≤ m ∧ 4^t ≤ 100*(4^(m-2*t))^3) →
    (∀ i ≤ L, (k^3) / 4^i % 4 = (k^3) / 4^(L-i) % 4) → False

lemma close {P k X : ℕ} (pos : 0 < P) (lo : P ≤ k)
    (band : X*k^3 < P^3*(X+4)) : 3*X*(k-P) < 4*P := by
  have a : P+(k-P)=k := Nat.add_sub_of_le lo
  rw [← a] at band
  apply (Nat.mul_lt_mul_left (show 0 < P^2 by positivity)).mp
  nlinarith only [band,show 0 ≤ 3*X*P*(k-P)^2+X*(k-P)^3 from Nat.zero_le _]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a046232_R1_H1_R1.H2 := by
  intro first split_blocks exclude rest k hk hk4 pal
  obtain ⟨t,b,nb,hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show k-1 ≠ 0 by omega) 4 (by decide)
  have e : k = 1+4^t*b := by omega
  have ht : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,pow_zero,one_mul] at e
    omega
  obtain ⟨L,lo,hi,sym,low,high⟩ := first k t b (by omega) ht nb e pal
  by_contra nonstandard
  apply rest k t b L hk ht nb e lo hi low high _ sym
  intro m len
  subst L
  rw [mul_comm 3 m,pow_mul] at lo high
  rw [pow_succ (4:ℕ),mul_comm 3 m,pow_mul] at hi
  have pos : 0 < (4:ℕ)^m := by positivity
  have kp : 4^m ≤ k := by
    by_contra! h
    exact (Nat.not_lt_of_le lo) (Nat.pow_lt_pow_left h (by decide))
  have tm : t ≤ m := by
    by_contra! bad
    have gt := Nat.pow_le_pow_right (by decide : 0 < 4) (show m+1 ≤ t by omega)
    rw [pow_succ] at gt
    have big : 4^m*4 ≤ k := by
      have v := Nat.mul_le_mul_left (4^t) (show 1 ≤ b by omega)
      omega
    have a := Nat.pow_le_pow_left big 3
    nlinarith [show 0 < (4^m)^3 by positivity]
  have neq : k ≠ 4^m + 1 := fun eq => nonstandard ⟨m,by omega,eq⟩
  have kk : 4^m < k := by
    rcases kp.eq_or_lt with eq|lt
    · have h4 : 4 ∣ 4^m := dvd_pow_self 4 (by omega)
      omega
    · exact lt
  have hd : 4^t ∣ k-1-4^m := Nat.dvd_sub (show 4^t ∣ k-1 from ⟨b,hb⟩) (pow_dvd_pow 4 tm)
  obtain ⟨c,hc⟩ := hd
  have hcpos : 1 ≤ c := by
    by_contra! h
    rw [show c = 0 by omega,mul_zero] at hc
    omega
  have gap : k-4^m = 1+4^t*c := by omega
  have a := close pos kp high
  rw [gap] at a
  have twice : 2*t ≤ m := by
    by_contra! h
    have v := Nat.pow_le_pow_right (by decide : 0 < 4) (show m+1 ≤ 2*t by omega)
    rw [pow_succ,two_mul,pow_add] at v
    have u := Nat.mul_le_mul_left (4^t*4^t) hcpos
    nlinarith
  refine ⟨twice,?_⟩
  by_contra! far
  set w := m-2*t
  have ew : m = 2*t+w := (Nat.add_sub_of_le twice).symm
  have pw : 4^m = 4^w*(4^t)^2 := by
    conv => lhs;rw [ew,add_comm,pow_add,mul_comm 2 t,pow_mul]
  have small : 3*c < 4*4^w := by
    rw [pw] at a
    apply (Nat.mul_lt_mul_left (show 0 < (4^t)^2 by positivity)).mp
    nlinarith
  have nc : ¬ 4 ∣ c := by
    have key : b = 4^w*4^t+c := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 4^t by positivity)
      rw [← hb]
      have h : k-1 = 4^m+4^t*c := by omega
      rw [h,pw];ring
    intro u
    apply nb
    rw [key]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ ht.ne') _) u
  have hform : k = 1+c*4^t+4^w*(4^t)^2 := by
    rw [← pw,mul_comm c];omega
  rw [hform,ew] at sym
  obtain ⟨p,q,r⟩ := split_blocks t w c far small sym
  exact exclude w c nc small p q r

end OMA.R_oeis_a046232_R1_H1_R1_H2_R2
