import OMAReductions.R_oeis_a046232_R1_H1_R1_H2_R2
import Mathlib

open OMA.R_oeis_a046232_R1_H1_R1_H2_R2

/-
# The zero run after the leading digit has prescribed length
Credit: @retiredrats
Source: https://oeis.org/A046232
The first nonzero digit after the units digit is at t in both k and k³.
Reflection puts it t positions below the leading digit as well.
-/

namespace FourMirror

/-- Reflection including possible zero padding, indexed from 0 to L. -/
def Symm (n L : ℕ) : Prop :=
  ∀ i ≤ L, n / 4^i % 4 = n / 4^(L-i) % 4


def top (n L i : ℕ) := n / 4^(L-i)
def dig (n i : ℕ) := n / 4^i % 4

lemma of_digits {n L : ℕ} (h : 4^L ≤ n) (cap : n < 4^(L+1))
    (pal : (Nat.digits 4 n).reverse = Nat.digits 4 n) : Symm n L := by
  have hl : (Nat.digits 4 n).length = L + 1 := by
    rw [Nat.length_digits 4 n (by decide)
      (ne_of_gt (lt_of_lt_of_le (by positivity) h)),Nat.log_eq_of_pow_le_of_lt_pow h cap]
  intro i le
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 4),
      ← Nat.getD_digits n (L-i) (by decide : 2 ≤ 4),
      List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  conv => lhs; rw [← pal,List.getElem?_reverse (by omega),hl,Nat.add_sub_cancel]

lemma recur {n L i : ℕ} (pal : Symm n L) (lt : i < L) :
    top n L (i+1) = 4*top n L i + dig n (i+1) := by
  unfold top dig
  rw [pal (i+1) lt, show L-i = L-(i+1)+1 by omega,
      pow_succ,← Nat.div_div_eq_div_mul,Nat.div_add_mod]

lemma first {n L : ℕ} (cap : n < 4^(L+1)) (pal : Symm n L) :
    top n L 0 = n%4 := by
  have e := pal 0 (by omega)
  simp only [pow_zero,Nat.div_one,Nat.sub_zero] at e
  have p : n / 4^L < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    rw [mul_comm,← pow_succ];exact cap)
  unfold top
  rw [Nat.sub_zero,e,Nat.mod_eq_of_lt p]

lemma empty {n L d i : ℕ} (cap : n < 4^(L+1)) (pal : Symm n L)
    (hd : d < 4) (le : i ≤ L) (lo : n%4^(i+1) = d) :
    top n L i = 4^i*d := by
  induction i with
  | zero =>
    rw [first cap pal,pow_zero,one_mul]
    simpa using lo
  | succ i ih =>
    have prev : n%4^(i+1) = d := by
      rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow 4 (Nat.le_succ (i+1))),lo]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hd (Nat.le_self_pow (by omega) _))
    have next : dig n (i+1) = 0 := by
      unfold dig
      rw [← Nat.mod_mul_right_div_self,← pow_succ,lo]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hd (Nat.le_self_pow (by omega) _))
    rw [recur pal le,ih (by omega) prev,next,pow_succ'];ring

lemma bounds {n L t : ℕ} (h : 1 < n) (cap : n < 4^(L+1))
    (pal : Symm n L) (ht : 0 < t) (lo : n%4^t = 1) (endd : dig n t ≠ 0) :
    4^L * (4^t+1) ≤ 4^t*n ∧ 4^t*n < 4^L * (4^t+4) := by
  have le : t ≤ L := by
    by_contra! hlt
    have hsmall := Nat.mod_eq_of_lt (lt_of_lt_of_le cap
      (Nat.pow_le_pow_right (by decide : 0 < 4) (show L+1 ≤ t by omega)))
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have e : top n L (s+1) = 4^(s+1)+dig n (s+1) := by
    rw [recur pal le,empty cap pal (by decide : 1<4) (by omega) lo,
        mul_one,pow_succ']
  have d : dig n (s+1) < 4 := Nat.mod_lt _ (by decide)
  have f : 4^L = 4^(s+1)*4^(L-(s+1)) := by rw [← pow_add,Nat.add_sub_of_le le]
  unfold top at e
  have lp : 0 < 4^(L-(s+1)) := by positivity
  have a : (4^(s+1)+1)*4^(L-(s+1)) ≤ n := (Nat.le_div_iff_mul_le lp).mp (by rw [e]; exact Nat.add_le_add_left (Nat.pos_of_ne_zero endd) _)
  have b : n < (4^(s+1)+4)*4^(L-(s+1)) := (Nat.div_lt_iff_lt_mul lp).mp (by rw [e]; exact Nat.add_lt_add_left d _)
  constructor
  · rw [f,mul_assoc,mul_comm (4^(L-(s+1)))]
    exact Nat.mul_le_mul_left _ a
  · rw [f,mul_assoc,mul_comm (4^(L-(s+1)))]
    exact (Nat.mul_lt_mul_left (by positivity)).mpr b

end FourMirror

open FourMirror

theorem OMA.solution : OMA.R_oeis_a046232_R1_H1_R1_H2_R2.H1 := by
  intro k t b hk ht hb e pal
  let u := 3*b+4^t*(3*b^2+4^t*b^3)
  have p : 1 < 4^t := Nat.one_lt_pow ht.ne' (by decide)
  have id : 1 + 4^t*u = k^3 := by rw [e];unfold u;ring
  have val := (Nat.div_mod_unique (Nat.zero_lt_of_lt p)).mpr ⟨id,p⟩
  have nz : dig (k^3) t ≠ 0 := by
    have a : 4 ∣ 4^t := dvd_pow_self 4 ht.ne'
    have d := dvd_mul_of_dvd_left a (3*b^2+4^t*b^3)
    unfold dig
    rw [val.1]
    unfold u
    omega
  let L := Nat.log 4 (k^3)
  have pos : 1 < k^3 := Nat.one_lt_pow (by decide) hk
  have low : 4^L ≤ k^3 := Nat.pow_log_le_self 4 (by omega)
  have high : k^3 < 4^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have sym := of_digits low high pal
  exact ⟨L,low,high,sym,bounds pos high sym ht val.2 nz⟩
