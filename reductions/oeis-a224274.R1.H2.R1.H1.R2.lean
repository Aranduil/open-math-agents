import OMAReductions.R_oeis_a224274_R1_H2_R1

/-
# A224274: eliminating multiples of four and twice prime powers

Credit: @retiredrats
Source: https://oeis.org/A224274
The valuation argument starts with the calculation by @wangjinyuan,
and the mod 64 pattern was noted experimentally by @PianothShaveck.
-- Source: https://lefttosolve.com/p/oeis-a224274 (via LTS Wiki)

After removing all powers of two but one, only the odd part m
matters modulo 64. Binary digit sums force 3m = 2^d+1. The
remaining branch is n=2m with at least two different prime divisors
in m. An additional local test is imposed on every prime divisor.
-/
namespace OMA.R_oeis_a224274_R1_H2_R1_H1_R2
open OMA.S_oeis_a224274

def H1 : Prop :=
  (∀ t : ℕ, 0 < t → a (4*t) ≡ a (2*t) [MOD 64]) ∧
  (∀ p k : ℕ, p.Prime → 0 < k → a (p*k) ≡ a k [MOD p]) ∧
  (∀ k : ℕ, 0 < k → a (3*k) ≡ a k [MOD 9])

def H2 : Prop :=
  ∀ m d : ℕ, 0 < m → 3*m=2^d+1 → ¬ (a (2*m) ≡ 1 [MOD 64])

def H3 : Prop :=
  ∀ m d : ℕ, 1 < m → Odd m → 3*m=2^d+1 →
    (∀ p e : ℕ, p.Prime → 0 < e → m ≠ p^e) →
    (∀ p e k : ℕ, p.Prime → 0 < e → m=p^e*k → a (2*k) ≡ 1 [MOD p]) →
    (∀ p e k j : ℕ, p.Prime → 0 < e → ¬p ∣ k → 2*m=p^e*k → 0 < j →
      (k-1)%p^j+(3*k)%p^j < p^j) →
    ¬ (a (2*m) ≡ 1 [MOD (2*m)^3])

-- Valuation lemma from @wangjinyuan, 2026-12-03, A224274.
theorem valuation_choose_four (n : ℕ) :
    padicValNat 2 ((4 * n).choose n) = (Nat.digits 2 (3 * n)).sum := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hn : n = 0
  · subst n
    simp
  have hdigits : (Nat.digits 2 (4 * n)).sum = (Nat.digits 2 n).sum := by
    rw [show 4 * n = 2 ^ 2 * n by omega,
      Nat.digits_base_pow_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero hn)]
    simp
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits
    (p := 2) (n := 4 * n) (k := n) (by omega)
  rw [show 4 * n - n = 3 * n by omega, hdigits] at h
  omega

theorem weight {n : ℕ} (hn : 0 < n) (odd : Odd (a n)) :
    (Nat.digits 2 (3*n)).sum = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have nz : a n ≠ 0 := by have := Nat.odd_iff.mp odd;omega
  have e : (4*n).choose n=4*a n := by
    have dvd : 4 ∣ (4*n).choose n := ⟨(4*n-1).choose (n-1),Nat.choose_mul_right hn.ne'⟩
    exact (Nat.mul_div_cancel' dvd).symm
  have v : padicValNat 2 (a n) = 0 := padicValNat.eq_zero_of_not_dvd
    (by have := Nat.odd_iff.mp odd;omega)
  rw [← valuation_choose_four,e,padicValNat.mul (by decide : 4 ≠ 0) nz,v,add_zero]
  exact padicValNat.prime_pow 2

theorem positive_weight {n : ℕ} (hn : 0 < n) : 0 < (Nat.digits 2 n).sum := by
  obtain ⟨i,u,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have o := Nat.odd_iff.mp odd
  have pos : 0 < u := by omega
  rw [Nat.digits_base_pow_mul (by decide) pos,List.sum_append,
    Nat.digits_def' (by decide) pos,List.sum_cons]
  omega

theorem binary {m : ℕ} (mp : 0 < m) (odd : Odd m)
    (w : (Nat.digits 2 (3*m)).sum = 2) : ∃ d : ℕ, 3*m=2^d+1 := by
  have md := Nat.odd_iff.mp ((show Odd 3 by decide).mul odd)
  have pos : 0 < 3*m := by omega
  rw [Nat.digits_def' (by decide) pos,List.sum_cons,md] at w
  obtain ⟨k,u,o,e⟩ := Nat.exists_eq_two_pow_mul_odd (show 3*m/2 ≠ 0 by omega)
  have a := Nat.odd_iff.mp o
  have b : 0 < u := by omega
  rw [e,Nat.digits_base_pow_mul (by decide) b,List.sum_append,
    Nat.digits_def' (by decide) b,List.sum_cons,a] at w
  have h : u=1 := by
    by_contra! ne
    have := positive_weight (by omega : 0 < u/2)
    omega
  refine ⟨k+1,?_⟩
  rw [h,mul_one] at e
  rw [pow_succ];omega

theorem repeated_two (h : H1) (k m : ℕ) (mp : 0 < m) :
    a (2^(k+1)*m) ≡ a (2*m) [MOD 64] := by
  induction k with
  | zero => rw [pow_one]
  | succ k ih =>
    have pos : 0 < 2^k*m := by positivity
    have e := h.1 _ pos
    rw [show 2^(k.succ+1)*m=4*(2^k*m) by rw [pow_succ,pow_succ];ring]
    rw [show 2^(k+1)*m=2*(2^k*m) by rw [pow_succ];ring] at ih
    exact e.trans ih

theorem repeated_prime (h : H1) {p : ℕ} (hp : p.Prime) (e k : ℕ) (hk : 0 < k) :
    a (p^e*k) ≡ a k [MOD p] := by
  induction e with
  | zero => rw [pow_zero,one_mul]
  | succ e ih =>
    have := hp.pos
    rw [pow_succ',mul_assoc]
    exact (h.2.1 p _ hp (by positivity)).trans ih

theorem repeated_three (h : H1) (e : ℕ) :
    a (3^e*2) ≡ 7 [MOD 9] := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ',mul_assoc]
    exact (h.2.2 _ (by positivity)).trans ih

theorem main : H1 → H2 → H3 → OMA.R_oeis_a224274_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn en carry accept
  have two : 2 ∣ n := even_iff_two_dvd.mp en
  have mod2 := accept.of_dvd (dvd_pow two (by decide : 3 ≠ 0))
  have odd : Odd (a n) := Nat.odd_iff.mpr mod2
  obtain ⟨e,m,om,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have pos : 0 < m := by have := Nat.odd_iff.mp om;omega
  have w := weight (by omega : 0 < n) odd
  rw [eq,show 3*(2^e*m)=2^e*(3*m) by ring,
    Nat.digits_base_pow_mul (by decide) (show 0 < 3*m by omega)] at w
  simp only [List.sum_append,List.sum_replicate,smul_zero,zero_add] at w
  obtain ⟨d,dm⟩ := binary pos om w
  have enonzero : e ≠ 0 := by
    intro h
    rw [h,pow_zero,one_mul] at eq
    have := Nat.odd_iff.mp om
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero enonzero
  by_cases nk : k ≠ 0
  · have four : 4 ∣ n := eq.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ k+1 by omega)) _
    have high := accept.of_dvd (pow_dvd_pow_of_dvd four 3)
    rw [eq] at high
    exact h2 m d pos dm (((repeated_two h1 k m pos).symm).trans high)
  have eq' : n=2*m := by rw [not_not.mp nk,pow_one] at eq;exact eq
  rw [eq'] at accept carry hn
  have loc (p e k : ℕ) (hp : p.Prime) (he : 0 < e) (ep : m=p^e*k) :
      a (2*k) ≡ 1 [MOD p] := by
    have kp : 0 < k := by by_contra! z;rw [show k=0 by omega,mul_zero] at ep;omega
    have en : 2*m=p^e*(2*k) := by rw [ep];ring
    have pv : p ∣ 2*m := en.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _
    have localp := accept.of_dvd (dvd_pow pv (by decide : 3 ≠ 0))
    rw [en] at localp
    exact (repeated_prime h1 hp e _ (by omega : 0 < 2*k)).symm.trans localp
  have not_power (p e : ℕ) (hp : p.Prime) (he : 0 < e) (ep : m=p^e) : False := by
    have t := loc p e 1 hp he (by rw [ep,mul_one])
    have val : a (2*1)=7 := by decide
    rw [val] at t
    have dvd : p ∣ 6 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 7)).mp t.symm
    have alt : p=2 ∨ p=3 := by
      rcases hp.dvd_mul.mp (show p ∣ 2*3 from dvd) with a|a
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp a)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp a)
    rcases alt with rfl|rfl
    · have mul : 2 ∣ m := ep.symm ▸ dvd_pow_self _ he.ne'
      have := Nat.odd_iff.mp om
      omega
    · have tri : 3 ∣ m := ep.symm ▸ dvd_pow_self _ he.ne'
      have tr : 9 ∣ (2*m)^3 := dvd_trans (pow_dvd_pow 3 (by decide : 2 ≤ 3))
        (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right tri _) 3)
      have b := accept.of_dvd tr
      rw [ep,mul_comm 2] at b
      exact (by decide : ¬ (7 ≡ 1 [MOD 9])) ((repeated_three h1 e).symm.trans b)
  exact h3 m d (by omega) om dm not_power loc carry accept

end OMA.R_oeis_a224274_R1_H2_R1_H1_R2
