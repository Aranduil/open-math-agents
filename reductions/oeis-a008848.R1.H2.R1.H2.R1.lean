import OMAReductions.R_oeis_a008848_R1_H2_R1

-- Credit: @sunidhiashtekar. The parent isolates the prime-base Goormaghtigh question.
namespace OMA.R_oeis_a008848_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

private theorem split_base {p r e t : ℕ} (hp : 2 ≤ p) (hr : r.Prime) (hpr : p < r)
    (he : 1 ≤ e) (h : (∑ j ∈ range (2*e+1), p^j) = 1+r*t) :
    r ∣ p^e-1 ∨ r ∣ p^e+1 := by
  have hgeom := geom_sum_mul_of_one_le (by omega : 1 ≤ p) (2*e+1)
  have hex : p^(2*e+1) = p^e*p^e*p := by
    rw [show 2*e = e+e by omega,pow_succ,pow_add]
  rw [h,hex] at hgeom
  have hpow : 1 < p^e := one_lt_pow₀ (by omega) (by omega)
  have hpred : p-1+1 = p := by omega
  have hpred' : p^e-1+1 = p^e := by omega
  have hpos : 0 < p^e*p^e*p := by positivity
  have hpred'' : p^e*p^e*p-1+1 = p^e*p^e*p := by omega
  have heq : r * (t*(p-1)) = p*((p^e-1)*(p^e+1)) := by
    nlinarith only [hgeom,hpred,hpred',hpred'',congrArg (fun x : ℕ => x*(p^e+1)*p) hpred']
  have hd : r ∣ p*((p^e-1)*(p^e+1)) := ⟨_,heq.symm⟩
  rcases hr.dvd_mul.mp hd with h1|h1
  · have := Nat.le_of_dvd (by omega : 0<p) h1
    omega
  exact hr.dvd_mul.mp h1

private theorem bound_base {p r e : ℕ} (hp : 2 ≤ p) (hr : r.Prime) (hpr : p < r)
    (he : 1 ≤ e) (h : (∑ j ∈ range (2*e+1), p^j) = 1+r+r^2) : r ≤ p^e+1 := by
  have hpow : 1 < p^e := one_lt_pow₀ (by omega) (by omega)
  have hs : (∑ j ∈ range (2*e+1), p^j) = 1+r*(1+r) := h.trans (by ring)
  rcases split_base hp hr hpr he hs with h1|h1
  · have := Nat.le_of_dvd (by omega : 0<p^e-1) h1
    omega
  · exact Nat.le_of_dvd (by omega) h1

private theorem short_repunit {p r e : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpr : p < r) (he : 1 ≤ e) (h : (∑ j ∈ range (2*e+1), p^j) = 1+r+r^2) :
    p = 2 ∧ e = 2 ∧ r = 5 := by
  have hp2 := hp.two_le
  have hrbound := bound_base hp2 hr hpr he h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have hlo : p^(k+1)*p^(k+1) + p*p^k*p^k ≤ 1+r+r^2 := by
    rw [← h,show 2*(k+1)+1 = (k+k+1)+1+1 by omega, sum_range_succ,sum_range_succ]
    simp only [pow_succ,pow_add]
    nlinarith only [Nat.zero_le (∑ j ∈ range (k+k+1), p^j)]
  have hupper := Nat.pow_le_pow_left hrbound 2
  have hk : p^k ≤ 3 := by
    by_contra! hlarge
    have hmul := Nat.mul_le_mul_left (p*p^k) hlarge
    have hpos : 1 ≤ p^k := Nat.one_le_pow _ _ (by omega)
    rw [show p^k.succ = p^k*p by rw [pow_succ]] at hrbound hupper hlo
    nlinarith [Nat.mul_le_mul_left p hlarge]
  have hk2 : k ≤ 1 := by
    by_contra! hlarge
    have h1 := Nat.pow_le_pow_right (by omega : 0 < p) (show 2 ≤ k by omega)
    nlinarith [Nat.pow_le_pow_left hp2 2]
  interval_cases k
  · simp [sum_range_succ] at h
    nlinarith
  · simp only [pow_one] at hk
    interval_cases p <;> norm_num [sum_range_succ] at h hrbound ⊢ <;>
      interval_cases r <;> norm_num at *

private theorem expand_last (r f : ℕ) : (∑ j ∈ range (2*f+1), r^j) =
    1 + r*(∑ j ∈ range (2*f), r^j) := by
  rw [sum_range_succ']
  simp only [pow_zero,pow_succ,← sum_mul]
  ring

def H1 : Prop :=
  ∀ p r e f : ℕ, p.Prime → r.Prime → p < r → 1 ≤ e → 2 ≤ f →
    (2*e+1).Prime → (2*f+1).Prime → (sigma 1 (p^(2*e))).Prime →
    r ∣ p^e-1 → sigma 1 (p^(2*e)) ≠ sigma 1 (r^(2*f))

def H2 : Prop :=
  ∀ p r e f : ℕ, p.Prime → r.Prime → p < r → 1 ≤ e → 2 ≤ f →
    (2*e+1).Prime → (2*f+1).Prime → (sigma 1 (p^(2*e))).Prime →
    r ∣ p^e+1 → sigma 1 (p^(2*e)) ≠ sigma 1 (r^(2*f))

theorem main : H1 → H2 → OMA.R_oeis_a008848_R1_H2_R1.H2 := by
  intro minus plus p r e f q hp hr hq hpr he hf hlen hlen' h₁ h₂
  have hequal := h₁.trans h₂.symm
  have hgeom := hequal
  rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hr] at hgeom
  by_cases hshort : f = 1
  · subst f
    have h3 : (∑ j ∈ range (2*e+1), p^j) = 1+r+r^2 := by
      convert hgeom using 1
      simp [sum_range_succ]
    obtain ⟨hP,hE,hR⟩ := short_repunit hp hr hpr he h3
    exact ⟨hP,hE,hR,rfl⟩
  · have hf2 : 2 ≤ f := by omega
    have hpq : (sigma 1 (p^(2*e))).Prime := by rwa [h₁]
    rcases split_base hp.two_le hr hpr he (hgeom.trans (expand_last r f)) with hm|hp'
    · exact False.elim (minus p r e f hp hr hpr he hf2 hlen hlen' hpq hm hequal)
    · exact False.elim (plus p r e f hp hr hpr he hf2 hlen hlen' hpq hp' hequal)

end OMA.R_oeis_a008848_R1_H2_R1_H2_R1
