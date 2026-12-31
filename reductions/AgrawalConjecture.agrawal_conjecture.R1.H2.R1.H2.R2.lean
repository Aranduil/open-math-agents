import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1
import Mathlib

/-!
# A degree gap in the positive lifting branch of Agrawal's conjecture

Write r = p^(k+1). Strip all powers of a prime q dividing n in characteristic
q. A remaining exponent t strictly between 1 and 2r forces X^(r+1)-1
to divide a power of X-1. We exclude this for odd prime powers of
exponent at least two.
-/
-- Reduction AgrawalConjecture.agrawal_conjecture.R1.H2.R1.H2.R2
-- Credit: @kumagi

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H2_R2

open Polynomial

variable {K : Type*} [Field K]

lemma deg (m : ℕ) : (X^m - 1 : K[X]).natDegree = m := by
  simpa using (natDegree_X_pow_sub_C (R := K) (n := m) (r := 1))

lemma shrink {t : ℕ} (ht : 1 < t) :
    ((X-1 : K[X])^t - (X^t-1)).natDegree < t := by
  have h1 : IsMonicOfDegree (X-1 : K[X]) 1 := by
    simpa using (isMonicOfDegree_X_sub_one (1 : K))
  apply IsMonicOfDegree.natDegree_sub_lt (by omega)
  · simpa using h1.pow t
  · exact ⟨deg _,by simpa using (monic_X_pow_sub_C (1 : K) (n := t) (by omega))⟩

lemma weightedDerivative {t : ℕ} (ht : 0 < t) :
    X*(X-1)*derivative ((X-1 : K[X])^t - (X^t-1)) =
      C (t : K) * (X*((X-1)^t - (X^t-1)) + (X^t-X)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [derivative_sub,derivative_sub,derivative_pow,derivative_pow,derivative_sub,
    derivative_X,derivative_one,Nat.succ_sub_one,pow_succ,pow_succ]
  ring

lemma force {r t : ℕ} (hr : 1 < r) (ht : 1 < t) (hlt : t < 2*r)
    (hnt : (t : K) ≠ 0) (hnr : (r : K) ≠ 0)
    (h : (X^r-1 : K[X]) ∣ (X-1)^t - (X^t-1)) :
    (X^(r+1)-1 : K[X]) ∣ (X-1)^(t+1) := by
  obtain ⟨H,e⟩ := h
  have de := congrArg derivative e
  rw [derivative_sub,derivative_sub,derivative_pow,derivative_X_pow,derivative_sub,
    derivative_X,derivative_one,derivative_mul,derivative_sub,derivative_X_pow,derivative_one] at de
  have atOne := congrArg (eval (1 : K)) de
  simp [zero_pow (show t-1 ≠ 0 by omega)] at atOne
  have hn : H ≠ 0 := by
    intro hz
    simp [hz,hnt] at atOne
  have dh := shrink (K := K) ht
  have hx : (X^r-1 : K[X]) ≠ 0 := fun hz => by
    have := deg (K := K) r
    rw [hz,natDegree_zero] at this
    omega
  rw [e,natDegree_mul hx hn,deg] at dh
  let b := t-r
  have ht' : t = r+b := by unfold b;omega
  have hb : b < r := by omega
  have hder := weightedDerivative (K := K) (t := t) (by omega)
  rw [e,derivative_mul,derivative_sub,derivative_X_pow,derivative_one] at hder
  have hp : (X:K[X])*X^(r-1) = X^r := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hpow : (X:K[X])^t = X^r * X^b := by rw [← pow_add,← ht']
  have dv : (X^r-1 : K[X]) ∣ C (r:K)*(X-1)*H - C (t:K)*(X^b-X) := by
    refine ⟨C (t:K)*(X*H + X^b) - C (r:K)*(X-1)*H - X*(X-1)*derivative H,?_⟩
    rw [hpow] at hder
    linear_combination hder - C (r:K)*(X-1)*H*hp
  have he : C (r:K)*(X-1)*H = C (t:K)*(X^b-X) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt dv
    rw [deg]
    refine lt_of_le_of_lt (natDegree_sub_le ..) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (natDegree_mul_le ..) ?_
      have h1 : (C (r:K)*(X-1)).natDegree ≤ (C (r:K)).natDegree + (X-1:K[X]).natDegree := natDegree_mul_le
      have h2 := natDegree_sub_le (X : K[X]) 1
      simp only [natDegree_C,natDegree_X,natDegree_one] at h1 h2
      omega
    · refine lt_of_le_of_lt (natDegree_mul_le ..) ?_
      have h1 := natDegree_sub_le ((X:K[X])^b) X
      rw [natDegree_C]
      rw [natDegree_X_pow,natDegree_X] at h1
      omega
  have hh := congrArg (eval (1:K)) (congrArg derivative he)
  simp [derivative_mul,derivative_X_pow] at hh
  have hb0 : (b:K) = 0 := by
    apply mul_left_cancel₀ hnt
    linear_combination -hh - atOne
  have htr : (t:K) = (r:K) := by rw [ht',Nat.cast_add,hb0,add_zero]
  rw [htr,mul_assoc] at he
  have hid := mul_left_cancel₀ (show C (r:K) ≠ 0 by rw [Ne, C_eq_zero];exact hnr) he
  refine ⟨X^b-1,?_⟩
  rw [pow_succ]
  rw [hpow] at e
  linear_combination (X-1)*e + (X^r-1)*hid

/-- For k positive, p^(k+1)+1 has both a factor two and an odd
divisor greater than one. -/
lemma twoParts {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k) :
    2 ∣ p^(k+1)+1 ∧ ∃ d : ℕ, 1 < d ∧ Odd d ∧ d ∣ p^(k+1)+1 := by
  have ho := hp.odd_of_ne_two (by omega)
  have hs : p < p^(k+1) := by
    simpa using Nat.pow_lt_pow_right (show 1 < p by omega) (show 1 < k+1 by omega)
  constructor
  · have hh : Odd (p^(k+1)) := ho.pow
    obtain ⟨a,ha⟩ := hh
    omega
  obtain ⟨a,ha⟩ := ho
  have hmod : p^2 ≡ 1 [MOD 2*(p+1)] := by
    symm
    apply (Nat.modEq_iff_dvd' (by nlinarith)).mpr
    refine ⟨a,?_⟩
    rw [Nat.sub_eq_iff_eq_add (by nlinarith),ha]
    ring
  rcases Nat.even_or_odd (k+1) with ⟨l,hl⟩|⟨l,hl⟩
  · have hh : 1 ≡ p^(k+1) [MOD 2*(p+1)] := by
      rw [hl,← two_mul,pow_mul]
      simpa using (hmod.pow l).symm
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hh
    rw [Nat.sub_eq_iff_eq_add (by omega)] at hu
    refine ⟨(p+1)*u+1,by nlinarith,⟨(a+1)*u,by rw [ha];ring⟩,2,?_⟩
    rw [hu];ring
  · have hh : p ≡ p^(k+1) [MOD 2*(p+1)] := by
      rw [hl,pow_succ,pow_mul]
      simpa using (hmod.pow l).symm.mul_right p
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hs.le).mp hh
    rw [Nat.sub_eq_iff_eq_add hs.le] at hu
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro he;rw [he,mul_zero] at hu;omega)
    refine ⟨2*u+1,by omega,⟨u,rfl⟩,p+1,?_⟩
    rw [hu];ring

lemma obstruction {q p k t : ℕ} [Fact q.Prime] (hp : p.Prime)
    (hp3 : 3 ≤ p) (hk : 0 < k) :
    ¬ ((X : Polynomial (ZMod q))^(p^(k+1)+1)-1) ∣ (X-1)^(t+1) := by
  intro h
  obtain ⟨h2,d,hd,ho,hdiv⟩ := twoParts hp hp3 hk
  have aux (u : ℕ) (hu : 1 < u) (hm : u ∣ p^(k+1)+1) : q ∣ u := by
    by_contra hqu
    have hs : (X^u-1 : Polynomial (ZMod q)).Separable :=
      X_pow_sub_one_separable_iff.mpr (fun he => hqu ((ZMod.natCast_eq_zero_iff _ _).mp he))
    have hv : (X^u-1 : Polynomial (ZMod q)) ∣ (X-1)^(t+1) := by
      apply dvd_trans _ h
      obtain ⟨v,hv⟩ := hm
      rw [hv,pow_mul]
      exact sub_one_dvd_pow_sub_one _ _
    have hh := (hs.squarefree.dvd_pow_iff_dvd (Nat.succ_ne_zero t)).mp hv
    have he := eq_zero_of_dvd_of_natDegree_lt hh (by
      rw [deg]
      exact lt_of_le_of_lt (natDegree_sub_le ..) (by simpa))
    exact X_sub_C_ne_zero (1 : ZMod q) (by simpa using he)
  have hq := (Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp
    (aux 2 (by decide) h2)
  have hv := aux d hd hdiv
  rw [hq] at hv
  obtain ⟨a,ha⟩ := ho
  omega

lemma strip {q r n t a : ℕ} [Fact q.Prime] (hqr : (r : ZMod q) ≠ 0)
    (he : n = t*q^a)
    (h : ((X : Polynomial (ZMod q))^r-1)^2 ∣ (X-1)^n - (X^n-1)) :
    ((X : Polynomial (ZMod q))^r-1) ∣ (X-1)^t - (X^t-1) := by
  have hs := (X_pow_sub_one_separable_iff.mpr hqr).squarefree
  apply (hs.dvd_pow_iff_dvd (show q^a ≠ 0 from pow_ne_zero _ (Fact.out : q.Prime).ne_zero)).mp
  rw [sub_pow_char_pow,sub_pow_char_pow,one_pow,← pow_mul,← pow_mul,← he]
  exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h

def H1 : Prop := ∀ n p k : ℕ, 1 < n → ¬ n.Prime → p.Prime → 3 ≤ p → n.Coprime p → 0 < k →
    p ^ k ∣ n - 1 → IsPrimePow n →
    ((X : Polynomial (ZMod n)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    p ^ (k+1) ∣ n-1

def H2 : Prop := ∀ n p k : ℕ, 1 < n → ¬ IsPrimePow n → p.Prime → 3 ≤ p → n.Coprime p → 0 < k →
    p ^ k ∣ n - 1 →
    ((X : Polynomial (ZMod n)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    (∀ d : ℕ, IsPrimePow d → d ∣ n → 2*p^(k+1)*d < n) →
    (∀ q a t : ℕ, q.Prime → q ∣ n → n = t*q^a → ¬ q ∣ t →
      ((X : Polynomial (ZMod q)) ^ (p ^ (k + 1)) - 1) ∣
        ((X : Polynomial (ZMod q)) - 1) ^ t - ((X : Polynomial (ZMod q)) ^ t - 1)) →
    p ^ (k+1) ∣ n-1

/-- Quantitative consequence independent of the lifting hypotheses.
Every prime power divisor of a non-prime-power solution has cofactor
strictly larger than twice the polynomial period. -/
theorem divisorBound {n p k : ℕ} (hn : 1 < n) (hpower : ¬ IsPrimePow n)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hcop : n.Coprime p) (hk : 0 < k)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1))
    (d : ℕ) (hd : IsPrimePow d) (hdn : d ∣ n) : 2*p^(k+1)*d < n := by
  obtain ⟨q,b,hq,hb,rfl⟩ := (isPrimePow_nat_iff d).mp hd
  have hqn := dvd_trans (dvd_pow_self q hb.ne') hdn
  obtain ⟨a,t,hqt,hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) q hq.ne_one
  have he : n = t*q^a := hfac.trans (Nat.mul_comm _ _)
  let _ : Fact q.Prime := ⟨hq⟩
  have hr : (↑(p^(k+1) : ℕ) : ZMod q) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact hq.coprime_iff_not_dvd.mp ((Nat.Coprime.of_dvd_left hqn hcop).pow_right _)
  have ht : 1 < t := by
    by_contra! h
    interval_cases t
    · simp at he;omega
    · rw [one_mul] at he
      by_cases hz : a = 0
      · simp [hz] at he;omega
      exact hpower ((isPrimePow_nat_iff n).mpr ⟨q,a,hq,Nat.pos_of_ne_zero hz,he.symm⟩)
  have hpass := strip hr he (hl q hq hqn)
  have hdiv : q^b ∣ q^a :=
    ((hq.coprime_iff_not_dvd.mpr hqt).pow_left b).dvd_of_dvd_mul_right (hfac ▸ hdn)
  have hlt : 2*p^(k+1) < t := by
    have heq : 2*p^(k+1) ≠ t := by
      intro eq
      have hpn : p ∣ n := by
        rw [he,← eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
      exact hp.coprime_iff_not_dvd.mp hcop.symm hpn
    apply lt_of_le_of_ne _ heq
    by_contra! hlower
    have hnt : (t : ZMod q) ≠ 0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff]
    have hsize : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
    exact obstruction (q := q) (t := t) hp hp3 hk (force hsize ht hlower hnt hr hpass)
  rw [he]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (pow_pos hq.pos b))
    (Nat.mul_le_mul_left t (Nat.le_of_dvd (pow_pos hq.pos a) hdiv))

/-- For two prime-power factors the bound is quadratic. -/
theorem twoFactorBound {n r u v : ℕ}
    (hb : ∀ d : ℕ, IsPrimePow d → d ∣ n → 2*r*d < n)
    (hu : IsPrimePow u) (hv : IsPrimePow v) (he : n = u*v) : (2*r)^2 < n := by
  subst n
  have h1 := hb u hu (dvd_mul_right _ _)
  have h2 := hb v hv (dvd_mul_left _ _)
  rw [mul_comm u v] at h1
  rw [pow_two]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_mul_lt_mul_right h2)
    (Nat.lt_of_mul_lt_mul_right h1)

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1.H2 := by
  intro ha hb n p k hn hnp hp hp3 hcop hk hd hglobal hl
  by_cases hpower : IsPrimePow n
  · exact ha n p k hn hnp hp hp3 hcop hk hd hpower hglobal
  apply hb n p k hn hpower hp hp3 hcop hk hd hglobal
  · exact divisorBound hn hpower hp hp3 hcop hk hl
  intro q a t hq hqn he _
  let _ : Fact q.Prime := ⟨hq⟩
  have hr : (↑(p^(k+1) : ℕ) : ZMod q) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact hq.coprime_iff_not_dvd.mp ((Nat.Coprime.of_dvd_left hqn hcop).pow_right _)
  exact strip hr he (hl q hq hqn)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H2_R2
