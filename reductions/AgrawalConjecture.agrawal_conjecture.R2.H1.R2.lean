import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2
import Mathlib

/-!
# Agrawal's squarefree branch: a strict cofactor bound at every prime power

For s a prime power dividing the period and q the largest prime of n,
the local congruence forces n/q > 2s. A smaller cofactor would force
s+1 to be a power of q with q < s. This leaves only s a power of two,
and then the largest prime is at least five, which is impossible.
-/
-- Reduction AgrawalConjecture.agrawal_conjecture.R2.H1.R2
-- Credit: @kumagi

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R2

open Polynomial

-- The degree argument through force adapts the lifting calculation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403122
-- Credit: @kumagi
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
    ∃ b : ℕ, 0 < b ∧ b < r ∧ (b:K) = 0 ∧
      (X-1 : K[X])^(t+1) = (X^(r+1)-1)*(X^b-1) := by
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
  refine ⟨b,by omega,hb,hb0,?_⟩
  rw [pow_succ]
  rw [hpow] at e
  linear_combination (X-1)*e + (X^r-1)*hid

/-- A proper divisor of a power of two still divides half of it.
For an odd exponent a, q^a is q modulo twice q-1. For an even one,
both q-1 and q+1 divide the power of two. -/
lemma noSuccessor {q k a : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hsmall : q < 2^k)
    (he : 2^k+1 = q^a) : False := by
  have hr : q^a-1 = 2^k := by omega
  have hm : q-1 ∣ 2^k := by rw [← hr]; exact Nat.sub_one_dvd_pow_sub_one q a
  obtain ⟨u,hu,eu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  rcases Nat.even_or_odd a with ⟨l,hl⟩|⟨l,hl⟩
  · have hv : q+1 ∣ 2^k := by
      rw [← hr]
      apply dvd_trans (show q+1 ∣ q^2-1 from ⟨q-1,by
        rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
        nlinarith [Nat.sub_add_cancel (show 1 ≤ q by omega),
          congrArg (fun x => q*x) (Nat.sub_add_cancel (show 1 ≤ q by omega))]⟩)
      exact Nat.pow_sub_one_dvd_pow_sub_one q (by rw [hl,← two_mul]; exact dvd_mul_right _ _)
    obtain ⟨v,_,ev⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
    have huv : u ≤ v := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by omega)
    have hd : q-1 ∣ q+1 := by rw [eu,ev];exact pow_dvd_pow _ huv
    have hh : q-1 ∣ 2 := by
      have := Nat.dvd_sub hd (dvd_refl (q-1))
      rwa [show q+1-(q-1) = 2 by omega] at this
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  · have huk : u < k := lt_of_le_of_ne hu (by intro h;rw [h] at eu;omega)
    have hd : 2*(q-1) ∣ 2^k := by
      rw [eu,← pow_succ']
      exact pow_dvd_pow _ huk
    obtain ⟨m,em⟩ := hq.odd_of_ne_two (by omega)
    have hs : q^2 ≡ 1 [MOD 2*(q-1)] := by
      symm
      apply (Nat.modEq_iff_dvd' (by nlinarith)).mpr
      refine ⟨m+1,?_⟩
      rw [em,Nat.add_sub_cancel,Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring
    have hqa : q ≡ q^a [MOD 2*(q-1)] := by
      rw [hl,pow_succ,pow_mul]
      simpa using (hs.pow l).symm.mul_right q
    have h1 : 1 ≡ q^a [MOD 2*(q-1)] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr (by rwa [hr])
    have bad := Nat.le_of_dvd (show 0 < q-1 by omega) (h1.trans hqa.symm).dvd'
    omega

lemma purePower {s q t : ℕ} [Fact q.Prime] (hs : 1 < s)
    (ht : 1 < t) (hl : t < 2*s) (htq : ¬q ∣ t) (hsq : ¬q ∣ s)
    (h : (X^s-1 : Polynomial (ZMod q)) ∣ (X-1)^t - (X^t-1)) :
    q < s ∧ ∃ a : ℕ, s+1 = q^a := by
  obtain ⟨b,hb,hbs,hbq,he⟩ := force hs ht hl
    (show (t : ZMod q) ≠ 0 by rwa [ne_eq,ZMod.natCast_eq_zero_iff])
    (show (s : ZMod q) ≠ 0 by rwa [ne_eq,ZMod.natCast_eq_zero_iff]) h
  refine ⟨lt_of_le_of_lt (Nat.le_of_dvd hb ((ZMod.natCast_eq_zero_iff _ _).mp hbq)) hbs,?_⟩
  obtain ⟨a,d,hqd,hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show s+1 ≠ 0 by omega)
    q (Fact.out : q.Prime).ne_one
  have hd0 : d ≠ 0 := fun h0 => hqd (h0 ▸ dvd_zero q)
  suffices d = 1 by exact ⟨a,by rwa [this,mul_one] at hd⟩
  have sep : (X^d-1 : Polynomial (ZMod q)).Separable :=
    X_pow_sub_one_separable_iff.mpr (fun h0 => hqd ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have hv : (X^d-1 : Polynomial (ZMod q)) ∣ (X-1)^(t+1) := by
    rw [he,hd,mul_comm (q^a),pow_mul]
    exact dvd_mul_of_dvd_left (sub_one_dvd_pow_sub_one _ _) _
  have hh := (sep.squarefree.dvd_pow_iff_dvd (Nat.succ_ne_zero t)).mp hv
  by_contra hn
  have hz := eq_zero_of_dvd_of_natDegree_lt hh (by
    rw [deg]
    exact lt_of_le_of_lt (natDegree_sub_le ..) (by simp;omega))
  exact X_sub_C_ne_zero (1 : ZMod q) (by simpa using hz)

/-- It suffices to inspect the largest prime of the squarefree input. -/
lemma largest {n p k q : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hsf : Squarefree n)
    (hp : p.Prime) (hk : 0 < k) (hc : n.Coprime (p^k))
    (hq : q.Prime) (hqn : q ∣ n) (hmax : ∀ l : ℕ, l.Prime → l ∣ n → l ≤ q)
    (h : (X^(p^k)-1 : Polynomial (ZMod q)) ∣ (X-1)^(n/q) - (X^(n/q)-1)) :
    2*p^k*q < n := by
  let _ : Fact q.Prime := ⟨hq⟩
  let t := n/q
  have he : q*t = n := Nat.mul_div_cancel' hqn
  have ht : 1 < t := by
    by_contra! hle
    interval_cases t
    · simp at he;omega
    · rw [mul_one] at he;exact hnp (he ▸ hq)
  have hqt : ¬q ∣ t := hq.coprime_iff_not_dvd.mp
    (Nat.coprime_of_squarefree_mul (by rwa [he]))
  let l := t.minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have hlt : l ∣ t := Nat.minFac_dvd t
  have hln : l ∣ n := by rw [← he];exact dvd_mul_of_dvd_right hlt _
  have hle : l < q := lt_of_le_of_ne (hmax l hl hln) (fun e => hqt (e ▸ hlt))
  have hl2 := hl.two_le
  have ho := hq.odd_of_ne_two (by omega)
  have hs : 1 < p^k := one_lt_pow₀ hp.one_lt hk.ne'
  have c : ¬q ∣ p^k := hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hqn hc)
  suffices hh : 2*p^k < t by
    exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hh hq.pos) ((Nat.mul_comm t q).trans he)
  have hne : t ≠ 2*p^k := by
    intro eq
    have hpn : p ∣ n := by
      rw [← he,eq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ hk.ne') _) _
    exact hp.coprime_iff_not_dvd.mp ((hc.of_dvd_right (dvd_pow_self _ hk.ne')).symm) hpn
  by_contra! hle'
  obtain ⟨hqs,a,ha⟩ := purePower hs ht (lt_of_le_of_ne hle' hne) hqt c h
  have h2 : 2 ∣ p^k := by
    obtain ⟨m,hm⟩ := (show Odd (q^a) from ho.pow)
    omega
  have ep := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow h2)
  have hlne : l ≠ 2 := by
    intro hleq
    have h2n : 2 ∣ n := hleq ▸ hln
    exact Nat.prime_two.coprime_iff_not_dvd.mp (hc.of_dvd_right h2).symm h2n
  have hq5 : 5 ≤ q := by
    obtain ⟨m,hm⟩ := ho
    omega
  rw [← ep] at hqs ha
  exact noSuccessor hq hq5 hqs ha

/-- At an even period evaluate at minus one. -/
lemma baseTwo {n s q : ℕ} (hc : n.Coprime s) (hs : 2 ∣ s) (hd : q ∣ n)
    (h : (X^s-1 : Polynomial (ZMod q)) ∣ (X-1)^(n/q) - (X^(n/q)-1)) :
    (2 : ZMod q)^(n/q) = 2 := by
  have hn := Nat.prime_two.coprime_iff_not_dvd.mp (hc.of_dvd_right hs).symm
  have ht : Odd (n/q) := Nat.not_even_iff_odd.mp (fun he =>
    hn (dvd_trans (even_iff_two_dvd.mp he) (Nat.div_dvd_of_dvd hd)))
  obtain ⟨g,hg⟩ := h
  have he := congrArg (eval (-1 : ZMod q)) hg
  simp only [eval_sub,eval_pow,eval_X,eval_one,eval_mul,(even_iff_two_dvd.mpr hs).neg_one_pow,
    ht.neg_one_pow,sub_self,zero_mul,sub_eq_zero] at he
  rw [show (-1 : ZMod q)-1 = -(2:ZMod q) by ring,ht.neg_pow] at he
  exact neg_injective he

def H1 : Prop := ∀ n p k : ℕ, 1 < n → ¬ n.Prime → Squarefree n →
    p.Prime → p = 2 → 0 < k → n.Coprime (p^k) →
    (∀ q : ℕ, q.Prime → q ∣ n → 2*p^k*q < n) →
    (∀ q : ℕ, q.Prime → q ∣ n → (2 : ZMod q)^(n/q) = 2) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      (X^(p^k)-1 : Polynomial (ZMod q)) ∣ (X-1)^(n/q) - (X^(n/q)-1)) →
    (n^2 : ZMod (p^k)) = 1

def H2 : Prop := ∀ n p k : ℕ, 1 < n → ¬ n.Prime → Squarefree n →
    p.Prime → 3 ≤ p → 0 < k → n.Coprime (p^k) →
    (∀ q : ℕ, q.Prime → q ∣ n → 2*p^k*q < n) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      (X^(p^k)-1 : Polynomial (ZMod q)) ∣ (X-1)^(n/q) - (X^(n/q)-1)) →
    (n^2 : ZMod (p^k)) = 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2.H1 := by
  intro ha hb n r hn hnp hsf _ hc h
  have full (q : ℕ) (hq : q.Prime) (hd : q ∣ n) :
      (X^r-1 : Polynomial (ZMod q)) ∣ (X-1)^(n/q) - (X^(n/q)-1) := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    exact h q hq hd
  have hdiv : r ∣ n^2-1 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hpk
    by_cases hk : k = 0
    · simp [hk]
    have cs := hc.of_dvd_right hpk
    have pass (q : ℕ) (hq : q.Prime) (hd : q ∣ n) :
        (X^(p^k)-1 : Polynomial (ZMod q)) ∣ (X-1)^(n/q) - (X^(n/q)-1) := by
      apply dvd_trans _ (full q hq hd)
      obtain ⟨v,hv⟩ := hpk
      rw [hv,pow_mul]
      exact sub_one_dvd_pow_sub_one _ _
    have hs := Nat.nonempty_primeFactors.mpr hn
    let q := n.primeFactors.max' hs
    obtain ⟨hq,hqn,_⟩ := Nat.mem_primeFactors.mp
      (show q ∈ n.primeFactors from n.primeFactors.max'_mem hs)
    have hmax (l : ℕ) (hl : l.Prime) (hd : l ∣ n) : l ≤ q :=
      n.primeFactors.le_max' l (Nat.mem_primeFactors.mpr ⟨hl,hd,by omega⟩)
    have b := largest hn hnp hsf hp (Nat.pos_of_ne_zero hk) cs hq hqn hmax (pass q hq hqn)
    have bound (l : ℕ) (hl : l.Prime) (hd : l ∣ n) : 2*p^k*l < n :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (hmax l hl hd)) b
    have good : (n^2 : ZMod (p^k)) = 1 := by
      rcases eq_or_ne p 2 with ep|ep
      · exact ha n p k hn hnp hsf hp ep (by omega) cs bound
          (fun l hl hd => baseTwo cs (by rw [ep]; exact dvd_pow_self _ hk) hd (pass l hl hd)) pass
      · exact hb n p k hn hnp hsf hp (by have := hp.two_le;omega) (by omega) cs bound pass
    have hm : n^2 ≡ 1 [MOD p^k] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using good)
    exact hm.symm.dvd'
  have hm := (Nat.modEq_iff_dvd' (show 1 ≤ n^2 by nlinarith)).mpr hdiv
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm.symm

/-- The two restricted branches are also necessary. -/
theorem criterion : OMA.R_AgrawalConjecture_agrawal_conjecture_R2.H1 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun ⟨ha,hb⟩ => main ha hb⟩
  have solve (n s : ℕ) (hn : 1 < n) (hnp : ¬ n.Prime) (hf : Squarefree n)
      (hs : 0 < s) (hc : n.Coprime s)
      (hv : ∀ q : ℕ, q.Prime → q ∣ n →
        (X^s-1 : Polynomial (ZMod q)) ∣ (X-1)^(n/q) - (X^(n/q)-1)) :
      (n^2 : ZMod s) = 1 := by
    apply h n s hn hnp hf hs hc
    intro q hq hd
    let I := Ideal.span ({(X : Polynomial (ZMod q))^s-1} : Set _)
    have hm : Ideal.Quotient.mk I ((X-1)^(n/q)) = Ideal.Quotient.mk I (X^(n/q)-1) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hv q hq hd))
    exact hm
  constructor
  · intro n p k hn hnp hf hp _ _ hc _ _ hv
    exact solve n _ hn hnp hf (pow_pos hp.pos _) hc hv
  · intro n p k hn hnp hf hp _ _ hc _ hv
    exact solve n _ hn hnp hf (pow_pos hp.pos _) hc hv

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R2
