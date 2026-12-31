import OMAReductions.R_oeis_a292083_R1

/-!
# A292083: exact finite sieve and replication of one survivor
Source: https://oeis.org/A292083
Credit: @retiredrats

For odd k>1 and an odd prime q<2k the candidate (kq-1)/2 is strictly
between k and k². Hence sieving through k is exact. The copy theorem
explains why no fixed denominator cutoff can certify a later singleton:
one can reproduce a singleton at arbitrarily large indices up to its
original cutoff. The full growing cutoff is essential in the open H3.
-/

namespace OMA.R_oeis_a292083_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, Odd k → 1 < k → k < 131072 →
    k ∉ ({3,7,11,19,23,37,47,227,313} : Finset ℕ) →
    ∃ p q P Q : ℕ, p.Prime ∧ q.Prime ∧ P.Prime ∧ Q.Prime ∧ q < Q ∧
      Q < 2*k ∧ k*q=2*p+1 ∧ k*Q=2*P+1

def H2 : Prop :=
  ∀ k q : ℕ, Odd k → 1 < k → q.Prime → q < 2*k →
    ((∃ p : ℕ, p.Prime ∧ k*q=2*p+1) ↔ q ≠ 2 ∧ ((k*q-1)/2).Coprime k.factorial)

def H3 : Prop :=
  ∀ k : ℕ, Odd k → 131072 ≤ k →
    ∀ q : ℕ, q.Prime → q < 2*k → q ≠ 2 → ((k*q-1)/2).Coprime k.factorial →
    ∃ r : ℕ, r.Prime ∧ r < 2*k ∧ r ≠ 2 ∧ r ≠ q ∧ ((k*r-1)/2).Coprime k.factorial

/-- Every valid denominator can be retained arbitrarily far out, with
no new denominators below the old cutoff. -/
theorem copy (h₂ : H2) {k q p : ℕ} (hk : Odd k) (hl : 1 < k)
    (hq : q.Prime) (hu : q < 2*k) (hp : p.Prime) (e : k*q = 2*p+1) (B : ℕ) :
    ∃ K P : ℕ, Odd K ∧ B < K ∧ k < K ∧ P.Prime ∧ K*q = 2*P+1 ∧
      ∀ r t : ℕ, r.Prime → r < 2*k → t.Prime → K*r = 2*t+1 →
        ∃ u : ℕ, u.Prime ∧ k*r = 2*u+1 := by
  obtain ⟨ne,cop⟩ := (h₂ k q hk hl hq hu).mp ⟨p,hp,e⟩
  rw [e, show (2*p+1-1)/2=p by omega] at cop
  have hqp : p.Coprime q := by
    apply (Nat.coprime_primes hp hq).mpr
    intro eq
    have dv : q ∣ 2*p+1 := by rw [←e];exact dvd_mul_left _ _
    exact hq.not_dvd_one ((Nat.dvd_add_right (show q ∣ 2*p by rw [eq];exact dvd_mul_left _ _)).mp dv)
  have pos := Nat.factorial_pos k
  obtain ⟨P,hP,hP',mod⟩ := Nat.forall_exists_prime_gt_and_modEq (p+B*q)
    (mul_ne_zero pos.ne' hq.ne_zero) (cop.mul_right hqp)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega : p ≤ P)).mp mod.symm
  let K := k + 2*k.factorial*j
  have eK : K*q=2*P+1 := by
    have h : P = p+(k.factorial*q)*j := by omega
    unfold K
    linear_combination e - 2*h
  have hK : k < K := Nat.lt_of_mul_lt_mul_right (by omega : k*q < K*q)
  have hKB : B < K := Nat.lt_of_mul_lt_mul_right (by omega : B*q < K*q)
  have odd : Odd K := by rw [Nat.odd_iff];unfold K;rw [mul_assoc 2];rw [Nat.odd_iff] at hk;omega
  refine ⟨K,P,odd,hKB,hK,hP',eK,?_⟩
  intro r t hr hru ht he
  have hne : r ≠ 2 := by intro h;rw [h] at he;omega
  have hr3 : 3 ≤ r := by have := hr.two_le;omega
  have hkt : k < t := by nlinarith
  have co : t.Coprime k.factorial :=
    ht.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr hkt) (ht.dvd_factorial.mp h))
  have he' : k*r + 2*(k.factorial*(j*r)) = 2*t+1 := by
    rw [← he];unfold K;ring
  have cm : (k*r-1)/2 ≡ t [MOD k.factorial] := by
    apply (Nat.modEq_iff_dvd' (by omega : (k*r-1)/2 ≤ t)).mpr
    exact ⟨j*r,by have : 0 < k*r := mul_pos (by omega) hr.pos;omega⟩
  exact (h₂ k r hk hl hr hru).mpr ⟨hne,cm.gcd_eq.trans co.gcd_eq_one⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a292083_R1.H1 := by
  rintro h₁ h₂ h₃ k ⟨hk,⟨⟨p,q⟩,⟨hp,hq,hu,eq⟩,uniq⟩⟩
  change q < 2*k at hu
  change q.Prime at hq
  have hl : 1 < k := by have := hq.two_le; omega
  by_contra no
  by_cases small : k < 131072
  · obtain ⟨a,b,c,d,ha,hb,hc,hd,bd,u,e,f⟩ := h₁ k hk hl small no
    have h := (uniq (a,b) ⟨ha,hb,by change b < 2*k;omega,e⟩).trans
      (uniq (c,d) ⟨hc,hd,u,f⟩).symm
    exact bd.ne (Prod.mk.inj h).2
  obtain ⟨ne,co⟩ := (h₂ k q hk hl hq hu).mp ⟨p,hp,eq⟩
  obtain ⟨r,hr,ru,rn,rq,rc⟩ := h₃ k hk (by omega) q hq hu ne co
  obtain ⟨t,ht,et⟩ := (h₂ k r hk hl hr ru).mpr ⟨rn,rc⟩
  exact rq (Prod.mk.inj (uniq (t,r) ⟨ht,hr,ru,et⟩)).2

end OMA.R_oeis_a292083_R1_H1_R1
