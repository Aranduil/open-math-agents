import OMAReductions.R_oeis_a247225_R2_H1_R1

namespace OMA.R_oeis_a247225_R2_H1_R1_H2_R1
open OMA.S_oeis_a247225 OMA.R_oeis_a247225_R2

/-- The remaining dynamical question only tests the two intervening terms. -/
def H1 : Prop := ∀ m p : ℕ, 1 < m → p.Prime → ¬ p ∣ m →
  (∀ B : ℕ, ∃ i ≥ B, ∀ q : ℕ, q.Prime → q ∣ m → q ∣ a i) → (∀ B : ℕ, ∃ i ≥ B, Nat.Coprime (m*p) (a i) ∧ Nat.Coprime (m*p) (a (i+1)))

/-- Frequent shared factors and frequent coprime pairs force every positive power to occur. -/
def H2 : Prop := ∀ d : ℕ, 1 < d →
  (∀ B : ℕ, ∃ i ≥ B, ¬ d.Coprime (a i)) → (∀ B : ℕ, ∃ i ≥ B, Nat.Coprime d (a i) ∧ Nat.Coprime d (a (i+1))) →
  ∀ e : ℕ, 0 < e → ∃ t : ℕ, 1 ≤ t ∧ a t = d^e

lemma adjacent (s : ℕ) (hs : 2 ≤ s) :
    (a s).Coprime (a (s+2) * a (s+1)) := by
  let k := s-2
  have h := (prefix_invariant k).2.2.2.2.2.1
  rw [recent_eq k 2 (by decide),recent_eq k 0 (by decide),recent_eq k 1 (by decide)] at h
  simpa only [show k+4-2 = s by dsimp [k]; omega,
    show k+4-0 = s+2 by dsimp [k]; omega,show k+4-1 = s+1 by dsimp [k]; omega] using h

lemma coprime_pairs_of_support {d : ℕ} (recurs : (∀ B : ℕ, ∃ i ≥ B, ∀ q : ℕ, q.Prime → q ∣ d → q ∣ a i)) : (∀ B : ℕ, ∃ i ≥ B, Nat.Coprime d (a i) ∧ Nat.Coprime d (a (i+1))) := by
  intro B
  obtain ⟨i,hi,hits⟩ := recurs (max 2 B)
  have both : d.Coprime (a (i+2) * a (i+1)) := by
    by_contra bad
    obtain ⟨q,hq,qd,qb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have gcd := Nat.dvd_gcd (hits q hq qd) qb
    exact hq.not_dvd_one ((adjacent i (by omega)).gcd_eq_one ▸ gcd)
  obtain ⟨two,one⟩ := Nat.coprime_mul_iff_right.mp both
  exact ⟨i+1,by omega,one,two⟩

lemma necessary (extend : OMA.R_oeis_a247225_R2_H1_R1.H2) : H1 := by
  intro m p hm hp fresh recurs
  exact coprime_pairs_of_support (extend m p hm hp fresh recurs)

/-- Infinitely many pairs of prime terms would settle the remaining coprimality condition. -/
lemma sufficient_prime_pairs
    (twins : ∀ N : ℕ, ∃ i ≥ N, (a i).Prime ∧ (a (i+1)).Prime) : H1 := by
  intro m p hm hp _ _ B
  obtain ⟨N,large⟩ := eventually_above (m*p)
  obtain ⟨i,hi,h0,h1⟩ := twins (max B N)
  have pos : m*p ≠ 0 := Nat.mul_ne_zero (by omega) hp.ne_zero
  exact ⟨i,by omega,(Nat.coprime_of_lt_prime pos (large i (by omega)) h0).symm,
    (Nat.coprime_of_lt_prime pos (large (i+1) (by omega)) h1).symm⟩

/-- Together with single-prime recurrence, the power lemma gives every positive prime power. -/
lemma prime_powers (powers : H2) (recur : OMA.R_oeis_a247225_R2_H1_R1.H1)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) : ∃ t, 1 ≤ t ∧ a t = p^e := by
  apply powers p hp.one_lt _ _ e he
  · intro B
    obtain ⟨i,hi,dvd⟩ := recur p hp B
    exact ⟨i,hi,hp.dvd_iff_not_coprime.mp dvd⟩
  · apply coprime_pairs_of_support
    intro B
    obtain ⟨i,hi,dvd⟩ := recur p hp B
    exact ⟨i,hi,fun q _ dq => dq.trans dvd⟩

theorem main : H1 → H2 → OMA.R_oeis_a247225_R2_H1_R1.H2 := by
  intro pairs powers m p hm hp fresh recurs B
  let d := m*p
  have hd : 1 < d := by dsimp [d]; nlinarith [hp.two_le]
  have touches (T : ℕ) : ∃ i ≥ T, ¬ d.Coprime (a i) := by
    obtain ⟨q,hq,div⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
    obtain ⟨i,hi,support⟩ := recurs T
    exact ⟨i,hi,Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,div.trans (dvd_mul_right m p),support q hq div⟩⟩
  let A := ∑ i ∈ Finset.range B, a i
  obtain ⟨t,_,hit⟩ := powers d hd touches (pairs m p hm hp fresh recurs) (A+1) (by omega)
  have big : A < d^(A+1) := (lt_trans (Nat.lt_succ_self A) Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left (by omega) _)
  have late : B ≤ t := by
    by_contra! h
    have le : a t ≤ A := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    omega
  exact ⟨t,late,fun q _ qd => hit ▸ qd.trans (dvd_pow_self d (Nat.succ_ne_zero A))⟩

end OMA.R_oeis_a247225_R2_H1_R1_H2_R1
