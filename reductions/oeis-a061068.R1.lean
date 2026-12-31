import OMAStatements.S_oeis_a061068

-- Reduction oeis-a061068.R1 of A061068: Primes which are the sum of a prime and its subscript.
-- Credit: @perturbedmuffin (composite-run alignment idea from @thejaytang, note #1179988)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: infinitely many primes p with p + pi(p) prime (the open core of the first conjunct).
-- H2: Shiu's theorem on strings of consecutive congruent primes (Shiu, J. London Math. Soc. 2000),
--     stated exactly as `ShiuTheorem` of Formal Conjectures' Erdos Problem 427.
-- main: conjunct 1 from H1, since b(pi p) = p + pi p for prime p (nth Prime (pi p - 1) = p).
--       Conjunct 2 from H2 with Q = (L+1)!: take Q + L consecutive primes, all = 1 mod Q,
--       starting at index m, and the multiple j of Q in (m, m + Q]. For k = j + 1 and i < L,
--       b(k + i) = p_(j+i) + j + 1 + i = i + 2 mod Q, so i + 2 is a proper divisor of b(k + i).

namespace OMA.R_oeis_a061068_R1

open OMA.S_oeis_a061068

/-- Infinitely many primes `p` such that `p + π(p)` is also prime. -/
def H1 : Prop := ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + Nat.primeCounting p).Prime

/-- Shiu's theorem: for `k ≥ 1` and `gcd(a, q) = 1` there are infinitely many runs of `k`
consecutive primes all congruent to `a` modulo `q`. -/
def H2 : Prop := ∀ (k a q : ℕ), 1 ≤ k → 1 ≤ q → a.gcd q = 1 →
    { m : ℕ | ∀ p ∈ (Finset.Ico m (m + k)).image (Nat.nth Nat.Prime), p ≡ a [MOD q]}.Infinite

/-- For a prime `p`, `π(p) = #{primes < p} + 1`. -/
private lemma primeCounting_of_prime {p : ℕ} (hp : p.Prime) :
    Nat.primeCounting p = Nat.count Nat.Prime p + 1 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp]

/-- `b (π p) = p + π p` for a prime `p`. -/
private lemma b_primeCounting {p : ℕ} (hp : p.Prime) :
    b (Nat.primeCounting p) = p + Nat.primeCounting p := by
  unfold b
  rw [primeCounting_of_prime hp, Nat.add_sub_cancel, Nat.nth_count hp]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a061068.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨p, hNp, hp, hq⟩ := h1 N
    have hc := primeCounting_of_prime hp
    exact ⟨p + Nat.primeCounting p,
      ⟨hq, Nat.primeCounting p, by omega, (b_primeCounting hp).symm⟩, by omega⟩
  · intro L
    set Q := (L + 1).factorial with hQ
    have hQpos : 0 < Q := Nat.factorial_pos _
    obtain ⟨m, hm⟩ := (h2 (Q + L) 1 Q (by omega) hQpos (by simp)).nonempty
    have hdm := Nat.div_add_mod m Q
    have hrm := Nat.mod_lt m hQpos
    set j := Q * (m / Q + 1) with hj
    have hj1 : j = Q * (m / Q) + Q := by rw [hj, mul_add, mul_one]
    have hmj : m < j ∧ j ≤ m + Q := by
      generalize Q * (m / Q) = c at hdm hj1
      generalize m % Q = r at hdm hrm
      omega
    have h0 : j ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.2 (Dvd.intro _ rfl)
    refine ⟨j + 1, by omega, fun i hi => ?_⟩
    have hb : b (j + 1 + i) = Nat.nth Nat.Prime (j + i) + j + 1 + i := by
      unfold b
      rw [show j + 1 + i - 1 = j + i by omega]
      ring
    have hpr : Nat.nth Nat.Prime (j + i) ≡ 1 [MOD Q] :=
      hm _ (Finset.mem_image.2 ⟨j + i, Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩)
    have hdvd : i + 2 ∣ Q := Nat.dvd_factorial (by omega) (by omega)
    have hmod : Nat.nth Nat.Prime (j + i) + j + 1 + i ≡ 1 + 0 + 1 + i [MOD Q] :=
      ((hpr.add h0).add_right 1).add_right i
    have hzero : 1 + 0 + 1 + i ≡ 0 [MOD i + 2] := Nat.modEq_zero_iff_dvd.2 ⟨1, by ring⟩
    have hdiv : i + 2 ∣ b (j + 1 + i) := by
      rw [hb]
      exact Nat.modEq_zero_iff_dvd.1 ((hmod.of_dvd hdvd).trans hzero)
    have hp2 : 2 ≤ Nat.nth Nat.Prime (j + i) := (Nat.prime_nth_prime _).two_le
    intro hprime
    rcases hprime.eq_one_or_self_of_dvd _ hdiv with h | h
    · omega
    · rw [hb] at h
      omega

end OMA.R_oeis_a061068_R1
