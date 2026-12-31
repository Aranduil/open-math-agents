import OMAStatements.S_oeis_a108315

-- Reduction oeis-a108315.R1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A108315

/-!
Put p = 60t+37 and q = 8t+5. Then 2p+1 = 15q. When p and q are
prime, the two power sums are p²+4 and q³+152. The calculation works
even when q = 5, because the exponents are counted with multiplicity.

On a common sifted set of t, each power sum is either prime or a
product of two primes. The two hypotheses concern the separate sums
of (-1)^omega over that set. A negative combined sum forces a pair.
Both sign estimates remain open.
-/

namespace OMA.R_oeis_a108315_R1

open Finset OMA.S_oeis_a108315
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f1ef6d260398f7d9c58deab14404e5ff7c55943/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

/-- A negative Liouville sum for the quadratic on arbitrarily late blocks. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ X ≥ K,
    let S := (Ico X (2 * X)).filter fun t : ℕ =>
      (60*t+37).Prime ∧ (8*t+5).Prime ∧
      (60*t+37)^2 + 4 < ((60*t+37)^2 + 4).minFac ^ 3 ∧
      (8*t+5)^3 + 152 < ((8*t+5)^3 + 152).minFac ^ 3
    (∑ t ∈ S, (-1 : ℤ) ^ omega ((60*t+37)^2 + 4)) < 0

/-- An eventual nonpositive Liouville sum for the cubic on the same sifted blocks. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ X ≥ K,
    let S := (Ico X (2 * X)).filter fun t : ℕ =>
      (60*t+37).Prime ∧ (8*t+5).Prime ∧
      (60*t+37)^2 + 4 < ((60*t+37)^2 + 4).minFac ^ 3 ∧
      (8*t+5)^3 + 152 < ((8*t+5)^3 + 152).minFac ^ 3
    (∑ t ∈ S, (-1 : ℤ) ^ omega ((8*t+5)^3 + 152)) ≤ 0

lemma omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omega (a*b) = omega a + omega b := by
  change (a*b).factorization.sum (fun _ k => k) =
    a.factorization.sum (fun _ k => k) + b.factorization.sum (fun _ k => k)
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma omega_prime {p : ℕ} (hp : p.Prime) : omega p = 1 := by
  change p.factorization.sum (fun _ k => k) = 1
  rw [hp.factorization, Finsupp.sum_single_index (by simp)]

lemma weighted_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (d : ℕ) :
    (a*b).factorization.sum (fun p k => k * p^d) =
    a.factorization.sum (fun p k => k * p^d) +
    b.factorization.sum (fun p k => k * p^d) := by
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

lemma weighted_prime {p : ℕ} (hp : p.Prime) (d : ℕ) :
    p.factorization.sum (fun q k => k * q^d) = p^d := by
  rw [hp.factorization, Finsupp.sum_single_index (by simp), one_mul]

lemma pair_formula {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    factorPowerSum (a*b) = a^2 + b^2 := by
  change (a*b).factorization.sum (fun p k => k * p ^ omega (a*b)) = _
  rw [omega_mul ha.ne_zero hb.ne_zero, omega_prime ha, omega_prime hb,
    weighted_mul ha.ne_zero hb.ne_zero, weighted_prime ha, weighted_prime hb]

lemma triple_formula {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    factorPowerSum (a*b*c) = a^3 + b^3 + c^3 := by
  change (a*b*c).factorization.sum (fun p k => k * p ^ omega (a*b*c)) = _
  have hab := mul_ne_zero ha.ne_zero hb.ne_zero
  rw [omega_mul hab hc.ne_zero, omega_mul ha.ne_zero hb.ne_zero, omega_prime ha,
    omega_prime hb, omega_prime hc, weighted_mul hab hc.ne_zero,
    weighted_mul ha.ne_zero hb.ne_zero, weighted_prime ha, weighted_prime hb,
    weighted_prime hc]

lemma sign_value {m : ℕ} (hm : 1 < m) (h : m < m.minFac ^ 3) :
    (-1 : ℤ) ^ omega m = if m.Prime then -1 else 1 := by
  by_cases hp : m.Prime
  · simp [hp, omega_prime hp]
  obtain ⟨s, hs, _, he⟩ := semiprime_of_rough_composite hm hp h
  have hr := Nat.minFac_prime (show m ≠ 1 by omega)
  have homega : omega m = 2 := calc
    omega m = omega (m.minFac * s) := congrArg omega he
    _ = 2 := by rw [omega_mul hr.ne_zero hs.ne_zero, omega_prime hr, omega_prime hs]
  rw [if_neg hp, homega]
  norm_num

lemma family (t : ℕ) (hp : Nat.Prime (60*t+37)) (hq : Nat.Prime (8*t+5))
    (hu : Nat.Prime ((60*t+37)^2 + 4)) (hv : Nat.Prime ((8*t+5)^3 + 152)) :
    IsTerm (2*(60*t+37)) ∧ IsTerm (2*(60*t+37)+1) := by
  rw [show 2*(60*t+37)+1 = 3*5*(8*t+5) by ring]
  refine ⟨⟨by omega, Nat.not_prime_mul (by decide) hp.ne_one, ?_⟩,
    ⟨by omega, Nat.not_prime_mul (by decide) hq.ne_one, ?_⟩⟩
  · rw [pair_formula Nat.prime_two hp, Nat.add_comm]
    exact hu
  · rw [triple_formula Nat.prime_three (by decide : Nat.Prime 5) hq, Nat.add_comm]
    exact hv

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108315.main := by
  rintro lower ⟨K, upper⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨X, hX, hleft⟩ := lower (max K N)
  have hright := upper X (by omega)
  let S := (Ico X (2 * X)).filter fun t : ℕ =>
    (60*t+37).Prime ∧ (8*t+5).Prime ∧
    (60*t+37)^2 + 4 < ((60*t+37)^2 + 4).minFac ^ 3 ∧
    (8*t+5)^3 + 152 < ((8*t+5)^3 + 152).minFac ^ 3
  change (∑ t ∈ S, (-1 : ℤ) ^ omega ((60*t+37)^2 + 4)) < 0 at hleft
  change (∑ t ∈ S, (-1 : ℤ) ^ omega ((8*t+5)^3 + 152)) ≤ 0 at hright
  have hneg := add_neg_of_neg_of_nonpos hleft hright
  rw [← sum_add_distrib] at hneg
  have hex : ∃ t ∈ S, (-1 : ℤ) ^ omega ((60*t+37)^2 + 4) +
      (-1 : ℤ) ^ omega ((8*t+5)^3 + 152) < 0 := by
    by_contra! h
    exact hneg.not_ge (sum_nonneg h)
  obtain ⟨t, ht, hlt⟩ := hex
  obtain ⟨hi, hp, hq, hu, hv⟩ := mem_filter.mp ht
  rw [sign_value (by omega) hu, sign_value (by omega) hv] at hlt
  have hge := (mem_Ico.mp hi).1
  refine ⟨2*(60*t+37), family t hp hq ?_ ?_, by omega⟩
  all_goals split_ifs at hlt <;> first | assumption | omega

end OMA.R_oeis_a108315_R1
