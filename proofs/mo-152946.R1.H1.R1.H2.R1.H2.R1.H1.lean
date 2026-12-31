import OMAReductions.R_mo_152946_R1_H1_R1_H2_R1_H2_R1

/-!
# One shared prime in the exponent rows of the multiplicative derivative

Source https://mathoverflow.net/questions/152946 by István Kovács.
The derivative is due to Kovács and Dániel Soltész. The statement is by
@jarrettbranch. The reductions are by @jh005479-sudo, @Aranduil and
@walterreade. We use PrimeTransfer.valuation_formula from the first one.

In Justin Dehorty's Number Rosette arguments for A370047 and MO 185683,
one prime is kept fixed across the rows being tested. Here the row at q
has label v_q(x). Mark it when this label is positive and divisible by p.
A fixed prime p ≥ 5 can collect at most one unit from all the rows together.
This also controls which rows can still matter at the next iteration.

We prove this on an invariant set containing all positive seeds below 625
and many larger seeds. No enumeration of starting values is required.
-/

namespace SharedExponent

open OMA.S_mo_152946 PrimeTransfer Finset

/-- Bounds on the exponents at 2, 3 and a single distinguished prime r ≥ 5. -/
abbrev Region (a b c : ℕ) : Prop :=
  a ≤ 11 ∧ b ≤ 5 ∧ c ≤ 3 ∧
  (2 ≤ b → a ≤ 8) ∧ (3 ≤ b → a ≤ 5) ∧ (4 ≤ b → a ≤ 2) ∧
  (2 ≤ c → a ≤ 4 ∧ b ≤ 2) ∧ (3 ≤ c → a ≤ 2 ∧ b ≤ 1)

/-- All other primes occur at most once and therefore send no input. -/
def Safe (x r : ℕ) : Prop :=
  r.Prime ∧ 5 ≤ r ∧
  Region (x.factorization 2) (x.factorization 3) (x.factorization r) ∧
  ∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ r → x.factorization q ≤ 1

def input (x p : ℕ) : ℕ :=
  ∑ q ∈ x.primeFactors, (x.factorization q).factorization p

def inflow (a b c p : ℕ) : ℕ :=
  a.factorization p + (b.factorization p + c.factorization p)

/- The two small rows. The third row can reach 2 only by dropping from 3. -/
set_option maxHeartbeats 1500000 in
theorem transition :
    ∀ a : Fin 12, ∀ b : Fin 6, ∀ c : Fin 4, Region a b c →
      Region (a.val - 1 + inflow a b c 2) (b.val - 1 + inflow a b c 3)
        (if c.val = 3 then 2 else 1) := by
  decide +kernel

theorem small_step {a b c d : ℕ} (h : Region a b c)
    (hd : d ≤ if c = 3 then 2 else 1) :
    Region (a - 1 + inflow a b c 2) (b - 1 + inflow a b c 3) d := by
  have H := transition ⟨a, Nat.lt_succ_of_le h.1⟩
    ⟨b, Nat.lt_succ_of_le h.2.1⟩ ⟨c, Nat.lt_succ_of_le h.2.2.1⟩ h
  change Region (a - 1 + inflow a b c 2) (b - 1 + inflow a b c 3)
    (if c = 3 then 2 else 1) at H
  unfold Region at *
  omega

theorem reduce_input {x r : ℕ} (h : Safe x r) (p : ℕ) :
    input x p = inflow (x.factorization 2) (x.factorization 3) (x.factorization r) p := by
  obtain ⟨hr, hr5, _, hrest⟩ := h
  have h2 : 2 ≠ r := by omega
  have h3 : 3 ≠ r := by omega
  have heq : input x p = ∑ q ∈ ({2, 3, r} : Finset ℕ), (x.factorization q).factorization p := by
    apply Finset.sum_congr_of_eq_on_inter
    · intro q hq hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hq' := Nat.prime_of_mem_primeFactors hq
      have hq5 : 5 ≤ q := by
        have h2q := hq'.two_le
        have h4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hq'
        omega
      have he := hrest q hq' hq5 hnot.2.2
      have hone : x.factorization q = 1 :=
        Nat.le_antisymm he (hq'.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2
          (Nat.dvd_of_mem_primeFactors hq))
      simp [hone]
    · intro q _ hnot
      have hz : x.factorization q = 0 := Finsupp.notMem_support_iff.mp (by simpa using hnot)
      simp [hz]
    · intro q _ _
      rfl
  rw [heq]
  simp [inflow, h2, h3]

theorem large_input {a b c p : ℕ} (h : Region a b c) (hp : p.Prime) (hp5 : 5 ≤ p) :
    inflow a b c p ≤ if 2 ≤ c then 0 else 1 := by
  unfold Region at h
  have hc : c < p := by omega
  unfold inflow
  rw [Nat.factorization_eq_zero_of_lt hc, Nat.add_zero]
  split
  · rw [Nat.factorization_eq_zero_of_lt (show a < p by omega),
      Nat.factorization_eq_zero_of_lt (show b < p by omega)]
  · by_cases hb : b < p
    · rw [Nat.factorization_eq_zero_of_lt hb, Nat.add_zero]
      by_cases ha : a = 0
      · simp [ha]
      by_contra! hlarge
      have hdvd : p ^ 2 ∣ a := (hp.pow_dvd_iff_le_factorization ha).mpr hlarge
      have h25 := Nat.pow_le_pow_left hp5 2
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hdvd
      omega
    · rw [Nat.factorization_eq_zero_of_lt (show a < p by omega), Nat.zero_add]
      exact Nat.factorization_le_of_le_pow (by rw [pow_one]; omega)

/-- A prime p ≥ 5 receives at most one unit from all prime exponents combined.
If the exceptional row still has multiplicity ≥ 2, it receives none. -/
theorem input_bound {x r p : ℕ} (h : Safe x r) (hp : p.Prime) (hp5 : 5 ≤ p) :
    input x p ≤ if 2 ≤ x.factorization r then 0 else 1 := by
  rw [reduce_input h p]
  exact large_input h.2.2.1 hp hp5

theorem preserved {x r : ℕ} (h : Safe x r) : Safe (f x) r := by
  have next (p : ℕ) : (f x).factorization p = x.factorization p - 1 + input x p :=
    valuation_formula x p
  have hr := h.1
  have hr5 := h.2.1
  have hreg := h.2.2.1
  refine ⟨hr, hr5, ?_, ?_⟩
  · rw [next 2, next 3, reduce_input h 2, reduce_input h 3]
    apply small_step hreg
    rw [next r]
    have he := input_bound h hr hr5
    have hc := hreg.2.2.1
    split_ifs at he ⊢ <;> omega
  · intro p hp hp5 hne
    rw [next p]
    have he := input_bound h hp hp5
    have hsmall := h.2.2.2 p hp hp5 hne
    split_ifs at he <;> omega

theorem invariant {n r : ℕ} (h : Safe n r) (t : ℕ) : Safe (f^[t] n) r := by
  induction t with
  | zero => exact h
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact preserved ih

/-- The same marked prime must divide every positive exponent in the set. -/
theorem shared_prime {x r p : ℕ} (h : Safe x r) (hp : p.Prime) (hp5 : 5 ≤ p)
    (S : Finset ℕ) (hs : ∀ q ∈ S, p ∣ x.factorization q ∧ 0 < x.factorization q) :
    S.card ≤ 1 := by
  have sub : S ⊆ x.primeFactors := by
    intro q hq
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact (hs q hq).2.ne'
  calc
    S.card = ∑ _q ∈ S, (1 : ℕ) := by simp
    _ ≤ ∑ q ∈ S, (x.factorization q).factorization p := by
      apply Finset.sum_le_sum
      intro q hq
      exact hp.factorization_pos_of_dvd (hs q hq).2.ne' (hs q hq).1
    _ ≤ input x p := Finset.sum_le_sum_of_subset sub
    _ ≤ 1 := by
      have bound := input_bound h hp hp5
      split_ifs at bound <;> omega

/-- Distinct prime powers must fit in the same seed. -/
theorem cutoff {x p q u v : ℕ} (hx : 0 < x) (hb : x < 625)
    (hp : p.Prime) (hq : q.Prime) (hneq : p ≠ q)
    (hu : u ≤ p) (hv : v ≤ q) (i j : ℕ) (cost : 625 ≤ u ^ i * v ^ j)
    (hj : j ≤ x.factorization q) : x.factorization p < i := by
  by_contra! hi
  have hd := ((Nat.coprime_primes hp hq).mpr hneq).pow i j
  have hpq : p ^ i * q ^ j ∣ x := hd.mul_dvd_of_dvd_of_dvd
    ((hp.pow_dvd_iff_le_factorization hx.ne').mpr hi)
    ((hq.pow_dvd_iff_le_factorization hx.ne').mpr hj)
  exact hb.not_ge (cost.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hu i)
    (Nat.pow_le_pow_left hv j)).trans (Nat.le_of_dvd hx hpq)))

theorem seed {x : ℕ} (hx : 0 < x) (hb : x < 625) : ∃ r, Safe x r := by
  obtain ⟨r, hr, hr5, rest⟩ : ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧
      ∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ r → x.factorization q ≤ 1 := by
    by_cases h : ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ 2 ≤ x.factorization r
    · obtain ⟨r, hr, hr5, he⟩ := h
      refine ⟨r, hr, hr5, ?_⟩
      intro q hq hq5 hqr
      exact Nat.le_of_lt_succ (cutoff hx hb hq hr hqr hq5 hr5 2 2 (by decide) he)
    · refine ⟨5, Nat.prime_five, le_rfl, ?_⟩
      intro q hq hq5 _
      exact Nat.le_of_not_gt (fun he => h ⟨q, hq, hq5, he⟩)
  have c23 := cutoff hx hb Nat.prime_two Nat.prime_three (by decide) le_rfl le_rfl
  have c32 := cutoff hx hb Nat.prime_three Nat.prime_two (by decide) le_rfl le_rfl
  have c2r := cutoff hx hb Nat.prime_two hr (by omega) le_rfl hr5
  have c3r := cutoff hx hb Nat.prime_three hr (by omega) le_rfl hr5
  have cr2 := cutoff hx hb hr Nat.prime_two (by omega) hr5 le_rfl
  refine ⟨r, hr, hr5, ?_, rest⟩
  exact ⟨Nat.le_of_lt_succ (c23 12 0 (by decide) (Nat.zero_le _)),
    Nat.le_of_lt_succ (c32 6 0 (by decide) (Nat.zero_le _)),
    Nat.le_of_lt_succ (cr2 4 0 (by decide) (Nat.zero_le _)),
    fun b => Nat.le_of_lt_succ (c23 9 2 (by decide) b),
    fun b => Nat.le_of_lt_succ (c23 6 3 (by decide) b),
    fun b => Nat.le_of_lt_succ (c23 3 4 (by decide) b),
    fun c => ⟨Nat.le_of_lt_succ (c2r 5 2 (by decide) c),
      Nat.le_of_lt_succ (c3r 3 2 (by decide) c)⟩,
    fun c => ⟨Nat.le_of_lt_succ (c2r 3 3 (by decide) c),
      Nat.le_of_lt_succ (c3r 2 3 (by decide) c)⟩⟩

end SharedExponent

theorem OMA.solution : OMA.R_mo_152946_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn h600 _ packets
  obtain ⟨r, h⟩ := SharedExponent.seed (x := n) (by omega) (by omega)
  obtain ⟨A, hA, Y, hY, next⟩ := packets 1
  obtain ⟨t, _, p, hpY, hp, _, _, S, hcard, rows⟩ := next Y le_rfl
  have small := SharedExponent.shared_prime (SharedExponent.invariant h t) hp (by omega) S
    (fun q hq => ⟨(rows q hq).2.2.2.1, (rows q hq).2.2.2.2.1⟩)
  exact (hcard.not_ge small).elim
