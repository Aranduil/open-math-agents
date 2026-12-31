import OMAReductions.R_oeis_a114888_R1
import Mathlib

-- Reduction oeis-a114888.R1.H1.R2 of step oeis-a114888.R1.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a114888_R1_H1_R2

open ArithmeticFunction Finset OMA.S_oeis_a114888
open scoped ArithmeticFunction.sigma

/-- Uniform bound on the successful residual sums when the two factors
    are coprime. Both divisor-sum tests use the separate factors. -/
def H1 : Prop := ∃ C : ℕ, ∀ D q L : ℕ,
    5 < q → q ^ 3 ≤ 3 ^ D → sopfr q = D → Odd q →
    0 < L → L ≤ (3 * D + 18) ^ 2 → Odd L → q.Coprime L →
    let A := sopf q + sopf L
    let B := D + sopfr L
    L = Nat.lcm A B →
    2 * B + 3 * sopfr (Nat.gcd A B) ≤ A + 3 * D + 18 →
    q ∣ σ 1 q * σ 1 L → L ∣ σ 1 q * σ 1 L → D ≤ C

/-- If the supports overlap, count shared primes only once in A
    and use the divisor sum at the combined exponents. -/
def H2 : Prop := ∃ C : ℕ, ∀ D q L : ℕ,
    5 < q → q ^ 3 ≤ 3 ^ D → sopfr q = D → Odd q →
    0 < L → L ≤ (3 * D + 18) ^ 2 → Odd L → ¬q.Coprime L →
    let A := ∑ p ∈ q.primeFactors ∪ L.primeFactors, p
    let B := D + sopfr L
    L = Nat.lcm A B →
    2 * B + 3 * sopfr (Nat.gcd A B) ≤ A + 3 * D + 18 →
    q * L ∣ σ 1 (q * L) → D ≤ C

lemma add_mass {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sopfr (a * b) = sopfr a + sopfr b := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul ha hb).sum_eq, List.sum_append]

lemma distinct_le_mass (n : ℕ) : sopf n ≤ sopfr n := by
  have h := n.primeFactorsList.dedup_sublist.sum_le_sum (fun _ _ => Nat.zero_le _)
  have he := List.sum_toFinset (fun x : ℕ => x) (List.nodup_dedup n.primeFactorsList)
  have e : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset, List.mem_dedup]
    exact List.mem_toFinset.symm
  rw [e] at he
  unfold sopf sopfr
  rw [he]
  simpa using h

lemma mass_le (n : ℕ) (hn : 0 < n) : sopfr n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · simp [h, sopfr]
    have h2 : 2 ≤ n := by omega
    by_cases hp : n.Prime
    · simp [sopfr, Nat.primeFactorsList_prime hp]
    obtain ⟨a, hd, ha, hl⟩ := (Nat.not_prime_iff_exists_dvd_lt h2).mp hp
    obtain ⟨b, rfl⟩ := hd
    have hb : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp at hl
    have hl' : b < a*b := by nlinarith
    rw [add_mass (by omega) (by omega)]
    exact (Nat.add_le_add (ih a hl (by omega)) (ih b hl' (by omega))).trans (by nlinarith)

lemma odd_deficit {m : ℕ} (ho : Odd m) (hm : 2 ≤ m) (hc : ¬m.Prime) :
    3 * sopfr m ≤ m + 9 := by
  obtain ⟨a, hd, ha, hl⟩ := (Nat.not_prime_iff_exists_dvd_lt hm).mp hc
  obtain ⟨b, rfl⟩ := hd
  have ha' : 3 ≤ a := by
    obtain ⟨k, hk⟩ := ho.of_dvd_nat (dvd_mul_right a b)
    omega
  have hb' : 3 ≤ b := by
    obtain ⟨k, hk⟩ := ho.of_dvd_nat (dvd_mul_left b a)
    by_contra! h
    have : b = 1 := by omega
    simp [this] at hl
  rw [add_mass (by omega) (by omega)]
  have := mass_le a (by omega)
  have := mass_le b (by omega)
  nlinarith

lemma cubic_cost (p : ℕ) : p ^ 3 ≤ 3 ^ p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p ≤ 3
    · interval_cases p <;> decide
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ p by omega)
    have hi := ih (3 + m) (by omega)
    rw [show 4 + m = (3 + m) + 1 by omega, pow_succ 3]
    exact le_trans (by nlinarith [Nat.zero_le (m^3), Nat.zero_le (m^2)] :
      (3 + m + 1)^3 ≤ (3 + m)^3 * 3) (Nat.mul_le_mul_right _ hi)

lemma cube_bound {n : ℕ} (hn : n ≠ 0) : n ^ 3 ≤ 3 ^ sopfr n := by
  have h : ∀ l : List ℕ, l.prod ^ 3 ≤ 3 ^ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.prod_cons, List.sum_cons, mul_pow, pow_add]
      exact Nat.mul_le_mul (cubic_cost p) ih
  simpa only [Nat.prod_primeFactorsList hn, sopfr] using h n.primeFactorsList

/-- A nontrivial multiperfect number has no prime divisor which
    accounts for its entire distinct prime sum. -/
lemma strict_sum {n p : ℕ} (hn : n ≠ 0) (hs : n ∣ σ 1 n)
    (hp : p.Prime) (hd : p ∣ n) : p < sopf n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  by_contra! h
  have hz : n.primeFactors = {p} := by
    apply Finset.ext
    intro t
    rw [mem_singleton]
    refine ⟨fun ht => ?_, fun e => e.symm ▸ hmem⟩
    by_contra he
    have hpos : 0 < ∑ i ∈ n.primeFactors.erase p, i :=
      sum_pos (fun i hi => (Nat.mem_primeFactors.mp (mem_of_mem_erase hi)).1.pos)
        ⟨t, mem_erase.mpr ⟨he, ht⟩⟩
    have := sum_erase_add n.primeFactors (fun x => x) hmem
    unfold sopf at h
    omega
  have he := Nat.prod_primeFactors_pow_factorization hn
  rw [hz, prod_singleton] at he
  have hdiv := dvd_trans hd hs
  rw [he, sigma_one_apply_prime_pow hp, sum_range_succ'] at hdiv
  have hpow : p ∣ ∑ i ∈ range (n.factorization p), p ^ (i + 1) :=
    dvd_sum (fun i _ => by rw [pow_succ]; exact dvd_mul_left _ _)
  exact hp.not_dvd_one (by simpa using (Nat.dvd_add_right hpow).mp hdiv)

lemma composite_sums {n : ℕ} (hn : 1 ≤ n) (hs : n ∣ σ 1 n)
    (ha : sopf n ∣ n) (hb : sopfr n ∣ n) :
    2 ≤ sopf n ∧ ¬ (sopf n).Prime ∧ ¬ (sopfr n).Prime := by
  have hm := distinct_le_mass n
  have hne : n ≠ 1 := by
    intro h
    subst n
    simp [sopf] at ha
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  have hx := hp.two_le.trans (strict_sum (by omega) hs hp hd).le
  have na : ¬ (sopf n).Prime := fun h =>
    (lt_irrefl _) (strict_sum (by omega) hs h ha)
  have nb : ¬ (sopfr n).Prime := fun h =>
    (not_le_of_gt (strict_sum (by omega) hs h hb)) hm
  exact ⟨hx, na, nb⟩

/-- The repeated prime sum lost to the lcm can be charged against
    the two composite deficits, with a correction for their gcd. -/
lemma strip_bound {n q : ℕ} (hn : 1 ≤ n) (ho : Odd n) (hs : n ∣ σ 1 n)
    (ha : sopf n ∣ n) (hb : sopfr n ∣ n)
    (hq : n = q * Nat.lcm (sopf n) (sopfr n)) :
    2 * sopfr n + 3 * sopfr (Nat.gcd (sopf n) (sopfr n)) ≤
      sopf n + 3 * sopfr q + 18 := by
  obtain ⟨hx, na, nb⟩ := composite_sums hn hs ha hb
  have hm := distinct_le_mass n
  have hA := odd_deficit (ho.of_dvd_nat ha) hx na
  have hB := odd_deficit (ho.of_dvd_nat hb) (hx.trans hm) nb
  have hl := Nat.lcm_pos (by omega : 0 < sopf n) (by omega : 0 < sopfr n)
  have hg := Nat.gcd_pos_of_pos_left (sopfr n) (by omega : 0 < sopf n)
  have hq0 : q ≠ 0 := by intro h; rw [h, zero_mul] at hq; omega
  have e := congrArg sopfr (Nat.gcd_mul_lcm (sopf n) (sopfr n))
  rw [add_mass hg.ne' hl.ne', add_mass (by omega) (by omega)] at e
  have f := congrArg sopfr hq
  rw [add_mass hq0 hl.ne'] at f
  omega

/-- Small residual cofactors cannot even meet the two sum equations
    for composite A and B. -/
lemma small_table : ∀ q : Fin 6, q.val % 2 = 1 → ∀ a b : Fin 34,
    2 ≤ a.val → a.val % 2 = 1 → ¬ a.val.Prime →
    a.val ≤ b.val → b.val % 2 = 1 → ¬ b.val.Prime →
    let x := q.val * Nat.lcm a.val b.val
    a.val = sopf x → b.val ≠ sopfr x := by
  decide +kernel

lemma residual_lower {n q : ℕ} (hn : 1 ≤ n) (ho : Odd n) (hs : n ∣ σ 1 n)
    (ha : sopf n ∣ n) (hb : sopfr n ∣ n)
    (hq : n = q * Nat.lcm (sopf n) (sopfr n)) : 5 < q := by
  by_contra! hl
  have hd : q ∣ n := ⟨_, hq⟩
  have hq0 := Nat.pos_of_dvd_of_pos hd hn
  have he := strip_bound hn ho hs ha hb hq
  have hle := distinct_le_mass n
  have hmass := mass_le q hq0
  obtain ⟨hx, na, nb⟩ := composite_sums hn hs ha hb
  have ht := small_table ⟨q, by omega⟩ (Nat.odd_iff.mp (ho.of_dvd_nat hd))
    ⟨sopf n, by omega⟩ ⟨sopfr n, by omega⟩ hx (Nat.odd_iff.mp (ho.of_dvd_nat ha)) na hle
    (Nat.odd_iff.mp (ho.of_dvd_nat hb)) nb
  exact ht (congrArg sopf hq) (congrArg sopfr hq)

/-- A polynomial search window for the stripped lcm. In particular,
    the original n has cube at most 3^D times (3D+18)^6. -/
lemma search_window {n q L : ℕ} (hn : 1 ≤ n) (ho : Odd n) (hs : n ∣ σ 1 n)
    (ha : sopf n ∣ n) (hb : sopfr n ∣ n)
    (hl : L = Nat.lcm (sopf n) (sopfr n)) (he : n = q * L) :
    L ≤ (3 * sopfr q + 18) ^ 2 ∧ n ^ 3 ≤ 3 ^ sopfr q * (3 * sopfr q + 18) ^ 6 := by
  have hq : 0 < q := Nat.pos_of_dvd_of_pos (show q ∣ n from ⟨L, he⟩) hn
  have h := strip_bound hn ho hs ha hb (by rw [← hl]; exact he)
  have hm := distinct_le_mass n
  have hw : L ≤ (3 * sopfr q + 18) ^ 2 := by
    have hp : 0 < sopf n := Nat.pos_of_dvd_of_pos ha hn
    have hp' := hp.trans_le hm
    rw [hl, sq]
    exact (Nat.le_of_dvd (Nat.mul_pos hp hp') (Nat.lcm_dvd_mul _ _)).trans
      (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨hw, ?_⟩
  rw [he, mul_pow, show (6 : ℕ) = 2 * 3 by decide, pow_mul]
  exact Nat.mul_le_mul (cube_bound hq.ne') (Nat.pow_le_pow_left hw _)

theorem main : H1 → H2 → OMA.R_oeis_a114888_R1.H1 := by
  rintro ⟨C, hC⟩ ⟨E, hE⟩
  let K := max C E
  apply (Set.finite_Iic (3 ^ K * (3 * K + 18) ^ 6)).subset
  rintro n ⟨ho, _, hn, hs, hb, ha⟩
  let L := Nat.lcm (sopf n) (sopfr n)
  obtain ⟨q, hq⟩ := Nat.lcm_dvd ha hb
  have he : n = q * L := hq.trans (Nat.mul_comm _ _)
  have hdq : q ∣ n := ⟨L, he⟩
  have hdl : L ∣ n := ⟨q, hq⟩
  have hq0 := Nat.pos_of_dvd_of_pos hdq hn
  have hl0 := Nat.pos_of_dvd_of_pos hdl hn
  have oq := ho.of_dvd_nat hdq
  have ol := ho.of_dvd_nat hdl
  obtain ⟨hw, hc⟩ := search_window hn ho hs ha hb (L := L) rfl he
  have hu := strip_bound hn ho hs ha hb he
  have hq5 := residual_lower hn ho hs ha hb he
  have hq3 := cube_bound hq0.ne'
  have b : sopfr n = sopfr q + sopfr L := by
    rw [he, add_mass hq0.ne' hl0.ne']
  have a : sopf n = ∑ p ∈ q.primeFactors ∪ L.primeFactors, p := by
    rw [he, sopf, Nat.primeFactors_mul hq0.ne' hl0.ne']
  have hd : sopfr q ≤ K := by
    by_cases h : q.Coprime L
    · apply le_trans _ (le_max_left C E)
      rw [sum_union h.disjoint_primeFactors] at a
      change sopf n = sopf q + sopf L at a
      have hm : n ∣ σ 1 q * σ 1 L := by
        rwa [← isMultiplicative_sigma.map_mul_of_coprime h, ← he]
      apply hC _ q L hq5 hq3 rfl oq hl0 hw ol h
      · rw [← a, ← b]
      · rw [← a, ← b]
        exact hu
      · exact hdq.trans hm
      · exact hdl.trans hm
    · apply le_trans _ (le_max_right C E)
      apply hE _ q L hq5 hq3 rfl oq hl0 hw ol h
      · rw [← a, ← b]
      · rw [← a, ← b]
        exact hu
      · rw [← he]
        exact hs
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) n).trans (hc.trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd)
      (Nat.pow_le_pow_left (by omega) _)))

end OMA.R_oeis_a114888_R1_H1_R2
