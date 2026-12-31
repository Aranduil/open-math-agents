import OMAStatements.S_oeis_a242213

-- Reduction oeis-a242213.R1 of A242213: Least prime p < prime(n) such that the Bernoulli number B_{p-1} is a primitive root modulo prime(n), or 0 if such a prime p does n
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a242213_R1

/- Sun, New observations on primitive roots modulo primes, Conjecture 3.9(i).
   The integer quotient in each hypothesis is exact for prime p < q.
   The lemma power_formula below identifies its residue with B_{p-1}.

   First take the nonzero nonsquares in this sample, counting prime indices
   separately even if two residues agree. For the odd prime factors R of q−1,
   A(d) counts hits on the subgroup of index d. The comparison count M/d
   comes from uniform sampling of nonsquares, and MD is the corresponding
   count of generators. The hypotheses are estimates to be proved.
-/

/-- A quadratic nonresidue after the explicit tests at 2, 3, 5, 7 and 11. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 11 < q → (q % 8 = 1 ∨ q % 8 = 3) → q % 3 = 1 →
    (-30 : ZMod q) ^ ((q - 1) / 2) = 1 →
    (42 : ZMod q) ^ ((q - 1) / 2) = 1 →
    (330 : ZMod q) ^ ((q - 1) / 2) = 1 →
    ∃ p : ℕ, p.Prime ∧ 11 < p ∧ p < q ∧
      let x : ZMod q := (((∑ i ∈ Finset.range q, i ^ (p - 1)) / q : ℕ) : ZMod q)
      x ≠ 0 ∧ x ^ ((q - 1) / 2) ≠ 1

/-- A one-sided first moment bound on hits at odd prime indices. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q →
    let R := (q - 1).primeFactors.erase 2
    let x : ℕ → ZMod q := fun p => (((∑ i ∈ Finset.range q, i ^ (p - 1)) / q : ℕ) : ZMod q)
    let P := (Finset.range q).filter fun p => p.Prime ∧ x p ≠ 0 ∧ x p ^ ((q - 1) / 2) ≠ 1
    let M : ℚ := P.card
    let A : ℕ → ℚ := fun d => (P.filter fun p => x p ^ ((q - 1) / d) = 1).card
    let D := ∏ r ∈ R, (1 - 1 / (r : ℚ))
    (∃ r ∈ R, 4 < (q - 1) / r) →
    ∑ r ∈ R, (A r - M / r) ≤ (2 / 3 : ℚ) * (M * D)

/-- When the first moment alone does not suffice, control the discrepancies
at composite squarefree indices. All multiples of one pair uv may be omitted. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q →
    let R := (q - 1).primeFactors.erase 2
    let x : ℕ → ZMod q := fun p => (((∑ i ∈ Finset.range q, i ^ (p - 1)) / q : ℕ) : ZMod q)
    let P := (Finset.range q).filter fun p => p.Prime ∧ x p ≠ 0 ∧ x p ^ ((q - 1) / 2) ≠ 1
    let M : ℚ := P.card
    let A : ℕ → ℚ := fun d => (P.filter fun p => x p ^ ((q - 1) / d) = 1).card
    let D := ∏ r ∈ R, (1 - 1 / (r : ℚ))
    1 ≤ (∑ r ∈ R, 1 / (r : ℚ)) + (2 / 3 : ℚ) * D →
    ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ 5 ≤ u ∧ 5 ≤ v ∧
      ∑ S ∈ R.powerset with 1 < S.card ∧ ¬ (u ∈ S ∧ v ∈ S),
        |A (∏ r ∈ S, r) - M / ((∏ r ∈ S, r : ℕ) : ℚ)| ≤ (1 / 4 : ℚ) * (M * D)

open OMA.S_oeis_a242213 (a bmod pr)
open Finset

lemma positive_of_witness {n : ℕ}
    (hw : ∃ p : ℕ, p.Prime ∧ p < pr n ∧ IsPrimitiveRoot (bmod p (pr n)) (pr n - 1)) :
    0 < a n := by
  have h := Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ p < pr n ∧
    IsPrimitiveRoot (bmod p (pr n)) (pr n - 1)}) hw
  exact h.1.pos

lemma prime_bound {n : ℕ} (hn : 2 < n) : (pr n).Prime ∧ 5 ≤ pr n := by
  refine ⟨Nat.prime_nth_prime _, ?_⟩
  change 5 ≤ Nat.nth Nat.Prime (n - 1)
  rw [← Nat.nth_prime_two_eq_five]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

lemma full_order {q : ℕ} [hq : Fact q.Prime] {x : ZMod q} (hx : x ≠ 0)
    (hex : ∀ r : ℕ, r.Prime → r ∣ q - 1 → x ^ ((q - 1) / r) ≠ 1) :
    IsPrimitiveRoot x (q - 1) := by
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hx)
  obtain ⟨d,hd⟩ := hd
  rw [IsPrimitiveRoot.iff_orderOf, hd]
  by_cases he : d = 1
  · rw [he, mul_one]
  obtain ⟨r,hr,b,hd'⟩ := Nat.exists_prime_and_dvd he
  have h : q - 1 = r * (orderOf x * b) := by rw [hd, hd']; ring
  apply False.elim
  apply hex r hr (dvd_of_mul_right_eq _ h.symm)
  rw [h, Nat.mul_div_cancel_left _ hr.pos, ← orderOf_dvd_iff_pow_eq_one]
  exact dvd_mul_right _ _

lemma b_two {q : ℕ} [Fact q.Prime] : bmod 2 q = ((-2 : ℤ) : ZMod q)⁻¹ := by
  norm_num [bmod, bernoulli_one, inv_neg]

lemma b_three {q : ℕ} [Fact q.Prime] : bmod 3 q = ((6 : ℤ) : ZMod q)⁻¹ := by
  norm_num [bmod, bernoulli_two]

lemma neg_two_or_six {q : ℕ} [hq : Fact q.Prime] (h5 : 5 ≤ q)
    (hm : q % 8 = 5 ∨ q % 8 = 7 ∨ q % 3 = 2) :
    (legendreSym q (-2) = -1 ∧ (q % 8 = 5 ∨ q % 8 = 7)) ∨
    (legendreSym q 6 = -1 ∧ (q % 8 = 1 ∨ q % 8 = 3)) := by
  have ho := hq.out.eq_two_or_odd.resolve_left (by omega)
  by_cases hs : q % 8 = 5 ∨ q % 8 = 7
  · left
    refine ⟨?_, hs⟩
    rw [legendreSym.at_neg_two (by omega), ZMod.χ₈'_nat_eq_if_mod_eight,
        if_neg (by omega), if_neg (by omega)]
  right
  have ht : q % 8 = 1 ∨ q % 8 = 3 := by omega
  refine ⟨?_, ht⟩
  have h3 : legendreSym 3 q = -1 := by
    rw [legendreSym.mod, show (q : ℤ) % (↑(3 : ℕ) : ℤ) = 2 by omega]
    norm_num
  rw [show (6 : ℤ) = 2 * 3 by norm_num, legendreSym.mul,
    legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega)]
  change _ * legendreSym q (↑(3 : ℕ)) = _
  rcases ht with h | h
  · rw [if_pos (by omega), ← legendreSym.quadratic_reciprocity_one_mod_four
        (p := q) (q := 3) (by omega) (by decide), h3, one_mul]
  · rw [if_neg (by omega), legendreSym.quadratic_reciprocity_three_mod_four
        (p := 3) (q := q) (by decide) (by omega), h3]
    norm_num

lemma nonresidue_pair {q : ℕ} [hq : Fact q.Prime] (h5 : 5 ≤ q) {z : ℤ}
    (hz : legendreSym q z = -1) :
    (z : ZMod q) ≠ 0 ∧ (z : ZMod q) ^ ((q - 1) / 2) ≠ 1 := by
  have ho := hq.out.eq_two_or_odd.resolve_left (by omega)
  refine ⟨fun hz0 => by have := (legendreSym.eq_zero_iff q z).mpr hz0; omega, ?_⟩
  rw [show (q - 1) / 2 = q / 2 by omega, ← legendreSym.eq_pow, hz]
  norm_num
  intro heq
  have h : (2 : ZMod q) = 0 := by linear_combination -heq
  have := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
  exact (by omega : ¬ 2 ≥ q) (Nat.le_of_dvd (by decide) this)

lemma nonresidue_test {q : ℕ} [hq : Fact q.Prime] (h5 : 5 ≤ q) {z : ℤ}
    (hz : legendreSym q z = -1)
    (hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q - 1 →
      (z : ZMod q) ^ ((q - 1) / r) ≠ 1) :
    IsPrimitiveRoot (z : ZMod q) (q - 1) := by
  obtain ⟨hne, hpow⟩ := nonresidue_pair h5 hz
  refine full_order hne ?_
  intro r hr hd
  by_cases he : r = 2
  · exact he.symm ▸ hpow
  · exact hodd r hr he hd

/- If every odd cofactor test has exponent at most four, its exponent
   divides four. The relevant fourth powers minus one are 15 and 1295.
   This proves the claim outright for q−1 a power of two, twice a prime
   or four times a prime. -/
lemma short_odd_cofactor {q : ℕ} [hq : Fact q.Prime] (h5 : 5 ≤ q)
    (hk : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q - 1 → (q - 1) / r ≤ 4)
    {z : ℤ} (hz : legendreSym q z = -1)
    (ht : 5 < q → (z : ZMod q) ^ 4 ≠ 1) :
    IsPrimitiveRoot (z : ZMod q) (q - 1) := by
  apply nonresidue_test h5 hz
  intro r hr hr2 hd he
  have hlt : 5 < q := by
    by_contra! hm
    rw [show q - 1 = 2 ^ 2 by omega] at hd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd))
  have ho := hq.out.eq_two_or_odd.resolve_left (by omega)
  have hb := hk r hr hr2 hd
  have heven : 2 ∣ (q - 1) / r := by
    apply (Nat.prime_two.dvd_mul.mp (show 2 ∣ r * ((q - 1) / r) by
      rw [Nat.mul_div_cancel' hd]; omega)).resolve_left
    exact fun hh => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hh).symm
  have hp := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hr.pos
  apply ht hlt
  rcases (show (q - 1) / r = 2 ∨ (q - 1) / r = 4 by omega) with h | h
  · rw [h] at he
    rw [show 4 = 2 * 2 by rfl, pow_mul, he, one_pow]
  · rwa [h] at he

lemma short_witness {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (hk : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q - 1 → (q - 1) / r ≤ 4) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ IsPrimitiveRoot (bmod p q) (q - 1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  have hm : q % 8 = 5 ∨ q % 8 = 7 ∨ q % 3 = 2 := by
    by_contra! h
    have hn : ¬3 ∣ q := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    have := hk 3 Nat.prime_three (by decide) (by omega)
    have hsmall : q ≤ 15 := by omega
    interval_cases q <;> omega
  rcases neg_two_or_six h5 hm with ⟨hz,_⟩ | ⟨hz, he⟩
  · refine ⟨2, Nat.prime_two, by omega, ?_⟩
    rw [b_two]
    apply IsPrimitiveRoot.inv
    apply short_odd_cofactor h5 hk hz
    intro hq5 heq
    have h : q ∣ 15 := (ZMod.natCast_eq_zero_iff 15 q).mp (by
      push_cast at heq ⊢
      linear_combination heq)
    rw [show 15 = 3 * 5 by rfl, hq.dvd_mul] at h
    rcases h with h | h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  · refine ⟨3, Nat.prime_three, by omega, ?_⟩
    rw [b_three]
    apply IsPrimitiveRoot.inv
    apply short_odd_cofactor h5 hk hz
    intro hq5 heq
    have h : q ∣ 1295 := (ZMod.natCast_eq_zero_iff 1295 q).mp (by
      push_cast at heq ⊢
      linear_combination heq)
    rw [show 1295 = 5 * 7 * 37 by rfl, hq.dvd_mul, hq.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5),
        Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7),
        Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 37)] at h
    omega

/- Distinct prime divisors give a single power test for each intersection. -/
lemma power_block {q n : ℕ} {x : ZMod q} (hx : x ^ n = 1)
    {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    x ^ (n / ∏ r ∈ S, r) = 1 ↔ ∀ r ∈ S, x ^ (n / r) = 1 := by
  have hn : orderOf x ∣ n := orderOf_dvd_iff_pow_eq_one.mpr hx
  have he (d : ℕ) (hd : d ∣ n) :
      x ^ (n / d) = 1 ↔ d ∣ n / orderOf x := by
    rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd hd,
      Nat.dvd_div_iff_mul_dvd hn, mul_comm d]
  have hd : (∏ r ∈ S, r) ∣ n :=
    (prod_dvd_prod_of_subset S n.primeFactors (fun r => r) hS).trans
      (Nat.prod_primeFactors_dvd n)
  rw [he _ hd]
  constructor
  · intro h r hr
    exact (he r (Nat.mem_primeFactors.mp (hS hr)).2.1).mpr
      ((dvd_prod_of_mem (fun r => r) hr).trans h)
  · intro h
    exact prod_primes_dvd _ (fun r hr => Nat.prime_iff.mp
      (Nat.mem_primeFactors.mp (hS hr)).1) (fun r hr =>
        (he r (Nat.mem_primeFactors.mp (hS hr)).2.1).mp (h r hr))

lemma expand_product (R : Finset ℕ) (w : ℕ → ℚ) :
    ∏ r ∈ R, (1 - w r) =
    ∑ S ∈ R.powerset, (-1 : ℚ) ^ S.card * ∏ r ∈ S, w r := by
  simpa using prod_sub (fun _ => (1 : ℚ)) w R

/- A covering by the bad subgroups must have total mass at least M. -/
lemma small_mass {R P : Finset ℕ} (B : ℕ → Finset ℕ) (h : P ⊆ R.biUnion B)
    (hP : P.Nonempty)
    (hp : ∑ r ∈ R, ((B r).card - (P.card : ℚ) / r) ≤
      (2 / 3 : ℚ) * (P.card * ∏ r ∈ R, (1 - 1 / (r : ℚ)))) :
    1 ≤ (∑ r ∈ R, 1 / (r : ℚ)) + (2 / 3 : ℚ) * ∏ r ∈ R, (1 - 1 / (r : ℚ)) := by
  have hle : (P.card : ℚ) ≤ ∑ r ∈ R, ((B r).card : ℚ) := by
    exact_mod_cast (card_le_card h).trans card_biUnion_le
  have hsum : (∑ r ∈ R, (P.card : ℚ) / r) = P.card * ∑ r ∈ R, 1 / (r : ℚ) := by
    rw [mul_sum]
    simp only [← mul_div_assoc, mul_one]
  rw [sum_sub_distrib, hsum] at hp
  have hpos : 0 < (P.card : ℚ) := by exact_mod_cast card_pos.mpr hP
  apply le_of_mul_le_mul_left _ hpos
  linarith

/- Omitting all terms containing u and v subtracts a nonnegative quantity
   pointwise. In the comparison count it costs at most MD/16, since
   1/((u−1)(v−1)) ≤ 1/16. -/
lemma omitted_pairs {R : Finset ℕ} {u v : ℕ} (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v)
    (w : ℕ → ℚ) :
    (∑ S ∈ R.powerset with u ∈ S ∧ v ∈ S, (-1 : ℚ) ^ S.card * ∏ r ∈ S, w r) =
    w u * w v * ∏ r ∈ (R.erase u).erase v, (1 - w r) := by
  rw [expand_product, mul_sum, eq_comm]
  refine sum_bij' (fun T _ => insert u (insert v T)) (fun S _ => (S.erase u).erase v) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have h := mem_powerset.mp hT
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu (insert_subset hv
      (h.trans ((erase_subset _ _).trans (erase_subset _ _))))), by simp⟩
  · intro S hS
    have h := mem_powerset.mp (mem_filter.mp hS).1
    exact mem_powerset.mpr (erase_subset_erase _ (erase_subset_erase _ h))
  · intro T hT
    have h := mem_powerset.mp hT
    have h1 : u ∉ T := fun h' => (mem_erase.mp (mem_erase.mp (h h')).2).1 rfl
    have h2 : v ∉ T := fun h' => (mem_erase.mp (h h')).1 rfl
    rw [erase_insert (show u ∉ insert v T by simp [huv,h1]), erase_insert h2]
  · intro S hS
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hS
    rw [insert_erase (mem_erase.mpr ⟨huv.symm,h2⟩), insert_erase h1]
  · intro T hT
    have h := mem_powerset.mp hT
    have h1 : u ∉ insert v T := by
      rw [mem_insert, not_or]
      exact ⟨huv, fun h' => (mem_erase.mp (mem_erase.mp (h h')).2).1 rfl⟩
    have h2 : v ∉ T := fun h' => (mem_erase.mp (h h')).1 rfl
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2, prod_insert h1, prod_insert h2,
        pow_succ, pow_succ]
    ring

lemma restricted_expansion {R : Finset ℕ} {u v : ℕ} (hu : u ∈ R) (hv : v ∈ R)
    (huv : u ≠ v) (w : ℕ → ℚ) :
    (∑ S ∈ R.powerset with ¬ (u ∈ S ∧ v ∈ S), (-1 : ℚ) ^ S.card * ∏ r ∈ S, w r) =
    (∏ r ∈ R, (1 - w r)) - w u * w v * ∏ r ∈ (R.erase u).erase v, (1 - w r) := by
  rw [expand_product, ← omitted_pairs hu hv huv, eq_sub_iff_add_eq, add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

lemma sieve_upper {q n : ℕ} {x : ZMod q} (hx : x ^ n = 1)
    {R : Finset ℕ} (hR : R ⊆ n.primeFactors)
    {u v : ℕ} (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v)
    (hbad : ∃ r ∈ R, x ^ (n / r) = 1) :
    ∑ S ∈ R.powerset with ¬ (u ∈ S ∧ v ∈ S), (-1 : ℚ) ^ S.card *
      (if x ^ (n / ∏ r ∈ S, r) = 1 then 1 else 0) ≤ 0 := by
  let w := fun r : ℕ => if x ^ (n / r) = 1 then (1 : ℚ) else 0
  have h : ∏ r ∈ R, (1 - w r) = 0 := by
    obtain ⟨r,hr,he⟩ := hbad
    exact prod_eq_zero hr (by simp [w, he])
  have ht (r : ℕ) : w r ∈ Set.Icc (0 : ℚ) 1 := by
    dsimp [w]
    split <;> simp
  have hub := restricted_expansion hu hv huv w
  rw [h] at hub
  refine le_trans (le_of_eq ((sum_congr rfl ?_).trans hub)) ?_
  · intro S hS
    have hs := (mem_powerset.mp (mem_filter.mp hS).1).trans hR
    simp only [w, prod_boole, power_block hx hs]
  · exact sub_le_self _ (mul_nonneg (mul_nonneg (ht u).1 (ht v).1)
      (prod_nonneg fun r _ => sub_nonneg.mpr (ht r).2))

lemma sieve_total {q n : ℕ} {R P : Finset ℕ} (hR : R ⊆ n.primeFactors)
    {u v : ℕ} (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v)
    (x : ℕ → ZMod q) (hx : ∀ p ∈ P, x p ^ n = 1)
    (hbad : ∀ p ∈ P, ∃ r ∈ R, x p ^ (n / r) = 1) :
    ∑ S ∈ R.powerset with ¬ (u ∈ S ∧ v ∈ S), (-1 : ℚ) ^ S.card *
      ((P.filter fun p => x p ^ (n / ∏ r ∈ S, r) = 1).card : ℚ) ≤ 0 := by
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm]
  exact sum_nonpos fun p hp => sieve_upper (hx p hp) hR hu hv huv (hbad p hp)

lemma expected_total {R : Finset ℕ} {u v : ℕ} (hu : u ∈ R) (hv : v ∈ R)
    (huv : u ≠ v) (hu5 : 5 ≤ u) (hv5 : 5 ≤ v) (M : ℚ)
    (hpos : 0 < M * ∏ r ∈ R, (1 - 1 / (r : ℚ))) :
    (15 / 16 : ℚ) * (M * ∏ r ∈ R, (1 - 1 / (r : ℚ))) ≤
    ∑ S ∈ R.powerset with ¬ (u ∈ S ∧ v ∈ S),
      (-1 : ℚ) ^ S.card * (M / ((∏ r ∈ S, r : ℕ) : ℚ)) := by
  let w := fun r : ℕ => 1 / (r : ℚ)
  let T := (R.erase u).erase v
  have huw : w u ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hu5)
  have hvw : w v ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hv5)
  have hvp : 0 ≤ w v := by dsimp [w]; positivity
  have hfac : (∏ r ∈ R, (1 - w r)) =
      (1 - w u) * (1 - w v) * ∏ r ∈ T, (1 - w r) := by
    dsimp [T]
    rw [mul_assoc, mul_prod_erase _ (fun r => 1 - w r) (mem_erase.mpr ⟨huv.symm,hv⟩),
      mul_prod_erase R (fun r => 1 - w r) hu]
  change 0 < M * ∏ r ∈ R, (1 - w r) at hpos
  have ht : 0 < M * ∏ r ∈ T, (1 - w r) := by
    rw [hfac, mul_left_comm] at hpos
    exact pos_of_mul_pos_right hpos (mul_nonneg (by linarith) (by linarith))
  have hbound : 16 * (w u * w v) ≤ (1 - w u) * (1 - w v) := by
    linarith only [huw, hvw, mul_le_mul huw hvw hvp (by norm_num)]
  calc
    _ ≤ M * ((∏ r ∈ R, (1 - w r)) - w u * w v * ∏ r ∈ T, (1 - w r)) := by
      change (15 / 16 : ℚ) * (M * ∏ r ∈ R, (1 - w r)) ≤ _
      rw [hfac]
      linarith only [mul_le_mul_of_nonneg_right hbound ht.le]
    _ = _ := by
      dsimp [T]
      rw [← restricted_expansion hu hv huv, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      simp only [w, div_eq_mul_inv, one_mul, Nat.cast_prod, prod_inv_distrib]
      ring

/- The singleton terms need only a signed upper bound. The allowance for
   all higher terms gives a positive margin since 2/3 + 1/4 < 15/16. -/
lemma control_error (R : Finset ℕ) {u v : ℕ} (huv : u ≠ v) (E : ℕ → ℚ) (he : E 1 = 0) :
    (∑ S ∈ R.powerset with ¬ (u ∈ S ∧ v ∈ S), -((-1 : ℚ) ^ S.card) * E (∏ r ∈ S, r)) ≤
      (∑ r ∈ R, E r) +
        ∑ S ∈ R.powerset with 1 < S.card ∧ ¬ (u ∈ S ∧ v ∈ S), |E (∏ r ∈ S, r)| := by
  rw [sum_filter, ← sum_filter_add_sum_filter_not R.powerset (fun S => S.card = 1),
      ← powersetCard_eq_filter, powersetCard_one, sum_map]
  apply add_le_add
  · refine le_of_eq (sum_congr rfl fun r _ => ?_)
    have h : ¬ (u = r ∧ v = r) := fun hh => huv (hh.1.trans hh.2.symm)
    simp [h]
  · rw [sum_filter, sum_filter]
    refine sum_le_sum fun S _ => ?_
    rcases lt_trichotomy S.card 1 with h | h | h
    · have hs : S = ∅ := card_eq_zero.mp (by omega)
      simp [hs, he]
    · simp [h]
    · by_cases hb : u ∈ S ∧ v ∈ S
      · simp [hb]
      · rw [if_pos (by omega), if_pos hb, if_pos ⟨h,hb⟩]
        exact (le_abs_self _).trans (by simp [abs_mul, abs_pow])

lemma sieve_positive {R : Finset ℕ} {u v : ℕ} (hu : u ∈ R) (hv : v ∈ R)
    (huv : u ≠ v) (hu5 : 5 ≤ u) (hv5 : 5 ≤ v) (M : ℚ) (A : ℕ → ℚ)
    (h1 : A 1 = M) (hpos : 0 < M * ∏ r ∈ R, (1 - 1 / (r : ℚ)))
    (hp : ∑ r ∈ R, (A r - M / r) ≤ (2 / 3 : ℚ) * (M * ∏ r ∈ R, (1 - 1 / (r : ℚ))))
    (hc : ∑ S ∈ R.powerset with 1 < S.card ∧ ¬ (u ∈ S ∧ v ∈ S),
      |A (∏ r ∈ S, r) - M / ((∏ r ∈ S, r : ℕ) : ℚ)| ≤
      (1 / 4 : ℚ) * (M * ∏ r ∈ R, (1 - 1 / (r : ℚ)))) :
    0 < ∑ S ∈ R.powerset with ¬ (u ∈ S ∧ v ∈ S), (-1 : ℚ) ^ S.card * A (∏ r ∈ S, r) := by
  have hb := (control_error R huv (fun d => A d - M / d) (by simp [h1])).trans
    (add_le_add hp hc)
  simp_rw [neg_mul, mul_sub, neg_sub] at hb
  rw [sum_sub_distrib] at hb
  linarith only [hb, expected_total hu hv huv hu5 hv5 M hpos, hpos]

/- The recurrence keeps denominators prime to q up through degree q−2.
   Faulhaber's formula then isolates the term linear in q. -/
lemma sum_integral {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ i ∈ s, ¬ q ∣ (f i).den) : ¬ q ∣ (∑ i ∈ s, f i).den := by
  induction s using Finset.induction_on with
  | empty => simpa using hq.not_dvd_one
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact fun hd => hq.not_dvd_mul (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)) (hd.trans (Rat.add_den_dvd _ _))

lemma div_integral {q m : ℕ} {x : ℚ} (hq : q.Prime)
    (hm : 0 < m) (hlt : m < q) (hx : ¬ q ∣ x.den) :
    ¬ q ∣ (x / m).den := by
  rw [div_eq_mul_inv]
  have h : ¬ q ∣ ((m : ℚ)⁻¹).den := by
    rw [Rat.inv_natCast_den, if_neg hm.ne']
    exact fun hd => hlt.not_ge (Nat.le_of_dvd hm hd)
  exact fun hd => hq.not_dvd_mul hx h (hd.trans (Rat.mul_den_dvd _ _))

lemma bernoulli_integral {q : ℕ} (hq : q.Prime) (n : ℕ) (hn : n + 1 < q) :
    ¬ q ∣ (bernoulli n).den := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hb := sum_bernoulli (n + 1)
    rw [sum_range_succ, Nat.choose_succ_self_right] at hb
    have h : bernoulli n = ((if n + 1 = 1 then 1 else 0) -
        ∑ k ∈ range n, (((n+1).choose k : ℕ) : ℚ) * bernoulli k) / ↑(n + 1 : ℕ) := by
      rw [eq_div_iff (by positivity)]
      linear_combination hb
    rw [h]
    apply div_integral hq (by omega) hn
    have hi : ¬ q ∣ (if n + 1 = 1 then (1 : ℚ) else 0).den := by
      split <;> simpa using hq.not_dvd_one
    refine fun hd => hq.not_dvd_mul hi ?_ (hd.trans (Rat.sub_den_dvd _ _))
    apply sum_integral hq
    intro i hi
    have hil := mem_range.mp hi
    exact fun hd => hq.not_dvd_mul (by simpa using hq.not_dvd_one)
      (ih i hil (by omega)) (hd.trans (Rat.mul_den_dvd _ _))

lemma power_expansion {q : ℕ} (hq : q.Prime) (n : ℕ) (hn : n + 1 < q) :
    ∃ t : ℚ, (¬ q ∣ t.den) ∧
      ((∑ i ∈ range q, i ^ n : ℕ) : ℚ) = (bernoulli n + q * t) * q := by
  let f := fun i : ℕ => bernoulli i * (↑((n+1).choose i) * (q : ℚ) ^ (n - 1 - i))
  refine ⟨(∑ i ∈ range n, f i) / ↑(n + 1 : ℕ), ?_, ?_⟩
  · apply div_integral hq (by omega) hn
    apply sum_integral hq
    intro i hi
    have hil := mem_range.mp hi
    have hc : ¬ q ∣ (↑((n+1).choose i) * (q : ℚ) ^ (n - 1 - i)).den := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Rat.den_natCast]
      exact hq.not_dvd_one
    exact fun hd => hq.not_dvd_mul (bernoulli_integral hq i (by omega)) hc
      (hd.trans (Rat.mul_den_dvd _ _))
  · simp only [Nat.cast_sum, Nat.cast_pow, sum_range_pow, Nat.cast_add, Nat.cast_one]
    rw [sum_range_succ, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
      pow_one, Nat.cast_add, Nat.cast_one]
    have hu :
        (∑ i ∈ range n, bernoulli i * ↑((n + 1).choose i) *
          (q : ℚ) ^ (n + 1 - i) / (↑n + 1)) =
        (∑ i ∈ range n, f i) * (q : ℚ)^2 / (↑n + 1) := by
      rw [sum_mul, sum_div]
      refine sum_congr rfl fun i hi => ?_
      have hil := mem_range.mp hi
      rw [show n + 1 - i = (n - 1 - i) + 2 by omega, pow_add]
      dsimp [f]
      ring
    rw [hu]
    field_simp
    ring

lemma quotient_mod {q S : ℕ} [Fact q.Prime] (hq : q.Prime) (v : ℚ) (hv : ¬ q ∣ v.den)
    (h : (S : ℚ) = v * q) :
    ((S / q : ℕ) : ZMod q) = (v : ZMod q) := by
  have he : (S : ℤ) * v.den = v.num * q := by
    have he' : (S : ℚ) * v.den = (v.num : ℚ) * q := by
      rw [h, ← Rat.mul_den_eq_num]
      ring
    exact_mod_cast he'
  have hd : q ∣ S := by
    have hdiv : q ∣ S * v.den := by
      have ht : (q : ℤ) ∣ (S : ℤ) * v.den := by rw [he]; exact dvd_mul_left _ _
      exact_mod_cast ht
    exact (hq.dvd_mul.mp hdiv).resolve_right hv
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hl : ((S / q : ℕ) : ℚ) = v := by
    rw [Nat.cast_div_charZero hd, div_eq_iff hq0]
    exact h
  rw [← hl, Rat.cast_natCast]

lemma power_formula {p q : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : p < q) :
    bmod p q = (((∑ i ∈ range q, i ^ (p - 1)) / q : ℕ) : ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : p - 1 + 1 < q := by have := hp.two_le; omega
  obtain ⟨t,ht,he⟩ := power_expansion hq (p-1) hn
  have hb := bernoulli_integral hq (p-1) hn
  have hnq : ¬ q ∣ (q : ℚ).den := by simpa using hq.not_dvd_one
  have hm : ¬ q ∣ ((q : ℚ) * t).den :=
    fun hd => hq.not_dvd_mul hnq ht (hd.trans (Rat.mul_den_dvd _ _))
  have hv : ¬ q ∣ (bernoulli (p-1) + q * t).den :=
    fun hd => hq.not_dvd_mul hb hm (hd.trans (Rat.add_den_dvd _ _))
  have unit (d : ℕ) (h : ¬ q ∣ d) : (d : ZMod q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff d q).mp h
  rw [quotient_mod hq _ hv he, Rat.cast_add_of_ne_zero (unit _ hb) (unit _ hm),
    Rat.cast_mul_of_ne_zero (unit _ hnq) (unit _ ht), Rat.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero, Rat.cast_def, div_eq_mul_inv]
  rfl

/- Multiplying a/b by the square of b gives ab. For the three additional
   witnesses the resulting integer tests are −30, 42 and 330. -/
lemma small_bernoulli :
    bernoulli 4 = -1 / 30 ∧ bernoulli 6 = 1 / 42 ∧ bernoulli 10 = 5 / 66 := by
  have h5 := sum_bernoulli 5
  have h7 := sum_bernoulli 7
  have h9 := sum_bernoulli 9
  have h11 := sum_bernoulli 11
  have b3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have b5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have b7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have b9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  norm_num [sum_range_succ, Nat.choose, bernoulli_zero, bernoulli_one, bernoulli_two,
    b3, b5, b7, b9] at h5 h7 h9 h11
  constructor
  · linarith only [h5]
  constructor <;> linarith

lemma square_product {q : ℕ} [hq : Fact q.Prime] {a b : ZMod q}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a * b⁻¹ ≠ 0 → (a * b⁻¹) ^ ((q - 1) / 2) = 1) :
    (a * b) ^ ((q - 1) / 2) = 1 := by
  have hp := hq.out
  by_cases he : q = 2
  · rw [show (q - 1) / 2 = 0 by omega, pow_zero]
  have ho := hp.eq_two_or_odd.resolve_left he
  rw [show a * b = a * b⁻¹ * b ^ 2 by field_simp, mul_pow,
      h (mul_ne_zero ha (inv_ne_zero hb)), one_mul, ← pow_mul,
      show 2 * ((q - 1) / 2) = q - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hb

lemma forced_squares {q : ℕ} (hq : q.Prime) (h11 : 11 < q)
    (h : ∀ p : ℕ, p.Prime → p < q → bmod p q ≠ 0 → bmod p q ^ ((q - 1) / 2) = 1) :
    (-30 : ZMod q) ^ ((q - 1) / 2) = 1 ∧ (42 : ZMod q) ^ ((q - 1) / 2) = 1 ∧
    (330 : ZMod q) ^ ((q - 1) / 2) = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn (a : ℕ) (ha : 0 < a) (hl : a ≤ 11) : (a : ZMod q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff a q).mp (Nat.not_dvd_of_pos_of_lt ha (by omega))
  have h6 : (6 : ZMod q) ≠ 0 := by simpa using hn 6 (by decide) (by decide)
  have h5 : (5 : ZMod q) ≠ 0 := by simpa using hn 5 (by decide) (by decide)
  have h7 : (7 : ZMod q) ≠ 0 := by simpa using hn 7 (by decide) (by decide)
  have he : (11 : ZMod q) ≠ 0 := by simpa using hn 11 (by decide) (by decide)
  have hu := h 5 Nat.prime_five (by omega)
  have hv := h 7 Nat.prime_seven (by omega)
  have hw := h 11 Nat.prime_eleven h11
  obtain ⟨b4,b6,b10⟩ := small_bernoulli
  norm_num [bmod, b4, b6, b10] at hu hv hw
  have h30 : (30 : ZMod q) ≠ 0 := by convert mul_ne_zero h6 h5 using 1; norm_num
  have h42 : (42 : ZMod q) ≠ 0 := by convert mul_ne_zero h6 h7 using 1; norm_num
  have h66 : (66 : ZMod q) ≠ 0 := by convert mul_ne_zero h6 he using 1; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simpa using square_product (a := -1) (by simp) h30 (by simpa using hu)
  · simpa using square_product (a := 1) one_ne_zero h42 (by simpa using hv)
  · convert square_product h5 h66 (fun _ => hw h5 h66) using 2
    norm_num

lemma first_nonsquare (hs : H1) {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ bmod p q ≠ 0 ∧ bmod p q ^ ((q - 1) / 2) ≠ 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  by_cases hm : q % 8 = 5 ∨ q % 8 = 7 ∨ q % 3 = 2
  · rcases neg_two_or_six h5 hm with ⟨hz,_⟩ | ⟨hz,_⟩
    · refine ⟨2, Nat.prime_two, by omega, ?_⟩
      rw [b_two, inv_pow]
      simpa only [inv_ne_zero, ne_eq, inv_eq_one, inv_eq_zero] using nonresidue_pair h5 hz
    · refine ⟨3, Nat.prime_three, by omega, ?_⟩
      rw [b_three, inv_pow]
      simpa only [inv_ne_zero, ne_eq, inv_eq_one, inv_eq_zero] using nonresidue_pair h5 hz
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  have hn : ¬ 3 ∣ q := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    omega
  have h11 : 11 < q := by
    by_contra! h
    interval_cases q <;> omega
  by_contra! h
  obtain ⟨hu,hv,hw⟩ := forced_squares hq h11 h
  obtain ⟨p,hp,_,hlt,hne,he⟩ := hs q hq h11 (by omega) (by omega) hu hv hw
  have hk := h p hp hlt
  rw [power_formula hq hp hlt] at hk
  exact he (hk hne)

lemma large_witness (h1 : H1) (h2 : H2) (h3 : H3) {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (hlarge : ∃ r ∈ (q - 1).primeFactors.erase 2, 4 < (q - 1) / r) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ IsPrimitiveRoot (bmod p q) (q - 1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let R := (q - 1).primeFactors.erase 2
  let x : ℕ → ZMod q := fun p => (((∑ i ∈ range q, i ^ (p - 1)) / q : ℕ) : ZMod q)
  let P := (range q).filter fun p => p.Prime ∧ x p ≠ 0 ∧ x p ^ ((q - 1) / 2) ≠ 1
  let M : ℚ := P.card
  let A : ℕ → ℚ := fun d => (P.filter fun p => x p ^ ((q - 1) / d) = 1).card
  let D := ∏ r ∈ R, (1 - 1 / (r : ℚ))
  have hR : R ⊆ (q - 1).primeFactors := erase_subset _ _
  have hP : P.Nonempty := by
    obtain ⟨p,hp,hlt,hb⟩ := first_nonsquare h1 hq h5
    rw [power_formula hq hp hlt] at hb
    exact ⟨p,mem_filter.mpr ⟨mem_range.mpr hlt, hp, hb⟩⟩
  have hx : ∀ p ∈ P, x p ^ (q - 1) = 1 := fun _ hp =>
    ZMod.pow_card_sub_one_eq_one (mem_filter.mp hp).2.2.1
  have ha : A 1 = M := by
    have hf : (P.filter fun p => x p ^ ((q - 1) / 1) = 1) = P := by
      simp only [Nat.div_one]
      exact filter_true_of_mem hx
    exact congrArg (fun T : Finset ℕ => (T.card : ℚ)) hf
  have hpos : 0 < M * D := by
    refine mul_pos (by dsimp [M]; exact_mod_cast card_pos.mpr hP) (prod_pos fun r hr => ?_)
    have ht : (1 : ℚ) < r := by
      exact_mod_cast (Nat.mem_primeFactors.mp (hR hr)).1.one_lt
    exact sub_pos.mpr (div_lt_self zero_lt_one ht)
  by_contra h
  have hbad : ∀ p ∈ P, ∃ r ∈ R, x p ^ ((q - 1) / r) = 1 := by
    intro p hp
    obtain ⟨hm,hp',hz,ht⟩ := mem_filter.mp hp
    have hl := mem_range.mp hm
    by_contra! hall
    apply h
    refine ⟨p,hp',hl,?_⟩
    rw [power_formula hq hp' hl]
    apply full_order hz
    intro r hr hd
    by_cases he : r = 2
    · exact he.symm ▸ ht
    · exact hall r (mem_erase.mpr ⟨he,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩)
  let B := fun r : ℕ => P.filter fun p => x p ^ ((q - 1) / r) = 1
  have hc : P ⊆ R.biUnion B := by
    intro p hp
    obtain ⟨r, hr, he⟩ := hbad p hp
    exact mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hp,he⟩⟩
  have hp := h2 q hq h5 hlarge
  have hm := small_mass B hc hP hp
  obtain ⟨u,hu,v,hv,huv,hu5,hv5,hc'⟩ := h3 q hq h5 hm
  have hgood := sieve_positive hu hv huv hu5 hv5 M A ha hpos hp hc'
  exact hgood.not_ge (sieve_total hR hu hv huv x hx hbad)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a242213.main := by
  intro h1 h2 h3 n hn
  obtain ⟨hq,h5⟩ := prime_bound hn
  apply positive_of_witness
  by_cases h : ∃ r ∈ (pr n - 1).primeFactors.erase 2, 4 < (pr n - 1) / r
  · exact large_witness h1 h2 h3 hq h5 h
  apply short_witness hq h5
  intro r hr hne hd
  exact Nat.le_of_not_gt fun ht =>
    h ⟨r,mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩,ht⟩

end OMA.R_oeis_a242213_R1
