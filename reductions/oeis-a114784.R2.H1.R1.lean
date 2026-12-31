import OMAReductions.R_oeis_a114784_R2

-- Reduction oeis-a114784.R2.H1.R1 of step oeis-a114784.R2.H1
-- Credit: @MonMothma1ABY

/-!
We bound the number of composite terms that survive a first sieve.
Write x for the candidate at a given length. Keep the lengths with no prime
factor at most the fourth root of x. Partition lengths into consecutive blocks
starting at l and ending at l + floor(l/3).

The first estimate asks that more than three fifths of the kept lengths
survive when the sieve threshold moves to the cube root. This counts each
discarded length once, even if several factors remove it.
The second estimate counts distinct divisors q with q^2 ≤ x < q^3 once per
block. It asks that at arbitrarily late cutoffs this count be at most
three fifths of the number of kept lengths. Both estimates are open.
Each count begins at the first block.

The key point is that one such large prime cannot explain two failures
in the same block. If it divides the candidates at k and k + j, it divides
10^j - 1. This contradicts the size of the prime when 3*j is at most k.
Thus, if every candidate is composite, the cube-root survivors inject
into the set of large divisors in their block. At a common cutoff the two
estimates exclude that possibility.
-/

namespace OMA.R_oeis_a114784_R2_H1_R1

open OMA.S_oeis_a114784

/-- The cumulative retention estimate should hold beyond some initial segment. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p.Coprime 10 → 17 ≤ p →
    let f := fun k => prefixed k p
    let b := fun i : ℕ => (fun l : ℕ => l + l/3 + 1)^[i] 1
    let s := fun i => Finset.Icc (b i) (b i + b i / 3)
    let u := fun i => (s i).filter fun k => f k < (f k).minFac ^ 4
    let t := fun i => (s i).filter fun k => f k < (f k).minFac ^ 3
    ∃ N : ℕ, ∀ M ≥ N, 3 * (∑ i ∈ Finset.range M, (u i).card) <
      5 * (∑ i ∈ Finset.range M, (t i).card)

/-- The upper bound on distinct large divisors is only needed at arbitrarily late cutoffs. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p.Coprime 10 → 17 ≤ p →
    let f := fun k => prefixed k p
    let b := fun i : ℕ => (fun l : ℕ => l + l/3 + 1)^[i] 1
    let s := fun i => Finset.Icc (b i) (b i + b i / 3)
    let u := fun i => (s i).filter fun k => f k < (f k).minFac ^ 4
    let d := fun k => (f k).divisors.filter (fun q => q^2 ≤ f k ∧ f k < q^3)
    ∀ N : ℕ, ∃ M ≥ N, 5 * (∑ i ∈ Finset.range M, ((u i).biUnion d).card) ≤
      3 * (∑ i ∈ Finset.range M, (u i).card)

lemma exact_geom (k : ℕ) : 9 * ((10^k - 1) / 9) + 1 = 10^k := by
  have h : 10^k % 9 = 1 := by rw [Nat.pow_mod, show 10 % 9 = 1 by rfl, one_pow]; rfl
  have h1 : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
  have hd : 9 ∣ 10^k - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel h1]

lemma scaled (k p : ℕ) :
    9 * prefixed k p + 2 * 10 ^ (Nat.digits 10 p).length =
      2 * 10 ^ (Nat.digits 10 p).length * 10^k + 9*p := by
  unfold prefixed
  linear_combination 2 * 10 ^ (Nat.digits 10 p).length * exact_geom k

lemma suffix (n : ℕ) (hn : 1 ≤ n) (h1 : n ≠ 1) (h3 : n ≠ 3) :
    (prime n).Prime ∧ (prime n).Coprime 10 := by
  unfold prime
  have hp := Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime (n - 1)
  have hi := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).injective
  refine ⟨hp, hp.coprime_iff_not_dvd.mpr ?_⟩
  rw [show 10 = 2*5 by rfl, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_five]
  rintro (h|h)
  · have := hi (h.trans Nat.nth_prime_zero_eq_two.symm)
    omega
  · have := hi (h.trans Nat.nth_prime_two_eq_five.symm)
    omega

lemma witnessSmall : (prefixed 2 7).Prime ∧ (prefixed 2 13).Prime ∧
    (prefixed 1 11).Prime ∧ (prefixed 1 3).Prime := by
  change Nat.Prime 227 ∧ Nat.Prime 2213 ∧ Nat.Prime 211 ∧ Nat.Prime 23
  norm_num

lemma firstCases (n : ℕ) (hn : 1 ≤ n) (h1 : n ≠ 1) (h3 : n ≠ 3) (hb : n ≤ 6) :
    HasPrime n := by
  rcases witnessSmall with ⟨h7, h13, h11, ht⟩
  rcases (show n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl|rfl|rfl|rfl
  · refine ⟨1, le_rfl, ?_⟩
    rw [show prime 2 = 3 from Nat.nth_prime_one_eq_three]
    exact ht
  · refine ⟨2, by decide, ?_⟩
    rw [show prime 4 = 7 from Nat.nth_prime_three_eq_seven]
    exact h7
  · refine ⟨1, le_rfl, ?_⟩
    rw [show prime 5 = 11 from Nat.nth_prime_four_eq_eleven]
    exact h11
  · refine ⟨2, by decide, ?_⟩
    have ht13 : Nat.count Nat.Prime 13 = 5 := by decide
    have ht6 : prime 6 = 13 := by
      change Nat.nth Nat.Prime 5 = 13
      rw [← ht13]
      exact Nat.nth_count (by decide)
    rw [ht6]
    exact h13

lemma coprime_ten (p k : ℕ) (hp : p.Coprime 10) :
    (prefixed k p).Coprime 10 := by
  have h : 0 < (Nat.digits 10 p).length := by
    by_cases h0 : p = 0
    · subst p; norm_num at hp
    rw [Nat.length_digits _ _ (by decide) h0]; omega
  have hdiv := dvd_pow_self 10 (Nat.ne_of_gt h)
  have hmod : prefixed k p ≡ p [MOD 10] := by
    unfold prefixed
    simpa using (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right hdiv (2 * ((10^k - 1) / 9)))).add_right p
  exact hmod.gcd_eq.trans hp

lemma shift_scaled (p k j : ℕ) :
    9 * prefixed (k+j) p =
      9 * prefixed k p + 2 * 10 ^ ((Nat.digits 10 p).length + k) * (10^j-1) := by
  have ht := scaled (k+j) p
  rw [pow_add] at ht
  rw [pow_add _ (Nat.digits 10 p).length]
  have h1 := Nat.sub_add_cancel (show 1 ≤ 10^j from Nat.one_le_pow j _ (by decide))
  linear_combination ht - scaled k p - 2 * 10 ^ (Nat.digits 10 p).length * 10^k * h1

/-- A shared prime divisor forces a relation on the gap in lengths. -/
lemma spacing (p k j q : ℕ) (hp : p.Coprime 10) (hq : q.Prime)
    (hk : q ∣ prefixed k p) (hj : q ∣ prefixed (k+j) p) : q ∣ 10^j-1 := by
  have h := dvd_mul_of_dvd_right hj 9
  rw [shift_scaled] at h
  have hq' := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hk 9)).mpr h
  have ht : q.Coprime 10 := (coprime_ten p k hp).of_dvd_left hk
  have ht' : q.Coprime (2 * 10 ^ ((Nat.digits 10 p).length + k)) :=
    (ht.of_dvd_right (by decide)).mul_right (ht.pow_right _)
  exact (hq.dvd_mul.mp hq').resolve_left (hq.coprime_iff_not_dvd.mp ht')

lemma lowerDigits (p k : ℕ) (hp : p.Prime) : 10^k < prefixed k p := by
  have hl : 1 ≤ (Nat.digits 10 p).length := by
    rw [Nat.length_digits _ _ (by decide) hp.ne_zero]; omega
  have h10 := Nat.pow_le_pow_right (by decide : 0 < 10) hl
  have h9 := exact_geom k
  have hr := Nat.mul_le_mul_left (2*((10^k-1)/9)) h10
  have h2 := hp.two_le
  unfold prefixed
  norm_num at hr
  omega

lemma block_no_repeat (p k j q : ℕ) (hp : p.Prime) (ht : p.Coprime 10) (hq : q.Prime)
    (hk : q ∣ prefixed k p) (hb : prefixed k p < q^3)
    (hj : 0 < j) (hw : 3*j ≤ k) : ¬q ∣ prefixed (k+j) p := by
  intro hd
  have h10 := Nat.pow_lt_pow_right (by decide : 1 < 10) hj
  have hh := spacing p k j q ht hq hk hd
  have hq10 := Nat.le_of_dvd (show 0 < 10^j-1 by simpa using h10) hh
  have he := Nat.pow_le_pow_left (show q ≤ 10^j by omega) 3
  rw [← pow_mul, mul_comm j] at he
  have h' := Nat.pow_le_pow_right (by decide : 0 < 10) hw
  exact (not_lt_of_ge (he.trans h')) ((lowerDigits p k hp).trans hb)

/-- Charge each composite that passes the cube-root sieve to its least prime divisor. -/
lemma block_account (p l : ℕ) (hp : p.Prime) (ht : p.Coprime 10) (hl : 1 ≤ l)
    (hn : ∀ k ≥ 1, ¬(prefixed k p).Prime) :
    let f := fun k => prefixed k p
    let s := Finset.Icc l (l + l/3)
    let t := s.filter fun k => f k < (f k).minFac^3
    let u := s.filter fun k => f k < (f k).minFac^4
    let d := fun k => (f k).divisors.filter (fun q => q^2 ≤ f k ∧ f k < q^3)
    t.card ≤ (u.biUnion d).card := by
  intro f s t u d
  let g := fun k => (f k).minFac
  have size (k : ℕ) : 1 < f k := by
    exact lt_of_le_of_lt (Nat.one_le_pow k _ (by decide)) (lowerDigits p k hp)
  have hprime (k : ℕ) : (g k).Prime := Nat.minFac_prime (ne_of_gt (size k))
  have bound (k : ℕ) (hk : k ∈ t) :
      l ≤ k ∧ k ≤ l + l/3 ∧ f k < (g k)^3 := by
    have h := Finset.mem_filter.mp hk
    exact ⟨(Finset.mem_Icc.mp h.1).1,(Finset.mem_Icc.mp h.1).2,h.2⟩
  have inj (i j : ℕ) (hi : i ∈ t) (hj : j ∈ t) (hij : i < j) (he : g i = g j) :
      False := by
    obtain ⟨hil,_,hbig⟩ := bound i hi
    have hjl := (bound j hj).2.1
    have ha := block_no_repeat p i (j-i) (g i) hp ht (hprime i)
      (Nat.minFac_dvd _) hbig (by omega) (by omega)
    rw [show i + (j-i) = j by omega, he] at ha
    exact ha (Nat.minFac_dvd _)
  apply Finset.card_le_card_of_injOn g
  · intro k hk
    obtain ⟨hkl,_,hg⟩ := bound k hk
    have hf := size k
    have hfour : f k < (g k)^4 :=
      hg.trans_le (Nat.pow_le_pow_right (hprime k).pos (by decide))
    have hku : k ∈ u := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,hfour⟩
    have hsq : (g k)^2 ≤ f k := Nat.minFac_sq_le_self (by omega) (hn k (hl.trans hkl))
    apply Finset.mem_biUnion.mpr
    refine ⟨k,hku,Finset.mem_filter.mpr ⟨?_,hsq,hg⟩⟩
    exact Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _,by omega⟩
  · intro i hi j hj h
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (inj i j hi hj hij h).elim
    · exact hij
    · exact (inj j i hj hi hij h.symm).elim

theorem main : H1 → H2 → OMA.R_oeis_a114784_R2.H1 := by
  intro h1 h2
  intro n hn hn1 hn3
  by_cases hsmall : n ≤ 6
  · exact firstCases n hn hn1 hn3 hsmall
  let p := prime n
  obtain ⟨hp,ht⟩ := suffix n hn hn1 hn3
  have h17 : 17 ≤ p := by
    have hm := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
    have h : Nat.nth Nat.Prime 6 = 17 := by
      rw [← show Nat.count Nat.Prime 17 = 6 by decide]
      exact Nat.nth_count (by decide)
    rw [← h]
    exact hm.monotone (show 6 ≤ n-1 by omega)
  obtain ⟨N,hN⟩ := h1 p hp ht h17
  obtain ⟨M,hM,hD⟩ := h2 p hp ht h17 N
  have hT := hN M hM
  by_contra hneg
  have hc : ∀ k ≥ 1, ¬(prefixed k p).Prime := fun k hk h => hneg ⟨k,hk,h⟩
  let b := fun i : ℕ => (fun l : ℕ => l + l/3 + 1)^[i] 1
  have hb (i : ℕ) : 1 ≤ b i := by
    cases i with
    | zero => exact le_rfl
    | succ i =>
      unfold b
      rw [Function.iterate_succ_apply']
      exact Nat.le_add_left 1 _
  have hlt := lt_of_le_of_lt hD hT
  apply (not_le_of_gt hlt)
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum (fun i _ => block_account p (b i) hp ht (hb i) hc)

end OMA.R_oeis_a114784_R2_H1_R1
