import OMAReductions.R_arxiv_2604_14639_R3
import Mathlib

-- Credit: @Qwert-ly
-- The digit and prefix arguments adapt low_digit and short_row in R3.

namespace OMA.R_arxiv_2604_14639_R3_H3_R1

open Finset

/- The two questions concern divisibility of a single integer, independently
   on the quotient-two and quotient-one intervals. In either interval the
   cubic allowance covers any three exceptional primes. The exponential
   allowance takes over for large r. -/

def H1 : Prop := ∀ r l : ℕ, 124 ≤ r → Even r → 69 ≤ l → Odd l → l < 2*(r+2) →
    let m := 3*r+1
    let N := ∑ i ∈ range (r+1), (m.choose i)^l
    let A := ∏ p ∈ Ioc (r+1) (m/2) with Nat.Prime p, p
    Nat.gcd A N ≤ max (m^3) (m * 2^(r/16))

def H2 : Prop := ∀ r l : ℕ, 124 ≤ r → Even r → 69 ≤ l → Odd l → l < 2*(r+2) →
    let m := 3*r+1
    let N := ∑ i ∈ range (r+1), (m.choose i)^l
    let A := ∏ p ∈ Ioc (2*r) m with Nat.Prime p, p
    Nat.gcd A N ≤ max (m^3) (m * 2^(r/16))

section

private def lower (r : ℕ) := (Ioc (r+1) ((3*r+1)/2)).filter Nat.Prime
private def upper (r : ℕ) := (Ioc (2*r) (3*r+1)).filter Nat.Prime
private def pool (r : ℕ) := lower r ∪ upper r
private def mass (s : Finset ℕ) := ∏ p ∈ s, p
private def prefixSum (r l : ℕ) := ∑ i ∈ range (r+1), ((3*r+1).choose i)^l

private lemma pool_mem {r p : ℕ} :
    p ∈ pool r ↔ p.Prime ∧
      ((r+1 < p ∧ p ≤ (3*r+1)/2) ∨ (2*r < p ∧ p ≤ 3*r+1)) := by
  simp only [pool, lower, upper, mem_union, mem_filter, mem_Ioc]
  tauto

private lemma test_iff {r p : ℕ} (hr : 1 ≤ r) :
    p ∈ pool r ↔ p.Prime ∧ r+1 < p ∧ (3*r+1)%p < r+1 := by
  rw [pool_mem]
  apply and_congr_right
  intro _
  by_cases hp : r+1 < p
  · by_cases h : 3*r+1 < p
    · rw [Nat.mod_eq_of_lt h]
      omega
    rw [Nat.mod_eq_sub_mod (show p ≤ 3*r+1 by omega)]
    by_cases h₂ : p ≤ 3*r+1-p
    · rw [Nat.mod_eq_sub_mod h₂, Nat.mod_eq_of_lt (show 3*r+1-p-p < p by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (show 3*r+1-p < p by omega)]
      omega
  · omega

private lemma digit {m p i : ℕ} (hp : p.Prime) (hi : i < p) :
    m.choose i ≡ (m%p).choose i [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := i)
  simpa only [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.choose_zero_right, mul_one] using h

private lemma prefix_mod {m n p l : ℕ} (hl : 0 < l) (hp : p.Prime)
    (hn : n < p) (hs : m%p < n) :
    (∑ i ∈ range n, (m.choose i)^l) ≡
      (∑ i ∈ range (m%p+1), ((m%p).choose i)^l) [MOD p] := by
  have step : ∀ k ≤ n, (∑ i ∈ range k, (m.choose i)^l) ≡
      (∑ i ∈ range k, ((m%p).choose i)^l) [MOD p] := by
    intro k
    induction k with
    | zero => intro _; simp [Nat.ModEq]
    | succ k ih =>
      intro hk
      rw [sum_range_succ, sum_range_succ]
      exact (ih (by omega)).add ((digit (m := m) hp (show k < p by omega)).pow l)
  have cut : ∀ k : ℕ, m%p+1 ≤ k →
      (∑ i ∈ range k, ((m%p).choose i)^l) =
        ∑ i ∈ range (m%p+1), ((m%p).choose i)^l := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [sum_range_succ, ih, Nat.choose_eq_zero_of_lt (show m%p < k by omega),
        zero_pow hl.ne', add_zero]
  have h := step n le_rfl
  rw [cut n hs] at h
  exact h

private lemma mass_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < mass s :=
  prod_pos fun p h => (hs p h).pos

private lemma pool_prime (r : ℕ) : ∀ p ∈ pool r, Nat.Prime p :=
  fun _ h => (pool_mem.mp h).1

private lemma mass_mono {s t : Finset ℕ} (h : s ⊆ t) (ht : ∀ p ∈ t, Nat.Prime p) :
    mass s ≤ mass t :=
  prod_le_prod_of_subset_of_one_le h (fun _ _ => Nat.zero_le _)
    (fun p hp _ => (ht p hp).one_le)

private lemma mass_dvd_choose {r : ℕ} (hr : 1 ≤ r) :
    mass (pool r) ∣ (3*r+1).choose (r+1) := by
  refine Finset.prod_primes_dvd _ (fun p h => (pool_prime r p h).prime) ?_
  intro p h
  obtain ⟨hp, hn, hs⟩ := (test_iff hr).mp h
  have e := digit (m := 3*r+1) hp hn
  rw [Nat.choose_eq_zero_of_lt hs] at e
  exact Nat.modEq_zero_iff_dvd.mp e

private def bad (s : Finset ℕ) (N : ℕ) := s.filter fun p => p ∣ N
private def good (s : Finset ℕ) (N : ℕ) := s.filter fun p => ¬ p ∣ N

private lemma partition_mass (s : Finset ℕ) (N : ℕ) :
    mass (good s N) * mass (bad s N) = mass s := by
  rw [mul_comm]
  exact prod_filter_mul_prod_filter_not s (fun p => p ∣ N) (fun p => p)

private lemma gcd_mass {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (N : ℕ) :
    Nat.gcd (mass s) N = mass (bad s N) := by
  have hgood : Nat.Coprime (mass (good s N)) N := by
    refine Nat.coprime_prod_left_iff.mpr ?_
    intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    exact (hs p h).coprime_iff_not_dvd.mpr h'
  have hbad : mass (bad s N) ∣ N :=
    Finset.prod_primes_dvd _ (fun p hp => (hs p (mem_filter.mp hp).1).prime)
      (fun _ hp => (mem_filter.mp hp).2)
  rw [← partition_mass s N]
  exact Nat.gcd_mul_of_coprime_of_dvd hgood hbad

private lemma split_gcd {r : ℕ} (_hr : 1 ≤ r) (N : ℕ) :
    Nat.gcd (mass (pool r)) N =
      Nat.gcd (mass (lower r)) N * Nat.gcd (mass (upper r)) N := by
  have hl : ∀ p ∈ lower r, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hu : ∀ p ∈ upper r, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hd : Disjoint (bad (lower r) N) (bad (upper r) N) := by
    refine disjoint_left.mpr ?_
    intro p h k
    simp only [bad, lower, upper, mem_filter, mem_Ioc] at h k
    omega
  rw [gcd_mass (pool_prime r), gcd_mass hl, gcd_mass hu]
  unfold mass bad pool
  rw [filter_union]
  exact prod_union hd

-- Exact pointwise criterion, including maximality among all witnesses.
private lemma criterion {r l : ℕ} (hr : 1 ≤ r) (hl : 0 < l) :
    (∃ S : Finset ℕ, 2^(r+1) ≤ mass S ∧
      ∀ p ∈ S, Nat.Prime p ∧ r+1 < p ∧ (3*r+1)%p < r+1 ∧
        ¬ p ∣ ∑ i ∈ range ((3*r+1)%p+1), (((3*r+1)%p).choose i)^l) ↔
    2^(r+1) * Nat.gcd (mass (pool r)) (prefixSum r l) ≤ mass (pool r) := by
  let G := good (pool r) (prefixSum r l)
  have hg : ∀ p ∈ G, Nat.Prime p :=
    fun p h => pool_prime r p (mem_filter.mp h).1
  have hit (p : ℕ) : p ∈ G ↔ Nat.Prime p ∧ r+1 < p ∧ (3*r+1)%p < r+1 ∧
      ¬ p ∣ ∑ i ∈ range ((3*r+1)%p+1), (((3*r+1)%p).choose i)^l := by
    have h₁ : p ∈ G ↔ p ∈ pool r ∧ ¬ p ∣ prefixSum r l := by
      unfold G good
      exact Finset.mem_filter
    rw [h₁, test_iff hr]
    unfold prefixSum
    constructor
    · rintro ⟨⟨hp, hn, hs⟩, h⟩
      exact ⟨hp, hn, hs, fun d =>
        h (((prefix_mod hl hp hn hs).dvd_iff (dvd_refl p)).mpr d)⟩
    · rintro ⟨hp, hn, hs, h⟩
      exact ⟨⟨hp, hn, hs⟩, fun d =>
        h (((prefix_mod hl hp hn hs).dvd_iff (dvd_refl p)).mp d)⟩
  have hp : 0 < mass (bad (pool r) (prefixSum r l)) :=
    mass_pos fun p h => pool_prime r p (mem_filter.mp h).1
  rw [gcd_mass (pool_prime r), ← partition_mass (pool r) (prefixSum r l)]
  constructor
  · rintro ⟨S, hS, h⟩
    have sub : S ⊆ G := fun p h' => (hit p).mpr (h p h')
    exact Nat.mul_le_mul_right _ (hS.trans (mass_mono sub hg))
  · intro h
    exact ⟨G, Nat.le_of_mul_le_mul_right h hp, fun p h' => (hit p).mp h'⟩

/- Cover the prime powers by counting carries. The same count gives
   an elementary bound on the least common multiple. -/

private lemma lcm_step {u h : ℕ} (h₁ : h ≤ u) (h₂ : u ≤ 2*h) :
    Nat.lcmUpto u ∣ Nat.lcmUpto h * u.choose h := by
  apply (Nat.factorization_le_iff_dvd (Nat.lcmUpto_ne_zero u)
    (mul_ne_zero (Nat.lcmUpto_ne_zero h) (Nat.choose_pos h₁).ne')).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero h) (Nat.choose_pos h₁).ne',
      Finsupp.add_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp,
      Nat.factorization_choose hp h₁ (show p.log u < p.log u + 1 by omega)]
    have inc : Ioc (p.log h) (p.log u) ⊆
        (Ico 1 (p.log u + 1)).filter
          (fun i => p^i ≤ h % p^i + (u-h) % p^i) := by
      intro i hi
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
      have hq := Nat.lt_pow_of_log_lt hp.one_lt ha
      have hu : u ≠ 0 := by
        intro hz
        rw [show h = u by omega] at ha
        omega
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (show u-h < p^i by omega)]
      have := Nat.pow_le_of_le_log hu hb
      omega
    have := card_le_card inc
    rw [Nat.card_Ioc] at this
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private lemma lcm_bound (u : ℕ) : Nat.lcmUpto u ≤ 4^u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hu : u ≤ 1
    · interval_cases u <;> norm_num [Nat.lcmUpto,
        Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), show Icc (1 : ℕ) 1 = {1} by simp]
    let h := (u+1)/2
    have ha : h ≤ u := by dsimp [h]; omega
    have hb : u ≤ 2*h := by dsimp [h]; omega
    have hc : u.choose h ≤ 4^(u-h) := by
      rcases show u = 2*(u/2) ∨ u = 2*(u/2)+1 by omega with he | ho
      · calc
          _ ≤ 2^u := Nat.choose_le_two_pow _ _
          _ = 4^(u-h) := by
            rw [show (4 : ℕ) = 2^2 by rfl, ← pow_mul]
            congr 1
            dsimp [h]
            omega
      · have heq : h = u/2+1 := by dsimp [h]; omega
        have heq' : u-h = u/2 := by omega
        rw [heq', heq]
        calc
          _ = (2*(u/2)+1).choose (u/2+1) :=
            congrArg (fun n : ℕ => n.choose (u/2+1)) ho
          _ = (2*(u/2)+1).choose (u/2) := Nat.choose_symm_half _
          _ ≤ _ := Nat.choose_middle_le_pow _
    calc
      _ ≤ Nat.lcmUpto h * u.choose h :=
        Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos h) (Nat.choose_pos ha)) (lcm_step ha hb)
      _ ≤ 4^h * 4^(u-h) := Nat.mul_le_mul (ih h (by dsimp [h]; omega)) hc
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le ha]

-- Above m/4, a carry occurs only in one of the two designated intervals.
private lemma large_carry {r q : ℕ} (hr : 1 ≤ r) (hq : (3*r+1)/4 < q)
    (hc : q ≤ (r+1)%q + (2*r)%q) :
    (r+1 < q ∧ q ≤ (3*r+1)/2) ∨ (2*r < q ∧ q ≤ 3*r+1) := by
  by_cases h : q ≤ r
  · rw [Nat.mod_eq_sub_mod (show q ≤ r+1 by omega),
      Nat.mod_eq_of_lt (show r+1-q < q by omega),
      Nat.mod_eq_sub_mod (show q ≤ 2*r by omega),
      Nat.mod_eq_sub_mod (show q ≤ 2*r-q by omega),
      Nat.mod_eq_of_lt (show 2*r-q-q < q by omega)] at hc
    omega
  by_cases he : q = r+1
  · rw [← he, Nat.mod_self] at hc
    have := Nat.mod_lt (2*r) (show 0 < q by omega)
    omega
  rw [Nat.mod_eq_of_lt (show r+1 < q by omega)] at hc
  by_cases ht : q ≤ 2*r
  · rw [Nat.mod_eq_sub_mod ht, Nat.mod_eq_of_lt (show 2*r-q < q by omega)] at hc
    omega
  · rw [Nat.mod_eq_of_lt (show 2*r < q by omega)] at hc
    omega

private def extra (r : ℕ) :=
  mass (pool r) * 2 * primorial (Nat.sqrt (3*r+1))

private lemma extra_pos (r : ℕ) : 0 < extra r :=
  mul_pos (mul_pos (mass_pos (pool_prime r)) (by decide)) (primorial_pos _)

private lemma log_gap {r p d : ℕ} (hp : p.Prime) (hd : 3 ≤ p^d) :
    p.log (3*r+1) ≤ p.log (r+1) + d := by
  have h := Nat.lt_pow_succ_log_self hp.one_lt (r+1)
  have h' : 3*r+1 < p^(p.log (r+1) + d + 1) := by
    rw [show p.log (r+1) + d + 1 = (p.log (r+1)).succ + d by omega, pow_add]
    exact lt_of_lt_of_le (show 3*r+1 < (r+1)*3 by omega) (Nat.mul_le_mul h.le hd)
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) h')

private lemma extra_covers {r p i : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hi : 1 ≤ i)
    (hi' : i ≤ p.log (3*r+1))
    (hc : (r+1 < p^i ∧ p^i ≤ (3*r+1)/2) ∨ (2*r < p^i ∧ p^i ≤ 3*r+1)) :
    i ≤ p.log (r+1) + (extra r).factorization p := by
  by_cases h : i = 1
  · subst i
    simp only [pow_one] at hc
    have hm : p ∈ pool r := pool_mem.mpr ⟨hp,hc⟩
    have hd : p ∣ mass (pool r) := Finset.dvd_prod_of_mem (fun x : ℕ => x) hm
    have hd' : p ∣ extra r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd 2) _
    have := hp.factorization_pos_of_dvd (extra_pos r).ne' hd'
    omega
  have hs : p ≤ Nat.sqrt (3*r+1) := by
    apply Nat.le_sqrt'.mpr
    exact (Nat.pow_le_pow_right hp.pos (show 2 ≤ i by omega)).trans
      (Nat.pow_le_of_le_log (by omega) hi')
  have hq := hp.factorization_pos_of_dvd (primorial_ne_zero _) (hp.dvd_primorial_iff.mpr hs)
  have ht := (mass_pos (pool_prime r)).ne'
  rw [extra, Nat.factorization_mul (mul_ne_zero ht (by decide : (2 : ℕ) ≠ 0))
    (primorial_ne_zero _), Finsupp.add_apply,
    Nat.factorization_mul ht (by decide : (2 : ℕ) ≠ 0), Finsupp.add_apply]
  by_cases he : p = 2
  · have hb := hp.factorization_pos_of_dvd (by decide : (2 : ℕ) ≠ 0)
      (show p ∣ 2 by simp [he])
    have := log_gap (r := r) (d := 2) hp (by rw [he]; decide)
    omega
  · have ht' := hp.two_le
    have := log_gap (r := r) (d := 1) hp (by rw [pow_one]; omega)
    omega

private lemma cover {r : ℕ} (hr : 1 ≤ r) :
    (3*r+1).choose (r+1) ∣ Nat.lcmUpto ((3*r+1)/4) * extra r := by
  have hk : r+1 ≤ 3*r+1 := by omega
  apply (Nat.factorization_le_iff_dvd (Nat.choose_pos hk).ne'
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (extra_pos r).ne')).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (extra_pos r).ne',
      Finsupp.add_apply, Nat.factorization_lcmUpto _ hp,
      Nat.factorization_choose hp hk (Nat.lt_succ_self _),
      show 3*r+1-(r+1) = 2*r by omega]
    let A := Ioc 0 (p.log ((3*r+1)/4))
    let B := Ioc (p.log (r+1)) (p.log (r+1) + (extra r).factorization p)
    have hcard : A.card + B.card ≤ p.log ((3*r+1)/4) + (extra r).factorization p := by
      simp only [A, B, Nat.card_Ioc]
      omega
    refine le_trans ?_ ((card_union_le A B).trans hcard)
    apply card_le_card
    intro i hi
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    obtain ⟨ha, hb⟩ := mem_Ico.mp hi
    by_cases he : i ≤ p.log ((3*r+1)/4)
    · exact mem_union.mpr (.inl (mem_Ioc.mpr ⟨ha,he⟩))
    have hit := large_carry hr (Nat.lt_pow_of_log_lt hp.one_lt (lt_of_not_ge he)) hc
    exact mem_union.mpr (.inr (mem_Ioc.mpr
      ⟨Nat.log_lt_of_lt_pow (by omega) (show r+1 < p^i by omega),
        extra_covers hr hp ha (by omega) hit⟩))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/- The weighted binomial mode gives a lower bound without real logarithms. -/

private def term (r i : ℕ) := (3*r).choose i * 2^(3*r-i)

private lemma ratio {r i : ℕ} (hi : i < 3*r) :
    term r (i+1) * (2*(i+1)) = term r i * (3*r-i) := by
  unfold term
  calc
    _ = (3*r).choose (i+1) * (i+1) * (2^(3*r-(i+1)) * 2) := by ring
    _ = _ := by
      rw [Nat.choose_succ_right_eq, ← pow_succ, show 3*r-(i+1)+1 = 3*r-i by omega]
      ring

private lemma mode (r i : ℕ) (hi : i ≤ 3*r) : term r i ≤ term r r := by
  rcases le_total i r with h | h
  · refine Nat.decreasingInduction (motive := fun j _ => term r j ≤ term r r) ?_ le_rfl h
    intro j hj ih
    refine le_trans ?_ ih
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*(j+1) by omega)
    rw [ratio (by omega : j < 3*r)]
    exact Nat.mul_le_mul_left _ (by omega)
  · revert hi
    induction i, h using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hj ih =>
      intro hj'
      refine le_trans ?_ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*(j+1) by omega)
      rw [ratio (by omega : j < 3*r)]
      exact Nat.mul_le_mul_left _ (by omega)

private lemma binomial_mode (r : ℕ) :
    27^r ≤ ((3*r+1) * (3*r+1).choose (r+1)) * 2^(2*r) := by
  calc
    27^r = (1+2 : ℕ)^(3*r) := by rw [pow_mul]; rfl
    _ = ∑ i ∈ range (3*r+1), term r i := by
      rw [add_pow]
      refine sum_congr rfl fun i _ => ?_
      simp only [one_pow, one_mul, Nat.cast_id, term]
      exact mul_comm _ _
    _ ≤ ∑ _i ∈ range (3*r+1), term r r := by
      exact sum_le_sum fun i h => mode r i (by have := mem_range.mp h; omega)
    _ = (3*r+1) * ((3*r).choose r * 2^(2*r)) := by
      rw [sum_const, card_range, smul_eq_mul, term, show 3*r-r = 2*r by omega]
    _ ≤ _ := by
      rw [← mul_assoc, Nat.choose_succ_succ']
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

private lemma binomial_bits (r : ℕ) :
    2^(11*r/4) ≤ (3*r+1) * (3*r+1).choose (r+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2 : ℕ)^(2*r) by positivity)
  refine le_trans ?_ (binomial_mode r)
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    _ = 2^((11*r/4 + 2*r)*4) := by rw [← pow_add, ← pow_mul]
    _ ≤ 2^(19*r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^19)^r := pow_mul _ _ _
    _ ≤ (27^4)^r := Nat.pow_le_pow_left (by decide) _
    _ = (27^r)^4 := by rw [← pow_mul, ← pow_mul, mul_comm 4 r]

private lemma size_upper {r : ℕ} (hr : 1 ≤ r) :
    (3*r+1).choose (r+1) ≤
      2^(2*((3*r+1)/4) + 2*Nat.sqrt (3*r+1) + 1) * mass (pool r) := by
  have hl := lcm_bound ((3*r+1)/4)
  have hq := primorial_le_four_pow (Nat.sqrt (3*r+1))
  calc
    _ ≤ Nat.lcmUpto ((3*r+1)/4) * extra r :=
      Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos _) (extra_pos r)) (cover hr)
    _ ≤ 4^((3*r+1)/4) * (mass (pool r) * 2 * 4^(Nat.sqrt (3*r+1))) :=
      Nat.mul_le_mul hl (Nat.mul_le_mul_left _ hq)
    _ = _ := by
      have pow_four : ∀ n : ℕ, (4 : ℕ)^n = 2^(2*n) := by
        intro n
        rw [show (4 : ℕ) = 2^2 by rfl, ← pow_mul]
      rw [pow_four, pow_four]
      rw [pow_add (2 : ℕ) (2*((3*r+1)/4) + 2*Nat.sqrt (3*r+1)) 1,
        pow_add (2 : ℕ) (2*((3*r+1)/4)) (2*Nat.sqrt (3*r+1)), pow_one]
      ring

private lemma cube_growth (t : ℕ) (ht : 40 ≤ t) :
    4 * (120*(t+1))^3 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ (2 : ℕ) t]
    have h : 5*(120*(t+1+1)) ≤ 6*(120*(t+1)) := by omega
    have he := Nat.pow_le_pow_left h 3
    rw [mul_pow (5 : ℕ), mul_pow (6 : ℕ)] at he
    linarith only [he, ih, show 0 ≤ (120*(t+1))^3 by exact Nat.zero_le _]

private lemma poly_bits {r : ℕ} (hr : 1600 ≤ r) :
    4 * (3*r+1)^3 ≤ 2^(r/40) := by
  refine le_trans ?_ (cube_growth (r/40) (by omega))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private lemma root_bits {r : ℕ} (hr : 1600 ≤ r) :
    20 * Nat.sqrt (3*r+1) ≤ r := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have h := Nat.sqrt_le' (3*r+1)
  nlinarith [Nat.mul_le_mul_right r hr]

-- The maximum retains the full unfiltered estimate, even on the finite blocks.
private def demand (r : ℕ) :=
  2^(r+1) * max ((3*r+1)^6) ((3*r+1)^2 * 2^(r/8))

private lemma demand_large {r : ℕ} (hr : 1600 ≤ r) :
    demand r = 2^(r+1) * ((3*r+1)^2 * 2^(r/8)) := by
  unfold demand
  have h : (3*r+1)^2 ≤ 2^(r/40) := by
    refine le_trans ?_ (poly_bits hr)
    exact (Nat.pow_le_pow_right (by omega : 0 < 3*r+1) (by decide : 2 ≤ 3)).trans
      (by omega)
  apply congrArg (fun a : ℕ => 2^(r+1)*a)
  apply max_eq_right
  calc
    _ = (3*r+1)^2 * ((3*r+1)^2)^2 := by ring
    _ ≤ (3*r+1)^2 * (2^(r/40))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

private lemma large_bound {r : ℕ} (hr : 1600 ≤ r) (he : Even r) :
    demand r ≤ mass (pool r) := by
  let e := 2*((3*r+1)/4) + 2*Nat.sqrt (3*r+1)
  have eb : r/40 + e + r + r/8 ≤ 11*r/4 := by
    have := root_bits hr
    obtain ⟨s,hs⟩ := he
    dsimp [e]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (3*r+1) * 2^(e+1) by positivity)
  calc
    _ = (4 * (3*r+1)^3) * 2^(e+r+r/8) := by
      rw [demand_large hr, pow_succ (2 : ℕ) e, pow_succ (2 : ℕ) r,
        pow_add (2 : ℕ) (e+r) (r/8), pow_add (2 : ℕ) e r]
      ring
    _ ≤ 2^(r/40) * 2^(e+r+r/8) := Nat.mul_le_mul_right _ (poly_bits hr)
    _ ≤ 2^(11*r/4) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := (binomial_bits r).trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (size_upper (by omega : 1 ≤ r)))

/- A block certificate is an increasing list of primes in the intersection
   of the candidate sets of the block. A gcd with 70! certifies primality
   below 4900 without a separate primality search for each entry. -/

private lemma small_prime {p : ℕ} (ha : 2 ≤ p) (hb : p < 4900)
    (hc : Nat.gcd p (Nat.factorial 70) = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨ha, ?_⟩
  intro d hd hs hdv
  have h : Nat.sqrt p < 70 := Nat.sqrt_lt.mpr hb
  have he := Nat.eq_one_of_dvd_coprimes (show Nat.Coprime p (Nat.factorial 70) from hc)
    hdv (Nat.dvd_factorial (by omega) (by omega))
  omega

private def chain (a b : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | z, p :: ps =>
    decide (z < p ∧ 2 ≤ p ∧ p < 4900 ∧ Nat.gcd p (Nat.factorial 70) = 1 ∧
      ((b+1 < p ∧ p ≤ (3*a+1)/2) ∨ (2*b < p ∧ p ≤ 3*a+1))) && chain a b p ps

private lemma chain_sound {a b r : ℕ} (ha : a ≤ r) (hb : r ≤ b)
    (xs : List ℕ) (z : ℕ) (hc : chain a b z xs = true) :
    (∀ p ∈ xs.toFinset, z < p ∧ p ∈ pool r) ∧ xs.prod = mass xs.toFinset := by
  induction xs generalizing z with
  | nil => simp [mass]
  | cons p ps ih =>
    simp only [chain, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
    obtain ⟨⟨hz, hp, hp', hg, hint⟩, ht⟩ := hc
    obtain ⟨hm, he⟩ := ih p ht
    have hn : p ∉ ps.toFinset := fun h => (lt_irrefl p) (hm p h).1
    rw [List.toFinset_cons]
    constructor
    · intro q hq
      rcases mem_insert.mp hq with h | h
      · subst q
        exact ⟨hz, pool_mem.mpr ⟨small_prime hp hp' hg, by omega⟩⟩
      · exact ⟨hz.trans (hm q h).1, (hm q h).2⟩
    · rw [List.prod_cons, he]
      unfold mass
      rw [prod_insert hn]

private lemma demand_mono {a b : ℕ} (h : a ≤ b) : demand a ≤ demand b := by
  unfold demand
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply max_le_max
    · exact Nat.pow_le_pow_left (by omega) _
    · exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by decide) (by omega))

private lemma block (a b : ℕ) (xs : List ℕ)
    (hc : chain a b 0 xs = true ∧ demand b ≤ xs.prod) :
    ∀ r : ℕ, a ≤ r → r ≤ b → demand r ≤ mass (pool r) := by
  intro r ha hb
  obtain ⟨hm,he⟩ := chain_sound ha hb xs 0 hc.1
  refine (demand_mono hb).trans (hc.2.trans ?_)
  rw [he]
  exact mass_mono (fun p h => (hm p h).2) (pool_prime r)

private lemma block124 : ∀ r : ℕ, 124 ≤ r → r ≤ 138 → demand r ≤ mass (pool r) :=
  block 124 138
    [149,151,157,163,167,173,179,181,277,281,283,293,307,
     311,313,317,331,337,347,349,353,359,367,373] (by decide +kernel)

private lemma block140 : ∀ r : ℕ, 140 ≤ r → r ≤ 158 → demand r ≤ mass (pool r) :=
  block 140 158
    [163,167,173,179,181,191,193,197,199,317,331,337,347,
     349,353,359,367,373,379,383,389,397,401,409,419,421] (by decide +kernel)

private lemma block160 : ∀ r : ℕ, 160 ≤ r → r ≤ 186 → demand r ≤ mass (pool r) :=
  block 160 186
    [191,193,197,199,211,223,227,229,233,239,373,379,383,
     389,397,401,409,419,421,431,433,439,443,449,457,461,
     463,467,479] (by decide +kernel)

private lemma block188 : ∀ r : ℕ, 188 ≤ r → r ≤ 216 → demand r ≤ mass (pool r) :=
  block 188 216
    [223,227,229,233,239,241,251,257,263,269,271,277,281,
     433,439,443,449,457,461,463,467,479,487,491,499,503,
     509,521,523,541,547,557,563] (by decide +kernel)

private lemma block218 : ∀ r : ℕ, 218 ≤ r → r ≤ 250 → demand r ≤ mass (pool r) :=
  block 218 250
    [257,263,269,271,277,281,283,293,307,311,313,317,503,
     509,521,523,541,547,557,563,569,571,577,587,593,599,
     601,607,613,617,619,631,641,643,647,653] (by decide +kernel)

private lemma block252 : ∀ r : ℕ, 252 ≤ r → r ≤ 294 → demand r ≤ mass (pool r) :=
  block 252 294
    [307,311,313,317,331,337,347,349,353,359,367,373,593,
     599,601,607,613,617,619,631,641,643,647,653,659,661,
     673,677,683,691,701,709,719,727,733,739,743,751,757] (by decide +kernel)

private lemma block296 : ∀ r : ℕ, 296 ≤ r → r ≤ 350 → demand r ≤ mass (pool r) :=
  block 296 350
    [353,359,367,373,379,383,389,397,401,409,419,421,431,
     433,439,443,701,709,719,727,733,739,743,751,757,761,
     769,773,787,797,809,811,821,823,827,829,839,853,857,
     859,863,877,881,883,887] (by decide +kernel)

private lemma block352 : ∀ r : ℕ, 352 ≤ r → r ≤ 414 → demand r ≤ mass (pool r) :=
  block 352 414
    [419,421,431,433,439,443,449,457,461,463,467,479,487,
     491,499,503,509,521,523,829,839,853,857,859,863,877,
     881,883,887,907,911,919,929,937,941,947,953,967,971,
     977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051] (by decide +kernel)

private lemma block416 : ∀ r : ℕ, 416 ≤ r → r ≤ 490 → demand r ≤ mass (pool r) :=
  block 416 490
    [499,503,509,521,523,541,547,557,563,569,571,577,587,
     593,599,601,607,613,617,619,983,991,997,1009,1013,1019,
     1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,
     1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,
     1213,1217,1223,1229,1231,1237,1249] (by decide +kernel)

private lemma block492 : ∀ r : ℕ, 492 ≤ r → r ≤ 574 → demand r ≤ mass (pool r) :=
  block 492 574
    [577,587,593,599,601,607,613,617,619,631,641,643,647,
     653,659,661,673,677,683,691,701,709,719,727,733,1151,
     1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,
     1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,
     1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,
     1451,1453,1459,1471] (by decide +kernel)

private lemma block576 : ∀ r : ℕ, 576 ≤ r → r ≤ 680 → demand r ≤ mass (pool r) :=
  block 576 680
    [683,691,701,709,719,727,733,739,743,751,757,761,769,
     773,787,797,809,811,821,823,827,829,839,853,857,859,
     863,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,
     1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,
     1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,
     1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,
     1723] (by decide +kernel)

private lemma block682 : ∀ r : ℕ, 682 ≤ r → r ≤ 804 → demand r ≤ mass (pool r) :=
  block 682 804
    [809,811,821,823,827,829,839,853,857,859,863,877,881,
     883,887,907,911,919,929,937,941,947,953,967,971,977,
     983,991,997,1009,1013,1019,1021,1609,1613,1619,1621,1627,1637,
     1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,
     1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,
     1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,
     1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039] (by decide +kernel)

private lemma block806 : ∀ r : ℕ, 806 ≤ r → r ≤ 952 → demand r ≤ mass (pool r) :=
  block 806 952
    [967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,
     1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,
     1129,1151,1153,1163,1171,1181,1187,1193,1201,1907,1913,1931,1933,
     1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,
     2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,
     2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,
     2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,
     2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417] (by decide +kernel)

private lemma block954 : ∀ r : ℕ, 954 ≤ r → r ≤ 1132 → demand r ≤ mass (pool r) :=
  block 954 1132
    [1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,
     1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,
     1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,2267,2269,
     2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,
     2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,
     2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,
     2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,
     2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,
     2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,
     2861] (by decide +kernel)

private lemma block1134 : ∀ r : ℕ, 1134 ≤ r → r ≤ 1342 → demand r ≤ mass (pool r) :=
  block 1134 1342
    [1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,
     1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,
     1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,
     1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,2687,2689,2693,
     2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,
     2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,
     2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,
     3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,
     3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,
     3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,
     3343,3347,3359,3361,3371,3373,3389,3391] (by decide +kernel)

private lemma block1344 : ∀ r : ℕ, 1344 ≤ r → r ≤ 1598 → demand r ≤ mass (pool r) :=
  block 1344 1598
    [1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,
     1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,
     1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,
     1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,
     2003,2011,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,
     3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,
     3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,
     3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,
     3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,
     3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,
     3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,
     3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,
     4019,4021,4027] (by decide +kernel)

private lemma finite_bound {r : ℕ} (hr : 124 ≤ r) (he : Even r) (hu : r < 1600) :
    demand r ≤ mass (pool r) := by
  obtain ⟨k,hk⟩ := he
  by_cases h138 : r ≤ 138
  · exact block124 r (by omega) h138
  by_cases h158 : r ≤ 158
  · exact block140 r (by omega) h158
  by_cases h186 : r ≤ 186
  · exact block160 r (by omega) h186
  by_cases h216 : r ≤ 216
  · exact block188 r (by omega) h216
  by_cases h250 : r ≤ 250
  · exact block218 r (by omega) h250
  by_cases h294 : r ≤ 294
  · exact block252 r (by omega) h294
  by_cases h350 : r ≤ 350
  · exact block296 r (by omega) h350
  by_cases h414 : r ≤ 414
  · exact block352 r (by omega) h414
  by_cases h490 : r ≤ 490
  · exact block416 r (by omega) h490
  by_cases h574 : r ≤ 574
  · exact block492 r (by omega) h574
  by_cases h680 : r ≤ 680
  · exact block576 r (by omega) h680
  by_cases h804 : r ≤ 804
  · exact block682 r (by omega) h804
  by_cases h952 : r ≤ 952
  · exact block806 r (by omega) h952
  by_cases h1132 : r ≤ 1132
  · exact block954 r (by omega) h1132
  by_cases h1342 : r ≤ 1342
  · exact block1134 r (by omega) h1342
  exact block1344 r (by omega) (by omega)

private lemma pool_bounds {r : ℕ} (hr : 124 ≤ r) (he : Even r) :
    demand r ≤ mass (pool r) ∧ mass (pool r) ∣ (3*r+1).choose (r+1) := by
  refine ⟨?_, mass_dvd_choose (by omega)⟩
  rcases lt_or_ge r 1600 with h | h
  · exact finite_bound hr he h
  · exact large_bound h he

-- This also gives the original sufficient threshold m² 2^(r/8) for the gcd.
private lemma available {r : ℕ} (hr : 124 ≤ r) (he : Even r) :
    2^(r+1+r/8) * (3*r+1)^2 ≤ mass (pool r) ∧
    2^(r+1) * (3*r+1)^6 ≤ mass (pool r) := by
  have h := (pool_bounds hr he).1
  unfold demand at h
  constructor
  · rw [pow_add (2 : ℕ) (r+1) (r/8), mul_assoc, mul_comm (2^(r/8))]
    exact (Nat.mul_le_mul_left _ (le_max_right _ _)).trans h
  · exact (Nat.mul_le_mul_left _ (le_max_left _ _)).trans h

private lemma budget {r : ℕ} (hr : 124 ≤ r) (he : Even r) :
    2^(r+1) * (max ((3*r+1)^3) ((3*r+1)*2^(r/16)))^2 ≤ mass (pool r) := by
  obtain ⟨h₁,h₂⟩ := available hr he
  rcases le_total ((3*r+1)^3) ((3*r+1)*2^(r/16)) with h | h
  · rw [max_eq_right h, mul_pow, ← pow_mul]
    calc
      _ ≤ 2^(r+1) * ((3*r+1)^2 * 2^(r/8)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = 2^(r+1+r/8) * (3*r+1)^2 := by rw [pow_add (2 : ℕ) (r+1) (r/8)]; ring
      _ ≤ _ := h₁
  · rw [max_eq_left h, ← pow_mul]
    exact h₂

end

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R3.H3 := by
  intro h₁ h₂ r l hr he hl ho hu
  have hr' : 1 ≤ r := by omega
  apply (criterion (r := r) (l := l) hr' (by omega)).mpr
  rw [split_gcd hr']
  have h := budget hr he
  rw [sq (max _ _)] at h
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (h₁ r l hr he hl ho hu) (h₂ r l hr he hl ho hu))).trans h

end OMA.R_arxiv_2604_14639_R3_H3_R1
