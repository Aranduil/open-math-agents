import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2

-- Reduction Erdos1209.erdos_1209.parts.iii.d.R2.H2.R2 of step Erdos1209.erdos_1209.parts.iii.d.R2.H2
-- Credit: @MonMothma1ABY

/-!
Consider the shifts 1 and 2 at the same odd prime index k. Put x = 2^k.
Repeated prime factors at both shifts force two base-two Wieferich primes.
Their orders of 4 are x and a divisor d > 1 of x - 1. A congruence on k
excludes small prime factors and small complementary factors. At shift 2
the prime square already divides 2^d + 1.

The open conditions concern only simultaneous occurrences. H1 handles
d = x - 1 on one progression. H2 supplies a prime index avoiding the
proper divisors in any refinement through 1 of that progression.
-/

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2

/-- On one progression of prime exponents the two consecutive orders do not
both occur for base-two Wieferich primes in the indicated size intervals.
The same parameter may enlarge the modulus and narrow the intervals. -/
def H1 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ k r p : ℕ, k.Prime → k ≡ 1 [MOD A] →
    r.Prime → p.Prime → r ^ 2 ∣ 2 ^ (r - 1) - 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    let x := 2 ^ k
    orderOf (4 : ZMod r) = x → orderOf (4 : ZMod p) = x - 1 →
    orderOf (2 : ZMod p) = 2 * (x - 1) →
    A * x + 1 < r → A * (x - 1) + 1 < p →
    r ^ 2 * (A * x + 1) < 2 ^ x + 1 →
    3 * p ^ 2 * (A * k + 1) < 2 ^ (x - 1) + 1 → False

/-- For one fixed scale, every progression through one contains a prime
exponent avoiding the proper-divisor pairs. Both the divisor and its
complement have to exceed the linear threshold to count. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ m : ℕ, 0 < m → ∃ k : ℕ, k.Prime ∧ k ≡ 1 [MOD m] ∧
    ∀ r p : ℕ, r.Prime → p.Prime → r ^ 2 ∣ 2 ^ (r - 1) - 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    let x := 2 ^ k
    let d := orderOf (4 : ZMod p)
    orderOf (4 : ZMod r) = x → orderOf (2 : ZMod p) = 2 * d →
    orderOf (2 : ZMod d) = k → d ∣ x - 1 →
    A * k + 1 < d → d * (A * k + 1) < x - 1 →
    A * x + 1 < r → r ^ 2 * (A * x + 1) < 2 ^ x + 1 →
    3 * p ^ 2 * (A * k + 1) < 2 ^ d + 1 → False

/-- At positive levels the odd factor at shift two has exponent one less than a power of two. -/
lemma split_shift (k : ℕ) :
    2 + 2 ^ (2 ^ k) = 2 * (2 ^ (2 ^ k - 1) + 1 : ℕ) := by
  have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  calc
    _ = 2 + 2 ^ ((2 ^ k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
    _ = _ := by rw [pow_succ]; ring

lemma odd_shift (k : ℕ) (hk : 0 < k) : Odd (2 ^ k - 1 : ℕ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have : 0 < (2 : ℕ) ^ j := by positivity
  rw [pow_succ, Nat.odd_iff]
  omega

lemma sq_shift {k p : ℕ} (hk : 0 < k) (hp : p.Prime)
    (h : p ^ 2 ∣ 2 + 2 ^ (2 ^ k)) :
    p ≠ 2 ∧ p ^ 2 ∣ 2 ^ (2 ^ k - 1) + 1 := by
  rw [split_shift] at h
  have ht : p ≠ 2 := by
    rintro rfl
    have ho := odd_shift k hk
    have hm : 2 ∣ (2 : ℕ) ^ (2 ^ k - 1) :=
      dvd_pow_self _ (by have := Nat.odd_iff.mp ho; omega)
    omega
  exact ⟨ht, ((hp.coprime_iff_not_dvd.mpr
    (mt ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp) (Ne.symm ht))).pow_left 2).dvd_of_dvd_mul_left h⟩

lemma plus_cast {r m : ℕ} (h : r ∣ 2 ^ m + 1) :
    (2 : ZMod r) ^ m = -1 := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
    (ZMod.natCast_eq_zero_iff _ _).mpr h

lemma order_dvd_mersenne (r a : ℕ) :
    orderOf (2 : ZMod r) ∣ a ↔ r ∣ 2 ^ a - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow a 2 (by decide)),
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, eq_comm]

/-- If p divided the exponent as well, commuting the two powers would give 1 = -1 modulo p. -/
lemma exp_coprime {k p : ℕ} (hk : Odd k) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ∣ 2 ^ (2 ^ k - 1) + 1) : p.Coprime (2 ^ k - 1) := by
  refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
  have hu := orderOf_dvd_iff_pow_eq_one.mp ((order_dvd_mersenne p k).mpr hd)
  have hx : (1 : ZMod p) = -1 := by
    calc
      _ = ((2 : ZMod p) ^ k) ^ (2 ^ k - 1) := by rw [hu, one_pow]
      _ = ((2 : ZMod p) ^ (2 ^ k - 1)) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ = -1 := by rw [plus_cast h, hk.neg_one_pow]
  have h2 : (↑(2 : ℕ) : ZMod p) = 0 := by
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using eq_neg_iff_add_eq_zero.mp hx
  exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp h2)).symm

/-- Euler gives a multiple p * (p - 1) of the order modulo p squared.
Coprimality with the exponent removes the factor p. -/
lemma exceptional {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : p.Coprime m) (h : p ^ 2 ∣ 2 ^ m + 1) :
    p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  have ht : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (mt ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp) (Ne.symm hp2))
  have ha : orderOf (2 : ZMod (p ^ 2)) ∣ m * 2 := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul, plus_cast h]
    norm_num
  have hb : orderOf (2 : ZMod (p ^ 2)) ∣ p * (p - 1) := by
    have he := Nat.ModEq.pow_totient (ht.pow_left 2).symm
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2), pow_one,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at he
    exact orderOf_dvd_iff_pow_eq_one.mpr he
  exact (order_dvd_mersenne _ _).mp
    (((hm.mul_right ht).of_dvd_right ha).symm.dvd_of_dvd_mul_left hb)

lemma order_ne_one {r : ℕ} (hr : r ≠ 1) :
    orderOf (2 : ZMod r) ≠ 1 := by
  intro he
  have hd := (order_dvd_mersenne r 1).mp (dvd_of_eq he)
  norm_num at hd
  exact hr hd

lemma fourth_factor {k p : ℕ} (hk0 : 0 < k) (hp : p.Prime)
    (hp3 : 3 < p) (he : p ∣ 2 ^ (2 ^ k - 1) + 1) :
    1 < orderOf (4 : ZMod p) ∧ orderOf (4 : ZMod p) ∣ 2 ^ k - 1 ∧
      orderOf (4 : ZMod p) ∣ p - 1 := by
  have hdv : orderOf (4 : ZMod p) ∣ 2 ^ k - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one, show (4 : ZMod p) = 2 ^ 2 by norm_num, ← pow_mul,
      mul_comm, pow_mul, plus_cast he]
    norm_num
  have hdp : 0 < orderOf (4 : ZMod p) :=
    Nat.pos_of_dvd_of_pos hdv (by have := Nat.odd_iff.mp (odd_shift k hk0); omega)
  have hd1 : orderOf (4 : ZMod p) ≠ 1 := by
    intro h1
    have heq : (4 : ZMod p) = 1 := by simpa only [h1, pow_one] using pow_orderOf_eq_one (4 : ZMod p)
    have h3 : (↑(3 : ℕ) : ZMod p) = 0 := by
      calc
        _ = (4 : ZMod p) - 1 := by norm_num
        _ = 0 := sub_eq_zero.mpr heq
    exact hp3.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h3))
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨by omega, hdv, ZMod.orderOf_dvd_card_sub_one ?_⟩
  rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]
  refine pow_ne_zero _ ?_
  intro hz
  have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
  exact hp3.not_ge (le_trans (Nat.le_of_dvd (by decide) h2) (by decide))

/-- A repeated factor at shift two gives a nontrivial order of 4 dividing the odd exponent. -/
lemma fourth_order {k p : ℕ} (hk : Odd k) (hp : p.Prime)
    (h : p ^ 2 ∣ 2 + 2 ^ (2 ^ k)) :
    p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧
      1 < orderOf (4 : ZMod p) ∧ orderOf (4 : ZMod p) ∣ 2 ^ k - 1 ∧
      orderOf (4 : ZMod p) ∣ p - 1 := by
  have hk0 : 0 < k := by have := Nat.odd_iff.mp hk; omega
  obtain ⟨ht, hd⟩ := sq_shift hk0 hp h
  have he := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd
  have hw := exceptional hp ht (exp_coprime hk hp ht he) hd
  have hp3 : 3 < p := by
    have : 3 ≤ p := hp.odd_iff.mp (hp.odd_of_ne_two ht)
    by_contra! hle
    obtain rfl : p = 3 := by omega
    norm_num at hw
  exact ⟨hw, fourth_factor hk0 hp hp3 he⟩

lemma period {k d : ℕ} (hk : k.Prime) (hd : 1 < d) (hm : d ∣ 2 ^ k - 1) :
    orderOf (2 : ZMod d) = k :=
  (hk.eq_one_or_self_of_dvd _ ((order_dvd_mersenne d k).mpr hm)).resolve_left
    (order_ne_one hd.ne')

lemma factor_level {k q : ℕ} (hk : k.Prime) (hq : q.Prime) (h : q ∣ 2 ^ k - 1) :
    k ∣ q - 1 := by
  have ho := period hk hq.one_lt h
  rw [← ho]
  have : Fact q.Prime := ⟨hq⟩
  apply ZMod.orderOf_dvd_card_sub_one
  intro h2
  have hu : (2 : ZMod q) ^ k = 1 := by rw [← ho, pow_orderOf_eq_one]
  rw [h2, zero_pow hk.ne_zero] at hu
  exact zero_ne_one hu

/-- Here q = j * k + 1. For j at most A the progression would make j + 1 a proper divisor. -/
lemma rough_factor {k q A : ℕ} (hk : k.Prime) (ha : k ≡ 1 [MOD (A + 1).factorial])
    (hq : q.Prime) (hd : q ∣ 2 ^ k - 1) : A * k + 1 < q := by
  obtain ⟨j, hj⟩ := factor_level hk hq hd
  have hq1 := hq.one_lt
  have hk1 := hk.one_lt
  have eq : q = j * k + 1 := by rw [mul_comm, ← hj]; omega
  have hj0 : 0 < j := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at eq
    omega
  have hjA : A < j := by
    by_contra! he
    have hh := (ha.mul_left j).add_right 1
    rw [mul_one, ← eq] at hh
    have hdiv := (hh.dvd_iff (Nat.dvd_factorial (Nat.succ_pos j)
      (Nat.succ_le_succ he))).mpr (dvd_refl _)
    have hv := (hq.dvd_iff_eq (by omega : j + 1 ≠ 1)).mp hdiv
    nlinarith
  rw [eq]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hjA hk.pos) _

/-- The same lower bound holds for every divisor other than one, including complementary divisors. -/
lemma rough_divisor {k d A : ℕ} (hk : k.Prime) (ha : k ≡ 1 [MOD (A + 1).factorial])
    (hd : d ≠ 1) (hm : d ∣ 2 ^ k - 1) : A * k + 1 < d := by
  have hpos : 0 < 2 ^ k - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hk.ne_zero)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd
  exact lt_of_lt_of_le (rough_factor hk ha hq (hqd.trans hm))
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hm hpos) hqd)

/-- At shift one the order of 4 is exactly the full power of two. -/
lemma ft_order {k r : ℕ} (hr : r.Prime) (hd : r ∣ 2 ^ (2 ^ k) + 1) :
    r ≠ 2 ∧ orderOf (4 : ZMod r) = 2 ^ k := by
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right
      (dvd_pow_self 2 (by positivity : (2:ℕ)^k ≠ 0))).mpr hd)
  have hne : (1 : ZMod r) ≠ -1 := by
    intro he
    have h2 : (↑(2 : ℕ) : ZMod r) = 0 := by
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using eq_neg_iff_add_eq_zero.mp he
    exact hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h2)).symm
  have h4 : (4 : ZMod r) = 2 ^ 2 := by norm_num
  have hdv : orderOf (4 : ZMod r) ∣ 2 ^ k := by
    rw [orderOf_dvd_iff_pow_eq_one, h4, ← pow_mul, mul_comm, pow_mul, plus_cast hd]
    norm_num
  obtain ⟨j, hj, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdv
  refine ⟨hr2, heq.trans (congrArg (fun a : ℕ => (2 : ℕ) ^ a) ?_)⟩
  by_contra h
  have hl : orderOf (2 : ZMod r) ∣ 2 ^ (j+1) := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_succ, mul_comm, pow_mul, ← h4, ← heq,
      pow_orderOf_eq_one]
  have := orderOf_dvd_iff_pow_eq_one.mp (hl.trans (Nat.pow_dvd_pow 2 (by omega : j+1 ≤ k)))
  exact hne (this.symm.trans (plus_cast hd))

lemma ft_exceptional {k r : ℕ} (hr : r.Prime) (h : r ^ 2 ∣ 1 + 2 ^ (2 ^ k)) :
    r ^ 2 ∣ 2 ^ (r - 1) - 1 ∧ orderOf (4 : ZMod r) = 2 ^ k := by
  rw [add_comm] at h
  obtain ⟨hr2, ho⟩ := ft_order hr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)
  have hc := hr.coprime_iff_not_dvd.mpr
    (mt ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp) (Ne.symm hr2))
  exact ⟨exceptional hr hr2 (hc.pow_right _) h, ho⟩

lemma small_mod {k A m : ℕ} (ha : k ≡ 1 [MOD (2*A + 1).factorial])
    (ho : Odd m) (hl : m ≤ 2*A+1) : 2 ^ k ≡ 2 [MOD m] := by
  have hm : 0 < m := by have := Nat.odd_iff.mp ho; omega
  have ht := Nat.dvd_factorial (Nat.totient_pos.mpr hm) ((Nat.totient_le m).trans hl)
  have he := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at he
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat]
  simpa only [pow_one] using pow_eq_pow_of_modEq (ha.of_dvd ht) he

/-- Write p = j * u + 1. If j were small, j * v + 1 would be an odd proper divisor of p.
Use v = 2 for the Fermat factor and v = 1 for the adjacent order. -/
lemma large_multiplier {u v p A : ℕ} (hv : 0 < v) (hv2 : v ≤ 2) (hu : v < u)
    (he : u ≡ v [MOD 2]) (hp : p.Prime) (ho : Odd p) (hd : u ∣ p - 1)
    (hmod : ∀ m : ℕ, Odd m → m ≤ 2*A+1 → u ≡ v [MOD m]) :
    A * u + 1 < p := by
  obtain ⟨j, hj⟩ := hd
  have hp1 := hp.one_lt
  have heq : p = j * u + 1 := by rw [mul_comm, ← hj]; omega
  have hj0 : 0 < j := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at heq
    omega
  have ha : A < j := by
    by_contra! h
    have hm : Odd (j * v + 1) := by
      have ht := (he.mul_left j).add_right 1
      rw [← heq] at ht
      exact Nat.odd_iff.mpr ((show (j * v + 1) % 2 = p % 2 from ht.symm).trans (Nat.odd_iff.mp ho))
    have ht := ((hmod _ hm (by nlinarith)).mul_left j).add_right 1
    rw [← heq] at ht
    have hdiv : j * v + 1 ∣ p := (ht.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
    have hh := (hp.dvd_iff_eq (by nlinarith : j * v + 1 ≠ 1)).mp hdiv
    nlinarith
  rw [heq]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right ha (by omega)) _

lemma bound_fermat {k r A : ℕ} (hk : 2 < k)
    (ha : k ≡ 1 [MOD (2*A + 1).factorial]) (hr : r.Prime)
    (h : r ∣ 2 ^ (2 ^ k) + 1) : A * 2 ^ k + 1 < r := by
  obtain ⟨hr2, he⟩ := ft_order hr h
  have : Fact r.Prime := ⟨hr⟩
  have h4 : (4 : ZMod r) ≠ 0 := by
    rw [show (4 : ZMod r) = 2 ^ 2 by norm_num]
    refine pow_ne_zero _ fun hh => hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp ?_).symm
    exact (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using hh)
  have hd := ZMod.orderOf_dvd_card_sub_one h4
  rw [he] at hd
  have hh : 2 < 2 ^ k := by
    simpa using (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (show 1 < k by omega))
  refine large_multiplier (by decide : 0 < 2) (by decide) hh ?_ hr
    (hr.odd_of_ne_two hr2) hd (fun _ => small_mod ha)
  have ht : 2 ∣ 2 ^ k := dvd_pow_self _ (by omega)
  exact show 2 ^ k % 2 = 2 % 2 by omega

lemma bound_shift {k p A : ℕ} (hk : 2 < k)
    (ha : k ≡ 1 [MOD (2*A + 1).factorial]) (hp : p.Prime) (ht : Odd p)
    (hd : 2 ^ k - 1 ∣ p - 1) : A * (2 ^ k - 1) + 1 < p := by
  have hh : 2 < 2 ^ k := by
    simpa using (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (show 1 < k by omega))
  refine large_multiplier (by decide : 0 < 1) (by decide) (by omega : 1 < 2 ^ k - 1)
    (Nat.odd_iff.mp (odd_shift k (by omega))) hp ht hd ?_
  intro m hm hle
  exact Nat.ModEq.sub_right (by omega) (by decide : 1 ≤ 2) (small_mod ha hm hle)

/-- The cofactor after dividing out a prime square cannot be one since the Fermat number
lies strictly between consecutive squares. Sieve a prime factor of the cofactor. -/
lemma fermat_upper {k r A : ℕ} (hk : 2 < k)
    (ha : k ≡ 1 [MOD (2*A + 1).factorial]) (hr : r.Prime)
    (hd : r ^ 2 ∣ 1 + 2 ^ (2 ^ k)) :
    r ^ 2 * (A * 2 ^ k + 1) < 2 ^ (2 ^ k) + 1 := by
  rw [add_comm] at hd
  obtain ⟨b, hb⟩ := hd
  have hne : b ≠ 1 := by
    intro he
    rw [he, mul_one] at hb
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [hj, pow_succ 2 j, pow_mul] at hb
    have hl : 2 ^ (2 ^ j) < r := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      omega
    have h0 : 0 < (2 : ℕ) ^ (2 ^ j) := by positivity
    have hlt := Nat.pow_le_pow_left hl 2
    nlinarith
  have hb0 : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hb
    exact Nat.succ_ne_zero _ hb
  obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd hne
  have hqf : q ∣ 2 ^ (2 ^ k) + 1 := by rw [hb]; exact hqb.trans (dvd_mul_left _ _)
  have hl := lt_of_lt_of_le (bound_fermat hk ha hq hqf) (Nat.le_of_dvd hb0 hqb)
  rw [hb]
  exact Nat.mul_lt_mul_of_pos_left hl (pow_pos hr.pos 2)

/-- The square of any multiple of p vanishes modulo p squared. -/
lemma principal_power (p a : ℕ) : ((p : ZMod (p ^ 2)) * a + 1) ^ p = 1 := by
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have aux (j : ℕ) :
      ((p : ZMod (p ^ 2)) * a + 1) ^ j = ↑j * ↑p * ↑a + 1 := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [pow_succ _ i, ih, Nat.cast_succ]
      linear_combination (↑i * (↑a : ZMod (p ^ 2)) ^ 2) * hz
  rw [aux, ← sq, hz, zero_mul, zero_add]

lemma lift_order {p d : ℕ} (hd : orderOf (4 : ZMod p) ∣ d) :
    orderOf (4 : ZMod (p ^ 2)) ∣ p * d := by
  have hu := orderOf_dvd_iff_pow_eq_one.mp hd
  have he : 1 ≡ 4 ^ d [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hu]
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow d 4 (by decide))).mp he
  have h : 4 ^ d = p * a + 1 := by rw [← ha, Nat.sub_add_cancel (Nat.one_le_pow d 4 (by decide))]
  rw [orderOf_dvd_iff_pow_eq_one, pow_mul']
  have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h
  push_cast at hc
  rw [hc, principal_power]

/-- A square divisor at exponent m already occurs at the smaller exponent d.
The order modulo p squared divides both p * d and m, and m / d is odd. -/
lemma descend {p m d : ℕ} (hm : Odd m) (hcop : p.Coprime m)
    (hd : orderOf (4 : ZMod p) ∣ d) (hdm : d ∣ m) (h : p ^ 2 ∣ 2 ^ m + 1) :
    p ^ 2 ∣ 2 ^ d + 1 := by
  have hdm' : orderOf (4 : ZMod (p ^ 2)) ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one, show (4 : ZMod (p ^ 2)) = 2 ^ 2 by norm_num,
      ← pow_mul, mul_comm, pow_mul, plus_cast h]
    norm_num
  have hl := (hcop.of_dvd_right hdm').symm.dvd_of_dvd_mul_left (lift_order hd)
  have he := orderOf_dvd_iff_pow_eq_one.mp hl
  rw [show (4 : ZMod (p ^ 2)) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul] at he
  obtain ⟨t, ht⟩ := hdm
  obtain ⟨i, hi⟩ := hm.of_dvd_nat (show t ∣ m by rw [ht]; exact dvd_mul_left _ _)
  have hx := plus_cast h
  rw [ht, pow_mul, hi, pow_succ _ (2 * i), pow_mul, he, one_pow, one_mul] at hx
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  exact eq_neg_iff_add_eq_zero.mp hx

lemma odd_factor {r m d : ℕ} (hm : Odd m) (hd : d ∣ m) (he : r ∣ 2 ^ d + 1) :
    r ∣ 2 ^ m + 1 := by
  obtain ⟨t, rfl⟩ := hd
  have ho := hm.of_dvd_nat (dvd_mul_left t d)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    pow_mul, plus_cast he, ho.neg_one_pow, neg_add_cancel]

lemma no_nine {k : ℕ} (hk : Odd k) : ¬ 3 ^ 2 ∣ 2 ^ (2 ^ k - 1) + 1 := by
  intro h
  have he := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h
  have hw := exceptional Nat.prime_three (by decide)
    (exp_coprime hk Nat.prime_three (by decide) he) h
  norm_num at hw

/-- Remove the mandatory factor 3 as well as the square. Reduction modulo 4 rules
out cofactor one, and the original odd factor is indivisible by 9. -/
lemma shift_upper {k p d A : ℕ} (hk : k.Prime) (ho : Odd k)
    (ha : k ≡ 1 [MOD (A + 1).factorial]) (hp : p.Prime) (hp3 : 3 < p)
    (hd : d ∣ 2 ^ k - 1) (hd1 : 1 < d) (h : p ^ 2 ∣ 2 ^ d + 1) :
    3 * p ^ 2 * (A * k + 1) < 2 ^ d + 1 := by
  have hm := odd_shift k hk.pos
  have h3 : 3 ∣ 2 ^ d + 1 := odd_factor (hm.of_dvd_nat hd) (one_dvd _) (by decide)
  have hc : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun he => hp3.ne ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp he).symm)
  obtain ⟨b, hb⟩ := (hc.pow_right 2).mul_dvd_of_dvd_of_dvd h3 h
  have hb1 : b ≠ 1 := by
    intro he
    rw [he, mul_one] at hb
    have h4 : 4 ∣ 2 ^ d := Nat.pow_dvd_pow 2 (show 2 ≤ d from hd1)
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    have hsq : p ^ 2 = 4 * (t^2+t) + 1 := by rw [ht]; ring
    rw [hsq] at hb
    omega
  have hb0 : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hb
    exact Nat.succ_ne_zero _ hb
  obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd hb1
  have hqm : q ∣ 2 ^ (2 ^ k - 1) + 1 := by
    apply odd_factor hm hd
    rw [hb]
    exact hqb.trans (dvd_mul_left _ _)
  have hq3 : 3 < q := by
    have hq2 : q ≠ 2 := by
      rintro rfl
      have hpos : 0 < 2 ^ k - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hk.ne_zero)
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right
        (dvd_pow_self 2 hpos.ne')).mpr hqm)
    have := hq.odd_iff.mp (hq.odd_of_ne_two hq2)
    by_contra! hle
    obtain rfl : q = 3 := by omega
    apply no_nine ho
    apply odd_factor hm hd
    rw [hb, sq 3]
    exact Nat.mul_dvd_mul (dvd_mul_right 3 _) hqb
  obtain ⟨h1, h2, h3'⟩ := fourth_factor hk.pos hq hq3 hqm
  have ha' := rough_divisor hk ha h1.ne' h2
  have hl := Nat.le_of_dvd (by omega : 0 < q - 1) h3'
  have := Nat.le_of_dvd hb0 hqb
  rw [hb]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

lemma twice_order {p m : ℕ} (hp : p.Prime) (ht : p ≠ 2) (h : p ∣ 2 ^ m + 1) :
    orderOf (2 : ZMod p) = 2 * orderOf (4 : ZMod p) := by
  have he : 2 ∣ orderOf (2 : ZMod p) := by
    by_contra hodd
    have ho := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hodd)
    have hx : (1 : ZMod p) = -1 := by
      calc
        _ = ((2 : ZMod p) ^ orderOf (2 : ZMod p)) ^ m := by rw [pow_orderOf_eq_one, one_pow]
        _ = ((2 : ZMod p) ^ m) ^ orderOf (2 : ZMod p) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = -1 := by rw [plus_cast h, ho.neg_one_pow]
    have h2 : (↑(2 : ℕ) : ZMod p) = 0 := by
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using eq_neg_iff_add_eq_zero.mp hx
    exact ht ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h2)).symm
  rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, orderOf_pow_of_dvd (by decide : 2 ≠ 0) he,
    Nat.mul_div_cancel' he]

/-- Choose the factorial modulus after both scales and the desired lower bound are known.
Simultaneous failure forces either adjacent orders or two large complementary divisors. -/
lemma surviving_level (ha : H1) (hb : H2) (B : ℕ) :
    ∃ k : ℕ, B < k ∧
      ((∀ r : ℕ, r.Prime → ¬ r ^ 2 ∣ 1 + 2 ^ (2 ^ k)) ∨
       (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 + 2 ^ (2 ^ k))) := by
  obtain ⟨a, ha0, hadj⟩ := ha
  obtain ⟨b, hproper⟩ := hb
  let A := a + b + B + 2
  have haA : a ≤ A := by unfold A; omega
  have hbA : b ≤ A := by unfold A; omega
  obtain ⟨k, hk, hmod, hprop⟩ := hproper _ (Nat.factorial_pos (2*A+1))
  have hk1 := hk.one_lt
  have hmle := Nat.le_of_dvd (Nat.sub_pos_of_lt hk1)
    ((Nat.modEq_iff_dvd' hk1.le).mp hmod.symm)
  have hbig := (Nat.self_le_factorial (2*A+1)).trans hmle
  have hk2 : 2 < k := by unfold A at hbig; omega
  have ho := hk.odd_iff.mpr hk2
  have hma := hmod.of_dvd (Nat.factorial_dvd_factorial
    (show 2*a+1 ≤ 2*A+1 by omega))
  have hmb := hmod.of_dvd (Nat.factorial_dvd_factorial
    (show 2*b+1 ≤ 2*A+1 by omega))
  have hmc := hmod.of_dvd (Nat.factorial_dvd_factorial
    (show b+1 ≤ 2*A+1 by omega))
  have hma' := hmod.of_dvd (Nat.dvd_factorial ha0 (show a ≤ 2*A+1 by omega))
  refine ⟨k, by unfold A at hbig; omega, ?_⟩
  by_contra! hf
  obtain ⟨⟨r, hr, hrs⟩, ⟨p, hp, hps⟩⟩ := hf
  obtain ⟨hwr, hor⟩ := ft_exceptional hr hrs
  obtain ⟨hwp, hd1, hdm, hdp⟩ := fourth_order ho hp hps
  obtain ⟨ht, hl⟩ := sq_shift hk.pos hp hps
  have hp3 : 3 < p := by
    have := hp.odd_iff.mp (hp.odd_of_ne_two ht)
    by_contra! hh
    obtain rfl : p = 3 := by omega
    exact no_nine ho hl
  have hrm : r ∣ 2 ^ (2 ^ k) + 1 := by
    rw [add_comm]
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hrs
  have hpm := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hl
  have he := twice_order hp ht hpm
  have hdesc := descend (odd_shift k hk.pos) (exp_coprime ho hp ht hpm)
    (dvd_refl _) hdm hl
  by_cases heq : orderOf (4 : ZMod p) = 2 ^ k - 1
  · have ha' := hma.of_dvd (Nat.factorial_dvd_factorial
      (show a+1 ≤ 2*a+1 by omega))
    have hu := shift_upper hk ho ha' hp hp3 hdm hd1 hdesc
    rw [heq] at hu hdp he
    exact hadj k r p hk hma' hr hp hwr hwp hor heq he
      (bound_fermat hk2 hma hr hrm) (bound_shift hk2 hma hp (hp.odd_of_ne_two ht) hdp)
      (fermat_upper hk2 hma hr hrs) hu
  · have hdgt := rough_divisor hk hmc hd1.ne' hdm
    have hgap : orderOf (4 : ZMod p) * (b * k + 1) < 2 ^ k - 1 := by
      obtain ⟨c, hc⟩ := hdm
      have hc1 : c ≠ 1 := by rintro rfl; rw [mul_one] at hc; exact heq hc.symm
      have hcgt := rough_divisor hk hmc hc1 (show c ∣ 2 ^ k - 1 by rw [hc]; exact dvd_mul_left _ _)
      rw [hc]
      exact Nat.mul_lt_mul_of_pos_left hcgt (by omega)
    exact hprop r p hr hp hwr hwp hor he (period hk hd1 hdm) hdm hdgt hgap
      (bound_fermat hk2 hmb hr hrm) (fermat_upper hk2 hmb hr hrs)
      (shift_upper hk ho hmc hp hp3 hdm hd1 hdesc)

/-- If shift one succeeds only finitely often, beyond its last success shift two suffices. -/
lemma one_shift (ha : H1) (hb : H2) :
    ∃ n : ℕ, ∃ K : Set ℕ, K.Infinite ∧ ∀ k ∈ K,
      ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n + 2 ^ (2 ^ k) := by
  let good (n : ℕ) : Set ℕ := {k | ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n + 2 ^ (2 ^ k)}
  by_cases h : (good 1).Infinite
  · exact ⟨1, good 1, h, fun _ hk => hk⟩
  have hf : (good 1).Finite := Set.not_infinite.mp h
  obtain ⟨t, ht⟩ := hf.bddAbove
  -- Infinite-set method also used in the following proof.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/Erdos1209.erdos_1209.parts.iii.d.R1.H1.lean#L7
  refine ⟨2, good 2, Set.infinite_of_forall_exists_gt ?_, fun _ hk => hk⟩
  intro N
  obtain ⟨k, hk, hs⟩ := surviving_level ha hb (max N t)
  have h1 : k ∉ good 1 := fun hmem => (lt_of_le_of_lt (le_max_right N t) hk).not_ge (ht hmem)
  exact ⟨k, hs.resolve_left h1, lt_of_le_of_lt (le_max_left N t) hk⟩

theorem main : H1 → H2 → OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2.H2 := by
  intro ha hb _
  exact one_shift ha hb

end OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2
