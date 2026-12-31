import OMAReductions.R_oeis_a006794_R1_H1_R1

-- Reduction oeis-a006794.R1.H1.R1.H2.R1 of step oeis-a006794.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a006794_R1_H1_R1_H2_R1

/-- For the surviving n, generate a subgroup using only primes up to p.
The mean proportion of its elements killed by n-1 exceeds 1/p. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 4 = 3 → 991 ≤ p → p.Prime → (primorial p - 1).Prime →
    let S := ((Finset.range (primorial p)).filter fun n =>
      n + 1 < primorial p ∧ (primorial p : ℝ) - Real.exp 1 * p < n ∧ p ^ 2 < n.minFac)
    let G := fun n : ℕ => Subgroup.closure {x : (ZMod n)ˣ |
        (x : ZMod n).val.Prime ∧ (x : ZMod n).val ≤ p}
    (S.card : ℚ) / p < ∑ n ∈ S,
      (Nat.card (powMonoidHom (α := ↥(G n)) (n - 1)).ker : ℚ) / Nat.card (G n)

/-- Only composite survivors with a short period at base 2 remain.
At each prime divisor r the gcd must accommodate every positive
integer below r whose prime factors are at most p. -/
def H2 : Prop :=
  ∀ p : ℕ, p % 4 = 3 → 991 ≤ p → p.Prime → (primorial p - 1).Prime →
    ∀ n : ℕ, n + 1 < primorial p → (primorial p : ℝ) - Real.exp 1 * p < n →
      p ^ 2 < n.minFac → ¬n.Prime →
      ∀ d : ℕ, 0 < d → d < p →
        orderOf (2 : ZMod n) ∣ (n - 1) * d →
        (∀ r : ℕ, r.Prime → r ∣ n →
          (Nat.smoothNumbersUpTo (r - 1) (p + 1)).card ≤ Nat.gcd (r - 1) ((n - 1) * d)) →
        ((Finset.Icc 1 (p ^ 2)).filter Nat.Prime).lcm (fun a => orderOf (a : ZMod n)) ∣ n - 1

-- Bertrand supplies q strictly between 3 and p with 2q at least p.
lemma grow {m r n : ℕ} (hr : r.Prime) (hlt : m < r) (hle : r ≤ n) :
    r * primorial m ≤ primorial n := by
  have cop : r.Coprime (primorial m) :=
    hr.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (hr.dvd_primorial_iff.mp hd))
  exact Nat.le_of_dvd (primorial_pos _) (cop.mul_dvd_of_dvd_of_dvd
    (hr.dvd_primorial_iff.mpr hle) (primorial_dvd_primorial (hlt.le.trans hle)))

lemma large_primorial {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    p ^ 2 + 3 * p < primorial p := by
  obtain ⟨q, hq, hq1, hq2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 2) (by omega)
  have h1 := grow (m := 3) (n := p - 1) hq (by omega) (by omega)
  rw [show primorial 3 = 6 by decide] at h1
  have h2 := grow (m := p - 1) hp (by omega) le_rfl
  have h3 : p + 3 < primorial (p - 1) := by omega
  exact lt_of_eq_of_lt (by ring : p ^ 2 + 3 * p = p * (p + 3))
    ((Nat.mul_lt_mul_of_pos_left h3 hp.pos).trans_le h2)

-- A coprime offset below 3p has no factor at most p, so is prime.
lemma offset_prime {p n : ℕ} (h : 7 ≤ p) (hlo : (primorial p : ℝ) - Real.exp 1 * p < n)
    (hhi : n + 1 < primorial p) (cop : n.Coprime (primorial p)) :
    (primorial p - n).Prime ∧ p < primorial p - n ∧
      ((primorial p - n : ℕ) : ℝ) < Real.exp 1 * p := by
  let k := primorial p - n
  have hk : 1 < k := by dsimp [k]; omega
  have hr := Nat.minFac_prime (show k ≠ 1 by omega)
  have hbig : p < k.minFac := by
    by_contra! he
    have hd := hr.dvd_primorial_iff.mpr he
    have hn : k.minFac ∣ n := by
      have t := Nat.dvd_sub hd (Nat.minFac_dvd k)
      rwa [show primorial p - k = n by dsimp [k]; omega] at t
    exact hr.not_dvd_one (cop.gcd_eq_one ▸ (Nat.dvd_gcd hn hd) : k.minFac ∣ 1)
  have he : (k : ℝ) < Real.exp 1 * p := by
    dsimp [k]
    rw [Nat.cast_sub (by omega)]
    linarith
  have hk3 : k < 3 * p := by
    have h3 : (k : ℝ) < 3 * p := by
      apply he.trans
      exact mul_lt_mul_of_pos_right (by linarith [Real.exp_one_lt_d9])
        (by exact_mod_cast (show 0 < p by omega))
    exact_mod_cast h3
  refine ⟨?_, hbig.trans_le (Nat.minFac_le (by omega)), he⟩
  change k.Prime
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < k) hn
  nlinarith

-- Verified binary exponentiation for the base-2 screen below 991.
lemma fermat2 {n d : ℕ} (hn : n.Prime) (h : 2 < n) (hb : n - 1 < 2 ^ d) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f e => ((f (e / 2)) ^ 2 * 2 ^ (e % 2)) % n) d (n - 1) = 1 := by
  have aux (j e : ℕ) (hje : e < 2 ^ j) :
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ f a => ((f (a / 2)) ^ 2 * 2 ^ (a % 2)) % n) j e = 2 ^ e % n := by
    induction j generalizing e with
    | zero =>
      rw [pow_zero] at hje
      rw [show e = 0 by omega, pow_zero, Nat.mod_eq_of_lt hn.one_lt]
      rfl
    | succ j ih =>
      rw [pow_succ] at hje
      have he := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hje
      simp only [ih _ he]
      have t := ((Nat.mod_modEq (2 ^ (e / 2)) n).pow 2).mul
        (Nat.ModEq.refl (2 ^ (e % 2)))
      rw [← pow_mul, ← pow_add, Nat.div_add_mod' e 2] at t
      exact t
  rw [aux _ _ hb]
  have : Fact n.Prime := ⟨hn⟩
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro he
    have he' : ((2 : ℕ) : ZMod n) = 0 := by simpa using he
    have := (ZMod.natCast_eq_zero_iff ..).mp he'
    exact h.not_ge (Nat.le_of_dvd (by decide) this)
  have he := congrArg ZMod.val (ZMod.pow_card_sub_one_eq_one h2)
  have : Fact (1 < n) := ⟨hn.one_lt⟩
  rw [← Nat.cast_ofNat, ← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at he
  exact he

-- Below 991 every composite has a prime factor below 32.
lemma primorial_small {p : ℕ} (hu : p < 991) :
    primorial p = Nat.rec (motive := fun _ => ℕ) 1
      (fun i a => a * (if 2 ≤ i ∧ ∀ j : ℕ, j < 32 → 2 ≤ j → j < i → ¬ j ∣ i then i else 1))
      (p + 1) := by
  have test (i : ℕ) (hi : i < 991) :
      i.Prime ↔ 2 ≤ i ∧ ∀ j : ℕ, j < 32 → 2 ≤ j → j < i → ¬ j ∣ i := by
    constructor
    · intro h
      exact ⟨h.two_le, fun j _ hj hj' hd => (show j ≠ 1 by omega)
        ((Nat.prime_def_lt.mp h).2 j hj' hd)⟩
    · rintro ⟨hi2, hs⟩
      by_contra hn
      have hm := Nat.minFac_prime (by omega : i ≠ 1)
      have he := Nat.minFac_sq_le_self (by omega : 0 < i) hn
      exact hs i.minFac (by nlinarith) hm.two_le
        (by nlinarith [hm.two_le]) (Nat.minFac_dvd i)
  unfold primorial
  rw [Finset.prod_filter]
  generalize he : p + 1 = n
  have hn : n ≤ 991 := by omega
  clear he hu p
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (by omega)]
    simp only [test n (by omega)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma screen : ∀ i : ℕ, i < 246 →
    (∀ j : ℕ, j < 32 → 2 ≤ j → j < 4 * i + 7 → ¬ j ∣ (4 * i + 7)) → 4 * i + 7 ≠ 11 →
    let p := 4 * i + 7
    let n := Nat.rec (motive := fun _ => ℕ) 1
      (fun i a => a * (if 2 ≤ i ∧ ∀ j : ℕ, j < 32 → 2 ≤ j → j < i → ¬ j ∣ i then i else 1))
      (p + 1) - 1
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f e => ((f (e / 2)) ^ 2 * 2 ^ (e % 2)) % n) (2 * p) (n - 1) ≠ 1 := by
  decide +kernel

lemma low {p : ℕ} (hm : p % 4 = 3) (h : 7 ≤ p) (hp : p.Prime)
    (hP : (primorial p - 1).Prime) (hu : p < 991) : p = 11 := by
  by_contra hne
  have hh := large_primorial hp h
  have hb : primorial p - 1 - 1 < 2 ^ (2 * p) := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    have := primorial_le_four_pow p
    omega
  have hf := fermat2 hP (by omega) hb
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 246 ∧ p = 4 * i + 7 := ⟨(p - 7) / 4, by omega, by omega⟩
  rw [primorial_small hu] at hf
  exact screen i hi (fun j _ hj hj' hd =>
    (show j ≠ 1 by omega) ((Nat.prime_def_lt.mp hp).2 j hj' hd)) hne hf

lemma prime_passes {n B : ℕ} (hn : n.Prime) (hB : B < n) :
    ∀ a : ℕ, 1 ≤ a → a ≤ B → (a : ZMod n) ^ (n - 1) = 1 := by
  have : Fact n.Prime := ⟨hn⟩
  intro a ha hb
  apply ZMod.pow_card_sub_one_eq_one
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hb.trans_lt hB), ZMod.val_zero] at e
  omega

lemma first_case : ∃ k : ℕ, k.Prime ∧ 11 < k ∧ (k : ℝ) < Real.exp 1 * (11 : ℕ) ∧
    2 ≤ primorial 11 - k ∧ ∀ a : ℕ, 1 ≤ a → a ≤ 11 ^ 2 →
    (a : ZMod (primorial 11 - k)) ^ (primorial 11 - k - 1) = 1 := by
  refine ⟨13, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · norm_num
    linarith [Real.exp_one_gt_two]
  · decide +kernel
  · rw [show primorial 11 - 13 = 2297 by decide +kernel]
    exact prime_passes (by norm_num) (by norm_num)

lemma prime_bases {n B : ℕ}
    (good : ∀ q : ℕ, q.Prime → q ≤ B → (q : ZMod n) ^ (n - 1) = 1) :
    ∀ a : ℕ, 1 ≤ a → a ≤ B → (a : ZMod n) ^ (n - 1) = 1 := by
  intro a
  induction a using Nat.recOnMul with
  | zero => omega
  | one => simp
  | prime r hr => exact fun _ => good r hr
  | mul a b ia ib =>
    intro ha hb
    have apos : 0 < a := Nat.pos_of_mul_pos_right ha
    have bpos : 0 < b := Nat.pos_of_mul_pos_left ha
    rw [Nat.cast_mul, mul_pow, ia apos ((Nat.le_mul_of_pos_right _ bpos).trans hb),
      ib bpos ((Nat.le_mul_of_pos_left _ apos).trans hb), one_mul]

lemma size_interval {p n : ℕ} (hp : p.Prime) (h : 7 ≤ p)
    (hlo : (primorial p : ℝ) - Real.exp 1 * p < n) : p ^ 2 < n := by
  have e3 : Real.exp 1 * (p : ℝ) < 3 * p :=
    mul_lt_mul_of_pos_right (by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hp.pos)
  have hl : primorial p < n + 3 * p := by
    exact_mod_cast (show (primorial p : ℝ) < n + 3 * (p : ℝ) by linarith)
  have := large_primorial hp h
  omega

lemma from_interval {p n : ℕ} (hp : p.Prime) (h : 7 ≤ p)
    (hlo : (primorial p : ℝ) - Real.exp 1 * p < n)
    (hhi : n + 1 < primorial p)
    (test : ∀ q : ℕ, q.Prime → q ≤ p ^ 2 → (q : ZMod n) ^ (n - 1) = 1) :
    ∃ k : ℕ, k.Prime ∧ p < k ∧ (k : ℝ) < Real.exp 1 * p ∧
      2 ≤ primorial p - k ∧ ∀ a : ℕ, 1 ≤ a → a ≤ p ^ 2 →
        (a : ZMod (primorial p - k)) ^ (primorial p - k - 1) = 1 := by
  have hbig := size_interval hp h hlo
  have hn : 2 ≤ n := by nlinarith
  have cop : n.Coprime (primorial p) := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqn hqp
    have hle := hq.dvd_primorial_iff.mp hqp
    have : Fact q.Prime := ⟨hq⟩
    have he : (q : ZMod q) ^ (n - 1) = 1 := by
      simpa only [map_pow, map_natCast, map_one] using
        congrArg (ZMod.castHom hqn (ZMod q)) (test q hq (by nlinarith))
    rw [ZMod.natCast_self q, zero_pow (by omega : n - 1 ≠ 0)] at he
    exact zero_ne_one he
  obtain ⟨h1, h2, h3⟩ := offset_prime h hlo hhi cop
  refine ⟨primorial p - n, h1, h2, h3, ?_⟩
  rw [show primorial p - (primorial p - n) = n by omega]
  exact ⟨hn, prime_bases test⟩

-- A large kernel gives a small image. Its cardinality works for
-- every generator at once by Lagrange's theorem.
lemma power_image_annihilator {G : Type} [CommGroup G] [Finite G] {m p : ℕ}
    (hmass : Nat.card G < p * Nat.card (powMonoidHom (α := G) m).ker) :
    ∃ d : ℕ, 0 < d ∧ d < p ∧ ∀ x : G, x ^ (m * d) = 1 := by
  let f := powMonoidHom (α := G) m
  have hcount : Nat.card f.range * Nat.card f.ker = Nat.card G := by
    rw [← Subgroup.index_ker, Subgroup.index_mul_card]
  have hs : Nat.card f.range < p := by
    by_contra! h
    exact hmass.not_ge ((Nat.mul_le_mul_right (Nat.card f.ker) h).trans_eq hcount)
  refine ⟨Nat.card f.range, Nat.card_pos, hs, ?_⟩
  intro x
  let y : f.range := ⟨f x, MonoidHom.mem_range.mpr ⟨x, rfl⟩⟩
  rw [pow_mul]
  exact congrArg (fun z : f.range => (z : G)) (pow_card_eq_one' (x := y))

lemma choose_dense {p : ℕ} (hp : 0 < p) (S : Finset ℕ)
    (G : ∀ n : ℕ, Subgroup (ZMod n)ˣ)
    (h : (S.card : ℚ) / p < ∑ n ∈ S,
      (Nat.card (powMonoidHom (α := ↥(G n)) (n - 1)).ker : ℚ) / Nat.card (G n)) :
    ∃ n ∈ S, Nat.card (G n) < p * Nat.card (powMonoidHom (α := ↥(G n)) (n - 1)).ker := by
  have h' : (∑ _n ∈ S, (1 : ℚ) / p) <
      ∑ n ∈ S, (Nat.card (powMonoidHom (α := ↥(G n)) (n - 1)).ker : ℚ) / Nat.card (G n) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] using h
  obtain ⟨n, hn, hn'⟩ := Finset.exists_lt_of_sum_lt h'
  refine ⟨n, hn, ?_⟩
  by_cases h0 : Nat.card (G n) = 0
  · rw [h0, Nat.cast_zero, div_zero] at hn'
    exact (not_lt_of_ge (by positivity : (0 : ℚ) ≤ 1 / p) hn').elim
  have hpos : (0 : ℚ) < Nat.card (G n) := by exact_mod_cast Nat.pos_of_ne_zero h0
  rw [div_lt_div_iff₀ (by positivity) hpos, one_mul, mul_comm _ (p : ℚ)] at hn'
  exact_mod_cast hn'

lemma prime_orders {p n d : ℕ} (hsize : p < n) (hr : p < n.minFac)
    (ht : ∀ x : ↥(Subgroup.closure {x : (ZMod n)ˣ |
        (x : ZMod n).val.Prime ∧ (x : ZMod n).val ≤ p}), x ^ d = 1) :
    ((Finset.Icc 1 p).filter Nat.Prime).lcm (fun a => orderOf (a : ZMod n)) ∣ d := by
  refine Finset.lcm_dvd_iff.mpr ?_
  intro q hq
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hq
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
  let u := ZMod.unitOfCoprime q (Nat.coprime_of_lt_minFac (by omega) (h2.trans_lt hr)).symm
  have hu : (u : ZMod n).val = q := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (h2.trans_lt hsize)]
  have mem : u ∈ Subgroup.closure {x : (ZMod n)ˣ |
        (x : ZMod n).val.Prime ∧ (x : ZMod n).val ≤ p} := by
    apply Subgroup.subset_closure
    change (u : ZMod n).val.Prime ∧ (u : ZMod n).val ≤ p
    rw [hu]
    exact ⟨hb, h2⟩
  have hx := ht ⟨u, mem⟩
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have he : u ^ d = 1 := congrArg Subtype.val hx
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, ZMod.coe_unitOfCoprime] using
    congrArg Units.val he

-- The root count adapts @JosephCarmichael's many_roots in
-- reductions/oeis-a006794.R1.lean. Here the exponent is arbitrary
-- and we count all products of the small primes up to r - 1.
lemma smooth_roots {n p r e : ℕ} (hr : r.Prime) (hd : r ∣ n)
    (ht : ((Finset.Icc 1 p).filter Nat.Prime).lcm (fun a => orderOf (a : ZMod n)) ∣ e) :
    (Nat.smoothNumbersUpTo (r - 1) (p + 1)).card ≤ Nat.gcd (r - 1) e := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have pass (a : ℕ) (ha : a ∈ Nat.smoothNumbers (p + 1)) : (a : ZMod n) ^ e = 1 := by
    induction a using Nat.recOnMul with
    | zero => exact (ha.1 rfl).elim
    | one => simp
    | prime q hq =>
      have hle := Nat.mem_smoothNumbers'.mp ha q hq dvd_rfl
      exact orderOf_dvd_iff_pow_eq_one.mp (Finset.lcm_dvd_iff.mp ht q
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.pos, by omega⟩, hq⟩))
    | mul a b ia ib =>
      rw [Nat.cast_mul, mul_pow, ia (Nat.mem_smoothNumbers_of_dvd ha (dvd_mul_right _ _)),
        ib (Nat.mem_smoothNumbers_of_dvd ha (dvd_mul_left _ _)), one_mul]
  let g := Nat.gcd (r - 1) e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hr.one_lt)
  let roots := Polynomial.nthRoots g (1 : ZMod r)
  calc
    _ ≤ roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun a : ℕ => (a : ZMod r))
      · intro a ha
        obtain ⟨hle, hm⟩ := Nat.mem_smoothNumbersUpTo.mp ha
        have hlt : a < r := by have := hr.pos; omega
        have hne : (a : ZMod r) ≠ 0 := by
          intro h
          have eq := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at eq
          exact hm.1 eq
        have hpow : (a : ZMod r) ^ e = 1 := by
          simpa only [map_pow, map_natCast, map_one] using
            congrArg (ZMod.castHom hd (ZMod r)) (pass a hm)
        apply Multiset.mem_toFinset.mpr
        apply (Polynomial.mem_nthRoots hg).mpr
        exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
          (ZMod.orderOf_dvd_card_sub_one hne) (orderOf_dvd_of_pow_eq_one hpow))
      · intro a ha b hb he
        have eq := congrArg ZMod.val he
        have h1 := (Nat.mem_smoothNumbersUpTo.mp ha).1
        have h2 := (Nat.mem_smoothNumbersUpTo.mp hb).1
        have := hr.pos
        rwa [ZMod.val_natCast_of_lt (by omega : a < r),
          ZMod.val_natCast_of_lt (by omega : b < r)] at eq
    _ ≤ roots.card := roots.toFinset_card_le
    _ ≤ g := Polynomial.card_nthRoots _ _

lemma high_case (hav : H1) (hsep : H2) (p : ℕ) (hm : p % 4 = 3) (hp : p.Prime)
    (hP : (primorial p - 1).Prime) (hhi : 991 ≤ p) :
    ∃ k : ℕ, k.Prime ∧ p < k ∧ (k : ℝ) < Real.exp 1 * p ∧
      2 ≤ primorial p - k ∧ ∀ a : ℕ, 1 ≤ a → a ≤ p ^ 2 →
        (a : ZMod (primorial p - k)) ^ (primorial p - k - 1) = 1 := by
  let S := ((Finset.range (primorial p)).filter fun n =>
      n + 1 < primorial p ∧ (primorial p : ℝ) - Real.exp 1 * p < n ∧ p ^ 2 < n.minFac)
  let G := fun n : ℕ => Subgroup.closure {x : (ZMod n)ˣ |
        (x : ZMod n).val.Prime ∧ (x : ZMod n).val ≤ p}
  obtain ⟨n, hn, hd⟩ := choose_dense hp.pos S G (hav p hm hhi hp hP)
  obtain ⟨hn1, hn2, hn3⟩ := (Finset.mem_filter.mp hn).2
  have hb := size_interval hp (by omega) hn2
  by_cases hnp : n.Prime
  · apply from_interval hp (by omega) hn2 hn1
    exact fun q hq => prime_passes hnp hb q hq.pos
  have hpp : p ≤ p ^ 2 := by nlinarith
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d, hd1, hd2, hall⟩ := power_image_annihilator hd
  have hA := prime_orders (hpp.trans_lt hb) (hpp.trans_lt hn3) hall
  have htwo : orderOf (2 : ZMod n) ∣ (n - 1) * d := by
    simpa only [Nat.cast_ofNat] using Finset.lcm_dvd_iff.mp hA 2
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, hp.two_le⟩, Nat.prime_two⟩)
  have hL := hsep p hm hhi hp hP n hn1 hn2 hn3 hnp d hd1 hd2 htwo
    (fun _ hr hrd => smooth_roots hr hrd hA)
  apply from_interval hp (by omega) hn2 hn1
  intro q hq hle
  exact orderOf_dvd_iff_pow_eq_one.mp ((Finset.lcm_dvd_iff.mp hL) q
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.pos, hle⟩, hq⟩))

theorem main : H1 → H2 → OMA.R_oeis_a006794_R1_H1_R1.H2 := by
  intro hav hsep p hm h hp hP
  by_cases hl : p < 991
  · have he := low hm h hp hP hl
    subst p
    exact first_case
  exact high_case hav hsep p hm hp hP (by omega)

end OMA.R_oeis_a006794_R1_H1_R1_H2_R1
