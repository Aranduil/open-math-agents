import OMAStatements.S_oeis_a101036

-- Reduction oeis-a101036.R1 of A101036: Riesel numbers n (n*2^k-1 is composite for all k>0, n odd) that have a covering set.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a101036_R1

open Nat

/-
Write w(m) = 2^ω(m)/(m P(m)), with ω the number of distinct prime
factors and P the largest prime factor. The weight is zero at 0 and 1.
The first hypothesis is a weighted second moment for Mersenne numbers.
The second is a finite inequality for arbitrary covers by congruences.

For any cutoff N we choose arbitrarily large b in a progression of
Filaseta, Finch and Kozek so b² is Riesel. On k = 4 + 6720t we can
exclude every prime with period at most N in t. Each remaining prime
hits at most one class. A cover would thus force a fixed positive total
weight on pairs of long periods. For joint period m both primes divide
2^(6720m) - 1, so summability bounds that total by a vanishing tail.
-/

-- One possible route to H1 is to group primitive divisors by their order.
-- The logarithmic bound conjectured by Kovač and Luca (arXiv 2506.04883,
-- Conjecture 2) would give ω(2^n-1) ≪ τ(n) log(2n). Grouping the resulting
-- series by P(n) = q would give a q^(-2) factor times powers of log(2q)
-- from Euler products over primes up to q. H1 allows exceptional orders.
def H1 : Prop :=
  Summable fun n : ℕ =>
    (((2 ^ n - 1 : ℕ).primeFactors.card : ℝ) ^ 2) *
      ((2 : ℝ) ^ n.primeFactors.card / ((n : ℝ) * ((n.primeFactors.sup id : ℕ) : ℝ)))

-- For H2 the distortion method of Balister et al. (arXiv 2211.01417)
-- suggests c = 1/4. Reveal CRT coordinates by increasing primes q.
-- If the classes ending at q forbid a fraction α of a fibre, discard
-- that fibre for α > 1/2, otherwise distribute its mass uniformly on
-- the allowed lifts. Each old class mod h has mass at most 2^ω(h)/h.
-- Lost mass is bounded by four times the second moment of α.
-- For two moduli q^a u and q^b v ending at q, the contribution to this
-- moment is at most 2^ω(lcm(u,v))/(q^(a+b) lcm(u,v)), which is bounded
-- by w of the joint modulus. A cover leaves no mass at the end.
-- The indices below count repeated classes separately.
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (T : Finset ℕ) (d r : ℕ → ℕ),
    (∀ i ∈ T, 1 < d i) → (∀ t : ℕ, ∃ i ∈ T, t ≡ r i [MOD d i]) →
    c ≤ ∑ u ∈ T ×ˢ T,
      let m := Nat.lcm (d u.1) (d u.2)
      (2 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * ((m.primeFactors.sup id : ℕ) : ℝ))

lemma even_term (b j : ℕ) (hb : 2 < b) :
    1 < b^2 * 2^(2*j) - 1 ∧ ¬ Nat.Prime (b^2 * 2^(2*j) - 1) := by
  let v := b * 2 ^ j
  have hv : 2 < v := hb.trans_le (Nat.le_mul_of_pos_right b (by positivity))
  have hf : b^2 * 2^(2*j) - 1 = (v - 1) * (v + 1) := by
    rw [Nat.mul_comm 2 j, pow_mul, ← mul_pow]
    change v^2 - 1 = _
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, sq]
    omega
  rw [hf]
  have hlt : v - 1 < (v - 1) * (v + 1) :=
    lt_mul_of_one_lt_right (by omega) (by omega)
  exact ⟨by omega, Nat.not_prime_of_dvd_of_lt (dvd_mul_right _ _) (by omega) hlt⟩

lemma hit_class {b k B M p r m : ℕ}
    (hb : b ≡ B [MOD M]) (hk : k % m = r) (hm : p ∣ M)
    (hpow : 2 ^ m ≡ 1 [MOD p]) (hval : 1 ≡ B ^ 2 * 2 ^ r [MOD p])
    (hbig : p + 1 < b) (hp : 2 ≤ p) :
    ¬ Nat.Prime (b ^ 2 * 2 ^ k - 1) := by
  have hpw : 2 ^ k ≡ 2 ^ r [MOD p] := by
    calc
      2 ^ k = 2 ^ (k % m + m * (k / m)) := congrArg _ (Nat.mod_add_div k m).symm
      _ = 2 ^ r * (2 ^ m) ^ (k / m) := by rw [pow_add, pow_mul, hk]
      _ ≡ 2 ^ r * 1 ^ (k / m) [MOD p] := (hpow.pow _).mul_left _
      _ = 2 ^ r := by simp
  have hv : 1 ≡ b ^ 2 * 2 ^ k [MOD p] :=
    hval.trans ((((hb.of_dvd hm).pow 2).mul hpw).symm)
  have hh : b ≤ b ^ 2 * 2 ^ k :=
    le_trans (Nat.le_self_pow (by decide) _) (Nat.le_mul_of_pos_right _ (by positivity))
  exact Nat.not_prime_of_dvd_of_lt ((Nat.modEq_iff_dvd' (by omega)).mp hv) hp (by omega)

-- Odd classes from Filaseta, Finch and Kozek, On powers associated with
-- Sierpinski numbers, Riesel numbers and Polignac's conjecture, Theorem 11.
lemma odd_term {b k : ℕ} (hb : b ≡ 3896845303873881175159314620808887046066972469809 [MOD 2794789825832388197218264652184290186627445374409052562])
    (hl : 6700418 < b) (h2 : k % 2 = 1) :
    ¬ Nat.Prime (b ^ 2 * 2 ^ k - 1) := by
  have e4 : k % 4 = 1 ∨ k % 4 = 3 := by
    have e := Nat.mod_mod_of_dvd k (show 2 ∣ 4 by decide)
    omega
  rcases e4 with h4 | h4
  · have e8 : k % 8 = 1 ∨ k % 8 = 5 := by
      have e := Nat.mod_mod_of_dvd k (show 4 ∣ 8 by decide)
      omega
    rcases e8 with h8 | h8
    · have e16 : k % 16 = 1 ∨ k % 16 = 9 := by
        have e := Nat.mod_mod_of_dvd k (show 8 ∣ 16 by decide)
        omega
      rcases e16 with h16 | h16
      · have e32 : k % 32 = 1 ∨ k % 32 = 17 := by
          have e := Nat.mod_mod_of_dvd k (show 16 ∣ 32 by decide)
          omega
        rcases e32 with h32 | h32
        · have e64 : k % 64 = 1 ∨ k % 64 = 33 := by
            have e := Nat.mod_mod_of_dvd k (show 32 ∣ 64 by decide)
            omega
          rcases e64 with h64 | h64
          · exact hit_class (p := 6700417) (m := 64) (r := 1) hb
              (by rw [← Nat.mod_mod_of_dvd k (show 64 ∣ 64 by decide), h64])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
          · exact hit_class (p := 641) (m := 64) (r := 33) hb
              (by rw [← Nat.mod_mod_of_dvd k (show 64 ∣ 64 by decide), h64])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
        · exact hit_class (p := 65537) (m := 32) (r := 17) hb
            (by rw [← Nat.mod_mod_of_dvd k (show 32 ∣ 32 by decide), h32])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
      · exact hit_class (p := 257) (m := 16) (r := 9) hb
          (by rw [← Nat.mod_mod_of_dvd k (show 16 ∣ 16 by decide), h16])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
    · exact hit_class (p := 17) (m := 8) (r := 5) hb
        (by rw [← Nat.mod_mod_of_dvd k (show 8 ∣ 8 by decide), h8])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
  · have e12 : k % 12 = 3 ∨ k % 12 = 7 ∨ k % 12 = 11 := by
      have e := Nat.mod_mod_of_dvd k (show 4 ∣ 12 by decide)
      omega
    rcases e12 with h12 | h12 | h12
    · have e60 : k % 60 = 3 ∨ k % 60 = 15 ∨ k % 60 = 27 ∨ k % 60 = 39 ∨ k % 60 = 51 := by
        have e := Nat.mod_mod_of_dvd k (show 12 ∣ 60 by decide)
        omega
      rcases e60 with h60 | h60 | h60 | h60 | h60
      · exact hit_class (p := 1321) (m := 60) (r := 3) hb
          (by rw [← Nat.mod_mod_of_dvd k (show 60 ∣ 60 by decide), h60])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
      · exact hit_class (p := 31) (m := 5) (r := 0) hb
          (by rw [← Nat.mod_mod_of_dvd k (show 5 ∣ 60 by decide), h60])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
      · exact hit_class (p := 151) (m := 15) (r := 12) hb
          (by rw [← Nat.mod_mod_of_dvd k (show 15 ∣ 60 by decide), h60])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
      · have e420 : k % 420 = 39 ∨ k % 420 = 99 ∨ k % 420 = 159 ∨ k % 420 = 219 ∨ k % 420 = 279 ∨ k % 420 = 339 ∨ k % 420 = 399 := by
          have e := Nat.mod_mod_of_dvd k (show 60 ∣ 420 by decide)
          omega
        rcases e420 with h420 | h420 | h420 | h420 | h420 | h420 | h420
        · exact hit_class (p := 337) (m := 21) (r := 18) hb
            (by rw [← Nat.mod_mod_of_dvd k (show 21 ∣ 420 by decide), h420])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
        · exact hit_class (p := 113) (m := 28) (r := 15) hb
            (by rw [← Nat.mod_mod_of_dvd k (show 28 ∣ 420 by decide), h420])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
        · exact hit_class (p := 14449) (m := 84) (r := 75) hb
            (by rw [← Nat.mod_mod_of_dvd k (show 84 ∣ 420 by decide), h420])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
        · exact hit_class (p := 127) (m := 7) (r := 2) hb
            (by rw [← Nat.mod_mod_of_dvd k (show 7 ∣ 420 by decide), h420])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
        · exact hit_class (p := 29191) (m := 105) (r := 69) hb
            (by rw [← Nat.mod_mod_of_dvd k (show 105 ∣ 420 by decide), h420])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
        · exact hit_class (p := 281) (m := 70) (r := 59) hb
            (by rw [← Nat.mod_mod_of_dvd k (show 70 ∣ 420 by decide), h420])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
        · exact hit_class (p := 71) (m := 35) (r := 14) hb
            (by rw [← Nat.mod_mod_of_dvd k (show 35 ∣ 420 by decide), h420])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
      · exact hit_class (p := 41) (m := 20) (r := 11) hb
          (by rw [← Nat.mod_mod_of_dvd k (show 20 ∣ 60 by decide), h60])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
    · have e24 : k % 24 = 7 ∨ k % 24 = 19 := by
        have e := Nat.mod_mod_of_dvd k (show 12 ∣ 24 by decide)
        omega
      rcases e24 with h24 | h24
      · have e48 : k % 48 = 7 ∨ k % 48 = 31 := by
          have e := Nat.mod_mod_of_dvd k (show 24 ∣ 48 by decide)
          omega
        rcases e48 with h48 | h48
        · exact hit_class (p := 97) (m := 48) (r := 7) hb
            (by rw [← Nat.mod_mod_of_dvd k (show 48 ∣ 48 by decide), h48])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
        · exact hit_class (p := 673) (m := 48) (r := 31) hb
            (by rw [← Nat.mod_mod_of_dvd k (show 48 ∣ 48 by decide), h48])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
      · exact hit_class (p := 241) (m := 24) (r := 19) hb
          (by rw [← Nat.mod_mod_of_dvd k (show 24 ∣ 24 by decide), h24])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)
    · exact hit_class (p := 7) (m := 3) (r := 2) hb
        (by rw [← Nat.mod_mod_of_dvd k (show 3 ∣ 12 by decide), h12])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by decide)

lemma square_family (b : ℕ)
    (hb : b ≡ 3896845303873881175159314620808887046066972469809 [MOD 2794789825832388197218264652184290186627445374409052562]) (hl : 6700418 < b) :
    Odd (b ^ 2) ∧ ∀ k : ℕ, 0 < k →
      1 < b ^ 2 * 2 ^ k - 1 ∧ ¬ Nat.Prime (b ^ 2 * 2 ^ k - 1) := by
  have ho : Odd b := Nat.odd_iff.mpr (hb.of_dvd (show 2 ∣ 2794789825832388197218264652184290186627445374409052562 by decide))
  refine ⟨ho.pow, ?_⟩
  intro k hk
  rcases Nat.mod_two_eq_zero_or_one k with he|he
  · have eq : k = 2 * (k/2) := by omega
    rw [eq]
    exact even_term b _ (by omega)
  · have hh : b ≤ b ^ 2 * 2 ^ k :=
      le_trans (Nat.le_self_pow (by decide) _) (Nat.le_mul_of_pos_right _ (by positivity))
    exact ⟨by omega, odd_term hb hl he⟩

lemma choose_root (B M N K : ℕ) (hM : 0 < M) :
    ∃ b : ℕ, K < b ∧ b ≡ B [MOD M] ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ M → p ∣ (2 ^ 6720) ^ N.factorial - 1 → p ∣ b := by
  let z : ℕ := (2 ^ 6720) ^ N.factorial - 1
  have hz : z ≠ 0 := by
    have : 1 < (2 ^ 6720 : ℕ) ^ N.factorial :=
      one_lt_pow₀ (one_lt_pow₀ (by decide) (by decide)) (Nat.factorial_pos _).ne'
    unfold z
    omega
  let S := z.primeFactors.filter (fun p => ¬ p ∣ M)
  let U := ∏ p ∈ S, p
  have hu : 0 < U := Finset.prod_pos fun p hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
  have co : M.Coprime U := by
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro p hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
    exact ((Nat.mem_primeFactors.mp hp1).1.coprime_iff_not_dvd.mpr hp2).symm
  obtain ⟨c,hc,hc'⟩ := Nat.chineseRemainder co B 0
  let v := M * U * (K+1)
  have hm : M ∣ v := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd : U ∣ v := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨c+v, ?_, ?_, ?_⟩
  · have : K+1 ≤ v := Nat.le_mul_of_pos_left _ (Nat.mul_pos hM hu)
    omega
  · simpa only [add_zero] using hc.add (Nat.modEq_zero_iff_dvd.mpr hm)
  · intro p hp hpm hpz
    have hpu : p ∣ U := Finset.dvd_prod_of_mem (fun i : ℕ => i)
      (show p ∈ S from Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpz,hz⟩,hpm⟩)
    exact dvd_trans hpu (dvd_add (Nat.modEq_zero_iff_dvd.mp hc') hd)

lemma exponent_step (t : ℕ) :
    2 ^ (4 + 6720*t) ≡ 2 ^ 4 [MOD 2794789825832388197218264652184290186627445374409052562] := by
  induction t with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; exact Nat.ModEq.refl _
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
    exact (ih.mul_right _).trans (by decide +kernel)

lemma excluded {b p t : ℕ} (hp : p.Prime) (hb : b ≡ 3896845303873881175159314620808887046066972469809 [MOD 2794789825832388197218264652184290186627445374409052562])
    (h : p ∣ b ^ 2 * 2 ^ (4 + 6720*t) - 1) :
    ¬ p ∣ 2794789825832388197218264652184290186627445374409052562 := by
  intro hd
  have hval := (hb.pow 2).mul (exponent_step t)
  have heq : 1 ≡ b ^ 2 * 2 ^ (4 + 6720*t) [MOD p] := by
    have hb0 : b ≠ 0 := by
      intro hz
      subst b
      revert hb
      decide +kernel
    exact (Nat.modEq_iff_dvd' (Nat.mul_pos (by positivity) (by positivity))).mpr h
  have hc : Nat.Coprime (3896845303873881175159314620808887046066972469809 ^ 2 * 2 ^ 4 - 1)
      2794789825832388197218264652184290186627445374409052562 := by decide +kernel
  have hc' := Nat.Coprime.of_dvd_right hd hc
  exact (hp.coprime_iff_not_dvd.mp hc'.symm) ((Nat.modEq_iff_dvd' (by decide +kernel)).mp
    (heq.trans (hval.of_dvd hd)))

lemma hit_mod {b p t : ℕ} (hb : 0 < b) (h : p ∣ b ^ 2 * 2 ^ (4 + 6720*t) - 1) :
    ((b : ZMod p) ^ 2 * 2 ^ 4) * ((2 : ZMod p) ^ 6720) ^ t = 1 := by
  have he : b ^ 2 * 2 ^ (4 + 6720*t) ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' (Nat.mul_pos (by positivity) (by positivity))).mpr h).symm
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_add, pow_mul,
    mul_assoc] using hcast

lemma good_order {p : ℕ} (hp : p.Prime) (h2 : ¬ p ∣ 2) :
    IsOfFinOrder ((2 : ZMod p) ^ 6720) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (2 : ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp h2)
  have hd : orderOf ((2 : ZMod p) ^ 6720) ∣ p-1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one (pow_ne_zero _ hz))
  exact orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd (by have := hp.two_le; omega))

lemma one_class {b p t u : ℕ} (hb : 0 < b) (hp : p.Prime) (h2 : ¬ p ∣ 2)
    (ht : p ∣ b ^ 2 * 2 ^ (4 + 6720*t) - 1)
    (hu : p ∣ b ^ 2 * 2 ^ (4 + 6720*u) - 1) :
    t ≡ u [MOD orderOf ((2 : ZMod p) ^ 6720)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (good_order hp h2).pow_eq_pow_iff_modEq.mp
  have hne : (b : ZMod p)^2 * 2^4 ≠ 0 := by
    intro hz
    have h := hit_mod hb ht
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  exact mul_left_cancel₀ hne ((hit_mod hb ht).trans (hit_mod hb hu).symm)

lemma long_period {b p N t : ℕ} (hb : 0 < b) (hp : p.Prime)
    (hc : b ≡ 3896845303873881175159314620808887046066972469809 [MOD 2794789825832388197218264652184290186627445374409052562])
    (hd : ∀ r : ℕ, r.Prime → ¬ r ∣ 2794789825832388197218264652184290186627445374409052562 →
      r ∣ (2 ^ 6720) ^ N.factorial - 1 → r ∣ b)
    (ht : p ∣ b ^ 2 * 2 ^ (4 + 6720*t) - 1) :
    N < orderOf ((2 : ZMod p) ^ 6720) := by
  have hpm := excluded hp hc ht
  have h2 : ¬ p ∣ 2 := fun h => hpm (dvd_trans h (by decide))
  by_contra! h
  have hdv := Nat.dvd_factorial (orderOf_pos_iff.mpr (good_order hp h2)) h
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hdv
  have he : 1 ≡ (2 ^ 6720) ^ N.factorial [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hpow.symm
  have hpb := hd p hp hpm ((Nat.modEq_iff_dvd' (Nat.pow_pos (by positivity))).mp he)
  have hdiv : p ∣ b ^ 2 * 2 ^ (4 + 6720*t) :=
    dvd_mul_of_dvd_left (dvd_pow hpb (by decide)) _
  have hh : 1 ≡ b ^ 2 * 2 ^ (4 + 6720*t) [MOD p] :=
    (Nat.modEq_iff_dvd' (Nat.mul_pos (by positivity) (by positivity))).mpr ht
  exact hp.not_dvd_one ((hh.dvd_iff dvd_rfl).mpr hdiv)

lemma cover_transfer (b N : ℕ) (hb : 0 < b)
    (hc : b ≡ 3896845303873881175159314620808887046066972469809 [MOD 2794789825832388197218264652184290186627445374409052562])
    (hd : ∀ r : ℕ, r.Prime → ¬ r ∣ 2794789825832388197218264652184290186627445374409052562 →
      r ∣ (2 ^ 6720) ^ N.factorial - 1 → r ∣ b)
    (cover : ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
        ∀ k : ℕ, 0 < k → ∃ p ∈ S, p ∣ b ^ 2 * 2 ^ k - 1) :
    ∃ (T : Finset ℕ) (r : ℕ → ℕ),
      (∀ p ∈ T, p.Prime ∧ N < orderOf ((2 : ZMod p) ^ 6720)) ∧
      ∀ t : ℕ, ∃ p ∈ T, t ≡ r p [MOD orderOf ((2 : ZMod p) ^ 6720)] := by
  classical
  obtain ⟨S, hs, he⟩ := cover
  let T := S.filter fun p => ∃ t : ℕ, p ∣ b ^ 2 * 2 ^ (4 + 6720*t) - 1
  have hit (p : ℕ) (h : p ∈ T) : ∃ t : ℕ, p ∣ b ^ 2 * 2 ^ (4 + 6720*t) - 1 :=
    (Finset.mem_filter.mp h).2
  choose! r hr using hit
  refine ⟨T,r,?_,?_⟩
  · intro p h
    have hp := hs p (Finset.mem_filter.mp h).1
    exact ⟨hp, long_period hb hp hc hd (hr p h)⟩
  · intro t
    obtain ⟨p,hps,hpt⟩ := he (4 + 6720*t) (by omega)
    have hp := hs p hps
    have hm : p ∈ T := Finset.mem_filter.mpr ⟨hps,t,hpt⟩
    have h2 : ¬ p ∣ 2 := fun h => excluded hp hc hpt (dvd_trans h (by decide))
    exact ⟨p,hm,one_class hb hp h2 hpt (hr p hm)⟩

lemma scale_weight (m : ℕ) (hm : 1 < m) :
    (2 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * ((m.primeFactors.sup id : ℕ) : ℝ)) ≤
      47040 * ((2 : ℝ) ^ (6720*m).primeFactors.card /
        (((6720*m : ℕ) : ℝ) * (((6720*m).primeFactors.sup id : ℕ) : ℝ))) := by
  have hm0 : m ≠ 0 := by omega
  have hs : m.primeFactors ⊆ (6720*m).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left _ _) (by positivity)
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm.ne'
  have hp1 : p ≤ m.primeFactors.sup id :=
    Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm0⟩)
  have hp2 : p ≤ (6720*m).primeFactors.sup id :=
    Finset.le_sup (f := id) (hs (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm0⟩))
  have hx : 0 < m.primeFactors.sup id := hp.pos.trans_le hp1
  have hy : 0 < (6720*m).primeFactors.sup id := hp.pos.trans_le hp2
  have hg : (6720*m).primeFactors.sup id ≤ 7 * (m.primeFactors.sup id) := by
    rw [Nat.primeFactors_mul (by decide) hm0]
    refine Finset.sup_le fun q hq => ?_
    change q ≤ _
    rcases Finset.mem_union.mp hq with hq | hq
    · have hl : q ≤ (6720 : ℕ).primeFactors.sup id := Finset.le_sup (f := id) hq
      have : (6720 : ℕ).primeFactors.sup id ≤ 7 := by decide +kernel
      omega
    · have : q ≤ m.primeFactors.sup id := Finset.le_sup (f := id) hq
      omega
  have hu : (2 : ℝ) ^ m.primeFactors.card ≤ (2 : ℝ) ^ (6720*m).primeFactors.card :=
    pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hs)
  have hv : ((6720*m : ℕ) : ℝ) * (((6720*m).primeFactors.sup id : ℕ) : ℝ) ≤
      47040 * ((m : ℝ) * ((m.primeFactors.sup id : ℕ) : ℝ)) := by
    have hj : (((6720*m).primeFactors.sup id : ℕ) : ℝ) ≤ 7 * ((m.primeFactors.sup id : ℕ) : ℝ) := by
      exact_mod_cast hg
    push_cast
    calc
      _ ≤ 6720 * (m : ℝ) * (7 * ((m.primeFactors.sup id : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_assoc (47040 : ℝ), mul_left_comm (47040 : ℝ)]
  exact mul_le_mul hu hv (by positivity) (by positivity)

lemma divides_mersenne {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hd : orderOf ((2 : ZMod p) ^ 6720) ∣ m) :
    p ∈ (2 ^ (6720*m) - 1 : ℕ).primeFactors := by
  have h : 1 < (2 : ℕ) ^ (6720*m) := one_lt_pow₀ (by decide) (by positivity)
  refine Nat.mem_primeFactors.mpr ⟨hp,(Nat.modEq_iff_dvd' h.le).mp ?_,by omega⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  exact (orderOf_dvd_iff_pow_eq_one.mp hd).symm

-- A pair of covering primes with joint period m belongs to the square
-- of the prime support of 2^(6720*m)-1. Count it there only once.
lemma sum_bound (T : Finset ℕ) (d : ℕ → ℕ)
    (hd : ∀ p ∈ T, d p = orderOf ((2 : ZMod p) ^ 6720))
    (ht : ∀ p ∈ T, p.Prime ∧ 1 < d p) :
    let L : ℕ × ℕ → ℕ := fun u => Nat.lcm (d u.1) (d u.2)
    let w : ℕ → ℝ := fun m =>
      (2 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * ((m.primeFactors.sup id : ℕ) : ℝ))
    ∑ u ∈ T ×ˢ T, w (L u) ≤
      47040 * ∑ n ∈ (T ×ˢ T).image (fun u => 6720 * L u),
        (((2 ^ n - 1 : ℕ).primeFactors.card : ℝ) ^ 2) * w n := by
  intro L w
  let I := T ×ˢ T
  let g : ℕ × ℕ → ℕ := fun u => 6720 * L u
  have hpos (u : ℕ × ℕ) (hu : u ∈ I) : 1 < L u := by
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hu
    have hx := (ht u.1 h1).2
    have hy := (ht u.2 h2).2
    exact hx.trans_le (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega))
      (Nat.dvd_lcm_left _ _))
  have hg : ∀ u ∈ I, g u ∈ I.image g := fun u h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to hg (fun u => w (L u)), Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  let F := I.filter (fun u => g u = n)
  let P := (2 ^ n - 1 : ℕ).primeFactors
  have hsub : F ⊆ P ×ˢ P := by
    intro u hu
    obtain ⟨hui,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hui
    have hm : 0 < L u := lt_trans Nat.zero_lt_one (hpos u hui)
    apply Finset.mem_product.mpr
    unfold P
    rw [← he]
    constructor
    · exact divides_mersenne (ht u.1 h1).1 hm (by rw [← hd u.1 h1]; exact Nat.dvd_lcm_left _ _)
    · exact divides_mersenne (ht u.2 h2).1 hm (by rw [← hd u.2 h2]; exact Nat.dvd_lcm_right _ _)
  have hcard : (F.card : ℝ) ≤ (P.card : ℝ)^2 := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_product, ← pow_two] at h
    exact_mod_cast h
  have hw : 0 ≤ w n := by unfold w; positivity
  calc
    ∑ u ∈ F, w (L u) ≤ ∑ _u ∈ F, 47040 * w n := by
      refine Finset.sum_le_sum fun u hu => ?_
      obtain ⟨hui,he⟩ := Finset.mem_filter.mp hu
      rw [← he]
      exact scale_weight (L u) (hpos u hui)
    _ = (F.card : ℝ) * (47040 * w n) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P.card : ℝ)^2 * (47040 * w n) := by gcongr
    _ = 47040 * ((P.card : ℝ)^2 * w n) := by ring

lemma large_period_obstruction (h1 : H1) (h2 : H2) :
    ∃ N : ℕ, ∀ (T : Finset ℕ) (r : ℕ → ℕ),
      (∀ p ∈ T, p.Prime ∧ N < orderOf ((2 : ZMod p) ^ 6720)) →
      ¬ ∀ t : ℕ, ∃ p ∈ T, t ≡ r p [MOD orderOf ((2 : ZMod p) ^ 6720)] := by
  obtain ⟨c,hc,hcost⟩ := h2
  let d : ℕ → ℕ := fun p => orderOf ((2 : ZMod p) ^ 6720)
  let w : ℕ → ℝ := fun m =>
    (2 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * ((m.primeFactors.sup id : ℕ) : ℝ))
  let f : ℕ → ℝ := fun n => (((2 ^ n - 1 : ℕ).primeFactors.card : ℝ)^2) * w n
  have hsum : Summable f := h1
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hsum (c / 47040) (by positivity)
  let N := S.sup id + 1
  refine ⟨N, ?_⟩
  intro T r hT hcover
  have hlarge (p : ℕ) (hp : p ∈ T) : N < d p := (hT p hp).2
  have hmin (p : ℕ) (hp : p ∈ T) : 1 < d p := by
    have := hlarge p hp
    unfold N at this
    omega
  let L : ℕ × ℕ → ℕ := fun u => Nat.lcm (d u.1) (d u.2)
  let U := (T ×ˢ T).image fun u => 6720 * L u
  have hdis : Disjoint U S := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn hs
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hu
    have hx := hlarge u.1 h₁
    have hy := hlarge u.2 h₂
    have hle : d u.1 ≤ L u := Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega))
      (Nat.dvd_lcm_left _ _)
    have htop : 6720 * L u ≤ S.sup id := Finset.le_sup (f := id) hs
    unfold N at hx
    omega
  have htail := hS U hdis
  have hl : c ≤ 47040 * ∑ n ∈ U, f n :=
    (hcost T d r hmin hcover).trans
      (sum_bound T d (fun _ _ => rfl) (fun p hp => ⟨(hT p hp).1, hmin p hp⟩))
  rw [Real.norm_eq_abs] at htail
  linarith [le_abs_self (∑ n ∈ U, f n)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a101036.main := by
  intro h1 h2
  obtain ⟨N,hN⟩ := large_period_obstruction h1 h2
  refine Set.infinite_of_forall_exists_gt fun K => ?_
  obtain ⟨b,hb,hc,hd⟩ := choose_root
    3896845303873881175159314620808887046066972469809
    2794789825832388197218264652184290186627445374409052562 N (K + 6700418) (by decide)
  have hl : K < b ^ 2 := lt_of_lt_of_le (by omega : K < b) (Nat.le_self_pow (by decide) _)
  refine ⟨b^2, ⟨square_family b hc (by omega), ?_⟩, hl⟩
  intro h
  obtain ⟨T,r,hT,hcover⟩ := cover_transfer b N (by omega) hc hd h
  exact hN T r hT hcover

end OMA.R_oeis_a101036_R1
