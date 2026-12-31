import OMAReductions.R_oeis_a374911_R2

-- Step oeis-a374911.R2.H1: hypothesis H1 of reduction oeis-a374911.R2
-- Credit: @Valdemar1703

/-!
Admissible chains for A374911, following the affine pattern of nunukim and
the separation into local certificates and Dickson by Qwert-ly.
The argument below does not assume any simultaneous-prime conjecture.
-/

namespace LocalChains
open Finset
open scoped BigOperators

/-- Solve one linear congruence with an invertible multiplier. -/
lemma solveMod {k m : ℕ} (hm : 0 < m) (hk : k.Coprime m) (b : ℕ) :
    ∃ x : ℕ, k * x ≡ b [MOD m] := by
  let : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime k hk
  refine ⟨((↑(u⁻¹) : ZMod m) * b).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
  change (↑u : ZMod m) * (↑(u⁻¹) * b) = b
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-- At each prime power in the factorial either the external power of k
pays for it, or we translate the progression to consecutive integers. -/
lemma facAP (n k b : ℕ) :
    n.factorial ∣ k ^ n * ∏ j ∈ range n, (b + j * k) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  by_cases h : p ∣ k
  · have he' := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp he
    have hle : e ≤ n := he'.trans ((Nat.factorization_factorial_le_div_pred hp n).trans
      (Nat.div_le_self _ _))
    exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd h e).trans (pow_dvd_pow k hle)) _
  · obtain ⟨x, hx⟩ := solveMod (pow_pos hp.pos e)
      ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right e) b
    have hd := he.trans (Nat.factorial_dvd_ascFactorial x n)
    rw [Nat.ascFactorial_eq_prod_range] at hd
    apply dvd_mul_of_dvd_right
    have hc : (∏ j ∈ range n, (b + j * k)) ≡
        ∏ j ∈ range n, k * (x + j) [MOD p ^ e] := by
      apply Nat.ModEq.prod
      intro j _
      rw [mul_add, mul_comm k j]
      exact hx.symm.add_right _
    rw [hc.dvd_iff (dvd_refl _), prod_mul_distrib]
    exact dvd_mul_of_dvd_right hd _

lemma quotientAP (n k b : ℕ) (hk : 0 < k) (hb : 0 < b) (hb' : b ≤ k) :
    ∃ z : ℕ, 0 < z ∧ z ≤ k ^ n * k ^ n ∧
      ∀ p : ℕ, p.Prime → n < p → (∃ j < n, p = b + j * k) → p ∣ z := by
  obtain ⟨z, hz⟩ := facAP n k b
  refine ⟨z, ?_, ?_, ?_⟩
  · have hpos : 0 < k ^ n * ∏ j ∈ range n, (b + j * k) :=
      mul_pos (pow_pos hk n) (prod_pos fun _ _ => by omega)
    rw [hz] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  · apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
    rw [← hz]
    have hbound : (∏ j ∈ range n, (b + j * k)) ≤ n.factorial * k ^ n := by
      calc
        _ ≤ ∏ j ∈ range n, (j + 1) * k := by
          apply prod_le_prod' (fun j _ => ?_)
          rw [add_mul, one_mul, add_comm]
          exact Nat.add_le_add_left hb' _
        _ = _ := by rw [prod_mul_distrib, prod_range_add_one_eq_factorial, prod_const, card_range]
    exact (Nat.mul_le_mul_left _ hbound).trans_eq (by ring)
  · rintro p hp hpn ⟨j, hj, hj'⟩
    apply (hp.coprime_factorial_of_lt hpn).dvd_of_dvd_mul_left
    rw [← hz]
    exact dvd_mul_of_dvd_right (hj' ▸ dvd_prod_of_mem (fun i => b + i * k) (mem_range.mpr hj)) _

open Real in
lemma logProducts {s : Finset ℕ} {z : ℕ} (hz : 0 < z)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ∣ z) :
    ∑ p ∈ s, log (p : ℝ) ≤ log z := by
  have hsub : s ⊆ z.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hs p hp).1, (hs p hp).2, hz.ne'⟩
  have hd := dvd_trans (prod_dvd_prod_of_subset _ _ (fun j => j) hsub) (Nat.prod_primeFactors_dvd z)
  have he : ∀ p ∈ s, 0 < (p : ℝ) := fun p hp => by exact_mod_cast (hs p hp).1.pos
  rw [← log_prod (fun p hp => (he p hp).ne')]
  apply log_le_log (prod_pos he)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hz hd)

open Real

lemma logNat (n : ℕ) : 0 ≤ log (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  exact log_nonneg (by exact_mod_cast hn)

/-- Weighted Chebyshev bound in any single residue class. -/
lemma logAP {s : Finset ℕ} {k X : ℕ} (hk : 0 < k)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ X)
    (hc : ∀ p ∈ s, ∀ q ∈ s, p ≡ q [MOD k]) :
    ∑ p ∈ s, log (p : ℝ) ≤ (4 + 2 * log k) * ((X : ℝ) / k + 1) := by
  have hp0 : 0 ≤ 4 + 2 * log (k : ℝ) := by linarith [logNat k]
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [sum_empty]
    positivity
  let n := X / k + 1
  let b := (a - 1) % k + 1
  obtain ⟨z, hz, hz', hdiv⟩ := quotientAP n k b hk (Nat.succ_pos _) (Nat.mod_lt _ hk)
  rw [← sum_filter_add_sum_filter_not s (fun p => p ≤ n)]
  have hsmall : ∑ p ∈ s with p ≤ n, log (p : ℝ) ≤ 4 * (n : ℝ) := by
    calc
      _ ≤ ∑ p ∈ n.primesLE, log (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hp, hn⟩ := mem_filter.mp hp
          exact Nat.mem_primesLE.mpr ⟨hn, (hs p hp).1⟩
        · exact fun p _ _ => logNat p
      _ = _ := (Chebyshev.theta_eq_sum_primesLE_log n).symm
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) (Nat.cast_nonneg n)
  have hlarge : ∑ p ∈ s with ¬ p ≤ n, log (p : ℝ) ≤ 2 * log k * n := by
    calc
      _ ≤ log z := by
        apply logProducts hz
        intro p hp
        obtain ⟨hp, hnp⟩ := mem_filter.mp hp
        obtain ⟨pp, hX⟩ := hs p hp
        refine ⟨pp, hdiv p pp (lt_of_not_ge hnp) ⟨(p-1) / k,
          Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), ?_⟩⟩
        have hpre : (p - 1) % k = (a - 1) % k := by
          apply Nat.ModEq.add_right_cancel' 1
          rw [Nat.sub_add_cancel pp.one_lt.le, Nat.sub_add_cancel (hs a ha).1.one_lt.le]
          exact hc p hp a ha
        unfold b
        rw [← hpre, mul_comm]
        have := Nat.mod_add_div (p-1) k
        have := pp.pos
        omega
      _ ≤ log ((k : ℝ) ^ n * (k : ℝ) ^ n) :=
        log_le_log (by exact_mod_cast hz) (by exact_mod_cast hz')
      _ = _ := by
        rw [log_mul (by positivity) (by positivity), log_pow]
        ring
  refine (add_le_add hsmall hlarge).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_left _ hp0
  simp only [n, Nat.cast_add, Nat.cast_one]
  exact add_le_add_left Nat.cast_div_le _

lemma primeFactorCount {z l : ℕ} (hz : 0 < z) (hl : z ≤ 2 ^ l) :
    z.primeFactors.card ≤ l := by
  have h : 2 ^ z.primeFactors.card ≤ z := by
    calc
      _ = ∏ _i ∈ z.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ i ∈ z.primeFactors, i :=
        prod_le_prod' fun i hi => (Nat.mem_primeFactors.mp hi).1.two_le
      _ ≤ _ := Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd z)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans hl)

noncomputable def cycle (p : ℕ) := orderOf (3 : ZMod p)

lemma primeThree {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) : Nat.Coprime p 3 :=
  hp.coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd (by decide) h).not_gt h3

lemma cycleRange {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    0 < cycle p ∧ cycle p < p := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (3 : ZMod p) ≠ 0 := by
    have := hp.coprime_iff_not_dvd.mp (primeThree hp h3)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp this
  have hd : cycle p ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hn
  have hpos : 0 < p - 1 := by omega
  exact ⟨Nat.pos_of_dvd_of_pos hd hpos, (Nat.le_of_dvd hpos hd).trans_lt (by omega)⟩

lemma cycleFactor {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    p ∈ (3 ^ cycle p - 1).primeFactors := by
  have h1 : 1 < 3 ^ cycle p := one_lt_pow₀ (by decide) (cycleRange hp h3).1.ne'
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, by omega⟩
  rw [← Nat.modEq_iff_dvd' h1.le, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact (pow_orderOf_eq_one (3 : ZMod p)).symm

lemma badClass {p m n u : ℕ} (hp : Nat.Prime p) (h3 : 3 < p)
    (hm : m ≡ 1 [MOD p]) (hn : n ≡ 1 [MOD p])
    (hmu : p ∣ 3 ^ m + u) (hnu : p ∣ 3 ^ n + u) :
    m ≡ n [MOD p * cycle p] := by
  obtain ⟨hc, hcp⟩ := cycleRange hp h3
  have hco : Nat.Coprime p (cycle p) :=
    hp.coprime_iff_not_dvd.mpr fun h => hcp.not_ge (Nat.le_of_dvd hc h)
  refine (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨hm.trans hn.symm, ?_⟩
  let a := ZMod.unitOfCoprime 3 (primeThree hp h3).symm
  have ha : (↑a : ZMod p) = 3 := by simp [a]
  unfold cycle
  rw [← ha, orderOf_units, ← pow_eq_pow_iff_modEq]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ha]
  have he : 3 ^ m ≡ 3 ^ n [MOD p] := Nat.ModEq.add_right_cancel' u
    ((Nat.modEq_zero_iff_dvd.mpr hmu).trans (Nat.modEq_zero_iff_dvd.mpr hnu).symm)
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he

/-- Group the primes by their order. There are at most 2r of order r. -/
lemma sumCycles {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 < p) :
    ∑ p ∈ s, 1 / (cycle p : ℝ) ^ 3 ≤ 2 * ∑' r : ℕ, 1 / (r : ℝ) ^ 2 := by
  let R := s.image cycle
  have hmaps : ∀ i ∈ s, cycle i ∈ R := fun i hi => mem_image_of_mem cycle hi
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hsum : Summable (fun r : ℕ => 1 / (r : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum R (by intros; positivity)) (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
  have hr0 := (cycleRange (hs p hp).1 (hs p hp).2).1
  let r := cycle p
  let T := s.filter (fun q => cycle q = r)
  have hsub : T ⊆ (3 ^ r - 1).primeFactors := by
    intro q hq
    obtain ⟨hq, he⟩ := mem_filter.mp hq
    rw [← he]
    exact cycleFactor (hs q hq).1 (hs q hq).2
  have hc : T.card ≤ 2 * r := by
    apply (card_le_card hsub).trans
    apply primeFactorCount
    · exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hr0.ne')
    rw [pow_mul]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by decide) _)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr0
  calc
    _ = ∑ _q ∈ T, 1 / (r : ℝ) ^ 3 := by
      apply sum_congr rfl
      intro q hq
      rw [(mem_filter.mp hq).2]
    _ = T.card * (1 / (r : ℝ) ^ 3) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (r : ℝ) * (1 / (r : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = 2 * (1 / (r : ℝ) ^ 2) := by field_simp

lemma splitWeight {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    x * x / (x ^ 8 * r) ≤ 1 / x ^ 9 + 1 / r ^ 3 := by
  rcases le_total (x ^ 3) r with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    field_simp
    exact h
  · apply le_add_of_nonneg_of_le (by positivity)
    have h' := pow_le_pow_left₀ hr.le h 2
    rw [← pow_mul] at h'
    field_simp
    exact h'

lemma logWeight {B p r : ℝ} (hB : 0 ≤ B) (h1 : 1 ≤ p) (hbp : B ≤ p)
    (hr : 0 < r) (hrp : r ≤ p) :
    B ^ (1 / 8 : ℝ) * ((4 + 2 * log (p * r)) / (p * r)) ≤
      36 * (1 / p ^ (9 / 8 : ℝ) + 1 / r ^ 3) := by
  let x := p ^ (1 / 8 : ℝ)
  have hp : 0 < p := by linarith
  have hx1 : 1 ≤ x := one_le_rpow h1 (by norm_num)
  have hx : 0 < x := by linarith
  have h8 : x ^ 8 = p := by
    unfold x
    rw [← rpow_mul_natCast hp.le]
    norm_num
  have h9 : x ^ 9 = p ^ (9 / 8 : ℝ) := by
    unfold x
    rw [← rpow_mul_natCast hp.le]
    norm_num
  have hw : 4 + 2 * log (p * r) ≤ 36 * x := by
    rw [log_mul hp.ne' hr.ne']
    have hlog : log p ≤ x / (1 / 8 : ℝ) := log_le_rpow_div hp.le (by norm_num)
    linarith [log_le_log hr hrp]
  have hsplit := splitWeight hx hr
  rw [h8, h9] at hsplit
  calc
    _ ≤ B ^ (1 / 8 : ℝ) * (36 * x / (p * r)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw (by positivity)) (by positivity)
    _ ≤ x * (36 * x / (p * r)) :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow hB hbp (by norm_num)) (by positivity)
    _ = 36 * (x * x / (p * r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsplit (by norm_num)

noncomputable def sieveC : ℝ :=
  36 * ((∑' n : ℕ, 1 / (n : ℝ) ^ (9 / 8 : ℝ)) + 2 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2)

lemma sieveC_nonneg : 0 ≤ sieveC := by
  unfold sieveC
  positivity

noncomputable def cost (p : ℕ) : ℝ :=
  (4 + 2 * log ((p : ℝ) * cycle p)) / ((p : ℝ) * cycle p)

lemma totalCost {s : Finset ℕ} {B : ℕ} (hB : 3 ≤ B)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ B < p) :
    ∑ p ∈ s, cost p ≤ sieveC / (B : ℝ) ^ (1 / 8 : ℝ) := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  rw [le_div_iff₀' (by positivity), mul_sum]
  have hs' : ∀ p ∈ s, Nat.Prime p ∧ 3 < p :=
    fun p hp => ⟨(hs p hp).1, hB.trans_lt (hs p hp).2⟩
  have H := sumCycles hs'
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (9 / 8 : ℝ)) :=
    summable_one_div_nat_rpow.mpr (by norm_num)
  calc
    _ ≤ ∑ p ∈ s, 36 * (1 / (p : ℝ) ^ (9 / 8 : ℝ) + 1 / (cycle p : ℝ) ^ 3) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h0, hh⟩ := cycleRange (hs' p hp).1 (hs' p hp).2
      exact logWeight hb.le (by exact_mod_cast (hs p hp).1.one_lt.le)
        (by exact_mod_cast (hs p hp).2.le) (by exact_mod_cast h0) (by exact_mod_cast hh.le)
    _ ≤ sieveC := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (hsum.sum_le_tsum s (by intros; positivity)) H)
        (by norm_num)

/-- Witness primes no larger than T squared. -/
lemma smallWitness {s : Finset ℕ} {u T B : ℕ} (hB : 3 ≤ B) (hT : 0 < T)
    (hs : ∀ m ∈ s, Nat.Prime m ∧ m ≤ T ^ 3)
    (f : ℕ → ℕ) (hf : ∀ m ∈ s, Nat.Prime (f m) ∧ B < f m ∧ f m ≤ T ^ 2 ∧
        m ≡ 1 [MOD f m] ∧ f m ∣ 3 ^ m + u) :
    ∑ m ∈ s, log (m : ℝ) ≤
      sieveC / (B : ℝ) ^ (1 / 8 : ℝ) * (T : ℝ) ^ 3 + (4 + 8 * log T) * (T : ℝ) ^ 2 := by
  let P := s.image f
  have hp : ∀ p ∈ P, Nat.Prime p ∧ B < p ∧ p ≤ T ^ 2 := by
    intro p h
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    exact ⟨(hf m hm).1, (hf m hm).2.1, (hf m hm).2.2.1⟩
  have hcard : P.card ≤ T ^ 2 := by
    have hsub : P ⊆ Icc 1 (T ^ 2) := fun p h =>
      mem_Icc.mpr ⟨(hp p h).1.pos, (hp p h).2.2⟩
    simpa using card_le_card hsub
  have hmaps : ∀ m ∈ s, f m ∈ P := fun m hm => mem_image_of_mem f hm
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ p ∈ P, (cost p * (T : ℝ) ^ 3 + (4 + 8 * log T)) := by
      apply sum_le_sum
      intro p h
      obtain ⟨pp, hbp, hpt⟩ := hp p h
      have h3 := hB.trans_lt hbp
      obtain ⟨hr, hrp⟩ := cycleRange pp h3
      let S := s.filter (fun m => f m = p)
      have key : ∀ m ∈ S, m ≡ 1 [MOD p] ∧ p ∣ 3 ^ m + u := by
        intro m hm
        obtain ⟨hm, he⟩ := mem_filter.mp hm
        rw [← he]
        exact (hf m hm).2.2.2
      have H := logAP (Nat.mul_pos pp.pos hr)
        (s := S) (X := T ^ 3) (fun m hm => hs m (mem_filter.mp hm).1)
        (fun m hm n hn => badClass pp h3 (key m hm).1 (key n hn).1 (key m hm).2 (key n hn).2)
      rw [Nat.cast_mul, Nat.cast_pow, mul_add, mul_one, mul_div_assoc', mul_comm _ ((T : ℝ) ^ 3),
        mul_div_assoc] at H
      refine H.trans (add_le_add (by unfold cost; exact le_of_eq (by ring)) ?_)
      have ht : (p : ℝ) * cycle p ≤ (T : ℝ) ^ 4 := by
        have hn := Nat.mul_le_mul hpt (hrp.le.trans hpt)
        rw [← pow_add] at hn
        exact_mod_cast hn
      have hlog := log_le_log (by positivity) ht
      rw [log_pow] at hlog
      push_cast at hlog
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mul_comm (P.card : ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (totalCost hB (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩)) (by positivity))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by linarith [logNat T]))

lemma threePrime {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    3 ^ p ≡ 3 [MOD p] := by
  have H := Nat.ModEq.pow_totient (primeThree hp h3).symm
  rw [Nat.totient_prime hp] at H
  simpa only [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, one_mul] using H.mul_right 3

lemma complement {p m T u : ℕ} (hp : Nat.Prime p) (h3 : 3 < p)
    (hm : Nat.Prime m) (hmT : m ≤ T ^ 3) (htp : T ^ 2 < p)
    (h1 : m ≡ 1 [MOD p]) (hu : p ∣ 3 ^ m + u) :
    let j := (m - 1) / p
    j ∈ Icc 1 T ∧ m = p * j + 1 ∧ p ∈ (3 ^ (j+1) + u).primeFactors := by
  let j := (m - 1) / p
  have hd := (Nat.modEq_iff_dvd' hm.one_lt.le).mp h1.symm
  have he : p * j = m - 1 := Nat.mul_div_cancel' hd
  have he' : m = p * j + 1 := by rw [he, Nat.sub_add_cancel hm.one_lt.le]
  have hpos : 0 < j := Nat.div_pos (Nat.le_of_dvd (by have := hm.one_lt; omega) hd) hp.pos
  have hj : j ≤ T := by
    by_contra! h
    have H := Nat.mul_lt_mul_of_lt_of_lt htp h
    rw [← pow_succ, show 2+1 = 3 by rfl, he] at H
    omega
  refine ⟨mem_Icc.mpr ⟨hpos, hj⟩, he', Nat.mem_primeFactors.mpr ⟨hp, ?_, by positivity⟩⟩
  have H : 3 ^ m ≡ 3 ^ (j+1) [MOD p] := by
    rw [he', pow_succ, pow_mul, pow_succ]
    exact ((threePrime hp h3).pow j).mul_right _
  exact ((H.add_right u).dvd_iff (dvd_refl _)).mp hu

lemma complementCount {j T u : ℕ} (hT : 0 < T) (hj : j ≤ T) (hu : u ≤ 6) :
    (3 ^ (j+1) + u).primeFactors.card ≤ 5 * T := by
  apply primeFactorCount (by positivity)
  have h1 : 3 ^ (j+1) ≤ 2 ^ (2 * (T+1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_succ hj)).trans
      (Nat.pow_le_pow_left (by decide) _)
  have h2 : u ≤ 2 ^ (2 * (T+1)) := by
    exact (hu.trans (by decide : 6 ≤ 2 ^ 3)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2 ^ (2 * (T+1)) + 2 ^ (2 * (T+1)) := Nat.add_le_add h1 h2
    _ = 2 ^ (2 * (T+1) + 1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- For larger witnesses p, group by j = (m-1)/p instead. -/
lemma largeWitness {s : Finset ℕ} {u T : ℕ} (hT : 0 < T) (hu : u ≤ 6)
    (hs : ∀ m ∈ s, Nat.Prime m ∧ m ≤ T ^ 3)
    (f : ℕ → ℕ) (hf : ∀ m ∈ s, Nat.Prime (f m) ∧ 3 < f m ∧ T ^ 2 < f m ∧
        m ≡ 1 [MOD f m] ∧ f m ∣ 3 ^ m + u) :
    ∑ m ∈ s, log (m : ℝ) ≤ 15 * log T * (T : ℝ) ^ 2 := by
  let g := fun m => (m - 1) / f m
  have H (m : ℕ) (hm : m ∈ s) :
      g m ∈ Icc 1 T ∧ m = f m * g m + 1 ∧ f m ∈ (3 ^ (g m+1) + u).primeFactors := by
    obtain ⟨pp, h3, htp, h1, hd⟩ := hf m hm
    exact complement pp h3 (hs m hm).1 (hs m hm).2 htp h1 hd
  rw [← sum_fiberwise_of_maps_to (fun m hm => (H m hm).1)]
  calc
    _ ≤ ∑ _j ∈ Icc 1 T, (5 * (T : ℝ)) * (3 * log T) := by
      apply sum_le_sum
      intro j hj
      let S := s.filter (fun m => g m = j)
      have HS (m : ℕ) (hm : m ∈ S) :
          m = f m * j + 1 ∧ f m ∈ (3 ^ (j+1) + u).primeFactors := by
        obtain ⟨hm, he⟩ := mem_filter.mp hm
        rw [← he]
        exact (H m hm).2
      have hc : S.card ≤ 5 * T := by
        refine (card_le_card_of_injOn f (fun m hm => (HS m hm).2) ?_).trans
          (complementCount hT (mem_Icc.mp hj).2 hu)
        intro m hm n hn he
        exact (HS m hm).1.trans (by rw [he]; exact (HS n hn).1.symm)
      have hsum : ∑ m ∈ S, log (m : ℝ) ≤ S.card • (3 * log T) := by
        apply sum_le_card_nsmul
        intro m hm
        obtain ⟨pp, hmT⟩ := hs m (mem_filter.mp hm).1
        have hle := log_le_log (by exact_mod_cast pp.pos : 0 < (m : ℝ))
          (by exact_mod_cast hmT : (m : ℝ) ≤ (T : ℝ) ^ 3)
        simpa [log_pow] using hle
      rw [nsmul_eq_mul] at hsum
      exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (mul_nonneg (by norm_num) (logNat T)))
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      ring

lemma badCube {s : Finset ℕ} {u T B : ℕ} (hB : 3 ≤ B) (hT : 0 < T) (hu : u ≤ 6)
    (hs : ∀ m ∈ s, Nat.Prime m ∧ m ≤ T ^ 3)
    (hbad : ∀ m ∈ s, ∃ p : ℕ, Nat.Prime p ∧ B < p ∧ m ≡ 1 [MOD p] ∧ p ∣ 3 ^ m + u) :
    ∑ m ∈ s, log (m : ℝ) ≤
      sieveC / (B : ℝ) ^ (1 / 8 : ℝ) * (T : ℝ) ^ 3 + (4 + 23 * log T) * (T : ℝ) ^ 2 := by
  choose! f hf using hbad
  rw [← sum_filter_add_sum_filter_not s (fun m => f m ≤ T ^ 2)]
  have H := smallWitness (u := u) hB hT
    (s := s.filter (fun m => f m ≤ T ^ 2)) (fun m hm => hs m (mem_filter.mp hm).1) f
    (fun m hm => by
      obtain ⟨hm, hle⟩ := mem_filter.mp hm
      obtain ⟨pp, hb, h1, hd⟩ := hf m hm
      exact ⟨pp, hb, hle, h1, hd⟩)
  have G := largeWitness hT hu
    (s := s.filter (fun m => ¬ f m ≤ T ^ 2)) (fun m hm => hs m (mem_filter.mp hm).1) f
    (fun m hm => by
      obtain ⟨hm, hle⟩ := mem_filter.mp hm
      obtain ⟨pp, hb, h1, hd⟩ := hf m hm
      exact ⟨pp, hB.trans_lt hb, lt_of_not_ge hle, h1, hd⟩)
  exact (add_le_add H G).trans_eq (by ring)

lemma nextCube (X : ℕ) (hX : 0 < X) : ∃ T : ℕ, 0 < T ∧ X ≤ T ^ 3 ∧ T ^ 3 ≤ 8 * X := by
  have hex : ∃ T : ℕ, X ≤ T ^ 3 := ⟨X, Nat.le_self_pow (by decide) X⟩
  let T := Nat.find hex
  have ht : X ≤ T ^ 3 := Nat.find_spec hex
  have hpos : 0 < T := by
    by_contra! h
    have hz : T = 0 := by omega
    rw [hz] at ht
    norm_num at ht
    omega
  refine ⟨T, hpos, ht, ?_⟩
  by_cases he : T = 1
  · rw [he]; omega
  have hprev : (T-1) ^ 3 < X := lt_of_not_ge (Nat.find_min hex (show T-1 < T by omega))
  calc
    _ ≤ (2 * (T-1)) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ = 8 * (T-1) ^ 3 := by rw [mul_pow]; rfl
    _ ≤ 8 * X := Nat.mul_le_mul_left _ hprev.le

noncomputable def badRatio (B : ℕ) : ℝ :=
  8 * (sieveC + 1) / (B : ℝ) ^ (1 / 8 : ℝ)

lemma badRatio_nonneg (B : ℕ) : 0 ≤ badRatio B := by
  unfold badRatio
  have := sieveC_nonneg
  positivity

lemma lowerOrder {y t : ℝ} (hy : 0 < y) (ht : 1 ≤ t) (h : (50 * y) ^ 2 ≤ t) :
    (4 + 23 * log t) * t ^ 2 ≤ t ^ 3 / y := by
  have ht0 : 0 < t := by linarith
  have hh : 50 * y ≤ √t := (le_sqrt (by positivity) ht0.le).mpr h
  have hs : 1 ≤ √t := one_le_sqrt.mpr ht
  have hl := log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← sqrt_eq_rpow] at hl
  have hb : (4 + 23 * log t) * y ≤ t := calc
    _ ≤ 50 * √t * y := mul_le_mul_of_nonneg_right (by linarith) hy.le
    _ = √t * (50 * y) := by ring
    _ ≤ √t * √t := mul_le_mul_of_nonneg_left hh (sqrt_nonneg t)
    _ = t := mul_self_sqrt ht0.le
  rw [le_div_iff₀ hy, mul_right_comm, pow_succ t 2, mul_comm (t ^ 2)]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg t)

/-- Weighted upper density of primes with a large witness. -/
lemma badBound {B u : ℕ} (hB : 3 ≤ B) (hu : u ≤ 6) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ s : Finset ℕ,
    (∀ m ∈ s, Nat.Prime m ∧ m ≤ X) →
    (∀ m ∈ s, ∃ p : ℕ, Nat.Prime p ∧ B < p ∧ m ≡ 1 [MOD p] ∧ p ∣ 3 ^ m + u) →
    ∑ m ∈ s, log (m : ℝ) ≤ badRatio B * X := by
  let y := (B : ℝ) ^ (1 / 8 : ℝ)
  have hy : 0 < y := by
    have hb : 0 < B := by omega
    unfold y; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt ((50 * y) ^ 2)
  refine ⟨K ^ 3 + 1, ?_⟩
  intro X hX s hs hbad
  obtain ⟨T, ht, hxt, htx⟩ := nextCube X (by omega)
  have hk : K ≤ T := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 3
    omega
  have Hl := lowerOrder hy (by exact_mod_cast ht : (1 : ℝ) ≤ T) (hK.le.trans (by exact_mod_cast hk))
  have Hb := badCube hB ht hu (fun m hm => ⟨(hs m hm).1, (hs m hm).2.trans hxt⟩) hbad
  have Hx : (T : ℝ) ^ 3 ≤ 8 * X := by exact_mod_cast htx
  have := sieveC_nonneg
  refine Hb.trans ((add_le_add (le_refl _) Hl).trans ?_)
  calc
    _ = (sieveC + 1) / y * (T : ℝ) ^ 3 := by unfold y; ring
    _ ≤ (sieveC + 1) / y * (8 * X) :=
      mul_le_mul_of_nonneg_left Hx (by positivity)
    _ = _ := by unfold badRatio y; ring

/-- The elementary pole bound for finite sums, uniform in the endpoint. -/
lemma sumPole {x : ℝ} (hx : 1 < x) (n : ℕ) :
    ∑ i ∈ range n, (1 + (i : ℝ)) ^ (-x) ≤ 1 + 1 / (x-1) := by
  rcases n with _ | n
  · rw [sum_range_zero]
    have := sub_pos.mpr hx
    positivity
  rw [sum_range_succ']
  simp only [Nat.cast_zero, add_zero, one_rpow]
  rw [add_comm]
  apply add_le_add_right
  have ha : AntitoneOn (fun t : ℝ => t ^ (-x)) (Set.Icc 1 (1 + (n : ℝ))) := by
    intro a ha b _ hab
    exact rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one ha.1) hab (by linarith)
  refine ha.sum_le_integral.trans ?_
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 (1 + (n : ℝ)) := by
    rw [Set.uIcc_of_le (by simp)]
    simp
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), one_rpow,
    show -x+1 = -(x-1) by ring, div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sub_nonneg.mpr hx.le)

/-- Discrete summation by parts transfers a bound on all prefix sums. -/
lemma abelPrefix {f g w : ℕ → ℝ} (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (h : ∀ n : ℕ, ∑ i ∈ range n, f i ≤ ∑ i ∈ range n, g i) (n : ℕ) :
    ∑ i ∈ range n, w i * f i ≤ ∑ i ∈ range n, w i * g i := by
  have hr (k : ℕ → ℝ) : ∑ i ∈ range n, w i * k i =
      w (n-1) * (∑ i ∈ range n, k i) -
      ∑ i ∈ range (n-1), (w (i+1) - w i) * (∑ j ∈ range (i+1), k j) := by
    simpa only [smul_eq_mul] using sum_range_by_parts w k n
  rw [hr, hr]
  apply sub_le_sub (mul_le_mul_of_nonneg_left (h _) (hw0 _))
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonpos_left (h _) (sub_nonpos.mpr (hw (Nat.le_succ i)))

lemma poleUpper {f : ℕ → ℝ} (hf : f 0 = 0) {C D : ℝ} (hD : 0 ≤ D)
    (h : ∀ n : ℕ, ∑ i ∈ range (n+1), f i ≤ C + D * n)
    {x : ℝ} (hx : 1 < x) (n : ℕ) :
    ∑ i ∈ range n, f i / (i : ℝ) ^ x ≤ C + D * (1 + 1 / (x-1)) := by
  let w (i : ℕ) : ℝ := (1 + (i : ℝ)) ^ (-x)
  let g (i : ℕ) : ℝ := (if i = 0 then C else 0) + D
  have hw : Antitone w := by
    intro i j hij
    exact rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_left hij 1)
      (by linarith)
  have he (m : ℕ) (hm : 0 < m) : ∑ i ∈ range m, g i = C + D * m := by
    simp [g, sum_add_distrib, hm, mul_comm]
  have hprefix (m : ℕ) : ∑ i ∈ range m, f (i+1) ≤ ∑ i ∈ range m, g i := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    rw [he m hm]
    simpa only [sum_range_succ', hf, add_zero] using h m
  have H := abelPrefix hw (fun i => by unfold w; positivity) hprefix
  rcases n with _ | n
  · have hc : 0 ≤ C := by simpa [hf] using h 0
    rw [sum_range_zero]
    have := sub_pos.mpr hx
    positivity
  rw [sum_range_succ', hf, zero_div, add_zero]
  calc
    _ = ∑ i ∈ range n, w i * f (i+1) := by
      apply sum_congr rfl
      intro i _
      unfold w
      rw [rpow_neg (by positivity), Nat.cast_add, Nat.cast_one, add_comm (i : ℝ),
        div_eq_mul_inv, mul_comm]
    _ ≤ ∑ i ∈ range n, w i * g i := H n
    _ ≤ C + D * ∑ i ∈ range n, w i := by
      have hc : 0 ≤ C := by simpa [hf] using h 0
      rcases n.eq_zero_or_pos with rfl | hn
      · simpa using hc
      simp only [g, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq',
        mem_range, if_pos hn, ← sum_mul]
      simp [w, mul_comm]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (sumPole hx n) hD) _

open ArithmeticFunction.vonMangoldt LSeries

noncomputable def primePart {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime then residueClass a n else 0

lemma fullSummable {q : ℕ} [NeZero q] (a : ZMod q) {x : ℝ} (hx : 1 < x) :
    Summable fun n : ℕ => residueClass a n / (n : ℝ) ^ x :=
  summable_real_of_abscissaOfAbsConv_lt
    ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx))

lemma partSummable {q : ℕ} [NeZero q] (a : ZMod q) {x : ℝ} (hx : 1 < x) :
    Summable fun n : ℕ => primePart a n / (n : ℝ) ^ x := by
  convert! (fullSummable a hx).indicator {n : ℕ | n.Prime} using 1
  funext n
  by_cases hn : n.Prime <;> simp [Set.indicator, primePart, hn]

/-- Removing the higher prime powers costs a bounded amount. -/
lemma primePole {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioc (1 : ℝ) 2,
      (q.totient : ℝ)⁻¹ / (x-1) - C ≤ ∑' n : ℕ, primePart a n / (n : ℝ) ^ x := by
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  let g (n : ℕ) : ℝ := (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  have hg : Summable g := summable_residueClass_non_primes_div a
  refine ⟨C + ∑' n, g n, ?_⟩
  intro x hx
  have H := partSummable a hx.1
  rw [← sub_sub, sub_le_iff_le_add, ← H.tsum_add hg]
  refine (hC hx).trans (Summable.tsum_le_tsum ?_ (fullSummable a hx.1) (H.add hg))
  intro n
  by_cases hn : n.Prime
  · simp [primePart, g, hn]
  simp only [primePart, g, if_neg hn, zero_div, zero_add]
  rcases n.eq_zero_or_pos with rfl | hn'
  · simp
  apply div_le_div_of_nonneg_left (residueClass_nonneg a n) (by exact_mod_cast hn')
  conv_lhs => rw [← rpow_one (n : ℝ)]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') hx.1.le

lemma primePart_sum {q : ℕ} (S : Finset (ZMod q)) (n : ℕ) :
    ∑ a ∈ S, primePart a n =
    if n.Prime ∧ (n : ZMod q) ∈ S then log n else 0 := by
  by_cases hn : n.Prime
  · simp [primePart, hn, residueClass, Set.indicator, ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp [primePart, hn]

lemma comparePoles {A C D E : ℝ} (h : ∀ x ∈ Set.Ioc (1 : ℝ) 2,
    A / (x-1) - E ≤ C + D * (1 + 1 / (x-1))) : A ≤ D := by
  by_contra! hda
  let t := min 1 ((A-D) / (|C+D+E| + 1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos (sub_pos.mpr hda) (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * (|C+D+E| + 1) ≤ A-D :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he := h (1+t) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel_left] at he
  field_simp at he
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (C+D+E)) ht.le]

/-- Comparison with the fixed-modulus Dirichlet series, with no uniformity
requirement in q. A linear upper bound forces an upper bound on the number
of reduced classes. -/
lemma ratioBound {q : ℕ} [NeZero q] (S : Finset (ZMod q))
    (hS : ∀ a ∈ S, IsUnit a) {D C : ℝ} (hD : 0 ≤ D)
    (h : ∀ X : ℕ, ∑ m ∈ range (X+1) with Nat.Prime m ∧ (m : ZMod q) ∈ S, log (m : ℝ)
      ≤ C + D * X) :
    (S.card : ℝ) / q ≤ D := by
  choose! E hE using (fun a ha => primePole (hS a ha))
  let f (n : ℕ) := ∑ a ∈ S, primePart a n
  have hf : f 0 = 0 := by simp [f, primePart_sum]
  have hu : ∀ X : ℕ, ∑ n ∈ range (X+1), f n ≤ C + D * X := by
    intro X
    simpa only [f, primePart_sum, sum_filter] using h X
  have htot : (S.card : ℝ) / q ≤ S.card * (q.totient : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast q.totient.pos_of_neZero)
      (by exact_mod_cast Nat.totient_le q)
  refine htot.trans (comparePoles (E := ∑ a ∈ S, E a) (C := C) ?_)
  intro x hx
  let g (a : ZMod q) (n : ℕ) := primePart a n / (n : ℝ) ^ x
  have hg (a) (_ha : a ∈ S) : Summable (g a) := partSummable a hx.1
  have H := (summable_sum hg).tendsto_sum_tsum_nat
  calc
    _ = ∑ a ∈ S, ((q.totient : ℝ)⁻¹ / (x-1) - E a) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ ∑ a ∈ S, ∑' n, g a n := sum_le_sum (fun a ha => hE a ha x hx)
    _ = ∑' n, ∑ a ∈ S, g a n := (Summable.tsum_finsetSum hg).symm
    _ ≤ _ := by
      apply le_of_tendsto' H
      intro N
      simpa only [g, f, sum_div] using poleUpper hf hD hu hx.1 N

/-- Any sufficiently numerous family of reduced classes supplies a prime
with no witness above the cutoff. -/
lemma siftLarge {B u q : ℕ} [NeZero q] (S : Finset (ZMod q))
    (hB : 3 ≤ B) (hu : u ≤ 6) (hS : ∀ a ∈ S, IsUnit a)
    (hr : badRatio B < (S.card : ℝ) / q) :
    ∃ m : ℕ, Nat.Prime m ∧ (m : ZMod q) ∈ S ∧
      ∀ p : ℕ, Nat.Prime p → B < p → m ≡ 1 [MOD p] → ¬ p ∣ 3 ^ m + u := by
  by_contra! h
  obtain ⟨N, hN⟩ := badBound hB hu
  let C := ∑ m ∈ range (N+1), log (m : ℝ)
  have hc : 0 ≤ C := sum_nonneg fun m _ => logNat m
  apply hr.not_ge
  apply ratioBound S hS (C := C) (badRatio_nonneg B)
  intro X
  rcases le_total N X with hn | hn
  · apply le_add_of_nonneg_of_le hc
    apply hN X hn
    · intro m hm
      obtain ⟨hm, hp, _⟩ := mem_filter.mp hm
      exact ⟨hp, Nat.le_of_lt_succ (mem_range.mp hm)⟩
    · intro m hm
      obtain ⟨_, hp, hs⟩ := mem_filter.mp hm
      exact h m hp hs
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (badRatio_nonneg _) (Nat.cast_nonneg _))
    apply sum_le_sum_of_subset_of_nonneg
    · exact (filter_subset _ _).trans (range_mono (Nat.succ_le_succ hn))
    · exact fun m _ _ => logNat m

/-- A small Mertens-type estimate from the factorization of B factorial. -/
lemma facWeight {B p : ℕ} (hp : Nat.Prime p) (h : p ≤ B) :
    (B : ℝ) * (log (p : ℝ) / p) ≤
      2 * ((B.factorial.factorization p : ℝ) * log p) := by
  have he : B / p ≤ B.factorial.factorization p := by
    let b := Nat.log p B + 2
    rw [Nat.factorization_factorial hp (b := b) (by unfold b; omega)]
    have hi : 1 ∈ Ico 1 b := mem_Ico.mpr ⟨le_rfl, by unfold b; omega⟩
    simpa using single_le_sum (f := fun i => B / p ^ i) (fun i _ => Nat.zero_le _) hi
  have hn : B ≤ p * (2 * B.factorial.factorization p) := by
    have := Nat.div_pos h hp.pos
    exact (Nat.lt_mul_div_succ B hp.pos).le.trans (Nat.mul_le_mul_left _ (by omega))
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hdiv : (B : ℝ) / p ≤ 2 * (B.factorial.factorization p : ℝ) :=
    (div_le_iff₀' hp0).mpr (by exact_mod_cast hn)
  rw [← mul_div_assoc, ← div_mul_eq_mul_div, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdiv (logNat p)

lemma sumFacWeight {s : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ B) :
    ∑ p ∈ s, log (p : ℝ) / p ≤ 2 * log B := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  have hsub : s ⊆ B.factorial.factorization.support := by
    rw [Nat.support_factorization]
    intro p hp
    obtain ⟨pp, h⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨pp, pp.dvd_factorial.mpr h, Nat.factorial_ne_zero B⟩
  apply le_of_mul_le_mul_left _ hb
  calc
    _ ≤ 2 * ∑ p ∈ s, (B.factorial.factorization p : ℝ) * log p := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun p hp => facWeight (hs p hp).1 (hs p hp).2
    _ ≤ 2 * log B.factorial := by
      rw [log_nat_eq_sum_factorization, Finsupp.sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (logNat p))) (by norm_num)
    _ ≤ 2 * log ((B : ℝ) ^ B) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact log_le_log (by exact_mod_cast Nat.factorial_pos B)
        (by exact_mod_cast Nat.factorial_le_pow B)
    _ = _ := by rw [log_pow]; ring

lemma lossOne {x : ℝ} (h4 : 4 ≤ x) (hlog : 128 ≤ log x) :
    log (x / (x-2)) ≤ (log x / x) / 32 := by
  have hx : 0 < x := by linarith
  have hx' : 0 < x-2 := by linarith
  calc
    _ ≤ x / (x-2) - 1 := log_le_sub_one_of_pos (by positivity)
    _ ≤ 4 / x := by field_simp; linarith
    _ ≤ _ := by field_simp; linarith

lemma lossAll {s : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ B ∧ 4 ≤ p ∧ 128 ≤ log p) :
    ∏ p ∈ s, ((p : ℝ) / (p-2 : ℝ)) ≤ (B : ℝ) ^ (1 / 16 : ℝ) := by
  have hp (p) (h : p ∈ s) : 0 < (p : ℝ) / (p-2 : ℝ) := by
    have h4 : 4 ≤ (p : ℝ) := by exact_mod_cast (hs p h).2.2.1
    exact div_pos (by linarith) (by linarith)
  apply (log_le_log_iff (prod_pos hp) (by positivity)).mp
  rw [log_prod (fun p h => (hp p h).ne'), log_rpow (by positivity)]
  calc
    _ ≤ ∑ p ∈ s, (log (p : ℝ) / p) / 32 := by
      exact sum_le_sum fun p h => lossOne (by exact_mod_cast (hs p h).2.2.1) (hs p h).2.2.2
    _ ≤ _ := by
      rw [← sum_div]
      linarith [sumFacWeight hB (s := s) (fun p h => ⟨(hs p h).1, (hs p h).2.1⟩)]

/-- Lift the original class, allowing all residues except 0 and 1
at each additional prime. We keep the exact cardinality. -/
lemma liftClasses {M a : ℕ} (hM : 0 < M) (ha : Nat.Coprime a M)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ M) :
    ∃ Q : ℕ, 0 < Q ∧ Q = M * ∏ p ∈ s, p ∧
    ∃ S : Finset (ZMod Q), S.card = (∏ p ∈ s, (p-2)) ∧ (∀ b ∈ S, IsUnit b) ∧
      ∀ m : ℕ, (m : ZMod Q) ∈ S → m ≡ a [MOD M] ∧ ∀ p ∈ s, ¬ m ≡ 1 [MOD p] := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨M, hM, by simp, {(a : ZMod M)}, by simp, ?_, ?_⟩
    · exact fun b hb => (mem_singleton.mp hb).symm ▸ (ZMod.isUnit_iff_coprime a M).mpr ha
    intro m hm
    exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp (mem_singleton.mp hm), by simp⟩
  | @insert p s hps ih =>
    have hs' : ∀ l ∈ s, Nat.Prime l ∧ ¬ l ∣ M := fun l hl => hs l (mem_insert_of_mem hl)
    obtain ⟨Q, hQ, hQ', S, hcard, hunit, hclass⟩ := ih hs'
    obtain ⟨hp, hpm⟩ := hs p (mem_insert_self _ _)
    let : Fact p.Prime := ⟨hp⟩
    have hc : Q.Coprime p := by
      rw [hQ', Nat.coprime_comm]
      refine (hp.coprime_iff_not_dvd.mpr hpm).mul_right (Nat.Coprime.prod_right ?_)
      exact fun l hl => (Nat.coprime_primes hp (hs' l hl).1).mpr (by rintro rfl; contradiction)
    let T := ((univ : Finset (ZMod p)).erase 0).erase 1
    let e := ZMod.chineseRemainder hc
    let U := (S ×ˢ T).image e.symm
    refine ⟨Q*p, Nat.mul_pos hQ hp.pos, ?_, U, ?_, ?_, ?_⟩
    · rw [prod_insert hps, hQ']; ring
    · have hT : T.card = p - 2 := by
        unfold T
        rw [card_erase_of_mem (by simp), card_erase_of_mem (mem_univ _),
          card_univ, ZMod.card]
        omega
      unfold U
      rw [card_image_of_injective _ e.symm.injective, card_product, hcard, hT, prod_insert hps,
        mul_comm]
    · intro b hb
      obtain ⟨⟨c,d⟩, hcd, rfl⟩ := mem_image.mp hb
      obtain ⟨hc', hd⟩ := mem_product.mp hcd
      have hd0 : d ≠ 0 := (mem_erase.mp (mem_erase.mp hd).2).1
      have hu : IsUnit (c,d) := Prod.isUnit_iff.mpr ⟨hunit _ hc', isUnit_iff_ne_zero.mpr hd0⟩
      exact hu.map e.symm
    · intro m hm
      obtain ⟨b, hb, he⟩ := mem_image.mp hm
      have he' : b = ((m : ZMod Q), (m : ZMod p)) := by
        have hb' : b = (m : ZMod Q × ZMod p) := by simpa using congrArg e he
        exact hb'.trans (by ext <;> simp)
      rw [he'] at hb
      obtain ⟨h1,h2⟩ := mem_product.mp hb
      refine ⟨(hclass m h1).1, ?_⟩
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · intro hc1
        apply (mem_erase.mp h2).1
        simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc1
      exact (hclass m h1).2 l hl

lemma enoughClasses {s : Finset ℕ} {B M Q A : ℕ} (hB : 0 < B) (hQ : 0 < Q)
    (hQ' : Q = M * ∏ p ∈ s, p) (hA : A = ∏ p ∈ s, (p-2))
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ B ∧ 4 ≤ p ∧ 128 ≤ log p)
    (hbig : 8 * (sieveC+1) * M < (B : ℝ) ^ (1 / 16 : ℝ)) :
    badRatio B < (A : ℝ) / Q := by
  let y := (B : ℝ) ^ (1 / 16 : ℝ)
  have hy : 0 < y := by unfold y; positivity
  have he : (Q : ℝ) = M * (A : ℝ) * ∏ p ∈ s, ((p : ℝ) / (p-2 : ℝ)) := by
    rw [hQ', hA, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, mul_assoc, ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro p hp
    have h4 := (hs p hp).2.2.1
    have h4' : 4 ≤ (p : ℝ) := by exact_mod_cast h4
    rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
    exact (mul_div_cancel₀ _ (by linarith : (p : ℝ) - 2 ≠ 0)).symm
  have hle : (Q : ℝ) ≤ M * (A : ℝ) * y :=
    he.trans_le (mul_le_mul_of_nonneg_left (lossAll hB hs) (by positivity))
  have ha : 0 < (A : ℝ) := by
    rw [hA, Nat.cast_prod]
    exact prod_pos fun p hp => by
      have := (hs p hp).2.2.1
      exact_mod_cast (show 0 < p - 2 by omega)
  have hsquare : (B : ℝ) ^ (1 / 8 : ℝ) = y ^ 2 := by
    unfold y
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hc := sieveC_nonneg
  rw [lt_div_iff₀ (by exact_mod_cast hQ : 0 < (Q : ℝ)), badRatio, hsquare,
    div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  calc
    _ ≤ 8 * (sieveC + 1) * (M * (A : ℝ) * y) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 8 * (sieveC + 1) * M * (A * y) := by ring
    _ < y * (A * y) := mul_lt_mul_of_pos_right hbig (by positivity)
    _ = _ := by ring

/-- Prime selection in a reduced progression. Only the small primes
need to have been dealt with when prescribing the progression. -/
lemma selectPrime {M a u : ℕ} (hM : 0 < M) (ha : Nat.Coprime a M)
    (hu : u ≤ 6)
    (hr : ∀ p : ℕ, Nat.Prime p → 2 < p → p ∣ M → ¬ a ≡ 1 [MOD p])
    (hl : ∀ p : ℕ, Nat.Prime p → ¬ p ∣ M → 4 ≤ p ∧ 128 ≤ log p) :
    ∃ m : ℕ, Nat.Prime m ∧ m ≡ a [MOD M] ∧
      ∀ p : ℕ, Nat.Prime p → 2 < p → m ≡ 1 [MOD p] → ¬ p ∣ 3 ^ m + u := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max 3 ((8 * (sieveC+1) * M) ^ 16))
  have hb : 3 < B := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hB)
  have hbig : 8 * (sieveC+1) * M < (B : ℝ) ^ (1 / 16 : ℝ) := by
    by_contra! h
    have H := pow_le_pow_left₀ (by positivity) h 16
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)] at H
    norm_num at H
    exact (lt_of_le_of_lt (le_max_right _ _) hB).not_ge H
  let s := B.primesLE.filter fun p => ¬ p ∣ M
  have hs : ∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ M := fun p hp =>
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have hs' : ∀ p ∈ s, Nat.Prime p ∧ p ≤ B ∧ 4 ≤ p ∧ 128 ≤ log p := fun p hp =>
    ⟨(hs p hp).1, (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1, hl p (hs p hp).1 (hs p hp).2⟩
  obtain ⟨Q, hQ, hQ', S, hA, hunit, hclass⟩ := liftClasses hM ha s hs
  let : NeZero Q := ⟨hQ.ne'⟩
  have H := enoughClasses (by omega : 0 < B) hQ hQ' hA hs' hbig
  obtain ⟨m, hm, hms, hm'⟩ := siftLarge S hb.le hu hunit H
  obtain ⟨hcon, hav⟩ := hclass m hms
  refine ⟨m, hm, hcon, ?_⟩
  intro p hp h3 he
  rcases le_or_gt p B with h | h
  · by_cases hd : p ∣ M
    · exact (hr p hp h3 hd ((hcon.of_dvd hd).symm.trans he)).elim
    exact (hav p (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h,hp⟩,hd⟩) he).elim
  exact hm' p hp h he

/-- An exponent can be reduced once a period is known. -/
lemma reducePow {a k p : ℕ} (h : a ^ k ≡ 1 [MOD p]) (n : ℕ) :
    a ^ n ≡ a ^ (n % k) [MOD p] := by
  have H := (h.pow (n/k)).mul_left (a ^ (n % k))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at H
  exact H

lemma chooseResidue {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) (a c : ℕ) :
    ∃ b : ℕ, 1 < b ∧ b < p ∧ ¬ p ∣ b * 3 ^ a + c := by
  by_cases h : p ∣ 2 * 3 ^ a + c
  · refine ⟨3, by decide, h3, ?_⟩
    intro hd
    have H := Nat.dvd_sub hd h
    rw [show 3 * 3 ^ a + c - (2 * 3 ^ a + c) = 3 ^ a by omega] at H
    exact (hp.coprime_iff_not_dvd.mp (primeThree hp h3)) (hp.dvd_of_dvd_pow H)
  exact ⟨2, by decide, by omega, h⟩

lemma addResidue {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) (a c : ℕ) :
    ∃ b : ℕ, ∀ m : ℕ, m ≡ a [MOD p-1] → m ≡ b [MOD p] →
      ¬ p ∣ m ∧ ¬ m ≡ 1 [MOD p] ∧ ¬ p ∣ m * 3 ^ m + c := by
  obtain ⟨b, hb, hbp, hb'⟩ := chooseResidue hp h3 a c
  refine ⟨b, ?_⟩
  intro m hm he
  have H := Nat.ModEq.pow_totient (primeThree hp h3).symm
  rw [Nat.totient_prime hp] at H
  have hpow : 3 ^ m ≡ 3 ^ a [MOD p] := by
    refine (reducePow H m).trans ?_
    rw [show m % (p-1) = a % (p-1) from hm]
    exact (reducePow H a).symm
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    exact hbp.not_ge (Nat.le_of_dvd (by omega) ((he.dvd_iff (dvd_refl _)).mp hd))
  · intro hc
    exact hb.ne' ((he.symm.trans hc).eq_of_lt_of_lt hbp hp.one_lt)
  · exact fun hd => hb' ((((he.mul hpow).add_right c).dvd_iff (dvd_refl _)).mp hd)

/-- Process the primes in increasing order. When p is reached, multiplying
the modulus by p-1 fixes the exponent modulo p-1 without adding new primes. -/
lemma oldProgression (c K : ℕ) (hK : 3 ≤ K) :
    ∃ a M : ℕ, 0 < M ∧ (∀ p : ℕ, Nat.Prime p → (p ∣ M ↔ p ≤ K)) ∧
      ∀ m : ℕ, m ≡ a [MOD M] → m ≡ 41 [MOD 48] ∧
        ∀ p : ℕ, Nat.Prime p → 3 < p → p ≤ K →
          ¬ p ∣ m ∧ ¬ m ≡ 1 [MOD p] ∧ ¬ p ∣ m * 3 ^ m + c := by
  induction K, hK using Nat.le_induction with
  | base =>
    refine ⟨41, 48, by decide, ?_, fun _ hm => ⟨hm, fun _ _ _ _ => by omega⟩⟩
    intro p hp
    have := hp.two_le
    constructor
    · intro hd
      rw [show 48 = 2 ^ 4 * 3 by decide] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
        omega
      exact Nat.le_of_dvd (by decide) h
    · intro h
      interval_cases p <;> decide
  | succ k hk ih =>
    obtain ⟨a, M, hM, hfac, hold⟩ := ih
    by_cases h : Nat.Prime (k+1)
    · have hco : (M*k).Coprime (k+1) := by
        apply Nat.Coprime.symm
        rw [Nat.coprime_mul_iff_right, h.coprime_iff_not_dvd, h.coprime_iff_not_dvd]
        exact ⟨by rw [hfac _ h]; omega, fun hd => by
          have := Nat.le_of_dvd (show 0 < k by omega) hd
          omega⟩
      obtain ⟨b,hb⟩ := addResidue h (by omega) a c
      obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hco a b
      refine ⟨z, M*k*(k+1), Nat.mul_pos (Nat.mul_pos hM (by omega)) (Nat.succ_pos k), ?_, ?_⟩
      · intro p hp
        rw [hp.dvd_mul, hp.dvd_mul, hfac _ hp, Nat.prime_dvd_prime_iff_eq hp h]
        have hle : p ∣ k → p ≤ k := Nat.le_of_dvd (by omega)
        omega
      intro m hm
      obtain ⟨hm1, hm2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hco).mpr hm
      have hma := hm1.trans hz
      obtain ⟨h48,hp'⟩ := hold m (hma.of_dvd (dvd_mul_right _ _))
      refine ⟨h48, ?_⟩
      intro p hp hp3 hpk
      rcases hpk.eq_or_lt with rfl | hl
      · exact hb m (hma.of_dvd (by simp)) (hm2.trans hz')
      exact hp' p hp hp3 (by omega)
    · refine ⟨a,M,hM,?_,?_⟩
      · intro p hp
        have hne : p ≠ k+1 := by rintro rfl; contradiction
        rw [hfac _ hp]; omega
      intro m hm
      refine ⟨(hold m hm).1, ?_⟩
      intro p hp hp3 hpk
      have hne : p ≠ k+1 := by rintro rfl; contradiction
      exact (hold m hm).2 p hp hp3 (by omega)

/-- A prime avoiding an arbitrary finite initial segment and all
the remaining obstructions attached to the odd part of m-1. -/
lemma pickPrime (u b D : ℕ) (hu : u ≤ 6) :
    ∃ m w : ℕ, Nat.Prime m ∧ m ≡ 41 [MOD 48] ∧ m = 8 * w + 1 ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ D → ¬ p ∣ m ∧ ¬ p ∣ w ∧
        (3 < p → ¬ p ∣ m * 3 ^ m + u * b)) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ w → ¬ p ∣ 3 ^ m + u) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (exp 128)
  let K := max 3 (max D L)
  have hk : 3 ≤ K := le_max_left _ _
  have hd : D ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hl : L ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨a,M,hM,hfac,hclass⟩ := oldProgression (u*b) K hk
  obtain ⟨h48,hp'⟩ := hclass a (Nat.ModEq.refl _)
  have ham : a % 48 = 41 := h48
  have ha : Nat.Coprime a M := by
    apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hp hpm
    by_cases h3 : 3 < p
    · exact (hp' p hp h3 ((hfac _ hp).mp hpm)).1
    have := hp.two_le
    interval_cases p <;> omega
  have hr : ∀ p : ℕ, Nat.Prime p → 2 < p → p ∣ M → ¬ a ≡ 1 [MOD p] := by
    intro p hp h2 hpm
    by_cases h3 : 3 < p
    · exact (hp' p hp h3 ((hfac _ hp).mp hpm)).2.1
    have he : p = 3 := by omega
    subst p
    change a % 3 ≠ 1
    omega
  have hlarge : ∀ p : ℕ, Nat.Prime p → ¬ p ∣ M → 4 ≤ p ∧ 128 ≤ log p := by
    intro p hp hpm
    have hkp : K < p := lt_of_not_ge (mt (hfac _ hp).mpr hpm)
    have hpl : (L : ℝ) ≤ p := by exact_mod_cast hl.trans hkp.le
    exact ⟨by omega, (le_log_iff_exp_le (by exact_mod_cast hp.pos)).mpr (hL.le.trans hpl)⟩
  obtain ⟨m,hm,hma,hbad⟩ := selectPrime hM ha hu hr hlarge
  obtain ⟨hm48,hmok⟩ := hclass m hma
  have hm' : m % 48 = 41 := hm48
  let w := (m-1)/8
  have he : m = 8*w + 1 := by unfold w; omega
  refine ⟨m,w,hm,hm48,he,?_,?_⟩
  · intro p hp hpd
    by_cases h3 : 3 < p
    · obtain ⟨hm0,hm1,hmore⟩ := hmok p hp h3 (hpd.trans hd)
      refine ⟨hm0, ?_, fun _ => hmore⟩
      intro hw
      apply hm1
      rw [he]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw 8)).add_right 1
    have := hp.two_le
    unfold w
    interval_cases p <;> omega
  · intro p hp hw
    have h2 : 2 < p := by
      have := hp.two_le
      unfold w at hw
      by_contra!
      have : p = 2 := by omega
      subst p; omega
    apply hbad p hp h2
    rw [he]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw 8)).add_right 1

/-! The affine construction. The first n rows are active. -/

structure Rows where
  m : ℕ → ℕ
  C : ℕ → ℕ
  F : ℕ → ℕ

def Rows.val (R : Rows) (i x : ℕ) := R.C i * x + R.F i

/-- All slopes have the same prime support as H. -/
structure Lines (d n H : ℕ) (R : Rows) : Prop where
  pos : 0 < H
  eight : 8 ∣ H
  three : 3 ∣ H
  five : 5 ∣ H
  small : ∀ p : ℕ, Nat.Prime p → p ≤ d+2 → p ∣ H
  slope : ∀ j < n, 0 < R.C j
  support : ∀ j < n, ∀ p : ℕ, Nat.Prime p → (p ∣ R.C j ↔ p ∣ H)
  clean : ∀ j < n, ∀ p : ℕ, Nat.Prime p → p ∣ H → ¬ p ∣ R.F j
  node : ∀ j < n, (R.m j).Prime ∧ R.m j % 24 = 17 ∧
    ∀ x : ℕ, 3 ^ R.m j < R.val j x ∧ R.val j x % (R.m j - 1) = (R.m j - 1)/2 + 1
  edge : ∀ j : ℕ, j+1 < n → ∀ x : ℕ, (2 * R.val j x + 6) % R.m j = 0 ∧
    3 ^ R.m j + 2 * R.val j x = R.m (j+1) * R.val (j+1) x

/-- The pending numerator Ax+B is greater than 1 at each earlier zero.
The determinant inequality expresses this without using rational numbers. -/
structure Pending (n A B : ℕ) (R : Rows) : Prop where
  mod8 : B % 8 = 5
  clean : ∀ p : ℕ, Nat.Prime p → p ∣ A → ¬ p ∣ B
  det : ∀ j < n, A * R.F j + R.C j < B * R.C j
  link : ∀ j : ℕ, j+1 = n → ∀ x : ℕ, (2 * R.val j x + 6) % R.m j = 0 ∧
    3 ^ R.m j + 2 * R.val j x = A * x + B

/-- Output of one extension with multiplier u, before division at the end. -/
structure Output (n H u : ℕ) (R : Rows) : Prop where
  coeff : R.C n = H
  mod8 : R.F n % 8 = 5
  exp : R.m n % 48 = 41
  det : ∀ j < n, H * R.F j < R.F n * R.C j
  terminal : ∀ x : ℕ, (u * R.val n x + 6) % R.m n = 0
  next : ∀ p : ℕ, Nat.Prime p → 3 < p → p ∣ H → ¬ p ∣ 3 ^ R.m n + u * R.F n

def Rows.extend (R : Rows) (n m H E Y X : ℕ) : Rows where
  m := fun j => if j < n then R.m j else m
  C := fun j => if j < n then R.C j * Y else H
  F := fun j => if j < n then R.C j * X + R.F j else E

lemma Rows.val_old (R : Rows) {n j : ℕ} (hj : j < n) (m H E Y X x : ℕ) :
    (R.extend n m H E Y X).val j x = R.val j (Y*x+X) := by
  simp only [Rows.val, Rows.extend, if_pos hj]
  ring

lemma Rows.val_new (R : Rows) (n m H E Y X x : ℕ) :
    (R.extend n m H E Y X).val n x = H*x+E := by simp [Rows.val, Rows.extend]

/-- Solve the three independent congruences, taking E large enough so
that the restriction of the old parameter has a nonnegative constant. -/
lemma offset {A B m w u : ℕ} (hA : 0 < A) (h8 : 8 ∣ A) (hB : B % 8 = 5)
    (pm : Nat.Prime m) (hm : m % 48 = 41) (hw : m = 8*w+1)
    (hAm : A.Coprime m) (hAw : A.Coprime w) (hu : 0 < u) (hu6 : u ≤ 6) :
    ∃ E X : ℕ, 3 ^ m < E ∧ m * E = A * X + B ∧ E % 8 = 5 ∧ E ≡ 1 [MOD w] ∧
      m ∣ u * E + 6 := by
  have hw0 : 0 < w := by omega
  have hwm : w.Coprime m := (pm.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd hw0 h; omega)).symm
  have hum : u.Coprime m := (pm.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd hu h; omega)).symm
  obtain ⟨r, hr⟩ := solveMod hA hAm.symm B
  obtain ⟨s, hs⟩ := solveMod pm.pos hum (m-6)
  obtain ⟨v, hvr, hvw⟩ := Nat.chineseRemainder hAw r 1
  obtain ⟨z, hzv, hzs⟩ := Nat.chineseRemainder (hAm.mul_left hwm) v s
  let H := A*w*m
  let E := H * (3 ^ m + B + 1) + z
  have HH : 0 < H := Nat.mul_pos (Nat.mul_pos hA hw0) pm.pos
  have hz : E ≡ z [MOD H] := Nat.ModEq.modulus_mul_add
  have hv := (hz.of_dvd (dvd_mul_right (A*w) m)).trans hzv
  have heA : m * E ≡ B [MOD A] :=
    (((hv.of_dvd (dvd_mul_right A w)).trans hvr).mul_left m).trans hr
  have heM : u * E ≡ m-6 [MOD m] :=
    (((hz.of_dvd (dvd_mul_left m (A*w))).trans hzs).mul_left u).trans hs
  have hsize : 3 ^ m + B + 1 ≤ E :=
    (Nat.le_mul_of_pos_left _ HH).trans (Nat.le_add_right _ _)
  have hge : B ≤ m * E := ((Nat.le_add_left B (3 ^ m)).trans ((Nat.le_succ _).trans hsize)).trans (Nat.le_mul_of_pos_left _ pm.pos)
  have hd := (Nat.modEq_iff_dvd' hge).mp heA.symm
  refine ⟨E, (m * E - B)/A, by omega, ?_, ?_, (hv.of_dvd (dvd_mul_left w A)).trans hvw, ?_⟩
  · rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel hge]
  · have hm8 : m ≡ 1 [MOD 8] := by change m % 8 = 1; omega
    have H8 := (hm8.symm.mul_right E).trans (heA.of_dvd h8)
    rw [one_mul] at H8
    exact Eq.trans H8 hB
  · have ht := heM.add_right 6
    rw [Nat.sub_add_cancel (by omega : 6 ≤ m)] at ht
    exact (ht.dvd_iff (dvd_refl _)).mpr (dvd_refl _)

lemma residue {P m w : ℕ} (hm : m % 48 = 41) (he : m = 8*w+1)
    (h8 : P % 8 = 5) (hw : P ≡ 1 [MOD w]) :
    P % (m-1) = (m-1)/2+1 := by
  have hco : Nat.Coprime 8 w := by
    have h2 : Nat.Coprime 2 w := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact h2.pow_left 3
  have h : P ≡ 4*w+1 [MOD 8*w] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨?_, ?_⟩
    · change P % 8 = (4*w+1) % 8
      omega
    · rw [mul_comm 4 w]
      exact hw.trans Nat.ModEq.modulus_mul_add.symm
  rw [show m - 1 = 8*w by omega, Nat.mod_eq_of_modEq h (by omega)]
  omega

/-- At a newly introduced prime the numerator is either 0 or 1.
The determinant at that level is positive and strictly smaller than p. -/
lemma oldUnit {A B C F m E X p z : ℕ} (hdet : A*F + C < B*C)
    (hsize : B*C < p) (hE : m*E = A*X+B)
    (hz : z ≤ 1) (hc : m * E ≡ z [MOD p]) :
    ¬ p ∣ C*X + F := by
  intro hd
  have he : B*C + A*(C*X+F) = m*E*C + A*F := by rw [hE]; ring
  have h : B*C ≡ A*F + z*C [MOD p] := by
    calc
      _ ≡ B*C + A*(C*X+F) [MOD p] := by
        simpa only [add_zero] using
          ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd A)).add_left (B*C)).symm
      _ = _ := he
      _ ≡ z*C + A*F [MOD p] := (hc.mul_right C).add_right _
      _ = _ := add_comm _ _
  have hlt : A*F + z*C < B*C := by
    have := Nat.mul_le_mul_right C hz
    omega
  exact hlt.ne' (h.eq_of_lt_of_lt hsize (hlt.trans hsize))

lemma newDet {A B C F m w E X : ℕ} (hdet : A*F + C < B*C)
    (hE : m*E = A*X+B) (hm : 0 < m) (hw : 0 < w) :
    A*w*m * (C*X+F) < E * (C * (m*w*m)) := by
  have hl : A*F < B*C := by omega
  calc
    _ = (A*X*C + A*F) * (w*m) := by ring
    _ < (A*X*C + B*C) * (w*m) :=
      Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hl _) (Nat.mul_pos hw hm)
    _ = (m*E*C) * (w*m) := by rw [hE, add_mul (A*X) B C]
    _ = _ := by ring

lemma oneWhenDivides {p m w E : ℕ} (hw : m = 8*w+1)
    (hd : p ∣ w) (he : E ≡ 1 [MOD w]) : m*E ≡ 1 [MOD p] := by
  have hm : m ≡ 1 [MOD w] := by rw [hw, mul_comm 8 w]; exact Nat.ModEq.modulus_mul_add
  exact ((hm.mul he).of_dvd hd)

lemma avoidAdd {p a b : ℕ} (h : p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a+b :=
  fun hab => hb ((Nat.dvd_add_right h).mp hab)

lemma unitOffset {A B m w u E X : ℕ} (hB : ∀ p : ℕ, Nat.Prime p → p ∣ A → ¬ p ∣ B)
    (pm : Nat.Prime m) (hm : 6 < m)
    (hE : m*E = A*X+B) (he : E ≡ 1 [MOD w]) (hdiv : m ∣ u*E+6)
    (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ A*w*m) : ¬ p ∣ E := by
  intro hpe
  rw [hp.dvd_mul, hp.dvd_mul] at hd
  rcases hd with (hd | hd) | hd
  · have H := dvd_mul_of_dvd_right hpe m
    rw [hE] at H
    exact avoidAdd (dvd_mul_of_dvd_left hd X) (hB p hp hd) H
  · exact hp.not_dvd_one ((he.dvd_iff hd).mp hpe)
  · have hpm := (Nat.prime_dvd_prime_iff_eq hp pm).mp hd
    subst p
    have H := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpe u)).mp hdiv
    exact hm.not_ge (Nat.le_of_dvd (by decide) H)

lemma unitNext {A B m w u E X : ℕ} (pm : Nat.Prime m)
    (hE : m*E = A*X+B) (he : E ≡ 1 [MOD w]) (hdiv : m ∣ u*E+6)
    (hold : ∀ p : ℕ, Nat.Prime p → p ∣ A → 3 < p → ¬ p ∣ m*3^m+u*B)
    (hnew : ∀ p : ℕ, Nat.Prime p → p ∣ w → ¬ p ∣ 3^m+u)
    (p : ℕ) (hp : Nat.Prime p) (h3 : 3 < p) (hd : p ∣ A*w*m) : ¬ p ∣ 3^m + u*E := by
  rw [hp.dvd_mul, hp.dvd_mul] at hd
  intro hl
  rcases hd with (hd | hd) | hd
  · have H := dvd_mul_of_dvd_right hl m
    rw [show m * (3^m + u*E) = u*(A*X) + (m*3^m + u*B) from calc
      _ = m*3^m + u*(m*E) := by ring
      _ = _ := by rw [hE]; ring] at H
    exact avoidAdd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd X) u) (hold p hp hd h3) H
  · have H := ((he.mul_left u).add_left (3^m)).dvd_iff hd
    rw [mul_one] at H
    exact hnew p hp hd (H.mp hl)
  · have hpm := (Nat.prime_dvd_prime_iff_eq hp pm).mp hd
    subst p
    have h' := (((threePrime pm h3).add_right (u*E)).dvd_iff (dvd_refl _)).mp hl
    have hc : m ∣ 3 := by
      have := Nat.dvd_sub hdiv h'
      rwa [show u*E+6-(3+u*E) = 3 by omega] at this
    exact h3.not_ge (Nat.le_of_dvd (by decide) hc)

lemma nodeNew {A m w E : ℕ} (h8 : 8 ∣ A) (hm : m % 48 = 41)
    (hw : m = 8*w+1) (hsize : 3 ^ m < E) (he8 : E % 8 = 5) (hew : E ≡ 1 [MOD w])
    (x : ℕ) :
    3 ^ m < A*w*m*x+E ∧ (A*w*m*x+E) % (m-1) = (m-1)/2+1 := by
  have H : A*w*m*x+E ≡ E [MOD A*w] :=
    Nat.ModEq.modulus_mul_add.of_dvd (dvd_mul_right (A*w) m)
  refine ⟨hsize.trans_le (Nat.le_add_left _ _), residue hm hw ?_ ?_⟩
  · exact Eq.trans (H.of_dvd (h8.trans (dvd_mul_right _ _))) he8
  exact (H.of_dvd (dvd_mul_left _ _)).trans hew

lemma extendLines {d n A B m w E X : ℕ} {R : Rows}
    (L : Lines d n A R) (P : Pending n A B R) (pm : m.Prime) (hm : m % 48 = 41)
    (hw : m = 8*w+1) (hsize : 3^m < E) (hE : m * E = A * X + B)
    (he8 : E % 8 = 5) (hew : E ≡ 1 [MOD w])
    (hclean : ∀ j < n, ∀ p : ℕ, Nat.Prime p → p ∣ A*w*m → ¬ p ∣ R.C j * X + R.F j)
    (hunit : ∀ p : ℕ, Nat.Prime p → p ∣ A*w*m → ¬ p ∣ E) :
    Lines d (n+1) (A*w*m) (R.extend n m (A*w*m) E (m*w*m) X) := by
  have hpos : 0 < w := by omega
  have hY := Nat.mul_pos (Nat.mul_pos pm.pos hpos) pm.pos
  have hH := Nat.mul_pos (Nat.mul_pos L.pos hpos) pm.pos
  have hd : A ∣ A*w*m := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  refine ⟨hH, L.eight.trans hd, L.three.trans hd, L.five.trans hd,
    fun p hp hb => (L.small p hp hb).trans hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases h : j < n
    · simpa only [Rows.extend, if_pos h] using Nat.mul_pos (L.slope j h) hY
    simpa only [Rows.extend, if_neg h] using hH
  · intro j hj p hp
    by_cases h : j < n
    · simp only [Rows.extend, if_pos h, hp.dvd_mul, L.support j h p hp]
      tauto
    simp [Rows.extend, h]
  · intro j hj p hp hpd
    by_cases h : j < n
    · simpa only [Rows.extend, if_pos h] using hclean j h p hp hpd
    simpa only [Rows.extend, if_neg h] using hunit p hp hpd
  · intro j hj
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hj'
    · simp only [Rows.val, Rows.extend, lt_self_iff_false, if_false]
      exact ⟨pm, by omega, nodeNew L.eight hm hw hsize he8 hew⟩
    obtain ⟨hp, h24, H⟩ := L.node j hj'
    refine ⟨by simpa [Rows.extend, hj'], by simpa [Rows.extend, hj'], fun x => ?_⟩
    rw [Rows.val_old R hj']
    simpa [Rows.extend, hj'] using H (m*w*m*x+X)
  · intro j hj x
    have hj0 : j < n := by omega
    rw [Rows.val_old R hj0]
    by_cases h : j+1 < n
    · rw [Rows.val_old R h]
      simpa only [Rows.extend, if_pos hj0, if_pos h] using L.edge j h (m*w*m*x+X)
    have he : j+1 = n := by omega
    rw [he, Rows.val_new]
    have H := P.link j he (m*w*m*x+X)
    simp only [Rows.extend, if_pos hj0, lt_self_iff_false, if_false]
    refine ⟨H.1, H.2.trans ?_⟩
    rw [mul_add m, hE]
    ring

/-- Extend by a new row for any multiplier used in the chain. -/
lemma advance {d n A B u : ℕ} {R : Rows}
    (L : Lines d n A R) (P : Pending n A B R) (hu : 0 < u) (hu6 : u ≤ 6) :
    ∃ H : ℕ, ∃ S : Rows, Lines d (n+1) H S ∧ Output n H u S := by
  let D := A + ∑ j ∈ range n, B * R.C j
  have haD : A ≤ D := Nat.le_add_right _ _
  have hD (j : ℕ) (hj : j < n) : B * R.C j ≤ D :=
    (single_le_sum (f := fun i => B * R.C i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hj)).trans (Nat.le_add_left _ _)
  obtain ⟨m,w,pm,hm,hw,havoid,hnew⟩ := pickPrime u B D hu6
  have hm48 : m % 48 = 41 := hm
  have hm6 : 6 < m := by omega
  have hw0 : 0 < w := by omega
  have havoid' (p : ℕ) (hp : p.Prime) (hd : p ∣ A) :=
    havoid p hp ((Nat.le_of_dvd L.pos hd).trans haD)
  have ham := Nat.coprime_of_dvd (fun p hp hd => (havoid' p hp hd).1)
  have haw := Nat.coprime_of_dvd (fun p hp hd => (havoid' p hp hd).2.1)
  obtain ⟨E,X,hsize,hE,he8,hew,hdiv⟩ := offset L.pos L.eight P.mod8 pm hm48 hw ham haw hu hu6
  let H := A*w*m
  let Y := m*w*m
  have hclean : ∀ j < n, ∀ p : ℕ, Nat.Prime p → p ∣ H → ¬ p ∣ R.C j * X + R.F j := by
    intro j hj p hp hd
    unfold H at hd
    rw [hp.dvd_mul, hp.dvd_mul] at hd
    rcases hd with (hd | hd) | hd
    · exact avoidAdd (dvd_mul_of_dvd_left ((L.support j hj p hp).mpr hd) X) (L.clean j hj p hp hd)
    · have hlt : D < p := lt_of_not_ge fun h => (havoid p hp h).2.1 hd
      exact oldUnit (P.det j hj) ((hD j hj).trans_lt hlt) hE le_rfl (oneWhenDivides hw hd hew)
    · have hlt : D < p := lt_of_not_ge fun h => (havoid p hp h).1 hd
      exact oldUnit (P.det j hj) ((hD j hj).trans_lt hlt) hE (by decide : 0 ≤ 1)
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd E))
  have hunit := unitOffset P.clean pm hm6 hE hew hdiv
  refine ⟨H, R.extend n m H E Y X, extendLines L P pm hm48 hw hsize hE he8 hew hclean hunit,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Rows.extend]
  · simpa only [Rows.extend, lt_self_iff_false, if_false] using he8
  · simpa only [Rows.extend, lt_self_iff_false, if_false] using hm48
  · intro j hj
    simpa only [Rows.extend, lt_self_iff_false, if_false, if_pos hj] using
      newDet (P.det j hj) hE pm.pos hw0
  · intro x
    rw [Rows.val_new, mul_add, add_assoc]
    simp only [Rows.extend, lt_self_iff_false, if_false]
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left m (A*w)) x) u) hdiv
  · simp only [Rows.extend, lt_self_iff_false, if_false]
    exact unitNext pm hE hew hdiv (fun p hp hd => (havoid' p hp hd).2.2) hnew

lemma power8 {m : ℕ} (hm : m % 48 = 41) : 3 ^ m % 8 = 3 := by
  have H := reducePow (by decide : 3 ^ 2 ≡ 1 [MOD 8]) m
  rw [show m % 2 = 1 by omega] at H
  exact H

lemma twoDvd {H : ℕ} (h : 8 ∣ H) : 2 ∣ H := dvd_trans (by decide : 2 ∣ 8) h

lemma twoSupport {H p : ℕ} (h : 8 ∣ H) (hp : Nat.Prime p) :
    p ∣ 2*H ↔ p ∣ H := by
  rw [hp.dvd_mul]
  exact or_iff_right_of_imp (fun hd => hd.trans (twoDvd h))

lemma Lines.twice {d n H : ℕ} {R : Rows} (L : Lines d n H R) :
    Lines d n (2*H) R := by
  exact ⟨Nat.mul_pos (by decide) L.pos, dvd_mul_of_dvd_right L.eight _,
    dvd_mul_of_dvd_right L.three _, dvd_mul_of_dvd_right L.five _,
    fun p hp hb => dvd_mul_of_dvd_right (L.small p hp hb) _,
    L.slope, fun j hj p hp => (L.support j hj p hp).trans (twoSupport L.eight hp).symm,
    fun j hj p hp hd => L.clean j hj p hp ((twoSupport L.eight hp).mp hd), L.node, L.edge⟩

lemma restore {d n H : ℕ} {R : Rows} (L : Lines d (n+1) H R) (O : Output n H 2 R) :
    Pending (n+1) (2*H) (3 ^ R.m n + 2 * R.F n) R := by
  have h8 := power8 O.exp
  have h3 : 3 ∣ 3 ^ R.m n := dvd_pow_self _ (L.node n (Nat.lt_succ_self _)).1.ne_zero
  have hF := L.clean n (Nat.lt_succ_self _) 3 Nat.prime_three L.three
  have hmod := O.mod8
  have hp := (L.node n (Nat.lt_succ_self _)).1
  have hone : 1 < 3 ^ R.m n := one_lt_pow₀ (by decide) hp.ne_zero
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro p pp hd
    by_cases h : 3 < p
    · exact O.next p pp h ((twoSupport L.eight pp).mp hd)
    have := pp.two_le
    interval_cases p <;> omega
  · intro j hj
    have hle : H * R.F j ≤ R.F n * R.C j := by
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with he | hl
      · rw [he, O.coeff, mul_comm]
      exact (O.det j hl).le
    have hlt : R.C j < 3 ^ R.m n * R.C j := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hone (L.slope j hj)
    calc
      _ = R.C j + 2 * (H * R.F j) := by ring
      _ < 3 ^ R.m n * R.C j + 2 * (R.F n * R.C j) :=
        Nat.add_lt_add_of_lt_of_le hlt (Nat.mul_le_mul_left 2 hle)
      _ = _ := by ring
  · intro j hj x
    have he : j = n := by omega
    subst j
    refine ⟨O.terminal x, ?_⟩
    rw [Rows.val, O.coeff]
    ring

/-- A starting numerator covering all small primes, including 2,3,5. -/
lemma initial (d : ℕ) :
    ∃ A B : ℕ, ∃ R : Rows, Lines d 0 A R ∧ Pending 0 A B R := by
  let s := (d+5).primesLE.erase 2
  let J := ∏ p ∈ s, p
  have hc : Nat.Coprime 2 J := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    obtain ⟨hne, h⟩ := mem_erase.mp hp
    exact (Nat.coprime_primes Nat.prime_two (Nat.mem_primesLE.mp h).2).mpr (Ne.symm hne)
  have ho : ¬ 2 ∣ J := Nat.prime_two.coprime_iff_not_dvd.mp hc
  have hj : 0 < J := by omega
  have hd (p : ℕ) (hp : Nat.Prime p) (h : p ≤ d+5) : p ∣ 8*J := by
    by_cases h2 : p = 2
    · exact h2 ▸ dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _
    apply dvd_mul_of_dvd_right
    exact dvd_prod_of_mem (fun i => i) (mem_erase.mpr ⟨h2,Nat.mem_primesLE.mpr ⟨h,hp⟩⟩)
  let R : Rows := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
  refine ⟨8*J, 4*J+1, R, ?_, ?_⟩
  · exact ⟨by positivity, dvd_mul_right _ _, hd 3 Nat.prime_three (by omega),
      hd 5 (by decide) (by omega), fun p hp h => hd p hp (by omega),
      fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega,
      fun _ h => by omega⟩
  · refine ⟨by omega, ?_, fun _ h => by omega, fun _ h => by omega⟩
    intro p hp h
    rcases hp.dvd_mul.mp h with h | h
    · rw [show 8 = 2 ^ 3 by decide] at h
      have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      subst p; omega
    exact avoidAdd (dvd_mul_of_dvd_right h 4) hp.not_dvd_one

lemma build (d n : ℕ) : ∃ A B : ℕ, ∃ R : Rows, Lines d n A R ∧ Pending n A B R := by
  induction n with
  | zero => exact initial d
  | succ n ih =>
    obtain ⟨A,B,R,L,P⟩ := ih
    obtain ⟨H,S,L',O⟩ := advance (u := 2) L P (by decide) (by decide)
    exact ⟨2*H, _, S, L'.twice, restore L' O⟩

lemma terminalCoeffs {d H t c : ℕ} {R : Rows}
    (L : Lines d (d+1) H R) (O : Output d H t R)
    (ht : (t = 4 ∧ c = 1) ∨ (t = 5 ∧ c = 4) ∨ (t = 6 ∧ c = 3)) :
    ∃ U V : ℕ, c*U = t*H ∧ c*V = 3 ^ R.m d + t * R.F d ∧
      0 < U ∧ 2 ∣ U ∧ 3 ∣ U ∧ ¬ 2 ∣ V ∧ ¬ 3 ∣ V := by
  have h8 := power8 O.exp
  have h9 : 9 ∣ 3 ^ R.m d := pow_dvd_pow 3 (L.node d (Nat.lt_succ_self _)).1.two_le
  have hF := L.clean d (Nat.lt_succ_self _) 3 Nat.prime_three L.three
  have hmod := O.mod8
  have hp := L.pos
  have he := L.eight
  have h3 := L.three
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨4*H, 3 ^ R.m d + 4 * R.F d, by omega⟩
  · exact ⟨5*H/4, (3 ^ R.m d + 5 * R.F d)/4, by omega⟩
  · exact ⟨2*H, (3 ^ R.m d + 6 * R.F d)/3, by omega⟩

lemma lastLine {d H t c : ℕ} {R : Rows}
    (L : Lines d (d+1) H R) (O : Output d H t R)
    (ht : (t = 4 ∧ c = 1) ∨ (t = 5 ∧ c = 4) ∨ (t = 6 ∧ c = 3)) :
    ∃ U V : ℕ, 0 < U ∧ U.Coprime V ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ d+2 → p ∣ U) ∧
      ∀ x : ℕ, 3 ^ R.m d + t * R.val d x = c * (U*x+V) := by
  obtain ⟨U,V,hU,hV,hpos,h2,h3,hv2,hv3⟩ := terminalCoeffs L O ht
  have hc : 0 < c ∧ c ≤ 4 := by omega
  have hc' (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : ¬ p ∣ c := by
    intro hd
    have := Nat.le_of_dvd hc.1 hd
    have he : p = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (he ▸ hp)
  have ht' (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ t) : p ∣ H := by
    have := Nat.le_of_dvd (show 0 < t by omega) hd
    have := hp.two_le
    have hh : p ≤ 6 := by omega
    interval_cases p
    · exact twoDvd L.eight
    · exact L.three
    · exact ((by decide : ¬ Nat.Prime 4) hp).elim
    · exact L.five
    · exact ((by decide : ¬ Nat.Prime 6) hp).elim
  refine ⟨U, V, hpos, Nat.coprime_of_dvd ?_, ?_, ?_⟩
  · intro p hp hd hv
    by_cases h : 3 < p
    · have h' := dvd_mul_of_dvd_right hd c
      rw [hU] at h'
      have hH := (hp.dvd_mul.mp h').elim (ht' p hp) id
      exact O.next p hp h hH (hV ▸ dvd_mul_of_dvd_right hv c)
    have := hp.two_le
    interval_cases p <;> contradiction
  · intro p hp hpd
    by_cases h : 3 < p
    · have hd := dvd_mul_of_dvd_right (L.small p hp hpd) t
      rw [← hU] at hd
      exact (hp.dvd_mul.mp hd).resolve_left (hc' p hp h)
    have := hp.two_le
    interval_cases p <;> assumption
  · intro x
    rw [Rows.val, O.coeff, mul_add c, ← mul_assoc c U, hU, hV]
    ring

end LocalChains

open LocalChains in
theorem OMA.solution : OMA.R_oeis_a374911_R2.H1 := by
  intro d t c ht
  obtain ⟨A,B,R,L,P⟩ := build d d
  obtain ⟨H,S,G,O⟩ := advance (u := t) L P (by omega) (by omega)
  obtain ⟨U,V,hU,hUV,hsmall,hend⟩ := lastLine G O ht
  let a := fun i => if i < d+1 then S.C i else U
  let b := fun i => if i < d+1 then S.F i else V
  have he (j : ℕ) (hj : j < d+1) (x : ℕ) : a j * x + b j = S.val j x := by
    simp only [a, b, if_pos hj, Rows.val]
  refine ⟨S.m, a, b, ?_, ?_, ?_⟩
  · intro j hj
    by_cases h : j < d+1
    · simp only [a, b, if_pos h]
      exact ⟨G.slope j h, Nat.coprime_of_dvd fun p hp hd =>
        G.clean j h p hp ((G.support j h p hp).mp hd)⟩
    simpa only [a, b, if_neg h] using And.intro hU hUV
  · intro p hp hpd
    refine ⟨0, ?_⟩
    intro j hj
    by_cases h : j < d+1
    · simpa only [mul_zero, zero_add, b, if_pos h] using
        G.clean j h p hp (G.small p hp hpd)
    simp only [mul_zero, zero_add, b, if_neg h]
    intro hd
    exact hp.not_dvd_one (hUV.gcd_eq_one ▸ Nat.dvd_gcd (hsmall p hp hpd) hd)
  · intro x
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      have hj' : j < d+1 := by omega
      obtain ⟨pp,h24,hval⟩ := G.node j hj'
      rw [he j hj']
      exact ⟨pp,h24,hval x⟩
    · intro j hj
      rw [he j (by omega), he (j+1) (by omega)]
      exact G.edge j (by omega) x
    · rw [he d (by omega)]
      exact O.terminal x
    · rw [he d (by omega)]
      simpa only [a, b, lt_self_iff_false, if_false] using hend x
