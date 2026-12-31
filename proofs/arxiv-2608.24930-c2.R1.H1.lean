import OMAReductions.R_arxiv_2608_24930_c2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Reduction arxiv-2608.24930-c2.R1 of On the sum of least prime factors in short intervals
-- Credit: @MonMothma1ABY
-- Preserves upstream credit: @MonMothma1ABY (reduction)

noncomputable section
open Finset Filter Real

namespace ClosePrimeSieve

def primes (m : ℕ) := (Nat.primesLE m).erase 2

lemma info {p m : ℕ} (hp : p ∈ primes m) : p.Prime ∧ p ≤ m ∧ 3 ≤ p := by
  obtain ⟨hne, h⟩ := mem_erase.mp hp
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp h
  have := hpr.two_le
  exact ⟨hpr, hle, by omega⟩

def modulus (A : Finset ℕ) := ∏ p ∈ A, p

lemma mod_pos {A : Finset ℕ} (ha : ∀ p ∈ A, Nat.Prime p) : 0 < modulus A :=
  prod_pos fun p hp => (ha p hp).pos

lemma log_mod {A : Finset ℕ} (ha : ∀ p ∈ A, Nat.Prime p) :
    log (modulus A) = ∑ p ∈ A, log p := by
  rw [modulus, Nat.cast_prod, Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (ha p hp).ne_zero

-- A finite change of variables for nonnegative sums.
lemma sum_inject {ι κ : Type} {s : Finset ι} {t : Finset κ} (e : ι → κ)
    {f : ι → ℝ} {g : κ → ℝ} (ht : ∀ j ∈ t, 0 ≤ g j)
    (hm : ∀ i ∈ s, e i ∈ t) (hi : Set.InjOn e ↑s)
    (hf : ∀ i ∈ s, f i ≤ g (e i)) : ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  classical
  calc
    _ ≤ ∑ i ∈ s, g (e i) := sum_le_sum hf
    _ = ∑ j ∈ s.image e, g j := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) fun j hj _ => ht j hj

-- Delete one prime at a time from a harmonic sum.
def rough (m : ℕ) (P : Finset ℕ) :=
  (Icc 1 m).filter fun n => ∀ p ∈ P, ¬ p ∣ n

def mass (m : ℕ) (P : Finset ℕ) := ∑ n ∈ rough m P, (n : ℝ)⁻¹

def fac (p : ℕ) : ℝ := p / ((p : ℝ) - 1)

lemma fac_pos {p : ℕ} (hp : Nat.Prime p) : 0 < fac p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold fac
  exact div_pos (by linarith) (by linarith)

lemma delete_prime (m : ℕ) (P : Finset ℕ) {p : ℕ} (hp : Nat.Prime p) :
    mass m P ≤ fac p * mass m (insert p P) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hd : 0 < (p : ℝ) - 1 := by linarith
  have eq : rough m (insert p P) = (rough m P).filter (fun n => ¬ p ∣ n) := by
    ext n
    simp [rough, and_assoc, and_comm, and_left_comm]
  have step : (∑ n ∈ (rough m P).filter (fun n => p ∣ n), (n : ℝ)⁻¹ * p) ≤ mass m P := by
    unfold mass
    refine sum_inject (fun n : ℕ => n / p) (fun j _ => by positivity) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn, hdiv⟩ := mem_filter.mp hn
      obtain ⟨hb, hf⟩ := mem_filter.mp hn
      obtain ⟨hl, hu⟩ := mem_Icc.mp hb
      have he := Nat.div_mul_cancel hdiv
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, (Nat.div_le_self n p).trans hu⟩, ?_⟩
      · by_contra hz
        have hz' : n / p = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hz)
        rw [hz', zero_mul] at he
        omega
      · exact fun q hq hqn => hf q hq (hqn.trans (Nat.div_dvd_of_dvd hdiv))
    · intro a ha b hb e
      exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
        ((congrArg (· * p) e).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
    · intro n hn
      have e : ((n / p : ℕ) : ℝ) * p = n := by
        exact_mod_cast Nat.div_mul_cancel (mem_filter.mp hn).2
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      rw [← e, mul_inv, mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  rw [← sum_mul] at step
  have splitSum := sum_filter_add_sum_filter_not (rough m P) (fun n => p ∣ n)
    (fun n => (n : ℝ)⁻¹)
  unfold mass at *
  rw [eq, fac, div_mul_eq_mul_div, le_div_iff₀ hd]
  nlinarith only [step, congrArg (fun x : ℝ => x * p) splitSum]

lemma harmonic_product (m : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    mass m ∅ ≤ (∏ p ∈ P, fac p) * mass m P := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
    have ht : ∀ q ∈ P, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    rw [prod_insert h, mul_assoc, mul_left_comm]
    exact (ih ht).trans (mul_le_mul_of_nonneg_left (delete_prime m P (hp p (mem_insert_self ..)))
      (prod_nonneg fun q hq => (fac_pos (ht q hq)).le))

lemma harmonic_lower {m : ℕ} (hm : 2 ≤ m) :
    log ((m : ℝ) + 1) ≤ 2 * ∏ p ∈ primes m, fac p := by
  have hm1 : 1 ≤ m := by omega
  have he : rough m (Nat.primesLE m) = {1} := by
    ext n
    rw [mem_singleton, rough, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hn, hnm⟩, hh⟩
      by_contra hne
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
      exact hh p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hd).trans hnm, hp⟩) hd
    · rintro rfl
      exact ⟨⟨le_rfl, hm1⟩, fun p hp hd =>
        (Nat.prime_of_mem_primesLE hp).ne_one (Nat.eq_one_of_dvd_one hd)⟩
  have hh : log ((m : ℝ) + 1) ≤ mass m ∅ := by
    simpa [mass, rough, harmonic_eq_sum_Icc] using log_add_one_le_harmonic m
  refine hh.trans ((harmonic_product m (Nat.primesLE m)
    (fun _ hp => Nat.prime_of_mem_primesLE hp)).trans ?_)
  have h2 := Nat.mem_primesLE.mpr ⟨hm, Nat.prime_two⟩
  rw [mass, he, sum_singleton, Nat.cast_one, inv_one, mul_one,
    ← mul_prod_erase _ fac h2]
  norm_num [primes, fac]

-- A first moment bound from the product of the distinct prime factors of n.
lemma log_total (m : ℕ) :
    (∑ p ∈ primes m, ((m / p : ℕ) : ℝ) * log p) ≤ m * log m := by
  calc
    _ = ∑ p ∈ primes m, ∑ n ∈ range m, if p ∣ n + 1 then log p else 0 := by
      apply sum_congr rfl
      intro p _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
    _ = ∑ n ∈ range m, ∑ p ∈ primes m, if p ∣ n + 1 then log p else 0 := sum_comm
    _ ≤ ∑ _n ∈ range m, log m := by
      apply sum_le_sum
      intro n hn
      rw [← sum_filter]
      let A := (primes m).filter (fun p => p ∣ n + 1)
      have ha : ∀ p ∈ A, Nat.Prime p := fun p hp => (info (mem_filter.mp hp).1).1
      have hdiv : modulus A ∣ n + 1 :=
        prod_primes_dvd _ (fun p hp => (ha p hp).prime) fun _ hp => (mem_filter.mp hp).2
      rw [← log_mod ha]
      exact Real.log_le_log (by exact_mod_cast mod_pos ha)
        (by exact_mod_cast (Nat.le_of_dvd (Nat.succ_pos n) hdiv).trans (mem_range.mp hn))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

def roots (h p : ℕ) : Finset (ZMod p) := {0, -(h : ZMod p)}

def coeff (h p : ℕ) : ℝ := (roots h p).card / ((p : ℝ) - (roots h p).card)

lemma roots_card (h p : ℕ) :
    ((roots h p).card : ℝ) = if p ∣ h then 1 else 2 := by
  by_cases hd : p ∣ h
  · simp [roots, hd, (ZMod.natCast_eq_zero_iff h p).mpr hd]
  · have hn : (0 : ZMod p) ≠ -(h : ZMod p) :=
      Ne.symm (neg_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff h p).mp hd))
    have hm : (0 : ZMod p) ∉ ({-(h : ZMod p)} : Finset (ZMod p)) :=
      fun he => hn (mem_singleton.mp he)
    rw [roots, card_insert_of_notMem hm, if_neg hd]
    norm_num

lemma coeff_bounds (h : ℕ) {p : ℕ} (hp : 3 ≤ p) :
    0 ≤ coeff h p ∧ coeff h p ≤ 2 ∧ coeff h p ≤ 6 / p := by
  have ht : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hu : ((roots h p).card : ℝ) ≤ 2 := by
    rw [roots_card]
    split <;> norm_num
  have hl : (0 : ℝ) ≤ (roots h p).card := by positivity
  have hd : 0 < (p : ℝ) - (roots h p).card := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  unfold coeff
  refine ⟨div_nonneg hl hd.le, (div_le_iff₀ hd).mpr (by linarith), ?_⟩
  rw [div_le_div_iff₀ hd hp0]
  nlinarith only [hu, ht, mul_le_mul_of_nonneg_right hu hp0.le]

def wt (h : ℕ) (A : Finset ℕ) := ∏ p ∈ A, coeff h p

def euler (h m : ℕ) := ∏ p ∈ primes m, (1 + coeff h p)

def family (m : ℕ) := (primes m).powerset.filter (fun A => modulus A ≤ m ^ 24)

def gain (h m : ℕ) := ∑ A ∈ family m, wt h A

lemma wt_nn (h : ℕ) {m : ℕ} {A : Finset ℕ} (ha : A ⊆ primes m) : 0 ≤ wt h A :=
  prod_nonneg fun _ hp => (coeff_bounds h (info (ha hp)).2.2).1

lemma mem_family {m : ℕ} {A : Finset ℕ} (ha : A ∈ family m) :
    A ⊆ primes m ∧ modulus A ≤ m ^ 24 :=
  ⟨mem_powerset.mp (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩

lemma gain_one (h : ℕ) {m : ℕ} (hm : 2 ≤ m) : 1 ≤ gain h m := by
  have h0 : ∅ ∈ family m := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simpa [modulus] using
      (one_le_pow₀ (show 1 ≤ m by omega) : 1 ≤ m ^ 24)⟩
  simpa [wt, gain] using single_le_sum
    (f := wt h) (fun _ ha => wt_nn h (mem_family ha).1) h0

lemma log_coeff_sum (h : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (∑ p ∈ primes m, coeff h p * log p) ≤ 12 * log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply le_of_mul_le_mul_left _ hm0
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primes m, 12 * (((m / p : ℕ) : ℝ) * log p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpr, hpm, hp3⟩ := info hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hdiv : (m : ℝ) ≤ 2 * ((m / p : ℕ) : ℝ) * p := by
        have hn : 1 ≤ m / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa using hpm)
        have he := Nat.mod_add_div m p
        have hr := Nat.mod_lt m hpr.pos
        have hd : m ≤ 2 * (m / p) * p := by
          nlinarith only [he, hr, Nat.mul_le_mul_left p hn]
        exact_mod_cast hd
      rw [← mul_assoc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
      refine (mul_le_mul_of_nonneg_left (coeff_bounds h hp3).2.2 hm0.le).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hp0]
      linarith
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [log_total m]

lemma log_moment (h m : ℕ) :
    (∑ A ∈ (primes m).powerset, wt h A * log (modulus A)) ≤
      (∑ p ∈ primes m, coeff h p * log p) * euler h m := by
  have he : euler h m = ∑ A ∈ (primes m).powerset, wt h A :=
    prod_one_add (f := coeff h) (primes m)
  calc
    _ = ∑ A ∈ (primes m).powerset, ∑ p ∈ primes m,
          if p ∈ A then wt h A * log p else 0 := by
      apply sum_congr rfl
      intro A ha
      have hs := mem_powerset.mp ha
      rw [log_mod (fun p hp => (info (hs hp)).1), mul_sum, ← sum_filter,
        filter_mem_eq_inter, inter_eq_right.mpr hs]
    _ ≤ _ := by
      rw [sum_comm, sum_mul, he]
      apply sum_le_sum
      intro p hp
      rw [← sum_filter, mul_sum]
      have hc := (coeff_bounds h (info hp).2.2).1
      have hl := Real.log_natCast_nonneg p
      apply sum_inject (fun A : Finset ℕ => A.erase p)
      · intro A ha
        exact mul_nonneg (mul_nonneg hc hl) (wt_nn h (mem_powerset.mp ha))
      · intro A ha
        exact mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp (mem_filter.mp ha).1))
      · intro A ha B hb e
        change A.erase p = B.erase p at e
        rw [← insert_erase (mem_filter.mp ha).2, e, insert_erase (mem_filter.mp hb).2]
      · intro A ha
        unfold wt
        rw [← mul_prod_erase A _ (mem_filter.mp ha).2]
        exact le_of_eq (by ring)

lemma euler_le (h : ℕ) {m : ℕ} (hm : 2 ≤ m) : euler h m ≤ 2 * gain h m := by
  have hl : 0 < log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have he : 0 ≤ euler h m := prod_nonneg fun p hp =>
    add_nonneg zero_le_one (coeff_bounds h (info hp).2.2).1
  have bound := (log_moment h m).trans (mul_le_mul_of_nonneg_right (log_coeff_sum h hm) he)
  have tail : 24 * log m * euler h m ≤
      (∑ A ∈ (primes m).powerset, wt h A * log (modulus A)) + 24 * log m * gain h m := by
    rw [euler, prod_one_add, gain, family, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro A ha
    have hw := wt_nn h (mem_powerset.mp ha)
    change 24 * log m * wt h A ≤ _
    split_ifs with hc
    · exact le_add_of_nonneg_left (mul_nonneg hw (Real.log_natCast_nonneg _))
    · rw [mul_zero, add_zero, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hw
      have hm0 : 0 < m := by omega
      have hlog := Real.log_le_log (show (0 : ℝ) < (m : ℝ) ^ 24 by positivity)
        (show (m : ℝ) ^ 24 ≤ modulus A by exact_mod_cast (le_of_not_ge hc))
      rw [Real.log_pow] at hlog
      norm_num at hlog
      exact hlog
  apply le_of_mul_le_mul_left _ hl
  linarith only [tail, bound]

-- The additional factor at primes dividing a positive shift.
def cost (m h : ℕ) : ℝ := ∏ p ∈ primes m, (1 + if p ∣ h then 2 / (p : ℝ) else 0)

lemma cost_one (m h : ℕ) : 1 ≤ cost m h := by
  apply one_le_prod
  intro p _
  apply le_add_of_nonneg_right
  split <;> positivity

lemma local_lower (h : ℕ) {p : ℕ} (hp : 3 ≤ p) :
    fac p ^ 2 ≤ (1 + coeff h p) * (1 + if p ∣ h then 2 / (p : ℝ) else 0) := by
  have ht : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0 : ℝ) < p := by linarith
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  have h2 : 0 < (p : ℝ) - 2 := by linarith
  rw [fac, coeff, roots_card]
  split_ifs <;> field_simp <;> nlinarith

lemma gain_lower (h : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    log ((m : ℝ) + 1) ^ 2 ≤ 8 * gain h m * cost m h := by
  have h0 : 0 ≤ log ((m : ℝ) + 1) := Real.log_nonneg (by simp)
  have ht : (∏ p ∈ primes m, fac p) ^ 2 ≤ euler h m * cost m h := by
    rw [← prod_pow, euler, cost, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => sq_nonneg _) (fun p hp => local_lower h (info hp).2.2)
  have h1 := pow_le_pow_left₀ h0 (harmonic_lower hm) 2
  have h2 := mul_le_mul_of_nonneg_right (euler_le h hm) (zero_le_one.trans (cost_one m h))
  linarith only [h1, ht, h2]

lemma cost_exp (m : ℕ) :
    (∏ p ∈ primes m, (1 + 2 / (p : ℝ) / p)) ≤ exp 4 := by
  have hb : (∑ p ∈ primes m, 2 / (p : ℝ) / p) ≤ 4 := by
    have hs : primes m ⊆ Ioo 0 (m + 1) := fun p hp =>
      mem_Ioo.mpr ⟨(info hp).1.pos, Nat.lt_succ_of_le (info hp).2.1⟩
    calc
      _ = 2 * ∑ p ∈ primes m, ((p : ℝ) ^ 2)⁻¹ := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ => by rw [div_div, sq, div_eq_mul_inv]
      _ ≤ 2 * ∑ p ∈ Ioo 0 (m + 1), ((p : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
      _ ≤ _ := by
        have ht := sum_Ioo_inv_sq_le (α := ℝ) 0 (m + 1)
        norm_num at ht
        linarith
  refine le_trans ?_ (Real.exp_le_exp.mpr hb)
  rw [Real.exp_sum]
  exact prod_le_prod (fun _ _ => by positivity) fun p _ => by
    rw [add_comm]
    exact Real.add_one_le_exp _

lemma cost_average (m H : ℕ) :
    (∑ k ∈ range H, cost m (k + 1)) ≤ H * exp 4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_exp m) (Nat.cast_nonneg H))
  simp only [cost, prod_one_add]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro A ha
  have hap : ∀ p ∈ A, Nat.Prime p := fun p hp => (info (mem_powerset.mp ha hp)).1
  have hpos : (0 : ℝ) < modulus A := by exact_mod_cast mod_pos hap
  have hdiv : ((H / modulus A : ℕ) : ℝ) ≤ H / (modulus A : ℝ) :=
    (le_div_iff₀ hpos).mpr (by exact_mod_cast Nat.div_mul_le_self H (modulus A))
  let w := ∏ p ∈ A, 2 / (p : ℝ)
  have hw : 0 ≤ w := prod_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ k ∈ range H, if modulus A ∣ k + 1 then w else 0 := by
      apply sum_le_sum
      intro k _
      rw [Finset.prod_ite_zero]
      by_cases ht : ∀ p ∈ A, p ∣ k + 1
      · have hd : modulus A ∣ k + 1 :=
          prod_primes_dvd _ (fun p hp => (hap p hp).prime) ht
        rw [if_pos ht, if_pos hd]
      · rw [if_neg ht]
        split
        · exact hw
        · exact le_rfl
    _ = ((H / modulus A : ℕ) : ℝ) * w := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
    _ ≤ H / (modulus A : ℝ) * w := mul_le_mul_of_nonneg_right hdiv hw
    _ = _ := by
      rw [prod_div_distrib, modulus, Nat.cast_prod]
      unfold w
      ring

-- Product orthogonality over complete periods.
lemma crt_sum (A : Finset ℕ) (ha : ∀ p ∈ A, Nat.Prime p)
    (f : ∀ p : ℕ, ZMod p → ℝ) (g : ℕ → ℝ)
    (hf : ∀ p ∈ A, ∀ [NeZero p], (∑ x : ZMod p, f p x) = g p) :
    (∑ n ∈ range (modulus A), ∏ p ∈ A, f p n) = ∏ p ∈ A, g p := by
  let a : A → ℕ := fun i => i.val
  have hc : Pairwise (fun i j => Nat.Coprime (a i) (a j)) := by
    intro i j hij
    exact (Nat.coprime_primes (ha _ i.property) (ha _ j.property)).mpr
      (fun he => hij (Subtype.ext he))
  let nz : ∀ i : A, NeZero (a i) := fun i => ⟨(ha _ i.property).ne_zero⟩
  let D := ∏ i, a i
  have hd : D = modulus A := prod_coe_sort A (fun p => p)
  let nzD : NeZero D := ⟨by rw [hd]; exact (mod_pos ha).ne'⟩
  let e : ZMod D ≃+* (∀ i, ZMod (a i)) := ZMod.prodEquivPi a hc
  rw [← hd, ← prod_coe_sort A g]
  calc
    _ = ∑ x : (∀ i, ZMod (a i)), ∏ i, f (a i) (x i) := by
      refine sum_bij' (fun n _ => e (n : ZMod D)) (fun x _ => (e.symm x).val)
        (fun _ _ => mem_univ _) (fun _ _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_ ?_
      · intro n hn
        rw [RingEquiv.symm_apply_apply, ZMod.val_natCast_of_lt (mem_range.mp hn)]
      · intro x _
        rw [ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
      · intro n _
        rw [map_natCast]
        exact (prod_coe_sort A (fun p => f p n)).symm
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun i : A => ZMod (a i)) (fun i : A => f (a i))]
      exact prod_congr rfl fun i _ => hf (a i) i.property

def score (h p : ℕ) (x : ZMod p) : ℝ :=
  if x ∈ roots h p then -1 else coeff h p

lemma local_moments (h p : ℕ) [NeZero p] (hp : 3 ≤ p) :
    (∑ x : ZMod p, score h p x) = 0 ∧
    (∑ x : ZMod p, score h p x * score h p x) = p * coeff h p := by
  have hc : ((roots h p).card : ℝ) ≤ 2 := by
    rw [roots_card]
    split <;> norm_num
  have ht : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < (p : ℝ) - (roots h p).card := by linarith
  have hid : ((p : ℝ) - (roots h p).card) * coeff h p = (roots h p).card := by
    rw [coeff, mul_div_cancel₀ _ hd.ne']
  have aux (b c : ℝ) :
      (∑ x : ZMod p, if x ∈ roots h p then b else c) =
        (roots h p).card * b + ((p : ℝ) - (roots h p).card) * c := by
    calc
      _ = ∑ x : ZMod p, ((if x ∈ roots h p then b - c else 0) + c) := by
        apply sum_congr rfl
        intro x _
        split <;> ring
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
          sum_const, sum_const, card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul]
        ring
  constructor
  · unfold score
    rw [aux, hid]
    ring
  · calc
      _ = ∑ x : ZMod p, if x ∈ roots h p then (1 : ℝ) else coeff h p ^ 2 := by
        apply sum_congr rfl
        intro x _
        unfold score
        split <;> ring
      _ = _ := by
        rw [aux]
        linarith only [hid, congrArg (fun t : ℝ => t * coeff h p) hid]

def wave (h : ℕ) (A : Finset ℕ) (n : ℕ) := ∏ p ∈ A, score h p n

lemma extend_wave (h n : ℕ) {A T : Finset ℕ} (hs : A ⊆ T) :
    wave h A n = ∏ p ∈ T, if p ∈ A then score h p n else 1 := by
  unfold wave
  rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]

lemma orthogonal (h : ℕ) {m : ℕ} {A B : Finset ℕ}
    (ha : A ⊆ primes m) (hb : B ⊆ primes m) :
    (∑ n ∈ range (modulus (A ∪ B)), wave h A n * wave h B n) =
      (modulus (A ∪ B) : ℝ) * (if A = B then wt h A else 0) := by
  have hs : A ∪ B ⊆ primes m := union_subset ha hb
  let f : ∀ p : ℕ, ZMod p → ℝ := fun p x =>
    (if p ∈ A then score h p x else 1) * (if p ∈ B then score h p x else 1)
  let g : ℕ → ℝ := fun p => if p ∈ A ∧ p ∈ B then p * coeff h p else 0
  have he : (∑ n ∈ range (modulus (A ∪ B)), wave h A n * wave h B n) =
      ∏ p ∈ A ∪ B, g p := by
    refine Eq.trans ?_ (crt_sum (A ∪ B) (fun p hp => (info (hs hp)).1) f g ?_)
    · apply sum_congr rfl
      intro n _
      rw [extend_wave h n (show A ⊆ A ∪ B from subset_union_left),
        extend_wave h n (show B ⊆ A ∪ B from subset_union_right), ← prod_mul_distrib]
    · intro p hp inst
      obtain ⟨hu, hv⟩ := local_moments h p (info (hs hp)).2.2
      by_cases hpa : p ∈ A
      · by_cases hpb : p ∈ B
        · simpa [f, g, hpa, hpb] using hv
        · simpa [f, g, hpa, hpb] using hu
      · have hpb := (mem_union.mp hp).resolve_left hpa
        simpa [f, g, hpa, hpb] using hu
  rw [he]
  by_cases heq : A = B
  · subst B
    rw [if_pos rfl, union_idempotent, modulus, Nat.cast_prod, wt, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp => by simp [g, hp]
  · rw [if_neg heq, mul_zero]
    have hex : ∃ p ∈ A ∪ B, ¬ (p ∈ A ∧ p ∈ B) := by
      by_contra! hall
      exact heq (Subset.antisymm (fun p hp => (hall p (mem_union_left _ hp)).2)
        (fun p hp => (hall p (mem_union_right _ hp)).1))
    obtain ⟨p, hp, hne⟩ := hex
    exact prod_eq_zero hp (if_neg hne)

lemma period_bound (f : ℕ → ℝ) (N D : ℕ) (hD : 0 < D) (b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : ∀ n, f (D + n) = f n)
    (hf : ∀ n, f n ≤ b) (he : ∑ n ∈ range D, f n = D * c) :
    ∑ n ∈ range N, f n ≤ N * c + D * b := by
  have aux (k r : ℕ) (hr : r < D) :
      ∑ n ∈ range (D * k + r), f n ≤ ((D * k + r : ℕ) : ℝ) * c + D * b := by
    induction k with
    | zero =>
      rw [mul_zero, zero_add]
      calc
        _ ≤ ∑ _n ∈ range r, b := sum_le_sum fun n _ => hf n
        _ = (r : ℝ) * b := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hb)
    | succ k ih =>
      rw [Nat.mul_succ, add_comm (D * k), add_assoc, sum_range_add, he]
      simp_rw [hp]
      rw [Nat.cast_add]
      linarith
  simpa only [add_comm (D * (N / D)), Nat.mod_add_div] using
    aux (N / D) (N % D) (Nat.mod_lt _ hD)

lemma wave_bound (h n : ℕ) {m : ℕ} {A : Finset ℕ} (ha : A ∈ family m) :
    |wave h A n| ≤ (m : ℝ) ^ 24 := by
  rw [wave, abs_prod]
  refine le_trans ?_ (show (modulus A : ℝ) ≤ (m : ℝ) ^ 24 by
    exact_mod_cast (mem_family ha).2)
  rw [modulus, Nat.cast_prod]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro p hp
  have ht := (info ((mem_family ha).1 hp)).2.2
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast ht
  have hs := coeff_bounds h ht
  unfold score
  split
  · norm_num
    linarith
  · rw [abs_of_nonneg hs.1]
    linarith [hs.2.1]

lemma wave_period (h n : ℕ) {A : Finset ℕ} {D : ℕ} (hd : modulus A ∣ D) :
    wave h A (D + n) = wave h A n := by
  apply prod_congr rfl
  intro p hp
  have hpd : p ∣ D := (dvd_prod_of_mem (fun i => i) hp).trans hd
  rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff D p).mpr hpd, zero_add]

lemma cross_bound (N h : ℕ) {m : ℕ} {A B : Finset ℕ} (ha : A ∈ family m)
    (hb : B ∈ family m) :
    (∑ n ∈ range N, wave h A n * wave h B n) ≤
      N * (if A = B then wt h A else 0) + (m : ℝ) ^ 96 := by
  obtain ⟨sa, ua⟩ := mem_family ha
  obtain ⟨sb, ub⟩ := mem_family hb
  let D := modulus (A ∪ B)
  have hd : 0 < D := mod_pos fun p hp => (info (union_subset sa sb hp)).1
  have hu : D ≤ m ^ 24 * m ^ 24 := by
    have ht : D ∣ modulus A * modulus B := by
      refine ⟨modulus (A ∩ B), ?_⟩
      exact (prod_union_inter (s₁ := A) (s₂ := B) (f := fun p => p)).symm
    have hpa := mod_pos (A := A) fun p hp => (info (sa hp)).1
    have hpb := mod_pos (A := B) fun p hp => (info (sb hp)).1
    exact (Nat.le_of_dvd (Nat.mul_pos hpa hpb) ht).trans (Nat.mul_le_mul ua ub)
  have hda : modulus A ∣ D := prod_dvd_prod_of_subset _ _ _ subset_union_left
  have hdb : modulus B ∣ D := prod_dvd_prod_of_subset _ _ _ subset_union_right
  have hc : 0 ≤ if A = B then wt h A else 0 := by
    split
    · exact wt_nn h sa
    · exact le_rfl
  refine (period_bound (fun n => wave h A n * wave h B n) N D hd
    ((m : ℝ) ^ 24 * m ^ 24) _ (by positivity) hc ?_ ?_ (orthogonal h sa sb)).trans ?_
  · intro n
    rw [wave_period h n hda, wave_period h n hdb]
  · intro n
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (wave_bound h n ha) (wave_bound h n hb) (abs_nonneg _) (by positivity)
  · refine add_le_add le_rfl ?_
    have ht : (D : ℝ) ≤ (m : ℝ) ^ 24 * m ^ 24 := by exact_mod_cast hu
    exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans (le_of_eq (by ring))

lemma family_card (m : ℕ) : ((family m).card : ℝ) ≤ (m : ℝ) ^ 24 := by
  have hpr : ∀ A ∈ family m, ∀ p ∈ A, Nat.Prime p :=
    fun _ ha _ hp => (info ((mem_family ha).1 hp)).1
  have hcard : (family m).card ≤ (Icc 1 (m ^ 24)).card := by
    apply card_le_card_of_injOn modulus
    · intro A ha
      exact mem_Icc.mpr ⟨mod_pos (hpr A ha), (mem_family ha).2⟩
    · intro A ha B hb e
      exact (Nat.primeFactors_prod (hpr A ha)).symm.trans
        ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (hpr B hb)))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact_mod_cast hcard

def kernelSum (m h n : ℕ) := ∑ A ∈ family m, wave h A n

lemma square_bound (N m h : ℕ) :
    (∑ n ∈ range N, kernelSum m h n ^ 2) ≤ N * gain h m + (m : ℝ) ^ 144 := by
  calc
    _ = ∑ A ∈ family m, ∑ B ∈ family m, ∑ n ∈ range N, wave h A n * wave h B n := by
      simp only [kernelSum, sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      rw [sum_comm]
    _ ≤ ∑ A ∈ family m, ∑ B ∈ family m,
        ((N : ℝ) * (if A = B then wt h A else 0) + (m : ℝ) ^ 96) :=
      sum_le_sum fun _ ha => sum_le_sum fun _ hb => cross_bound N h ha hb
    _ = N * gain h m + (family m).card * ((family m).card * (m : ℝ) ^ 96) := by
      have diag (A : Finset ℕ) (ha : A ∈ family m) :
          (∑ B ∈ family m, ((N : ℝ) * (if A = B then wt h A else 0) + (m : ℝ) ^ 96)) =
            N * wt h A + (family m).card * (m : ℝ) ^ 96 := by
        rw [sum_add_distrib, ← mul_sum, sum_ite_eq_of_mem _ A (fun _ => wt h A) ha,
          sum_const, nsmul_eq_mul]
      rw [sum_congr rfl diag, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, gain]
    _ ≤ _ := by
      have ht := family_card m
      have he : ((family m).card : ℝ) * ((family m).card * (m : ℝ) ^ 96) ≤
          (m : ℝ) ^ 24 * ((m : ℝ) ^ 24 * (m : ℝ) ^ 96) := by gcongr
      exact add_le_add le_rfl (he.trans (le_of_eq (by ring)))

def pairs (N h : ℕ) := (range N).filter fun n => n.Prime ∧ (n + h).Prime

lemma wave_prime {m h n : ℕ} (hn : m < n) (hp : n.Prime) (hq : (n + h).Prime) :
    kernelSum m h n = gain h m := by
  apply sum_congr rfl
  intro A ha
  apply prod_congr rfl
  intro p hpa
  obtain ⟨hpr, hpm, _⟩ := info ((mem_family ha).1 hpa)
  have hu : p < n := hpm.trans_lt hn
  have h1 : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hpr hp]
    exact hu.ne
  have h2 : (n : ZMod p) ≠ -(h : ZMod p) := by
    rw [Ne, eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq hpr hq]
    exact (hu.trans_le (Nat.le_add_right ..)).ne
  simp [score, roots, h1, h2]

lemma sieve (N h : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ((pairs N h).card : ℝ) ≤ (m : ℝ) + N / gain h m + (m : ℝ) ^ 144 := by
  let T := (pairs N h).filter (fun n => m < n)
  have hcard : ((pairs N h).card : ℝ) ≤ (m : ℝ) + T.card := by
    have hs : pairs N h ⊆ Icc 1 m ∪ T := by
      intro n hn
      by_cases ht : m < n
      · exact mem_union_right _ (mem_filter.mpr ⟨hn, ht⟩)
      · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_filter.mp hn).2.1.pos, le_of_not_gt ht⟩)
    have hc := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  have hg := gain_one h hm
  have hg0 : 0 < gain h m := zero_lt_one.trans_le hg
  have hs : (T.card : ℝ) * gain h m ^ 2 ≤ N * gain h m + (m : ℝ) ^ 144 := by
    refine le_trans ?_ (square_bound N m h)
    calc
      _ = ∑ n ∈ T, kernelSum m h n ^ 2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro n hn
        obtain ⟨hn, ht⟩ := mem_filter.mp hn
        obtain ⟨_, hp, hq⟩ := mem_filter.mp hn
        rw [wave_prime ht hp hq]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).1) fun _ _ _ => sq_nonneg _
  have ht : (T.card : ℝ) ≤ N / gain h m + (m : ℝ) ^ 144 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hg0)
    rw [add_mul, sq, ← mul_assoc ((N : ℝ) / gain h m), div_mul_cancel₀ _ hg0.ne']
    have hle := hs.trans (add_le_add le_rfl
      (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hg hg)))
    simpa [sq] using hle
  linarith only [hcard, ht]

lemma gain_zero {m : ℕ} (hm : 2 ≤ m) :
    log ((m : ℝ) + 1) ≤ 4 * gain 0 m := by
  have he : (∏ p ∈ primes m, fac p) = euler 0 m := by
    apply prod_congr rfl
    intro p hp
    have ht : (3 : ℝ) ≤ p := by exact_mod_cast (info hp).2.2
    have hd : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [fac, coeff, roots_card, if_pos (dvd_zero p)]
    field_simp
    ring
  have hl := harmonic_lower hm
  rw [he] at hl
  linarith only [hl, euler_le 0 hm]

-- Counting ordered pairs by increasing shifts.
def ahead (L : ℝ) (p q : ℕ) : ℝ :=
  if p < q ∧ (q : ℝ) - p ≤ L then 1 else 0

lemma row (L : ℝ) (N p : ℕ) (hp : p ∈ (range N).filter Nat.Prime) :
    (∑ q ∈ (range N).filter Nat.Prime, ahead L p q) ≤
      ∑ k ∈ range ⌊L⌋₊, if p ∈ pairs N (k + 1) then (1 : ℝ) else 0 := by
  unfold ahead
  rw [← sum_filter]
  apply sum_inject (fun q : ℕ => q - p - 1)
  · intro k _
    split <;> norm_num
  · intro q hq
    obtain ⟨_, hpq, hL⟩ := mem_filter.mp hq
    have hq' : q - p ≤ ⌊L⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_sub hpq.le]; exact hL)
    rw [mem_range]
    omega
  · intro q hq r hr he
    have h1 := (mem_filter.mp hq).2.1
    have h2 := (mem_filter.mp hr).2.1
    dsimp only at he
    omega
  · intro q hq
    obtain ⟨hq, hpq, _⟩ := mem_filter.mp hq
    have he : p + (q - p - 1 + 1) = q := by omega
    have ht : p ∈ pairs N (q - p - 1 + 1) := mem_filter.mpr
      ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2, by rw [he]; exact (mem_filter.mp hq).2⟩
    rw [if_pos ht]

lemma split_pairs (N : ℕ) (L : ℝ) :
    let S := (range N).filter Nat.Prime
    (∑ p ∈ S, ((S.filter fun q : ℕ => |(p : ℝ) - q| ≤ L).card : ℝ)) ≤
      ((pairs N 0).card : ℝ) + 2 * ∑ k ∈ range ⌊L⌋₊, ((pairs N (k + 1)).card : ℝ) := by
  intro S
  have hdiag : pairs N 0 = S := by simp [pairs, S]
  have hu : (∑ p ∈ S, ∑ q ∈ S, ahead L p q) ≤
      ∑ k ∈ range ⌊L⌋₊, ((pairs N (k + 1)).card : ℝ) := by
    refine (sum_le_sum (fun p hp => row L N p hp)).trans ?_
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card fun _ hp => (mem_filter.mp hp).2)
  have he : (∑ p ∈ S, ∑ q ∈ S, ahead L q p) = ∑ p ∈ S, ∑ q ∈ S, ahead L p q := sum_comm
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S,
          ((if p = q then (1 : ℝ) else 0) + ahead L p q + ahead L q p) := by
      apply sum_le_sum
      intro p _
      rw [natCast_card_filter]
      apply sum_le_sum
      intro q _
      unfold ahead
      by_cases h : |(p : ℝ) - q| ≤ L
      · rw [if_pos h]
        rcases lt_trichotomy p q with hl | rfl | hl
        · have hq : (q : ℝ) - p ≤ L := by linarith [(abs_le.mp h).1]
          simp [hl, hl.ne, hq, not_lt.mpr hl.le]
        · simp
        · have hp : (p : ℝ) - q ≤ L := (abs_le.mp h).2
          simp [hl, hl.ne', hp, not_lt.mpr hl.le]
      · rw [if_neg h]
        split_ifs <;> norm_num
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [he, hdiag]
      have hd : (∑ p ∈ S, ∑ q ∈ S, if p = q then (1 : ℝ) else 0) = S.card := by
        calc
          _ = ∑ _p ∈ S, (1 : ℝ) := sum_congr rfl fun p hp => by simp [hp]
          _ = _ := by simp
      rw [hd]
      linarith only [hu]

-- A logarithmic cutoff with ample room for the incomplete periods.
def level (L : ℝ) := ⌊exp (L / 288)⌋₊

lemma level_bounds {L : ℝ} (hl : 288 ≤ L) :
    2 ≤ level L ∧ L ≤ 288 * log ((level L : ℝ) + 1) ∧
      (level L : ℝ) ^ 144 ≤ exp (L / 2) := by
  have h1 : (2 : ℝ) ≤ exp (L / 288) := by linarith [Real.add_one_le_exp (L / 288)]
  refine ⟨Nat.le_floor (by simpa using h1), ?_, ?_⟩
  · have h := Real.log_le_log (Real.exp_pos (L / 288))
      (Nat.lt_floor_add_one (exp (L / 288))).le
    rw [Real.log_exp] at h
    unfold level
    linarith
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos (L / 288)).le)
      144).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith

lemma sieve_scaled (N h m : ℕ) (Y L t b : ℝ) (hm : 2 ≤ m) (hN : (N : ℝ) ≤ 2 * Y)
    (hY : 0 ≤ Y) (ht : 0 ≤ t) (htL : t ≤ L ^ 2)
    (he : (m : ℝ) ^ 144 * L ^ 2 ≤ Y) (hb : t ≤ b * gain h m) :
    ((pairs N h).card : ℝ) * t ≤ (2 + 2 * b) * Y := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 144 := by
    simpa using pow_le_pow_right₀ hm1 (show 1 ≤ (144 : ℕ) by norm_num)
  have hsmall := (mul_le_mul hm2 htL ht (by positivity)).trans he
  have herr := (mul_le_mul_of_nonneg_left htL (show 0 ≤ (m : ℝ) ^ 144 by positivity)).trans he
  have hg := zero_lt_one.trans_le (gain_one h hm)
  have hmain : (N : ℝ) / gain h m * t ≤ 2 * Y * b := by
    calc
      _ = (N : ℝ) * (t / gain h m) := by ring
      _ ≤ 2 * Y * b := mul_le_mul hN ((div_le_iff₀ hg).mpr hb)
        (div_nonneg ht hg.le) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (sieve N h hm) ht, hsmall, herr, hmain]

def factor : ℝ := 8 * 288 ^ 2

lemma off_bound (N m : ℕ) (Y L : ℝ) (hm : 2 ≤ m) (hN : (N : ℝ) ≤ 2 * Y)
    (hY : 0 ≤ Y) (hl : 0 < L) (hlog : L ≤ 288 * log ((m : ℝ) + 1))
    (he : (m : ℝ) ^ 144 * L ^ 2 ≤ Y) :
    (∑ k ∈ range ⌊L⌋₊, ((pairs N (k + 1)).card : ℝ)) * L ≤
      (2 + 2 * factor * exp 4) * Y := by
  have bound (h : ℕ) : ((pairs N h).card : ℝ) * L ^ 2 ≤
      (2 + 2 * (factor * cost m h)) * Y := by
    apply sieve_scaled N h m Y L (L ^ 2) (factor * cost m h) hm hN hY (sq_nonneg _) le_rfl he
    unfold factor
    linarith only [pow_le_pow_left₀ hl.le hlog 2, gain_lower h hm]
  have hc : (∑ k ∈ range ⌊L⌋₊, cost m (k + 1)) ≤ L * exp 4 :=
    (cost_average m _).trans (mul_le_mul_of_nonneg_right (Nat.floor_le hl.le) (exp_pos _).le)
  apply le_of_mul_le_mul_right _ hl
  rw [mul_assoc, ← sq, sum_mul]
  calc
    _ ≤ ∑ k ∈ range ⌊L⌋₊, (2 + 2 * (factor * cost m (k + 1))) * Y :=
      sum_le_sum fun k _ => bound (k + 1)
    _ = (⌊L⌋₊ * (2 : ℝ) + 2 * (factor * ∑ k ∈ range ⌊L⌋₊, cost m (k + 1))) * Y := by
      rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum]
    _ ≤ (L * 2 + 2 * (factor * (L * exp 4))) * Y := by
      have hf : 0 ≤ factor := by unfold factor; positivity
      have hn := Nat.floor_le hl.le
      gcongr
    _ = _ := by ring

lemma total_bound (N m : ℕ) (Y L : ℝ) (hm : 2 ≤ m) (hN : (N : ℝ) ≤ 2 * Y)
    (hY : 0 ≤ Y) (hl : 288 ≤ L) (hlog : L ≤ 288 * log ((m : ℝ) + 1))
    (he : (m : ℝ) ^ 144 * L ^ 2 ≤ Y) :
    let S := (range N).filter Nat.Prime
    (∑ p ∈ S, ((S.filter fun q : ℕ => |(p : ℝ) - q| ≤ L).card : ℝ)) ≤
      (2310 + 4 * factor * exp 4) * Y / L := by
  intro S
  have hl0 : 0 < L := by linarith
  have hl2 : L ≤ L ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right hl0.le (by linarith)
  have hd := sieve_scaled N 0 m Y L L 1152 hm hN hY hl0.le hl2 he
    (by linarith only [hlog, gain_zero hm])
  have ho := off_bound N m Y L hm hN hY hl0 hlog he
  refine (split_pairs N L).trans ((le_div_iff₀ hl0).mpr ?_)
  linarith only [hd, ho]

lemma eventually_exp : ∀ᶠ Y : ℝ in atTop, (log Y) ^ 2 ≤ exp (log Y / 2) := by
  have ht : Tendsto (fun y : ℝ => log y / 2) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ((Real.tendsto_exp_div_pow_atTop 2).comp ht).eventually (eventually_ge_atTop 4)]
    with Y h1 h2
  change 1 ≤ log Y / 2 at h1
  change 4 ≤ exp (log Y / 2) / (log Y / 2) ^ 2 at h2
  have hpos : 0 < log Y / 2 := by linarith
  linarith only [(le_div_iff₀ (sq_pos_of_pos hpos)).mp h2]

lemma result : OMA.R_arxiv_2608_24930_c2_R1.H1 := by
  refine ⟨2310 + 4 * factor * exp 4, ?_, ?_⟩
  · have h : 0 ≤ 4 * factor * exp 4 := by unfold factor; positivity
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 288), eventually_exp] with Y hy hl he
  have hy0 : 0 < Y := by linarith
  obtain ⟨hm, hlog, hpow⟩ := level_bounds hl
  have hn : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Y := by
    push_cast
    linarith [Nat.floor_le hy0.le]
  apply total_bound _ _ Y (log Y) hm hn hy0.le hl hlog
  refine (mul_le_mul hpow he (sq_nonneg _) (exp_pos _).le).trans ?_
  rw [← Real.exp_add, add_halves, Real.exp_log hy0]

end ClosePrimeSieve
end

theorem OMA.solution : OMA.R_arxiv_2608_24930_c2_R1.H1 := by
  exact ClosePrimeSieve.result
