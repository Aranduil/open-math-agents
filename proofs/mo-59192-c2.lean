import OMAStatements.S_mo_59192_c2
import Mathlib

namespace OMA.P_mo_59192_c2

open OMA.S_mo_59192_c2 Finset BigOperators

/-! ### Part 1: Modular truncation helper for `PowerSeries` -/

private def EqMod {R : Type*} [CommRing R] (D : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ d ≤ D, PowerSeries.coeff d f = PowerSeries.coeff d g

private lemma eqMod_refl {R : Type*} [CommRing R] (D : ℕ) (f : PowerSeries R) : EqMod D f f :=
  fun _ _ => rfl

private lemma eqMod_symm {R : Type*} [CommRing R] {D : ℕ} {f g : PowerSeries R}
    (h : EqMod D f g) : EqMod D g f :=
  fun d hd => (h d hd).symm

private lemma eqMod_trans {R : Type*} [CommRing R] {D : ℕ} {f g h : PowerSeries R}
    (h1 : EqMod D f g) (h2 : EqMod D g h) : EqMod D f h :=
  fun d hd => (h1 d hd).trans (h2 d hd)

private lemma eqMod_mono {R : Type*} [CommRing R] {D1 D2 : ℕ} (hD : D1 ≤ D2)
    {f g : PowerSeries R} (h : EqMod D2 f g) : EqMod D1 f g :=
  fun d hd => h d (le_trans hd hD)

private lemma eqMod_add {R : Type*} [CommRing R] {D : ℕ} {f1 f2 g1 g2 : PowerSeries R}
    (h1 : EqMod D f1 f2) (h2 : EqMod D g1 g2) : EqMod D (f1 + g1) (f2 + g2) := by
  intro d hd; simp only [map_add, h1 d hd, h2 d hd]

private lemma eqMod_mul {R : Type*} [CommRing R] {D : ℕ} {f1 f2 g1 g2 : PowerSeries R}
    (h1 : EqMod D f1 f2) (h2 : EqMod D g1 g2) : EqMod D (f1 * g1) (f2 * g2) := by
  intro d hd
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma eqMod_sum {R ι : Type*} [CommRing R] {D : ℕ} (s : Finset ι)
    (f g : ι → PowerSeries R) (h : ∀ i ∈ s, EqMod D (f i) (g i)) :
    EqMod D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro d hd; rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi d hd

private lemma eqMod_prod {R ι : Type*} [CommRing R] {D : ℕ} (s : Finset ι)
    (f g : ι → PowerSeries R) (h : ∀ i ∈ s, EqMod D (f i) (g i)) :
    EqMod D (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eqMod_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqMod_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma eqMod_one_sub_X_pow {R : Type*} [CommRing R] {D k : ℕ} (hk : D < k) :
    EqMod D (1 - PowerSeries.X ^ k : PowerSeries R) 1 := by
  intro d hd
  simp only [map_sub, PowerSeries.coeff_X_pow]
  rw [if_neg (by omega), sub_zero]

private lemma eqMod_one_add_X_pow {R : Type*} [CommRing R] {D k : ℕ} (hk : D < k) :
    EqMod D (1 + PowerSeries.X ^ k : PowerSeries R) 1 := by
  intro d hd
  simp only [map_add, PowerSeries.coeff_X_pow]
  rw [if_neg (by omega), add_zero]

private lemma eqMod_cancel_unit {R : Type*} [CommRing R] {D : ℕ} {u f g : PowerSeries R}
    (hu : PowerSeries.coeff 0 u = 1) (h : EqMod D (u * f) (u * g)) : EqMod D f g := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have heq := h d hd
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at heq
    have hmem : (0, d) ∈ Finset.HasAntidiagonal.antidiagonal d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)
    have hsplit : ∀ (x : PowerSeries R),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 x =
          PowerSeries.coeff d x +
            ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d),
              PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 x := by
      intro x; rw [← Finset.add_sum_erase _ _ hmem, hu, one_mul]
    rw [hsplit f, hsplit g] at heq
    have hrest :
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d),
            PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 f =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d),
            PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 g := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ 0 := by intro h0; apply hp.1; ext <;> omega
      rw [ih p.2 (by omega) (by omega)]
    rw [hrest] at heq
    exact add_right_cancel heq

private lemma coeff_zero_prod {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → PowerSeries R) (hf : ∀ i ∈ s, PowerSeries.coeff 0 (f i) = 1) :
    PowerSeries.coeff 0 (∏ i ∈ s, f i) = 1 := by
  classical
  simp only [PowerSeries.coeff_zero_eq_constantCoeff] at hf ⊢
  rw [map_prod]
  exact Finset.prod_eq_one hf

private lemma coeff_zero_one_sub_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k) :
    PowerSeries.coeff 0 (1 - PowerSeries.X ^ k : PowerSeries R) = 1 := by
  simp only [map_sub, PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_X_pow]
  rw [if_neg (by omega), sub_zero]

private lemma coeff_zero_one_add_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k) :
    PowerSeries.coeff 0 (1 + PowerSeries.X ^ k : PowerSeries R) = 1 := by
  simp only [map_add, PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_X_pow]
  rw [if_neg (by omega), add_zero]

private lemma eqMod_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {D : ℕ}
    {f g : PowerSeries R} (h : EqMod D f g) :
    EqMod D (PowerSeries.map φ f) (PowerSeries.map φ g) := by
  intro d hd; rw [PowerSeries.coeff_map, PowerSeries.coeff_map, h d hd]

/-! ### Self-contained `substSq : R⟦X⟧ →+* R⟦X⟧` sending `X ↦ X^2` -/

private noncomputable def substSq {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun d => if d % 2 = 0 then PowerSeries.coeff (d / 2) f else 0

private lemma coeff_substSq {R : Type*} [CommRing R] (f : PowerSeries R) (d : ℕ) :
    PowerSeries.coeff d (substSq f) = if d % 2 = 0 then PowerSeries.coeff (d / 2) f else 0 :=
  PowerSeries.coeff_mk d _

private lemma coeff_substSq_even {R : Type*} [CommRing R] (f : PowerSeries R) (d : ℕ) :
    PowerSeries.coeff (2 * d) (substSq f) = PowerSeries.coeff d f := by
  rw [coeff_substSq, if_pos (by omega), show 2 * d / 2 = d by omega]

private lemma substSq_one {R : Type*} [CommRing R] :
    substSq (1 : PowerSeries R) = 1 := by
  ext d; rw [coeff_substSq, PowerSeries.coeff_one, PowerSeries.coeff_one]
  split_ifs <;> first | rfl | omega

private lemma substSq_add {R : Type*} [CommRing R] (f g : PowerSeries R) :
    substSq (f + g) = substSq f + substSq g := by
  ext d; simp only [map_add, coeff_substSq]; split_ifs <;> simp

private lemma substSq_sub {R : Type*} [CommRing R] (f g : PowerSeries R) :
    substSq (f - g) = substSq f - substSq g := by
  ext d; simp only [map_sub, coeff_substSq]; split_ifs <;> simp

private lemma substSq_neg {R : Type*} [CommRing R] (f : PowerSeries R) :
    substSq (-f) = -substSq f := by
  ext d; simp only [map_neg, coeff_substSq]; split_ifs <;> simp

private lemma substSq_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    substSq (f * g) = substSq f * substSq g := by
  ext d; rw [coeff_substSq]
  by_cases hd : d % 2 = 0
  · rw [if_pos hd, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    have hflt :
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal d,
            PowerSeries.coeff q.1 (substSq f) * PowerSeries.coeff q.2 (substSq g) =
        ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun q => q.1 % 2 = 0),
            PowerSeries.coeff q.1 (substSq f) * PowerSeries.coeff q.2 (substSq g) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnf => ?_
      rw [Finset.mem_filter] at hnf; push Not at hnf
      rw [coeff_substSq, if_neg (hnf hq), zero_mul]
    rw [hflt]
    refine Finset.sum_bij (fun p _ => (2 * p.1, 2 * p.2))
      (fun p hp => by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, by omega⟩)
      (fun a _ b _ heq => by cases a; cases b; simp at heq; ext <;> omega)
      (fun q hq => by
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq
        exact ⟨(q.1 / 2, q.2 / 2), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega),
          Prod.ext (by omega) (by omega)⟩)
      (fun p _ => by simp only [coeff_substSq_even])
  · rw [if_neg hd, PowerSeries.coeff_mul]
    symm; refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_substSq, coeff_substSq]
    split_ifs <;> first | simp | (exfalso; omega)

private lemma substSq_pow {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    substSq (f ^ n) = substSq f ^ n := by
  induction n with
  | zero => simp [substSq_one]
  | succ n ih => rw [pow_succ, pow_succ, substSq_mul, ih]

private lemma substSq_X_pow {R : Type*} [CommRing R] (k : ℕ) :
    substSq (PowerSeries.X ^ k : PowerSeries R) = PowerSeries.X ^ (2 * k) := by
  ext d; rw [coeff_substSq, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs <;> first | rfl | omega

private lemma substSq_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → PowerSeries R) :
    substSq (∑ i ∈ s, f i) = ∑ i ∈ s, substSq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext d; simp [coeff_substSq]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, substSq_add, ih]

private lemma substSq_prod {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → PowerSeries R) :
    substSq (∏ i ∈ s, f i) = ∏ i ∈ s, substSq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [substSq_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, substSq_mul, ih]

private lemma substSq_two {R : Type*} [CommRing R] :
    substSq (2 : PowerSeries R) = 2 := by
  rw [show (2 : PowerSeries R) = 1 + 1 by norm_num, substSq_add, substSq_one]

private lemma eqMod_substSq {R : Type*} [CommRing R] {D : ℕ} {f g : PowerSeries R}
    (h : EqMod D f g) : EqMod (2 * D) (substSq f) (substSq g) := by
  intro d hd; rw [coeff_substSq, coeff_substSq]
  split_ifs
  · exact h (d / 2) (by omega)
  · rfl

private lemma eqMod_of_substSq {R : Type*} [CommRing R] {D : ℕ} {f g : PowerSeries R}
    (h : EqMod (2 * D) (substSq f) (substSq g)) : EqMod D f g := by
  intro d hd
  rw [← coeff_substSq_even f d, ← coeff_substSq_even g d]
  exact h (2 * d) (by omega)

/-! ### Part 2: Finite `q`-binomial theorem, `q`-Vandermonde, and truncated JTP -/

private def qbinom {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qbinom q n (k + 1) + q ^ (n - k) * qbinom q n k

private lemma qbinom_gt_zero {R : Type*} [CommRing R] (q : R) :
    ∀ n k, n < k → qbinom q n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [qbinom, qbinom_gt_zero q n (k + 1) (by omega),
      qbinom_gt_zero q n k (by omega), mul_zero, add_zero]

private lemma qbinom_self {R : Type*} [CommRing R] (q : R) :
    ∀ n, qbinom q n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [qbinom, qbinom_gt_zero q n (n + 1) (by omega), Nat.sub_self, pow_zero,
      one_mul, zero_add, qbinom_self q n]

private def qfac {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))

private lemma qfac_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qfac q (n + 1) = qfac q n * (1 - q ^ (n + 1)) := by
  simp [qfac, Finset.prod_range_succ]

private lemma qbinom_mul_qfac {R : Type*} [CommRing R] (q : R) :
    ∀ n k, k ≤ n → qbinom q n k * qfac q k * qfac q (n - k) = qfac q n
  | _, 0, _ => by simp [qbinom, qfac]
  | 0, _ + 1, hk => by omega
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn; simp [qbinom_self, qfac]
    · have h1 := qbinom_mul_qfac q n (k + 1) (by omega)
      have h2 := qbinom_mul_qfac q n k (by omega)
      have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub2, qbinom, qfac_succ q n]
      calc (qbinom q n (k + 1) + q ^ (n - k) * qbinom q n k) * qfac q (k + 1) * qfac q (n - k)
          = (qbinom q n (k + 1) * qfac q (k + 1) * qfac q (n - (k + 1))) * (1 - q ^ (n - k)) +
            q ^ (n - k) * (qbinom q n k * qfac q k * qfac q (n - k)) * (1 - q ^ (k + 1)) := by
              rw [hsub1, qfac_succ q (n - (k + 1)), qfac_succ q k]; ring
        _ = qfac q n * (1 - q ^ (n - k)) + q ^ (n - k) * qfac q n * (1 - q ^ (k + 1)) := by
              rw [h1, h2]
        _ = qfac q n * (1 - q ^ (n - k + (k + 1))) := by rw [pow_add]; ring
        _ = qfac q n * (1 - q ^ (n + 1)) := by rw [show n - k + (k + 1) = n + 1 by omega]

private lemma coeff_zero_qfac :
    ∀ m, PowerSeries.coeff 0 (qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) m) = 1
  | 0 => by simp [qfac]
  | m + 1 => by
    have hm0 := coeff_zero_qfac m
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at hm0 ⊢
    rw [qfac_succ, map_mul, map_sub, map_one, map_pow, hm0,
      show PowerSeries.constantCoeff (PowerSeries.X ^ 2 : PowerSeries ℤ) = 0 by simp]
    simp

private lemma qbinom_symm_ps (D n k : ℕ) (hk : k ≤ n) :
    EqMod D (qbinom (PowerSeries.X ^ 2 : PowerSeries ℤ) n (n - k))
      (qbinom (PowerSeries.X ^ 2 : PowerSeries ℤ) n k) := by
  let q : PowerSeries ℤ := PowerSeries.X ^ 2
  refine eqMod_cancel_unit (coeff_zero_qfac k) (eqMod_cancel_unit (coeff_zero_qfac (n - k)) ?_)
  have h1 := qbinom_mul_qfac q n (n - k) (by omega)
  have h2 := qbinom_mul_qfac q n k hk
  rw [Nat.sub_sub_self hk] at h1
  have heq : qfac q (n - k) * (qfac q k * qbinom q n (n - k)) =
      qfac q (n - k) * (qfac q k * qbinom q n k) := by
    calc _ = qbinom q n (n - k) * qfac q (n - k) * qfac q k := by ring
      _ = qfac q n := h1
      _ = qbinom q n k * qfac q k * qfac q (n - k) := h2.symm
      _ = _ := by ring
  rw [heq]; exact eqMod_refl D _

private lemma tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, show (m + 1 + 1) * (m + 1) = (m + 1) * m + (m + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

private lemma q_binom_thm {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    ∏ j ∈ Finset.range n, (Polynomial.C 1 + Polynomial.X * Polynomial.C (q ^ j)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (qbinom q n k * q ^ (k * (k - 1) / 2)) * Polynomial.X ^ k := by
  induction n with
  | zero => simp [qbinom]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_mul]
    have hsplit : ∀ k : ℕ,
        Polynomial.C (qbinom q n k * q ^ (k * (k - 1) / 2)) * Polynomial.X ^ k *
          (Polynomial.C 1 + Polynomial.X * Polynomial.C (q ^ n)) =
        Polynomial.C (qbinom q n k * q ^ (k * (k - 1) / 2)) * Polynomial.X ^ k +
        Polynomial.C (qbinom q n k * q ^ (k * (k - 1) / 2 + n)) * Polynomial.X ^ (k + 1) := by
      intro k; rw [mul_add, map_one, mul_one, pow_add, map_mul, map_mul, map_mul, pow_succ]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun k => Polynomial.C (qbinom q n k * q ^ (k * (k - 1) / 2)) * Polynomial.X ^ k) n]
    rw [Finset.sum_range_succ (fun k => Polynomial.C (qbinom q n k * q ^ (k * (k - 1) / 2 + n)) * Polynomial.X ^ (k + 1)) n]
    rw [Finset.sum_range_succ' (fun k => Polynomial.C (qbinom q (n + 1) k * q ^ (k * (k - 1) / 2)) * Polynomial.X ^ k) (n + 1)]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ (fun k => Polynomial.C (qbinom q (n + 1) (k + 1) * q ^ ((k + 1) * k / 2)) * Polynomial.X ^ (k + 1)) n]
    have hmid :
        (∑ k ∈ Finset.range n, Polynomial.C (qbinom q n (k + 1) * q ^ ((k + 1) * k / 2)) * Polynomial.X ^ (k + 1)) +
        (∑ k ∈ Finset.range n, Polynomial.C (qbinom q n k * q ^ (k * (k - 1) / 2 + n)) * Polynomial.X ^ (k + 1)) =
        ∑ k ∈ Finset.range n, Polynomial.C (qbinom q (n + 1) (k + 1) * q ^ ((k + 1) * k / 2)) * Polynomial.X ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [← add_mul, ← map_add, qbinom]; congr 2
      have hexp : k * (k - 1) / 2 + n = (k + 1) * k / 2 + (n - k) := by rw [tri_succ k]; omega
      rw [hexp, pow_add]; ring
    have htop : qbinom q n n * q ^ (n * (n - 1) / 2 + n) =
        qbinom q (n + 1) (n + 1) * q ^ ((n + 1) * n / 2) := by
      rw [qbinom_self, qbinom_self, one_mul, one_mul, tri_succ n]
    simp only [Nat.sub_self, qbinom, pow_zero, mul_one, one_mul, Nat.zero_div,
      qbinom_gt_zero q n (n + 1) (by omega), zero_mul, zero_add] at *
    rw [htop]
    simp only [qbinom_self, one_mul] at htop hmid ⊢
    have hstep1 :
        ∑ k ∈ Finset.range n, Polynomial.C (qbinom q n (k + 1) * q ^ ((k + 1) * k / 2)) * Polynomial.X ^ (k + 1) +
        Polynomial.C 1 +
        (∑ k ∈ Finset.range n, Polynomial.C (qbinom q n k * q ^ (k * (k - 1) / 2 + n)) * Polynomial.X ^ (k + 1) +
         Polynomial.C (q ^ ((n + 1) * n / 2)) * Polynomial.X ^ (n + 1)) =
        (∑ k ∈ Finset.range n, Polynomial.C (qbinom q n (k + 1) * q ^ ((k + 1) * k / 2)) * Polynomial.X ^ (k + 1) +
         ∑ k ∈ Finset.range n, Polynomial.C (qbinom q n k * q ^ (k * (k - 1) / 2 + n)) * Polynomial.X ^ (k + 1)) +
        Polynomial.C (q ^ ((n + 1) * n / 2)) * Polynomial.X ^ (n + 1) + Polynomial.C 1 := by ring
    rw [hstep1, hmid]

private lemma q_vandermonde {R : Type*} [CommRing R] (q : R) (a b k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), qbinom q a l * qbinom q b (k - l) * q ^ (l * (l + b - k)) =
      qbinom q (a + b) k := by
  induction a generalizing k with
  | zero => rw [zero_add, Finset.sum_range_succ']; simp [qbinom]
  | succ a ih =>
    cases k with
    | zero => simp [qbinom]
    | succ k =>
      have hstep : qbinom q (a + 1 + b) (k + 1) =
          qbinom q (a + b) (k + 1) + q ^ (a + b - k) * qbinom q (a + b) k := by
        rw [show a + 1 + b = (a + b) + 1 by omega, qbinom]
      rw [hstep, ← ih (k + 1), ← ih k, Finset.mul_sum]
      rw [Finset.sum_range_succ' (fun l => qbinom q (a + 1) l * qbinom q b (k + 1 - l) * q ^ (l * (l + b - (k + 1)))) (k + 1)]
      have hsplit : ∀ l ∈ Finset.range (k + 1),
          qbinom q (a + 1) (l + 1) * qbinom q b (k + 1 - (l + 1)) *
            q ^ ((l + 1) * (l + 1 + b - (k + 1))) =
          qbinom q a (l + 1) * qbinom q b (k - l) * q ^ ((l + 1) * (l + 1 + b - (k + 1))) +
          q ^ (a + b - k) * (qbinom q a l * qbinom q b (k - l) * q ^ (l * (l + b - k))) := by
        intro l _
        by_cases hb : k - l ≤ b
        · rw [qbinom, show k + 1 - (l + 1) = k - l by omega,
            show l + 1 + b - (k + 1) = l + b - k by omega]
          by_cases ha : l ≤ a
          · have hexp : a - l + (l + 1) * (l + b - k) = (a + b - k) + l * (l + b - k) := by
              rw [show (l + 1) * (l + b - k) = l * (l + b - k) + (l + b - k) by ring]; omega
            calc (qbinom q a (l + 1) + q ^ (a - l) * qbinom q a l) *
                    qbinom q b (k - l) * q ^ ((l + 1) * (l + b - k))
                = qbinom q a (l + 1) * qbinom q b (k - l) * q ^ ((l + 1) * (l + b - k)) +
                  qbinom q a l * qbinom q b (k - l) * q ^ (a - l + (l + 1) * (l + b - k)) := by
                    rw [pow_add]; ring
              _ = _ := by rw [hexp, pow_add]; ring
          · simp [qbinom_gt_zero q a l (by omega), qbinom_gt_zero q a (l + 1) (by omega)]
        · simp [qbinom_gt_zero q b (k - l) (by omega), show k + 1 - (l + 1) = k - l by omega]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ'
        (fun l => qbinom q a l * qbinom q b (k + 1 - l) * q ^ (l * (l + b - (k + 1)))) (k + 1)]
      simp only [qbinom, Nat.sub_zero, zero_mul, pow_zero, mul_one, one_mul,
        show ∀ l, k + 1 - (l + 1) = k - l by omega,
        show ∀ l, l + 1 + b - (k + 1) = l + b - k by omega]
      ring

private noncomputable def jtpPoly (N : ℕ) : Polynomial (PowerSeries ℤ) :=
  ∏ j ∈ Finset.range N,
    (Polynomial.C (1 : PowerSeries ℤ) + Polynomial.X * Polynomial.C (PowerSeries.X ^ (2 * j + 1))) *
    (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * j + 1)))

private lemma jtpPoly_expand (N : ℕ) :
    jtpPoly N =
      (∑ j ∈ Finset.range (N + 1),
        Polynomial.C (qbinom (PowerSeries.X ^ 2 : PowerSeries ℤ) N j * PowerSeries.X ^ (j * j)) *
          Polynomial.X ^ j) *
      (∑ l ∈ Finset.range (N + 1),
        Polynomial.C (qbinom (PowerSeries.X ^ 2 : PowerSeries ℤ) N l * PowerSeries.X ^ (l * l)) *
          Polynomial.X ^ (N - l)) := by
  let q : PowerSeries ℤ := PowerSeries.X ^ 2
  have h1 :
      ∏ j ∈ Finset.range N,
        (Polynomial.C (1 : PowerSeries ℤ) + Polynomial.X * Polynomial.C (PowerSeries.X ^ (2 * j + 1))) =
      ∑ j ∈ Finset.range (N + 1),
        Polynomial.C (qbinom q N j * PowerSeries.X ^ (j * j)) * Polynomial.X ^ j := by
    have := congrArg (Polynomial.comp · (Polynomial.C PowerSeries.X * Polynomial.X)) (q_binom_thm q N)
    simp only [Polynomial.prod_comp, Polynomial.sum_comp, Polynomial.add_comp,
      Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.pow_comp] at this
    convert this using 2 with j _ k _
    · rw [show q ^ j = PowerSeries.X ^ (2 * j) by simp [q, ← pow_mul],
        show Polynomial.C (PowerSeries.X : PowerSeries ℤ) * Polynomial.X * Polynomial.C (PowerSeries.X ^ (2 * j)) =
          Polynomial.X * (Polynomial.C (PowerSeries.X : PowerSeries ℤ) * Polynomial.C (PowerSeries.X ^ (2 * j))) by ring,
        ← Polynomial.C_mul, ← pow_succ']
    · rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
      congr 2
      rw [mul_assoc, show q ^ (k * (k - 1) / 2) = PowerSeries.X ^ (2 * (k * (k - 1) / 2)) by simp [q, ← pow_mul],
        ← pow_add]
      congr 1; cases k with | zero => simp | succ t =>
        have he := Nat.even_mul_pred_self (t + 1); rw [Nat.even_iff] at he
        rw [Nat.add_sub_cancel] at he ⊢
        have h2d : 2 * ((t + 1) * t / 2) = (t + 1) * t := by omega
        rw [h2d]; ring
  have h2 :
      ∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * j + 1))) =
      ∑ l ∈ Finset.range (N + 1),
        Polynomial.C (qbinom q N l * PowerSeries.X ^ (l * l)) * Polynomial.X ^ (N - l) := by
    clear h1
    induction N with
    | zero => simp [qbinom]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Finset.sum_mul]
      have hsplit : ∀ k ∈ Finset.range (n + 1),
          Polynomial.C (qbinom q n k * PowerSeries.X ^ (k * k)) * Polynomial.X ^ (n - k) *
            (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * n + 1))) =
          Polynomial.C (qbinom q n k * PowerSeries.X ^ (k * k)) * Polynomial.X ^ (n + 1 - k) +
          Polynomial.C (qbinom q n k * PowerSeries.X ^ (k * k + 2 * n + 1)) * Polynomial.X ^ (n + 1 - (k + 1)) := by
        intro k hk; rw [Finset.mem_range] at hk
        rw [mul_add, show n + 1 - k = (n - k) + 1 by omega, pow_succ,
          show n + 1 - (k + 1) = n - k by omega]
        simp only [pow_add, pow_one, map_mul]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun k => Polynomial.C (qbinom q n k * PowerSeries.X ^ (k * k)) * Polynomial.X ^ (n + 1 - k)) n]
      rw [Finset.sum_range_succ (fun k => Polynomial.C (qbinom q n k * PowerSeries.X ^ (k * k + 2 * n + 1)) * Polynomial.X ^ (n + 1 - (k + 1))) n]
      rw [Finset.sum_range_succ' (fun k => Polynomial.C (qbinom q (n + 1) k * PowerSeries.X ^ (k * k)) * Polynomial.X ^ (n + 1 - k)) (n + 1)]
      rw [Finset.sum_range_succ (fun k => Polynomial.C (qbinom q (n + 1) (k + 1) * PowerSeries.X ^ ((k + 1) * (k + 1))) * Polynomial.X ^ (n + 1 - (k + 1))) n]
      have hmid :
          (∑ k ∈ Finset.range n, Polynomial.C (qbinom q n (k + 1) * PowerSeries.X ^ ((k + 1) * (k + 1))) * Polynomial.X ^ (n + 1 - (k + 1))) +
          (∑ k ∈ Finset.range n, Polynomial.C (qbinom q n k * PowerSeries.X ^ (k * k + 2 * n + 1)) * Polynomial.X ^ (n + 1 - (k + 1))) =
          ∑ k ∈ Finset.range n, Polynomial.C (qbinom q (n + 1) (k + 1) * PowerSeries.X ^ ((k + 1) * (k + 1))) * Polynomial.X ^ (n + 1 - (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [← add_mul, ← map_add, qbinom]; congr 2
        rw [show q ^ (n - k) = PowerSeries.X ^ (2 * (n - k)) by simp [q, ← pow_mul]]
        have hexp : k * k + 2 * n + 1 = (k + 1) * (k + 1) + 2 * (n - k) := by zify [show k ≤ n by omega]; ring
        rw [hexp, pow_add]; ring
      have htop : qbinom q n n * PowerSeries.X ^ (n * n + 2 * n + 1) =
          qbinom q (n + 1) (n + 1) * PowerSeries.X ^ ((n + 1) * (n + 1)) := by
        rw [qbinom_self, qbinom_self]; congr 2; ring
      simp only [Nat.sub_self, qbinom, pow_zero, mul_one, one_mul,
        Nat.sub_zero, qbinom_gt_zero q n (n + 1) (by omega), zero_mul, zero_add,
        show ∀ k, n + 1 - (k + 1) = n - k by omega] at *
      rw [htop]
      simp only [qbinom_self, one_mul] at htop hmid ⊢
      calc (∑ k ∈ Finset.range n, Polynomial.C (qbinom q n (k + 1) * PowerSeries.X ^ ((k + 1) * (k + 1))) * Polynomial.X ^ (n - k) +
              Polynomial.C 1 * Polynomial.X ^ (n + 1)) +
             (∑ k ∈ Finset.range n, Polynomial.C (qbinom q n k * PowerSeries.X ^ (k * k + 2 * n + 1)) * Polynomial.X ^ (n - k) +
              Polynomial.C (PowerSeries.X ^ ((n + 1) * (n + 1))))
          = (∑ k ∈ Finset.range n, Polynomial.C (qbinom q n (k + 1) * PowerSeries.X ^ ((k + 1) * (k + 1))) * Polynomial.X ^ (n - k) +
             ∑ k ∈ Finset.range n, Polynomial.C (qbinom q n k * PowerSeries.X ^ (k * k + 2 * n + 1)) * Polynomial.X ^ (n - k)) +
            Polynomial.C (PowerSeries.X ^ ((n + 1) * (n + 1))) + Polynomial.C 1 * Polynomial.X ^ (n + 1) := by ring
        _ = _ := by rw [hmid]
  rw [jtpPoly, Finset.prod_mul_distrib, h1, h2]

private lemma jtpPoly_coeff_symm (N m : ℕ) (hm : m ≤ N) :
    Polynomial.coeff (jtpPoly N) (N - m) = Polynomial.coeff (jtpPoly N) (N + m) := by
  let q : PowerSeries ℤ := PowerSeries.X ^ 2
  rw [jtpPoly_expand, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j l t,
      Polynomial.coeff
        (Polynomial.C (qbinom q N j * PowerSeries.X ^ (j * j)) * Polynomial.X ^ j *
         (Polynomial.C (qbinom q N l * PowerSeries.X ^ (l * l)) * Polynomial.X ^ (N - l))) t =
      if j + (N - l) = t then
        qbinom q N j * qbinom q N l * PowerSeries.X ^ (j * j + l * l)
      else 0 := by
    intro j l t
    have hmul :
        Polynomial.C (qbinom q N j * PowerSeries.X ^ (j * j)) * Polynomial.X ^ j *
        (Polynomial.C (qbinom q N l * PowerSeries.X ^ (l * l)) * Polynomial.X ^ (N - l)) =
        Polynomial.C (qbinom q N j * qbinom q N l * PowerSeries.X ^ (j * j + l * l)) *
          Polynomial.X ^ (j + (N - l)) := by
      rw [pow_add, pow_add]; simp only [map_mul]; ring
    rw [hmul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
  have hsum_rw : ∀ t,
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        Polynomial.coeff
          (Polynomial.C (qbinom q N j * PowerSeries.X ^ (j * j)) * Polynomial.X ^ j *
           (Polynomial.C (qbinom q N l * PowerSeries.X ^ (l * l)) * Polynomial.X ^ (N - l))) t =
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (if j + (N - l) = t then qbinom q N j * qbinom q N l * PowerSeries.X ^ (j * j + l * l) else 0) :=
    fun t => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => hterm j l t
  rw [hsum_rw (N - m), hsum_rw (N + m)]
  rw [Finset.sum_comm (s := Finset.range (N + 1)) (t := Finset.range (N + 1))
    (f := fun j l => if j + (N - l) = N - m then qbinom q N j * qbinom q N l * PowerSeries.X ^ (j * j + l * l) else 0)]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hj hl
  split_ifs with h1 h2
  · rw [mul_comm (qbinom q N l), add_comm (l * l)]
  · omega
  · omega
  · rfl

private lemma jtp_coeff_eq_gen (B N m : ℕ) (hm : m ≤ N) (hB : B < m * m + 2 * (N - m + 1)) :
    EqMod B (qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * Polynomial.coeff (jtpPoly N) (N + m))
      (PowerSeries.X ^ (m * m)) := by
  let q : PowerSeries ℤ := PowerSeries.X ^ 2
  rw [jtpPoly_expand, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j l,
      Polynomial.coeff
        (Polynomial.C (qbinom q N j * PowerSeries.X ^ (j * j)) * Polynomial.X ^ j *
         (Polynomial.C (qbinom q N l * PowerSeries.X ^ (l * l)) * Polynomial.X ^ (N - l)))
        (N + m) =
      if j + (N - l) = N + m then
        qbinom q N j * qbinom q N l * PowerSeries.X ^ (j * j + l * l)
      else 0 := by
    intro j l
    have hmul :
        Polynomial.C (qbinom q N j * PowerSeries.X ^ (j * j)) * Polynomial.X ^ j *
        (Polynomial.C (qbinom q N l * PowerSeries.X ^ (l * l)) * Polynomial.X ^ (N - l)) =
        Polynomial.C (qbinom q N j * qbinom q N l * PowerSeries.X ^ (j * j + l * l)) *
          Polynomial.X ^ (j + (N - l)) := by
      rw [pow_add, pow_add]; simp only [map_mul]; ring
    rw [hmul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
  have hsum_rw :
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        Polynomial.coeff
          (Polynomial.C (qbinom q N j * PowerSeries.X ^ (j * j)) * Polynomial.X ^ j *
           (Polynomial.C (qbinom q N l * PowerSeries.X ^ (l * l)) * Polynomial.X ^ (N - l))) (N + m) =
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (if j + (N - l) = N + m then qbinom q N j * qbinom q N l * PowerSeries.X ^ (j * j + l * l) else 0) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => hterm j l
  rw [hsum_rw]
  have hsum_eq :
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (if j + (N - l) = N + m then
          qbinom q N j * qbinom q N l * PowerSeries.X ^ (j * j + l * l) else 0) =
      PowerSeries.X ^ (m * m) *
        ∑ l ∈ Finset.range (N - m + 1),
          qbinom q N l * qbinom q N (N - (N - m - l)) * q ^ (l * (l + m)) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ l ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (N + 1),
          (if j + (N - l) = N + m then
            qbinom q N j * qbinom q N l * PowerSeries.X ^ (j * j + l * l) else 0) =
        if l ≤ N - m then
          PowerSeries.X ^ (m * m) * (qbinom q N l * qbinom q N (l + m) * q ^ (l * (l + m)))
        else 0 := by
      intro l hl; rw [Finset.mem_range] at hl
      by_cases hlm : l ≤ N - m
      · rw [if_pos hlm, Finset.sum_eq_single (l + m)]
        · rw [if_pos (by omega)]
          have hexp : (l + m) * (l + m) + l * l = m * m + 2 * (l * (l + m)) := by ring
          rw [hexp, pow_add, show q ^ (l * (l + m)) = PowerSeries.X ^ (2 * (l * (l + m))) by simp [q, ← pow_mul]]
          ring
        · intro j _ hne; rw [if_neg (by omega)]
        · intro habs; exfalso; apply habs; rw [Finset.mem_range]; omega
      · rw [if_neg hlm]
        apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hflt : (Finset.range (N + 1)).filter (fun l => l ≤ N - m) = Finset.range (N - m + 1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl; rw [show N - (N - m - l) = l + m by omega]
  rw [hsum_eq]
  have hsym_sum :
      EqMod B
        (∑ l ∈ Finset.range (N - m + 1),
          qbinom q N l * qbinom q N (N - (N - m - l)) * q ^ (l * (l + m)))
        (qbinom q (2 * N) (N - m)) := by
    have hv := q_vandermonde q N N (N - m); rw [← two_mul] at hv; rw [← hv]
    refine eqMod_sum _ _ _ fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [show l + N - (N - m) = l + m by omega]
    exact eqMod_mul (eqMod_mul (eqMod_refl B _) (qbinom_symm_ps B N (N - m - l) (by omega))) (eqMod_refl B _)
  have hgoal :
      EqMod B
        (qfac q N * (PowerSeries.X ^ (m * m) * qbinom q (2 * N) (N - m)))
        (PowerSeries.X ^ (m * m)) := by
    by_cases hmB : B < m * m
    · intro d hd
      rw [show qfac q N * (PowerSeries.X ^ (m * m) * qbinom q (2 * N) (N - m)) =
            PowerSeries.X ^ (m * m) * (qfac q N * qbinom q (2 * N) (N - m)) by ring,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
        if_neg (by omega), if_neg (by omega)]
    · push Not at hmB
      let R := B - m * m
      have hR : R < 2 * (N - m + 1) := by omega
      have hqf_eq : ∀ a b, R < 2 * (a + 1) → a ≤ b → EqMod R (qfac q b) (qfac q a) := by
        intro a b ha hab
        induction b with
        | zero => simp [show a = 0 by omega, eqMod_refl]
        | succ b ih =>
          by_cases hba : b + 1 = a
          · rw [hba]; exact eqMod_refl R _
          · rw [qfac_succ]
            have h1 : EqMod R (1 - q ^ (b + 1)) 1 := by
              rw [show q ^ (b + 1) = PowerSeries.X ^ (2 * (b + 1)) by simp [q, ← pow_mul]]
              exact eqMod_one_sub_X_pow (by omega)
            simpa using eqMod_mul (ih (by omega)) h1
      have hmain : EqMod R (qfac q N * qbinom q (2 * N) (N - m)) 1 := by
        refine eqMod_cancel_unit (coeff_zero_qfac (N - m))
          (eqMod_cancel_unit (coeff_zero_qfac (N + m)) ?_)
        have hqb := qbinom_mul_qfac q (2 * N) (N - m) (by omega)
        rw [show 2 * N - (N - m) = N + m by omega] at hqb
        have hL : qfac q (N + m) * (qfac q (N - m) * (qfac q N * qbinom q (2 * N) (N - m))) =
            qfac q N * qfac q (2 * N) := by
          calc _ = qfac q N * (qbinom q (2 * N) (N - m) * qfac q (N - m) * qfac q (N + m)) := by ring
            _ = qfac q N * qfac q (2 * N) := by rw [hqb]
        rw [hL, mul_one]
        have ha1 := hqf_eq (N - m) N (by omega) (by omega)
        have ha2 := hqf_eq (N - m) (N + m) (by omega) (by omega)
        have ha3 := hqf_eq (N - m) (2 * N) (by omega) (by omega)
        exact eqMod_trans (eqMod_mul ha1 ha3) (eqMod_symm (eqMod_mul ha2 (eqMod_refl R _)))
      intro d hd
      rw [show qfac q N * (PowerSeries.X ^ (m * m) * qbinom q (2 * N) (N - m)) =
            PowerSeries.X ^ (m * m) * (qfac q N * qbinom q (2 * N) (N - m)) by ring,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
      by_cases hmd : m * m ≤ d
      · rw [if_pos hmd, hmain (d - m * m) (by omega), PowerSeries.coeff_one]
        split_ifs <;> first | rfl | omega
      · rw [if_neg hmd, if_neg (by omega)]
  exact eqMod_trans (eqMod_mul (eqMod_refl B _) (eqMod_mul (eqMod_refl B _) hsym_sum)) hgoal

private lemma jtpPoly_natDegree_le (N : ℕ) : (jtpPoly N).natDegree ≤ 2 * N := by
  rw [jtpPoly]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ j ∈ Finset.range N,
          ((Polynomial.C (1 : PowerSeries ℤ) + Polynomial.X * Polynomial.C (PowerSeries.X ^ (2 * j + 1))) *
           (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * j + 1)))).natDegree
    _ ≤ ∑ _j ∈ Finset.range N, 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : (Polynomial.C (1 : PowerSeries ℤ) + Polynomial.X * Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1))).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le (by rw [Polynomial.natDegree_C]; omega)
            (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C]; exact le_trans (add_le_add Polynomial.natDegree_X_le le_rfl) (by omega))))
        have h2 : (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1))).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; omega))
        exact le_trans Polynomial.natDegree_mul_le (add_le_add h1 h2)
    _ = 2 * N := by simp [mul_comm]

private lemma jtpPoly_eval_sum (N : ℕ) (a : PowerSeries ℤ) :
    qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (jtpPoly N).eval a =
      qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * Polynomial.coeff (jtpPoly N) N * a ^ N +
      ∑ m ∈ Finset.Icc 1 N,
        (qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * Polynomial.coeff (jtpPoly N) (N + m)) *
          (a ^ (N + m) + a ^ (N - m)) := by
  have hev : (jtpPoly N).eval a =
      ∑ t ∈ Finset.range (2 * N + 1), Polynomial.coeff (jtpPoly N) t * a ^ t :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (jtpPoly_natDegree_le N)) a
  rw [hev, Finset.mul_sum]
  have hhi : ∑ t ∈ Finset.Icc (N + 1) (2 * N),
        qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (Polynomial.coeff (jtpPoly N) t * a ^ t) =
      ∑ m ∈ Finset.Icc 1 N,
        qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (Polynomial.coeff (jtpPoly N) (N + m) * a ^ (N + m)) :=
    Finset.sum_bij (fun t _ => t - N) (fun t ht => by simp at ht ⊢; omega)
      (fun a ha b hb heq => by simp at ha hb; omega)
      (fun m hm => ⟨N + m, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
      (fun t ht => by simp only [Finset.mem_Icc] at ht; congr 3 <;> omega)
  have hlo : ∑ t ∈ Finset.range N,
        qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (Polynomial.coeff (jtpPoly N) t * a ^ t) =
      ∑ m ∈ Finset.Icc 1 N,
        qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (Polynomial.coeff (jtpPoly N) (N - m) * a ^ (N - m)) :=
    Finset.sum_bij (fun t _ => N - t) (fun t ht => by simp at ht ⊢; omega)
      (fun a ha b hb heq => by simp at ha hb; omega)
      (fun m hm => by rw [Finset.mem_Icc] at hm; exact ⟨N - m, by rw [Finset.mem_range]; omega, by omega⟩)
      (fun t ht => by rw [Finset.mem_range] at ht; congr 3 <;> omega)
  have hpart : Finset.range (2 * N + 1) =
      Finset.range N ∪ insert N (Finset.Icc (N + 1) (2 * N)) := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hpart, Finset.sum_union (by rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; omega),
    Finset.sum_insert (by simp), hlo, hhi]
  have hcomb :
      (∑ m ∈ Finset.Icc 1 N, qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (Polynomial.coeff (jtpPoly N) (N - m) * a ^ (N - m))) +
      (∑ m ∈ Finset.Icc 1 N, qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (Polynomial.coeff (jtpPoly N) (N + m) * a ^ (N + m))) =
      ∑ m ∈ Finset.Icc 1 N, (qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * Polynomial.coeff (jtpPoly N) (N + m)) * (a ^ (N + m) + a ^ (N - m)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [jtpPoly_coeff_symm N m hm.2]; ring
  rw [← hcomb]; ring

/-! ### Part 3: Extracting `φ(-X^2)` and `ψ(X)` mod `X^{D+1}` -/

private noncomputable def phiNeg2 (N : ℕ) : PowerSeries ℤ :=
  1 + 2 * ∑ m ∈ Finset.Icc 1 N, (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (2 * m * m)

private noncomputable def psiSer (N : ℕ) : PowerSeries ℤ :=
  ∑ m ∈ Finset.range (N + 1), PowerSeries.X ^ (m * (m + 1) / 2)

private lemma phiNeg2_eqMod (D : ℕ) :
    let N := 2 * D + 2
    EqMod D
      ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
       (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) ^ 2)
      (phiNeg2 N) := by
  intro N
  have hNeven : Even N := ⟨D + 1, by simp [N]; ring⟩
  have hnegN : (-1 : PowerSeries ℤ) ^ N = 1 := Even.neg_one_pow hNeven
  have hev : EqMod D
      (qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (jtpPoly N).eval (-1))
      (1 + 2 * ∑ m ∈ Finset.Icc 1 N, (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * m)) := by
    rw [jtpPoly_eval_sum]
    have h0 := jtp_coeff_eq_gen D N 0 (Nat.zero_le N) (by omega)
    simp only [add_zero, zero_mul, pow_zero] at h0
    have hmid : EqMod D
        (∑ m ∈ Finset.Icc 1 N,
          (qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * Polynomial.coeff (jtpPoly N) (N + m)) *
            ((-1 : PowerSeries ℤ) ^ (N + m) + (-1 : PowerSeries ℤ) ^ (N - m)))
        (2 * ∑ m ∈ Finset.Icc 1 N, (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * m)) := by
      rw [Finset.mul_sum]
      refine eqMod_sum _ _ _ fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hsign : (-1 : PowerSeries ℤ) ^ (N + m) + (-1 : PowerSeries ℤ) ^ (N - m) =
          2 * (-1 : PowerSeries ℤ) ^ m := by
        rw [pow_add, hnegN, one_mul]
        have hsub : (-1 : PowerSeries ℤ) ^ (N - m) = (-1 : PowerSeries ℤ) ^ m := by
          have h1 : (-1 : PowerSeries ℤ) ^ (N - m) * (-1 : PowerSeries ℤ) ^ m = 1 := by
            rw [← pow_add, Nat.sub_add_cancel hm.2, hnegN]
          have h2 : (-1 : PowerSeries ℤ) ^ m * (-1 : PowerSeries ℤ) ^ m = 1 := by
            rw [← pow_add, ← two_mul]; exact (even_two_mul m).neg_one_pow
          calc (-1 : PowerSeries ℤ) ^ (N - m)
              = (-1 : PowerSeries ℤ) ^ (N - m) * ((-1 : PowerSeries ℤ) ^ m * (-1 : PowerSeries ℤ) ^ m) := by rw [h2, mul_one]
            _ = ((-1 : PowerSeries ℤ) ^ (N - m) * (-1 : PowerSeries ℤ) ^ m) * (-1 : PowerSeries ℤ) ^ m := by ring
            _ = (-1 : PowerSeries ℤ) ^ m := by rw [h1, one_mul]
        rw [hsub]; ring
      rw [hsign]
      have hB : D < m * m + 2 * (N - m + 1) := by
        have hpos : (0 : ℤ) < (m : ℤ) * m + 2 * ((N : ℤ) - m + 1) - D := by
          have : (N : ℤ) = 2 * D + 2 := by exact_mod_cast (rfl : N = 2 * D + 2)
          nlinarith [sq_nonneg ((m : ℤ) - 1)]
        omega
      have hc := jtp_coeff_eq_gen D N m hm.2 hB
      have := eqMod_mul hc (eqMod_refl D (2 * (-1 : PowerSeries ℤ) ^ m))
      intro d hd; have := this d hd; ring_nf at this ⊢; exact this
    rw [hnegN, mul_one]
    exact eqMod_add h0 hmid
  have hLHS :
      qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (jtpPoly N).eval (-1) =
      qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N *
        ∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * j + 1) : PowerSeries ℤ) ^ 2 := by
    rw [jtpPoly, Polynomial.eval_prod]; congr 1
    have hneg_each :
        ∏ j ∈ Finset.range N,
          ((Polynomial.C (1 : PowerSeries ℤ) + Polynomial.X * Polynomial.C (PowerSeries.X ^ (2 * j + 1))) *
           (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * j + 1)))).eval (-1) =
        ∏ j ∈ Finset.range N, ((-1 : PowerSeries ℤ) * (1 - PowerSeries.X ^ (2 * j + 1)) ^ 2) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, neg_mul, one_mul]; ring
    rw [hneg_each, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hnegN, one_mul]
  rw [hLHS] at hev
  have hsub := eqMod_mono (show D ≤ 2 * D by omega) (eqMod_substSq hev)
  have hL :
      substSq (qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N *
        ∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * j + 1) : PowerSeries ℤ) ^ 2) =
      (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
      (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) ^ 2 := by
    rw [qfac, substSq_mul, substSq_prod, substSq_prod]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [substSq_sub, substSq_one, ← pow_mul, substSq_X_pow]; congr 2; omega
    · rw [Finset.prod_congr rfl (fun j _ => show substSq ((1 - PowerSeries.X ^ (2 * j + 1) : PowerSeries ℤ) ^ 2) =
          (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ) ^ 2 by
          rw [substSq_pow, substSq_sub, substSq_one, substSq_X_pow]; congr 3; omega)]
      exact Finset.prod_pow _ _ _

  have hR :
      substSq (1 + 2 * ∑ m ∈ Finset.Icc 1 N, (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * m)) =
      phiNeg2 N := by
    rw [phiNeg2, substSq_add, substSq_one, substSq_mul, substSq_two, substSq_sum]
    congr 2; refine Finset.sum_congr rfl fun m _ => ?_
    rw [substSq_mul, substSq_pow, substSq_neg, substSq_one, substSq_X_pow]; congr 2; ring
  rwa [hL, hR] at hsub

private lemma psiSer_eqMod (D : ℕ) :
    let N := 2 * D + 2
    EqMod D
      ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
       (∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ)))
      (psiSer N) := by
  intro N
  have hmain2D :
      EqMod (2 * D)
        ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
         (∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)))
        (∑ m ∈ Finset.range (N + 1), (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1))) := by
    intro d hd
    have hcoeff_eq :
        PowerSeries.coeff (N + d)
          (qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (jtpPoly N).eval PowerSeries.X) =
        PowerSeries.coeff (N + d)
          (PowerSeries.X ^ N *
            (2 * ∑ m ∈ Finset.range N, (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1)) +
             PowerSeries.X ^ (N * (N + 1)))) := by
      rw [jtpPoly_eval_sum]
      have hterm0 :
          PowerSeries.coeff (N + d)
            (qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * Polynomial.coeff (jtpPoly N) N *
              (PowerSeries.X : PowerSeries ℤ) ^ N) =
          PowerSeries.coeff d (1 : PowerSeries ℤ) := by
        rw [mul_comm _ ((PowerSeries.X : PowerSeries ℤ) ^ N), PowerSeries.coeff_X_pow_mul']
        rw [if_pos (by omega), show N + d - N = d by omega]
        have h0 := jtp_coeff_eq_gen (2 * D) N 0 (Nat.zero_le N) (by omega)
        simpa using h0 d hd
      have hterm_m : ∀ m ∈ Finset.Icc 1 N,
          PowerSeries.coeff (N + d)
            ((qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * Polynomial.coeff (jtpPoly N) (N + m)) *
              ((PowerSeries.X : PowerSeries ℤ) ^ (N + m) + (PowerSeries.X : PowerSeries ℤ) ^ (N - m))) =
          PowerSeries.coeff d ((PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1)) +
            (PowerSeries.X : PowerSeries ℤ) ^ ((m - 1) * m)) := by
        intro m hm; rw [Finset.mem_Icc] at hm
        rw [mul_add, map_add, map_add]
        have hB1 : 2 * D < m * m + 2 * (N - m + 1) := by
          have : (0 : ℤ) < (m : ℤ) * m + 2 * ((N : ℤ) - m + 1) - 2 * D := by
            have : (N : ℤ) = 2 * D + 2 := by exact_mod_cast (rfl : N = 2 * D + 2)
            nlinarith [sq_nonneg ((m : ℤ) - 1)]
          omega
        have hB2 : 2 * D + m < m * m + 2 * (N - m + 1) := by
          have hpos : (0 : ℤ) < (m : ℤ) * m + 2 * ((N : ℤ) - m + 1) - (2 * D + m) := by
            have : (N : ℤ) = 2 * D + 2 := by exact_mod_cast (rfl : N = 2 * D + 2)
            nlinarith [sq_nonneg (2 * (m : ℤ) - 3)]
          omega
        congr 1
        · rw [mul_comm _ ((PowerSeries.X : PowerSeries ℤ) ^ (N + m)), PowerSeries.coeff_X_pow_mul']
          by_cases hmd : m ≤ d
          · rw [if_pos (by omega), show N + d - (N + m) = d - m by omega,
              jtp_coeff_eq_gen (2 * D) N m hm.2 hB1 (d - m) (by omega),
              PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
            have hmulm : m * (m + 1) = m * m + m := by ring
            split_ifs <;> first | rfl | (exfalso; omega)
          · rw [if_neg (by omega), PowerSeries.coeff_X_pow,
              if_neg (by
                have hle : m ≤ m * (m + 1) := by nlinarith [hm.1]
                omega)]
        · rw [mul_comm _ ((PowerSeries.X : PowerSeries ℤ) ^ (N - m)), PowerSeries.coeff_X_pow_mul',
            if_pos (by omega), show N + d - (N - m) = d + m by omega,
            jtp_coeff_eq_gen (2 * D + m) N m hm.2 hB2 (d + m) (by omega),
            PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
          have hsq : (m - 1) * m + m = m * m := by zify [hm.1]; ring
          split_ifs <;> first | rfl | (exfalso; omega)
      rw [map_add, hterm0, map_sum, Finset.sum_congr rfl hterm_m, ← map_sum, ← map_add]
      rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), show N + d - N = d by omega]
      congr 1
      rw [Finset.sum_add_distrib]
      have hs1 : ∑ m ∈ Finset.Icc 1 N, (PowerSeries.X : PowerSeries ℤ) ^ ((m - 1) * m) =
          ∑ m ∈ Finset.range N, (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1)) :=
        Finset.sum_bij (fun m _ => m - 1) (fun m hm => by simp at hm ⊢; omega)
          (fun a ha b hb heq => by simp at ha hb; omega)
          (fun k hk => ⟨k + 1, by simp at hk ⊢; omega, by omega⟩)
          (fun m hm => by simp only [Finset.mem_Icc] at hm; congr 1; rw [show (m - 1) * m = (m - 1) * ((m - 1) + 1) by congr 1; omega])
      have hs2 : 1 + ∑ m ∈ Finset.Icc 1 N, (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1)) =
          (∑ m ∈ Finset.range N, (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1))) +
          PowerSeries.X ^ (N * (N + 1)) := by
        have hN1 : 1 ≤ N := by omega
        have h1 : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        have h2 : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
        simp only [zero_mul, pow_zero]; ring
      rw [hs1]; rw [show 1 + (∑ m ∈ Finset.Icc 1 N, (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1)) +
        ∑ m ∈ Finset.range N, (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1))) =
        (1 + ∑ m ∈ Finset.Icc 1 N, (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1))) +
        ∑ m ∈ Finset.range N, (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1)) by ring, hs2]; ring
    have hLHS :
        qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N * (jtpPoly N).eval PowerSeries.X =
        PowerSeries.X ^ N *
          (2 * ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
                (∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)))) := by
      rw [jtpPoly, Polynomial.eval_prod]
      have hsplit :
          ∏ j ∈ Finset.range N,
            ((Polynomial.C (1 : PowerSeries ℤ) + Polynomial.X * Polynomial.C (PowerSeries.X ^ (2 * j + 1))) *
             (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * j + 1)))).eval PowerSeries.X =
          (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
          (∏ j ∈ Finset.range N, (PowerSeries.X * (1 + PowerSeries.X ^ (2 * j)) : PowerSeries ℤ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        rw [show (PowerSeries.X : PowerSeries ℤ) * PowerSeries.X ^ (2 * j + 1) = PowerSeries.X ^ (2 * (j + 1)) by
              rw [← pow_succ', show 2 * j + 1 + 1 = 2 * (j + 1) by omega],
            show PowerSeries.X + PowerSeries.X ^ (2 * j + 1) = (PowerSeries.X : PowerSeries ℤ) * (1 + PowerSeries.X ^ (2 * j)) by
              rw [mul_add, mul_one, ← pow_succ']]
      rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have h0 : ∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (2 * j) : PowerSeries ℤ) =
          2 * ∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [Finset.prod_range_succ']
        simp only [mul_zero, pow_zero]
        rw [show (1 + 1 : PowerSeries ℤ) = 2 by norm_num]; ring
      have hq4 :
          qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N *
            ∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ) =
          ∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ) := by
        rw [qfac, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [show (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (j + 1) = PowerSeries.X ^ (2 * (j + 1)) by rw [← pow_mul],
          show 4 * (j + 1) = 2 * (j + 1) + 2 * (j + 1) by omega, pow_add]; ring
      rw [h0]
      calc qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N *
              ((∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
               (PowerSeries.X ^ N * (2 * ∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ))))
          = PowerSeries.X ^ N * (2 * ((qfac (PowerSeries.X ^ 2 : PowerSeries ℤ) N *
              ∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
              ∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ))) := by ring
        _ = _ := by rw [hq4]
    rw [hLHS, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      if_pos (by omega), if_pos (by omega), show N + d - N = d by omega] at hcoeff_eq
    have hdrop : PowerSeries.coeff d ((PowerSeries.X : PowerSeries ℤ) ^ (N * (N + 1))) = 0 := by
      have hlt : 2 * D < N * (N + 1) := by have : N = 2 * D + 2 := rfl; nlinarith
      rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
    rw [map_add, hdrop, add_zero] at hcoeff_eq
    have hmul2 :
        2 * PowerSeries.coeff d
          ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
           (∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ))) =
        2 * PowerSeries.coeff d
          (∑ m ∈ Finset.range N, (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1))) := by
      have : ∀ (x : PowerSeries ℤ), PowerSeries.coeff d (2 * x) = 2 * PowerSeries.coeff d x := fun x => by
        rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by exact (map_ofNat PowerSeries.C 2).symm, PowerSeries.coeff_C_mul]
      rw [← this, ← this]; exact hcoeff_eq
    have hc := mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hmul2
    rw [Finset.sum_range_succ, map_add, hdrop, add_zero]; exact hc
  refine eqMod_of_substSq ?_
  have hL :
      substSq ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
               (∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ))) =
      (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
      (∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) := by
    rw [substSq_mul, substSq_prod, substSq_prod]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [substSq_sub, substSq_one, substSq_X_pow]; congr 2; omega
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [substSq_add, substSq_one, substSq_X_pow]
  have hR : substSq (psiSer N) =
      ∑ m ∈ Finset.range (N + 1), (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1)) := by
    rw [psiSer, substSq_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [substSq_X_pow]; congr 1
    have he : Even (m * (m + 1)) := by simpa [mul_comm] using Nat.even_mul_pred_self (m + 1)
    rw [Nat.even_iff] at he; omega
  rwa [hL, hR]

/-! ### Part 4: `a001935 n` mod 4 equals `#{u ≥ 0, v ∈ ℤ : u(u+1)/2 + 2v^2 = n}` mod 4 -/

private noncomputable def geomPow (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

private lemma one_sub_X_pow_mul_geomPow {d : ℕ} (hd : 0 < d) :
    (1 - PowerSeries.X ^ d : PowerSeries ℤ) * geomPow d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geomPow, PowerSeries.coeff_mk]
  by_cases hdn : d ≤ n
  · rw [if_pos hdn]
    have hiff : d ∣ n ↔ d ∣ n - d := ⟨fun h => Nat.dvd_sub h dvd_rfl, fun h => by have := Nat.dvd_add h (dvd_refl d); rwa [Nat.sub_add_cancel hdn] at this⟩
    by_cases hn0 : n = 0
    · omega
    · rw [if_neg hn0]; split_ifs <;> first | omega | simp_all
  · rw [if_neg hdn, sub_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0, if_neg]; intro hdvd
      exact hdn (Nat.le_of_dvd (by omega) hdvd)

private noncomputable def partSer : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => partSer k * (if (k + 1) % 2 = 0 then (1 + PowerSeries.X ^ (k + 1)) else geomPow (k + 1))

private lemma coeff_partSer : ∀ k n, PowerSeries.coeff n (partSer k) = (pc k n : ℤ)
  | 0, n => by
    simp only [partSer, pc, PowerSeries.coeff_one]
    split_ifs <;> simp
  | k + 1, n => by
    rw [partSer, PowerSeries.coeff_mul, pc]
    have hsum :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (partSer k) *
            PowerSeries.coeff p.2 (if (k + 1) % 2 = 0 then (1 + PowerSeries.X ^ (k + 1)) else geomPow (k + 1)) =
        ∑ j ∈ Finset.range (n / (k + 1) + 1),
          ((if (k + 1) % 2 = 0 ∧ 2 ≤ j then 0 else pc k (n - j * (k + 1)) : ℕ) : ℤ) := by
      rw [show (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, _) =
            ∑ i ∈ Finset.range (n + 1),
              PowerSeries.coeff (n - i) (partSer k) *
                PowerSeries.coeff i (if (k + 1) % 2 = 0 then (1 + PowerSeries.X ^ (k + 1)) else geomPow (k + 1)) from
          Finset.sum_bij (fun p _ => p.2) (fun p hp => by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; rw [Finset.mem_range]; omega)
            (fun a ha b hb heq => by rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha hb; ext <;> omega)
            (fun i hi => ⟨(n - i, i), by rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp at hi; omega, rfl⟩)
            (fun p hp => by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; rw [show p.1 = n - p.2 by omega])]
      by_cases hev : (k + 1) % 2 = 0
      · simp only [hev, ↓reduceIte, true_and, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        have h1 : ∀ i ∈ Finset.range (n + 1),
            PowerSeries.coeff (n - i) (partSer k) *
              ((if i = 0 then (1 : ℤ) else 0) + (if i = k + 1 then 1 else 0)) =
            (if i = 0 then (pc k n : ℤ) else 0) +
              (if i = k + 1 then (pc k (n - (k + 1)) : ℤ) else 0) := by
          intro i _; rw [coeff_partSer k (n - i)]
          by_cases h0 : i = 0
          · subst h0; simp
          · by_cases hk : i = k + 1
            · subst hk; simp [h0]
            · simp [h0, hk]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_range, show 0 < n + 1 by omega, ↓reduceIte]
        have hj0 : 0 ∈ Finset.range (n / (k + 1) + 1) := by simp
        by_cases hkn : k + 1 ≤ n
        · rw [if_pos (by omega)]
          have hj1 : 1 ∈ Finset.range (n / (k + 1) + 1) := by
            rw [Finset.mem_range]; have := Nat.le_div_iff_mul_le (by omega : 0 < k + 1) |>.mpr (by omega : 1 * (k + 1) ≤ n); omega
          have hsub :
              ∑ j ∈ Finset.range (n / (k + 1) + 1),
                ((if 2 ≤ j then 0 else pc k (n - j * (k + 1)) : ℕ) : ℤ) =
              (pc k n : ℤ) + (pc k (n - (k + 1)) : ℤ) := by
            rw [show Finset.range (n / (k + 1) + 1) =
                  insert 0 (insert 1 ((Finset.range (n / (k + 1) + 1)).filter fun j => 2 ≤ j)) by
                ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter] at hj1 ⊢; omega]
            rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
            simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, zero_mul, one_mul, Nat.sub_zero]
            rw [Finset.sum_eq_zero (fun x hx => by rw [Finset.mem_filter] at hx; rw [if_pos hx.2]; rfl), add_zero]
          rw [hsub]
        · rw [if_neg (by omega), add_zero]
          have hdiv0 : n / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv0]; simp
      · simp only [hev, ↓reduceIte, false_and, geomPow, PowerSeries.coeff_mk]
        have hflt :
            ∑ i ∈ Finset.range (n + 1),
              PowerSeries.coeff (n - i) (partSer k) * (if k + 1 ∣ i then (1 : ℤ) else 0) =
            ∑ i ∈ (Finset.range (n + 1)).filter (fun i => k + 1 ∣ i), (pc k (n - i) : ℤ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_partSer k (n - i)]; split_ifs <;> simp
        rw [hflt]
        symm
        exact Finset.sum_bij (fun j _ => j * (k + 1))
          (fun j hj => by
            rw [Finset.mem_range] at hj
            rw [Finset.mem_filter, Finset.mem_range]
            have hle : j * (k + 1) ≤ n := by
              exact (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mp (by omega)
            exact ⟨by omega, dvd_mul_left _ _⟩)
          (fun a _ b _ heq => Nat.eq_of_mul_eq_mul_right (by omega : 0 < k + 1) heq)
          (fun i hi => by
            rw [Finset.mem_filter, Finset.mem_range] at hi
            obtain ⟨j, rfl⟩ := hi.2
            refine ⟨j, ?_, by ring⟩
            rw [Finset.mem_range]
            have := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr (by linarith : j * (k + 1) ≤ n)
            omega)
          (fun j _ => by simp)
    rw [hsum]; simp [Nat.cast_sum]

private lemma pc_mono_eq : ∀ k n, n ≤ k → pc k n = pc n n
  | 0, n, hn => by rw [show n = 0 by omega]
  | k + 1, n, hn => by
    by_cases heq : n = k + 1
    · rw [heq]
    · rw [pc, Finset.sum_eq_single 0]
      · simp [pc_mono_eq k n (by omega)]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have : n / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
        omega
      · simp

private lemma prod_mul_partSer (M : ℕ) :
    (∏ j ∈ Finset.range (2 * M), (1 - PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) * partSer (2 * M) =
      ∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ) := by
  induction M with
  | zero => simp [partSer]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ,
      partSer, partSer]
    rw [if_neg (by omega), if_pos (by omega)]
    have hodd : (1 - PowerSeries.X ^ (2 * m + 1) : PowerSeries ℤ) * geomPow (2 * m + 1) = 1 :=
      one_sub_X_pow_mul_geomPow (by omega)
    have hevn : (1 - PowerSeries.X ^ (2 * m + 2) : PowerSeries ℤ) * (1 + PowerSeries.X ^ (2 * m + 2)) =
        1 - PowerSeries.X ^ (4 * (m + 1)) := by
      rw [show 4 * (m + 1) = (2 * m + 2) + (2 * m + 2) by omega, pow_add]; ring
    rw [Finset.prod_range_succ]
    calc _ = ((∏ j ∈ Finset.range (2 * m), (1 - PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) * partSer (2 * m)) *
             ((1 - PowerSeries.X ^ (2 * m + 1)) * geomPow (2 * m + 1)) *
             ((1 - PowerSeries.X ^ (2 * m + 2)) * (1 + PowerSeries.X ^ (2 * m + 2))) := by ring
      _ = _ := by rw [ih, hodd, hevn, mul_one]

private lemma euler_odd_even (D : ℕ) :
    EqMod D
      ((∏ j ∈ Finset.range (2 * D + 2), (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) *
       (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (2 * j + 1) : PowerSeries ℤ)))
      1 := by
  let M := D + 1
  have hu : PowerSeries.coeff 0 (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) = 1 :=
    coeff_zero_prod _ _ fun j _ => coeff_zero_one_sub_X_pow (by omega)
  refine eqMod_cancel_unit hu ?_
  have h1 :
      (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
      (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (2 * j + 1) : PowerSeries ℤ)) =
      ∏ j ∈ Finset.range (2 * M), (1 - PowerSeries.X ^ (j + 1) : PowerSeries ℤ) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
      ring
  have h2 :
      EqMod D (∏ j ∈ Finset.range (2 * M), (1 - PowerSeries.X ^ (j + 1) : PowerSeries ℤ))
              (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) := by
    rw [show 2 * M = M + M by omega, Finset.prod_range_add]
    have ht : EqMod D (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (M + j + 1) : PowerSeries ℤ)) 1 := by
      have := eqMod_prod (Finset.range M)
        (fun j => (1 - PowerSeries.X ^ (M + j + 1) : PowerSeries ℤ)) (fun _ => 1)
        (fun j _ => eqMod_one_sub_X_pow (D := D) (by omega))
      simpa using this
    simpa using eqMod_mul (eqMod_refl D _) ht
  have h3 :
      (∏ j ∈ Finset.range M, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) *
      (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) =
      ∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show 2 * (j + 1) = (j + 1) + (j + 1) by omega, pow_add]; ring
  have h4 :
      EqMod D (∏ j ∈ Finset.range (2 * D + 2), (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ))
              (∏ j ∈ Finset.range M, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) := by
    rw [show 2 * D + 2 = M + M by omega, Finset.prod_range_add]
    have ht : EqMod D (∏ j ∈ Finset.range M, (1 + PowerSeries.X ^ (M + j + 1) : PowerSeries ℤ)) 1 := by
      have := eqMod_prod (Finset.range M)
        (fun j => (1 + PowerSeries.X ^ (M + j + 1) : PowerSeries ℤ)) (fun _ => 1)
        (fun j _ => eqMod_one_add_X_pow (D := D) (by omega))
      simpa using this
    simpa using eqMod_mul (eqMod_refl D _) ht
  have hstep := eqMod_mul h4 h2
  rw [show (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
        ((∏ j ∈ Finset.range (2 * D + 2), (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) *
         (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (2 * j + 1) : PowerSeries ℤ))) =
        (∏ j ∈ Finset.range (2 * D + 2), (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) *
        ((∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
         (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (2 * j + 1) : PowerSeries ℤ))) by ring, h1]
  rw [h3] at hstep; simpa only [mul_one] using hstep

private lemma a001935_eq_psi_phi_mod4 (n : ℕ) :
    (a001935 n : ZMod 4) =
      PowerSeries.coeff n
        (PowerSeries.map (Int.castRingHom (ZMod 4))
          (psiSer (2 * n + 2) * phiNeg2 (2 * n + 2))) := by
  let D := n
  let N := 2 * D + 2
  let φ : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  have hphi := eqMod_map φ (phiNeg2_eqMod D)
  have hpsi := eqMod_map φ (psiSer_eqMod D)
  -- Truncate (N - 1) to N in psiSer_eqMod
  have hpsi_ext : EqMod D
      (PowerSeries.map φ
        ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
         (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ))))
      (PowerSeries.map φ (psiSer N)) := by
    have hext : EqMod D (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ))
                        (∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) := by
      rw [show N = (N - 1) + 1 by omega, Finset.prod_range_succ]
      simpa using eqMod_mul (eqMod_refl D (∏ j ∈ Finset.range (N - 1), (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ))) (eqMod_one_add_X_pow (D := D) (k := N - 1 + 1) (by omega))
    exact eqMod_trans (eqMod_map φ (eqMod_mul (eqMod_refl D (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ))) hext)) hpsi
  -- Multiply by ∏_{j<N} (1 - X^(j+1)) and compare with prod_mul_partSer (D+1)!
  let u1 := PowerSeries.map φ (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (j + 1) : PowerSeries ℤ))
  let u2 := PowerSeries.map φ (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ))
  have hu1 : PowerSeries.coeff 0 u1 = 1 := by
    rw [PowerSeries.coeff_map, coeff_zero_prod _ _ fun j _ => coeff_zero_one_sub_X_pow (by omega), map_one]
  have hu2 : PowerSeries.coeff 0 u2 = 1 := by
    rw [PowerSeries.coeff_map, coeff_zero_prod _ _ fun j _ => coeff_zero_one_add_X_pow (by omega), map_one]
  have hmod : EqMod D (PowerSeries.map φ (partSer N)) (PowerSeries.map φ (psiSer N * phiNeg2 N)) := by
    refine eqMod_cancel_unit hu1 (eqMod_cancel_unit hu2 ?_)
    have hP := congrArg (PowerSeries.map φ) (prod_mul_partSer (D + 1))
    rw [show 2 * (D + 1) = N by omega] at hP
    rw [map_mul] at hP
    rw [show u2 * (u1 * PowerSeries.map φ (partSer N)) =
          u2 * PowerSeries.map φ (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) by
        rw [← hP]]
    rw [map_mul]
    have hR : EqMod D
        (u2 * (u1 * (PowerSeries.map φ (psiSer N) * PowerSeries.map φ (phiNeg2 N))))
        (u2 * (u1 * (PowerSeries.map φ
            ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
             (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ))) *
          PowerSeries.map φ
            ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
             (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) ^ 2)))) :=
      eqMod_mul (eqMod_refl D _) (eqMod_mul (eqMod_refl D _) (eqMod_mul (eqMod_symm hpsi_ext) (eqMod_symm hphi)))
    refine eqMod_trans ?_ (eqMod_symm hR)
    -- Rewrite LHS & RHS using map_prod and Euler + (1 - y)^2 ≡ (1 + y)^2 (mod 4)!
    have h4eq : ∀ (y : PowerSeries (ZMod 4)), (1 - y) ^ 2 = (1 + y) ^ 2 := by
      intro y
      have h4z : (4 : PowerSeries (ZMod 4)) = 0 := by
        change PowerSeries.C (4 : ZMod 4) = 0
        rw [show (4 : ZMod 4) = 0 by decide, map_zero]
      calc (1 - y) ^ 2 = (1 + y) ^ 2 - 4 * y := by ring
        _ = (1 + y) ^ 2 := by rw [h4z, zero_mul, sub_zero]
    have hsq_eq :
        PowerSeries.map φ (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) ^ 2 =
        PowerSeries.map φ (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) ^ 2 := by
      rw [map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [map_sub, map_add, map_one, map_pow, PowerSeries.map_X, h4eq]
    have heul_map := eqMod_map φ (euler_odd_even D)
    have h42_eq :
        EqMod D
          ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
           (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) ^ 2)
          ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
           (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ))) := by
      have ht1 : EqMod D (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ))
                         (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) := by
        rw [show N = (D + 1) + (D + 1) by omega, Finset.prod_range_add]
        have := eqMod_prod (Finset.range (D + 1))
          (fun j => (1 - PowerSeries.X ^ (4 * (D + 1 + j + 1)) : PowerSeries ℤ)) (fun _ => 1)
          (fun j _ => eqMod_one_sub_X_pow (D := D) (by omega))
        simpa using eqMod_mul (eqMod_refl D _) this
      have ht2 : EqMod D (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ))
                         (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) := by
        rw [show N = (D + 1) + (D + 1) by omega, Finset.prod_range_add]
        have := eqMod_prod (Finset.range (D + 1))
          (fun j => (1 - PowerSeries.X ^ (4 * (D + 1 + j) + 2) : PowerSeries ℤ)) (fun _ => 1)
          (fun j _ => eqMod_one_sub_X_pow (D := D) (by omega))
        simpa using eqMod_mul (eqMod_refl D _) this
      have hcomb : ∀ M : ℕ,
          (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
          (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) =
          ∏ j ∈ Finset.range (2 * M), (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ) := by
        intro M; induction M with
        | zero => simp
        | succ m ih =>
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_succ, Finset.prod_range_succ, ← ih]; ring
      specialize hcomb (D + 1)
      rw [show N = 2 * (D + 1) by omega, ← hcomb]
      have hsq : EqMod D
          ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) ^ 2)
          ((∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) ^ 2) := by
        rw [sq, sq]; exact eqMod_mul ht2 ht2
      exact eqMod_trans (eqMod_mul ht1 hsq) (by rw [sq, ← mul_assoc]; exact eqMod_refl D _)
    -- Cleaner: apply substSq to euler_odd_even!
    have heul2 := eqMod_mono (show D ≤ 2 * D by omega) (eqMod_substSq (euler_odd_even D))
    have heul2_eq :
        substSq ((∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) *
                 (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (2 * j + 1) : PowerSeries ℤ))) =
        (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
        (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) := by
      rw [substSq_mul, substSq_prod, substSq_prod]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_; rw [substSq_add, substSq_one, substSq_X_pow]
      · refine Finset.prod_congr rfl fun j _ => ?_; rw [substSq_sub, substSq_one, substSq_X_pow]; congr 2; omega
    rw [heul2_eq, substSq_one] at heul2
    have hprod_id :
        (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) *
        (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) =
        ∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show 2 * (j + 1) = (j + 1) + (j + 1) by omega, pow_add]; ring
    have h4_eq :
        (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) =
        (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
        (∏ j ∈ Finset.range (D + 1), (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show 4 * (j + 1) = 2 * (j + 1) + 2 * (j + 1) by omega, pow_add]; ring
    have h2ext : EqMod D (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ))
                         (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) := by
      rw [show N = (D + 1) + (D + 1) by omega, Finset.prod_range_add]
      have := eqMod_prod (Finset.range (D + 1))
        (fun j => (1 - PowerSeries.X ^ (2 * (D + 1 + j + 1)) : PowerSeries ℤ)) (fun _ => 1)
        (fun j _ => eqMod_one_sub_X_pow (D := D) (by omega))
      simpa using eqMod_mul (eqMod_refl D _) this
    have hp2ext : EqMod D (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ))
                          (∏ j ∈ Finset.range (D + 1), (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) := by
      rw [show N = (D + 1) + (D + 1) by omega, Finset.prod_range_add]
      have := eqMod_prod (Finset.range (D + 1))
        (fun j => (1 + PowerSeries.X ^ (2 * (D + 1 + j + 1)) : PowerSeries ℤ)) (fun _ => 1)
        (fun j _ => eqMod_one_add_X_pow (D := D) (by omega))
      simpa using eqMod_mul (eqMod_refl D _) this
    have hfinal :
        EqMod D
          (u2 * PowerSeries.map φ (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)))
          (u2 * (u1 * (PowerSeries.map φ
              ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
               (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ))) *
            PowerSeries.map φ
              ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
               (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) ^ 2)))) := by
      let A := PowerSeries.map φ (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ))
      let B := PowerSeries.map φ (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ))
      let C := PowerSeries.map φ (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ))
      have hBC : EqMod D (B * C) 1 := by simpa [B, C, map_mul] using eqMod_map φ heul2
      have hRHS_eq :
          EqMod D
            (u2 * (u1 * (PowerSeries.map φ
                ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
                 (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ))) *
              PowerSeries.map φ
                ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)) *
                 (∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ)) ^ 2))))
            ((B * C) * (A * A * A)) := by
        refine eqMod_trans ?_ (eqMod_refl D _)
        have hstep1 := eqMod_map φ h42_eq
        have hrearr :
            u2 * (u1 * (PowerSeries.map φ
                ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
                 (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ))) *
              PowerSeries.map φ
                ((∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (2 * (j + 1)) : PowerSeries ℤ)) *
                 (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * j + 2) : PowerSeries ℤ))))) =
            (B * C) * (A * A * A) := by
          have hp_id : u1 * PowerSeries.map φ (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ)) = A := by
            simp only [u1, A, ← map_mul, hprod_id]
          simp only [map_mul, u2, A, B, C] at hp_id ⊢
          calc _ = (B * C) * ((u1 * PowerSeries.map φ (∏ j ∈ Finset.range N, (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ))) * A * A) := by ring
            _ = _ := by rw [hp_id]
        rw [← hrearr]
        exact eqMod_mul (eqMod_refl D _) (eqMod_mul (eqMod_refl D _) (eqMod_mul (eqMod_refl D _) hstep1))
      have hLHS_eq :
          EqMod D
            (u2 * PowerSeries.map φ (∏ j ∈ Finset.range (D + 1), (1 - PowerSeries.X ^ (4 * (j + 1)) : PowerSeries ℤ)))
            (A * B * B) := by
        rw [h4_eq, map_mul]
        have ha := eqMod_symm (eqMod_map φ h2ext)
        have hb := eqMod_symm (eqMod_map φ hp2ext)
        exact eqMod_trans (eqMod_mul (eqMod_refl D _) (eqMod_mul ha hb)) (by
          change EqMod D (B * (A * B)) (A * B * B)
          rw [show B * (A * B) = A * B * B by ring]; exact eqMod_refl D _)
      have hAB : A ^ 2 = B ^ 2 := hsq_eq
      refine eqMod_trans hLHS_eq (eqMod_symm (eqMod_trans hRHS_eq ?_))
      have := eqMod_mul hBC (eqMod_refl D (A * A * A))
      rw [one_mul] at this
      refine eqMod_trans this ?_
      rw [show A * A * A = A * A ^ 2 by ring, hAB, show A * B ^ 2 = A * B * B by ring]
      exact eqMod_refl D _
    exact hfinal
  have hval := hmod n le_rfl
  rw [PowerSeries.coeff_map, coeff_partSer N n, pc_mono_eq N n (by omega)] at hval
  simpa [φ, a001935] using hval

private noncomputable def tvRep (n : ℕ) : Finset (ℕ × ℤ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter fun p =>
    p.1 * (p.1 + 1) / 2 + 2 * p.2.natAbs ^ 2 = n

private lemma coeff_psi_phi_eq_tvRep (n : ℕ) :
    PowerSeries.coeff n (psiSer (2 * n + 2) * phiNeg2 (2 * n + 2)) ≡ (tvRep n).card [ZMOD 4] := by
  let N := 2 * n + 2
  have hphi_eq :
      PowerSeries.coeff n (psiSer N * phiNeg2 N) =
      PowerSeries.coeff n (psiSer N * ∑ v ∈ Finset.Icc (-(N : ℤ)) N,
        PowerSeries.X ^ (2 * v.natAbs ^ 2)) -
      4 * PowerSeries.coeff n (psiSer N * ∑ m ∈ Finset.Icc 1 N,
        if m % 2 = 1 then PowerSeries.X ^ (2 * m * m) else 0) := by
    have hsum :
        phiNeg2 N =
          (∑ v ∈ Finset.Icc (-(N : ℤ)) N, (PowerSeries.X : PowerSeries ℤ) ^ (2 * v.natAbs ^ 2)) -
          4 * ∑ m ∈ Finset.Icc 1 N, if m % 2 = 1 then (PowerSeries.X : PowerSeries ℤ) ^ (2 * m * m) else 0 := by
      have hpos : ∑ v ∈ Finset.Icc (1 : ℤ) N, (PowerSeries.X : PowerSeries ℤ) ^ (2 * v.natAbs ^ 2) =
          ∑ m ∈ Finset.Icc 1 N, (PowerSeries.X : PowerSeries ℤ) ^ (2 * m * m) :=
        Finset.sum_bij (fun v _ => v.toNat) (fun v hv => by rw [Finset.mem_Icc] at hv ⊢; omega)
          (fun a ha b hb heq => by rw [Finset.mem_Icc] at ha hb; omega)
          (fun m hm => ⟨m, by rw [Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
          (fun v hv => by rw [Finset.mem_Icc] at hv; rw [show 2 * v.natAbs ^ 2 = 2 * v.toNat * v.toNat by rw [show v.natAbs = v.toNat by omega]; ring])
      have hneg : ∑ v ∈ Finset.Icc (-(N : ℤ)) (-1), (PowerSeries.X : PowerSeries ℤ) ^ (2 * v.natAbs ^ 2) =
          ∑ m ∈ Finset.Icc 1 N, (PowerSeries.X : PowerSeries ℤ) ^ (2 * m * m) :=
        Finset.sum_bij (fun v _ => (-v).toNat) (fun v hv => by simp at hv ⊢; omega)
          (fun a ha b hb heq => by simp at ha hb; omega)
          (fun m hm => ⟨-(m : ℤ), by simp at hm ⊢; omega, by omega⟩)
          (fun v hv => by simp at hv; rw [show 2 * v.natAbs ^ 2 = 2 * (-v).toNat * (-v).toNat by rw [show v.natAbs = (-v).toNat by omega]; ring])
      have hpart : Finset.Icc (-(N : ℤ)) N =
          Finset.Icc (-(N : ℤ)) (-1) ∪ insert 0 (Finset.Icc 1 N) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
      rw [hpart, Finset.sum_union (by rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega),
        Finset.sum_insert (by simp), hneg, hpos]
      simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, pow_zero]
      rw [phiNeg2, show ∀ (f : ℕ → PowerSeries ℤ),
            (∑ m ∈ Finset.Icc 1 N, f m) + (1 + ∑ m ∈ Finset.Icc 1 N, f m) =
              1 + 2 * ∑ m ∈ Finset.Icc 1 N, f m by intro f; ring]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        show ∀ (a b : PowerSeries ℤ), (1 + a) - b = 1 + (a - b) by intros; ring, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m % 2 = 1
      · rw [if_pos hm, Odd.neg_one_pow (Nat.odd_iff.mpr hm)]; ring
      · rw [if_neg hm, Even.neg_one_pow (Nat.even_iff.mpr (by omega))]; ring
    let sOdd : PowerSeries ℤ := ∑ m ∈ Finset.Icc 1 N,
      if m % 2 = 1 then (PowerSeries.X : PowerSeries ℤ) ^ (2 * m * m) else 0
    have hsum' : phiNeg2 N = (∑ v ∈ Finset.Icc (-(N : ℤ)) N, (PowerSeries.X : PowerSeries ℤ) ^ (2 * v.natAbs ^ 2)) - 4 * sOdd := hsum
    rw [hsum', mul_sub, map_sub,
      show (4 : PowerSeries ℤ) = PowerSeries.C 4 by exact (map_ofNat PowerSeries.C 4).symm,
      show psiSer N * (PowerSeries.C 4 * sOdd) = PowerSeries.C 4 * (psiSer N * sOdd) by ring,
      PowerSeries.coeff_C_mul]
  rw [hphi_eq]
  have hcount :
      PowerSeries.coeff n (psiSer N * ∑ v ∈ Finset.Icc (-(N : ℤ)) N,
        PowerSeries.X ^ (2 * v.natAbs ^ 2)) = ((tvRep n).card : ℤ) := by
    rw [psiSer, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum, ← pow_add, PowerSeries.coeff_X_pow]
    have heq :
        ∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.Icc (-(N : ℤ)) N,
          (if n = u * (u + 1) / 2 + 2 * v.natAbs ^ 2 then (1 : ℤ) else 0) =
        (((Finset.range (N + 1) ×ˢ Finset.Icc (-(N : ℤ)) N).filter
          fun p => p.1 * (p.1 + 1) / 2 + 2 * p.2.natAbs ^ 2 = n).card : ℤ) := by
      rw [← Finset.sum_product', Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rfl | omega
    rw [heq]; congr 1; congr 1
    rw [tvRep]
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, _⟩, h⟩
      refine ⟨⟨?_, ?_, ?_⟩, h⟩
      · have : u * u / 2 ≤ u * (u + 1) / 2 := Nat.div_le_div_right (by nlinarith)
        by_contra hgt; push Not at hgt
        have : n + 1 ≤ u := hgt
        have htri : (n + 1) * (n + 2) / 2 ≤ u * (u + 1) / 2 := Nat.div_le_div_right (by nlinarith)
        have : n < (n + 1) * (n + 2) / 2 := by
          have := Nat.div_mul_le_self ((n + 1) * (n + 2)) 2
          have he : Even ((n + 1) * (n + 2)) := by simpa [mul_comm] using Nat.even_mul_pred_self (n + 2)
          have hmul : (n + 1) * (n + 2) / 2 * 2 = (n + 1) * (n + 2) := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp he))
          nlinarith
        omega
      · have : 2 * v.natAbs ^ 2 ≤ n := by omega
        have : v.natAbs ≤ n := by nlinarith
        omega
      · have : 2 * v.natAbs ^ 2 ≤ n := by omega
        have : v.natAbs ≤ n := by nlinarith
        omega
    · rintro ⟨⟨hu, hv1, hv2⟩, h⟩
      exact ⟨⟨by omega, by omega, by omega⟩, h⟩
  rw [hcount]
  refine Int.modEq_iff_dvd.mpr ⟨PowerSeries.coeff n (psiSer N * ∑ m ∈ Finset.Icc 1 N, if m % 2 = 1 then (PowerSeries.X : PowerSeries ℤ) ^ (2 * m * m) else 0), ?_⟩
  have heq_s : (∑ x ∈ Finset.Icc 1 N, if x % 2 = 1 then (PowerSeries.X : PowerSeries ℤ) ^ (x ^ 2 * 2) else 0) = (∑ m ∈ Finset.Icc 1 N, if m % 2 = 1 then (PowerSeries.X : PowerSeries ℤ) ^ (2 * m * m) else 0) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> [rw [show m ^ 2 * 2 = 2 * m * m by ring]; rfl]
  rw [← heq_s]; ring

/-! ### Part 5: Gaussian integers and `rep m ≡ σ₁(m) (mod 4)` for odd `m` -/

private def rep (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 0 m).filter fun p => p.1 ^ 2 + p.2 ^ 2 = m).card

private lemma znorm_pow (z : GaussianInt) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp [Zsqrtd.norm_one]
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private def isQ1 (α : GaussianInt) : Prop := 0 < α.re ∧ 0 ≤ α.im

private def normQ1 (α : GaussianInt) : GaussianInt :=
  if 0 < α.re ∧ 0 ≤ α.im then α
  else if α.re ≤ 0 ∧ 0 < α.im then ⟨α.im, -α.re⟩
  else if α.re < 0 ∧ α.im ≤ 0 then -α
  else ⟨-α.im, α.re⟩

private lemma normQ1_isQ1 {α : GaussianInt} (hα : α ≠ 0) : isQ1 (normQ1 α) := by
  unfold normQ1 isQ1
  split_ifs with h1 h2 h3
  · exact h1
  · exact ⟨h2.2, by dsimp; omega⟩
  · rw [Zsqrtd.re_neg, Zsqrtd.im_neg]; exact ⟨by omega, by omega⟩
  · have : α.re ≠ 0 ∨ α.im ≠ 0 := by
      by_contra h; push Not at h; apply hα; exact Zsqrtd.ext h.1 h.2
    have h1' : ¬ (0 < α.re ∧ 0 ≤ α.im) := h1
    have h2' : ¬ (α.re ≤ 0 ∧ 0 < α.im) := h2
    have h3' : ¬ (α.re < 0 ∧ α.im ≤ 0) := h3
    exact ⟨by dsimp; omega, by dsimp; omega⟩

private lemma normQ1_unit_mul (α : GaussianInt) : ∃ u : GaussianInt, IsUnit u ∧ normQ1 α = α * u := by
  unfold normQ1
  split_ifs
  · exact ⟨1, isUnit_one, by simp⟩
  · exact ⟨⟨0, -1⟩, isUnit_iff_exists_inv.mpr ⟨⟨0, 1⟩, by ext <;> simp⟩, by ext <;> simp⟩
  · exact ⟨-1, isUnit_one.neg, by simp⟩
  · exact ⟨⟨0, 1⟩, isUnit_iff_exists_inv.mpr ⟨⟨0, -1⟩, by ext <;> simp⟩, by ext <;> simp⟩

private lemma normQ1_associated (α : GaussianInt) : Associated α (normQ1 α) := by
  obtain ⟨u, hu, heq⟩ := normQ1_unit_mul α
  exact ⟨hu.unit, by rw [heq, IsUnit.unit_spec]⟩

private lemma normQ1_norm (α : GaussianInt) : (normQ1 α).norm = α.norm := by
  obtain ⟨u, hu, heq⟩ := normQ1_unit_mul α
  have hun : u.norm = 1 := by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hmul : u.norm * v.norm = 1 := by rw [← Zsqrtd.norm_mul, hv, Zsqrtd.norm_one]
    exact Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg u) hmul
  rw [heq, Zsqrtd.norm_mul, hun, mul_one]

private lemma gaussian_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have hmul : u.norm * v.norm = 1 := by rw [← Zsqrtd.norm_mul, hv, Zsqrtd.norm_one]
  rcases u with ⟨ur, ui⟩
  have h1 : (⟨ur, ui⟩ : GaussianInt).norm = 1 := Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg _) hmul
  have hn : ur * ur + ui * ui = 1 := by simpa [Zsqrtd.norm_def] using h1
  have hr1 : -1 ≤ ur := by nlinarith
  have hr2 : ur ≤ 1 := by nlinarith
  have hi1 : -1 ≤ ui := by nlinarith
  have hi2 : ui ≤ 1 := by nlinarith
  interval_cases ur <;> interval_cases ui <;> first
    | (exfalso; omega)
    | (left; ext <;> rfl)
    | (right; left; ext <;> rfl)
    | (right; right; left; ext <;> rfl)
    | (right; right; right; ext <;> rfl)

private lemma eq_of_isQ1_associated {α β : GaussianInt} (hα : isQ1 α) (hβ : isQ1 β)
    (h : Associated α β) : α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases gaussian_unit_cases u.isUnit with hu | hu | hu | hu
  · rw [hu, mul_one]
  · rw [hu, mul_neg, mul_one] at hβ; exfalso; have hβ1 := hβ.1; rw [Zsqrtd.re_neg] at hβ1; have hα1 := hα.1; omega
  · have hre : (α * (u : GaussianInt)).re = -α.im := by rw [hu, Zsqrtd.re_mul]; simp
    have him : (α * (u : GaussianInt)).im = α.re := by rw [hu, Zsqrtd.im_mul]; simp
    have h1 := hre ▸ hβ.1; have h2 := him ▸ hβ.2; exfalso; have := hα.2; omega
  · have hre : (α * (u : GaussianInt)).re = α.im := by rw [hu, Zsqrtd.re_mul]; simp
    have him : (α * (u : GaussianInt)).im = -α.re := by rw [hu, Zsqrtd.im_mul]; simp
    have h1 := hre ▸ hβ.1; have h2 := him ▸ hβ.2; exfalso; have := hα.1; omega

private lemma normQ1_eq_iff_associated {α β : GaussianInt} (hα : α ≠ 0) (hβ : β ≠ 0) :
    normQ1 α = normQ1 β ↔ Associated α β := by
  constructor
  · intro h
    exact (normQ1_associated α).trans (h ▸ (normQ1_associated β).symm)
  · intro h
    exact eq_of_isQ1_associated (normQ1_isQ1 hα) (normQ1_isQ1 hβ)
      ((normQ1_associated α).symm.trans (h.trans (normQ1_associated β)))

private lemma normQ1_eq_self {α : GaussianInt} (h : isQ1 α) : normQ1 α = α := by
  unfold normQ1; exact if_pos h

private def q1Set (m : ℕ) : Finset GaussianInt :=
  (Finset.Icc 1 m ×ˢ Finset.Icc 0 m).image (fun p => (⟨p.1, p.2⟩ : GaussianInt)) |>.filter fun α => α.norm = m

private lemma mem_q1Set {m : ℕ} (hm : 0 < m) (α : GaussianInt) :
    α ∈ q1Set m ↔ isQ1 α ∧ α.norm = m := by
  constructor
  · intro h
    simp only [q1Set, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at h
    obtain ⟨⟨⟨a, b⟩, ⟨⟨ha1, _⟩, ⟨hb0, _⟩⟩, rfl⟩, hn⟩ := h
    exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, hn⟩
  · rintro ⟨⟨hr, hi⟩, hn⟩
    simp only [q1Set, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨α.re.toNat, α.im.toNat⟩, ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, Zsqrtd.ext (by simp; omega) (by simp; omega)⟩, hn⟩
    · have hdef : α.re * α.re + α.im * α.im = m := by simpa [Zsqrtd.norm_def] using hn
      have hle : α.re ≤ α.re * α.re := by nlinarith
      have : α.re ≤ (m : ℤ) := by nlinarith
      omega
    · have hdef : α.re * α.re + α.im * α.im = m := by simpa [Zsqrtd.norm_def] using hn
      have hle : α.im ≤ α.im * α.im := by nlinarith
      have : α.im ≤ (m : ℤ) := by nlinarith
      omega

private lemma rep_eq_card_q1Set (m : ℕ) : rep m = (q1Set m).card := by
  rw [rep, q1Set]
  refine Finset.card_bij (fun p _ => (⟨p.1, p.2⟩ : GaussianInt)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    refine ⟨Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp.1.1, Finset.mem_Icc.mpr hp.1.2⟩, rfl⟩, ?_⟩
    have h2Z : (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = m := by exact_mod_cast hp.2
    simp only [Zsqrtd.norm_def]; linarith
  · intro a _ b _ heq
    have h1 := congrArg Zsqrtd.re heq
    have h2 := congrArg Zsqrtd.im heq
    dsimp only at h1 h2; exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hα
    obtain ⟨⟨p, hp, rfl⟩, hn⟩ := hα
    refine ⟨p, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨hp.1, hp.2⟩, ?_⟩
    simp only [Zsqrtd.norm_def] at hn
    have h2Z : (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = m := by linarith
    exact_mod_cast h2Z

private lemma gaussian_isUnit_of_norm_one {α : GaussianInt} (h : α.norm = 1) : IsUnit α := by
  refine isUnit_iff_exists_inv.mpr ⟨star α, ?_⟩
  rw [← Zsqrtd.norm_eq_mul_conj, h]; rfl

private lemma gaussian_isCoprime_of_norm_coprime {α β : GaussianInt}
    (h : Nat.Coprime α.norm.natAbs β.norm.natAbs) : IsCoprime α β := by
  have hdvd : ∀ δ : GaussianInt, δ ∣ α → δ ∣ β → IsUnit δ := by
    intro δ h1 h2
    have hn1 : δ.norm.natAbs ∣ α.norm.natAbs := by
      obtain ⟨c, rfl⟩ := h1; exact ⟨c.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩
    have hn2 : δ.norm.natAbs ∣ β.norm.natAbs := by
      obtain ⟨c, rfl⟩ := h2; exact ⟨c.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩
    have h1n : δ.norm.natAbs = 1 := Nat.dvd_one.mp (h ▸ Nat.dvd_gcd hn1 hn2)
    have hnn := GaussianInt.norm_nonneg δ
    exact gaussian_isUnit_of_norm_one (by omega)
  have hgu : IsUnit (EuclideanDomain.gcd α β) :=
    hdvd _ (EuclideanDomain.gcd_dvd_left α β) (EuclideanDomain.gcd_dvd_right α β)
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hgu
  refine ⟨EuclideanDomain.gcdA α β * v, EuclideanDomain.gcdB α β * v, ?_⟩
  calc EuclideanDomain.gcdA α β * v * α + EuclideanDomain.gcdB α β * v * β
      = (α * EuclideanDomain.gcdA α β + β * EuclideanDomain.gcdB α β) * v := by ring
    _ = EuclideanDomain.gcd α β * v := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
    _ = 1 := hv

private lemma gaussian_prime_norm_pow {π : GaussianInt} (hπ : Prime π) :
    ∃ p : ℕ, p.Prime ∧ (π.norm.natAbs = p ∨ π.norm.natAbs = p ^ 2) := by
  have hne : π ≠ 0 := hπ.ne_zero
  have hpos := GaussianInt.norm_pos.mpr hne
  have hgt : 1 < π.norm.natAbs := by
    by_contra hle; push Not at hle
    exact hπ.not_isUnit (gaussian_isUnit_of_norm_one (by omega))
  let p := π.norm.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hnn : 0 ≤ π.norm := le_of_lt hpos
  have hd : (p : ℤ) ∣ π.norm := by
    have := Nat.minFac_dvd π.norm.natAbs
    have : (p : ℤ) ∣ (π.norm.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr this
    rwa [Int.natAbs_of_nonneg hnn] at this
  have hpdvd : (p : GaussianInt) ∣ π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj]; obtain ⟨c, hc⟩ := hd; exact ⟨c, by rw [hc]; push_cast; rfl⟩
  have hpi : π ∣ (p : GaussianInt) := by
    -- Use `Prime.dvd_or_dvd` on `p`: if `p` is prime in `GaussianInt`, `p ∣ π` or `p ∣ star π`, so `p ∣ π`, hence `Associated π p`!
    by_cases hpp : Prime (p : GaussianInt)
    · rcases hpp.dvd_or_dvd hpdvd with h | h
      · obtain ⟨c, hc⟩ := h
        have hcu : IsUnit c := (hπ.irreducible.isUnit_or_isUnit hc).resolve_left hpp.not_isUnit
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hcu
        exact ⟨v, by conv_rhs => rw [hc]; rw [mul_assoc, hv, mul_one]⟩
      · obtain ⟨c, hc⟩ := h
        have h' : (p : GaussianInt) ∣ π := ⟨star c, by
          have := congrArg star hc
          simp only [star_star, star_mul, show star (p : GaussianInt) = (p : GaussianInt) by ext <;> simp] at this
          rw [this, mul_comm]⟩
        obtain ⟨c', hc'⟩ := h'
        have hcu : IsUnit c' := (hπ.irreducible.isUnit_or_isUnit hc').resolve_left hpp.not_isUnit
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hcu
        exact ⟨v, by conv_rhs => rw [hc']; rw [mul_assoc, hv, mul_one]⟩
    · -- `p` is not prime in `GaussianInt`, so `p = 2` or `p % 4 = 1`, hence `p = a^2 + b^2`!
      have hp2 : p = 2 ∨ p % 4 = 1 := by
        have := Nat.Prime.eq_two_or_odd hp
        rcases this with hpeq | hodd
        · exact Or.inl hpeq
        · have hne3 : p % 4 ≠ 3 := fun h3 => by
            have : Fact p.Prime := ⟨hp⟩
            exact hpp (GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3)
          exact Or.inr (by omega)
      have hsum : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
        rcases hp2 with hpeq | h1
        · rw [hpeq]; exact ⟨1, 1, by norm_num⟩
        · have : Fact p.Prime := ⟨hp⟩
          exact Nat.Prime.sq_add_sq (by omega)
      obtain ⟨a, b, hab⟩ := hsum
      have hfac : (p : GaussianInt) = ⟨a, b⟩ * ⟨a, -(b : ℤ)⟩ := by
        ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        · have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
          change (p : ℤ) = (a : ℤ) * a + (-1) * b * (-b); linarith
        · change (0 : ℤ) = (a : ℤ) * (-b) + b * a; ring
      have h1_u : ¬ IsUnit (⟨a, b⟩ : GaussianInt) := fun hu => by
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
        have hn : (⟨a, b⟩ : GaussianInt).norm = 1 :=
          Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg _)
            (by rw [← Zsqrtd.norm_mul, hv, Zsqrtd.norm_one])
        simp only [Zsqrtd.norm_def] at hn; zify at hab; nlinarith [hp.two_le]
      have h2_u : ¬ IsUnit (⟨a, -(b : ℤ)⟩ : GaussianInt) := fun hu => by
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
        have hn : (⟨a, -(b : ℤ)⟩ : GaussianInt).norm = 1 :=
          Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg _)
            (by rw [← Zsqrtd.norm_mul, hv, Zsqrtd.norm_one])
        simp only [Zsqrtd.norm_def] at hn; zify at hab; nlinarith [hp.two_le]
      -- π divides a * star a = p? Wait: use (p : GaussianInt) ∣ π * star π and prime σ = ⟨a, b⟩!
      have hσ_norm : (⟨a, b⟩ : GaussianInt).norm = p := by
        simp only [Zsqrtd.norm_def]; zify at hab; linarith
      have hσ_prime : Prime (⟨a, b⟩ : GaussianInt) := by
        refine (UniqueFactorizationMonoid.irreducible_iff_prime).mp ⟨h1_u, fun u v huv => ?_⟩
        have hmul : u.norm.natAbs * v.norm.natAbs = p := by
          have := congrArg (fun x : GaussianInt => x.norm.natAbs) huv
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, hσ_norm] at this
          simpa using this.symm
        rcases hp.eq_one_or_self_of_dvd u.norm.natAbs ⟨v.norm.natAbs, hmul.symm⟩ with hu1 | hup
        · exact Or.inl (gaussian_isUnit_of_norm_one (by have := GaussianInt.norm_nonneg u; omega))
        · have hv1 : v.norm.natAbs = 1 := by rw [hup] at hmul; nlinarith [hp.two_le]
          exact Or.inr (gaussian_isUnit_of_norm_one (by have := GaussianInt.norm_nonneg v; omega))
      have hσb_prime : Prime (⟨a, -(b : ℤ)⟩ : GaussianInt) := by
        have : (⟨a, -(b : ℤ)⟩ : GaussianInt) = star (⟨a, b⟩ : GaussianInt) := by ext <;> simp
        rw [this]
        refine (UniqueFactorizationMonoid.irreducible_iff_prime).mp ⟨by rwa [← this], fun u v huv => ?_⟩
        have hmul : u.norm.natAbs * v.norm.natAbs = p := by
          have := congrArg (fun x : GaussianInt => x.norm.natAbs) huv
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, show (star (⟨a, b⟩ : GaussianInt)).norm = p by simp [← hσ_norm, Zsqrtd.norm_def]] at this
          simpa using this.symm
        rcases hp.eq_one_or_self_of_dvd u.norm.natAbs ⟨v.norm.natAbs, hmul.symm⟩ with hu1 | hup
        · exact Or.inl (gaussian_isUnit_of_norm_one (by have := GaussianInt.norm_nonneg u; omega))
        · have hv1 : v.norm.natAbs = 1 := by rw [hup] at hmul; nlinarith [hp.two_le]
          exact Or.inr (gaussian_isUnit_of_norm_one (by have := GaussianInt.norm_nonneg v; omega))
      have hσd : (⟨a, b⟩ : GaussianInt) ∣ π * star π :=
        dvd_trans ⟨⟨a, -(b : ℤ)⟩, hfac⟩ hpdvd
      rcases hσ_prime.dvd_or_dvd hσd with h | h
      · obtain ⟨c, hc⟩ := h
        have hcu : IsUnit c := (hπ.irreducible.isUnit_or_isUnit hc).resolve_left hσ_prime.not_isUnit
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hcu
        exact dvd_trans ⟨v, by conv_rhs => rw [hc]; rw [mul_assoc, hv, mul_one]⟩ ⟨⟨a, -(b : ℤ)⟩, hfac⟩
      · obtain ⟨c, hc⟩ := h
        have h' : (⟨a, -(b : ℤ)⟩ : GaussianInt) ∣ π := ⟨star c, by
          have := congrArg star hc
          simp only [star_star, star_mul] at this
          rw [this, mul_comm]; congr 1⟩
        obtain ⟨c', hc'⟩ := h'
        have hcu : IsUnit c' := (hπ.irreducible.isUnit_or_isUnit hc').resolve_left hσb_prime.not_isUnit
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hcu
        exact dvd_trans ⟨v, by conv_rhs => rw [hc']; rw [mul_assoc, hv, mul_one]⟩
          ⟨⟨a, b⟩, by rw [hfac, mul_comm]⟩
  obtain ⟨c, hc⟩ := hpi
  have hnorm : π.norm.natAbs * c.norm.natAbs = p ^ 2 := by
    have := congrArg (fun x : GaussianInt => x.norm.natAbs) hc
    rw [Zsqrtd.norm_mul, Int.natAbs_mul, show ((p : GaussianInt).norm).natAbs = p ^ 2 by
      simp only [Zsqrtd.norm_def, sq]; change ((p : ℤ) * p).natAbs = p * p
      rw [← Int.natCast_mul, Int.natAbs_natCast]] at this
    exact this.symm
  obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hp).mp ⟨c.norm.natAbs, hnorm.symm⟩
  refine ⟨p, hp, ?_⟩
  interval_cases k
  · simp at hkeq; omega
  · left; simpa using hkeq
  · right; simpa using hkeq

private lemma rep_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hco : Nat.Coprime m n) :
    rep (m * n) = rep m * rep n := by
  rw [rep_eq_card_q1Set, rep_eq_card_q1Set, rep_eq_card_q1Set, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => normQ1 (p.1 * p.2)) ?_ ?_ ?_
  · rintro ⟨α, β⟩ hp
    rw [Finset.mem_product, mem_q1Set hm, mem_q1Set hn] at hp
    have hα0 : α ≠ 0 := fun h => by rw [h, Zsqrtd.norm_zero] at hp; omega
    have hβ0 : β ≠ 0 := fun h => by rw [h, Zsqrtd.norm_zero] at hp; omega
    rw [mem_q1Set (Nat.mul_pos hm hn)]
    exact ⟨normQ1_isQ1 (mul_ne_zero hα0 hβ0), by rw [normQ1_norm, Zsqrtd.norm_mul, hp.1.2, hp.2.2]; push_cast; rfl⟩
  · rintro ⟨α1, β1⟩ h1 ⟨α2, β2⟩ h2 heq
    rw [Finset.mem_product, mem_q1Set hm, mem_q1Set hn] at h1 h2
    have h10 : α1 * β1 ≠ 0 := mul_ne_zero (fun h => by rw [h, Zsqrtd.norm_zero] at h1; omega)
                                           (fun h => by rw [h, Zsqrtd.norm_zero] at h1; omega)
    have h20 : α2 * β2 ≠ 0 := mul_ne_zero (fun h => by rw [h, Zsqrtd.norm_zero] at h2; omega)
                                           (fun h => by rw [h, Zsqrtd.norm_zero] at h2; omega)
    have hass := (normQ1_eq_iff_associated h10 h20).mp heq
    have hc12 : IsCoprime α1 β2 := gaussian_isCoprime_of_norm_coprime (by rw [h1.1.2, h2.2.2]; simpa using hco)
    have hc21 : IsCoprime α2 β1 := gaussian_isCoprime_of_norm_coprime (by rw [h2.1.2, h1.2.2]; simpa using hco)
    have hd1 : α1 ∣ α2 := hc12.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right α1 β1) hass.dvd)
    have hd2 : α2 ∣ α1 := hc21.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right α2 β2) hass.symm.dvd)
    have hαeq : α1 = α2 := eq_of_isQ1_associated h1.1.1 h2.1.1 (associated_of_dvd_dvd hd1 hd2)
    have hβass : Associated β1 β2 := by
      rw [hαeq] at hass
      obtain ⟨v, hv⟩ := hass
      have hα2ne : α2 ≠ 0 := fun h => by rw [h, Zsqrtd.norm_zero] at h2; omega
      exact ⟨v, mul_left_cancel₀ hα2ne (by rw [← mul_assoc]; exact hv)⟩
    have hβeq : β1 = β2 := eq_of_isQ1_associated h1.2.1 h2.2.1 hβass
    exact Prod.ext hαeq hβeq
  · intro γ hγ
    rw [mem_q1Set (Nat.mul_pos hm hn)] at hγ
    have hγ0 : γ ≠ 0 := fun h => by rw [h, Zsqrtd.norm_zero] at hγ; have := Nat.mul_pos hm hn; omega
    -- Split multiset of prime factors of γ into those dividing m vs n!
    let fs := UniqueFactorizationMonoid.factors γ
    have hprod : Associated fs.prod γ := UniqueFactorizationMonoid.factors_prod hγ0
    have hprime : ∀ π ∈ fs, Prime π := fun π hπ => UniqueFactorizationMonoid.prime_of_factor π hπ
    have hsplit : ∀ (ms : Multiset GaussianInt), (∀ π ∈ ms, Prime π) → ms.prod.norm.natAbs ∣ m * n →
        ∃ α β : GaussianInt, α * β = ms.prod ∧ α.norm.natAbs ∣ m ∧ β.norm.natAbs ∣ n := by
      intro ms
      induction ms using Multiset.induction_on with
      | empty =>
        intro _ _; exact ⟨1, 1, by simp, by simp, by simp⟩
      | cons π s ih =>
        intro hps hdvd
        have hπ : Prime π := hps π (Multiset.mem_cons_self π s)
        have hmul : π.norm.natAbs * s.prod.norm.natAbs ∣ m * n := by
          rwa [Multiset.prod_cons, Zsqrtd.norm_mul, Int.natAbs_mul] at hdvd
        obtain ⟨α, β, hab, hαm, hβn⟩ := ih (fun σ hσ => hps σ (Multiset.mem_cons_of_mem hσ))
          (dvd_trans (dvd_mul_left _ _) hmul)
        have hπd : π.norm.natAbs ∣ m * n := dvd_trans (dvd_mul_right _ _) hmul
        obtain ⟨p, hp, hpow⟩ := gaussian_prime_norm_pow hπ
        have hpmn : p ∣ m * n := by
          rcases hpow with he | he
          · exact he ▸ hπd
          · exact dvd_trans ⟨p, by rw [he, sq]⟩ hπd
        rcases hp.dvd_or_dvd hpmn with hpm | hpn
        · have hco_πn : Nat.Coprime π.norm.natAbs n := by
            have hpn_not : ¬ p ∣ n := fun h => hp.not_dvd_one (hco ▸ Nat.dvd_gcd hpm h)
            have hcp : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hpn_not
            rcases hpow with he | he
            · exact he ▸ hcp
            · rw [he]; exact hcp.pow_left 2
          have hαπm : (π * α).norm.natAbs ∣ m := by
            rw [Zsqrtd.norm_mul, Int.natAbs_mul]
            have hcβ : Nat.Coprime (π.norm.natAbs * α.norm.natAbs) n :=
              hco_πn.mul_left (hco.coprime_dvd_left hαm)
            exact hcβ.dvd_of_dvd_mul_right (by
              rw [← hab, Zsqrtd.norm_mul, Int.natAbs_mul] at hmul
              have hre : (π.norm.natAbs * α.norm.natAbs) * β.norm.natAbs ∣ m * n := by convert hmul using 1; ring
              exact dvd_trans (dvd_mul_right _ _) hre)
          exact ⟨π * α, β, by rw [mul_assoc, hab, Multiset.prod_cons], hαπm, hβn⟩
        · have hco_πm : Nat.Coprime π.norm.natAbs m := by
            have hpm_not : ¬ p ∣ m := fun h => hp.not_dvd_one (hco ▸ Nat.dvd_gcd h hpn)
            have hcp : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm_not
            rcases hpow with he | he
            · exact he ▸ hcp
            · rw [he]; exact hcp.pow_left 2
          have hβπn : (π * β).norm.natAbs ∣ n := by
            rw [Zsqrtd.norm_mul, Int.natAbs_mul]
            have hcα : Nat.Coprime (π.norm.natAbs * β.norm.natAbs) m :=
              hco_πm.mul_left (hco.symm.coprime_dvd_left hβn)
            exact hcα.dvd_of_dvd_mul_right (by
              rw [← hab, Zsqrtd.norm_mul, Int.natAbs_mul] at hmul
              have : (π.norm.natAbs * β.norm.natAbs) * α.norm.natAbs ∣ n * m := by
                rw [mul_comm n m]; convert hmul using 1; ring
              exact dvd_trans (dvd_mul_right _ _) this)
          exact ⟨α, π * β, by rw [Multiset.prod_cons, ← hab]; ring, hαm, hβπn⟩
    have hfs_norm : fs.prod.norm.natAbs = m * n := by
      obtain ⟨u, hu⟩ := hprod
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp u.isUnit
      have hun : (u : GaussianInt).norm = 1 :=
        Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg _)
          (by rw [← Zsqrtd.norm_mul, hv, Zsqrtd.norm_one])
      have := congrArg (fun x : GaussianInt => x.norm) hu
      rw [Zsqrtd.norm_mul, hun, mul_one, hγ.2] at this
      have : fs.prod.norm = (m * n : ℕ) := this
      rw [this]; exact Int.natAbs_natCast _
    obtain ⟨α, β, hab, hαm, hβn⟩ := hsplit fs hprime (hfs_norm ▸ dvd_rfl)
    have hmul_ab : α.norm.natAbs * β.norm.natAbs = m * n := by
      have := congrArg (fun x : GaussianInt => x.norm.natAbs) hab
      rw [Zsqrtd.norm_mul, Int.natAbs_mul, hfs_norm] at this; exact this
    have hαeq : α.norm.natAbs = m :=
      Nat.dvd_antisymm hαm ((hco.coprime_dvd_right hβn).dvd_of_dvd_mul_right (by rw [hmul_ab, mul_comm]; exact dvd_mul_left _ _))
    have hβeq : β.norm.natAbs = n := by
      have : m * β.norm.natAbs = m * n := by rwa [hαeq] at hmul_ab
      exact Nat.eq_of_mul_eq_mul_left hm this
    have hα0 : α ≠ 0 := fun h => by rw [h, Zsqrtd.norm_zero] at hαeq; simp at hαeq; omega
    have hβ0 : β ≠ 0 := fun h => by rw [h, Zsqrtd.norm_zero] at hβeq; simp at hβeq; omega
    have hαn : (normQ1 α).norm = m := by
      rw [normQ1_norm]; have := GaussianInt.norm_nonneg α; omega
    have hβn : (normQ1 β).norm = n := by
      rw [normQ1_norm]; have := GaussianInt.norm_nonneg β; omega
    refine ⟨(normQ1 α, normQ1 β), Finset.mem_product.mpr ⟨(mem_q1Set hm _).mpr ⟨normQ1_isQ1 hα0, hαn⟩,
      (mem_q1Set hn _).mpr ⟨normQ1_isQ1 hβ0, hβn⟩⟩, ?_⟩
    have hass : Associated (normQ1 α * normQ1 β) γ :=
      (Associated.mul_mul (normQ1_associated α).symm (normQ1_associated β).symm).trans (hab ▸ hprod)
    rw [← normQ1_eq_self hγ.1]
    exact (normQ1_eq_iff_associated
      (mul_ne_zero (fun h => by dsimp only at h; rw [h, Zsqrtd.norm_zero] at hαn; omega)
                   (fun h => by dsimp only at h; rw [h, Zsqrtd.norm_zero] at hβn; omega)) hγ0).mpr hass

private lemma rep_prime_pow_mod4_eq_3 {p a : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    rep (p ^ a) = if Even a then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpp : Prime (p : GaussianInt) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
  rw [rep_eq_card_q1Set]
  induction a using Nat.strong_induction_on with
  | h a ih =>
    match a with
    | 0 =>
      have : q1Set (p ^ 0) = {1} := by
        ext α; simp only [pow_zero, Finset.mem_singleton]
        rw [mem_q1Set (by norm_num)]
        constructor
        · rintro ⟨hq, hn⟩
          exact eq_of_isQ1_associated hq ⟨by norm_num, by norm_num⟩
            (associated_one_iff_isUnit.mpr (gaussian_isUnit_of_norm_one hn))
        · rintro rfl; exact ⟨⟨by norm_num, by norm_num⟩, Zsqrtd.norm_one⟩
      rw [this]; simp
    | 1 =>
      have : q1Set (p ^ 1) = ∅ := by
        ext α; simp only [pow_one, Finset.notMem_empty, iff_false]
        rw [mem_q1Set hp.pos]; rintro ⟨_, hn⟩
        have hd : (p : GaussianInt) ∣ α * star α := by rw [← Zsqrtd.norm_eq_mul_conj, hn]; exact ⟨1, by push_cast; ring⟩
        have hpa : (p : GaussianInt) ∣ α := by
          rcases hpp.dvd_or_dvd hd with h | h
          · exact h
          · obtain ⟨c, hc⟩ := h
            exact ⟨star c, by
              have := congrArg star hc
              simp only [star_star, star_mul, show star (p : GaussianInt) = (p : GaussianInt) by ext <;> simp] at this
              rw [this, mul_comm]⟩
        obtain ⟨c, rfl⟩ := hpa
        rw [Zsqrtd.norm_mul, show (p : GaussianInt).norm = (p : ℤ) ^ 2 by simp [Zsqrtd.norm_def, sq]] at hn
        have hc_nn := GaussianInt.norm_nonneg c
        have : p * p ≤ p := by
          by_cases hc0 : c.norm = 0
          · rw [hc0, mul_zero] at hn; omega
          · have hc1 : 1 ≤ c.norm := by omega
            have hppZ : (p : ℤ) * (p : ℤ) ≤ (p : ℤ) := by nlinarith
            have : p * p ≤ p := by exact_mod_cast hppZ
            nlinarith [hp.two_le]
        nlinarith [hp.two_le]
      rw [this]; simp
    | k + 2 =>
      have hev : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
      rw [if_congr hev rfl rfl, ← ih k (by omega)]
      refine Finset.card_bij (fun α _ => α / (p : GaussianInt)) ?_ ?_ ?_
      · intro α hα
        rw [mem_q1Set (pow_pos hp.pos _)] at hα
        have hd : (p : GaussianInt) ∣ α * star α := by
          rw [← Zsqrtd.norm_eq_mul_conj, hα.2]
          exact ⟨(p : GaussianInt) ^ (k + 1), by push_cast; rw [pow_succ']⟩
        have hpa : (p : GaussianInt) ∣ α := by
          rcases hpp.dvd_or_dvd hd with h | h
          · exact h
          · obtain ⟨c, hc⟩ := h
            exact ⟨star c, by
              have := congrArg star hc
              simp only [star_star, star_mul, show star (p : GaussianInt) = (p : GaussianInt) by ext <;> simp] at this
              rw [this, mul_comm]⟩
        obtain ⟨c, hc⟩ := hpa
        have hdiv : α / (p : GaussianInt) = c := by rw [hc, mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero)]
        rw [hdiv, mem_q1Set (pow_pos hp.pos _)]
        have hp_re : (p : GaussianInt).re = p := rfl
        have hp_im : (p : GaussianInt).im = 0 := rfl
        have hre : α.re = p * c.re := by rw [hc]; simp [hp_re, hp_im]
        have him : α.im = p * c.im := by rw [hc]; simp [hp_re, hp_im]
        have hnc : c.norm = (p ^ k : ℕ) := by
          rw [hc, Zsqrtd.norm_mul, show (p : GaussianInt).norm = (p : ℤ) ^ 2 by simp [Zsqrtd.norm_def, sq]] at hα
          have : (p : ℤ) ^ 2 * c.norm = (p : ℤ) ^ 2 * (p : ℤ) ^ k := by
            calc _ = ((p ^ (k + 2) : ℕ) : ℤ) := hα.2
              _ = _ := by push_cast; rw [pow_add]; ring
          exact_mod_cast mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)) this
        have hp_posZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
        exact ⟨⟨by nlinarith [hα.1.1], by nlinarith [hα.1.2]⟩, hnc⟩
      · intro a ha b hb heq
        rw [mem_q1Set (pow_pos hp.pos _)] at ha hb
        have hdiv : ∀ α ∈ q1Set (p ^ (k + 2)), (p : GaussianInt) ∣ α := by
          intro α hα; rw [mem_q1Set (pow_pos hp.pos _)] at hα
          have hd : (p : GaussianInt) ∣ α * star α := by
            rw [← Zsqrtd.norm_eq_mul_conj, hα.2]
            exact ⟨(p : GaussianInt) ^ (k + 1), by push_cast; rw [pow_succ']⟩
          rcases hpp.dvd_or_dvd hd with h | h
          · exact h
          · obtain ⟨c, hc⟩ := h
            exact ⟨star c, by
              have := congrArg star hc
              simp only [star_star, star_mul, show star (p : GaussianInt) = (p : GaussianInt) by ext <;> simp] at this
              rw [this, mul_comm]⟩
        obtain ⟨ca, hca⟩ := hdiv a ((mem_q1Set (pow_pos hp.pos _) a).mpr ha)
        obtain ⟨cb, hcb⟩ := hdiv b ((mem_q1Set (pow_pos hp.pos _) b).mpr hb)
        rw [hca, hcb, mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero),
          mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero)] at heq
        rw [hca, hcb, heq]
      · intro c hc
        rw [mem_q1Set (pow_pos hp.pos _)] at hc
        refine ⟨(p : GaussianInt) * c, ?_, mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero)⟩
        rw [mem_q1Set (pow_pos hp.pos _)]
        refine ⟨⟨by simp; exact mul_pos (by exact_mod_cast hp.pos) hc.1.1,
                 by simp; exact mul_nonneg (by exact_mod_cast hp.pos.le) hc.1.2⟩, ?_⟩
        rw [Zsqrtd.norm_mul, show (p : GaussianInt).norm = (p : ℤ) ^ 2 by simp [Zsqrtd.norm_def, sq], hc.2]
        push_cast; rw [pow_add]; ring

private lemma rep_prime_pow_mod4_eq_1 {p a : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    rep (p ^ a) = a + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
  let π : GaussianInt := ⟨x, y⟩
  have hπn : π.norm = p := by simp only [π, Zsqrtd.norm_def]; zify at hxy; linarith
  have hsπn : (star π).norm = p := by simp [Zsqrtd.norm_def, ← hπn, π]
  have hπp : Prime π := by
    refine (UniqueFactorizationMonoid.irreducible_iff_prime).mp ⟨?_, fun u v huv => ?_⟩
    · intro hu
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      have hn : π.norm = 1 := Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg π)
        (by rw [← Zsqrtd.norm_mul, hv, Zsqrtd.norm_one])
      exact hp.ne_one (by exact_mod_cast hπn.symm.trans hn)
    · have hmul : u.norm.natAbs * v.norm.natAbs = p := by
        have := congrArg (fun z : GaussianInt => z.norm.natAbs) huv
        rw [Zsqrtd.norm_mul, Int.natAbs_mul, hπn, Int.natAbs_natCast] at this; exact this.symm
      rcases hp.eq_one_or_self_of_dvd u.norm.natAbs ⟨v.norm.natAbs, hmul.symm⟩ with hu1 | hup
      · exact Or.inl (gaussian_isUnit_of_norm_one (by have := GaussianInt.norm_nonneg u; omega))
      · have hv1 : v.norm.natAbs = 1 := by rw [hup] at hmul; nlinarith [hp.two_le]
        exact Or.inr (gaussian_isUnit_of_norm_one (by have := GaussianInt.norm_nonneg v; omega))
  have hsπp : Prime (star π) := by
    refine (UniqueFactorizationMonoid.irreducible_iff_prime).mp ⟨?_, fun u v huv => ?_⟩
    · intro hu
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      have hn : (star π).norm = 1 := Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg _)
        (by rw [← Zsqrtd.norm_mul, hv, Zsqrtd.norm_one])
      exact hp.ne_one (by exact_mod_cast hsπn.symm.trans hn)
    · have hmul : u.norm.natAbs * v.norm.natAbs = p := by
        have := congrArg (fun z : GaussianInt => z.norm.natAbs) huv
        rw [Zsqrtd.norm_mul, Int.natAbs_mul, hsπn, Int.natAbs_natCast] at this; exact this.symm
      rcases hp.eq_one_or_self_of_dvd u.norm.natAbs ⟨v.norm.natAbs, hmul.symm⟩ with hu1 | hup
      · exact Or.inl (gaussian_isUnit_of_norm_one (by have := GaussianInt.norm_nonneg u; omega))
      · have hv1 : v.norm.natAbs = 1 := by rw [hup] at hmul; nlinarith [hp.two_le]
        exact Or.inr (gaussian_isUnit_of_norm_one (by have := GaussianInt.norm_nonneg v; omega))
  have hx_pos : 0 < x := by
    by_contra h0; push Not at h0; have : x = 0 := by omega
    subst this; simp at hxy
    have : y * y = p := by simpa [sq] using hxy
    exact hp.not_isSquare ⟨y, this.symm⟩
  have hy_pos : 0 < y := by
    by_contra h0; push Not at h0; have : y = 0 := by omega
    subst this; simp at hxy
    have : x * x = p := by simpa [sq] using hxy
    exact hp.not_isSquare ⟨x, this.symm⟩
  have hnot_dvd : ¬ π ∣ star π := by
    rintro ⟨u, hu⟩
    have hun : u.norm = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, hπn, hsπn] at this
      exact mul_left_cancel₀ (a := (p : ℤ)) (by exact_mod_cast hp.ne_zero) (by linarith)
    rcases gaussian_unit_cases (gaussian_isUnit_of_norm_one hun) with rfl | rfl | rfl | rfl
    · have := congrArg Zsqrtd.im hu; simp [π] at this; omega
    · have := congrArg Zsqrtd.re hu; simp [π] at this; omega
    · have h1 := congrArg Zsqrtd.re hu; have h2 := congrArg Zsqrtd.im hu
      simp [π] at h1 h2; have : x = y := by omega
      subst this; have h2x : p = 2 * x ^ 2 := by linarith
      rcases Nat.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have h8 : p = 8 * t ^ 2 := by rw [h2x]; ring
        omega
      · have h8 : p = 8 * (t ^ 2 + t) + 2 := by rw [h2x]; ring
        omega
    · have hre := congrArg Zsqrtd.re hu
      simp [π] at hre; have : x = y := by omega
      subst this; have h2x : p = 2 * x ^ 2 := by linarith
      rcases Nat.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have h8 : p = 8 * t ^ 2 := by rw [h2x]; ring
        omega
      · have h8 : p = 8 * (t ^ 2 + t) + 2 := by rw [h2x]; ring
        omega
  rw [rep_eq_card_q1Set, ← Finset.card_range (a + 1)]
  symm
  refine Finset.card_bij (fun j _ => normQ1 (π ^ j * star π ^ (a - j))) ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj
    rw [mem_q1Set (pow_pos hp.pos _)]
    have hne : π ^ j * star π ^ (a - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπp.ne_zero) (pow_ne_zero _ hsπp.ne_zero)
    refine ⟨normQ1_isQ1 hne, ?_⟩
    rw [normQ1_norm, Zsqrtd.norm_mul, znorm_pow, znorm_pow, hπn, hsπn, ← pow_add,
      show j + (a - j) = a by omega]; push_cast; rfl
  · intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_range] at hj1 hj2
    have h10 : π ^ j1 * star π ^ (a - j1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπp.ne_zero) (pow_ne_zero _ hsπp.ne_zero)
    have h20 : π ^ j2 * star π ^ (a - j2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπp.ne_zero) (pow_ne_zero _ hsπp.ne_zero)
    have hass := (normQ1_eq_iff_associated h10 h20).mp heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : π ^ j2 ∣ π ^ j1 * star π ^ (a - j1) := dvd_trans (dvd_mul_right _ _) hass.symm.dvd
      rw [show j2 = j1 + (j2 - j1) by omega, pow_add] at hd
      have hd' : π ^ (j2 - j1) ∣ star π ^ (a - j1) :=
        (mul_dvd_mul_iff_left (pow_ne_zero j1 hπp.ne_zero)).mp hd
      exact hnot_dvd (hπp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self π (by omega)) hd'))
    · have hd : π ^ j1 ∣ π ^ j2 * star π ^ (a - j2) := dvd_trans (dvd_mul_right _ _) hass.dvd
      rw [show j1 = j2 + (j1 - j2) by omega, pow_add] at hd
      have hd' : π ^ (j1 - j2) ∣ star π ^ (a - j2) :=
        (mul_dvd_mul_iff_left (pow_ne_zero j2 hπp.ne_zero)).mp hd
      exact hnot_dvd (hπp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self π (by omega)) hd'))
  · intro γ hγ
    rw [mem_q1Set (pow_pos hp.pos _)] at hγ
    have hass_gen : ∀ (k : ℕ) (z : GaussianInt), z.norm = (p ^ k : ℕ) →
        ∃ j ≤ k, Associated z (π ^ j * star π ^ (k - j)) := by
      intro k; induction k with
      | zero =>
        intro z hz; exact ⟨0, le_rfl, by
          simp only [pow_zero, Nat.sub_self, mul_one]
          exact associated_one_iff_isUnit.mpr (gaussian_isUnit_of_norm_one (by simpa using hz))⟩
      | succ k ih =>
        intro z hz
        have hpd : π ∣ z * star z := by
          rw [← Zsqrtd.norm_eq_mul_conj, hz]
          refine dvd_trans ⟨star π, by rw [← Zsqrtd.norm_eq_mul_conj, hπn]⟩ ?_
          exact ⟨(p : GaussianInt) ^ k, by push_cast; rw [pow_succ']⟩
        rcases hπp.dvd_or_dvd hpd with h | h
        · obtain ⟨w, hw⟩ := h
          have hwn : w.norm = (p ^ k : ℕ) := by
            rw [hw, Zsqrtd.norm_mul, hπn] at hz
            exact mul_left_cancel₀ (a := (p : ℤ)) (by exact_mod_cast hp.ne_zero) (by push_cast [pow_succ'] at hz ⊢; linarith)
          obtain ⟨j, hj, hwa⟩ := ih w hwn
          refine ⟨j + 1, by omega, ?_⟩
          rw [hw, show k + 1 - (j + 1) = k - j by omega, pow_succ', mul_assoc]
          exact Associated.mul_left π hwa
        · obtain ⟨w', hw'⟩ := h
          have hw : z = star π * star w' := by
            have := congrArg star hw'; simp only [star_star, star_mul] at this; rw [this, mul_comm]
          have hwn : (star w').norm = (p ^ k : ℕ) := by
            rw [hw, Zsqrtd.norm_mul, hsπn] at hz
            exact mul_left_cancel₀ (a := (p : ℤ)) (by exact_mod_cast hp.ne_zero) (by push_cast [pow_succ'] at hz ⊢; linarith)
          obtain ⟨j, hj, hwa⟩ := ih (star w') hwn
          refine ⟨j, by omega, ?_⟩
          rw [hw, show k + 1 - j = (k - j) + 1 by omega, pow_succ',
            show π ^ j * (star π * star π ^ (k - j)) = star π * (π ^ j * star π ^ (k - j)) by ring]
          exact Associated.mul_left (star π) hwa
    obtain ⟨j, hj, hja⟩ := hass_gen a γ hγ.2
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    exact eq_of_isQ1_associated
      (normQ1_isQ1 (mul_ne_zero (pow_ne_zero _ hπp.ne_zero) (pow_ne_zero _ hsπp.ne_zero)))
      hγ.1 ((normQ1_associated _).symm.trans hja.symm)

private lemma rep_eq_sigma_mod4 (m : ℕ) (hm : m % 2 = 1) :
    (rep m : ZMod 4) = ((ArithmeticFunction.sigma 1 m : ℕ) : ZMod 4) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have hr : rep 1 = 1 := by
        rw [rep_eq_card_q1Set]
        have : q1Set 1 = {1} := by
          ext α; rw [mem_q1Set (by norm_num), Finset.mem_singleton]
          constructor
          · rintro ⟨hq, hn⟩
            exact eq_of_isQ1_associated hq ⟨by norm_num, by norm_num⟩
              (associated_one_iff_isUnit.mpr (gaussian_isUnit_of_norm_one hn))
          · rintro rfl; exact ⟨⟨by norm_num, by norm_num⟩, Zsqrtd.norm_one⟩
        rw [this]; simp
      simp [hr]
    · have hm_pos : 0 < m := by omega
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hp_odd : p % 2 = 1 := by
        have := Nat.minFac_dvd m
        by_contra h0; have : 2 ∣ p := by omega
        have : 2 ∣ m := dvd_trans this (Nat.minFac_dvd m); omega
      let a := m.factorization p
      have ha : 0 < a := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd m)
      let m' := m / p ^ a
      have hfac : p ^ a * m' = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hm'_pos : 0 < m' := by
        by_contra h0
        have hm'0 : m' = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm'0, mul_zero] at hfac
        exact hm_pos.ne' hfac.symm
      have hco : Nat.Coprime (p ^ a) m' :=
        Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega)))
      have hm'_odd : m' % 2 = 1 := by
        have : m' ∣ m := ⟨p ^ a, by rw [mul_comm]; exact hfac.symm⟩
        by_contra h0; have : 2 ∣ m' := by omega
        have : 2 ∣ m := dvd_trans this ‹m' ∣ m›; omega
      have hm'_lt : m' < m := by
        have hpa : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      rw [← hfac, rep_mul_coprime (pow_pos hp.pos _) hm'_pos hco, Nat.cast_mul,
        show ArithmeticFunction.sigma 1 (p ^ a * m') =
          ArithmeticFunction.sigma 1 (p ^ a) * ArithmeticFunction.sigma 1 m' from
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hco,
        Nat.cast_mul, ih m' hm'_lt hm'_odd]
      congr 1
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.cast_sum]
      rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp1 | hp3
      · rw [rep_prime_pow_mod4_eq_1 hp hp1]
        have hpz : ((p : ℕ) : ZMod 4) = 1 := by
          rw [← ZMod.natCast_mod p 4, hp1]; rfl
        simp [hpz]
      · rw [rep_prime_pow_mod4_eq_3 hp hp3]
        have hpz : ((p : ℕ) : ZMod 4) = -1 := by
          rw [← ZMod.natCast_mod p 4, hp3]; decide
        have hsum : ∑ i ∈ Finset.range (a + 1), ((-1 : ZMod 4) ^ i) = if Even a then 1 else 0 := by
          induction a with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ, ihk]
            by_cases hk : Even k
            · rw [if_pos hk, if_neg (by simpa [Nat.even_add] using hk),
                Odd.neg_one_pow (Even.add_one hk)]
              ring
            · rw [if_neg hk, if_pos (by simpa [Nat.even_add] using hk),
                Even.neg_one_pow (by simpa [Nat.even_add] using hk)]
              ring
        simp_rw [Nat.cast_pow, hpz]
        rw [hsum]; split_ifs <;> simp

/-! ### Part 6: Bijection `rep (8n + 1) = (tvRep n).card` and main theorem -/

private lemma sq_add_sq_8n1_par {n a b : ℕ} (hsq : a ^ 2 + b ^ 2 = 8 * n + 1) :
    (a % 2 = 1 ∧ b % 4 = 0) ∨ (b % 2 = 1 ∧ a % 4 = 0) := by
  have hodd_sq : ∀ x : ℕ, x % 2 = 1 → x ^ 2 % 8 = 1 := by
    intro x hx
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    have he : Even (t * (t + 1)) := by simpa [mul_comm] using Nat.even_mul_pred_self (t + 1)
    rw [Nat.even_iff] at he
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    omega
  have hev_sq : ∀ x : ℕ, x % 2 = 0 → x % 4 ≠ 0 → x ^ 2 % 8 = 4 := by
    intro x hx h4
    obtain ⟨t, rfl⟩ : ∃ t, x = 4 * t + 2 := ⟨x / 4, by omega⟩
    have : (4 * t + 2) ^ 2 = 8 * (2 * t ^ 2 + 2 * t) + 4 := by ring
    omega
  have hev_sq0 : ∀ x : ℕ, x % 4 = 0 → x ^ 2 % 8 = 0 := by
    intro x h4
    obtain ⟨t, rfl⟩ : ∃ t, x = 4 * t := ⟨x / 4, by omega⟩
    have : (4 * t) ^ 2 = 8 * (2 * t ^ 2) := by ring
    omega
  by_cases ha : a % 2 = 1
  · left; refine ⟨ha, ?_⟩
    by_contra hb4
    by_cases hb : b % 2 = 1
    · have := hodd_sq a ha; have := hodd_sq b hb; omega
    · have := hodd_sq a ha; have := hev_sq b (by omega) hb4; omega
  · right
    by_cases hb : b % 2 = 1
    · refine ⟨hb, ?_⟩
      by_contra ha4
      have := hodd_sq b hb; have := hev_sq a (by omega) ha4; omega
    · exfalso
      have ha4 : a ^ 2 % 4 = 0 := by
        obtain ⟨t, rfl⟩ : ∃ t, a = 2 * t := ⟨a / 2, by omega⟩
        have h4 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        omega
      have hb4 : b ^ 2 % 4 = 0 := by
        obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t := ⟨b / 2, by omega⟩
        have h4 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        omega
      omega

private lemma tri_mul_eight (u v : ℕ) :
    (2 * u + 1) ^ 2 + (4 * v) ^ 2 = 8 * (u * (u + 1) / 2 + 2 * v ^ 2) + 1 := by
  have he : Even (u * (u + 1)) := by simpa [mul_comm] using Nat.even_mul_pred_self (u + 1)
  rw [Nat.even_iff] at he
  have h2 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by omega
  nlinarith

private lemma rep_8n1_eq_tvRep (n : ℕ) : rep (8 * n + 1) = (tvRep n).card := by
  rw [rep, tvRep]
  refine Finset.card_bij
    (fun p _ => if p.1 % 2 = 1 then (p.1 / 2, (p.2 / 4 : ℕ) |> Int.ofNat) else (p.2 / 2, -((p.1 / 4 : ℕ) : ℤ)))
    ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨ha1, _⟩, ⟨hb0, _⟩⟩, hsq⟩ := hp
    rcases sq_add_sq_8n1_par hsq with ⟨ha_odd, hb4⟩ | ⟨hb_odd, ha4⟩
    · simp only [ha_odd, ↓reduceIte, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      have ha_eq : 2 * (a / 2) + 1 = a := by omega
      have hb_eq : 4 * (b / 4) = b := by omega
      have htri : (a / 2) * (a / 2 + 1) / 2 + 2 * (b / 4) ^ 2 = n := by
        have ht := tri_mul_eight (a / 2) (b / 4)
        rw [ha_eq, hb_eq, hsq] at ht; omega
      have hu_le : a / 2 < n + 1 := by nlinarith [Nat.div_mul_le_self a 2, hsq]
      have hv_le : b / 4 ≤ n := by nlinarith [Nat.div_mul_le_self b 4, hsq]
      have hna : (Int.ofNat (b / 4)).natAbs = b / 4 := Int.natAbs_natCast _
      refine ⟨⟨hu_le, by change -(n : ℤ) ≤ (b / 4 : ℕ); omega, by change ((b / 4 : ℕ) : ℤ) ≤ n; omega⟩, ?_⟩
      rw [hna]; exact htri
    · simp only [show ¬ a % 2 = 1 by omega, ↓reduceIte, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      have hb_eq : 2 * (b / 2) + 1 = b := by omega
      have ha_eq : 4 * (a / 4) = a := by omega
      have htri : (b / 2) * (b / 2 + 1) / 2 + 2 * (a / 4) ^ 2 = n := by
        have ht := tri_mul_eight (b / 2) (a / 4)
        rw [hb_eq, ha_eq] at ht; omega
      have hu_le : b / 2 < n + 1 := by nlinarith [Nat.div_mul_le_self b 2, hsq]
      have hv_le : a / 4 ≤ n := by nlinarith [Nat.div_mul_le_self a 4, hsq]
      have hna : (-((a / 4 : ℕ) : ℤ)).natAbs = a / 4 := by rw [Int.natAbs_neg, Int.natAbs_natCast]
      refine ⟨⟨hu_le, by change -(n : ℤ) ≤ -((a / 4 : ℕ) : ℤ); omega, by change -((a / 4 : ℕ) : ℤ) ≤ n; omega⟩, ?_⟩
      rw [hna]; exact htri
  · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    rcases sq_add_sq_8n1_par h1.2 with ⟨ho1, h4b1⟩ | ⟨ho1, h4a1⟩ <;>
    rcases sq_add_sq_8n1_par h2.2 with ⟨ho2, h4b2⟩ | ⟨ho2, h4a2⟩
    · simp only [ho1, ho2, ↓reduceIte, Prod.mk.injEq] at heq
      have h2' : b1 / 4 = b2 / 4 := Int.ofNat.inj heq.2
      exact Prod.ext (by omega) (by omega)
    · simp only [ho1, show ¬ a2 % 2 = 1 by omega, ↓reduceIte, Prod.mk.injEq] at heq
      have h2' : ((b1 / 4 : ℕ) : ℤ) = -((a2 / 4 : ℕ) : ℤ) := heq.2
      have h0 : b1 / 4 = 0 ∧ a2 / 4 = 0 := by omega
      omega
    · simp only [show ¬ a1 % 2 = 1 by omega, ho2, ↓reduceIte, Prod.mk.injEq] at heq
      have h2' : -((a1 / 4 : ℕ) : ℤ) = ((b2 / 4 : ℕ) : ℤ) := heq.2
      have h0 : a1 / 4 = 0 ∧ b2 / 4 = 0 := by omega
      omega
    · simp only [show ¬ a1 % 2 = 1 by omega, show ¬ a2 % 2 = 1 by omega, ↓reduceIte, Prod.mk.injEq] at heq
      have h2' : -((a1 / 4 : ℕ) : ℤ) = -((a2 / 4 : ℕ) : ℤ) := heq.2
      have h1' : a1 / 4 = a2 / 4 := by omega
      exact Prod.ext (by omega) (by omega)
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    by_cases hv : 0 ≤ v
    · refine ⟨(2 * u + 1, 4 * v.toNat), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hna : v.natAbs = v.toNat := by omega
        have hsq : (2 * u + 1) ^ 2 + (4 * v.toNat) ^ 2 = 8 * n + 1 := by
          rw [tri_mul_eight, ← hna, hp.2]
        exact ⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, hsq⟩
      · simp only [show (2 * u + 1) % 2 = 1 by omega, ↓reduceIte]
        exact Prod.ext (by omega) (by change ((4 * v.toNat / 4 : ℕ) : ℤ) = v; rw [Nat.mul_div_cancel_left _ (by norm_num)]; omega)
    · refine ⟨(4 * v.natAbs, 2 * u + 1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hsq : (4 * v.natAbs) ^ 2 + (2 * u + 1) ^ 2 = 8 * n + 1 := by
          rw [add_comm, tri_mul_eight, hp.2]
        exact ⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, hsq⟩
      · simp only [show ¬ (4 * v.natAbs) % 2 = 1 by omega, ↓reduceIte]
        exact Prod.ext (by omega) (by change -((4 * v.natAbs / 4 : ℕ) : ℤ) = v; omega)

private lemma cong_all (n : ℕ) :
    (((ArithmeticFunction.sigma 1 (8 * n + 1) : ℕ) : ZMod 4) = (a001935 n : ZMod 4)) := by
  rw [a001935_eq_psi_phi_mod4 n, PowerSeries.coeff_map,
    ← rep_eq_sigma_mod4 (8 * n + 1) (by omega), rep_8n1_eq_tvRep n]
  have hmod := coeff_psi_phi_eq_tvRep n
  have := (ZMod.intCast_eq_intCast_iff _ _ 4).mpr hmod.symm
  simpa using this

private lemma vanish_mod9 (n : ℕ) :
    (a001935 (9 * n + 4) : ZMod 4) = 0 ∧ (a001935 (9 * n + 7) : ZMod 4) = 0 := by
  constructor
  · rw [← cong_all (9 * n + 4), show 8 * (9 * n + 4) + 1 = 3 * (24 * n + 11) by ring]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega))]
    have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
    rw [hs3, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul]
  · rw [← cong_all (9 * n + 7), show 8 * (9 * n + 7) + 1 = 3 * (24 * n + 19) by ring]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega))]
    have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
    rw [hs3, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul]

end OMA.P_mo_59192_c2

theorem OMA.solution : type_of% @OMA.S_mo_59192_c2.main :=
  ⟨OMA.P_mo_59192_c2.cong_all, OMA.P_mo_59192_c2.vanish_mod9⟩
