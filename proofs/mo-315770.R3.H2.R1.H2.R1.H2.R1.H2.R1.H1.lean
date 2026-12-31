import OMAReductions.R_mo_315770_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @vavo
-- Adapted from @para1lel (#376842), proofs/mo-315770.R3.H2.R1.H2.R1.H1.lean

/-!
For 601 ≤ m ≤ 1200 the largest strict upper bound for p in the table is 120959.
The table is indexed by m - 601. Zero entries are skipped only for prime powers.
Strategy:
1. Assuming `p * r + 1 ∣ L_eff(m, r)` for every divisor `r ∣ m` (with `L_eff m m = L_1 m`),
   for any prime `ℓ`, picking `r₀ ∣ m` maximizing `v_ℓ(p * r + 1)` gives
   `v_ℓ(p * r + 1) ≤ min(v_ℓ(L_eff m r), v_ℓ(|r - r₀|))` for `r ≠ r₀` (since `gcd(p, p * r + 1) = 1`).
   Hence `∏_{r ∣ m} (p * r + 1) ∣ B(m) := lcm_{r₀ ∣ m} (L_eff(m, r₀) * ∏_{r ≠ r₀} gcd(L_eff(m, r), |r - r₀|))`.
2. Thus `p ^ |m.divisors| * ∏_{r ∣ m} r ≤ B(m)`, bounding `p < pBounds[m-601] ≤ 120959`.
3. Since `¬ IsPrimePow m`, `m` has an odd prime factor so `3 ≤ p`.
4. A kernel-checked `decide +kernel` over all non-prime-power `601 ≤ m ≤ 1200` and `3 ≤ p < pBounds[m-601]`
   verifies both the upper bound `pBounds[m-601]` and that no pair `(m, p)` satisfies all divisibilities.
-/

namespace OMA.P_mo_315770_window

private def L1 (m : ℕ) : ℕ :=
  Nat.lcm (m.divisors.lcm fun d => d + 1)
    ((m.divisors.erase 1).lcm fun d => d - 1)

private def Lr (m r : ℕ) : ℕ :=
  Nat.lcm (m.divisors.lcm fun s => s + 1)
    ((m.divisors.erase r).lcm fun s => Nat.dist r s / Nat.gcd r (Nat.dist r s))

private def Leff (m r : ℕ) : ℕ :=
  if r = m then L1 m else Lr m r

private def F (m r₀ : ℕ) : ℕ :=
  Leff m r₀ * ∏ r ∈ m.divisors.erase r₀, Nat.gcd (Leff m r) (Nat.dist r r₀)

private def B (m : ℕ) : ℕ :=
  m.divisors.lcm (F m)

private lemma L1_pos (m : ℕ) (hm : 1 < m) : 0 < L1 m := by
  unfold L1
  refine Nat.pos_of_ne_zero ?_
  intro h
  rcases Nat.lcm_eq_zero_iff.mp h with h1 | h2
  · rw [Finset.lcm_eq_zero_iff] at h1
    rcases h1 with ⟨d, _, hd⟩
    omega
  · rw [Finset.lcm_eq_zero_iff] at h2
    rcases h2 with ⟨d, hd_mem, hd0⟩
    have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd_mem).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd_mem).2) (by omega)
    omega

private lemma Lr_pos (m r : ℕ) : 0 < Lr m r := by
  unfold Lr
  refine Nat.pos_of_ne_zero ?_
  intro h
  rcases Nat.lcm_eq_zero_iff.mp h with h1 | h2
  · rw [Finset.lcm_eq_zero_iff] at h1
    rcases h1 with ⟨s, _, hs⟩
    omega
  · rw [Finset.lcm_eq_zero_iff] at h2
    rcases h2 with ⟨s, hs_mem, hs0⟩
    have hne : s ≠ r := (Finset.mem_erase.mp hs_mem).1
    have hdist_pos : 0 < Nat.dist r s := by
      unfold Nat.dist
      omega
    have hgcd_le : Nat.gcd r (Nat.dist r s) ≤ Nat.dist r s := Nat.gcd_le_right r hdist_pos
    have hq_pos : 0 < Nat.dist r s / Nat.gcd r (Nat.dist r s) :=
      Nat.div_pos hgcd_le (Nat.gcd_pos_of_pos_right r hdist_pos)
    omega

private lemma Leff_pos (m r : ℕ) (hm : 1 < m) : 0 < Leff m r := by
  unfold Leff
  split_ifs
  · exact L1_pos m hm
  · exact Lr_pos m r

private lemma F_pos (m r₀ : ℕ) (hm : 1 < m) : 0 < F m r₀ := by
  unfold F
  refine Nat.mul_pos (Leff_pos m r₀ hm) ?_
  refine Finset.prod_pos fun r hr => ?_
  have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
  have hdist_pos : 0 < Nat.dist r r₀ := by unfold Nat.dist; omega
  exact Nat.gcd_pos_of_pos_right _ hdist_pos

private lemma B_pos (m : ℕ) (hm : 1 < m) : 0 < B m := by
  unfold B
  refine Nat.pos_of_ne_zero ?_
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  rcases h with ⟨r₀, _, hr₀⟩
  exact (F_pos m r₀ hm).ne' hr₀

private lemma dvd_mul_dist_of_dvd_linear {d p r r₀ : ℕ}
    (h1 : d ∣ p * r + 1) (h2 : d ∣ p * r₀ + 1) :
    d ∣ p * Nat.dist r r₀ := by
  unfold Nat.dist
  by_cases hle : r ≤ r₀
  · have hsub : (p * r₀ + 1) - (p * r + 1) = p * (r₀ - r) := by
      rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
    have h0 : r - r₀ = 0 := Nat.sub_eq_zero_of_le hle
    rw [h0, zero_add, ← hsub]
    exact Nat.dvd_sub h2 h1
  · have hle' : r₀ ≤ r := by omega
    have hsub : (p * r + 1) - (p * r₀ + 1) = p * (r - r₀) := by
      rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
    have h0 : r₀ - r = 0 := Nat.sub_eq_zero_of_le hle'
    rw [h0, add_zero, ← hsub]
    exact Nat.dvd_sub h1 h2

private lemma prod_dvd_B (m p : ℕ) (hm : 1 < m)
    (hall : ∀ r ∈ m.divisors, p * r + 1 ∣ Leff m r) :
    (∏ r ∈ m.divisors, (p * r + 1)) ∣ B m := by
  have hprod_ne : (∏ r ∈ m.divisors, (p * r + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => by omega
  have hB_ne : B m ≠ 0 := (B_pos m hm).ne'
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro ℓ k hℓ hℓk
  have hne : m.divisors.Nonempty := ⟨m, Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
    Finset.exists_max_image m.divisors (fun r => (p * r + 1).factorization ℓ) hne
  have hk_le : k ≤ (∏ r ∈ m.divisors, (p * r + 1)).factorization ℓ :=
    (hℓ.pow_dvd_iff_le_factorization hprod_ne).mp hℓk
  have hfact_prod : (∏ r ∈ m.divisors, (p * r + 1)).factorization ℓ =
      ∑ r ∈ m.divisors, (p * r + 1).factorization ℓ := by
    rw [Nat.factorization_prod (fun r _ => by omega)]
    simp [Finsupp.finsetSum_apply]
  have hr₀_le : (p * r₀ + 1).factorization ℓ ≤ (Leff m r₀).factorization ℓ :=
    (Nat.factorization_le_iff_dvd (by omega) (Leff_pos m r₀ hm).ne').mpr (hall r₀ hr₀_mem) ℓ
  have hother_le : ∀ r ∈ m.divisors.erase r₀,
      (p * r + 1).factorization ℓ ≤ (Nat.gcd (Leff m r) (Nat.dist r r₀)).factorization ℓ := by
    intro r hr_er
    have hr_mem : r ∈ m.divisors := (Finset.mem_erase.mp hr_er).2
    have hne_r : r ≠ r₀ := (Finset.mem_erase.mp hr_er).1
    have hdist_pos : 0 < Nat.dist r r₀ := by unfold Nat.dist; omega
    have hgcd_ne : Nat.gcd (Leff m r) (Nat.dist r r₀) ≠ 0 :=
      (Nat.gcd_pos_of_pos_right _ hdist_pos).ne'
    set a := (p * r + 1).factorization ℓ
    have ha_dvd1 : ℓ ^ a ∣ p * r + 1 := Nat.ordProj_dvd (p * r + 1) ℓ
    have ha_le : a ≤ (p * r₀ + 1).factorization ℓ := hr₀_max r hr_mem
    have ha_dvd2 : ℓ ^ a ∣ p * r₀ + 1 :=
      dvd_trans (Nat.pow_dvd_pow ℓ ha_le) (Nat.ordProj_dvd (p * r₀ + 1) ℓ)
    have ha_mul : ℓ ^ a ∣ p * Nat.dist r r₀ := dvd_mul_dist_of_dvd_linear ha_dvd1 ha_dvd2
    have hcop_lin : Nat.Coprime (p * r + 1) p := by
      refine Nat.coprime_of_dvd fun q hq h1q h2q => ?_
      have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left h2q r)).mp h1q
      exact hq.not_dvd_one h1
    have hcop : Nat.Coprime (ℓ ^ a) p := hcop_lin.coprime_dvd_left ha_dvd1
    have ha_dist : ℓ ^ a ∣ Nat.dist r r₀ := hcop.dvd_of_dvd_mul_left ha_mul
    have ha_Leff : ℓ ^ a ∣ Leff m r := dvd_trans ha_dvd1 (hall r hr_mem)
    have ha_gcd : ℓ ^ a ∣ Nat.gcd (Leff m r) (Nat.dist r r₀) := Nat.dvd_gcd ha_Leff ha_dist
    exact (hℓ.pow_dvd_iff_le_factorization hgcd_ne).mp ha_gcd
  have hsum_le : ∑ r ∈ m.divisors, (p * r + 1).factorization ℓ ≤ (F m r₀).factorization ℓ := by
    rw [← Finset.add_sum_erase _ _ hr₀_mem]
    have hF_fact : (F m r₀).factorization ℓ =
        (Leff m r₀).factorization ℓ +
          ∑ r ∈ m.divisors.erase r₀, (Nat.gcd (Leff m r) (Nat.dist r r₀)).factorization ℓ := by
      unfold F
      have hpr_ne : (∏ r ∈ m.divisors.erase r₀, Nat.gcd (Leff m r) (Nat.dist r r₀)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
        have hne_r : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have hdist_pos : 0 < Nat.dist r r₀ := by unfold Nat.dist; omega
        exact (Nat.gcd_pos_of_pos_right _ hdist_pos).ne'
      rw [Nat.factorization_mul (Leff_pos m r₀ hm).ne' hpr_ne, Finsupp.add_apply,
        Nat.factorization_prod]
      · simp [Finsupp.finsetSum_apply]
      · intro r hr
        have hne_r : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have hdist_pos : 0 < Nat.dist r r₀ := by unfold Nat.dist; omega
        exact (Nat.gcd_pos_of_pos_right _ hdist_pos).ne'
    rw [hF_fact]
    exact Nat.add_le_add hr₀_le (Finset.sum_le_sum hother_le)
  have hℓk_F : ℓ ^ k ∣ F m r₀ :=
    (hℓ.pow_dvd_iff_le_factorization (F_pos m r₀ hm).ne').mpr (le_trans hk_le (hfact_prod ▸ hsum_le))
  exact dvd_trans hℓk_F (Finset.dvd_lcm hr₀_mem)

private lemma pow_mul_prod_le_B (m p : ℕ) (hm : 1 < m)
    (hall : ∀ r ∈ m.divisors, p * r + 1 ∣ Leff m r) :
    p ^ m.divisors.card * (∏ r ∈ m.divisors, r) ≤ B m := by
  have h1 : p ^ m.divisors.card * (∏ r ∈ m.divisors, r) = ∏ r ∈ m.divisors, (p * r) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have h2 : (∏ r ∈ m.divisors, (p * r)) ≤ ∏ r ∈ m.divisors, (p * r + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  have h3 : (∏ r ∈ m.divisors, (p * r + 1)) ≤ B m :=
    Nat.le_of_dvd (B_pos m hm) (prod_dvd_B m p hm hall)
  exact le_trans (h1 ▸ h2) h3

-- Fast list-based computable versions of divisors, L1, Lr, B, and non-prime-power check
private def divsL (m : ℕ) : List ℕ :=
  (List.range (m + 1)).filter (fun d => d != 0 && m % d == 0)

private lemma divsL_nodup (m : ℕ) : (divsL m).Nodup :=
  (List.nodup_range).filter _

private lemma divsL_toFinset (m : ℕ) (hm : 0 < m) : (divsL m).toFinset = m.divisors := by
  ext d
  simp only [divsL, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hd0, hmod⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
  · rintro ⟨hdvd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
    have hd_le : d ≤ m := Nat.le_of_dvd hm hdvd
    exact ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hdvd⟩

private def listLcm (l : List ℕ) (f : ℕ → ℕ) : ℕ :=
  l.foldr (fun x acc => Nat.lcm (f x) acc) 1

private lemma listLcm_eq_finset_lcm (l : List ℕ) (f : ℕ → ℕ) :
    listLcm l f = l.toFinset.lcm f := by
  induction l with
  | nil => simp [listLcm]
  | cons a t ih =>
    simp only [listLcm, List.foldr_cons, List.toFinset_cons, Finset.lcm_insert]
    change Nat.lcm (f a) (listLcm t f) = _
    rw [ih]
    rfl

private def listProd (l : List ℕ) (f : ℕ → ℕ) : ℕ :=
  l.foldr (fun x acc => f x * acc) 1

private lemma listProd_eq_finset_prod (l : List ℕ) (hl : l.Nodup) (f : ℕ → ℕ) :
    listProd l f = ∏ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp [listProd]
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hat, ht⟩
    simp only [listProd, List.foldr_cons, List.toFinset_cons]
    change f a * listProd t f = _
    rw [Finset.prod_insert (by simp [hat]), ih ht]

private lemma toFinset_erase_eq (l : List ℕ) (hl : l.Nodup) (a : ℕ) :
    (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_erase, hl.mem_erase_iff]

private def L1L (m : ℕ) : ℕ :=
  let ds := divsL m
  Nat.lcm (listLcm ds (· + 1)) (listLcm (ds.erase 1) (· - 1))

private def LrL (m r : ℕ) : ℕ :=
  let ds := divsL m
  Nat.lcm (listLcm ds (· + 1))
    (listLcm (ds.erase r) (fun s => Nat.dist r s / Nat.gcd r (Nat.dist r s)))

private def LeffL (m r : ℕ) : ℕ :=
  if r == m then L1L m else LrL m r

private def FL (m r₀ : ℕ) : ℕ :=
  let ds := divsL m
  LeffL m r₀ * listProd (ds.erase r₀) (fun r => Nat.gcd (LeffL m r) (Nat.dist r r₀))

private def BL (m : ℕ) : ℕ :=
  listLcm (divsL m) (FL m)

private lemma L1L_eq (m : ℕ) (hm : 0 < m) : L1L m = L1 m := by
  unfold L1L L1
  dsimp only
  rw [listLcm_eq_finset_lcm, listLcm_eq_finset_lcm, toFinset_erase_eq _ (divsL_nodup m),
    divsL_toFinset m hm]

private lemma LrL_eq (m r : ℕ) (hm : 0 < m) : LrL m r = Lr m r := by
  unfold LrL Lr
  dsimp only
  rw [listLcm_eq_finset_lcm, listLcm_eq_finset_lcm, toFinset_erase_eq _ (divsL_nodup m),
    divsL_toFinset m hm]

private lemma LeffL_eq (m r : ℕ) (hm : 0 < m) : LeffL m r = Leff m r := by
  unfold LeffL Leff
  by_cases h : r = m
  · simp [h, L1L_eq m hm]
  · simp [h, LrL_eq m r hm]

private lemma FL_eq (m r₀ : ℕ) (hm : 0 < m) : FL m r₀ = F m r₀ := by
  unfold FL F
  dsimp only
  rw [LeffL_eq m r₀ hm, listProd_eq_finset_prod _ ((divsL_nodup m).erase _),
    toFinset_erase_eq _ (divsL_nodup m), divsL_toFinset m hm]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [LeffL_eq m r hm]

private lemma BL_eq (m : ℕ) (hm : 0 < m) : BL m = B m := by
  unfold BL B
  rw [listLcm_eq_finset_lcm, divsL_toFinset m hm]
  refine Finset.lcm_congr rfl fun r₀ _ => ?_
  exact FL_eq m r₀ hm

-- Check non-prime-power via having two distinct coprime divisors > 1
private def isTwoPrimeM (m : ℕ) : Bool :=
  (divsL m).any fun a =>
    1 < a && (divsL m).any fun b => 1 < b && Nat.gcd a b == 1

private lemma isTwoPrimeM_of_not_isPrimePow (m : ℕ) (hm : 1 < m) (hnp : ¬ IsPrimePow m) :
    isTwoPrimeM m = true := by
  have hcard : 2 ≤ m.primeFactors.card := by
    by_contra hlt
    have hle : m.primeFactors.card ≤ 1 := by omega
    have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
    have h1 : m.primeFactors.card = 1 := le_antisymm hle (Finset.one_le_card.mpr hne)
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
    have hq_mem : q ∈ m.primeFactors := by rw [hq_eq]; simp
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hpow : m = q ^ (m.factorization q) := by
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hq_eq, Finset.prod_singleton] at hprod
      exact hprod.symm
    have he_pos : 0 < m.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq_prime (by omega) (Nat.dvd_of_mem_primeFactors hq_mem)
    exact hnp ⟨q, m.factorization q, hq_prime.prime, he_pos, hpow.symm⟩
  obtain ⟨a, ha_mem, b, hb_mem, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < m.primeFactors.card)
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
  have hb_p : b.Prime := Nat.prime_of_mem_primeFactors hb_mem
  have ha_div : a ∈ divsL m := by
    rw [← List.mem_toFinset, divsL_toFinset m (by omega)]
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors ha_mem, by omega⟩
  have hb_div : b ∈ divsL m := by
    rw [← List.mem_toFinset, divsL_toFinset m (by omega)]
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hb_mem, by omega⟩
  unfold isTwoPrimeM
  rw [List.any_eq_true]
  refine ⟨a, ha_div, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
  exact ⟨ha_p.one_lt, b, hb_div, hb_p.one_lt, (Nat.coprime_primes ha_p hb_p).mpr hab⟩

private lemma three_le_p (m p : ℕ) (hm : 1 < m) (hnp : ¬ IsPrimePow m)
    (hp : p.Prime) (hmax : ∀ q ∈ m.primeFactors, q ≤ p) : 3 ≤ p := by
  by_contra hlt
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2
  have hsub : m.primeFactors ⊆ {2} := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≤ 2 := hmax q hq
    have : q = 2 := by have := hqp.two_le; omega
    simp [this]
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
  have heq : m.primeFactors = {2} := by
    rcases hne with ⟨q, hq⟩
    have hq2 : q = 2 := Finset.mem_singleton.mp (hsub hq)
    subst hq2
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hq)
  have hpow : m = 2 ^ (m.factorization 2) := by
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, heq, Finset.prod_singleton] at hprod
    exact hprod.symm
  have he_pos : 0 < m.factorization 2 := by
    have h2 : 2 ∈ m.primeFactors := by rw [heq]; simp
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (Nat.dvd_of_mem_primeFactors h2)
  exact hnp ⟨2, m.factorization 2, Nat.prime_two.prime, he_pos, hpow.symm⟩

private def pBounds : List ℕ := [0, 5001, 725, 1947, 127, 6864, 0, 207, 276, 2431, 208, 1766, 0, 3236, 3754, 570, 0, 30584, 0, 1801, 89, 2849, 462, 1965, 0, 4190, 311, 1639, 92, 3967, 0, 1660, 841, 1649, 796, 19724, 118, 1342, 992, 598, 0, 24933, 0, 1207, 1017, 414, 0, 639, 69, 1080, 650, 2579, 0, 39249, 482, 858, 329, 1482, 0, 7348, 0, 5419, 812, 1289, 168, 2903, 113, 4411, 865, 3394, 112, 3142, 0, 3131, 196, 353, 0, 34814, 332, 841, 1236, 724, 0, 8071, 365, 681, 1903, 466, 173, 13083, 0, 4045, 491, 2247, 1364, 2761, 83, 4935, 1719, 1542, 0, 1518, 143, 632, 318, 2899, 795, 6513, 0, 19100, 350, 911, 85, 7600, 190, 1350, 1889, 3536, 0, 2712, 119, 2390, 2055, 4008, 146, 5133, 0, 4682, 0, 2770, 443, 14904, 0, 4233, 1103, 223, 325, 4757, 0, 2997, 274, 1627, 0, 3173, 438, 5454, 964, 2073, 275, 4478, 0, 738, 1438, 247, 1035, 2489, 0, 6643, 585, 2311, 0, 30112, 516, 1501, 716, 3897, 616, 877, 0, 32350, 2979, 2541, 0, 4353, 107, 1001, 716, 3354, 195, 22676, 59, 306, 69, 593, 549, 27038, 0, 4621, 1459, 15549, 668, 1958, 188, 4006, 1387, 3463, 0, 44093, 101, 356, 540, 3511, 745, 19730, 85, 2735, 3191, 1358, 0, 4442, 0, 19035, 1734, 740, 1162, 4281, 138, 6264, 392, 4644, 0, 68872, 0, 2574, 430, 3383, 0, 3044, 0, 3451, 2535, 419, 43, 6188, 696, 932, 144, 4460, 0, 12470, 0, 6543, 3408, 4846, 323, 8608, 53, 572, 876, 4747, 380, 21831, 0, 16481, 637, 897, 0, 15572, 0, 5529, 4261, 4654, 0, 872, 368, 6825, 416, 1945, 268, 9024, 438, 1987, 1223, 946, 335, 23005, 0, 8286, 2428, 3542, 0, 14689, 0, 735, 2189, 4850, 0, 12393, 155, 18710, 103, 9372, 398, 18997, 1157, 944, 202, 4161, 68, 1992, 88, 4207, 774, 1449, 681, 103715, 0, 5478, 1230, 10038, 0, 2891, 264, 4950, 6055, 2897, 838, 5175, 0, 2560, 1480, 4330, 315, 12162, 133, 8976, 1305, 289, 0, 120959, 50, 4186, 2808, 3511, 397, 9789, 0, 6621, 2038, 10831, 0, 74525, 195, 638, 1028, 4449, 0, 16187, 238, 1366, 4087, 1714, 0, 16010, 854, 4708, 3052, 5454, 600, 3997, 0, 2990, 720, 6479, 1062, 25273, 0, 662, 111, 2040, 0, 1422, 861, 6476, 2163, 2254, 0, 74612, 264, 8810, 944, 5661, 0, 2811, 447, 493, 1367, 724, 76, 19208, 0, 1338, 1657, 3159, 2352, 13898, 0, 10045, 458, 1042, 672, 26225, 447, 7786, 3558, 5870, 404, 6100, 0, 11776, 3405, 12591, 0, 13867, 491, 1863, 620, 5025, 0, 42043, 0, 55952, 528, 0, 170, 3858, 571, 7216, 342, 13787, 0, 6143, 0, 1878, 4113, 2562, 579, 38652, 0, 2601, 2342, 5204, 1442, 4410, 100, 10780, 3589, 6376, 0, 23013, 0, 5380, 233, 393, 1719, 3407, 213, 1114, 3214, 8866, 0, 4811, 0, 9992, 1078, 1277, 1167, 35012, 0, 29977, 1564, 547, 182, 68616, 311, 4556, 3485, 3319, 103, 5093, 129, 9537, 732, 9937, 865, 89742, 0, 1800, 128, 7369, 0, 48618, 0, 7712, 12669, 2270, 0, 29803, 404, 3330, 2738, 2692, 0, 5216, 43, 5012, 333, 4277, 0, 52238, 144, 4262, 1022, 3848, 1869, 5193, 0, 5223, 2653, 1609, 85, 24359, 0, 6978, 1468, 6953, 117, 11147, 0, 33248, 1212, 10365, 907, 3670, 1108, 1564, 2032, 5940, 1302, 39148, 675, 12300, 2440, 3070, 1454, 67098, 194, 8081, 2569, 1745, 0, 1104, 0, 7026, 9398, 742, 845, 42402, 232, 4006, 181, 25865, 0, 21358, 815, 5680, 5561, 3048, 467, 26794, 0, 7330, 306, 4951, 190, 5666, 393, 7520, 2105, 5007, 0, 111908, 153, 619, 2231, 6321, 0, 8611, 34, 29472, 4357, 3023, 0, 62578, 944, 2382, 297, 7631, 1141, 11651]

private def checkAllBounds (m : ℕ) : Bool :=
    if m <= 600 || !isTwoPrimeM m then true
    else
      let P := pBounds.getD (m - 601) 0
      let ds := divsL m
      decide (BL m < P ^ ds.length * listProd ds id)

private def checkAllBoundsBlock (i : ℕ) : Bool :=
  (List.range 20).all fun k => checkAllBounds (601 + 20*i + k)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private lemma hCheckBoundsBlock (i : ℕ) (hi : i < 30) : checkAllBoundsBlock i = true := by
  interval_cases i <;> decide +kernel

private lemma hCheckBounds (m : ℕ) (lo : 600 < m) (hi : m ≤ 1200) : checkAllBounds m = true := by
  have step := List.all_eq_true.mp (hCheckBoundsBlock ((m-601)/20) (by omega))
    ((m-601)%20) (List.mem_range.mpr (by omega))
  change checkAllBounds (601 + 20*((m-601)/20) + (m-601)%20) = true at step
  rwa [show 601 + 20*((m-601)/20) + (m-601)%20 = m by omega] at step

-- Split the p search into blocks to keep recursion depth independent of P.
private def checkAllPGo (m P : ℕ) (ds : List ℕ) (l1 k : ℕ) : Bool :=
  (List.range ((k+511)/512)).all fun a =>
    (List.range 512).all fun b =>
      let p := 512*a + b + 3
      if p >= P then true
      else if l1 % (p * m + 1) != 0 then true
      else (ds.erase m).any fun r => LrL m r % (p * r + 1) != 0

private def checkAllP (m : ℕ) : Bool :=
    if m <= 600 || !isTwoPrimeM m then true
    else
      let P := pBounds.getD (m - 601) 0
      checkAllPGo m P (divsL m) (L1L m) P

private def checkAllPBlock (i : ℕ) : Bool :=
  (List.range 20).all fun k => checkAllP (601 + 20*i + k)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private lemma hCheckAllPBlock (i : ℕ) (hi : i < 30) : checkAllPBlock i = true := by
  interval_cases i <;> decide +kernel

private lemma hCheckAllP (m : ℕ) (lo : 600 < m) (hi : m ≤ 1200) : checkAllP m = true := by
  have step := List.all_eq_true.mp (hCheckAllPBlock ((m-601)/20) (by omega))
    ((m-601)%20) (List.mem_range.mpr (by omega))
  change checkAllP (601 + 20*((m-601)/20) + (m-601)%20) = true at step
  rwa [show 601 + 20*((m-601)/20) + (m-601)%20 = m by omega] at step

private lemma checkAllPGo_sound (m P : ℕ) (ds : List ℕ) (l1 : ℕ) :
    ∀ k : ℕ, checkAllPGo m P ds l1 k = true →
      ∀ j < k,
        j + 3 < P → l1 % ((j + 3) * m + 1) = 0 →
        ∃ r ∈ ds.erase m, LrL m r % ((j + 3) * r + 1) ≠ 0 := by
  intro k h j hj hpP hmod
  have ha := List.all_eq_true.mp h (j/512) (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha (j%512) (List.mem_range.mpr (by omega))
  have eq : 512*(j/512) + j%512 = j := by omega
  have hnotge : ¬ (j + 3 ≥ P) := by omega
  simp only [eq, hnotge, ↓reduceIte, hmod, bne_self_eq_false, Bool.false_eq_true,
    List.any_eq_true, bne_iff_ne] at hb
  exact hb

end OMA.P_mo_315770_window

theorem OMA.solution : OMA.R_mo_315770_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  open OMA.P_mo_315770_window in
  intro m p hlo hle hm hnp hp hmax hdvd
  by_contra hnone
  push Not at hnone
  have h2p : isTwoPrimeM m = true := isTwoPrimeM_of_not_isPrimePow m hm hnp
  have hp3 : 3 ≤ p := three_le_p m p hm hnp hp hmax
  have hall : ∀ r ∈ m.divisors, p * r + 1 ∣ Leff m r := by
    intro r hr
    unfold Leff
    by_cases hrm : r = m
    · simp only [hrm, ↓reduceIte]; exact hdvd
    · simp only [hrm, ↓reduceIte]
      exact hnone r (Finset.mem_erase.mpr ⟨hrm, hr⟩)
  have hleB : p ^ m.divisors.card * (∏ r ∈ m.divisors, r) ≤ B m :=
    pow_mul_prod_le_B m p hm hall
  have hBgt : B m < (pBounds.getD (m - 601) 0) ^ m.divisors.card * (∏ r ∈ m.divisors, r) := by
    have hcb := hCheckBounds m hlo hle
    have hnot1 : ¬ (m ≤ 600) := by omega
    simp only [checkAllBounds, hnot1, decide_false, h2p, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, decide_eq_true_eq] at hcb
    rw [BL_eq m (by omega), listProd_eq_finset_prod _ (divsL_nodup m),
      divsL_toFinset m (by omega)] at hcb
    have hlen : (divsL m).length = m.divisors.card := by
      rw [← divsL_toFinset m (by omega), List.toFinset_card_of_nodup (divsL_nodup m)]
    rw [hlen] at hcb
    exact hcb
  have hp_lt_P : p < pBounds.getD (m - 601) 0 := by
    by_contra hge
    have hP_le : pBounds.getD (m - 601) 0 ≤ p := by omega
    have hpow_le : (pBounds.getD (m - 601) 0) ^ m.divisors.card ≤ p ^ m.divisors.card :=
      Nat.pow_le_pow_left hP_le _
    have hmul_le : (pBounds.getD (m - 601) 0) ^ m.divisors.card * (∏ r ∈ m.divisors, r) ≤
        p ^ m.divisors.card * (∏ r ∈ m.divisors, r) :=
      Nat.mul_le_mul_right _ hpow_le
    omega
  have hcp := hCheckAllP m hlo hle
  have hnot1 : ¬ (m ≤ 600) := by omega
  simp only [checkAllP, hnot1, decide_false, h2p, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcp
  have hmod : L1L m % (p * m + 1) = 0 := by
    rw [L1L_eq m (by omega)]
    exact Nat.mod_eq_zero_of_dvd hdvd
  obtain ⟨r, hr_mem, hr_nmod⟩ :=
    checkAllPGo_sound m (pBounds.getD (m - 601) 0) (divsL m) (L1L m) (pBounds.getD (m - 601) 0) hcp
      (p - 3) (by omega) (by omega) (by simpa [Nat.sub_add_cancel hp3] using hmod)
  have hr_fin : r ∈ m.divisors.erase m := by
    rw [← divsL_toFinset m (by omega), ← toFinset_erase_eq _ (divsL_nodup m), List.mem_toFinset]
    exact hr_mem
  have hr_dvd := hnone r hr_fin
  rw [LrL_eq m r (by omega), Nat.sub_add_cancel hp3] at hr_nmod
  exact hr_nmod (Nat.mod_eq_zero_of_dvd hr_dvd)
