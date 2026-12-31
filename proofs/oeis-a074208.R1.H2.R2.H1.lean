import OMAReductions.R_oeis_a074208_R1_H2_R2

/-!
# Convergence of the Mersenne Prime-Factor Reciprocal Product Series

Proves that the series
`∑ j ∈ Icc 3 N, (2 : ℝ) ^ j * ∏ i ∈ (Ico 3 j).filter Nat.Prime, ρ i`
is uniformly bounded in `N`, where `ρ i = ∑ p ∈ (2 ^ i - 1).primeFactors, (p : ℝ)⁻¹`.

Method (pure elementary natural-number & rational arithmetic, no calculus or PNT):
1. For any odd prime `i ≥ 3` and any prime `p ∣ 2 ^ i - 1`, `orderOf (2 : ZMod p) = i`,
   so `2 * i ∣ p - 1`. Injecting `(2 ^ i - 1).primeFactors` into positive integers via
   `p ↦ (p - 1) / (2 * i)` and grouping the harmonic sum dyadically gives
   `ρ i ≤ (Nat.log 2 i + 1) / (2 * i)`, hence `(ρ i) ^ 8 ≤ (i : ℝ)⁻¹ ^ 7` for `i ≥ 2 ^ 33`.
2. Chebyshev's factorial ratio `N m = (30 * m)! * m! / ((15 * m)! * (10 * m)! * (6 * m)!)`
   satisfies `N (m + 1) ≥ 500_000_000_000 * N m` for `m ≥ 100`, while Legendre's formula
   gives `v_p(N m) ≤ Nat.log p (30 * m)` for every prime `p`. Peeling off primes `p ≤ √(30 m)`
   yields `250_000_000_000 ^ (m - 100) ≤ 2 ^ 100 * ∏ p ∈ (Icc 1 (30 * m)).filter Nat.Prime, p`
   for all `m ≥ 2 ^ 20`.
3. Since `320 ^ 30 ≤ 250_000_000_000 ^ 7`, the 8th power of the `j`-th term decays as
   `K * (4 / 5) ^ j`, so the `j`-th term decays as `(K + 1) * (99 / 100) ^ j`, whose partial
   sums are bounded uniformly by a finite prefix plus `100 * (K + 1)`.
-/

namespace A074208R1H2R2H1

open Finset

private lemma mersenne_prime_dvd_sub_one {i p : ℕ} (hi : i.Prime) (hi3 : 3 ≤ i)
    (hp_mem : p ∈ (2 ^ i - 1).primeFactors) : 2 * i ∣ p - 1 := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd : p ∣ 2 ^ i - 1 := Nat.dvd_of_mem_primeFactors hp_mem
  have h1le : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  have hp_ne2 : p ≠ 2 := by
    intro h2
    subst h2
    have h2pow : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_sub_iff_right h1le h2pow).mp hdvd
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  have h2_dvd : 2 ∣ p - 1 := by
    rcases hp_odd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hpow1 : (2 : ZMod p) ^ i = 1 := by
    have hz : ((2 ^ i - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hord_dvd : orderOf (2 : ZMod p) ∣ i := orderOf_dvd_of_pow_eq_one hpow1
  have hord_ne1 : orderOf (2 : ZMod p) ≠ 1 := by
    intro h1
    have h2eq1 : (2 : ZMod p) = 1 := by
      have := pow_orderOf_eq_one (2 : ZMod p)
      rwa [h1, pow_one] at this
    have h1eq0 : (1 : ZMod p) = 0 := by linear_combination h2eq1
    exact one_ne_zero h1eq0
  have hord_eq : orderOf (2 : ZMod p) = i :=
    (hi.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) h2d
    have := hp.two_le
    omega
  have hferm : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have hi_dvd : i ∣ p - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one hferm
  have hcop : Nat.Coprime 2 i := (Nat.coprime_primes Nat.prime_two hi).mpr (by omega)
  exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd hi_dvd

private lemma harmonic_dyadic_le (d : ℕ) :
    (∑ r ∈ Ico (1 : ℕ) (2 ^ d), ((r : ℝ)⁻¹)) ≤ (d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have h2 : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
    rw [← Finset.sum_Ico_consecutive (f := fun r : ℕ => (r : ℝ)⁻¹) h1 h2]
    have hblock : (∑ r ∈ Ico (2 ^ d : ℕ) (2 ^ (d + 1)), ((r : ℝ)⁻¹)) ≤ 1 := by
      calc (∑ r ∈ Ico (2 ^ d : ℕ) (2 ^ (d + 1)), ((r : ℝ)⁻¹))
          ≤ ∑ _r ∈ Ico (2 ^ d : ℕ) (2 ^ (d + 1)), (((2 ^ d : ℕ) : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hle : (2 ^ d : ℝ) ≤ (r : ℝ) := by exact_mod_cast (mem_Ico.mp hr).1
            have hpos : (0 : ℝ) < (2 ^ d : ℕ) := by positivity
            exact inv_anti₀ hpos (by simpa using hle)
        _ = ((2 ^ (d + 1) - 2 ^ d : ℕ) : ℝ) * (((2 ^ d : ℕ) : ℝ)⁻¹) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = 1 := by
            have hsub : 2 ^ (d + 1) - 2 ^ d = 2 ^ d := by rw [pow_succ]; omega
            rw [hsub]
            have hne : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
            exact mul_inv_cancel₀ hne
    push_cast
    linarith

private lemma sum_inv_le_initial {M : Finset ℕ} (hpos : ∀ x ∈ M, 1 ≤ x) :
    (∑ x ∈ M, ((x : ℝ)⁻¹)) ≤ ∑ r ∈ Ico (1 : ℕ) (M.card + 1), ((r : ℝ)⁻¹) := by
  let I := Ico (1 : ℕ) (M.card + 1)
  have hcardI : I.card = M.card := by simp [I]
  let A := M ∩ I
  let B := M \ I
  let C := I \ M
  have hdisjAB : Disjoint A B :=
    Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hunionAB : A ∪ B = M := by
    ext x
    simp only [A, B, mem_union, mem_inter, mem_sdiff]
    tauto
  have hdisjAC : Disjoint A C :=
    Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have hunionAC : A ∪ C = I := by
    ext x
    simp only [A, C, mem_union, mem_inter, mem_sdiff]
    tauto
  have hM : (∑ x ∈ M, ((x : ℝ)⁻¹)) = (∑ x ∈ A, ((x : ℝ)⁻¹)) + ∑ x ∈ B, ((x : ℝ)⁻¹) := by
    rw [← hunionAB, Finset.sum_union hdisjAB]
  have hI : (∑ r ∈ I, ((r : ℝ)⁻¹)) = (∑ r ∈ A, ((r : ℝ)⁻¹)) + ∑ r ∈ C, ((r : ℝ)⁻¹) := by
    rw [← hunionAC, Finset.sum_union hdisjAC]
  have hBC_card : B.card = C.card := by
    have h1 : A.card + B.card = M.card := by rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB]
    have h2 : A.card + C.card = I.card := by rw [← Finset.card_union_of_disjoint hdisjAC, hunionAC]
    omega
  have hB_le : (∑ x ∈ B, ((x : ℝ)⁻¹)) ≤ (B.card : ℝ) * (((M.card + 1 : ℕ) : ℝ)⁻¹) := by
    calc (∑ x ∈ B, ((x : ℝ)⁻¹))
        ≤ ∑ _x ∈ B, (((M.card + 1 : ℕ) : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rcases mem_sdiff.mp hx with ⟨hxM, hxI⟩
          have h1 : 1 ≤ x := hpos x hxM
          have hge : M.card + 1 ≤ x := by
            by_contra hlt
            exact hxI (mem_Ico.mpr ⟨h1, by omega⟩)
          exact inv_anti₀ (by positivity) (by exact_mod_cast hge)
      _ = (B.card : ℝ) * (((M.card + 1 : ℕ) : ℝ)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hC_ge : (C.card : ℝ) * (((M.card + 1 : ℕ) : ℝ)⁻¹) ≤ ∑ r ∈ C, ((r : ℝ)⁻¹) := by
    calc (C.card : ℝ) * (((M.card + 1 : ℕ) : ℝ)⁻¹)
        = ∑ _r ∈ C, (((M.card + 1 : ℕ) : ℝ)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ C, ((r : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rcases mem_Ico.mp (mem_sdiff.mp hr).1 with ⟨h1, hlt⟩
          exact inv_anti₀ (by exact_mod_cast h1) (by exact_mod_cast hlt.le)
  rw [hM, hI]
  rw [hBC_card] at hB_le
  linarith

private lemma rho_le_log_div {i : ℕ} (hi : i.Prime) (hi3 : 3 ≤ i) :
    (∑ p ∈ (2 ^ i - 1 : ℕ).primeFactors, ((p : ℝ)⁻¹)) ≤
      ((Nat.log 2 i + 1 : ℕ) : ℝ) / (2 * (i : ℝ)) := by
  let S := (2 ^ i - 1 : ℕ).primeFactors
  have hS_card : S.card < i := by
    have h2pow : 2 ^ S.card ≤ ∏ p ∈ S, p := by
      calc 2 ^ S.card = ∏ _p ∈ S, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have hprod_le : ∏ p ∈ S, p ≤ 2 ^ i - 1 := by
      have hpos : 0 < 2 ^ i - 1 := by
        have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi3
        omega
      exact Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd (2 ^ i - 1))
    have hpos2 : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hlt : 2 ^ S.card < 2 ^ i :=
      lt_of_le_of_lt (h2pow.trans hprod_le) (Nat.sub_lt hpos2 (by decide))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  let m : ℕ → ℕ := fun p => (p - 1) / (2 * i)
  have hm_eq : ∀ p ∈ S, p = 2 * i * m p + 1 ∧ 1 ≤ m p := by
    intro p hp
    have hdvd := mersenne_prime_dvd_sub_one hi hi3 hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hmul : 2 * i * m p = p - 1 := Nat.mul_div_cancel' hdvd
    have hmp : 1 ≤ m p := by
      by_contra h0
      have hm0 : m p = 0 := by omega
      rw [hm0, mul_zero] at hmul
      have := hprime.two_le
      omega
    exact ⟨by have := hprime.two_le; omega, hmp⟩
  have hterm : ∀ p ∈ S, ((p : ℝ)⁻¹) ≤ (2 * (i : ℝ))⁻¹ * ((m p : ℝ)⁻¹) := by
    intro p hp
    rcases hm_eq p hp with ⟨heq, hmp⟩
    have hle : (2 * i * m p : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * i * m p ≤ p by omega)
    have hpos : (0 : ℝ) < 2 * (i : ℝ) * (m p : ℝ) := by positivity
    calc ((p : ℝ)⁻¹) ≤ (2 * (i : ℝ) * (m p : ℝ))⁻¹ := inv_anti₀ hpos (by simpa [Nat.cast_mul] using hle)
      _ = (2 * (i : ℝ))⁻¹ * ((m p : ℝ)⁻¹) := by rw [mul_inv]
  have hsum1 : (∑ p ∈ S, ((p : ℝ)⁻¹)) ≤ (2 * (i : ℝ))⁻¹ * ∑ p ∈ S, ((m p : ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hinj : Set.InjOn m (S : Set ℕ) := by
    intro p1 hp1 p2 hp2 hmeq
    have h1 := (hm_eq p1 hp1).1
    have h2 := (hm_eq p2 hp2).1
    rw [h1, h2, hmeq]
  let M := S.image m
  have hM_sum : (∑ p ∈ S, ((m p : ℝ)⁻¹)) = ∑ x ∈ M, ((x : ℝ)⁻¹) :=
    (Finset.sum_image (f := fun x : ℕ => (x : ℝ)⁻¹) fun a ha b hb h => hinj ha hb h).symm
  have hM_card : M.card = S.card := Finset.card_image_of_injOn hinj
  have hM_pos : ∀ x ∈ M, 1 ≤ x := by
    intro x hx
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    exact (hm_eq p hp).2
  have hM_le : (∑ x ∈ M, ((x : ℝ)⁻¹)) ≤ ∑ r ∈ Ico 1 (S.card + 1), ((r : ℝ)⁻¹) := by
    rw [← hM_card]
    exact sum_inv_le_initial hM_pos
  have hsub : Ico 1 (S.card + 1) ⊆ Ico 1 (2 ^ (Nat.log 2 i + 1)) := by
    have hlt : i < 2 ^ (Nat.log 2 i + 1) := Nat.lt_pow_succ_log_self (by decide) i
    intro r hr
    rcases mem_Ico.mp hr with ⟨h1, h2⟩
    exact mem_Ico.mpr ⟨h1, by omega⟩
  have hharm : (∑ r ∈ Ico (1 : ℕ) (S.card + 1), ((r : ℝ)⁻¹)) ≤ ((Nat.log 2 i + 1 : ℕ) : ℝ) := by
    calc (∑ r ∈ Ico (1 : ℕ) (S.card + 1), ((r : ℝ)⁻¹))
        ≤ ∑ r ∈ Ico (1 : ℕ) (2 ^ (Nat.log 2 i + 1)), ((r : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ((Nat.log 2 i + 1 : ℕ) : ℝ) := harmonic_dyadic_le (Nat.log 2 i + 1)
  have h2i_nonneg : (0 : ℝ) ≤ (2 * (i : ℝ))⁻¹ := by positivity
  calc (∑ p ∈ S, ((p : ℝ)⁻¹))
      ≤ (2 * (i : ℝ))⁻¹ * ∑ x ∈ M, ((x : ℝ)⁻¹) := by rwa [← hM_sum]
    _ ≤ (2 * (i : ℝ))⁻¹ * ((Nat.log 2 i + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (hM_le.trans hharm) h2i_nonneg
    _ = ((Nat.log 2 i + 1 : ℕ) : ℝ) / (2 * (i : ℝ)) := by rw [div_eq_inv_mul]

private lemma log_pow_eight_le (L : ℕ) (hL : 33 ≤ L) : (L + 1) ^ 8 ≤ 256 * 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 2) ^ 8 ≤ 2 * (k + 1) ^ 8 := by
      have hlin : 34 * (k + 2) ≤ 35 * (k + 1) := by omega
      have hpow : (34 * (k + 2)) ^ 8 ≤ (35 * (k + 1)) ^ 8 := Nat.pow_le_pow_left hlin 8
      rw [mul_pow, mul_pow] at hpow
      have hconst : 35 ^ 8 ≤ 2 * 34 ^ 8 := by decide
      have h2 : 34 ^ 8 * (k + 2) ^ 8 ≤ 34 ^ 8 * (2 * (k + 1) ^ 8) := by
        calc 34 ^ 8 * (k + 2) ^ 8 ≤ 35 ^ 8 * (k + 1) ^ 8 := hpow
          _ ≤ (2 * 34 ^ 8) * (k + 1) ^ 8 := Nat.mul_le_mul_right _ hconst
          _ = 34 ^ 8 * (2 * (k + 1) ^ 8) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    calc (k + 1 + 1) ^ 8 = (k + 2) ^ 8 := rfl
      _ ≤ 2 * (k + 1) ^ 8 := hstep
      _ ≤ 2 * (256 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
      _ = 256 * 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma rho_pow_eight_le {i : ℕ} (hi : i.Prime) (hbig : 2 ^ 33 ≤ i) :
    (∑ p ∈ (2 ^ i - 1 : ℕ).primeFactors, ((p : ℝ)⁻¹)) ^ 8 ≤ ((i : ℝ)⁻¹) ^ 7 := by
  have hrho := rho_le_log_div hi (by omega)
  have hnonneg : (0 : ℝ) ≤ ∑ p ∈ (2 ^ i - 1 : ℕ).primeFactors, ((p : ℝ)⁻¹) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hL : 33 ≤ Nat.log 2 i := Nat.le_log_of_pow_le (by decide) hbig
  have hpowL : 2 ^ Nat.log 2 i ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hnat : (Nat.log 2 i + 1) ^ 8 ≤ 256 * i :=
    (log_pow_eight_le _ hL).trans (Nat.mul_le_mul_left 256 hpowL)
  have hreal : ((Nat.log 2 i + 1 : ℕ) : ℝ) ^ 8 ≤ 256 * (i : ℝ) := by exact_mod_cast hnat
  have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
  calc (∑ p ∈ (2 ^ i - 1 : ℕ).primeFactors, ((p : ℝ)⁻¹)) ^ 8
      ≤ (((Nat.log 2 i + 1 : ℕ) : ℝ) / (2 * (i : ℝ))) ^ 8 := pow_le_pow_left₀ hnonneg hrho 8
    _ = ((Nat.log 2 i + 1 : ℕ) : ℝ) ^ 8 / (256 * (i : ℝ) ^ 8) := by
        rw [div_pow, mul_pow]; norm_num
    _ ≤ (256 * (i : ℝ)) / (256 * (i : ℝ) ^ 8) :=
        div_le_div_of_nonneg_right hreal (by positivity)
    _ = ((i : ℝ)⁻¹) ^ 7 := by
        field_simp [ne_of_gt hi_pos]

private lemma factorial_factorization_eq {p : ℕ} (hp : p.Prime) (n K : ℕ)
    (hK : n < p ^ (K + 1)) :
    n.factorial.factorization p = ∑ k ∈ Ico 1 (K + 1), n / p ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfac : (n + 1).factorial.factorization p =
        (n + 1).factorization p + n.factorial.factorization p := by
      rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero n),
        Finsupp.add_apply]
    rw [hfac, ih (by omega)]
    have hstep : ∀ k ∈ Ico 1 (K + 1),
        (n + 1) / p ^ k = n / p ^ k + if p ^ k ∣ (n + 1) then 1 else 0 := by
      intro k _
      exact Nat.succ_div
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_comm]
    congr 1
    have hnz : n + 1 ≠ 0 := by omega
    have hv_le : (n + 1).factorization p ≤ K := by
      by_contra hgt
      have hge : K + 1 ≤ (n + 1).factorization p := by omega
      have hdvd : p ^ (K + 1) ∣ n + 1 := (hp.pow_dvd_iff_le_factorization hnz).mpr hge
      have hle := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      omega
    rw [← Finset.card_filter]
    have hfilt : (Ico 1 (K + 1)).filter (fun k => p ^ k ∣ n + 1) =
        Ico 1 ((n + 1).factorization p + 1) := by
      ext k
      simp only [mem_filter, mem_Ico, hp.pow_dvd_iff_le_factorization hnz]
      omega
    rw [hfilt, Nat.card_Ico]
    omega

private lemma cheb_floor_bounds (x : ℕ) :
    x / 2 + x / 3 + x / 5 ≤ x + x / 30 ∧ x + x / 30 ≤ x / 2 + x / 3 + x / 5 + 1 := by
  omega

private def chebNum (m : ℕ) : ℕ := (30 * m).factorial * m.factorial
private def chebDen (m : ℕ) : ℕ := (15 * m).factorial * (10 * m).factorial * (6 * m).factorial

private lemma cheb_dvd_and_val (m : ℕ) (hm : 1 ≤ m) :
    chebDen m ∣ chebNum m ∧
      ∀ p : ℕ, p.Prime → (chebNum m / chebDen m).factorization p ≤ Nat.log p (30 * m) := by
  have hnum_ne : chebNum m ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hden_ne : chebDen m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
  have hval : ∀ p : ℕ, p.Prime →
      (chebDen m).factorization p ≤ (chebNum m).factorization p ∧
      (chebNum m).factorization p ≤ (chebDen m).factorization p + Nat.log p (30 * m) := by
    intro p hp
    let K := Nat.log p (30 * m)
    have hK : 30 * m < p ^ (K + 1) := Nat.lt_pow_succ_log_self hp.one_lt (30 * m)
    have hf30 := factorial_factorization_eq hp (30 * m) K hK
    have hf15 := factorial_factorization_eq hp (15 * m) K (by omega)
    have hf10 := factorial_factorization_eq hp (10 * m) K (by omega)
    have hf6 := factorial_factorization_eq hp (6 * m) K (by omega)
    have hf1 := factorial_factorization_eq hp m K (by omega)
    have hnum_f : (chebNum m).factorization p =
        ∑ k ∈ Ico 1 (K + 1), (30 * m / p ^ k + m / p ^ k) := by
      dsimp only [chebNum]
      rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Finsupp.add_apply, hf30, hf1, Finset.sum_add_distrib]
    have hden_f : (chebDen m).factorization p =
        ∑ k ∈ Ico 1 (K + 1), (15 * m / p ^ k + 10 * m / p ^ k + 6 * m / p ^ k) := by
      dsimp only [chebDen]
      rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Finsupp.add_apply, Finsupp.add_apply, hf15, hf10, hf6,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdiv_eq : ∀ k : ℕ,
        (30 * m / p ^ k) / 2 = 15 * m / p ^ k ∧
        (30 * m / p ^ k) / 3 = 10 * m / p ^ k ∧
        (30 * m / p ^ k) / 5 = 6 * m / p ^ k ∧
        (30 * m / p ^ k) / 30 = m / p ^ k := by
      intro k
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Nat.div_div_eq_div_mul, mul_comm (p ^ k) 2, show 30 * m = 2 * (15 * m) by ring,
          Nat.mul_div_mul_left _ _ (by decide)]
      · rw [Nat.div_div_eq_div_mul, mul_comm (p ^ k) 3, show 30 * m = 3 * (10 * m) by ring,
          Nat.mul_div_mul_left _ _ (by decide)]
      · rw [Nat.div_div_eq_div_mul, mul_comm (p ^ k) 5, show 30 * m = 5 * (6 * m) by ring,
          Nat.mul_div_mul_left _ _ (by decide)]
      · rw [Nat.div_div_eq_div_mul, mul_comm (p ^ k) 30,
          Nat.mul_div_mul_left _ _ (by decide)]
    rw [hnum_f, hden_f]
    constructor
    · refine Finset.sum_le_sum fun k _ => ?_
      have hd := hdiv_eq k
      have hb := (cheb_floor_bounds (30 * m / p ^ k)).1
      omega
    · have hcard : (Ico 1 (K + 1)).card = K := by simp
      calc (∑ k ∈ Ico 1 (K + 1), (30 * m / p ^ k + m / p ^ k))
          ≤ ∑ k ∈ Ico 1 (K + 1), (15 * m / p ^ k + 10 * m / p ^ k + 6 * m / p ^ k + 1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hd := hdiv_eq k
            have hb := (cheb_floor_bounds (30 * m / p ^ k)).2
            omega
        _ = (∑ k ∈ Ico 1 (K + 1), (15 * m / p ^ k + 10 * m / p ^ k + 6 * m / p ^ k)) + K := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul, mul_one]
  have hdvd : chebDen m ∣ chebNum m := by
    rw [← Nat.factorization_le_iff_dvd hden_ne hnum_ne]
    intro p
    by_cases hp : p.Prime
    · exact (hval p hp).1
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  refine ⟨hdvd, fun p hp => ?_⟩
  have hdiv_f : (chebNum m / chebDen m).factorization p + (chebDen m).factorization p =
      (chebNum m).factorization p := by
    have hq_ne : chebNum m / chebDen m ≠ 0 := by
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hnum_ne) hdvd
      exact Nat.ne_of_gt (Nat.div_pos hle (Nat.pos_of_ne_zero hden_ne))
    have hmul := Nat.div_mul_cancel hdvd
    have := congrArg (fun n => n.factorization p) hmul
    rw [Nat.factorization_mul hq_ne hden_ne, Finsupp.add_apply] at this
    exact this
  have hup := (hval p hp).2
  omega

private lemma factorial_add_eq (a b : ℕ) :
    (a + b).factorial = a.factorial * ∏ r ∈ Icc 1 b, (a + r) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ, ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ b + 1)]
    ring

private lemma cheb_step_ge {m : ℕ} (hm : 100 ≤ m) :
    500000000000 * (chebNum m / chebDen m) ≤ chebNum (m + 1) / chebDen (m + 1) := by
  have hd1 := (cheb_dvd_and_val m (by omega)).1
  have hd2 := (cheb_dvd_and_val (m + 1) (by omega)).1
  have hden1_pos : 0 < chebDen m :=
    mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hden2_pos : 0 < chebDen (m + 1) :=
    mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  suffices hcross : 500000000000 * chebNum m * chebDen (m + 1) ≤ chebNum (m + 1) * chebDen m by
    have h1 : chebDen m * chebDen (m + 1) * (500000000000 * (chebNum m / chebDen m)) ≤
        chebDen m * chebDen (m + 1) * (chebNum (m + 1) / chebDen (m + 1)) := by
      have hm1 := Nat.mul_div_cancel' hd1
      have hm2 := Nat.mul_div_cancel' hd2
      calc chebDen m * chebDen (m + 1) * (500000000000 * (chebNum m / chebDen m))
          = 500000000000 * (chebDen m * (chebNum m / chebDen m)) * chebDen (m + 1) := by ring
        _ = 500000000000 * chebNum m * chebDen (m + 1) := by rw [hm1]
        _ ≤ chebNum (m + 1) * chebDen m := hcross
        _ = (chebDen (m + 1) * (chebNum (m + 1) / chebDen (m + 1))) * chebDen m := by rw [hm2]
        _ = chebDen m * chebDen (m + 1) * (chebNum (m + 1) / chebDen (m + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (mul_pos hden1_pos hden2_pos)
  have h30 : (30 * (m + 1)).factorial = (30 * m).factorial * ∏ r ∈ Icc 1 30, (30 * m + r) := by
    simpa [mul_add] using factorial_add_eq (30 * m) 30
  have h15 : (15 * (m + 1)).factorial = (15 * m).factorial * ∏ r ∈ Icc 1 15, (15 * m + r) := by
    simpa [mul_add] using factorial_add_eq (15 * m) 15
  have h10 : (10 * (m + 1)).factorial = (10 * m).factorial * ∏ r ∈ Icc 1 10, (10 * m + r) := by
    simpa [mul_add] using factorial_add_eq (10 * m) 10
  have h6 : (6 * (m + 1)).factorial = (6 * m).factorial * ∏ r ∈ Icc 1 6, (6 * m + r) := by
    simpa [mul_add] using factorial_add_eq (6 * m) 6
  have h1 : (m + 1).factorial = m.factorial * (m + 1) := by
    rw [Nat.factorial_succ, mul_comm]
  have hb30 : (30 * m) ^ 30 ≤ ∏ r ∈ Icc 1 30, (30 * m + r) := by
    calc (30 * m) ^ 30 = ∏ _r ∈ Icc 1 30, (30 * m) := by rw [Finset.prod_const, Nat.card_Icc]
      _ ≤ ∏ r ∈ Icc 1 30, (30 * m + r) := Finset.prod_le_prod' fun _ _ => Nat.le_add_right _ _
  have hb15 : (∏ r ∈ Icc 1 15, (15 * m + r)) ≤ (15 * (m + 1)) ^ 15 := by
    calc (∏ r ∈ Icc 1 15, (15 * m + r))
        ≤ ∏ _r ∈ Icc 1 15, (15 * (m + 1)) := Finset.prod_le_prod' fun r hr => by
          have := (mem_Icc.mp hr).2; omega
      _ = (15 * (m + 1)) ^ 15 := by rw [Finset.prod_const, Nat.card_Icc]
  have hb10 : (∏ r ∈ Icc 1 10, (10 * m + r)) ≤ (10 * (m + 1)) ^ 10 := by
    calc (∏ r ∈ Icc 1 10, (10 * m + r))
        ≤ ∏ _r ∈ Icc 1 10, (10 * (m + 1)) := Finset.prod_le_prod' fun r hr => by
          have := (mem_Icc.mp hr).2; omega
      _ = (10 * (m + 1)) ^ 10 := by rw [Finset.prod_const, Nat.card_Icc]
  have hb6 : (∏ r ∈ Icc 1 6, (6 * m + r)) ≤ (6 * (m + 1)) ^ 6 := by
    calc (∏ r ∈ Icc 1 6, (6 * m + r))
        ≤ ∏ _r ∈ Icc 1 6, (6 * (m + 1)) := Finset.prod_le_prod' fun r hr => by
          have := (mem_Icc.mp hr).2; omega
      _ = (6 * (m + 1)) ^ 6 := by rw [Finset.prod_const, Nat.card_Icc]
  have hratio : 500000000000 * ((15 * (m + 1)) ^ 15 * (10 * (m + 1)) ^ 10 * (6 * (m + 1)) ^ 6) ≤
      (30 * m) ^ 30 * (m + 1) := by
    have hm100 : 100 * (m + 1) ≤ 101 * m := by omega
    have hpow30 : (100 * (m + 1)) ^ 30 ≤ (101 * m) ^ 30 := Nat.pow_le_pow_left hm100 30
    rw [mul_pow, mul_pow] at hpow30
    have hconst : 500000000000 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6) * 101 ^ 30 ≤ 30 ^ 30 * 100 ^ 30 := by
      norm_num
    have hmul : 100 ^ 30 * (500000000000 * ((15 * (m + 1)) ^ 15 * (10 * (m + 1)) ^ 10 * (6 * (m + 1)) ^ 6)) ≤
        100 ^ 30 * ((30 * m) ^ 30 * (m + 1)) := by
      calc 100 ^ 30 * (500000000000 * ((15 * (m + 1)) ^ 15 * (10 * (m + 1)) ^ 10 * (6 * (m + 1)) ^ 6))
          = (500000000000 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6)) * (100 ^ 30 * (m + 1) ^ 30) * (m + 1) := by ring
        _ ≤ (500000000000 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6)) * (101 ^ 30 * m ^ 30) * (m + 1) := by
            gcongr
        _ = (500000000000 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6) * 101 ^ 30) * (m ^ 30 * (m + 1)) := by ring
        _ ≤ (30 ^ 30 * 100 ^ 30) * (m ^ 30 * (m + 1)) := by gcongr
        _ = 100 ^ 30 * ((30 * m) ^ 30 * (m + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hprod_bound :
      500000000000 * ((∏ r ∈ Icc 1 15, (15 * m + r)) * (∏ r ∈ Icc 1 10, (10 * m + r)) *
        (∏ r ∈ Icc 1 6, (6 * m + r))) ≤
      (∏ r ∈ Icc 1 30, (30 * m + r)) * (m + 1) := by
    calc 500000000000 * ((∏ r ∈ Icc 1 15, (15 * m + r)) * (∏ r ∈ Icc 1 10, (10 * m + r)) *
            (∏ r ∈ Icc 1 6, (6 * m + r)))
        ≤ 500000000000 * ((15 * (m + 1)) ^ 15 * (10 * (m + 1)) ^ 10 * (6 * (m + 1)) ^ 6) := by
          gcongr
      _ ≤ (30 * m) ^ 30 * (m + 1) := hratio
      _ ≤ (∏ r ∈ Icc 1 30, (30 * m + r)) * (m + 1) := by gcongr
  dsimp only [chebNum, chebDen]
  rw [h30, h15, h10, h6, h1]
  calc 500000000000 * ((30 * m).factorial * m.factorial) *
        ((15 * m).factorial * (∏ r ∈ Icc 1 15, (15 * m + r)) *
          ((10 * m).factorial * (∏ r ∈ Icc 1 10, (10 * m + r))) *
          ((6 * m).factorial * (∏ r ∈ Icc 1 6, (6 * m + r))))
      = ((30 * m).factorial * m.factorial * ((15 * m).factorial * (10 * m).factorial * (6 * m).factorial)) *
        (500000000000 * ((∏ r ∈ Icc 1 15, (15 * m + r)) * (∏ r ∈ Icc 1 10, (10 * m + r)) *
          (∏ r ∈ Icc 1 6, (6 * m + r)))) := by ring
    _ ≤ ((30 * m).factorial * m.factorial * ((15 * m).factorial * (10 * m).factorial * (6 * m).factorial)) *
        ((∏ r ∈ Icc 1 30, (30 * m + r)) * (m + 1)) := by gcongr
    _ = (30 * m).factorial * (∏ r ∈ Icc 1 30, (30 * m + r)) * (m.factorial * (m + 1)) *
        ((15 * m).factorial * (10 * m).factorial * (6 * m).factorial) := by ring

private lemma cheb_pow_ge (m : ℕ) (hm : 100 ≤ m) :
    500000000000 ^ (m - 100) ≤ chebNum m / chebDen m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero]
    have hd := (cheb_dvd_and_val 100 (by decide)).1
    have hnum_pos : 0 < chebNum 100 := mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hden_pos : 0 < chebDen 100 :=
      mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    exact Nat.div_pos (Nat.le_of_dvd hnum_pos hd) hden_pos
  | succ k hk ih =>
    rw [show k + 1 - 100 = (k - 100) + 1 by omega, pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans (cheb_step_ge hk)

private lemma log_sq_le_pow (L : ℕ) (hL : 20 ≤ L) : 900 * (L + 1) ^ 2 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
    calc 900 * (k + 1 + 1) ^ 2 = 900 * (k + 2) ^ 2 := rfl
      _ ≤ 900 * (2 * (k + 1) ^ 2) := Nat.mul_le_mul_left 900 hstep
      _ = 2 * (900 * (k + 1) ^ 2) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma primorial_lower (m : ℕ) (hm : 2 ^ 20 ≤ m) :
    250000000000 ^ (m - 100) ≤
      2 ^ 100 * ∏ p ∈ (Icc 1 (30 * m)).filter Nat.Prime, p := by
  let x := 30 * m
  let N := chebNum m / chebDen m
  have h100 : 100 ≤ m := by omega
  have hN_ge : 500000000000 ^ (m - 100) ≤ N := cheb_pow_ge m h100
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN_ge
  have hval := (cheb_dvd_and_val m (by omega)).2
  have hN_le_psi : N ≤ ∏ p ∈ (Icc 1 x).filter Nat.Prime, p ^ Nat.log p x := by
    have hprod_eq : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
      have h := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hN_pos)
      simpa only [Finsupp.prod, Nat.support_factorization] using h
    have hsub : N.primeFactors ⊆ (Icc 1 x).filter Nat.Prime := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hfp_pos : 0 < N.factorization p := by
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      have hlog_pos : 0 < Nat.log p x := lt_of_lt_of_le hfp_pos (hval p hpr)
      have hpx : p ≤ x := by
        have h1 : p ^ 1 ≤ p ^ Nat.log p x := Nat.pow_le_pow_right hpr.pos hlog_pos
        have h2 : p ^ Nat.log p x ≤ x := Nat.pow_log_le_self p (by dsimp only [x]; omega)
        simpa using h1.trans h2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos, hpx⟩, hpr⟩
    rw [← hprod_eq]
    calc ∏ p ∈ N.primeFactors, p ^ N.factorization p
        ≤ ∏ p ∈ N.primeFactors, p ^ Nat.log p x :=
          Finset.prod_le_prod' fun p hp =>
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
              (hval p (Nat.prime_of_mem_primeFactors hp))
      _ ≤ ∏ p ∈ (Icc 1 x).filter Nat.Prime, p ^ Nat.log p x :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
            Nat.one_le_pow _ _ (mem_filter.mp hp).2.pos
  have hpsi_split :
      (∏ p ∈ (Icc 1 x).filter Nat.Prime, p ^ Nat.log p x) ≤
        (∏ p ∈ (Icc 1 x).filter Nat.Prime, p) * x ^ Nat.sqrt x := by
    have hfac : ∀ p ∈ (Icc 1 x).filter Nat.Prime,
        p ^ Nat.log p x = p * p ^ (Nat.log p x - 1) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hI, hpr⟩
      have hpx : p ≤ x := (mem_Icc.mp hI).2
      have hlog1 : 1 ≤ Nat.log p x := Nat.le_log_of_pow_le hpr.one_lt (by simpa using hpx)
      rw [← pow_succ', Nat.sub_add_cancel hlog1]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
    apply Nat.mul_le_mul_left
    let S := (Icc 1 x).filter Nat.Prime
    let S1 := S.filter (fun p => p ≤ Nat.sqrt x)
    let S2 := S.filter (fun p => ¬ p ≤ Nat.sqrt x)
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ Nat.sqrt x)]
    have hS2 : ∏ p ∈ S2, p ^ (Nat.log p x - 1) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      rcases mem_filter.mp hp with ⟨hpS, hgt⟩
      have hpr := (mem_filter.mp hpS).2
      have hlt : x < p ^ 2 := by
        have : Nat.sqrt x < p := by omega
        have := Nat.lt_succ_sqrt x
        nlinarith
      have hlog_lt : Nat.log p x < 2 := Nat.log_lt_of_lt_pow (by omega) hlt
      have : Nat.log p x - 1 = 0 := by omega
      rw [this, pow_zero]
    rw [hS2, mul_one]
    have hS1_card : S1.card ≤ Nat.sqrt x := by
      have hsub : S1 ⊆ Icc 1 (Nat.sqrt x) := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hpS, hle⟩
        exact mem_Icc.mpr ⟨(mem_filter.mp hpS).2.pos, hle⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    calc ∏ p ∈ S1, p ^ (Nat.log p x - 1)
        ≤ ∏ _p ∈ S1, x := Finset.prod_le_prod' fun p hp => by
          have hpr := (mem_filter.mp (mem_filter.mp hp).1).2
          exact (Nat.pow_le_pow_right hpr.pos (Nat.sub_le _ _)).trans
            (Nat.pow_log_le_self p (by omega))
      _ = x ^ S1.card := by rw [Finset.prod_const]
      _ ≤ x ^ Nat.sqrt x := Nat.pow_le_pow_right (by omega) hS1_card
  have hexcess : x ^ Nat.sqrt x ≤ 2 ^ m := by
    let L := Nat.log 2 x
    have hL20 : 20 ≤ L := Nat.le_log_of_pow_le (by decide) (by dsimp only [x]; omega)
    have hlog_sq := log_sq_le_pow L hL20
    have h2L_le : 2 ^ L ≤ x := Nat.pow_log_le_self 2 (by dsimp only [x]; omega)
    have hsq : (Nat.sqrt x * (L + 1)) ^ 2 ≤ m ^ 2 := by
      have hsqrt_sq : Nat.sqrt x ^ 2 ≤ x := by simpa [sq] using Nat.sqrt_le x
      calc (Nat.sqrt x * (L + 1)) ^ 2 = Nat.sqrt x ^ 2 * (L + 1) ^ 2 := by ring
        _ ≤ x * (L + 1) ^ 2 := Nat.mul_le_mul_right _ hsqrt_sq
        _ = 30 * m * (L + 1) ^ 2 := rfl
        _ ≤ m * m := by
          have h30 : 30 * (L + 1) ^ 2 ≤ m := by
            have : 900 * (L + 1) ^ 2 ≤ 30 * m := hlog_sq.trans h2L_le
            omega
          calc 30 * m * (L + 1) ^ 2 = (30 * (L + 1) ^ 2) * m := by ring
            _ ≤ m * m := Nat.mul_le_mul_right m h30
        _ = m ^ 2 := by ring
    have hmul_le : Nat.sqrt x * (L + 1) ≤ m := by nlinarith
    have hx_lt : x ≤ 2 ^ (L + 1) := (Nat.lt_pow_succ_log_self (by decide) x).le
    calc x ^ Nat.sqrt x ≤ (2 ^ (L + 1)) ^ Nat.sqrt x := Nat.pow_le_pow_left hx_lt _
      _ = 2 ^ ((L + 1) * Nat.sqrt x) := by rw [← pow_mul]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by rwa [mul_comm])
  have hcombined : 500000000000 ^ (m - 100) ≤
      (∏ p ∈ (Icc 1 x).filter Nat.Prime, p) * 2 ^ m :=
    hN_ge.trans (hN_le_psi.trans (hpsi_split.trans (Nat.mul_le_mul_left _ hexcess)))
  have hsplit500 : 500000000000 ^ (m - 100) = 2 ^ (m - 100) * 250000000000 ^ (m - 100) := by
    rw [← mul_pow]; norm_num
  have hpowm : 2 ^ m = 2 ^ (m - 100) * 2 ^ 100 := by
    rw [← pow_add, Nat.sub_add_cancel h100]
  rw [hsplit500, hpowm] at hcombined
  have hcancel : 2 ^ (m - 100) * 250000000000 ^ (m - 100) ≤
      2 ^ (m - 100) * (2 ^ 100 * ∏ p ∈ (Icc 1 x).filter Nat.Prime, p) := by
    linarith [hcombined]
  exact Nat.le_of_mul_le_mul_left hcancel (by positivity)

private lemma geom_sum_99_le (N : ℕ) :
    (∑ j ∈ range N, ((99 : ℝ) / 100) ^ j) ≤ 100 := by
  have h : (∑ j ∈ range N, ((99 : ℝ) / 100) ^ j) = 100 * (1 - ((99 : ℝ) / 100) ^ N) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hpos : (0 : ℝ) ≤ ((99 : ℝ) / 100) ^ N := by positivity
  linarith

private lemma one_le_prod_real {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := h a (mem_insert_self _ _)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => h i (mem_insert_of_mem hi)
    nlinarith

private lemma prod_le_prod_subset_real {s t : Finset ℕ} {f : ℕ → ℝ} (hst : s ⊆ t)
    (h1 : ∀ i ∈ t, 1 ≤ f i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  have hdisj : Disjoint s (t \ s) := Finset.disjoint_sdiff
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union hdisj]
  have hs_pos : (0 : ℝ) ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => le_trans zero_le_one (h1 i (hst hi))
  have hdiff : (1 : ℝ) ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real fun i hi => h1 i (mem_sdiff.mp hi).1
  nlinarith

end A074208R1H2R2H1

theorem OMA.solution : OMA.R_oeis_a074208_R1_H2_R2.H1 := by
  let P : ℕ → Finset ℕ := fun j => (Finset.Ico 3 j).filter Nat.Prime
  let ρ : ℕ → ℝ := fun i => ∑ p ∈ (2 ^ i - 1 : ℕ).primeFactors, (p : ℝ)⁻¹
  let B : ℕ := 2 ^ 33
  let C1 : ℝ := ∏ i ∈ (Finset.Ico 3 B).filter Nat.Prime, max 1 ((ρ i) ^ 8 * (i : ℝ) ^ 7)
  have hC1_ge1 : 1 ≤ C1 := A074208R1H2R2H1.one_le_prod_real fun _ _ => le_max_left _ _
  have hC1_nonneg : 0 ≤ C1 := by linarith
  have hrho_prod : ∀ j : ℕ, (∏ i ∈ P j, ρ i) ^ 8 * (∏ i ∈ P j, (i : ℝ)) ^ 7 ≤ C1 := by
    intro j
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    calc ∏ i ∈ P j, (ρ i) ^ 8 * (i : ℝ) ^ 7
        ≤ ∏ i ∈ P j, if i < B then max 1 ((ρ i) ^ 8 * (i : ℝ) ^ 7) else 1 := by
          refine Finset.prod_le_prod (fun i _ => by
            have hρ : 0 ≤ ρ i := Finset.sum_nonneg fun _ _ => by positivity
            positivity) (fun i hi => ?_)
          by_cases hlt : i < B
          · rw [if_pos hlt]
            exact le_max_right _ _
          · rw [if_neg hlt]
            have hpr := (Finset.mem_filter.mp hi).2
            have h8 := A074208R1H2R2H1.rho_pow_eight_le hpr (by omega)
            have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hpr.pos
            have hi7_nonneg : (0 : ℝ) ≤ (i : ℝ) ^ 7 := pow_nonneg hi_pos.le 7
            have hi_ne : (i : ℝ) ≠ 0 := ne_of_gt hi_pos
            calc (ρ i) ^ 8 * (i : ℝ) ^ 7
                ≤ ((i : ℝ)⁻¹) ^ 7 * (i : ℝ) ^ 7 := mul_le_mul_of_nonneg_right h8 hi7_nonneg
              _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hi_ne, one_pow]
      _ = ∏ i ∈ (P j).filter (· < B), max 1 ((ρ i) ^ 8 * (i : ℝ) ^ 7) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      _ ≤ C1 := by
          have hsub : (P j).filter (· < B) ⊆ (Finset.Ico 3 B).filter Nat.Prime := by
            intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hiP, hlt⟩
            rcases Finset.mem_filter.mp hiP with ⟨hiI, hpr⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hiI).1, hlt⟩, hpr⟩
          exact A074208R1H2R2H1.prod_le_prod_subset_real hsub fun _ _ => le_max_left _ _
  let J0 : ℕ := 30 * 2 ^ 20 + 1
  let K : ℝ := (320 : ℝ) ^ 3030 * (2 : ℝ) ^ 707 * C1
  have hK_nonneg : 0 ≤ K := by positivity
  have htail : ∀ j : ℕ, J0 ≤ j → (2 : ℝ) ^ j * ∏ i ∈ P j, ρ i ≤ (K + 1) * ((99 : ℝ) / 100) ^ j := by
    intro j hj
    let m := (j - 1) / 30
    have hm_big : 2 ^ 20 ≤ m := by dsimp only [m, J0] at *; omega
    have h30m_lt : 30 * m < j := by dsimp only [m]; omega
    have hj_le : j ≤ 30 * (m - 100) + 3030 := by dsimp only [m, J0] at *; omega
    have hprim := A074208R1H2R2H1.primorial_lower m hm_big
    have hP_ge : ∏ p ∈ (Finset.Icc 1 (30 * m)).filter Nat.Prime, p ≤ 2 * ∏ i ∈ P j, i := by
      have hsub : (Finset.Icc 1 (30 * m)).filter Nat.Prime ⊆ insert 2 (P j) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
        have hple : p ≤ 30 * m := (Finset.mem_Icc.mp hI).2
        by_cases h2 : p = 2
        · exact Finset.mem_insert.mpr (Or.inl h2)
        · have hp3 : 3 ≤ p := by have := hpr.two_le; omega
          exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp3, by omega⟩, hpr⟩))
      have h2not : 2 ∉ P j := by
        intro h
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1
        omega
      calc ∏ p ∈ (Finset.Icc 1 (30 * m)).filter Nat.Prime, p
          ≤ ∏ p ∈ insert 2 (P j), p :=
            Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => by
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · decide
              · exact (Finset.mem_filter.mp hp').2.pos
        _ = 2 * ∏ i ∈ P j, i := Finset.prod_insert h2not
    have hP_nat : 250000000000 ^ (m - 100) ≤ 2 ^ 101 * ∏ i ∈ P j, i := by
      calc 250000000000 ^ (m - 100)
          ≤ 2 ^ 100 * ∏ p ∈ (Finset.Icc 1 (30 * m)).filter Nat.Prime, p := hprim
        _ ≤ 2 ^ 100 * (2 * ∏ i ∈ P j, i) := Nat.mul_le_mul_left _ hP_ge
        _ = 2 ^ 101 * ∏ i ∈ P j, i := by ring
    have hP7_nat : 320 ^ (30 * (m - 100)) ≤ 2 ^ 707 * (∏ i ∈ P j, i) ^ 7 := by
      have h7 := Nat.pow_le_pow_left hP_nat 7
      rw [mul_pow, ← pow_mul, ← pow_mul] at h7
      have h707 : 101 * 7 = 707 := by decide
      rw [h707] at h7
      have hbase : 320 ^ 30 ≤ 250000000000 ^ 7 := by norm_num
      calc 320 ^ (30 * (m - 100)) = (320 ^ 30) ^ (m - 100) := by rw [pow_mul]
        _ ≤ (250000000000 ^ 7) ^ (m - 100) := Nat.pow_le_pow_left hbase _
        _ = 250000000000 ^ ((m - 100) * 7) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ 707 * (∏ i ∈ P j, i) ^ 7 := h7
    have h320j_nat : 320 ^ j ≤ 320 ^ 3030 * 2 ^ 707 * (∏ i ∈ P j, i) ^ 7 := by
      calc 320 ^ j ≤ 320 ^ (30 * (m - 100) + 3030) := Nat.pow_le_pow_right (by decide) hj_le
        _ = 320 ^ 3030 * 320 ^ (30 * (m - 100)) := by rw [pow_add, mul_comm]
        _ ≤ 320 ^ 3030 * (2 ^ 707 * (∏ i ∈ P j, i) ^ 7) := Nat.mul_le_mul_left _ hP7_nat
        _ = 320 ^ 3030 * 2 ^ 707 * (∏ i ∈ P j, i) ^ 7 := by ring
    have h320j : (320 : ℝ) ^ j ≤ (320 : ℝ) ^ 3030 * (2 : ℝ) ^ 707 * (∏ i ∈ P j, (i : ℝ)) ^ 7 := by
      have hc : ((320 ^ j : ℕ) : ℝ) ≤ ((320 ^ 3030 * 2 ^ 707 * (∏ i ∈ P j, i) ^ 7 : ℕ) : ℝ) := by
        exact_mod_cast h320j_nat
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] at hc
      exact hc
    have hPprod_pos : (0 : ℝ) < (∏ i ∈ P j, (i : ℝ)) ^ 7 := by
      have hpos : ∀ i ∈ P j, (0 : ℝ) < (i : ℝ) := fun i hi => by
        exact_mod_cast (Finset.mem_filter.mp hi).2.pos
      exact pow_pos (Finset.prod_pos hpos) 7
    have hterm_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ j * ∏ i ∈ P j, ρ i := by
      have : 0 ≤ ∏ i ∈ P j, ρ i := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have h8 : ((2 : ℝ) ^ j * ∏ i ∈ P j, ρ i) ^ 8 ≤ ((K + 1) * ((99 : ℝ) / 100) ^ j) ^ 8 := by
      have h45 : ((2 : ℝ) ^ j * ∏ i ∈ P j, ρ i) ^ 8 ≤ K * ((4 : ℝ) / 5) ^ j := by
        have h320_pos : (0 : ℝ) < (320 : ℝ) ^ j := by positivity
        have hdiv : ((2 : ℝ) ^ j * ∏ i ∈ P j, ρ i) ^ 8 ≤ (256 : ℝ) ^ j * K / (320 : ℝ) ^ j := by
          rw [le_div_iff₀ h320_pos]
          have hcoef_nonneg : (0 : ℝ) ≤ (320 : ℝ) ^ 3030 * (2 : ℝ) ^ 707 :=
            mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
          have hstep1 : (∏ i ∈ P j, ρ i) ^ 8 * (320 : ℝ) ^ j ≤ K := by
            calc (∏ i ∈ P j, ρ i) ^ 8 * (320 : ℝ) ^ j
                ≤ (∏ i ∈ P j, ρ i) ^ 8 * ((320 : ℝ) ^ 3030 * (2 : ℝ) ^ 707 * (∏ i ∈ P j, (i : ℝ)) ^ 7) :=
                  mul_le_mul_of_nonneg_left h320j (by positivity)
              _ = ((320 : ℝ) ^ 3030 * (2 : ℝ) ^ 707) * ((∏ i ∈ P j, ρ i) ^ 8 * (∏ i ∈ P j, (i : ℝ)) ^ 7) := by
                  rw [mul_left_comm]
              _ ≤ ((320 : ℝ) ^ 3030 * (2 : ℝ) ^ 707) * C1 :=
                  mul_le_mul_of_nonneg_left (hrho_prod j) hcoef_nonneg
          have h28 : ((2 : ℝ) ^ j) ^ 8 = (256 : ℝ) ^ j := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [mul_pow, h28, mul_assoc]
          exact mul_le_mul_of_nonneg_left hstep1 (by positivity)
        calc ((2 : ℝ) ^ j * ∏ i ∈ P j, ρ i) ^ 8
            ≤ (256 : ℝ) ^ j * K / (320 : ℝ) ^ j := hdiv
          _ = K * ((256 : ℝ) / 320) ^ j := by rw [div_pow]; ring
          _ = K * ((4 : ℝ) / 5) ^ j := by norm_num
      have hK8 : K ≤ (K + 1) ^ 8 := by
        have h1 : K ≤ K + 1 := le_add_of_nonneg_right zero_le_one
        have h2 : (1 : ℝ) ≤ K + 1 := le_add_of_nonneg_left hK_nonneg
        calc K ≤ K + 1 := h1
          _ = (K + 1) ^ 1 := (pow_one _).symm
          _ ≤ (K + 1) ^ 8 := pow_le_pow_right₀ h2 (by decide)
      have h99 : (4 : ℝ) / 5 ≤ ((99 : ℝ) / 100) ^ 8 := by norm_num
      calc ((2 : ℝ) ^ j * ∏ i ∈ P j, ρ i) ^ 8
          ≤ K * ((4 : ℝ) / 5) ^ j := h45
        _ ≤ (K + 1) ^ 8 * (((99 : ℝ) / 100) ^ 8) ^ j := by
            exact mul_le_mul hK8 (pow_le_pow_left₀ (by norm_num) h99 j) (by positivity) (by positivity)
        _ = ((K + 1) * ((99 : ℝ) / 100) ^ j) ^ 8 := by
            rw [mul_pow, ← pow_mul, mul_comm 8 j, pow_mul]
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) h8
  let head : ℝ := ∑ j ∈ Finset.Ico 3 J0, (2 : ℝ) ^ j * ∏ i ∈ P j, ρ i
  have hhead_nonneg : 0 ≤ head := Finset.sum_nonneg fun j _ => by
    have : 0 ≤ ∏ i ∈ P j, ρ i := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    positivity
  refine ⟨head + 100 * (K + 1), by positivity, fun N => ?_⟩
  change (∑ j ∈ Finset.Icc 3 N, (2 : ℝ) ^ j * ∏ i ∈ P j, ρ i) ≤ head + 100 * (K + 1)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 3 N) (fun j => j < J0)]
  have hpart1 :
      (∑ j ∈ (Finset.Icc 3 N).filter (fun j => j < J0), (2 : ℝ) ^ j * ∏ i ∈ P j, ρ i) ≤ head := by
    have hsub : (Finset.Icc 3 N).filter (fun j => j < J0) ⊆ Finset.Ico 3 J0 := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hI, hlt⟩
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hI).1, hlt⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
      have : 0 ≤ ∏ i ∈ P j, ρ i := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      positivity
  have hpart2 :
      (∑ j ∈ (Finset.Icc 3 N).filter (fun j => ¬ j < J0), (2 : ℝ) ^ j * ∏ i ∈ P j, ρ i) ≤
        100 * (K + 1) := by
    calc (∑ j ∈ (Finset.Icc 3 N).filter (fun j => ¬ j < J0), (2 : ℝ) ^ j * ∏ i ∈ P j, ρ i)
        ≤ ∑ j ∈ (Finset.Icc 3 N).filter (fun j => ¬ j < J0), (K + 1) * ((99 : ℝ) / 100) ^ j :=
          Finset.sum_le_sum fun j hj => htail j (by have := (Finset.mem_filter.mp hj).2; omega)
      _ ≤ ∑ j ∈ Finset.range (N + 1), (K + 1) * ((99 : ℝ) / 100) ^ j := by
          have hsub : (Finset.Icc 3 N).filter (fun j => ¬ j < J0) ⊆ Finset.range (N + 1) := by
            intro j hj
            have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
            exact Finset.mem_range.mpr (by omega)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (K + 1) * ∑ j ∈ Finset.range (N + 1), ((99 : ℝ) / 100) ^ j := by rw [← Finset.mul_sum]
      _ ≤ (K + 1) * 100 := mul_le_mul_of_nonneg_left (A074208R1H2R2H1.geom_sum_99_le (N + 1)) (by positivity)
      _ = 100 * (K + 1) := by ring
  linarith
