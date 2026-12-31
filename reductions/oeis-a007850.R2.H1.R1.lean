import OMAReductions.R_oeis_a007850_R2

/-!
# Arithmetic-derivative lower bound, factor-count minimum, and `(u, v)` parity forcing for `oeis-a007850.R2.H1`

Strengthens `OMA.R_oeis_a007850_R2.H1` (unit gap `d = 1`, `u * v = m ^ 2 - 1`):
1. **Derivative lower bound**: proves unconditionally `2 * m - 1 ≤ arithDeriv m` from `m < arithDeriv m` and `m - arithDeriv m % m = 1`.
2. **Prime-factor lower bounds**: proves unconditionally `3 ≤ m.primeFactors.card` when `Even m` (`H1`) and `4 ≤ m.primeFactors.card` when `Odd m` (`H2`).
3. **Forced parity of `(u, v)`**: proves `Odd u ∧ Odd v` when `Even m`, and `Even u ∧ Even v` when `Odd m`.
-/

namespace OMA.R_oeis_a007850_R2_H1_R1

open OMA.S_oeis_a007850

private lemma deriv_sf {m : ℕ} (sf : Squarefree m) :
    arithDeriv m = ∑ p ∈ m.primeFactors, m / p := by
  apply Finset.sum_congr rfl
  intro p hp
  simp [Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

private lemma deriv_ratio {m : ℕ} (sf : Squarefree m) :
    (arithDeriv m : ℚ) = (∑ p ∈ m.primeFactors, (1 / (p : ℚ))) * m := by
  rw [deriv_sf sf, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpos : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) hpos]
  ring

private lemma even_card_ge_three {m : ℕ} (hm : 0 < m) (sf : Squarefree m)
    (hbig : m < arithDeriv m) (hev : Even m) : 3 ≤ m.primeFactors.card := by
  by_contra! hcard
  have h2m : 2 ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hev, hm.ne'⟩
  let S := m.primeFactors.erase 2
  have hScard : S.card ≤ 1 := by
    have := Finset.card_erase_add_one h2m
    change (m.primeFactors.erase 2).card ≤ 1
    omega
  have hsum_S : ∑ p ∈ S, (1 / (p : ℚ)) ≤ S.card * (1 / 3 : ℚ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hp_prime := Nat.prime_of_mem_primeFactors hmem
    have hp3 : (3 : ℚ) ≤ p := by
      have := hp_prime.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    exact one_div_le_one_div_of_le (by norm_num) hp3
  have hsum_all : (∑ p ∈ m.primeFactors, (1 / (p : ℚ))) ≤ 5 / 6 := by
    rw [← Finset.add_sum_erase m.primeFactors (fun p => (1 / (p : ℚ))) h2m]
    have hSc : (S.card : ℚ) ≤ 1 := by exact_mod_cast hScard
    linarith [hsum_S]
  have hrat := deriv_ratio sf
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast hm
  have hlt_q : (m : ℚ) < arithDeriv m := by exact_mod_cast hbig
  nlinarith

private lemma odd_card_ge_four {m : ℕ} (hm : 0 < m) (sf : Squarefree m)
    (hbig : m < arithDeriv m) (hod : Odd m) : 4 ≤ m.primeFactors.card := by
  by_contra! hcard
  have h2_not : 2 ∉ m.primeFactors := fun h =>
    (Nat.not_even_iff_odd.mpr hod) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  have hp_ge3 : ∀ p ∈ m.primeFactors, 3 ≤ p := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := fun h => h2_not (h ▸ hp)
    have := hpr.two_le
    omega
  have hp_ge5 : ∀ p ∈ m.primeFactors, p ≠ 3 → 5 ≤ p := fun p hp hne3 => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h3 := hp_ge3 p hp
    have hne4 : p ≠ 4 := fun h => by subst h; revert hpr; decide
    omega
  have hsum_all : (∑ p ∈ m.primeFactors, (1 / (p : ℚ))) ≤ 11 / 15 := by
    by_cases h3m : 3 ∈ m.primeFactors
    · let S := m.primeFactors.erase 3
      have hScard : S.card ≤ 2 := by
        have := Finset.card_erase_add_one h3m
        change (m.primeFactors.erase 3).card ≤ 2
        omega
      have hsum_S : ∑ p ∈ S, (1 / (p : ℚ)) ≤ S.card * (1 / 5 : ℚ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
        have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast hp_ge5 p hmem hne
        exact one_div_le_one_div_of_le (by norm_num) hp5
      rw [← Finset.add_sum_erase m.primeFactors (fun p => (1 / (p : ℚ))) h3m]
      have hSc : (S.card : ℚ) ≤ 2 := by exact_mod_cast hScard
      linarith [hsum_S]
    · have hsum_S : ∑ p ∈ m.primeFactors, (1 / (p : ℚ)) ≤ m.primeFactors.card * (1 / 5 : ℚ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        have hne3 : p ≠ 3 := fun h => h3m (h ▸ hp)
        have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast hp_ge5 p hp hne3
        exact one_div_le_one_div_of_le (by norm_num) hp5
      have hmc : (m.primeFactors.card : ℚ) ≤ 3 := by
        exact_mod_cast (show m.primeFactors.card ≤ 3 by omega)
      linarith [hsum_S]
  have hrat := deriv_ratio sf
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast hm
  have hlt_q : (m : ℚ) < arithDeriv m := by exact_mod_cast hbig
  nlinarith

/-- Unit-gap completion with even core `m`, `3 ≤ m.primeFactors.card`, and odd `u, v`. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Even m → Squarefree m → 2 * m - 1 ≤ arithDeriv m →
  m - arithDeriv m % m = 1 → 3 ≤ m.primeFactors.card →
  ∀ u v : ℕ, 0 < u → u < v → Odd u → Odd v → u * v = m ^ 2 - 1 →
  (∀ r ∈ m.primeFactors, r < m + u) → (m + u).Prime → ¬ (m + v).Prime

/-- Unit-gap completion with odd core `m`, `4 ≤ m.primeFactors.card`, and even `u, v`. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → Odd m → Squarefree m → 2 * m - 1 ≤ arithDeriv m →
  m - arithDeriv m % m = 1 → 4 ≤ m.primeFactors.card →
  ∀ u v : ℕ, 0 < u → u < v → Even u → Even v → u * v = m ^ 2 - 1 →
  (∀ r ∈ m.primeFactors, r < m + u) → (m + u).Prime → ¬ (m + v).Prime

theorem main : H1 → H2 → OMA.R_oeis_a007850_R2.H1 := by
  intro h1 h2 m hm sf hbig hd1 u v hu huv hprod hlt hpu hpv
  have hrem_lt : arithDeriv m % m < m := Nat.mod_lt _ hm
  have hmod1 : arithDeriv m % m = m - 1 := by omega
  have hge2m : 2 * m - 1 ≤ arithDeriv m := by
    have hdiv := Nat.div_add_mod (arithDeriv m) m
    have hq_ge1 : 1 ≤ arithDeriv m / m := Nat.div_pos hbig.le hm
    have hm_le : m ≤ m * (arithDeriv m / m) := Nat.le_mul_of_pos_right m hq_ge1
    omega
  rcases Nat.even_or_odd m with hev | hod
  · have hcard := even_card_ge_three hm sf hbig hev
    have huv_odd : Odd u ∧ Odd v := by
      have hm_sq_odd : Odd (m ^ 2 - 1) := by
        obtain ⟨k, hk⟩ := hev
        have hm2 : 2 ≤ m := by omega
        have hk1 : 1 ≤ k := by omega
        refine ⟨2 * k * k - 1, ?_⟩
        zify [show 1 ≤ m ^ 2 by nlinarith, show 1 ≤ 2 * k * k by nlinarith]
        rw [show m = 2 * k by omega]
        push_cast
        ring
      rw [← hprod] at hm_sq_odd
      refine ⟨by by_contra h; exact (Nat.not_even_iff_odd.mpr hm_sq_odd) ((Nat.not_odd_iff_even.mp h).mul_right v),
        by by_contra h; exact (Nat.not_even_iff_odd.mpr hm_sq_odd) ((Nat.not_odd_iff_even.mp h).mul_left u)⟩
    exact h1 m hm hev sf hge2m hd1 hcard u v hu huv huv_odd.1 huv_odd.2 hprod hlt hpu hpv
  · have hcard := odd_card_ge_four hm sf hbig hod
    have hmu_ge3 : 3 ≤ m + u := by
      have hcard_pos : 0 < m.primeFactors.card := by omega
      obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard_pos
      have hr2 := (Nat.prime_of_mem_primeFactors hr).two_le
      have hrlt := hlt r hr
      omega
    have hmv_ge3 : 3 ≤ m + v := by omega
    have hmu_odd : Odd (m + u) := Nat.odd_iff.mpr (hpu.eq_two_or_odd.resolve_left (by omega))
    have hmv_odd : Odd (m + v) := Nat.odd_iff.mpr (hpv.eq_two_or_odd.resolve_left (by omega))
    have hu_ev : Even u := by
      obtain ⟨a, ha⟩ := hod
      obtain ⟨b, hb⟩ := hmu_odd
      exact ⟨b - a, by omega⟩
    have hv_ev : Even v := by
      obtain ⟨a, ha⟩ := hod
      obtain ⟨b, hb⟩ := hmv_odd
      exact ⟨b - a, by omega⟩
    exact h2 m hm hod sf hge2m hd1 hcard u v hu huv hu_ev hv_ev hprod hlt hpu hpv

end OMA.R_oeis_a007850_R2_H1_R1
