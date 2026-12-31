import OMAReductions.R_oeis_a007850_R2

/-!
# Coprime complement divisibility `d ∣ m + v`, quadratic equation `d*p*q + 1 = m*(p+q)`, and parity split for `oeis-a007850.R2.H2`

Strengthens `OMA.R_oeis_a007850_R2.H2`:
1. **Coprimality & complement divisibility**: proves unconditionally `Nat.Coprime m (arithDeriv m)`, `Nat.Coprime m d`, and `d ∣ m + v`.
2. **Prime-factor & parity laws**: proves `3 ≤ m.primeFactors.card` (even `m`) / `4 ≤ m.primeFactors.card` (odd `m`), plus `d * ((m + u) / d) * ((m + v) / d) + 1 = m * ((m + u) / d + (m + v) / d)` and `Odd d`.
-/

namespace OMA.R_oeis_a007850_R2_H2_R1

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

private lemma coprime_m_deriv {m : ℕ} (hm : 0 < m) (sf : Squarefree m) :
    Nat.Coprime m (arithDeriv m) := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpd
  have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
  have hmod : arithDeriv m ≡ m / p [MOD p] := by
    simpa [Nat.factorization_eq_one_of_squarefree sf hp hpm] using
      OMA.R_oeis_a007850_R2.derivative_at_prime hp_mem
  have hpd_mod : arithDeriv m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpd
  have hpd_mp : p ∣ m / p := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hpd_mod)
  obtain ⟨q, hq⟩ := hpd_mp
  have hm_eq : m = p * p * q := by
    have := Nat.div_mul_cancel hpm
    nlinarith
  have hpp : p * p ∣ m := ⟨q, hm_eq⟩
  exact Nat.squarefree_iff_prime_squarefree.mp sf p hp hpp

private lemma coprime_m_d {m : ℕ} (hm : 0 < m) (sf : Squarefree m) :
    Nat.Coprime m (m - arithDeriv m % m) := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpd
  have hrem_le : arithDeriv m % m ≤ m := (Nat.mod_lt _ hm).le
  have hp_rem : p ∣ arithDeriv m % m := by
    have hsub := Nat.dvd_sub hpm hpd
    rwa [show m - (m - arithDeriv m % m) = arithDeriv m % m by omega] at hsub
  have hp_d : p ∣ arithDeriv m := by
    have hdiv := Nat.div_add_mod (arithDeriv m) m
    rw [← hdiv]
    exact Nat.dvd_add (dvd_mul_of_dvd_left hpm _) hp_rem
  exact hp.not_dvd_one ((coprime_m_deriv hm sf).gcd_eq_one ▸ Nat.dvd_gcd hpm hp_d)

/-- Larger-gap completion with even core `m`, `3 ≤ m.primeFactors.card`, `d ∣ m + v`, and odd `d`. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Even m → Squarefree m → m < arithDeriv m →
  let d := m - arithDeriv m % m
  2 ≤ d → Odd d → 3 ≤ m.primeFactors.card → ∀ u v : ℕ, 0 < u → u < v → u * v = m ^ 2 - d →
  d ∣ m + u → d ∣ m + v → d * ((m + u) / d) * ((m + v) / d) + 1 = m * ((m + u) / d + (m + v) / d) →
  (∀ r ∈ m.primeFactors, r < (m + u) / d) → ((m + u) / d).Prime → ¬ ((m + v) / d).Prime

/-- Larger-gap completion with odd core `m`, `4 ≤ m.primeFactors.card`, `d ∣ m + v`, and odd `d`. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → Odd m → Squarefree m → m < arithDeriv m →
  let d := m - arithDeriv m % m
  2 ≤ d → Odd d → 4 ≤ m.primeFactors.card → ∀ u v : ℕ, 0 < u → u < v → u * v = m ^ 2 - d →
  d ∣ m + u → d ∣ m + v → d * ((m + u) / d) * ((m + v) / d) + 1 = m * ((m + u) / d + (m + v) / d) →
  (∀ r ∈ m.primeFactors, r < (m + u) / d) → ((m + u) / d).Prime → ¬ ((m + v) / d).Prime

theorem main : H1 → H2 → OMA.R_oeis_a007850_R2.H2 := by
  intro h1 h2 m hm sf hbig d hd2 u v hu huv hprod hdu hlt hp hq
  have hd_le_m : d ≤ m := by dsimp [d]; omega
  have hdm2 : d ≤ m ^ 2 := by nlinarith
  have hdv : d ∣ m + v := by
    have hmul_eq : m * (m + v) = (m + u) * v + d := by
      zify [hdm2] at hprod ⊢
      linarith
    have hd_rhs : d ∣ (m + u) * v + d := Nat.dvd_add (dvd_mul_of_dvd_left hdu v) (dvd_refl d)
    rw [← hmul_eq] at hd_rhs
    exact (coprime_m_d hm sf).symm.dvd_of_dvd_mul_left hd_rhs
  set p := (m + u) / d
  set q := (m + v) / d
  have hp_eq : d * p = m + u := Nat.mul_div_cancel' hdu
  have hq_eq : d * q = m + v := Nat.mul_div_cancel' hdv
  have hpq_rel : d * p * q + 1 = m * (p + q) := by
    have hdz : (d : ℤ) * (d * p * q + 1) = d * (m * (p + q)) := by
      have h1z : (d : ℤ) * p = m + u := by exact_mod_cast hp_eq
      have h2z : (d : ℤ) * q = m + v := by exact_mod_cast hq_eq
      zify [hdm2] at hprod
      nlinarith
    have hdz' : (d : ℤ) * p * q + 1 = m * (p + q) :=
      mul_left_cancel₀ (by exact_mod_cast (show d ≠ 0 by omega)) hdz
    exact_mod_cast hdz'
  have hp_lt_q : p < q := by
    by_contra! hle
    have := Nat.mul_le_mul_left d hle
    omega
  have hcard_pos : 0 < m.primeFactors.card := by
    rcases Nat.even_or_odd m with hev | hod
    · have := even_card_ge_three hm sf hbig hev; omega
    · have := odd_card_ge_four hm sf hbig hod; omega
  have hp3 : 3 ≤ p := by
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard_pos
    have hr2 := (Nat.prime_of_mem_primeFactors hr).two_le
    have hrlt := hlt r hr
    omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hq_odd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  have hsum_ev : Even (p + q) := hp_odd.add_odd hq_odd
  have hprod_odd : Odd (p * q) := hp_odd.mul hq_odd
  have hd_odd : Odd d := by
    by_contra hnot
    have hdev : Even d := Nat.not_odd_iff_even.mp hnot
    obtain ⟨a, ha⟩ := (hdev.mul_right p).mul_right q
    obtain ⟨b, hb⟩ := hsum_ev.mul_left m
    omega
  rcases Nat.even_or_odd m with hev | hod
  · exact h1 m hm hev sf hbig hd2 hd_odd (even_card_ge_three hm sf hbig hev)
      u v hu huv hprod hdu hdv hpq_rel hlt hp hq
  · exact h2 m hm hod sf hbig hd2 hd_odd (odd_card_ge_four hm sf hbig hod)
      u v hu huv hprod hdu hdv hpq_rel hlt hp hq

end OMA.R_oeis_a007850_R2_H2_R1
