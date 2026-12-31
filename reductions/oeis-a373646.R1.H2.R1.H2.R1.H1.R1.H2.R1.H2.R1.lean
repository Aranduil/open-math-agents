import OMAReductions.R_oeis_a373646_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Split the small-core residual `u ≤ 225` of A373646 by eliminating `u = 1`
(`32*n + 49 = p^2`) unconditionally and splitting `u > 1` into `u.Prime` (`H1`)
and `¬ u.Prime` (`H2`).

For `u = 1`, `p` is odd with `p^2 ≡ 17 (mod 32)`, so `p ≡ 7` or `9 (mod 16)`,
and `3 ∤ p` since `¬ 9 ∣ p^2`. Writing `t = 16*k - 7`, we have
`32 * (n - k*(8*k-7)) = p^2 - t^2`. Choosing a practical `a` of the form
`2^j`, `3*2^(j-1)`, `5*2^(j-2)`, or `7*2^(j-3)` makes `n - k*(8*k-7) = a*(p-8*a)`
practical directly.
-/

namespace OMA.R_oeis_a373646_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a373646 OMA.R_oeis_a373646_R1_H2_R1 OMA.R_oeis_a373646_R1_H2_R1_H2_R1

lemma practical_imp_gap {m : ℕ} (hm : IsPractical m) :
    ∀ d : ℕ, d ∣ m → 1 < d → d.minFac ≤ (∑ i ∈ (m / d).divisors, i) + 1 := by
  intro d hd hd1
  have hpos : 0 < m := hm.1
  have hq : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : d.minFac ∣ d := Nat.minFac_dvd d
  have hqle : d.minFac ≤ m :=
    (Nat.le_of_dvd (by omega) hqd).trans (Nat.le_of_dvd hpos hd)
  obtain ⟨s, hsub, hsum⟩ := hm.2 (d.minFac - 1) (by omega)
  have hs' : s ⊆ (m / d).divisors := by
    intro i hi
    have hi' := Nat.mem_divisors.mp (hsub hi)
    have hile : i ≤ d.minFac - 1 :=
      (Finset.single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi).trans_eq hsum
    have hilt : i < d.minFac := by have := hq.two_le; omega
    have hcop : Nat.Coprime i d := by
      refine Nat.coprime_of_dvd fun r hr hri hrd => ?_
      have hmin : d.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hrd
      have hrle : r ≤ i := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hi'.1 hpos) hri
      omega
    have hmd_dvd : i ∣ m / d := by
      have heq : m = d * (m / d) := (Nat.mul_div_cancel' hd).symm
      exact hcop.dvd_of_dvd_mul_left (heq ▸ hi'.1)
    have hmd_ne : m / d ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hd
      rw [h0, mul_zero] at this
      omega
    exact Nat.mem_divisors.mpr ⟨hmd_dvd, hmd_ne⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hs'
  rw [hsum] at hle
  have := hq.two_le
  omega

lemma exists_pow_two_interval (v : ℕ) (hv : 1 < v) :
    ∃ j : ℕ, 2^j < v ∧ v ≤ 2^(j + 1) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases h2 : v ≤ 2
    · exact ⟨0, by norm_num; omega, by norm_num; omega⟩
    · have hhalf : 1 < (v + 1) / 2 := by omega
      obtain ⟨j, hlo, hhi⟩ := ih ((v + 1) / 2) (by omega) hhalf
      refine ⟨j + 1, ?_, ?_⟩
      · have h1 : 2 * 2^j < v := by omega
        simpa [pow_succ, mul_comm] using h1
      · have h1 : v ≤ 2 * 2^(j + 1) := by omega
        simpa [pow_succ, mul_comm] using h1

lemma diff_eq_of_u_one {n p k a : ℕ} (hu : 32 * n + 49 = p^2)
    (hk : 1 ≤ k) (ha_pos : 0 < a) (ha : 8 * a < p)
    (hsub : 16 * k - 7 = 16 * a - p ∨ 16 * k - 7 = p - 16 * a) :
    k * (8 * k - 7) < n ∧ n - k * (8 * k - 7) = a * (p - 8 * a) := by
  have hk_val : 32 * (k * (8 * k - 7)) + 49 = (16 * k - 7)^2 := by
    have hv := val_poly k
    have h7 : 7 ≤ 16 * k := by omega
    zify [h7] at hv ⊢
    nlinarith [hv]
  have ht_lt : 16 * k - 7 < p := by
    rcases hsub with h | h
    · rw [h]; omega
    · rw [h]; omega
  have hsq_lt : (16 * k - 7)^2 < p^2 := Nat.pow_lt_pow_left ht_lt (by decide)
  have hlt : k * (8 * k - 7) < n := by linarith
  refine ⟨hlt, ?_⟩
  have h32 : 32 * (n - k * (8 * k - 7)) = 32 * (a * (p - 8 * a)) := by
    have hpa : 8 * a ≤ p := ha.le
    rcases hsub with hsub' | hsub'
    · have h16 : p ≤ 16 * a := by
        by_contra! h
        omega
      zify [hlt.le, hpa, h16] at hu hk_val hsub' ⊢
      nlinarith [hu, hk_val, hsub']
    · have h16 : 16 * a ≤ p := by
        by_contra! h
        omega
      zify [hlt.le, hpa, h16] at hu hk_val hsub' ⊢
      nlinarith [hu, hk_val, hsub']
  omega

lemma u_one_mod16_7 (p : ℕ) (hp_lo : 16533 ≤ p) (hm : p % 16 = 7) :
    ∃ a k : ℕ, 1 ≤ k ∧ 0 < a ∧ 8 * a < p ∧ 16 * k - 7 = 16 * a - p ∧ IsPractical (a * (p - 8 * a)) := by
  obtain ⟨r, hrlo, hrhi⟩ := exists_pow_two_interval p (by omega)
  have hr14 : 14 ≤ r := by
    by_contra! h
    have : 2^(r + 1) ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let j := r - 3
  have hj11 : 11 ≤ j := by dsimp [j]; omega
  have hpow_lo : 8 * 2^j < p := by
    have : 2^r = 8 * 2^j := by
      have : r = j + 3 := by dsimp [j]; omega
      rw [this, pow_add]; norm_num; ring
    omega
  have hpow_hi : p ≤ 16 * 2^j := by
    have : 2^(r + 1) = 16 * 2^j := by
      have : r + 1 = j + 4 := by dsimp [j]; omega
      rw [this, pow_add]; norm_num; ring
    omega
  have h2j_big : 2048 ≤ 2^j := by
    have : 2^11 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj11
    omega
  by_cases h10 : p ≤ 10 * 2^j
  · let a := 2^j
    let k := (16 * a - p + 7) / 16
    have hk_eq : 16 * k - 7 = 16 * a - p := by dsimp [k, a]; omega
    have hk_pos : 1 ≤ k := by dsimp [k, a]; omega
    have hprac : IsPractical (a * (p - 8 * a)) := by
      exact extend_small (practical_two_pow j) (by dsimp [a]; omega) (by dsimp [a]; omega)
    exact ⟨a, k, hk_pos, by dsimp [a]; positivity, by dsimp [a]; omega, hk_eq, hprac⟩
  by_cases h12 : p ≤ 12 * 2^j
  · have h2e : 2^j = 4 * 2^(j - 2) := by
      have : j = (j - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      norm_num; ring
    let a := 2^(j - 2) * 5
    let k := (16 * a - p + 7) / 16
    have ha_prac : IsPractical a :=
      extend_small (practical_two_pow (j - 2)) (by decide) (by omega)
    have h8a : 8 * a = 10 * 2^j := by dsimp [a]; omega
    have h10a : 10 * a = 50 * 2^(j - 2) := by dsimp [a]; ring
    have hk_eq : 16 * k - 7 = 16 * a - p := by dsimp [k]; omega
    have hk_pos : 1 ≤ k := by dsimp [k]; omega
    have hprac : IsPractical (a * (p - 8 * a)) :=
      extend_small ha_prac (by omega) (by omega)
    exact ⟨a, k, hk_pos, by dsimp [a]; positivity, by omega, hk_eq, hprac⟩
  · have h2e : 2^j = 2 * 2^(j - 1) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, pow_add]
      norm_num; ring
    let a := 2^(j - 1) * 3
    let k := (16 * a - p + 7) / 16
    have ha_prac : IsPractical a :=
      extend_small (practical_two_pow (j - 1)) (by decide) (by omega)
    have h8a : 8 * a = 12 * 2^j := by dsimp [a]; omega
    have h16dvd : 16 ∣ 16 * 2^j := dvd_mul_right 16 _
    have hp_le : p ≤ 16 * 2^j - 9 := by omega
    have hk_eq : 16 * k - 7 = 16 * a - p := by dsimp [k]; omega
    have hk_pos : 1 ≤ k := by dsimp [k]; omega
    have hsig : ∑ i ∈ a.divisors, i = 4 * 2^j - 4 := by
      rw [show a = 2^(j - 1) * 3 from rfl, sigma_scaled (j - 1) 3 (by decide)]
      rw [show (∑ i ∈ (3 : ℕ).divisors, i) = 4 by decide]
      omega
    have hprac : IsPractical (a * (p - 8 * a)) := by
      apply practical_mul ha_prac (by omega)
      rw [hsig]; omega
    exact ⟨a, k, hk_pos, by dsimp [a]; positivity, by omega, hk_eq, hprac⟩

lemma u_one_mod16_9 (p : ℕ) (hp_lo : 16533 ≤ p) (hm : p % 16 = 9) (h3p : ¬ 3 ∣ p) :
    ∃ a k : ℕ, 1 ≤ k ∧ 0 < a ∧ 8 * a < p ∧ 16 * k - 7 = p - 16 * a ∧ IsPractical (a * (p - 8 * a)) := by
  obtain ⟨r, hrlo, hrhi⟩ := exists_pow_two_interval p (by omega)
  have hr14 : 14 ≤ r := by
    by_contra! h
    have : 2^(r + 1) ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let j := r - 4
  have hj10 : 10 ≤ j := by dsimp [j]; omega
  have hpow_lo : 16 * 2^j < p := by
    have : 2^r = 16 * 2^j := by
      have : r = j + 4 := by dsimp [j]; omega
      rw [this, pow_add]; norm_num; ring
    omega
  have hpow_hi : p ≤ 32 * 2^j := by
    have : 2^(r + 1) = 32 * 2^j := by
      have : r + 1 = j + 5 := by dsimp [j]; omega
      rw [this, pow_add]; norm_num; ring
    omega
  have h2j_big : 1024 ≤ 2^j := by
    have : 2^10 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj10
    omega
  have hp_le : p ≤ 32 * 2^j - 7 := by omega
  by_cases hd3 : 3 ∣ p - 8 * 2^j
  · let a := 2^j
    let k := (p - 16 * a + 7) / 16
    have hk_eq : 16 * k - 7 = p - 16 * a := by dsimp [k, a]; omega
    have hk_pos : 1 ≤ k := by dsimp [k, a]; omega
    have hprac : IsPractical (a * (p - 8 * a)) := by
      obtain ⟨y, hy⟩ := hd3
      have hy_pos : 0 < y := by dsimp [a] at *; omega
      have h3a : IsPractical (a * 3) :=
        extend_small (practical_two_pow j) (by decide) (by dsimp [a]; omega)
      have hsig : ∑ i ∈ (a * 3).divisors, i = 8 * 2^j - 4 := by
        rw [show a = 2^j from rfl, sigma_scaled j 3 (by decide)]
        rw [show (∑ i ∈ (3 : ℕ).divisors, i) = 4 by decide]
        omega
      rw [show p - 8 * a = 3 * y by dsimp [a]; exact hy, ← mul_assoc]
      apply practical_mul h3a hy_pos
      rw [hsig]; dsimp [a] at *; omega
    exact ⟨a, k, hk_pos, by dsimp [a]; positivity, by dsimp [a]; omega, hk_eq, hprac⟩
  by_cases h20 : p ≤ 20 * 2^j
  · have h2e : 2^j = 8 * 2^(j - 3) := by
      have : j = (j - 3) + 3 := by omega
      conv_lhs => rw [this, pow_add]
      norm_num; ring
    let a := 2^(j - 3) * 7
    let k := (p - 16 * a + 7) / 16
    have h8a : 8 * a = 7 * 2^j := by dsimp [a]; omega
    have h16a : 16 * a = 14 * 2^j := by dsimp [a]; omega
    have hd3' : 3 ∣ p - 8 * a := by
      have h3n : p % 3 ≠ 0 := fun h => h3p (Nat.dvd_of_mod_eq_zero h)
      have h3pow : (2^j) % 3 ≠ 0 := fun h =>
        absurd ((by decide : Nat.Prime 3).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)) (by decide)
      have hnd : (p - 8 * 2^j) % 3 ≠ 0 := fun h => hd3 (Nat.dvd_of_mod_eq_zero h)
      have hle8 : 8 * 2^j ≤ p := by omega
      have hle7 : 7 * 2^j ≤ p := by omega
      rw [h8a]
      have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by omega
      have h2_mod : (2^j) % 3 = 1 ∨ (2^j) % 3 = 2 := by omega
      rcases hp_mod with hp1 | hp2 <;> rcases h2_mod with h1 | h2
      · exact Nat.dvd_of_mod_eq_zero (by omega)
      · exfalso; apply hd3; exact Nat.dvd_of_mod_eq_zero (by omega)
      · exfalso; apply hd3; exact Nat.dvd_of_mod_eq_zero (by omega)
      · exact Nat.dvd_of_mod_eq_zero (by omega)
    have hk_eq : 16 * k - 7 = p - 16 * a := by dsimp [k]; omega
    have hk_pos : 1 ≤ k := by dsimp [k]; omega
    have hprac : IsPractical (a * (p - 8 * a)) := by
      obtain ⟨y, hy⟩ := hd3'
      have hy_pos : 0 < y := by omega
      have ha_prac : IsPractical a :=
        extend_small (practical_two_pow (j - 3)) (by decide) (by omega)
      have h3a : IsPractical (a * 3) :=
        extend_small ha_prac (by decide) (by dsimp [a]; omega)
      have hsig : ∑ i ∈ (a * 3).divisors, i = 8 * 2^j - 32 := by
        have hassoc : a * 3 = 2^(j - 3) * 21 := by dsimp [a]; ring
        rw [hassoc, sigma_scaled (j - 3) 21 (by decide)]
        rw [show (∑ i ∈ (21 : ℕ).divisors, i) = 32 by decide]
        omega
      rw [hy, ← mul_assoc]
      apply practical_mul h3a hy_pos
      rw [hsig]; omega
    exact ⟨a, k, hk_pos, by dsimp [a]; positivity, by omega, hk_eq, hprac⟩
  · have h2e : 2^j = 4 * 2^(j - 2) := by
      have : j = (j - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      norm_num; ring
    let a := 2^(j - 2) * 5
    let k := (p - 16 * a + 7) / 16
    have h8a : 8 * a = 10 * 2^j := by dsimp [a]; omega
    have h16a : 16 * a = 20 * 2^j := by dsimp [a]; omega
    have hd3' : 3 ∣ p - 8 * a := by
      have h3n : p % 3 ≠ 0 := fun h => h3p (Nat.dvd_of_mod_eq_zero h)
      have h3pow : (2^j) % 3 ≠ 0 := fun h =>
        absurd ((by decide : Nat.Prime 3).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)) (by decide)
      have hnd : (p - 8 * 2^j) % 3 ≠ 0 := fun h => hd3 (Nat.dvd_of_mod_eq_zero h)
      have hle8 : 8 * 2^j ≤ p := by omega
      have hle10 : 10 * 2^j ≤ p := by omega
      rw [h8a]
      have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by omega
      have h2_mod : (2^j) % 3 = 1 ∨ (2^j) % 3 = 2 := by omega
      rcases hp_mod with hp1 | hp2 <;> rcases h2_mod with h1 | h2
      · exact Nat.dvd_of_mod_eq_zero (by omega)
      · exfalso; apply hd3; exact Nat.dvd_of_mod_eq_zero (by omega)
      · exfalso; apply hd3; exact Nat.dvd_of_mod_eq_zero (by omega)
      · exact Nat.dvd_of_mod_eq_zero (by omega)
    have hk_eq : 16 * k - 7 = p - 16 * a := by dsimp [k]; omega
    have hk_pos : 1 ≤ k := by dsimp [k]; omega
    have hprac : IsPractical (a * (p - 8 * a)) := by
      obtain ⟨y, hy⟩ := hd3'
      have hy_pos : 0 < y := by omega
      have ha_prac : IsPractical a :=
        extend_small (practical_two_pow (j - 2)) (by decide) (by omega)
      have h3a : IsPractical (a * 3) :=
        extend_small ha_prac (by decide) (by dsimp [a]; omega)
      have hsig : ∑ i ∈ (a * 3).divisors, i = 12 * 2^j - 24 := by
        have hassoc : a * 3 = 2^(j - 2) * 15 := by dsimp [a]; ring
        rw [hassoc, sigma_scaled (j - 2) 15 (by decide)]
        rw [show (∑ i ∈ (15 : ℕ).divisors, i) = 24 by decide]
        omega
      rw [hy, ← mul_assoc]
      apply practical_mul h3a hy_pos
      rw [hsig]; omega
    exact ⟨a, k, hk_pos, by dsimp [a]; positivity, by omega, hk_eq, hprac⟩

lemma u_one_case (n e x q p : ℕ) (hn : 8541224 < n) (hq : q.Prime) (hqlo : 2 * 2^e < q)
    (heq : n = x * (8 * x - 7) + 2^e * q) (hstop : n ≤ (x + 2^e) * (8 * (x + 2^e) - 7))
    (h9 : ¬ 9 ∣ 32 * n + 49) (hp : p.Prime) (h5 : 5 ≤ p) (hu : 32 * n + 49 = p^2 * 1) :
    ∃ k < x + 2^e, k ≠ x ∧ k * (8 * k - 7) < n ∧
      ∀ d : ℕ, d ∣ n - k * (8 * k - 7) → 1 < d →
        d.minFac ≤ (∑ i ∈ ((n - k * (8 * k - 7)) / d).divisors, i) + 1 := by
  rw [mul_one] at hu
  have hp_lo : 16533 ≤ p := by
    by_contra! h
    have : p^2 ≤ 16532^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have h3p : ¬ 3 ∣ p := by
    intro h
    apply h9
    rw [hu, pow_two]
    exact mul_dvd_mul h h
  have hmod : p % 16 = 7 ∨ p % 16 = 9 := by
    have hsq : p^2 % 32 = 17 := by omega
    have hrem := Nat.div_add_mod p 16
    set r := p % 16
    have hr : r < 16 := Nat.mod_lt p (by decide)
    have hr_sq : r^2 % 32 = 17 := by
      have : p^2 = (16 * (p / 16) + r)^2 := by rw [hrem]
      rw [this] at hsq
      have h32 : (16 * (p / 16) + r)^2 % 32 = r^2 % 32 := by
        have hodd : p % 2 = 1 := by
          have := hp.eq_two_or_odd.resolve_left (by omega)
          exact this
        have h1 : (16 * (p / 16) + r)^2 = 32 * (8 * (p / 16)^2 + (p / 16) * r) + r^2 := by ring
        rw [h1, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
      omega
    interval_cases r <;> omega
  have hex : ∃ a k : ℕ, 1 ≤ k ∧ 0 < a ∧ 8 * a < p ∧
      (16 * k - 7 = 16 * a - p ∨ 16 * k - 7 = p - 16 * a) ∧
      IsPractical (a * (p - 8 * a)) := by
    rcases hmod with h7 | h9m
    · obtain ⟨a, k, hk, hap, ha, hs, hpr⟩ := u_one_mod16_7 p hp_lo h7
      exact ⟨a, k, hk, hap, ha, .inl hs, hpr⟩
    · obtain ⟨a, k, hk, hap, ha, hs, hpr⟩ := u_one_mod16_9 p hp_lo h9m h3p
      exact ⟨a, k, hk, hap, ha, .inr hs, hpr⟩
  obtain ⟨a, k, hk_pos, ha_pos, ha, hsub, hpr⟩ := hex
  obtain ⟨hk_lt, hdiff⟩ := diff_eq_of_u_one hu hk_pos ha_pos ha hsub
  have hk_ub : k < x + 2^e := by
    have hv := val_poly (x + 2^e)
    have hstop' : p^2 ≤ (16 * (x + 2^e) - 7)^2 := by
      have h7 : 7 ≤ 16 * (x + 2^e) := by
        have h2pos : 0 < 2^e := by positivity
        omega
      zify [h7] at hu hstop hv ⊢
      nlinarith [hu, hstop, hv]
    have hle : p ≤ 16 * (x + 2^e) - 7 := by
      by_contra! h
      have := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
      omega
    have ha_pos : 0 < a := by
      by_contra! ha0
      have : a = 0 := Nat.le_zero.mp ha0
      rw [this, zero_mul] at hdiff
      omega
    have ht_lt : 16 * k - 7 < p := by
      rcases hsub with h | h <;> (rw [h]; omega)
    omega
  have hk_ne : k ≠ x := by
    intro hkx
    have hm_eq : n - k * (8 * k - 7) = 2^e * q := by rw [hkx, heq]; omega
    have hgap := practical_imp_gap (hdiff ▸ hpr) q (by rw [hm_eq]; exact dvd_mul_left _ _)
      hq.one_lt
    rw [hm_eq, hq.minFac_eq, Nat.mul_div_cancel _ hq.pos] at hgap
    have hsig : ∑ i ∈ (2^e).divisors, i = 2 * 2^e - 1 := by
      rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide), pow_succ]
      simp only [Nat.reduceSub, Nat.div_one]
      rw [mul_comm (2^e) 2]
    rw [hsig] at hgap
    have : 1 ≤ 2^e := Nat.one_le_pow e 2 (by decide)
    omega
  refine ⟨k, hk_ub, hk_ne, hk_lt, ?_⟩
  rw [hdiff]
  exact practical_imp_gap hpr

/-- Prime `u` with `1 < u ≤ 225`, squarefree, `u ≡ 1 (mod 8)`, `3 ∤ u`
(the 8 primes `17, 41, 73, 89, 97, 113, 137, 193`). -/
def H1 : Prop :=
  ∀ n e x q p u : ℕ, 600 < n → 8541224 < n → 6 ≤ 2^e → x < 2^e → q.Prime →
    2*2^e < q → q+23 ≤ 24*2^e → n = x*(8*x-7) + 2^e*q →
    n ≤ (x+2^e)*(8*(x+2^e)-7) → (¬9 ∣ 32*n+49) →
    p.Prime → 5 ≤ p → n < 8*p^4 → 32*n+49 = p^2*u →
    1 < u → u ≤ 225 → Squarefree u → u.Prime →
    ∃ k < x+2^e, k ≠ x ∧ k*(8*k-7) < n ∧
      ∀ d : ℕ, d ∣ n-k*(8*k-7) → 1 < d →
        d.minFac ≤ (∑ i ∈ ((n-k*(8*k-7))/d).divisors, i) + 1

/-- Composite `u` with `1 < u ≤ 225`, squarefree, `u ≡ 1 (mod 8)`, `3 ∤ u`
(the 6 composites `65, 145, 161, 185, 209, 217`). -/
def H2 : Prop :=
  ∀ n e x q p u : ℕ, 600 < n → 8541224 < n → 6 ≤ 2^e → x < 2^e → q.Prime →
    2*2^e < q → q+23 ≤ 24*2^e → n = x*(8*x-7) + 2^e*q →
    n ≤ (x+2^e)*(8*(x+2^e)-7) → (¬9 ∣ 32*n+49) →
    p.Prime → 5 ≤ p → n < 8*p^4 → 32*n+49 = p^2*u →
    1 < u → u ≤ 225 → Squarefree u → ¬ u.Prime →
    ∃ k < x+2^e, k ≠ x ∧ k*(8*k-7) < n ∧
      ∀ d : ℕ, d ∣ n-k*(8*k-7) → 1 < d →
        d.minFac ≤ (∑ i ∈ ((n-k*(8*k-7))/d).divisors, i) + 1

theorem main : H1 → H2 → OMA.R_oeis_a373646_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n e x q p u h600 hn he hx hq hqlo hqhi heq hstop h9 hp h5 hlt hu hule hsf
  have hu_pos : 0 < u := Nat.pos_of_mul_pos_left (show 0 < p^2 * u by rw [← hu]; omega)
  by_cases hu1 : u = 1
  · subst hu1
    exact u_one_case n e x q p hn hq hqlo heq hstop h9 hp h5 hu
  have hu_gt : 1 < u := by omega
  by_cases hup : u.Prime
  · exact h1 n e x q p u h600 hn he hx hq hqlo hqhi heq hstop h9 hp h5 hlt hu hu_gt hule hsf hup
  · exact h2 n e x q p u h600 hn he hx hq hqlo hqhi heq hstop h9 hp h5 hlt hu hu_gt hule hsf hup

end OMA.R_oeis_a373646_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
