import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R3_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
    one_add_le_B B_nonneg kernel_balance_one five_dvd_two_pow_add_one fiber_bound zleaf_bound)

private lemma parent_ge_223 {p : ℕ} (hp : p.Prime)
    (hd7 : 7 ∣ p + 1) (hnsq : ¬ 7 * 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (hp13 : p ≠ 13) (h13 : ¬ 13 ∣ p + 1) :
    223 ≤ p := by
  by_contra hlt
  push_neg at hlt
  have h2 : 2 ∣ p + 1 := by
    have hpo := hp.eq_two_or_odd
    rcases hpo with rfl | ho
    · exact absurd hd7 (by decide)
    · omega
  have h14 : 14 ∣ p + 1 := (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd h2 hd7
  obtain ⟨k, hk⟩ := h14
  have hk16 : k < 16 := by omega
  obtain rfl : p = 14 * k - 1 := by omega
  interval_cases k
  · norm_num at hp
  · exact hp13 rfl
  · norm_num at hp
  · exact h3 (by decide)
  · norm_num at hp
  · exact h5 (by decide)
  · exact h3 (by decide)
  · exact hnsq (by decide)
  · norm_num at hp
  · norm_num at hp
  · exact h5 (by decide)
  · norm_num at hp
  · exact h3 (by decide)
  · exact h13 (by decide)
  · norm_num at hp
  · norm_num at hp

private lemma parent_31_cases {p : ℕ} (hp : p.Prime)
    (hd31 : 31 ∣ p + 1) (hnsq : ¬ 31 * 31 ∣ p + 1)
    (hleast : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 23 → c' ∣ p + 1 → 31 ≤ c')
    (h13 : ¬ 13 ∣ p + 1) :
    p = 61 ∨ 991 ≤ p := by
  by_contra hcon
  push_neg at hcon
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · exact absurd hd31 (by decide)
    · omega
  have h62 : 62 ∣ p + 1 := (by decide : Nat.Coprime 2 31).mul_dvd_of_dvd_of_dvd h2 hd31
  obtain ⟨k, hk⟩ := h62
  have hk16 : k < 16 := by omega
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk
    · exact h
  obtain rfl : p = 62 * k - 1 := by omega
  interval_cases k
  · exact hcon.1 rfl
  · norm_num at hp
  · exact absurd (hleast 3 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · norm_num at hp
  · exact absurd (hleast 5 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hleast 3 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hleast 7 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · norm_num at hp
  · exact absurd (hleast 3 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hleast 5 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · norm_num at hp
  · exact absurd (hleast 3 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · norm_num at hp
  · exact absurd (hleast 7 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hleast 3 (by decide) (by decide) (by decide) (by decide)) (by decide)

private lemma parent_ge_487 {p : ℕ} (hp : p.Prime) (hd61 : 61 ∣ p + 1) : 487 ≤ p := by
  by_contra hlt
  push_neg at hlt
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · exact absurd hd61 (by decide)
    · omega
  have h122 : 122 ∣ p + 1 := (by decide : Nat.Coprime 2 61).mul_dvd_of_dvd_of_dvd h2 hd61
  obtain ⟨k, hk⟩ := h122
  have hk4 : k < 4 := by omega
  obtain rfl : p = 122 * k - 1 := by omega
  interval_cases k <;> norm_num at hp

private lemma parent_ge_1000 {p : ℕ} (hp : p.Prime) (hd127 : 127 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) : 1000 ≤ p := by
  by_contra hlt
  push_neg at hlt
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · exact absurd hd127 (by decide)
    · omega
  have h254 : 254 ∣ p + 1 := (by decide : Nat.Coprime 2 127).mul_dvd_of_dvd_of_dvd h2 hd127
  obtain ⟨k, hk⟩ := h254
  have hk4 : k < 4 := by omega
  obtain rfl : p = 254 * k - 1 := by omega
  interval_cases k
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact h3 (by decide)

private lemma z1_k_ge_4 {q k : ℕ} (hq : q.Prime) (hk1 : 1 ≤ k) (heq : q + 1 = 2 ^ k * 23) :
    4 ≤ k := by
  by_contra hlt
  push_neg at hlt
  interval_cases k
  · have : q = 45 := by omega
    subst this; norm_num at hq
  · have : q = 91 := by omega
    subst this; norm_num at hq
  · have : q = 183 := by omega
    subst this; norm_num at hq

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R3_H2_R1.H1 := by
  refine ⟨166, ?_⟩
  intro n hn hS h2048 _ ha6 ha166 _ _ h3n h5n h13n
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have h23dvd : 23 ^ 2 ∣ n := (hS 23).mpr rfl |>.2.2
  have h23mem : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_trans (by decide : 23 ∣ 23 ^ 2) h23dvd), hn0⟩
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 23 → n.factorization r = 1 := by
    intro r hr hr2 hr23
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hle : n.factorization r < 2 := by
      by_contra hge
      push_neg at hge
      have hdvd : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn0).mpr hge
      exact hr23 ((hS r).mp ⟨hrp, hr2, hdvd⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn h23mem (by decide) hs'
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  set m := n.factorization 2
  set e := n.factorization 23
  have hm_eq : m = padicValNat 2 n := by
    dsimp [m]
    exact Nat.factorization_def n Nat.prime_two
  have hm6 : m % 16 = 6 := hm_eq ▸ ha6
  have hm166 : 166 ≤ m := hm_eq ▸ ha166
  have he2 : 2 ≤ e := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mp h23dvd
  have he2048 : 2048 ≤ e := by
    obtain ⟨t, ht⟩ := h2048
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · simp at ht; omega
      · exact h
    nlinarith
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨S1, -, S2, S4, -, S6, -, -⟩ := facts hP hK E
  have h5P : 5 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h5n, hn0⟩⟩, by decide⟩
  have h13P : 13 ∉ P := fun h => by
    have hd : 13 ∣ n := Nat.dvd_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
    exact h13n hd
  have h5div : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one (by omega)
  have h5no : ∀ p ∈ P, ¬ 5 ∣ p + 1 := S4 5 (by decide) (by decide) (by decide) h5div
  have h13no : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp hd =>
    h13P (S1 13 (by decide) (by decide) (by decide) p hp hd)
  let β : ℕ → ℚ := fun q =>
    if q = 3 then 8 / 5
    else if q = 5 then 6 / 5
    else if q = 7 then (8 / 7) * (224 / 222)
    else if q = 31 then (32 / 31) * ((62 / 61) * (488 / 486))
    else if q = 61 then (62 / 61) * (488 / 486)
    else if q = 127 then (128 / 127) * (1000 / 998)
    else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp3 : 3 ≤ p := by
      have hp2 := (hP p hp).1.two_le
      have hpne := (hP p hp).2
      omega
    by_cases h3 : p = 3; · subst h3; dsimp [β]; norm_num
    by_cases h5 : p = 5; · subst h5; dsimp [β]; norm_num
    by_cases h7 : p = 7; · subst h7; dsimp [β]; norm_num
    by_cases h31 : p = 31; · subst h31; dsimp [β]; norm_num
    by_cases h61 : p = 61; · subst h61; dsimp [β]; norm_num
    by_cases h127 : p = 127; · subst h127; dsimp [β]; norm_num
    have hβp : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      dsimp [β]; simp [h3, h5, h7, h31, h61, h127]
    rw [hβp]
    exact ⟨one_add_le_B (by omega), le_rfl⟩
  have hβ_le_of_ge : ∀ {p N : ℕ}, p ∈ P → N ≤ p → 128 ≤ N →
      β p ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    intro p N hp hNp hN
    have hp_ge : 128 ≤ p := le_trans hN hNp
    have hβp : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      dsimp [β]
      have : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 31 ∧ p ≠ 61 ∧ p ≠ 127 := by omega
      simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
    rw [hβp]
    have hpq : (N : ℚ) ≤ p := by exact_mod_cast hNp
    have hNq : (128 : ℚ) ≤ N := by exact_mod_cast hN
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({23} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hcd hleast hne
    by_cases hc3 : c = 3
    · subst hc3
      have hp5 : p = 5 := S2 3 (by decide) (by decide) (by decide) p hp 5 h5P hcd (by decide)
      subst hp5
      dsimp [β]; norm_num
    by_cases hc5 : c = 5
    · subst hc5; exact absurd hcd (h5no p hp)
    by_cases hc7 : c = 7
    · subst hc7
      have h3p : ¬ 3 ∣ p + 1 := fun h => absurd (hleast 3 (by decide) (by decide) (by decide) h) (by decide)
      have hnsq : ¬ 7 * 7 ∣ p + 1 := S6 7 (by decide) (by decide) (by decide) p hp
      have hp13 : p ≠ 13 := fun h => h13P (h ▸ hp)
      have hp223 : 223 ≤ p := parent_ge_223 (hP p hp).1 hcd hnsq h3p (h5no p hp) hp13 (h13no p hp)
      have hb := hβ_le_of_ge hp hp223 (by decide)
      have hβ7 : β 7 = (8 / 7) * (224 / 222) := by dsimp [β]
      rw [hβ7]
      have hpos : (0 : ℚ) ≤ 1 + 1 / (7 : ℚ) := by norm_num
      have hmul : (1 + 1 / (7 : ℚ)) * β p ≤ (1 + 1 / (7 : ℚ)) * (((223 : ℕ) : ℚ) + 1) / (((223 : ℕ) : ℚ) - 1) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hb hpos
      linarith [hmul, show (1 + 1 / (7 : ℚ)) * (((223 : ℕ) : ℚ) + 1) / (((223 : ℕ) : ℚ) - 1) = (8 / 7) * (224 / 222) by norm_num]
    by_cases hc31 : c = 31
    · subst hc31
      have hnsq : ¬ 31 * 31 ∣ p + 1 := S6 31 (by decide) (by decide) (by decide) p hp
      have hleast' : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 23 → c' ∣ p + 1 → 31 ≤ c' :=
        fun c' hc' h2 h23 hd => hleast c' hc' h2 (by simpa using h23) hd
      rcases parent_31_cases (hP p hp).1 hcd hnsq hleast' (h13no p hp) with rfl | hp991
      · dsimp [β]; norm_num
      · have hb := hβ_le_of_ge hp hp991 (by decide)
        have hβ31 : β 31 = (32 / 31) * ((62 / 61) * (488 / 486)) := by dsimp [β]
        rw [hβ31]
        have h1 : (((991 : ℕ) : ℚ) + 1) / (((991 : ℕ) : ℚ) - 1) ≤ (62 / 61) * (488 / 486) := by norm_num
        have hpos : (0 : ℚ) ≤ 1 + 1 / (31 : ℚ) := by norm_num
        have hmul := mul_le_mul_of_nonneg_left (hb.trans h1) hpos
        linarith [hmul, show (1 + 1 / (31 : ℚ)) * ((62 / 61) * (488 / 486)) = (32 / 31) * ((62 / 61) * (488 / 486)) by norm_num]
    by_cases hc61 : c = 61
    · subst hc61
      have hp487 : 487 ≤ p := parent_ge_487 (hP p hp).1 hcd
      have hb := hβ_le_of_ge hp hp487 (by decide)
      have hβ61 : β 61 = (62 / 61) * (488 / 486) := by dsimp [β]
      rw [hβ61]
      have hpos : (0 : ℚ) ≤ 1 + 1 / (61 : ℚ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hb hpos
      linarith [hmul, show (1 + 1 / (61 : ℚ)) * ((((487 : ℕ) : ℚ) + 1) / (((487 : ℕ) : ℚ) - 1)) = (62 / 61) * (488 / 486) by norm_num]
    by_cases hc127 : c = 127
    · subst hc127
      have h3p : ¬ 3 ∣ p + 1 := fun h => absurd (hleast 3 (by decide) (by decide) (by decide) h) (by decide)
      have hp1000 : 1000 ≤ p := parent_ge_1000 (hP p hp).1 hcd h3p
      have hb := hβ_le_of_ge hp hp1000 (by decide)
      have hβ127 : β 127 = (128 / 127) * (1000 / 998) := by dsimp [β]
      rw [hβ127]
      have h1 : (((1000 : ℕ) : ℚ) + 1) / (((1000 : ℕ) : ℚ) - 1) ≤ 1000 / 998 := by norm_num
      have hpos : (0 : ℚ) ≤ 1 + 1 / (127 : ℚ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_left (hb.trans h1) hpos
      linarith [hmul, show (1 + 1 / (127 : ℚ)) * (1000 / 998) = (128 / 127) * (1000 / 998) by norm_num]
    exfalso
    apply hne
    dsimp [β]
    simp [hc3, hc5, hc7, hc31, hc61, hc127]
  obtain ⟨L, hLP, hLleaf, hLprod⟩ := master_gen hP hK (by positivity) E β hB h4
  set L0 := L.filter (fun q => ¬ 23 ∣ q + 1)
  set Lz := L.filter (fun q => 23 ∣ q + 1)
  have hsplit0 : ∏ q ∈ L, β q = (∏ q ∈ L0, β q) * (∏ q ∈ Lz, β q) :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => 23 ∣ q + 1) β).symm.trans (mul_comm _ _)
  have hL0_mers : ∀ q ∈ L0, ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hcd
    have hmem := hLleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hcd
    rw [Finset.mem_singleton] at hmem
    subst hmem
    exact (Finset.mem_filter.mp hq).2 hcd
  have hL0_bound : ∏ q ∈ L0, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound β L0 (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1) hL0_mers
    · intro q hq
      have hb := hB q (hLP (Finset.mem_filter.mp hq).1)
      have h1 : (0 : ℚ) < 1 + 1 / (q : ℚ) := by positivity
      exact ⟨lt_of_lt_of_le h1 hb.1, hb.2⟩
    · dsimp [β]; norm_num
  have hLz_eq : ∀ q ∈ Lz, β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    have hqP := hLP (Finset.mem_filter.mp hq).1
    have h23q : 23 ∣ q + 1 := (Finset.mem_filter.mp hq).2
    have hne : q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 31 ∧ q ≠ 61 ∧ q ≠ 127 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h23q (by decide)
    dsimp [β]; simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
  have hLz_kj : ∀ q ∈ Lz, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 23 ^ j := by
    intro q hq
    have hqP := hLP (Finset.mem_filter.mp hq).1
    have hqp := (hP q hqP).1
    have hq2 := (hP q hqP).2
    have h23q : 23 ∣ q + 1 := (Finset.mem_filter.mp hq).2
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero q) (fun c hc hc2 hcd => by
      have hm := hLleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hcd
      exact Finset.mem_singleton.mp hm)
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      subst hk'
      rw [pow_zero, one_mul] at hkj
      have h2q : 2 ∣ q + 1 := by
        rcases hqp.eq_two_or_odd with h | ho
        · exact absurd h hq2
        · omega
      have : 2 ∣ 23 ^ j := hkj ▸ h2q
      have h23 : 2 ∣ 23 := Nat.Prime.dvd_of_dvd_pow (by decide) this
      exact absurd h23 (by decide)
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have hj' : j = 0 := by omega
      subst hj'
      rw [pow_zero, mul_one] at hkj
      have : 23 ∣ 2 ^ k := hkj ▸ h23q
      have h2 : 23 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) this
      exact absurd h2 (by decide)
    exact ⟨k, j, hk1, hj1, hkj⟩
  set Lz1 := Lz.filter (fun q => ¬ 23 ^ 2 ∣ q + 1)
  set Lz2 := Lz.filter (fun q => 23 ^ 2 ∣ q + 1)
  have hsplitz : ∏ q ∈ Lz, β q = (∏ q ∈ Lz1, β q) * (∏ q ∈ Lz2, β q) :=
    (Finset.prod_filter_mul_prod_filter_not Lz (fun q => 23 ^ 2 ∣ q + 1) β).symm.trans (mul_comm _ _)
  have hLz1_bound : ∏ q ∈ Lz1, β q ≤ 184 / 182 := by
    have heq : ∏ q ∈ Lz1, β q = ∏ q ∈ Lz1, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_congr rfl fun q hq => hLz_eq q (Finset.mem_filter.mp hq).1
    rw [heq]
    have hfb := fiber_bound (u := 184) (by decide) Lz1 (fun q hq => by
      have hqz := (Finset.mem_filter.mp hq).1
      have hnd : ¬ 23 ^ 2 ∣ q + 1 := (Finset.mem_filter.mp hq).2
      obtain ⟨k, j, hk1, hj1, hkj⟩ := hLz_kj q hqz
      have hj_eq : j = 1 := by
        by_contra hne
        have hj2 : 2 ≤ j := by omega
        apply hnd
        rw [hkj]
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 23 hj2) _
      subst hj_eq
      rw [pow_one] at hkj
      have hk4 : 4 ≤ k := z1_k_ge_4 (hP q (hLP (Finset.mem_filter.mp hqz).1)).1 hk1 hkj
      refine ⟨k - 3, by omega, ?_⟩
      calc q + 1 = 2 ^ k * 23 := hkj
        _ = 2 ^ ((k - 3) + 3) * 23 := by congr 2; omega
        _ = 2 ^ (k - 3) * (2 ^ 3 * 23) := by rw [pow_add]; ring
        _ = 2 ^ (k - 3) * 184 := by norm_num)
    norm_num at hfb
    rw [Finset.prod_div_distrib]
    exact hfb.trans (by norm_num)
  have hLz2_bound : ∏ q ∈ Lz2, β q ≤ 529 / 526 := by
    have heq : ∏ q ∈ Lz2, β q = ∏ q ∈ Lz2, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_congr rfl fun q hq => hLz_eq q (Finset.mem_filter.mp hq).1
    rw [heq]
    have hzb := zleaf_bound (z := 23) (by decide) 2 (by decide) Lz2 (fun q hq => by
      have hqz := (Finset.mem_filter.mp hq).1
      have hd2 : 23 ^ 2 ∣ q + 1 := (Finset.mem_filter.mp hq).2
      obtain ⟨k, j, hk1, hj1, hkj⟩ := hLz_kj q hqz
      have hj2 : 2 ≤ j := by
        by_contra hjlt
        have hj_eq : j = 1 := by omega
        subst hj_eq
        rw [pow_one] at hkj
        have hcop : Nat.Coprime (2 ^ k) (23 ^ 2) :=
          Nat.Coprime.pow_left k (Nat.Coprime.pow_right 2 (by decide))
        have h23sq : 23 ^ 2 ∣ 23 := by
          rw [hkj] at hd2
          exact (hcop.symm.dvd_of_dvd_mul_left hd2)
        exact absurd (Nat.le_of_dvd (by decide) h23sq) (by decide)
      exact ⟨k, j, hk1, hj2, hkj⟩)
    norm_num at hzb
    simpa using hzb
  have hm_pre : (1 + 1 / (2 : ℚ) ^ m) ≤ 2049 / 2048 := by
    have h2m : (2048 : ℕ) ≤ 2 ^ m := by
      calc (2048 : ℕ) = 2 ^ 11 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have h2mq : (2048 : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast h2m
    have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [show (1 : ℚ) + 1 / (2 : ℚ) ^ m = ((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m by field_simp]
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have he_pre : (((1 + 23 ^ e : ℕ) : ℚ) / ((23 ^ e : ℕ) : ℚ)) ≤ 12168 / 12167 := by
    have h23e : (12167 : ℕ) ≤ 23 ^ e := by
      calc (12167 : ℕ) = 23 ^ 3 := by norm_num
        _ ≤ 23 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h23eq : (12167 : ℚ) ≤ (23 : ℚ) ^ e := by exact_mod_cast h23e
    have hpos : (0 : ℚ) < (23 : ℚ) ^ e := by positivity
    push_cast
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have hL0_nonneg : 0 ≤ ∏ q ∈ L0, β q := Finset.prod_nonneg fun q hq => by
    have hb := hB q (hLP (Finset.mem_filter.mp hq).1)
    have h1 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    linarith [hb.1]
  have hLz1_nonneg : 0 ≤ ∏ q ∈ Lz1, β q := Finset.prod_nonneg fun q hq => by
    have hb := hB q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    have h1 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    linarith [hb.1]
  have hLz2_nonneg : 0 ≤ ∏ q ∈ Lz2, β q := Finset.prod_nonneg fun q hq => by
    have hb := hB q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    have h1 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    linarith [hb.1]
  have hLz_nonneg : 0 ≤ ∏ q ∈ Lz, β q := by rw [hsplitz]; exact mul_nonneg hLz1_nonneg hLz2_nonneg
  have hL_nonneg : 0 ≤ ∏ q ∈ L, β q := by rw [hsplit0]; exact mul_nonneg hL0_nonneg hLz_nonneg
  have hprod_bound : ∏ q ∈ L, β q ≤ ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * ((184 / 182) * (529 / 526)) := by
    rw [hsplit0]
    have hLz_bound : ∏ q ∈ Lz, β q ≤ (184 / 182) * (529 / 526) := by
      rw [hsplitz]
      exact mul_le_mul hLz1_bound hLz2_bound hLz2_nonneg (by positivity)
    exact mul_le_mul hL0_bound hLz_bound hLz_nonneg (by positivity)
  have hpre_bound : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 23 ^ e : ℕ) : ℚ) / ((23 ^ e : ℕ) : ℚ)) ≤
      (2049 / 2048) * (12168 / 12167) :=
    mul_le_mul hm_pre he_pre (by positivity) (by positivity)
  have htot := hLprod.trans (mul_le_mul hpre_bound hprod_bound hL_nonneg (by positivity))
  dsimp [β] at htot
  norm_num at htot
