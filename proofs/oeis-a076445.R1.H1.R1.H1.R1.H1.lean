import OMAReductions.R_oeis_a076445_R1_H1_R1_H1_R1

open OMA.S_oeis_a076445

private lemma powerful_eq_sq_mul_cube :
    ∀ n : ℕ, Powerful n → ∃ a b : ℕ, n = a ^ 2 * b ^ 3 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ⟨hpos, hpow⟩
    by_cases h1 : n = 1
    · exact ⟨1, 1, by omega⟩
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp2 : p ^ 2 ∣ n := hpow p hp hpdvd
      by_cases h34 : p ^ 3 ∣ n ∧ ¬ p ^ 4 ∣ n
      · obtain ⟨m, hm⟩ := h34.1
        have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | h
          · simp at hm; omega
          · exact h
        have hmlt : m < n := by
          have h2p : 2 ≤ p := hp.two_le
          have h8 : 8 ≤ p ^ 3 := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ p ^ 3 := Nat.pow_le_pow_left h2p 3
          nlinarith
        have hmpow : Powerful m := by
          refine ⟨hmpos, fun q hq hqm => ?_⟩
          have hqne : q ≠ p := by
            intro hqp; subst hqp
            apply h34.2
            obtain ⟨r, hr⟩ := hqm
            exact ⟨r, by rw [hm, hr]; ring⟩
          have hq2n : q ^ 2 ∣ n := hpow q hq (dvd_trans hqm ⟨p ^ 3, by linarith⟩)
          rw [hm] at hq2n
          have hcop : Nat.Coprime (q ^ 2) (p ^ 3) := ((Nat.coprime_primes hq hp).mpr hqne).pow 2 3
          exact hcop.dvd_of_dvd_mul_left hq2n
        obtain ⟨a, b, hab⟩ := ih m hmlt hmpow
        exact ⟨a, p * b, by rw [hm, hab]; ring⟩
      · obtain ⟨m, hm⟩ := hp2
        have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | h
          · simp at hm; omega
          · exact h
        have hmlt : m < n := by
          have h2p : 2 ≤ p := hp.two_le
          have h4 : 4 ≤ p ^ 2 := by nlinarith
          nlinarith
        have hmpow : Powerful m := by
          refine ⟨hmpos, fun q hq hqm => ?_⟩
          by_cases hqp : q = p
          · subst hqp
            have h3 : p ^ 3 ∣ n := by
              obtain ⟨r, hr⟩ := hqm
              exact ⟨r, by rw [hm, hr]; ring⟩
            have h4 : p ^ 4 ∣ n := by
              by_contra hn4
              exact h34 ⟨h3, hn4⟩
            obtain ⟨r, hr⟩ := h4
            exact ⟨r, by
              have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
              have : p ^ 2 * m = p ^ 2 * (p ^ 2 * r) := by rw [← hm, hr]; ring
              exact Nat.eq_of_mul_eq_mul_left hp2pos this⟩
          · have hq2n : q ^ 2 ∣ n := hpow q hq (dvd_trans hqm ⟨p ^ 2, by linarith⟩)
            rw [hm] at hq2n
            have hcop : Nat.Coprime (q ^ 2) (p ^ 2) := ((Nat.coprime_primes hq hp).mpr hqp).pow 2 2
            exact hcop.dvd_of_dvd_mul_left hq2n
        obtain ⟨a, b, hab⟩ := ih m hmlt hmpow
        exact ⟨p * a, b, by rw [hm, hab]; ring⟩

private lemma odd_powerful_le_902 {u : ℕ} (hpow : Powerful u) (hodd : Odd u)
    (hn3 : ¬ 3 ∣ u) (hle : u ≤ 902) :
    u = 1 ∨ u = 25 ∨ u = 49 ∨ u = 121 ∨ u = 125 ∨ u = 169 ∨
    u = 289 ∨ u = 343 ∨ u = 361 ∨ u = 529 ∨ u = 625 ∨ u = 841 := by
  obtain ⟨a, b, hab⟩ := powerful_eq_sq_mul_cube u hpow
  have hupos : 0 < u := hpow.1
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hab; omega
    · exact h
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · simp at hab; omega
    · exact h
  have hb_le : b ≤ 9 := by
    by_contra h
    have h10 : 10 ≤ b := by omega
    have h1000 : 1000 ≤ b ^ 3 := by
      calc 1000 = 10 ^ 3 := by norm_num
        _ ≤ b ^ 3 := Nat.pow_le_pow_left h10 3
    have : 1 ≤ a ^ 2 := by nlinarith
    nlinarith
  have ha_le : a ≤ 30 := by
    by_contra h
    have : 31 ≤ a := by omega
    have : 961 ≤ a ^ 2 := by nlinarith
    have : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b hbpos
    nlinarith
  have hodd_a : a % 2 = 1 := by
    rcases hodd with ⟨k, hk⟩
    by_contra h
    have : 2 ∣ a := by omega
    obtain ⟨a', rfl⟩ := this
    have : 2 ∣ u := ⟨2 * a' ^ 2 * b ^ 3, by rw [hab]; ring⟩
    omega
  have hodd_b : b % 2 = 1 := by
    rcases hodd with ⟨k, hk⟩
    by_contra h
    have : 2 ∣ b := by omega
    obtain ⟨b', rfl⟩ := this
    have : 2 ∣ u := ⟨a ^ 2 * (4 * b' ^ 3), by rw [hab]; ring⟩
    omega
  have hn3_a : a % 3 ≠ 0 := by
    intro h
    apply hn3
    have : 3 ∣ a := by omega
    obtain ⟨a', rfl⟩ := this
    exact ⟨3 * a' ^ 2 * b ^ 3, by rw [hab]; ring⟩
  have hn3_b : b % 3 ≠ 0 := by
    intro h
    apply hn3
    have : 3 ∣ b := by omega
    obtain ⟨b', rfl⟩ := this
    exact ⟨9 * a ^ 2 * b' ^ 3, by rw [hab]; ring⟩
  have hb_cases : b = 1 ∨ b = 5 ∨ b = 7 := by omega
  rcases hb_cases with rfl | rfl | rfl
  · have : a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23 ∨ a = 25 ∨ a = 29 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have ha1 : a = 1 := by
      have : a = 1 ∨ 5 ≤ a := by omega
      rcases this with rfl | h
      · rfl
      · nlinarith
    subst ha1; omega
  · have ha1 : a = 1 := by
      have : a = 1 ∨ 5 ≤ a := by omega
      rcases this with rfl | h
      · rfl
      · nlinarith
    subst ha1; omega

private lemma exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ k u : ℕ, Odd u ∧ n = 2 ^ k * u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2
      have hm : 0 < m := by omega
      obtain ⟨k, u, hu, hmu⟩ := ih m (by omega) hm
      exact ⟨k + 1, u, hu, by rw [hmu]; ring⟩
    · exact ⟨0, n, Nat.odd_iff.mpr (by omega), by ring⟩

private lemma oddPart_powerful {n k u : ℕ} (hn : 0 < n) (hodd : Odd u) (heq : n = 2 ^ k * u)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p ^ 2 ∣ n) : Powerful u := by
  refine ⟨by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp at heq; omega
    · exact hu, fun p hp hpu => ?_⟩
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    obtain ⟨m, hm⟩ := hpu
    rcases hodd with ⟨j, hj⟩
    omega
  have hp2n : p ^ 2 ∣ n := h p hp hp2 (dvd_trans hpu ⟨2 ^ k, by linarith⟩)
  rw [heq] at hp2n
  have hcop : Nat.Coprime (p ^ 2) (2 ^ k) :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow 2 k
  exact hcop.dvd_of_dvd_mul_left hp2n

private lemma not_two_pow_mul_mem {n k u : ℕ}
    (hu : u = 1 ∨ u = 25 ∨ u = 49 ∨ u = 121 ∨ u = 125 ∨ u = 169 ∨
      u = 289 ∨ u = 343 ∨ u = 361 ∨ u = 529 ∨ u = 625 ∨ u = 841)
    (heq : n = 2 ^ k * u) (hle : n ≤ 902) :
    n ≠ 26 ∧ n ≠ 122 ∧ n ≠ 124 ∧ n ≠ 170 ∧ n ≠ 290 ∧ n ≠ 344 ∧
    n ≠ 362 ∧ n ≠ 530 ∧ n ≠ 626 ∧ n ≠ 842 := by
  have hk : k ≤ 9 := by
    by_contra h
    have : 10 ≤ k := by omega
    have hpow : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) this
    have hu1 : 1 ≤ u := by rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    nlinarith
  interval_cases k <;>
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

theorem OMA.solution : OMA.R_oeis_a076445_R1_H1_R1_H1_R1.H1 := by
  intro t ht hpowv
  by_contra hno
  have h1 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 3 * t + 1 → p ^ 2 ∣ 3 * t + 1 := by
    intro p hp hp2 hd
    by_contra hn
    exact hno ⟨p, hp, hp2, Or.inl ⟨hd, hn⟩⟩
  have h2 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 3 * t + 2 → p ^ 2 ∣ 3 * t + 2 := by
    intro p hp hp2 hd
    by_contra hn
    exact hno ⟨p, hp, hp2, Or.inr ⟨hd, hn⟩⟩
  obtain ⟨k1, u1, ho1, heq1⟩ := exists_two_pow_mul_odd (3 * t + 1) (by omega)
  obtain ⟨k2, u2, ho2, heq2⟩ := exists_two_pow_mul_odd (3 * t + 2) (by omega)
  have hpu1 : Powerful u1 := oddPart_powerful (by omega) ho1 heq1 h1
  have hpu2 : Powerful u2 := oddPart_powerful (by omega) ho2 heq2 h2
  have hn3_1 : ¬ 3 ∣ u1 := by
    intro hd; obtain ⟨m, hm⟩ := hd
    have : 3 ∣ 3 * t + 1 := ⟨2 ^ k1 * m, by rw [heq1, hm]; ring⟩
    omega
  have hn3_2 : ¬ 3 ∣ u2 := by
    intro hd; obtain ⟨m, hm⟩ := hd
    have : 3 ∣ 3 * t + 2 := ⟨2 ^ k2 * m, by rw [heq2, hm]; ring⟩
    omega
  have hu1_le : u1 ≤ 902 := by
    have : 1 ≤ 2 ^ k1 := Nat.one_le_pow k1 2 (by norm_num)
    nlinarith
  have hu2_le : u2 ≤ 902 := by
    have : 1 ≤ 2 ^ k2 := Nat.one_le_pow k2 2 (by norm_num)
    nlinarith
  have hu1 := odd_powerful_le_902 hpu1 ho1 hn3_1 hu1_le
  have hu2 := odd_powerful_le_902 hpu2 ho2 hn3_2 hu2_le
  have hbad1 := not_two_pow_mul_mem hu1 heq1 (by omega)
  have hbad2 := not_two_pow_mul_mem hu2 heq2 (by omega)
  rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk1 : k1 = 0 := by
      by_contra h
      have : 2 ∣ 2 ^ k1 := dvd_pow_self 2 h
      have : 2 ∣ 3 * t + 1 := dvd_trans this ⟨u1, by linarith⟩
      omega
    rw [hk1, pow_zero, one_mul] at heq1
    rcases hu1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ht0 : t = 0 := by omega
      subst ht0
      have := hpowv.2 7 (by norm_num) (by norm_num)
      norm_num at this
    · omega
    · have ht16 : t = 16 := by omega
      subst ht16
      have := hpowv.2 41 (by norm_num) (by norm_num)
      norm_num at this
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · have hk2 : k2 = 0 := by
      by_contra h
      have : 2 ∣ 2 ^ k2 := dvd_pow_self 2 h
      have : 2 ∣ 3 * t + 2 := dvd_trans this ⟨u2, by linarith⟩
      omega
    rw [hk2, pow_zero, one_mul] at heq2
    rcases hu2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
