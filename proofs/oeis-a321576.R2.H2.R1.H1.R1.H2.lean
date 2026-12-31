import OMAReductions.R_oeis_a321576_R2_H2_R1_H1_R1

-- Credit: @ordinarybob

private def powMod (b e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e + 1 =>
    let half := powMod b ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * b) % m
termination_by e

private lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [powMod]
    | succ e =>
      unfold powMod
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [ih _ hlt]
      set k := (e + 1) / 2
      have hsq : b ^ k % m * (b ^ k % m) % m = b ^ (2 * k) % m := by
        rw [← Nat.mul_mod, ← pow_add, ← two_mul]
      split_ifs with heven
      · dsimp only
        rw [hsq, show 2 * k = e + 1 by omega]
      · dsimp only
        rw [hsq, Nat.mod_mul_mod, ← pow_succ, show 2 * k + 1 = e + 1 by omega]

private lemma nat_sub_one_dvd_pow_sub_one (x n : ℕ) : x - 1 ∣ x ^ n - 1 := by
  cases x with
  | zero => cases n <;> simp
  | succ x =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨(x + 1) ^ n + k, ?_⟩
      have h1 : 1 ≤ (x + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos x)
      have h2 : (x + 1) ^ (n + 1) = (x + 1) ^ n * x + (x + 1) ^ n := by
        rw [pow_succ]
        ring
      have h3 : (x + 1) ^ (n + 1) - 1 = (x + 1) ^ n * x + ((x + 1) ^ n - 1) := by omega
      rw [h3, hk]
      ring

private def witnesses : List (ℕ × ℕ) :=
  [ (151, 18121),
    (157, 852133201),
    (163, 150287),
    (167, 2349023),
    (173, 730753),
    (179, 359),
    (181, 43441),
    (191, 383),
    (193, 13821503),
    (197, 7487),
    (199, 164504919713),
    (211, 15193),
    (223, 18287),
    (227, 26986333437777017),
    (229, 1504073),
    (233, 1399),
    (239, 479),
    (241, 22000409),
    (251, 503),
    (257, 535006138814359),
    (263, 23671),
    (269, 13822297),
    (271, 15242475217),
    (277, 1121297),
    (281, 80929),
    (283, 9623),
    (293, 40122362455616221971122353) ]

private def checkWitnesses : Bool :=
  witnesses.all fun e =>
    1 < e.2 &&
    powMod 2 e.1 e.2 == 1 &&
    (315 * e.1) % Nat.gcd (e.2 - 1) (2 ^ (e.1 - 1) - 1) == 0

private def checkPrimesCovered : Bool :=
  (List.range 301).all fun p =>
    p ≤ 150 ||
    witnesses.any (fun e => e.1 == p) ||
    (List.range p).any (fun d => 1 < d && p % d == 0)

private lemma witnesses_ok : checkWitnesses = true := by decide +kernel

private lemma primes_covered : checkPrimesCovered = true := by decide +kernel

private lemma prime_dvd_315_le_seven {q : ℕ} (hq : q.Prime) (hdvd : q ∣ 315) : q ≤ 7 := by
  have h1 : q ∣ 3 * (3 * (5 * 7)) := by simpa using hdvd
  rcases hq.dvd_mul.mp h1 with h | h
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · rcases hq.dvd_mul.mp h with h | h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    · rcases hq.dvd_mul.mp h with h | h
      · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
      · exact Nat.le_of_dvd (by decide) h

theorem OMA.solution : OMA.R_oeis_a321576_R2_H2_R1_H1_R1.H2 := by
  intro p q hp150 hp300 hp hq hpq hmp hmq
  have hmem : ∃ a, (p, a) ∈ witnesses := by
    have hall := List.all_eq_true.mp primes_covered p (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq,
      Bool.and_eq_true] at hall
    rcases hall with (h | ⟨⟨p', a⟩, hm, hp'⟩) | ⟨d, hdr, hd1, hdvd⟩
    · omega
    · subst hp'
      exact ⟨a, hm⟩
    · exfalso
      have hdlt : d < p := List.mem_range.mp hdr
      have hdv : d ∣ p := Nat.dvd_of_mod_eq_zero hdvd
      rcases hp.eq_one_or_self_of_dvd d hdv with rfl | rfl <;> omega
  obtain ⟨a, ha_mem⟩ := hmem
  have hw := List.all_eq_true.mp witnesses_ok (p, a) ha_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨ha1, hpow⟩, hgcd_dvd⟩ := hw
  rw [powMod_eq] at hpow
  have ha_dvd_mp : a ∣ 2 ^ p - 1 := by
    have hge : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    exact (Nat.modEq_iff_dvd' hge).mp (show 1 ≡ 2 ^ p [MOD a] by
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha1, hpow])
  have ha_dvd_mpq : a ∣ 2 ^ (p * q) - 1 := by
    have hmul : 2 ^ p - 1 ∣ 2 ^ (p * q) - 1 := by
      rw [pow_mul]
      exact nat_sub_one_dvd_pow_sub_one (2 ^ p) q
    exact ha_dvd_mp.trans hmul
  refine ⟨a, ha_dvd_mpq, ?_⟩
  intro hcong
  have hpq_dvd_a : p * q ∣ a - 1 :=
    (Nat.modEq_iff_dvd' (by omega)).mp hcong.symm
  have hq_dvd_a : q ∣ a - 1 := (dvd_mul_left q p).trans hpq_dvd_a
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    subst hq2
    have hmod1 : (2 ^ 2 - 1) % (p * 2) = 1 % (p * 2) := hmq
    have hgt : 3 < p * 2 := by omega
    rw [show 2 ^ 2 - 1 = 3 by decide, Nat.mod_eq_of_lt hgt,
      Nat.mod_eq_of_lt (by omega : 1 < p * 2)] at hmod1
    omega
  have hpq_dvd_2p : p * q ∣ 2 * (2 ^ (p - 1) - 1) := by
    have h2p_ge : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    have hdvd0 : p * q ∣ (2 ^ p - 1) - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmp.symm
    have heq : (2 ^ p - 1) - 1 = 2 * (2 ^ (p - 1) - 1) := by
      have hpowp : 2 ^ p = 2 * 2 ^ (p - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      have hge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rwa [heq] at hdvd0
  have hq_dvd_2p1 : q ∣ 2 ^ (p - 1) - 1 := by
    have hq_dvd_mul : q ∣ 2 * (2 ^ (p - 1) - 1) := (dvd_mul_left q p).trans hpq_dvd_2p
    have hcop : Nat.Coprime q 2 :=
      hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hq.two_le; omega))
    exact hcop.dvd_of_dvd_mul_left hq_dvd_mul
  have hq_dvd_gcd : q ∣ Nat.gcd (a - 1) (2 ^ (p - 1) - 1) := Nat.dvd_gcd hq_dvd_a hq_dvd_2p1
  have hq_dvd_315p : q ∣ 315 * p := hq_dvd_gcd.trans (Nat.dvd_of_mod_eq_zero hgcd_dvd)
  have hq_dvd_315 : q ∣ 315 := by
    rcases hq.dvd_mul.mp hq_dvd_315p with h | h
    · exact h
    · exfalso
      rcases hp.eq_one_or_self_of_dvd q h with h1 | h2
      · exact hq.ne_one h1
      · exact hpq h2.symm
  have hq_le7 : q ≤ 7 := prime_dvd_315_le_seven hq hq_dvd_315
  have hp_dvd_2q1 : p ∣ 2 ^ (q - 1) - 1 := by
    have h2q_ge : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq.pos
    have hdvd0 : p * q ∣ (2 ^ q - 1) - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmq.symm
    have heq : (2 ^ q - 1) - 1 = 2 * (2 ^ (q - 1) - 1) := by
      have hpowq : 2 ^ q = 2 * 2 ^ (q - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hq.pos]
      have hge1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rw [heq] at hdvd0
    have hp_dvd_mul : p ∣ 2 * (2 ^ (q - 1) - 1) := (dvd_mul_right p q).trans hdvd0
    have hcop : Nat.Coprime p 2 :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    exact hcop.dvd_of_dvd_mul_left hp_dvd_mul
  have hpos : 0 < 2 ^ (q - 1) - 1 := by
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have : 4 ≤ 2 ^ (q - 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hle63 : 2 ^ (q - 1) - 1 ≤ 63 := by
    have : 2 ^ (q - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hp_le : p ≤ 2 ^ (q - 1) - 1 := Nat.le_of_dvd hpos hp_dvd_2q1
  omega
