import OMAReductions.R_oeis_a079629_R2_H2_R1_H2_R1

-- Proof oeis-a079629.R2.H2.R1.H2.R1.H1:
-- All 22 twin prime pairs (p, p+2) with 2023 < p ≤ 4046 and p ≡ 3 mod 4
-- have an explicit twin prime pair (r, r+2) in (p^2, (p+2)^2) (max r+2 = 16152553),
-- certified via 73 Lucas primality certificates (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]
private def isPrimeSmall (p : ℕ) : Bool := decide (2 ≤ p ∧ p ≤ 10000) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))
private lemma isPrimeSmall_iff {p : ℕ} (hp : p ≤ 10000) : isPrimeSmall p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h2, _⟩, hall⟩ := h
    by_contra hnp
    have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : p.minFac ≤ 101 := by
      by_contra hgt
      have : (101 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_mem : p.minFac ∈ smallPrimes := by
      have : ∀ q : ℕ, q ≤ 101 → q ∈ smallPrimes ∨ ¬ q.Prime := by intro q hq; interval_cases q <;> decide
      exact (this p.minFac hm_le).resolve_right (not_not.mpr hm_prime)
    rcases hall p.minFac hm_mem with heq | hmod
    · rw [← heq] at hm_sq; nlinarith
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)
  · intro h
    simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨h.two_le, hp⟩, fun q hq => ?_⟩
    by_cases heq : p = q
    · exact Or.inl heq
    · refine Or.inr ?_
      have hqp : q.Prime := (by decide : ∀ r ∈ smallPrimes, r.Prime) q hq
      intro hmod
      rcases h.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · have := hqp.two_le; omega
      · exact heq h2.symm

private def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, n => if n = 0 then 1 % m else let h := powMod m fuel ((b * b) % m) (n / 2); if n % 2 = 0 then h else (b * h) % m
private lemma powMod_eq (m : ℕ) : ∀ (fuel b n : ℕ), n < 2 ^ fuel → powMod m fuel b n = b ^ n % m
  | 0, b, n, hn => by
    have : n = 0 := by omega
    subst this; simp [powMod]
  | fuel + 1, b, n, hn => by
    unfold powMod; split_ifs with h0 h2
    · subst h0; simp
    · have ih := powMod_eq m fuel ((b * b) % m) (n / 2) (by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega)
      rw [ih]; conv_rhs => rw [show n = 2 * (n / 2) by omega, pow_mul, sq]
      rw [Nat.pow_mod (b * b % m), Nat.mod_mod, ← Nat.pow_mod]
    · have ih := powMod_eq m fuel ((b * b) % m) (n / 2) (by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega)
      rw [ih]; conv_rhs => rw [show n = 2 * (n / 2) + 1 by omega, pow_succ', pow_mul, sq]
      dsimp only; rw [Nat.mul_mod b ((b * b) ^ (n / 2)), Nat.pow_mod (b * b) (n / 2), Nat.pow_mod (b * b % m) (n / 2), Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, Nat.mul_mod b, Nat.mod_mod, ← Nat.mul_mod]
private def prodList : List (ℕ × ℕ) → ℕ | [] => 1 | (p, e) :: r => p ^ e * prodList r
private lemma lucas_prime (p a : ℕ) (fs : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hp_lt : p < 2 ^ 25)
    (hprod : prodList fs = p - 1) (hf1 : powMod p 25 a (p - 1) = 1)
    (hqs : ∀ pe ∈ fs, pe.1.Prime ∧ powMod p 25 a ((p - 1) / pe.1) ≠ 1) : p.Prime := by
  have h1_lt : 1 < p := by omega
  have hne : NeZero p := ⟨by omega⟩
  have hpow_eq : ∀ k : ℕ, k ≤ p - 1 → powMod p 25 a k = a ^ k % p := fun k hk => powMod_eq p 25 a k (by omega)
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := by rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← hpow_eq (p - 1) (le_refl _), hf1, Nat.cast_one]
  have hunit : IsUnit (a : ZMod p) := isUnit_iff_exists_inv.mpr ⟨(a : ZMod p) ^ (p - 2), by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hfermat]⟩
  let u : (ZMod p)ˣ := hunit.unit
  have hu_val : (u : ZMod p) = (a : ZMod p) := IsUnit.unit_spec hunit
  have hu_pow : u ^ (p - 1) = 1 := Units.ext (by simp [hu_val, hfermat])
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p - 1 := by
    apply Nat.dvd_antisymm hdvd
    by_contra hnot
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (fun he => hnot (he ▸ dvd_refl _))
    obtain ⟨d, hd⟩ := hdvd
    have hd1 : d ≠ 1 := by intro h1; rw [h1, mul_one] at hd; omega
    have hq_prime : d.minFac.Prime := Nat.minFac_prime hd1
    have hq_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
    have hq_dvd_prod : d.minFac ∣ prodList fs := hprod ▸ hd ▸ dvd_trans hq_dvd_d (dvd_mul_left d _)
    have hmem : ∃ pe ∈ fs, d.minFac ∣ pe.1 := by
      have haux : ∀ l : List (ℕ × ℕ), d.minFac ∣ prodList l → ∃ pe ∈ l, d.minFac ∣ pe.1 := by
        intro l; induction l with
        | nil => intro h; simp [prodList] at h; exact (hd1 h).elim
        | cons hd_l tl ih =>
          intro h; simp only [prodList] at h
          rcases hq_prime.dvd_mul.mp h with h1 | h2
          · exact ⟨hd_l, List.mem_cons_self, hq_prime.dvd_of_dvd_pow h1⟩
          · obtain ⟨pe, hm, hdvd_pe⟩ := ih h2; exact ⟨pe, List.mem_cons_of_mem _ hm, hdvd_pe⟩
      exact haux fs hq_dvd_prod
    obtain ⟨pe, hpe_mem, hq_dvd_pe⟩ := hmem
    obtain ⟨hpe_prime, hpe_ne1⟩ := hqs pe hpe_mem
    have hq_eq : d.minFac = pe.1 := (Nat.prime_dvd_prime_iff_eq hq_prime hpe_prime).mp hq_dvd_pe
    rw [hq_eq] at hq_dvd_d; obtain ⟨c, hc⟩ := hq_dvd_d
    have hord_dvd : orderOf u ∣ (p - 1) / pe.1 := ⟨c, by rw [show p - 1 = (orderOf u * c) * pe.1 by rw [hd, hc]; ring, Nat.mul_div_cancel _ hpe_prime.pos]⟩
    have hpow1_u : u ^ ((p - 1) / pe.1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    have hpow1_z : ((a ^ ((p - 1) / pe.1) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, ← hu_val]
      simpa using congrArg (Units.val : (ZMod p)ˣ → ZMod p) hpow1_u
    have hmod1 : a ^ ((p - 1) / pe.1) % p = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (a ^ ((p - 1) / pe.1) % p) 1 p).mp (by simpa using hpow1_z)
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt h1_lt] at h; exact h
    exact hpe_ne1 ((hpow_eq _ (Nat.div_le_self _ _)).trans hmod1)
  have hle_tot : p - 1 ≤ p.totient := by rw [← hord_eq, ← ZMod.card_units_eq_totient p]; exact orderOf_le_card_univ
  have htot_lt : p.totient < p := Nat.totient_lt p (by omega)
  exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega)

private lemma pr_13463 : Nat.Prime 13463 := by
  refine lucas_prime 13463 5 [(2,1), (53,1), (127,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14411 : Nat.Prime 14411 := by
  refine lucas_prime 14411 2 [(2,1), (5,1), (11,1), (131,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17257 : Nat.Prime 17257 := by
  refine lucas_prime 17257 5 [(2,3), (3,1), (719,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 719 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18749 : Nat.Prime 18749 := by
  refine lucas_prime 18749 2 [(2,2), (43,1), (109,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20947 : Nat.Prime 20947 := by
  refine lucas_prime 20947 3 [(2,1), (3,1), (3491,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3491 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_22303 : Nat.Prime 22303 := by
  refine lucas_prime 22303 6 [(2,1), (3,3), (7,1), (59,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_22541 : Nat.Prime 22541 := by
  refine lucas_prime 22541 3 [(2,2), (5,1), (7,2), (23,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_25561 : Nat.Prime 25561 := by
  refine lucas_prime 25561 11 [(2,3), (3,2), (5,1), (71,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_35201 : Nat.Prime 35201 := by
  refine lucas_prime 35201 3 [(2,7), (5,2), (11,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_40123 : Nat.Prime 40123 := by
  refine lucas_prime 40123 2 [(2,1), (3,3), (743,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 743 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_45953 : Nat.Prime 45953 := by
  refine lucas_prime 45953 3 [(2,7), (359,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 359 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_52127 : Nat.Prime 52127 := by
  refine lucas_prime 52127 5 [(2,1), (67,1), (389,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 389 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_65599 : Nat.Prime 65599 := by
  refine lucas_prime 65599 3 [(2,1), (3,1), (13,1), (29,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_89213 : Nat.Prime 89213 := by
  refine lucas_prime 89213 2 [(2,2), (22303,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_22303, by decide⟩
private lemma pr_101281 : Nat.Prime 101281 := by
  refine lucas_prime 101281 14 [(2,5), (3,1), (5,1), (211,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 211 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_115309 : Nat.Prime 115309 := by
  refine lucas_prime 115309 2 [(2,2), (3,2), (3203,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3203 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_130261 : Nat.Prime 130261 := by
  refine lucas_prime 130261 7 [(2,2), (3,1), (5,1), (13,1), (167,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_136963 : Nat.Prime 136963 := by
  refine lucas_prime 136963 3 [(2,1), (3,2), (7,1), (1087,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1087 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_173053 : Nat.Prime 173053 := by
  refine lucas_prime 173053 2 [(2,2), (3,2), (11,1), (19,1), (23,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_187171 : Nat.Prime 187171 := by
  refine lucas_prime 187171 22 [(2,1), (3,1), (5,1), (17,1), (367,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 367 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_188483 : Nat.Prime 188483 := by
  refine lucas_prime 188483 2 [(2,1), (7,1), (13463,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_13463, by decide⟩
private lemma pr_435583 : Nat.Prime 435583 := by
  refine lucas_prime 435583 6 [(2,1), (3,2), (7,1), (3457,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3457 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_440383 : Nat.Prime 440383 := by
  refine lucas_prime 440383 3 [(2,1), (3,1), (19,1), (3863,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3863 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_481297 : Nat.Prime 481297 := by
  refine lucas_prime 481297 7 [(2,4), (3,1), (37,1), (271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_722011 : Nat.Prime 722011 := by
  refine lucas_prime 722011 2 [(2,1), (3,1), (5,1), (41,1), (587,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 587 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_2228183 : Nat.Prime 2228183 := by
  refine lucas_prime 2228183 5 [(2,1), (11,1), (101281,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_101281, by decide⟩
private lemma pr_2246053 : Nat.Prime 2246053 := by
  refine lucas_prime 2246053 5 [(2,2), (3,1), (187171,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_187171, by decide⟩
private lemma pr_2471747 : Nat.Prime 2471747 := by
  refine lucas_prime 2471747 2 [(2,1), (59,1), (20947,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_20947, by decide⟩
private lemma pr_3109969 : Nat.Prime 3109969 := by
  refine lucas_prime 3109969 13 [(2,4), (3,3), (23,1), (313,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 313 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_4108889 : Nat.Prime 4108889 := by
  refine lucas_prime 4108889 3 [(2,3), (7,1), (239,1), (307,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 239 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 307 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_4108891 : Nat.Prime 4108891 := by
  refine lucas_prime 4108891 2 [(2,1), (3,1), (5,1), (136963,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_136963, by decide⟩
private lemma pr_4355831 : Nat.Prime 4355831 := by
  refine lucas_prime 4355831 7 [(2,1), (5,1), (435583,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_435583, by decide⟩
private lemma pr_4355833 : Nat.Prime 4355833 := by
  refine lucas_prime 4355833 5 [(2,3), (3,1), (13,1), (23,1), (607,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 607 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_4456367 : Nat.Prime 4456367 := by
  refine lucas_prime 4456367 5 [(2,1), (2228183,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2228183, by decide⟩
private lemma pr_4456369 : Nat.Prime 4456369 := by
  refine lucas_prime 4456369 17 [(2,4), (3,2), (7,1), (4421,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4421 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_5139347 : Nat.Prime 5139347 := by
  refine lucas_prime 5139347 2 [(2,1), (73,1), (35201,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_35201, by decide⟩
private lemma pr_5139349 : Nat.Prime 5139349 := by
  refine lucas_prime 5139349 2 [(2,2), (3,1), (19,1), (22541,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_22541, by decide⟩
private lemma pr_5470961 : Nat.Prime 5470961 := by
  refine lucas_prime 5470961 6 [(2,4), (5,1), (11,1), (6217,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6217 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_5470963 : Nat.Prime 5470963 := by
  refine lucas_prime 5470963 2 [(2,1), (3,1), (7,1), (130261,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_130261, by decide⟩
private lemma pr_6713321 : Nat.Prime 6713321 := by
  refine lucas_prime 6713321 3 [(2,3), (5,1), (157,1), (1069,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 157 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1069 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_6713323 : Nat.Prime 6713323 := by
  refine lucas_prime 6713323 3 [(2,1), (3,1), (7,1), (11,2), (1321,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1321 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_7220111 : Nat.Prime 7220111 := by
  refine lucas_prime 7220111 19 [(2,1), (5,1), (722011,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_722011, by decide⟩
private lemma pr_7220113 : Nat.Prime 7220113 := by
  refine lucas_prime 7220113 5 [(2,4), (3,1), (349,1), (431,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 431 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_7349609 : Nat.Prime 7349609 := by
  refine lucas_prime 7349609 3 [(2,3), (7,2), (18749,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_18749, by decide⟩
private lemma pr_7349611 : Nat.Prime 7349611 := by
  refine lucas_prime 7349611 2 [(2,1), (3,1), (5,1), (17,1), (14411,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_14411, by decide⟩
private lemma pr_8994101 : Nat.Prime 8994101 := by
  refine lucas_prime 8994101 2 [(2,2), (5,2), (53,1), (1697,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1697 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8994103 : Nat.Prime 8994103 := by
  refine lucas_prime 8994103 3 [(2,1), (3,1), (13,1), (115309,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_115309, by decide⟩
private lemma pr_9728261 : Nat.Prime 9728261 := by
  refine lucas_prime 9728261 2 [(2,2), (5,1), (401,1), (1213,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 401 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1213 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9728263 : Nat.Prime 9728263 := by
  refine lucas_prime 9728263 5 [(2,1), (3,5), (37,1), (541,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 541 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10030751 : Nat.Prime 10030751 := by
  refine lucas_prime 10030751 11 [(2,1), (5,3), (40123,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_40123, by decide⟩
private lemma pr_10030753 : Nat.Prime 10030753 := by
  refine lucas_prime 10030753 5 [(2,5), (3,2), (29,1), (1201,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1201 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10569191 : Nat.Prime 10569191 := by
  refine lucas_prime 10569191 19 [(2,1), (5,1), (23,1), (45953,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_45953, by decide⟩
private lemma pr_10569193 : Nat.Prime 10569193 := by
  refine lucas_prime 10569193 7 [(2,3), (3,1), (440383,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_440383, by decide⟩
private lemma pr_10883987 : Nat.Prime 10883987 := by
  refine lucas_prime 10883987 2 [(2,1), (61,1), (89213,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_89213, by decide⟩
private lemma pr_10883989 : Nat.Prime 10883989 := by
  refine lucas_prime 10883989 2 [(2,2), (3,2), (43,1), (79,1), (89,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11283029 : Nat.Prime 11283029 := by
  refine lucas_prime 11283029 2 [(2,2), (43,1), (65599,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_65599, by decide⟩
private lemma pr_11283031 : Nat.Prime 11283031 := by
  refine lucas_prime 11283031 3 [(2,1), (3,3), (5,1), (11,1), (29,1), (131,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11363687 : Nat.Prime 11363687 := by
  refine lucas_prime 11363687 5 [(2,1), (109,1), (52127,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_52127, by decide⟩
private lemma pr_11363689 : Nat.Prime 11363689 := by
  refine lucas_prime 11363689 11 [(2,3), (3,2), (7,2), (3221,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3221 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12020381 : Nat.Prime 12020381 := by
  refine lucas_prime 12020381 2 [(2,2), (5,1), (41,1), (107,1), (137,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 137 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12020383 : Nat.Prime 12020383 := by
  refine lucas_prime 12020383 5 [(2,1), (3,2), (11,2), (5519,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5519 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12439877 : Nat.Prime 12439877 := by
  refine lucas_prime 12439877 2 [(2,2), (3109969,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3109969, by decide⟩
private lemma pr_12439879 : Nat.Prime 12439879 := by
  refine lucas_prime 12439879 3 [(2,1), (3,1), (11,1), (188483,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_188483, by decide⟩
private lemma pr_12524891 : Nat.Prime 12524891 := by
  refine lucas_prime 12524891 6 [(2,1), (5,1), (7,2), (25561,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_25561, by decide⟩
private lemma pr_12524893 : Nat.Prime 12524893 := by
  refine lucas_prime 12524893 2 [(2,2), (3,1), (479,1), (2179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 479 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2179 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13476317 : Nat.Prime 13476317 := by
  refine lucas_prime 13476317 2 [(2,2), (7,1), (481297,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_481297, by decide⟩
private lemma pr_13476319 : Nat.Prime 13476319 := by
  refine lucas_prime 13476319 29 [(2,1), (3,1), (2246053,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2246053, by decide⟩
private lemma pr_14190347 : Nat.Prime 14190347 := by
  refine lucas_prime 14190347 2 [(2,1), (41,1), (173053,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_173053, by decide⟩
private lemma pr_14190349 : Nat.Prime 14190349 := by
  refine lucas_prime 14190349 2 [(2,2), (3,1), (661,1), (1789,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 661 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1789 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14830481 : Nat.Prime 14830481 := by
  refine lucas_prime 14830481 3 [(2,4), (5,1), (7,1), (71,1), (373,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 373 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14830483 : Nat.Prime 14830483 := by
  refine lucas_prime 14830483 2 [(2,1), (3,1), (2471747,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2471747, by decide⟩
private lemma pr_16152551 : Nat.Prime 16152551 := by
  refine lucas_prime 16152551 7 [(2,1), (5,2), (17,1), (31,1), (613,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 613 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_16152553 : Nat.Prime 16152553 := by
  refine lucas_prime 16152553 5 [(2,3), (3,2), (13,1), (17257,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_17257, by decide⟩

private def twins : List ℕ := [2027, 2087, 2111, 2267, 2339, 2591, 2687, 2711, 2999, 3119, 3167, 3251, 3299, 3359, 3371, 3467, 3527, 3539, 3671, 3767, 3851, 4019]
private lemma tchk0 : (List.range' 2027 51 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true := by decide
private lemma tchk1 : (List.range' 2231 51 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true := by decide
private lemma tchk2 : (List.range' 2435 51 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true := by decide
private lemma tchk3 : (List.range' 2639 51 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true := by decide
private lemma tchk4 : (List.range' 2843 51 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true := by decide
private lemma tchk5 : (List.range' 3047 51 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true := by decide
private lemma tchk6 : (List.range' 3251 51 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true := by decide
private lemma tchk7 : (List.range' 3455 51 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true := by decide
private lemma tchk8 : (List.range' 3659 51 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true := by decide
private lemma tchk9 : (List.range' 3863 46 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true := by decide
private lemma mem_twins {p : ℕ} (hlo : 2023 < p) (hhi : p ≤ 4046) (hp : p.Prime) (hp2 : (p + 2).Prime) (hmod : p % 4 = 3) : p ∈ twins := by
  by_contra hnot
  have hstep : ∀ lo len : ℕ, (List.range' lo len 4).all (fun x => decide (x ∈ twins) || !isPrimeSmall x || !isPrimeSmall (x + 2)) = true →
      lo % 4 = 3 → lo ≤ p → p < lo + 4 * len → False := by
    intro lo len hchk hlom h1 h2
    have h := List.all_eq_true.mp hchk p (List.mem_range'.mpr ⟨(p - lo) / 4, by omega, by omega⟩)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with (hm | hf1) | hf2
    · exact hnot hm
    · exact absurd ((isPrimeSmall_iff (by omega)).mpr hp) (by rw [hf1]; decide)
    · exact absurd ((isPrimeSmall_iff (by omega)).mpr hp2) (by rw [hf2]; decide)
  if h_0 : p ≤ 2227 then exact hstep 2027 51 tchk0 (by norm_num) (by omega) (by omega) else
  if h_1 : p ≤ 2431 then exact hstep 2231 51 tchk1 (by norm_num) (by omega) (by omega) else
  if h_2 : p ≤ 2635 then exact hstep 2435 51 tchk2 (by norm_num) (by omega) (by omega) else
  if h_3 : p ≤ 2839 then exact hstep 2639 51 tchk3 (by norm_num) (by omega) (by omega) else
  if h_4 : p ≤ 3043 then exact hstep 2843 51 tchk4 (by norm_num) (by omega) (by omega) else
  if h_5 : p ≤ 3247 then exact hstep 3047 51 tchk5 (by norm_num) (by omega) (by omega) else
  if h_6 : p ≤ 3451 then exact hstep 3251 51 tchk6 (by norm_num) (by omega) (by omega) else
  if h_7 : p ≤ 3655 then exact hstep 3455 51 tchk7 (by norm_num) (by omega) (by omega) else
  if h_8 : p ≤ 3859 then exact hstep 3659 51 tchk8 (by norm_num) (by omega) (by omega) else
  exact hstep 3863 46 tchk9 (by norm_num) (by omega) (by omega)

theorem OMA.solution :
    OMA.R_oeis_a079629_R2_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hp2 hmod
  have hm := mem_twins hlo hhi hp hp2 hmod
  simp only [twins, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4108889, pr_4108889, pr_4108891, by norm_num, by norm_num⟩
  · exact ⟨4355831, pr_4355831, pr_4355833, by norm_num, by norm_num⟩
  · exact ⟨4456367, pr_4456367, pr_4456369, by norm_num, by norm_num⟩
  · exact ⟨5139347, pr_5139347, pr_5139349, by norm_num, by norm_num⟩
  · exact ⟨5470961, pr_5470961, pr_5470963, by norm_num, by norm_num⟩
  · exact ⟨6713321, pr_6713321, pr_6713323, by norm_num, by norm_num⟩
  · exact ⟨7220111, pr_7220111, pr_7220113, by norm_num, by norm_num⟩
  · exact ⟨7349609, pr_7349609, pr_7349611, by norm_num, by norm_num⟩
  · exact ⟨8994101, pr_8994101, pr_8994103, by norm_num, by norm_num⟩
  · exact ⟨9728261, pr_9728261, pr_9728263, by norm_num, by norm_num⟩
  · exact ⟨10030751, pr_10030751, pr_10030753, by norm_num, by norm_num⟩
  · exact ⟨10569191, pr_10569191, pr_10569193, by norm_num, by norm_num⟩
  · exact ⟨10883987, pr_10883987, pr_10883989, by norm_num, by norm_num⟩
  · exact ⟨11283029, pr_11283029, pr_11283031, by norm_num, by norm_num⟩
  · exact ⟨11363687, pr_11363687, pr_11363689, by norm_num, by norm_num⟩
  · exact ⟨12020381, pr_12020381, pr_12020383, by norm_num, by norm_num⟩
  · exact ⟨12439877, pr_12439877, pr_12439879, by norm_num, by norm_num⟩
  · exact ⟨12524891, pr_12524891, pr_12524893, by norm_num, by norm_num⟩
  · exact ⟨13476317, pr_13476317, pr_13476319, by norm_num, by norm_num⟩
  · exact ⟨14190347, pr_14190347, pr_14190349, by norm_num, by norm_num⟩
  · exact ⟨14830481, pr_14830481, pr_14830483, by norm_num, by norm_num⟩
  · exact ⟨16152551, pr_16152551, pr_16152553, by norm_num, by norm_num⟩
