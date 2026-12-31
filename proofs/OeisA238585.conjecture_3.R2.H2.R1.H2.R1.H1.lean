import OMAReductions.R_OeisA238585_conjecture_3_R2_H2_R1_H2_R1

-- Proof OeisA238585.conjecture_3.R2.H2.R1.H2.R1.H1:
-- Every n ∈ (400, 800] has an explicit prime p < n such that
-- prime(n)^2 + (prime(p) - 1)^2 is prime (≤ 37625261), certified via
-- 100-element prime-count blocks and 684 Lucas primality certificates
-- (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def isPrimeSmall (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 10000) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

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
      have : ∀ q : ℕ, q ≤ 101 → q ∈ smallPrimes ∨ ¬ q.Prime := by
        intro q hq; interval_cases q <;> decide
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
  | fuel + 1, b, n =>
    if n = 0 then 1 % m
    else
      let h := powMod m fuel ((b * b) % m) (n / 2)
      if n % 2 = 0 then h else (b * h) % m

private lemma powMod_eq (m : ℕ) :
    ∀ (fuel b n : ℕ), n < 2 ^ fuel → powMod m fuel b n = b ^ n % m
  | 0, b, n, hn => by
    have : n = 0 := by omega
    subst this; simp [powMod]
  | fuel + 1, b, n, hn => by
    unfold powMod
    split_ifs with h0 h2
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

private def prodList : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: r => p ^ e * prodList r

private lemma lucas_prime (p a : ℕ) (fs : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hp_lt : p < 2 ^ 26)
    (hprod : prodList fs = p - 1)
    (hf1 : powMod p 26 a (p - 1) = 1)
    (hqs : ∀ pe ∈ fs, pe.1.Prime ∧ powMod p 26 a ((p - 1) / pe.1) ≠ 1) : p.Prime := by
  have h1_lt : 1 < p := by omega
  have hne : NeZero p := ⟨by omega⟩
  have hpow_eq : ∀ k : ℕ, k ≤ p - 1 → powMod p 26 a k = a ^ k % p := fun k hk =>
    powMod_eq p 26 a k (by omega)
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← hpow_eq (p - 1) (le_refl _), hf1, Nat.cast_one]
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
          · obtain ⟨pe, hm, hdvd_pe⟩ := ih h2
            exact ⟨pe, List.mem_cons_of_mem _ hm, hdvd_pe⟩
      exact haux fs hq_dvd_prod
    obtain ⟨pe, hpe_mem, hq_dvd_pe⟩ := hmem
    obtain ⟨hpe_prime, hpe_ne1⟩ := hqs pe hpe_mem
    have hq_eq : d.minFac = pe.1 := (Nat.prime_dvd_prime_iff_eq hq_prime hpe_prime).mp hq_dvd_pe
    rw [hq_eq] at hq_dvd_d
    obtain ⟨c, hc⟩ := hq_dvd_d
    have hord_dvd : orderOf u ∣ (p - 1) / pe.1 := by
      refine ⟨c, ?_⟩
      have : p - 1 = (orderOf u * c) * pe.1 := by rw [hd, hc]; ring
      rw [this, Nat.mul_div_cancel _ hpe_prime.pos]
    have hpow1_u : u ^ ((p - 1) / pe.1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    have hpow1_z : ((a ^ ((p - 1) / pe.1) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, ← hu_val]
      have := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hpow1_u
      simpa using this
    have hmod1 : a ^ ((p - 1) / pe.1) % p = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (a ^ ((p - 1) / pe.1) % p) 1 p).mp (by simpa using hpow1_z)
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt h1_lt] at h
      exact h
    exact hpe_ne1 ((hpow_eq _ (Nat.div_le_self _ _)).trans hmod1)
  have hle_tot : p - 1 ≤ p.totient := by
    rw [← hord_eq, ← ZMod.card_units_eq_totient p]
    exact orderOf_le_card_univ
  have htot_lt : p.totient < p := Nat.totient_lt p (by omega)
  have htot_eq : p.totient = p - 1 := by omega
  exact (Nat.totient_eq_iff_prime (by omega)).mp htot_eq

private lemma pr_10169 : Nat.Prime 10169 := by
  refine lucas_prime 10169 3 [(2,3), (31,1), (41,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10453 : Nat.Prime 10453 := by
  refine lucas_prime 10453 5 [(2,2), (3,1), (13,1), (67,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10657 : Nat.Prime 10657 := by
  refine lucas_prime 10657 7 [(2,5), (3,2), (37,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10883 : Nat.Prime 10883 := by
  refine lucas_prime 10883 2 [(2,1), (5441,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5441 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11149 : Nat.Prime 11149 := by
  refine lucas_prime 11149 10 [(2,2), (3,1), (929,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 929 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11261 : Nat.Prime 11261 := by
  refine lucas_prime 11261 2 [(2,2), (5,1), (563,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 563 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11369 : Nat.Prime 11369 := by
  refine lucas_prime 11369 3 [(2,3), (7,2), (29,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11593 : Nat.Prime 11593 := by
  refine lucas_prime 11593 5 [(2,3), (3,2), (7,1), (23,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11719 : Nat.Prime 11719 := by
  refine lucas_prime 11719 6 [(2,1), (3,3), (7,1), (31,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11959 : Nat.Prime 11959 := by
  refine lucas_prime 11959 3 [(2,1), (3,1), (1993,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1993 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12101 : Nat.Prime 12101 := by
  refine lucas_prime 12101 3 [(2,2), (5,2), (11,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12119 : Nat.Prime 12119 := by
  refine lucas_prime 12119 7 [(2,1), (73,1), (83,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12241 : Nat.Prime 12241 := by
  refine lucas_prime 12241 7 [(2,4), (3,2), (5,1), (17,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12347 : Nat.Prime 12347 := by
  refine lucas_prime 12347 2 [(2,1), (6173,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6173 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12401 : Nat.Prime 12401 := by
  refine lucas_prime 12401 3 [(2,4), (5,2), (31,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12409 : Nat.Prime 12409 := by
  refine lucas_prime 12409 7 [(2,3), (3,1), (11,1), (47,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12511 : Nat.Prime 12511 := by
  refine lucas_prime 12511 3 [(2,1), (3,2), (5,1), (139,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 139 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12583 : Nat.Prime 12583 := by
  refine lucas_prime 12583 5 [(2,1), (3,3), (233,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 233 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13109 : Nat.Prime 13109 := by
  refine lucas_prime 13109 2 [(2,2), (29,1), (113,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14293 : Nat.Prime 14293 := by
  refine lucas_prime 14293 6 [(2,2), (3,2), (397,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 397 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14303 : Nat.Prime 14303 := by
  refine lucas_prime 14303 5 [(2,1), (7151,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7151 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14593 : Nat.Prime 14593 := by
  refine lucas_prime 14593 5 [(2,8), (3,1), (19,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14939 : Nat.Prime 14939 := by
  refine lucas_prime 14939 2 [(2,1), (7,1), (11,1), (97,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15601 : Nat.Prime 15601 := by
  refine lucas_prime 15601 23 [(2,4), (3,1), (5,2), (13,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15683 : Nat.Prime 15683 := by
  refine lucas_prime 15683 2 [(2,1), (7841,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7841 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_16267 : Nat.Prime 16267 := by
  refine lucas_prime 16267 3 [(2,1), (3,1), (2711,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2711 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_16879 : Nat.Prime 16879 := by
  refine lucas_prime 16879 3 [(2,1), (3,1), (29,1), (97,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17041 : Nat.Prime 17041 := by
  refine lucas_prime 17041 7 [(2,4), (3,1), (5,1), (71,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17209 : Nat.Prime 17209 := by
  refine lucas_prime 17209 14 [(2,3), (3,2), (239,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 239 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17341 : Nat.Prime 17341 := by
  refine lucas_prime 17341 6 [(2,2), (3,1), (5,1), (17,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17351 : Nat.Prime 17351 := by
  refine lucas_prime 17351 11 [(2,1), (5,2), (347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 347 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17599 : Nat.Prime 17599 := by
  refine lucas_prime 17599 6 [(2,1), (3,1), (7,1), (419,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18217 : Nat.Prime 18217 := by
  refine lucas_prime 18217 7 [(2,3), (3,2), (11,1), (23,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18521 : Nat.Prime 18521 := by
  refine lucas_prime 18521 3 [(2,3), (5,1), (463,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 463 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18691 : Nat.Prime 18691 := by
  refine lucas_prime 18691 3 [(2,1), (3,1), (5,1), (7,1), (89,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19079 : Nat.Prime 19079 := by
  refine lucas_prime 19079 7 [(2,1), (9539,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9539 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19289 : Nat.Prime 19289 := by
  refine lucas_prime 19289 3 [(2,3), (2411,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2411 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20201 : Nat.Prime 20201 := by
  refine lucas_prime 20201 6 [(2,3), (5,2), (101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20399 : Nat.Prime 20399 := by
  refine lucas_prime 20399 7 [(2,1), (7,1), (31,1), (47,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_21493 : Nat.Prime 21493 := by
  refine lucas_prime 21493 2 [(2,2), (3,3), (199,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_21767 : Nat.Prime 21767 := by
  refine lucas_prime 21767 5 [(2,1), (10883,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_10883, by decide⟩
private lemma pr_22003 : Nat.Prime 22003 := by
  refine lucas_prime 22003 2 [(2,1), (3,1), (19,1), (193,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 193 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_23509 : Nat.Prime 23509 := by
  refine lucas_prime 23509 2 [(2,2), (3,2), (653,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 653 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_23857 : Nat.Prime 23857 := by
  refine lucas_prime 23857 5 [(2,4), (3,1), (7,1), (71,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_23929 : Nat.Prime 23929 := by
  refine lucas_prime 23929 7 [(2,3), (3,1), (997,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 997 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_24239 : Nat.Prime 24239 := by
  refine lucas_prime 24239 13 [(2,1), (12119,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12119, by decide⟩
private lemma pr_24499 : Nat.Prime 24499 := by
  refine lucas_prime 24499 2 [(2,1), (3,2), (1361,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1361 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_24631 : Nat.Prime 24631 := by
  refine lucas_prime 24631 3 [(2,1), (3,1), (5,1), (821,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 821 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_24733 : Nat.Prime 24733 := by
  refine lucas_prime 24733 2 [(2,2), (3,3), (229,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_25579 : Nat.Prime 25579 := by
  refine lucas_prime 25579 2 [(2,1), (3,2), (7,2), (29,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_26641 : Nat.Prime 26641 := by
  refine lucas_prime 26641 7 [(2,4), (3,2), (5,1), (37,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_26687 : Nat.Prime 26687 := by
  refine lucas_prime 26687 5 [(2,1), (11,1), (1213,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1213 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_27673 : Nat.Prime 27673 := by
  refine lucas_prime 27673 11 [(2,3), (3,1), (1153,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1153 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_27691 : Nat.Prime 27691 := by
  refine lucas_prime 27691 3 [(2,1), (3,1), (5,1), (13,1), (71,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_27901 : Nat.Prime 27901 := by
  refine lucas_prime 27901 2 [(2,2), (3,2), (5,2), (31,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_28631 : Nat.Prime 28631 := by
  refine lucas_prime 28631 11 [(2,1), (5,1), (7,1), (409,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 409 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_28771 : Nat.Prime 28771 := by
  refine lucas_prime 28771 2 [(2,1), (3,1), (5,1), (7,1), (137,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 137 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_29879 : Nat.Prime 29879 := by
  refine lucas_prime 29879 11 [(2,1), (14939,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_14939, by decide⟩
private lemma pr_30181 : Nat.Prime 30181 := by
  refine lucas_prime 30181 2 [(2,2), (3,1), (5,1), (503,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 503 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_30319 : Nat.Prime 30319 := by
  refine lucas_prime 30319 3 [(2,1), (3,1), (31,1), (163,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_31231 : Nat.Prime 31231 := by
  refine lucas_prime 31231 6 [(2,1), (3,2), (5,1), (347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 347 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_31667 : Nat.Prime 31667 := by
  refine lucas_prime 31667 2 [(2,1), (71,1), (223,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 223 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_32083 : Nat.Prime 32083 := by
  refine lucas_prime 32083 2 [(2,1), (3,1), (5347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5347 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_32321 : Nat.Prime 32321 := by
  refine lucas_prime 32321 6 [(2,6), (5,1), (101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_32789 : Nat.Prime 32789 := by
  refine lucas_prime 32789 2 [(2,2), (7,1), (1171,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1171 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_32933 : Nat.Prime 32933 := by
  refine lucas_prime 32933 2 [(2,2), (8233,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8233 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_33791 : Nat.Prime 33791 := by
  refine lucas_prime 33791 7 [(2,1), (5,1), (31,1), (109,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_34313 : Nat.Prime 34313 := by
  refine lucas_prime 34313 3 [(2,3), (4289,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4289 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_34703 : Nat.Prime 34703 := by
  refine lucas_prime 34703 5 [(2,1), (17351,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_17351, by decide⟩
private lemma pr_35051 : Nat.Prime 35051 := by
  refine lucas_prime 35051 2 [(2,1), (5,2), (701,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 701 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_35933 : Nat.Prime 35933 := by
  refine lucas_prime 35933 2 [(2,2), (13,1), (691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 691 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_38611 : Nat.Prime 38611 := by
  refine lucas_prime 38611 3 [(2,1), (3,3), (5,1), (11,1), (13,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_39097 : Nat.Prime 39097 := by
  refine lucas_prime 39097 5 [(2,3), (3,3), (181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 181 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_39733 : Nat.Prime 39733 := by
  refine lucas_prime 39733 2 [(2,2), (3,1), (7,1), (11,1), (43,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_40343 : Nat.Prime 40343 := by
  refine lucas_prime 40343 5 [(2,1), (23,1), (877,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 877 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_40639 : Nat.Prime 40639 := by
  refine lucas_prime 40639 7 [(2,1), (3,1), (13,1), (521,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 521 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_40897 : Nat.Prime 40897 := by
  refine lucas_prime 40897 5 [(2,6), (3,2), (71,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_40927 : Nat.Prime 40927 := by
  refine lucas_prime 40927 3 [(2,1), (3,1), (19,1), (359,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 359 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_41183 : Nat.Prime 41183 := by
  refine lucas_prime 41183 5 [(2,1), (59,1), (349,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_41299 : Nat.Prime 41299 := by
  refine lucas_prime 41299 2 [(2,1), (3,1), (6883,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6883 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_43189 : Nat.Prime 43189 := by
  refine lucas_prime 43189 2 [(2,2), (3,1), (59,1), (61,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_44917 : Nat.Prime 44917 := by
  refine lucas_prime 44917 5 [(2,2), (3,1), (19,1), (197,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_45131 : Nat.Prime 45131 := by
  refine lucas_prime 45131 2 [(2,1), (5,1), (4513,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4513 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_45137 : Nat.Prime 45137 := by
  refine lucas_prime 45137 3 [(2,4), (7,1), (13,1), (31,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_45427 : Nat.Prime 45427 := by
  refine lucas_prime 45427 3 [(2,1), (3,1), (67,1), (113,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_46183 : Nat.Prime 46183 := by
  refine lucas_prime 46183 3 [(2,1), (3,1), (43,1), (179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 179 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_46471 : Nat.Prime 46471 := by
  refine lucas_prime 46471 3 [(2,1), (3,1), (5,1), (1549,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1549 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_46771 : Nat.Prime 46771 := by
  refine lucas_prime 46771 2 [(2,1), (3,1), (5,1), (1559,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1559 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_46877 : Nat.Prime 46877 := by
  refine lucas_prime 46877 2 [(2,2), (11719,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_11719, by decide⟩
private lemma pr_46997 : Nat.Prime 46997 := by
  refine lucas_prime 46997 2 [(2,2), (31,1), (379,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 379 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_48479 : Nat.Prime 48479 := by
  refine lucas_prime 48479 7 [(2,1), (24239,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_24239, by decide⟩
private lemma pr_52189 : Nat.Prime 52189 := by
  refine lucas_prime 52189 13 [(2,2), (3,1), (4349,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4349 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_52387 : Nat.Prime 52387 := by
  refine lucas_prime 52387 2 [(2,1), (3,1), (8731,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8731 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_54499 : Nat.Prime 54499 := by
  refine lucas_prime 54499 3 [(2,1), (3,1), (31,1), (293,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 293 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_55609 : Nat.Prime 55609 := by
  refine lucas_prime 55609 13 [(2,3), (3,1), (7,1), (331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 331 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_55621 : Nat.Prime 55621 := by
  refine lucas_prime 55621 2 [(2,2), (3,3), (5,1), (103,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_56053 : Nat.Prime 56053 := by
  refine lucas_prime 56053 2 [(2,2), (3,4), (173,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_58129 : Nat.Prime 58129 := by
  refine lucas_prime 58129 13 [(2,4), (3,1), (7,1), (173,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_58231 : Nat.Prime 58231 := by
  refine lucas_prime 58231 6 [(2,1), (3,2), (5,1), (647,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 647 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_58831 : Nat.Prime 58831 := by
  refine lucas_prime 58831 11 [(2,1), (3,1), (5,1), (37,1), (53,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_63097 : Nat.Prime 63097 := by
  refine lucas_prime 63097 5 [(2,3), (3,1), (11,1), (239,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 239 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_63409 : Nat.Prime 63409 := by
  refine lucas_prime 63409 7 [(2,4), (3,1), (1321,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1321 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_64793 : Nat.Prime 64793 := by
  refine lucas_prime 64793 3 [(2,3), (7,1), (13,1), (89,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_66919 : Nat.Prime 66919 := by
  refine lucas_prime 66919 6 [(2,1), (3,1), (19,1), (587,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 587 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_67751 : Nat.Prime 67751 := by
  refine lucas_prime 67751 13 [(2,1), (5,3), (271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_69239 : Nat.Prime 69239 := by
  refine lucas_prime 69239 7 [(2,1), (13,1), (2663,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2663 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_69691 : Nat.Prime 69691 := by
  refine lucas_prime 69691 2 [(2,1), (3,1), (5,1), (23,1), (101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_71867 : Nat.Prime 71867 := by
  refine lucas_prime 71867 2 [(2,1), (35933,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_35933, by decide⟩
private lemma pr_72719 : Nat.Prime 72719 := by
  refine lucas_prime 72719 11 [(2,1), (103,1), (353,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 353 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_74357 : Nat.Prime 74357 := by
  refine lucas_prime 74357 2 [(2,2), (29,1), (641,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 641 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_74611 : Nat.Prime 74611 := by
  refine lucas_prime 74611 2 [(2,1), (3,2), (5,1), (829,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 829 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_74857 : Nat.Prime 74857 := by
  refine lucas_prime 74857 5 [(2,3), (3,1), (3119,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3119 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_75913 : Nat.Prime 75913 := by
  refine lucas_prime 75913 5 [(2,3), (3,1), (3163,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3163 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_76771 : Nat.Prime 76771 := by
  refine lucas_prime 76771 2 [(2,1), (3,2), (5,1), (853,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 853 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_78049 : Nat.Prime 78049 := by
  refine lucas_prime 78049 7 [(2,5), (3,2), (271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_80687 : Nat.Prime 80687 := by
  refine lucas_prime 80687 5 [(2,1), (40343,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_40343, by decide⟩
private lemma pr_80749 : Nat.Prime 80749 := by
  refine lucas_prime 80749 2 [(2,2), (3,2), (2243,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2243 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_84017 : Nat.Prime 84017 := by
  refine lucas_prime 84017 3 [(2,4), (59,1), (89,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_84673 : Nat.Prime 84673 := by
  refine lucas_prime 84673 10 [(2,6), (3,3), (7,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_84793 : Nat.Prime 84793 := by
  refine lucas_prime 84793 5 [(2,3), (3,1), (3533,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3533 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_85661 : Nat.Prime 85661 := by
  refine lucas_prime 85661 2 [(2,2), (5,1), (4283,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4283 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_86371 : Nat.Prime 86371 := by
  refine lucas_prime 86371 3 [(2,1), (3,1), (5,1), (2879,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2879 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_91387 : Nat.Prime 91387 := by
  refine lucas_prime 91387 2 [(2,1), (3,2), (5077,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5077 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_92179 : Nat.Prime 92179 := by
  refine lucas_prime 92179 3 [(2,1), (3,4), (569,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 569 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_92243 : Nat.Prime 92243 := by
  refine lucas_prime 92243 2 [(2,1), (17,1), (2713,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2713 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_94777 : Nat.Prime 94777 := by
  refine lucas_prime 94777 10 [(2,3), (3,1), (11,1), (359,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 359 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_95429 : Nat.Prime 95429 := by
  refine lucas_prime 95429 2 [(2,2), (23857,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_23857, by decide⟩
private lemma pr_96001 : Nat.Prime 96001 := by
  refine lucas_prime 96001 7 [(2,8), (3,1), (5,3)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_97967 : Nat.Prime 97967 := by
  refine lucas_prime 97967 5 [(2,1), (11,1), (61,1), (73,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_105239 : Nat.Prime 105239 := by
  refine lucas_prime 105239 14 [(2,1), (7,1), (7517,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7517 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_106681 : Nat.Prime 106681 := by
  refine lucas_prime 106681 23 [(2,3), (3,1), (5,1), (7,1), (127,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_107509 : Nat.Prime 107509 := by
  refine lucas_prime 107509 6 [(2,2), (3,1), (17,2), (31,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_108191 : Nat.Prime 108191 := by
  refine lucas_prime 108191 13 [(2,1), (5,1), (31,1), (349,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_109987 : Nat.Prime 109987 := by
  refine lucas_prime 109987 3 [(2,1), (3,1), (23,1), (797,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 797 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_113161 : Nat.Prime 113161 := by
  refine lucas_prime 113161 7 [(2,3), (3,1), (5,1), (23,1), (41,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_116663 : Nat.Prime 116663 := by
  refine lucas_prime 116663 5 [(2,1), (7,1), (13,1), (641,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 641 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_123491 : Nat.Prime 123491 := by
  refine lucas_prime 123491 2 [(2,1), (5,1), (53,1), (233,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 233 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_123653 : Nat.Prime 123653 := by
  refine lucas_prime 123653 2 [(2,2), (19,1), (1627,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1627 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_123733 : Nat.Prime 123733 := by
  refine lucas_prime 123733 6 [(2,2), (3,2), (7,1), (491,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 491 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_125399 : Nat.Prime 125399 := by
  refine lucas_prime 125399 7 [(2,1), (7,1), (13,2), (53,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_129587 : Nat.Prime 129587 := by
  refine lucas_prime 129587 2 [(2,1), (64793,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_64793, by decide⟩
private lemma pr_133087 : Nat.Prime 133087 := by
  refine lucas_prime 133087 5 [(2,1), (3,1), (41,1), (541,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 541 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_135913 : Nat.Prime 135913 := by
  refine lucas_prime 135913 5 [(2,3), (3,1), (7,1), (809,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 809 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_139439 : Nat.Prime 139439 := by
  refine lucas_prime 139439 11 [(2,1), (13,1), (31,1), (173,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_143873 : Nat.Prime 143873 := by
  refine lucas_prime 143873 3 [(2,9), (281,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 281 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_160441 : Nat.Prime 160441 := by
  refine lucas_prime 160441 11 [(2,3), (3,1), (5,1), (7,1), (191,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 191 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_166147 : Nat.Prime 166147 := by
  refine lucas_prime 166147 3 [(2,1), (3,1), (27691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_27691, by decide⟩
private lemma pr_168151 : Nat.Prime 168151 := by
  refine lucas_prime 168151 3 [(2,1), (3,1), (5,2), (19,1), (59,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_208993 : Nat.Prime 208993 := by
  refine lucas_prime 208993 5 [(2,5), (3,1), (7,1), (311,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 311 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_209201 : Nat.Prime 209201 := by
  refine lucas_prime 209201 6 [(2,4), (5,2), (523,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 523 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_209549 : Nat.Prime 209549 := by
  refine lucas_prime 209549 2 [(2,2), (52387,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_52387, by decide⟩
private lemma pr_221233 : Nat.Prime 221233 := by
  refine lucas_prime 221233 15 [(2,4), (3,1), (11,1), (419,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_247069 : Nat.Prime 247069 := by
  refine lucas_prime 247069 2 [(2,2), (3,2), (6863,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6863 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_260263 : Nat.Prime 260263 := by
  refine lucas_prime 260263 3 [(2,1), (3,2), (19,1), (761,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 761 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_267677 : Nat.Prime 267677 := by
  refine lucas_prime 267677 2 [(2,2), (66919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_66919, by decide⟩
private lemma pr_275419 : Nat.Prime 275419 := by
  refine lucas_prime 275419 7 [(2,1), (3,2), (11,1), (13,1), (107,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_281063 : Nat.Prime 281063 := by
  refine lucas_prime 281063 5 [(2,1), (89,1), (1579,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1579 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_296797 : Nat.Prime 296797 := by
  refine lucas_prime 296797 2 [(2,2), (3,1), (24733,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_24733, by decide⟩
private lemma pr_301993 : Nat.Prime 301993 := by
  refine lucas_prime 301993 5 [(2,3), (3,1), (12583,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12583, by decide⟩
private lemma pr_303337 : Nat.Prime 303337 := by
  refine lucas_prime 303337 5 [(2,3), (3,2), (11,1), (383,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 383 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_303889 : Nat.Prime 303889 := by
  refine lucas_prime 303889 14 [(2,4), (3,1), (13,1), (487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 487 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_312233 : Nat.Prime 312233 := by
  refine lucas_prime 312233 3 [(2,3), (31,1), (1259,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1259 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_316783 : Nat.Prime 316783 := by
  refine lucas_prime 316783 3 [(2,1), (3,2), (17599,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_17599, by decide⟩
private lemma pr_344243 : Nat.Prime 344243 := by
  refine lucas_prime 344243 2 [(2,1), (19,1), (9059,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9059 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_348487 : Nat.Prime 348487 := by
  refine lucas_prime 348487 3 [(2,1), (3,1), (241,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 241 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_349387 : Nat.Prime 349387 := by
  refine lucas_prime 349387 3 [(2,1), (3,1), (58231,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_58231, by decide⟩
private lemma pr_352771 : Nat.Prime 352771 := by
  refine lucas_prime 352771 3 [(2,1), (3,1), (5,1), (11,1), (1069,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1069 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_368717 : Nat.Prime 368717 := by
  refine lucas_prime 368717 2 [(2,2), (92179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_92179, by decide⟩
private lemma pr_393361 : Nat.Prime 393361 := by
  refine lucas_prime 393361 14 [(2,4), (3,1), (5,1), (11,1), (149,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 149 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_395459 : Nat.Prime 395459 := by
  refine lucas_prime 395459 2 [(2,1), (7,1), (47,1), (601,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 601 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_406507 : Nat.Prime 406507 := by
  refine lucas_prime 406507 3 [(2,1), (3,1), (67751,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_67751, by decide⟩
private lemma pr_409271 : Nat.Prime 409271 := by
  refine lucas_prime 409271 11 [(2,1), (5,1), (40927,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_40927, by decide⟩
private lemma pr_414559 : Nat.Prime 414559 := by
  refine lucas_prime 414559 6 [(2,1), (3,5), (853,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 853 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_428299 : Nat.Prime 428299 := by
  refine lucas_prime 428299 2 [(2,1), (3,1), (13,1), (17,2), (19,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_431203 : Nat.Prime 431203 := by
  refine lucas_prime 431203 2 [(2,1), (3,1), (71867,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_71867, by decide⟩
private lemma pr_431891 : Nat.Prime 431891 := by
  refine lucas_prime 431891 2 [(2,1), (5,1), (43189,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_43189, by decide⟩
private lemma pr_435769 : Nat.Prime 435769 := by
  refine lucas_prime 435769 7 [(2,3), (3,1), (67,1), (271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_445001 : Nat.Prime 445001 := by
  refine lucas_prime 445001 3 [(2,3), (5,4), (89,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_446221 : Nat.Prime 446221 := by
  refine lucas_prime 446221 2 [(2,2), (3,2), (5,1), (37,1), (67,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_461059 : Nat.Prime 461059 := by
  refine lucas_prime 461059 2 [(2,1), (3,1), (13,1), (23,1), (257,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_463451 : Nat.Prime 463451 := by
  refine lucas_prime 463451 10 [(2,1), (5,2), (13,1), (23,1), (31,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_468353 : Nat.Prime 468353 := by
  refine lucas_prime 468353 3 [(2,7), (3659,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3659 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_468491 : Nat.Prime 468491 := by
  refine lucas_prime 468491 2 [(2,1), (5,1), (11,1), (4259,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4259 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_497689 : Nat.Prime 497689 := by
  refine lucas_prime 497689 7 [(2,3), (3,1), (89,1), (233,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 233 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_532349 : Nat.Prime 532349 := by
  refine lucas_prime 532349 2 [(2,2), (133087,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_133087, by decide⟩
private lemma pr_540041 : Nat.Prime 540041 := by
  refine lucas_prime 540041 3 [(2,3), (5,1), (23,1), (587,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 587 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_556211 : Nat.Prime 556211 := by
  refine lucas_prime 556211 2 [(2,1), (5,1), (55621,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_55621, by decide⟩
private lemma pr_579263 : Nat.Prime 579263 := by
  refine lucas_prime 579263 5 [(2,1), (59,1), (4909,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4909 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_593851 : Nat.Prime 593851 := by
  refine lucas_prime 593851 10 [(2,1), (3,1), (5,2), (37,1), (107,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_598931 : Nat.Prime 598931 := by
  refine lucas_prime 598931 2 [(2,1), (5,1), (101,1), (593,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 593 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_608011 : Nat.Prime 608011 := by
  refine lucas_prime 608011 3 [(2,1), (3,1), (5,1), (13,1), (1559,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1559 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_616361 : Nat.Prime 616361 := by
  refine lucas_prime 616361 3 [(2,3), (5,1), (19,1), (811,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 811 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_624467 : Nat.Prime 624467 := by
  refine lucas_prime 624467 2 [(2,1), (312233,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_312233, by decide⟩
private lemma pr_624497 : Nat.Prime 624497 := by
  refine lucas_prime 624497 3 [(2,4), (23,1), (1697,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1697 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_664589 : Nat.Prime 664589 := by
  refine lucas_prime 664589 2 [(2,2), (166147,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_166147, by decide⟩
private lemma pr_667309 : Nat.Prime 667309 := by
  refine lucas_prime 667309 2 [(2,2), (3,1), (55609,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_55609, by decide⟩
private lemma pr_669419 : Nat.Prime 669419 := by
  refine lucas_prime 669419 2 [(2,1), (433,1), (773,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 433 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 773 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_673817 : Nat.Prime 673817 := by
  refine lucas_prime 673817 3 [(2,3), (11,1), (13,1), (19,1), (31,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_681179 : Nat.Prime 681179 := by
  refine lucas_prime 681179 2 [(2,1), (421,1), (809,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 421 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 809 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_681341 : Nat.Prime 681341 := by
  refine lucas_prime 681341 2 [(2,2), (5,1), (11,1), (19,1), (163,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_692641 : Nat.Prime 692641 := by
  refine lucas_prime 692641 17 [(2,5), (3,2), (5,1), (13,1), (37,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_751823 : Nat.Prime 751823 := by
  refine lucas_prime 751823 5 [(2,1), (199,1), (1889,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1889 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_775063 : Nat.Prime 775063 := by
  refine lucas_prime 775063 3 [(2,1), (3,3), (31,1), (463,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 463 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_817039 : Nat.Prime 817039 := by
  refine lucas_prime 817039 11 [(2,1), (3,2), (19,1), (2389,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2389 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_820459 : Nat.Prime 820459 := by
  refine lucas_prime 820459 10 [(2,1), (3,2), (19,1), (2399,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2399 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_851573 : Nat.Prime 851573 := by
  refine lucas_prime 851573 2 [(2,2), (43,1), (4951,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4951 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_852437 : Nat.Prime 852437 := by
  refine lucas_prime 852437 2 [(2,2), (13,3), (97,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_890003 : Nat.Prime 890003 := by
  refine lucas_prime 890003 2 [(2,1), (445001,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_445001, by decide⟩
private lemma pr_893929 : Nat.Prime 893929 := by
  refine lucas_prime 893929 23 [(2,3), (3,1), (7,1), (17,1), (313,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 313 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_925063 : Nat.Prime 925063 := by
  refine lucas_prime 925063 3 [(2,1), (3,1), (53,1), (2909,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2909 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_926903 : Nat.Prime 926903 := by
  refine lucas_prime 926903 5 [(2,1), (463451,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_463451, by decide⟩
private lemma pr_927863 : Nat.Prime 927863 := by
  refine lucas_prime 927863 5 [(2,1), (13,1), (127,1), (281,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 281 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_972347 : Nat.Prime 972347 := by
  refine lucas_prime 972347 2 [(2,1), (31,1), (15683,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_15683, by decide⟩
private lemma pr_976853 : Nat.Prime 976853 := by
  refine lucas_prime 976853 2 [(2,2), (103,1), (2371,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2371 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_987929 : Nat.Prime 987929 := by
  refine lucas_prime 987929 3 [(2,3), (123491,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_123491, by decide⟩
private lemma pr_1003193 : Nat.Prime 1003193 := by
  refine lucas_prime 1003193 3 [(2,3), (125399,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_125399, by decide⟩
private lemma pr_1016027 : Nat.Prime 1016027 := by
  refine lucas_prime 1016027 2 [(2,1), (11,1), (46183,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_46183, by decide⟩
private lemma pr_1056271 : Nat.Prime 1056271 := by
  refine lucas_prime 1056271 3 [(2,1), (3,1), (5,1), (137,1), (257,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 137 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1080083 : Nat.Prime 1080083 := by
  refine lucas_prime 1080083 2 [(2,1), (540041,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_540041, by decide⟩
private lemma pr_1094657 : Nat.Prime 1094657 := by
  refine lucas_prime 1094657 3 [(2,10), (1069,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1069 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1167409 : Nat.Prime 1167409 := by
  refine lucas_prime 1167409 7 [(2,4), (3,2), (11,2), (67,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1198979 : Nat.Prime 1198979 := by
  refine lucas_prime 1198979 2 [(2,1), (11,1), (54499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_54499, by decide⟩
private lemma pr_1215743 : Nat.Prime 1215743 := by
  refine lucas_prime 1215743 5 [(2,1), (11,1), (73,1), (757,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 757 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1217033 : Nat.Prime 1217033 := by
  refine lucas_prime 1217033 3 [(2,3), (149,1), (1021,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 149 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1021 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1244479 : Nat.Prime 1244479 := by
  refine lucas_prime 1244479 3 [(2,1), (3,1), (211,1), (983,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 211 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 983 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1308529 : Nat.Prime 1308529 := by
  refine lucas_prime 1308529 7 [(2,4), (3,3), (13,1), (233,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 233 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1334719 : Nat.Prime 1334719 := by
  refine lucas_prime 1334719 3 [(2,1), (3,4), (7,1), (11,1), (107,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1335409 : Nat.Prime 1335409 := by
  refine lucas_prime 1335409 7 [(2,4), (3,1), (43,1), (647,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 647 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1356689 : Nat.Prime 1356689 := by
  refine lucas_prime 1356689 3 [(2,4), (84793,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_84793, by decide⟩
private lemma pr_1386977 : Nat.Prime 1386977 := by
  refine lucas_prime 1386977 3 [(2,5), (89,1), (487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 487 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1533691 : Nat.Prime 1533691 := by
  refine lucas_prime 1533691 2 [(2,1), (3,2), (5,1), (17041,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_17041, by decide⟩
private lemma pr_1550693 : Nat.Prime 1550693 := by
  refine lucas_prime 1550693 2 [(2,2), (11,1), (13,1), (2711,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2711 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1630781 : Nat.Prime 1630781 := by
  refine lucas_prime 1630781 2 [(2,2), (5,1), (67,1), (1217,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1217 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1631921 : Nat.Prime 1631921 := by
  refine lucas_prime 1631921 3 [(2,4), (5,1), (20399,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_20399, by decide⟩
private lemma pr_1676393 : Nat.Prime 1676393 := by
  refine lucas_prime 1676393 3 [(2,3), (209549,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_209549, by decide⟩
private lemma pr_1724813 : Nat.Prime 1724813 := by
  refine lucas_prime 1724813 2 [(2,2), (431203,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_431203, by decide⟩
private lemma pr_1741741 : Nat.Prime 1741741 := by
  refine lucas_prime 1741741 2 [(2,2), (3,1), (5,1), (7,1), (11,1), (13,1), (29,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_1853807 : Nat.Prime 1853807 := by
  refine lucas_prime 1853807 5 [(2,1), (926903,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_926903, by decide⟩
private lemma pr_1881263 : Nat.Prime 1881263 := by
  refine lucas_prime 1881263 5 [(2,1), (23,1), (40897,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_40897, by decide⟩
private lemma pr_2020663 : Nat.Prime 2020663 := by
  refine lucas_prime 2020663 7 [(2,1), (3,2), (7,2), (29,1), (79,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_2059943 : Nat.Prime 2059943 := by
  refine lucas_prime 2059943 5 [(2,1), (19,1), (151,1), (359,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 359 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_2083693 : Nat.Prime 2083693 := by
  refine lucas_prime 2083693 2 [(2,2), (3,1), (13,1), (19,2), (37,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_2141417 : Nat.Prime 2141417 := by
  refine lucas_prime 2141417 3 [(2,3), (267677,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_267677, by decide⟩
private lemma pr_2235557 : Nat.Prime 2235557 := by
  refine lucas_prime 2235557 2 [(2,2), (197,1), (2837,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2837 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_2418389 : Nat.Prime 2418389 := by
  refine lucas_prime 2418389 3 [(2,2), (7,1), (86371,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_86371, by decide⟩
private lemma pr_2460217 : Nat.Prime 2460217 := by
  refine lucas_prime 2460217 5 [(2,3), (3,1), (11,1), (9319,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9319 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_2501143 : Nat.Prime 2501143 := by
  refine lucas_prime 2501143 3 [(2,1), (3,1), (7,1), (17,1), (31,1), (113,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_2669237 : Nat.Prime 2669237 := by
  refine lucas_prime 2669237 2 [(2,2), (667309,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_667309, by decide⟩
private lemma pr_2800627 : Nat.Prime 2800627 := by
  refine lucas_prime 2800627 2 [(2,1), (3,1), (53,1), (8807,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8807 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_2946373 : Nat.Prime 2946373 := by
  refine lucas_prime 2946373 5 [(2,2), (3,1), (11,1), (13,1), (17,1), (101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_3037189 : Nat.Prime 3037189 := by
  refine lucas_prime 3037189 6 [(2,2), (3,1), (7,1), (11,1), (19,1), (173,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_3080843 : Nat.Prime 3080843 := by
  refine lucas_prime 3080843 2 [(2,1), (17,1), (31,1), (37,1), (79,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_3199187 : Nat.Prime 3199187 := by
  refine lucas_prime 3199187 2 [(2,1), (53,1), (30181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_30181, by decide⟩
private lemma pr_3270697 : Nat.Prime 3270697 := by
  refine lucas_prime 3270697 7 [(2,3), (3,1), (11,1), (13,1), (953,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 953 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_3317887 : Nat.Prime 3317887 := by
  refine lucas_prime 3317887 5 [(2,1), (3,2), (11,1), (13,1), (1289,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1289 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_3352787 : Nat.Prime 3352787 := by
  refine lucas_prime 3352787 2 [(2,1), (1676393,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1676393, by decide⟩
private lemma pr_3372757 : Nat.Prime 3372757 := by
  refine lucas_prime 3372757 5 [(2,2), (3,1), (281063,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_281063, by decide⟩
private lemma pr_3472657 : Nat.Prime 3472657 := by
  refine lucas_prime 3472657 5 [(2,4), (3,1), (11,1), (6577,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6577 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_3555311 : Nat.Prime 3555311 := by
  refine lucas_prime 3555311 7 [(2,1), (5,1), (11,1), (32321,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_32321, by decide⟩
private lemma pr_3670697 : Nat.Prime 3670697 := by
  refine lucas_prime 3670697 3 [(2,3), (37,1), (12401,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12401, by decide⟩
private lemma pr_3730693 : Nat.Prime 3730693 := by
  refine lucas_prime 3730693 11 [(2,2), (3,1), (7,1), (23,1), (1931,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1931 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_4119887 : Nat.Prime 4119887 := by
  refine lucas_prime 4119887 5 [(2,1), (2059943,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2059943, by decide⟩
private lemma pr_4147357 : Nat.Prime 4147357 := by
  refine lucas_prime 4147357 2 [(2,2), (3,1), (53,1), (6521,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6521 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_4258057 : Nat.Prime 4258057 := by
  refine lucas_prime 4258057 7 [(2,3), (3,1), (11,1), (127,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_4616893 : Nat.Prime 4616893 := by
  refine lucas_prime 4616893 11 [(2,2), (3,3), (7,1), (31,1), (197,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_4702417 : Nat.Prime 4702417 := by
  refine lucas_prime 4702417 10 [(2,4), (3,1), (97967,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_97967, by decide⟩
private lemma pr_5024323 : Nat.Prime 5024323 := by
  refine lucas_prime 5024323 2 [(2,1), (3,3), (19,1), (59,1), (83,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_5298583 : Nat.Prime 5298583 := by
  refine lucas_prime 5298583 5 [(2,1), (3,1), (31,1), (61,1), (467,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 467 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_6083647 : Nat.Prime 6083647 := by
  refine lucas_prime 6083647 3 [(2,1), (3,1), (97,1), (10453,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_10453, by decide⟩
private lemma pr_6109993 : Nat.Prime 6109993 := by
  refine lucas_prime 6109993 5 [(2,3), (3,5), (7,1), (449,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 449 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_6142963 : Nat.Prime 6142963 := by
  refine lucas_prime 6142963 3 [(2,1), (3,1), (7,1), (37,1), (59,1), (67,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_6167773 : Nat.Prime 6167773 := by
  refine lucas_prime 6167773 5 [(2,2), (3,3), (13,1), (23,1), (191,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 191 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_6228907 : Nat.Prime 6228907 := by
  refine lucas_prime 6228907 3 [(2,1), (3,1), (23,1), (45137,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_45137, by decide⟩
private lemma pr_6309313 : Nat.Prime 6309313 := by
  refine lucas_prime 6309313 5 [(2,6), (3,1), (17,1), (1933,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1933 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_6528283 : Nat.Prime 6528283 := by
  refine lucas_prime 6528283 2 [(2,1), (3,1), (83,1), (13109,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_13109, by decide⟩
private lemma pr_6535693 : Nat.Prime 6535693 := by
  refine lucas_prime 6535693 5 [(2,2), (3,2), (71,1), (2557,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2557 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_6830407 : Nat.Prime 6830407 := by
  refine lucas_prime 6830407 3 [(2,1), (3,4), (11,1), (3833,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3833 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_6846097 : Nat.Prime 6846097 := by
  refine lucas_prime 6846097 5 [(2,4), (3,1), (193,1), (739,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 193 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 739 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_6951157 : Nat.Prime 6951157 := by
  refine lucas_prime 6951157 6 [(2,2), (3,1), (579263,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_579263, by decide⟩
private lemma pr_7406587 : Nat.Prime 7406587 := by
  refine lucas_prime 7406587 3 [(2,1), (3,3), (11,1), (37,1), (337,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 337 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_7579109 : Nat.Prime 7579109 := by
  refine lucas_prime 7579109 2 [(2,2), (71,1), (26687,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_26687, by decide⟩
private lemma pr_7614601 : Nat.Prime 7614601 := by
  refine lucas_prime 7614601 13 [(2,3), (3,1), (5,2), (7,3), (37,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_7667953 : Nat.Prime 7667953 := by
  refine lucas_prime 7667953 5 [(2,4), (3,1), (17,1), (9397,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9397 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_7711733 : Nat.Prime 7711733 := by
  refine lucas_prime 7711733 2 [(2,2), (7,1), (275419,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_275419, by decide⟩
private lemma pr_7778777 : Nat.Prime 7778777 := by
  refine lucas_prime 7778777 3 [(2,3), (972347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_972347, by decide⟩
private lemma pr_7790581 : Nat.Prime 7790581 := by
  refine lucas_prime 7790581 6 [(2,2), (3,5), (5,1), (7,1), (229,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_7824109 : Nat.Prime 7824109 := by
  refine lucas_prime 7824109 2 [(2,2), (3,1), (43,1), (59,1), (257,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_7845701 : Nat.Prime 7845701 := by
  refine lucas_prime 7845701 3 [(2,2), (5,2), (67,1), (1171,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1171 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_7856909 : Nat.Prime 7856909 := by
  refine lucas_prime 7856909 2 [(2,2), (157,1), (12511,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 157 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12511, by decide⟩
private lemma pr_7946777 : Nat.Prime 7946777 := by
  refine lucas_prime 7946777 3 [(2,3), (23,1), (43189,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_43189, by decide⟩
private lemma pr_8000413 : Nat.Prime 8000413 := by
  refine lucas_prime 8000413 2 [(2,2), (3,1), (7,1), (23,1), (41,1), (101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8025893 : Nat.Prime 8025893 := by
  refine lucas_prime 8025893 2 [(2,2), (7,1), (37,1), (61,1), (127,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8049469 : Nat.Prime 8049469 := by
  refine lucas_prime 8049469 2 [(2,2), (3,1), (7,1), (79,1), (1213,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1213 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8074123 : Nat.Prime 8074123 := by
  refine lucas_prime 8074123 2 [(2,1), (3,1), (7,2), (29,1), (947,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 947 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8082653 : Nat.Prime 8082653 := by
  refine lucas_prime 8082653 2 [(2,2), (2020663,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2020663, by decide⟩
private lemma pr_8128217 : Nat.Prime 8128217 := by
  refine lucas_prime 8128217 3 [(2,3), (1016027,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1016027, by decide⟩
private lemma pr_8165813 : Nat.Prime 8165813 := by
  refine lucas_prime 8165813 2 [(2,2), (107,1), (19079,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_19079, by decide⟩
private lemma pr_8185421 : Nat.Prime 8185421 := by
  refine lucas_prime 8185421 2 [(2,2), (5,1), (409271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_409271, by decide⟩
private lemma pr_8288897 : Nat.Prime 8288897 := by
  refine lucas_prime 8288897 3 [(2,7), (7,1), (11,1), (29,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8334773 : Nat.Prime 8334773 := by
  refine lucas_prime 8334773 2 [(2,2), (2083693,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2083693, by decide⟩
private lemma pr_8393509 : Nat.Prime 8393509 := by
  refine lucas_prime 8393509 2 [(2,2), (3,2), (107,1), (2179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2179 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8427413 : Nat.Prime 8427413 := by
  refine lucas_prime 8427413 2 [(2,2), (7,2), (19,1), (31,1), (73,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8449423 : Nat.Prime 8449423 := by
  refine lucas_prime 8449423 3 [(2,1), (3,1), (31,1), (45427,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_45427, by decide⟩
private lemma pr_8462537 : Nat.Prime 8462537 := by
  refine lucas_prime 8462537 3 [(2,3), (997,1), (1061,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 997 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1061 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8508893 : Nat.Prime 8508893 := by
  refine lucas_prime 8508893 2 [(2,2), (7,1), (303889,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_303889, by decide⟩
private lemma pr_8578993 : Nat.Prime 8578993 := by
  refine lucas_prime 8578993 29 [(2,4), (3,1), (367,1), (487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 367 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 487 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8637821 : Nat.Prime 8637821 := by
  refine lucas_prime 8637821 3 [(2,2), (5,1), (431891,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_431891, by decide⟩
private lemma pr_8731873 : Nat.Prime 8731873 := by
  refine lucas_prime 8731873 7 [(2,5), (3,2), (30319,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_30319, by decide⟩
private lemma pr_8743853 : Nat.Prime 8743853 := by
  refine lucas_prime 8743853 2 [(2,2), (13,1), (168151,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_168151, by decide⟩
private lemma pr_8779469 : Nat.Prime 8779469 := by
  refine lucas_prime 8779469 2 [(2,2), (23,1), (95429,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_95429, by decide⟩
private lemma pr_8839297 : Nat.Prime 8839297 := by
  refine lucas_prime 8839297 5 [(2,7), (3,2), (7673,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7673 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_8903017 : Nat.Prime 8903017 := by
  refine lucas_prime 8903017 5 [(2,3), (3,2), (123653,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_123653, by decide⟩
private lemma pr_8994017 : Nat.Prime 8994017 := by
  refine lucas_prime 8994017 3 [(2,5), (281063,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_281063, by decide⟩
private lemma pr_9021877 : Nat.Prime 9021877 := by
  refine lucas_prime 9021877 6 [(2,2), (3,1), (751823,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_751823, by decide⟩
private lemma pr_9067021 : Nat.Prime 9067021 := by
  refine lucas_prime 9067021 2 [(2,2), (3,1), (5,1), (349,1), (433,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 433 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9114377 : Nat.Prime 9114377 := by
  refine lucas_prime 9114377 3 [(2,3), (19,1), (61,1), (983,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 983 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9138533 : Nat.Prime 9138533 := by
  refine lucas_prime 9138533 2 [(2,2), (13,1), (43,1), (61,1), (67,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9202147 : Nat.Prime 9202147 := by
  refine lucas_prime 9202147 2 [(2,1), (3,1), (1533691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1533691, by decide⟩
private lemma pr_9223373 : Nat.Prime 9223373 := by
  refine lucas_prime 9223373 2 [(2,2), (349,1), (6607,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6607 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9247937 : Nat.Prime 9247937 := by
  refine lucas_prime 9247937 3 [(2,6), (229,1), (631,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 631 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9300757 : Nat.Prime 9300757 := by
  refine lucas_prime 9300757 5 [(2,2), (3,1), (775063,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_775063, by decide⟩
private lemma pr_9369821 : Nat.Prime 9369821 := by
  refine lucas_prime 9369821 2 [(2,2), (5,1), (468491,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_468491, by decide⟩
private lemma pr_9413213 : Nat.Prime 9413213 := by
  refine lucas_prime 9413213 2 [(2,2), (31,1), (75913,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_75913, by decide⟩
private lemma pr_9480257 : Nat.Prime 9480257 := by
  refine lucas_prime 9480257 3 [(2,6), (167,1), (887,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 887 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9506489 : Nat.Prime 9506489 := by
  refine lucas_prime 9506489 3 [(2,3), (83,1), (103,1), (139,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 139 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9541937 : Nat.Prime 9541937 := by
  refine lucas_prime 9541937 3 [(2,4), (79,1), (7549,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7549 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9666781 : Nat.Prime 9666781 := by
  refine lucas_prime 9666781 2 [(2,2), (3,1), (5,1), (367,1), (439,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 367 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 439 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9728177 : Nat.Prime 9728177 := by
  refine lucas_prime 9728177 3 [(2,4), (608011,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_608011, by decide⟩
private lemma pr_9740741 : Nat.Prime 9740741 := by
  refine lucas_prime 9740741 2 [(2,2), (5,1), (97,1), (5021,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5021 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_9840869 : Nat.Prime 9840869 := by
  refine lucas_prime 9840869 2 [(2,2), (2460217,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2460217, by decide⟩
private lemma pr_10004573 : Nat.Prime 10004573 := by
  refine lucas_prime 10004573 2 [(2,2), (2501143,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2501143, by decide⟩
private lemma pr_10029989 : Nat.Prime 10029989 := by
  refine lucas_prime 10029989 2 [(2,2), (31,1), (47,1), (1721,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1721 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10042817 : Nat.Prime 10042817 := by
  refine lucas_prime 10042817 5 [(2,6), (7,1), (29,1), (773,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 773 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10120361 : Nat.Prime 10120361 := by
  refine lucas_prime 10120361 6 [(2,3), (5,1), (503,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 503 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10158569 : Nat.Prime 10158569 := by
  refine lucas_prime 10158569 3 [(2,3), (7,1), (283,1), (641,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 283 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 641 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10182581 : Nat.Prime 10182581 := by
  refine lucas_prime 10182581 3 [(2,2), (5,1), (103,1), (4943,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4943 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10260109 : Nat.Prime 10260109 := by
  refine lucas_prime 10260109 2 [(2,2), (3,4), (31667,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_31667, by decide⟩
private lemma pr_10298581 : Nat.Prime 10298581 := by
  refine lucas_prime 10298581 2 [(2,2), (3,1), (5,1), (37,1), (4639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4639 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10349189 : Nat.Prime 10349189 := by
  refine lucas_prime 10349189 2 [(2,2), (1109,1), (2333,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1109 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2333 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10375097 : Nat.Prime 10375097 := by
  refine lucas_prime 10375097 3 [(2,3), (37,1), (35051,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_35051, by decide⟩
private lemma pr_10426541 : Nat.Prime 10426541 := by
  refine lucas_prime 10426541 2 [(2,2), (5,1), (31,1), (67,1), (251,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 251 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10570601 : Nat.Prime 10570601 := by
  refine lucas_prime 10570601 3 [(2,3), (5,2), (17,1), (3109,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3109 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10582909 : Nat.Prime 10582909 := by
  refine lucas_prime 10582909 2 [(2,2), (3,1), (7,1), (17,1), (7411,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7411 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10621097 : Nat.Prime 10621097 := by
  refine lucas_prime 10621097 3 [(2,3), (31,1), (113,1), (379,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 379 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10715317 : Nat.Prime 10715317 := by
  refine lucas_prime 10715317 2 [(2,2), (3,1), (19,1), (46997,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_46997, by decide⟩
private lemma pr_10731953 : Nat.Prime 10731953 := by
  refine lucas_prime 10731953 3 [(2,4), (7,1), (11,1), (31,1), (281,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 281 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10883501 : Nat.Prime 10883501 := by
  refine lucas_prime 10883501 2 [(2,2), (5,3), (21767,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_21767, by decide⟩
private lemma pr_10896617 : Nat.Prime 10896617 := by
  refine lucas_prime 10896617 3 [(2,3), (263,1), (5179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 263 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5179 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10976869 : Nat.Prime 10976869 := by
  refine lucas_prime 10976869 10 [(2,2), (3,2), (7,1), (43,1), (1013,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1013 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11015777 : Nat.Prime 11015777 := by
  refine lucas_prime 11015777 3 [(2,5), (344243,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_344243, by decide⟩
private lemma pr_11042429 : Nat.Prime 11042429 := by
  refine lucas_prime 11042429 2 [(2,2), (37,1), (74611,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_74611, by decide⟩
private lemma pr_11082257 : Nat.Prime 11082257 := by
  refine lucas_prime 11082257 3 [(2,4), (692641,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_692641, by decide⟩
private lemma pr_11095817 : Nat.Prime 11095817 := by
  refine lucas_prime 11095817 3 [(2,3), (1386977,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1386977, by decide⟩
private lemma pr_11096249 : Nat.Prime 11096249 := by
  refine lucas_prime 11096249 3 [(2,3), (59,1), (23509,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_23509, by decide⟩
private lemma pr_11175653 : Nat.Prime 11175653 := by
  refine lucas_prime 11175653 2 [(2,2), (241,1), (11593,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 241 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_11593, by decide⟩
private lemma pr_11202509 : Nat.Prime 11202509 := by
  refine lucas_prime 11202509 2 [(2,2), (2800627,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2800627, by decide⟩
private lemma pr_11296421 : Nat.Prime 11296421 := by
  refine lucas_prime 11296421 2 [(2,2), (5,1), (53,1), (10657,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_10657, by decide⟩
private lemma pr_11307217 : Nat.Prime 11307217 := by
  refine lucas_prime 11307217 5 [(2,4), (3,1), (29,1), (8123,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8123 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11363897 : Nat.Prime 11363897 := by
  refine lucas_prime 11363897 3 [(2,3), (229,1), (6203,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6203 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11377229 : Nat.Prime 11377229 := by
  refine lucas_prime 11377229 2 [(2,2), (199,1), (14293,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_14293, by decide⟩
private lemma pr_11486221 : Nat.Prime 11486221 := by
  refine lucas_prime 11486221 7 [(2,2), (3,1), (5,1), (17,1), (11261,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_11261, by decide⟩
private lemma pr_11514757 : Nat.Prime 11514757 := by
  refine lucas_prime 11514757 2 [(2,2), (3,1), (11,1), (83,1), (1051,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1051 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11607653 : Nat.Prime 11607653 := by
  refine lucas_prime 11607653 2 [(2,2), (7,1), (414559,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_414559, by decide⟩
private lemma pr_11650169 : Nat.Prime 11650169 := by
  refine lucas_prime 11650169 3 [(2,3), (17,2), (5039,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5039 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11785493 : Nat.Prime 11785493 := by
  refine lucas_prime 11785493 2 [(2,2), (2946373,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2946373, by decide⟩
private lemma pr_11919937 : Nat.Prime 11919937 := by
  refine lucas_prime 11919937 11 [(2,6), (3,1), (7,3), (181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 181 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11950853 : Nat.Prime 11950853 := by
  refine lucas_prime 11950853 2 [(2,2), (37,1), (80749,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_80749, by decide⟩
private lemma pr_11978621 : Nat.Prime 11978621 := by
  refine lucas_prime 11978621 2 [(2,2), (5,1), (598931,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_598931, by decide⟩
private lemma pr_11992373 : Nat.Prime 11992373 := by
  refine lucas_prime 11992373 2 [(2,2), (7,1), (428299,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_428299, by decide⟩
private lemma pr_12038317 : Nat.Prime 12038317 := by
  refine lucas_prime 12038317 2 [(2,2), (3,1), (1003193,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1003193, by decide⟩
private lemma pr_12143993 : Nat.Prime 12143993 := by
  refine lucas_prime 12143993 3 [(2,3), (7,1), (37,1), (5861,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5861 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12188681 : Nat.Prime 12188681 := by
  refine lucas_prime 12188681 3 [(2,3), (5,1), (7,1), (101,1), (431,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 431 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12247357 : Nat.Prime 12247357 := by
  refine lucas_prime 12247357 6 [(2,2), (3,1), (11,1), (31,1), (41,1), (73,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12327221 : Nat.Prime 12327221 := by
  refine lucas_prime 12327221 2 [(2,2), (5,1), (616361,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_616361, by decide⟩
private lemma pr_12372653 : Nat.Prime 12372653 := by
  refine lucas_prime 12372653 2 [(2,2), (37,1), (41,1), (2039,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2039 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12439829 : Nat.Prime 12439829 := by
  refine lucas_prime 12439829 2 [(2,2), (257,1), (12101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12101, by decide⟩
private lemma pr_12482989 : Nat.Prime 12482989 := by
  refine lucas_prime 12482989 2 [(2,2), (3,1), (7,1), (173,1), (859,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 859 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12489941 : Nat.Prime 12489941 := by
  refine lucas_prime 12489941 2 [(2,2), (5,1), (624497,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_624497, by decide⟩
private lemma pr_12524621 : Nat.Prime 12524621 := by
  refine lucas_prime 12524621 2 [(2,2), (5,1), (31,1), (20201,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_20201, by decide⟩
private lemma pr_12539581 : Nat.Prime 12539581 := by
  refine lucas_prime 12539581 2 [(2,2), (3,1), (5,1), (208993,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_208993, by decide⟩
private lemma pr_12617309 : Nat.Prime 12617309 := by
  refine lucas_prime 12617309 2 [(2,2), (11,1), (139,1), (2063,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 139 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2063 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12652253 : Nat.Prime 12652253 := by
  refine lucas_prime 12652253 2 [(2,2), (19,1), (277,1), (601,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 277 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 601 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12667381 : Nat.Prime 12667381 := by
  refine lucas_prime 12667381 6 [(2,2), (3,1), (5,1), (11,1), (17,1), (1129,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1129 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12776377 : Nat.Prime 12776377 := by
  refine lucas_prime 12776377 10 [(2,3), (3,1), (532349,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_532349, by decide⟩
private lemma pr_12823817 : Nat.Prime 12823817 := by
  refine lucas_prime 12823817 3 [(2,3), (41,1), (39097,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_39097, by decide⟩
private lemma pr_12837893 : Nat.Prime 12837893 := by
  refine lucas_prime 12837893 2 [(2,2), (967,1), (3319,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 967 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3319 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12909653 : Nat.Prime 12909653 := by
  refine lucas_prime 12909653 2 [(2,2), (7,1), (461059,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_461059, by decide⟩
private lemma pr_13013813 : Nat.Prime 13013813 := by
  refine lucas_prime 13013813 2 [(2,2), (7,2), (67,1), (991,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 991 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13055369 : Nat.Prime 13055369 := by
  refine lucas_prime 13055369 3 [(2,3), (1631921,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1631921, by decide⟩
private lemma pr_13082789 : Nat.Prime 13082789 := by
  refine lucas_prime 13082789 2 [(2,2), (3270697,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3270697, by decide⟩
private lemma pr_13170229 : Nat.Prime 13170229 := by
  refine lucas_prime 13170229 2 [(2,2), (3,1), (311,1), (3529,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 311 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3529 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13184177 : Nat.Prime 13184177 := by
  refine lucas_prime 13184177 5 [(2,4), (19,1), (31,1), (1399,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1399 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13271549 : Nat.Prime 13271549 := by
  refine lucas_prime 13271549 2 [(2,2), (3317887,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3317887, by decide⟩
private lemma pr_13285369 : Nat.Prime 13285369 := by
  refine lucas_prime 13285369 7 [(2,3), (3,2), (37,1), (4987,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4987 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13388381 : Nat.Prime 13388381 := by
  refine lucas_prime 13388381 7 [(2,2), (5,1), (669419,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_669419, by decide⟩
private lemma pr_13476341 : Nat.Prime 13476341 := by
  refine lucas_prime 13476341 2 [(2,2), (5,1), (673817,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_673817, by decide⟩
private lemma pr_13491029 : Nat.Prime 13491029 := by
  refine lucas_prime 13491029 2 [(2,2), (3372757,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3372757, by decide⟩
private lemma pr_13520333 : Nat.Prime 13520333 := by
  refine lucas_prime 13520333 2 [(2,2), (7,1), (67,1), (7207,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7207 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13623581 : Nat.Prime 13623581 := by
  refine lucas_prime 13623581 2 [(2,2), (5,1), (681179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_681179, by decide⟩
private lemma pr_13671173 : Nat.Prime 13671173 := by
  refine lucas_prime 13671173 3 [(2,2), (47,1), (72719,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_72719, by decide⟩
private lemma pr_13699001 : Nat.Prime 13699001 := by
  refine lucas_prime 13699001 3 [(2,3), (5,3), (7,1), (19,1), (103,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13756697 : Nat.Prime 13756697 := by
  refine lucas_prime 13756697 3 [(2,3), (257,1), (6691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6691 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13831861 : Nat.Prime 13831861 := by
  refine lucas_prime 13831861 2 [(2,2), (3,1), (5,1), (7,1), (32933,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_32933, by decide⟩
private lemma pr_13890629 : Nat.Prime 13890629 := by
  refine lucas_prime 13890629 2 [(2,2), (3472657,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3472657, by decide⟩
private lemma pr_13935293 : Nat.Prime 13935293 := by
  refine lucas_prime 13935293 2 [(2,2), (7,1), (497689,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_497689, by decide⟩
private lemma pr_13980377 : Nat.Prime 13980377 := by
  refine lucas_prime 13980377 3 [(2,3), (37,1), (73,1), (647,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 647 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14160997 : Nat.Prime 14160997 := by
  refine lucas_prime 14160997 5 [(2,2), (3,2), (393361,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_393361, by decide⟩
private lemma pr_14191189 : Nat.Prime 14191189 := by
  refine lucas_prime 14191189 7 [(2,2), (3,1), (11,1), (107509,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_107509, by decide⟩
private lemma pr_14205377 : Nat.Prime 14205377 := by
  refine lucas_prime 14205377 3 [(2,6), (173,1), (1283,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1283 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14324941 : Nat.Prime 14324941 := by
  refine lucas_prime 14324941 10 [(2,2), (3,2), (5,1), (7,1), (11369,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_11369, by decide⟩
private lemma pr_14387749 : Nat.Prime 14387749 := by
  refine lucas_prime 14387749 2 [(2,2), (3,1), (1198979,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1198979, by decide⟩
private lemma pr_14417213 : Nat.Prime 14417213 := by
  refine lucas_prime 14417213 2 [(2,2), (43,1), (109,1), (769,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 769 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14462813 : Nat.Prime 14462813 := by
  refine lucas_prime 14462813 2 [(2,2), (7,1), (13,1), (39733,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_39733, by decide⟩
private lemma pr_14604397 : Nat.Prime 14604397 := by
  refine lucas_prime 14604397 6 [(2,2), (3,1), (1217033,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1217033, by decide⟩
private lemma pr_14615429 : Nat.Prime 14615429 := by
  refine lucas_prime 14615429 2 [(2,2), (1153,1), (3169,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1153 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3169 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14693489 : Nat.Prime 14693489 := by
  refine lucas_prime 14693489 3 [(2,4), (29,1), (31667,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_31667, by decide⟩
private lemma pr_14801009 : Nat.Prime 14801009 := by
  refine lucas_prime 14801009 3 [(2,4), (925063,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_925063, by decide⟩
private lemma pr_14830457 : Nat.Prime 14830457 := by
  refine lucas_prime 14830457 3 [(2,3), (1853807,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1853807, by decide⟩
private lemma pr_14845613 : Nat.Prime 14845613 := by
  refine lucas_prime 14845613 2 [(2,2), (19,1), (229,1), (853,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 853 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14922773 : Nat.Prime 14922773 := by
  refine lucas_prime 14922773 2 [(2,2), (3730693,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3730693, by decide⟩
private lemma pr_15037853 : Nat.Prime 15037853 := by
  refine lucas_prime 15037853 2 [(2,2), (31,1), (173,1), (701,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 173 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 701 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15063761 : Nat.Prime 15063761 := by
  refine lucas_prime 15063761 6 [(2,4), (5,1), (29,1), (43,1), (151,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15125921 : Nat.Prime 15125921 := by
  refine lucas_prime 15125921 6 [(2,5), (5,1), (17,1), (67,1), (83,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15266249 : Nat.Prime 15266249 := by
  refine lucas_prime 15266249 3 [(2,3), (97,1), (103,1), (191,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 191 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15332021 : Nat.Prime 15332021 := by
  refine lucas_prime 15332021 2 [(2,2), (5,1), (11,1), (69691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_69691, by decide⟩
private lemma pr_15342893 : Nat.Prime 15342893 := by
  refine lucas_prime 15342893 2 [(2,2), (31,1), (123733,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_123733, by decide⟩
private lemma pr_15360161 : Nat.Prime 15360161 := by
  refine lucas_prime 15360161 6 [(2,5), (5,1), (96001,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_96001, by decide⟩
private lemma pr_15390029 : Nat.Prime 15390029 := by
  refine lucas_prime 15390029 2 [(2,2), (269,1), (14303,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 269 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_14303, by decide⟩
private lemma pr_15438641 : Nat.Prime 15438641 := by
  refine lucas_prime 15438641 6 [(2,4), (5,1), (7,1), (19,1), (1451,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1451 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15452861 : Nat.Prime 15452861 := by
  refine lucas_prime 15452861 2 [(2,2), (5,1), (521,1), (1483,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 521 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1483 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15558913 : Nat.Prime 15558913 := by
  refine lucas_prime 15558913 5 [(2,8), (3,3), (2251,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2251 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15578909 : Nat.Prime 15578909 := by
  refine lucas_prime 15578909 2 [(2,2), (383,1), (10169,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 383 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_10169, by decide⟩
private lemma pr_15738689 : Nat.Prime 15738689 := by
  refine lucas_prime 15738689 12 [(2,6), (7,1), (19,1), (43,2)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15913021 : Nat.Prime 15913021 := by
  refine lucas_prime 15913021 6 [(2,2), (3,1), (5,1), (17,1), (15601,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_15601, by decide⟩
private lemma pr_16024909 : Nat.Prime 16024909 := by
  refine lucas_prime 16024909 7 [(2,2), (3,1), (1335409,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1335409, by decide⟩
private lemma pr_16044101 : Nat.Prime 16044101 := by
  refine lucas_prime 16044101 2 [(2,2), (5,2), (160441,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_160441, by decide⟩
private lemma pr_16056149 : Nat.Prime 16056149 := by
  refine lucas_prime 16056149 2 [(2,2), (67,1), (181,1), (331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 181 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 331 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_16104269 : Nat.Prime 16104269 := by
  refine lucas_prime 16104269 2 [(2,2), (47,1), (85661,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_85661, by decide⟩
private lemma pr_16169341 : Nat.Prime 16169341 := by
  refine lucas_prime 16169341 2 [(2,2), (3,1), (5,1), (11,1), (24499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_24499, by decide⟩
private lemma pr_16176697 : Nat.Prime 16176697 := by
  refine lucas_prime 16176697 5 [(2,3), (3,1), (37,1), (18217,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_18217, by decide⟩
private lemma pr_16220093 : Nat.Prime 16220093 := by
  refine lucas_prime 16220093 2 [(2,2), (7,1), (41,1), (71,1), (199,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_16394501 : Nat.Prime 16394501 := by
  refine lucas_prime 16394501 2 [(2,2), (5,3), (32789,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_32789, by decide⟩
private lemma pr_16410857 : Nat.Prime 16410857 := by
  refine lucas_prime 16410857 5 [(2,3), (7,1), (11,1), (26641,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_26641, by decide⟩
private lemma pr_16460149 : Nat.Prime 16460149 := by
  refine lucas_prime 16460149 2 [(2,2), (3,1), (17,1), (80687,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_80687, by decide⟩
private lemma pr_16589429 : Nat.Prime 16589429 := by
  refine lucas_prime 16589429 2 [(2,2), (4147357,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_4147357, by decide⟩
private lemma pr_16639841 : Nat.Prime 16639841 := by
  refine lucas_prime 16639841 3 [(2,5), (5,1), (7,1), (83,1), (179,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 179 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_16736297 : Nat.Prime 16736297 := by
  refine lucas_prime 16736297 3 [(2,3), (17,1), (109,1), (1129,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1129 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_16752653 : Nat.Prime 16752653 := by
  refine lucas_prime 16752653 2 [(2,2), (7,1), (223,1), (2683,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 223 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2683 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_16803401 : Nat.Prime 16803401 := by
  refine lucas_prime 16803401 3 [(2,3), (5,2), (84017,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_84017, by decide⟩
private lemma pr_16900337 : Nat.Prime 16900337 := by
  refine lucas_prime 16900337 3 [(2,4), (1056271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1056271, by decide⟩
private lemma pr_17032229 : Nat.Prime 17032229 := by
  refine lucas_prime 17032229 2 [(2,2), (4258057,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_4258057, by decide⟩
private lemma pr_17048741 : Nat.Prime 17048741 := by
  refine lucas_prime 17048741 2 [(2,2), (5,1), (852437,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_852437, by decide⟩
private lemma pr_17081693 : Nat.Prime 17081693 := by
  refine lucas_prime 17081693 2 [(2,2), (1423,1), (3001,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1423 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3001 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17131337 : Nat.Prime 17131337 := by
  refine lucas_prime 17131337 3 [(2,3), (2141417,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2141417, by decide⟩
private lemma pr_17247413 : Nat.Prime 17247413 := by
  refine lucas_prime 17247413 2 [(2,2), (7,3), (13,1), (967,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 967 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17282249 : Nat.Prime 17282249 := by
  refine lucas_prime 17282249 3 [(2,3), (19,1), (67,1), (1697,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1697 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17297297 : Nat.Prime 17297297 := by
  refine lucas_prime 17297297 3 [(2,4), (17,1), (19,1), (3347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3347 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17448229 : Nat.Prime 17448229 := by
  refine lucas_prime 17448229 6 [(2,2), (3,2), (7,1), (69239,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_69239, by decide⟩
private lemma pr_17649301 : Nat.Prime 17649301 := by
  refine lucas_prime 17649301 6 [(2,2), (3,1), (5,2), (58831,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_58831, by decide⟩
private lemma pr_17732777 : Nat.Prime 17732777 := by
  refine lucas_prime 17732777 3 [(2,3), (19,1), (116663,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_116663, by decide⟩
private lemma pr_17786453 : Nat.Prime 17786453 := by
  refine lucas_prime 17786453 2 [(2,2), (23,1), (103,1), (1877,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1877 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17800061 : Nat.Prime 17800061 := by
  refine lucas_prime 17800061 2 [(2,2), (5,1), (890003,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_890003, by decide⟩
private lemma pr_17884457 : Nat.Prime 17884457 := by
  refine lucas_prime 17884457 3 [(2,3), (2235557,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2235557, by decide⟩
private lemma pr_17902961 : Nat.Prime 17902961 := by
  refine lucas_prime 17902961 6 [(2,4), (5,1), (59,1), (3793,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3793 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17986337 : Nat.Prime 17986337 := by
  refine lucas_prime 17986337 3 [(2,5), (47,1), (11959,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_11959, by decide⟩
private lemma pr_18003949 : Nat.Prime 18003949 := by
  refine lucas_prime 18003949 2 [(2,2), (3,1), (823,1), (1823,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 823 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1823 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18088909 : Nat.Prime 18088909 := by
  refine lucas_prime 18088909 7 [(2,2), (3,1), (397,1), (3797,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 397 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3797 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18139981 : Nat.Prime 18139981 := by
  refine lucas_prime 18139981 2 [(2,2), (3,1), (5,1), (43,1), (79,1), (89,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18156137 : Nat.Prime 18156137 := by
  refine lucas_prime 18156137 3 [(2,3), (17,2), (7853,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7853 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18241541 : Nat.Prime 18241541 := by
  refine lucas_prime 18241541 2 [(2,2), (5,1), (53,1), (17209,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_17209, by decide⟩
private lemma pr_18259429 : Nat.Prime 18259429 := by
  refine lucas_prime 18259429 2 [(2,2), (3,1), (11,1), (17,1), (79,1), (103,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18344093 : Nat.Prime 18344093 := by
  refine lucas_prime 18344093 2 [(2,2), (13,1), (352771,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_352771, by decide⟩
private lemma pr_18395537 : Nat.Prime 18395537 := by
  refine lucas_prime 18395537 3 [(2,4), (353,1), (3257,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 353 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3257 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18467573 : Nat.Prime 18467573 := by
  refine lucas_prime 18467573 2 [(2,2), (4616893,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_4616893, by decide⟩
private lemma pr_18723829 : Nat.Prime 18723829 := by
  refine lucas_prime 18723829 2 [(2,2), (3,1), (61,1), (25579,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_25579, by decide⟩
private lemma pr_18809669 : Nat.Prime 18809669 := by
  refine lucas_prime 18809669 2 [(2,2), (4702417,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_4702417, by decide⟩
private lemma pr_18826937 : Nat.Prime 18826937 := by
  refine lucas_prime 18826937 3 [(2,3), (1459,1), (1613,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1459 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1613 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_18918157 : Nat.Prime 18918157 := by
  refine lucas_prime 18918157 2 [(2,2), (3,1), (929,1), (1697,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 929 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1697 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19015133 : Nat.Prime 19015133 := by
  refine lucas_prime 19015133 2 [(2,2), (193,1), (24631,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 193 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_24631, by decide⟩
private lemma pr_19042493 : Nat.Prime 19042493 := by
  refine lucas_prime 19042493 2 [(2,2), (7,1), (61,1), (11149,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_11149, by decide⟩
private lemma pr_19123133 : Nat.Prime 19123133 := by
  refine lucas_prime 19123133 2 [(2,2), (7,2), (43,1), (2269,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2269 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19282481 : Nat.Prime 19282481 := by
  refine lucas_prime 19282481 3 [(2,4), (5,1), (7,2), (4919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4919 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19334509 : Nat.Prime 19334509 := by
  refine lucas_prime 19334509 2 [(2,2), (3,1), (17,1), (94777,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_94777, by decide⟩
private lemma pr_19463617 : Nat.Prime 19463617 := by
  refine lucas_prime 19463617 10 [(2,6), (3,2), (33791,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_33791, by decide⟩
private lemma pr_19549597 : Nat.Prime 19549597 := by
  refine lucas_prime 19549597 2 [(2,2), (3,1), (11,1), (29,1), (5107,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5107 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19563829 : Nat.Prime 19563829 := by
  refine lucas_prime 19563829 2 [(2,2), (3,1), (449,1), (3631,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 449 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3631 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19758581 : Nat.Prime 19758581 := by
  refine lucas_prime 19758581 2 [(2,2), (5,1), (987929,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_987929, by decide⟩
private lemma pr_19775909 : Nat.Prime 19775909 := by
  refine lucas_prime 19775909 2 [(2,2), (37,1), (47,1), (2843,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2843 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19811417 : Nat.Prime 19811417 := by
  refine lucas_prime 19811417 3 [(2,3), (571,1), (4337,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 571 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4337 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19865749 : Nat.Prime 19865749 := by
  refine lucas_prime 19865749 10 [(2,2), (3,1), (7,1), (61,1), (3877,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3877 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19919269 : Nat.Prime 19919269 := by
  refine lucas_prime 19919269 2 [(2,2), (3,2), (89,1), (6217,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6217 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20079377 : Nat.Prime 20079377 := by
  refine lucas_prime 20079377 3 [(2,4), (151,1), (8311,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8311 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20097293 : Nat.Prime 20097293 := by
  refine lucas_prime 20097293 2 [(2,2), (5024323,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_5024323, by decide⟩
private lemma pr_20198713 : Nat.Prime 20198713 := by
  refine lucas_prime 20198713 5 [(2,3), (3,1), (103,1), (8171,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8171 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20357149 : Nat.Prime 20357149 := by
  refine lucas_prime 20357149 2 [(2,2), (3,1), (7,2), (89,1), (389,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 389 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20368069 : Nat.Prime 20368069 := by
  refine lucas_prime 20368069 2 [(2,2), (3,1), (7,1), (43,1), (5639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5639 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20403293 : Nat.Prime 20403293 := by
  refine lucas_prime 20403293 2 [(2,2), (7,1), (13,1), (56053,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_56053, by decide⟩
private lemma pr_20437237 : Nat.Prime 20437237 := by
  refine lucas_prime 20437237 2 [(2,2), (3,2), (19,1), (29879,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_29879, by decide⟩
private lemma pr_20457533 : Nat.Prime 20457533 := by
  refine lucas_prime 20457533 2 [(2,2), (1033,1), (4951,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1033 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4951 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20675309 : Nat.Prime 20675309 := by
  refine lucas_prime 20675309 2 [(2,2), (881,1), (5867,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 881 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5867 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20697757 : Nat.Prime 20697757 := by
  refine lucas_prime 20697757 2 [(2,2), (3,1), (1724813,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1724813, by decide⟩
private lemma pr_20803621 : Nat.Prime 20803621 := by
  refine lucas_prime 20803621 2 [(2,2), (3,1), (5,1), (37,1), (9371,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9371 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20858389 : Nat.Prime 20858389 := by
  refine lucas_prime 20858389 6 [(2,2), (3,1), (17,1), (59,1), (1733,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1733 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_21003893 : Nat.Prime 21003893 := by
  refine lucas_prime 21003893 3 [(2,2), (7,1), (13,1), (19,1), (3037,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3037 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_21093157 : Nat.Prime 21093157 := by
  refine lucas_prime 21093157 2 [(2,2), (3,3), (7,1), (27901,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_27901, by decide⟩
private lemma pr_21132509 : Nat.Prime 21132509 := by
  refine lucas_prime 21132509 2 [(2,2), (313,1), (16879,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 313 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_16879, by decide⟩
private lemma pr_21194333 : Nat.Prime 21194333 := by
  refine lucas_prime 21194333 2 [(2,2), (5298583,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_5298583, by decide⟩
private lemma pr_21353897 : Nat.Prime 21353897 := by
  refine lucas_prime 21353897 3 [(2,3), (2669237,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2669237, by decide⟩
private lemma pr_21501869 : Nat.Prime 21501869 := by
  refine lucas_prime 21501869 2 [(2,2), (103,1), (52189,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 103 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_52189, by decide⟩
private lemma pr_21524677 : Nat.Prime 21524677 := by
  refine lucas_prime 21524677 2 [(2,2), (3,1), (37,1), (48479,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_48479, by decide⟩
private lemma pr_21557453 : Nat.Prime 21557453 := by
  refine lucas_prime 21557453 2 [(2,2), (7,2), (109987,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_109987, by decide⟩
private lemma pr_21613457 : Nat.Prime 21613457 := by
  refine lucas_prime 21613457 3 [(2,4), (383,1), (3527,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 383 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3527 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_21631817 : Nat.Prime 21631817 := by
  refine lucas_prime 21631817 3 [(2,3), (113,1), (23929,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_23929, by decide⟩
private lemma pr_21687749 : Nat.Prime 21687749 := by
  refine lucas_prime 21687749 2 [(2,2), (2281,1), (2377,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2281 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2377 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_21852469 : Nat.Prime 21852469 := by
  refine lucas_prime 21852469 2 [(2,2), (3,2), (11,1), (139,1), (397,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 139 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 397 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_21873029 : Nat.Prime 21873029 := by
  refine lucas_prime 21873029 2 [(2,2), (19,1), (277,1), (1039,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 277 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1039 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_21893141 : Nat.Prime 21893141 := by
  refine lucas_prime 21893141 3 [(2,2), (5,1), (1094657,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1094657, by decide⟩
private lemma pr_22021357 : Nat.Prime 22021357 := by
  refine lucas_prime 22021357 5 [(2,2), (3,1), (7,1), (317,1), (827,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 317 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 827 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_22119109 : Nat.Prime 22119109 := by
  refine lucas_prime 22119109 7 [(2,2), (3,1), (11,1), (17,1), (9857,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9857 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_22287857 : Nat.Prime 22287857 := by
  refine lucas_prime 22287857 3 [(2,4), (647,1), (2153,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 647 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2153 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_22313453 : Nat.Prime 22313453 := by
  refine lucas_prime 22313453 2 [(2,2), (7,1), (17,1), (46877,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_46877, by decide⟩
private lemma pr_22363541 : Nat.Prime 22363541 := by
  refine lucas_prime 22363541 2 [(2,2), (5,1), (37,1), (47,1), (643,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 643 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_22480813 : Nat.Prime 22480813 := by
  refine lucas_prime 22480813 2 [(2,2), (3,2), (624467,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_624467, by decide⟩
private lemma pr_22608101 : Nat.Prime 22608101 := by
  refine lucas_prime 22608101 2 [(2,2), (5,2), (19,1), (73,1), (163,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_22648337 : Nat.Prime 22648337 := by
  refine lucas_prime 22648337 3 [(2,4), (97,1), (14593,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_14593, by decide⟩
private lemma pr_22877093 : Nat.Prime 22877093 := by
  refine lucas_prime 22877093 2 [(2,2), (7,1), (817039,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_817039, by decide⟩
private lemma pr_22951469 : Nat.Prime 22951469 := by
  refine lucas_prime 22951469 2 [(2,2), (19,1), (301993,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_301993, by decide⟩
private lemma pr_22972853 : Nat.Prime 22972853 := by
  refine lucas_prime 22972853 2 [(2,2), (7,1), (820459,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_820459, by decide⟩
private lemma pr_22992121 : Nat.Prime 22992121 := by
  refine lucas_prime 22992121 17 [(2,3), (3,3), (5,1), (61,1), (349,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 349 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_23031301 : Nat.Prime 23031301 := by
  refine lucas_prime 23031301 2 [(2,2), (3,1), (5,2), (76771,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_76771, by decide⟩
private lemma pr_23049617 : Nat.Prime 23049617 := by
  refine lucas_prime 23049617 3 [(2,4), (31,1), (46471,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_46471, by decide⟩
private lemma pr_23165069 : Nat.Prime 23165069 := by
  refine lucas_prime 23165069 2 [(2,2), (467,1), (12401,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 467 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12401, by decide⟩
private lemma pr_23203493 : Nat.Prime 23203493 := by
  refine lucas_prime 23203493 2 [(2,2), (13,1), (446221,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_446221, by decide⟩
private lemma pr_23362897 : Nat.Prime 23362897 := by
  refine lucas_prime 23362897 5 [(2,4), (3,1), (17,1), (28631,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_28631, by decide⟩
private lemma pr_23645197 : Nat.Prime 23645197 := by
  refine lucas_prime 23645197 2 [(2,2), (3,4), (19,1), (23,1), (167,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_23727541 : Nat.Prime 23727541 := by
  refine lucas_prime 23727541 2 [(2,2), (3,1), (5,1), (395459,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_395459, by decide⟩
private lemma pr_23791853 : Nat.Prime 23791853 := by
  refine lucas_prime 23791853 3 [(2,2), (7,3), (17341,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_17341, by decide⟩
private lemma pr_23902577 : Nat.Prime 23902577 := by
  refine lucas_prime 23902577 3 [(2,4), (53,1), (71,1), (397,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 397 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_24075509 : Nat.Prime 24075509 := by
  refine lucas_prime 24075509 2 [(2,2), (19,1), (316783,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_316783, by decide⟩
private lemma pr_24114157 : Nat.Prime 24114157 := by
  refine lucas_prime 24114157 2 [(2,2), (3,1), (11,1), (31,1), (71,1), (83,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_24220897 : Nat.Prime 24220897 := by
  refine lucas_prime 24220897 5 [(2,5), (3,1), (7,2), (19,1), (271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_24314861 : Nat.Prime 24314861 := by
  refine lucas_prime 24314861 2 [(2,2), (5,1), (1215743,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1215743, by decide⟩
private lemma pr_24334589 : Nat.Prime 24334589 := by
  refine lucas_prime 24334589 2 [(2,2), (6083647,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6083647, by decide⟩
private lemma pr_24405653 : Nat.Prime 24405653 := by
  refine lucas_prime 24405653 2 [(2,2), (19,1), (53,1), (73,1), (83,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_24439973 : Nat.Prime 24439973 := by
  refine lucas_prime 24439973 2 [(2,2), (6109993,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6109993, by decide⟩
private lemma pr_24528277 : Nat.Prime 24528277 := by
  refine lucas_prime 24528277 2 [(2,2), (3,2), (681341,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_681341, by decide⟩
private lemma pr_24571853 : Nat.Prime 24571853 := by
  refine lucas_prime 24571853 2 [(2,2), (6142963,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6142963, by decide⟩
private lemma pr_24671093 : Nat.Prime 24671093 := by
  refine lucas_prime 24671093 2 [(2,2), (6167773,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6167773, by decide⟩
private lemma pr_24692561 : Nat.Prime 24692561 := by
  refine lucas_prime 24692561 3 [(2,4), (5,1), (257,1), (1201,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 257 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1201 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_24871069 : Nat.Prime 24871069 := by
  refine lucas_prime 24871069 6 [(2,2), (3,2), (17,1), (40639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_40639, by decide⟩
private lemma pr_24915629 : Nat.Prime 24915629 := by
  refine lucas_prime 24915629 2 [(2,2), (6228907,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6228907, by decide⟩
private lemma pr_24930949 : Nat.Prime 24930949 := by
  refine lucas_prime 24930949 6 [(2,2), (3,1), (7,1), (296797,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_296797, by decide⟩
private lemma pr_25030013 : Nat.Prime 25030013 := by
  refine lucas_prime 25030013 2 [(2,2), (7,1), (893929,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_893929, by decide⟩
private lemma pr_25034101 : Nat.Prime 25034101 := by
  refine lucas_prime 25034101 10 [(2,2), (3,1), (5,2), (7,2), (13,1), (131,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_25090097 : Nat.Prime 25090097 := by
  refine lucas_prime 25090097 3 [(2,4), (17,1), (92243,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_92243, by decide⟩
private lemma pr_25114477 : Nat.Prime 25114477 := by
  refine lucas_prime 25114477 2 [(2,2), (3,1), (113,1), (18521,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_18521, by decide⟩
private lemma pr_25211341 : Nat.Prime 25211341 := by
  refine lucas_prime 25211341 10 [(2,2), (3,2), (5,1), (7,1), (11,1), (17,1), (107,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_25237253 : Nat.Prime 25237253 := by
  refine lucas_prime 25237253 2 [(2,2), (6309313,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6309313, by decide⟩
private lemma pr_25391621 : Nat.Prime 25391621 := by
  refine lucas_prime 25391621 2 [(2,2), (5,1), (37,1), (34313,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_34313, by decide⟩
private lemma pr_25512857 : Nat.Prime 25512857 := by
  refine lucas_prime 25512857 3 [(2,3), (71,1), (44917,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_44917, by decide⟩
private lemma pr_25593497 : Nat.Prime 25593497 := by
  refine lucas_prime 25593497 3 [(2,3), (3199187,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3199187, by decide⟩
private lemma pr_25812029 : Nat.Prime 25812029 := by
  refine lucas_prime 25812029 2 [(2,2), (11,1), (59,1), (61,1), (163,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 163 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_25817461 : Nat.Prime 25817461 := by
  refine lucas_prime 25817461 6 [(2,2), (3,1), (5,1), (229,1), (1879,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 229 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1879 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_25877573 : Nat.Prime 25877573 := by
  refine lucas_prime 25877573 2 [(2,2), (7,1), (43,1), (21493,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_21493, by decide⟩
private lemma pr_26004157 : Nat.Prime 26004157 := by
  refine lucas_prime 26004157 5 [(2,2), (3,1), (239,1), (9067,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 239 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9067 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_26020301 : Nat.Prime 26020301 := by
  refine lucas_prime 26020301 2 [(2,2), (5,2), (367,1), (709,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 367 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 709 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_26113133 : Nat.Prime 26113133 := by
  refine lucas_prime 26113133 2 [(2,2), (6528283,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6528283, by decide⟩
private lemma pr_26142773 : Nat.Prime 26142773 := by
  refine lucas_prime 26142773 2 [(2,2), (6535693,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6535693, by decide⟩
private lemma pr_26208517 : Nat.Prime 26208517 := by
  refine lucas_prime 26208517 2 [(2,2), (3,1), (31,1), (47,1), (1499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1499 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_26491613 : Nat.Prime 26491613 := by
  refine lucas_prime 26491613 2 [(2,2), (7,1), (43,1), (22003,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_22003, by decide⟩
private lemma pr_26553413 : Nat.Prime 26553413 := by
  refine lucas_prime 26553413 3 [(2,2), (19,1), (349387,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_349387, by decide⟩
private lemma pr_26699489 : Nat.Prime 26699489 := by
  refine lucas_prime 26699489 3 [(2,5), (29,1), (28771,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_28771, by decide⟩
private lemma pr_26739341 : Nat.Prime 26739341 := by
  refine lucas_prime 26739341 2 [(2,2), (5,1), (23,1), (58129,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_58129, by decide⟩
private lemma pr_26822297 : Nat.Prime 26822297 := by
  refine lucas_prime 26822297 3 [(2,3), (3352787,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3352787, by decide⟩
private lemma pr_26925737 : Nat.Prime 26925737 := by
  refine lucas_prime 26925737 3 [(2,3), (19,1), (47,1), (3769,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3769 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_27020473 : Nat.Prime 27020473 := by
  refine lucas_prime 27020473 5 [(2,3), (3,1), (419,1), (2687,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 419 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2687 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_27133781 : Nat.Prime 27133781 := by
  refine lucas_prime 27133781 2 [(2,2), (5,1), (1356689,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1356689, by decide⟩
private lemma pr_27321629 : Nat.Prime 27321629 := by
  refine lucas_prime 27321629 2 [(2,2), (6830407,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6830407, by decide⟩
private lemma pr_27363377 : Nat.Prime 27363377 := by
  refine lucas_prime 27363377 3 [(2,4), (23,1), (74357,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_74357, by decide⟩
private lemma pr_27384389 : Nat.Prime 27384389 := by
  refine lucas_prime 27384389 2 [(2,2), (6846097,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6846097, by decide⟩
private lemma pr_27432893 : Nat.Prime 27432893 := by
  refine lucas_prime 27432893 2 [(2,2), (31,1), (221233,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_221233, by decide⟩
private lemma pr_27679721 : Nat.Prime 27679721 := by
  refine lucas_prime 27679721 3 [(2,3), (5,1), (191,1), (3623,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 191 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3623 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_27804629 : Nat.Prime 27804629 := by
  refine lucas_prime 27804629 2 [(2,2), (6951157,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_6951157, by decide⟩
private lemma pr_27867857 : Nat.Prime 27867857 := by
  refine lucas_prime 27867857 3 [(2,4), (1741741,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1741741, by decide⟩
private lemma pr_27889217 : Nat.Prime 27889217 := by
  refine lucas_prime 27889217 3 [(2,6), (435769,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_435769, by decide⟩
private lemma pr_28058213 : Nat.Prime 28058213 := by
  refine lucas_prime 28058213 2 [(2,2), (7,1), (13,1), (19,1), (4057,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4057 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_28123409 : Nat.Prime 28123409 := by
  refine lucas_prime 28123409 3 [(2,4), (283,1), (6211,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 283 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6211 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_28201357 : Nat.Prime 28201357 := by
  refine lucas_prime 28201357 5 [(2,2), (3,2), (251,1), (3121,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 251 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3121 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_28334333 : Nat.Prime 28334333 := by
  refine lucas_prime 28334333 2 [(2,2), (13,1), (109,1), (4999,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4999 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_28442489 : Nat.Prime 28442489 := by
  refine lucas_prime 28442489 3 [(2,3), (3555311,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3555311, by decide⟩
private lemma pr_28590509 : Nat.Prime 28590509 := by
  refine lucas_prime 28590509 2 [(2,2), (67,1), (106681,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_106681, by decide⟩
private lemma pr_28709377 : Nat.Prime 28709377 := by
  refine lucas_prime 28709377 10 [(2,9), (3,1), (18691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_18691, by decide⟩
private lemma pr_28955261 : Nat.Prime 28955261 := by
  refine lucas_prime 28955261 2 [(2,2), (5,1), (89,1), (16267,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_16267, by decide⟩
private lemma pr_29020669 : Nat.Prime 29020669 := by
  refine lucas_prime 29020669 2 [(2,2), (3,1), (2418389,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_2418389, by decide⟩
private lemma pr_29087813 : Nat.Prime 29087813 := by
  refine lucas_prime 29087813 2 [(2,2), (13,1), (29,1), (19289,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_19289, by decide⟩
private lemma pr_29149457 : Nat.Prime 29149457 := by
  refine lucas_prime 29149457 3 [(2,4), (7,1), (260263,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_260263, by decide⟩
private lemma pr_29235749 : Nat.Prime 29235749 := by
  refine lucas_prime 29235749 2 [(2,2), (977,1), (7481,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 977 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7481 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_29344789 : Nat.Prime 29344789 := by
  refine lucas_prime 29344789 7 [(2,2), (3,3), (11,1), (17,1), (1453,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1453 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_29365577 : Nat.Prime 29365577 := by
  refine lucas_prime 29365577 3 [(2,3), (3670697,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3670697, by decide⟩
private lemma pr_29380093 : Nat.Prime 29380093 := by
  refine lucas_prime 29380093 2 [(2,2), (3,1), (7,1), (101,1), (3463,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3463 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_29497361 : Nat.Prime 29497361 := by
  refine lucas_prime 29497361 3 [(2,4), (5,1), (368717,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_368717, by decide⟩
private lemma pr_29561069 : Nat.Prime 29561069 := by
  refine lucas_prime 29561069 2 [(2,2), (53,1), (139439,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_139439, by decide⟩
private lemma pr_29626349 : Nat.Prime 29626349 := by
  refine lucas_prime 29626349 2 [(2,2), (7406587,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_7406587, by decide⟩
private lemma pr_29662081 : Nat.Prime 29662081 := by
  refine lucas_prime 29662081 17 [(2,7), (3,1), (5,1), (7,1), (2207,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2207 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_29691617 : Nat.Prime 29691617 := by
  refine lucas_prime 29691617 3 [(2,5), (927863,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_927863, by decide⟩
private lemma pr_29933441 : Nat.Prime 29933441 := by
  refine lucas_prime 29933441 3 [(2,7), (5,1), (46771,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_46771, by decide⟩
private lemma pr_29997533 : Nat.Prime 29997533 := by
  refine lucas_prime 29997533 2 [(2,2), (271,1), (27673,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_27673, by decide⟩
private lemma pr_30019541 : Nat.Prime 30019541 := by
  refine lucas_prime 30019541 2 [(2,2), (5,1), (383,1), (3919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 383 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3919 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_30063389 : Nat.Prime 30063389 := by
  refine lucas_prime 30063389 2 [(2,2), (37,1), (71,1), (2861,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2861 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_30261017 : Nat.Prime 30261017 := by
  refine lucas_prime 30261017 3 [(2,3), (109,1), (34703,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_34703, by decide⟩
private lemma pr_30283013 : Nat.Prime 30283013 := by
  refine lucas_prime 30283013 2 [(2,2), (97,1), (78049,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_78049, by decide⟩
private lemma pr_30327149 : Nat.Prime 30327149 := by
  refine lucas_prime 30327149 2 [(2,2), (67,1), (113161,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 67 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_113161, by decide⟩
private lemma pr_30481457 : Nat.Prime 30481457 := by
  refine lucas_prime 30481457 3 [(2,4), (61,1), (31231,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_31231, by decide⟩
private lemma pr_30483697 : Nat.Prime 30483697 := by
  refine lucas_prime 30483697 7 [(2,4), (3,1), (313,1), (2029,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 313 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2029 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_30592217 : Nat.Prime 30592217 := by
  refine lucas_prime 30592217 3 [(2,3), (29,2), (4547,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4547 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_30656629 : Nat.Prime 30656629 := by
  refine lucas_prime 30656629 2 [(2,2), (3,2), (851573,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_851573, by decide⟩
private lemma pr_30880253 : Nat.Prime 30880253 := by
  refine lucas_prime 30880253 2 [(2,2), (13,1), (593851,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_593851, by decide⟩
private lemma pr_30947869 : Nat.Prime 30947869 := by
  refine lucas_prime 30947869 2 [(2,2), (3,2), (7,1), (127,1), (967,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 967 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_31013861 : Nat.Prime 31013861 := by
  refine lucas_prime 31013861 2 [(2,2), (5,1), (1550693,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1550693, by decide⟩
private lemma pr_31065053 : Nat.Prime 31065053 := by
  refine lucas_prime 31065053 2 [(2,2), (17,1), (37,1), (12347,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12347, by decide⟩
private lemma pr_31147817 : Nat.Prime 31147817 := by
  refine lucas_prime 31147817 3 [(2,3), (7,1), (556211,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_556211, by decide⟩
private lemma pr_31259297 : Nat.Prime 31259297 := by
  refine lucas_prime 31259297 3 [(2,5), (976853,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_976853, by decide⟩
private lemma pr_31618133 : Nat.Prime 31618133 := by
  refine lucas_prime 31618133 2 [(2,2), (7,2), (13,1), (12409,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12409, by decide⟩
private lemma pr_31802677 : Nat.Prime 31802677 := by
  refine lucas_prime 31802677 5 [(2,2), (3,1), (29,1), (91387,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_91387, by decide⟩
private lemma pr_31820897 : Nat.Prime 31820897 := by
  refine lucas_prime 31820897 3 [(2,5), (19,1), (199,1), (263,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 199 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 263 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_31900273 : Nat.Prime 31900273 := by
  refine lucas_prime 31900273 5 [(2,4), (3,1), (664589,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_664589, by decide⟩
private lemma pr_31958009 : Nat.Prime 31958009 := by
  refine lucas_prime 31958009 3 [(2,3), (97,1), (41183,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 97 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_41183, by decide⟩
private lemma pr_31958137 : Nat.Prime 31958137 := by
  refine lucas_prime 31958137 5 [(2,3), (3,2), (7,1), (63409,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_63409, by decide⟩
private lemma pr_32001653 : Nat.Prime 32001653 := by
  refine lucas_prime 32001653 2 [(2,2), (8000413,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_8000413, by decide⟩
private lemma pr_32024537 : Nat.Prime 32024537 := by
  refine lucas_prime 32024537 3 [(2,3), (37,1), (108191,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_108191, by decide⟩
private lemma pr_32137577 : Nat.Prime 32137577 := by
  refine lucas_prime 32137577 3 [(2,3), (31,1), (129587,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_129587, by decide⟩
private lemma pr_32296493 : Nat.Prime 32296493 := by
  refine lucas_prime 32296493 2 [(2,2), (8074123,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_8074123, by decide⟩
private lemma pr_32365621 : Nat.Prime 32365621 := by
  refine lucas_prime 32365621 2 [(2,2), (3,2), (5,1), (7,1), (17,1), (1511,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1511 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_32413613 : Nat.Prime 32413613 := by
  refine lucas_prime 32413613 2 [(2,2), (7,1), (11,1), (105239,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_105239, by decide⟩
private lemma pr_32615621 : Nat.Prime 32615621 := by
  refine lucas_prime 32615621 2 [(2,2), (5,1), (1630781,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1630781, by decide⟩
private lemma pr_32635357 : Nat.Prime 32635357 := by
  refine lucas_prime 32635357 6 [(2,2), (3,1), (13,1), (209201,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_209201, by decide⟩
private lemma pr_32687453 : Nat.Prime 32687453 := by
  refine lucas_prime 32687453 2 [(2,2), (7,1), (1167409,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1167409, by decide⟩
private lemma pr_32913269 : Nat.Prime 32913269 := by
  refine lucas_prime 32913269 2 [(2,2), (59,1), (89,1), (1567,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1567 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_32959097 : Nat.Prime 32959097 := by
  refine lucas_prime 32959097 3 [(2,3), (4119887,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_4119887, by decide⟩
private lemma pr_32982149 : Nat.Prime 32982149 := by
  refine lucas_prime 32982149 2 [(2,2), (907,1), (9091,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 907 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9091 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_33051017 : Nat.Prime 33051017 := by
  refine lucas_prime 33051017 3 [(2,3), (107,1), (38611,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 107 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_38611, by decide⟩
private lemma pr_33396941 : Nat.Prime 33396941 := by
  refine lucas_prime 33396941 3 [(2,2), (5,1), (37,1), (45131,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_45131, by decide⟩
private lemma pr_33454753 : Nat.Prime 33454753 := by
  refine lucas_prime 33454753 5 [(2,5), (3,1), (348487,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_348487, by decide⟩
private lemma pr_33535937 : Nat.Prime 33535937 := by
  refine lucas_prime 33535937 3 [(2,6), (7,1), (74857,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_74857, by decide⟩
private lemma pr_33653201 : Nat.Prime 33653201 := by
  refine lucas_prime 33653201 3 [(2,4), (5,2), (7,2), (17,1), (101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_33721253 : Nat.Prime 33721253 := by
  refine lucas_prime 33721253 2 [(2,2), (1033,1), (8161,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1033 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8161 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_33797693 : Nat.Prime 33797693 := by
  refine lucas_prime 33797693 2 [(2,2), (8449423,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_8449423, by decide⟩
private lemma pr_33884057 : Nat.Prime 33884057 := by
  refine lucas_prime 33884057 3 [(2,3), (1171,1), (3617,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1171 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3617 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_33954029 : Nat.Prime 33954029 := by
  refine lucas_prime 33954029 2 [(2,2), (59,1), (143873,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_143873, by decide⟩
private lemma pr_34118257 : Nat.Prime 34118257 := by
  refine lucas_prime 34118257 5 [(2,4), (3,1), (607,1), (1171,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 607 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1171 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_34144013 : Nat.Prime 34144013 := by
  refine lucas_prime 34144013 2 [(2,2), (7,1), (601,1), (2029,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 601 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2029 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_34235137 : Nat.Prime 34235137 := by
  refine lucas_prime 34235137 5 [(2,8), (3,4), (13,1), (127,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 127 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_34250077 : Nat.Prime 34250077 := by
  refine lucas_prime 34250077 2 [(2,2), (3,2), (7,1), (135913,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_135913, by decide⟩
private lemma pr_34306049 : Nat.Prime 34306049 := by
  refine lucas_prime 34306049 3 [(2,11), (7,1), (2393,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2393 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_34351337 : Nat.Prime 34351337 := by
  refine lucas_prime 34351337 3 [(2,3), (541,1), (7937,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 541 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7937 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_34421693 : Nat.Prime 34421693 := by
  refine lucas_prime 34421693 2 [(2,2), (19,1), (37,1), (12241,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12241, by decide⟩
private lemma pr_34469497 : Nat.Prime 34469497 := by
  refine lucas_prime 34469497 5 [(2,3), (3,3), (19,1), (37,1), (227,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_34562657 : Nat.Prime 34562657 := by
  refine lucas_prime 34562657 3 [(2,5), (1080083,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1080083, by decide⟩
private lemma pr_34586261 : Nat.Prime 34586261 := by
  refine lucas_prime 34586261 7 [(2,2), (5,1), (599,1), (2887,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 599 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2887 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_34777973 : Nat.Prime 34777973 := by
  refine lucas_prime 34777973 2 [(2,2), (271,1), (32083,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_32083, by decide⟩
private lemma pr_34845413 : Nat.Prime 34845413 := by
  refine lucas_prime 34845413 2 [(2,2), (7,1), (1244479,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1244479, by decide⟩
private lemma pr_35081933 : Nat.Prime 35081933 := by
  refine lucas_prime 35081933 2 [(2,2), (139,1), (63097,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 139 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_63097, by decide⟩
private lemma pr_35130229 : Nat.Prime 35130229 := by
  refine lucas_prime 35130229 10 [(2,2), (3,1), (7,1), (17,1), (73,1), (337,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 337 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_35271737 : Nat.Prime 35271737 := by
  refine lucas_prime 35271737 3 [(2,3), (17,1), (167,1), (1553,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1553 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_35438213 : Nat.Prime 35438213 := by
  refine lucas_prime 35438213 2 [(2,2), (1039,1), (8527,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1039 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 8527 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_35772617 : Nat.Prime 35772617 := by
  refine lucas_prime 35772617 3 [(2,3), (11,1), (406507,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_406507, by decide⟩
private lemma pr_35847533 : Nat.Prime 35847533 := by
  refine lucas_prime 35847533 2 [(2,2), (7,1), (31,1), (41299,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_41299, by decide⟩
private lemma pr_36128149 : Nat.Prime 36128149 := by
  refine lucas_prime 36128149 6 [(2,2), (3,1), (7,1), (47,1), (9151,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9151 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_36132221 : Nat.Prime 36132221 := by
  refine lucas_prime 36132221 3 [(2,2), (5,1), (53,1), (89,1), (383,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 383 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_36349097 : Nat.Prime 36349097 := by
  refine lucas_prime 36349097 3 [(2,3), (7,1), (37,1), (53,1), (331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 331 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_36446269 : Nat.Prime 36446269 := by
  refine lucas_prime 36446269 2 [(2,2), (3,1), (3037189,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3037189, by decide⟩
private lemma pr_36519449 : Nat.Prime 36519449 := by
  refine lucas_prime 36519449 3 [(2,3), (7,1), (719,1), (907,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 719 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 907 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_36566213 : Nat.Prime 36566213 := by
  refine lucas_prime 36566213 2 [(2,2), (37,1), (247069,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_247069, by decide⟩
private lemma pr_36638813 : Nat.Prime 36638813 := by
  refine lucas_prime 36638813 3 [(2,2), (7,1), (1308529,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1308529, by decide⟩
private lemma pr_36808589 : Nat.Prime 36808589 := by
  refine lucas_prime 36808589 2 [(2,2), (9202147,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_9202147, by decide⟩
private lemma pr_36917429 : Nat.Prime 36917429 := by
  refine lucas_prime 36917429 2 [(2,2), (109,1), (84673,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_84673, by decide⟩
private lemma pr_36970117 : Nat.Prime 36970117 := by
  refine lucas_prime 36970117 2 [(2,2), (3,1), (3080843,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3080843, by decide⟩
private lemma pr_37075937 : Nat.Prime 37075937 := by
  refine lucas_prime 37075937 3 [(2,5), (151,1), (7673,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7673 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_37101881 : Nat.Prime 37101881 := by
  refine lucas_prime 37101881 3 [(2,3), (5,1), (139,1), (6673,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 139 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6673 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_37222217 : Nat.Prime 37222217 := by
  refine lucas_prime 37222217 3 [(2,3), (19,1), (233,1), (1051,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 233 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1051 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_37372133 : Nat.Prime 37372133 := by
  refine lucas_prime 37372133 2 [(2,2), (7,1), (1334719,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1334719, by decide⟩
private lemma pr_37468241 : Nat.Prime 37468241 := by
  refine lucas_prime 37468241 3 [(2,4), (5,1), (468353,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_468353, by decide⟩
private lemma pr_37613789 : Nat.Prime 37613789 := by
  refine lucas_prime 37613789 2 [(2,2), (31,1), (303337,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_303337, by decide⟩
private lemma pr_37625261 : Nat.Prime 37625261 := by
  refine lucas_prime 37625261 2 [(2,2), (5,1), (1881263,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1881263, by decide⟩

private lemma count_add_eq (lo len : ℕ) (hhi : lo + len ≤ 10000) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + (List.range' lo len).countP isPrimeSmall := by
  induction len generalizing lo with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.countP_cons, show lo + (k + 1) = (lo + 1) + k by omega, ih (lo + 1) (by omega), Nat.count_succ]
    by_cases hp : isPrimeSmall lo = true
    · have hpr : lo.Prime := (isPrimeSmall_iff (by omega)).mp hp
      simp [hp, hpr]; omega
    · have hnp : ¬ lo.Prime := fun hpr => hp ((isPrimeSmall_iff (by omega)).mpr hpr)
      simp [hp, hnp]

private lemma step_pc (lo len c : ℕ) (hc : (List.range' lo len).countP isPrimeSmall = c) (hhi : lo + len ≤ 10000) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + c := by rw [count_add_eq lo len hhi, hc]

private lemma pc_0 : (List.range' 0 100).countP isPrimeSmall = 25 := by decide
private lemma pc_1 : (List.range' 100 100).countP isPrimeSmall = 21 := by decide
private lemma pc_2 : (List.range' 200 100).countP isPrimeSmall = 16 := by decide
private lemma pc_3 : (List.range' 300 100).countP isPrimeSmall = 16 := by decide
private lemma pc_4 : (List.range' 400 100).countP isPrimeSmall = 17 := by decide
private lemma pc_5 : (List.range' 500 100).countP isPrimeSmall = 14 := by decide
private lemma pc_6 : (List.range' 600 100).countP isPrimeSmall = 16 := by decide
private lemma pc_7 : (List.range' 700 100).countP isPrimeSmall = 14 := by decide
private lemma pc_8 : (List.range' 800 100).countP isPrimeSmall = 15 := by decide
private lemma pc_9 : (List.range' 900 100).countP isPrimeSmall = 14 := by decide
private lemma pc_10 : (List.range' 1000 100).countP isPrimeSmall = 16 := by decide
private lemma pc_11 : (List.range' 1100 100).countP isPrimeSmall = 12 := by decide
private lemma pc_12 : (List.range' 1200 100).countP isPrimeSmall = 15 := by decide
private lemma pc_13 : (List.range' 1300 100).countP isPrimeSmall = 11 := by decide
private lemma pc_14 : (List.range' 1400 100).countP isPrimeSmall = 17 := by decide
private lemma pc_15 : (List.range' 1500 100).countP isPrimeSmall = 12 := by decide
private lemma pc_16 : (List.range' 1600 100).countP isPrimeSmall = 15 := by decide
private lemma pc_17 : (List.range' 1700 100).countP isPrimeSmall = 12 := by decide
private lemma pc_18 : (List.range' 1800 100).countP isPrimeSmall = 12 := by decide
private lemma pc_19 : (List.range' 1900 100).countP isPrimeSmall = 13 := by decide
private lemma pc_20 : (List.range' 2000 100).countP isPrimeSmall = 14 := by decide
private lemma pc_21 : (List.range' 2100 100).countP isPrimeSmall = 10 := by decide
private lemma pc_22 : (List.range' 2200 100).countP isPrimeSmall = 15 := by decide
private lemma pc_23 : (List.range' 2300 100).countP isPrimeSmall = 15 := by decide
private lemma pc_24 : (List.range' 2400 100).countP isPrimeSmall = 10 := by decide
private lemma pc_25 : (List.range' 2500 100).countP isPrimeSmall = 11 := by decide
private lemma pc_26 : (List.range' 2600 100).countP isPrimeSmall = 15 := by decide
private lemma pc_27 : (List.range' 2700 100).countP isPrimeSmall = 14 := by decide
private lemma pc_28 : (List.range' 2800 100).countP isPrimeSmall = 12 := by decide
private lemma pc_29 : (List.range' 2900 100).countP isPrimeSmall = 11 := by decide
private lemma pc_30 : (List.range' 3000 100).countP isPrimeSmall = 12 := by decide
private lemma pc_31 : (List.range' 3100 100).countP isPrimeSmall = 10 := by decide
private lemma pc_32 : (List.range' 3200 100).countP isPrimeSmall = 11 := by decide
private lemma pc_33 : (List.range' 3300 100).countP isPrimeSmall = 15 := by decide
private lemma pc_34 : (List.range' 3400 100).countP isPrimeSmall = 11 := by decide
private lemma pc_35 : (List.range' 3500 100).countP isPrimeSmall = 14 := by decide
private lemma pc_36 : (List.range' 3600 100).countP isPrimeSmall = 13 := by decide
private lemma pc_37 : (List.range' 3700 100).countP isPrimeSmall = 12 := by decide
private lemma pc_38 : (List.range' 3800 100).countP isPrimeSmall = 11 := by decide
private lemma pc_39 : (List.range' 3900 100).countP isPrimeSmall = 11 := by decide
private lemma pc_40 : (List.range' 4000 100).countP isPrimeSmall = 15 := by decide
private lemma pc_41 : (List.range' 4100 100).countP isPrimeSmall = 9 := by decide
private lemma pc_42 : (List.range' 4200 100).countP isPrimeSmall = 16 := by decide
private lemma pc_43 : (List.range' 4300 100).countP isPrimeSmall = 9 := by decide
private lemma pc_44 : (List.range' 4400 100).countP isPrimeSmall = 11 := by decide
private lemma pc_45 : (List.range' 4500 100).countP isPrimeSmall = 12 := by decide
private lemma pc_46 : (List.range' 4600 100).countP isPrimeSmall = 12 := by decide
private lemma pc_47 : (List.range' 4700 100).countP isPrimeSmall = 12 := by decide
private lemma pc_48 : (List.range' 4800 100).countP isPrimeSmall = 8 := by decide
private lemma pc_49 : (List.range' 4900 100).countP isPrimeSmall = 15 := by decide
private lemma pc_50 : (List.range' 5000 100).countP isPrimeSmall = 12 := by decide
private lemma pc_51 : (List.range' 5100 100).countP isPrimeSmall = 11 := by decide
private lemma pc_52 : (List.range' 5200 100).countP isPrimeSmall = 10 := by decide
private lemma pc_53 : (List.range' 5300 100).countP isPrimeSmall = 10 := by decide
private lemma pc_54 : (List.range' 5400 100).countP isPrimeSmall = 13 := by decide
private lemma pc_55 : (List.range' 5500 100).countP isPrimeSmall = 13 := by decide
private lemma pc_56 : (List.range' 5600 100).countP isPrimeSmall = 12 := by decide
private lemma pc_57 : (List.range' 5700 100).countP isPrimeSmall = 10 := by decide
private lemma pc_58 : (List.range' 5800 100).countP isPrimeSmall = 16 := by decide
private lemma pc_59 : (List.range' 5900 100).countP isPrimeSmall = 7 := by decide
private lemma pc_60 : (List.range' 6000 100).countP isPrimeSmall = 12 := by decide
private lemma pc_61 : (List.range' 6100 100).countP isPrimeSmall = 11 := by decide
private lemma count_0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
private lemma count_100 : Nat.count Nat.Prime 100 = 25 := by rw [step_pc 0 100 25 pc_0 (by omega), count_0]
private lemma count_200 : Nat.count Nat.Prime 200 = 46 := by rw [step_pc 100 100 21 pc_1 (by omega), count_100]
private lemma count_300 : Nat.count Nat.Prime 300 = 62 := by rw [step_pc 200 100 16 pc_2 (by omega), count_200]
private lemma count_400 : Nat.count Nat.Prime 400 = 78 := by rw [step_pc 300 100 16 pc_3 (by omega), count_300]
private lemma count_500 : Nat.count Nat.Prime 500 = 95 := by rw [step_pc 400 100 17 pc_4 (by omega), count_400]
private lemma count_600 : Nat.count Nat.Prime 600 = 109 := by rw [step_pc 500 100 14 pc_5 (by omega), count_500]
private lemma count_700 : Nat.count Nat.Prime 700 = 125 := by rw [step_pc 600 100 16 pc_6 (by omega), count_600]
private lemma count_800 : Nat.count Nat.Prime 800 = 139 := by rw [step_pc 700 100 14 pc_7 (by omega), count_700]
private lemma count_900 : Nat.count Nat.Prime 900 = 154 := by rw [step_pc 800 100 15 pc_8 (by omega), count_800]
private lemma count_1000 : Nat.count Nat.Prime 1000 = 168 := by rw [step_pc 900 100 14 pc_9 (by omega), count_900]
private lemma count_1100 : Nat.count Nat.Prime 1100 = 184 := by rw [step_pc 1000 100 16 pc_10 (by omega), count_1000]
private lemma count_1200 : Nat.count Nat.Prime 1200 = 196 := by rw [step_pc 1100 100 12 pc_11 (by omega), count_1100]
private lemma count_1300 : Nat.count Nat.Prime 1300 = 211 := by rw [step_pc 1200 100 15 pc_12 (by omega), count_1200]
private lemma count_1400 : Nat.count Nat.Prime 1400 = 222 := by rw [step_pc 1300 100 11 pc_13 (by omega), count_1300]
private lemma count_1500 : Nat.count Nat.Prime 1500 = 239 := by rw [step_pc 1400 100 17 pc_14 (by omega), count_1400]
private lemma count_1600 : Nat.count Nat.Prime 1600 = 251 := by rw [step_pc 1500 100 12 pc_15 (by omega), count_1500]
private lemma count_1700 : Nat.count Nat.Prime 1700 = 266 := by rw [step_pc 1600 100 15 pc_16 (by omega), count_1600]
private lemma count_1800 : Nat.count Nat.Prime 1800 = 278 := by rw [step_pc 1700 100 12 pc_17 (by omega), count_1700]
private lemma count_1900 : Nat.count Nat.Prime 1900 = 290 := by rw [step_pc 1800 100 12 pc_18 (by omega), count_1800]
private lemma count_2000 : Nat.count Nat.Prime 2000 = 303 := by rw [step_pc 1900 100 13 pc_19 (by omega), count_1900]
private lemma count_2100 : Nat.count Nat.Prime 2100 = 317 := by rw [step_pc 2000 100 14 pc_20 (by omega), count_2000]
private lemma count_2200 : Nat.count Nat.Prime 2200 = 327 := by rw [step_pc 2100 100 10 pc_21 (by omega), count_2100]
private lemma count_2300 : Nat.count Nat.Prime 2300 = 342 := by rw [step_pc 2200 100 15 pc_22 (by omega), count_2200]
private lemma count_2400 : Nat.count Nat.Prime 2400 = 357 := by rw [step_pc 2300 100 15 pc_23 (by omega), count_2300]
private lemma count_2500 : Nat.count Nat.Prime 2500 = 367 := by rw [step_pc 2400 100 10 pc_24 (by omega), count_2400]
private lemma count_2600 : Nat.count Nat.Prime 2600 = 378 := by rw [step_pc 2500 100 11 pc_25 (by omega), count_2500]
private lemma count_2700 : Nat.count Nat.Prime 2700 = 393 := by rw [step_pc 2600 100 15 pc_26 (by omega), count_2600]
private lemma count_2800 : Nat.count Nat.Prime 2800 = 407 := by rw [step_pc 2700 100 14 pc_27 (by omega), count_2700]
private lemma count_2900 : Nat.count Nat.Prime 2900 = 419 := by rw [step_pc 2800 100 12 pc_28 (by omega), count_2800]
private lemma count_3000 : Nat.count Nat.Prime 3000 = 430 := by rw [step_pc 2900 100 11 pc_29 (by omega), count_2900]
private lemma count_3100 : Nat.count Nat.Prime 3100 = 442 := by rw [step_pc 3000 100 12 pc_30 (by omega), count_3000]
private lemma count_3200 : Nat.count Nat.Prime 3200 = 452 := by rw [step_pc 3100 100 10 pc_31 (by omega), count_3100]
private lemma count_3300 : Nat.count Nat.Prime 3300 = 463 := by rw [step_pc 3200 100 11 pc_32 (by omega), count_3200]
private lemma count_3400 : Nat.count Nat.Prime 3400 = 478 := by rw [step_pc 3300 100 15 pc_33 (by omega), count_3300]
private lemma count_3500 : Nat.count Nat.Prime 3500 = 489 := by rw [step_pc 3400 100 11 pc_34 (by omega), count_3400]
private lemma count_3600 : Nat.count Nat.Prime 3600 = 503 := by rw [step_pc 3500 100 14 pc_35 (by omega), count_3500]
private lemma count_3700 : Nat.count Nat.Prime 3700 = 516 := by rw [step_pc 3600 100 13 pc_36 (by omega), count_3600]
private lemma count_3800 : Nat.count Nat.Prime 3800 = 528 := by rw [step_pc 3700 100 12 pc_37 (by omega), count_3700]
private lemma count_3900 : Nat.count Nat.Prime 3900 = 539 := by rw [step_pc 3800 100 11 pc_38 (by omega), count_3800]
private lemma count_4000 : Nat.count Nat.Prime 4000 = 550 := by rw [step_pc 3900 100 11 pc_39 (by omega), count_3900]
private lemma count_4100 : Nat.count Nat.Prime 4100 = 565 := by rw [step_pc 4000 100 15 pc_40 (by omega), count_4000]
private lemma count_4200 : Nat.count Nat.Prime 4200 = 574 := by rw [step_pc 4100 100 9 pc_41 (by omega), count_4100]
private lemma count_4300 : Nat.count Nat.Prime 4300 = 590 := by rw [step_pc 4200 100 16 pc_42 (by omega), count_4200]
private lemma count_4400 : Nat.count Nat.Prime 4400 = 599 := by rw [step_pc 4300 100 9 pc_43 (by omega), count_4300]
private lemma count_4500 : Nat.count Nat.Prime 4500 = 610 := by rw [step_pc 4400 100 11 pc_44 (by omega), count_4400]
private lemma count_4600 : Nat.count Nat.Prime 4600 = 622 := by rw [step_pc 4500 100 12 pc_45 (by omega), count_4500]
private lemma count_4700 : Nat.count Nat.Prime 4700 = 634 := by rw [step_pc 4600 100 12 pc_46 (by omega), count_4600]
private lemma count_4800 : Nat.count Nat.Prime 4800 = 646 := by rw [step_pc 4700 100 12 pc_47 (by omega), count_4700]
private lemma count_4900 : Nat.count Nat.Prime 4900 = 654 := by rw [step_pc 4800 100 8 pc_48 (by omega), count_4800]
private lemma count_5000 : Nat.count Nat.Prime 5000 = 669 := by rw [step_pc 4900 100 15 pc_49 (by omega), count_4900]
private lemma count_5100 : Nat.count Nat.Prime 5100 = 681 := by rw [step_pc 5000 100 12 pc_50 (by omega), count_5000]
private lemma count_5200 : Nat.count Nat.Prime 5200 = 692 := by rw [step_pc 5100 100 11 pc_51 (by omega), count_5100]
private lemma count_5300 : Nat.count Nat.Prime 5300 = 702 := by rw [step_pc 5200 100 10 pc_52 (by omega), count_5200]
private lemma count_5400 : Nat.count Nat.Prime 5400 = 712 := by rw [step_pc 5300 100 10 pc_53 (by omega), count_5300]
private lemma count_5500 : Nat.count Nat.Prime 5500 = 725 := by rw [step_pc 5400 100 13 pc_54 (by omega), count_5400]
private lemma count_5600 : Nat.count Nat.Prime 5600 = 738 := by rw [step_pc 5500 100 13 pc_55 (by omega), count_5500]
private lemma count_5700 : Nat.count Nat.Prime 5700 = 750 := by rw [step_pc 5600 100 12 pc_56 (by omega), count_5600]
private lemma count_5800 : Nat.count Nat.Prime 5800 = 760 := by rw [step_pc 5700 100 10 pc_57 (by omega), count_5700]
private lemma count_5900 : Nat.count Nat.Prime 5900 = 776 := by rw [step_pc 5800 100 16 pc_58 (by omega), count_5800]
private lemma count_6000 : Nat.count Nat.Prime 6000 = 783 := by rw [step_pc 5900 100 7 pc_59 (by omega), count_5900]
private lemma count_6100 : Nat.count Nat.Prime 6100 = 795 := by rw [step_pc 6000 100 12 pc_60 (by omega), count_6000]
private lemma count_6200 : Nat.count Nat.Prime 6200 = 806 := by rw [step_pc 6100 100 11 pc_61 (by omega), count_6100]
private def blks : List ℕ := [0, 25, 46, 62, 78, 95, 109, 125, 139, 154, 168, 184, 196, 211, 222, 239, 251, 266, 278, 290, 303, 317, 327, 342, 357, 367, 378, 393, 407, 419, 430, 442, 452, 463, 478, 489, 503, 516, 528, 539, 550, 565, 574, 590, 599, 610, 622, 634, 646, 654, 669, 681, 692, 702, 712, 725, 738, 750, 760, 776, 783, 795, 806]
private lemma count_blk (b : ℕ) (hb : b ≤ 62) : Nat.count Nat.Prime (100 * b) = blks.getD b 0 := by
  interval_cases b
  · exact count_0
  · exact count_100
  · exact count_200
  · exact count_300
  · exact count_400
  · exact count_500
  · exact count_600
  · exact count_700
  · exact count_800
  · exact count_900
  · exact count_1000
  · exact count_1100
  · exact count_1200
  · exact count_1300
  · exact count_1400
  · exact count_1500
  · exact count_1600
  · exact count_1700
  · exact count_1800
  · exact count_1900
  · exact count_2000
  · exact count_2100
  · exact count_2200
  · exact count_2300
  · exact count_2400
  · exact count_2500
  · exact count_2600
  · exact count_2700
  · exact count_2800
  · exact count_2900
  · exact count_3000
  · exact count_3100
  · exact count_3200
  · exact count_3300
  · exact count_3400
  · exact count_3500
  · exact count_3600
  · exact count_3700
  · exact count_3800
  · exact count_3900
  · exact count_4000
  · exact count_4100
  · exact count_4200
  · exact count_4300
  · exact count_4400
  · exact count_4500
  · exact count_4600
  · exact count_4700
  · exact count_4800
  · exact count_4900
  · exact count_5000
  · exact count_5100
  · exact count_5200
  · exact count_5300
  · exact count_5400
  · exact count_5500
  · exact count_5600
  · exact count_5700
  · exact count_5800
  · exact count_5900
  · exact count_6000
  · exact count_6100
  · exact count_6200
private def cp0 : List ℕ := [10169, 10453, 10657, 10883, 11149, 11261, 11369, 11593, 11719, 11959, 12101, 12119, 12241, 12347, 12401, 12409, 12511, 12583, 13109, 14293, 14303, 14593, 14939, 15601, 15683, 16267, 16879, 17041, 17209, 17341, 17351, 17599, 18217, 18521, 18691, 19079, 19289, 20201, 20399, 21493]
private lemma pm0 {q : ℕ} (hq : q ∈ cp0) : q.Prime := by
  simp only [cp0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_10169
  · exact pr_10453
  · exact pr_10657
  · exact pr_10883
  · exact pr_11149
  · exact pr_11261
  · exact pr_11369
  · exact pr_11593
  · exact pr_11719
  · exact pr_11959
  · exact pr_12101
  · exact pr_12119
  · exact pr_12241
  · exact pr_12347
  · exact pr_12401
  · exact pr_12409
  · exact pr_12511
  · exact pr_12583
  · exact pr_13109
  · exact pr_14293
  · exact pr_14303
  · exact pr_14593
  · exact pr_14939
  · exact pr_15601
  · exact pr_15683
  · exact pr_16267
  · exact pr_16879
  · exact pr_17041
  · exact pr_17209
  · exact pr_17341
  · exact pr_17351
  · exact pr_17599
  · exact pr_18217
  · exact pr_18521
  · exact pr_18691
  · exact pr_19079
  · exact pr_19289
  · exact pr_20201
  · exact pr_20399
  · exact pr_21493
private def cp1 : List ℕ := [21767, 22003, 23509, 23857, 23929, 24239, 24499, 24631, 24733, 25579, 26641, 26687, 27673, 27691, 27901, 28631, 28771, 29879, 30181, 30319, 31231, 31667, 32083, 32321, 32789, 32933, 33791, 34313, 34703, 35051, 35933, 38611, 39097, 39733, 40343, 40639, 40897, 40927, 41183, 41299]
private lemma pm1 {q : ℕ} (hq : q ∈ cp1) : q.Prime := by
  simp only [cp1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_21767
  · exact pr_22003
  · exact pr_23509
  · exact pr_23857
  · exact pr_23929
  · exact pr_24239
  · exact pr_24499
  · exact pr_24631
  · exact pr_24733
  · exact pr_25579
  · exact pr_26641
  · exact pr_26687
  · exact pr_27673
  · exact pr_27691
  · exact pr_27901
  · exact pr_28631
  · exact pr_28771
  · exact pr_29879
  · exact pr_30181
  · exact pr_30319
  · exact pr_31231
  · exact pr_31667
  · exact pr_32083
  · exact pr_32321
  · exact pr_32789
  · exact pr_32933
  · exact pr_33791
  · exact pr_34313
  · exact pr_34703
  · exact pr_35051
  · exact pr_35933
  · exact pr_38611
  · exact pr_39097
  · exact pr_39733
  · exact pr_40343
  · exact pr_40639
  · exact pr_40897
  · exact pr_40927
  · exact pr_41183
  · exact pr_41299
private def cp2 : List ℕ := [43189, 44917, 45131, 45137, 45427, 46183, 46471, 46771, 46877, 46997, 48479, 52189, 52387, 54499, 55609, 55621, 56053, 58129, 58231, 58831, 63097, 63409, 64793, 66919, 67751, 69239, 69691, 71867, 72719, 74357, 74611, 74857, 75913, 76771, 78049, 80687, 80749, 84017, 84673, 84793]
private lemma pm2 {q : ℕ} (hq : q ∈ cp2) : q.Prime := by
  simp only [cp2, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_43189
  · exact pr_44917
  · exact pr_45131
  · exact pr_45137
  · exact pr_45427
  · exact pr_46183
  · exact pr_46471
  · exact pr_46771
  · exact pr_46877
  · exact pr_46997
  · exact pr_48479
  · exact pr_52189
  · exact pr_52387
  · exact pr_54499
  · exact pr_55609
  · exact pr_55621
  · exact pr_56053
  · exact pr_58129
  · exact pr_58231
  · exact pr_58831
  · exact pr_63097
  · exact pr_63409
  · exact pr_64793
  · exact pr_66919
  · exact pr_67751
  · exact pr_69239
  · exact pr_69691
  · exact pr_71867
  · exact pr_72719
  · exact pr_74357
  · exact pr_74611
  · exact pr_74857
  · exact pr_75913
  · exact pr_76771
  · exact pr_78049
  · exact pr_80687
  · exact pr_80749
  · exact pr_84017
  · exact pr_84673
  · exact pr_84793
private def cp3 : List ℕ := [85661, 86371, 91387, 92179, 92243, 94777, 95429, 96001, 97967, 105239, 106681, 107509, 108191, 109987, 113161, 116663, 123491, 123653, 123733, 125399, 129587, 133087, 135913, 139439, 143873, 160441, 166147, 168151, 208993, 209201, 209549, 221233, 247069, 260263, 267677, 275419, 281063, 296797, 301993, 303337]
private lemma pm3 {q : ℕ} (hq : q ∈ cp3) : q.Prime := by
  simp only [cp3, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_85661
  · exact pr_86371
  · exact pr_91387
  · exact pr_92179
  · exact pr_92243
  · exact pr_94777
  · exact pr_95429
  · exact pr_96001
  · exact pr_97967
  · exact pr_105239
  · exact pr_106681
  · exact pr_107509
  · exact pr_108191
  · exact pr_109987
  · exact pr_113161
  · exact pr_116663
  · exact pr_123491
  · exact pr_123653
  · exact pr_123733
  · exact pr_125399
  · exact pr_129587
  · exact pr_133087
  · exact pr_135913
  · exact pr_139439
  · exact pr_143873
  · exact pr_160441
  · exact pr_166147
  · exact pr_168151
  · exact pr_208993
  · exact pr_209201
  · exact pr_209549
  · exact pr_221233
  · exact pr_247069
  · exact pr_260263
  · exact pr_267677
  · exact pr_275419
  · exact pr_281063
  · exact pr_296797
  · exact pr_301993
  · exact pr_303337
private def cp4 : List ℕ := [303889, 312233, 316783, 344243, 348487, 349387, 352771, 368717, 393361, 395459, 406507, 409271, 414559, 428299, 431203, 431891, 435769, 445001, 446221, 461059, 463451, 468353, 468491, 497689, 532349, 540041, 556211, 579263, 593851, 598931, 608011, 616361, 624467, 624497, 664589, 667309, 669419, 673817, 681179, 681341]
private lemma pm4 {q : ℕ} (hq : q ∈ cp4) : q.Prime := by
  simp only [cp4, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_303889
  · exact pr_312233
  · exact pr_316783
  · exact pr_344243
  · exact pr_348487
  · exact pr_349387
  · exact pr_352771
  · exact pr_368717
  · exact pr_393361
  · exact pr_395459
  · exact pr_406507
  · exact pr_409271
  · exact pr_414559
  · exact pr_428299
  · exact pr_431203
  · exact pr_431891
  · exact pr_435769
  · exact pr_445001
  · exact pr_446221
  · exact pr_461059
  · exact pr_463451
  · exact pr_468353
  · exact pr_468491
  · exact pr_497689
  · exact pr_532349
  · exact pr_540041
  · exact pr_556211
  · exact pr_579263
  · exact pr_593851
  · exact pr_598931
  · exact pr_608011
  · exact pr_616361
  · exact pr_624467
  · exact pr_624497
  · exact pr_664589
  · exact pr_667309
  · exact pr_669419
  · exact pr_673817
  · exact pr_681179
  · exact pr_681341
private def cp5 : List ℕ := [692641, 751823, 775063, 817039, 820459, 851573, 852437, 890003, 893929, 925063, 926903, 927863, 972347, 976853, 987929, 1003193, 1016027, 1056271, 1080083, 1094657, 1167409, 1198979, 1215743, 1217033, 1244479, 1308529, 1334719, 1335409, 1356689, 1386977, 1533691, 1550693, 1630781, 1631921, 1676393, 1724813, 1741741, 1853807, 1881263, 2020663]
private lemma pm5 {q : ℕ} (hq : q ∈ cp5) : q.Prime := by
  simp only [cp5, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_692641
  · exact pr_751823
  · exact pr_775063
  · exact pr_817039
  · exact pr_820459
  · exact pr_851573
  · exact pr_852437
  · exact pr_890003
  · exact pr_893929
  · exact pr_925063
  · exact pr_926903
  · exact pr_927863
  · exact pr_972347
  · exact pr_976853
  · exact pr_987929
  · exact pr_1003193
  · exact pr_1016027
  · exact pr_1056271
  · exact pr_1080083
  · exact pr_1094657
  · exact pr_1167409
  · exact pr_1198979
  · exact pr_1215743
  · exact pr_1217033
  · exact pr_1244479
  · exact pr_1308529
  · exact pr_1334719
  · exact pr_1335409
  · exact pr_1356689
  · exact pr_1386977
  · exact pr_1533691
  · exact pr_1550693
  · exact pr_1630781
  · exact pr_1631921
  · exact pr_1676393
  · exact pr_1724813
  · exact pr_1741741
  · exact pr_1853807
  · exact pr_1881263
  · exact pr_2020663
private def cp6 : List ℕ := [2059943, 2083693, 2141417, 2235557, 2418389, 2460217, 2501143, 2669237, 2800627, 2946373, 3037189, 3080843, 3199187, 3270697, 3317887, 3352787, 3372757, 3472657, 3555311, 3670697, 3730693, 4119887, 4147357, 4258057, 4616893, 4702417, 5024323, 5298583, 6083647, 6109993, 6142963, 6167773, 6228907, 6309313, 6528283, 6535693, 6830407, 6846097, 6951157, 7406587]
private lemma pm6 {q : ℕ} (hq : q ∈ cp6) : q.Prime := by
  simp only [cp6, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_2059943
  · exact pr_2083693
  · exact pr_2141417
  · exact pr_2235557
  · exact pr_2418389
  · exact pr_2460217
  · exact pr_2501143
  · exact pr_2669237
  · exact pr_2800627
  · exact pr_2946373
  · exact pr_3037189
  · exact pr_3080843
  · exact pr_3199187
  · exact pr_3270697
  · exact pr_3317887
  · exact pr_3352787
  · exact pr_3372757
  · exact pr_3472657
  · exact pr_3555311
  · exact pr_3670697
  · exact pr_3730693
  · exact pr_4119887
  · exact pr_4147357
  · exact pr_4258057
  · exact pr_4616893
  · exact pr_4702417
  · exact pr_5024323
  · exact pr_5298583
  · exact pr_6083647
  · exact pr_6109993
  · exact pr_6142963
  · exact pr_6167773
  · exact pr_6228907
  · exact pr_6309313
  · exact pr_6528283
  · exact pr_6535693
  · exact pr_6830407
  · exact pr_6846097
  · exact pr_6951157
  · exact pr_7406587
private def cp7 : List ℕ := [7579109, 7614601, 7667953, 7711733, 7778777, 7790581, 7824109, 7845701, 7856909, 7946777, 8000413, 8025893, 8049469, 8074123, 8082653, 8128217, 8165813, 8185421, 8288897, 8334773, 8393509, 8427413, 8449423, 8462537, 8508893, 8578993, 8637821, 8731873, 8743853, 8779469, 8839297, 8903017, 8994017, 9021877, 9067021, 9114377, 9138533, 9202147, 9223373, 9247937]
private lemma pm7 {q : ℕ} (hq : q ∈ cp7) : q.Prime := by
  simp only [cp7, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_7579109
  · exact pr_7614601
  · exact pr_7667953
  · exact pr_7711733
  · exact pr_7778777
  · exact pr_7790581
  · exact pr_7824109
  · exact pr_7845701
  · exact pr_7856909
  · exact pr_7946777
  · exact pr_8000413
  · exact pr_8025893
  · exact pr_8049469
  · exact pr_8074123
  · exact pr_8082653
  · exact pr_8128217
  · exact pr_8165813
  · exact pr_8185421
  · exact pr_8288897
  · exact pr_8334773
  · exact pr_8393509
  · exact pr_8427413
  · exact pr_8449423
  · exact pr_8462537
  · exact pr_8508893
  · exact pr_8578993
  · exact pr_8637821
  · exact pr_8731873
  · exact pr_8743853
  · exact pr_8779469
  · exact pr_8839297
  · exact pr_8903017
  · exact pr_8994017
  · exact pr_9021877
  · exact pr_9067021
  · exact pr_9114377
  · exact pr_9138533
  · exact pr_9202147
  · exact pr_9223373
  · exact pr_9247937
private def cp8 : List ℕ := [9300757, 9369821, 9413213, 9480257, 9506489, 9541937, 9666781, 9728177, 9740741, 9840869, 10004573, 10029989, 10042817, 10120361, 10158569, 10182581, 10260109, 10298581, 10349189, 10375097, 10426541, 10570601, 10582909, 10621097, 10715317, 10731953, 10883501, 10896617, 10976869, 11015777, 11042429, 11082257, 11095817, 11096249, 11175653, 11202509, 11296421, 11307217, 11363897, 11377229]
private lemma pm8 {q : ℕ} (hq : q ∈ cp8) : q.Prime := by
  simp only [cp8, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_9300757
  · exact pr_9369821
  · exact pr_9413213
  · exact pr_9480257
  · exact pr_9506489
  · exact pr_9541937
  · exact pr_9666781
  · exact pr_9728177
  · exact pr_9740741
  · exact pr_9840869
  · exact pr_10004573
  · exact pr_10029989
  · exact pr_10042817
  · exact pr_10120361
  · exact pr_10158569
  · exact pr_10182581
  · exact pr_10260109
  · exact pr_10298581
  · exact pr_10349189
  · exact pr_10375097
  · exact pr_10426541
  · exact pr_10570601
  · exact pr_10582909
  · exact pr_10621097
  · exact pr_10715317
  · exact pr_10731953
  · exact pr_10883501
  · exact pr_10896617
  · exact pr_10976869
  · exact pr_11015777
  · exact pr_11042429
  · exact pr_11082257
  · exact pr_11095817
  · exact pr_11096249
  · exact pr_11175653
  · exact pr_11202509
  · exact pr_11296421
  · exact pr_11307217
  · exact pr_11363897
  · exact pr_11377229
private def cp9 : List ℕ := [11486221, 11514757, 11607653, 11650169, 11785493, 11919937, 11950853, 11978621, 11992373, 12038317, 12143993, 12188681, 12247357, 12327221, 12372653, 12439829, 12482989, 12489941, 12524621, 12539581, 12617309, 12652253, 12667381, 12776377, 12823817, 12837893, 12909653, 13013813, 13055369, 13082789, 13170229, 13184177, 13271549, 13285369, 13388381, 13476341, 13491029, 13520333, 13623581, 13671173]
private lemma pm9 {q : ℕ} (hq : q ∈ cp9) : q.Prime := by
  simp only [cp9, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_11486221
  · exact pr_11514757
  · exact pr_11607653
  · exact pr_11650169
  · exact pr_11785493
  · exact pr_11919937
  · exact pr_11950853
  · exact pr_11978621
  · exact pr_11992373
  · exact pr_12038317
  · exact pr_12143993
  · exact pr_12188681
  · exact pr_12247357
  · exact pr_12327221
  · exact pr_12372653
  · exact pr_12439829
  · exact pr_12482989
  · exact pr_12489941
  · exact pr_12524621
  · exact pr_12539581
  · exact pr_12617309
  · exact pr_12652253
  · exact pr_12667381
  · exact pr_12776377
  · exact pr_12823817
  · exact pr_12837893
  · exact pr_12909653
  · exact pr_13013813
  · exact pr_13055369
  · exact pr_13082789
  · exact pr_13170229
  · exact pr_13184177
  · exact pr_13271549
  · exact pr_13285369
  · exact pr_13388381
  · exact pr_13476341
  · exact pr_13491029
  · exact pr_13520333
  · exact pr_13623581
  · exact pr_13671173
private def cp10 : List ℕ := [13699001, 13756697, 13831861, 13890629, 13935293, 13980377, 14160997, 14191189, 14205377, 14324941, 14387749, 14417213, 14462813, 14604397, 14615429, 14693489, 14801009, 14830457, 14845613, 14922773, 15037853, 15063761, 15125921, 15266249, 15332021, 15342893, 15360161, 15390029, 15438641, 15452861, 15558913, 15578909, 15738689, 15913021, 16024909, 16044101, 16056149, 16104269, 16169341, 16176697]
private lemma pm10 {q : ℕ} (hq : q ∈ cp10) : q.Prime := by
  simp only [cp10, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_13699001
  · exact pr_13756697
  · exact pr_13831861
  · exact pr_13890629
  · exact pr_13935293
  · exact pr_13980377
  · exact pr_14160997
  · exact pr_14191189
  · exact pr_14205377
  · exact pr_14324941
  · exact pr_14387749
  · exact pr_14417213
  · exact pr_14462813
  · exact pr_14604397
  · exact pr_14615429
  · exact pr_14693489
  · exact pr_14801009
  · exact pr_14830457
  · exact pr_14845613
  · exact pr_14922773
  · exact pr_15037853
  · exact pr_15063761
  · exact pr_15125921
  · exact pr_15266249
  · exact pr_15332021
  · exact pr_15342893
  · exact pr_15360161
  · exact pr_15390029
  · exact pr_15438641
  · exact pr_15452861
  · exact pr_15558913
  · exact pr_15578909
  · exact pr_15738689
  · exact pr_15913021
  · exact pr_16024909
  · exact pr_16044101
  · exact pr_16056149
  · exact pr_16104269
  · exact pr_16169341
  · exact pr_16176697
private def cp11 : List ℕ := [16220093, 16394501, 16410857, 16460149, 16589429, 16639841, 16736297, 16752653, 16803401, 16900337, 17032229, 17048741, 17081693, 17131337, 17247413, 17282249, 17297297, 17448229, 17649301, 17732777, 17786453, 17800061, 17884457, 17902961, 17986337, 18003949, 18088909, 18139981, 18156137, 18241541, 18259429, 18344093, 18395537, 18467573, 18723829, 18809669, 18826937, 18918157, 19015133, 19042493]
private lemma pm11 {q : ℕ} (hq : q ∈ cp11) : q.Prime := by
  simp only [cp11, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_16220093
  · exact pr_16394501
  · exact pr_16410857
  · exact pr_16460149
  · exact pr_16589429
  · exact pr_16639841
  · exact pr_16736297
  · exact pr_16752653
  · exact pr_16803401
  · exact pr_16900337
  · exact pr_17032229
  · exact pr_17048741
  · exact pr_17081693
  · exact pr_17131337
  · exact pr_17247413
  · exact pr_17282249
  · exact pr_17297297
  · exact pr_17448229
  · exact pr_17649301
  · exact pr_17732777
  · exact pr_17786453
  · exact pr_17800061
  · exact pr_17884457
  · exact pr_17902961
  · exact pr_17986337
  · exact pr_18003949
  · exact pr_18088909
  · exact pr_18139981
  · exact pr_18156137
  · exact pr_18241541
  · exact pr_18259429
  · exact pr_18344093
  · exact pr_18395537
  · exact pr_18467573
  · exact pr_18723829
  · exact pr_18809669
  · exact pr_18826937
  · exact pr_18918157
  · exact pr_19015133
  · exact pr_19042493
private def cp12 : List ℕ := [19123133, 19282481, 19334509, 19463617, 19549597, 19563829, 19758581, 19775909, 19811417, 19865749, 19919269, 20079377, 20097293, 20198713, 20357149, 20368069, 20403293, 20437237, 20457533, 20675309, 20697757, 20803621, 20858389, 21003893, 21093157, 21132509, 21194333, 21353897, 21501869, 21524677, 21557453, 21613457, 21631817, 21687749, 21852469, 21873029, 21893141, 22021357, 22119109, 22287857]
private lemma pm12 {q : ℕ} (hq : q ∈ cp12) : q.Prime := by
  simp only [cp12, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_19123133
  · exact pr_19282481
  · exact pr_19334509
  · exact pr_19463617
  · exact pr_19549597
  · exact pr_19563829
  · exact pr_19758581
  · exact pr_19775909
  · exact pr_19811417
  · exact pr_19865749
  · exact pr_19919269
  · exact pr_20079377
  · exact pr_20097293
  · exact pr_20198713
  · exact pr_20357149
  · exact pr_20368069
  · exact pr_20403293
  · exact pr_20437237
  · exact pr_20457533
  · exact pr_20675309
  · exact pr_20697757
  · exact pr_20803621
  · exact pr_20858389
  · exact pr_21003893
  · exact pr_21093157
  · exact pr_21132509
  · exact pr_21194333
  · exact pr_21353897
  · exact pr_21501869
  · exact pr_21524677
  · exact pr_21557453
  · exact pr_21613457
  · exact pr_21631817
  · exact pr_21687749
  · exact pr_21852469
  · exact pr_21873029
  · exact pr_21893141
  · exact pr_22021357
  · exact pr_22119109
  · exact pr_22287857
private def cp13 : List ℕ := [22313453, 22363541, 22480813, 22608101, 22648337, 22877093, 22951469, 22972853, 22992121, 23031301, 23049617, 23165069, 23203493, 23362897, 23645197, 23727541, 23791853, 23902577, 24075509, 24114157, 24220897, 24314861, 24334589, 24405653, 24439973, 24528277, 24571853, 24671093, 24692561, 24871069, 24915629, 24930949, 25030013, 25034101, 25090097, 25114477, 25211341, 25237253, 25391621, 25512857]
private lemma pm13 {q : ℕ} (hq : q ∈ cp13) : q.Prime := by
  simp only [cp13, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_22313453
  · exact pr_22363541
  · exact pr_22480813
  · exact pr_22608101
  · exact pr_22648337
  · exact pr_22877093
  · exact pr_22951469
  · exact pr_22972853
  · exact pr_22992121
  · exact pr_23031301
  · exact pr_23049617
  · exact pr_23165069
  · exact pr_23203493
  · exact pr_23362897
  · exact pr_23645197
  · exact pr_23727541
  · exact pr_23791853
  · exact pr_23902577
  · exact pr_24075509
  · exact pr_24114157
  · exact pr_24220897
  · exact pr_24314861
  · exact pr_24334589
  · exact pr_24405653
  · exact pr_24439973
  · exact pr_24528277
  · exact pr_24571853
  · exact pr_24671093
  · exact pr_24692561
  · exact pr_24871069
  · exact pr_24915629
  · exact pr_24930949
  · exact pr_25030013
  · exact pr_25034101
  · exact pr_25090097
  · exact pr_25114477
  · exact pr_25211341
  · exact pr_25237253
  · exact pr_25391621
  · exact pr_25512857
private def cp14 : List ℕ := [25593497, 25812029, 25817461, 25877573, 26004157, 26020301, 26113133, 26142773, 26208517, 26491613, 26553413, 26699489, 26739341, 26822297, 26925737, 27020473, 27133781, 27321629, 27363377, 27384389, 27432893, 27679721, 27804629, 27867857, 27889217, 28058213, 28123409, 28201357, 28334333, 28442489, 28590509, 28709377, 28955261, 29020669, 29087813, 29149457, 29235749, 29344789, 29365577, 29380093]
private lemma pm14 {q : ℕ} (hq : q ∈ cp14) : q.Prime := by
  simp only [cp14, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_25593497
  · exact pr_25812029
  · exact pr_25817461
  · exact pr_25877573
  · exact pr_26004157
  · exact pr_26020301
  · exact pr_26113133
  · exact pr_26142773
  · exact pr_26208517
  · exact pr_26491613
  · exact pr_26553413
  · exact pr_26699489
  · exact pr_26739341
  · exact pr_26822297
  · exact pr_26925737
  · exact pr_27020473
  · exact pr_27133781
  · exact pr_27321629
  · exact pr_27363377
  · exact pr_27384389
  · exact pr_27432893
  · exact pr_27679721
  · exact pr_27804629
  · exact pr_27867857
  · exact pr_27889217
  · exact pr_28058213
  · exact pr_28123409
  · exact pr_28201357
  · exact pr_28334333
  · exact pr_28442489
  · exact pr_28590509
  · exact pr_28709377
  · exact pr_28955261
  · exact pr_29020669
  · exact pr_29087813
  · exact pr_29149457
  · exact pr_29235749
  · exact pr_29344789
  · exact pr_29365577
  · exact pr_29380093
private def cp15 : List ℕ := [29497361, 29561069, 29626349, 29662081, 29691617, 29933441, 29997533, 30019541, 30063389, 30261017, 30283013, 30327149, 30481457, 30483697, 30592217, 30656629, 30880253, 30947869, 31013861, 31065053, 31147817, 31259297, 31618133, 31802677, 31820897, 31900273, 31958009, 31958137, 32001653, 32024537, 32137577, 32296493, 32365621, 32413613, 32615621, 32635357, 32687453, 32913269, 32959097, 32982149]
private lemma pm15 {q : ℕ} (hq : q ∈ cp15) : q.Prime := by
  simp only [cp15, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_29497361
  · exact pr_29561069
  · exact pr_29626349
  · exact pr_29662081
  · exact pr_29691617
  · exact pr_29933441
  · exact pr_29997533
  · exact pr_30019541
  · exact pr_30063389
  · exact pr_30261017
  · exact pr_30283013
  · exact pr_30327149
  · exact pr_30481457
  · exact pr_30483697
  · exact pr_30592217
  · exact pr_30656629
  · exact pr_30880253
  · exact pr_30947869
  · exact pr_31013861
  · exact pr_31065053
  · exact pr_31147817
  · exact pr_31259297
  · exact pr_31618133
  · exact pr_31802677
  · exact pr_31820897
  · exact pr_31900273
  · exact pr_31958009
  · exact pr_31958137
  · exact pr_32001653
  · exact pr_32024537
  · exact pr_32137577
  · exact pr_32296493
  · exact pr_32365621
  · exact pr_32413613
  · exact pr_32615621
  · exact pr_32635357
  · exact pr_32687453
  · exact pr_32913269
  · exact pr_32959097
  · exact pr_32982149
private def cp16 : List ℕ := [33051017, 33396941, 33454753, 33535937, 33653201, 33721253, 33797693, 33884057, 33954029, 34118257, 34144013, 34235137, 34250077, 34306049, 34351337, 34421693, 34469497, 34562657, 34586261, 34777973, 34845413, 35081933, 35130229, 35271737, 35438213, 35772617, 35847533, 36128149, 36132221, 36349097, 36446269, 36519449, 36566213, 36638813, 36808589, 36917429, 36970117, 37075937, 37101881, 37222217]
private lemma pm16 {q : ℕ} (hq : q ∈ cp16) : q.Prime := by
  simp only [cp16, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_33051017
  · exact pr_33396941
  · exact pr_33454753
  · exact pr_33535937
  · exact pr_33653201
  · exact pr_33721253
  · exact pr_33797693
  · exact pr_33884057
  · exact pr_33954029
  · exact pr_34118257
  · exact pr_34144013
  · exact pr_34235137
  · exact pr_34250077
  · exact pr_34306049
  · exact pr_34351337
  · exact pr_34421693
  · exact pr_34469497
  · exact pr_34562657
  · exact pr_34586261
  · exact pr_34777973
  · exact pr_34845413
  · exact pr_35081933
  · exact pr_35130229
  · exact pr_35271737
  · exact pr_35438213
  · exact pr_35772617
  · exact pr_35847533
  · exact pr_36128149
  · exact pr_36132221
  · exact pr_36349097
  · exact pr_36446269
  · exact pr_36519449
  · exact pr_36566213
  · exact pr_36638813
  · exact pr_36808589
  · exact pr_36917429
  · exact pr_36970117
  · exact pr_37075937
  · exact pr_37101881
  · exact pr_37222217
private def cp17 : List ℕ := [37372133, 37468241, 37613789, 37625261]
private lemma pm17 {q : ℕ} (hq : q ∈ cp17) : q.Prime := by
  simp only [cp17, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact pr_37372133
  · exact pr_37468241
  · exact pr_37613789
  · exact pr_37625261

private def getCP (ci : ℕ) : List ℕ :=
  if ci ≤ 8 then
    if ci ≤ 4 then
      if ci ≤ 2 then
        if ci ≤ 1 then
          if ci ≤ 0 then
            cp0
          else
            cp1
        else
          cp2
      else
        if ci ≤ 3 then
          cp3
        else
          cp4
    else
      if ci ≤ 6 then
        if ci ≤ 5 then
          cp5
        else
          cp6
      else
        if ci ≤ 7 then
          cp7
        else
          cp8
  else
    if ci ≤ 13 then
      if ci ≤ 11 then
        if ci ≤ 10 then
          if ci ≤ 9 then
            cp9
          else
            cp10
        else
          cp11
      else
        if ci ≤ 12 then
          cp12
        else
          cp13
    else
      if ci ≤ 15 then
        if ci ≤ 14 then
          cp14
        else
          cp15
      else
        if ci ≤ 16 then
          cp16
        else
          cp17
private lemma prime_of_mem_getCP {ci q : ℕ} (hci : ci < 18) (hq : q ∈ getCP ci) : q.Prime := by
  interval_cases ci
  · exact pm0 (by simpa [getCP] using hq)
  · exact pm1 (by simpa [getCP] using hq)
  · exact pm2 (by simpa [getCP] using hq)
  · exact pm3 (by simpa [getCP] using hq)
  · exact pm4 (by simpa [getCP] using hq)
  · exact pm5 (by simpa [getCP] using hq)
  · exact pm6 (by simpa [getCP] using hq)
  · exact pm7 (by simpa [getCP] using hq)
  · exact pm8 (by simpa [getCP] using hq)
  · exact pm9 (by simpa [getCP] using hq)
  · exact pm10 (by simpa [getCP] using hq)
  · exact pm11 (by simpa [getCP] using hq)
  · exact pm12 (by simpa [getCP] using hq)
  · exact pm13 (by simpa [getCP] using hq)
  · exact pm14 (by simpa [getCP] using hq)
  · exact pm15 (by simpa [getCP] using hq)
  · exact pm16 (by simpa [getCP] using hq)
  · exact pm17 (by simpa [getCP] using hq)

private def countP50 (lo r : ℕ) : ℕ :=
  if r ≤ 50 then (List.range' lo r).countP isPrimeSmall
  else (List.range' lo 50).countP isPrimeSmall + (List.range' (lo + 50) (r - 50)).countP isPrimeSmall

private lemma countP50_eq (lo r : ℕ) : countP50 lo r = (List.range' lo r).countP isPrimeSmall := by
  unfold countP50
  split_ifs with h
  · rfl
  · have hsp : List.range' lo r = List.range' lo 50 ++ List.range' (lo + 50) (r - 50) := by
      have : r = 50 + (r - 50) := by omega
      conv_lhs => rw [this, ← List.range'_append]
    rw [hsp, List.countP_append]

private def checkEntry (n p pn pp ci : ℕ) : Bool :=
  decide (p < n ∧ p ≤ 10000 ∧ pn ≤ 6133 ∧ pp ≤ 500 ∧ ci < 18 ∧
    blks.getD (pn / 100) 0 + countP50 (100 * (pn / 100)) (pn % 100) = n - 1 ∧
    blks.getD (pp / 100) 0 + countP50 (100 * (pp / 100)) (pp % 100) = p - 1 ∧
    (pn ^ 2 + (pp - 1) ^ 2) ∈ getCP ci) &&
  isPrimeSmall p && isPrimeSmall pn && isPrimeSmall pp

private def checkChunk : List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, p, pn, pp, ci) :: rest, lo, c + 1 =>
    decide (n = lo) && checkEntry n p pn pp ci && checkChunk rest (lo + 1) c
  | _, _, _ => false

private lemma exists_of_checkChunk (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len) :
    ∃ p : ℕ, p < n ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2) := by
  induction l generalizing lo len with
  | nil => cases len with | zero => omega | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨n', p, pn, pp, ci⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq]; unfold checkEntry at hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨hpln, hple, hpnle, hpple, hci, hcn, hcp, hmem⟩, hpb⟩, hpnb⟩, hppb⟩ := hw
        have hp : p.Prime := (isPrimeSmall_iff hple).mp hpb
        have hpn : pn.Prime := (isPrimeSmall_iff (by omega)).mp hpnb
        have hpp : pp.Prime := (isPrimeSmall_iff (by omega)).mp hppb
        have hcntn : Nat.count Nat.Prime pn = n' - 1 := by
          have hadd := count_add_eq (100 * (pn / 100)) (pn % 100) (by omega)
          rw [show 100 * (pn / 100) + pn % 100 = pn by omega, count_blk (pn / 100) (by omega), ← countP50_eq, hcn] at hadd
          exact hadd
        have hcntp : Nat.count Nat.Prime pp = p - 1 := by
          have hadd := count_add_eq (100 * (pp / 100)) (pp % 100) (by omega)
          rw [show 100 * (pp / 100) + pp % 100 = pp by omega, count_blk (pp / 100) (by omega), ← countP50_eq, hcp] at hadd
          exact hadd
        have hnthn : Nat.nth Nat.Prime (n' - 1) = pn := by rw [← hcntn]; exact Nat.nth_count hpn
        have hnthp : Nat.nth Nat.Prime (p - 1) = pp := by rw [← hcntp]; exact Nat.nth_count hpp
        exact ⟨p, hpln, hp, by rw [hnthn, hnthp]; exact prime_of_mem_getCP hci hmem⟩
      · exact ih (n' + 1) c hrest (by omega) (by omega)

private def tbl0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(401,53,2749,241,7), (402,5,2753,11,7), (403,29,2767,109,7), (404,2,2777,3,7), (405,7,2789,17,7), (406,11,2791,31,7), (407,11,2797,31,7), (408,5,2801,11,7), (409,5,2803,11,7), (410,3,2819,5,7), (411,2,2833,3,7), (412,11,2837,31,7), (413,2,2843,3,7), (414,3,2851,5,7), (415,17,2857,59,7), (416,5,2861,11,7), (417,7,2879,17,7), (418,2,2887,3,7), (419,11,2897,31,7), (420,2,2903,3,7), (421,7,2909,17,7), (422,2,2917,3,7), (423,29,2927,109,7), (424,5,2939,11,7), (425,29,2953,109,7)]
private def tbl1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(426,2,2957,3,7), (427,5,2963,11,7), (428,37,2969,157,7), (429,59,2971,277,7), (430,3,2999,5,7), (431,31,3001,127,7), (432,11,3011,31,7), (433,3,3019,5,7), (434,2,3023,3,7), (435,2,3037,3,7), (436,7,3041,17,7), (437,19,3049,67,8), (438,5,3061,11,8), (439,23,3067,83,8), (440,3,3079,5,8), (441,13,3083,41,8), (442,3,3089,5,8), (443,11,3109,31,8), (444,3,3119,5,8), (445,5,3121,11,8), (446,5,3137,11,8), (447,2,3163,3,8), (448,5,3167,11,8), (449,7,3169,17,8), (450,13,3181,41,8)]
private def tbl2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(451,13,3187,41,8), (452,5,3191,11,8), (453,11,3203,31,8), (454,11,3209,31,8), (455,5,3217,11,8), (456,7,3221,17,8), (457,5,3229,11,8), (458,13,3251,41,8), (459,11,3253,31,8), (460,71,3257,353,8), (461,3,3259,5,8), (462,31,3271,127,8), (463,5,3299,11,8), (464,3,3301,5,8), (465,79,3307,401,8), (466,11,3313,31,8), (467,3,3319,5,8), (468,5,3323,11,8), (469,3,3329,5,8), (470,7,3331,17,8), (471,2,3343,3,8), (472,5,3347,11,8), (473,37,3359,157,8), (474,5,3361,11,8), (475,7,3371,17,8)]
private def tbl3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(476,5,3373,11,8), (477,11,3389,31,9), (478,31,3391,127,9), (479,2,3407,3,9), (480,13,3413,41,9), (481,2,3433,3,9), (482,37,3449,157,9), (483,2,3457,3,9), (484,5,3461,11,9), (485,2,3463,3,9), (486,71,3467,353,9), (487,19,3469,67,9), (488,13,3491,41,9), (489,19,3499,67,9), (490,5,3511,11,9), (491,17,3517,59,9), (492,5,3527,11,9), (493,43,3529,191,9), (494,11,3533,31,9), (495,5,3539,11,9), (496,11,3541,31,9), (497,43,3547,191,9), (498,2,3557,3,9), (499,11,3559,31,9), (500,37,3571,157,9)]
private def tbl4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(501,7,3581,17,9), (502,2,3583,3,9), (503,2,3593,3,9), (504,17,3607,59,9), (505,13,3613,41,9), (506,5,3617,11,9), (507,47,3623,211,9), (508,3,3631,5,9), (509,53,3637,241,9), (510,5,3643,11,9), (511,5,3659,11,9), (512,5,3671,11,9), (513,5,3673,11,9), (514,2,3677,3,9), (515,5,3691,11,9), (516,17,3697,59,9), (517,13,3701,41,10), (518,3,3709,5,10), (519,11,3719,31,10), (520,5,3727,11,10), (521,2,3733,3,10), (522,7,3739,17,10), (523,31,3761,127,10), (524,11,3767,31,10), (525,3,3769,5,10)]
private def tbl5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(526,47,3779,211,10), (527,11,3793,31,10), (528,2,3797,3,10), (529,2,3803,3,10), (530,19,3821,67,10), (531,5,3823,11,10), (532,13,3833,41,10), (533,13,3847,41,10), (534,7,3851,17,10), (535,2,3853,3,10), (536,2,3863,3,10), (537,23,3877,83,10), (538,13,3881,41,10), (539,13,3889,41,10), (540,13,3907,41,10), (541,43,3911,191,10), (542,2,3917,3,10), (543,13,3919,41,10), (544,5,3923,11,10), (545,13,3929,41,10), (546,5,3931,11,10), (547,29,3943,109,10), (548,5,3947,11,10), (549,13,3967,41,10), (550,11,3989,31,10)]
private def tbl6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(551,43,4001,191,10), (552,11,4003,31,10), (553,5,4007,11,10), (554,5,4013,11,10), (555,37,4019,157,10), (556,11,4021,31,10), (557,17,4027,59,11), (558,5,4049,11,11), (559,7,4051,17,11), (560,11,4057,31,11), (561,5,4073,11,11), (562,13,4079,41,11), (563,3,4091,5,11), (564,2,4093,3,11), (565,13,4099,41,11), (566,3,4111,5,11), (567,5,4127,11,11), (568,5,4129,11,11), (569,2,4133,3,11), (570,3,4139,5,11), (571,2,4153,3,11), (572,13,4157,41,11), (573,3,4159,5,11), (574,11,4177,31,11), (575,11,4201,31,11)]
private def tbl7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(576,7,4211,17,11), (577,17,4217,59,11), (578,5,4219,11,11), (579,3,4229,5,11), (580,13,4231,41,11), (581,7,4241,17,11), (582,11,4243,31,11), (583,11,4253,31,11), (584,11,4259,31,11), (585,3,4261,5,11), (586,5,4271,11,11), (587,11,4273,31,11), (588,2,4283,3,11), (589,3,4289,5,11), (590,17,4297,59,11), (591,11,4327,31,11), (592,5,4337,11,11), (593,3,4339,5,11), (594,19,4349,67,11), (595,41,4357,179,11), (596,23,4363,83,11), (597,2,4373,3,12), (598,13,4391,41,12), (599,11,4397,31,12), (600,37,4409,157,12)]
private def tbl8 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(601,19,4421,67,12), (602,11,4423,31,12), (603,43,4441,191,12), (604,5,4447,11,12), (605,3,4451,5,12), (606,11,4457,31,12), (607,11,4463,31,12), (608,3,4481,5,12), (609,2,4483,3,12), (610,29,4493,109,12), (611,47,4507,211,12), (612,11,4513,31,12), (613,2,4517,3,12), (614,31,4519,127,12), (615,2,4523,3,12), (616,5,4547,11,12), (617,19,4549,67,12), (618,11,4561,31,12), (619,11,4567,31,12), (620,2,4583,3,12), (621,31,4591,127,12), (622,5,4597,11,12), (623,23,4603,83,12), (624,7,4621,17,12), (625,5,4637,11,12)]
private def tbl9 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(626,19,4639,67,12), (627,2,4643,3,12), (628,7,4649,17,12), (629,3,4651,5,12), (630,5,4657,11,12), (631,67,4663,331,12), (632,43,4673,191,12), (633,5,4679,11,12), (634,31,4691,127,12), (635,11,4703,31,12), (636,3,4721,5,12), (637,23,4723,83,13), (638,5,4729,11,13), (639,61,4733,283,13), (640,43,4751,191,13), (641,7,4759,17,13), (642,2,4783,3,13), (643,43,4787,191,13), (644,53,4789,241,13), (645,2,4793,3,13), (646,11,4799,31,13), (647,3,4801,5,13), (648,5,4813,11,13), (649,2,4817,3,13), (650,37,4831,157,13)]
private def tbl10 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(651,31,4861,127,13), (652,11,4871,31,13), (653,23,4877,83,13), (654,7,4889,17,13), (655,43,4903,191,13), (656,31,4909,127,13), (657,37,4919,157,13), (658,5,4931,11,13), (659,5,4933,11,13), (660,41,4937,179,13), (661,23,4943,83,13), (662,31,4951,127,13), (663,2,4957,3,13), (664,2,4967,3,13), (665,13,4969,41,13), (666,83,4973,431,13), (667,11,4987,31,13), (668,11,4993,31,13), (669,47,4999,211,13), (670,2,5003,3,13), (671,3,5009,5,13), (672,19,5011,67,13), (673,11,5021,31,13), (674,23,5023,83,13), (675,5,5039,11,13)]
private def tbl11 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(676,7,5051,17,13), (677,3,5059,5,14), (678,43,5077,191,14), (679,11,5081,31,14), (680,2,5087,3,14), (681,19,5099,67,14), (682,5,5101,11,14), (683,41,5107,179,14), (684,2,5113,3,14), (685,19,5119,67,14), (686,2,5147,3,14), (687,2,5153,3,14), (688,13,5167,41,14), (689,5,5171,11,14), (690,7,5179,17,14), (691,3,5189,5,14), (692,29,5197,109,14), (693,5,5209,11,14), (694,5,5227,11,14), (695,3,5231,5,14), (696,5,5233,11,14), (697,23,5237,83,14), (698,13,5261,41,14), (699,5,5273,11,14), (700,3,5279,5,14)]
private def tbl12 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(701,7,5281,17,14), (702,2,5297,3,14), (703,13,5303,41,14), (704,31,5309,127,14), (705,2,5323,3,14), (706,13,5333,41,14), (707,5,5347,11,14), (708,59,5351,277,14), (709,5,5381,11,14), (710,11,5387,31,14), (711,17,5393,59,14), (712,7,5399,17,14), (713,5,5407,11,14), (714,61,5413,283,14), (715,11,5417,31,14), (716,3,5419,5,14), (717,13,5431,41,15), (718,5,5437,11,15), (719,53,5441,241,15), (720,5,5443,11,15), (721,3,5449,5,15), (722,13,5471,41,15), (723,2,5477,3,15), (724,5,5479,11,15), (725,5,5483,11,15)]
private def tbl13 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(726,3,5501,5,15), (727,2,5503,3,15), (728,5,5507,11,15), (729,37,5519,157,15), (730,3,5521,5,15), (731,67,5527,331,15), (732,7,5531,17,15), (733,2,5557,3,15), (734,11,5563,31,15), (735,5,5569,11,15), (736,23,5573,83,15), (737,7,5581,17,15), (738,3,5591,5,15), (739,2,5623,3,15), (740,19,5639,67,15), (741,3,5641,5,15), (742,29,5647,109,15), (743,37,5651,157,15), (744,13,5653,41,15), (745,2,5657,3,15), (746,7,5659,17,15), (747,3,5669,5,15), (748,2,5683,3,15), (749,11,5689,31,15), (750,17,5693,59,15)]
private def tbl14 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(751,73,5701,367,15), (752,5,5711,11,15), (753,17,5717,59,15), (754,5,5737,11,15), (755,3,5741,5,15), (756,5,5743,11,15), (757,3,5749,5,16), (758,5,5779,11,16), (759,29,5783,109,16), (760,7,5791,17,16), (761,13,5801,41,16), (762,2,5807,3,16), (763,23,5813,83,16), (764,3,5821,5,16), (765,5,5827,11,16), (766,37,5839,157,16), (767,17,5843,59,16), (768,37,5849,157,16), (769,31,5851,127,16), (770,13,5857,41,16), (771,3,5861,5,16), (772,2,5867,3,16), (773,37,5869,157,16), (774,3,5879,5,16), (775,5,5881,11,16)]
private def tbl15 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(776,17,5897,59,16), (777,2,5903,3,16), (778,2,5923,3,16), (779,11,5927,31,16), (780,3,5939,5,16), (781,2,5953,3,16), (782,7,5981,17,16), (783,17,5987,59,16), (784,47,6007,211,16), (785,5,6011,11,16), (786,7,6029,17,16), (787,11,6037,31,16), (788,13,6043,41,16), (789,2,6047,3,16), (790,2,6053,3,16), (791,5,6067,11,16), (792,43,6073,191,16), (793,31,6079,127,16), (794,3,6089,5,16), (795,13,6091,41,16), (796,3,6101,5,16), (797,17,6113,59,17), (798,13,6121,41,17), (799,43,6131,191,17), (800,5,6133,11,17)]
private lemma chk0 : checkChunk tbl0 401 25 = true := by decide
private lemma chk1 : checkChunk tbl1 426 25 = true := by decide
private lemma chk2 : checkChunk tbl2 451 25 = true := by decide
private lemma chk3 : checkChunk tbl3 476 25 = true := by decide
private lemma chk4 : checkChunk tbl4 501 25 = true := by decide
private lemma chk5 : checkChunk tbl5 526 25 = true := by decide
private lemma chk6 : checkChunk tbl6 551 25 = true := by decide
private lemma chk7 : checkChunk tbl7 576 25 = true := by decide
private lemma chk8 : checkChunk tbl8 601 25 = true := by decide
private lemma chk9 : checkChunk tbl9 626 25 = true := by decide
private lemma chk10 : checkChunk tbl10 651 25 = true := by decide
private lemma chk11 : checkChunk tbl11 676 25 = true := by decide
private lemma chk12 : checkChunk tbl12 701 25 = true := by decide
private lemma chk13 : checkChunk tbl13 726 25 = true := by decide
private lemma chk14 : checkChunk tbl14 751 25 = true := by decide
private lemma chk15 : checkChunk tbl15 776 25 = true := by decide

theorem OMA.solution :
    OMA.R_OeisA238585_conjecture_3_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  if h_0_7 : n ≤ 600 then
    if h_0_3 : n ≤ 500 then
      if h_0_1 : n ≤ 450 then
        if h_0_0 : n ≤ 425 then
          exact exists_of_checkChunk tbl0 401 25 chk0 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl1 426 25 chk1 n (by omega) (by omega)
      else
        if h_2_2 : n ≤ 475 then
          exact exists_of_checkChunk tbl2 451 25 chk2 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl3 476 25 chk3 n (by omega) (by omega)
    else
      if h_4_5 : n ≤ 550 then
        if h_4_4 : n ≤ 525 then
          exact exists_of_checkChunk tbl4 501 25 chk4 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl5 526 25 chk5 n (by omega) (by omega)
      else
        if h_6_6 : n ≤ 575 then
          exact exists_of_checkChunk tbl6 551 25 chk6 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl7 576 25 chk7 n (by omega) (by omega)
  else
    if h_8_11 : n ≤ 700 then
      if h_8_9 : n ≤ 650 then
        if h_8_8 : n ≤ 625 then
          exact exists_of_checkChunk tbl8 601 25 chk8 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl9 626 25 chk9 n (by omega) (by omega)
      else
        if h_10_10 : n ≤ 675 then
          exact exists_of_checkChunk tbl10 651 25 chk10 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl11 676 25 chk11 n (by omega) (by omega)
    else
      if h_12_13 : n ≤ 750 then
        if h_12_12 : n ≤ 725 then
          exact exists_of_checkChunk tbl12 701 25 chk12 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl13 726 25 chk13 n (by omega) (by omega)
      else
        if h_14_14 : n ≤ 775 then
          exact exists_of_checkChunk tbl14 751 25 chk14 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl15 776 25 chk15 n (by omega) (by omega)
