import OMAReductions.R_oeis_a234308_R1_H1_R1_H2_R1_H2_R1

-- Proof oeis-a234308.R1.H1.R1.H2.R1.H2.R1.H1:
-- Every n ∈ (340, 680] has an explicit k ≤ n/2 with m = φ(k^2)*φ(n-k)-1 Sophie Germain
-- (m and 2m+1 prime), certified via sorted factorizations for φ and 168 Lucas
-- primality certificates (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_oeis_a234308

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

private def phiList : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: r => (p - 1) * p ^ (e - 1) * phiList r

private def okFact (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: r => decide (lo < p ∧ 0 < e) && isPrimeSmall p && okFact p r

private lemma coprime_prodList {q : ℕ} (hq : q.Prime) :
    ∀ (lo : ℕ) (fs : List (ℕ × ℕ)), q ≤ lo → okFact lo fs = true → Nat.Coprime q (prodList fs)
  | _, [], _, _ => Nat.coprime_one_right q
  | lo, (p, e) :: r, hqlo, hok => by
    simp only [okFact, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hlt, _⟩, hpb⟩, hr⟩ := hok
    have hp : p.Prime := (isPrimeSmall_iff (by simp [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq] at hpb; exact hpb.1.2)).mp hpb
    exact Nat.Coprime.mul_right (((Nat.coprime_primes hq hp).mpr (by omega)).pow_right e) (coprime_prodList hq p r (by omega) hr)

private lemma phiList_eq :
    ∀ (lo : ℕ) (fs : List (ℕ × ℕ)), okFact lo fs = true → Nat.totient (prodList fs) = phiList fs
  | _, [], _ => by simp [prodList, phiList]
  | lo, (p, e) :: r, hok => by
    simp only [okFact, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨_, he⟩, hpb⟩, hr⟩ := hok
    have hp : p.Prime := (isPrimeSmall_iff (by simp [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq] at hpb; exact hpb.1.2)).mp hpb
    have hcop : Nat.Coprime (p ^ e) (prodList r) := (coprime_prodList hp p r (le_refl p) hr).pow_left e
    simp only [prodList, phiList]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp he, phiList_eq p r hr, mul_comm (p ^ (e - 1)) (p - 1)]

private lemma lucas_prime (p a : ℕ) (fs : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hp_lt : p < 2 ^ 24)
    (hprod : prodList fs = p - 1)
    (hf1 : powMod p 24 a (p - 1) = 1)
    (hqs : ∀ pe ∈ fs, pe.1.Prime ∧ powMod p 24 a ((p - 1) / pe.1) ≠ 1) : p.Prime := by
  have h1_lt : 1 < p := by omega
  have hne : NeZero p := ⟨by omega⟩
  have hpow_eq : ∀ k : ℕ, k ≤ p - 1 → powMod p 24 a k = a ^ k % p := fun k hk =>
    powMod_eq p 24 a k (by omega)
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

private lemma pr_10079 : Nat.Prime 10079 := by
  refine lucas_prime 10079 11 [(2,1), (5039,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5039 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10559 : Nat.Prime 10559 := by
  refine lucas_prime 10559 23 [(2,1), (5279,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5279 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10691 : Nat.Prime 10691 := by
  refine lucas_prime 10691 2 [(2,1), (5,1), (1069,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1069 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_10799 : Nat.Prime 10799 := by
  refine lucas_prime 10799 19 [(2,1), (5399,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5399 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11279 : Nat.Prime 11279 := by
  refine lucas_prime 11279 7 [(2,1), (5639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5639 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11519 : Nat.Prime 11519 := by
  refine lucas_prime 11519 7 [(2,1), (13,1), (443,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 443 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11549 : Nat.Prime 11549 := by
  refine lucas_prime 11549 2 [(2,2), (2887,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2887 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11801 : Nat.Prime 11801 := by
  refine lucas_prime 11801 3 [(2,3), (5,2), (59,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 59 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_11807 : Nat.Prime 11807 := by
  refine lucas_prime 11807 5 [(2,1), (5903,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5903 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12119 : Nat.Prime 12119 := by
  refine lucas_prime 12119 7 [(2,1), (73,1), (83,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12203 : Nat.Prime 12203 := by
  refine lucas_prime 12203 2 [(2,1), (6101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6101 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12527 : Nat.Prime 12527 := by
  refine lucas_prime 12527 5 [(2,1), (6263,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6263 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12671 : Nat.Prime 12671 := by
  refine lucas_prime 12671 14 [(2,1), (5,1), (7,1), (181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 181 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12923 : Nat.Prime 12923 := by
  refine lucas_prime 12923 2 [(2,1), (7,1), (13,1), (71,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_12959 : Nat.Prime 12959 := by
  refine lucas_prime 12959 7 [(2,1), (11,1), (19,1), (31,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13103 : Nat.Prime 13103 := by
  refine lucas_prime 13103 5 [(2,1), (6551,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6551 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13229 : Nat.Prime 13229 := by
  refine lucas_prime 13229 2 [(2,2), (3307,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3307 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_13757 : Nat.Prime 13757 := by
  refine lucas_prime 13757 2 [(2,2), (19,1), (181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 181 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14207 : Nat.Prime 14207 := by
  refine lucas_prime 14207 5 [(2,1), (7103,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7103 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_14783 : Nat.Prime 14783 := by
  refine lucas_prime 14783 5 [(2,1), (19,1), (389,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 389 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15647 : Nat.Prime 15647 := by
  refine lucas_prime 15647 5 [(2,1), (7823,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7823 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_15667 : Nat.Prime 15667 := by
  refine lucas_prime 15667 2 [(2,1), (3,1), (7,1), (373,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 373 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_17159 : Nat.Prime 17159 := by
  refine lucas_prime 17159 7 [(2,1), (23,1), (373,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 373 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19319 : Nat.Prime 19319 := by
  refine lucas_prime 19319 11 [(2,1), (13,1), (743,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 743 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19583 : Nat.Prime 19583 := by
  refine lucas_prime 19583 5 [(2,1), (9791,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 9791 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_19991 : Nat.Prime 19991 := by
  refine lucas_prime 19991 11 [(2,1), (5,1), (1999,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1999 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20063 : Nat.Prime 20063 := by
  refine lucas_prime 20063 5 [(2,1), (7,1), (1433,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1433 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_20879 : Nat.Prime 20879 := by
  refine lucas_prime 20879 11 [(2,1), (11,1), (13,1), (73,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_21383 : Nat.Prime 21383 := by
  refine lucas_prime 21383 5 [(2,1), (10691,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_10691, by decide⟩
private lemma pr_21599 : Nat.Prime 21599 := by
  refine lucas_prime 21599 7 [(2,1), (10799,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_10799, by decide⟩
private lemma pr_22079 : Nat.Prime 22079 := by
  refine lucas_prime 22079 7 [(2,1), (7,1), (19,1), (83,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_22271 : Nat.Prime 22271 := by
  refine lucas_prime 22271 7 [(2,1), (5,1), (17,1), (131,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_23039 : Nat.Prime 23039 := by
  refine lucas_prime 23039 7 [(2,1), (11519,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_11519, by decide⟩
private lemma pr_23099 : Nat.Prime 23099 := by
  refine lucas_prime 23099 2 [(2,1), (11549,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_11549, by decide⟩
private lemma pr_23603 : Nat.Prime 23603 := by
  refine lucas_prime 23603 2 [(2,1), (11801,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_11801, by decide⟩
private lemma pr_24239 : Nat.Prime 24239 := by
  refine lucas_prime 24239 13 [(2,1), (12119,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12119, by decide⟩
private lemma pr_24407 : Nat.Prime 24407 := by
  refine lucas_prime 24407 5 [(2,1), (12203,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12203, by decide⟩
private lemma pr_25343 : Nat.Prime 25343 := by
  refine lucas_prime 25343 5 [(2,1), (12671,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12671, by decide⟩
private lemma pr_25703 : Nat.Prime 25703 := by
  refine lucas_prime 25703 5 [(2,1), (71,1), (181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 71 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 181 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_25919 : Nat.Prime 25919 := by
  refine lucas_prime 25919 11 [(2,1), (12959,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12959, by decide⟩
private lemma pr_26111 : Nat.Prime 26111 := by
  refine lucas_prime 26111 7 [(2,1), (5,1), (7,1), (373,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 373 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_26459 : Nat.Prime 26459 := by
  refine lucas_prime 26459 2 [(2,1), (13229,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_13229, by decide⟩
private lemma pr_26879 : Nat.Prime 26879 := by
  refine lucas_prime 26879 13 [(2,1), (89,1), (151,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 89 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 151 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_27551 : Nat.Prime 27551 := by
  refine lucas_prime 27551 17 [(2,1), (5,2), (19,1), (29,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_28559 : Nat.Prime 28559 := by
  refine lucas_prime 28559 11 [(2,1), (109,1), (131,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_29567 : Nat.Prime 29567 := by
  refine lucas_prime 29567 5 [(2,1), (14783,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_14783, by decide⟩
private lemma pr_30671 : Nat.Prime 30671 := by
  refine lucas_prime 30671 11 [(2,1), (5,1), (3067,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 3067 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_33119 : Nat.Prime 33119 := by
  refine lucas_prime 33119 7 [(2,1), (29,1), (571,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 571 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_34319 : Nat.Prime 34319 := by
  refine lucas_prime 34319 19 [(2,1), (17159,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_17159, by decide⟩
private lemma pr_35999 : Nat.Prime 35999 := by
  refine lucas_prime 35999 13 [(2,1), (41,1), (439,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 439 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_36191 : Nat.Prime 36191 := by
  refine lucas_prime 36191 7 [(2,1), (5,1), (7,1), (11,1), (47,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_36251 : Nat.Prime 36251 := by
  refine lucas_prime 36251 2 [(2,1), (5,4), (29,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_38303 : Nat.Prime 38303 := by
  refine lucas_prime 38303 5 [(2,1), (11,1), (1741,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1741 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_38639 : Nat.Prime 38639 := by
  refine lucas_prime 38639 29 [(2,1), (19319,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_19319, by decide⟩
private lemma pr_39983 : Nat.Prime 39983 := by
  refine lucas_prime 39983 5 [(2,1), (19991,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_19991, by decide⟩
private lemma pr_40127 : Nat.Prime 40127 := by
  refine lucas_prime 40127 5 [(2,1), (20063,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_20063, by decide⟩
private lemma pr_41759 : Nat.Prime 41759 := by
  refine lucas_prime 41759 7 [(2,1), (20879,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_20879, by decide⟩
private lemma pr_42767 : Nat.Prime 42767 := by
  refine lucas_prime 42767 5 [(2,1), (21383,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_21383, by decide⟩
private lemma pr_44159 : Nat.Prime 44159 := by
  refine lucas_prime 44159 11 [(2,1), (22079,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_22079, by decide⟩
private lemma pr_44543 : Nat.Prime 44543 := by
  refine lucas_prime 44543 5 [(2,1), (22271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_22271, by decide⟩
private lemma pr_44879 : Nat.Prime 44879 := by
  refine lucas_prime 44879 7 [(2,1), (19,1), (1181,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1181 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_46199 : Nat.Prime 46199 := by
  refine lucas_prime 46199 17 [(2,1), (23099,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_23099, by decide⟩
private lemma pr_47207 : Nat.Prime 47207 := by
  refine lucas_prime 47207 5 [(2,1), (23603,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_23603, by decide⟩
private lemma pr_48221 : Nat.Prime 48221 := by
  refine lucas_prime 48221 2 [(2,2), (5,1), (2411,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2411 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_49919 : Nat.Prime 49919 := by
  refine lucas_prime 49919 7 [(2,1), (11,1), (2269,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2269 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_51407 : Nat.Prime 51407 := by
  refine lucas_prime 51407 5 [(2,1), (25703,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_25703, by decide⟩
private lemma pr_51839 : Nat.Prime 51839 := by
  refine lucas_prime 51839 7 [(2,1), (25919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_25919, by decide⟩
private lemma pr_52223 : Nat.Prime 52223 := by
  refine lucas_prime 52223 5 [(2,1), (26111,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_26111, by decide⟩
private lemma pr_52919 : Nat.Prime 52919 := by
  refine lucas_prime 52919 11 [(2,1), (26459,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_26459, by decide⟩
private lemma pr_53759 : Nat.Prime 53759 := by
  refine lucas_prime 53759 17 [(2,1), (26879,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_26879, by decide⟩
private lemma pr_55103 : Nat.Prime 55103 := by
  refine lucas_prime 55103 5 [(2,1), (27551,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_27551, by decide⟩
private lemma pr_55439 : Nat.Prime 55439 := by
  refine lucas_prime 55439 13 [(2,1), (53,1), (523,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 523 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_57119 : Nat.Prime 57119 := by
  refine lucas_prime 57119 19 [(2,1), (28559,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_28559, by decide⟩
private lemma pr_59021 : Nat.Prime 59021 := by
  refine lucas_prime 59021 2 [(2,2), (5,1), (13,1), (227,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 227 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_59399 : Nat.Prime 59399 := by
  refine lucas_prime 59399 7 [(2,1), (17,1), (1747,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1747 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_60719 : Nat.Prime 60719 := by
  refine lucas_prime 60719 7 [(2,1), (7,1), (4337,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4337 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_61343 : Nat.Prime 61343 := by
  refine lucas_prime 61343 5 [(2,1), (30671,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_30671, by decide⟩
private lemma pr_63743 : Nat.Prime 63743 := by
  refine lucas_prime 63743 5 [(2,1), (7,1), (29,1), (157,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 157 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_66239 : Nat.Prime 66239 := by
  refine lucas_prime 66239 17 [(2,1), (33119,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_33119, by decide⟩
private lemma pr_66791 : Nat.Prime 66791 := by
  refine lucas_prime 66791 7 [(2,1), (5,1), (6679,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6679 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_68543 : Nat.Prime 68543 := by
  refine lucas_prime 68543 5 [(2,1), (43,1), (797,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 797 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_68639 : Nat.Prime 68639 := by
  refine lucas_prime 68639 7 [(2,1), (34319,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_34319, by decide⟩
private lemma pr_69119 : Nat.Prime 69119 := by
  refine lucas_prime 69119 13 [(2,1), (7,1), (4937,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 4937 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_71999 : Nat.Prime 71999 := by
  refine lucas_prime 71999 7 [(2,1), (35999,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_35999, by decide⟩
private lemma pr_72383 : Nat.Prime 72383 := by
  refine lucas_prime 72383 5 [(2,1), (36191,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_36191, by decide⟩
private lemma pr_72503 : Nat.Prime 72503 := by
  refine lucas_prime 72503 5 [(2,1), (36251,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_36251, by decide⟩
private lemma pr_76031 : Nat.Prime 76031 := by
  refine lucas_prime 76031 7 [(2,1), (5,1), (7603,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7603 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_76607 : Nat.Prime 76607 := by
  refine lucas_prime 76607 5 [(2,1), (38303,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_38303, by decide⟩
private lemma pr_77279 : Nat.Prime 77279 := by
  refine lucas_prime 77279 11 [(2,1), (38639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_38639, by decide⟩
private lemma pr_78311 : Nat.Prime 78311 := by
  refine lucas_prime 78311 14 [(2,1), (5,1), (41,1), (191,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 41 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 191 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_78623 : Nat.Prime 78623 := by
  refine lucas_prime 78623 5 [(2,1), (19,1), (2069,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2069 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_81839 : Nat.Prime 81839 := by
  refine lucas_prime 81839 7 [(2,1), (17,1), (29,1), (83,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 17 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 29 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 83 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_86111 : Nat.Prime 86111 := by
  refine lucas_prime 86111 11 [(2,1), (5,1), (79,1), (109,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_88919 : Nat.Prime 88919 := by
  refine lucas_prime 88919 23 [(2,1), (23,1), (1933,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 23 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1933 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_89087 : Nat.Prime 89087 := by
  refine lucas_prime 89087 5 [(2,1), (44543,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_44543, by decide⟩
private lemma pr_89759 : Nat.Prime 89759 := by
  refine lucas_prime 89759 13 [(2,1), (44879,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_44879, by decide⟩
private lemma pr_91079 : Nat.Prime 91079 := by
  refine lucas_prime 91079 7 [(2,1), (13,1), (31,1), (113,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 113 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_92399 : Nat.Prime 92399 := by
  refine lucas_prime 92399 13 [(2,1), (46199,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_46199, by decide⟩
private lemma pr_96443 : Nat.Prime 96443 := by
  refine lucas_prime 96443 2 [(2,1), (48221,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_48221, by decide⟩
private lemma pr_99839 : Nat.Prime 99839 := by
  refine lucas_prime 99839 11 [(2,1), (49919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_49919, by decide⟩
private lemma pr_100799 : Nat.Prime 100799 := by
  refine lucas_prime 100799 17 [(2,1), (101,1), (499,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 499 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_106019 : Nat.Prime 106019 := by
  refine lucas_prime 106019 2 [(2,1), (11,1), (61,1), (79,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_106703 : Nat.Prime 106703 := by
  refine lucas_prime 106703 7 [(2,1), (31,1), (1721,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 31 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1721 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_108863 : Nat.Prime 108863 := by
  refine lucas_prime 108863 5 [(2,1), (13,1), (53,1), (79,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 53 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_110879 : Nat.Prime 110879 := by
  refine lucas_prime 110879 13 [(2,1), (55439,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_55439, by decide⟩
private lemma pr_117503 : Nat.Prime 117503 := by
  refine lucas_prime 117503 5 [(2,1), (7,2), (11,1), (109,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 109 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_118043 : Nat.Prime 118043 := by
  refine lucas_prime 118043 2 [(2,1), (59021,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_59021, by decide⟩
private lemma pr_118799 : Nat.Prime 118799 := by
  refine lucas_prime 118799 7 [(2,1), (59399,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_59399, by decide⟩
private lemma pr_121439 : Nat.Prime 121439 := by
  refine lucas_prime 121439 13 [(2,1), (60719,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_60719, by decide⟩
private lemma pr_122471 : Nat.Prime 122471 := by
  refine lucas_prime 122471 13 [(2,1), (5,1), (37,1), (331,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 37 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 331 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_127487 : Nat.Prime 127487 := by
  refine lucas_prime 127487 5 [(2,1), (63743,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_63743, by decide⟩
private lemma pr_133583 : Nat.Prime 133583 := by
  refine lucas_prime 133583 5 [(2,1), (66791,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_66791, by decide⟩
private lemma pr_137087 : Nat.Prime 137087 := by
  refine lucas_prime 137087 5 [(2,1), (68543,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_68543, by decide⟩
private lemma pr_137279 : Nat.Prime 137279 := by
  refine lucas_prime 137279 7 [(2,1), (68639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_68639, by decide⟩
private lemma pr_138239 : Nat.Prime 138239 := by
  refine lucas_prime 138239 17 [(2,1), (69119,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_69119, by decide⟩
private lemma pr_143999 : Nat.Prime 143999 := by
  refine lucas_prime 143999 7 [(2,1), (71999,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_71999, by decide⟩
private lemma pr_145007 : Nat.Prime 145007 := by
  refine lucas_prime 145007 5 [(2,1), (72503,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_72503, by decide⟩
private lemma pr_152063 : Nat.Prime 152063 := by
  refine lucas_prime 152063 5 [(2,1), (76031,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_76031, by decide⟩
private lemma pr_152879 : Nat.Prime 152879 := by
  refine lucas_prime 152879 11 [(2,1), (11,1), (6949,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 11 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6949 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_156623 : Nat.Prime 156623 := by
  refine lucas_prime 156623 5 [(2,1), (78311,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_78311, by decide⟩
private lemma pr_156671 : Nat.Prime 156671 := by
  refine lucas_prime 156671 7 [(2,1), (5,1), (15667,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_15667, by decide⟩
private lemma pr_157247 : Nat.Prime 157247 := by
  refine lucas_prime 157247 5 [(2,1), (78623,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_78623, by decide⟩
private lemma pr_159839 : Nat.Prime 159839 := by
  refine lucas_prime 159839 7 [(2,1), (7,3), (233,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 233 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_163679 : Nat.Prime 163679 := by
  refine lucas_prime 163679 17 [(2,1), (81839,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_81839, by decide⟩
private lemma pr_165311 : Nat.Prime 165311 := by
  refine lucas_prime 165311 19 [(2,1), (5,1), (61,1), (271,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 61 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 271 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_172223 : Nat.Prime 172223 := by
  refine lucas_prime 172223 5 [(2,1), (86111,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_86111, by decide⟩
private lemma pr_177839 : Nat.Prime 177839 := by
  refine lucas_prime 177839 7 [(2,1), (88919,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_88919, by decide⟩
private lemma pr_179519 : Nat.Prime 179519 := by
  refine lucas_prime 179519 7 [(2,1), (89759,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_89759, by decide⟩
private lemma pr_182159 : Nat.Prime 182159 := by
  refine lucas_prime 182159 19 [(2,1), (91079,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_91079, by decide⟩
private lemma pr_184703 : Nat.Prime 184703 := by
  refine lucas_prime 184703 5 [(2,1), (7,1), (79,1), (167,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 79 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 167 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_192887 : Nat.Prime 192887 := by
  refine lucas_prime 192887 5 [(2,1), (96443,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_96443, by decide⟩
private lemma pr_199679 : Nat.Prime 199679 := by
  refine lucas_prime 199679 7 [(2,1), (99839,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_99839, by decide⟩
private lemma pr_201599 : Nat.Prime 201599 := by
  refine lucas_prime 201599 13 [(2,1), (100799,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_100799, by decide⟩
private lemma pr_212039 : Nat.Prime 212039 := by
  refine lucas_prime 212039 7 [(2,1), (106019,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_106019, by decide⟩
private lemma pr_213407 : Nat.Prime 213407 := by
  refine lucas_prime 213407 5 [(2,1), (106703,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_106703, by decide⟩
private lemma pr_217727 : Nat.Prime 217727 := by
  refine lucas_prime 217727 5 [(2,1), (108863,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_108863, by decide⟩
private lemma pr_231839 : Nat.Prime 231839 := by
  refine lucas_prime 231839 11 [(2,1), (19,1), (6101,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 6101 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_235007 : Nat.Prime 235007 := by
  refine lucas_prime 235007 5 [(2,1), (117503,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_117503, by decide⟩
private lemma pr_244943 : Nat.Prime 244943 := by
  refine lucas_prime 244943 5 [(2,1), (122471,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_122471, by decide⟩
private lemma pr_248639 : Nat.Prime 248639 := by
  refine lucas_prime 248639 17 [(2,1), (13,1), (73,1), (131,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 131 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_253343 : Nat.Prime 253343 := by
  refine lucas_prime 253343 5 [(2,1), (197,1), (643,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 197 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 643 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_255023 : Nat.Prime 255023 := by
  refine lucas_prime 255023 5 [(2,1), (47,1), (2713,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 47 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 2713 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_267167 : Nat.Prime 267167 := by
  refine lucas_prime 267167 5 [(2,1), (133583,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_133583, by decide⟩
private lemma pr_305759 : Nat.Prime 305759 := by
  refine lucas_prime 305759 11 [(2,1), (152879,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_152879, by decide⟩
private lemma pr_313343 : Nat.Prime 313343 := by
  refine lucas_prime 313343 5 [(2,1), (156671,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_156671, by decide⟩
private lemma pr_315743 : Nat.Prime 315743 := by
  refine lucas_prime 315743 5 [(2,1), (7,1), (19,1), (1187,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 1187 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_319679 : Nat.Prime 319679 := by
  refine lucas_prime 319679 17 [(2,1), (159839,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_159839, by decide⟩
private lemma pr_330623 : Nat.Prime 330623 := by
  refine lucas_prime 330623 5 [(2,1), (165311,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_165311, by decide⟩
private lemma pr_335999 : Nat.Prime 335999 := by
  refine lucas_prime 335999 11 [(2,1), (13,1), (12923,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_12923, by decide⟩
private lemma pr_346751 : Nat.Prime 346751 := by
  refine lucas_prime 346751 11 [(2,1), (5,3), (19,1), (73,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 19 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 73 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_355679 : Nat.Prime 355679 := by
  refine lucas_prime 355679 7 [(2,1), (177839,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_177839, by decide⟩
private lemma pr_369407 : Nat.Prime 369407 := by
  refine lucas_prime 369407 5 [(2,1), (184703,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_184703, by decide⟩
private lemma pr_391679 : Nat.Prime 391679 := by
  refine lucas_prime 391679 7 [(2,1), (7,1), (101,1), (277,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 101 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 277 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_463679 : Nat.Prime 463679 := by
  refine lucas_prime 463679 13 [(2,1), (231839,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_231839, by decide⟩
private lemma pr_497279 : Nat.Prime 497279 := by
  refine lucas_prime 497279 17 [(2,1), (248639,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_248639, by decide⟩
private lemma pr_506687 : Nat.Prime 506687 := by
  refine lucas_prime 506687 5 [(2,1), (253343,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_253343, by decide⟩
private lemma pr_510047 : Nat.Prime 510047 := by
  refine lucas_prime 510047 5 [(2,1), (255023,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_255023, by decide⟩
private lemma pr_626687 : Nat.Prime 626687 := by
  refine lucas_prime 626687 5 [(2,1), (313343,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_313343, by decide⟩
private lemma pr_631487 : Nat.Prime 631487 := by
  refine lucas_prime 631487 5 [(2,1), (315743,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_315743, by decide⟩
private lemma pr_671999 : Nat.Prime 671999 := by
  refine lucas_prime 671999 11 [(2,1), (335999,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_335999, by decide⟩
private lemma pr_693503 : Nat.Prime 693503 := by
  refine lucas_prime 693503 5 [(2,1), (346751,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_346751, by decide⟩
private lemma pr_783359 : Nat.Prime 783359 := by
  refine lucas_prime 783359 11 [(2,1), (391679,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_391679, by decide⟩
private lemma pr_1183103 : Nat.Prime 1183103 := by
  refine lucas_prime 1183103 5 [(2,1), (43,1), (13757,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_13757, by decide⟩
private lemma pr_1574231 : Nat.Prime 1574231 := by
  refine lucas_prime 1574231 14 [(2,1), (5,1), (7,1), (43,1), (523,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 5 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 7 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 43 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 523 ≤ 10000)).mp (by decide), by decide⟩
private lemma pr_2366207 : Nat.Prime 2366207 := by
  refine lucas_prime 2366207 5 [(2,1), (1183103,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1183103, by decide⟩
private lemma pr_3069119 : Nat.Prime 3069119 := by
  refine lucas_prime 3069119 7 [(2,1), (13,1), (118043,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨(isPrimeSmall_iff (by decide : 13 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_118043, by decide⟩
private lemma pr_3148463 : Nat.Prime 3148463 := by
  refine lucas_prime 3148463 5 [(2,1), (1574231,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_1574231, by decide⟩
private lemma pr_6138239 : Nat.Prime 6138239 := by
  refine lucas_prime 6138239 7 [(2,1), (3069119,1)] (by omega) (by norm_num) (by decide) (by decide) ?_
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨(isPrimeSmall_iff (by decide : 2 ≤ 10000)).mp (by decide), by decide⟩
  · exact ⟨pr_3069119, by decide⟩

private def certPrimes0 : List ℕ := [10079, 10559, 10691, 10799, 11279, 11519, 11549, 11801, 11807, 12119, 12203, 12527, 12671, 12923, 12959, 13103, 13229, 13757, 14207, 14783, 15647, 15667, 17159, 19319, 19583, 19991, 20063, 20879, 21383, 21599, 22079, 22271, 23039, 23099, 23603, 24239, 24407, 25343, 25703, 25919, 26111, 26459]
private lemma prime_of_mem_cert0 {q : ℕ} (hq : q ∈ certPrimes0) : q.Prime := by
  simp only [certPrimes0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_10079
  · exact pr_10559
  · exact pr_10691
  · exact pr_10799
  · exact pr_11279
  · exact pr_11519
  · exact pr_11549
  · exact pr_11801
  · exact pr_11807
  · exact pr_12119
  · exact pr_12203
  · exact pr_12527
  · exact pr_12671
  · exact pr_12923
  · exact pr_12959
  · exact pr_13103
  · exact pr_13229
  · exact pr_13757
  · exact pr_14207
  · exact pr_14783
  · exact pr_15647
  · exact pr_15667
  · exact pr_17159
  · exact pr_19319
  · exact pr_19583
  · exact pr_19991
  · exact pr_20063
  · exact pr_20879
  · exact pr_21383
  · exact pr_21599
  · exact pr_22079
  · exact pr_22271
  · exact pr_23039
  · exact pr_23099
  · exact pr_23603
  · exact pr_24239
  · exact pr_24407
  · exact pr_25343
  · exact pr_25703
  · exact pr_25919
  · exact pr_26111
  · exact pr_26459
private def certPrimes1 : List ℕ := [26879, 27551, 28559, 29567, 30671, 33119, 34319, 35999, 36191, 36251, 38303, 38639, 39983, 40127, 41759, 42767, 44159, 44543, 44879, 46199, 47207, 48221, 49919, 51407, 51839, 52223, 52919, 53759, 55103, 55439, 57119, 59021, 59399, 60719, 61343, 63743, 66239, 66791, 68543, 68639, 69119, 71999]
private lemma prime_of_mem_cert1 {q : ℕ} (hq : q ∈ certPrimes1) : q.Prime := by
  simp only [certPrimes1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_26879
  · exact pr_27551
  · exact pr_28559
  · exact pr_29567
  · exact pr_30671
  · exact pr_33119
  · exact pr_34319
  · exact pr_35999
  · exact pr_36191
  · exact pr_36251
  · exact pr_38303
  · exact pr_38639
  · exact pr_39983
  · exact pr_40127
  · exact pr_41759
  · exact pr_42767
  · exact pr_44159
  · exact pr_44543
  · exact pr_44879
  · exact pr_46199
  · exact pr_47207
  · exact pr_48221
  · exact pr_49919
  · exact pr_51407
  · exact pr_51839
  · exact pr_52223
  · exact pr_52919
  · exact pr_53759
  · exact pr_55103
  · exact pr_55439
  · exact pr_57119
  · exact pr_59021
  · exact pr_59399
  · exact pr_60719
  · exact pr_61343
  · exact pr_63743
  · exact pr_66239
  · exact pr_66791
  · exact pr_68543
  · exact pr_68639
  · exact pr_69119
  · exact pr_71999
private def certPrimes2 : List ℕ := [72383, 72503, 76031, 76607, 77279, 78311, 78623, 81839, 86111, 88919, 89087, 89759, 91079, 92399, 96443, 99839, 100799, 106019, 106703, 108863, 110879, 117503, 118043, 118799, 121439, 122471, 127487, 133583, 137087, 137279, 138239, 143999, 145007, 152063, 152879, 156623, 156671, 157247, 159839, 163679, 165311, 172223]
private lemma prime_of_mem_cert2 {q : ℕ} (hq : q ∈ certPrimes2) : q.Prime := by
  simp only [certPrimes2, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_72383
  · exact pr_72503
  · exact pr_76031
  · exact pr_76607
  · exact pr_77279
  · exact pr_78311
  · exact pr_78623
  · exact pr_81839
  · exact pr_86111
  · exact pr_88919
  · exact pr_89087
  · exact pr_89759
  · exact pr_91079
  · exact pr_92399
  · exact pr_96443
  · exact pr_99839
  · exact pr_100799
  · exact pr_106019
  · exact pr_106703
  · exact pr_108863
  · exact pr_110879
  · exact pr_117503
  · exact pr_118043
  · exact pr_118799
  · exact pr_121439
  · exact pr_122471
  · exact pr_127487
  · exact pr_133583
  · exact pr_137087
  · exact pr_137279
  · exact pr_138239
  · exact pr_143999
  · exact pr_145007
  · exact pr_152063
  · exact pr_152879
  · exact pr_156623
  · exact pr_156671
  · exact pr_157247
  · exact pr_159839
  · exact pr_163679
  · exact pr_165311
  · exact pr_172223
private def certPrimes3 : List ℕ := [177839, 179519, 182159, 184703, 192887, 199679, 201599, 212039, 213407, 217727, 231839, 235007, 244943, 248639, 253343, 255023, 267167, 305759, 313343, 315743, 319679, 330623, 335999, 346751, 355679, 369407, 391679, 463679, 497279, 506687, 510047, 626687, 631487, 671999, 693503, 783359, 1183103, 1574231, 2366207, 3069119, 3148463, 6138239]
private lemma prime_of_mem_cert3 {q : ℕ} (hq : q ∈ certPrimes3) : q.Prime := by
  simp only [certPrimes3, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_177839
  · exact pr_179519
  · exact pr_182159
  · exact pr_184703
  · exact pr_192887
  · exact pr_199679
  · exact pr_201599
  · exact pr_212039
  · exact pr_213407
  · exact pr_217727
  · exact pr_231839
  · exact pr_235007
  · exact pr_244943
  · exact pr_248639
  · exact pr_253343
  · exact pr_255023
  · exact pr_267167
  · exact pr_305759
  · exact pr_313343
  · exact pr_315743
  · exact pr_319679
  · exact pr_330623
  · exact pr_335999
  · exact pr_346751
  · exact pr_355679
  · exact pr_369407
  · exact pr_391679
  · exact pr_463679
  · exact pr_497279
  · exact pr_506687
  · exact pr_510047
  · exact pr_626687
  · exact pr_631487
  · exact pr_671999
  · exact pr_693503
  · exact pr_783359
  · exact pr_1183103
  · exact pr_1574231
  · exact pr_2366207
  · exact pr_3069119
  · exact pr_3148463
  · exact pr_6138239
private def certPrimes : List ℕ := certPrimes0 ++ certPrimes1 ++ certPrimes2 ++ certPrimes3
private lemma prime_of_mem_certPrimes {q : ℕ} (hq : q ∈ certPrimes) : q.Prime := by
  simp only [certPrimes, List.mem_append] at hq
  rcases hq with ((h | h) | h) | h
  · exact prime_of_mem_cert0 h
  · exact prime_of_mem_cert1 h
  · exact prime_of_mem_cert2 h
  · exact prime_of_mem_cert3 h

private def isCertPrimeB (q : ℕ) : Bool :=
  if q ≤ 10000 then isPrimeSmall q else decide (q ∈ certPrimes)

private lemma prime_of_isCertPrimeB {q : ℕ} (hq : isCertPrimeB q = true) : q.Prime := by
  unfold isCertPrimeB at hq
  split_ifs at hq with h
  · exact (isPrimeSmall_iff h).mp hq
  · exact prime_of_mem_certPrimes (of_decide_eq_true hq)
private def checkEntry (n k m : ℕ) (fk fnk : List (ℕ × ℕ)) : Bool :=
  decide (0 < k ∧ 2 * k ≤ n ∧ prodList fk = k ∧ prodList fnk = n - k ∧
    k * phiList fk * phiList fnk = m + 1) &&
  okFact 0 fk && okFact 0 fnk && isCertPrimeB m && isCertPrimeB (2 * m + 1)

private def checkChunk : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, k, m, fk, fnk) :: rest, lo, c + 1 =>
    decide (n = lo) && checkEntry n k m fk fnk && checkChunk rest (lo + 1) c
  | _, _, _ => false

private def sqList (fs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  fs.map (fun pe => (pe.1, 2 * pe.2))

private lemma okFact_sqList : ∀ (lo : ℕ) (fs : List (ℕ × ℕ)), okFact lo fs = true → okFact lo (sqList fs) = true
  | _, [], _ => rfl
  | lo, (p, e) :: r, hok => by
    simp only [sqList, List.map_cons, okFact, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    exact ⟨⟨⟨hok.1.1.1, by omega⟩, hok.1.2⟩, okFact_sqList p r hok.2⟩

private lemma prodList_sqList : ∀ (fs : List (ℕ × ℕ)), prodList (sqList fs) = (prodList fs) ^ 2
  | [] => by simp [sqList, prodList]
  | (p, e) :: r => by
    change p ^ (2 * e) * prodList (sqList r) = (p ^ e * prodList r) ^ 2
    rw [prodList_sqList r]
    ring

private lemma phiList_sqList : ∀ (lo : ℕ) (fs : List (ℕ × ℕ)), okFact lo fs = true → phiList (sqList fs) = prodList fs * phiList fs
  | _, [], _ => by simp [sqList, prodList, phiList]
  | lo, (p, e) :: r, hok => by
    simp only [okFact, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨_, he⟩, _⟩, hr⟩ := hok
    change (p - 1) * p ^ (2 * e - 1) * phiList (sqList r) = p ^ e * prodList r * ((p - 1) * p ^ (e - 1) * phiList r)
    rw [phiList_sqList p r hr]
    have hpow : p ^ (2 * e - 1) = p ^ e * p ^ (e - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring

private lemma hphik2_of_fact (k : ℕ) (fk : List (ℕ × ℕ)) (hpk : prodList fk = k) (hokk : okFact 0 fk = true) :
    Nat.totient (k ^ 2) = k * Nat.totient k := by
  rw [← hpk, ← prodList_sqList, phiList_eq 0 (sqList fk) (okFact_sqList 0 fk hokk),
      phiList_sqList 0 fk hokk, phiList_eq 0 fk hokk]

private lemma exists_of_checkChunk (l : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len) :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1) := by
  induction l generalizing lo len with
  | nil => cases len with | zero => omega | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨n', k, m, fk, fnk⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq]; unfold checkEntry at hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨⟨hk0, h2k, hpk, hpnk, hm_eq⟩, hokk⟩, hoknk⟩, hmp⟩, h2mp⟩ := hw
        have hphik : Nat.totient k = phiList fk := by rw [← hpk]; exact phiList_eq 0 fk hokk
        have hphink : Nat.totient (n' - k) = phiList fnk := by rw [← hpnk]; exact phiList_eq 0 fnk hoknk
        have hphik2 : Nat.totient (k ^ 2) = k * Nat.totient k := hphik2_of_fact k fk hpk hokk
        have hm_val : Nat.totient (k ^ 2) * Nat.totient (n' - k) - 1 = m := by
          rw [hphik2, hphik, hphink, hm_eq]; omega
        exact ⟨k, hk0, h2k, by rw [hm_val]; exact ⟨prime_of_isCertPrimeB hmp, prime_of_isCertPrimeB h2mp⟩⟩
      · exact ih (n' + 1) c hrest (by omega) (by omega)

private def tbl0 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(341,68,313343,[(2,2), (17,1)],[(3,1), (7,1), (13,1)]), (342,15,25919,[(3,1), (5,1)],[(3,1), (109,1)]), (343,18,25919,[(2,1), (3,2)],[(5,2), (13,1)]), (344,1,293,[],[(7,3)]), (345,4,2399,[(2,2)],[(11,1), (31,1)]), (346,20,25919,[(2,2), (5,1)],[(2,1), (163,1)]), (347,4,2351,[(2,2)],[(7,3)]), (348,15,25919,[(3,1), (5,1)],[(3,2), (37,1)]), (349,3,1031,[(3,1)],[(2,1), (173,1)]), (350,52,184703,[(2,2), (13,1)],[(2,1), (149,1)]), (351,15,11519,[(3,1), (5,1)],[(2,4), (3,1), (7,1)]), (352,2,239,[(2,1)],[(2,1), (5,2), (7,1)]), (353,2,431,[(2,1)],[(3,3), (13,1)]), (354,15,26879,[(3,1), (5,1)],[(3,1), (113,1)]), (355,5,2399,[(5,1)],[(2,1), (5,2), (7,1)]), (356,6,1439,[(2,1), (3,1)],[(2,1), (5,2), (7,1)]), (357,7,5039,[(7,1)],[(2,1), (5,2), (7,1)]), (358,1,191,[],[(3,1), (7,1), (17,1)]), (359,14,14783,[(2,1), (7,1)],[(3,1), (5,1), (23,1)]), (360,7,14783,[(7,1)],[(353,1)]), (361,6,3359,[(2,1), (3,1)],[(5,1), (71,1)]), (362,2,191,[(2,1)],[(2,3), (3,2), (5,1)]), (363,1,179,[],[(2,1), (181,1)]), (364,2,359,[(2,1)],[(2,1), (181,1)]), (365,16,44543,[(2,4)],[(349,1)]), (366,4,1439,[(2,2)],[(2,1), (181,1)]), (367,19,38303,[(19,1)],[(2,2), (3,1), (29,1)]), (368,2,239,[(2,1)],[(2,1), (3,1), (61,1)]), (369,3,719,[(3,1)],[(2,1), (3,1), (61,1)]), (370,1,239,[],[(3,2), (41,1)]), (371,5,2399,[(5,1)],[(2,1), (3,1), (61,1)]), (372,3,1439,[(3,1)],[(3,2), (41,1)]), (373,6,4391,[(2,1), (3,1)],[(367,1)]), (374,2,239,[(2,1)],[(2,2), (3,1), (31,1)])]
private def tbl1 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(375,2,743,[(2,1)],[(373,1)]), (376,13,34319,[(13,1)],[(3,1), (11,2)]), (377,5,2399,[(5,1)],[(2,2), (3,1), (31,1)]), (378,6,1439,[(2,1), (3,1)],[(2,2), (3,1), (31,1)]), (379,3,1103,[(3,1)],[(2,3), (47,1)]), (380,26,36191,[(2,1), (13,1)],[(2,1), (3,1), (59,1)]), (381,6,2399,[(2,1), (3,1)],[(3,1), (5,3)]), (382,1,251,[],[(3,1), (127,1)]), (383,4,3023,[(2,2)],[(379,1)]), (384,3,1511,[(3,1)],[(3,1), (127,1)]), (385,23,91079,[(23,1)],[(2,1), (181,1)]), (386,1,239,[],[(5,1), (7,1), (11,1)]), (387,1,191,[],[(2,1), (193,1)]), (388,1,251,[],[(3,2), (43,1)]), (389,1,191,[],[(2,2), (97,1)]), (390,3,1511,[(3,1)],[(3,2), (43,1)]), (391,15,22079,[(3,1), (5,1)],[(2,3), (47,1)]), (392,2,191,[(2,1)],[(2,1), (3,1), (5,1), (13,1)]), (393,6,3023,[(2,1), (3,1)],[(3,2), (43,1)]), (394,9,12959,[(3,2)],[(5,1), (7,1), (11,1)]), (395,22,81839,[(2,1), (11,1)],[(373,1)]), (396,3,1559,[(3,1)],[(3,1), (131,1)]), (397,5,3359,[(5,1)],[(2,3), (7,2)]), (398,2,239,[(2,1)],[(2,2), (3,2), (11,1)]), (399,3,719,[(3,1)],[(2,2), (3,2), (11,1)]), (400,6,2351,[(2,1), (3,1)],[(2,1), (197,1)]), (401,2,431,[(2,1)],[(3,1), (7,1), (19,1)]), (402,4,1583,[(2,2)],[(2,1), (199,1)]), (403,1,131,[],[(2,1), (3,1), (67,1)]), (404,1,359,[],[(13,1), (31,1)]), (405,2,719,[(2,1)],[(13,1), (31,1)]), (406,9,21383,[(3,2)],[(397,1)]), (407,2,431,[(2,1)],[(3,4), (5,1)]), (408,1,359,[],[(11,1), (37,1)])]
private def tbl2 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(409,2,719,[(2,1)],[(11,1), (37,1)]), (410,6,2399,[(2,1), (3,1)],[(2,2), (101,1)]), (411,5,3359,[(5,1)],[(2,1), (7,1), (29,1)]), (412,10,5279,[(2,1), (5,1)],[(2,1), (3,1), (67,1)]), (413,9,10799,[(3,2)],[(2,2), (101,1)]), (414,15,25919,[(3,1), (5,1)],[(3,1), (7,1), (19,1)]), (415,1,131,[],[(2,1), (3,2), (23,1)]), (416,18,21383,[(2,1), (3,2)],[(2,1), (199,1)]), (417,1,191,[],[(2,5), (13,1)]), (418,40,69119,[(2,3), (5,1)],[(2,1), (3,3), (7,1)]), (419,1,179,[],[(2,1), (11,1), (19,1)]), (420,2,359,[(2,1)],[(2,1), (11,1), (19,1)]), (421,24,76031,[(2,3), (3,1)],[(397,1)]), (422,1,419,[],[(421,1)]), (423,36,108863,[(2,2), (3,2)],[(3,2), (43,1)]), (424,2,419,[(2,1)],[(2,1), (211,1)]), (425,4,3359,[(2,2)],[(421,1)]), (426,20,26879,[(2,2), (5,1)],[(2,1), (7,1), (29,1)]), (427,6,5039,[(2,1), (3,1)],[(421,1)]), (428,1,359,[],[(7,1), (61,1)]), (429,2,719,[(2,1)],[(7,1), (61,1)]), (430,1,239,[],[(3,1), (11,1), (13,1)]), (431,12,20063,[(2,2), (3,1)],[(419,1)]), (432,3,1439,[(3,1)],[(3,1), (11,1), (13,1)]), (433,11,23099,[(11,1)],[(2,1), (211,1)]), (434,1,431,[],[(433,1)]), (435,1,179,[],[(2,1), (7,1), (31,1)]), (436,2,359,[(2,1)],[(2,1), (7,1), (31,1)]), (437,17,26111,[(17,1)],[(2,2), (3,1), (5,1), (7,1)]), (438,2,431,[(2,1)],[(2,2), (109,1)]), (439,14,26879,[(2,1), (7,1)],[(5,2), (17,1)]), (440,28,68543,[(2,2), (7,1)],[(2,2), (103,1)]), (441,12,11519,[(2,2), (3,1)],[(3,1), (11,1), (13,1)]), (442,1,251,[],[(3,2), (7,2)])]
private def tbl3 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(443,1,191,[],[(2,1), (13,1), (17,1)]), (444,3,1511,[(3,1)],[(3,2), (7,2)]), (445,8,12671,[(2,3)],[(19,1), (23,1)]), (446,5,5039,[(5,1)],[(3,2), (7,2)]), (447,6,3023,[(2,1), (3,1)],[(3,2), (7,2)]), (448,2,443,[(2,1)],[(2,1), (223,1)]), (449,1,191,[],[(2,6), (7,1)]), (450,15,26879,[(3,1), (5,1)],[(3,1), (5,1), (29,1)]), (451,15,25919,[(3,1), (5,1)],[(2,2), (109,1)]), (452,2,239,[(2,1)],[(2,1), (3,2), (5,2)]), (453,3,719,[(3,1)],[(2,1), (3,2), (5,2)]), (454,3,2399,[(3,1)],[(11,1), (41,1)]), (455,5,2399,[(5,1)],[(2,1), (3,2), (5,2)]), (456,6,1439,[(2,1), (3,1)],[(2,1), (3,2), (5,2)]), (457,4,2399,[(2,2)],[(3,1), (151,1)]), (458,17,68543,[(17,1)],[(3,2), (7,2)]), (459,2,911,[(2,1)],[(457,1)]), (460,46,133583,[(2,1), (23,1)],[(2,1), (3,2), (23,1)]), (461,24,76031,[(2,3), (3,1)],[(19,1), (23,1)]), (462,27,108863,[(3,3)],[(3,1), (5,1), (29,1)]), (463,9,12203,[(3,2)],[(2,1), (227,1)]), (464,2,239,[(2,1)],[(2,1), (3,1), (7,1), (11,1)]), (465,3,719,[(3,1)],[(2,1), (3,1), (7,1), (11,1)]), (466,1,239,[],[(3,1), (5,1), (31,1)]), (467,5,2399,[(5,1)],[(2,1), (3,1), (7,1), (11,1)]), (468,3,1439,[(3,1)],[(3,1), (5,1), (31,1)]), (469,7,5039,[(7,1)],[(2,1), (3,1), (7,1), (11,1)]), (470,34,117503,[(2,1), (17,1)],[(2,2), (109,1)]), (471,8,14783,[(2,3)],[(463,1)]), (472,21,100799,[(3,1), (7,1)],[(11,1), (41,1)]), (473,3,1103,[(3,1)],[(2,1), (5,1), (47,1)]), (474,1,419,[],[(11,1), (43,1)]), (475,14,38639,[(2,1), (7,1)],[(461,1)]), (476,1,359,[],[(5,2), (19,1)])]
private def tbl4 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(477,1,191,[],[(2,2), (7,1), (17,1)]), (478,9,21383,[(3,2)],[(7,1), (67,1)]), (479,6,5039,[(2,1), (3,1)],[(11,1), (43,1)]), (480,18,12959,[(2,1), (3,2)],[(2,1), (3,1), (7,1), (11,1)]), (481,7,6551,[(7,1)],[(2,1), (3,1), (79,1)]), (482,1,431,[],[(13,1), (37,1)]), (483,1,239,[],[(2,1), (241,1)]), (484,11,46199,[(11,1)],[(11,1), (43,1)]), (485,3,1439,[(3,1)],[(2,1), (241,1)]), (486,3,1583,[(3,1)],[(3,1), (7,1), (23,1)]), (487,37,159839,[(37,1)],[(2,1), (3,2), (5,2)]), (488,5,5279,[(5,1)],[(3,1), (7,1), (23,1)]), (489,1,239,[],[(2,3), (61,1)]), (490,19,106703,[(19,1)],[(3,1), (157,1)]), (491,3,1439,[(3,1)],[(2,3), (61,1)]), (492,14,19991,[(2,1), (7,1)],[(2,1), (239,1)]), (493,15,28559,[(3,1), (5,1)],[(2,1), (239,1)]), (494,3,2939,[(3,1)],[(491,1)]), (495,5,3359,[(5,1)],[(2,1), (5,1), (7,2)]), (496,1,239,[],[(3,2), (5,1), (11,1)]), (497,1,239,[],[(2,4), (31,1)]), (498,1,419,[],[(7,1), (71,1)]), (499,3,1439,[(3,1)],[(2,4), (31,1)]), (500,9,26459,[(3,2)],[(491,1)]), (501,4,3359,[(2,2)],[(7,1), (71,1)]), (502,21,108863,[(3,1), (7,1)],[(13,1), (37,1)]), (503,6,5039,[(2,1), (3,1)],[(7,1), (71,1)]), (504,9,12959,[(3,2)],[(3,2), (5,1), (11,1)]), (505,3,1499,[(3,1)],[(2,1), (251,1)]), (506,6,2399,[(2,1), (3,1)],[(2,2), (5,3)]), (507,12,11519,[(2,2), (3,1)],[(3,2), (5,1), (11,1)]), (508,3,2399,[(3,1)],[(5,1), (101,1)]), (509,1,251,[],[(2,2), (127,1)]), (510,20,26879,[(2,2), (5,1)],[(2,1), (5,1), (7,2)])]
private def tbl5 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(511,3,1511,[(3,1)],[(2,2), (127,1)]), (512,1,431,[],[(7,1), (73,1)]), (513,5,5039,[(5,1)],[(2,2), (127,1)]), (514,6,3023,[(2,1), (3,1)],[(2,2), (127,1)]), (515,16,63743,[(2,4)],[(499,1)]), (516,13,78311,[(13,1)],[(503,1)]), (517,26,152879,[(2,1), (13,1)],[(491,1)]), (518,11,34319,[(11,1)],[(3,1), (13,2)]), (519,13,34319,[(13,1)],[(2,1), (11,1), (23,1)]), (520,2,431,[(2,1)],[(2,1), (7,1), (37,1)]), (521,1,191,[],[(2,3), (5,1), (13,1)]), (522,3,2063,[(3,1)],[(3,1), (173,1)]), (523,10,12959,[(2,1), (5,1)],[(3,3), (19,1)]), (524,7,19319,[(7,1)],[(11,1), (47,1)]), (525,17,68543,[(17,1)],[(2,2), (127,1)]), (526,1,239,[],[(3,1), (5,2), (7,1)]), (527,3,1559,[(3,1)],[(2,2), (131,1)]), (528,3,1439,[(3,1)],[(3,1), (5,2), (7,1)]), (529,6,6263,[(2,1), (3,1)],[(523,1)]), (530,22,55439,[(2,1), (11,1)],[(2,2), (127,1)]), (531,14,38639,[(2,1), (7,1)],[(11,1), (47,1)]), (532,21,108863,[(3,1), (7,1)],[(7,1), (73,1)]), (533,10,20879,[(2,1), (5,1)],[(523,1)]), (534,2,431,[(2,1)],[(2,2), (7,1), (19,1)]), (535,27,122471,[(3,3)],[(2,2), (127,1)]), (536,9,25919,[(3,2)],[(17,1), (31,1)]), (537,12,11519,[(2,2), (3,1)],[(3,1), (5,2), (7,1)]), (538,3,2543,[(3,1)],[(5,1), (107,1)]), (539,3,1583,[(3,1)],[(2,3), (67,1)]), (540,1,419,[],[(7,2), (11,1)]), (541,5,5279,[(5,1)],[(2,3), (67,1)]), (542,9,25919,[(3,2)],[(13,1), (41,1)]), (543,4,3359,[(2,2)],[(7,2), (11,1)]), (544,1,359,[],[(3,1), (181,1)])]
private def tbl6 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(545,2,719,[(2,1)],[(3,1), (181,1)]), (546,1,431,[],[(5,1), (109,1)]), (547,5,5399,[(5,1)],[(2,1), (271,1)]), (548,12,12671,[(2,2), (3,1)],[(2,3), (67,1)]), (549,139,3069119,[(139,1)],[(2,1), (5,1), (41,1)]), (550,1,359,[],[(3,2), (61,1)]), (551,2,719,[(2,1)],[(3,2), (61,1)]), (552,10,10799,[(2,1), (5,1)],[(2,1), (271,1)]), (553,6,6551,[(2,1), (3,1)],[(547,1)]), (554,3,3023,[(3,1)],[(19,1), (29,1)]), (555,79,1183103,[(79,1)],[(2,2), (7,1), (17,1)]), (556,6,2399,[(2,1), (3,1)],[(2,1), (5,2), (11,1)]), (557,8,11519,[(2,3)],[(3,2), (61,1)]), (558,56,335999,[(2,3), (7,1)],[(2,1), (251,1)]), (559,1,179,[],[(2,1), (3,2), (31,1)]), (560,2,359,[(2,1)],[(2,1), (3,2), (31,1)]), (561,1,191,[],[(2,4), (5,1), (7,1)]), (562,3,3023,[(3,1)],[(13,1), (43,1)]), (563,43,346751,[(43,1)],[(2,3), (5,1), (13,1)]), (564,13,78623,[(13,1)],[(19,1), (29,1)]), (565,10,11519,[(2,1), (5,1)],[(3,1), (5,1), (37,1)]), (566,14,14783,[(2,1), (7,1)],[(2,3), (3,1), (23,1)]), (567,1,281,[],[(2,1), (283,1)]), (568,6,3359,[(2,1), (3,1)],[(2,1), (281,1)]), (569,15,33119,[(3,1), (5,1)],[(2,1), (277,1)]), (570,7,23603,[(7,1)],[(563,1)]), (571,5,5639,[(5,1)],[(2,1), (283,1)]), (572,13,78623,[(13,1)],[(13,1), (43,1)]), (573,1,239,[],[(2,2), (11,1), (13,1)]), (574,6,3359,[(2,1), (3,1)],[(2,3), (71,1)]), (575,1,239,[],[(2,1), (7,1), (41,1)]), (576,22,60719,[(2,1), (11,1)],[(2,1), (277,1)]), (577,1,191,[],[(2,6), (3,2)]), (578,9,30671,[(3,2)],[(569,1)])]
private def tbl7 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(579,15,22079,[(3,1), (5,1)],[(2,2), (3,1), (47,1)]), (580,26,86111,[(2,1), (13,1)],[(2,1), (277,1)]), (581,6,5279,[(2,1), (3,1)],[(5,2), (23,1)]), (582,1,491,[],[(7,1), (83,1)]), (583,1,191,[],[(2,1), (3,1), (97,1)]), (584,12,11519,[(2,2), (3,1)],[(2,2), (11,1), (13,1)]), (585,19,96443,[(19,1)],[(2,1), (283,1)]), (586,12,11519,[(2,2), (3,1)],[(2,1), (7,1), (41,1)]), (587,6,5903,[(2,1), (3,1)],[(7,1), (83,1)]), (588,13,68639,[(13,1)],[(5,2), (23,1)]), (589,34,156671,[(2,1), (17,1)],[(3,1), (5,1), (37,1)]), (590,18,25919,[(2,1), (3,2)],[(2,2), (11,1), (13,1)]), (591,35,231839,[(5,1), (7,1)],[(2,2), (139,1)]), (592,15,69119,[(3,1), (5,1)],[(577,1)]), (593,5,3359,[(5,1)],[(2,2), (3,1), (7,2)]), (594,3,2351,[(3,1)],[(3,1), (197,1)]), (595,1,179,[],[(2,1), (3,3), (11,1)]), (596,2,359,[(2,1)],[(2,1), (3,3), (11,1)]), (597,26,177839,[(2,1), (13,1)],[(571,1)]), (598,4,1439,[(2,2)],[(2,1), (3,3), (11,1)]), (599,6,7103,[(2,1), (3,1)],[(593,1)]), (600,11,59399,[(11,1)],[(19,1), (31,1)]), (601,3,1583,[(3,1)],[(2,1), (13,1), (23,1)]), (602,10,11519,[(2,1), (5,1)],[(2,4), (37,1)]), (603,1,251,[],[(2,1), (7,1), (43,1)]), (604,67,1574231,[(67,1)],[(3,1), (179,1)]), (605,3,1511,[(3,1)],[(2,1), (7,1), (43,1)]), (606,9,21383,[(3,2)],[(3,1), (199,1)]), (607,5,5039,[(5,1)],[(2,1), (7,1), (43,1)]), (608,4,2399,[(2,2)],[(2,2), (151,1)]), (609,28,165311,[(2,2), (7,1)],[(7,1), (83,1)]), (610,12,12671,[(2,2), (3,1)],[(2,1), (13,1), (23,1)]), (611,1,239,[],[(2,1), (5,1), (61,1)]), (612,5,12119,[(5,1)],[(607,1)])]
private def tbl8 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(613,1,191,[],[(2,2), (3,2), (17,1)]), (614,24,44543,[(2,3), (3,1)],[(2,1), (5,1), (59,1)]), (615,2,1223,[(2,1)],[(613,1)]), (616,15,71999,[(3,1), (5,1)],[(601,1)]), (617,1,239,[],[(2,3), (7,1), (11,1)]), (618,10,11519,[(2,1), (5,1)],[(2,5), (19,1)]), (619,3,1439,[(3,1)],[(2,3), (7,1), (11,1)]), (620,7,25703,[(7,1)],[(613,1)]), (621,1,239,[],[(2,2), (5,1), (31,1)]), (622,8,9791,[(2,3)],[(2,1), (307,1)]), (623,3,1439,[(3,1)],[(2,2), (5,1), (31,1)]), (624,13,86111,[(13,1)],[(13,1), (47,1)]), (625,1,191,[],[(2,4), (3,1), (13,1)]), (626,26,49919,[(2,1), (13,1)],[(2,3), (3,1), (5,2)]), (627,24,76031,[(2,3), (3,1)],[(3,2), (67,1)]), (628,1,359,[],[(3,1), (11,1), (19,1)]), (629,2,719,[(2,1)],[(3,1), (11,1), (19,1)]), (630,9,21383,[(3,2)],[(3,3), (23,1)]), (631,35,248639,[(5,1), (7,1)],[(2,2), (149,1)]), (632,12,11519,[(2,2), (3,1)],[(2,2), (5,1), (31,1)]), (633,51,313343,[(3,1), (17,1)],[(2,1), (3,1), (97,1)]), (634,1,419,[],[(3,1), (211,1)]), (635,4,5039,[(2,2)],[(631,1)]), (636,36,69119,[(2,2), (3,2)],[(2,3), (3,1), (5,2)]), (637,4,3359,[(2,2)],[(3,1), (211,1)]), (638,3,3023,[(3,1)],[(5,1), (127,1)]), (639,6,5039,[(2,1), (3,1)],[(3,1), (211,1)]), (640,1,419,[],[(3,2), (71,1)]), (641,19,106019,[(19,1)],[(2,1), (311,1)]), (642,34,156671,[(2,1), (17,1)],[(2,5), (19,1)]), (643,4,3359,[(2,2)],[(3,2), (71,1)]), (644,1,641,[],[(643,1)]), (645,6,5039,[(2,1), (3,1)],[(3,2), (71,1)]), (646,3,3851,[(3,1)],[(643,1)])]
private def tbl9 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(647,3,1583,[(3,1)],[(2,2), (7,1), (23,1)]), (648,6,2543,[(2,1), (3,1)],[(2,1), (3,1), (107,1)]), (649,5,5279,[(5,1)],[(2,2), (7,1), (23,1)]), (650,2,431,[(2,1)],[(2,3), (3,4)]), (651,1,239,[],[(2,1), (5,2), (13,1)]), (652,1,359,[],[(3,1), (7,1), (31,1)]), (653,2,719,[(2,1)],[(3,1), (7,1), (31,1)]), (654,13,99839,[(13,1)],[(641,1)]), (655,25,71999,[(5,2)],[(2,1), (3,2), (5,1), (7,1)]), (656,2,431,[(2,1)],[(2,1), (3,1), (109,1)]), (657,29,253343,[(29,1)],[(2,2), (157,1)]), (658,1,431,[],[(3,2), (73,1)]), (659,6,7823,[(2,1), (3,1)],[(653,1)]), (660,23,255023,[(23,1)],[(7,2), (13,1)]), (661,19,72503,[(19,1)],[(2,1), (3,1), (107,1)]), (662,1,659,[],[(661,1)]), (663,15,25919,[(3,1), (5,1)],[(2,3), (3,4)]), (664,2,659,[(2,1)],[(2,1), (331,1)]), (665,4,5279,[(2,2)],[(661,1)]), (666,1,431,[],[(5,1), (7,1), (19,1)]), (667,23,133583,[(23,1)],[(2,2), (7,1), (23,1)]), (668,2,431,[(2,1)],[(2,1), (3,2), (37,1)]), (669,13,49919,[(13,1)],[(2,4), (41,1)]), (670,1,443,[],[(3,1), (223,1)]), (671,51,391679,[(3,1), (17,1)],[(2,2), (5,1), (31,1)]), (672,46,315743,[(2,1), (23,1)],[(2,1), (313,1)]), (673,1,191,[],[(2,5), (3,1), (7,1)]), (674,17,117503,[(17,1)],[(3,2), (73,1)]), (675,5,5279,[(5,1)],[(2,1), (5,1), (67,1)]), (676,1,359,[],[(3,3), (5,2)]), (677,2,719,[(2,1)],[(3,3), (5,2)]), (678,14,27551,[(2,1), (7,1)],[(2,3), (83,1)]), (679,17,89759,[(17,1)],[(2,1), (331,1)]), (680,22,60719,[(2,1), (11,1)],[(2,1), (7,1), (47,1)])]
private lemma chk0 : checkChunk tbl0 341 34 = true := by decide
private lemma chk1 : checkChunk tbl1 375 34 = true := by decide
private lemma chk2 : checkChunk tbl2 409 34 = true := by decide
private lemma chk3 : checkChunk tbl3 443 34 = true := by decide
private lemma chk4 : checkChunk tbl4 477 34 = true := by decide
private lemma chk5 : checkChunk tbl5 511 34 = true := by decide
private lemma chk6 : checkChunk tbl6 545 34 = true := by decide
private lemma chk7 : checkChunk tbl7 579 34 = true := by decide
private lemma chk8 : checkChunk tbl8 613 34 = true := by decide
private lemma chk9 : checkChunk tbl9 647 34 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a234308_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  if h_0 : n ≤ 374 then
    exact exists_of_checkChunk tbl0 341 34 chk0 n (by omega) (by omega)
  else
  if h_1 : n ≤ 408 then
    exact exists_of_checkChunk tbl1 375 34 chk1 n (by omega) (by omega)
  else
  if h_2 : n ≤ 442 then
    exact exists_of_checkChunk tbl2 409 34 chk2 n (by omega) (by omega)
  else
  if h_3 : n ≤ 476 then
    exact exists_of_checkChunk tbl3 443 34 chk3 n (by omega) (by omega)
  else
  if h_4 : n ≤ 510 then
    exact exists_of_checkChunk tbl4 477 34 chk4 n (by omega) (by omega)
  else
  if h_5 : n ≤ 544 then
    exact exists_of_checkChunk tbl5 511 34 chk5 n (by omega) (by omega)
  else
  if h_6 : n ≤ 578 then
    exact exists_of_checkChunk tbl6 545 34 chk6 n (by omega) (by omega)
  else
  if h_7 : n ≤ 612 then
    exact exists_of_checkChunk tbl7 579 34 chk7 n (by omega) (by omega)
  else
  if h_8 : n ≤ 646 then
    exact exists_of_checkChunk tbl8 613 34 chk8 n (by omega) (by omega)
  else
  exact exists_of_checkChunk tbl9 647 34 chk9 n (by omega) (by omega)
