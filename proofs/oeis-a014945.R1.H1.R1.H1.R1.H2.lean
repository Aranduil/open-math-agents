import OMAReductions.R_oeis_a014945_R1_H1_R1_H1_R1

/-!
Proof of oeis-a014945.R1.H1.R1.H1.R1.H2: for every 150 < k <= 300 with k | 4^k - 1
and every prime p not dividing k, p^2 does not divide (4^k - 1) / k.

In (150, 300], only k in {171, 189, 243} satisfy k | 4^k - 1. For each of these three
values, (4^k - 1) / k = kpart * L.prod where every prime factor of kpart divides k and
L is a strictly increasing list of primes certified via Lucas/Pratt primality certificates.
Since p is prime and ¬ p | k, p^2 is coprime to kpart, so p^2 | (4^k - 1) / k would force
p^2 | L.prod, impossible for a product of distinct primes.
-/

namespace A014945H2Proof

private def powMod (b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, e, m, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powMod ((b * b) % m) fuel (e / 2) m acc'

private lemma powMod_eq : ∀ (fuel b e m acc : ℕ), e < 2 ^ fuel →
    powMod b fuel e m (acc % m) = (acc * b ^ e) % m
  | 0, b, e, m, acc, he => by
    have he0 : e = 0 := by omega
    subst he0; simp [powMod]
  | fuel + 1, b, e, m, acc, he => by
    unfold powMod
    split_ifs with h0 hodd
    · have he0 : e = 0 := by simpa using h0
      subst he0; simp
    · have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      have hmod1 : e % 2 = 1 := by simpa using hodd
      have hacc : (acc % m * b) % m = (acc * b) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hacc, powMod_eq fuel ((b * b) % m) (e / 2) m (acc * b) he2]
      have hpow : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod, mul_assoc, ← pow_succ']
      have heq : 2 * (e / 2) + 1 = e := by omega
      rw [heq]
    · have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      have hmod0 : e % 2 = 0 := by
        have : e % 2 ≠ 1 := by simpa using hodd
        omega
      rw [powMod_eq fuel ((b * b) % m) (e / 2) m acc he2]
      have hpow : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have heq : 2 * (e / 2) = e := by omega
      rw [heq]

private lemma powMod_one {fuel g e p : ℕ} (he : e < 2 ^ fuel) (hp : 1 < p) :
    powMod g fuel e p 1 = g ^ e % p := by
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp
  simpa [h1] using powMod_eq fuel g e p 1 he

private lemma prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (qs : List (ℕ × ℕ)), (∀ x ∈ qs, x.1.Prime) →
      q ∣ (qs.map (fun x => x.1 ^ x.2)).prod → ∃ x ∈ qs, q = x.1
  | [], _, h => by simp at h; exact (hq.ne_one h).elim
  | x :: rest, hpr, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hx | hrest
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow hx
      have hxpr : x.1.Prime := hpr x (List.mem_cons_self ..)
      exact ⟨x, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hxpr).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := prime_dvd_prod_pow hq rest (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) hrest
      exact ⟨y, List.mem_cons_of_mem _ hy, hqy⟩

private lemma prime_of_totient_ge {p : ℕ} (hp2 : 2 ≤ p) (htot : p - 1 ≤ Nat.totient p) : p.Prime := by
  by_contra hnp
  have hr_pr : p.minFac.Prime := Nat.minFac_prime (by omega)
  set r := p.minFac
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_ge : 2 ≤ r := hr_pr.two_le
  have hr_lt : r < p := by
    have hle : r ≤ p := Nat.le_of_dvd (by omega) hr_dvd
    by_contra hge
    have heq : r = p := by omega
    exact hnp (heq ▸ hr_pr)
  have hsub : (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase r := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_, hx.1⟩
    · intro hxr
      subst hxr
      have hcop := hx.2
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right hr_dvd] at hcop
      omega
    · intro hx0
      subst hx0
      have hcop := hx.2
      rw [Nat.coprime_zero_right] at hcop
      omega
  have hcard : Nat.totient p ≤ (((Finset.range p).erase 0).erase r).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hr_mem : r ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hr_lt⟩
  rw [Finset.card_erase_of_mem hr_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range] at hcard
  omega

private lemma prime_of_lucas {p g : ℕ} {qs : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p)
    (hprod : (qs.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hprime : ∀ x ∈ qs, x.1.Prime)
    (hpow1 : g ^ (p - 1) % p = 1)
    (hpow_ne : ∀ x ∈ qs, g ^ ((p - 1) / x.1) % p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hzg : (g : ZMod p) ^ (p - 1) = 1 := by
    have h := congrArg (fun z : ℕ => (z : ZMod p)) hpow1
    simpa [ZMod.natCast_mod] using h
  have hmul1 : (g : ZMod p) * (g : ZMod p) ^ (p - 2) = 1 := by
    rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
    exact hzg
  let u : (ZMod p)ˣ := Units.mkOfMulEqOne (g : ZMod p) ((g : ZMod p) ^ (p - 2)) hmul1
  have hu_pow : ∀ e : ℕ, ((u ^ e : (ZMod p)ˣ) : ZMod p) = (g : ZMod p) ^ e := by
    intro e
    simp [u]
  have hu1 : u ^ (p - 1) = 1 := by
    apply Units.ext
    rw [hu_pow, hzg, Units.val_one]
  set d := orderOf u
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu1
  obtain ⟨c, hc⟩ := hd_dvd
  have hc1 : c = 1 := by
    by_contra hne
    have hc_pos : 0 < c := by
      by_contra hz
      have hc0 : c = 0 := by omega
      rw [hc0, mul_zero] at hc
      omega
    have hq_pr : c.minFac.Prime := Nat.minFac_prime (by omega)
    set q := c.minFac
    have hq_dvd_c : q ∣ c := Nat.minFac_dvd c
    obtain ⟨c', hc'⟩ := hq_dvd_c
    have hq_dvd_pm1 : q ∣ p - 1 := ⟨d * c', by rw [hc, hc']; ring⟩
    obtain ⟨x, hx_mem, hqx⟩ := prime_dvd_prod_pow hq_pr qs hprime (hprod.symm ▸ hq_dvd_pm1)
    have hdiv : (p - 1) / q = d * c' := by
      have hmul : q * (d * c') = p - 1 := by rw [hc, hc']; ring
      rw [← hmul, Nat.mul_div_cancel_left _ hq_pr.pos]
    have huq : u ^ ((p - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have hzmod : ((g ^ ((p - 1) / q) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
      have := congrArg Units.val huq
      rw [hu_pow, Units.val_one] at this
      simpa [ZMod.natCast_mod] using this
    have hval := congrArg ZMod.val hzmod
    have : Fact (1 < p) := ⟨by omega⟩
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
        ZMod.val_one] at hval
    exact hpow_ne x hx_mem (hqx ▸ hval)
  have hdeq : d = p - 1 := by rw [hc, hc1, mul_one]
  have hd_dvd_card : d ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, hdeq] at hd_dvd_card
  have htot_pos : 0 < Nat.totient p := Nat.totient_pos.mpr (by omega)
  exact prime_of_totient_ge hp2 (Nat.le_of_dvd htot_pos hd_dvd_card)

private lemma prime_of_cert {fuel p g : ℕ} {qs : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p)
    (hfuel : p < 2 ^ fuel)
    (hprod : (qs.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hprime : ∀ x ∈ qs, x.1.Prime)
    (hcheck : powMod g fuel (p - 1) p 1 == 1 &&
      qs.all (fun x => powMod g fuel ((p - 1) / x.1) p 1 != 1)) :
    p.Prime := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hcheck
  have hpow1 : g ^ (p - 1) % p = 1 := by
    rw [← powMod_one (by omega : p - 1 < 2 ^ fuel) (by omega : 1 < p)]
    exact hcheck.1
  have hpow_ne : ∀ x ∈ qs, g ^ ((p - 1) / x.1) % p ≠ 1 := by
    intro x hx
    have hlt : (p - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [← powMod_one hlt (by omega : 1 < p)]
    exact hcheck.2 x hx
  exact prime_of_lucas hp2 hprod hprime hpow1 hpow_ne

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ L : List ℕ, p ∣ L.prod → ∃ r ∈ L, p ∣ r
  | [], h => by simp at h; exact (hp.ne_one h).elim
  | a :: rest, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hrest
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨r, hr, hpr⟩ := prime_dvd_list_prod hp rest hrest
      exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

private lemma not_sq_dvd_prod_strict {p : ℕ} (hp : p.Prime) :
    ∀ L : List ℕ, (∀ q ∈ L, q.Prime) → L.Pairwise (· < ·) → ¬ p ^ 2 ∣ L.prod
  | [], _, _, h => by
    simp at h
    have := hp.two_le
    nlinarith
  | q :: rest, hpr, hpw, h => by
    rw [List.prod_cons] at h
    have hq : q.Prime := hpr q (List.mem_cons_self ..)
    have hrest_pr : ∀ r ∈ rest, r.Prime := fun r hr => hpr r (List.mem_cons_of_mem _ hr)
    have hpw_cons := List.pairwise_cons.mp hpw
    by_cases hpq : p = q
    · subst hpq
      have hdvd : p ∣ rest.prod := by
        rw [sq] at h
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h
      obtain ⟨r, hr, hpr'⟩ := prime_dvd_list_prod hp rest hdvd
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp (hrest_pr r hr)).mp hpr'
      have hlt : p < r := hpw_cons.1 r hr
      omega
    · have hcop : Nat.Coprime (p ^ 2) q :=
        ((hp.coprime_iff_not_dvd).mpr (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))).pow_left 2
      exact not_sq_dvd_prod_strict hp rest hrest_pr hpw_cons.2 (hcop.dvd_of_dvd_mul_left h)

private lemma not_sq_dvd_case {k kpart p : ℕ} {L : List ℕ}
    (hp : p.Prime) (hndvd : ¬ p ∣ k) (hkpart : kpart ∣ k)
    (heq : (4 ^ k - 1) / k = kpart * L.prod)
    (hpr : ∀ q ∈ L, q.Prime) (hpw : L.Pairwise (· < ·)) :
    ¬ p ^ 2 ∣ (4 ^ k - 1) / k := by
  rw [heq]
  intro h
  have hndvd_kp : ¬ p ∣ kpart := fun hkp => hndvd (dvd_trans hkp hkpart)
  have hcop : Nat.Coprime (p ^ 2) kpart :=
    ((hp.coprime_iff_not_dvd).mpr hndvd_kp).pow_left 2
  exact not_sq_dvd_prod_strict hp L hpr hpw (hcop.dvd_of_dvd_mul_left h)

set_option maxRecDepth 4000 in
private lemma k_cases (k : ℕ) (hklo : 150 < k) (hkhi : k ≤ 300) (hdvd : k ∣ 4 ^ k - 1) :
    k = 171 ∨ k = 189 ∨ k = 243 := by
  have hmod : powMod 4 9 k k 1 = 1 := by
    rw [powMod_one (by omega : k < 2 ^ 9) (by omega : 1 < k)]
    have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide)
    obtain ⟨t, ht⟩ := hdvd
    have h4 : 4 ^ k = k * t + 1 := by omega
    rw [h4, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
  have hfin : ∀ n : Fin 150,
      let m := n.val + 151
      powMod 4 9 m m 1 == 1 → m = 171 ∨ m = 189 ∨ m = 243 := by
    decide
  have hres := hfin ⟨k - 151, by omega⟩ (by simpa [show k - 151 + 151 = k by omega] using hmod)
  simpa [show k - 151 + 151 = k by omega] using hres

private lemma prime_2 : Nat.Prime 2 := by norm_num

private lemma prime_3 : Nat.Prime 3 := by norm_num

private lemma prime_5 : Nat.Prime 5 := by norm_num

private lemma prime_7 : Nat.Prime 7 := by norm_num

private lemma prime_11 : Nat.Prime 11 := by norm_num

private lemma prime_13 : Nat.Prime 13 := by norm_num

private lemma prime_17 : Nat.Prime 17 := by norm_num

private lemma prime_19 : Nat.Prime 19 := by norm_num

private lemma prime_23 : Nat.Prime 23 := by norm_num

private lemma prime_29 : Nat.Prime 29 := by norm_num

private lemma prime_31 : Nat.Prime 31 := by norm_num

private lemma prime_37 : Nat.Prime 37 := by norm_num

private lemma prime_41 : Nat.Prime 41 := by norm_num

private lemma prime_43 : Nat.Prime 43 := by norm_num

private lemma prime_53 : Nat.Prime 53 := by norm_num

private lemma prime_59 : Nat.Prime 59 := by norm_num

private lemma prime_71 : Nat.Prime 71 := by norm_num

private lemma prime_73 : Nat.Prime 73 := by norm_num

private lemma prime_79 : Nat.Prime 79 := by norm_num

private lemma prime_101 : Nat.Prime 101 := by norm_num

private lemma prime_103 : Nat.Prime 103 := by norm_num

private lemma prime_109 : Nat.Prime 109 := by norm_num

private lemma prime_127 : Nat.Prime 127 := by norm_num

private lemma prime_139 : Nat.Prime 139 := by norm_num

private lemma prime_151 : Nat.Prime 151 := by norm_num

private lemma prime_163 : Nat.Prime 163 := by norm_num

private lemma prime_197 : Nat.Prime 197 := by norm_num

private lemma prime_257 : Nat.Prime 257 := by norm_num

private lemma prime_269 : Nat.Prime 269 := by norm_num

private lemma prime_281 : Nat.Prime 281 := by norm_num

private lemma prime_317 : Nat.Prime 317 := by norm_num

private lemma prime_331 : Nat.Prime 331 := by norm_num

private lemma prime_337 : Nat.Prime 337 := by norm_num

private lemma prime_367 : Nat.Prime 367 := by norm_num

private lemma prime_379 : Nat.Prime 379 := by norm_num

private lemma prime_431 : Nat.Prime 431 := by norm_num

private lemma prime_439 : Nat.Prime 439 := by norm_num

private lemma prime_443 : Nat.Prime 443 := by norm_num

private lemma prime_487 : Nat.Prime 487 := by norm_num

private lemma prime_503 : Nat.Prime 503 := by norm_num

private lemma prime_563 : Nat.Prime 563 := by norm_num

private lemma prime_571 : Nat.Prime 571 := by norm_num

private lemma prime_587 : Nat.Prime 587 := by norm_num

private lemma prime_653 : Nat.Prime 653 := by norm_num

private lemma prime_673 : Nat.Prime 673 := by norm_num

private lemma prime_733 : Nat.Prime 733 := by norm_num

private lemma prime_977 : Nat.Prime 977 := by norm_num

private lemma prime_1013 : Nat.Prime 1013 :=
  prime_of_cert (fuel := 11) (g := 3) (qs := [(2, 2), (11, 1), (23, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_23)
    (by decide)

private lemma prime_1031 : Nat.Prime 1031 :=
  prime_of_cert (fuel := 12) (g := 14) (qs := [(2, 1), (5, 1), (103, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_103)
    (by decide)

private lemma prime_1061 : Nat.Prime 1061 :=
  prime_of_cert (fuel := 12) (g := 2) (qs := [(2, 2), (5, 1), (53, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_53)
    (by decide)

private lemma prime_1103 : Nat.Prime 1103 :=
  prime_of_cert (fuel := 12) (g := 5) (qs := [(2, 1), (19, 1), (29, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_29)
    (by decide)

private lemma prime_1181 : Nat.Prime 1181 :=
  prime_of_cert (fuel := 12) (g := 7) (qs := [(2, 2), (5, 1), (59, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_59)
    (by decide)

private lemma prime_1213 : Nat.Prime 1213 :=
  prime_of_cert (fuel := 12) (g := 2) (qs := [(2, 2), (3, 1), (101, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_101)
    (by decide)

private lemma prime_1289 : Nat.Prime 1289 :=
  prime_of_cert (fuel := 12) (g := 6) (qs := [(2, 3), (7, 1), (23, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_23)
    (by decide)

private lemma prime_1307 : Nat.Prime 1307 :=
  prime_of_cert (fuel := 12) (g := 2) (qs := [(2, 1), (653, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_653)
    (by decide)

private lemma prime_1321 : Nat.Prime 1321 :=
  prime_of_cert (fuel := 12) (g := 13) (qs := [(2, 3), (3, 1), (5, 1), (11, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11)
    (by decide)

private lemma prime_1459 : Nat.Prime 1459 :=
  prime_of_cert (fuel := 12) (g := 3) (qs := [(2, 1), (3, 6)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_3)
    (by decide)

private lemma prime_1987 : Nat.Prime 1987 :=
  prime_of_cert (fuel := 12) (g := 2) (qs := [(2, 1), (3, 1), (331, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_331)
    (by decide)

private lemma prime_2053 : Nat.Prime 2053 :=
  prime_of_cert (fuel := 13) (g := 2) (qs := [(2, 2), (3, 3), (19, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19)
    (by decide)

private lemma prime_2063 : Nat.Prime 2063 :=
  prime_of_cert (fuel := 13) (g := 5) (qs := [(2, 1), (1031, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_1031)
    (by decide)

private lemma prime_2207 : Nat.Prime 2207 :=
  prime_of_cert (fuel := 13) (g := 5) (qs := [(2, 1), (1103, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_1103)
    (by decide)

private lemma prime_2593 : Nat.Prime 2593 :=
  prime_of_cert (fuel := 13) (g := 7) (qs := [(2, 5), (3, 4)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_3)
    (by decide)

private lemma prime_2969 : Nat.Prime 2969 :=
  prime_of_cert (fuel := 13) (g := 3) (qs := [(2, 3), (7, 1), (53, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_53)
    (by decide)

private lemma prime_3229 : Nat.Prime 3229 :=
  prime_of_cert (fuel := 13) (g := 6) (qs := [(2, 2), (3, 1), (269, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_269)
    (by decide)

private lemma prime_3323 : Nat.Prime 3323 :=
  prime_of_cert (fuel := 13) (g := 2) (qs := [(2, 1), (11, 1), (151, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_151)
    (by decide)

private lemma prime_3449 : Nat.Prime 3449 :=
  prime_of_cert (fuel := 13) (g := 3) (qs := [(2, 3), (431, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_431)
    (by decide)

private lemma prime_3911 : Nat.Prime 3911 :=
  prime_of_cert (fuel := 13) (g := 13) (qs := [(2, 1), (5, 1), (17, 1), (23, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_23)
    (by decide)

private lemma prime_4127 : Nat.Prime 4127 :=
  prime_of_cert (fuel := 14) (g := 5) (qs := [(2, 1), (2063, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_2063)
    (by decide)

private lemma prime_5419 : Nat.Prime 5419 :=
  prime_of_cert (fuel := 14) (g := 3) (qs := [(2, 1), (3, 2), (7, 1), (43, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_43)
    (by decide)

private lemma prime_6367 : Nat.Prime 6367 :=
  prime_of_cert (fuel := 14) (g := 3) (qs := [(2, 1), (3, 1), (1061, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1061)
    (by decide)

private lemma prime_7331 : Nat.Prime 7331 :=
  prime_of_cert (fuel := 14) (g := 2) (qs := [(2, 1), (5, 1), (733, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_733)
    (by decide)

private lemma prime_7817 : Nat.Prime 7817 :=
  prime_of_cert (fuel := 14) (g := 3) (qs := [(2, 3), (977, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_977)
    (by decide)

private lemma prime_7823 : Nat.Prime 7823 :=
  prime_of_cert (fuel := 14) (g := 5) (qs := [(2, 1), (3911, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_3911)
    (by decide)

private lemma prime_7901 : Nat.Prime 7901 :=
  prime_of_cert (fuel := 14) (g := 2) (qs := [(2, 2), (5, 2), (79, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_79)
    (by decide)

private lemma prime_7949 : Nat.Prime 7949 :=
  prime_of_cert (fuel := 14) (g := 2) (qs := [(2, 2), (1987, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_1987)
    (by decide)

private lemma prime_10639 : Nat.Prime 10639 :=
  prime_of_cert (fuel := 15) (g := 6) (qs := [(2, 1), (3, 3), (197, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_197)
    (by decide)

private lemma prime_14557 : Nat.Prime 14557 :=
  prime_of_cert (fuel := 15) (g := 2) (qs := [(2, 2), (3, 1), (1213, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1213)
    (by decide)

private lemma prime_15803 : Nat.Prime 15803 :=
  prime_of_cert (fuel := 15) (g := 2) (qs := [(2, 1), (7901, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_7901)
    (by decide)

private lemma prime_27409 : Nat.Prime 27409 :=
  prime_of_cert (fuel := 16) (g := 13) (qs := [(2, 4), (3, 1), (571, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_571)
    (by decide)

private lemma prime_27941 : Nat.Prime 27941 :=
  prime_of_cert (fuel := 16) (g := 2) (qs := [(2, 2), (5, 1), (11, 1), (127, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_127)
    (by decide)

private lemma prime_31607 : Nat.Prime 31607 :=
  prime_of_cert (fuel := 16) (g := 5) (qs := [(2, 1), (15803, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_15803)
    (by decide)

private lemma prime_32377 : Nat.Prime 32377 :=
  prime_of_cert (fuel := 16) (g := 5) (qs := [(2, 3), (3, 1), (19, 1), (71, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_71)
    (by decide)

private lemma prime_39443 : Nat.Prime 39443 :=
  prime_of_cert (fuel := 17) (g := 2) (qs := [(2, 1), (13, 1), (37, 1), (41, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_37
    · exact prime_41)
    (by decide)

private lemma prime_43987 : Nat.Prime 43987 :=
  prime_of_cert (fuel := 17) (g := 2) (qs := [(2, 1), (3, 1), (7331, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7331)
    (by decide)

private lemma prime_47111 : Nat.Prime 47111 :=
  prime_of_cert (fuel := 17) (g := 7) (qs := [(2, 1), (5, 1), (7, 1), (673, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_673)
    (by decide)

private lemma prime_58229 : Nat.Prime 58229 :=
  prime_of_cert (fuel := 17) (g := 2) (qs := [(2, 2), (14557, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_14557)
    (by decide)

private lemma prime_68771 : Nat.Prime 68771 :=
  prime_of_cert (fuel := 18) (g := 10) (qs := [(2, 1), (5, 1), (13, 1), (23, 2)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_23)
    (by decide)

private lemma prime_71119 : Nat.Prime 71119 :=
  prime_of_cert (fuel := 18) (g := 3) (qs := [(2, 1), (3, 4), (439, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_439)
    (by decide)

private lemma prime_87211 : Nat.Prime 87211 :=
  prime_of_cert (fuel := 18) (g := 13) (qs := [(2, 1), (3, 3), (5, 1), (17, 1), (19, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_19)
    (by decide)

private lemma prime_92737 : Nat.Prime 92737 :=
  prime_of_cert (fuel := 18) (g := 5) (qs := [(2, 6), (3, 2), (7, 1), (23, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_23)
    (by decide)

private lemma prime_119827 : Nat.Prime 119827 :=
  prime_of_cert (fuel := 18) (g := 3) (qs := [(2, 1), (3, 3), (7, 1), (317, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_317)
    (by decide)

private lemma prime_135433 : Nat.Prime 135433 :=
  prime_of_cert (fuel := 19) (g := 5) (qs := [(2, 3), (3, 4), (11, 1), (19, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_19)
    (by decide)

private lemma prime_139483 : Nat.Prime 139483 :=
  prime_of_cert (fuel := 19) (g := 5) (qs := [(2, 1), (3, 5), (7, 1), (41, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_41)
    (by decide)

private lemma prime_156841 : Nat.Prime 156841 :=
  prime_of_cert (fuel := 19) (g := 14) (qs := [(2, 3), (3, 1), (5, 1), (1307, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1307)
    (by decide)

private lemma prime_174763 : Nat.Prime 174763 :=
  prime_of_cert (fuel := 19) (g := 17) (qs := [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_73)
    (by decide)

private lemma prime_175949 : Nat.Prime 175949 :=
  prime_of_cert (fuel := 19) (g := 2) (qs := [(2, 2), (43987, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_43987)
    (by decide)

private lemma prime_236659 : Nat.Prime 236659 :=
  prime_of_cert (fuel := 19) (g := 10) (qs := [(2, 1), (3, 1), (39443, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_39443)
    (by decide)

private lemma prime_262657 : Nat.Prime 262657 :=
  prime_of_cert (fuel := 20) (g := 5) (qs := [(2, 9), (3, 3), (19, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19)
    (by decide)

private lemma prime_376889 : Nat.Prime 376889 :=
  prime_of_cert (fuel := 20) (g := 3) (qs := [(2, 3), (47111, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_47111)
    (by decide)

private lemma prime_382021 : Nat.Prime 382021 :=
  prime_of_cert (fuel := 20) (g := 6) (qs := [(2, 2), (3, 1), (5, 1), (6367, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_6367)
    (by decide)

private lemma prime_412627 : Nat.Prime 412627 :=
  prime_of_cert (fuel := 20) (g := 2) (qs := [(2, 1), (3, 1), (68771, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_68771)
    (by decide)

private lemma prime_465833 : Nat.Prime 465833 :=
  prime_of_cert (fuel := 20) (g := 3) (qs := [(2, 3), (58229, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_58229)
    (by decide)

private lemma prime_524287 : Nat.Prime 524287 :=
  prime_of_cert (fuel := 20) (g := 3) (qs := [(2, 1), (3, 3), (7, 1), (19, 1), (73, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_73)
    (by decide)

private lemma prime_602999 : Nat.Prime 602999 :=
  prime_of_cert (fuel := 21) (g := 11) (qs := [(2, 1), (11, 1), (27409, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_27409)
    (by decide)

private lemma prime_649657 : Nat.Prime 649657 :=
  prime_of_cert (fuel := 21) (g := 5) (qs := [(2, 3), (3, 2), (7, 1), (1289, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1289)
    (by decide)

private lemma prime_699053 : Nat.Prime 699053 :=
  prime_of_cert (fuel := 21) (g := 2) (qs := [(2, 2), (174763, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_174763)
    (by decide)

private lemma prime_702773 : Nat.Prime 702773 :=
  prime_of_cert (fuel := 21) (g := 2) (qs := [(2, 2), (7, 1), (19, 1), (1321, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_1321)
    (by decide)

private lemma prime_1212847 : Nat.Prime 1212847 :=
  prime_of_cert (fuel := 22) (g := 5) (qs := [(2, 1), (3, 1), (19, 1), (10639, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_10639)
    (by decide)

private lemma prime_1346341 : Nat.Prime 1346341 :=
  prime_of_cert (fuel := 22) (g := 2) (qs := [(2, 2), (3, 1), (5, 1), (19, 1), (1181, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_1181)
    (by decide)

private lemma prime_1560007 : Nat.Prime 1560007 :=
  prime_of_cert (fuel := 22) (g := 6) (qs := [(2, 1), (3, 3), (7, 1), (4127, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_4127)
    (by decide)

private lemma prime_5085263 : Nat.Prime 5085263 :=
  prime_of_cert (fuel := 24) (g := 5) (qs := [(2, 1), (7, 1), (13, 1), (27941, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_27941)
    (by decide)

private lemma prime_9071791 : Nat.Prime 9071791 :=
  prime_of_cert (fuel := 25) (g := 7) (qs := [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (3323, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_3323)
    (by decide)

private lemma prime_14780071 : Nat.Prime 14780071 :=
  prime_of_cert (fuel := 25) (g := 3) (qs := [(2, 1), (3, 4), (5, 1), (71, 1), (257, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_71
    · exact prime_257)
    (by decide)

private lemma prime_30595577 : Nat.Prime 30595577 :=
  prime_of_cert (fuel := 26) (g := 3) (qs := [(2, 3), (11, 2), (31607, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_31607)
    (by decide)

private lemma prime_93507247 : Nat.Prime 93507247 :=
  prime_of_cert (fuel := 28) (g := 6) (qs := [(2, 1), (3, 2), (7, 1), (19, 1), (139, 1), (281, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_139
    · exact prime_281)
    (by decide)

private lemma prime_97685839 : Nat.Prime 97685839 :=
  prime_of_cert (fuel := 28) (g := 6) (qs := [(2, 1), (3, 4), (602999, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_602999)
    (by decide)

private lemma prime_160465489 : Nat.Prime 160465489 :=
  prime_of_cert (fuel := 29) (g := 17) (qs := [(2, 4), (3, 1), (19, 1), (175949, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_175949)
    (by decide)

private lemma prime_209396989 : Nat.Prime 209396989 :=
  prime_of_cert (fuel := 29) (g := 2) (qs := [(2, 2), (3, 5), (367, 1), (587, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_367
    · exact prime_587)
    (by decide)

private lemma prime_244764617 : Nat.Prime 244764617 :=
  prime_of_cert (fuel := 29) (g := 3) (qs := [(2, 3), (30595577, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_30595577)
    (by decide)

private lemma prime_272010961 : Nat.Prime 272010961 :=
  prime_of_cert (fuel := 30) (g := 11) (qs := [(2, 4), (3, 4), (5, 1), (13, 1), (3229, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_3229)
    (by decide)

private lemma prime_620762983 : Nat.Prime 620762983 :=
  prime_of_cert (fuel := 31) (g := 11) (qs := [(2, 1), (3, 1), (7, 1), (14780071, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_14780071)
    (by decide)

private lemma prime_751258279 : Nat.Prime 751258279 :=
  prime_of_cert (fuel := 31) (g := 7) (qs := [(2, 1), (3, 2), (31, 1), (1346341, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_1346341)
    (by decide)

private lemma prime_952315817 : Nat.Prime 952315817 :=
  prime_of_cert (fuel := 31) (g := 3) (qs := [(2, 3), (503, 1), (236659, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_503
    · exact prime_236659)
    (by decide)

private lemma prime_2012542589 : Nat.Prime 2012542589 :=
  prime_of_cert (fuel := 32) (g := 2) (qs := [(2, 2), (7, 1), (43, 1), (563, 1), (2969, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_43
    · exact prime_563
    · exact prime_2969)
    (by decide)

private lemma prime_4606733759 : Nat.Prime 4606733759 :=
  prime_of_cert (fuel := 34) (g := 11) (qs := [(2, 1), (11, 1), (209396989, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_209396989)
    (by decide)

private lemma prime_9213467519 : Nat.Prime 9213467519 :=
  prime_of_cert (fuel := 35) (g := 7) (qs := [(2, 1), (4606733759, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_4606733759)
    (by decide)

private lemma prime_49560973199 : Nat.Prime 49560973199 :=
  prime_of_cert (fuel := 37) (g := 11) (qs := [(2, 1), (11, 1), (443, 1), (5085263, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_443
    · exact prime_5085263)
    (by decide)

private lemma prime_77158673929 : Nat.Prime 77158673929 :=
  prime_of_cert (fuel := 38) (g := 11) (qs := [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_73
    · exact prime_699053)
    (by decide)

private lemma prime_90150993481 : Nat.Prime 90150993481 :=
  prime_of_cert (fuel := 38) (g := 7) (qs := [(2, 3), (3, 1), (5, 1), (751258279, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_751258279)
    (by decide)

private lemma prime_127391413339 : Nat.Prime 127391413339 :=
  prime_of_cert (fuel := 38) (g := 11) (qs := [(2, 1), (3, 4), (7, 2), (2053, 1), (7817, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_2053
    · exact prime_7817)
    (by decide)

private lemma prime_1328278108741 : Nat.Prime 1328278108741 :=
  prime_of_cert (fuel := 42) (g := 2) (qs := [(2, 2), (3, 1), (5, 1), (11, 1), (2012542589, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_2012542589)
    (by decide)

private lemma prime_2991334484977 : Nat.Prime 2991334484977 :=
  prime_of_cert (fuel := 43) (g := 5) (qs := [(2, 4), (3, 1), (19, 1), (7949, 1), (412627, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_7949
    · exact prime_412627)
    (by decide)

private lemma prime_3771755884709 : Nat.Prime 3771755884709 :=
  prime_of_cert (fuel := 43) (g := 2) (qs := [(2, 2), (7, 2), (31, 1), (620762983, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_620762983)
    (by decide)

private lemma prime_16753783618801 : Nat.Prime 16753783618801 :=
  prime_of_cert (fuel := 45) (g := 7) (qs := [(2, 4), (3, 5), (5, 2), (19, 1), (9071791, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_9071791)
    (by decide)

private lemma prime_56202143607667 : Nat.Prime 56202143607667 :=
  prime_of_cert (fuel := 47) (g := 3) (qs := [(2, 1), (3, 4), (7, 1), (49560973199, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_49560973199)
    (by decide)

private lemma prime_192971705688577 : Nat.Prime 192971705688577 :=
  prime_of_cert (fuel := 49) (g := 10) (qs := [(2, 9), (3, 5), (2207, 1), (702773, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2207
    · exact prime_702773)
    (by decide)

private lemma prime_307113018359177 : Nat.Prime 307113018359177 :=
  prime_of_cert (fuel := 50) (g := 3) (qs := [(2, 3), (156841, 1), (244764617, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_156841
    · exact prime_244764617)
    (by decide)

private lemma prime_2973386478067139 : Nat.Prime 2973386478067139 :=
  prime_of_cert (fuel := 53) (g := 2) (qs := [(2, 1), (7, 1), (71, 1), (2991334484977, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_71
    · exact prime_2991334484977)
    (by decide)

private lemma prime_3712990163251158343 : Nat.Prime 3712990163251158343 :=
  prime_of_cert (fuel := 63) (g := 5) (qs := [(2, 1), (3, 6), (7, 1), (382021, 1), (952315817, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_382021
    · exact prime_952315817)
    (by decide)

set_option maxRecDepth 4000 in
private lemma prime_10429407431911334611 : Nat.Prime 10429407431911334611 :=
  prime_of_cert (fuel := 65) (g := 3) (qs := [(2, 1), (3, 5), (5, 1), (465833, 1), (9213467519, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_465833
    · exact prime_9213467519)
    (by decide)

set_option maxRecDepth 4000 in
private lemma prime_918125051602568899753 : Nat.Prime 918125051602568899753 :=
  prime_of_cert (fuel := 71) (g := 5) (qs := [(2, 3), (3, 8), (13, 1), (1013, 1), (1328278108741, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_1013
    · exact prime_1328278108741)
    (by decide)

set_option maxRecDepth 4000 in
private lemma prime_3042645634792541312037847 : Nat.Prime 3042645634792541312037847 :=
  prime_of_cert (fuel := 83) (g := 5) (qs := [(2, 1), (3, 2), (7, 1), (19, 1), (23, 2), (7823, 1), (307113018359177, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_23
    · exact prime_7823
    · exact prime_307113018359177)
    (by decide)

set_option maxRecDepth 4000 in
private lemma prime_207617485544258392970753527 : Nat.Prime 207617485544258392970753527 :=
  prime_of_cert (fuel := 89) (g := 5) (qs := [(2, 1), (3, 3), (7, 1), (43, 1), (109, 1), (3449, 1), (376889, 1), (90150993481, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_43
    · exact prime_109
    · exact prime_3449
    · exact prime_376889
    · exact prime_90150993481)
    (by decide)

set_option maxRecDepth 4000 in
private lemma prime_19177458387940268116349766612211 : Nat.Prime 19177458387940268116349766612211 :=
  prime_of_cert (fuel := 105) (g := 10) (qs := [(2, 1), (3, 2), (5, 1), (19, 1), (3771755884709, 1), (2973386478067139, 1)])
    (by decide) (by decide) (by decide)
    (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_3771755884709
    · exact prime_2973386478067139)
    (by decide)

private lemma case_171 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 171) :
    ¬ p ^ 2 ∣ (4 ^ 171 - 1) / 171 :=
  not_sq_dvd_case (kpart := 57) (L := [7, 73, 571, 32377, 174763, 524287, 1212847, 93507247, 160465489, 3042645634792541312037847, 19177458387940268116349766612211]) hp hndvd
    (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_7
    · exact prime_73
    · exact prime_571
    · exact prime_32377
    · exact prime_174763
    · exact prime_524287
    · exact prime_1212847
    · exact prime_93507247
    · exact prime_160465489
    · exact prime_3042645634792541312037847
    · exact prime_19177458387940268116349766612211)
    (by decide)

private lemma case_189 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 189) :
    ¬ p ^ 2 ∣ (4 ^ 189 - 1) / 189 :=
  not_sq_dvd_case (kpart := 21) (L := [19, 43, 73, 127, 337, 379, 5419, 87211, 92737, 119827, 262657, 649657, 1560007, 77158673929, 127391413339, 56202143607667, 207617485544258392970753527]) hp hndvd
    (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_19
    · exact prime_43
    · exact prime_73
    · exact prime_127
    · exact prime_337
    · exact prime_379
    · exact prime_5419
    · exact prime_87211
    · exact prime_92737
    · exact prime_119827
    · exact prime_262657
    · exact prime_649657
    · exact prime_1560007
    · exact prime_77158673929
    · exact prime_127391413339
    · exact prime_56202143607667
    · exact prime_207617485544258392970753527)
    (by decide)

private lemma case_243 (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ 243) :
    ¬ p ^ 2 ∣ (4 ^ 243 - 1) / 243 :=
  not_sq_dvd_case (kpart := 3) (L := [7, 19, 73, 163, 487, 1459, 2593, 71119, 87211, 135433, 139483, 262657, 97685839, 272010961, 16753783618801, 192971705688577, 3712990163251158343, 10429407431911334611, 918125051602568899753]) hp hndvd
    (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_7
    · exact prime_19
    · exact prime_73
    · exact prime_163
    · exact prime_487
    · exact prime_1459
    · exact prime_2593
    · exact prime_71119
    · exact prime_87211
    · exact prime_135433
    · exact prime_139483
    · exact prime_262657
    · exact prime_97685839
    · exact prime_272010961
    · exact prime_16753783618801
    · exact prime_192971705688577
    · exact prime_3712990163251158343
    · exact prime_10429407431911334611
    · exact prime_918125051602568899753)
    (by decide)

end A014945H2Proof

theorem OMA.solution : OMA.R_oeis_a014945_R1_H1_R1_H1_R1.H2 := by
  intro k p hklo hkhi _ hdvd hp _ _ _ hndvd
  rcases A014945H2Proof.k_cases k hklo hkhi hdvd with rfl | rfl | rfl
  · exact A014945H2Proof.case_171 p hp hndvd
  · exact A014945H2Proof.case_189 p hp hndvd
  · exact A014945H2Proof.case_243 p hp hndvd
