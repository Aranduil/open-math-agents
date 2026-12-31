import OMAReductions.R_Erdos458_erdos_458_R1_H2_R1

/-!
Proof of `Erdos458.erdos_458.R1.H2.R1.H3`: for every prime `a = p_k ≥ 10000` and
`b = p_{k+1} - 1`, we have `b ^ 41 < a ^ 42`.

- For `a ≥ 2 ^ 41`, Bertrand's postulate yields a prime `p ∈ (a, 2 * a]`, giving
  `b ≤ 2 * a - 1 < 2 * a`, hence `b ^ 41 < (2 * a) ^ 41 = 2 ^ 41 * a ^ 41 ≤ a ^ 42`.
- For `10000 ≤ a < 2 ^ 41`, an explicit 49-step ladder of Proth primes `p = k * 2 ^ e + 1`
  spanning `[10000, 2572198871041]` satisfies `(p_i - 1) ^ 41 < c_i ^ 42` at every step,
  with primality certified by Proth's criterion and verified via `decide +kernel`.
-/

namespace Erdos458H3

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 1 then (sq * (a % m)) % m else sq

private lemma powModAux_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powModAux fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [if_neg h0, ih (e / 2) (by omega)]
      by_cases hodd : e % 2 = 1
      · rw [if_pos hodd]
        have heq : e = (e / 2) * 2 + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_mul, pow_two]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · rw [if_neg hodd]
        have heq : e = (e / 2) * 2 := by omega
        conv_rhs => rw [heq, pow_mul, pow_two]
        simp only [Nat.mul_mod, Nat.mod_mod]

private theorem proth_prime {p k e g : ℕ}
    (he : 1 ≤ e) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ e) (hk_odd : k % 2 = 1)
    (hp : p = k * 2 ^ e + 1)
    (hg : g ^ (k * 2 ^ (e - 1)) % p = p - 1) : p.Prime := by
  have h2e_ge2 : 2 ≤ 2 ^ e := Nat.le_self_pow (by omega) 2
  have hp2 : 2 ≤ p := by nlinarith
  have hp_odd : p % 2 = 1 := by
    have h2e : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := h2e
    have hp' : p = 2 * (k * m) + 1 := by rw [hp, hm]; ring
    omega
  rw [Nat.prime_def_minFac]
  refine ⟨hp2, ?_⟩
  by_contra hne
  let q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_sq : q * q ≤ p := by
    have hnotp : ¬ p.Prime := fun hpr => hne hpr.minFac_eq
    simpa [sq, q] using Nat.minFac_sq_le_self (by omega) hnotp
  have hq_ne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hq_dvd
    omega
  have hq_gt2 : 2 < q := by
    have := hq_prime.two_le
    omega
  have : Fact q.Prime := ⟨hq_prime⟩
  let x : ZMod q := (g : ZMod q)
  have hx_half : x ^ (k * 2 ^ (e - 1)) = -1 := by
    have hdvd_p : p ∣ g ^ (k * 2 ^ (e - 1)) + 1 := by
      refine ⟨g ^ (k * 2 ^ (e - 1)) / p + 1, ?_⟩
      have hdm := Nat.div_add_mod (g ^ (k * 2 ^ (e - 1))) p
      rw [hg] at hdm
      have : p * (g ^ (k * 2 ^ (e - 1)) / p + 1) = p * (g ^ (k * 2 ^ (e - 1)) / p) + p := by ring
      omega
    have hdvd_q : q ∣ g ^ (k * 2 ^ (e - 1)) + 1 := dvd_trans hq_dvd hdvd_p
    have h0 : ((g ^ (k * 2 ^ (e - 1)) + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_q
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hx_full : x ^ (k * 2 ^ e) = 1 := by
    have he_eq : k * 2 ^ e = (k * 2 ^ (e - 1)) * 2 := by
      have hpow : 2 ^ e = 2 ^ (e - 1) * 2 := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      rw [hpow]
      ring
    rw [he_eq, pow_mul, hx_half]
    ring
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    have hpos : k * 2 ^ e ≠ 0 := by positivity
    rw [hx0, zero_pow hpos] at hx_full
    exact zero_ne_one hx_full
  have hord_dvd : orderOf x ∣ k * 2 ^ e := orderOf_dvd_of_pow_eq_one hx_full
  have hord_ndvd : ¬ orderOf x ∣ k * 2 ^ (e - 1) := by
    intro hd
    have h1 : x ^ (k * 2 ^ (e - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hx_half] at h1
    have h2 : (2 : ZMod q) = 0 := by
      have : (-1 : ZMod q) - 1 = 0 := by rw [h1, sub_self]
      linear_combination -this
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have := Nat.le_of_dvd (by omega) hq2
    omega
  have hcop : Nat.Coprime k (2 ^ e) :=
    Nat.Coprime.pow_right e (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hk_odd))
  have hsplit : orderOf x ∣ Nat.gcd (orderOf x) k * Nat.gcd (orderOf x) (2 ^ e) := by
    have hmul := Nat.Coprime.gcd_mul (orderOf x) hcop
    rw [← hmul]
    exact Nat.dvd_gcd dvd_rfl hord_dvd
  have hpow_dvd : Nat.gcd (orderOf x) (2 ^ e) ∣ 2 ^ e := Nat.gcd_dvd_right _ _
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hpow_dvd
  have hj_ge : e ≤ j := by
    by_contra hj_lt
    have hj_pred : j ≤ e - 1 := by omega
    have h2j : 2 ^ j ∣ 2 ^ (e - 1) := Nat.pow_dvd_pow 2 hj_pred
    have hdvd_prev : orderOf x ∣ k * 2 ^ (e - 1) :=
      dvd_trans hsplit (by rw [hj_eq]; exact mul_dvd_mul (Nat.gcd_dvd_right _ _) h2j)
    exact hord_ndvd hdvd_prev
  have hj_is_e : j = e := le_antisymm hj_le hj_ge
  have h2e_dvd_ord : 2 ^ e ∣ orderOf x := by
    rw [← hj_is_e, ← hj_eq]
    exact Nat.gcd_dvd_left _ _
  have hord_dvd_q : orderOf x ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx_ne0)
  have h2e_dvd_q : 2 ^ e ∣ q - 1 := dvd_trans h2e_dvd_ord hord_dvd_q
  have h2e_lt_q : 2 ^ e < q := by
    have := Nat.le_of_dvd (by omega) h2e_dvd_q
    omega
  have hp_lt_qq : p < q * q := by nlinarith
  omega

private def ladder : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (12289, 3, 12, 11),
    (15361, 15, 10, 7),
    (18433, 9, 11, 5),
    (23297, 91, 8, 3),
    (26881, 105, 8, 11),
    (32257, 63, 9, 5),
    (40961, 5, 13, 3),
    (51713, 101, 9, 3),
    (67073, 131, 9, 3),
    (87553, 171, 9, 5),
    (115201, 225, 9, 13),
    (151553, 37, 12, 3),
    (188417, 23, 13, 3),
    (251393, 491, 9, 3),
    (331777, 81, 12, 5),
    (430081, 105, 12, 13),
    (577537, 141, 12, 5),
    (796673, 389, 11, 3),
    (1103873, 539, 11, 3),
    (1546241, 755, 11, 3),
    (2148353, 1049, 11, 3),
    (3053569, 1491, 11, 11),
    (4366337, 533, 13, 3),
    (6320129, 1543, 12, 3),
    (9220097, 2251, 12, 3),
    (13631489, 13, 20, 3),
    (20316161, 155, 17, 3),
    (30547969, 3729, 13, 17),
    (46497793, 1419, 15, 5),
    (71434241, 545, 17, 3),
    (110952449, 1693, 16, 3),
    (173867009, 2653, 16, 3),
    (276037633, 1053, 18, 5),
    (443252737, 13527, 15, 5),
    (720240641, 5495, 17, 3),
    (1184432129, 18073, 16, 3),
    (1969487873, 7513, 18, 3),
    (3318743041, 3165, 20, 7),
    (5661130753, 43191, 17, 5),
    (9789112321, 74685, 17, 11),
    (17154048001, 130875, 17, 7),
    (30477647873, 116263, 18, 3),
    (54914449409, 104741, 19, 3),
    (100373364737, 191447, 19, 3),
    (186179911681, 177555, 20, 17),
    (350597677057, 83589, 22, 5),
    (670471028737, 639411, 20, 5),
    (1302645964801, 310575, 22, 7),
    (2572198871041, 153315, 24, 11) ]

private def checkStep (c : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p, k, e, g) := t
  decide (c < p) &&
  decide (1 ≤ e) &&
  decide (1 ≤ k) &&
  decide (k < 2 ^ e) &&
  decide (k % 2 = 1) &&
  decide (p = k * 2 ^ e + 1) &&
  decide (k * 2 ^ (e - 1) < 2 ^ 44) &&
  decide (powModAux 44 g (k * 2 ^ (e - 1)) p = p - 1) &&
  decide ((p - 1) ^ 41 < c ^ 42)

private def checkLadder : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | c, [] => decide (2 ^ 41 ≤ c)
  | c, t :: rest => checkStep c t && checkLadder t.1 rest

private theorem ladder_ok : checkLadder 10000 ladder = true := by
  decide +kernel

private theorem exists_prime_from_ladder :
    ∀ (c : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)),
      checkLadder c L = true →
      ∀ a : ℕ, c ≤ a → a < 2 ^ 41 →
      ∃ p : ℕ, p.Prime ∧ a < p ∧ (p - 1) ^ 41 < a ^ 42 := by
  intro c L
  induction L generalizing c with
  | nil =>
    intro h a hca ha
    simp only [checkLadder, decide_eq_true_eq] at h
    omega
  | cons t rest ih =>
    rcases t with ⟨p, k, e, g⟩
    intro h a hca ha
    simp only [checkLadder, Bool.and_eq_true] at h
    obtain ⟨hs, hr⟩ := h
    by_cases hap : a < p
    · simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨_, he⟩, hk1⟩, hk2⟩, hkodd⟩, hp⟩, hlt44⟩, hpow⟩, hgap⟩
      rw [powModAux_eq 44 g (k * 2 ^ (e - 1)) p hlt44] at hpow
      have hprime : p.Prime := proth_prime he hk1 hk2 hkodd hp hpow
      have hca42 : c ^ 42 ≤ a ^ 42 := Nat.pow_le_pow_left hca 42
      exact ⟨p, hprime, hap, lt_of_lt_of_le hgap hca42⟩
    · exact ih p hr a (by omega) ha

private theorem exists_prime_gap (a : ℕ) (ha : 10000 ≤ a) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ (p - 1) ^ 41 < a ^ 42 := by
  by_cases hbig : a < 2 ^ 41
  · exact exists_prime_from_ladder 10000 ladder ladder_ok a ha hbig
  · obtain ⟨p, hp, hap, hp2a⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
    refine ⟨p, hp, hap, ?_⟩
    have h1 : p - 1 < 2 * a := by omega
    have h2 : (p - 1) ^ 41 < (2 * a) ^ 41 := Nat.pow_lt_pow_left h1 (by omega)
    have h3 : (2 * a) ^ 41 = 2 ^ 41 * a ^ 41 := Nat.mul_pow 2 a 41
    have h4 : 2 ^ 41 * a ^ 41 ≤ a * a ^ 41 := Nat.mul_le_mul_right (a ^ 41) (by omega)
    have h5 : a * a ^ 41 = a ^ 42 := by ring
    omega

end Erdos458H3

theorem OMA.solution : OMA.R_Erdos458_erdos_458_R1_H2_R1.H3 := by
  intro k a b ha
  have hinf : Set.Infinite {n : ℕ | _root_.Prime n} := by
    simpa only [← Nat.prime_iff] using Nat.infinite_setOfPred_prime
  obtain ⟨p, hp_nat, hap, hgap⟩ := Erdos458H3.exists_prime_gap a ha
  have hp : _root_.Prime p := Nat.prime_iff.mp hp_nat
  have hmono : StrictMono (Nat.nth (_root_.Prime : ℕ → Prop)) := Nat.nth_strictMono hinf
  have hkp : k < Nat.count (_root_.Prime : ℕ → Prop) p := by
    rw [← hmono.lt_iff_lt, Nat.nth_count hp]
    exact hap
  have hnext_le : (k + 1).nth (_root_.Prime : ℕ → Prop) ≤ p := by
    have hle : k + 1 ≤ Nat.count (_root_.Prime : ℕ → Prop) p := hkp
    simpa only [Nat.nth_count hp] using hmono.monotone hle
  have hb_le : b ≤ p - 1 := by
    dsimp only [b]
    omega
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hb_le 41) hgap
