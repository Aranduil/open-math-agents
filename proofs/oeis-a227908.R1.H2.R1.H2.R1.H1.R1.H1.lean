import OMAReductions.R_oeis_a227908_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a227908.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a227908.R1.H2.R1.H2.R1.H1.R1
-- Credit: @huurou

namespace OMA.P_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H1

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, m, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      powModAux fuel m ((base * base) % m) (exp / 2) acc'

private def powMod (m a e : ℕ) : ℕ :=
  powModAux 50 m (a % m) e (1 % m)

private theorem powModAux_modEq :
    ∀ (fuel m base exp acc : ℕ), exp < 2 ^ fuel →
      powModAux fuel m base exp acc ≡ acc * base ^ exp [MOD m]
  | 0, m, base, exp, acc, hexp => by
    have h0 : exp = 0 := by omega
    subst h0
    simp only [powModAux, pow_zero, mul_one]
    exact Nat.ModEq.refl acc
  | fuel + 1, m, base, exp, acc, hexp => by
    unfold powModAux
    by_cases h0 : exp = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
      exact Nat.ModEq.refl acc
    · have hbeq : (exp == 0) = false := beq_false_of_ne h0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hexp
        omega
      have ih := powModAux_modEq fuel m ((base * base) % m) (exp / 2)
        (if exp % 2 == 1 then (acc * base) % m else acc) hhalf
      have hsq : ((base * base) % m) ^ (exp / 2) ≡ (base * base) ^ (exp / 2) [MOD m] :=
        (Nat.mod_modEq (base * base) m).pow (exp / 2)
      have hpow : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
        rw [← sq, ← pow_mul]
      by_cases hodd : exp % 2 = 1
      · have h1 : (exp % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [h1, ↓reduceIte] at ih ⊢
        have hacc : (acc * base) % m ≡ acc * base [MOD m] := Nat.mod_modEq (acc * base) m
        have hmul := ih.trans (hacc.mul hsq)
        rw [hpow, mul_assoc, ← pow_succ'] at hmul
        have hexp_eq : 2 * (exp / 2) + 1 = exp := by omega
        rwa [hexp_eq] at hmul
      · have h1 : (exp % 2 == 1) = false := beq_false_of_ne hodd
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        have hmul := ih.trans ((Nat.ModEq.refl acc).mul hsq)
        rw [hpow] at hmul
        have hexp_eq : 2 * (exp / 2) = exp := by omega
        rwa [hexp_eq] at hmul

private theorem powMod_modEq (m a e : ℕ) (he : e < 2 ^ 50) :
    powMod m a e ≡ a ^ e [MOD m] := by
  unfold powMod
  have h1 := powModAux_modEq 50 m (a % m) e (1 % m) he
  have h2 : (1 % m) * (a % m) ^ e ≡ 1 * a ^ e [MOD m] :=
    (Nat.mod_modEq 1 m).mul ((Nat.mod_modEq a m).pow e)
  simpa using h1.trans h2

private def gcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if b == 0 then a
    else gcdAux fuel b (a % b)

private theorem gcdAux_dvd :
    ∀ (fuel a b p : ℕ), p ∣ a → p ∣ b → p ∣ gcdAux fuel a b
  | 0, _, _, _, _, _ => dvd_zero _
  | fuel + 1, a, b, p, ha, hb => by
    unfold gcdAux
    by_cases h0 : b = 0
    · subst h0
      simp [ha]
    · have hbeq : (b == 0) = false := beq_false_of_ne h0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact gcdAux_dvd fuel b (a % b) p hb ((Nat.dvd_mod_iff hb).mpr ha)

private def noDivAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if n < d * d then true
    else if n % d == 0 then false
    else noDivAux fuel n (d + 2)

private theorem noDivAux_sound :
    ∀ (fuel n d : ℕ), d % 2 = 1 → noDivAux fuel n d = true →
      ∀ k, d ≤ k → k % 2 = 1 → k * k ≤ n → ¬ (k ∣ n)
  | 0, _, _, _, h, _, _, _, _, _ => by simp [noDivAux] at h
  | fuel + 1, n, d, hd, h, k, hdk, hkodd, hksq, hkdvd => by
    unfold noDivAux at h
    split at h
    · nlinarith
    · split at h
      · cases h
      · rename_i hlt hmod
        have hndiv : n % d ≠ 0 := by
          intro heq
          exact hmod (beq_iff_eq.mpr heq)
        by_cases hkd : k = d
        · subst hkd
          exact hndiv (Nat.mod_eq_zero_of_dvd hkdvd)
        · exact noDivAux_sound fuel n (d + 2) (by omega) h k (by omega) hkodd hksq hkdvd

private def isSmallPrime (n : ℕ) : Bool :=
  if n == 2 then true
  else if n < 2 then false
  else if n % 2 == 0 then false
  else noDivAux 100 n 3

private theorem isSmallPrime_sound (n : ℕ) (h : isSmallPrime n = true) : n.Prime := by
  unfold isSmallPrime at h
  by_cases h2 : n = 2
  · subst h2
    exact Nat.prime_two
  · have h2b : (n == 2) = false := beq_false_of_ne h2
    rw [h2b] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hge2
      split at h
      · cases h
      · rename_i hmod2
        have hodd : n % 2 ≠ 0 := by
          intro heq
          exact hmod2 (beq_iff_eq.mpr heq)
        have hn1 : n ≠ 1 := by omega
        have hp : n.minFac.Prime := Nat.minFac_prime hn1
        have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
        by_cases hpn : n.minFac = n
        · rwa [← hpn]
        · have hsq : n.minFac * n.minFac ≤ n := by
            have hnotp : ¬n.Prime := fun hpr => hpn (Nat.Prime.minFac_eq hpr)
            have := Nat.minFac_sq_le_self (n := n) (by omega) hnotp
            simpa [sq] using this
          exfalso
          rcases hp.eq_two_or_odd with hp2 | hpodd
          · rw [hp2] at hpdvd
            exact hodd (Nat.mod_eq_zero_of_dvd hpdvd)
          · have hp3 : 3 ≤ n.minFac := by
              have := hp.two_le
              omega
            exact noDivAux_sound 100 n 3 (by decide) h n.minFac hp3 hpodd hsq hpdvd

private inductive PCert where
  | small (n : ℕ)
  | pock (n a F : ℕ) (factors : List (PCert × ℕ))

private def PCert.val : PCert → ℕ
  | .small n => n
  | .pock n _ _ _ => n

private def prodPow : List (PCert × ℕ) → ℕ
  | [] => 1
  | (c, e) :: rest => c.val ^ e * prodPow rest

private def checkFactors (checkSub : PCert → Bool) (n a : ℕ) : List (PCert × ℕ) → Bool
  | [] => true
  | (c, _) :: rest =>
    let l := c.val
    let y := powMod n a ((n - 1) / l)
    1 ≤ y && gcdAux 70 (y - 1) n == 1 && checkSub c && checkFactors checkSub n a rest

private def checkCert : ℕ → PCert → Bool
  | 0, _ => false
  | _ + 1, .small n => isSmallPrime n
  | fuel + 1, .pock n a F factors =>
    1 < n && n < 1125899906842624 && n < F * F &&
    (n - 1) % F == 0 &&
    powMod n a (n - 1) == 1 &&
    prodPow factors == F &&
    checkFactors (checkCert fuel) n a factors

private theorem coprime_of_no_common_prime (F m : ℕ)
    (h : ∀ l, l.Prime → l ∣ m → ¬ (l ∣ F)) : Nat.Coprime F m := by
  by_contra hnc
  have hg1 : Nat.gcd F m ≠ 1 := hnc
  set g := Nat.gcd F m
  have hmin : g.minFac.Prime := Nat.minFac_prime hg1
  have hgdvd : g.minFac ∣ g := Nat.minFac_dvd g
  exact h g.minFac hmin (dvd_trans hgdvd (Nat.gcd_dvd_right F m)) (dvd_trans hgdvd (Nat.gcd_dvd_left F m))

private theorem pocklington_core (n a F : ℕ) (hn : 1 < n) (hn50 : n < 2 ^ 50)
    (hFsq : n < F * F) (hFdvd : F ∣ n - 1)
    (hpow1 : powMod n a (n - 1) = 1)
    (hstep : ∀ l, l.Prime → l ∣ F →
      let y := powMod n a ((n - 1) / l)
      1 ≤ y ∧ gcdAux 70 (y - 1) n = 1) :
    n.Prime := by
  have hn1 : n ≠ 1 := by omega
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (a : ZMod p)
  have hxpow : x ^ (n - 1) = 1 := by
    have h1 : powMod n a (n - 1) ≡ a ^ (n - 1) [MOD n] := powMod_modEq n a (n - 1) (by omega)
    rw [hpow1] at h1
    have h2 : 1 ≡ a ^ (n - 1) [MOD p] := h1.of_dvd hpdvd
    have h3 : ((1 : ℕ) : ZMod p) = ((a ^ (n - 1) : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff 1 (a ^ (n - 1)) p).mpr h2
    simpa [x] using h3.symm
  have hxne : x ≠ 0 := by
    intro hx0
    have hpos : n - 1 ≠ 0 := by omega
    rw [hx0, zero_pow hpos] at hxpow
    exact zero_ne_one hxpow
  set d := orderOf x
  have hd_dvd_n1 : d ∣ n - 1 := orderOf_dvd_of_pow_eq_one hxpow
  have hd_dvd_p1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hxne)
  rcases hd_dvd_n1 with ⟨m, hm⟩
  have hF_cop_m : Nat.Coprime F m := by
    apply coprime_of_no_common_prime F m
    intro l hl hlm hlF
    have ⟨hy1, hgcd⟩ := hstep l hl hlF
    set y := powMod n a ((n - 1) / l)
    rcases hlm with ⟨k, hk⟩
    have hdiv : (n - 1) / l = d * k := by
      have hmul : n - 1 = d * k * l := by
        rw [hm, hk]
        ring
      rw [hmul]
      exact Nat.mul_div_cancel (d * k) hl.pos
    have hxdiv : x ^ ((n - 1) / l) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have hy_mod : y ≡ a ^ ((n - 1) / l) [MOD n] :=
      powMod_modEq n a ((n - 1) / l) (by
        have : (n - 1) / l ≤ n - 1 := Nat.div_le_self _ _
        omega)
    have hy_modp : y ≡ a ^ ((n - 1) / l) [MOD p] := hy_mod.of_dvd hpdvd
    have hy_cast : (y : ZMod p) = 1 := by
      have h3 : (y : ZMod p) = ((a ^ ((n - 1) / l) : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff y (a ^ ((n - 1) / l)) p).mpr hy_modp
      simpa [x, hxdiv] using h3
    have hy1_cast : ((y - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hy1, hy_cast, Nat.cast_one, sub_self]
    have hp_dvd_y1 : p ∣ y - 1 := (ZMod.natCast_eq_zero_iff (y - 1) p).mp hy1_cast
    have hp_dvd_1 : p ∣ 1 := by
      rw [← hgcd]
      exact gcdAux_dvd 70 (y - 1) n p hp_dvd_y1 hpdvd
    exact hp.not_dvd_one hp_dvd_1
  have hF_dvd_d : F ∣ d := by
    rw [hm] at hFdvd
    exact hF_cop_m.dvd_of_dvd_mul_right hFdvd
  have hF_dvd_p1 : F ∣ p - 1 := dvd_trans hF_dvd_d hd_dvd_p1
  have hp1_pos : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hF_le_p1 : F ≤ p - 1 := Nat.le_of_dvd hp1_pos hF_dvd_p1
  have hFp : F < p := by omega
  by_contra hnotprime
  have hsq : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnotprime
    simpa [p, sq] using this
  nlinarith

private theorem checkFactors_sound (checkSub : PCert → Bool)
    (hsub : ∀ c, checkSub c = true → c.val.Prime) (n a : ℕ) :
    ∀ (fs : List (PCert × ℕ)), checkFactors checkSub n a fs = true →
      ∀ l, l.Prime → l ∣ prodPow fs →
        let y := powMod n a ((n - 1) / l)
        1 ≤ y ∧ gcdAux 70 (y - 1) n = 1
  | [], _, l, hl, hldvd => by
    simp [prodPow] at hldvd
    exact absurd hldvd hl.ne_one
  | (c, e) :: rest, hcf, l, hl, hldvd => by
    unfold checkFactors at hcf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcf
    rcases hcf with ⟨⟨⟨hy1, hgcd⟩, hc⟩, hrest⟩
    simp only [prodPow] at hldvd
    rcases hl.dvd_mul.mp hldvd with hpow | htail
    · have hlc : l ∣ c.val := hl.dvd_of_dvd_pow hpow
      have hcprime : c.val.Prime := hsub c hc
      have heq : l = c.val := (Nat.prime_dvd_prime_iff_eq hl hcprime).mp hlc
      subst heq
      exact ⟨hy1, hgcd⟩
    · exact checkFactors_sound checkSub hsub n a rest hrest l hl htail

private theorem checkCert_sound : ∀ (fuel : ℕ) (c : PCert), checkCert fuel c = true → c.val.Prime
  | 0, _, h => by simp [checkCert] at h
  | _ + 1, .small n, h => isSmallPrime_sound n h
  | fuel + 1, .pock n a F factors, h => by
    unfold checkCert at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hn, hn50⟩, hFsq⟩, hFdvd⟩, hpow1⟩, hprod⟩, hfac⟩
    apply pocklington_core n a F hn (by omega) hFsq (Nat.dvd_of_mod_eq_zero hFdvd) hpow1
    intro l hl hlF
    rw [← hprod] at hlF
    exact checkFactors_sound (checkCert fuel) (checkCert_sound fuel) n a factors hfac l hl hlF

private structure Entry where
  p : ℕ
  qCert : PCert
  rCert : PCert

private def checkEntry (n : ℕ) (e : Entry) : Bool :=
  isSmallPrime e.p &&
  (e.p + e.qCert.val == 2 * n) &&
  ((e.p - 1) * (e.p - 1) + e.qCert.val * e.qCert.val == e.rCert.val) &&
  checkCert 10 e.qCert &&
  checkCert 10 e.rCert

private theorem checkEntry_sound (n : ℕ) (e : Entry) (h : checkEntry n e = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime := by
  unfold checkEntry at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hp, hsum⟩, hr⟩, hq⟩, hrc⟩
  refine ⟨e.p, e.qCert.val, isSmallPrime_sound e.p hp, checkCert_sound 10 e.qCert hq, hsum, ?_⟩
  have hsq : (e.p - 1) ^ 2 + e.qCert.val ^ 2 = e.rCert.val := by
    simpa [sq] using hr
  rw [hsq]
  exact checkCert_sound 10 e.rCert hrc

private def checkRange : ℕ → List Entry → Bool
  | _, [] => true
  | n, e :: rest => checkEntry n e && checkRange (n + 1) rest

private theorem checkRange_sound :
    ∀ (xs : List Entry) (start n : ℕ),
      checkRange start xs = true →
      start ≤ n → n < start + xs.length →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime
  | [], start, n, _, hlo, hhi => by simp at hhi; omega
  | e :: rest, start, n, h, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : n = start
    · subst heq
      exact checkEntry_sound n e h.1
    · exact checkRange_sound rest (start + 1) n h.2 (by omega) (by simp at hhi; omega)

private def checkChunk (start len : ℕ) (xs : List Entry) : Bool :=
  (xs.length == len) && checkRange start xs

private theorem checkChunk_sound (start len : ℕ) (xs : List Entry)
    (h : checkChunk start len xs = true) (n : ℕ) (hlo : start ≤ n) (hhi : n < start + len) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime := by
  unfold checkChunk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact checkRange_sound xs start n h.2 hlo (by omega)

private def table0 : List Entry := [
  ⟨2819, .pock 1997183 2 3947 [(.small 3947, 1)], .pock 3988747876613 2 2022691621 [(.pock 2022691621 2 46117 [(.small 431, 1), (.small 107, 1)], 1)]⟩,
  ⟨761, .pock 1999243 3 3483 [(.small 3, 4), (.small 43, 1)], .pock 3996973150649 2 29443199 [(.pock 29443199 2 774821 [(.pock 774821 2 2039 [(.small 2039, 1)], 1)], 1)]⟩,
  ⟨787, .pock 1999219 2 25631 [(.small 19, 2), (.small 71, 1)], .pock 3996877227757 2 6373507 [(.small 1277, 1), (.small 31, 1), (.small 23, 1), (.small 7, 1)]⟩,
  ⟨3257, .pock 1996751 5 20375 [(.small 163, 1), (.small 5, 3)], .pock 3987025157537 3 4057376 [(.small 1231, 1), (.small 103, 1), (.small 2, 5)]⟩,
  ⟨211, .pock 1999799 2 3257 [(.small 3257, 1)], .pock 3999196084501 2 17425691 [(.pock 17425691 2 1742569 [(.small 3881, 1), (.small 449, 1)], 1)]⟩,
  ⟨571, .pock 1999441 2 2777 [(.small 2777, 1)], .pock 3997764637381 2 7525629 [(.small 1753, 1), (.small 3, 4), (.small 53, 1)]⟩,
  ⟨3671, .pock 1996343 2 998171 [(.small 1373, 1), (.small 727, 1)], .pock 3985398842549 2 1751053973 [(.pock 1751053973 2 198893 [(.small 1931, 1), (.small 103, 1)], 1)]⟩,
  ⟨163, .pock 1999853 2 1901 [(.small 1901, 1)], .pock 3999412047853 2 140094299 [(.pock 140094299 2 366739 [(.small 1427, 1), (.small 257, 1)], 1)]⟩,
  ⟨577, .pock 1999441 2 2777 [(.small 2777, 1)], .pock 3997764644257 5 41424608 [(.small 593, 1), (.small 59, 1), (.small 37, 1), (.small 2, 5)]⟩,
  ⟨2153, .pock 1997867 2 1787 [(.small 1787, 1)], .pock 3991477180793 2 4566197 [(.small 3559, 1), (.small 1283, 1)]⟩,
  ⟨1609, .pock 1998413 2 38431 [(.pock 38431 2 549 [(.small 61, 1), (.small 3, 2)], 1)], .pock 3993657104233 2 538519027 [(.small 1301, 1), (.small 1153, 1), (.small 359, 1)]⟩,
  ⟨18061, .pock 1981963 2 36703 [(.small 17, 2), (.small 127, 1)], .pock 3928503496969 2 1992069 [(.small 569, 1), (.small 389, 1), (.small 3, 2)]⟩,
  ⟨227, .pock 1999799 2 3257 [(.small 3257, 1)], .pock 3999196091477 2 73769573 [(.pock 73769573 2 18442393 [(.pock 18442393 2 10823 [(.small 137, 1), (.small 79, 1)], 1)], 1)]⟩,
  ⟨461, .pock 1999567 2 12343 [(.pock 12343 2 121 [(.small 11, 2)], 1)], .pock 3998268399089 2 61053451 [(.small 1091, 1), (.small 523, 1), (.small 107, 1)]⟩,
  ⟨1753, .pock 1998277 2 23789 [(.pock 23789 2 313 [(.small 313, 1)], 1)], .pock 3993114038233 5 11627528 [(.small 1861, 1), (.small 71, 1), (.small 11, 1), (.small 2, 3)]⟩,
  ⟨4349, .pock 1995683 2 76757 [(.pock 76757 2 619 [(.small 619, 1)], 1)], .pock 3982769541593 3 10318136 [(.small 1163, 1), (.small 1109, 1), (.small 2, 3)]⟩,
  ⟨181, .pock 1999853 2 1901 [(.small 1901, 1)], .pock 3999412054009 19 7665336 [(.small 227, 1), (.small 67, 1), (.small 3, 2), (.small 2, 3), (.small 7, 1)]⟩,
  ⟨67, .pock 1999969 2 20833 [(.small 251, 1), (.small 83, 1)], .pock 3999876005317 6 5426364 [(.small 503, 1), (.small 31, 1), (.small 29, 1), (.small 2, 2), (.small 3, 1)]⟩,
  ⟨2687, .pock 1997351 2 39947 [(.small 929, 1), (.small 43, 1)], .pock 3989418231797 2 2379827 [(.small 599, 1), (.small 137, 1), (.small 29, 1)]⟩,
  ⟨1201, .pock 1998839 2 2287 [(.small 2287, 1)], .pock 3995358787921 2 13036279 [(.small 3881, 1), (.small 3359, 1)]⟩,
  ⟨1861, .pock 1998181 2 11101 [(.small 653, 1), (.small 17, 1)], .pock 3992730768361 7 2103768 [(.small 479, 1), (.small 61, 1), (.small 3, 2), (.small 2, 3)]⟩,
  ⟨3701, .pock 1996343 2 998171 [(.small 1373, 1), (.small 727, 1)], .pock 3985399063649 3 6719392 [(.small 3559, 1), (.small 59, 1), (.small 2, 5)]⟩,
  ⟨1307, .pock 1998739 2 15863 [(.small 547, 1), (.small 29, 1)], .pock 3994959295757 2 114494993 [(.pock 114494993 3 11344 [(.small 709, 1), (.small 2, 4)], 1)]⟩,
  ⟨181, .pock 1999867 2 30301 [(.small 193, 1), (.small 157, 1)], .pock 3999468050089 11 8100008 [(.small 1327, 1), (.small 109, 1), (.small 2, 3), (.small 7, 1)]⟩,
  ⟨1481, .pock 1998569 2 1747 [(.small 1747, 1)], .pock 3994280238161 2 86531201 [(.pock 86531201 3 494464 [(.small 3863, 1), (.small 2, 7)], 1)]⟩,
  ⟨2029, .pock 1998023 2 76847 [(.pock 76847 2 499 [(.small 499, 1)], 1)], .pock 3992100021313 5 3654976 [(.small 191, 1), (.small 2, 6), (.small 23, 1), (.small 13, 1)]⟩,
  ⟨2281, .pock 1997773 2 23783 [(.small 1399, 1), (.small 17, 1)], .pock 3991102157929 7 2630968 [(.small 911, 1), (.small 19, 2), (.small 2, 3)]⟩,
  ⟨449, .pock 1999607 2 142829 [(.small 613, 1), (.small 233, 1)], .pock 3998428355153 2 3245477561 [(.pock 303571 2 3373 [(.small 3373, 1)], 1), (.pock 10691 2 1069 [(.small 1069, 1)], 1)]⟩,
  ⟨1051, .pock 1999007 2 5233 [(.pock 5233 2 109 [(.small 109, 1)], 1)], .pock 3996030088549 2 10380701 [(.pock 10380701 2 9437 [(.pock 9437 2 337 [(.small 337, 1)], 1)], 1)]⟩,
  ⟨241, .pock 1999819 2 111101 [(.small 461, 1), (.small 241, 1)], .pock 3999276090361 3 8385633 [(.small 2267, 1), (.small 137, 1), (.small 3, 3)]⟩,
  ⟨3581, .pock 1996481 3 23488 [(.small 367, 1), (.small 2, 6)], .pock 3985949199761 2 196934249 [(.small 107, 2), (.small 167, 1), (.small 103, 1)]⟩,
  ⟨1931, .pock 1998133 2 166511 [(.small 619, 1), (.small 269, 1)], .pock 3992539210589 2 14058236657 [(.pock 14058236657 3 1201456 [(.small 1231, 1), (.small 61, 1), (.small 2, 4)], 1)]⟩,
  ⟨73, .pock 1999993 2 83333 [(.small 499, 1), (.small 167, 1)], .pock 3999972005233 5 2835056 [(.small 1489, 1), (.small 17, 1), (.small 2, 4), (.small 7, 1)]⟩,
  ⟨1307, .pock 1998761 2 49969 [(.small 467, 1), (.small 107, 1)], .pock 3995047240757 2 8826961 [(.small 3631, 1), (.small 17, 1), (.small 13, 1), (.small 11, 1)]⟩,
  ⟨271, .pock 1999799 2 3257 [(.small 3257, 1)], .pock 3999196113301 2 3109553 [(.pock 3109553 2 1783 [(.small 1783, 1)], 1)]⟩,
  ⟨2971, .pock 1997101 2 7925 [(.small 317, 1), (.small 5, 2)], .pock 3988421225101 3 7017075 [(.small 2399, 1), (.small 5, 2), (.small 13, 1), (.small 3, 2)]⟩,
  ⟨6521, .pock 1993553 2 11327 [(.small 241, 1), (.small 47, 1)], .pock 3974296074209 2 4006346849 [(.pock 4006346849 6 178528 [(.small 797, 1), (.small 2, 5), (.small 7, 1)], 1)]⟩,
  ⟨223, .pock 1999853 2 1901 [(.small 1901, 1)], .pock 3999412070893 10 3811563 [(.small 67, 1), (.small 7, 2), (.small 43, 1), (.small 3, 3)]⟩,
  ⟨6451, .pock 1993627 2 36919 [(.pock 36919 2 293 [(.small 293, 1)], 1)], .pock 3974590217629 2 3250369 [(.small 619, 1), (.small 89, 1), (.small 59, 1)]⟩,
  ⟨5651, .pock 1994429 2 2531 [(.small 2531, 1)], .pock 3977778958541 3 7457683 [(.small 3803, 1), (.small 53, 1), (.small 37, 1)]⟩,
  ⟨1049, .pock 1999033 2 11899 [(.small 163, 1), (.small 73, 1)], .pock 3996134033393 3 30043184 [(.small 3733, 1), (.small 503, 1), (.small 2, 4)]⟩,
  ⟨571, .pock 1999513 2 9257 [(.pock 9257 2 1157 [(.small 89, 1), (.small 13, 1)], 1)], .pock 3998052562069 2 2781223 [(.small 1949, 1), (.small 1427, 1)]⟩,
  ⟨2087, .pock 1997999 2 5581 [(.pock 5581 3 279 [(.small 31, 1), (.small 3, 2)], 1)], .pock 3992004355397 2 101536381 [(.pock 101536381 2 51281 [(.small 2699, 1), (.small 19, 1)], 1)]⟩,
  ⟨7, .pock 2000081 2 25001 [(.small 1087, 1), (.small 23, 1)], .pock 4000324006597 2 4649831 [(.small 1471, 1), (.small 109, 1), (.small 29, 1)]⟩,
  ⟨3331, .pock 1996759 2 36977 [(.small 359, 1), (.small 103, 1)], .pock 3987057592981 2 95888831 [(.pock 95888831 2 259159 [(.pock 259159 2 919 [(.small 919, 1)], 1)], 1)]⟩,
  ⟨3089, .pock 1997003 2 2129 [(.small 2129, 1)], .pock 3988030517753 3 2327096 [(.small 241, 1), (.small 71, 1), (.small 17, 1), (.small 2, 3)]⟩,
  ⟨101, .pock 1999993 2 83333 [(.small 499, 1), (.small 167, 1)], .pock 3999972010049 3 6315968 [(.small 83, 1), (.small 2, 6), (.small 41, 1), (.small 29, 1)]⟩,
  ⟨1063, .pock 1999033 2 11899 [(.small 163, 1), (.small 73, 1)], .pock 3996134062933 2 2991181 [(.small 1873, 1), (.small 1597, 1)]⟩,
  ⟨4007, .pock 1996091 2 6439 [(.small 137, 1), (.small 47, 1)], .pock 3984395328317 2 2857244 [(.small 2389, 1), (.small 23, 1), (.small 13, 1), (.small 2, 2)]⟩,
  ⟨281, .pock 1999819 2 111101 [(.small 461, 1), (.small 241, 1)], .pock 3999276111161 2 71569007 [(.pock 71569007 2 606517 [(.small 797, 1), (.small 761, 1)], 1)]⟩
]

private theorem chunk0_ok : checkChunk 1000001 50 table0 = true := by
  decide +kernel

private def table1 : List Entry := [
  ⟨109, .pock 1999993 2 83333 [(.small 499, 1), (.small 167, 1)], .pock 3999972011713 5 30546496 [(.small 2473, 1), (.small 193, 1), (.small 2, 6)]⟩,
  ⟨6911, .pock 1993193 2 3413 [(.small 3413, 1)], .pock 3972866083349 2 171866503 [(.small 2969, 1), (.small 541, 1), (.small 107, 1)]⟩,
  ⟨887, .pock 1999219 2 25631 [(.small 19, 2), (.small 71, 1)], .pock 3996877394957 2 23237659273 [(.pock 23237659273 2 238423 [(.pock 238423 2 503 [(.small 503, 1)], 1)], 1)]⟩,
  ⟨2377, .pock 1997731 2 7399 [(.small 151, 1), (.small 7, 2)], .pock 3990934793737 2 54183431 [(.pock 54183431 2 774049 [(.small 2473, 1), (.small 313, 1)], 1)]⟩,
  ⟨2243, .pock 1997867 2 1787 [(.small 1787, 1)], .pock 3991477576253 2 693446417 [(.pock 693446417 3 26416 [(.small 127, 1), (.small 2, 4), (.small 13, 1)], 1)]⟩,
  ⟨29, .pock 2000083 2 6803 [(.pock 6803 2 179 [(.small 179, 1)], 1)], .pock 4000332007673 3 4988984 [(.small 89, 1), (.small 7, 2), (.small 13, 1), (.small 11, 1), (.small 2, 3)]⟩,
  ⟨6481, .pock 1993633 5 34976 [(.small 1093, 1), (.small 2, 5)], .pock 3974614529089 2 3567313 [(.small 2399, 1), (.small 1487, 1)]⟩,
  ⟨1907, .pock 1998209 3 29824 [(.small 233, 1), (.small 2, 7)], .pock 3992842840517 2 2305336513 [(.pock 2305336513 2 94543 [(.pock 94543 2 2251 [(.small 2251, 1)], 1)], 1)]⟩,
  ⟨677, .pock 1999441 2 2777 [(.small 2777, 1)], .pock 3997764769457 2 4714345247 [(.pock 4714345247 3 150917 [(.small 13, 2), (.small 47, 1), (.small 19, 1)], 1)]⟩,
  ⟨571, .pock 1999549 2 55543 [(.small 829, 1), (.small 67, 1)], .pock 3998196528301 2 113908733 [(.pock 113908733 2 581167 [(.small 967, 1), (.small 601, 1)], 1)]⟩,
  ⟨491, .pock 1999631 2 199963 [(.small 557, 1), (.small 359, 1)], .pock 3998524376261 2 1979467513 [(.pock 1979467513 2 84247 [(.pock 84247 2 739 [(.small 739, 1)], 1)], 1)]⟩,
  ⟨5281, .pock 1994843 2 6353 [(.pock 6353 2 397 [(.small 397, 1)], 1)], .pock 3979426473049 2 91759511 [(.pock 91759511 2 195233 [(.small 1933, 1), (.small 101, 1)], 1)]⟩,
  ⟨523, .pock 1999603 2 10099 [(.pock 10099 2 459 [(.small 3, 3), (.small 17, 1)], 1)], .pock 3998412430093 2 2890037 [(.small 1759, 1), (.small 53, 1), (.small 31, 1)]⟩,
  ⟨1871, .pock 1998257 2 124891 [(.small 739, 1), (.small 13, 2)], .pock 3993034534949 2 47484119 [(.small 997, 1), (.small 491, 1), (.small 97, 1)]⟩,
  ⟨263, .pock 1999867 2 30301 [(.small 193, 1), (.small 157, 1)], .pock 3999468086333 2 2973244 [(.small 97, 2), (.small 79, 1), (.small 2, 2)]⟩,
  ⟨859, .pock 1999273 2 7573 [(.pock 7573 2 631 [(.small 631, 1)], 1)], .pock 3997093264693 2 14505557 [(.small 2753, 1), (.small 479, 1), (.small 11, 1)]⟩,
  ⟨10331, .pock 1989803 2 994901 [(.pock 994901 2 9949 [(.pock 9949 2 829 [(.small 829, 1)], 1)], 1)], .pock 3959422687709 2 4397033 [(.small 1429, 1), (.small 181, 1), (.small 17, 1)]⟩,
  ⟨1129, .pock 1999007 2 5233 [(.pock 5233 2 109 [(.small 109, 1)], 1)], .pock 3996030258433 2 6261329 [(.small 3613, 1), (.small 1733, 1)]⟩,
  ⟨271, .pock 1999867 2 30301 [(.small 193, 1), (.small 157, 1)], .pock 3999468090589 2 4826009 [(.small 2753, 1), (.small 1753, 1)]⟩,
  ⟨4271, .pock 1995869 2 29351 [(.small 599, 1), (.small 7, 2)], .pock 3983511298061 2 5135641 [(.small 643, 1), (.small 163, 1), (.small 7, 2)]⟩,
  ⟨149, .pock 1999993 2 83333 [(.small 499, 1), (.small 167, 1)], .pock 3999972021953 3 4857536 [(.small 1069, 1), (.small 71, 1), (.small 2, 6)]⟩,
  ⟨2011, .pock 1998133 2 166511 [(.small 619, 1), (.small 269, 1)], .pock 3992539525789 2 144720151 [(.small 1069, 1), (.small 409, 1), (.small 331, 1)]⟩,
  ⟨347, .pock 1999799 2 3257 [(.small 3257, 1)], .pock 3999196160117 2 744452003 [(.pock 744452003 2 1085207 [(.small 1229, 1), (.small 883, 1)], 1)]⟩,
  ⟨3467, .pock 1996681 2 2377 [(.small 2377, 1)], .pock 3986747028917 2 996686757229 [(.pock 996686757229 2 6414181 [(.small 3469, 1), (.small 43, 2)], 1)]⟩,
  ⟨283, .pock 1999867 2 30301 [(.small 193, 1), (.small 157, 1)], .pock 3999468097213 2 5031461 [(.small 797, 1), (.small 107, 1), (.small 59, 1)]⟩,
  ⟨641, .pock 1999511 2 3389 [(.small 3389, 1)], .pock 3998044648721 3 2635760 [(.small 701, 1), (.small 47, 1), (.small 2, 4), (.small 5, 1)]⟩,
  ⟨1231, .pock 1998923 2 1987 [(.small 1987, 1)], .pock 3995694672829 2 33780517 [(.small 647, 1), (.small 479, 1), (.small 109, 1)]⟩,
  ⟨607, .pock 1999549 2 55543 [(.small 829, 1), (.small 67, 1)], .pock 3998196570637 2 2449089 [(.small 1487, 1), (.small 61, 1), (.small 3, 3)]⟩,
  ⟨1181, .pock 1998977 3 12416 [(.small 2, 7), (.small 97, 1)], .pock 3995910438929 2 249744402433 [(.pock 249744402433 5 1529856 [(.small 2, 11), (.small 83, 1), (.small 3, 2)], 1)]⟩,
  ⟨853, .pock 1999307 2 999653 [(.pock 999653 2 3011 [(.small 3011, 1)], 1)], .pock 3997229206153 2 9689407 [(.small 7, 3), (.small 53, 1), (.small 41, 1), (.small 13, 1)]⟩,
  ⟨3061, .pock 1997101 2 7925 [(.small 317, 1), (.small 5, 2)], .pock 3988421767801 2 3011075 [(.small 2801, 1), (.small 43, 1), (.small 5, 2)]⟩,
  ⟨3881, .pock 1996283 2 3527 [(.small 3527, 1)], .pock 3985160870489 2 54448039 [(.pock 54448039 3 11178 [(.small 3, 5), (.small 23, 1), (.small 2, 1)], 1)]⟩,
  ⟨617, .pock 1999549 2 55543 [(.small 829, 1), (.small 67, 1)], .pock 3998196582857 3 2777704 [(.small 3371, 1), (.small 103, 1), (.small 2, 3)]⟩,
  ⟨6247, .pock 1993921 7 4288 [(.small 67, 1), (.small 2, 6)], .pock 3975759966757 2 13674247 [(.small 3917, 1), (.small 3491, 1)]⟩,
  ⟨5273, .pock 1994897 2 3041 [(.small 3041, 1)], .pock 3979641834593 2 124363807331 [(.pock 124363807331 2 1776625819 [(.pock 1776625819 2 421201 [(.small 59, 2), (.small 11, 2)], 1)], 1)]⟩,
  ⟨1061, .pock 1999111 2 1801 [(.small 1801, 1)], .pock 3996445913921 3 7254592 [(.small 431, 1), (.small 263, 1), (.small 2, 6)]⟩,
  ⟨751, .pock 1999423 2 111079 [(.small 983, 1), (.small 113, 1)], .pock 3997692895429 2 192455849 [(.pock 192455849 2 142349 [(.small 503, 1), (.small 283, 1)], 1)]⟩,
  ⟨2087, .pock 1998089 2 249761 [(.small 659, 1), (.small 379, 1)], .pock 3992364003317 2 3458233 [(.pock 3458233 2 48031 [(.small 1117, 1), (.small 43, 1)], 1)]⟩,
  ⟨1117, .pock 1999061 2 14279 [(.small 131, 1), (.small 109, 1)], .pock 3996246127177 2 3567287 [(.small 521, 1), (.small 167, 1), (.small 41, 1)]⟩,
  ⟨223, .pock 1999957 2 23809 [(.small 821, 1), (.small 29, 1)], .pock 3999828051133 2 10078891 [(.small 1367, 1), (.small 101, 1), (.small 73, 1)]⟩,
  ⟨2999, .pock 1997183 2 3947 [(.small 3947, 1)], .pock 3988748923493 2 52483538467 [(.pock 52483538467 2 3508727 [(.small 3307, 1), (.small 1061, 1)], 1)]⟩,
  ⟨6701, .pock 1993483 2 110749 [(.pock 110749 2 839 [(.small 839, 1)], 1)], .pock 3974019361289 2 26144864219 [(.pock 26144864219 2 235103 [(.small 11, 2), (.small 67, 1), (.small 29, 1)], 1)]⟩,
  ⟨2137, .pock 1998049 2 1601 [(.small 1601, 1)], .pock 3992204368897 5 47664128 [(.small 2, 10), (.small 523, 1), (.small 89, 1)]⟩,
  ⟨1307, .pock 1998881 3 30752 [(.small 31, 2), (.small 2, 5)], .pock 3995526957797 2 7591628 [(.small 3671, 1), (.small 47, 1), (.small 11, 1), (.small 2, 2)]⟩,
  ⟨13, .pock 2000177 2 125011 [(.small 839, 1), (.small 149, 1)], .pock 4000708031473 5 3908304 [(.small 109, 1), (.small 83, 1), (.small 3, 3), (.small 2, 4)]⟩,
  ⟨3019, .pock 1997173 2 1913 [(.small 1913, 1)], .pock 3988709100253 2 11707119 [(.small 197, 1), (.small 71, 1), (.small 31, 1), (.small 3, 3)]⟩,
  ⟨6701, .pock 1993493 2 8447 [(.pock 8447 2 103 [(.small 103, 1)], 1)], .pock 3974059231049 2 92488811 [(.small 1069, 1), (.small 359, 1), (.small 241, 1)]⟩,
  ⟨227, .pock 1999969 2 20833 [(.small 251, 1), (.small 83, 1)], .pock 3999876052037 2 219339551 [(.pock 219339551 2 55529 [(.pock 55529 2 631 [(.small 631, 1)], 1)], 1)]⟩,
  ⟨1381, .pock 1998817 2 20821 [(.small 443, 1), (.small 47, 1)], .pock 3995271303889 7 3854992 [(.small 503, 1), (.small 479, 1), (.small 2, 4)]⟩,
  ⟨3251, .pock 1996949 2 3931 [(.small 3931, 1)], .pock 3987815871101 2 3266300 [(.small 367, 1), (.small 89, 1), (.small 5, 2), (.small 2, 2)]⟩
]

private theorem chunk1_ok : checkChunk 1000051 50 table1 = true := by
  decide +kernel

private def table2 : List Entry := [
  ⟨691, .pock 1999511 2 3389 [(.small 3389, 1)], .pock 3998044715221 2 22211359529 [(.pock 22211359529 2 228719 [(.small 521, 1), (.small 439, 1)], 1)]⟩,
  ⟨5581, .pock 1994623 2 47491 [(.pock 47491 2 1583 [(.small 1583, 1)], 1)], .pock 3978552048529 2 3241933 [(.pock 3241933 2 14219 [(.small 241, 1), (.small 59, 1)], 1)]⟩,
  ⟨3467, .pock 1996739 2 2441 [(.small 2441, 1)], .pock 3986978647277 2 73187801 [(.pock 73187801 2 52277 [(.small 857, 1), (.small 61, 1)], 1)]⟩,
  ⟨547, .pock 1999661 2 7691 [(.pock 7691 2 769 [(.small 769, 1)], 1)], .pock 3998644413037 2 2759429 [(.small 1907, 1), (.small 1447, 1)]⟩,
  ⟨2161, .pock 1998049 2 1601 [(.small 1601, 1)], .pock 3992204472001 13 94856000 [(.small 167, 1), (.small 5, 3), (.small 71, 1), (.small 2, 6)]⟩,
  ⟨1871, .pock 1998341 2 2437 [(.small 2437, 1)], .pock 3993370249181 2 8226629 [(.pock 8226629 2 28967 [(.small 349, 1), (.small 83, 1)], 1)]⟩,
  ⟨1571, .pock 1998643 2 333107 [(.pock 333107 2 1103 [(.small 1103, 1)], 1)], .pock 3994576306349 2 58743769211 [(.pock 391889 2 3499 [(.small 3499, 1)], 1), (.pock 149899 2 3569 [(.small 83, 1), (.small 43, 1)], 1)]⟩,
  ⟨4447, .pock 1995769 2 27719 [(.small 523, 1), (.small 53, 1)], .pock 3983113668277 2 5790049 [(.small 2467, 1), (.small 2347, 1)]⟩,
  ⟨3917, .pock 1996301 2 19963 [(.pock 19963 2 1109 [(.small 1109, 1)], 1)], .pock 3985233017657 3 13204312 [(.small 829, 1), (.small 181, 1), (.small 11, 1), (.small 2, 3)]⟩,
  ⟨73, .pock 2000147 2 27029 [(.small 179, 1), (.small 151, 1)], .pock 4000588026793 2 3903683 [(.small 599, 1), (.small 7, 3), (.small 19, 1)]⟩,
  ⟨2791, .pock 1997431 2 66581 [(.small 479, 1), (.small 139, 1)], .pock 3989738383861 3 3537115 [(.small 2027, 1), (.small 349, 1), (.small 5, 1)]⟩,
  ⟨2531, .pock 1997693 2 499423 [(.pock 499423 2 1081 [(.small 47, 1), (.small 23, 1)], 1)], .pock 3990783723149 2 4229371 [(.small 2777, 1), (.small 1523, 1)]⟩,
  ⟨233, .pock 1999993 2 83333 [(.small 499, 1), (.small 167, 1)], .pock 3999972053873 3 25639696 [(.small 449, 1), (.small 83, 1), (.small 43, 1), (.small 2, 4)]⟩,
  ⟨757, .pock 1999471 2 6059 [(.small 83, 1), (.small 73, 1)], .pock 3997884851377 2 7899959 [(.small 3049, 1), (.small 2591, 1)]⟩,
  ⟨53, .pock 2000177 2 125011 [(.small 839, 1), (.small 149, 1)], .pock 4000708034033 2 5380883 [(.pock 5380883 2 206957 [(.small 593, 1), (.small 349, 1)], 1)]⟩,
  ⟨2311, .pock 1997921 2 12487 [(.pock 12487 2 2081 [(.small 2081, 1)], 1)], .pock 3991693658341 2 440584289 [(.small 1669, 1), (.small 953, 1), (.small 277, 1)]⟩,
  ⟨7561, .pock 1992673 5 20128 [(.small 37, 1), (.small 2, 5), (.small 17, 1)], .pock 3970802838529 11 7861248 [(.small 2, 10), (.small 853, 1), (.small 3, 2)]⟩,
  ⟨383, .pock 1999853 2 1901 [(.small 1901, 1)], .pock 3999412167533 2 9172963687 [(.pock 9172963687 2 1528827281 [(.pock 1528827281 2 406603 [(.small 659, 1), (.small 617, 1)], 1)], 1)]⟩,
  ⟨557, .pock 1999681 2 2083 [(.small 2083, 1)], .pock 3998724410897 2 113445427 [(.pock 113445427 2 14737 [(.pock 14737 2 307 [(.small 307, 1)], 1)], 1)]⟩,
  ⟨2833, .pock 1997407 2 36989 [(.small 787, 1), (.small 47, 1)], .pock 3989642743873 5 4192576 [(.small 601, 1), (.small 109, 1), (.small 2, 6)]⟩,
  ⟨2801, .pock 1997441 2 3121 [(.small 3121, 1)], .pock 3989778388481 3 3994112 [(.small 2, 9), (.small 269, 1), (.small 29, 1)]⟩,
  ⟨251, .pock 1999993 2 83333 [(.small 499, 1), (.small 167, 1)], .pock 3999972062549 2 2969797 [(.pock 2969797 2 247483 [(.small 941, 1), (.small 263, 1)], 1)]⟩,
  ⟨2113, .pock 1998133 2 166511 [(.small 619, 1), (.small 269, 1)], .pock 3992539946233 5 9678392 [(.small 1787, 1), (.small 677, 1), (.small 2, 3)]⟩,
  ⟨2027, .pock 1998221 2 2039 [(.small 2039, 1)], .pock 3992891269517 2 1407930631 [(.pock 1407930631 3 61305 [(.small 67, 1), (.small 61, 1), (.small 5, 1), (.small 3, 1)], 1)]⟩,
  ⟨701, .pock 1999549 2 55543 [(.small 829, 1), (.small 67, 1)], .pock 3998196693401 3 13148200 [(.small 389, 1), (.small 13, 2), (.small 5, 2), (.small 2, 3)]⟩,
  ⟨2539, .pock 1997713 2 13873 [(.pock 13873 2 289 [(.small 17, 2)], 1)], .pock 3990863671813 2 3079969 [(.small 3671, 1), (.small 839, 1)]⟩,
  ⟨2441, .pock 1997813 2 26287 [(.small 271, 1), (.small 97, 1)], .pock 3991262736569 2 32508493 [(.small 367, 1), (.small 313, 1), (.small 283, 1)]⟩,
  ⟨1093, .pock 1999163 2 999581 [(.small 11, 3), (.small 751, 1)], .pock 3996653893033 2 2107939817 [(.pock 2107939817 2 1130869 [(.small 3613, 1), (.small 313, 1)], 1)]⟩,
  ⟨1567, .pock 1998691 2 3919 [(.small 3919, 1)], .pock 3994768165837 2 11809477 [(.small 1423, 1), (.small 193, 1), (.small 43, 1)]⟩,
  ⟨653, .pock 1999607 2 142829 [(.small 613, 1), (.small 233, 1)], .pock 3998428579553 2 11359172101 [(.pock 11359172101 2 298141 [(.small 1061, 1), (.small 281, 1)], 1)]⟩,
  ⟨409, .pock 1999853 2 1901 [(.small 1901, 1)], .pock 3999412188073 2 881704627 [(.pock 881704627 2 785833 [(.small 3989, 1), (.small 197, 1)], 1)]⟩,
  ⟨8761, .pock 1991503 2 3569 [(.small 83, 1), (.small 43, 1)], .pock 3966160936609 19 2109024 [(.small 2441, 1), (.small 2, 5), (.small 3, 3)]⟩,
  ⟨1163, .pock 1999103 2 20399 [(.pock 20399 2 1457 [(.small 47, 1), (.small 31, 1)], 1)], .pock 3996414154853 2 5482561 [(.small 2729, 1), (.small 7, 2), (.small 41, 1)]⟩,
  ⟨2521, .pock 1997747 2 1583 [(.small 1583, 1)], .pock 3990999426409 2 55430547589 [(.pock 55430547589 2 13160149 [(.pock 13160149 2 15023 [(.small 181, 1), (.small 83, 1)], 1)], 1)]⟩,
  ⟨3001, .pock 1997269 2 1829 [(.small 59, 1), (.small 31, 1)], .pock 3989092458361 11 9266120 [(.small 2791, 1), (.small 83, 1), (.small 2, 3), (.small 5, 1)]⟩,
  ⟨761, .pock 1999511 2 3389 [(.small 3389, 1)], .pock 3998044816721 2 49975560209 [(.pock 49975560209 2 63744337 [(.pock 63744337 5 9648 [(.small 67, 1), (.small 2, 4), (.small 3, 2)], 1)], 1)]⟩,
  ⟨1481, .pock 1998793 2 1633 [(.small 71, 1), (.small 23, 1)], .pock 3995175647249 2 249698477953 [(.pock 249698477953 2 938321 [(.small 1801, 1), (.small 521, 1)], 1)]⟩,
  ⟨1327, .pock 1998949 2 23797 [(.small 449, 1), (.small 53, 1)], .pock 3995798862877 2 6225644 [(.small 109, 2), (.small 131, 1), (.small 2, 2)]⟩,
  ⟨2237, .pock 1998041 2 4541 [(.small 239, 1), (.small 19, 1)], .pock 3992172837377 2 7797212573 [(.pock 101963 2 7283 [(.pock 7283 2 331 [(.small 331, 1)], 1)], 1), (.pock 76471 2 2549 [(.small 2549, 1)], 1)]⟩,
  ⟨743, .pock 1999537 5 8656 [(.small 541, 1), (.small 2, 4)], .pock 3998148764933 2 4956817 [(.pock 4956817 2 2791 [(.small 2791, 1)], 1)]⟩,
  ⟨3571, .pock 1996711 2 3503 [(.small 113, 1), (.small 31, 1)], .pock 3986867562421 2 7372439 [(.pock 7372439 3 127111 [(.small 1609, 1), (.small 79, 1)], 1)]⟩,
  ⟨3041, .pock 1997243 2 52559 [(.small 311, 1), (.small 13, 2)], .pock 3988988842649 2 3490271 [(.pock 3490271 2 20531 [(.small 419, 1), (.small 7, 2)], 1)]⟩,
  ⟨1279, .pock 1999007 2 5233 [(.pock 5233 2 109 [(.small 109, 1)], 1)], .pock 3996030619333 2 2852028 [(.small 349, 1), (.small 227, 1), (.small 3, 2), (.small 2, 2)]⟩,
  ⟨607, .pock 1999681 2 2083 [(.small 2083, 1)], .pock 3998724468997 2 333227039083 [(.pock 333227039083 2 742693 [(.small 659, 1), (.small 7, 2), (.small 23, 1)], 1)]⟩,
  ⟨311, .pock 1999979 2 52631 [(.pock 52631 2 277 [(.small 277, 1)], 1)], .pock 3999916096541 2 75784693 [(.small 829, 1), (.small 809, 1), (.small 113, 1)]⟩,
  ⟨2539, .pock 1997753 2 8611 [(.small 109, 1), (.small 79, 1)], .pock 3991023490453 2 4228124 [(.small 2789, 1), (.small 379, 1), (.small 2, 2)]⟩,
  ⟨1951, .pock 1998343 2 1657 [(.small 1657, 1)], .pock 3993378548149 2 5548301 [(.small 103, 1), (.small 83, 1), (.small 59, 1), (.small 11, 1)]⟩,
  ⟨443, .pock 1999853 2 1901 [(.small 1901, 1)], .pock 3999412216973 2 2680571191 [(.pock 2680571191 2 219539 [(.small 61, 2), (.small 59, 1)], 1)]⟩,
  ⟨1291, .pock 1999007 2 5233 [(.pock 5233 2 109 [(.small 109, 1)], 1)], .pock 3996030650149 2 744972157 [(.small 1297, 1), (.small 937, 1), (.small 613, 1)]⟩,
  ⟨193, .pock 2000107 2 37039 [(.pock 37039 2 6173 [(.pock 6173 2 1543 [(.small 1543, 1)], 1)], 1)], .pock 4000428048313 5 3109464 [(.small 2273, 1), (.small 19, 1), (.small 3, 2), (.small 2, 3)]⟩
]

private theorem chunk2_ok : checkChunk 1000101 50 table2 = true := by
  decide +kernel

private def table3 : List Entry := [
  ⟨5801, .pock 1994501 2 3989 [(.small 3989, 1)], .pock 3978067879001 2 172959473 [(.pock 172959473 3 25424 [(.small 227, 1), (.small 2, 4), (.small 7, 1)], 1)]⟩,
  ⟨1831, .pock 1998473 2 35687 [(.small 281, 1), (.small 127, 1)], .pock 3993897680629 2 19577929807 [(.pock 19577929807 7 829503 [(.small 53, 1), (.small 47, 1), (.small 37, 1), (.small 3, 2)], 1)]⟩,
  ⟨79, .pock 2000227 2 8131 [(.small 173, 1), (.small 47, 1)], .pock 4000908057613 3 35761987 [(.small 1009, 1), (.small 23, 2), (.small 67, 1)]⟩,
  ⟨641, .pock 1999667 2 1499 [(.small 1499, 1)], .pock 3998668520489 2 1483185653 [(.pock 1483185653 2 100412 [(.small 1931, 1), (.small 13, 1), (.small 2, 2)], 1)]⟩,
  ⟨353, .pock 1999957 2 23809 [(.small 821, 1), (.small 29, 1)], .pock 3999828125753 3 7528904 [(.small 1871, 1), (.small 503, 1), (.small 2, 3)]⟩,
  ⟨4729, .pock 1995583 2 332597 [(.small 953, 1), (.small 349, 1)], .pock 3982373863873 5 73061696 [(.small 2087, 1), (.small 547, 1), (.small 2, 6)]⟩,
  ⟨5051, .pock 1995263 2 26963 [(.small 457, 1), (.small 59, 1)], .pock 3981099941669 2 995274985417 [(.pock 995274985417 2 4377683 [(.small 2447, 1), (.small 1789, 1)], 1)]⟩,
  ⟨163, .pock 2000153 2 3247 [(.small 191, 1), (.small 17, 1)], .pock 4000612049653 2 9770077 [(.small 3691, 1), (.small 2647, 1)]⟩,
  ⟨97, .pock 2000221 2 1961 [(.small 53, 1), (.small 37, 1)], .pock 4000884058057 2 166703502419 [(.pock 166703502419 2 1452197 [(.small 613, 1), (.small 103, 1), (.small 23, 1)], 1)]⟩,
  ⟨7013, .pock 1993307 2 142379 [(.small 823, 1), (.small 173, 1)], .pock 3973321964393 2 45151385959 [(.pock 45151385959 6 465507 [(.small 821, 1), (.small 3, 4), (.small 7, 1)], 1)]⟩,
  ⟨881, .pock 1999441 2 2777 [(.small 2777, 1)], .pock 3997765086881 2 24986031793 [(.pock 24986031793 5 407184 [(.small 499, 1), (.small 17, 1), (.small 2, 4), (.small 3, 1)], 1)]⟩,
  ⟨6271, .pock 1994053 2 1553 [(.small 1553, 1)], .pock 3976286679709 2 10299233 [(.small 1601, 1), (.small 919, 1), (.small 7, 1)]⟩,
  ⟨2579, .pock 1997747 2 1583 [(.small 1583, 1)], .pock 3990999722093 2 4805012 [(.small 1979, 1), (.small 607, 1), (.small 2, 2)]⟩,
  ⟨887, .pock 1999441 2 2777 [(.small 2777, 1)], .pock 3997765097477 2 6896551 [(.pock 6896551 3 49975 [(.small 1999, 1), (.small 5, 2)], 1)]⟩,
  ⟨3301, .pock 1997029 2 1681 [(.small 41, 2)], .pock 3988135716841 2 43787173 [(.pock 43787173 2 25517 [(.small 79, 1), (.small 19, 1), (.small 17, 1)], 1)]⟩,
  ⟨461, .pock 1999871 2 199987 [(.small 881, 1), (.small 227, 1)], .pock 3999484228241 3 21985456 [(.small 2137, 1), (.small 643, 1), (.small 2, 4)]⟩,
  ⟨1301, .pock 1999033 2 11899 [(.small 163, 1), (.small 73, 1)], .pock 3996134625089 2 397704481 [(.pock 397704481 2 828551 [(.small 3301, 1), (.small 251, 1)], 1)]⟩,
  ⟨1039, .pock 1999297 5 5696 [(.small 89, 1), (.small 2, 6)], .pock 3997189571653 2 2334492 [(.small 3413, 1), (.small 19, 1), (.small 3, 2), (.small 2, 2)]⟩,
  ⟨1997, .pock 1998341 2 2437 [(.small 2437, 1)], .pock 3993370736297 2 191326693 [(.pock 191326693 2 15943891 [(.pock 15943891 2 5479 [(.pock 5479 2 83 [(.small 83, 1)], 1)], 1)], 1)]⟩,
  ⟨383, .pock 1999957 2 23809 [(.small 821, 1), (.small 29, 1)], .pock 3999828147773 2 8127023 [(.pock 8127023 2 6899 [(.pock 6899 2 3449 [(.small 3449, 1)], 1)], 1)]⟩,
  ⟨229, .pock 2000113 2 41669 [(.pock 41669 2 947 [(.small 947, 1)], 1)], .pock 4000452064753 5 4102384 [(.small 163, 1), (.small 11, 2), (.small 2, 4), (.small 13, 1)]⟩,
  ⟨491, .pock 1999853 2 1901 [(.small 1901, 1)], .pock 3999412261709 2 136909909 [(.pock 136909909 2 223709 [(.small 641, 1), (.small 349, 1)], 1)]⟩,
  ⟨487, .pock 1999859 2 142847 [(.small 677, 1), (.small 211, 1)], .pock 3999436256077 2 61731127 [(.small 461, 1), (.small 373, 1), (.small 359, 1)]⟩,
  ⟨1951, .pock 1998397 2 55511 [(.pock 55511 2 793 [(.small 61, 1), (.small 13, 1)], 1)], .pock 3993594372109 2 89246321 [(.small 1129, 1), (.small 577, 1), (.small 137, 1)]⟩,
  ⟨461, .pock 1999889 2 124993 [(.small 1033, 1), (.small 11, 2)], .pock 3999556223921 2 2779477 [(.small 1747, 1), (.small 43, 1), (.small 37, 1)]⟩,
  ⟨131, .pock 2000221 2 1961 [(.small 53, 1), (.small 37, 1)], .pock 4000884065741 2 5936065 [(.small 3307, 1), (.small 359, 1), (.small 5, 1)]⟩,
  ⟨6211, .pock 1994143 2 2039 [(.small 2039, 1)], .pock 3976644868549 2 30126097489 [(.pock 30126097489 2 1233059 [(.small 1759, 1), (.small 701, 1)], 1)]⟩,
  ⟨5, .pock 2000351 2 3637 [(.small 3637, 1)], .pock 4001404123217 2 3668213 [(.pock 3668213 2 917053 [(.pock 917053 2 76421 [(.pock 76421 2 3821 [(.small 3821, 1)], 1)], 1)], 1)]⟩,
  ⟨2437, .pock 1997921 2 12487 [(.pock 12487 2 2081 [(.small 2081, 1)], 1)], .pock 3991694256337 11 4111152 [(.small 2089, 1), (.small 41, 1), (.small 2, 4), (.small 3, 1)]⟩,
  ⟨1543, .pock 1998817 2 20821 [(.small 443, 1), (.small 47, 1)], .pock 3995271777253 2 7367381 [(.small 2777, 1), (.small 379, 1), (.small 7, 1)]⟩,
  ⟨2339, .pock 1998023 2 76847 [(.pock 76847 2 499 [(.small 499, 1)], 1)], .pock 3992101374773 2 2856553 [(.small 601, 1), (.small 97, 1), (.small 7, 2)]⟩,
  ⟨3181, .pock 1997183 2 3947 [(.small 3947, 1)], .pock 3988750047889 7 3959344 [(.small 1889, 1), (.small 131, 1), (.small 2, 4)]⟩,
  ⟨1723, .pock 1998643 2 333107 [(.pock 333107 2 1103 [(.small 1103, 1)], 1)], .pock 3994576806733 2 332881400561 [(.pock 332881400561 3 622640 [(.small 181, 1), (.small 43, 1), (.small 2, 4), (.small 5, 1)], 1)]⟩,
  ⟨1997, .pock 1998371 2 18167 [(.small 491, 1), (.small 37, 1)], .pock 3993490637657 2 3175829 [(.small 83, 2), (.small 461, 1)]⟩,
  ⟨1553, .pock 1998817 2 20821 [(.small 443, 1), (.small 47, 1)], .pock 3995271808193 3 34630976 [(.small 877, 1), (.small 617, 1), (.small 2, 6)]⟩,
  ⟨2029, .pock 1998343 2 1657 [(.small 1657, 1)], .pock 3993378858433 2 4570171 [(.pock 4570171 2 152339 [(.small 1259, 1), (.small 11, 2)], 1)]⟩,
  ⟨7841, .pock 1992533 2 17177 [(.small 193, 1), (.small 89, 1)], .pock 3970249221689 3 7780424 [(.small 3011, 1), (.small 19, 1), (.small 17, 1), (.small 2, 3)]⟩,
  ⟨383, .pock 1999993 2 83333 [(.small 499, 1), (.small 167, 1)], .pock 3999972145973 2 251823983 [(.pock 251823983 2 16253 [(.pock 16253 2 239 [(.small 239, 1)], 1)], 1)]⟩,
  ⟨7687, .pock 1992691 2 3163 [(.small 3163, 1)], .pock 3970876496077 2 6434237 [(.small 2897, 1), (.small 2221, 1)]⟩,
  ⟨4583, .pock 1995797 2 45359 [(.small 677, 1), (.small 67, 1)], .pock 3983226659933 2 2966951 [(.small 947, 1), (.small 241, 1), (.small 13, 1)]⟩,
  ⟨389, .pock 1999993 2 83333 [(.small 499, 1), (.small 167, 1)], .pock 3999972150593 2 37627673 [(.small 827, 1), (.small 263, 1), (.small 173, 1)]⟩,
  ⟨7951, .pock 1992433 2 3193 [(.small 103, 1), (.small 31, 1)], .pock 3969852461989 2 2898151 [(.pock 2898151 2 19321 [(.small 139, 2)], 1)]⟩,
  ⟨4289, .pock 1996097 2 31189 [(.pock 31189 2 2599 [(.small 113, 1), (.small 23, 1)], 1)], .pock 3984421620353 5 3394432 [(.small 1153, 1), (.small 2, 7), (.small 23, 1)]⟩,
  ⟨1747, .pock 1998641 2 3569 [(.small 83, 1), (.small 43, 1)], .pock 3994568895397 2 332880741283 [(.pock 332880741283 2 2895169 [(.pock 2895169 11 56768 [(.small 887, 1), (.small 2, 6)], 1)], 1)]⟩,
  ⟨4603, .pock 1995787 2 2843 [(.small 2843, 1)], .pock 3983186927773 2 5569551 [(.small 263, 1), (.small 181, 1), (.small 13, 1), (.small 3, 2)]⟩,
  ⟨701, .pock 1999691 2 18179 [(.small 7, 3), (.small 53, 1)], .pock 3998764585481 2 16866731 [(.small 3217, 1), (.small 107, 1), (.small 7, 2)]⟩,
  ⟨241, .pock 2000153 2 3247 [(.small 191, 1), (.small 17, 1)], .pock 4000612081009 7 15460048 [(.small 977, 1), (.small 43, 1), (.small 23, 1), (.small 2, 4)]⟩,
  ⟨2053, .pock 1998343 2 1657 [(.small 1657, 1)], .pock 3993378956353 5 3622464 [(.small 331, 1), (.small 2, 6), (.small 19, 1), (.small 3, 2)]⟩,
  ⟨1901, .pock 1998497 2 62453 [(.small 19, 2), (.small 173, 1)], .pock 3993993869009 3 5989712 [(.small 19, 2), (.small 61, 1), (.small 17, 1), (.small 2, 4)]⟩,
  ⟨173, .pock 2000227 2 8131 [(.small 173, 1), (.small 47, 1)], .pock 4000908081113 2 36475349 [(.small 1069, 1), (.small 229, 1), (.small 149, 1)]⟩
]

private theorem chunk3_ok : checkChunk 1000151 50 table3 = true := by
  decide +kernel

private def table4 : List Entry := [
  ⟨1129, .pock 1999273 2 7573 [(.pock 7573 2 631 [(.small 631, 1)], 1)], .pock 3997093800913 2 2009333 [(.pock 2009333 2 2273 [(.small 2273, 1)], 1)]⟩,
  ⟨2381, .pock 1998023 2 76847 [(.pock 76847 2 499 [(.small 499, 1)], 1)], .pock 3992101572929 3 74439232 [(.small 3391, 1), (.small 7, 3), (.small 2, 6)]⟩,
  ⟨547, .pock 1999859 2 142847 [(.small 677, 1), (.small 211, 1)], .pock 3999436317997 2 2227061 [(.pock 2227061 2 10123 [(.small 191, 1), (.small 53, 1)], 1)]⟩,
  ⟨2677, .pock 1997731 2 7399 [(.small 151, 1), (.small 7, 2)], .pock 3990936309337 7 2486763 [(.small 3329, 1), (.small 83, 1), (.small 3, 2)]⟩,
  ⟨2153, .pock 1998257 2 124891 [(.small 739, 1), (.small 13, 2)], .pock 3993035669153 3 8015456 [(.small 541, 1), (.small 463, 1), (.small 2, 5)]⟩,
  ⟨4441, .pock 1995971 2 11741 [(.small 199, 1), (.small 59, 1)], .pock 3983919946441 2 110296787 [(.pock 110296787 2 17594 [(.small 463, 1), (.small 19, 1), (.small 2, 1)], 1)]⟩,
  ⟨6361, .pock 1994053 2 1553 [(.small 1553, 1)], .pock 3976287816409 2 8683823 [(.pock 8683823 2 620273 [(.small 983, 1), (.small 631, 1)], 1)]⟩,
  ⟨269, .pock 2000147 2 27029 [(.small 179, 1), (.small 151, 1)], .pock 4000588093433 3 11877208 [(.small 739, 1), (.small 7, 2), (.small 41, 1), (.small 2, 3)]⟩,
  ⟨67, .pock 2000351 2 3637 [(.small 3637, 1)], .pock 4001404127557 2 3169891 [(.small 3833, 1), (.small 827, 1)]⟩,
  ⟨883, .pock 1999537 5 8656 [(.small 541, 1), (.small 2, 4)], .pock 3998148992293 2 2510599 [(.small 587, 1), (.small 47, 1), (.small 13, 1), (.small 7, 1)]⟩,
  ⟨569, .pock 1999853 2 1901 [(.small 1901, 1)], .pock 3999412344233 2 3184245497 [(.pock 305209 2 38151 [(.small 3, 5), (.small 157, 1)], 1), (.pock 10433 2 163 [(.small 163, 1)], 1)]⟩,
  ⟨2671, .pock 1997753 2 8611 [(.small 109, 1), (.small 79, 1)], .pock 3991024177909 2 4654603 [(.pock 4654603 2 11243 [(.pock 11243 2 803 [(.small 73, 1), (.small 11, 1)], 1)], 1)]⟩,
  ⟨2083, .pock 1998343 2 1657 [(.small 1657, 1)], .pock 3993379080373 2 325299697 [(.small 1733, 1), (.small 557, 1), (.small 337, 1)]⟩,
  ⟨137, .pock 2000291 2 200029 [(.pock 200029 2 16669 [(.small 211, 1), (.small 79, 1)], 1)], .pock 4001164103177 2 423493237 [(.pock 423493237 2 65719 [(.pock 65719 2 1217 [(.small 1217, 1)], 1)], 1)]⟩,
  ⟨13, .pock 2000417 2 5683 [(.pock 5683 2 947 [(.small 947, 1)], 1)], .pock 4001668174033 7 2098704 [(.small 1901, 1), (.small 23, 1), (.small 2, 4), (.small 3, 1)]⟩,
  ⟨2089, .pock 1998343 2 1657 [(.small 1657, 1)], .pock 3993379105393 2 4900477 [(.pock 4900477 2 58339 [(.small 257, 1), (.small 227, 1)], 1)]⟩,
  ⟨131, .pock 2000303 2 1000151 [(.pock 1000151 2 20003 [(.small 241, 1), (.small 83, 1)], 1)], .pock 4001212108709 2 6897167 [(.small 223, 1), (.small 197, 1), (.small 157, 1)]⟩,
  ⟨829, .pock 1999607 2 142829 [(.small 613, 1), (.small 233, 1)], .pock 3998428840033 5 19559584 [(.small 307, 1), (.small 181, 1), (.small 2, 5), (.small 11, 1)]⟩,
  ⟨1447, .pock 1998991 2 3173 [(.small 167, 1), (.small 19, 1)], .pock 3995967108997 2 110999086361 [(.pock 110999086361 2 654013 [(.small 2311, 1), (.small 283, 1)], 1)]⟩,
  ⟨773, .pock 1999667 2 1499 [(.small 1499, 1)], .pock 3998668706873 2 655089893 [(.small 1877, 1), (.small 829, 1), (.small 421, 1)]⟩,
  ⟨2099, .pock 1998343 2 1657 [(.small 1657, 1)], .pock 3993379147253 2 7582807 [(.pock 7582807 2 5471 [(.pock 5471 2 547 [(.small 547, 1)], 1)], 1)]⟩,
  ⟨4861, .pock 1995583 2 332597 [(.small 953, 1), (.small 349, 1)], .pock 3982375129489 17 6506224 [(.small 2129, 1), (.small 191, 1), (.small 2, 4)]⟩,
  ⟨443, .pock 2000003 2 9901 [(.pock 9901 2 275 [(.small 5, 2), (.small 11, 1)], 1)], .pock 4000012195373 2 8288669 [(.pock 8288669 2 3079 [(.small 3079, 1)], 1)]⟩,
  ⟨97, .pock 2000351 2 3637 [(.small 3637, 1)], .pock 4001404132417 2 5790677 [(.pock 5790677 2 2747 [(.small 67, 1), (.small 41, 1)], 1)]⟩,
  ⟨2281, .pock 1998169 2 83257 [(.pock 83257 2 3469 [(.small 3469, 1)], 1)], .pock 3992684550961 11 4171888 [(.small 193, 2), (.small 2, 4), (.small 7, 1)]⟩,
  ⟨191, .pock 2000261 2 100013 [(.small 971, 1), (.small 103, 1)], .pock 4001044104221 2 432078197 [(.pock 30707 2 1181 [(.small 1181, 1)], 1), (.pock 14071 2 469 [(.small 67, 1), (.small 7, 1)], 1)]⟩,
  ⟨601, .pock 1999853 2 1901 [(.small 1901, 1)], .pock 3999412381609 2 24267101 [(.pock 24267101 3 42425 [(.small 1697, 1), (.small 5, 2)], 1)]⟩,
  ⟨1777, .pock 1998679 2 2753 [(.small 2753, 1)], .pock 3994720899217 2 4820909 [(.pock 4820909 2 63433 [(.small 277, 1), (.small 229, 1)], 1)]⟩,
  ⟨1511, .pock 1998947 2 3889 [(.small 3889, 1)], .pock 3995791388909 2 15321991 [(.pock 15321991 2 510733 [(.small 1543, 1), (.small 331, 1)], 1)]⟩,
  ⟨1361, .pock 1999099 2 6533 [(.small 139, 1), (.small 47, 1)], .pock 3996398661401 2 12117643 [(.small 421, 1), (.small 269, 1), (.small 107, 1)]⟩,
  ⟨811, .pock 1999651 2 13331 [(.pock 13331 2 1333 [(.small 43, 1), (.small 31, 1)], 1)], .pock 3998604777901 2 429957503 [(.pock 429957503 2 16536827 [(.pock 16536827 2 266723 [(.small 2447, 1), (.small 109, 1)], 1)], 1)]⟩,
  ⟨2801, .pock 1997663 2 998831 [(.pock 998831 2 14269 [(.small 751, 1), (.small 19, 1)], 1)], .pock 3990665301569 3 3007168 [(.small 2473, 1), (.small 2, 6), (.small 19, 1)]⟩,
  ⟨53, .pock 2000413 2 55567 [(.small 307, 1), (.small 181, 1)], .pock 4001652173273 2 38477424743 [(.pock 38477424743 2 1411187 [(.small 17, 2), (.small 257, 1), (.small 19, 1)], 1)]⟩,
  ⟨4987, .pock 1995481 2 5543 [(.small 241, 1), (.small 23, 1)], .pock 3981969281557 2 15801465403 [(.pock 15801465403 2 150809 [(.small 631, 1), (.small 239, 1)], 1)]⟩,
  ⟨5573, .pock 1994897 2 3041 [(.small 3041, 1)], .pock 3979645087793 2 6854083 [(.pock 6854083 2 3721 [(.small 61, 2)], 1)]⟩,
  ⟨79, .pock 2000393 2 250049 [(.pock 250049 2 3907 [(.small 3907, 1)], 1)], .pock 4001572160533 2 3544668 [(.small 1427, 1), (.small 3, 3), (.small 23, 1), (.small 2, 2)]⟩,
  ⟨3301, .pock 1997173 2 1913 [(.small 1913, 1)], .pock 3988710881929 2 29929099 [(.pock 29929099 2 121663 [(.small 1367, 1), (.small 89, 1)], 1)]⟩,
  ⟨1637, .pock 1998839 2 2287 [(.small 2287, 1)], .pock 3995360024417 2 61901339 [(.pock 61901339 2 719783 [(.small 3617, 1), (.small 199, 1)], 1)]⟩,
  ⟨2887, .pock 1997591 2 28537 [(.pock 28537 2 1189 [(.small 41, 1), (.small 29, 1)], 1)], .pock 3990378132277 2 21063629 [(.small 3121, 1), (.small 397, 1), (.small 17, 1)]⟩,
  ⟨1741, .pock 1998739 2 15863 [(.small 547, 1), (.small 29, 1)], .pock 3994960617721 2 127553021 [(.pock 127553021 2 31417 [(.small 353, 1), (.small 89, 1)], 1)]⟩,
  ⟨131, .pock 2000351 2 3637 [(.small 3637, 1)], .pock 4001404140101 2 3862225 [(.small 173, 1), (.small 47, 1), (.small 5, 2), (.small 19, 1)]⟩,
  ⟨631, .pock 1999853 2 1901 [(.small 1901, 1)], .pock 3999412418509 2 3730141 [(.pock 3730141 2 20723 [(.small 53, 1), (.small 23, 1), (.small 17, 1)], 1)]⟩,
  ⟨619, .pock 1999867 2 30301 [(.small 193, 1), (.small 157, 1)], .pock 3999468399613 2 3280116 [(.small 2297, 1), (.small 17, 1), (.small 7, 1), (.small 2, 2), (.small 3, 1)]⟩,
  ⟨1427, .pock 1999061 2 14279 [(.small 131, 1), (.small 109, 1)], .pock 3996246915197 2 2082103 [(.small 1181, 1), (.small 43, 1), (.small 41, 1)]⟩,
  ⟨691, .pock 1999799 2 3257 [(.small 3257, 1)], .pock 3999196516501 2 2875500 [(.small 5, 3), (.small 3, 4), (.small 71, 1), (.small 2, 2)]⟩,
  ⟨2719, .pock 1997773 2 23783 [(.small 1399, 1), (.small 17, 1)], .pock 3991104347053 2 86906723 [(.small 2213, 1), (.small 227, 1), (.small 173, 1)]⟩,
  ⟨5021, .pock 1995473 2 124717 [(.pock 124717 2 547 [(.small 547, 1)], 1)], .pock 3981937694129 3 5075888 [(.small 283, 1), (.small 59, 1), (.small 19, 1), (.small 2, 4)]⟩,
  ⟨1117, .pock 1999379 2 7297 [(.pock 7297 5 128 [(.small 2, 7)], 1)], .pock 3997517631097 2 2529703 [(.small 1523, 1), (.small 151, 1), (.small 11, 1)]⟩,
  ⟨8017, .pock 1992481 11 18976 [(.small 593, 1), (.small 2, 5)], .pock 3970044791617 2 20677316623 [(.pock 20677316623 2 1773659 [(.small 1571, 1), (.small 1129, 1)], 1)]⟩,
  ⟨1193, .pock 1999307 2 999653 [(.pock 999653 2 3011 [(.small 3011, 1)], 1)], .pock 3997229901113 3 2032072 [(.small 277, 1), (.small 131, 1), (.small 2, 3), (.small 7, 1)]⟩
]

private theorem chunk4_ok : checkChunk 1000201 50 table4 = true := by
  decide +kernel

private def table5 : List Entry := [
  ⟨1381, .pock 1999121 2 24989 [(.pock 24989 2 6247 [(.pock 6247 2 347 [(.small 347, 1)], 1)], 1)], .pock 3996486677041 7 5405296 [(.small 1999, 1), (.small 13, 2), (.small 2, 4)]⟩,
  ⟨1471, .pock 1999033 2 11899 [(.small 163, 1), (.small 73, 1)], .pock 3996135095989 2 2500291 [(.small 1913, 1), (.small 1307, 1)]⟩,
  ⟨359, .pock 2000147 2 27029 [(.small 179, 1), (.small 151, 1)], .pock 4000588149773 2 40784041 [(.pock 40784041 2 92691 [(.small 3433, 1), (.small 3, 3)], 1)]⟩,
  ⟨331, .pock 2000177 2 125011 [(.small 839, 1), (.small 149, 1)], .pock 4000708140229 2 6713172 [(.small 1019, 1), (.small 61, 1), (.small 3, 3), (.small 2, 2)]⟩,
  ⟨283, .pock 2000227 2 8131 [(.small 173, 1), (.small 47, 1)], .pock 4000908131053 2 3970372 [(.small 431, 1), (.small 7, 2), (.small 47, 1), (.small 2, 2)]⟩,
  ⟨1901, .pock 1998611 2 10519 [(.small 157, 1), (.small 67, 1)], .pock 3994449539321 2 7540681 [(.small 1949, 1), (.small 73, 1), (.small 53, 1)]⟩,
  ⟨6581, .pock 1993933 2 55387 [(.small 571, 1), (.small 97, 1)], .pock 3975812104889 2 38228962547 [(.pock 38228962547 2 388561 [(.small 1153, 1), (.small 337, 1)], 1)]⟩,
  ⟨1297, .pock 1999219 2 25631 [(.small 19, 2), (.small 71, 1)], .pock 3996878289577 2 3543331817 [(.pock 3543331817 3 95192 [(.small 163, 1), (.small 73, 1), (.small 2, 3)], 1)]⟩,
  ⟨131, .pock 2000387 2 1000193 [(.pock 1000193 2 3907 [(.small 3907, 1)], 1)], .pock 4001548166669 2 95120951 [(.pock 95120951 2 111907 [(.small 2381, 1), (.small 47, 1)], 1)]⟩,
  ⟨661, .pock 1999859 2 142847 [(.small 677, 1), (.small 211, 1)], .pock 3999436455481 2 5281039 [(.small 73, 2), (.small 991, 1)]⟩,
  ⟨2749, .pock 1997773 2 23783 [(.small 1399, 1), (.small 17, 1)], .pock 3991104511033 2 3407077 [(.small 1021, 1), (.small 71, 1), (.small 47, 1)]⟩,
  ⟨2711, .pock 1997813 2 26287 [(.small 271, 1), (.small 97, 1)], .pock 3991264127069 2 2567996 [(.small 271, 1), (.small 103, 1), (.small 23, 1), (.small 2, 2)]⟩,
  ⟨277, .pock 2000249 2 250031 [(.pock 250031 2 2273 [(.small 2273, 1)], 1)], .pock 4000996138177 5 6265664 [(.small 2083, 1), (.small 2, 6), (.small 47, 1)]⟩,
  ⟨3847, .pock 1996681 2 2377 [(.small 2377, 1)], .pock 3986749807477 2 332229150623 [(.pock 332229150623 2 1103099 [(.small 2039, 1), (.small 541, 1)], 1)]⟩,
  ⟨641, .pock 1999889 2 124993 [(.small 1033, 1), (.small 11, 2)], .pock 3999556421921 2 5187223 [(.small 2833, 1), (.small 1831, 1)]⟩,
  ⟨1021, .pock 1999511 2 3389 [(.small 3389, 1)], .pock 3998045279521 7 6587488 [(.small 1481, 1), (.small 139, 1), (.small 2, 5)]⟩,
  ⟨16411, .pock 1984123 2 5249 [(.small 181, 1), (.small 29, 1)], .pock 3937013367229 3 3016323 [(.small 727, 1), (.small 461, 1), (.small 3, 2)]⟩,
  ⟨677, .pock 1999859 2 142847 [(.small 677, 1), (.small 211, 1)], .pock 3999436476857 2 244225481 [(.small 3253, 1), (.small 389, 1), (.small 193, 1)]⟩,
  ⟨311, .pock 2000227 2 8131 [(.small 173, 1), (.small 47, 1)], .pock 4000908147629 2 2376779 [(.small 1979, 1), (.small 1201, 1)]⟩,
  ⟨991, .pock 1999549 2 55543 [(.small 829, 1), (.small 67, 1)], .pock 3998197183501 3 3527875 [(.small 13, 2), (.small 167, 1), (.small 5, 3)]⟩,
  ⟨2069, .pock 1998473 2 35687 [(.small 281, 1), (.small 127, 1)], .pock 3993898608353 3 2154784 [(.small 17, 2), (.small 233, 1), (.small 2, 5)]⟩,
  ⟨1621, .pock 1998923 2 1987 [(.small 1987, 1)], .pock 3995695784329 2 2466077 [(.small 2707, 1), (.small 911, 1)]⟩,
  ⟨7207, .pock 1993339 2 2993 [(.small 73, 1), (.small 41, 1)], .pock 3973452295357 2 2062692 [(.small 269, 1), (.small 71, 1), (.small 3, 3), (.small 2, 2)]⟩,
  ⟨1601, .pock 1998947 2 3889 [(.small 3889, 1)], .pock 3995791668809 2 28345381 [(.pock 28345381 2 67489 [(.pock 67489 13 1184 [(.small 37, 1), (.small 2, 5)], 1)], 1)]⟩,
  ⟨241, .pock 2000309 2 12197 [(.pock 12197 2 3049 [(.small 3049, 1)], 1)], .pock 4001236153081 2 775433363 [(.pock 775433363 2 35639 [(.small 227, 1), (.small 157, 1)], 1)]⟩,
  ⟨1129, .pock 1999423 2 111079 [(.small 983, 1), (.small 113, 1)], .pock 3997693605313 2 9417151 [(.small 3709, 1), (.small 2539, 1)]⟩,
  ⟨4271, .pock 1996283 2 3527 [(.small 3527, 1)], .pock 3985164048989 2 996291012247 [(.pock 996291012247 2 38714969 [(.small 577, 1), (.small 293, 1), (.small 229, 1)], 1)]⟩,
  ⟨59, .pock 2000497 2 41677 [(.small 587, 1), (.small 71, 1)], .pock 4001988250373 2 5569859 [(.pock 5569859 2 3037 [(.small 3037, 1)], 1)]⟩,
  ⟨1021, .pock 1999537 5 8656 [(.small 541, 1), (.small 2, 4)], .pock 3998149254769 7 3291056 [(.small 1997, 1), (.small 103, 1), (.small 2, 4)]⟩,
  ⟨3371, .pock 1997189 2 2239 [(.small 2239, 1)], .pock 3988775258621 2 52999937 [(.pock 52999937 3 30976 [(.small 2, 8), (.small 11, 2)], 1)]⟩,
  ⟨1289, .pock 1999273 2 7573 [(.pock 7573 2 631 [(.small 631, 1)], 1)], .pock 3997094187473 5 7921328 [(.small 367, 1), (.small 71, 1), (.small 19, 1), (.small 2, 4)]⟩,
  ⟨1321, .pock 1999243 3 3483 [(.small 3, 4), (.small 43, 1)], .pock 3996974315449 2 10539877 [(.pock 10539877 2 30287 [(.small 977, 1), (.small 31, 1)], 1)]⟩,
  ⟨149, .pock 2000417 2 5683 [(.pock 5683 2 947 [(.small 947, 1)], 1)], .pock 4001668195793 2 10356713 [(.pock 10356713 2 44641 [(.pock 44641 19 992 [(.small 2, 5), (.small 31, 1)], 1)], 1)]⟩,
  ⟨1867, .pock 1998701 2 1975 [(.small 79, 1), (.small 5, 2)], .pock 3994809169357 2 8825499 [(.small 1559, 1), (.small 37, 1), (.small 17, 1), (.small 3, 2)]⟩,
  ⟨3931, .pock 1996639 2 47539 [(.small 347, 1), (.small 137, 1)], .pock 3986582741221 2 4668239 [(.small 2663, 1), (.small 1753, 1)]⟩,
  ⟨281, .pock 2000291 2 200029 [(.pock 200029 2 16669 [(.small 211, 1), (.small 79, 1)], 1)], .pock 4001164163081 3 6845272 [(.small 487, 1), (.small 251, 1), (.small 2, 3), (.small 7, 1)]⟩,
  ⟨2801, .pock 1997773 2 23783 [(.small 1399, 1), (.small 17, 1)], .pock 3991104799529 2 2510293 [(.pock 2510293 2 3947 [(.small 3947, 1)], 1)]⟩,
  ⟨2803, .pock 1997773 2 23783 [(.small 1399, 1), (.small 17, 1)], .pock 3991104810733 2 4627883 [(.small 1123, 1), (.small 317, 1), (.small 13, 1)]⟩,
  ⟨5147, .pock 1995431 2 199543 [(.small 521, 1), (.small 383, 1)], .pock 3981771357077 2 3700531001 [(.pock 3700531001 3 89000 [(.small 5, 3), (.small 89, 1), (.small 2, 3)], 1)]⟩,
  ⟨1021, .pock 1999559 2 90889 [(.small 937, 1), (.small 97, 1)], .pock 3998237234881 11 3208768 [(.small 277, 1), (.small 181, 1), (.small 2, 6)]⟩,
  ⟨2671, .pock 1997911 2 22199 [(.small 281, 1), (.small 79, 1)], .pock 3991655492821 2 148831301 [(.pock 148831301 2 12700 [(.small 127, 1), (.small 5, 2), (.small 2, 2)], 1)]⟩,
  ⟨431, .pock 2000153 2 3247 [(.small 191, 1), (.small 17, 1)], .pock 4000612208309 2 135283789 [(.pock 135283789 2 3757883 [(.small 2749, 1), (.small 1367, 1)], 1)]⟩,
  ⟨47, .pock 2000539 5 18873 [(.small 233, 1), (.small 3, 4)], .pock 4002156292637 2 38457127 [(.small 1481, 1), (.small 1129, 1), (.small 23, 1)]⟩,
  ⟨3907, .pock 1996681 2 2377 [(.small 2377, 1)], .pock 3986750272597 2 46213547 [(.pock 46213547 2 60331 [(.pock 60331 2 2011 [(.small 2011, 1)], 1)], 1)]⟩,
  ⟨6911, .pock 1993679 2 2153 [(.small 2153, 1)], .pock 3974803703141 2 3909361 [(.pock 3909361 17 2864 [(.small 179, 1), (.small 2, 4)], 1)]⟩,
  ⟨1151, .pock 1999441 2 2777 [(.small 2777, 1)], .pock 3997765634981 2 20694511 [(.pock 20694511 2 229939 [(.pock 229939 2 2017 [(.small 2017, 1)], 1)], 1)]⟩,
  ⟨1291, .pock 1999303 2 333217 [(.small 1153, 1), (.small 17, 2)], .pock 3997214149909 2 4149811 [(.pock 4149811 2 46109 [(.small 941, 1), (.small 7, 2)], 1)]⟩,
  ⟨23, .pock 2000573 2 10207 [(.small 173, 1), (.small 59, 1)], .pock 4002292328813 2 33200819 [(.pock 33200819 2 14549 [(.pock 14549 2 3637 [(.small 3637, 1)], 1)], 1)]⟩,
  ⟨2711, .pock 1997887 2 30271 [(.pock 30271 2 1009 [(.small 1009, 1)], 1)], .pock 3991559808869 2 82613623 [(.pock 82613623 2 19097 [(.small 13, 2), (.small 113, 1)], 1)]⟩,
  ⟨1303, .pock 1999297 5 5696 [(.small 89, 1), (.small 2, 6)], .pock 3997190189413 2 31915223 [(.pock 31915223 2 17711 [(.small 199, 1), (.small 89, 1)], 1)]⟩
]

private theorem chunk5_ok : checkChunk 1000251 50 table5 = true := by
  decide +kernel

private def table6 : List Entry := [
  ⟨599, .pock 2000003 2 9901 [(.pock 9901 2 275 [(.small 5, 2), (.small 11, 1)], 1)], .pock 4000012357613 2 34730771 [(.pock 34730771 2 43963 [(.pock 43963 2 431 [(.small 431, 1)], 1)], 1)]⟩,
  ⟨31, .pock 2000573 2 10207 [(.small 173, 1), (.small 59, 1)], .pock 4002292329229 2 9691813 [(.small 857, 1), (.small 263, 1), (.small 43, 1)]⟩,
  ⟨1303, .pock 1999303 2 333217 [(.small 1153, 1), (.small 17, 2)], .pock 3997214181013 2 351002299 [(.pock 351002299 2 73217 [(.small 347, 1), (.small 211, 1)], 1)]⟩,
  ⟨1601, .pock 1999007 2 5233 [(.pock 5233 2 109 [(.small 109, 1)], 1)], .pock 3996031546049 3 10331456 [(.small 1481, 1), (.small 109, 1), (.small 2, 6)]⟩,
  ⟨433, .pock 2000177 2 125011 [(.small 839, 1), (.small 149, 1)], .pock 4000708217953 5 10316448 [(.small 317, 1), (.small 113, 1), (.small 2, 5), (.small 3, 2)]⟩,
  ⟨4231, .pock 1996381 2 3697 [(.small 3697, 1)], .pock 3985554990061 3 9333765 [(.small 83, 1), (.small 7, 2), (.small 3, 3), (.small 17, 1), (.small 5, 1)]⟩,
  ⟨2861, .pock 1997753 2 8611 [(.small 109, 1), (.small 79, 1)], .pock 3991025228609 2 7007503 [(.pock 7007503 2 2987 [(.small 103, 1), (.small 29, 1)], 1)]⟩,
  ⟨1193, .pock 1999423 2 111079 [(.small 983, 1), (.small 113, 1)], .pock 3997693753793 3 5547968 [(.small 3769, 1), (.small 2, 6), (.small 23, 1)]⟩,
  ⟨2437, .pock 1998181 2 11101 [(.small 653, 1), (.small 17, 1)], .pock 3992733242857 2 4021657 [(.pock 4021657 2 9857 [(.pock 9857 3 128 [(.small 2, 7)], 1)], 1)]⟩,
  ⟨821, .pock 1999799 2 3257 [(.small 3257, 1)], .pock 3999196712801 3 2232224 [(.small 883, 1), (.small 79, 1), (.small 2, 5)]⟩,
  ⟨229, .pock 2000393 2 250049 [(.pock 250049 2 3907 [(.small 3907, 1)], 1)], .pock 4001572206433 5 9754912 [(.small 1367, 1), (.small 223, 1), (.small 2, 5)]⟩,
  ⟨271, .pock 2000353 2 20837 [(.small 311, 1), (.small 67, 1)], .pock 4001412197509 2 17905333 [(.pock 17905333 2 1492111 [(.pock 1492111 2 16579 [(.small 281, 1), (.small 59, 1)], 1)], 1)]⟩,
  ⟨2039, .pock 1998587 2 24373 [(.pock 24373 2 677 [(.small 677, 1)], 1)], .pock 3994354150013 2 88206743 [(.small 3527, 1), (.small 281, 1), (.small 89, 1)]⟩,
  ⟨131, .pock 2000497 2 41677 [(.small 587, 1), (.small 71, 1)], .pock 4001988263909 2 7354852 [(.small 1733, 1), (.small 1061, 1), (.small 2, 2)]⟩,
  ⟨1993, .pock 1998637 2 166553 [(.small 1103, 1), (.small 151, 1)], .pock 3994553825833 5 2448584 [(.small 877, 1), (.small 349, 1), (.small 2, 3)]⟩,
  ⟨2411, .pock 1998221 2 2039 [(.small 2039, 1)], .pock 3992892972941 2 129387329 [(.pock 129387329 3 27712 [(.small 433, 1), (.small 2, 6)], 1)]⟩,
  ⟨331, .pock 2000303 2 1000151 [(.pock 1000151 2 20003 [(.small 241, 1), (.small 83, 1)], 1)], .pock 4001212200709 7 16436403 [(.small 2131, 1), (.small 857, 1), (.small 3, 2)]⟩,
  ⟨3, .pock 2000633 2 10873 [(.small 131, 1), (.small 83, 1)], .pock 4002532400693 2 48506137 [(.pock 48506137 2 288727 [(.small 1613, 1), (.small 179, 1)], 1)]⟩,
  ⟨1877, .pock 1998761 2 49969 [(.small 467, 1), (.small 107, 1)], .pock 3995049054497 2 4725587 [(.pock 4725587 2 44581 [(.small 409, 1), (.small 109, 1)], 1)]⟩,
  ⟨463, .pock 2000177 2 125011 [(.small 839, 1), (.small 149, 1)], .pock 4000708244773 2 18814113 [(.small 647, 1), (.small 359, 1), (.small 3, 4)]⟩,
  ⟨1201, .pock 1999441 2 2777 [(.small 2777, 1)], .pock 3997765752481 11 2845152 [(.small 89, 1), (.small 37, 1), (.small 2, 5), (.small 3, 3)]⟩,
  ⟨7451, .pock 1993193 2 3413 [(.small 3413, 1)], .pock 3972873837749 2 872009183 [(.pock 872009183 2 39636781 [(.pock 39636781 2 660613 [(.small 1433, 1), (.small 461, 1)], 1)], 1)]⟩,
  ⟨617, .pock 2000029 2 166669 [(.pock 166669 2 817 [(.small 43, 1), (.small 19, 1)], 1)], .pock 4000116380297 2 6678169 [(.small 2707, 1), (.small 2467, 1)]⟩,
  ⟨1657, .pock 1998991 2 3173 [(.small 167, 1), (.small 19, 1)], .pock 3995967760417 5 3263072 [(.small 953, 1), (.small 107, 1), (.small 2, 5)]⟩,
  ⟨53, .pock 2000597 2 38473 [(.small 487, 1), (.small 79, 1)], .pock 4002388359113 2 14638457 [(.pock 14638457 2 37343 [(.small 349, 1), (.small 107, 1)], 1)]⟩,
  ⟨499, .pock 2000153 2 3247 [(.small 191, 1), (.small 17, 1)], .pock 4000612271413 2 146285369 [(.small 2473, 1), (.small 397, 1), (.small 149, 1)]⟩,
  ⟨541, .pock 2000113 2 41669 [(.pock 41669 2 947 [(.small 947, 1)], 1)], .pock 4000452304369 14 16706768 [(.small 2591, 1), (.small 31, 1), (.small 2, 4), (.small 13, 1)]⟩,
  ⟨2399, .pock 1998257 2 124891 [(.small 739, 1), (.small 13, 2)], .pock 3993036788453 2 53881319 [(.pock 53881319 2 14827 [(.pock 14827 2 353 [(.small 353, 1)], 1)], 1)]⟩,
  ⟨991, .pock 1999667 2 1499 [(.small 1499, 1)], .pock 3998669090989 2 16818373 [(.small 13, 2), (.small 109, 1), (.small 83, 1), (.small 11, 1)]⟩,
  ⟨271, .pock 2000389 2 12823 [(.pock 12823 2 2137 [(.small 2137, 1)], 1)], .pock 4001556224221 2 2169359 [(.pock 2169359 2 2131 [(.small 2131, 1)], 1)]⟩,
  ⟨3659, .pock 1997003 2 2129 [(.small 2129, 1)], .pock 3988034362973 2 3135257 [(.small 1951, 1), (.small 1607, 1)]⟩,
  ⟨311, .pock 2000353 2 20837 [(.small 311, 1), (.small 67, 1)], .pock 4001412220709 2 2283988 [(.small 271, 1), (.small 7, 2), (.small 43, 1), (.small 2, 2)]⟩,
  ⟨1129, .pock 1999537 5 8656 [(.small 541, 1), (.small 2, 4)], .pock 3998149486753 2 3662597 [(.pock 3662597 2 130807 [(.pock 130807 2 7267 [(.small 13, 2), (.small 43, 1)], 1)], 1)]⟩,
  ⟨3917, .pock 1996751 5 20375 [(.small 163, 1), (.small 5, 3)], .pock 3987029891057 2 5098921 [(.small 3169, 1), (.small 1609, 1)]⟩,
  ⟨2341, .pock 1998329 2 249791 [(.small 569, 1), (.small 439, 1)], .pock 3993324267841 7 2113088 [(.small 241, 1), (.small 137, 1), (.small 2, 6)]⟩,
  ⟨1249, .pock 1999423 2 111079 [(.small 983, 1), (.small 113, 1)], .pock 3997693890433 5 3445376 [(.small 2447, 1), (.small 2, 7), (.small 11, 1)]⟩,
  ⟨101, .pock 2000573 2 10207 [(.small 173, 1), (.small 59, 1)], .pock 4002292338329 2 17251260079 [(.pock 17251260079 2 739699 [(.pock 739699 2 1091 [(.small 1091, 1)], 1)], 1)]⟩,
  ⟨37, .pock 2000639 2 14089 [(.small 193, 1), (.small 73, 1)], .pock 4002556409617 2 4388767993 [(.pock 4388767993 2 8707873 [(.pock 8707873 2 90707 [(.small 1487, 1), (.small 61, 1)], 1)], 1)]⟩,
  ⟨5647, .pock 1995031 2 199503 [(.small 821, 1), (.small 3, 5)], .pock 3980180568277 2 12902389 [(.small 3911, 1), (.small 3299, 1)]⟩,
  ⟨2351, .pock 1998329 2 249791 [(.small 569, 1), (.small 439, 1)], .pock 3993324314741 2 199666215737 [(.pock 199666215737 2 809729 [(.pock 809729 2 3163 [(.small 3163, 1)], 1)], 1)]⟩,
  ⟨1801, .pock 1998881 3 30752 [(.small 31, 2), (.small 2, 5)], .pock 3995528492161 11 5938560 [(.small 1031, 1), (.small 2, 7), (.small 3, 2), (.small 5, 1)]⟩,
  ⟨3631, .pock 1997053 2 166421 [(.small 461, 1), (.small 19, 2)], .pock 3988233861709 2 332352821809 [(.pock 332352821809 11 1317872 [(.small 2657, 1), (.small 31, 1), (.small 2, 4)], 1)]⟩,
  ⟨2939, .pock 1997747 2 1583 [(.small 1583, 1)], .pock 3991001707853 2 7616415473 [(.pock 7616415473 2 679067 [(.pock 679067 2 1291 [(.small 1291, 1)], 1)], 1)]⟩,
  ⟨367, .pock 2000321 3 3008 [(.small 2, 6), (.small 47, 1)], .pock 4001284236997 2 271752529 [(.pock 271752529 7 16624 [(.small 1039, 1), (.small 2, 4)], 1)]⟩,
  ⟨2371, .pock 1998319 2 333053 [(.small 971, 1), (.small 7, 3)], .pock 3993284442661 2 4442017 [(.small 3259, 1), (.small 47, 1), (.small 29, 1)]⟩,
  ⟨1931, .pock 1998761 2 49969 [(.small 467, 1), (.small 107, 1)], .pock 3995049260021 3 7232953 [(.small 1303, 1), (.small 61, 1), (.small 13, 1), (.small 7, 1)]⟩,
  ⟨3511, .pock 1997183 2 3947 [(.small 3947, 1)], .pock 3988752255589 2 332396021299 [(.pock 332396021299 6 1679667 [(.small 2213, 1), (.small 23, 1), (.small 11, 1), (.small 3, 1)], 1)]⟩,
  ⟨877, .pock 1999819 2 111101 [(.small 461, 1), (.small 241, 1)], .pock 3999276800137 2 15865613 [(.pock 15865613 2 80947 [(.small 1327, 1), (.small 61, 1)], 1)]⟩,
  ⟨1031, .pock 1999667 2 1499 [(.small 1499, 1)], .pock 3998669171789 2 6717596 [(.small 1571, 1), (.small 1069, 1), (.small 2, 2)]⟩,
  ⟨2111, .pock 1998589 2 9797 [(.small 101, 1), (.small 97, 1)], .pock 3994362443021 6 5372435 [(.small 359, 1), (.small 73, 1), (.small 41, 1), (.small 5, 1)]⟩
]

private theorem chunk6_ok : checkChunk 1000301 50 table6 = true := by
  decide +kernel

private def table7 : List Entry := [
  ⟨5689, .pock 1995013 2 55417 [(.small 367, 1), (.small 151, 1)], .pock 3980109223513 2 9919127 [(.small 3359, 1), (.small 2953, 1)]⟩,
  ⟨13781, .pock 1986923 2 141923 [(.small 409, 1), (.small 347, 1)], .pock 3948052896329 3 2218168 [(.small 1549, 1), (.small 179, 1), (.small 2, 3)]⟩,
  ⟨73, .pock 2000633 2 10873 [(.small 131, 1), (.small 83, 1)], .pock 4002532405873 2 83302789 [(.pock 9463 2 1577 [(.small 83, 1), (.small 19, 1)], 1), (.pock 8803 2 163 [(.small 163, 1)], 1)]⟩,
  ⟨2311, .pock 1998397 2 55511 [(.pock 55511 2 793 [(.small 61, 1), (.small 13, 1)], 1)], .pock 3993595905709 2 117638621 [(.small 2243, 1), (.small 293, 1), (.small 179, 1)]⟩,
  ⟨1151, .pock 1999559 2 90889 [(.small 937, 1), (.small 97, 1)], .pock 3998237516981 2 2332939 [(.small 1013, 1), (.small 7, 2), (.small 47, 1)]⟩,
  ⟨1031, .pock 1999681 2 2083 [(.small 2083, 1)], .pock 3998725162661 2 2548340 [(.small 2711, 1), (.small 47, 1), (.small 5, 1), (.small 2, 2)]⟩,
  ⟨5641, .pock 1995073 2 10391 [(.pock 10391 2 1039 [(.small 1039, 1)], 1)], .pock 3980348084929 2 505633649 [(.small 977, 1), (.small 769, 1), (.small 673, 1)]⟩,
  ⟨1109, .pock 1999607 2 142829 [(.small 613, 1), (.small 233, 1)], .pock 3998429382113 2 13348031 [(.small 881, 1), (.small 139, 1), (.small 109, 1)]⟩,
  ⟨1607, .pock 1999111 2 1801 [(.small 1801, 1)], .pock 3996447369557 2 6139351 [(.pock 6139351 2 48725 [(.small 1949, 1), (.small 5, 2)], 1)]⟩,
  ⟨1153, .pock 1999567 2 12343 [(.pock 12343 2 121 [(.small 11, 2)], 1)], .pock 3998269514593 2 1542542251 [(.pock 1542542251 3 117375 [(.small 313, 1), (.small 5, 3), (.small 3, 1)], 1)]⟩,
  ⟨3719, .pock 1997003 2 2129 [(.small 2129, 1)], .pock 3988034805533 2 124735231 [(.pock 124735231 2 1385947 [(.pock 1385947 2 2081 [(.small 2081, 1)], 1)], 1)]⟩,
  ⟨311, .pock 2000413 2 55567 [(.small 307, 1), (.small 181, 1)], .pock 4001652266669 2 4287013 [(.small 2399, 1), (.small 1787, 1)]⟩,
  ⟨73, .pock 2000653 2 5749 [(.pock 5749 2 479 [(.small 479, 1)], 1)], .pock 4002612431593 2 20470789 [(.pock 20470789 2 43741 [(.small 83, 1), (.small 31, 1), (.small 17, 1)], 1)]⟩,
  ⟨131, .pock 2000597 2 38473 [(.small 487, 1), (.small 79, 1)], .pock 4002388373309 2 3346478573 [(.pock 481577 2 3541 [(.small 3541, 1)], 1), (.pock 6949 2 193 [(.small 193, 1)], 1)]⟩,
  ⟨863, .pock 1999867 2 30301 [(.small 193, 1), (.small 157, 1)], .pock 3999468760733 2 322850239 [(.pock 322850239 3 20586 [(.small 73, 1), (.small 47, 1), (.small 3, 1), (.small 2, 1)], 1)]⟩,
  ⟨4051, .pock 1996681 2 2377 [(.small 2377, 1)], .pock 3986751418261 2 5318647 [(.pock 5318647 2 3271 [(.small 3271, 1)], 1)]⟩,
  ⟨3191, .pock 1997543 2 1511 [(.small 1511, 1)], .pock 3990188212949 2 57531983 [(.pock 57531983 2 19319 [(.pock 19319 2 743 [(.small 743, 1)], 1)], 1)]⟩,
  ⟨877, .pock 1999859 2 142847 [(.small 677, 1), (.small 211, 1)], .pock 3999436787257 2 11929501 [(.pock 11929501 2 30125 [(.small 241, 1), (.small 5, 3)], 1)]⟩,
  ⟨1627, .pock 1999111 2 1801 [(.small 1801, 1)], .pock 3996447434197 2 14652527 [(.pock 14652527 2 1046609 [(.small 1361, 1), (.small 769, 1)], 1)]⟩,
  ⟨563, .pock 2000177 2 125011 [(.small 839, 1), (.small 149, 1)], .pock 4000708347173 2 4489372 [(.small 43, 2), (.small 607, 1), (.small 2, 2)]⟩,
  ⟨2521, .pock 1998221 2 2039 [(.small 2039, 1)], .pock 3992893515241 2 29524501 [(.pock 29524501 5 59049 [(.small 3, 10)], 1)]⟩,
  ⟨3571, .pock 1997173 2 1913 [(.small 1913, 1)], .pock 3988712736829 2 900793301 [(.pock 88897 2 463 [(.small 463, 1)], 1), (.pock 10133 2 149 [(.small 149, 1)], 1)]⟩,
  ⟨2417, .pock 1998329 2 249791 [(.small 569, 1), (.small 439, 1)], .pock 3993324629297 2 23133079 [(.small 2099, 1), (.small 107, 1), (.small 103, 1)]⟩,
  ⟨881, .pock 1999867 2 30301 [(.small 193, 1), (.small 157, 1)], .pock 3999468792089 3 16887937 [(.small 1447, 1), (.small 1061, 1), (.small 11, 1)]⟩,
  ⟨523, .pock 2000227 2 8131 [(.small 173, 1), (.small 47, 1)], .pock 4000908324013 2 333409027001 [(.pock 333409027001 2 692375 [(.small 191, 1), (.small 5, 3), (.small 29, 1)], 1)]⟩,
  ⟨491, .pock 2000261 2 100013 [(.small 971, 1), (.small 103, 1)], .pock 4001044308221 2 144233753 [(.small 1451, 1), (.small 929, 1), (.small 107, 1)]⟩,
  ⟨2221, .pock 1998533 2 499633 [(.pock 499633 2 1487 [(.small 1487, 1)], 1)], .pock 3994139080489 2 11684509 [(.pock 11684509 2 5207 [(.small 127, 1), (.small 41, 1)], 1)]⟩,
  ⟨3697, .pock 1997059 2 2797 [(.small 2797, 1)], .pock 3988258309897 2 145641919 [(.pock 145641919 2 135607 [(.pock 135607 3 22601 [(.small 233, 1), (.small 97, 1)], 1)], 1)]⟩,
  ⟨3407, .pock 1997351 2 39947 [(.small 929, 1), (.small 43, 1)], .pock 3989422618037 3 3199247 [(.small 613, 1), (.small 307, 1), (.small 17, 1)]⟩,
  ⟨2081, .pock 1998679 2 2753 [(.small 2753, 1)], .pock 3994722071441 2 11685941 [(.pock 11685941 2 83471 [(.pock 83471 2 491 [(.small 491, 1)], 1)], 1)]⟩,
  ⟨349, .pock 2000413 2 55567 [(.small 307, 1), (.small 181, 1)], .pock 4001652291673 5 12462984 [(.small 2137, 1), (.small 3, 6), (.small 2, 3)]⟩,
  ⟨4481, .pock 1996283 2 3527 [(.small 3527, 1)], .pock 3985165886489 3 2037032 [(.small 2861, 1), (.small 89, 1), (.small 2, 3)]⟩,
  ⟨457, .pock 2000309 2 12197 [(.pock 12197 2 3049 [(.small 3049, 1)], 1)], .pock 4001236303417 2 2056751 [(.pock 2056751 2 54125 [(.small 433, 1), (.small 5, 3)], 1)]⟩,
  ⟨487, .pock 2000281 2 16669 [(.small 211, 1), (.small 79, 1)], .pock 4001124315157 2 212780489 [(.pock 212780489 2 17533 [(.small 197, 1), (.small 89, 1)], 1)]⟩,
  ⟨911, .pock 1999859 2 142847 [(.small 677, 1), (.small 211, 1)], .pock 3999436847981 2 484193323 [(.pock 484193323 2 242339 [(.small 3617, 1), (.small 67, 1)], 1)]⟩,
  ⟨1609, .pock 1999163 2 999581 [(.small 11, 3), (.small 751, 1)], .pock 3996655286233 5 12926504 [(.small 1109, 1), (.small 47, 1), (.small 31, 1), (.small 2, 3)]⟩,
  ⟨4201, .pock 1996573 2 166381 [(.small 439, 1), (.small 379, 1)], .pock 3986321384329 2 166096724347 [(.pock 166096724347 3 1442889 [(.small 619, 1), (.small 37, 1), (.small 3, 2), (.small 7, 1)], 1)]⟩,
  ⟨773, .pock 2000003 2 9901 [(.pock 9901 2 275 [(.small 5, 2), (.small 11, 1)], 1)], .pock 4000012595993 3 6070568 [(.small 2521, 1), (.small 43, 1), (.small 2, 3), (.small 7, 1)]⟩,
  ⟨2087, .pock 1998691 2 3919 [(.small 3919, 1)], .pock 3994770064877 2 39338737 [(.pock 39338737 2 819557 [(.small 991, 1), (.small 827, 1)], 1)]⟩,
  ⟨3373, .pock 1997407 2 36989 [(.small 787, 1), (.small 47, 1)], .pock 3989646094033 5 17380368 [(.small 881, 1), (.small 137, 1), (.small 2, 4), (.small 3, 2)]⟩,
  ⟨149, .pock 2000633 2 10873 [(.small 131, 1), (.small 83, 1)], .pock 4002532422593 2 516855943 [(.pock 516855943 2 28714219 [(.pock 28714219 2 368131 [(.small 673, 1), (.small 547, 1)], 1)], 1)]⟩,
  ⟨4201, .pock 1996583 2 8389 [(.pock 8389 2 233 [(.small 233, 1)], 1)], .pock 3986361315889 2 5434801 [(.small 2467, 1), (.small 2203, 1)]⟩,
  ⟨1993, .pock 1998793 2 1633 [(.small 71, 1), (.small 23, 1)], .pock 3995177424913 2 486741889 [(.pock 486741889 2 422519 [(.small 1493, 1), (.small 283, 1)], 1)]⟩,
  ⟨7817, .pock 1992971 2 28471 [(.small 401, 1), (.small 71, 1)], .pock 3971994496697 3 2402947 [(.small 1847, 1), (.small 1301, 1)]⟩,
  ⟨1571, .pock 1999219 2 25631 [(.small 19, 2), (.small 71, 1)], .pock 3996879074861 2 24890267 [(.pock 24890267 2 655007 [(.small 2417, 1), (.small 271, 1)], 1)]⟩,
  ⟨61, .pock 2000731 2 3923 [(.small 3923, 1)], .pock 4002924537961 2 1755668657 [(.pock 1755668657 3 262864 [(.small 2347, 1), (.small 2, 4), (.small 7, 1)], 1)]⟩,
  ⟨1091, .pock 1999703 2 27023 [(.small 443, 1), (.small 61, 1)], .pock 3998813276309 2 2242679 [(.pock 2242679 2 2341 [(.small 2341, 1)], 1)]⟩,
  ⟨199, .pock 2000597 2 38473 [(.small 487, 1), (.small 79, 1)], .pock 4002388395613 2 333532366301 [(.pock 333532366301 2 476474809 [(.pock 476474809 2 863179 [(.pock 863179 2 143863 [(.small 491, 1), (.small 293, 1)], 1)], 1)], 1)]⟩,
  ⟨2161, .pock 1998637 2 166553 [(.small 1103, 1), (.small 151, 1)], .pock 3994554523369 2 145108781 [(.pock 145108781 2 91841 [(.pock 91841 3 2624 [(.small 2, 6), (.small 41, 1)], 1)], 1)]⟩,
  ⟨821, .pock 1999979 2 52631 [(.pock 52631 2 277 [(.small 277, 1)], 1)], .pock 3999916672841 2 3720299 [(.small 113, 1), (.small 73, 1), (.small 41, 1), (.small 11, 1)]⟩
]

private theorem chunk7_ok : checkChunk 1000351 50 table7 = true := by
  decide +kernel

private def table8 : List Entry := [
  ⟨1171, .pock 1999631 2 199963 [(.small 557, 1), (.small 359, 1)], .pock 3998525505061 2 5785180 [(.small 2081, 1), (.small 139, 1), (.small 5, 1), (.small 2, 2)]⟩,
  ⟨811, .pock 1999993 2 83333 [(.small 499, 1), (.small 167, 1)], .pock 3999972656149 2 2290573 [(.pock 2290573 2 21209 [(.small 167, 1), (.small 127, 1)], 1)]⟩,
  ⟨359, .pock 2000447 2 3323 [(.small 3323, 1)], .pock 4001788327973 2 14306203 [(.pock 14306203 2 41831 [(.small 709, 1), (.small 59, 1)], 1)]⟩,
  ⟨311, .pock 2000497 2 41677 [(.small 587, 1), (.small 71, 1)], .pock 4001988343109 3 17199833 [(.small 2029, 1), (.small 173, 1), (.small 7, 2)]⟩,
  ⟨2221, .pock 1998589 2 9797 [(.small 101, 1), (.small 97, 1)], .pock 3994362919321 2 239470199 [(.pock 239470199 2 22759 [(.small 2069, 1), (.small 11, 1)], 1)]⟩,
  ⟨3461, .pock 1997351 2 39947 [(.small 929, 1), (.small 43, 1)], .pock 3989422988801 3 18521600 [(.small 1447, 1), (.small 2, 9), (.small 5, 2)]⟩,
  ⟨1301, .pock 1999513 2 9257 [(.pock 9257 2 1157 [(.small 89, 1), (.small 13, 1)], 1)], .pock 3998053927169 3 2373376 [(.small 2, 8), (.small 127, 1), (.small 73, 1)]⟩,
  ⟨3, .pock 2000813 2 45473 [(.small 1229, 1), (.small 37, 1)], .pock 4003252660973 2 3697663 [(.small 241, 1), (.small 229, 1), (.small 67, 1)]⟩,
  ⟨3677, .pock 1997141 2 1637 [(.small 1637, 1)], .pock 3988585686857 2 498573210857 [(.pock 498573210857 3 1137176 [(.small 3467, 1), (.small 41, 1), (.small 2, 3)], 1)]⟩,
  ⟨571, .pock 2000249 2 250031 [(.pock 250031 2 2273 [(.small 2273, 1)], 1)], .pock 4000996386901 2 10077975 [(.small 953, 1), (.small 47, 1), (.small 5, 2), (.small 3, 2)]⟩,
  ⟨151, .pock 2000671 2 66689 [(.small 1361, 1), (.small 7, 2)], .pock 4002684472741 2 7749031 [(.small 2087, 1), (.small 79, 1), (.small 47, 1)]⟩,
  ⟨13901, .pock 1986923 2 141923 [(.small 409, 1), (.small 347, 1)], .pock 3948056217929 2 5106601 [(.pock 5106601 2 2837 [(.small 2837, 1)], 1)]⟩,
  ⟨433, .pock 2000393 2 250049 [(.pock 250049 2 3907 [(.small 3907, 1)], 1)], .pock 4001572341073 7 3465648 [(.small 587, 1), (.small 41, 1), (.small 2, 4), (.small 3, 2)]⟩,
  ⟨61, .pock 2000767 2 2399 [(.small 2399, 1)], .pock 4003068591889 2 52418141 [(.pock 52418141 2 154171 [(.small 1021, 1), (.small 151, 1)], 1)]⟩,
  ⟨1031, .pock 1999799 2 3257 [(.small 3257, 1)], .pock 3999197101301 2 203004929 [(.pock 203004929 3 228352 [(.small 2, 10), (.small 223, 1)], 1)]⟩,
  ⟨101, .pock 2000731 2 3923 [(.small 3923, 1)], .pock 4002924544361 11 2330440 [(.small 7, 2), (.small 41, 1), (.small 29, 1), (.small 2, 3), (.small 5, 1)]⟩,
  ⟨3121, .pock 1997713 2 13873 [(.pock 13873 2 289 [(.small 17, 2)], 1)], .pock 3990866964769 2 4858947 [(.small 269, 1), (.small 223, 1), (.small 3, 4)]⟩,
  ⟨449, .pock 2000387 2 1000193 [(.pock 1000193 2 3907 [(.small 3907, 1)], 1)], .pock 4001548350473 2 23036593 [(.small 1217, 1), (.small 823, 1), (.small 23, 1)]⟩,
  ⟨1021, .pock 1999817 2 2747 [(.small 67, 1), (.small 41, 1)], .pock 3999269073889 7 7709152 [(.small 11, 3), (.small 181, 1), (.small 2, 5)]⟩,
  ⟨2113, .pock 1998727 2 7747 [(.small 127, 1), (.small 61, 1)], .pock 3994914081073 2 9392549 [(.small 1987, 1), (.small 163, 1), (.small 29, 1)]⟩,
  ⟨3491, .pock 1997351 2 39947 [(.small 929, 1), (.small 43, 1)], .pock 3989423197301 2 39894231973 [(.pock 39894231973 2 474931333 [(.pock 474931333 6 29196 [(.small 811, 1), (.small 3, 2), (.small 2, 2)], 1)], 1)]⟩,
  ⟨3001, .pock 1997843 2 12973 [(.pock 12973 2 1081 [(.small 47, 1), (.small 23, 1)], 1)], .pock 3991385652649 2 3502469 [(.small 3371, 1), (.small 1039, 1)]⟩,
  ⟨5557, .pock 1995289 2 83137 [(.pock 83137 2 433 [(.small 433, 1)], 1)], .pock 3981209062657 5 8191232 [(.small 653, 1), (.small 2, 8), (.small 7, 2)]⟩,
  ⟨7937, .pock 1992911 3 11723 [(.small 617, 1), (.small 19, 1)], .pock 3971757234017 3 18966688 [(.small 359, 1), (.small 127, 1), (.small 2, 5), (.small 13, 1)]⟩,
  ⟨83, .pock 2000767 2 2399 [(.small 2399, 1)], .pock 4003068595013 2 295822391 [(.pock 19543 2 3257 [(.small 3257, 1)], 1), (.pock 15137 3 1376 [(.small 43, 1), (.small 2, 5)], 1)]⟩,
  ⟨2161, .pock 1998691 2 3919 [(.small 3919, 1)], .pock 3994770379081 7 3168152 [(.small 743, 1), (.small 41, 1), (.small 13, 1), (.small 2, 3)]⟩,
  ⟨3851, .pock 1997003 2 2129 [(.small 2129, 1)], .pock 3988035804509 2 84128677 [(.pock 84128677 2 189479 [(.pock 189479 2 449 [(.small 449, 1)], 1)], 1)]⟩,
  ⟨359, .pock 2000497 2 41677 [(.small 587, 1), (.small 71, 1)], .pock 4001988375173 2 5853359 [(.small 443, 1), (.small 181, 1), (.small 73, 1)]⟩,
  ⟨127, .pock 2000731 2 3923 [(.small 3923, 1)], .pock 4002924550237 2 35498249 [(.small 1163, 1), (.small 233, 1), (.small 131, 1)]⟩,
  ⟨3203, .pock 1997657 2 3517 [(.small 3517, 1)], .pock 3990643742453 2 2120693 [(.pock 2120693 2 3293 [(.small 89, 1), (.small 37, 1)], 1)]⟩,
  ⟨3011, .pock 1997851 3 17525 [(.small 701, 1), (.small 5, 2)], .pock 3991417678301 2 2121853 [(.pock 2121853 2 176821 [(.small 1171, 1), (.small 151, 1)], 1)]⟩,
  ⟨5881, .pock 1994983 2 30227 [(.small 181, 1), (.small 167, 1)], .pock 3979991744689 2 2441521 [(.pock 2441521 2 3391 [(.small 3391, 1)], 1)]⟩,
  ⟨1823, .pock 1999043 2 999521 [(.pock 999521 2 6247 [(.pock 6247 2 347 [(.small 347, 1)], 1)], 1)], .pock 3996176235533 3 6558721 [(.small 197, 2), (.small 13, 2)]⟩,
  ⟨197, .pock 2000671 2 66689 [(.small 1361, 1), (.small 7, 2)], .pock 4002684488657 3 2691472 [(.small 3433, 1), (.small 7, 2), (.small 2, 4)]⟩,
  ⟨1321, .pock 1999549 2 55543 [(.small 829, 1), (.small 67, 1)], .pock 3998197945801 5 4044303 [(.small 3187, 1), (.small 47, 1), (.small 3, 3)]⟩,
  ⟨1361, .pock 1999511 2 3389 [(.small 3389, 1)], .pock 3998046088721 3 8485520 [(.small 1453, 1), (.small 73, 1), (.small 2, 4), (.small 5, 1)]⟩,
  ⟨521, .pock 2000353 2 20837 [(.small 311, 1), (.small 67, 1)], .pock 4001412395009 2 139558189 [(.pock 139558189 2 151037 [(.small 2069, 1), (.small 73, 1)], 1)]⟩,
  ⟨919, .pock 1999957 2 23809 [(.small 821, 1), (.small 29, 1)], .pock 3999828844573 2 4626556 [(.small 11, 4), (.small 79, 1), (.small 2, 2)]⟩,
  ⟨4127, .pock 1996751 5 20375 [(.small 163, 1), (.small 5, 3)], .pock 3987031579877 2 2355071 [(.small 1601, 1), (.small 1471, 1)]⟩,
  ⟨1013, .pock 1999867 2 30301 [(.small 193, 1), (.small 157, 1)], .pock 3999469041833 2 2196323 [(.small 1483, 1), (.small 1481, 1)]⟩,
  ⟨5851, .pock 1995031 2 199503 [(.small 821, 1), (.small 3, 5)], .pock 3980182913461 2 12558159 [(.small 787, 1), (.small 197, 1), (.small 3, 4)]⟩,
  ⟨7691, .pock 1993193 2 3413 [(.small 3413, 1)], .pock 3972877471349 2 2698753 [(.pock 2698753 5 128512 [(.small 2, 9), (.small 251, 1)], 1)]⟩,
  ⟨347, .pock 2000539 5 18873 [(.small 233, 1), (.small 3, 4)], .pock 4002156410237 2 8616943 [(.small 2273, 1), (.small 223, 1), (.small 17, 1)]⟩,
  ⟨2557, .pock 1998331 2 66611 [(.small 1129, 1), (.small 59, 1)], .pock 3993333318697 2 2084473 [(.small 3853, 1), (.small 541, 1)]⟩,
  ⟨3911, .pock 1996979 2 2861 [(.small 2861, 1)], .pock 3987940414541 2 15955591 [(.pock 15955591 2 75979 [(.pock 75979 2 5427 [(.small 3, 4), (.small 67, 1)], 1)], 1)]⟩,
  ⟨1901, .pock 1998991 2 3173 [(.small 167, 1), (.small 19, 1)], .pock 3995968628081 3 2920528 [(.small 739, 1), (.small 19, 1), (.small 2, 4), (.small 13, 1)]⟩,
  ⟨6841, .pock 1994053 2 1553 [(.small 1553, 1)], .pock 3976294152409 2 9658889 [(.pock 9658889 2 1207361 [(.small 2689, 1), (.small 449, 1)], 1)]⟩,
  ⟨1193, .pock 1999703 2 27023 [(.small 443, 1), (.small 61, 1)], .pock 3998813509073 2 680996851 [(.pock 680996851 2 156551 [(.small 1759, 1), (.small 89, 1)], 1)]⟩,
  ⟨577, .pock 2000321 3 3008 [(.small 2, 6), (.small 47, 1)], .pock 4001284434817 5 23058304 [(.small 1193, 1), (.small 151, 1), (.small 2, 7)]⟩,
  ⟨6553, .pock 1994347 2 110797 [(.small 1097, 1), (.small 101, 1)], .pock 3977462885113 5 3922056 [(.small 61, 1), (.small 47, 1), (.small 19, 1), (.small 3, 2), (.small 2, 3)]⟩
]

private theorem chunk8_ok : checkChunk 1000401 50 table8 = true := by
  decide +kernel

private def table9 : List Entry := [
  ⟨1031, .pock 1999871 2 199987 [(.small 881, 1), (.small 227, 1)], .pock 3999485077541 2 3036031 [(.small 701, 1), (.small 71, 1), (.small 61, 1)]⟩,
  ⟨911, .pock 1999993 2 83333 [(.small 499, 1), (.small 167, 1)], .pock 3999972828149 2 4784656493 [(.pock 4784656493 7 211673 [(.small 2749, 1), (.small 11, 1), (.small 7, 1)], 1)]⟩,
  ⟨409, .pock 2000497 2 41677 [(.small 587, 1), (.small 71, 1)], .pock 4001988413473 5 44332064 [(.small 7, 4), (.small 577, 1), (.small 2, 5)]⟩,
  ⟨461, .pock 2000447 2 3323 [(.small 3323, 1)], .pock 4001788411409 2 17828197 [(.small 1277, 1), (.small 607, 1), (.small 23, 1)]⟩,
  ⟨281, .pock 2000629 2 7939 [(.small 467, 1), (.small 17, 1)], .pock 4002516474041 2 386343289 [(.pock 386343289 2 101243 [(.small 739, 1), (.small 137, 1)], 1)]⟩,
  ⟨2371, .pock 1998541 2 3701 [(.small 3701, 1)], .pock 3994171745581 2 3156001 [(.pock 3156001 2 32875 [(.small 263, 1), (.small 5, 3)], 1)]⟩,
  ⟨11981, .pock 1988933 2 2659 [(.small 2659, 1)], .pock 3955997998889 2 2242253 [(.small 997, 1), (.small 173, 1), (.small 13, 1)]⟩,
  ⟨163, .pock 2000753 2 9619 [(.pock 9619 2 229 [(.small 229, 1)], 1)], .pock 4003012593253 2 11838049 [(.pock 11838049 2 123313 [(.small 389, 1), (.small 317, 1)], 1)]⟩,
  ⟨151, .pock 2000767 2 2399 [(.small 2399, 1)], .pock 4003068610789 2 1509452719 [(.pock 1509452719 2 97021 [(.pock 97021 2 539 [(.small 7, 2), (.small 11, 1)], 1)], 1)]⟩,
  ⟨1031, .pock 1999889 2 124993 [(.small 1033, 1), (.small 11, 2)], .pock 3999557073221 2 2035195 [(.small 829, 1), (.small 491, 1), (.small 5, 1)]⟩,
  ⟨1451, .pock 1999471 2 6059 [(.small 83, 1), (.small 73, 1)], .pock 3997886382341 2 199894319117 [(.pock 199894319117 2 475889 [(.pock 475889 3 29743 [(.small 607, 1), (.small 7, 2)], 1)], 1)]⟩,
  ⟨6781, .pock 1994143 2 2039 [(.small 2039, 1)], .pock 3976652272849 17 5380784 [(.small 3467, 1), (.small 97, 1), (.small 2, 4)]⟩,
  ⟨113, .pock 2000813 2 45473 [(.small 1229, 1), (.small 37, 1)], .pock 4003252673513 2 163906513 [(.pock 163906513 2 44347 [(.small 727, 1), (.small 61, 1)], 1)]⟩,
  ⟨257, .pock 2000671 2 66689 [(.small 1361, 1), (.small 7, 2)], .pock 4002684515777 3 91811008 [(.small 1531, 1), (.small 937, 1), (.small 2, 6)]⟩,
  ⟨2341, .pock 1998589 2 9797 [(.small 101, 1), (.small 97, 1)], .pock 3994363466521 11 4490920 [(.small 373, 1), (.small 43, 1), (.small 2, 3), (.small 7, 1), (.small 5, 1)]⟩,
  ⟨509, .pock 2000423 2 1000211 [(.pock 1000211 2 3449 [(.small 3449, 1)], 1)], .pock 4001692436993 3 245216768 [(.small 1171, 1), (.small 2, 9), (.small 409, 1)]⟩,
  ⟨281, .pock 2000653 2 5749 [(.pock 5749 2 479 [(.small 479, 1)], 1)], .pock 4002612504809 2 61852709 [(.small 1039, 1), (.small 1009, 1), (.small 59, 1)]⟩,
  ⟨283, .pock 2000653 2 5749 [(.pock 5749 2 479 [(.small 479, 1)], 1)], .pock 4002612505933 2 2957039 [(.small 3593, 1), (.small 823, 1)]⟩,
  ⟨3797, .pock 1997141 2 1637 [(.small 1637, 1)], .pock 3988586583497 3 8660147 [(.small 3083, 1), (.small 53, 2)]⟩,
  ⟨1123, .pock 1999817 2 2747 [(.small 67, 1), (.small 41, 1)], .pock 3999269292373 2 3830717713 [(.pock 3830717713 2 204109 [(.small 509, 1), (.small 401, 1)], 1)]⟩,
  ⟨1051, .pock 1999891 2 199989 [(.small 823, 1), (.small 3, 5)], .pock 3999565114381 2 2835855 [(.small 337, 1), (.small 17, 1), (.small 11, 1), (.small 3, 2), (.small 5, 1)]⟩,
  ⟨10301, .pock 1990643 2 23147 [(.small 293, 1), (.small 79, 1)], .pock 3962765643449 2 152367181 [(.pock 152367181 2 15773 [(.pock 15773 2 3943 [(.small 3943, 1)], 1)], 1)]⟩,
  ⟨257, .pock 2000689 2 41681 [(.pock 41681 2 521 [(.small 521, 1)], 1)], .pock 4002756540257 3 17092576 [(.small 773, 1), (.small 691, 1), (.small 2, 5)]⟩,
  ⟨277, .pock 2000671 2 66689 [(.small 1361, 1), (.small 7, 2)], .pock 4002684526417 2 83389260967 [(.pock 83389260967 2 704099 [(.small 11, 3), (.small 23, 2)], 1)]⟩,
  ⟨503, .pock 2000447 2 3323 [(.small 3323, 1)], .pock 4001788451813 2 77511979 [(.pock 77511979 2 23733 [(.small 293, 1), (.small 3, 4)], 1)]⟩,
  ⟨89, .pock 2000863 3 43497 [(.small 3, 5), (.small 179, 1)], .pock 4003452752513 3 5707648 [(.small 2, 7), (.small 61, 1), (.small 43, 1), (.small 17, 1)]⟩,
  ⟨2011, .pock 1998943 2 30287 [(.small 977, 1), (.small 31, 1)], .pock 3995777157349 2 191258719 [(.pock 191258719 2 32761 [(.small 181, 2)], 1)]⟩,
  ⟨1097, .pock 1999859 2 142847 [(.small 677, 1), (.small 211, 1)], .pock 3999437221097 2 4591439 [(.small 59, 2), (.small 1319, 1)]⟩,
  ⟨541, .pock 2000417 2 5683 [(.pock 5683 2 947 [(.small 947, 1)], 1)], .pock 4001668465489 2 157595639 [(.pock 19531 7 279 [(.small 31, 1), (.small 3, 2)], 1), (.pock 8069 2 2017 [(.small 2017, 1)], 1)]⟩,
  ⟨421, .pock 2000539 5 18873 [(.small 233, 1), (.small 3, 4)], .pock 4002156466921 2 5566901 [(.pock 5566901 2 55669 [(.small 311, 1), (.small 179, 1)], 1)]⟩,
  ⟨569, .pock 2000393 2 250049 [(.pock 250049 2 3907 [(.small 3907, 1)], 1)], .pock 4001572477073 2 2428138639 [(.pock 2428138639 2 134896591 [(.pock 134896591 5 313713 [(.small 1291, 1), (.small 3, 5)], 1)], 1)]⟩,
  ⟨1231, .pock 1999733 2 71419 [(.pock 71419 2 11903 [(.pock 11903 2 541 [(.small 541, 1)], 1)], 1)], .pock 3998933584189 2 3094393 [(.small 1063, 1), (.small 71, 1), (.small 41, 1)]⟩,
  ⟨3067, .pock 1997899 2 47569 [(.pock 47569 2 991 [(.small 991, 1)], 1)], .pock 3991609814557 2 4174573 [(.small 1013, 1), (.small 317, 1), (.small 13, 1)]⟩,
  ⟨1151, .pock 1999817 2 2747 [(.small 67, 1), (.small 41, 1)], .pock 3999269355989 2 2014996 [(.small 3677, 1), (.small 137, 1), (.small 2, 2)]⟩,
  ⟨2243, .pock 1998727 2 7747 [(.small 127, 1), (.small 61, 1)], .pock 3994914647093 2 3900781 [(.small 1069, 1), (.small 89, 1), (.small 41, 1)]⟩,
  ⟨2791, .pock 1998181 2 11101 [(.small 653, 1), (.small 17, 1)], .pock 3992735092861 2 29148307 [(.pock 29148307 2 15229 [(.small 157, 1), (.small 97, 1)], 1)]⟩,
  ⟨11, .pock 2000963 2 23267 [(.small 439, 1), (.small 53, 1)], .pock 4003852927469 2 30950287 [(.pock 30950287 2 5158381 [(.pock 5158381 2 85973 [(.small 577, 1), (.small 149, 1)], 1)], 1)]⟩,
  ⟨1109, .pock 1999867 2 30301 [(.small 193, 1), (.small 157, 1)], .pock 3999469245353 2 16792639 [(.small 1181, 1), (.small 241, 1), (.small 59, 1)]⟩,
  ⟨37, .pock 2000941 2 33349 [(.pock 33349 2 397 [(.small 397, 1)], 1)], .pock 4003764886777 2 299503657 [(.pock 299503657 7 39528 [(.small 3, 4), (.small 61, 1), (.small 2, 3)], 1)]⟩,
  ⟨3923, .pock 1997057 3 68864 [(.small 269, 1), (.small 2, 8)], .pock 3988252043333 2 3089228 [(.small 2729, 1), (.small 283, 1), (.small 2, 2)]⟩,
  ⟨1471, .pock 1999511 2 3389 [(.small 3389, 1)], .pock 3998046400021 2 22211368889 [(.pock 22211368889 3 735208 [(.small 3169, 1), (.small 29, 1), (.small 2, 3)], 1)]⟩,
  ⟨2851, .pock 1998133 2 166511 [(.small 619, 1), (.small 269, 1)], .pock 3992543608189 2 28439351 [(.small 2099, 1), (.small 797, 1), (.small 17, 1)]⟩,
  ⟨47, .pock 2000939 2 1000469 [(.small 1301, 1), (.small 769, 1)], .pock 4003756883837 2 17052647 [(.pock 17052647 2 655871 [(.small 1063, 1), (.small 617, 1)], 1)]⟩,
  ⟨2011, .pock 1998977 3 12416 [(.small 2, 7), (.small 97, 1)], .pock 3995913086629 2 4743419 [(.small 2753, 1), (.small 1723, 1)]⟩,
  ⟨3931, .pock 1997059 2 2797 [(.small 2797, 1)], .pock 3988260094381 2 66008939 [(.pock 66008939 2 33004469 [(.pock 33004469 2 17593 [(.small 241, 1), (.small 73, 1)], 1)], 1)]⟩,
  ⟨2351, .pock 1998641 2 3569 [(.small 83, 1), (.small 43, 1)], .pock 3994571369381 2 40211107 [(.small 2909, 1), (.small 601, 1), (.small 23, 1)]⟩,
  ⟨181, .pock 2000813 2 45473 [(.small 1229, 1), (.small 37, 1)], .pock 4003252693369 2 2029051 [(.pock 2029051 2 40581 [(.small 3, 5), (.small 167, 1)], 1)]⟩,
  ⟨1459, .pock 1999537 5 8656 [(.small 541, 1), (.small 2, 4)], .pock 3998150340133 2 3503084 [(.small 101, 1), (.small 29, 1), (.small 23, 1), (.small 13, 1), (.small 2, 2)]⟩,
  ⟨3407, .pock 1997591 2 28537 [(.pock 28537 2 1189 [(.small 41, 1), (.small 29, 1)], 1)], .pock 3990381404117 2 26518391 [(.small 983, 1), (.small 509, 1), (.small 53, 1)]⟩,
  ⟨73, .pock 2000927 2 32273 [(.small 547, 1), (.small 59, 1)], .pock 4003708864513 10 13490176 [(.small 2, 11), (.small 941, 1), (.small 7, 1)]⟩
]

private theorem chunk9_ok : checkChunk 1000451 50 table9 = true := by
  decide +kernel

end OMA.P_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H1

open OMA.P_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a227908_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi _
  by_cases h0 : n < 1000051
  · exact checkChunk_sound 1000001 50 table0 chunk0_ok n (by omega) h0
  by_cases h1 : n < 1000101
  · exact checkChunk_sound 1000051 50 table1 chunk1_ok n (by omega) h1
  by_cases h2 : n < 1000151
  · exact checkChunk_sound 1000101 50 table2 chunk2_ok n (by omega) h2
  by_cases h3 : n < 1000201
  · exact checkChunk_sound 1000151 50 table3 chunk3_ok n (by omega) h3
  by_cases h4 : n < 1000251
  · exact checkChunk_sound 1000201 50 table4 chunk4_ok n (by omega) h4
  by_cases h5 : n < 1000301
  · exact checkChunk_sound 1000251 50 table5 chunk5_ok n (by omega) h5
  by_cases h6 : n < 1000351
  · exact checkChunk_sound 1000301 50 table6 chunk6_ok n (by omega) h6
  by_cases h7 : n < 1000401
  · exact checkChunk_sound 1000351 50 table7 chunk7_ok n (by omega) h7
  by_cases h8 : n < 1000451
  · exact checkChunk_sound 1000401 50 table8 chunk8_ok n (by omega) h8
  exact checkChunk_sound 1000451 50 table9 chunk9_ok n (by omega) (by omega)
