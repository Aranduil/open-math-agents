import OMAReductions.R_oeis_a087564_R1_H1_R1_H2_R1_H2_R1

/-!
# Primes one above products of consecutive integers with starts 606 to 1209

The Pocklington checker is adapted from @chrisneeley, who extended
the preceding interval's argument. See proofs/oeis-a087564.R1.H1.R1.H2.R1.H1.lean,
blob 26e4de650e05acfa03c5bb4b8b3cc951548810c8. The factorial split in
longEndpoint follows @julianibarz in reductions/oeis-a087564.R1.lean.
Original problem at https://oeis.org/A087564.

All 604 certificates are new. For each a there is a length k ≤ 1002 such
that (a+1)⋯(a+k) + 1 is prime. The only length in the table with k ≥ a
is k = 1002 at a = 776. The short-interval hypothesis cannot by itself
dispose of that row. For a long witness we use Wilson's theorem and show
the congruence would contradict primality by yielding a divisor whose
square is at most the certified prime.
-/

namespace OMA.RisingPrimes1209

private def risingProd (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => risingProd a k * (a + k + 1)

private lemma factorial_div_eq_risingProd (a : ℕ) :
    ∀ k : ℕ, (a + k).factorial / a.factorial = risingProd a k
  | 0 => by simp [risingProd, Nat.div_self (Nat.factorial_pos a)]
  | k + 1 => by
    have hdvd : a.factorial ∣ (a + k).factorial :=
      Nat.factorial_dvd_factorial (Nat.le_add_right a k)
    rw [show a + (k + 1) = (a + k) + 1 by omega, Nat.factorial_succ,
        Nat.mul_div_assoc _ hdvd, factorial_div_eq_risingProd a k, risingProd, mul_comm]

private def modPowOpt : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, _, acc => if e = 0 then some acc else none
  | fuel + 1, b, e, m, acc =>
    if e = 0 then some acc
    else modPowOpt fuel ((b * b) % m) (e / 2) m (if e % 2 = 1 then (acc * b) % m else acc)

private lemma modPowOpt_eq :
    ∀ fuel b e m acc r, acc % m = acc → modPowOpt fuel b e m acc = some r →
      r = (acc * b ^ e) % m
  | 0, b, e, m, acc, r, hacc, h => by
    simp only [modPowOpt] at h
    split_ifs at h with he
    · subst he; cases h; simp [hacc]
  | fuel + 1, b, e, m, acc, r, hacc, h => by
    simp only [modPowOpt] at h
    split_ifs at h with he hodd
    · subst he; cases h; simp [hacc]
    · have ih := modPowOpt_eq fuel ((b * b) % m) (e / 2) m ((acc * b) % m) r (Nat.mod_mod _ _) h
      rw [ih]
      have hme : ((acc * b) % m) * ((b * b) % m) ^ (e / 2) ≡ (acc * b) * (b * b) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      rw [hme]
      congr 1
      have he2 : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [he2, pow_add, pow_one, pow_mul]
      ring
    · have ih := modPowOpt_eq fuel ((b * b) % m) (e / 2) m acc r hacc h
      rw [ih]
      have hme : acc * ((b * b) % m) ^ (e / 2) ≡ acc * (b * b) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      rw [hme]
      congr 1
      have he2 : e = 2 * (e / 2) := by omega
      conv_rhs => rw [he2, pow_mul]
      ring

private def stripOne : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, r, f, rem =>
    if rem % r = 0 then stripOne fuel r (f * r) (rem / r)
    else some (f, rem)

private lemma stripOne_spec (r : ℕ) :
    ∀ fuel f rem f' rem',
      stripOne fuel r f rem = some (f', rem') →
      f' * rem' = f * rem ∧ ¬ (r ∣ rem') ∧ (∃ e, f' = f * r ^ e)
  | 0, _, _, _, _, h => by simp [stripOne] at h
  | fuel + 1, f, rem, f', rem', h => by
    simp only [stripOne] at h
    split_ifs at h with hd
    · have hrdvd : r ∣ rem := Nat.dvd_of_mod_eq_zero hd
      obtain ⟨h1, h2, e, he⟩ := stripOne_spec r fuel (f * r) (rem / r) f' rem' h
      refine ⟨?_, h2, e + 1, ?_⟩
      · rw [h1, mul_assoc, Nat.mul_div_cancel' hrdvd]
      · rw [he, pow_succ]; ring
    · cases h
      exact ⟨rfl, fun hdvd => hd (Nat.mod_eq_zero_of_dvd hdvd), 0, by simp⟩

private def extractList : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], f, rem => some (f, rem)
  | r :: rs, f, rem =>
    match stripOne 1100 r 1 rem with
    | none => none
    | some (fr, rem') => extractList rs (f * fr) rem'

private lemma extractList_spec :
    ∀ ps f rem F R,
      (∀ r ∈ ps, r.Prime) →
      extractList ps f rem = some (F, R) →
      F * R = f * rem ∧
      (∀ q, q.Prime → q ∣ F → q ∣ f ∨ q ∈ ps) ∧
      (∀ r ∈ ps, ¬ (r ∣ R)) ∧
      R ∣ rem
  | [], f, rem, F, R, _, h => by
    simp only [extractList] at h
    cases h
    exact ⟨rfl, fun _ _ hq => Or.inl hq, fun _ hr => by simp at hr, dvd_refl _⟩
  | r :: rs, f, rem, F, R, hps, h => by
    simp only [extractList] at h
    cases hs : stripOne 1100 r 1 rem with
    | none => simp [hs] at h
    | some pair =>
      rcases pair with ⟨fr, rem'⟩
      simp only [hs] at h
      have hr : r.Prime := hps r (by simp)
      have hrs : ∀ s ∈ rs, s.Prime := fun s hs' => hps s (by simp [hs'])
      obtain ⟨hfr_mul, hnr, e, he⟩ := stripOne_spec r 1100 1 rem fr rem' hs
      simp only [one_mul] at hfr_mul he
      obtain ⟨hFR, hqF, hns, hR_dvd⟩ := extractList_spec rs (f * fr) rem' F R hrs h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hFR, mul_assoc, hfr_mul]
      · intro q hq hqdvd
        rcases hqF q hq hqdvd with hqffr | hqrs
        · rcases hq.dvd_mul.mp hqffr with hqf | hqfr
          · exact Or.inl hqf
          · rw [he] at hqfr
            have hqr : q ∣ r := hq.dvd_of_dvd_pow hqfr
            have hqeq : q = r := (hr.eq_one_or_self_of_dvd q hqr).resolve_left hq.ne_one
            exact Or.inr (by simp [hqeq])
        · exact Or.inr (by simp [hqrs])
      · intro s hs'
        simp only [List.mem_cons] at hs'
        rcases hs' with rfl | hsrs
        · exact fun hdvd => hnr (dvd_trans hdvd hR_dvd)
        · exact hns s hsrs
      · exact dvd_trans hR_dvd ⟨fr, by rw [mul_comm, hfr_mul]⟩

private def noDivisors (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (n % (d + 2) != 0) && noDivisors n (d + 1)

private lemma noDivisors_sound (n : ℕ) :
    ∀ k, noDivisors n k = true → ∀ d, 2 ≤ d → d ≤ k → ¬ (d ∣ n)
  | 0, _, d, h2, hk => by omega
  | 1, _, d, h2, hk => by omega
  | k + 2, h, d, h2, hk => by
    simp only [noDivisors, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact fun hdvd => h.1 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact noDivisors_sound n (k + 1) h.2 d h2 (by omega)

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivisors n (n - 1)

private lemma isPrimeSmall_sound (n : ℕ) (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_lt']
  exact ⟨h.1, fun m hm2 hmlt => noDivisors_sound n (n - 1) h.2 m hm2 (by omega)⟩

private theorem pocklington_prime (n F R b : ℕ) (ps : List ℕ)
    (hn : 1 ≤ n)
    (hps : ∀ r ∈ ps, r.Prime)
    (hext : extractList ps 1 n = some (F, R))
    (hsq : n + 1 ≤ F * F)
    (hb1_eq : 1 = b ^ n % (n + 1))
    (hbg : ∀ r ∈ ps, ∃ v, v = b ^ (n / r) % (n + 1) ∧
      1 ≤ v ∧ Nat.gcd (v - 1) (n + 1) = 1) :
    (n + 1).Prime := by
  set p := n + 1 with hp_def
  have hp2 : 2 ≤ p := by omega
  by_contra hnp
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_sq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hFR, hqF, hns, _⟩ := extractList_spec ps 1 n F R hps hext
  simp only [one_mul] at hFR
  have hbn_zmod : (b : ZMod q) ^ n = 1 := by
    have h1 : ((b ^ n % p : ℕ) : ZMod q) = (1 : ZMod q) := by
      rw [← hb1_eq]; simp
    have h2 : ((b ^ n % p : ℕ) : ZMod q) = ((b ^ n : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ _).of_dvd hq_dvd)
    rw [h2] at h1
    simpa using h1
  have hb_ne : (b : ZMod q) ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow (by omega)] at hbn_zmod
    exact zero_ne_one hbn_zmod
  set d := orderOf (b : ZMod q)
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one hbn_zmod
  have hd_dvd_q1 : d ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb_ne)
  have hF_pos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with rfl | hpos
    · simp at hsq
    · exact hpos
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_n (by omega)
  have hF_dvd_d : F ∣ d := by
    rw [← Nat.factorization_le_iff_dvd hF_pos.ne' hd_pos.ne']
    intro r
    by_cases hrF : r ∣ F
    · by_cases hrp : r.Prime
      · have hr_mem : r ∈ ps := by
          rcases hqF r hrp hrF with h1 | hmem
          · exact absurd (Nat.dvd_one.mp h1) hrp.ne_one
          · exact hmem
        have hr_ndvd_R : ¬ (r ∣ R) := hns r hr_mem
        have hR_pos : 0 < R := by
          rcases Nat.eq_zero_or_pos R with rfl | hpos
          · simp at hFR; omega
          · exact hpos
        have hFR_fac : n.factorization r = F.factorization r := by
          rw [← hFR, Nat.factorization_mul hF_pos.ne' hR_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hr_ndvd_R, add_zero]
        rw [← hFR_fac]
        by_contra hlt
        push Not at hlt
        have hr_dvd_n : r ∣ n := dvd_trans hrF ⟨R, hFR.symm⟩
        have hnr_pos : 0 < n / r := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd_n) hrp.pos
        have hd_dvd_nr : d ∣ n / r := by
          rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hnr_pos.ne']
          intro s
          have hns_fac : (n / r).factorization s = n.factorization s - r.factorization s := by
            rw [Nat.factorization_div hr_dvd_n, Finsupp.tsub_apply]
          rw [hns_fac]
          by_cases hsr : s = r
          · subst hsr
            rw [hrp.factorization_self]
            omega
          · have : r.factorization s = 0 := by
              simp [Nat.Prime.factorization hrp, Ne.symm hsr]
            rw [this, Nat.sub_zero]
            exact (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd_dvd_n s
        have hbnr_zmod : (b : ZMod q) ^ (n / r) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp hd_dvd_nr
        obtain ⟨v, hv_eq, hv1, hgcd⟩ := hbg r hr_mem
        have hv_zmod : (v : ZMod q) = 1 := by
          rw [hv_eq]
          have hmod_eq : ((b ^ (n / r) % p : ℕ) : ZMod q) = ((b ^ (n / r) : ℕ) : ZMod q) :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ _).of_dvd hq_dvd)
          rw [hmod_eq]
          simpa using hbnr_zmod
        have hq_dvd_v1 : q ∣ v - 1 := by
          rw [← ZMod.natCast_eq_zero_iff]
          rw [Nat.cast_sub hv1, hv_zmod, Nat.cast_one, sub_self]
        have hq_dvd_1 : q ∣ 1 := hgcd ▸ Nat.dvd_gcd hq_dvd_v1 hq_dvd
        exact hq.not_dvd_one hq_dvd_1
      · rw [Nat.factorization_eq_zero_of_not_prime F hrp]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_dvd hrF]; exact Nat.zero_le _
  have hF_dvd_q1 : F ∣ q - 1 := dvd_trans hF_dvd_d hd_dvd_q1
  have hF_le : F ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hF_dvd_q1
  have hF_lt_q : F < q := by omega
  have : F * F < q * q := Nat.mul_lt_mul'' hF_lt_q hF_lt_q
  omega

private def mp (b e p : ℕ) := modPowOpt 11000 b e p (1 % p)

private lemma mp_spec {b e p z : ℕ} (hp : 1 < p) (h : mp b e p = some z) :
    z = b ^ e % p := by
  have hh := modPowOpt_eq 11000 b e p (1 % p) z (Nat.mod_mod _ _) h
  rwa [Nat.mod_eq_of_lt hp, one_mul] at hh

private lemma share {b n L y r v : ℕ} (hn : 1 ≤ n) (hL : L ∣ n)
    (hy : mp b (n / L) (n+1) = some y) (hr : r ∣ L)
    (hv : mp y (L / r) (n+1) = some v) :
    v = b ^ (n / r) % (n+1) := by
  have hp : 1 < n + 1 := by omega
  rw [mp_spec hp hv, mp_spec hp hy]
  have h := (Nat.mod_modEq (b ^ (n / L)) (n+1)).pow (L / r)
  rw [h, ← pow_mul, ← Nat.mul_div_assoc _ hr, Nat.div_mul_cancel hL]

private def tailChecks (n L y : ℕ) (ps : List ℕ) : Bool :=
  (mp y L (n+1) == some 1) &&
  ps.all (fun r =>
    decide (r ∣ L) &&
    match mp y (L / r) (n+1) with
    | none => false
    | some v => decide (1 ≤ v) && (Nat.gcd (v - 1) (n+1) == 1))

private def sharedChecks (n b : ℕ) (ps : List ℕ) : Bool :=
  let L := ps.prod
  decide (L ∣ n) &&
  match mp b (n / L) (n+1) with
  | none => false
  | some y => tailChecks n L y ps

private lemma certify (n F R b : ℕ) (ps : List ℕ) (hn : 1 ≤ n)
    (hps : ∀ r ∈ ps, r.Prime) (hext : extractList ps 1 n = some (F, R))
    (hsq : n + 1 ≤ F * F) (h : sharedChecks n b ps = true) : (n + 1).Prime := by
  simp only [sharedChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hL, h⟩
  cases hy : mp b (n / ps.prod) (n+1) with
  | none => simp [hy] at h
  | some y =>
    simp only [hy, tailChecks, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨h1, hh⟩ := h
    refine pocklington_prime n F R b ps hn hps hext hsq ?_ ?_
    · have v := share hn hL hy (one_dvd ps.prod) (v := 1) (by simpa using h1)
      simpa only [Nat.div_one] using v
    · intro r hr
      have hgr := hh r hr
      simp only [decide_eq_true_eq] at hgr
      cases hv : mp y (ps.prod / r) (n+1) with
      | none => simp [hv] at hgr
      | some v =>
        simp only [hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgr
        exact ⟨v, share hn hL hy hgr.1 hv, hgr.2.1, hgr.2.2⟩

private def checkCert (a k b : ℕ) (ps : List ℕ) : Bool :=
  let n := risingProd a k
  decide (1 ≤ n) && ps.all isPrimeSmall &&
  match extractList ps 1 n with
  | none => false
  | some (F, _) => decide (n + 1 ≤ F * F) && sharedChecks n b ps

private lemma checkCert_sound (a k b : ℕ) (ps : List ℕ)
    (h : checkCert a k b ps = true) :
    ((a + k).factorial / a.factorial + 1).Prime := by
  rw [factorial_div_eq_risingProd]
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hn, hps⟩, hmatch⟩
  cases hext : extractList ps 1 (risingProd a k) with
  | none => simp [hext] at hmatch
  | some pair =>
    rcases pair with ⟨F, R⟩
    simp only [hext, Bool.and_eq_true, decide_eq_true_eq] at hmatch
    exact certify _ _ _ b ps hn (fun r hr => isPrimeSmall_sound r (hps r hr))
      hext hmatch.1 hmatch.2

private def checkEntry (e : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (a,k,b,ps) := e
  decide (1 ≤ k ∧ k ≤ 1002) && checkCert a k b ps

private def rows605 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (605, 1, 2, [101]),
  (606, 16, 37, [2, 3, 619, 617, 613, 607, 311, 307]),
  (607, 74, 173, [2, 3, 5, 7, 13, 11, 17, 19, 29, 23, 61, 47]),
  (608, 2, 2, [61, 29]),
  (609, 9, 31, [617, 613, 307, 2, 103, 3]),
  (610, 13, 37, [3, 2, 619, 617, 613, 311, 307]),
  (611, 1, 2, [17, 3]),
  (612, 17, 29, [2, 5, 3, 619, 617, 613, 313, 311]),
  (613, 6, 2, [619, 617, 307, 103]),
  (614, 23, 43, [2, 5, 3, 7, 631, 619, 617, 317]),
  (615, 1, 3, [11, 2]),
  (616, 129, 199, [2, 3, 5, 7, 11, 13, 19, 17, 23, 31, 37, 29]),
  (617, 1, 2, [103]),
  (618, 29, 41, [2, 5, 3, 7, 647, 643, 641, 631, 619, 23]),
  (619, 6, 17, [5, 311, 2, 89]),
  (620, 2, 2, [311, 3]),
  (621, 15, 41, [2, 5, 3, 631, 317, 313, 311]),
  (622, 10, 29, [5, 2, 631, 313, 157]),
  (623, 2, 2, [5]),
  (624, 3, 3, [5, 313]),
  (625, 2, 2, [313, 19]),
  (626, 35, 89, [2, 3, 5, 7, 11, 661, 659, 653, 647, 643, 641]),
  (627, 3, 2, [157, 37, 17]),
  (628, 6, 2, [631, 317, 211, 79]),
  (629, 1, 3, [3, 7]),
  (630, 7, 2, [631, 317, 211, 127, 79])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok605 : rows605.all checkEntry = true := by decide +kernel

private def rows631 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (631, 24, 37, [2, 3, 5, 7, 653, 647, 643, 641, 317]),
  (632, 10, 17, [2, 641, 317, 3, 211, 127]),
  (633, 9, 19, [2, 641, 317, 127, 107]),
  (634, 2, 2, [127, 53]),
  (635, 51, 211, [2, 3, 7, 5, 13, 11, 19, 17, 31, 29, 683]),
  (636, 7, 23, [643, 641, 2, 107]),
  (637, 8, 13, [2, 643, 641, 107, 3]),
  (638, 12, 31, [2, 3, 647, 643, 641, 5]),
  (639, 1, 3, [2]),
  (640, 3, 2, [643, 641]),
  (641, 1, 2, [107]),
  (642, 52, 157, [2, 3, 7, 5, 13, 11, 23, 19, 17, 43, 31, 691]),
  (643, 2, 2, [43, 23]),
  (644, 36, 101, [2, 3, 5, 13, 7, 17, 11, 677, 673, 661, 659]),
  (645, 1, 2, [19, 17]),
  (646, 7, 2, [653, 647, 3, 163]),
  (647, 5, 17, [3, 163, 2, 59]),
  (648, 3, 3, [59, 31, 5]),
  (649, 6, 3, [653, 163, 131, 5]),
  (650, 6, 13, [653, 163, 131, 2]),
  (651, 1, 2, [163]),
  (652, 23, 53, [2, 3, 5, 673, 661, 659, 653, 7, 337]),
  (653, 3, 2, [131, 109, 41]),
  (654, 3, 2, [131, 73, 41]),
  (655, 10, 29, [2, 661, 659, 331, 83, 3]),
  (656, 15, 71, [3, 2, 661, 659, 331, 223, 167, 5])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok631 : rows631.all checkEntry = true := by decide +kernel

private def rows657 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (657, 1, 2, [47]),
  (658, 8, 29, [661, 659, 331, 2, 83]),
  (659, 1, 2, [11, 5]),
  (660, 8, 11, [661, 331, 167, 2, 83]),
  (661, 76, 107, [2, 3, 5, 7, 11, 13, 19, 17, 23, 29, 67, 61]),
  (662, 12, 31, [2, 673, 337, 3, 223, 167, 83]),
  (663, 20, 47, [2, 3, 5, 683, 677, 673, 7, 337, 227]),
  (664, 32, 101, [2, 3, 7, 5, 13, 11, 29, 691, 683, 677]),
  (665, 22, 127, [2, 3, 7, 5, 683, 677, 673, 337, 229]),
  (666, 10, 71, [2, 673, 337, 3, 223, 13]),
  (667, 2, 2, [223, 167]),
  (668, 3, 2, [223, 67, 61])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok657 : rows657.all checkEntry = true := by decide +kernel

private def rows669 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (669, 379, 563, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 41]),
  (670, 2, 5, [61, 2]),
  (671, 1, 5, [2]),
  (672, 11, 43, [683, 677, 673, 337, 2, 3])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok669 : rows669.all checkEntry = true := by decide +kernel

private def rows673 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (673, 49, 191, [2, 3, 5, 7, 13, 19, 11, 17, 31, 719, 709, 701]),
  (674, 24, 101, [2, 3, 7, 5, 13, 691, 683, 677, 349]),
  (675, 1, 2, [13]),
  (676, 2, 2, [677, 113]),
  (677, 24, 47, [2, 7, 3, 5, 701, 691, 683, 349, 347]),
  (678, 5, 2, [683, 227, 97]),
  (679, 22, 59, [2, 3, 7, 5, 701, 691, 683, 349, 347]),
  (680, 3, 2, [683, 227]),
  (681, 1, 3, [31]),
  (682, 3, 2, [683, 137]),
  (683, 3, 2, [7, 137]),
  (684, 3, 2, [7, 229]),
  (685, 2, 2, [7, 229]),
  (686, 8, 19, [691, 347, 2, 229, 173]),
  (687, 3, 17, [53, 43, 2]),
  (688, 100, 211, [2, 3, 5, 7, 11, 13, 19, 17, 23, 29, 41, 37, 31]),
  (689, 1, 2, [23, 5]),
  (690, 48, 127, [2, 3, 5, 7, 11, 19, 17, 13, 41, 29, 733, 727]),
  (691, 8, 2, [349, 347, 233, 173, 139]),
  (692, 15, 61, [2, 3, 701, 5, 353, 349, 347]),
  (693, 14, 23, [2, 3, 701, 5, 353, 349, 347]),
  (694, 3, 3, [139, 41, 29]),
  (695, 2, 2, [41, 29]),
  (696, 7, 2, [701, 349, 233, 3, 41]),
  (697, 7, 29, [2, 701, 349, 233]),
  (698, 37, 107, [2, 3, 5, 7, 11, 19, 13, 733, 727, 719])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok673 : rows673.all checkEntry = true := by decide +kernel

private def rows699 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (699, 1, 2, [5, 7]),
  (700, 2, 11, [701, 3]),
  (701, 6, 29, [353, 2, 101, 3]),
  (702, 13, 41, [2, 709, 353, 3, 5, 11, 101, 89]),
  (703, 16, 19, [2, 3, 719, 709, 359, 353, 239, 179]),
  (704, 9, 17, [709, 353, 2, 101, 89, 3]),
  (705, 14, 29, [2, 719, 709, 359, 353, 3, 239, 179]),
  (706, 23, 83, [3, 2, 5, 7, 11, 727, 719, 709, 19]),
  (707, 1, 2, [59]),
  (708, 6, 11, [709, 89, 79, 71, 2]),
  (709, 10, 29, [719, 359, 2, 239, 179, 89]),
  (710, 3, 3, [89, 79, 31]),
  (711, 5, 43, [179, 89, 2, 31]),
  (712, 9, 19, [719, 359, 2, 239, 179, 103]),
  (713, 31, 47, [2, 3, 7, 5, 11, 19, 13, 743, 739]),
  (714, 7, 2, [719, 359, 239, 179]),
  (715, 7, 17, [719, 19, 359, 2]),
  (716, 20, 47, [2, 3, 5, 7, 733, 727, 719, 367]),
  (717, 1, 2, [359]),
  (718, 15, 23, [3, 2, 733, 727, 719, 5, 19]),
  (719, 2, 13, [103, 2]),
  (720, 3, 2, [19, 241]),
  (721, 13, 53, [3, 2, 733, 727, 367, 19, 241]),
  (722, 41, 71, [2, 3, 5, 7, 11, 13, 29, 761, 757, 751, 743]),
  (723, 5, 2, [727, 181, 11]),
  (724, 9, 37, [3, 733, 727, 2, 5])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok699 : rows699.all checkEntry = true := by decide +kernel

private def rows725 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (725, 1, 2, [11]),
  (726, 14, 71, [3, 2, 739, 733, 727, 367]),
  (727, 2, 2, [3]),
  (728, 5, 2, [3, 733, 73]),
  (729, 6, 2, [733, 367, 73, 61]),
  (730, 3, 2, [733, 61]),
  (731, 1, 2, [61]),
  (732, 7, 13, [739, 733, 367, 2]),
  (733, 24, 43, [2, 3, 5, 7, 757, 751, 743, 739, 373]),
  (734, 2, 13, [7, 2]),
  (735, 14, 59, [2, 743, 739, 3, 373, 149, 11, 107]),
  (736, 12, 29, [2, 743, 739, 3, 373, 149, 11]),
  (737, 1, 2, [41]),
  (738, 76, 233, [2, 3, 5, 7, 11, 13, 19, 17, 37, 31, 29, 23, 53, 47]),
  (739, 3, 2, [53, 37, 19]),
  (740, 29, 37, [2, 3, 5, 7, 13, 769, 761, 757, 751, 743]),
  (741, 1, 2, [53]),
  (742, 2, 2, [743, 31]),
  (743, 3, 2, [373, 149]),
  (744, 3, 2, [373, 149]),
  (745, 10, 41, [751, 5, 2, 373, 251, 151]),
  (746, 2, 3, [83, 17]),
  (747, 5, 19, [751, 2, 5, 107]),
  (748, 3, 2, [751, 5]),
  (749, 1, 2, [5]),
  (750, 3, 2, [751, 251])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok725 : rows725.all checkEntry = true := by decide +kernel

private def rows751 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (751, 7, 11, [757, 379, 2, 251]),
  (752, 5, 2, [757, 251, 151]),
  (753, 6, 7, [757, 379, 151, 3]),
  (754, 2, 5, [151, 3]),
  (755, 1, 2, [3, 7]),
  (756, 9, 13, [761, 757, 379, 191, 2, 127]),
  (757, 3, 2, [379, 23, 19]),
  (758, 10, 31, [2, 761, 383, 3, 191]),
  (759, 1, 3, [19, 2]),
  (760, 2, 2, [761, 127]),
  (761, 2, 2, [127, 109]),
  (762, 7, 11, [2, 769, 383, 191]),
  (763, 5, 11, [2, 383, 191]),
  (764, 3, 2, [383, 59]),
  (765, 17, 79, [2, 773, 769, 3, 5, 389, 383, 257]),
  (766, 5, 17, [769, 2, 257]),
  (767, 1, 7, [2]),
  (768, 5, 2, [773, 769, 257]),
  (769, 3, 2, [257, 193]),
  (770, 19, 53, [2, 3, 787, 773, 5, 389, 7, 263, 257]),
  (771, 1, 2, [193]),
  (772, 2, 2, [773, 43]),
  (773, 99, 307, [2, 3, 5, 7, 11, 13, 17, 29, 19, 31, 23, 43, 41]),
  (774, 3, 2, [97, 37, 31]),
  (775, 8, 47, [389, 3, 2, 97, 71, 41])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok751 : rows751.all checkEntry = true := by decide +kernel

private def rows776 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (776, 1002, 1787, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok776 : rows776.all checkEntry = true := by decide +kernel

private def rows777 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (777, 8, 79, [389, 2, 157, 3, 71, 7]),
  (778, 3, 2, [71, 41, 19]),
  (779, 22, 31, [2, 3, 5, 7, 797, 787, 397, 17, 263]),
  (780, 56, 97, [2, 3, 5, 7, 11, 17, 13, 23, 19, 29, 829, 827, 823]),
  (781, 2, 2, [29, 3]),
  (782, 31, 127, [2, 3, 7, 5, 29, 811, 809, 797, 787, 401, 397]),
  (783, 6, 2, [787, 263, 197, 157]),
  (784, 2, 2, [157, 131]),
  (785, 1, 2, [131]),
  (786, 11, 17, [797, 787, 2, 397, 263, 199, 197]),
  (787, 3, 2, [263, 197]),
  (788, 3, 2, [263, 113]),
  (789, 6, 2, [397, 113, 79, 61, 53]),
  (790, 5, 2, [397, 113, 61, 53]),
  (791, 2, 2, [61, 13]),
  (792, 6, 2, [797, 397, 199, 61]),
  (793, 40, 157, [2, 3, 5, 7, 17, 13, 11, 829, 827, 823, 821, 811]),
  (794, 9, 41, [797, 2, 401, 199, 5, 89]),
  (795, 1, 2, [199]),
  (796, 9, 29, [797, 2, 401, 5, 89, 3]),
  (797, 2, 3, [47, 19]),
  (798, 20, 97, [2, 3, 5, 811, 809, 409, 401, 17, 271]),
  (799, 11, 41, [2, 3, 809, 5, 401]),
  (800, 2, 2, [401, 89]),
  (801, 5, 2, [401, 73, 67, 31]),
  (802, 36, 89, [2, 3, 5, 7, 11, 13, 31, 829, 827, 823, 821, 811])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok777 : rows777.all checkEntry = true := by decide +kernel

private def rows803 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (803, 122, 193, [2, 3, 5, 7, 11, 13, 17, 23, 19, 29, 37, 31, 43, 41]),
  (804, 57, 67, [2, 3, 5, 7, 13, 11, 29, 23, 19, 17, 43, 41]),
  (805, 29, 173, [2, 3, 7, 5, 13, 829, 827, 823, 821, 811]),
  (806, 34, 53, [2, 3, 5, 7, 11, 839, 829, 827, 823, 821, 811]),
  (807, 1, 2, [101]),
  (808, 5, 2, [811, 809, 271]),
  (809, 1, 3, [3]),
  (810, 9, 23, [811, 409, 271, 2, 163, 3]),
  (811, 2, 2, [271, 29]),
  (812, 5, 2, [271, 163, 43, 37]),
  (813, 3, 13, [163, 37, 2]),
  (814, 7, 23, [821, 409, 163, 2, 43]),
  (815, 3, 5, [409, 43, 2]),
  (816, 15, 71, [3, 2, 829, 827, 823, 821, 5, 409]),
  (817, 2, 2, [409, 13]),
  (818, 2, 2, [41, 13, 3]),
  (819, 1, 2, [41]),
  (820, 6, 3, [823, 821, 137, 103]),
  (821, 1, 2, [137]),
  (822, 3, 2, [823, 103]),
  (823, 14, 29, [2, 3, 829, 827, 5, 7, 277]),
  (824, 2, 2, [59, 5]),
  (825, 1, 2, [59]),
  (826, 2, 2, [827, 23]),
  (827, 1, 2, [23, 3]),
  (828, 7, 11, [829, 277, 2, 167, 139])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok803 : rows803.all checkEntry = true := by decide +kernel

private def rows829 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (829, 3, 11, [277, 2]),
  (830, 19, 43, [2, 3, 7, 13, 11, 29, 839, 421]),
  (831, 6, 23, [2, 167, 139, 3]),
  (832, 3, 2, [167, 139, 7]),
  (833, 5, 2, [419, 167, 139, 3]),
  (834, 3, 5, [167, 31, 3]),
  (835, 2, 2, [31, 3]),
  (836, 8, 2, [29, 839, 421, 419, 281]),
  (837, 1, 2, [419]),
  (838, 2, 11, [839, 2]),
  (839, 56, 113, [2, 3, 5, 7, 11, 13, 17, 29, 19, 47, 37, 887, 883]),
  (840, 18, 41, [2, 3, 13, 11, 857, 853, 29, 5]),
  (841, 8, 17, [421, 283, 281, 2, 211]),
  (842, 5, 2, [281, 211, 13, 11]),
  (843, 35, 101, [2, 3, 5, 13, 7, 11, 17, 877, 863, 859, 857]),
  (844, 12, 31, [2, 853, 3, 5, 283, 13, 11]),
  (845, 2, 2, [11, 47]),
  (846, 6, 19, [283, 2, 11, 71, 53]),
  (847, 9, 31, [2, 853, 283, 5, 107, 3]),
  (848, 23, 83, [2, 3, 5, 17, 863, 859, 857, 853, 433, 431]),
  (849, 3, 2, [71, 37, 5]),
  (850, 6, 41, [853, 107, 71, 2, 61]),
  (851, 1, 2, [71]),
  (852, 6, 2, [857, 853, 107, 61]),
  (853, 5, 17, [857, 107, 61, 2]),
  (854, 2, 2, [107, 19])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok829 : rows829.all checkEntry = true := by decide +kernel

private def rows855 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (855, 1, 2, [107]),
  (856, 2, 2, [857, 13]),
  (857, 1, 2, [13, 11]),
  (858, 3, 2, [859, 43]),
  (859, 2, 2, [43, 41]),
  (860, 6, 2, [863, 433, 431, 173]),
  (861, 1, 2, [431]),
  (862, 83, 211, [2, 3, 5, 7, 17, 11, 13, 23, 19, 31, 29, 67, 59, 47]),
  (863, 2, 7, [173, 2]),
  (864, 6, 2, [433, 17, 173, 79]),
  (865, 3, 2, [433, 17]),
  (866, 25, 43, [3, 2, 5, 7, 17, 11, 887, 883, 881]),
  (867, 3, 2, [79, 31, 29]),
  (868, 5, 2, [109, 97, 79, 67]),
  (869, 6, 11, [5, 109, 97, 67, 2]),
  (870, 5, 3, [5, 109, 97, 67]),
  (871, 13, 43, [2, 883, 881, 877, 3, 5, 439]),
  (872, 7, 2, [877, 439, 293, 5, 97]),
  (873, 9, 13, [881, 877, 5, 2, 439]),
  (874, 2, 2, [5, 73]),
  (875, 1, 2, [73]),
  (876, 9, 2, [883, 881, 877, 439, 293]),
  (877, 2, 2, [439, 293]),
  (878, 68, 197, [2, 3, 5, 7, 11, 13, 17, 23, 19, 59, 47, 43, 41, 37]),
  (879, 1, 3, [2, 11]),
  (880, 3, 2, [883, 881])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok855 : rows855.all checkEntry = true := by decide +kernel

private def rows881 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (881, 1, 2, [7]),
  (882, 7, 2, [887, 883, 443, 127]),
  (883, 16, 41, [2, 3, 887, 449, 443, 223, 179, 13]),
  (884, 7, 2, [887, 3, 443, 127]),
  (885, 1, 2, [443]),
  (886, 6, 2, [887, 3, 223, 127]),
  (887, 9, 29, [2, 3, 223, 179, 149]),
  (888, 20, 37, [2, 3, 5, 907, 449, 7, 227, 223, 181]),
  (889, 2, 2, [89, 3]),
  (890, 10, 37, [2, 3, 449, 223, 179]),
  (891, 8, 11, [2, 449, 223, 179, 149]),
  (892, 8, 11, [2, 449, 179, 149, 5]),
  (893, 2, 2, [179, 149]),
  (894, 12, 47, [2, 5, 449, 3, 181, 179, 151]),
  (895, 21, 59, [2, 3, 5, 911, 907, 457, 449, 7, 229]),
  (896, 2, 2, [449, 23]),
  (897, 6, 2, [449, 53, 43, 41, 31]),
  (898, 2, 2, [31, 29, 5]),
  (899, 3, 2, [53, 41, 5]),
  (900, 9, 19, [907, 227, 181, 151, 2, 113]),
  (901, 35, 179, [2, 3, 5, 7, 11, 13, 929, 919, 911, 907, 467, 463]),
  (902, 3, 2, [181, 113, 43]),
  (903, 5, 2, [907, 227, 181]),
  (904, 6, 2, [907, 227, 181, 151]),
  (905, 1, 2, [151]),
  (906, 29, 47, [2, 3, 5, 7, 11, 929, 919, 911, 907, 467, 463])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok881 : rows881.all checkEntry = true := by decide +kernel

private def rows907 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (907, 39, 53, [2, 3, 5, 7, 11, 13, 941, 937, 929, 919, 911, 23]),
  (908, 45, 199, [2, 3, 5, 7, 13, 11, 19, 17, 953, 947, 941, 937, 929]),
  (909, 1, 2, [13, 7]),
  (910, 2, 3, [911, 19]),
  (911, 27, 53, [2, 3, 7, 5, 11, 937, 929, 919, 467, 463]),
  (912, 181, 227, [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 29, 37, 47, 43, 41]),
  (913, 3, 2, [457, 229]),
  (914, 2, 2, [229, 61]),
  (915, 15, 73, [2, 3, 929, 919, 5, 463, 461]),
  (916, 6, 2, [919, 461, 307, 131]),
  (917, 1, 5, [3, 17]),
  (918, 46, 127, [2, 3, 5, 7, 31, 13, 11, 37, 953, 947, 941, 937, 929]),
  (919, 2, 2, [307, 23]),
  (920, 3, 2, [461, 307]),
  (921, 22, 131, [2, 3, 5, 7, 941, 937, 929, 467, 463, 461]),
  (922, 3, 2, [71, 37, 5]),
  (923, 16, 43, [2, 3, 7, 937, 929, 5, 467, 463]),
  (924, 7, 13, [929, 463, 2, 5, 103]),
  (925, 12, 37, [2, 937, 929, 3, 467, 463]),
  (926, 2, 5, [103, 2]),
  (927, 1, 3, [2])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok907 : rows907.all checkEntry = true := by decide +kernel

private def rows928 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (928, 34, 83, [2, 3, 5, 7, 31, 13, 11, 953, 947, 941, 937]),
  (929, 41, 71, [2, 3, 5, 7, 11, 31, 19, 17, 13, 967, 953, 947]),
  (930, 3, 2, [311, 233]),
  (931, 19, 29, [2, 3, 5, 947, 941, 937, 467, 313, 311]),
  (932, 3, 2, [467, 311]),
  (933, 9, 19, [941, 937, 467, 313, 2]),
  (934, 18, 31, [2, 3, 5, 947, 941, 937, 7, 317]),
  (935, 1, 2, [13, 3]),
  (936, 6, 2, [941, 937, 313, 157]),
  (937, 9, 19, [941, 2, 313, 3, 157, 67]),
  (938, 26, 61, [2, 3, 5, 31, 953, 947, 941, 479, 7, 317, 313]),
  (939, 1, 2, [47]),
  (940, 12, 37, [2, 947, 941, 3, 317, 157, 5]),
  (941, 16, 37, [2, 3, 953, 947, 5, 317, 239, 191]),
  (942, 5, 2, [947, 59, 43, 41]),
  (943, 7, 83, [947, 2, 5, 3, 79]),
  (944, 3, 2, [947, 43]),
  (945, 1, 2, [43]),
  (946, 6, 2, [947, 317, 79, 73]),
  (947, 12, 23, [2, 953, 479, 317, 3, 239, 191]),
  (948, 3, 2, [317, 73, 5]),
  (949, 2, 2, [317, 5]),
  (950, 22, 41, [2, 3, 11, 971, 967, 31, 953, 5, 479]),
  (951, 1, 3, [17, 2]),
  (952, 25, 43, [2, 3, 5, 11, 977, 971, 967, 31, 953, 487]),
  (953, 6, 2, [479, 239, 191, 137])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok928 : rows928.all checkEntry = true := by decide +kernel

private def rows954 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (954, 14, 47, [2, 11, 967, 31, 479, 3, 241]),
  (955, 3, 2, [479, 239]),
  (956, 5, 2, [31, 479, 137]),
  (957, 3, 2, [479, 137]),
  (958, 2, 11, [137, 2]),
  (959, 2, 2, [31]),
  (960, 19, 53, [3, 2, 11, 977, 971, 967, 31, 5, 487]),
  (961, 20, 43, [3, 2, 5, 7, 11, 977, 971, 967]),
  (962, 42, 151, [2, 3, 5, 7, 11, 17, 13, 997, 991, 983, 977, 971]),
  (963, 65, 223, [2, 3, 5, 7, 11, 13, 19, 17, 23, 41, 1021, 1019, 1013, 1009]),
  (964, 122, 157, [2, 3, 5, 7, 11, 13, 19, 23, 17, 31, 29, 47, 43, 41]),
  (965, 1, 2, [23, 7]),
  (966, 9, 2, [3, 971, 967, 487, 139]),
  (967, 9, 29, [3, 2, 971, 487, 139]),
  (968, 2, 2, [97, 19]),
  (969, 1, 2, [97]),
  (970, 3, 2, [971, 3]),
  (971, 14, 31, [3, 2, 983, 977, 5, 491, 487]),
  (972, 6, 2, [977, 487, 163, 139]),
  (973, 2, 2, [487, 5]),
  (974, 3, 2, [977, 61]),
  (975, 1, 2, [61]),
  (976, 7, 2, [983, 977, 491, 163]),
  (977, 8, 17, [983, 491, 197, 163, 2]),
  (978, 15, 71, [2, 3, 991, 983, 491, 7, 331, 197]),
  (979, 7, 13, [983, 491, 197, 2, 109])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok954 : rows954.all checkEntry = true := by decide +kernel

private def rows980 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (980, 2, 2, [491, 109]),
  (981, 1, 2, [491]),
  (982, 38, 97, [2, 3, 5, 13, 7, 17, 11, 1019, 1013, 1009, 997, 991]),
  (983, 10, 53, [2, 991, 331, 3, 197, 47]),
  (984, 7, 2, [991, 197, 47, 43, 29, 3]),
  (985, 3, 2, [47, 29, 19, 17]),
  (986, 2, 2, [47, 19, 13])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok980 : rows980.all checkEntry = true := by decide +kernel

private def rows987 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (987, 421, 479, [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 29, 37, 43, 41, 53, 47])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok987 : rows987.all checkEntry = true := by decide +kernel

private def rows988 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (988, 28, 61, [2, 3, 5, 7, 13, 11, 1013, 1009, 997, 991]),
  (989, 1, 2, [11, 3]),
  (990, 210, 307, [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 29, 37, 41, 59, 53, 47]),
  (991, 2, 5, [331, 2]),
  (992, 2, 2, [331, 71]),
  (993, 26, 149, [2, 3, 5, 7, 13, 1019, 1013, 1009, 997, 509, 503]),
  (994, 10, 23, [997, 5, 2, 499, 251, 3]),
  (995, 1, 2, [83]),
  (996, 5, 2, [997, 499, 5]),
  (997, 16, 31, [2, 3, 5, 1013, 1009, 503, 499, 337]),
  (998, 3, 5, [5, 37, 3]),
  (999, 17, 61, [2, 5, 13, 1013, 1009, 3, 503, 7]),
  (1000, 2, 2, [167, 13]),
  (1001, 2, 2, [167, 59]),
  (1002, 6, 23, [503, 251, 2, 67]),
  (1003, 3, 2, [503, 251]),
  (1004, 7, 5, [1009, 503, 337, 101, 3]),
  (1005, 15, 41, [2, 3, 1019, 1013, 1009, 509, 503, 337]),
  (1006, 2, 5, [53, 19, 2]),
  (1007, 1, 11, [2, 3]),
  (1008, 47, 53, [2, 3, 5, 7, 13, 11, 17, 1051, 1049, 1039, 1033, 1031, 1021])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok988 : rows988.all checkEntry = true := by decide +kernel

private def rows1009 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1009, 46, 251, [2, 3, 5, 7, 13, 11, 17, 1051, 1049, 1039, 1033, 1031, 1021]),
  (1010, 2, 2, [337, 23]),
  (1011, 1, 3, [23, 11]),
  (1012, 6, 3, [1013, 509, 13, 127]),
  (1013, 7, 11, [1019, 509, 13, 2, 127]),
  (1014, 10, 13, [2, 1021, 1019, 509, 127]),
  (1015, 2, 2, [127, 113]),
  (1016, 6, 2, [1021, 1019, 509, 113]),
  (1017, 1, 2, [509]),
  (1018, 6, 13, [2, 1021, 1019]),
  (1019, 1, 2, [17, 5]),
  (1020, 5, 19, [2, 1021, 73]),
  (1021, 2, 2, [73, 31]),
  (1022, 11, 17, [2, 1033, 1031, 3, 7, 257]),
  (1023, 9, 17, [2, 1031, 7, 257, 3]),
  (1024, 3, 2, [79, 41, 3]),
  (1025, 147, 241, [2, 3, 5, 7, 11, 13, 19, 17, 23, 29, 43, 37, 31, 61, 53, 47]),
  (1026, 13, 97, [7, 1039, 1033, 1031, 2, 257, 3]),
  (1027, 3, 2, [7, 257]),
  (1028, 2, 2, [7, 103]),
  (1029, 1, 2, [103]),
  (1030, 7, 13, [1033, 1031, 2, 61, 47]),
  (1031, 1, 2, [43]),
  (1032, 3, 2, [1033, 47]),
  (1033, 6, 2, [1039, 173, 61, 47, 37]),
  (1034, 22, 67, [2, 3, 5, 1051, 1049, 1039, 523, 521, 349])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1009 : rows1009.all checkEntry = true := by decide +kernel

private def rows1035 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1035, 3, 2, [173, 61, 37]),
  (1036, 279, 461, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 37, 43, 61, 59, 53]),
  (1037, 1, 2, [173]),
  (1038, 25, 67, [2, 3, 5, 1063, 1061, 1051, 1049, 1039, 23, 523]),
  (1039, 29, 47, [2, 3, 5, 7, 13, 11, 1063, 1061, 1051, 1049, 23]),
  (1040, 2, 2, [521, 347]),
  (1041, 36, 73, [2, 3, 5, 7, 11, 1069, 1063, 1061, 1051, 1049, 29, 23, 523]),
  (1042, 8, 2, [1049, 523, 349, 149, 131]),
  (1043, 49, 79, [2, 3, 5, 7, 11, 19, 13, 23, 17, 1091, 1087, 1069]),
  (1044, 3, 2, [523, 349])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1035 : rows1035.all checkEntry = true := by decide +kernel

private def rows1045 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1045, 52, 61, [2, 3, 5, 7, 11, 13, 23, 19, 17, 1097, 1093, 1091, 1087, 1069]),
  (1046, 75, 103, [2, 3, 5, 7, 11, 13, 19, 23, 17, 31, 59, 53, 43, 41, 37]),
  (1047, 1, 2, [131]),
  (1048, 18, 43, [2, 3, 5, 1063, 1061, 1051, 1049, 23]),
  (1049, 1, 2, [5, 7]),
  (1050, 5, 2, [1051, 263, 211]),
  (1051, 7, 37, [23, 2, 263, 3, 211]),
  (1052, 3, 2, [211, 3, 31]),
  (1053, 14, 37, [2, 1063, 1061, 23, 353, 3, 211, 151]),
  (1054, 6, 17, [23, 353, 2, 211]),
  (1055, 3, 2, [23, 151]),
  (1056, 6, 2, [1061, 23, 353, 151]),
  (1057, 2, 2, [23, 353]),
  (1058, 8, 17, [1063, 1061, 353, 2, 3]),
  (1059, 1, 2, [53]),
  (1060, 5, 2, [1063, 1061, 71]),
  (1061, 1, 2, [59]),
  (1062, 74, 127, [2, 3, 5, 7, 11, 13, 19, 17, 29, 23, 71, 47, 43, 41, 37]),
  (1063, 7, 17, [1069, 2, 107, 97, 89]),
  (1064, 2, 2, [71, 41]),
  (1065, 20, 61, [2, 3, 5, 7, 1069, 541, 19, 359, 271, 269]),
  (1066, 2, 2, [97, 89]),
  (1067, 1, 2, [89]),
  (1068, 56, 251, [2, 3, 5, 7, 11, 19, 17, 13, 43, 37, 1123, 1117, 1109, 1103]),
  (1069, 2, 2, [107, 17]),
  (1070, 10, 23, [3, 2, 359, 7, 269, 179])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1045 : rows1045.all checkEntry = true := by decide +kernel

private def rows1071 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1071, 5, 11, [269, 179, 2, 67]),
  (1072, 3, 2, [179, 43, 37]),
  (1073, 2, 2, [179, 43]),
  (1074, 18, 29, [2, 3, 5, 7, 11, 1091, 1087, 541]),
  (1075, 7, 17, [541, 359, 269, 2, 83]),
  (1076, 2, 2, [359, 7]),
  (1077, 20, 43, [2, 3, 7, 11, 1097, 1093, 1091, 1087, 5]),
  (1078, 9, 2, [1087, 541, 19, 271, 3, 181]),
  (1079, 3, 3, [541, 47, 3]),
  (1080, 5, 2, [541, 19, 271]),
  (1081, 28, 67, [2, 3, 5, 19, 7, 11, 1109, 1103, 1097, 1093, 1091]),
  (1082, 38, 67, [2, 3, 5, 7, 11, 19, 13, 1117, 1109, 1103, 1097, 1093]),
  (1083, 22, 53, [2, 3, 5, 11, 1103, 1097, 1093, 1091, 1087]),
  (1084, 20, 47, [2, 3, 5, 11, 1103, 1097, 1093, 1091, 1087]),
  (1085, 1, 2, [181]),
  (1086, 16, 41, [2, 3, 11, 1097, 1093, 1091, 1087, 5]),
  (1087, 11, 19, [2, 1097, 1093, 1091, 3, 547]),
  (1088, 3, 3, [1091, 11]),
  (1089, 1, 2, [109]),
  (1090, 2, 2, [1091, 13]),
  (1091, 1, 2, [13, 7]),
  (1092, 9, 2, [1097, 1093, 547, 367, 157, 137]),
  (1093, 10, 13, [1103, 1097, 547, 367, 2, 157]),
  (1094, 5, 2, [1097, 157, 137, 73]),
  (1095, 1, 2, [137]),
  (1096, 2, 2, [1097, 61])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1071 : rows1071.all checkEntry = true := by decide +kernel

private def rows1097 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1097, 2, 2, [157, 61]),
  (1098, 5, 2, [1103, 367, 157]),
  (1099, 55, 73, [2, 3, 5, 7, 11, 13, 23, 19, 17, 41, 37, 1153, 1151, 1129]),
  (1100, 7, 47, [1103, 367, 3, 79, 2]),
  (1101, 1, 3, [29, 19]),
  (1102, 3, 2, [1103, 23, 17]),
  (1103, 12, 59, [2, 1109, 3, 557, 277, 223, 139]),
  (1104, 10, 23, [1109, 557, 277, 2, 3, 139, 101]),
  (1105, 5, 7, [1109, 277, 3, 79]),
  (1106, 2, 2, [277, 41]),
  (1107, 1, 2, [277]),
  (1108, 46, 97, [2, 3, 5, 7, 11, 13, 37, 1153, 1151, 1129, 1123, 1117, 1109, 31]),
  (1109, 3, 2, [139, 101, 37]),
  (1110, 41, 61, [2, 3, 5, 7, 11, 13, 1151, 1129, 1123, 1117, 31, 571, 569, 563]),
  (1111, 19, 71, [2, 5, 3, 7, 1129, 1123, 1117, 563]),
  (1112, 25, 61, [2, 3, 5, 7, 1129, 1123, 1117, 563, 557, 379]),
  (1113, 5, 2, [1117, 557, 223]),
  (1114, 6, 19, [1117, 373, 2, 223]),
  (1115, 1, 2, [31, 3]),
  (1116, 17, 67, [2, 5, 1129, 1123, 1117, 3, 563, 373, 7]),
  (1117, 2, 2, [373, 43]),
  (1118, 3, 11, [373, 59, 2]),
  (1119, 15, 67, [2, 3, 5, 7, 1129, 1123, 563]),
  (1120, 16, 131, [2, 3, 5, 1129, 1123, 563, 7, 283]),
  (1121, 1, 2, [17, 11])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1097 : rows1097.all checkEntry = true := by decide +kernel

private def rows1122 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1122, 215, 223, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 47, 43, 41, 53]),
  (1123, 24, 53, [2, 3, 5, 7, 1129, 571, 569, 563, 379, 283]),
  (1124, 2, 2, [563, 5]),
  (1125, 7, 11, [1129, 563, 283, 2, 113]),
  (1126, 5, 2, [1129, 113, 7, 47]),
  (1127, 1, 2, [47]),
  (1128, 3, 2, [1129, 113]),
  (1129, 2, 2, [113, 29]),
  (1130, 12, 31, [3, 2, 571, 569, 379, 283, 227]),
  (1131, 9, 31, [2, 3, 569, 379, 283, 227]),
  (1132, 2, 5, [103, 3]),
  (1133, 26, 29, [2, 3, 5, 17, 7, 1153, 1151, 577, 571, 569]),
  (1134, 40, 131, [2, 3, 5, 17, 7, 13, 11, 1171, 1163, 1153, 1151, 587, 577, 571])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1122 : rows1122.all checkEntry = true := by decide +kernel

private def rows1135 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1135, 150, 269, [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 29, 41, 37, 71, 67, 61, 53]),
  (1136, 22, 47, [2, 3, 17, 5, 1153, 1151, 577, 571, 569, 383]),
  (1137, 13, 53, [2, 5, 571, 569, 383, 3, 229, 191]),
  (1138, 5, 2, [571, 163, 127, 67]),
  (1139, 5, 31, [571, 163, 127, 2]),
  (1140, 20, 67, [2, 3, 5, 1153, 1151, 577, 571, 383, 7]),
  (1141, 2, 2, [571, 127]),
  (1142, 34, 103, [2, 3, 5, 7, 17, 13, 11, 1171, 1163, 1153, 1151]),
  (1143, 5, 19, [229, 191, 2, 41]),
  (1144, 9, 11, [2, 1153, 1151, 383, 229]),
  (1145, 2, 2, [191, 37]),
  (1146, 6, 13, [1151, 2, 383, 41]),
  (1147, 2, 2, [383, 41]),
  (1148, 2, 2, [383, 5]),
  (1149, 1, 2, [5, 23]),
  (1150, 57, 103, [2, 3, 5, 7, 17, 13, 11, 19, 43, 1201, 1193, 1187, 1181, 1171, 1163]),
  (1151, 1, 5, [2]),
  (1152, 5, 7, [1153, 577, 17]),
  (1153, 3, 2, [577, 17]),
  (1154, 11, 73, [1163, 3, 2, 17, 233, 193, 5]),
  (1155, 33, 109, [2, 3, 5, 13, 7, 17, 11, 1187, 1181, 1171, 1163]),
  (1156, 6, 3, [193, 89, 83, 3, 61]),
  (1157, 3, 2, [193, 61, 29]),
  (1158, 18, 59, [2, 3, 5, 7, 1171, 1163, 587, 389]),
  (1159, 3, 2, [83, 43, 29])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1135 : rows1135.all checkEntry = true := by decide +kernel

private def rows1160 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1160, 703, 953, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 41, 47, 53, 59])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1160 : rows1160.all checkEntry = true := by decide +kernel

private def rows1161 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1161, 1, 2, [83]),
  (1162, 2, 2, [1163, 97]),
  (1163, 6, 13, [389, 233, 167, 2]),
  (1164, 170, 229, [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 29, 37, 53, 47, 43, 41]),
  (1165, 11, 19, [2, 1171, 587, 389, 7, 293]),
  (1166, 16, 67, [2, 3, 1181, 1171, 5, 587, 389, 7]),
  (1167, 123, 191, [2, 3, 5, 7, 11, 13, 17, 23, 19, 31, 29, 47, 43, 41, 37, 107]),
  (1168, 5, 2, [1171, 293, 167]),
  (1169, 1, 2, [13, 3]),
  (1170, 63, 157, [2, 3, 5, 7, 11, 13, 17, 23, 19, 47, 41, 37, 1231, 1229, 1223]),
  (1171, 5, 11, [587, 293, 2, 7]),
  (1172, 16, 29, [2, 3, 1187, 1181, 5, 593, 587, 7]),
  (1173, 10, 73, [1181, 587, 7, 2, 197, 13, 131]),
  (1174, 6, 13, [131, 5, 107, 2, 59]),
  (1175, 3, 2, [107, 7, 31])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1161 : rows1161.all checkEntry = true := by decide +kernel

private def rows1176 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1176, 14, 23, [2, 3, 1187, 1181, 593, 197, 13, 131]),
  (1177, 7, 41, [1181, 2, 197, 13, 131]),
  (1178, 23, 47, [2, 3, 5, 13, 1201, 1193, 1187, 1181, 599, 593]),
  (1179, 1, 2, [59]),
  (1180, 2, 2, [1181, 197]),
  (1181, 2, 2, [197, 13]),
  (1182, 3, 2, [13, 79, 37]),
  (1183, 5, 17, [1187, 593, 2]),
  (1184, 111, 263, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 41, 37, 31, 79, 71, 67]),
  (1185, 1, 2, [593]),
  (1186, 6, 3, [1187, 397, 149, 3]),
  (1187, 5, 13, [397, 149, 3, 2]),
  (1188, 3, 2, [397, 41, 29]),
  (1189, 7, 3, [1193, 397, 239, 199, 149]),
  (1190, 2, 2, [397, 149]),
  (1191, 1, 2, [149]),
  (1192, 2, 2, [1193, 199]),
  (1193, 3, 2, [239, 199]),
  (1194, 3, 2, [239, 23, 19]),
  (1195, 2, 2, [23, 19, 13]),
  (1196, 5, 2, [1201, 599, 109]),
  (1197, 91, 277, [2, 3, 5, 7, 11, 13, 17, 23, 19, 31, 29, 71, 67, 61, 53, 47, 43]),
  (1198, 86, 257, [2, 3, 5, 7, 11, 13, 17, 19, 31, 29, 23, 71, 67, 61, 53, 47]),
  (1199, 1, 11, [5, 2]),
  (1200, 22, 83, [2, 3, 11, 1217, 1213, 1201, 5, 607, 601, 401]),
  (1201, 2, 2, [601, 401])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1176 : rows1176.all checkEntry = true := by decide +kernel

private def rows1202 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1202, 6, 2, [401, 241, 151, 71, 67]),
  (1203, 12, 41, [3, 1213, 2, 607, 241, 173, 151]),
  (1204, 27, 43, [2, 3, 5, 7, 11, 1231, 1229, 1223, 1217, 1213, 613]),
  (1205, 87, 199, [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 29, 71, 67, 61, 53, 47]),
  (1206, 31, 73, [2, 3, 5, 7, 11, 13, 1237, 1231, 1229, 1223, 1217]),
  (1207, 12, 37, [2, 3, 1217, 1213, 607, 173]),
  (1208, 2, 2, [11, 31])
]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 8000000 in
private theorem ok1202 : rows1202.all checkEntry = true := by decide +kernel

private def dataRows :=
  ((((rows605 ++ (rows631 ++ rows657)) ++ ((rows669 ++ rows673) ++ (rows699 ++ rows725))) ++ (((rows751 ++ rows776) ++ (rows777 ++ rows803)) ++ ((rows829 ++ rows855) ++ (rows881 ++ rows907)))) ++ ((((rows928 ++ rows954) ++ (rows980 ++ rows987)) ++ ((rows988 ++ rows1009) ++ (rows1035 ++ rows1045))) ++ (((rows1071 ++ rows1097) ++ (rows1122 ++ rows1135)) ++ ((rows1160 ++ rows1161) ++ (rows1176 ++ rows1202)))))

private theorem joinRows {s t : List (ℕ × ℕ × ℕ × List ℕ)}
    (hs : s.all checkEntry = true) (ht : t.all checkEntry = true) :
    (s ++ t).all checkEntry = true := by rw [List.all_append, hs, ht]; rfl

private theorem valid : dataRows.all checkEntry = true :=
  (joinRows (joinRows (joinRows (joinRows ok605 (joinRows ok631 ok657)) (joinRows (joinRows ok669 ok673) (joinRows ok699 ok725))) (joinRows (joinRows (joinRows ok751 ok776) (joinRows ok777 ok803)) (joinRows (joinRows ok829 ok855) (joinRows ok881 ok907)))) (joinRows (joinRows (joinRows (joinRows ok928 ok954) (joinRows ok980 ok987)) (joinRows (joinRows ok988 ok1009) (joinRows ok1035 ok1045))) (joinRows (joinRows (joinRows ok1071 ok1097) (joinRows ok1122 ok1135)) (joinRows (joinRows ok1160 ok1161) (joinRows ok1176 ok1202)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem covers : dataRows.map Prod.fst = List.range' 605 604 := by decide +kernel

theorem prime_interval {a : ℕ} (hl : 604 < a) (hh : a ≤ 1208) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1002 ∧ ((a + k).factorial / a.factorial + 1).Prime := by
  have h : a ∈ List.range' 605 604 := by
    rw [List.mem_range']
    exact ⟨a - 605, by omega, by omega⟩
  rw [← covers, List.mem_map] at h
  obtain ⟨⟨u, k, b, ps⟩, hm, hkey⟩ := h
  change u = a at hkey
  subst u
  have hok : checkEntry (a, k, b, ps) = true := List.all_eq_true.mp valid _ hm
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨k, hok.1.1, hok.1.2, checkCert_sound a k b ps hok.2⟩

/-- For an endpoint outside the short interval, reverse the factorial
congruence of R1. Wilson gives the signed suffix of (p-1)!, so a bad
congruence would force p to be a small divisor of the certified prime. -/
private lemma longEndpoint (a m : ℕ) (hm : 2 * a ≤ m)
    (hN : (m.factorial / a.factorial + 1).Prime) :
    ∃ M : ℕ, 2 * a ≤ M ∧ ∀ r : ℕ, (M + r + 1).Prime →
      (M + r + 1)^2 * a.factorial ≤ M.factorial + a.factorial →
      (a.factorial : ZMod (M + r + 1)) * (r.factorial : ZMod (M + r + 1)) ≠ (-1)^r := by
  refine ⟨m, hm, ?_⟩
  intro r hp hb he
  let p := m + r + 1
  change Nat.Prime p at hp
  change p^2 * a.factorial ≤ m.factorial + a.factorial at hb
  change (a.factorial : ZMod p) * (r.factorial : ZMod p) = (-1)^r at he
  let _ : Fact p.Prime := ⟨hp⟩
  let y : ZMod p := (-1)^r * (r.factorial : ZMod p)
  have hmy : (m.factorial : ZMod p) * y = -1 := by
    have h := Nat.factorial_mul_descFactorial (n := p - 1) (k := r) (by dsimp [p]; omega)
    rw [show p - 1 - r = m by dsimp [p]; omega] at h
    have hw := ZMod.wilsons_lemma p
    rw [← h, Nat.cast_mul, ZMod.cast_descFactorial (show r ≤ p by dsimp [p]; omega)] at hw
    exact hw
  have hay : (a.factorial : ZMod p) * y = 1 := by
    dsimp only [y]
    rw [mul_left_comm, he, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hy : y ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hay
    exact zero_ne_one hay
  have hd : p ∣ m.factorial + a.factorial := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    apply mul_right_cancel₀ hy
    rw [add_mul, hmy, hay, zero_mul, neg_add_cancel]
  let N := m.factorial / a.factorial + 1
  have hmul : N * a.factorial = m.factorial + a.factorial := by
    dsimp [N]
    rw [Nat.add_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (show a ≤ m by omega)),
      Nat.one_mul]
  rw [← hmul] at hd hb
  have hpa : ¬ p ∣ a.factorial := fun h =>
    (show ¬ p ≤ a by dsimp [p]; omega) ((Nat.Prime.dvd_factorial hp).mp h)
  have hpn : p ∣ N := (hp.dvd_mul.mp hd).resolve_right hpa
  have hEq : p = N := (Nat.dvd_prime_two_le hN hp.two_le).mp hpn
  have hs : p^2 ≤ N := Nat.le_of_mul_le_mul_right hb (Nat.factorial_pos a)
  rw [← hEq] at hs
  have hl : p < p^2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  exact hl.not_ge hs

end OMA.RisingPrimes1209

theorem OMA.solution : OMA.R_oeis_a087564_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a hl hh h
  obtain ⟨k, hk, _, hp⟩ := OMA.RisingPrimes1209.prime_interval hl hh
  by_cases hshort : k < a
  · exact (h (a + k) (by omega) (by omega) hp).elim
  · exact OMA.RisingPrimes1209.longEndpoint a (a + k) (by omega) hp
