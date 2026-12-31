import OMAReductions.R_oeis_a087564_R1_H1_R1_H2_R1

-- Credit: @chrisneeley
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385863
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2bec00eeadd477f1e1e416ad1345f35f2dde196/proofs/oeis-a087564.R1.H1.R1.H1.lean

/-!
# A prime within 429 factors for each starting value from 304 to 605

Write n = (a+1)...(a+k). Every a in the requested interval admits a k
with 1 ≤ k < a, k ≤ 429 and n+1 prime. Thus a prime always appears in
the short interval, even at a = 522 and a = 594, where the certificates
use 388 and 429 factors. The theorem sharp rules out every shorter
product starting at 595 by a proper divisor or a failed Fermat test.

The Pocklington argument and arithmetic lemmas are adapted from the
preceding interval. To handle the longer products we share one modular
power across a whole certificate. If L is the product of the selected
distinct primes, compute y = b^(n/L) modulo n+1. Only the short powers
y^L and y^(L/r) remain to be checked. The prime powers extracted from
n still contribute their full multiplicity to the Pocklington bound.
-/

namespace OMA.ConsecutivePrimeProducts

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
    match stripOne 1000 r 1 rem with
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
    cases hs : stripOne 1000 r 1 rem with
    | none => simp [hs] at h
    | some pair =>
      rcases pair with ⟨fr, rem'⟩
      simp only [hs] at h
      have hr : r.Prime := hps r (by simp)
      have hrs : ∀ s ∈ rs, s.Prime := fun s hs' => hps s (by simp [hs'])
      obtain ⟨hfr_mul, hnr, e, he⟩ := stripOne_spec r 1000 1 rem fr rem' hs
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

private def mp (b e p : ℕ) := modPowOpt 4300 b e p (1 % p)

private lemma mp_spec {b e p z : ℕ} (hp : 1 < p) (h : mp b e p = some z) :
    z = b ^ e % p := by
  have hh := modPowOpt_eq 4300 b e p (1 % p) z (Nat.mod_mod _ _) h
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

def bound (a : ℕ) : ℕ :=
  if a = 594 then 429 else if a = 522 then 388 else if a = 543 then 159
  else if a = 322 then 126 else 74

private def checkEntry (e : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (a,k,b,ps) := e
  decide (1 ≤ k ∧ k < a ∧ k ≤ bound a) && checkCert a k b ps

private def rows0 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (303, 3, 7, [61, 2, 19]),
  (304, 12, 47, [2, 3, 313, 311, 307, 157]),
  (305, 1, 5, [17, 3]),
  (306, 5, 2, [311, 307, 103]),
  (307, 8, 19, [313, 311, 157, 2, 103]),
  (308, 2, 2, [103, 31]),
  (309, 1, 2, [31]),
  (310, 6, 2, [313, 311, 157, 79]),
  (311, 1, 7, [13, 2]),
  (312, 6, 2, [317, 313, 157, 79]),
  (313, 2, 2, [157, 3]),
  (314, 3, 2, [317, 79]),
  (315, 1, 2, [79]),
  (316, 9, 37, [2, 3, 317, 5, 107]),
  (317, 6, 37, [2, 107, 53, 29]),
  (318, 7, 61, [2, 3, 5, 107])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok0 : rows0.all checkEntry = true := by decide +kernel

private def rows1 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (319, 3, 11, [2, 107]),
  (320, 3, 2, [107, 23, 19]),
  (321, 7, 29, [3, 163, 2, 109, 41])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok1 : rows1.all checkEntry = true := by decide +kernel

private def rows2 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (322, 126, 311, [2, 3, 5, 7, 11, 13, 19, 17, 23, 37])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok2 : rows2.all checkEntry = true := by decide +kernel

private def rows3 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (323, 6, 17, [3, 163, 109, 2]),
  (324, 7, 2, [331, 163, 5, 109]),
  (325, 3, 2, [163, 109]),
  (326, 9, 13, [331, 167, 2, 109, 83, 3]),
  (327, 3, 17, [47, 41, 2]),
  (328, 2, 2, [47, 11]),
  (329, 1, 3, [11, 5]),
  (330, 24, 61, [2, 3, 7, 5, 13, 353, 349, 347]),
  (331, 2, 2, [83, 37]),
  (332, 7, 2, [337, 13, 167, 113]),
  (333, 6, 2, [337, 13, 167, 113]),
  (334, 11, 89, [7, 2, 337, 3, 13, 5]),
  (335, 1, 5, [2, 7]),
  (336, 5, 2, [337, 13, 113]),
  (337, 7, 23, [7, 13, 2, 113]),
  (338, 3, 2, [113, 31, 17])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok3 : rows3.all checkEntry = true := by decide +kernel

private def rows4 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (339, 7, 13, [7, 173, 2, 43, 31]),
  (340, 5, 6, [7, 43, 31, 3]),
  (341, 2, 2, [7]),
  (342, 10, 17, [2, 7, 349, 347, 3]),
  (343, 2, 2, [43, 23]),
  (344, 68, 163, [2, 3, 5, 7, 11, 13, 19, 17, 29, 23]),
  (345, 1, 2, [173]),
  (346, 9, 19, [2, 353, 349, 347, 3]),
  (347, 1, 2, [29]),
  (348, 5, 19, [353, 349, 2]),
  (349, 3, 19, [2, 3, 5]),
  (350, 2, 5, [2, 3]),
  (351, 1, 3, [2]),
  (352, 3, 2, [353, 71]),
  (353, 37, 83, [2, 3, 5, 7, 11, 19, 13, 389, 383, 379]),
  (354, 3, 2, [89, 71, 17])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok4 : rows4.all checkEntry = true := by decide +kernel

private def rows5 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (355, 11, 37, [2, 19, 359, 3, 181, 179]),
  (356, 2, 2, [179, 17]),
  (357, 1, 2, [179]),
  (358, 6, 2, [19, 359, 181, 11]),
  (359, 48, 107, [2, 3, 5, 7, 11, 19, 13, 37, 31]),
  (360, 3, 2, [19, 181]),
  (361, 5, 3, [181, 11, 73, 61]),
  (362, 3, 2, [11, 73]),
  (363, 6, 11, [367, 2, 73, 61]),
  (364, 8, 11, [367, 2, 3, 73, 61]),
  (365, 1, 2, [61]),
  (366, 74, 113, [2, 3, 5, 7, 11, 13, 23, 19, 17, 31, 29]),
  (367, 13, 59, [2, 5, 3, 379, 373, 53]),
  (368, 2, 2, [41, 37]),
  (369, 12, 46, [5, 2, 3, 379, 373, 127]),
  (370, 3, 2, [373, 53])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok5 : rows5.all checkEntry = true := by decide +kernel

private def rows6 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (371, 1, 2, [31]),
  (372, 6, 3, [373, 5, 3, 47]),
  (373, 10, 41, [5, 383, 379, 2, 3, 191]),
  (374, 3, 3, [5, 47, 29]),
  (375, 38, 71, [2, 3, 7, 5, 13, 11, 29, 409, 401, 397]),
  (376, 8, 11, [2, 383, 379, 3]),
  (377, 1, 2, [3]),
  (378, 8, 17, [2, 383, 379, 193]),
  (379, 33, 61, [2, 3, 5, 7, 11, 409, 401, 397, 389, 383]),
  (380, 2, 2, [191, 127]),
  (381, 1, 2, [191]),
  (382, 2, 5, [383, 2]),
  (383, 34, 73, [2, 3, 5, 7, 13, 11, 23, 409, 401]),
  (384, 6, 2, [389, 193, 97, 43]),
  (385, 26, 53, [2, 3, 5, 7, 409, 401, 397, 389, 17]),
  (386, 6, 19, [389, 97, 2, 7])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok6 : rows6.all checkEntry = true := by decide +kernel

private def rows7 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (387, 1, 2, [97]),
  (388, 18, 37, [2, 3, 5, 7, 401, 397, 389]),
  (389, 3, 2, [7, 23, 17]),
  (390, 3, 2, [131, 7, 23]),
  (391, 2, 2, [131, 7]),
  (392, 19, 59, [3, 2, 5, 409, 401, 397, 199, 197]),
  (393, 15, 43, [2, 3, 5, 401, 397, 199, 197]),
  (394, 2, 2, [79, 11]),
  (395, 1, 3, [11, 3]),
  (396, 7, 2, [401, 397, 199, 67]),
  (397, 2, 2, [199, 19]),
  (398, 5, 11, [401, 67, 2, 31]),
  (399, 1, 2, [5]),
  (400, 29, 43, [2, 3, 5, 7, 13, 11, 421, 419, 409, 401]),
  (401, 2, 2, [67, 31]),
  (402, 12, 19, [3, 2, 409, 137, 103, 101, 59])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok7 : rows7.all checkEntry = true := by decide +kernel

private def rows8 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (403, 2, 2, [101, 3]),
  (404, 2, 2, [3, 29]),
  (405, 5, 19, [409, 41, 37, 2]),
  (406, 33, 89, [2, 3, 5, 7, 11, 23, 439, 433, 431, 421, 419]),
  (407, 1, 11, [17, 2]),
  (408, 5, 2, [409, 137, 103]),
  (409, 18, 31, [2, 3, 5, 421, 419, 7, 211, 139]),
  (410, 6, 37, [2, 137, 103, 83]),
  (411, 6, 11, [2, 139, 103, 83]),
  (412, 3, 2, [83, 59, 23]),
  (413, 2, 2, [83, 23]),
  (414, 8, 37, [2, 421, 419, 211, 139]),
  (415, 2, 5, [139, 2]),
  (416, 6, 2, [421, 419, 211, 139]),
  (417, 1, 2, [19, 11]),
  (418, 12, 89, [2, 5, 421, 419, 3, 211, 107])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok8 : rows8.all checkEntry = true := by decide +kernel

private def rows9 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (419, 1, 2, [7, 5]),
  (420, 23, 37, [2, 3, 5, 7, 443, 439, 433, 431, 421]),
  (421, 36, 103, [2, 3, 5, 7, 13, 11, 457, 449, 443, 439, 433]),
  (422, 7, 37, [107, 3, 71, 2, 61]),
  (423, 7, 31, [2, 5, 107, 71, 61]),
  (424, 8, 31, [431, 2, 3, 5, 107]),
  (425, 2, 2, [71, 61]),
  (426, 6, 19, [431, 2, 107, 3]),
  (427, 70, 101, [2, 3, 5, 7, 11, 13, 19, 17, 31, 29]),
  (428, 16, 53, [2, 3, 443, 439, 433, 431, 7]),
  (429, 1, 2, [43]),
  (430, 5, 2, [433, 431, 3]),
  (431, 1, 3, [3]),
  (432, 7, 2, [439, 433, 109, 73, 31]),
  (433, 2, 2, [31, 29]),
  (434, 2, 2, [109, 29])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok9 : rows9.all checkEntry = true := by decide +kernel

private def rows10 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (435, 7, 31, [439, 2, 109, 73, 7]),
  (436, 8, 61, [443, 439, 2, 3, 73]),
  (437, 1, 2, [73]),
  (438, 5, 3, [443, 439, 7]),
  (439, 3, 23, [7, 17, 2]),
  (440, 3, 2, [443, 7]),
  (441, 1, 2, [17, 13]),
  (442, 13, 23, [2, 5, 449, 443, 3, 227, 223]),
  (443, 6, 19, [2, 449, 223, 149]),
  (444, 3, 2, [223, 149]),
  (445, 12, 43, [2, 457, 449, 3, 227, 223]),
  (446, 2, 10, [149, 2]),
  (447, 1, 3, [2]),
  (448, 37, 61, [2, 3, 5, 11, 7, 13, 23, 479, 467, 463, 461]),
  (449, 24, 74, [2, 3, 5, 11, 467, 463, 461, 457, 7]),
  (450, 32, 97, [2, 3, 5, 7, 13, 11, 479, 467, 463, 461, 457])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok10 : rows10.all checkEntry = true := by decide +kernel

private def rows11 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (451, 12, 31, [2, 3, 463, 461, 457, 229]),
  (452, 2, 2, [227, 151]),
  (453, 3, 11, [227, 19, 2]),
  (454, 2, 22, [19, 13, 2]),
  (455, 1, 5, [19, 2]),
  (456, 7, 2, [463, 461, 457, 229]),
  (457, 5, 3, [461, 229, 3]),
  (458, 12, 19, [3, 2, 467, 463, 461, 233]),
  (459, 1, 2, [23]),
  (460, 5, 17, [463, 461, 2]),
  (461, 1, 2, [11, 7]),
  (462, 7, 19, [467, 463, 233, 2]),
  (463, 3, 17, [233, 2, 31]),
  (464, 3, 2, [467, 233]),
  (465, 1, 2, [233]),
  (466, 7, 19, [467, 157, 67, 2, 59])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok11 : rows11.all checkEntry = true := by decide +kernel

private def rows12 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (467, 11, 58, [2, 3, 239, 157, 5, 79, 67]),
  (468, 3, 2, [157, 67]),
  (469, 5, 2, [157, 79, 59, 47]),
  (470, 3, 2, [157, 59, 43]),
  (471, 33, 47, [2, 3, 5, 7, 11, 503, 499, 491, 487]),
  (472, 5, 2, [79, 53, 43, 3, 5]),
  (473, 6, 2, [479, 239, 79, 53]),
  (474, 5, 2, [479, 239, 53]),
  (475, 2, 2, [53, 17]),
  (476, 10, 47, [3, 2, 479, 241, 239]),
  (477, 1, 2, [239]),
  (478, 16, 47, [2, 3, 491, 487, 479, 7, 241]),
  (479, 6, 17, [2, 241, 11, 97]),
  (480, 3, 2, [241, 37, 23]),
  (481, 8, 13, [3, 487, 241, 163, 2]),
  (482, 57, 158, [2, 3, 5, 7, 11, 13, 23, 19, 17, 41])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok12 : rows12.all checkEntry = true := by decide +kernel

private def rows13 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (483, 11, 47, [3, 2, 491, 487, 163, 11]),
  (484, 3, 2, [487, 3]),
  (485, 1, 2, [3]),
  (486, 7, 11, [491, 487, 163, 2, 61]),
  (487, 12, 23, [2, 499, 491, 7, 3, 163, 83]),
  (488, 2, 2, [163, 7]),
  (489, 1, 2, [7]),
  (490, 10, 37, [2, 5, 499, 491, 83, 3]),
  (491, 33, 61, [2, 3, 5, 13, 7, 11, 29, 523, 521, 509]),
  (492, 3, 2, [29, 19, 17, 13]),
  (493, 20, 41, [2, 3, 5, 13, 509, 503, 499]),
  (494, 2, 7, [31, 2]),
  (495, 3, 5, [83, 71, 2]),
  (496, 5, 3, [499, 167, 5]),
  (497, 1, 2, [83]),
  (498, 17, 29, [2, 5, 3, 509, 503, 499, 257])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok13 : rows13.all checkEntry = true := by decide +kernel

private def rows14 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (499, 2, 2, [167, 5]),
  (500, 5, 2, [503, 251, 167]),
  (501, 1, 2, [251]),
  (502, 3, 2, [503, 101]),
  (503, 55, 83, [2, 3, 5, 7, 13, 23, 11, 19, 17, 37, 31]),
  (504, 8, 19, [2, 509, 13, 127]),
  (505, 14, 31, [2, 3, 509, 257, 173, 13, 127]),
  (506, 6, 11, [2, 509, 13]),
  (507, 1, 2, [127]),
  (508, 3, 2, [509, 73]),
  (509, 6, 23, [2, 257, 103, 3]),
  (510, 9, 23, [2, 257, 3, 173, 103]),
  (511, 2, 5, [2, 3]),
  (512, 9, 17, [521, 257, 3, 173, 2, 103]),
  (513, 20, 67, [2, 3, 5, 23, 523, 521, 7, 263, 257]),
  (514, 3, 2, [103, 47, 43])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok14 : rows14.all checkEntry = true := by decide +kernel

private def rows15 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (515, 5, 19, [173, 2, 47, 43]),
  (516, 7, 2, [523, 521, 173, 47, 37]),
  (517, 2, 2, [173, 37]),
  (518, 47, 83, [2, 3, 5, 7, 13, 11, 23, 17, 31, 29, 563, 557]),
  (519, 1, 3, [13, 2]),
  (520, 10, 13, [23, 523, 521, 2, 263, 131]),
  (521, 1, 2, [29])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok15 : rows15.all checkEntry = true := by decide +kernel

private def rows16 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (522, 388, 463, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 37])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok16 : rows16.all checkEntry = true := by decide +kernel

private def rows17 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (523, 3, 2, [263, 131]),
  (524, 2, 2, [263, 5]),
  (525, 12, 29, [2, 23, 263, 3, 179, 107, 89]),
  (526, 6, 13, [23, 2, 59, 53]),
  (527, 9, 31, [2, 23, 107, 89, 3, 67]),
  (528, 26, 31, [2, 3, 7, 5, 23, 547, 541, 19, 277]),
  (529, 2, 2, [59, 53]),
  (530, 2, 2, [59, 19]),
  (531, 9, 37, [2, 7, 269, 3, 179]),
  (532, 2, 2, [89, 41]),
  (533, 20, 43, [2, 3, 5, 7, 547, 541, 271, 269]),
  (534, 7, 2, [541, 269, 179, 107, 3]),
  (535, 10, 26, [2, 541, 271, 269, 3, 181]),
  (536, 2, 2, [269, 179]),
  (537, 5, 2, [541, 271, 269]),
  (538, 3, 2, [541, 7])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok17 : rows17.all checkEntry = true := by decide +kernel

private def rows18 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (539, 1, 2, [3]),
  (540, 35, 59, [2, 3, 5, 7, 13, 11, 571, 569, 563, 557, 547, 541]),
  (541, 27, 73, [2, 3, 5, 7, 563, 557, 547, 17, 283, 281]),
  (542, 6, 19, [547, 2, 181, 137])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok18 : rows18.all checkEntry = true := by decide +kernel

private def rows19 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (543, 159, 179, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 43])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok19 : rows19.all checkEntry = true := by decide +kernel

private def rows20 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (544, 7, 3, [547, 137, 5, 109, 61]),
  (545, 1, 2, [13, 7]),
  (546, 19, 83, [2, 3, 5, 563, 557, 547, 281, 277, 139]),
  (547, 6, 17, [137, 79, 2, 61, 29]),
  (548, 17, 109, [2, 3, 5, 563, 557, 281, 277, 139]),
  (549, 6, 13, [277, 5, 79, 37, 2]),
  (550, 2, 3, [29, 23]),
  (551, 11, 29, [2, 557, 281, 277, 3, 139]),
  (552, 3, 2, [277, 79]),
  (553, 2, 3, [277, 37]),
  (554, 11, 19, [2, 563, 557, 281, 3, 139]),
  (555, 1, 2, [139]),
  (556, 5, 19, [557, 43, 2, 31]),
  (557, 16, 37, [3, 2, 571, 569, 563, 283, 281]),
  (558, 9, 29, [3, 563, 283, 281, 2]),
  (559, 2, 19, [17, 2, 11])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok20 : rows20.all checkEntry = true := by decide +kernel

private def rows21 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (560, 5, 2, [563, 281, 113]),
  (561, 1, 2, [281]),
  (562, 10, 29, [3, 571, 569, 563, 2]),
  (563, 35, 67, [2, 3, 5, 7, 17, 13, 11, 593, 587, 577]),
  (564, 14, 37, [2, 3, 5, 577, 571, 569]),
  (565, 2, 2, [283, 3]),
  (566, 2, 2, [3, 71]),
  (567, 1, 2, [71]),
  (568, 3, 2, [571, 569]),
  (569, 1, 3, [19, 5]),
  (570, 17, 47, [2, 3, 5, 587, 577, 571, 293, 17]),
  (571, 2, 2, [191, 13]),
  (572, 3, 3, [191, 41, 5]),
  (573, 7, 11, [2, 577, 17, 193]),
  (574, 10, 13, [2, 577, 17, 193, 5, 97]),
  (575, 1, 5, [2])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok21 : rows21.all checkEntry = true := by decide +kernel

private def rows22 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (576, 7, 2, [577, 17, 193, 97, 83]),
  (577, 10, 23, [587, 293, 17, 2, 193, 97]),
  (578, 2, 2, [193, 29]),
  (579, 12, 37, [2, 587, 7, 293, 3, 197, 5]),
  (580, 11, 23, [587, 7, 293, 2, 3, 197, 97]),
  (581, 2, 3, [97, 53]),
  (582, 3, 2, [73, 53, 13]),
  (583, 2, 2, [73, 13]),
  (584, 6, 5, [587, 293, 59, 7]),
  (585, 1, 2, [293]),
  (586, 13, 47, [2, 3, 599, 593, 587, 7, 199]),
  (587, 25, 41, [2, 3, 7, 5, 11, 607, 601, 599, 593]),
  (588, 23, 79, [2, 3, 5, 11, 607, 601, 599, 593, 19]),
  (589, 3, 2, [197, 59, 37]),
  (590, 5, 3, [593, 197, 3]),
  (591, 1, 2, [37])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok22 : rows22.all checkEntry = true := by decide +kernel

private def rows23 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (592, 3, 2, [593, 3]),
  (593, 6, 2, [599, 199, 149, 3])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok23 : rows23.all checkEntry = true := by decide +kernel

private def rows24 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (594, 429, 547, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 41])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok24 : rows24.all checkEntry = true := by decide +kernel

private def rows25 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (595, 10, 29, [601, 599, 2, 199, 151, 149]),
  (596, 16, 31, [2, 3, 5, 607, 601, 599, 199, 13]),
  (597, 1, 2, [23, 13]),
  (598, 5, 2, [601, 599, 67]),
  (599, 1, 2, [5]),
  (600, 9, 37, [607, 601, 2, 151, 11]),
  (601, 11, 37, [2, 3, 607, 151, 11, 101]),
  (602, 2, 2, [151, 67]),
  (603, 3, 2, [151, 11]),
  (604, 2, 2, [11, 101])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem ok25 : rows25.all checkEntry = true := by decide +kernel

private def dataRows :=
  rows0 ++
  rows1 ++
  rows2 ++
  rows3 ++
  rows4 ++
  rows5 ++
  rows6 ++
  rows7 ++
  rows8 ++
  rows9 ++
  rows10 ++
  rows11 ++
  rows12 ++
  rows13 ++
  rows14 ++
  rows15 ++
  rows16 ++
  rows17 ++
  rows18 ++
  rows19 ++
  rows20 ++
  rows21 ++
  rows22 ++
  rows23 ++
  rows24 ++
  rows25

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem joinRows {s t : List (ℕ × ℕ × ℕ × List ℕ)}
    (hs : s.all checkEntry = true) (ht : t.all checkEntry = true) :
    (s ++ t).all checkEntry = true := by rw [List.all_append, hs, ht]; rfl

private theorem valid : dataRows.all checkEntry = true :=
  joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (ok0) ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16) ok17) ok18) ok19) ok20) ok21) ok22) ok23) ok24) ok25

set_option maxRecDepth 12000 in
private theorem covers : dataRows.map Prod.fst = List.range' 303 302 := by decide +kernel

theorem short_prime {a : ℕ} (hl : 302 < a) (hh : a ≤ 604) :
    ∃ k : ℕ, 1 ≤ k ∧ k < a ∧ k ≤ bound a ∧
      ((a + k).factorial / a.factorial + 1).Prime := by
  have h : a ∈ List.range' 303 302 := by
    rw [List.mem_range']
    exact ⟨a - 303, by omega, by omega⟩
  rw [← covers, List.mem_map] at h
  obtain ⟨⟨u, k, b, ps⟩, hm, hkey⟩ := h
  change u = a at hkey
  subst u
  have hok : checkEntry (a, k, b, ps) = true := List.all_eq_true.mp valid _ hm
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨k, hok.1.1, hok.1.2.1, hok.1.2.2, checkCert_sound a k b ps hok.2⟩

theorem prime_product {n : ℕ} (hl : 304 ≤ n) (hh : n ≤ 605) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 429 ∧ (n.ascFactorial k + 1).Prime := by
  obtain ⟨k, hk, _, hb, hp⟩ := short_prime (a := n - 1) (by omega) (by omega)
  refine ⟨k, hk, ?_, ?_⟩
  · unfold bound at hb
    split_ifs at hb <;> omega
  · rw [show n = n - 1 + 1 by omega, Nat.ascFactorial_eq_div]
    exact hp

/- A divisor or a base-two Fermat failure rules out each earlier width. -/
private def composite (N d : ℕ) : Bool :=
  if d = 0 then
    decide (2 < N) && (match mp 2 (N-1) N with
      | none => false
      | some v => v != 1)
  else decide (1 < d ∧ d < N ∧ d ∣ N)

private theorem composite_sound {N d : ℕ} (h : composite N d = true) : ¬ N.Prime := by
  intro hp
  by_cases hd : d = 0
  · simp only [composite, hd, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hcop : Nat.Coprime 2 N := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hdiv
      have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv
      have := h.1
      omega
    have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    have h2 := h.1
    unfold Nat.ModEq at hf
    rw [Nat.one_mod_eq_one.mpr (by omega)] at hf
    cases hv : mp 2 (N-1) N with
    | none => simp [hv] at h
    | some v =>
      have hv1 : v = 1 := (mp_spec (by omega) hv).trans hf
      simp [hv, hv1] at h
  · simp only [composite, if_neg hd, decide_eq_true_eq] at h
    obtain ⟨hd1, hd2, hdiv⟩ := h
    rcases hp.eq_one_or_self_of_dvd d hdiv with he|he <;> omega

private def before (e : ℕ × ℕ) := composite (risingProd 594 e.1 + 1) e.2

private theorem combine {s t : List (ℕ × ℕ)}
    (hs : s.all before = true) (ht : t.all before = true) :
    (s ++ t).all before = true := by rw [List.all_append, hs, ht]; rfl

private def test0 : List (ℕ × ℕ) := [
  (1, 298), (2, 3), (3, 67), (4, 355811), (5, 11), (6, 2153), (7, 60659), (8, 7517), (9, 636857171), (10, 96722698831), (11, 2804117018045359), (12, 0), (13, 313), (14, 0), (15, 131), (16, 0), (17, 0), (18, 195113)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed0 : test0.all before = true := by decide +kernel

private def test1 : List (ℕ × ℕ) := [
  (19, 1881043), (20, 5477), (21, 11469487), (22, 13187), (23, 0), (24, 253138453), (25, 0), (26, 6121), (27, 0), (28, 192883949), (29, 6323810767096453), (30, 43376258030141603701), (31, 0), (32, 0), (33, 42247), (34, 126435641), (35, 0), (36, 769)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed1 : test1.all before = true := by decide +kernel

private def test2 : List (ℕ × ℕ) := [
  (37, 37171), (38, 281), (39, 97), (40, 362026697), (41, 7559), (42, 3091421183), (43, 615278507), (44, 0), (45, 0), (46, 0), (47, 1933), (48, 0), (49, 240624021272798353), (50, 0), (51, 193), (52, 0), (53, 58567), (54, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed2 : test2.all before = true := by decide +kernel

private def test3 : List (ℕ × ℕ) := [
  (55, 0), (56, 25511), (57, 227), (58, 0), (59, 0), (60, 0), (61, 0), (62, 57492311), (63, 9923), (64, 0), (65, 371585849851), (66, 84239), (67, 54979), (68, 83), (69, 23773), (70, 1321), (71, 8317), (72, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed3 : test3.all before = true := by decide +kernel

private def test4 : List (ℕ × ℕ) := [
  (73, 479), (74, 11257), (75, 499), (76, 27689), (77, 19694885082259159), (78, 10273), (79, 0), (80, 88217231909), (81, 0), (82, 1206576799), (83, 0), (84, 0), (85, 521), (86, 1191780011), (87, 96253408550911), (88, 1187), (89, 0), (90, 2287)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed4 : test4.all before = true := by decide +kernel

private def test5 : List (ℕ × ℕ) := [
  (91, 7057111), (92, 663853), (93, 262412023), (94, 271), (95, 541), (96, 3889), (97, 557), (98, 1777), (99, 300219707), (100, 252949), (101, 1217), (102, 60422764158739), (103, 87752213), (104, 7793), (105, 0), (106, 642233), (107, 2011), (108, 635981)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed5 : test5.all before = true := by decide +kernel

private def test6 : List (ℕ × ℕ) := [
  (109, 9541201), (110, 0), (111, 22225351), (112, 5639), (113, 4759), (114, 0), (115, 823), (116, 46757), (117, 10181937901), (118, 28319), (119, 27941), (120, 0), (121, 0), (122, 1063), (123, 556095145871), (124, 129887), (125, 0), (126, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed6 : test6.all before = true := by decide +kernel

private def test7 : List (ℕ × ℕ) := [
  (127, 389), (128, 45853), (129, 1637), (130, 507346597), (131, 61567117687), (132, 978007), (133, 4327), (134, 11213), (135, 11579), (136, 184153), (137, 1097), (138, 271), (139, 35426971), (140, 305714473259059), (141, 25087), (142, 0), (143, 2677029170653), (144, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed7 : test7.all before = true := by decide +kernel

private def test8 : List (ℕ × ℕ) := [
  (145, 218170651), (146, 0), (147, 244091), (148, 0), (149, 4493), (150, 0), (151, 0), (152, 1427), (153, 0), (154, 0), (155, 361295663), (156, 0), (157, 7109), (158, 10429), (159, 5250547), (160, 503771), (161, 1987), (162, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed8 : test8.all before = true := by decide +kernel

private def test9 : List (ℕ × ℕ) := [
  (163, 5527), (164, 0), (165, 27617), (166, 141005377), (167, 1195199), (168, 26263), (169, 0), (170, 0), (171, 12113), (172, 0), (173, 3181), (174, 62459), (175, 2039), (176, 0), (177, 794378693), (178, 0), (179, 0), (180, 100913)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed9 : test9.all before = true := by decide +kernel

private def test10 : List (ℕ × ℕ) := [
  (181, 262511), (182, 17455567), (183, 0), (184, 63857), (185, 0), (186, 484885897), (187, 0), (188, 215447), (189, 0), (190, 15720091), (191, 0), (192, 118042879), (193, 0), (194, 18782745744405763), (195, 0), (196, 277), (197, 0), (198, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed10 : test10.all before = true := by decide +kernel

private def test11 : List (ℕ × ℕ) := [
  (199, 0), (200, 5642808571), (201, 0), (202, 5649043), (203, 0), (204, 1213), (205, 3217), (206, 0), (207, 1767825407), (208, 0), (209, 0), (210, 0), (211, 530063), (212, 0), (213, 170207117), (214, 0), (215, 31477), (216, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed11 : test11.all before = true := by decide +kernel

private def test12 : List (ℕ × ℕ) := [
  (217, 0), (218, 96337), (219, 11411), (220, 796392193), (221, 33331), (222, 0), (223, 1483), (224, 0), (225, 17834782758819203), (226, 25555956799), (227, 0), (228, 21589), (229, 348587), (230, 1249), (231, 0), (232, 0), (233, 0), (234, 31769)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed12 : test12.all before = true := by decide +kernel

private def test13 : List (ℕ × ℕ) := [
  (235, 277), (236, 24637898226479), (237, 8821), (238, 244721), (239, 137177), (240, 0), (241, 0), (242, 24103), (243, 0), (244, 4231), (245, 1625700169), (246, 0), (247, 0), (248, 908118647), (249, 0), (250, 717313049), (251, 0), (252, 11056338199)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed13 : test13.all before = true := by decide +kernel

private def test14 : List (ℕ × ℕ) := [
  (253, 0), (254, 1939192657), (255, 32443), (256, 0), (257, 1367), (258, 732833), (259, 17183), (260, 3929), (261, 0), (262, 0), (263, 0), (264, 2939), (265, 3897206966783155747), (266, 0), (267, 0), (268, 0), (269, 674672891), (270, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed14 : test14.all before = true := by decide +kernel

private def test15 : List (ℕ × ℕ) := [
  (271, 9833), (272, 123143), (273, 593), (274, 0), (275, 19501), (276, 108923), (277, 0), (278, 0), (279, 0), (280, 0), (281, 0), (282, 11400111517), (283, 0), (284, 0), (285, 1019), (286, 512825923), (287, 135697), (288, 117057785393)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed15 : test15.all before = true := by decide +kernel

private def test16 : List (ℕ × ℕ) := [
  (289, 72889), (290, 55018793), (291, 31469), (292, 145840397), (293, 0), (294, 0), (295, 0), (296, 0), (297, 0), (298, 76210361), (299, 0), (300, 0), (301, 0), (302, 244481), (303, 0), (304, 0), (305, 9007997), (306, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed16 : test16.all before = true := by decide +kernel

private def test17 : List (ℕ × ℕ) := [
  (307, 0), (308, 2511615974089), (309, 24949373), (310, 1289), (311, 120454511), (312, 0), (313, 1997), (314, 0), (315, 0), (316, 10176623), (317, 284191), (318, 4641409), (319, 0), (320, 87181), (321, 2539), (322, 1453), (323, 541), (324, 2719)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed17 : test17.all before = true := by decide +kernel

private def test18 : List (ℕ × ℕ) := [
  (325, 93419), (326, 197947), (327, 5581), (328, 0), (329, 0), (330, 0), (331, 196501), (332, 14503), (333, 0), (334, 3067), (335, 28703), (336, 723181), (337, 878210317), (338, 0), (339, 0), (340, 5503), (341, 0), (342, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed18 : test18.all before = true := by decide +kernel

private def test19 : List (ℕ × ℕ) := [
  (343, 26938519), (344, 0), (345, 5652037), (346, 36194771), (347, 0), (348, 29663), (349, 0), (350, 487), (351, 0), (352, 0), (353, 35983), (354, 0), (355, 3775204217), (356, 2297), (357, 10079), (358, 0), (359, 78031), (360, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed19 : test19.all before = true := by decide +kernel

private def test20 : List (ℕ × ℕ) := [
  (361, 58549), (362, 0), (363, 56141783), (364, 20051), (365, 0), (366, 0), (367, 5849), (368, 228281), (369, 0), (370, 0), (371, 0), (372, 359599), (373, 0), (374, 0), (375, 120349), (376, 0), (377, 0), (378, 566549)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed20 : test20.all before = true := by decide +kernel

private def test21 : List (ℕ × ℕ) := [
  (379, 0), (380, 0), (381, 2939), (382, 0), (383, 0), (384, 121403), (385, 102559), (386, 0), (387, 0), (388, 0), (389, 0), (390, 4297), (391, 0), (392, 0), (393, 6091), (394, 6197), (395, 0), (396, 59333)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed21 : test21.all before = true := by decide +kernel

private def test22 : List (ℕ × ℕ) := [
  (397, 0), (398, 0), (399, 0), (400, 0), (401, 428273), (402, 30056063), (403, 0), (404, 0), (405, 0), (406, 0), (407, 0), (408, 0), (409, 0), (410, 1031), (411, 0), (412, 0), (413, 0), (414, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed22 : test22.all before = true := by decide +kernel

private def test23 : List (ℕ × ℕ) := [
  (415, 906749), (416, 3329), (417, 0), (418, 0), (419, 11148827), (420, 569), (421, 0), (422, 641547653), (423, 240707), (424, 0), (425, 8087), (426, 3167), (427, 0), (428, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 26000 in
private theorem passed23 : test23.all before = true := by decide +kernel

private def earlier := test0 ++ test1 ++ test2 ++ test3 ++ test4 ++ test5 ++ test6 ++ test7 ++ test8 ++ test9 ++ test10 ++ test11 ++ test12 ++ test13 ++ test14 ++ test15 ++ test16 ++ test17 ++ test18 ++ test19 ++ test20 ++ test21 ++ test22 ++ test23
private theorem checked : earlier.all before = true :=
  combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (passed0) passed1) passed2) passed3) passed4) passed5) passed6) passed7) passed8) passed9) passed10) passed11) passed12) passed13) passed14) passed15) passed16) passed17) passed18) passed19) passed20) passed21) passed22) passed23

set_option maxRecDepth 12000 in
private theorem indices : earlier.map Prod.fst = List.range' 1 428 := by decide +kernel

theorem sharp {k : ℕ} (hk : 1 ≤ k) (hlt : k < 429) :
    ¬ ((595 : ℕ).ascFactorial k + 1).Prime := by
  have h : k ∈ List.range' 1 428 := by
    rw [List.mem_range']
    exact ⟨k-1, by omega, by omega⟩
  rw [← indices, List.mem_map] at h
  obtain ⟨⟨a,d⟩, ha, he⟩ := h
  change a = k at he
  subst a
  have hb : composite (risingProd 594 k + 1) d = true := List.all_eq_true.mp checked _ ha
  rw [show 595 = (594 : ℕ) + 1 by rfl, Nat.ascFactorial_eq_div, factorial_div_eq_risingProd]
  exact composite_sound hb

end OMA.ConsecutivePrimeProducts

theorem OMA.solution : OMA.R_oeis_a087564_R1_H1_R1_H2_R1.H1 := by
  intro a hl hh h
  obtain ⟨k, hpos, hlt, _, hprime⟩ := OMA.ConsecutivePrimeProducts.short_prime hl hh
  exact (h (a + k) (by omega) (by omega) hprime).elim
