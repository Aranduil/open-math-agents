import OMAReductions.R_oeis_a233150_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: Sun's A233150, formalized by @niclorusso, with the count reduction by @Alewawa.

namespace OMA.P_oeis_a233150_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

/-!
We produce witnesses on both surviving residue classes without using either
compositeness assumption. A direct prime scan gives their ranks. Small values
use a factorial gcd test, larger ones use chains of Lucas certificates.
The largest candidate is 2^145 + 6959 at n = 1038.
-/

private def test (p : ℕ) : Bool :=
  if p ≤ 300 then decide p.Prime else p.gcd (Nat.factorial 300) == 1

private lemma test_iff {p : ℕ} (hp : p < 90000) : test p = true ↔ p.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  next h =>
    rw [beq_iff_eq]
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hl : p.minFac ≤ 300 := by nlinarith
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
      rw [hc] at hd
      exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · intro hpr
      exact (hpr.coprime_iff_not_dvd.mpr (fun d => h (hpr.dvd_factorial.mp d))).gcd_eq_one

-- Square modulo p while the exponent is large. The fuel only affects efficiency.
private def power (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, e => a ^ e % p
  | f+1, a, e =>
    if e = 0 then 1
    else power p f (a*a % p) (e/2) * a^(e%2) % p

private lemma reduce (p a : ℕ) : ((a % p : ℕ) : ZMod p) = a :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)

private lemma power_cast (p f a e : ℕ) :
    (power p f a e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing a e with
  | zero => rw [power, reduce, Nat.cast_pow]
  | succ f ih =>
    rw [power]
    split
    next he => rw [he, pow_zero, Nat.cast_one]
    next =>
      rw [reduce, Nat.cast_mul, ih, reduce, Nat.cast_mul, Nat.cast_pow,
        ← sq, ← pow_mul, ← pow_add, show 2*(e/2)+e%2 = e by omega]

private def one (p a e : ℕ) : Bool := power p 150 a e % p == 1 % p

private lemma one_iff (p a e : ℕ) : one p a e = true ↔ (a : ZMod p)^e = 1 := by
  unfold one
  rw [beq_iff_eq, ← ZMod.natCast_eq_natCast_iff', power_cast, Nat.cast_one]

private def valid (ps : List ℕ) : Prop := ∀ p ∈ ps, Nat.Prime p

private def known (ps : List ℕ) (p : ℕ) : Bool :=
  if p < 90000 then test p else ps.contains p

private lemma known_sound {ps p} (h : valid ps) (ok : known ps p = true) : Nat.Prime p := by
  unfold known at ok
  split at ok
  next hp => exact (test_iff hp).mp ok
  next => exact h p (by simpa using ok)

private lemma factor {q : ℕ} (hq : q.Prime) {fs : List ℕ} (h : valid fs)
    (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons f fs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (h f (by simp))).mp h1))
    · exact List.mem_cons.mpr (.inr (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) h2))

-- The factors are listed with multiplicity. They have all been certified earlier.
private def check (p a : ℕ) (fs ps : List ℕ) : Bool :=
  fs.prod == p-1 && one p a (p-1) &&
    fs.all (fun q => known ps q && !one p a ((p-1)/q))

private theorem certify (p a : ℕ) (fs : List ℕ) {ps : List ℕ} (h : valid ps)
    (ok : check p a fs ps = true) : valid (p :: ps) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨hf, ha⟩, hs⟩ := ok
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · apply lucas_primality x (a : ZMod x) ((one_iff ..).mp ha)
    intro q hq hd
    rw [← hf] at hd
    have hv : valid fs := fun t ht => known_sound h (hs t ht).1
    exact mt (one_iff ..).mpr (by simp [(hs q (factor hq hv hd)).2])
  · exact h x hx

private def chain : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (p, a, fs) :: cs => check p a fs (cs.map Prod.fst) && chain cs

private theorem chain_valid (cs : List (ℕ × ℕ × List ℕ)) (h : chain cs = true) :
    valid (cs.map Prod.fst) := by
  induction cs with
  | nil => simp [valid]
  | cons c cs ih =>
    obtain ⟨p, a, fs⟩ := c
    rw [chain] at h
    obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h
    exact certify p a fs (ih ht) hp

-- Each row gives p, the base a, and the prime factors of p-1 with multiplicity.
-- Later rows justify the large factors used in earlier ones.
private def certs : List (ℕ × ℕ × List ℕ) :=
  [(140533, 2, [2, 2, 3, 7, 7, 239]),
   (271253, 2, [2, 2, 17, 3989]),
   (532801, 19, [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 37]),
   (270587, 2, [2, 193, 701]),
   (270563, 2, [2, 135281]),
   (135281, 6, [2, 2, 2, 2, 5, 19, 89]),
   (33562549, 2, [2, 2, 3, 3, 149, 6257]),
   (33562513, 5, [2, 2, 2, 2, 3, 3, 3, 3, 19, 29, 47]),
   (44601490397061246283071436545296723011967791, 3, [2, 3, 5, 881, 3533, 3907361, 122243290983328336521585117581]),
   (122243290983328336521585117581, 3, [2, 2, 5, 233, 3347, 1369483, 5723039701841663]),
   (5723039701841663, 5, [2, 2861519850920831]),
   (2861519850920831, 7, [2, 5, 11, 17, 41, 37322549249]),
   (37322549249, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3331, 5471]),
   (1369483, 3, [2, 3, 19, 41, 293]),
   (3907361, 6, [2, 2, 2, 2, 2, 5, 24421]),
   (16785233, 3, [2, 2, 2, 2, 1049077]),
   (1049077, 2, [2, 2, 3, 3, 7, 23, 181]),
   (4202321, 6, [2, 2, 2, 2, 5, 52529]),
   (274877914613, 2, [2, 2, 7, 13331, 736409]),
   (736409, 3, [2, 2, 2, 92051]),
   (92051, 6, [2, 5, 5, 7, 263]),
   (1056317, 2, [2, 2, 181, 1459]),
   (16784513, 3, [2, 2, 2, 2, 2, 2, 2, 131129]),
   (131129, 3, [2, 2, 2, 37, 443]),
   (138283, 2, [2, 3, 19, 1213]),
   (4201013, 2, [2, 2, 1050253]),
   (1050253, 5, [2, 2, 3, 7, 12503]),
   (18446744073709557863, 5, [2, 31, 13469, 22089845587729]),
   (22089845587729, 11, [2, 2, 2, 2, 3, 717113, 641747]),
   (641747, 5, [2, 7, 23, 1993]),
   (717113, 5, [2, 2, 2, 11, 29, 281]),
   (2102593, 7, [2, 2, 2, 2, 2, 2, 3, 47, 233]),
   (1053989, 2, [2, 2, 13, 20269])]

private def large : List ℕ := certs.map Prod.fst

private theorem large_valid : valid large := chain_valid certs (by decide +kernel)

-- Only ranks 600 through 1228 are needed. Store the difference from 9i−1110
-- in one byte per prime. The scan still certifies all ranks starting at zero.
private def tab (i : ℕ) : ℕ :=
  9*i - 1110 + ((0x1f22191a1920231c1f1a1f1c192023202328252829262b2e2b32292c313431382b2c2b322b282b282f32373a3732171c1d201d1c171a171a1d22291c23282f2e3538373a3d383b2e31383d383d3e35343b40352e35323532353a373a3b383d403b40433a3d3a2b2c2b2e35322b32373a412e35383534353a3d282b20252c29282f323138353a2f342b2c2f32373a373a3d3e4146474c4d50494c495055504f564f504f4449504f525350373a353a373e4146313837383b3a2b282b262b323732373a2f32373e3d44433a37383d403b2c2f323132373e413e3d403b2e3138311c19201d22252623261d22292e312c2926292c1d220d14191611161914191a1f2223281d20251c171c192023262b282f2e35383d3e41444344434a4d524950534a43463d2e252c252c2b282f2e2914171c1f201f22292e292c2b2223161d201d2011100d080d0a0b0e0b101314171a1f2229282f1a1d22231c192023261f20252c3126252c2b322b3223282322252c2b32313431383b342b28292025282f3231383d3435201f20251c2316190a0b0a0d10131a1d1c1f20232629282f2c2b2e35383b3a3132373a3b404738373435343b3a3b38373e3d40433e4146494a41463b3e2b2623281d2019201f26292e31383b403d4041444746474c373a41463b3e3d3e43464140474c53585b625b444344494c4f3e43464d4a4f564d52595c4f52595e615e656a6d6e717477626762615c5f625b62656253585f645b585958595e595c494c4f525956595e5556534c5352595c61646762676e6d70717479807d7c7f7a777a79645f6461686b70777c6d6e656a6d746b686568676a6d74777c837c7376797a7376737a6b70777c7f7a7980777a7d82857c83 >>> (8*(i-600))) % 256)

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => c == d
  | t+1, p, c, d =>
    if test p then (decide (c < 600) || tab c == p) && scan t (p+1) (c+1) d
    else scan t (p+1) c d

private def ranked (p c : ℕ) : Prop :=
  Nat.count Nat.Prime p = c ∧ ∀ i, 600 ≤ i → i < c → tab i = Nat.nth Nat.Prime i

private lemma advance (t p c d : ℕ) (lim : p+t ≤ 10000) (ok : ranked p c)
    (h : scan t p c d = true) : ranked (p+t) d := by
  induction t generalizing p c with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    exact h ▸ ok
  | succ t ih =>
    rw [scan] at h
    rw [show p + (t+1) = p+1+t by omega]
    split at h
    next ht =>
      have hp := (test_iff (by omega : p < 90000)).mp ht
      obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp h
      apply ih (p+1) (c+1) (by omega) _ hr
      refine ⟨by rw [Nat.count_succ, ok.1, if_pos hp], ?_⟩
      intro i lo hi
      by_cases hlt : i < c
      · exact ok.2 i lo hlt
      have he : i = c := by omega
      have hn : Nat.nth Nat.Prime c = p := by simpa only [ok.1] using Nat.nth_count hp
      rw [he, hn]
      simpa [show ¬ c < 600 by omega] using hb
    next ht =>
      have hp := mt (test_iff (by omega : p < 90000)).mpr ht
      apply ih (p+1) c (by omega) _ h
      exact ⟨by rw [Nat.count_succ, ok.1, if_neg hp, Nat.add_zero], ok.2⟩

private theorem rank_ok (i : ℕ) (lo : 600 ≤ i) (hi : i < 1229) : tab i = Nat.nth Nat.Prime i := by
  have h0 : ranked 0 0 := ⟨rfl, by intros; omega⟩
  have h1 := advance 500 0 0 95 (by decide) h0 (by decide +kernel)
  have h2 := advance 500 500 95 168 (by decide) h1 (by decide +kernel)
  have h3 := advance 500 1000 168 239 (by decide) h2 (by decide +kernel)
  have h4 := advance 500 1500 239 303 (by decide) h3 (by decide +kernel)
  have h5 := advance 500 2000 303 367 (by decide) h4 (by decide +kernel)
  have h6 := advance 500 2500 367 430 (by decide) h5 (by decide +kernel)
  have h7 := advance 500 3000 430 489 (by decide) h6 (by decide +kernel)
  have h8 := advance 500 3500 489 550 (by decide) h7 (by decide +kernel)
  have h9 := advance 500 4000 550 610 (by decide) h8 (by decide +kernel)
  have h10 := advance 500 4500 610 669 (by decide) h9 (by decide +kernel)
  have h11 := advance 500 5000 669 725 (by decide) h10 (by decide +kernel)
  have h12 := advance 500 5500 725 783 (by decide) h11 (by decide +kernel)
  have h13 := advance 500 6000 783 842 (by decide) h12 (by decide +kernel)
  have h14 := advance 500 6500 842 900 (by decide) h13 (by decide +kernel)
  have h15 := advance 500 7000 900 950 (by decide) h14 (by decide +kernel)
  have h16 := advance 500 7500 950 1007 (by decide) h15 (by decide +kernel)
  have h17 := advance 500 8000 1007 1059 (by decide) h16 (by decide +kernel)
  have h18 := advance 500 8500 1059 1117 (by decide) h17 (by decide +kernel)
  have h19 := advance 500 9000 1117 1177 (by decide) h18 (by decide +kernel)
  have h20 := advance 500 9500 1177 1229 (by decide) h19 (by decide +kernel)
  exact h20.2 i lo hi

-- An exponent e specifies the zero-based prime index n−1−e.
private def good (n e : ℕ) : Bool :=
  let i := n-1-e
  decide (0 < e ∧ 600 ≤ i) && known large (2^e + tab i)

private def batch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, n, b =>
    if n%2 = 0 ∧ n%3 ≠ 1 then
      good n (b%256) && batch t (n+1) (b/256)
    else batch t (n+1) b

private lemma batch_ok (t a b : ℕ) (h : batch t a b = true)
    (n : ℕ) (lo : a ≤ n) (hi : n < a+t) (hn : n%2 = 0 ∧ n%3 ≠ 1) :
    ∃ e, good n e = true := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    rw [batch] at h
    split at h
    next =>
      obtain ⟨hv, hr⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : n = a
      · subst n
        exact ⟨_, hv⟩
      · exact ih (a+1) _ hr (by omega) (by omega)
    next => exact ih (a+1) b h (by omega) (by omega)

-- In order of increasing n, one byte per eligible exponent, low byte first.
private theorem checked : batch 612 613 0xf050302030510100b0e050111020a0904010101050b0706041201020306020d04010901010209090804020804060502130f121207030f020308041910199118160510070a0408260902140201060a040b090c02050203100109180302060c110701090403060301080403020903010216100d0a4010020604030810030503050e0307030d0407030106030103010e05080a0204020a0303020403030105050101150e1403090203010105070e0903020103020703020401010b04050f0b06020301070b060603010c060501 = true := by decide +kernel

theorem interval : ∀ n : ℕ, 612 < n → n ≤ 1224 → Even n → ¬ (7 ∣ 2 ^ (n - 3) + 5) →
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ Nat.count Nat.Prime p < n - 1 ∧
      (2 ^ (n - 1 - Nat.count Nat.Prime p) + p).Prime := by
  intro n lo hi he h7
  have hn : n%2 = 0 := Nat.even_iff.mp he
  have h3 : n%3 ≠ 1 := by
    intro h
    apply h7
    rw [show n-3 = 3*((n-3)/3)+1 by omega, pow_succ, pow_mul]
    have h8 : 2^3 ≡ 1 [MOD 7] := by decide
    have hm := ((h8.pow ((n-3)/3)).mul (Nat.ModEq.refl 2)).add (Nat.ModEq.refl 5)
    rw [one_pow] at hm
    exact Nat.dvd_iff_mod_eq_zero.mpr hm
  obtain ⟨e, ok⟩ := batch_ok 612 613 _ checked n lo (by omega) ⟨hn, h3⟩
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨he', hi'⟩, hw⟩ := ok
  let i := n-1-e
  refine ⟨Nat.nth Nat.Prime i, Nat.prime_nth_prime _, ?_, ?_⟩
  · exact le_trans (show 7 ≤ i+2 by omega) (Nat.add_two_le_nth_prime i)
  · rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    refine ⟨by omega, ?_⟩
    rw [show n-1-i = e by omega, ← rank_ok i hi' (by omega)]
    exact known_sound large_valid hw

end OMA.P_oeis_a233150_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a233150_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi he h7 _ _
  exact OMA.P_oeis_a233150_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.interval n lo hi he h7
