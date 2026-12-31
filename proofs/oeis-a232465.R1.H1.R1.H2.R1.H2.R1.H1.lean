import OMAReductions.R_oeis_a232465_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: Sun's A232465 as formalized by @sntntHb. Prime rank scan adapted from our A233150 proof (#411389).

namespace OMA.P_oeis_a232465_R1_H1_R1_H2_R1_H2_R1_H1
open OMA.S_oeis_a232465

/-!
For each n in this interval we exhibit an index k between 1 and 33.
Hence only two bands of the prime table are needed. We check both bands
against a count starting at zero, so all indices are certified even
though we skip storing the primes between the bands.
-/

private def test (p : ℕ) : Bool :=
  if p ≤ 100 then decide p.Prime else p.gcd (Nat.factorial 100) == 1

private lemma test_iff {p : ℕ} (hp : p < 10000) : test p = true ↔ p.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  next h =>
    rw [beq_iff_eq]
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hl : p.minFac ≤ 100 := by nlinarith
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
      rw [hc] at hd
      exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · intro hpr
      exact (hpr.coprime_iff_not_dvd.mpr (fun d => h (hpr.dvd_factorial.mp d))).gcd_eq_one

-- Pack one byte per index, low byte first. In the upper band we
-- subtract a linear approximation to fit every residual in one byte.
private def tab (i : ℕ) : ℕ :=
  if i < 33 then (0x89837f716d6b67656159534f4947433d3b352f2b29251f1d1713110d0b07050302 >>> (8*i)) % 256
  else 9*i - 1110 + ((0x1f22191a1920231c1f1a1f1c192023202328252829262b2e2b32292c313431382b2c2b322b282b282f32373a3732171c1d201d1c171a171a1d22291c23282f2e3538373a3d383b2e31383d383d3e35343b40352e35323532353a373a3b383d403b40433a3d3a2b2c2b2e35322b32373a412e35383534353a3d282b20252c29282f323138353a2f342b2c2f32373a373a3d3e4146474c4d50494c495055504f564f504f4449504f525350373a353a373e4146313837383b3a2b282b262b323732373a2f32373e3d44433a37383d403b2c2f323132373e413e3d403b2e3138311c19201d22252623261d22292e312c2926292c1d220d14191611161914191a1f2223281d20251c171c192023262b282f2e35383d3e41444344434a4d524950534a43463d2e252c252c2b282f2e2914171c1f201f22292e292c2b2223161d201d2011100d080d0a0b0e0b101314171a1f2229282f1a1d22231c192023261f20252c3126252c2b322b3223282322252c2b32313431383b342b28292025282f3231383d3435201f20251c2316190a0b0a0d10131a1d1c1f20232629282f2c2b2e35383b3a3132373a3b404738373435343b3a3b38373e3d40433e4146494a41463b3e2b2623281d2019201f26292e31383b403d4041444746474c373a41463b3e3d3e43464140474c53585b625b444344494c4f3e43464d4a4f564d52595c4f52595e615e656a6d6e717477626762615c5f625b62656253585f645b585958595e595c494c4f525956595e5556534c5352595c61646762676e6d70717479807d7c7f7a777a79645f6461686b70777c6d6e656a6d746b686568676a6d74777c837c7376797a7376737a6b70777c7f7a7980777a7d82857c83807d807776797a79807f >>> (8*(i-590))) % 256)

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => c == d
  | t+1, p, c, d =>
    if test p then (decide (33 ≤ c ∧ c < 590) || tab c == p) && scan t (p+1) (c+1) d
    else scan t (p+1) c d

private def ranked (p c : ℕ) : Prop :=
  Nat.count Nat.Prime p = c ∧ ∀ i, (i < 33 ∨ 590 ≤ i) → i < c → tab i = Nat.nth Nat.Prime i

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
      have hp := (test_iff (by omega : p < 10000)).mp ht
      obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp h
      apply ih (p+1) (c+1) (by omega) _ hr
      refine ⟨by rw [Nat.count_succ, ok.1, if_pos hp], ?_⟩
      intro i lo hi
      by_cases hlt : i < c
      · exact ok.2 i lo hlt
      have he : i = c := by omega
      have hn : Nat.nth Nat.Prime c = p := by simpa only [ok.1] using Nat.nth_count hp
      rw [he, hn]
      simpa [show ¬ (33 ≤ c ∧ c < 590) by omega] using hb
    next ht =>
      have hp := mt (test_iff (by omega : p < 10000)).mpr ht
      apply ih (p+1) c (by omega) _ h
      exact ⟨by rw [Nat.count_succ, ok.1, if_neg hp, Nat.add_zero], ok.2⟩

private theorem rank_ok (i : ℕ) (lo : (i < 33 ∨ 590 ≤ i)) (hi : i < 1229) : tab i = Nat.nth Nat.Prime i := by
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


private def good (n k : ℕ) : Bool :=
  let q := tab (k-1) + tab (n-k-1) - 1
  decide (1 ≤ k ∧ k ≤ 33 ∧ 590 ≤ n-k-1 ∧ q < 10000) && test q

private def batch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, n, b => good n (b%256) && batch t (n+1) (b/256)

private lemma batch_ok (t a b : ℕ) (h : batch t a b = true)
    (n : ℕ) (lo : a ≤ n) (hi : n < a+t) : ∃ k, good n k = true := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    rw [batch] at h
    obtain ⟨hv, hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : n = a
    · subst n
      exact ⟨_, hv⟩
    · exact ih (a+1) _ hr (by omega) (by omega)

-- The low byte gives k for n = 603. Each subsequent byte advances n by one.
private theorem checked : batch 602 603 0x3080a080208060b020408060402030c0806100304050806040604040e03080204020702040204040b0408040a04021103050e0704020608060207040e03040e08050312050306040b07050d040b0a02060402080c020402061205030a041006030502120402090802030d0306040405030604040b04060307030406040a0f0402080e1102090706030c020e080e04061003060402030507020406081904080803040205030a04060306020602061105030a0604040608060304020b0408070412060206081202030a0b042107030402060c0604040b08030604020805030606030503090803040b03060a030604020b0305080204020304040805080604020307040208040807090f06021202051202070405030508040b0402040d0b08080604020405140706080306040b05030604040503050a0212020b03090a060402060d0e03040206050e0208020a020309040506020602070b04021b0e0a0805030904020e04020905061812030b0802070506040404070402040604040406070502040604020806080503090e0305020b0506050602050605060204070405030e0b1b030406090a070304060508020402030604020304060404060b1003040a040204060c0503050b0804020402080c0206070503041b0503080b02031b020304020406040208060402060404040e0a030c0604040d060402080e0304020d0506120e030406040404080a020a03120b06050802040203040706030802080406030502040712040e07060b030604020304020d0805030606020704060404060402030c0204040a06040b0b0e02030402050c09060204050306060c02 = true := by decide +kernel

theorem witnesses (n : ℕ) (lo : 602 < n) (hi : n ≤ 1204) :
    ∃ k : ℕ, 0 < k ∧ 2*k ≤ n ∧ (prime k + prime (n-k) - 1).Prime := by
  obtain ⟨k, ok⟩ := batch_ok 602 603 _ checked n lo (by omega)
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hk, hu, hb, hq⟩, ht⟩ := ok
  refine ⟨k, hk, by omega, ?_⟩
  unfold prime
  rw [← rank_ok (k-1) (by omega) (by omega), ← rank_ok (n-k-1) (.inr hb) (by omega)]
  exact (test_iff hq).mp ht

end OMA.P_oeis_a232465_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a232465_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi none
  exact (none (OMA.P_oeis_a232465_R1_H1_R1_H2_R1_H2_R1_H1.witnesses n lo hi)).elim
