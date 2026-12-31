import OMAReductions.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Previous solution by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/pull/353874
-- Credit: @jmillertasirio
-- Extend to 2400..3600; p ≤ 1627, with obstruction to any smaller bound at 3595.

namespace ShiftedProduct

-- For numbers above b, one gcd excludes every candidate divisor ≤ b.
private def test (b n : ℕ) : Bool :=
  if n ≤ b then decide n.Prime
  else decide (2 ≤ n ∧ n < (b+1)*(b+1) ∧ n.gcd b.factorial = 1)

private theorem sound {b n : ℕ} (h : test b n = true) : n.Prime := by
  unfold test at h
  split at h
  · exact of_decide_eq_true h
  rw [decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdv
  have hl := Nat.sqrt_lt.mpr h.2.1
  have hfac : d ∣ b.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hg := Nat.dvd_gcd hdv hfac
  rw [h.2.2] at hg
  have := Nat.eq_one_of_dvd_one hg
  omega

private def verify (n : ℕ) : Bool :=
  if n ≤ 3007 then test 65 n else test 3007 n

private theorem verify_sound {n : ℕ} (h : verify n = true) : n.Prime := by
  unfold verify at h
  split at h <;> exact sound h

private def valid (n p : ℕ) : Bool :=
  let q := 2*n-p
  decide (p ≤ 1627 ∧ p + q = 2*n) &&
    (verify (p) && (verify (q) && (verify ((p-1)*(q+1)-1))))

-- The next 11 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 2047) && scan k (i+1) (a >>> 11)

private theorem extract {k i a : ℕ} (h : scan k i a = true) :
    ∀ j, i ≤ j → j < i + k → ∃ w, valid j w = true := by
  induction k generalizing i a with
  | zero => intros; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j lo hi
    rcases eq_or_ne i j with rfl | hn
    · exact ⟨_, h.1⟩
    · exact ih h.2 j (by omega) (by omega)

private def data : ℕ :=
  0x4701600c08805cb62545680700a29c0982f08e19c148290c22241d91504a0140181f1f604c7781712e0945f84300e05c1e81302200c1599112e0340289708e1640186b0b207c0e8110ce05c3588b056014018fb0d60940283503e10c1784908e1940984901619c0f8470062240b915026c143f80501607c3f80b07a01c0881303e02c8a8111120340988303e0141782b00e02c0180d08e07c2781d23605e0380700a2240680b076124028050fe0a40e8490760a40f81d02e19c1783b02601c058610260140f80505e0940382f00611c3584906a0742186d0220340980b00e0140282b00e2545181700a52c0883503e0746280700a1ac278250161240587104a29c359750260444580d02e07c0384701a02c0b80700e1ac4e80b08e1b4028170da0440882b08e02c0384f0e200c1593709e04cc883d03e0741280700a0941295b03e074d781302e0140981f0760340281704a044178610160bc0386100a1240881d13a02c0ba230224f406813aae01c028530da34c3584f0220d40f81d0a601c238a70260ec2383d0ca2cc0380508e3c4099bb04a0141781f04a0140f84703a10c0b81775204c0b80301602c0f8070ca0ac0381100602c058070161ac0181f0ca04c0881714610c1786d00a3a44b82f11200c3284736e224148f11063141294b0162742381700604c0880701a20c0f86b2024e48a8710c20443582b09202c0380700a00c1e83b08605c298430161c40384708e2d40e86b05607cc28130220d48a81312a0940682f03e044358a30160ec0682f0760940981701a0140584300a0168b81103a04c058354be0940884305202c1281302e00c0f80b00601c0ba1d00e0141286d05201c0382f03e094628df0220744e8130a610c028bf3920140580305211c0180700a0f41483514613c4481302205c0680b02201c0280b3ce0440e8070160bc098050160f40380b00e0140e84305e4053b8470ca0940b82902625c178031120743f8830e20340582f04a034569cf02229c0680b0b243c0380500604c3282505e05c788070d600c1781708604c0280301602c0395b00a0341e82900e07cd787f01605c1281317e52c0680b0260444180318a0a40382502228c028bf03e14c0b97b0d6164a88a30a610c1281d07a25c2387f0da1945183d016124148592660f41d87f0761943081710604c2181d27202c7d82503e0742484701610c0981112e11c1484f0160740384302e37c2381107a04c6281f00e02c018170b234c0881101a07c1780700e0440680b0161fc1e8b35de01c0280d00a0440380700a00c3582f1460d40e8610220741580535e0940681109e01c0884300e11c2181102e0f41a86b13a0140586700e224038290e20941497f18205c3286d03a05c0991514e01c068290c207d1680306a1942782b20213c1280b0560340282503a3140183505201c029bb01a07c0e80d10605c8a81314e1fc1591902601c028130162240980501601c0381103e0349e80700a1c4018111121240582907a0bc1a8b503e9a41e82f0e20ac149010560340e81f0c20140f80b0d607c088650261942381300a11ca880b05e01c1490109e09417c0f08611c2180d02e184039c10c2015d986100e015328250160341280500e0940b8030260440981102e13c0580b0560bc029c900e0ec1e81f08e43c1a8171ca02c0880d00a02c3f82900a00c029911a60141789703e2fc9c80702e34c0f81126607cc88e50ce014018070229940380b0860a42983d09e11c3082b05222c5f8c50260340e96f0160150e8052b625c0682f07a01c1d80301605cc682f02e37c0682911601c7184f1066bc0184300a634218170860ec8c83d15a05c01807022184148ad1a60948381f20e1ad3581d0a60ac2380b04a28c1a87f00e14c0182b1067cc0e84705607c178070560a40f8130761843280b02601c028df04a19403805016274058590060d40883d05e02c4b82f0160ac1789513a0a41782b0ce0a44b81106a04c0581d0260140b87f03e1c40680511222c028050da0f4178250560d40f80700a00c1e8290260940b80d0160441580d02e10c1783500607c3584f02e0a40181f08e0943281d21e044298c101638c038050520340582900602c1d81f07a41c0383b18a04c1a80b09e0f41780702e0a41281114e19c158110c204c0b81300e11c0180b00a07c1e80522a0f4058130e20d4018891c62741587100e04c3586701a38c2180700a52c3280b09205c418f100e0ec0180b08e1b40284709e10c5382b02e0ec2181f06a0ac1582904a05c298b502202c128492ce07c0881703e04dd984f00a02c09811

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 1201 2400 data = true := by decide +kernel

-- At n = 3595, the defining relation determines the remaining expression(s).
private abbrev candidate (p : ℕ) : Prop :=
  let q := 2*3595-p
  Nat.Prime (p) ∧ Nat.Prime (q) ∧ Nat.Prime ((p-1)*(q+1)-1)

-- To exclude smaller witnesses we need only a necessary test, not a primality proof.
private def sieve (z : ℕ) : Bool :=
  if z ≤ 65 then decide z.Prime
  else decide (z.gcd (if z ≤ 419 then 65 else 419).factorial = 1)

private theorem passes {z : ℕ} (hz : z.Prime) : sieve z = true := by
  unfold sieve
  split
  · exact decide_eq_true hz
  · apply decide_eq_true
    exact hz.coprime_factorial_of_lt (by split <;> omega)

private def possible (p : ℕ) : Bool :=
  let q := 2*3595-p
  sieve (p) && sieve (q) && sieve ((p-1)*(q+1)-1)

private def exclude : ℕ → Bool
  | 0 => true
  | k+1 => !possible k && exclude k

private theorem ruledOut {k z : ℕ} (h : exclude k = true) (lt : z < k) : possible z ≠ true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [exclude, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases eq_or_ne z k with rfl | hn
    · simp [h.1]
    · exact ih h.2 (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem sharp (p : ℕ) (lt : p < 1627) : ¬candidate p := by
  intro h
  apply ruledOut (k := 1627) (by decide +kernel) lt
  obtain ⟨h0, h1, h2⟩ := h
  simp only [possible, Bool.and_eq_true]
  exact ⟨⟨passes h0, passes h1⟩, passes h2⟩

private theorem extended (n : ℕ) (lo : 2400 ≤ n) (hi : n ≤ 3600) :
    ∃ p q : ℕ, p ≤ 1627 ∧ p + q = 2*n ∧
      Nat.Prime (p) ∧ Nat.Prime (q) ∧ Nat.Prime ((p-1)*(q+1)-1) := by
  obtain ⟨p, h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨bound, h0⟩, hp0, hp1, hp2⟩ := h
  exact ⟨p, (2*n-p), bound, h0, verify_sound hp0, verify_sound hp1, verify_sound hp2⟩

end ShiftedProduct

theorem OMA.solution : OMA.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨p, q, _, h0, hp0, hp1, hp2⟩ := ShiftedProduct.extended n (by omega) (by omega)
  exact ⟨p, q, h0, hp0, hp1, hp2⟩
