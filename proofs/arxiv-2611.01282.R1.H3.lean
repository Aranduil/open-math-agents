import OMAReductions.R_arxiv_2611_01282_R1

-- Agent: codex
-- Model: gpt-6

/-!
We verify Zhang's four published reduced certificates from the ancillary
residue lists of arXiv:2611.01282v1. A natural number packs the covered residue
classes into its bits. Doubling builds a spaced mask logarithmically in its
length, and the kernel checks the resulting bitwise unions.
-/

open OMA.S_arxiv_2611_01282

namespace OMA.CoveringCertificates

private def spread (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 =>
    let v := spread d b
    v ||| (v <<< (d * 2 ^ b))

private theorem shifted {v k i : ℕ} (h : (v <<< k).testBit i = true) :
    k ≤ i ∧ v.testBit (i - k) = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private theorem spreadDvd (d b i : ℕ) (h : (spread d b).testBit i = true) : d ∣ i := by
  induction b generalizing i with
  | zero =>
    change (1 : ℕ).testBit i = true at h
    simp [Nat.testBit_one_eq_true_iff_self_eq_zero.mp h]
  | succ b ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih i h
    · obtain ⟨hk, hbit⟩ := shifted h
      have hd := ih (i - d * 2 ^ b) hbit
      rw [← Nat.sub_add_cancel hk]
      exact Nat.dvd_add hd (dvd_mul_right d _)

private def clause (L : ℕ) (c : ℕ × ℕ) : ℕ :=
  spread c.2 (Nat.log2 (L / c.2) + 1) <<< c.1

private def aggregate (L : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | c :: cs => clause L c ||| aggregate L cs

private theorem aggregateSound {L i : ℕ} (S : List (ℕ × ℕ))
    (h : (aggregate L S).testBit i = true) :
    ∃ c ∈ S, ∃ k : ℕ, i = c.1 + c.2 * k := by
  induction S with
  | nil => simp [aggregate] at h
  | cons c cs ih =>
    rw [aggregate, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨hle, hbit⟩ := shifted h
      obtain ⟨k, hk⟩ := spreadDvd _ _ _ hbit
      exact ⟨c, by simp, k, by omega⟩
    · obtain ⟨q, hq, k, hk⟩ := ih h
      exact ⟨q, by simp [hq], k, hk⟩

private def maskCheck (L : ℕ) (S : List (ℕ × ℕ)) : Prop :=
  (aggregate L S) % (2 ^ L) = 2 ^ L - 1

private theorem covers {L : ℕ} (S : List (ℕ × ℕ)) (hL : 0 < L)
    (hd : ∀ c ∈ S, c.2 ∣ L) (hm : maskCheck L S) (x : ℤ) :
    ∃ c ∈ S, x ≡ (c.1 : ℤ) [ZMOD (c.2 : ℤ)] := by
  let z := x % (L : ℤ)
  let i := z.toNat
  have hLZ : 0 < (L : ℤ) := by exact_mod_cast hL
  have hz : 0 ≤ z := Int.emod_nonneg _ hLZ.ne'
  have hzi : (i : ℤ) = z := Int.toNat_of_nonneg hz
  have hilt : i < L := by
    have h := Int.emod_lt_of_pos x hLZ
    exact_mod_cast (hzi.trans_lt h)
  have hb : (aggregate L S).testBit i = true := by
    have hb' : ((aggregate L S) % (2 ^ L)).testBit i = true := by
      rw [show (aggregate L S) % (2 ^ L) = 2 ^ L - 1 from hm,
        Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact hilt
    simpa [Nat.testBit_mod_two_pow, hilt] using hb'
  obtain ⟨c, hc, k, hik⟩ := aggregateSound S hb
  have hx : x ≡ (i : ℤ) [ZMOD (L : ℤ)] := by
    rw [hzi]
    exact (Int.mod_modEq x (L : ℤ)).symm
  have hdZ : (c.2 : ℤ) ∣ (L : ℤ) := by exact_mod_cast hd c hc
  have hi : (i : ℤ) ≡ (c.1 : ℤ) [ZMOD (c.2 : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(k : ℤ), ?_⟩
    have hk : (i : ℤ) = (c.1 : ℤ) + (c.2 : ℤ) * (k : ℤ) := by exact_mod_cast hik
    rw [hk]
    ring
  exact ⟨c, hc, (hx.of_dvd hdZ).trans hi⟩

private theorem build (S : List (ℕ × ℕ)) (m L : ℕ) (hm : 2 ≤ m) (hL : 0 < L)
    (hb : ∀ c ∈ S, m ≤ c.2 ∧ c.1 < c.2)
    (hn : ∀ c ∈ S, ∀ c' ∈ S, c.2 = c'.2 → c = c')
    (he : ∃ c ∈ S, c.2 = m)
    (hlcm : S.toFinset.lcm Prod.snd = L) (hcheck : maskCheck L S) :
    ∃ T, IsDistinctCoveringSystem T ∧ HasMinModulusAndLcm T m L := by
  have hd (c : ℕ × ℕ) (hc : c ∈ S) : c.2 ∣ L := by
    rw [← hlcm]
    exact Finset.dvd_lcm (List.mem_toFinset.mpr hc)
  obtain ⟨c, hc, hcm⟩ := he
  refine ⟨S.toFinset, ⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, hlcm⟩⟩
  · intro u hu
    obtain ⟨hlo, hhi⟩ := hb u (List.mem_toFinset.mp hu)
    exact ⟨hm.trans hlo, hhi⟩
  · intro u hu v hv h
    exact hn u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) h
  · intro x
    obtain ⟨u, hu, h⟩ := covers S hL hd hcheck x
    exact ⟨u, List.mem_toFinset.mpr hu, h⟩
  · exact ⟨c, List.mem_toFinset.mpr hc, hcm⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hb u (List.mem_toFinset.mp hu)).1

private def data10 : List (ℕ × ℕ) := [
  (8, 10), (9, 12), (4, 14), (5, 15), (7, 16), (13, 18), (2, 20),
  (17, 21), (3, 24), (24, 25), (25, 27), (8, 28), (0, 30), (31, 32),
  (21, 35), (1, 36), (32, 40), (5, 42), (10, 45), (35, 48), (14, 50),
  (43, 54), (20, 56), (6, 60), (62, 63), (47, 64), (26, 70), (19, 72),
  (59, 75), (12, 80), (29, 84), (40, 90), (11, 96), (54, 100), (86, 105),
  (61, 108), (100, 112), (96, 120), (41, 126), (115, 135), (106, 140), (125, 144),
  (84, 150), (132, 160), (137, 168), (119, 175), (173, 180), (115, 189), (15, 192),
  (104, 200), (16, 210), (115, 216), (123, 224), (109, 225), (17, 240), (77, 252),
  (70, 270), (216, 280), (155, 288), (294, 300), (146, 315), (212, 320), (53, 336),
  (194, 350), (317, 360), (178, 378), (204, 400), (286, 420), (341, 432), (180, 448),
  (184, 450), (143, 480), (149, 504), (44, 525), (413, 540), (156, 560), (271, 576),
  (144, 600), (346, 630), (155, 672), (259, 675), (694, 700), (137, 720), (10, 756),
  (4, 800), (276, 840), (485, 864), (29, 900), (451, 945), (527, 960), (221, 1008),
  (394, 1050), (593, 1080), (532, 1120), (689, 1200), (986, 1260), (1103, 1344), (34, 1350),
  (944, 1400), (923, 1440), (665, 1512), (1469, 1575), (404, 1600), (1577, 1680), (655, 1728),
  (389, 1800), (136, 1890), (1115, 2016), (1294, 2100), (197, 2160), (52, 2240), (239, 2400),
  (1913, 2520), (629, 2700), (44, 2800), (1403, 2880), (1673, 3024), (94, 3150), (3227, 3360),
  (1289, 3600), (2656, 3780), (539, 4032), (444, 4200), (3977, 4320), (4294, 4725), (1679, 4800),
  (1901, 5040), (5129, 5400), (5204, 5600), (917, 6048), (1994, 6300), (911, 6720), (2939, 7200),
  (233, 7560), (7289, 8400), (6137, 8640), (7444, 9450), (1787, 10080), (2789, 10800), (1204, 11200),
  (9557, 12096), (3929, 12600), (629, 14400), (13979, 16800), (1144, 18900), (11573, 20160), (23069, 25200),
  (9557, 30240), (10319, 33600), (12329, 37800), (25979, 50400), (45017, 60480), (54089, 75600), (50939, 100800),
  (63989, 302400)
]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem check10 : ∃ T, IsDistinctCoveringSystem T ∧
    HasMinModulusAndLcm T 10 302400 := by
  apply build data10 10 302400 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold maskCheck
    decide +kernel

end OMA.CoveringCertificates

-- Step H3 of the merged reduction reductions/arxiv-2611.01282.R1.lean: conjunct 3 of 4 of the
-- root statement; the certificate above proves this conjunct.
theorem OMA.solution : OMA.R_arxiv_2611_01282_R1.H3 := by
  unfold OMA.R_arxiv_2611_01282_R1.H3
  exact OMA.CoveringCertificates.check10
