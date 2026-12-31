import OMAReductions.R_oeis_a158361_R2_H2_R1_H1_R1

private def isPrimeB (p : ℕ) : Bool := 2 ≤ p && Nat.minFac p == p

private lemma isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hp, hm⟩
    have h1 : p ≠ 1 := by omega
    rw [← hm]
    exact Nat.minFac_prime h1
  · intro hp
    exact ⟨hp.two_le, Nat.Prime.minFac_eq hp⟩

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, b, e, m, acc =>
    if e == 0 then acc % m
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powModAux fuel ((b * b) % m) (e / 2) m acc'

private lemma powModAux_eq : ∀ fuel b e m acc : ℕ, e < 2 ^ fuel →
    powModAux fuel b e m acc = (acc * b ^ e) % m
  | 0, b, e, m, acc, he => by
    have : e = 0 := by omega
    subst this
    simp [powModAux]
  | fuel + 1, b, e, m, acc, he => by
    simp only [powModAux]
    by_cases he0 : e = 0
    · subst he0; simp
    · have hne : (e == 0) = false := beq_false_of_ne he0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hed : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [powModAux_eq fuel ((b * b) % m) (e / 2) m _ hed]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        have h1 : ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m =
            (acc * b * (b * b) ^ (e / 2)) % m := by
          rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        rw [h1]
        congr 1
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      · have hev : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hev, Bool.false_eq_true, ↓reduceIte]
        have hdecomp : e = 2 * (e / 2) := by omega
        have h1 : (acc * ((b * b) % m) ^ (e / 2)) % m = (acc * (b * b) ^ (e / 2)) % m := by
          rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        rw [h1]
        congr 1
        conv_rhs => rw [hdecomp, pow_mul, sq]

private def powMod (b e m : ℕ) : ℕ := powModAux 42 (b % m) e m 1

private lemma powMod_eq {b e m : ℕ} (he : e < 2 ^ 42) (_hm : 0 < m) :
    powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_eq 42 (b % m) e m 1 he, one_mul, ← Nat.pow_mod]

private inductive PCert
  | small
  | pratt (g : ℕ) (facs : List (ℕ × ℕ × PCert))

private def prodFacs : List (ℕ × ℕ × PCert) → ℕ
  | [] => 1
  | (q, e, _) :: rest => q ^ e * prodFacs rest

private def checkCert : ℕ → PCert → Bool
  | p, .small => p < 10000 && isPrimeB p
  | p, .pratt g facs =>
    3 ≤ p && p < 2 ^ 42 &&
    prodFacs facs == p - 1 &&
    powMod g (p - 1) p == 1 &&
    checkFacs p g facs
where
  checkFacs (p g : ℕ) : List (ℕ × ℕ × PCert) → Bool
    | [] => true
    | (q, e, c) :: rest =>
      0 < e && checkCert q c && powMod g ((p - 1) / q) p != 1 && checkFacs p g rest

private lemma lucas_prime {p g : ℕ} (hp : 3 ≤ p) (hg1 : g ^ (p - 1) % p = 1)
    (hqs : ∀ q : ℕ, q.Prime → q ∣ p - 1 → g ^ ((p - 1) / q) % p ≠ 1) : p.Prime := by
  have h1lt : 1 < p := by omega
  have hcast : ∀ k : ℕ, ((g : ZMod p) ^ k = 1) ↔ g ^ k % p = 1 := by
    intro k
    rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp,
      ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h1lt]
  exact lucas_primality p (g : ZMod p) ((hcast (p - 1)).mpr hg1)
    (fun q hqp hqd => mt (hcast _).mp (hqs q hqp hqd))

mutual
private lemma prime_of_checkCert (c : PCert) (p : ℕ) (h : checkCert p c = true) : p.Prime := by
  match c with
  | .small =>
    simp only [checkCert, Bool.and_eq_true, isPrimeB_iff] at h
    exact h.2
  | .pratt g facs =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hp3, hplt⟩, hprod⟩, hpow1⟩, hfacs⟩
    rw [powMod_eq (by omega) (by omega)] at hpow1
    apply lucas_prime hp3 hpow1
    intro q hqp hqdvd
    rw [← hprod] at hqdvd
    exact checkFacs_spec facs p g q (by omega) hplt hqp hfacs hqdvd
termination_by sizeOf c

private lemma checkFacs_spec (fs : List (ℕ × ℕ × PCert)) (p g q : ℕ)
    (hp0 : 0 < p) (hplt : p < 2 ^ 42) (hqp : q.Prime)
    (hfs : checkCert.checkFacs p g fs = true) (hdvd : q ∣ prodFacs fs) :
    g ^ ((p - 1) / q) % p ≠ 1 := by
  match fs with
  | [] =>
    simp only [prodFacs] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one hdvd) hqp.ne_one
  | (q0, e0, c0) :: tl =>
    simp only [checkCert.checkFacs, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hfs
    simp only [prodFacs] at hdvd
    rcases hqp.dvd_mul.mp hdvd with hleft | hright
    · have hq0p : q0.Prime := prime_of_checkCert c0 q0 hfs.1.1.2
      have hqq0 : q ∣ q0 := hqp.dvd_of_dvd_pow hleft
      rcases hq0p.eq_one_or_self_of_dvd q hqq0 with h1 | rfl
      · exact absurd h1 hqp.ne_one
      · have hdiv_lt : (p - 1) / q < 2 ^ 42 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        rw [← powMod_eq hdiv_lt hp0]
        exact hfs.1.2
    · exact checkFacs_spec tl p g q hp0 hplt hqp hfs.2 hright
termination_by sizeOf fs
end

private def goodCerts : List (ℕ × PCert) := [
  (313, .pratt 3 [(2, 4, .small), (1669, 1, .small), (359419, 1, .pratt 2 [(2, 1, .small), (3, 1, .small), (37, 1, .small), (1619, 1, .small)])]),
  (317, .pratt 5 [(2, 5, .small), (19, 1, .small), (16608617, 1, .pratt 3 [(2, 3, .small), (2076077, 1, .pratt 2 [(2, 2, .small), (41, 1, .small), (12659, 1, .pratt 2 [(2, 1, .small), (6329, 1, .small)])])])]),
  (359, .pratt 3 [(2, 4, .small), (1038144511, 1, .pratt 15 [(2, 1, .small), (3, 2, .small), (5, 1, .small), (13, 1, .small), (179, 1, .small), (4957, 1, .small)])]),
  (367, .pratt 3 [(2, 4, .small), (19, 1, .small), (83, 1, .small), (718973, 1, .pratt 2 [(2, 2, .small), (179743, 1, .pratt 3 [(2, 1, .small), (3, 1, .small), (29, 1, .small), (1033, 1, .small)])])]),
  (379, .pratt 3 [(2, 7, .small), (113, 1, .small), (1426489, 1, .pratt 29 [(2, 3, .small), (3, 1, .small), (7, 2, .small), (1213, 1, .small)])]),
  (383, .pratt 3 [(2, 4, .small), (1344853921, 1, .pratt 13 [(2, 5, .small), (3, 1, .small), (5, 1, .small), (191, 1, .small), (14669, 1, .pratt 2 [(2, 2, .small), (19, 1, .small), (193, 1, .small)])])]),
  (389, .pratt 3 [(2, 7, .small), (47, 1, .small), (3806191, 1, .pratt 17 [(2, 1, .small), (3, 4, .small), (5, 1, .small), (37, 1, .small), (127, 1, .small)])]),
  (439, .pratt 3 [(2, 4, .small), (2089, 1, .small), (1111219, 1, .pratt 3 [(2, 1, .small), (3, 1, .small), (167, 1, .small), (1109, 1, .small)])]),
  (449, .pratt 3 [(2, 4, .small), (2897, 1, .small), (876833, 1, .pratt 3 [(2, 5, .small), (11, 1, .small), (47, 1, .small), (53, 1, .small)])])
]

private def checkRow (row : ℕ × PCert) : Bool :=
  300 < row.1 && row.1 ≤ 600 && isPrimeB row.1 && row.1 % 2 == 1 && checkCert (row.1 ^ 4 + 16) row.2

private lemma checkAll_ok : goodCerts.all checkRow = true := by decide +kernel

private lemma card_ge_nine :
    9 ≤ ((Finset.Ioc 300 600).filter fun p =>
      p.Prime ∧ p % 2 = 1 ∧
      ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
        (p ^ 2 - a) ^ 2 + 16 ≤ 16 * 1 * a).card := by
  let S : Finset ℕ := (goodCerts.map Prod.fst).toFinset
  have hcard : S.card = 9 := by decide
  rw [← hcard]
  apply Finset.card_le_card
  intro p hp
  simp only [S, List.mem_toFinset, List.mem_map] at hp
  rcases hp with ⟨⟨p', c⟩, hmem, rfl⟩
  have hok : checkRow (p', c) = true := List.all_eq_true.mp checkAll_ok _ hmem
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, isPrimeB_iff] at hok
  rcases hok with ⟨⟨⟨⟨hlo, hhi⟩, hpr⟩, hodd⟩, hc⟩
  have hq : (p' ^ 4 + 16).Prime := prime_of_checkCert c (p' ^ 4 + 16) hc
  rw [Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨hlo, hhi⟩, hpr, hodd, ?_⟩
  intro a ha ha1 ha2
  have hdvd : a ∣ p' ^ 4 + 16 := Nat.dvd_of_mem_divisors ha
  rcases hq.eq_one_or_self_of_dvd a hdvd with rfl | rfl
  · omega
  · dsimp only at ha2
    have hlt : p' ^ 2 < p' ^ 4 + 16 := by nlinarith
    omega

private lemma witness_300 :
    4 * (((1 : ℕ) : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) (2 * 1 + 1).sqrt, (1 : ℝ) / (j : ℝ)) ^ 2 +
      (((2 * 1 + 1).sqrt : ℕ) : ℝ) ^ 2) <
    ((((Finset.Ioc 300 (2 * 300)).filter fun p =>
      p.Prime ∧ p % 2 = 1 ∧
      ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
        (p ^ 2 - a) ^ 2 + 16 ≤ 16 * 1 * a).card : ℕ) : ℝ) := by
  have hsqrt : (2 * 1 + 1).sqrt = 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))
    · exact Nat.le_sqrt.mpr (by norm_num)
  rw [hsqrt]
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (j : ℝ) = 1 := by simp
  rw [hsum]
  have h9 : (9 : ℝ) ≤ ((((Finset.Ioc 300 (2 * 300)).filter fun p =>
      p.Prime ∧ p % 2 = 1 ∧
      ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
        (p ^ 2 - a) ^ 2 + 16 ≤ 16 * 1 * a).card : ℕ) : ℝ) := by
    exact_mod_cast card_ge_nine
  have h8 : 4 * (((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) = 8 := by norm_num
  linarith

theorem OMA.solution : OMA.R_oeis_a158361_R2_H2_R1_H1_R1.H2 := by
  intro N _ hN
  exact ⟨300, 1, by omega, by omega, by omega, witness_300⟩
