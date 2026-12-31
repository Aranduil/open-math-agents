import OMAReductions.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1_H1_R1
import Mathlib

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

private def powMod (b e m : ℕ) : ℕ := powModAux 300 (b % m) e m 1

private lemma powMod_eq {b e m : ℕ} (he : e < 2 ^ 300) (_hm : 0 < m) :
    powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_eq 300 (b % m) e m 1 he, one_mul, ← Nat.pow_mod]

private lemma lucas_prime {p g : ℕ} (hp : 3 ≤ p) (hg1 : g ^ (p - 1) % p = 1)
    (hqs : ∀ q : ℕ, q.Prime → q ∣ p - 1 → g ^ ((p - 1) / q) % p ≠ 1) : p.Prime := by
  have h1lt : 1 < p := by omega
  have hcast : ∀ k : ℕ, ((g : ZMod p) ^ k = 1) ↔ g ^ k % p = 1 := by
    intro k
    rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp,
      ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h1lt]
  exact lucas_primality p (g : ZMod p) ((hcast (p - 1)).mpr hg1)
    (fun q hqp hqd => mt (hcast _).mp (hqs q hqp hqd))

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: tl => q ^ e * prodPow tl

private def checkFacs (p a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, _) :: tl => isPrimeB q && powMod a ((p - 1) / q) p != 1 && checkFacs p a tl

private lemma checkFacs_spec : ∀ (fs : List (ℕ × ℕ)) (p a q : ℕ),
    0 < p → p < 2 ^ 300 → q.Prime →
    checkFacs p a fs = true → q ∣ prodPow fs →
    a ^ ((p - 1) / q) % p ≠ 1
  | [], _, _, q, _, _, hqp, _, hdvd => by
    simp only [prodPow] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one hdvd) hqp.ne_one
  | (q0, e0) :: tl, p, a, q, hp0, hplt, hqp, hfs, hdvd => by
    simp only [checkFacs, Bool.and_eq_true, isPrimeB_iff, bne_iff_ne, ne_eq] at hfs
    simp only [prodPow] at hdvd
    rcases hqp.dvd_mul.mp hdvd with hleft | hright
    · have hqq0 : q ∣ q0 := hqp.dvd_of_dvd_pow hleft
      rcases hfs.1.1.eq_one_or_self_of_dvd q hqq0 with h1 | rfl
      · exact absurd h1 hqp.ne_one
      · have hdiv_lt : (p - 1) / q < 2 ^ 300 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (Nat.sub_lt hp0 zero_lt_one) hplt)
        rw [← powMod_eq hdiv_lt hp0]
        exact hfs.1.2
    · exact checkFacs_spec tl p a q hp0 hplt hqp hfs.2 hright

private def checkEntry (row : ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let (k, n, a, facs) := row
  let p := k * 2 ^ n + 1
  1 ≤ k && k < 512 && 1 ≤ n && n ≤ 285 &&
  prodPow facs == k &&
  powMod a (p - 1) p == 1 &&
  powMod a ((p - 1) / 2) p != 1 &&
  checkFacs p a facs

private lemma prime_of_checkEntry {k n a : ℕ} {facs : List (ℕ × ℕ)}
    (h : checkEntry (k, n, a, facs) = true) : (k * 2 ^ n + 1).Prime := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hk1, hklt⟩, hn1⟩, hnle⟩, hprod⟩, hpow1⟩, hpow2⟩, hfacs⟩
  set p := k * 2 ^ n + 1
  have hplt : p < 2 ^ 300 := by
    have h2n : 2 ^ n ≤ 2 ^ 285 := Nat.pow_le_pow_right (by decide) hnle
    have hk511 : k ≤ 511 := by omega
    have h1 : k * 2 ^ n + 1 ≤ 511 * 2 ^ 285 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul hk511 h2n) 1
    have h1lt : 1 < 2 ^ 285 := Nat.one_lt_pow (by decide) (by decide)
    have h2 : 511 * 2 ^ 285 + 1 < 512 * 2 ^ 285 := by
      rw [show 512 * 2 ^ 285 = 511 * 2 ^ 285 + 2 ^ 285 by rw [← Nat.succ_mul]]
      exact Nat.add_lt_add_left h1lt _
    have h3 : 512 * 2 ^ 285 ≤ 2 ^ 300 := by
      rw [show (512 : ℕ) = 2 ^ 9 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
    exact Nat.add_le_add_right (le_trans (by decide : 2 ≤ 1 * 2) (Nat.mul_le_mul hk1 h2)) 1
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp3
  have hsub : p - 1 = k * 2 ^ n := Nat.add_sub_cancel _ 1
  have hsub_lt : p - 1 < 2 ^ 300 := lt_trans (Nat.sub_lt hp0 zero_lt_one) hplt
  rw [powMod_eq hsub_lt hp0] at hpow1
  apply lucas_prime hp3 hpow1
  intro q hqp hqdvd
  rw [hsub] at hqdvd
  rcases hqp.dvd_mul.mp hqdvd with hqk | hq2n
  · rw [← hprod] at hqk
    exact checkFacs_spec facs p a q hp0 hplt hqp hfacs hqk
  · have hq2 : q ∣ 2 := hqp.dvd_of_dvd_pow hq2n
    rcases (Nat.prime_two).eq_one_or_self_of_dvd q hq2 with h1 | rfl
    · exact absurd h1 hqp.ne_one
    · have hdiv_lt : (p - 1) / 2 < 2 ^ 300 := lt_of_le_of_lt (Nat.div_le_self _ _) hsub_lt
      rw [← powMod_eq hdiv_lt hp0]
      exact hpow2

private def certTable : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (151, 4, 3, [(151, 1)]),
  (153, 1, 5, [(3, 2), (17, 1)]),
  (155, 1, 17, [(5, 1), (31, 1)]),
  (157, 8, 3, [(157, 1)]),
  (159, 6, 7, [(3, 1), (53, 1)]),
  (161, 3, 6, [(7, 1), (23, 1)]),
  (163, 2, 2, [(163, 1)]),
  (165, 1, 3, [(3, 1), (5, 1), (11, 1)]),
  (167, 7, 3, [(167, 1)]),
  (169, 2, 2, [(13, 2)]),
  (171, 8, 5, [(3, 2), (19, 1)]),
  (173, 1, 2, [(173, 1)]),
  (175, 2, 2, [(5, 2), (7, 1)]),
  (177, 2, 2, [(3, 1), (59, 1)]),
  (179, 1, 7, [(179, 1)]),
  (181, 4, 3, [(181, 1)]),
  (183, 1, 6, [(3, 1), (61, 1)]),
  (185, 3, 3, [(5, 1), (37, 1)]),
  (187, 6, 3, [(11, 1), (17, 1)]),
  (189, 1, 2, [(3, 3), (7, 1)]),
  (191, 1, 5, [(191, 1)]),
  (193, 2, 2, [(193, 1)]),
  (195, 4, 7, [(3, 1), (5, 1), (13, 1)]),
  (197, 15, 3, [(197, 1)]),
  (199, 2, 2, [(199, 1)]),
  (201, 3, 7, [(3, 1), (67, 1)]),
  (203, 13, 3, [(7, 1), (29, 1)]),
  (205, 2, 2, [(5, 1), (41, 1)]),
  (207, 2, 2, [(3, 2), (23, 1)]),
  (209, 1, 2, [(11, 1), (19, 1)]),
  (211, 20, 3, [(211, 1)]),
  (213, 2, 2, [(3, 1), (71, 1)]),
  (215, 1, 7, [(5, 1), (43, 1)]),
  (217, 66, 3, [(7, 1), (31, 1)]),
  (219, 1, 15, [(3, 1), (73, 1)]),
  (221, 1, 2, [(13, 1), (17, 1)]),
  (223, 8, 3, [(223, 1)]),
  (225, 3, 11, [(3, 2), (5, 2)]),
  (227, 11, 3, [(227, 1)]),
  (229, 6, 3, [(229, 1)]),
  (231, 1, 3, [(3, 1), (7, 1), (11, 1)]),
  (233, 1, 2, [(233, 1)]),
  (235, 2, 2, [(5, 1), (47, 1)]),
  (237, 4, 5, [(3, 1), (79, 1)]),
  (239, 1, 13, [(239, 1)]),
  (241, 36, 3, [(241, 1)]),
  (243, 1, 3, [(3, 5)]),
  (245, 1, 2, [(5, 1), (7, 2)]),
  (247, 6, 3, [(13, 1), (19, 1)]),
  (249, 1, 7, [(3, 1), (83, 1)]),
  (251, 1, 5, [(251, 1)]),
  (253, 2, 3, [(11, 1), (23, 1)]),
  (255, 2, 10, [(3, 1), (5, 1), (17, 1)]),
  (257, 279, 3, [(257, 1)]),
  (259, 38, 3, [(7, 1), (37, 1)]),
  (261, 1, 2, [(3, 2), (29, 1)]),
  (263, 29, 3, [(263, 1)]),
  (265, 2, 2, [(5, 1), (53, 1)]),
  (267, 2, 6, [(3, 1), (89, 1)]),
  (269, 3, 3, [(269, 1)]),
  (271, 4, 3, [(271, 1)]),
  (273, 1, 2, [(3, 1), (7, 1), (13, 1)]),
  (275, 7, 3, [(5, 2), (11, 1)]),
  (277, 2, 2, [(277, 1)]),
  (279, 2, 2, [(3, 2), (31, 1)]),
  (281, 1, 2, [(281, 1)]),
  (283, 30, 3, [(283, 1)]),
  (285, 1, 3, [(3, 1), (5, 1), (19, 1)]),
  (287, 3, 5, [(7, 1), (41, 1)]),
  (289, 10, 3, [(17, 2)]),
  (291, 4, 15, [(3, 1), (97, 1)]),
  (293, 1, 2, [(293, 1)]),
  (295, 2, 7, [(5, 1), (59, 1)]),
  (297, 3, 5, [(3, 3), (11, 1)]),
  (299, 1, 7, [(13, 1), (23, 1)])
]

private lemma table_ok : certTable.all checkEntry = true := by decide +kernel

private def hasKey (k : ℕ) : Bool := certTable.any (fun r => r.1 == k)

private lemma cover_ok :
    (List.range 301).all (fun k => !(decide (150 < k ∧ k ≤ 300) && k % 2 == 1) || hasKey k) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1_H1_R1.H2 := by
  intro k hlo hk hS _ _
  have hodd : k % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · exfalso; exact hS.1 (Nat.dvd_of_mod_eq_zero h0)
    · exact h1
  have hmem : k ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hcov := List.all_eq_true.mp cover_ok k hmem
  have hkey : hasKey k = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at hcov
    rcases hcov with (h | h) | hkey
    · omega
    · omega
    · exact hkey
  unfold hasKey at hkey
  rcases List.any_eq_true.mp hkey with ⟨⟨k', n, a, facs⟩, hrow, hk'⟩
  simp only [beq_iff_eq] at hk'
  subst hk'
  have hok : checkEntry (k', n, a, facs) = true := List.all_eq_true.mp table_ok _ hrow
  have hpr : (k' * 2 ^ n + 1).Prime := prime_of_checkEntry hok
  exact absurd hpr (hS.2 n).2
