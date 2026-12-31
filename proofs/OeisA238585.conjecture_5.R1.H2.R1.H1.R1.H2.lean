import OMAReductions.R_OeisA238585_conjecture_5_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

namespace OeisA238585_H2_Helpers

private def primes337 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337]

private def W337 : ℕ := 2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186453790

private lemma hW337_eq : W337 = primes337.prod := rfl

private lemma hprimes337_prime : ∀ p ∈ primes337, p.Prime := by
  intro p hp
  simp only [primes337, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma comp_ico_0 : ∀ k ∈ Finset.Ico 0 70,
    k ∈ primes337 ∨ k < 2 ∨ ∃ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), d < k ∧ k % d = 0 := by decide

private lemma comp_ico_1 : ∀ k ∈ Finset.Ico 70 140,
    k ∈ primes337 ∨ k < 2 ∨ ∃ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), d < k ∧ k % d = 0 := by decide

private lemma comp_ico_2 : ∀ k ∈ Finset.Ico 140 210,
    k ∈ primes337 ∨ k < 2 ∨ ∃ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), d < k ∧ k % d = 0 := by decide

private lemma comp_ico_3 : ∀ k ∈ Finset.Ico 210 280,
    k ∈ primes337 ∨ k < 2 ∨ ∃ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), d < k ∧ k % d = 0 := by decide

private lemma comp_ico_4 : ∀ k ∈ Finset.Ico 280 347,
    k ∈ primes337 ∨ k < 2 ∨ ∃ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), d < k ∧ k % d = 0 := by decide

private lemma comp_le_347 : ∀ k : ℕ, k < 347 →
    k ∈ primes337 ∨ k < 2 ∨ ∃ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), d < k ∧ k % d = 0 := by
  intro k hk
  by_cases h0 : k < 70
  · exact comp_ico_0 k (Finset.mem_Ico.mpr ⟨Nat.zero_le _, h0⟩)
  · by_cases h1 : k < 140
    · exact comp_ico_1 k (Finset.mem_Ico.mpr ⟨by omega, h1⟩)
    · by_cases h2 : k < 210
      · exact comp_ico_2 k (Finset.mem_Ico.mpr ⟨by omega, h2⟩)
      · by_cases h3 : k < 280
        · exact comp_ico_3 k (Finset.mem_Ico.mpr ⟨by omega, h3⟩)
        · exact comp_ico_4 k (Finset.mem_Ico.mpr ⟨by omega, hk⟩)

private lemma not_prime_of_mod_zero {k : ℕ}
    (h : k < 2 ∨ ∃ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), d < k ∧ k % d = 0) :
    ¬ k.Prime := by
  rcases h with hk | ⟨d, hd, hdk, hmod⟩
  · intro hp; have := hp.two_le; omega
  · have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    intro hp
    have hdvd := Nat.dvd_of_mod_eq_zero hmod
    have := (Nat.dvd_prime hp).mp hdvd
    omega

private lemma hprimes337_mem : ∀ p : ℕ, p.Prime → p ≤ 337 → p ∈ primes337 := by
  intro p hp hle
  rcases comp_le_347 p (by omega) with h | h
  · exact h
  · exact absurd hp (not_prime_of_mod_zero h)

private lemma no_prime_between : ∀ p : ℕ, 337 < p → p < 347 → ¬ p.Prime := by
  intro p hp1 hp2
  rcases comp_le_347 p hp2 with h | h
  · have : ∀ q ∈ primes337, q ≤ 337 := by decide
    have := this p h
    omega
  · exact not_prime_of_mod_zero h

private lemma prime_iff_coprime_W337 (m : ℕ) (hm1 : 338 ≤ m) (hm2 : m < 120409) :
    m.Prime ↔ Nat.Coprime m W337 := by
  rw [hW337_eq]
  constructor
  · intro hm
    rw [Nat.coprime_list_prod_right_iff]
    intro p hp
    have hpp := hprimes337_prime p hp
    have hlt : p < m := by
      have : p ≤ 337 := by
        by_contra h
        have : ∀ q ∈ primes337, q ≤ 337 := by decide
        exact h (this p hp)
      omega
    exact hm.coprime_iff_not_dvd.mpr fun hdv => by
      have := Nat.le_of_dvd hpp.pos hdv
      omega
  · intro hcop
    by_contra hnp
    have hm2' : 2 ≤ m := by omega
    let p := m.minFac
    have hpp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    have hpsq : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hplt : p < 347 := by
      by_contra hge
      have h1 : 347 ≤ p := by omega
      have h2 : 347 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h1 2
      omega
    have hple : p ≤ 337 := by
      by_contra hgt
      exact no_prime_between p (by omega) hplt hpp
    have hpmem : p ∈ primes337 := hprimes337_mem p hpp hple
    have hpW : p ∣ primes337.prod := List.dvd_prod hpmem
    exact hpp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpdvd hpW)

private def fastIsPrime (m : ℕ) : Bool :=
  if m < 338 then m ∈ primes337
  else m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0 &&
       m % 11 != 0 && m % 13 != 0 && (Nat.gcd m W337 == 1)

private lemma fastIsPrime_eq_decide (m : ℕ) (hm : m < 120409) :
    fastIsPrime m = decide m.Prime := by
  by_cases h : m < 338
  · simp only [fastIsPrime, if_pos h]
    by_cases hm : m ∈ primes337
    · have hp := hprimes337_prime m hm
      simp [hm, hp]
    · have hnp : ¬ m.Prime := fun hp => hm (hprimes337_mem m hp (by omega))
      simp [hm, hnp]
  · simp only [fastIsPrime, if_neg h]
    have hc := prime_iff_coprime_W337 m (by omega) hm
    by_cases hg : Nat.gcd m W337 = 1
    · have hmP : m.Prime := hc.mpr hg
      have hnd : m % 2 ≠ 0 ∧ m % 3 ≠ 0 ∧ m % 5 ≠ 0 ∧ m % 7 ≠ 0 ∧ m % 11 ≠ 0 ∧ m % 13 ≠ 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hz <;>
          have hdvd := Nat.dvd_of_mod_eq_zero hz <;>
          have := (Nat.dvd_prime hmP).mp hdvd <;> omega
      have hm2 : m % 2 = 1 := by omega
      simp [hg, hmP, hnd, hm2]
    · have hmNP : ¬ m.Prime := fun hmP => hg (hc.mp hmP)
      simp [hg, hmNP]

private def countPow (a : ℕ) : ℕ → ℕ
  | 0 => if fastIsPrime a then 1 else 0
  | t + 1 => countPow a t + countPow (a + 2 ^ t) t

private lemma count_add_pow (a t : ℕ) (ht : a + 2 ^ t ≤ 120409) :
    Nat.count Nat.Prime (a + 2 ^ t) = Nat.count Nat.Prime a + countPow a t := by
  induction t generalizing a with
  | zero =>
    rw [pow_zero, Nat.count_succ, countPow, fastIsPrime_eq_decide a (by omega)]
    by_cases h : a.Prime <;> (simp [h]; try omega)
  | succ t ih =>
    rw [pow_succ'] at ht
    rw [pow_succ', show a + 2 * 2 ^ t = (a + 2 ^ t) + 2 ^ t by omega]
    rw [ih (a + 2 ^ t) (by omega), ih a (by omega), countPow]
    omega
private def countRange (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countRange a k + if fastIsPrime (a + k) then 1 else 0

private lemma count_add_eq (a k : ℕ) (hk : a + k ≤ 120409) :
    Nat.count Nat.Prime (a + k) = Nat.count Nat.Prime a + countRange a k := by
  induction k with
  | zero => simp [countRange]
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, Nat.count_succ, countRange, ih (by omega)]
    rw [fastIsPrime_eq_decide (a + k) (by omega)]
    by_cases h : (a + k).Prime <;> (simp [h]; try omega)

private theorem chunk_0 : countPow 0 10 = 172 := by decide
private theorem chunk_1 : countPow 1024 10 = 137 := by decide
private theorem chunk_2 : countPow 2048 10 = 130 := by decide
private theorem chunk_3 : countPow 3072 10 = 125 := by decide
private theorem chunk_4 : countPow 4096 10 = 121 := by decide
private theorem chunk_5 : countPow 5120 10 = 116 := by decide
private theorem chunk_6 : countPow 6144 10 = 115 := by decide
private theorem chunk_7 : countPow 7168 10 = 112 := by decide
private theorem chunk_8 : countPow 8192 10 = 114 := by decide
private theorem chunk_9 : countPow 9216 10 = 112 := by decide
private theorem chunk_10 : countPow 10240 10 = 108 := by decide
private theorem chunk_11 : countPow 11264 10 = 107 := by decide
private theorem chunk_12 : countPow 12288 10 = 111 := by decide
private theorem chunk_13 : countPow 13312 10 = 101 := by decide
private theorem chunk_14 : countPow 14336 10 = 113 := by decide
private theorem chunk_15 : countPow 15360 10 = 106 := by decide
private theorem chunk_16 : countPow 16384 10 = 102 := by decide
private theorem chunk_17 : countPow 17408 10 = 108 := by decide
private theorem chunk_18 : countPow 18432 10 = 95 := by decide
private theorem chunk_19 : countPow 19456 10 = 107 := by decide
private theorem chunk_20 : countPow 20480 10 = 101 := by decide
private theorem chunk_21 : countPow 21504 10 = 104 := by decide
private theorem chunk_22 : countPow 22528 10 = 101 := by decide
private theorem chunk_23 : countPow 23552 10 = 107 := by decide
private theorem chunk_24 : countPow 24576 10 = 93 := by decide
private theorem chunk_25 : countPow 25600 10 = 100 := by decide
private theorem chunk_26 : countPow 26624 10 = 98 := by decide
private theorem chunk_27 : countPow 27648 10 = 108 := by decide
private theorem chunk_28 : countPow 28672 10 = 97 := by decide
private theorem chunk_29 : countPow 29696 10 = 93 := by decide
private theorem chunk_30 : countPow 30720 10 = 100 := by decide
private theorem chunk_31 : countPow 31744 10 = 98 := by decide
private theorem chunk_32 : countPow 32768 10 = 107 := by decide
private theorem chunk_33 : countPow 33792 10 = 97 := by decide
private theorem chunk_34 : countPow 34816 10 = 92 := by decide
private theorem chunk_35 : countPow 35840 10 = 100 := by decide
private theorem chunk_36 : countPow 36864 10 = 98 := by decide
private theorem chunk_37 : countPow 37888 10 = 92 := by decide
private theorem chunk_38 : countPow 38912 10 = 99 := by decide
private theorem chunk_39 : countPow 39936 10 = 91 := by decide
private theorem chunk_40 : countPow 40960 10 = 103 := by decide
private theorem chunk_41 : countPow 41984 10 = 104 := by decide
private theorem chunk_42 : countPow 43008 10 = 88 := by decide
private theorem chunk_43 : countPow 44032 10 = 95 := by decide
private theorem chunk_44 : countPow 45056 10 = 89 := by decide
private theorem chunk_45 : countPow 46080 10 = 91 := by decide
private theorem chunk_46 : countPow 47104 10 = 98 := by decide
private theorem chunk_47 : countPow 48128 10 = 95 := by decide
private theorem chunk_48 : countPow 49152 10 = 101 := by decide
private theorem chunk_49 : countPow 50176 10 = 87 := by decide
private theorem chunk_50 : countPow 51200 10 = 100 := by decide
private theorem chunk_51 : countPow 52224 10 = 93 := by decide
private theorem chunk_52 : countPow 53248 10 = 88 := by decide
private theorem chunk_53 : countPow 54272 10 = 96 := by decide
private theorem chunk_54 : countPow 55296 10 = 95 := by decide
private theorem chunk_55 : countPow 56320 10 = 103 := by decide
private theorem chunk_56 : countPow 57344 10 = 94 := by decide
private theorem chunk_57 : countPow 58368 10 = 95 := by decide
private theorem chunk_58 : countPow 59392 10 = 91 := by decide
private theorem chunk_59 : countPow 60416 10 = 85 := by decide
private theorem chunk_60 : countPow 61440 10 = 91 := by decide
private theorem chunk_61 : countPow 62464 10 = 93 := by decide
private theorem chunk_62 : countPow 63488 10 = 90 := by decide
private theorem chunk_63 : countPow 64512 10 = 89 := by decide
private theorem chunk_64 : countPow 65536 10 = 94 := by decide
private theorem chunk_65 : countPow 66560 10 = 98 := by decide
private theorem chunk_66 : countPow 67584 10 = 86 := by decide
private theorem chunk_67 : countPow 68608 10 = 86 := by decide
private theorem chunk_68 : countPow 69632 10 = 93 := by decide
private theorem chunk_69 : countPow 70656 10 = 96 := by decide
private theorem chunk_70 : countPow 71680 10 = 95 := by decide
private theorem chunk_71 : countPow 72704 10 = 91 := by decide
private theorem chunk_72 : countPow 73728 10 = 90 := by decide
private theorem chunk_73 : countPow 74752 10 = 94 := by decide
private theorem chunk_74 : countPow 75776 10 = 85 := by decide
private theorem chunk_75 : countPow 76800 10 = 99 := by decide
private theorem chunk_76 : countPow 77824 10 = 84 := by decide
private theorem chunk_77 : countPow 78848 10 = 91 := by decide
private theorem chunk_78 : countPow 79872 10 = 91 := by decide
private theorem chunk_79 : countPow 80896 10 = 94 := by decide
private theorem chunk_80 : countPow 81920 10 = 94 := by decide
private theorem chunk_81 : countPow 82944 10 = 84 := by decide
private theorem chunk_82 : countPow 83968 10 = 90 := by decide
private theorem chunk_83 : countPow 84992 10 = 86 := by decide
private theorem chunk_84 : countPow 86016 10 = 90 := by decide
private theorem chunk_85 : countPow 87040 10 = 95 := by decide
private theorem chunk_86 : countPow 88064 10 = 82 := by decide
private theorem chunk_87 : countPow 89088 10 = 97 := by decide
private theorem chunk_88 : countPow 90112 10 = 85 := by decide
private theorem chunk_89 : countPow 91136 10 = 87 := by decide
private theorem chunk_90 : countPow 92160 10 = 101 := by decide
private theorem chunk_91 : countPow 93184 10 = 87 := by decide
private theorem chunk_92 : countPow 94208 10 = 93 := by decide
private theorem chunk_93 : countPow 95232 10 = 91 := by decide
private theorem chunk_94 : countPow 96256 10 = 86 := by decide
private theorem chunk_95 : countPow 97280 10 = 82 := by decide
private theorem chunk_96 : countPow 98304 10 = 94 := by decide
private theorem chunk_97 : countPow 99328 10 = 85 := by decide
private theorem chunk_98 : countPow 100352 10 = 90 := by decide
private theorem chunk_99 : countPow 101376 10 = 97 := by decide
private theorem chunk_100 : countPow 102400 10 = 81 := by decide
private theorem chunk_101 : countPow 103424 10 = 85 := by decide
private theorem chunk_102 : countPow 104448 10 = 91 := by decide
private theorem chunk_103 : countPow 105472 10 = 89 := by decide
private theorem chunk_104 : countPow 106496 10 = 85 := by decide
private theorem chunk_105 : countPow 107520 10 = 88 := by decide
private theorem chunk_106 : countPow 108544 10 = 92 := by decide
private theorem chunk_107 : countPow 109568 10 = 83 := by decide
private theorem chunk_108 : countPow 110592 10 = 86 := by decide
private theorem chunk_109 : countPow 111616 10 = 89 := by decide
private theorem chunk_110 : countPow 112640 10 = 87 := by decide
private theorem chunk_111 : countPow 113664 10 = 85 := by decide
private theorem chunk_112 : countPow 114688 10 = 84 := by decide
private theorem chunk_113 : countPow 115712 10 = 91 := by decide

private theorem cum_0 : Nat.count Nat.Prime 1024 = 172 := by
  rw [show (1024 : ℕ) = 0 + 2 ^ 10 by rfl, count_add_pow 0 10 (by omega), chunk_0]; simp
private theorem cum_1 : Nat.count Nat.Prime 2048 = 309 := by
  rw [show (2048 : ℕ) = 1024 + 2 ^ 10 by rfl, count_add_pow 1024 10 (by omega), cum_0, chunk_1]
private theorem cum_2 : Nat.count Nat.Prime 3072 = 439 := by
  rw [show (3072 : ℕ) = 2048 + 2 ^ 10 by rfl, count_add_pow 2048 10 (by omega), cum_1, chunk_2]
private theorem cum_3 : Nat.count Nat.Prime 4096 = 564 := by
  rw [show (4096 : ℕ) = 3072 + 2 ^ 10 by rfl, count_add_pow 3072 10 (by omega), cum_2, chunk_3]
private theorem cum_4 : Nat.count Nat.Prime 5120 = 685 := by
  rw [show (5120 : ℕ) = 4096 + 2 ^ 10 by rfl, count_add_pow 4096 10 (by omega), cum_3, chunk_4]
private theorem cum_5 : Nat.count Nat.Prime 6144 = 801 := by
  rw [show (6144 : ℕ) = 5120 + 2 ^ 10 by rfl, count_add_pow 5120 10 (by omega), cum_4, chunk_5]
private theorem cum_6 : Nat.count Nat.Prime 7168 = 916 := by
  rw [show (7168 : ℕ) = 6144 + 2 ^ 10 by rfl, count_add_pow 6144 10 (by omega), cum_5, chunk_6]
private theorem cum_7 : Nat.count Nat.Prime 8192 = 1028 := by
  rw [show (8192 : ℕ) = 7168 + 2 ^ 10 by rfl, count_add_pow 7168 10 (by omega), cum_6, chunk_7]
private theorem cum_8 : Nat.count Nat.Prime 9216 = 1142 := by
  rw [show (9216 : ℕ) = 8192 + 2 ^ 10 by rfl, count_add_pow 8192 10 (by omega), cum_7, chunk_8]
private theorem cum_9 : Nat.count Nat.Prime 10240 = 1254 := by
  rw [show (10240 : ℕ) = 9216 + 2 ^ 10 by rfl, count_add_pow 9216 10 (by omega), cum_8, chunk_9]
private theorem cum_10 : Nat.count Nat.Prime 11264 = 1362 := by
  rw [show (11264 : ℕ) = 10240 + 2 ^ 10 by rfl, count_add_pow 10240 10 (by omega), cum_9, chunk_10]
private theorem cum_11 : Nat.count Nat.Prime 12288 = 1469 := by
  rw [show (12288 : ℕ) = 11264 + 2 ^ 10 by rfl, count_add_pow 11264 10 (by omega), cum_10, chunk_11]
private theorem cum_12 : Nat.count Nat.Prime 13312 = 1580 := by
  rw [show (13312 : ℕ) = 12288 + 2 ^ 10 by rfl, count_add_pow 12288 10 (by omega), cum_11, chunk_12]
private theorem cum_13 : Nat.count Nat.Prime 14336 = 1681 := by
  rw [show (14336 : ℕ) = 13312 + 2 ^ 10 by rfl, count_add_pow 13312 10 (by omega), cum_12, chunk_13]
private theorem cum_14 : Nat.count Nat.Prime 15360 = 1794 := by
  rw [show (15360 : ℕ) = 14336 + 2 ^ 10 by rfl, count_add_pow 14336 10 (by omega), cum_13, chunk_14]
private theorem cum_15 : Nat.count Nat.Prime 16384 = 1900 := by
  rw [show (16384 : ℕ) = 15360 + 2 ^ 10 by rfl, count_add_pow 15360 10 (by omega), cum_14, chunk_15]
private theorem cum_16 : Nat.count Nat.Prime 17408 = 2002 := by
  rw [show (17408 : ℕ) = 16384 + 2 ^ 10 by rfl, count_add_pow 16384 10 (by omega), cum_15, chunk_16]
private theorem cum_17 : Nat.count Nat.Prime 18432 = 2110 := by
  rw [show (18432 : ℕ) = 17408 + 2 ^ 10 by rfl, count_add_pow 17408 10 (by omega), cum_16, chunk_17]
private theorem cum_18 : Nat.count Nat.Prime 19456 = 2205 := by
  rw [show (19456 : ℕ) = 18432 + 2 ^ 10 by rfl, count_add_pow 18432 10 (by omega), cum_17, chunk_18]
private theorem cum_19 : Nat.count Nat.Prime 20480 = 2312 := by
  rw [show (20480 : ℕ) = 19456 + 2 ^ 10 by rfl, count_add_pow 19456 10 (by omega), cum_18, chunk_19]
private theorem cum_20 : Nat.count Nat.Prime 21504 = 2413 := by
  rw [show (21504 : ℕ) = 20480 + 2 ^ 10 by rfl, count_add_pow 20480 10 (by omega), cum_19, chunk_20]
private theorem cum_21 : Nat.count Nat.Prime 22528 = 2517 := by
  rw [show (22528 : ℕ) = 21504 + 2 ^ 10 by rfl, count_add_pow 21504 10 (by omega), cum_20, chunk_21]
private theorem cum_22 : Nat.count Nat.Prime 23552 = 2618 := by
  rw [show (23552 : ℕ) = 22528 + 2 ^ 10 by rfl, count_add_pow 22528 10 (by omega), cum_21, chunk_22]
private theorem cum_23 : Nat.count Nat.Prime 24576 = 2725 := by
  rw [show (24576 : ℕ) = 23552 + 2 ^ 10 by rfl, count_add_pow 23552 10 (by omega), cum_22, chunk_23]
private theorem cum_24 : Nat.count Nat.Prime 25600 = 2818 := by
  rw [show (25600 : ℕ) = 24576 + 2 ^ 10 by rfl, count_add_pow 24576 10 (by omega), cum_23, chunk_24]
private theorem cum_25 : Nat.count Nat.Prime 26624 = 2918 := by
  rw [show (26624 : ℕ) = 25600 + 2 ^ 10 by rfl, count_add_pow 25600 10 (by omega), cum_24, chunk_25]
private theorem cum_26 : Nat.count Nat.Prime 27648 = 3016 := by
  rw [show (27648 : ℕ) = 26624 + 2 ^ 10 by rfl, count_add_pow 26624 10 (by omega), cum_25, chunk_26]
private theorem cum_27 : Nat.count Nat.Prime 28672 = 3124 := by
  rw [show (28672 : ℕ) = 27648 + 2 ^ 10 by rfl, count_add_pow 27648 10 (by omega), cum_26, chunk_27]
private theorem cum_28 : Nat.count Nat.Prime 29696 = 3221 := by
  rw [show (29696 : ℕ) = 28672 + 2 ^ 10 by rfl, count_add_pow 28672 10 (by omega), cum_27, chunk_28]
private theorem cum_29 : Nat.count Nat.Prime 30720 = 3314 := by
  rw [show (30720 : ℕ) = 29696 + 2 ^ 10 by rfl, count_add_pow 29696 10 (by omega), cum_28, chunk_29]
private theorem cum_30 : Nat.count Nat.Prime 31744 = 3414 := by
  rw [show (31744 : ℕ) = 30720 + 2 ^ 10 by rfl, count_add_pow 30720 10 (by omega), cum_29, chunk_30]
private theorem cum_31 : Nat.count Nat.Prime 32768 = 3512 := by
  rw [show (32768 : ℕ) = 31744 + 2 ^ 10 by rfl, count_add_pow 31744 10 (by omega), cum_30, chunk_31]
private theorem cum_32 : Nat.count Nat.Prime 33792 = 3619 := by
  rw [show (33792 : ℕ) = 32768 + 2 ^ 10 by rfl, count_add_pow 32768 10 (by omega), cum_31, chunk_32]
private theorem cum_33 : Nat.count Nat.Prime 34816 = 3716 := by
  rw [show (34816 : ℕ) = 33792 + 2 ^ 10 by rfl, count_add_pow 33792 10 (by omega), cum_32, chunk_33]
private theorem cum_34 : Nat.count Nat.Prime 35840 = 3808 := by
  rw [show (35840 : ℕ) = 34816 + 2 ^ 10 by rfl, count_add_pow 34816 10 (by omega), cum_33, chunk_34]
private theorem cum_35 : Nat.count Nat.Prime 36864 = 3908 := by
  rw [show (36864 : ℕ) = 35840 + 2 ^ 10 by rfl, count_add_pow 35840 10 (by omega), cum_34, chunk_35]
private theorem cum_36 : Nat.count Nat.Prime 37888 = 4006 := by
  rw [show (37888 : ℕ) = 36864 + 2 ^ 10 by rfl, count_add_pow 36864 10 (by omega), cum_35, chunk_36]
private theorem cum_37 : Nat.count Nat.Prime 38912 = 4098 := by
  rw [show (38912 : ℕ) = 37888 + 2 ^ 10 by rfl, count_add_pow 37888 10 (by omega), cum_36, chunk_37]
private theorem cum_38 : Nat.count Nat.Prime 39936 = 4197 := by
  rw [show (39936 : ℕ) = 38912 + 2 ^ 10 by rfl, count_add_pow 38912 10 (by omega), cum_37, chunk_38]
private theorem cum_39 : Nat.count Nat.Prime 40960 = 4288 := by
  rw [show (40960 : ℕ) = 39936 + 2 ^ 10 by rfl, count_add_pow 39936 10 (by omega), cum_38, chunk_39]
private theorem cum_40 : Nat.count Nat.Prime 41984 = 4391 := by
  rw [show (41984 : ℕ) = 40960 + 2 ^ 10 by rfl, count_add_pow 40960 10 (by omega), cum_39, chunk_40]
private theorem cum_41 : Nat.count Nat.Prime 43008 = 4495 := by
  rw [show (43008 : ℕ) = 41984 + 2 ^ 10 by rfl, count_add_pow 41984 10 (by omega), cum_40, chunk_41]
private theorem cum_42 : Nat.count Nat.Prime 44032 = 4583 := by
  rw [show (44032 : ℕ) = 43008 + 2 ^ 10 by rfl, count_add_pow 43008 10 (by omega), cum_41, chunk_42]
private theorem cum_43 : Nat.count Nat.Prime 45056 = 4678 := by
  rw [show (45056 : ℕ) = 44032 + 2 ^ 10 by rfl, count_add_pow 44032 10 (by omega), cum_42, chunk_43]
private theorem cum_44 : Nat.count Nat.Prime 46080 = 4767 := by
  rw [show (46080 : ℕ) = 45056 + 2 ^ 10 by rfl, count_add_pow 45056 10 (by omega), cum_43, chunk_44]
private theorem cum_45 : Nat.count Nat.Prime 47104 = 4858 := by
  rw [show (47104 : ℕ) = 46080 + 2 ^ 10 by rfl, count_add_pow 46080 10 (by omega), cum_44, chunk_45]
private theorem cum_46 : Nat.count Nat.Prime 48128 = 4956 := by
  rw [show (48128 : ℕ) = 47104 + 2 ^ 10 by rfl, count_add_pow 47104 10 (by omega), cum_45, chunk_46]
private theorem cum_47 : Nat.count Nat.Prime 49152 = 5051 := by
  rw [show (49152 : ℕ) = 48128 + 2 ^ 10 by rfl, count_add_pow 48128 10 (by omega), cum_46, chunk_47]
private theorem cum_48 : Nat.count Nat.Prime 50176 = 5152 := by
  rw [show (50176 : ℕ) = 49152 + 2 ^ 10 by rfl, count_add_pow 49152 10 (by omega), cum_47, chunk_48]
private theorem cum_49 : Nat.count Nat.Prime 51200 = 5239 := by
  rw [show (51200 : ℕ) = 50176 + 2 ^ 10 by rfl, count_add_pow 50176 10 (by omega), cum_48, chunk_49]
private theorem cum_50 : Nat.count Nat.Prime 52224 = 5339 := by
  rw [show (52224 : ℕ) = 51200 + 2 ^ 10 by rfl, count_add_pow 51200 10 (by omega), cum_49, chunk_50]
private theorem cum_51 : Nat.count Nat.Prime 53248 = 5432 := by
  rw [show (53248 : ℕ) = 52224 + 2 ^ 10 by rfl, count_add_pow 52224 10 (by omega), cum_50, chunk_51]
private theorem cum_52 : Nat.count Nat.Prime 54272 = 5520 := by
  rw [show (54272 : ℕ) = 53248 + 2 ^ 10 by rfl, count_add_pow 53248 10 (by omega), cum_51, chunk_52]
private theorem cum_53 : Nat.count Nat.Prime 55296 = 5616 := by
  rw [show (55296 : ℕ) = 54272 + 2 ^ 10 by rfl, count_add_pow 54272 10 (by omega), cum_52, chunk_53]
private theorem cum_54 : Nat.count Nat.Prime 56320 = 5711 := by
  rw [show (56320 : ℕ) = 55296 + 2 ^ 10 by rfl, count_add_pow 55296 10 (by omega), cum_53, chunk_54]
private theorem cum_55 : Nat.count Nat.Prime 57344 = 5814 := by
  rw [show (57344 : ℕ) = 56320 + 2 ^ 10 by rfl, count_add_pow 56320 10 (by omega), cum_54, chunk_55]
private theorem cum_56 : Nat.count Nat.Prime 58368 = 5908 := by
  rw [show (58368 : ℕ) = 57344 + 2 ^ 10 by rfl, count_add_pow 57344 10 (by omega), cum_55, chunk_56]
private theorem cum_57 : Nat.count Nat.Prime 59392 = 6003 := by
  rw [show (59392 : ℕ) = 58368 + 2 ^ 10 by rfl, count_add_pow 58368 10 (by omega), cum_56, chunk_57]
private theorem cum_58 : Nat.count Nat.Prime 60416 = 6094 := by
  rw [show (60416 : ℕ) = 59392 + 2 ^ 10 by rfl, count_add_pow 59392 10 (by omega), cum_57, chunk_58]
private theorem cum_59 : Nat.count Nat.Prime 61440 = 6179 := by
  rw [show (61440 : ℕ) = 60416 + 2 ^ 10 by rfl, count_add_pow 60416 10 (by omega), cum_58, chunk_59]
private theorem cum_60 : Nat.count Nat.Prime 62464 = 6270 := by
  rw [show (62464 : ℕ) = 61440 + 2 ^ 10 by rfl, count_add_pow 61440 10 (by omega), cum_59, chunk_60]
private theorem cum_61 : Nat.count Nat.Prime 63488 = 6363 := by
  rw [show (63488 : ℕ) = 62464 + 2 ^ 10 by rfl, count_add_pow 62464 10 (by omega), cum_60, chunk_61]
private theorem cum_62 : Nat.count Nat.Prime 64512 = 6453 := by
  rw [show (64512 : ℕ) = 63488 + 2 ^ 10 by rfl, count_add_pow 63488 10 (by omega), cum_61, chunk_62]
private theorem cum_63 : Nat.count Nat.Prime 65536 = 6542 := by
  rw [show (65536 : ℕ) = 64512 + 2 ^ 10 by rfl, count_add_pow 64512 10 (by omega), cum_62, chunk_63]
private theorem cum_64 : Nat.count Nat.Prime 66560 = 6636 := by
  rw [show (66560 : ℕ) = 65536 + 2 ^ 10 by rfl, count_add_pow 65536 10 (by omega), cum_63, chunk_64]
private theorem cum_65 : Nat.count Nat.Prime 67584 = 6734 := by
  rw [show (67584 : ℕ) = 66560 + 2 ^ 10 by rfl, count_add_pow 66560 10 (by omega), cum_64, chunk_65]
private theorem cum_66 : Nat.count Nat.Prime 68608 = 6820 := by
  rw [show (68608 : ℕ) = 67584 + 2 ^ 10 by rfl, count_add_pow 67584 10 (by omega), cum_65, chunk_66]
private theorem cum_67 : Nat.count Nat.Prime 69632 = 6906 := by
  rw [show (69632 : ℕ) = 68608 + 2 ^ 10 by rfl, count_add_pow 68608 10 (by omega), cum_66, chunk_67]
private theorem cum_68 : Nat.count Nat.Prime 70656 = 6999 := by
  rw [show (70656 : ℕ) = 69632 + 2 ^ 10 by rfl, count_add_pow 69632 10 (by omega), cum_67, chunk_68]
private theorem cum_69 : Nat.count Nat.Prime 71680 = 7095 := by
  rw [show (71680 : ℕ) = 70656 + 2 ^ 10 by rfl, count_add_pow 70656 10 (by omega), cum_68, chunk_69]
private theorem cum_70 : Nat.count Nat.Prime 72704 = 7190 := by
  rw [show (72704 : ℕ) = 71680 + 2 ^ 10 by rfl, count_add_pow 71680 10 (by omega), cum_69, chunk_70]
private theorem cum_71 : Nat.count Nat.Prime 73728 = 7281 := by
  rw [show (73728 : ℕ) = 72704 + 2 ^ 10 by rfl, count_add_pow 72704 10 (by omega), cum_70, chunk_71]
private theorem cum_72 : Nat.count Nat.Prime 74752 = 7371 := by
  rw [show (74752 : ℕ) = 73728 + 2 ^ 10 by rfl, count_add_pow 73728 10 (by omega), cum_71, chunk_72]
private theorem cum_73 : Nat.count Nat.Prime 75776 = 7465 := by
  rw [show (75776 : ℕ) = 74752 + 2 ^ 10 by rfl, count_add_pow 74752 10 (by omega), cum_72, chunk_73]
private theorem cum_74 : Nat.count Nat.Prime 76800 = 7550 := by
  rw [show (76800 : ℕ) = 75776 + 2 ^ 10 by rfl, count_add_pow 75776 10 (by omega), cum_73, chunk_74]
private theorem cum_75 : Nat.count Nat.Prime 77824 = 7649 := by
  rw [show (77824 : ℕ) = 76800 + 2 ^ 10 by rfl, count_add_pow 76800 10 (by omega), cum_74, chunk_75]
private theorem cum_76 : Nat.count Nat.Prime 78848 = 7733 := by
  rw [show (78848 : ℕ) = 77824 + 2 ^ 10 by rfl, count_add_pow 77824 10 (by omega), cum_75, chunk_76]
private theorem cum_77 : Nat.count Nat.Prime 79872 = 7824 := by
  rw [show (79872 : ℕ) = 78848 + 2 ^ 10 by rfl, count_add_pow 78848 10 (by omega), cum_76, chunk_77]
private theorem cum_78 : Nat.count Nat.Prime 80896 = 7915 := by
  rw [show (80896 : ℕ) = 79872 + 2 ^ 10 by rfl, count_add_pow 79872 10 (by omega), cum_77, chunk_78]
private theorem cum_79 : Nat.count Nat.Prime 81920 = 8009 := by
  rw [show (81920 : ℕ) = 80896 + 2 ^ 10 by rfl, count_add_pow 80896 10 (by omega), cum_78, chunk_79]
private theorem cum_80 : Nat.count Nat.Prime 82944 = 8103 := by
  rw [show (82944 : ℕ) = 81920 + 2 ^ 10 by rfl, count_add_pow 81920 10 (by omega), cum_79, chunk_80]
private theorem cum_81 : Nat.count Nat.Prime 83968 = 8187 := by
  rw [show (83968 : ℕ) = 82944 + 2 ^ 10 by rfl, count_add_pow 82944 10 (by omega), cum_80, chunk_81]
private theorem cum_82 : Nat.count Nat.Prime 84992 = 8277 := by
  rw [show (84992 : ℕ) = 83968 + 2 ^ 10 by rfl, count_add_pow 83968 10 (by omega), cum_81, chunk_82]
private theorem cum_83 : Nat.count Nat.Prime 86016 = 8363 := by
  rw [show (86016 : ℕ) = 84992 + 2 ^ 10 by rfl, count_add_pow 84992 10 (by omega), cum_82, chunk_83]
private theorem cum_84 : Nat.count Nat.Prime 87040 = 8453 := by
  rw [show (87040 : ℕ) = 86016 + 2 ^ 10 by rfl, count_add_pow 86016 10 (by omega), cum_83, chunk_84]
private theorem cum_85 : Nat.count Nat.Prime 88064 = 8548 := by
  rw [show (88064 : ℕ) = 87040 + 2 ^ 10 by rfl, count_add_pow 87040 10 (by omega), cum_84, chunk_85]
private theorem cum_86 : Nat.count Nat.Prime 89088 = 8630 := by
  rw [show (89088 : ℕ) = 88064 + 2 ^ 10 by rfl, count_add_pow 88064 10 (by omega), cum_85, chunk_86]
private theorem cum_87 : Nat.count Nat.Prime 90112 = 8727 := by
  rw [show (90112 : ℕ) = 89088 + 2 ^ 10 by rfl, count_add_pow 89088 10 (by omega), cum_86, chunk_87]
private theorem cum_88 : Nat.count Nat.Prime 91136 = 8812 := by
  rw [show (91136 : ℕ) = 90112 + 2 ^ 10 by rfl, count_add_pow 90112 10 (by omega), cum_87, chunk_88]
private theorem cum_89 : Nat.count Nat.Prime 92160 = 8899 := by
  rw [show (92160 : ℕ) = 91136 + 2 ^ 10 by rfl, count_add_pow 91136 10 (by omega), cum_88, chunk_89]
private theorem cum_90 : Nat.count Nat.Prime 93184 = 9000 := by
  rw [show (93184 : ℕ) = 92160 + 2 ^ 10 by rfl, count_add_pow 92160 10 (by omega), cum_89, chunk_90]
private theorem cum_91 : Nat.count Nat.Prime 94208 = 9087 := by
  rw [show (94208 : ℕ) = 93184 + 2 ^ 10 by rfl, count_add_pow 93184 10 (by omega), cum_90, chunk_91]
private theorem cum_92 : Nat.count Nat.Prime 95232 = 9180 := by
  rw [show (95232 : ℕ) = 94208 + 2 ^ 10 by rfl, count_add_pow 94208 10 (by omega), cum_91, chunk_92]
private theorem cum_93 : Nat.count Nat.Prime 96256 = 9271 := by
  rw [show (96256 : ℕ) = 95232 + 2 ^ 10 by rfl, count_add_pow 95232 10 (by omega), cum_92, chunk_93]
private theorem cum_94 : Nat.count Nat.Prime 97280 = 9357 := by
  rw [show (97280 : ℕ) = 96256 + 2 ^ 10 by rfl, count_add_pow 96256 10 (by omega), cum_93, chunk_94]
private theorem cum_95 : Nat.count Nat.Prime 98304 = 9439 := by
  rw [show (98304 : ℕ) = 97280 + 2 ^ 10 by rfl, count_add_pow 97280 10 (by omega), cum_94, chunk_95]
private theorem cum_96 : Nat.count Nat.Prime 99328 = 9533 := by
  rw [show (99328 : ℕ) = 98304 + 2 ^ 10 by rfl, count_add_pow 98304 10 (by omega), cum_95, chunk_96]
private theorem cum_97 : Nat.count Nat.Prime 100352 = 9618 := by
  rw [show (100352 : ℕ) = 99328 + 2 ^ 10 by rfl, count_add_pow 99328 10 (by omega), cum_96, chunk_97]
private theorem cum_98 : Nat.count Nat.Prime 101376 = 9708 := by
  rw [show (101376 : ℕ) = 100352 + 2 ^ 10 by rfl, count_add_pow 100352 10 (by omega), cum_97, chunk_98]
private theorem cum_99 : Nat.count Nat.Prime 102400 = 9805 := by
  rw [show (102400 : ℕ) = 101376 + 2 ^ 10 by rfl, count_add_pow 101376 10 (by omega), cum_98, chunk_99]
private theorem cum_100 : Nat.count Nat.Prime 103424 = 9886 := by
  rw [show (103424 : ℕ) = 102400 + 2 ^ 10 by rfl, count_add_pow 102400 10 (by omega), cum_99, chunk_100]
private theorem cum_101 : Nat.count Nat.Prime 104448 = 9971 := by
  rw [show (104448 : ℕ) = 103424 + 2 ^ 10 by rfl, count_add_pow 103424 10 (by omega), cum_100, chunk_101]
private theorem cum_102 : Nat.count Nat.Prime 105472 = 10062 := by
  rw [show (105472 : ℕ) = 104448 + 2 ^ 10 by rfl, count_add_pow 104448 10 (by omega), cum_101, chunk_102]
private theorem cum_103 : Nat.count Nat.Prime 106496 = 10151 := by
  rw [show (106496 : ℕ) = 105472 + 2 ^ 10 by rfl, count_add_pow 105472 10 (by omega), cum_102, chunk_103]
private theorem cum_104 : Nat.count Nat.Prime 107520 = 10236 := by
  rw [show (107520 : ℕ) = 106496 + 2 ^ 10 by rfl, count_add_pow 106496 10 (by omega), cum_103, chunk_104]
private theorem cum_105 : Nat.count Nat.Prime 108544 = 10324 := by
  rw [show (108544 : ℕ) = 107520 + 2 ^ 10 by rfl, count_add_pow 107520 10 (by omega), cum_104, chunk_105]
private theorem cum_106 : Nat.count Nat.Prime 109568 = 10416 := by
  rw [show (109568 : ℕ) = 108544 + 2 ^ 10 by rfl, count_add_pow 108544 10 (by omega), cum_105, chunk_106]
private theorem cum_107 : Nat.count Nat.Prime 110592 = 10499 := by
  rw [show (110592 : ℕ) = 109568 + 2 ^ 10 by rfl, count_add_pow 109568 10 (by omega), cum_106, chunk_107]
private theorem cum_108 : Nat.count Nat.Prime 111616 = 10585 := by
  rw [show (111616 : ℕ) = 110592 + 2 ^ 10 by rfl, count_add_pow 110592 10 (by omega), cum_107, chunk_108]
private theorem cum_109 : Nat.count Nat.Prime 112640 = 10674 := by
  rw [show (112640 : ℕ) = 111616 + 2 ^ 10 by rfl, count_add_pow 111616 10 (by omega), cum_108, chunk_109]
private theorem cum_110 : Nat.count Nat.Prime 113664 = 10761 := by
  rw [show (113664 : ℕ) = 112640 + 2 ^ 10 by rfl, count_add_pow 112640 10 (by omega), cum_109, chunk_110]
private theorem cum_111 : Nat.count Nat.Prime 114688 = 10846 := by
  rw [show (114688 : ℕ) = 113664 + 2 ^ 10 by rfl, count_add_pow 113664 10 (by omega), cum_110, chunk_111]
private theorem cum_112 : Nat.count Nat.Prime 115712 = 10930 := by
  rw [show (115712 : ℕ) = 114688 + 2 ^ 10 by rfl, count_add_pow 114688 10 (by omega), cum_111, chunk_112]
private theorem cum_113 : Nat.count Nat.Prime 116736 = 11021 := by
  rw [show (116736 : ℕ) = 115712 + 2 ^ 10 by rfl, count_add_pow 115712 10 (by omega), cum_112, chunk_113]

private theorem nth_p_3 : Nat.nth Nat.Prime 2 = 5 := by
  have hq : Nat.Prime 5 := by norm_num
  have hcnt : Nat.count Nat.Prime 5 = 2 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 4 = 2 := by
      have hp : countPow 0 2 = 2 := by decide
      rw [show (4 : ℕ) = 0 + 2 ^ 2 by rfl, count_add_pow 0 2 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 5 = 2 := by
      have hp : countPow 4 0 = 0 := by decide
      rw [show (5 : ℕ) = 4 + 2 ^ 0 by rfl, count_add_pow 4 0 (by omega), hs0, hp]
    exact hs1
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_3 : Nat.Prime 3 := by norm_num
private theorem nth_p_5 : Nat.nth Nat.Prime 4 = 11 := by
  have hq : Nat.Prime 11 := by norm_num
  have hcnt : Nat.count Nat.Prime 11 = 4 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 8 = 4 := by
      have hp : countPow 0 3 = 4 := by decide
      rw [show (8 : ℕ) = 0 + 2 ^ 3 by rfl, count_add_pow 0 3 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 10 = 4 := by
      have hp : countPow 8 1 = 0 := by decide
      rw [show (10 : ℕ) = 8 + 2 ^ 1 by rfl, count_add_pow 8 1 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 11 = 4 := by
      have hp : countPow 10 0 = 0 := by decide
      rw [show (11 : ℕ) = 10 + 2 ^ 0 by rfl, count_add_pow 10 0 (by omega), hs1, hp]
    exact hs2
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_5 : Nat.Prime 5 := by norm_num
private theorem nth_p_7 : Nat.nth Nat.Prime 6 = 17 := by
  have hq : Nat.Prime 17 := by norm_num
  have hcnt : Nat.count Nat.Prime 17 = 6 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 16 = 6 := by
      have hp : countPow 0 4 = 6 := by decide
      rw [show (16 : ℕ) = 0 + 2 ^ 4 by rfl, count_add_pow 0 4 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 17 = 6 := by
      have hp : countPow 16 0 = 0 := by decide
      rw [show (17 : ℕ) = 16 + 2 ^ 0 by rfl, count_add_pow 16 0 (by omega), hs0, hp]
    exact hs1
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_7 : Nat.Prime 7 := by norm_num
private theorem nth_p_11 : Nat.nth Nat.Prime 10 = 31 := by
  have hq : Nat.Prime 31 := by norm_num
  have hcnt : Nat.count Nat.Prime 31 = 10 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 16 = 6 := by
      have hp : countPow 0 4 = 6 := by decide
      rw [show (16 : ℕ) = 0 + 2 ^ 4 by rfl, count_add_pow 0 4 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 24 = 9 := by
      have hp : countPow 16 3 = 3 := by decide
      rw [show (24 : ℕ) = 16 + 2 ^ 3 by rfl, count_add_pow 16 3 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 28 = 9 := by
      have hp : countPow 24 2 = 0 := by decide
      rw [show (28 : ℕ) = 24 + 2 ^ 2 by rfl, count_add_pow 24 2 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 30 = 10 := by
      have hp : countPow 28 1 = 1 := by decide
      rw [show (30 : ℕ) = 28 + 2 ^ 1 by rfl, count_add_pow 28 1 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 31 = 10 := by
      have hp : countPow 30 0 = 0 := by decide
      rw [show (31 : ℕ) = 30 + 2 ^ 0 by rfl, count_add_pow 30 0 (by omega), hs3, hp]
    exact hs4
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_11 : Nat.Prime 11 := by norm_num
private theorem nth_p_13 : Nat.nth Nat.Prime 12 = 41 := by
  have hq : Nat.Prime 41 := by norm_num
  have hcnt : Nat.count Nat.Prime 41 = 12 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 32 = 11 := by
      have hp : countPow 0 5 = 11 := by decide
      rw [show (32 : ℕ) = 0 + 2 ^ 5 by rfl, count_add_pow 0 5 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 40 = 12 := by
      have hp : countPow 32 3 = 1 := by decide
      rw [show (40 : ℕ) = 32 + 2 ^ 3 by rfl, count_add_pow 32 3 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 41 = 12 := by
      have hp : countPow 40 0 = 0 := by decide
      rw [show (41 : ℕ) = 40 + 2 ^ 0 by rfl, count_add_pow 40 0 (by omega), hs1, hp]
    exact hs2
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_13 : Nat.Prime 13 := by norm_num
private theorem nth_p_17 : Nat.nth Nat.Prime 16 = 59 := by
  have hq : Nat.Prime 59 := by norm_num
  have hcnt : Nat.count Nat.Prime 59 = 16 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 32 = 11 := by
      have hp : countPow 0 5 = 11 := by decide
      rw [show (32 : ℕ) = 0 + 2 ^ 5 by rfl, count_add_pow 0 5 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 48 = 15 := by
      have hp : countPow 32 4 = 4 := by decide
      rw [show (48 : ℕ) = 32 + 2 ^ 4 by rfl, count_add_pow 32 4 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 56 = 16 := by
      have hp : countPow 48 3 = 1 := by decide
      rw [show (56 : ℕ) = 48 + 2 ^ 3 by rfl, count_add_pow 48 3 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 58 = 16 := by
      have hp : countPow 56 1 = 0 := by decide
      rw [show (58 : ℕ) = 56 + 2 ^ 1 by rfl, count_add_pow 56 1 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 59 = 16 := by
      have hp : countPow 58 0 = 0 := by decide
      rw [show (59 : ℕ) = 58 + 2 ^ 0 by rfl, count_add_pow 58 0 (by omega), hs3, hp]
    exact hs4
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_17 : Nat.Prime 17 := by norm_num
private theorem nth_p_19 : Nat.nth Nat.Prime 18 = 67 := by
  have hq : Nat.Prime 67 := by norm_num
  have hcnt : Nat.count Nat.Prime 67 = 18 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 64 = 18 := by
      have hp : countPow 0 6 = 18 := by decide
      rw [show (64 : ℕ) = 0 + 2 ^ 6 by rfl, count_add_pow 0 6 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 66 = 18 := by
      have hp : countPow 64 1 = 0 := by decide
      rw [show (66 : ℕ) = 64 + 2 ^ 1 by rfl, count_add_pow 64 1 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 67 = 18 := by
      have hp : countPow 66 0 = 0 := by decide
      rw [show (67 : ℕ) = 66 + 2 ^ 0 by rfl, count_add_pow 66 0 (by omega), hs1, hp]
    exact hs2
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_19 : Nat.Prime 19 := by norm_num
private theorem nth_p_23 : Nat.nth Nat.Prime 22 = 83 := by
  have hq : Nat.Prime 83 := by norm_num
  have hcnt : Nat.count Nat.Prime 83 = 22 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 64 = 18 := by
      have hp : countPow 0 6 = 18 := by decide
      rw [show (64 : ℕ) = 0 + 2 ^ 6 by rfl, count_add_pow 0 6 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 80 = 22 := by
      have hp : countPow 64 4 = 4 := by decide
      rw [show (80 : ℕ) = 64 + 2 ^ 4 by rfl, count_add_pow 64 4 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 82 = 22 := by
      have hp : countPow 80 1 = 0 := by decide
      rw [show (82 : ℕ) = 80 + 2 ^ 1 by rfl, count_add_pow 80 1 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 83 = 22 := by
      have hp : countPow 82 0 = 0 := by decide
      rw [show (83 : ℕ) = 82 + 2 ^ 0 by rfl, count_add_pow 82 0 (by omega), hs2, hp]
    exact hs3
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_23 : Nat.Prime 23 := by norm_num
private theorem nth_p_29 : Nat.nth Nat.Prime 28 = 109 := by
  have hq : Nat.Prime 109 := by norm_num
  have hcnt : Nat.count Nat.Prime 109 = 28 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 64 = 18 := by
      have hp : countPow 0 6 = 18 := by decide
      rw [show (64 : ℕ) = 0 + 2 ^ 6 by rfl, count_add_pow 0 6 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 96 = 24 := by
      have hp : countPow 64 5 = 6 := by decide
      rw [show (96 : ℕ) = 64 + 2 ^ 5 by rfl, count_add_pow 64 5 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 104 = 27 := by
      have hp : countPow 96 3 = 3 := by decide
      rw [show (104 : ℕ) = 96 + 2 ^ 3 by rfl, count_add_pow 96 3 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 108 = 28 := by
      have hp : countPow 104 2 = 1 := by decide
      rw [show (108 : ℕ) = 104 + 2 ^ 2 by rfl, count_add_pow 104 2 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 109 = 28 := by
      have hp : countPow 108 0 = 0 := by decide
      rw [show (109 : ℕ) = 108 + 2 ^ 0 by rfl, count_add_pow 108 0 (by omega), hs3, hp]
    exact hs4
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_29 : Nat.Prime 29 := by norm_num
private theorem nth_p_31 : Nat.nth Nat.Prime 30 = 127 := by
  have hq : Nat.Prime 127 := by norm_num
  have hcnt : Nat.count Nat.Prime 127 = 30 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 64 = 18 := by
      have hp : countPow 0 6 = 18 := by decide
      rw [show (64 : ℕ) = 0 + 2 ^ 6 by rfl, count_add_pow 0 6 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 96 = 24 := by
      have hp : countPow 64 5 = 6 := by decide
      rw [show (96 : ℕ) = 64 + 2 ^ 5 by rfl, count_add_pow 64 5 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 112 = 29 := by
      have hp : countPow 96 4 = 5 := by decide
      rw [show (112 : ℕ) = 96 + 2 ^ 4 by rfl, count_add_pow 96 4 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 120 = 30 := by
      have hp : countPow 112 3 = 1 := by decide
      rw [show (120 : ℕ) = 112 + 2 ^ 3 by rfl, count_add_pow 112 3 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 124 = 30 := by
      have hp : countPow 120 2 = 0 := by decide
      rw [show (124 : ℕ) = 120 + 2 ^ 2 by rfl, count_add_pow 120 2 (by omega), hs3, hp]
    have hs5 : Nat.count Nat.Prime 126 = 30 := by
      have hp : countPow 124 1 = 0 := by decide
      rw [show (126 : ℕ) = 124 + 2 ^ 1 by rfl, count_add_pow 124 1 (by omega), hs4, hp]
    have hs6 : Nat.count Nat.Prime 127 = 30 := by
      have hp : countPow 126 0 = 0 := by decide
      rw [show (127 : ℕ) = 126 + 2 ^ 0 by rfl, count_add_pow 126 0 (by omega), hs5, hp]
    exact hs6
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_31 : Nat.Prime 31 := by norm_num
private theorem nth_p_37 : Nat.nth Nat.Prime 36 = 157 := by
  have hq : Nat.Prime 157 := by norm_num
  have hcnt : Nat.count Nat.Prime 157 = 36 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 128 = 31 := by
      have hp : countPow 0 7 = 31 := by decide
      rw [show (128 : ℕ) = 0 + 2 ^ 7 by rfl, count_add_pow 0 7 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 144 = 34 := by
      have hp : countPow 128 4 = 3 := by decide
      rw [show (144 : ℕ) = 128 + 2 ^ 4 by rfl, count_add_pow 128 4 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 152 = 36 := by
      have hp : countPow 144 3 = 2 := by decide
      rw [show (152 : ℕ) = 144 + 2 ^ 3 by rfl, count_add_pow 144 3 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 156 = 36 := by
      have hp : countPow 152 2 = 0 := by decide
      rw [show (156 : ℕ) = 152 + 2 ^ 2 by rfl, count_add_pow 152 2 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 157 = 36 := by
      have hp : countPow 156 0 = 0 := by decide
      rw [show (157 : ℕ) = 156 + 2 ^ 0 by rfl, count_add_pow 156 0 (by omega), hs3, hp]
    exact hs4
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_37 : Nat.Prime 37 := by norm_num
private theorem nth_p_41 : Nat.nth Nat.Prime 40 = 179 := by
  have hq : Nat.Prime 179 := by norm_num
  have hcnt : Nat.count Nat.Prime 179 = 40 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 128 = 31 := by
      have hp : countPow 0 7 = 31 := by decide
      rw [show (128 : ℕ) = 0 + 2 ^ 7 by rfl, count_add_pow 0 7 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 160 = 37 := by
      have hp : countPow 128 5 = 6 := by decide
      rw [show (160 : ℕ) = 128 + 2 ^ 5 by rfl, count_add_pow 128 5 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 176 = 40 := by
      have hp : countPow 160 4 = 3 := by decide
      rw [show (176 : ℕ) = 160 + 2 ^ 4 by rfl, count_add_pow 160 4 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 178 = 40 := by
      have hp : countPow 176 1 = 0 := by decide
      rw [show (178 : ℕ) = 176 + 2 ^ 1 by rfl, count_add_pow 176 1 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 179 = 40 := by
      have hp : countPow 178 0 = 0 := by decide
      rw [show (179 : ℕ) = 178 + 2 ^ 0 by rfl, count_add_pow 178 0 (by omega), hs3, hp]
    exact hs4
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_41 : Nat.Prime 41 := by norm_num
private theorem nth_p_43 : Nat.nth Nat.Prime 42 = 191 := by
  have hq : Nat.Prime 191 := by norm_num
  have hcnt : Nat.count Nat.Prime 191 = 42 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 128 = 31 := by
      have hp : countPow 0 7 = 31 := by decide
      rw [show (128 : ℕ) = 0 + 2 ^ 7 by rfl, count_add_pow 0 7 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 160 = 37 := by
      have hp : countPow 128 5 = 6 := by decide
      rw [show (160 : ℕ) = 128 + 2 ^ 5 by rfl, count_add_pow 128 5 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 176 = 40 := by
      have hp : countPow 160 4 = 3 := by decide
      rw [show (176 : ℕ) = 160 + 2 ^ 4 by rfl, count_add_pow 160 4 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 184 = 42 := by
      have hp : countPow 176 3 = 2 := by decide
      rw [show (184 : ℕ) = 176 + 2 ^ 3 by rfl, count_add_pow 176 3 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 188 = 42 := by
      have hp : countPow 184 2 = 0 := by decide
      rw [show (188 : ℕ) = 184 + 2 ^ 2 by rfl, count_add_pow 184 2 (by omega), hs3, hp]
    have hs5 : Nat.count Nat.Prime 190 = 42 := by
      have hp : countPow 188 1 = 0 := by decide
      rw [show (190 : ℕ) = 188 + 2 ^ 1 by rfl, count_add_pow 188 1 (by omega), hs4, hp]
    have hs6 : Nat.count Nat.Prime 191 = 42 := by
      have hp : countPow 190 0 = 0 := by decide
      rw [show (191 : ℕ) = 190 + 2 ^ 0 by rfl, count_add_pow 190 0 (by omega), hs5, hp]
    exact hs6
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_43 : Nat.Prime 43 := by norm_num
private theorem nth_p_47 : Nat.nth Nat.Prime 46 = 211 := by
  have hq : Nat.Prime 211 := by norm_num
  have hcnt : Nat.count Nat.Prime 211 = 46 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 128 = 31 := by
      have hp : countPow 0 7 = 31 := by decide
      rw [show (128 : ℕ) = 0 + 2 ^ 7 by rfl, count_add_pow 0 7 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 192 = 43 := by
      have hp : countPow 128 6 = 12 := by decide
      rw [show (192 : ℕ) = 128 + 2 ^ 6 by rfl, count_add_pow 128 6 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 208 = 46 := by
      have hp : countPow 192 4 = 3 := by decide
      rw [show (208 : ℕ) = 192 + 2 ^ 4 by rfl, count_add_pow 192 4 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 210 = 46 := by
      have hp : countPow 208 1 = 0 := by decide
      rw [show (210 : ℕ) = 208 + 2 ^ 1 by rfl, count_add_pow 208 1 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 211 = 46 := by
      have hp : countPow 210 0 = 0 := by decide
      rw [show (211 : ℕ) = 210 + 2 ^ 0 by rfl, count_add_pow 210 0 (by omega), hs3, hp]
    exact hs4
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_47 : Nat.Prime 47 := by norm_num
private theorem nth_p_53 : Nat.nth Nat.Prime 52 = 241 := by
  have hq : Nat.Prime 241 := by norm_num
  have hcnt : Nat.count Nat.Prime 241 = 52 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 128 = 31 := by
      have hp : countPow 0 7 = 31 := by decide
      rw [show (128 : ℕ) = 0 + 2 ^ 7 by rfl, count_add_pow 0 7 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 192 = 43 := by
      have hp : countPow 128 6 = 12 := by decide
      rw [show (192 : ℕ) = 128 + 2 ^ 6 by rfl, count_add_pow 128 6 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 224 = 48 := by
      have hp : countPow 192 5 = 5 := by decide
      rw [show (224 : ℕ) = 192 + 2 ^ 5 by rfl, count_add_pow 192 5 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 240 = 52 := by
      have hp : countPow 224 4 = 4 := by decide
      rw [show (240 : ℕ) = 224 + 2 ^ 4 by rfl, count_add_pow 224 4 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 241 = 52 := by
      have hp : countPow 240 0 = 0 := by decide
      rw [show (241 : ℕ) = 240 + 2 ^ 0 by rfl, count_add_pow 240 0 (by omega), hs3, hp]
    exact hs4
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_53 : Nat.Prime 53 := by norm_num
private theorem nth_p_59 : Nat.nth Nat.Prime 58 = 277 := by
  have hq : Nat.Prime 277 := by norm_num
  have hcnt : Nat.count Nat.Prime 277 = 58 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 256 = 54 := by
      have hp : countPow 0 8 = 54 := by decide
      rw [show (256 : ℕ) = 0 + 2 ^ 8 by rfl, count_add_pow 0 8 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 272 = 58 := by
      have hp : countPow 256 4 = 4 := by decide
      rw [show (272 : ℕ) = 256 + 2 ^ 4 by rfl, count_add_pow 256 4 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 276 = 58 := by
      have hp : countPow 272 2 = 0 := by decide
      rw [show (276 : ℕ) = 272 + 2 ^ 2 by rfl, count_add_pow 272 2 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 277 = 58 := by
      have hp : countPow 276 0 = 0 := by decide
      rw [show (277 : ℕ) = 276 + 2 ^ 0 by rfl, count_add_pow 276 0 (by omega), hs2, hp]
    exact hs3
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_59 : Nat.Prime 59 := by norm_num
private theorem nth_p_61 : Nat.nth Nat.Prime 60 = 283 := by
  have hq : Nat.Prime 283 := by norm_num
  have hcnt : Nat.count Nat.Prime 283 = 60 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 256 = 54 := by
      have hp : countPow 0 8 = 54 := by decide
      rw [show (256 : ℕ) = 0 + 2 ^ 8 by rfl, count_add_pow 0 8 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 272 = 58 := by
      have hp : countPow 256 4 = 4 := by decide
      rw [show (272 : ℕ) = 256 + 2 ^ 4 by rfl, count_add_pow 256 4 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 280 = 59 := by
      have hp : countPow 272 3 = 1 := by decide
      rw [show (280 : ℕ) = 272 + 2 ^ 3 by rfl, count_add_pow 272 3 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 282 = 60 := by
      have hp : countPow 280 1 = 1 := by decide
      rw [show (282 : ℕ) = 280 + 2 ^ 1 by rfl, count_add_pow 280 1 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 283 = 60 := by
      have hp : countPow 282 0 = 0 := by decide
      rw [show (283 : ℕ) = 282 + 2 ^ 0 by rfl, count_add_pow 282 0 (by omega), hs3, hp]
    exact hs4
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_61 : Nat.Prime 61 := by norm_num
private theorem nth_p_67 : Nat.nth Nat.Prime 66 = 331 := by
  have hq : Nat.Prime 331 := by norm_num
  have hcnt : Nat.count Nat.Prime 331 = 66 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 256 = 54 := by
      have hp : countPow 0 8 = 54 := by decide
      rw [show (256 : ℕ) = 0 + 2 ^ 8 by rfl, count_add_pow 0 8 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 320 = 66 := by
      have hp : countPow 256 6 = 12 := by decide
      rw [show (320 : ℕ) = 256 + 2 ^ 6 by rfl, count_add_pow 256 6 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 328 = 66 := by
      have hp : countPow 320 3 = 0 := by decide
      rw [show (328 : ℕ) = 320 + 2 ^ 3 by rfl, count_add_pow 320 3 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 330 = 66 := by
      have hp : countPow 328 1 = 0 := by decide
      rw [show (330 : ℕ) = 328 + 2 ^ 1 by rfl, count_add_pow 328 1 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 331 = 66 := by
      have hp : countPow 330 0 = 0 := by decide
      rw [show (331 : ℕ) = 330 + 2 ^ 0 by rfl, count_add_pow 330 0 (by omega), hs3, hp]
    exact hs4
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_67 : Nat.Prime 67 := by norm_num
private theorem nth_p_73 : Nat.nth Nat.Prime 72 = 367 := by
  have hq : Nat.Prime 367 := (prime_iff_coprime_W337 367 (by omega) (by omega)).mpr (by decide)
  have hcnt : Nat.count Nat.Prime 367 = 72 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 256 = 54 := by
      have hp : countPow 0 8 = 54 := by decide
      rw [show (256 : ℕ) = 0 + 2 ^ 8 by rfl, count_add_pow 0 8 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 320 = 66 := by
      have hp : countPow 256 6 = 12 := by decide
      rw [show (320 : ℕ) = 256 + 2 ^ 6 by rfl, count_add_pow 256 6 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 352 = 70 := by
      have hp : countPow 320 5 = 4 := by decide
      rw [show (352 : ℕ) = 320 + 2 ^ 5 by rfl, count_add_pow 320 5 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 360 = 72 := by
      have hp : countPow 352 3 = 2 := by decide
      rw [show (360 : ℕ) = 352 + 2 ^ 3 by rfl, count_add_pow 352 3 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 364 = 72 := by
      have hp : countPow 360 2 = 0 := by decide
      rw [show (364 : ℕ) = 360 + 2 ^ 2 by rfl, count_add_pow 360 2 (by omega), hs3, hp]
    have hs5 : Nat.count Nat.Prime 366 = 72 := by
      have hp : countPow 364 1 = 0 := by decide
      rw [show (366 : ℕ) = 364 + 2 ^ 1 by rfl, count_add_pow 364 1 (by omega), hs4, hp]
    have hs6 : Nat.count Nat.Prime 367 = 72 := by
      have hp : countPow 366 0 = 0 := by decide
      rw [show (367 : ℕ) = 366 + 2 ^ 0 by rfl, count_add_pow 366 0 (by omega), hs5, hp]
    exact hs6
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_73 : Nat.Prime 73 := by norm_num
private theorem nth_p_79 : Nat.nth Nat.Prime 78 = 401 := by
  have hq : Nat.Prime 401 := (prime_iff_coprime_W337 401 (by omega) (by omega)).mpr (by decide)
  have hcnt : Nat.count Nat.Prime 401 = 78 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 256 = 54 := by
      have hp : countPow 0 8 = 54 := by decide
      rw [show (256 : ℕ) = 0 + 2 ^ 8 by rfl, count_add_pow 0 8 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 384 = 76 := by
      have hp : countPow 256 7 = 22 := by decide
      rw [show (384 : ℕ) = 256 + 2 ^ 7 by rfl, count_add_pow 256 7 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 400 = 78 := by
      have hp : countPow 384 4 = 2 := by decide
      rw [show (400 : ℕ) = 384 + 2 ^ 4 by rfl, count_add_pow 384 4 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 401 = 78 := by
      have hp : countPow 400 0 = 0 := by decide
      rw [show (401 : ℕ) = 400 + 2 ^ 0 by rfl, count_add_pow 400 0 (by omega), hs2, hp]
    exact hs3
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_79 : Nat.Prime 79 := by norm_num
private theorem nth_p_83 : Nat.nth Nat.Prime 82 = 431 := by
  have hq : Nat.Prime 431 := (prime_iff_coprime_W337 431 (by omega) (by omega)).mpr (by decide)
  have hcnt : Nat.count Nat.Prime 431 = 82 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 256 = 54 := by
      have hp : countPow 0 8 = 54 := by decide
      rw [show (256 : ℕ) = 0 + 2 ^ 8 by rfl, count_add_pow 0 8 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 384 = 76 := by
      have hp : countPow 256 7 = 22 := by decide
      rw [show (384 : ℕ) = 256 + 2 ^ 7 by rfl, count_add_pow 256 7 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 416 = 80 := by
      have hp : countPow 384 5 = 4 := by decide
      rw [show (416 : ℕ) = 384 + 2 ^ 5 by rfl, count_add_pow 384 5 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 424 = 82 := by
      have hp : countPow 416 3 = 2 := by decide
      rw [show (424 : ℕ) = 416 + 2 ^ 3 by rfl, count_add_pow 416 3 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 428 = 82 := by
      have hp : countPow 424 2 = 0 := by decide
      rw [show (428 : ℕ) = 424 + 2 ^ 2 by rfl, count_add_pow 424 2 (by omega), hs3, hp]
    have hs5 : Nat.count Nat.Prime 430 = 82 := by
      have hp : countPow 428 1 = 0 := by decide
      rw [show (430 : ℕ) = 428 + 2 ^ 1 by rfl, count_add_pow 428 1 (by omega), hs4, hp]
    have hs6 : Nat.count Nat.Prime 431 = 82 := by
      have hp : countPow 430 0 = 0 := by decide
      rw [show (431 : ℕ) = 430 + 2 ^ 0 by rfl, count_add_pow 430 0 (by omega), hs5, hp]
    exact hs6
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_83 : Nat.Prime 83 := by norm_num
private theorem nth_p_89 : Nat.nth Nat.Prime 88 = 461 := by
  have hq : Nat.Prime 461 := (prime_iff_coprime_W337 461 (by omega) (by omega)).mpr (by decide)
  have hcnt : Nat.count Nat.Prime 461 = 88 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 256 = 54 := by
      have hp : countPow 0 8 = 54 := by decide
      rw [show (256 : ℕ) = 0 + 2 ^ 8 by rfl, count_add_pow 0 8 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 384 = 76 := by
      have hp : countPow 256 7 = 22 := by decide
      rw [show (384 : ℕ) = 256 + 2 ^ 7 by rfl, count_add_pow 256 7 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 448 = 86 := by
      have hp : countPow 384 6 = 10 := by decide
      rw [show (448 : ℕ) = 384 + 2 ^ 6 by rfl, count_add_pow 384 6 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 456 = 87 := by
      have hp : countPow 448 3 = 1 := by decide
      rw [show (456 : ℕ) = 448 + 2 ^ 3 by rfl, count_add_pow 448 3 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 460 = 88 := by
      have hp : countPow 456 2 = 1 := by decide
      rw [show (460 : ℕ) = 456 + 2 ^ 2 by rfl, count_add_pow 456 2 (by omega), hs3, hp]
    have hs5 : Nat.count Nat.Prime 461 = 88 := by
      have hp : countPow 460 0 = 0 := by decide
      rw [show (461 : ℕ) = 460 + 2 ^ 0 by rfl, count_add_pow 460 0 (by omega), hs4, hp]
    exact hs5
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_89 : Nat.Prime 89 := by norm_num
private theorem nth_p_103 : Nat.nth Nat.Prime 102 = 563 := by
  have hq : Nat.Prime 563 := (prime_iff_coprime_W337 563 (by omega) (by omega)).mpr (by decide)
  have hcnt : Nat.count Nat.Prime 563 = 102 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 512 = 97 := by
      have hp : countPow 0 9 = 97 := by decide
      rw [show (512 : ℕ) = 0 + 2 ^ 9 by rfl, count_add_pow 0 9 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 544 = 100 := by
      have hp : countPow 512 5 = 3 := by decide
      rw [show (544 : ℕ) = 512 + 2 ^ 5 by rfl, count_add_pow 512 5 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 560 = 102 := by
      have hp : countPow 544 4 = 2 := by decide
      rw [show (560 : ℕ) = 544 + 2 ^ 4 by rfl, count_add_pow 544 4 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 562 = 102 := by
      have hp : countPow 560 1 = 0 := by decide
      rw [show (562 : ℕ) = 560 + 2 ^ 1 by rfl, count_add_pow 560 1 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 563 = 102 := by
      have hp : countPow 562 0 = 0 := by decide
      rw [show (563 : ℕ) = 562 + 2 ^ 0 by rfl, count_add_pow 562 0 (by omega), hs3, hp]
    exact hs4
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_103 : Nat.Prime 103 := by norm_num
private theorem nth_p_109 : Nat.nth Nat.Prime 108 = 599 := by
  have hq : Nat.Prime 599 := (prime_iff_coprime_W337 599 (by omega) (by omega)).mpr (by decide)
  have hcnt : Nat.count Nat.Prime 599 = 108 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 512 = 97 := by
      have hp : countPow 0 9 = 97 := by decide
      rw [show (512 : ℕ) = 0 + 2 ^ 9 by rfl, count_add_pow 0 9 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 576 = 105 := by
      have hp : countPow 512 6 = 8 := by decide
      rw [show (576 : ℕ) = 512 + 2 ^ 6 by rfl, count_add_pow 512 6 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 592 = 107 := by
      have hp : countPow 576 4 = 2 := by decide
      rw [show (592 : ℕ) = 576 + 2 ^ 4 by rfl, count_add_pow 576 4 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 596 = 108 := by
      have hp : countPow 592 2 = 1 := by decide
      rw [show (596 : ℕ) = 592 + 2 ^ 2 by rfl, count_add_pow 592 2 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 598 = 108 := by
      have hp : countPow 596 1 = 0 := by decide
      rw [show (598 : ℕ) = 596 + 2 ^ 1 by rfl, count_add_pow 596 1 (by omega), hs3, hp]
    have hs5 : Nat.count Nat.Prime 599 = 108 := by
      have hp : countPow 598 0 = 0 := by decide
      rw [show (599 : ℕ) = 598 + 2 ^ 0 by rfl, count_add_pow 598 0 (by omega), hs4, hp]
    exact hs5
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_109 : Nat.Prime 109 := by norm_num
private theorem nth_p_137 : Nat.nth Nat.Prime 136 = 773 := by
  have hq : Nat.Prime 773 := (prime_iff_coprime_W337 773 (by omega) (by omega)).mpr (by decide)
  have hcnt : Nat.count Nat.Prime 773 = 136 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 512 = 97 := by
      have hp : countPow 0 9 = 97 := by decide
      rw [show (512 : ℕ) = 0 + 2 ^ 9 by rfl, count_add_pow 0 9 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 768 = 135 := by
      have hp : countPow 512 8 = 38 := by decide
      rw [show (768 : ℕ) = 512 + 2 ^ 8 by rfl, count_add_pow 512 8 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 772 = 136 := by
      have hp : countPow 768 2 = 1 := by decide
      rw [show (772 : ℕ) = 768 + 2 ^ 2 by rfl, count_add_pow 768 2 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 773 = 136 := by
      have hp : countPow 772 0 = 0 := by decide
      rw [show (773 : ℕ) = 772 + 2 ^ 0 by rfl, count_add_pow 772 0 (by omega), hs2, hp]
    exact hs3
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_137 : Nat.Prime 137 := by norm_num
private theorem nth_p_139 : Nat.nth Nat.Prime 138 = 797 := by
  have hq : Nat.Prime 797 := (prime_iff_coprime_W337 797 (by omega) (by omega)).mpr (by decide)
  have hcnt : Nat.count Nat.Prime 797 = 138 := by
    have hc0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
    have hs0 : Nat.count Nat.Prime 512 = 97 := by
      have hp : countPow 0 9 = 97 := by decide
      rw [show (512 : ℕ) = 0 + 2 ^ 9 by rfl, count_add_pow 0 9 (by omega), hc0, hp]
    have hs1 : Nat.count Nat.Prime 768 = 135 := by
      have hp : countPow 512 8 = 38 := by decide
      rw [show (768 : ℕ) = 512 + 2 ^ 8 by rfl, count_add_pow 512 8 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 784 = 137 := by
      have hp : countPow 768 4 = 2 := by decide
      rw [show (784 : ℕ) = 768 + 2 ^ 4 by rfl, count_add_pow 768 4 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 792 = 138 := by
      have hp : countPow 784 3 = 1 := by decide
      rw [show (792 : ℕ) = 784 + 2 ^ 3 by rfl, count_add_pow 784 3 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 796 = 138 := by
      have hp : countPow 792 2 = 0 := by decide
      rw [show (796 : ℕ) = 792 + 2 ^ 2 by rfl, count_add_pow 792 2 (by omega), hs3, hp]
    have hs5 : Nat.count Nat.Prime 797 = 138 := by
      have hp : countPow 796 0 = 0 := by decide
      rw [show (797 : ℕ) = 796 + 2 ^ 0 by rfl, count_add_pow 796 0 (by omega), hs4, hp]
    exact hs5
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_139 : Nat.Prime 139 := by norm_num
private theorem nth_p_179 : Nat.nth Nat.Prime 178 = 1063 := by
  have hq : Nat.Prime 1063 := (prime_iff_coprime_W337 1063 (by omega) (by omega)).mpr (by decide)
  have hcnt : Nat.count Nat.Prime 1063 = 178 := by
    have hs0 : Nat.count Nat.Prime 1056 = 177 := by
      have hp : countPow 1024 5 = 5 := by decide
      rw [show (1056 : ℕ) = 1024 + 2 ^ 5 by rfl, count_add_pow 1024 5 (by omega), cum_0, hp]
    have hs1 : Nat.count Nat.Prime 1060 = 177 := by
      have hp : countPow 1056 2 = 0 := by decide
      rw [show (1060 : ℕ) = 1056 + 2 ^ 2 by rfl, count_add_pow 1056 2 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 1062 = 178 := by
      have hp : countPow 1060 1 = 1 := by decide
      rw [show (1062 : ℕ) = 1060 + 2 ^ 1 by rfl, count_add_pow 1060 1 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 1063 = 178 := by
      have hp : countPow 1062 0 = 0 := by decide
      rw [show (1063 : ℕ) = 1062 + 2 ^ 0 by rfl, count_add_pow 1062 0 (by omega), hs2, hp]
    exact hs3
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_179 : Nat.Prime 179 := by norm_num
private theorem nth_p_439 : Nat.nth Nat.Prime 438 = 3067 := by
  have hq : Nat.Prime 3067 := (prime_iff_coprime_W337 3067 (by omega) (by omega)).mpr (by decide)
  have hcnt : Nat.count Nat.Prime 3067 = 438 := by
    have hs0 : Nat.count Nat.Prime 2560 = 375 := by
      have hp : countPow 2048 9 = 66 := by decide
      rw [show (2560 : ℕ) = 2048 + 2 ^ 9 by rfl, count_add_pow 2048 9 (by omega), cum_1, hp]
    have hs1 : Nat.count Nat.Prime 2816 = 409 := by
      have hp : countPow 2560 8 = 34 := by decide
      rw [show (2816 : ℕ) = 2560 + 2 ^ 8 by rfl, count_add_pow 2560 8 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 2944 = 424 := by
      have hp : countPow 2816 7 = 15 := by decide
      rw [show (2944 : ℕ) = 2816 + 2 ^ 7 by rfl, count_add_pow 2816 7 (by omega), hs1, hp]
    have hs3 : Nat.count Nat.Prime 3008 = 431 := by
      have hp : countPow 2944 6 = 7 := by decide
      rw [show (3008 : ℕ) = 2944 + 2 ^ 6 by rfl, count_add_pow 2944 6 (by omega), hs2, hp]
    have hs4 : Nat.count Nat.Prime 3040 = 435 := by
      have hp : countPow 3008 5 = 4 := by decide
      rw [show (3040 : ℕ) = 3008 + 2 ^ 5 by rfl, count_add_pow 3008 5 (by omega), hs3, hp]
    have hs5 : Nat.count Nat.Prime 3056 = 437 := by
      have hp : countPow 3040 4 = 2 := by decide
      rw [show (3056 : ℕ) = 3040 + 2 ^ 4 by rfl, count_add_pow 3040 4 (by omega), hs4, hp]
    have hs6 : Nat.count Nat.Prime 3064 = 438 := by
      have hp : countPow 3056 3 = 1 := by decide
      rw [show (3064 : ℕ) = 3056 + 2 ^ 3 by rfl, count_add_pow 3056 3 (by omega), hs5, hp]
    have hs7 : Nat.count Nat.Prime 3066 = 438 := by
      have hp : countPow 3064 1 = 0 := by decide
      rw [show (3066 : ℕ) = 3064 + 2 ^ 1 by rfl, count_add_pow 3064 1 (by omega), hs6, hp]
    have hs8 : Nat.count Nat.Prime 3067 = 438 := by
      have hp : countPow 3066 0 = 0 := by decide
      rw [show (3067 : ℕ) = 3066 + 2 ^ 0 by rfl, count_add_pow 3066 0 (by omega), hs7, hp]
    exact hs8
  have hnth := Nat.nth_count hq
  rwa [hcnt] at hnth
private theorem prime_p_439 : Nat.Prime 439 := (prime_iff_coprime_W337 439 (by omega) (by omega)).mpr (by decide)

private theorem lower_power (p a e t : ℕ) (h : e < 2^t) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
      (fun _ g i => let x := g (i/2); x*x*a^(i%2)%p) t e = a^e % p := by
  induction t generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp
  | succ t ih =>
    rw [pow_succ] at h
    have hr := ih (e/2) (by omega)
    dsimp only
    rw [hr]
    have hmod := Nat.mod_modEq (a^(e/2)) p
    have eq := (hmod.mul hmod).mul_right (a^(e%2))
    rw [← pow_add, ← pow_add, show e/2+e/2+e%2 = e by omega] at eq
    exact eq

private theorem mem_list_primes_of_dvd_prod {p : ℕ} {l : List ℕ} (hp : p.Prime)
    (hl : ∀ q ∈ l, q.Prime) (hdvd : p ∣ l.prod) : p ∈ l := by
  induction l with
  | nil => simp at hdvd; exact absurd hdvd hp.ne_one
  | cons a l ih =>
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with ha | hl'
    · have := (Nat.dvd_prime (hl a (by simp))).mp ha
      rcases this with h1 | rfl
      · exact absurd h1 hp.ne_one
      · simp
    · exact List.mem_cons_of_mem a (ih (fun q hq => hl q (List.mem_cons_of_mem a hq)) hl')

private theorem lower_lucas (p t a : ℕ) (f : List ℕ)
    (hf : ∀ q ∈ f, Nat.Prime q)
    (hc : let r := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
            (fun _ g i => let x := g (i/2); x*x*a^(i%2)%p) t
          1 < p ∧ p < 2^t ∧ p-1 ∣ f.prod^50 ∧ r (p-1) = 1 ∧
          f.all (fun q => r ((p-1)/q) != 1) = true) :
    p.Prime := by
  obtain ⟨hp,hu,hd,hpow,hall⟩ := hc
  have hcast (e : ℕ) : (a : ZMod p)^e = 1 ↔ a^e % p = 1 := by
    rw [← Nat.cast_pow, ← (Nat.cast_one : ((1 : ℕ) : ZMod p) = 1),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  apply lucas_primality p (a : ZMod p)
  · rw [hcast, ← lower_power p a _ t (by omega)]
    exact hpow
  · intro q hq hdiv
    have hmem : q ∈ f := mem_list_primes_of_dvd_prod hq
      (fun v hv => hf v hv) (hq.dvd_of_dvd_pow (hdiv.trans hd))
    have hle := Nat.div_le_self (p-1) q
    rw [Ne, hcast, ← lower_power p a _ t (by omega)]
    exact bne_iff_ne.mp (List.all_eq_true.mp hall q hmem)

private theorem prNil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp
private theorem prCons {x : ℕ} {l : List ℕ} (h : x.Prime) (hl : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ x :: l, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  exact hl _ hq

private theorem p_sm_2 : Nat.Prime 2 := by norm_num
private theorem p_sm_3 : Nat.Prime 3 := by norm_num
private theorem p_sm_5 : Nat.Prime 5 := by norm_num
private theorem p_sm_7 : Nat.Prime 7 := by norm_num
private theorem p_sm_11 : Nat.Prime 11 := by norm_num
private theorem p_sm_13 : Nat.Prime 13 := by norm_num
private theorem p_sm_17 : Nat.Prime 17 := by norm_num
private theorem p_sm_19 : Nat.Prime 19 := by norm_num
private theorem p_sm_23 : Nat.Prime 23 := by norm_num
private theorem p_sm_29 : Nat.Prime 29 := by norm_num
private theorem p_sm_31 : Nat.Prime 31 := by norm_num
private theorem p_sm_37 : Nat.Prime 37 := by norm_num
private theorem p_sm_41 : Nat.Prime 41 := by norm_num
private theorem p_sm_43 : Nat.Prime 43 := by norm_num
private theorem p_sm_47 : Nat.Prime 47 := by norm_num
private theorem p_sm_53 : Nat.Prime 53 := by norm_num
private theorem p_sm_59 : Nat.Prime 59 := by norm_num
private theorem p_sm_61 : Nat.Prime 61 := by norm_num
private theorem p_sm_67 : Nat.Prime 67 := by norm_num
private theorem p_sm_71 : Nat.Prime 71 := by norm_num
private theorem p_sm_73 : Nat.Prime 73 := by norm_num
private theorem p_sm_79 : Nat.Prime 79 := by norm_num
private theorem p_sm_83 : Nat.Prime 83 := by norm_num
private theorem p_sm_89 : Nat.Prime 89 := by norm_num
private theorem p_sm_97 : Nat.Prime 97 := by norm_num
private theorem p_sm_101 : Nat.Prime 101 := by norm_num
private theorem p_sm_103 : Nat.Prime 103 := by norm_num
private theorem p_sm_107 : Nat.Prime 107 := by norm_num
private theorem p_sm_109 : Nat.Prime 109 := by norm_num
private theorem p_sm_113 : Nat.Prime 113 := by norm_num
private theorem p_sm_127 : Nat.Prime 127 := by norm_num
private theorem p_sm_131 : Nat.Prime 131 := by norm_num
private theorem p_sm_137 : Nat.Prime 137 := by norm_num
private theorem p_sm_139 : Nat.Prime 139 := by norm_num
private theorem p_sm_149 : Nat.Prime 149 := by norm_num
private theorem p_sm_151 : Nat.Prime 151 := by norm_num
private theorem p_sm_157 : Nat.Prime 157 := by norm_num
private theorem p_sm_163 : Nat.Prime 163 := by norm_num
private theorem p_sm_167 : Nat.Prime 167 := by norm_num
private theorem p_sm_173 : Nat.Prime 173 := by norm_num
private theorem p_sm_179 : Nat.Prime 179 := by norm_num
private theorem p_sm_181 : Nat.Prime 181 := by norm_num
private theorem p_sm_191 : Nat.Prime 191 := by norm_num
private theorem p_sm_193 : Nat.Prime 193 := by norm_num
private theorem p_sm_197 : Nat.Prime 197 := by norm_num
private theorem p_sm_199 : Nat.Prime 199 := by norm_num
private theorem p_sm_211 : Nat.Prime 211 := by norm_num
private theorem p_sm_223 : Nat.Prime 223 := by norm_num
private theorem p_sm_227 : Nat.Prime 227 := by norm_num
private theorem p_sm_229 : Nat.Prime 229 := by norm_num
private theorem p_sm_233 : Nat.Prime 233 := by norm_num
private theorem p_sm_239 : Nat.Prime 239 := by norm_num
private theorem p_sm_241 : Nat.Prime 241 := by norm_num
private theorem p_sm_251 : Nat.Prime 251 := by norm_num
private theorem p_sm_257 : Nat.Prime 257 := by norm_num
private theorem p_sm_263 : Nat.Prime 263 := by norm_num
private theorem p_sm_269 : Nat.Prime 269 := by norm_num
private theorem p_sm_271 : Nat.Prime 271 := by norm_num
private theorem p_sm_277 : Nat.Prime 277 := by norm_num
private theorem p_sm_281 : Nat.Prime 281 := by norm_num
private theorem p_sm_293 : Nat.Prime 293 := by norm_num
private theorem p_sm_307 : Nat.Prime 307 := by norm_num
private theorem p_sm_311 : Nat.Prime 311 := by norm_num
private theorem p_sm_313 : Nat.Prime 313 := by norm_num
private theorem p_sm_317 : Nat.Prime 317 := by norm_num
private theorem p_sm_331 : Nat.Prime 331 := by norm_num
private theorem p_sm_337 : Nat.Prime 337 := by norm_num
private theorem p_sm_347 : Nat.Prime 347 := (prime_iff_coprime_W337 347 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_349 : Nat.Prime 349 := (prime_iff_coprime_W337 349 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_353 : Nat.Prime 353 := (prime_iff_coprime_W337 353 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_359 : Nat.Prime 359 := (prime_iff_coprime_W337 359 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_367 : Nat.Prime 367 := (prime_iff_coprime_W337 367 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_373 : Nat.Prime 373 := (prime_iff_coprime_W337 373 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_379 : Nat.Prime 379 := (prime_iff_coprime_W337 379 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_383 : Nat.Prime 383 := (prime_iff_coprime_W337 383 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_389 : Nat.Prime 389 := (prime_iff_coprime_W337 389 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_397 : Nat.Prime 397 := (prime_iff_coprime_W337 397 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_409 : Nat.Prime 409 := (prime_iff_coprime_W337 409 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_419 : Nat.Prime 419 := (prime_iff_coprime_W337 419 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_421 : Nat.Prime 421 := (prime_iff_coprime_W337 421 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_431 : Nat.Prime 431 := (prime_iff_coprime_W337 431 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_433 : Nat.Prime 433 := (prime_iff_coprime_W337 433 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_439 : Nat.Prime 439 := (prime_iff_coprime_W337 439 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_443 : Nat.Prime 443 := (prime_iff_coprime_W337 443 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_449 : Nat.Prime 449 := (prime_iff_coprime_W337 449 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_457 : Nat.Prime 457 := (prime_iff_coprime_W337 457 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_461 : Nat.Prime 461 := (prime_iff_coprime_W337 461 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_463 : Nat.Prime 463 := (prime_iff_coprime_W337 463 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_479 : Nat.Prime 479 := (prime_iff_coprime_W337 479 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_487 : Nat.Prime 487 := (prime_iff_coprime_W337 487 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_491 : Nat.Prime 491 := (prime_iff_coprime_W337 491 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_509 : Nat.Prime 509 := (prime_iff_coprime_W337 509 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_521 : Nat.Prime 521 := (prime_iff_coprime_W337 521 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_523 : Nat.Prime 523 := (prime_iff_coprime_W337 523 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_547 : Nat.Prime 547 := (prime_iff_coprime_W337 547 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_563 : Nat.Prime 563 := (prime_iff_coprime_W337 563 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_569 : Nat.Prime 569 := (prime_iff_coprime_W337 569 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_571 : Nat.Prime 571 := (prime_iff_coprime_W337 571 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_577 : Nat.Prime 577 := (prime_iff_coprime_W337 577 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_587 : Nat.Prime 587 := (prime_iff_coprime_W337 587 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_593 : Nat.Prime 593 := (prime_iff_coprime_W337 593 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_607 : Nat.Prime 607 := (prime_iff_coprime_W337 607 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_613 : Nat.Prime 613 := (prime_iff_coprime_W337 613 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_617 : Nat.Prime 617 := (prime_iff_coprime_W337 617 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_619 : Nat.Prime 619 := (prime_iff_coprime_W337 619 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_631 : Nat.Prime 631 := (prime_iff_coprime_W337 631 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_641 : Nat.Prime 641 := (prime_iff_coprime_W337 641 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_643 : Nat.Prime 643 := (prime_iff_coprime_W337 643 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_659 : Nat.Prime 659 := (prime_iff_coprime_W337 659 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_673 : Nat.Prime 673 := (prime_iff_coprime_W337 673 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_701 : Nat.Prime 701 := (prime_iff_coprime_W337 701 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_709 : Nat.Prime 709 := (prime_iff_coprime_W337 709 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_719 : Nat.Prime 719 := (prime_iff_coprime_W337 719 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_727 : Nat.Prime 727 := (prime_iff_coprime_W337 727 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_733 : Nat.Prime 733 := (prime_iff_coprime_W337 733 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_743 : Nat.Prime 743 := (prime_iff_coprime_W337 743 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_751 : Nat.Prime 751 := (prime_iff_coprime_W337 751 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_773 : Nat.Prime 773 := (prime_iff_coprime_W337 773 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_787 : Nat.Prime 787 := (prime_iff_coprime_W337 787 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_809 : Nat.Prime 809 := (prime_iff_coprime_W337 809 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_811 : Nat.Prime 811 := (prime_iff_coprime_W337 811 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_821 : Nat.Prime 821 := (prime_iff_coprime_W337 821 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_823 : Nat.Prime 823 := (prime_iff_coprime_W337 823 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_827 : Nat.Prime 827 := (prime_iff_coprime_W337 827 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_839 : Nat.Prime 839 := (prime_iff_coprime_W337 839 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_853 : Nat.Prime 853 := (prime_iff_coprime_W337 853 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_863 : Nat.Prime 863 := (prime_iff_coprime_W337 863 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_877 : Nat.Prime 877 := (prime_iff_coprime_W337 877 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_881 : Nat.Prime 881 := (prime_iff_coprime_W337 881 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_883 : Nat.Prime 883 := (prime_iff_coprime_W337 883 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_907 : Nat.Prime 907 := (prime_iff_coprime_W337 907 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_911 : Nat.Prime 911 := (prime_iff_coprime_W337 911 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_929 : Nat.Prime 929 := (prime_iff_coprime_W337 929 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_937 : Nat.Prime 937 := (prime_iff_coprime_W337 937 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_941 : Nat.Prime 941 := (prime_iff_coprime_W337 941 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_953 : Nat.Prime 953 := (prime_iff_coprime_W337 953 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_971 : Nat.Prime 971 := (prime_iff_coprime_W337 971 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_983 : Nat.Prime 983 := (prime_iff_coprime_W337 983 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_991 : Nat.Prime 991 := (prime_iff_coprime_W337 991 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_997 : Nat.Prime 997 := (prime_iff_coprime_W337 997 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1009 : Nat.Prime 1009 := (prime_iff_coprime_W337 1009 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1021 : Nat.Prime 1021 := (prime_iff_coprime_W337 1021 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1031 : Nat.Prime 1031 := (prime_iff_coprime_W337 1031 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1033 : Nat.Prime 1033 := (prime_iff_coprime_W337 1033 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1039 : Nat.Prime 1039 := (prime_iff_coprime_W337 1039 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1063 : Nat.Prime 1063 := (prime_iff_coprime_W337 1063 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1087 : Nat.Prime 1087 := (prime_iff_coprime_W337 1087 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1103 : Nat.Prime 1103 := (prime_iff_coprime_W337 1103 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1123 : Nat.Prime 1123 := (prime_iff_coprime_W337 1123 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1153 : Nat.Prime 1153 := (prime_iff_coprime_W337 1153 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1181 : Nat.Prime 1181 := (prime_iff_coprime_W337 1181 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1193 : Nat.Prime 1193 := (prime_iff_coprime_W337 1193 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1201 : Nat.Prime 1201 := (prime_iff_coprime_W337 1201 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1213 : Nat.Prime 1213 := (prime_iff_coprime_W337 1213 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1217 : Nat.Prime 1217 := (prime_iff_coprime_W337 1217 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1229 : Nat.Prime 1229 := (prime_iff_coprime_W337 1229 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1237 : Nat.Prime 1237 := (prime_iff_coprime_W337 1237 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1249 : Nat.Prime 1249 := (prime_iff_coprime_W337 1249 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1277 : Nat.Prime 1277 := (prime_iff_coprime_W337 1277 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1279 : Nat.Prime 1279 := (prime_iff_coprime_W337 1279 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1283 : Nat.Prime 1283 := (prime_iff_coprime_W337 1283 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1301 : Nat.Prime 1301 := (prime_iff_coprime_W337 1301 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1307 : Nat.Prime 1307 := (prime_iff_coprime_W337 1307 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1327 : Nat.Prime 1327 := (prime_iff_coprime_W337 1327 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1361 : Nat.Prime 1361 := (prime_iff_coprime_W337 1361 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1399 : Nat.Prime 1399 := (prime_iff_coprime_W337 1399 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1409 : Nat.Prime 1409 := (prime_iff_coprime_W337 1409 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1433 : Nat.Prime 1433 := (prime_iff_coprime_W337 1433 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1439 : Nat.Prime 1439 := (prime_iff_coprime_W337 1439 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1447 : Nat.Prime 1447 := (prime_iff_coprime_W337 1447 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1471 : Nat.Prime 1471 := (prime_iff_coprime_W337 1471 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1481 : Nat.Prime 1481 := (prime_iff_coprime_W337 1481 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1489 : Nat.Prime 1489 := (prime_iff_coprime_W337 1489 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1499 : Nat.Prime 1499 := (prime_iff_coprime_W337 1499 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1531 : Nat.Prime 1531 := (prime_iff_coprime_W337 1531 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1549 : Nat.Prime 1549 := (prime_iff_coprime_W337 1549 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1559 : Nat.Prime 1559 := (prime_iff_coprime_W337 1559 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1567 : Nat.Prime 1567 := (prime_iff_coprime_W337 1567 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1571 : Nat.Prime 1571 := (prime_iff_coprime_W337 1571 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1583 : Nat.Prime 1583 := (prime_iff_coprime_W337 1583 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1619 : Nat.Prime 1619 := (prime_iff_coprime_W337 1619 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1627 : Nat.Prime 1627 := (prime_iff_coprime_W337 1627 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1637 : Nat.Prime 1637 := (prime_iff_coprime_W337 1637 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1657 : Nat.Prime 1657 := (prime_iff_coprime_W337 1657 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1667 : Nat.Prime 1667 := (prime_iff_coprime_W337 1667 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1693 : Nat.Prime 1693 := (prime_iff_coprime_W337 1693 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1697 : Nat.Prime 1697 := (prime_iff_coprime_W337 1697 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1709 : Nat.Prime 1709 := (prime_iff_coprime_W337 1709 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1723 : Nat.Prime 1723 := (prime_iff_coprime_W337 1723 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1741 : Nat.Prime 1741 := (prime_iff_coprime_W337 1741 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1747 : Nat.Prime 1747 := (prime_iff_coprime_W337 1747 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1753 : Nat.Prime 1753 := (prime_iff_coprime_W337 1753 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1831 : Nat.Prime 1831 := (prime_iff_coprime_W337 1831 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1861 : Nat.Prime 1861 := (prime_iff_coprime_W337 1861 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1879 : Nat.Prime 1879 := (prime_iff_coprime_W337 1879 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1889 : Nat.Prime 1889 := (prime_iff_coprime_W337 1889 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1901 : Nat.Prime 1901 := (prime_iff_coprime_W337 1901 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1931 : Nat.Prime 1931 := (prime_iff_coprime_W337 1931 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1933 : Nat.Prime 1933 := (prime_iff_coprime_W337 1933 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1949 : Nat.Prime 1949 := (prime_iff_coprime_W337 1949 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1951 : Nat.Prime 1951 := (prime_iff_coprime_W337 1951 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1973 : Nat.Prime 1973 := (prime_iff_coprime_W337 1973 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_1993 : Nat.Prime 1993 := (prime_iff_coprime_W337 1993 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2003 : Nat.Prime 2003 := (prime_iff_coprime_W337 2003 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2063 : Nat.Prime 2063 := (prime_iff_coprime_W337 2063 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2069 : Nat.Prime 2069 := (prime_iff_coprime_W337 2069 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2137 : Nat.Prime 2137 := (prime_iff_coprime_W337 2137 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2141 : Nat.Prime 2141 := (prime_iff_coprime_W337 2141 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2179 : Nat.Prime 2179 := (prime_iff_coprime_W337 2179 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2221 : Nat.Prime 2221 := (prime_iff_coprime_W337 2221 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2237 : Nat.Prime 2237 := (prime_iff_coprime_W337 2237 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2239 : Nat.Prime 2239 := (prime_iff_coprime_W337 2239 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2243 : Nat.Prime 2243 := (prime_iff_coprime_W337 2243 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2269 : Nat.Prime 2269 := (prime_iff_coprime_W337 2269 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2281 : Nat.Prime 2281 := (prime_iff_coprime_W337 2281 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2297 : Nat.Prime 2297 := (prime_iff_coprime_W337 2297 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2309 : Nat.Prime 2309 := (prime_iff_coprime_W337 2309 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2333 : Nat.Prime 2333 := (prime_iff_coprime_W337 2333 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2341 : Nat.Prime 2341 := (prime_iff_coprime_W337 2341 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2351 : Nat.Prime 2351 := (prime_iff_coprime_W337 2351 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2377 : Nat.Prime 2377 := (prime_iff_coprime_W337 2377 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2383 : Nat.Prime 2383 := (prime_iff_coprime_W337 2383 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2389 : Nat.Prime 2389 := (prime_iff_coprime_W337 2389 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2399 : Nat.Prime 2399 := (prime_iff_coprime_W337 2399 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2417 : Nat.Prime 2417 := (prime_iff_coprime_W337 2417 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2437 : Nat.Prime 2437 := (prime_iff_coprime_W337 2437 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2467 : Nat.Prime 2467 := (prime_iff_coprime_W337 2467 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2473 : Nat.Prime 2473 := (prime_iff_coprime_W337 2473 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2477 : Nat.Prime 2477 := (prime_iff_coprime_W337 2477 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2503 : Nat.Prime 2503 := (prime_iff_coprime_W337 2503 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2521 : Nat.Prime 2521 := (prime_iff_coprime_W337 2521 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2531 : Nat.Prime 2531 := (prime_iff_coprime_W337 2531 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2579 : Nat.Prime 2579 := (prime_iff_coprime_W337 2579 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2609 : Nat.Prime 2609 := (prime_iff_coprime_W337 2609 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2617 : Nat.Prime 2617 := (prime_iff_coprime_W337 2617 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2699 : Nat.Prime 2699 := (prime_iff_coprime_W337 2699 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2843 : Nat.Prime 2843 := (prime_iff_coprime_W337 2843 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2861 : Nat.Prime 2861 := (prime_iff_coprime_W337 2861 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2909 : Nat.Prime 2909 := (prime_iff_coprime_W337 2909 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2917 : Nat.Prime 2917 := (prime_iff_coprime_W337 2917 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2927 : Nat.Prime 2927 := (prime_iff_coprime_W337 2927 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_2971 : Nat.Prime 2971 := (prime_iff_coprime_W337 2971 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3083 : Nat.Prime 3083 := (prime_iff_coprime_W337 3083 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3137 : Nat.Prime 3137 := (prime_iff_coprime_W337 3137 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3169 : Nat.Prime 3169 := (prime_iff_coprime_W337 3169 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3187 : Nat.Prime 3187 := (prime_iff_coprime_W337 3187 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3191 : Nat.Prime 3191 := (prime_iff_coprime_W337 3191 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3217 : Nat.Prime 3217 := (prime_iff_coprime_W337 3217 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3271 : Nat.Prime 3271 := (prime_iff_coprime_W337 3271 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3319 : Nat.Prime 3319 := (prime_iff_coprime_W337 3319 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3343 : Nat.Prime 3343 := (prime_iff_coprime_W337 3343 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3373 : Nat.Prime 3373 := (prime_iff_coprime_W337 3373 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3389 : Nat.Prime 3389 := (prime_iff_coprime_W337 3389 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3533 : Nat.Prime 3533 := (prime_iff_coprime_W337 3533 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3541 : Nat.Prime 3541 := (prime_iff_coprime_W337 3541 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3557 : Nat.Prime 3557 := (prime_iff_coprime_W337 3557 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3583 : Nat.Prime 3583 := (prime_iff_coprime_W337 3583 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3623 : Nat.Prime 3623 := (prime_iff_coprime_W337 3623 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3671 : Nat.Prime 3671 := (prime_iff_coprime_W337 3671 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3677 : Nat.Prime 3677 := (prime_iff_coprime_W337 3677 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3733 : Nat.Prime 3733 := (prime_iff_coprime_W337 3733 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3797 : Nat.Prime 3797 := (prime_iff_coprime_W337 3797 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3853 : Nat.Prime 3853 := (prime_iff_coprime_W337 3853 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3911 : Nat.Prime 3911 := (prime_iff_coprime_W337 3911 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_3931 : Nat.Prime 3931 := (prime_iff_coprime_W337 3931 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4013 : Nat.Prime 4013 := (prime_iff_coprime_W337 4013 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4019 : Nat.Prime 4019 := (prime_iff_coprime_W337 4019 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4111 : Nat.Prime 4111 := (prime_iff_coprime_W337 4111 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4159 : Nat.Prime 4159 := (prime_iff_coprime_W337 4159 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4201 : Nat.Prime 4201 := (prime_iff_coprime_W337 4201 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4229 : Nat.Prime 4229 := (prime_iff_coprime_W337 4229 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4297 : Nat.Prime 4297 := (prime_iff_coprime_W337 4297 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4423 : Nat.Prime 4423 := (prime_iff_coprime_W337 4423 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4483 : Nat.Prime 4483 := (prime_iff_coprime_W337 4483 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4549 : Nat.Prime 4549 := (prime_iff_coprime_W337 4549 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4583 : Nat.Prime 4583 := (prime_iff_coprime_W337 4583 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4591 : Nat.Prime 4591 := (prime_iff_coprime_W337 4591 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4637 : Nat.Prime 4637 := (prime_iff_coprime_W337 4637 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4733 : Nat.Prime 4733 := (prime_iff_coprime_W337 4733 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_4759 : Nat.Prime 4759 := (prime_iff_coprime_W337 4759 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5101 : Nat.Prime 5101 := (prime_iff_coprime_W337 5101 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5167 : Nat.Prime 5167 := (prime_iff_coprime_W337 5167 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5273 : Nat.Prime 5273 := (prime_iff_coprime_W337 5273 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5279 : Nat.Prime 5279 := (prime_iff_coprime_W337 5279 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5347 : Nat.Prime 5347 := (prime_iff_coprime_W337 5347 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5351 : Nat.Prime 5351 := (prime_iff_coprime_W337 5351 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5441 : Nat.Prime 5441 := (prime_iff_coprime_W337 5441 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5449 : Nat.Prime 5449 := (prime_iff_coprime_W337 5449 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5471 : Nat.Prime 5471 := (prime_iff_coprime_W337 5471 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5501 : Nat.Prime 5501 := (prime_iff_coprime_W337 5501 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5557 : Nat.Prime 5557 := (prime_iff_coprime_W337 5557 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5569 : Nat.Prime 5569 := (prime_iff_coprime_W337 5569 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5591 : Nat.Prime 5591 := (prime_iff_coprime_W337 5591 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5623 : Nat.Prime 5623 := (prime_iff_coprime_W337 5623 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5647 : Nat.Prime 5647 := (prime_iff_coprime_W337 5647 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5669 : Nat.Prime 5669 := (prime_iff_coprime_W337 5669 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5851 : Nat.Prime 5851 := (prime_iff_coprime_W337 5851 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_5923 : Nat.Prime 5923 := (prime_iff_coprime_W337 5923 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6007 : Nat.Prime 6007 := (prime_iff_coprime_W337 6007 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6043 : Nat.Prime 6043 := (prime_iff_coprime_W337 6043 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6047 : Nat.Prime 6047 := (prime_iff_coprime_W337 6047 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6053 : Nat.Prime 6053 := (prime_iff_coprime_W337 6053 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6067 : Nat.Prime 6067 := (prime_iff_coprime_W337 6067 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6079 : Nat.Prime 6079 := (prime_iff_coprime_W337 6079 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6133 : Nat.Prime 6133 := (prime_iff_coprime_W337 6133 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6301 : Nat.Prime 6301 := (prime_iff_coprime_W337 6301 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6367 : Nat.Prime 6367 := (prime_iff_coprime_W337 6367 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6469 : Nat.Prime 6469 := (prime_iff_coprime_W337 6469 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6551 : Nat.Prime 6551 := (prime_iff_coprime_W337 6551 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6563 : Nat.Prime 6563 := (prime_iff_coprime_W337 6563 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6701 : Nat.Prime 6701 := (prime_iff_coprime_W337 6701 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6737 : Nat.Prime 6737 := (prime_iff_coprime_W337 6737 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6763 : Nat.Prime 6763 := (prime_iff_coprime_W337 6763 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6829 : Nat.Prime 6829 := (prime_iff_coprime_W337 6829 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6871 : Nat.Prime 6871 := (prime_iff_coprime_W337 6871 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_6899 : Nat.Prime 6899 := (prime_iff_coprime_W337 6899 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7069 : Nat.Prime 7069 := (prime_iff_coprime_W337 7069 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7109 : Nat.Prime 7109 := (prime_iff_coprime_W337 7109 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7213 : Nat.Prime 7213 := (prime_iff_coprime_W337 7213 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7253 : Nat.Prime 7253 := (prime_iff_coprime_W337 7253 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7307 : Nat.Prime 7307 := (prime_iff_coprime_W337 7307 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7393 : Nat.Prime 7393 := (prime_iff_coprime_W337 7393 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7433 : Nat.Prime 7433 := (prime_iff_coprime_W337 7433 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7499 : Nat.Prime 7499 := (prime_iff_coprime_W337 7499 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7541 : Nat.Prime 7541 := (prime_iff_coprime_W337 7541 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7753 : Nat.Prime 7753 := (prime_iff_coprime_W337 7753 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7829 : Nat.Prime 7829 := (prime_iff_coprime_W337 7829 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7927 : Nat.Prime 7927 := (prime_iff_coprime_W337 7927 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7949 : Nat.Prime 7949 := (prime_iff_coprime_W337 7949 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_7993 : Nat.Prime 7993 := (prime_iff_coprime_W337 7993 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_8069 : Nat.Prime 8069 := (prime_iff_coprime_W337 8069 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_8161 : Nat.Prime 8161 := (prime_iff_coprime_W337 8161 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_8597 : Nat.Prime 8597 := (prime_iff_coprime_W337 8597 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_8807 : Nat.Prime 8807 := (prime_iff_coprime_W337 8807 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_8849 : Nat.Prime 8849 := (prime_iff_coprime_W337 8849 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_9007 : Nat.Prime 9007 := (prime_iff_coprime_W337 9007 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_9067 : Nat.Prime 9067 := (prime_iff_coprime_W337 9067 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_9221 : Nat.Prime 9221 := (prime_iff_coprime_W337 9221 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_9403 : Nat.Prime 9403 := (prime_iff_coprime_W337 9403 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_9439 : Nat.Prime 9439 := (prime_iff_coprime_W337 9439 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_9643 : Nat.Prime 9643 := (prime_iff_coprime_W337 9643 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_9739 : Nat.Prime 9739 := (prime_iff_coprime_W337 9739 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_9887 : Nat.Prime 9887 := (prime_iff_coprime_W337 9887 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_9901 : Nat.Prime 9901 := (prime_iff_coprime_W337 9901 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_9967 : Nat.Prime 9967 := (prime_iff_coprime_W337 9967 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_10009 : Nat.Prime 10009 := (prime_iff_coprime_W337 10009 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_10151 : Nat.Prime 10151 := (prime_iff_coprime_W337 10151 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_10427 : Nat.Prime 10427 := (prime_iff_coprime_W337 10427 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_10567 : Nat.Prime 10567 := (prime_iff_coprime_W337 10567 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_10859 : Nat.Prime 10859 := (prime_iff_coprime_W337 10859 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_11213 : Nat.Prime 11213 := (prime_iff_coprime_W337 11213 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_11317 : Nat.Prime 11317 := (prime_iff_coprime_W337 11317 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_11447 : Nat.Prime 11447 := (prime_iff_coprime_W337 11447 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_11677 : Nat.Prime 11677 := (prime_iff_coprime_W337 11677 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_11827 : Nat.Prime 11827 := (prime_iff_coprime_W337 11827 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_12253 : Nat.Prime 12253 := (prime_iff_coprime_W337 12253 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_12547 : Nat.Prime 12547 := (prime_iff_coprime_W337 12547 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_12583 : Nat.Prime 12583 := (prime_iff_coprime_W337 12583 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_12763 : Nat.Prime 12763 := (prime_iff_coprime_W337 12763 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_13127 : Nat.Prime 13127 := (prime_iff_coprime_W337 13127 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_13331 : Nat.Prime 13331 := (prime_iff_coprime_W337 13331 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_13417 : Nat.Prime 13417 := (prime_iff_coprime_W337 13417 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_13421 : Nat.Prime 13421 := (prime_iff_coprime_W337 13421 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_13441 : Nat.Prime 13441 := (prime_iff_coprime_W337 13441 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_13679 : Nat.Prime 13679 := (prime_iff_coprime_W337 13679 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_13711 : Nat.Prime 13711 := (prime_iff_coprime_W337 13711 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_13751 : Nat.Prime 13751 := (prime_iff_coprime_W337 13751 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_13829 : Nat.Prime 13829 := (prime_iff_coprime_W337 13829 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_14281 : Nat.Prime 14281 := (prime_iff_coprime_W337 14281 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_14747 : Nat.Prime 14747 := (prime_iff_coprime_W337 14747 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_14753 : Nat.Prime 14753 := (prime_iff_coprime_W337 14753 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_14831 : Nat.Prime 14831 := (prime_iff_coprime_W337 14831 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_14887 : Nat.Prime 14887 := (prime_iff_coprime_W337 14887 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_14897 : Nat.Prime 14897 := (prime_iff_coprime_W337 14897 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_15061 : Nat.Prime 15061 := (prime_iff_coprime_W337 15061 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_15227 : Nat.Prime 15227 := (prime_iff_coprime_W337 15227 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_15467 : Nat.Prime 15467 := (prime_iff_coprime_W337 15467 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_15569 : Nat.Prime 15569 := (prime_iff_coprime_W337 15569 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_15787 : Nat.Prime 15787 := (prime_iff_coprime_W337 15787 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_15809 : Nat.Prime 15809 := (prime_iff_coprime_W337 15809 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_15937 : Nat.Prime 15937 := (prime_iff_coprime_W337 15937 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_16139 : Nat.Prime 16139 := (prime_iff_coprime_W337 16139 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_16183 : Nat.Prime 16183 := (prime_iff_coprime_W337 16183 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_16547 : Nat.Prime 16547 := (prime_iff_coprime_W337 16547 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_16561 : Nat.Prime 16561 := (prime_iff_coprime_W337 16561 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_17203 : Nat.Prime 17203 := (prime_iff_coprime_W337 17203 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_17231 : Nat.Prime 17231 := (prime_iff_coprime_W337 17231 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_17471 : Nat.Prime 17471 := (prime_iff_coprime_W337 17471 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_17749 : Nat.Prime 17749 := (prime_iff_coprime_W337 17749 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_17837 : Nat.Prime 17837 := (prime_iff_coprime_W337 17837 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_17839 : Nat.Prime 17839 := (prime_iff_coprime_W337 17839 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_18049 : Nat.Prime 18049 := (prime_iff_coprime_W337 18049 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_18133 : Nat.Prime 18133 := (prime_iff_coprime_W337 18133 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_18307 : Nat.Prime 18307 := (prime_iff_coprime_W337 18307 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_18367 : Nat.Prime 18367 := (prime_iff_coprime_W337 18367 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_18371 : Nat.Prime 18371 := (prime_iff_coprime_W337 18371 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_18379 : Nat.Prime 18379 := (prime_iff_coprime_W337 18379 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_18679 : Nat.Prime 18679 := (prime_iff_coprime_W337 18679 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_18899 : Nat.Prime 18899 := (prime_iff_coprime_W337 18899 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_18947 : Nat.Prime 18947 := (prime_iff_coprime_W337 18947 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_19031 : Nat.Prime 19031 := (prime_iff_coprime_W337 19031 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_19069 : Nat.Prime 19069 := (prime_iff_coprime_W337 19069 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_19403 : Nat.Prime 19403 := (prime_iff_coprime_W337 19403 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_19427 : Nat.Prime 19427 := (prime_iff_coprime_W337 19427 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_19661 : Nat.Prime 19661 := (prime_iff_coprime_W337 19661 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_20123 : Nat.Prime 20123 := (prime_iff_coprime_W337 20123 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_20147 : Nat.Prime 20147 := (prime_iff_coprime_W337 20147 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_20201 : Nat.Prime 20201 := (prime_iff_coprime_W337 20201 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_20641 : Nat.Prime 20641 := (prime_iff_coprime_W337 20641 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_20873 : Nat.Prime 20873 := (prime_iff_coprime_W337 20873 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_21193 : Nat.Prime 21193 := (prime_iff_coprime_W337 21193 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_21323 : Nat.Prime 21323 := (prime_iff_coprime_W337 21323 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_21937 : Nat.Prime 21937 := (prime_iff_coprime_W337 21937 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_22307 : Nat.Prime 22307 := (prime_iff_coprime_W337 22307 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_22739 : Nat.Prime 22739 := (prime_iff_coprime_W337 22739 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_23081 : Nat.Prime 23081 := (prime_iff_coprime_W337 23081 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_23131 : Nat.Prime 23131 := (prime_iff_coprime_W337 23131 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_23167 : Nat.Prime 23167 := (prime_iff_coprime_W337 23167 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_23203 : Nat.Prime 23203 := (prime_iff_coprime_W337 23203 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_23509 : Nat.Prime 23509 := (prime_iff_coprime_W337 23509 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_23767 : Nat.Prime 23767 := (prime_iff_coprime_W337 23767 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_23909 : Nat.Prime 23909 := (prime_iff_coprime_W337 23909 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_24203 : Nat.Prime 24203 := (prime_iff_coprime_W337 24203 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_24251 : Nat.Prime 24251 := (prime_iff_coprime_W337 24251 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_24481 : Nat.Prime 24481 := (prime_iff_coprime_W337 24481 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_25373 : Nat.Prime 25373 := (prime_iff_coprime_W337 25373 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_25411 : Nat.Prime 25411 := (prime_iff_coprime_W337 25411 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_25457 : Nat.Prime 25457 := (prime_iff_coprime_W337 25457 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_25463 : Nat.Prime 25463 := (prime_iff_coprime_W337 25463 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_25609 : Nat.Prime 25609 := (prime_iff_coprime_W337 25609 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_26153 : Nat.Prime 26153 := (prime_iff_coprime_W337 26153 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_26641 : Nat.Prime 26641 := (prime_iff_coprime_W337 26641 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_27011 : Nat.Prime 27011 := (prime_iff_coprime_W337 27011 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_27107 : Nat.Prime 27107 := (prime_iff_coprime_W337 27107 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_27197 : Nat.Prime 27197 := (prime_iff_coprime_W337 27197 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_27361 : Nat.Prime 27361 := (prime_iff_coprime_W337 27361 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_27917 : Nat.Prime 27917 := (prime_iff_coprime_W337 27917 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_27967 : Nat.Prime 27967 := (prime_iff_coprime_W337 27967 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_28111 : Nat.Prime 28111 := (prime_iff_coprime_W337 28111 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_28403 : Nat.Prime 28403 := (prime_iff_coprime_W337 28403 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_29221 : Nat.Prime 29221 := (prime_iff_coprime_W337 29221 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_29401 : Nat.Prime 29401 := (prime_iff_coprime_W337 29401 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_29437 : Nat.Prime 29437 := (prime_iff_coprime_W337 29437 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_29527 : Nat.Prime 29527 := (prime_iff_coprime_W337 29527 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_29753 : Nat.Prime 29753 := (prime_iff_coprime_W337 29753 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_30029 : Nat.Prime 30029 := (prime_iff_coprime_W337 30029 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_30137 : Nat.Prime 30137 := (prime_iff_coprime_W337 30137 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_30539 : Nat.Prime 30539 := (prime_iff_coprime_W337 30539 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_30977 : Nat.Prime 30977 := (prime_iff_coprime_W337 30977 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_31277 : Nat.Prime 31277 := (prime_iff_coprime_W337 31277 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_31333 : Nat.Prime 31333 := (prime_iff_coprime_W337 31333 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_31379 : Nat.Prime 31379 := (prime_iff_coprime_W337 31379 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_31627 : Nat.Prime 31627 := (prime_iff_coprime_W337 31627 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_31891 : Nat.Prime 31891 := (prime_iff_coprime_W337 31891 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_32411 : Nat.Prime 32411 := (prime_iff_coprime_W337 32411 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_33091 : Nat.Prime 33091 := (prime_iff_coprime_W337 33091 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_33343 : Nat.Prime 33343 := (prime_iff_coprime_W337 33343 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_34019 : Nat.Prime 34019 := (prime_iff_coprime_W337 34019 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_35149 : Nat.Prime 35149 := (prime_iff_coprime_W337 35149 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_35447 : Nat.Prime 35447 := (prime_iff_coprime_W337 35447 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_35677 : Nat.Prime 35677 := (prime_iff_coprime_W337 35677 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_37493 : Nat.Prime 37493 := (prime_iff_coprime_W337 37493 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_37649 : Nat.Prime 37649 := (prime_iff_coprime_W337 37649 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_38149 : Nat.Prime 38149 := (prime_iff_coprime_W337 38149 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_38177 : Nat.Prime 38177 := (prime_iff_coprime_W337 38177 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_38197 : Nat.Prime 38197 := (prime_iff_coprime_W337 38197 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_38371 : Nat.Prime 38371 := (prime_iff_coprime_W337 38371 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_38977 : Nat.Prime 38977 := (prime_iff_coprime_W337 38977 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_39229 : Nat.Prime 39229 := (prime_iff_coprime_W337 39229 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_39607 : Nat.Prime 39607 := (prime_iff_coprime_W337 39607 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_43313 : Nat.Prime 43313 := (prime_iff_coprime_W337 43313 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_43609 : Nat.Prime 43609 := (prime_iff_coprime_W337 43609 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_44389 : Nat.Prime 44389 := (prime_iff_coprime_W337 44389 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_45691 : Nat.Prime 45691 := (prime_iff_coprime_W337 45691 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_45959 : Nat.Prime 45959 := (prime_iff_coprime_W337 45959 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_46477 : Nat.Prime 46477 := (prime_iff_coprime_W337 46477 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_46817 : Nat.Prime 46817 := (prime_iff_coprime_W337 46817 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_46867 : Nat.Prime 46867 := (prime_iff_coprime_W337 46867 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_46933 : Nat.Prime 46933 := (prime_iff_coprime_W337 46933 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_47303 : Nat.Prime 47303 := (prime_iff_coprime_W337 47303 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_47857 : Nat.Prime 47857 := (prime_iff_coprime_W337 47857 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_48437 : Nat.Prime 48437 := (prime_iff_coprime_W337 48437 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_48491 : Nat.Prime 48491 := (prime_iff_coprime_W337 48491 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_48847 : Nat.Prime 48847 := (prime_iff_coprime_W337 48847 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_49613 : Nat.Prime 49613 := (prime_iff_coprime_W337 49613 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_49789 : Nat.Prime 49789 := (prime_iff_coprime_W337 49789 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_49993 : Nat.Prime 49993 := (prime_iff_coprime_W337 49993 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_50047 : Nat.Prime 50047 := (prime_iff_coprime_W337 50047 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_52999 : Nat.Prime 52999 := (prime_iff_coprime_W337 52999 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_53231 : Nat.Prime 53231 := (prime_iff_coprime_W337 53231 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_53819 : Nat.Prime 53819 := (prime_iff_coprime_W337 53819 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_55469 : Nat.Prime 55469 := (prime_iff_coprime_W337 55469 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_55609 : Nat.Prime 55609 := (prime_iff_coprime_W337 55609 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_55717 : Nat.Prime 55717 := (prime_iff_coprime_W337 55717 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_56999 : Nat.Prime 56999 := (prime_iff_coprime_W337 56999 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_57221 : Nat.Prime 57221 := (prime_iff_coprime_W337 57221 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_57467 : Nat.Prime 57467 := (prime_iff_coprime_W337 57467 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_58477 : Nat.Prime 58477 := (prime_iff_coprime_W337 58477 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_59669 : Nat.Prime 59669 := (prime_iff_coprime_W337 59669 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_60427 : Nat.Prime 60427 := (prime_iff_coprime_W337 60427 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_60961 : Nat.Prime 60961 := (prime_iff_coprime_W337 60961 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_61553 : Nat.Prime 61553 := (prime_iff_coprime_W337 61553 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_61933 : Nat.Prime 61933 := (prime_iff_coprime_W337 61933 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_62639 : Nat.Prime 62639 := (prime_iff_coprime_W337 62639 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_63761 : Nat.Prime 63761 := (prime_iff_coprime_W337 63761 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_63803 : Nat.Prime 63803 := (prime_iff_coprime_W337 63803 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_64283 : Nat.Prime 64283 := (prime_iff_coprime_W337 64283 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_66361 : Nat.Prime 66361 := (prime_iff_coprime_W337 66361 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_68909 : Nat.Prime 68909 := (prime_iff_coprime_W337 68909 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_69341 : Nat.Prime 69341 := (prime_iff_coprime_W337 69341 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_70571 : Nat.Prime 70571 := (prime_iff_coprime_W337 70571 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_71399 : Nat.Prime 71399 := (prime_iff_coprime_W337 71399 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_74167 : Nat.Prime 74167 := (prime_iff_coprime_W337 74167 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_75931 : Nat.Prime 75931 := (prime_iff_coprime_W337 75931 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_80341 : Nat.Prime 80341 := (prime_iff_coprime_W337 80341 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_84211 : Nat.Prime 84211 := (prime_iff_coprime_W337 84211 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_85639 : Nat.Prime 85639 := (prime_iff_coprime_W337 85639 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_90199 : Nat.Prime 90199 := (prime_iff_coprime_W337 90199 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_91129 : Nat.Prime 91129 := (prime_iff_coprime_W337 91129 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_91163 : Nat.Prime 91163 := (prime_iff_coprime_W337 91163 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_91957 : Nat.Prime 91957 := (prime_iff_coprime_W337 91957 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_95869 : Nat.Prime 95869 := (prime_iff_coprime_W337 95869 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_98533 : Nat.Prime 98533 := (prime_iff_coprime_W337 98533 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_98893 : Nat.Prime 98893 := (prime_iff_coprime_W337 98893 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_99317 : Nat.Prime 99317 := (prime_iff_coprime_W337 99317 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_101917 : Nat.Prime 101917 := (prime_iff_coprime_W337 101917 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_101929 : Nat.Prime 101929 := (prime_iff_coprime_W337 101929 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_102679 : Nat.Prime 102679 := (prime_iff_coprime_W337 102679 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_105533 : Nat.Prime 105533 := (prime_iff_coprime_W337 105533 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_105601 : Nat.Prime 105601 := (prime_iff_coprime_W337 105601 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_108463 : Nat.Prime 108463 := (prime_iff_coprime_W337 108463 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_109049 : Nat.Prime 109049 := (prime_iff_coprime_W337 109049 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_111149 : Nat.Prime 111149 := (prime_iff_coprime_W337 111149 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_112237 : Nat.Prime 112237 := (prime_iff_coprime_W337 112237 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_112303 : Nat.Prime 112303 := (prime_iff_coprime_W337 112303 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_113371 : Nat.Prime 113371 := (prime_iff_coprime_W337 113371 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_114319 : Nat.Prime 114319 := (prime_iff_coprime_W337 114319 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_114343 : Nat.Prime 114343 := (prime_iff_coprime_W337 114343 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_116827 : Nat.Prime 116827 := (prime_iff_coprime_W337 116827 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_117979 : Nat.Prime 117979 := (prime_iff_coprime_W337 117979 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_118411 : Nat.Prime 118411 := (prime_iff_coprime_W337 118411 (by omega) (by omega)).mpr (by decide)
private theorem p_sm_118931 : Nat.Prime 118931 := (prime_iff_coprime_W337 118931 (by omega) (by omega)).mpr (by decide)
private theorem p_lg_120563 : Nat.Prime 120563 := lower_lucas 120563 17 2 [2, 13, 4637] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_4637 prNil))) (by decide)
private theorem p_lg_120941 : Nat.Prime 120941 := lower_lucas 120941 17 2 [2, 5, 6047] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_6047 prNil))) (by decide)
private theorem p_lg_121921 : Nat.Prime 121921 := lower_lucas 121921 17 11 [2, 3, 5, 127] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_127 prNil)))) (by decide)
private theorem p_lg_123113 : Nat.Prime 123113 := lower_lucas 123113 17 3 [2, 11, 1399] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_1399 prNil))) (by decide)
private theorem p_lg_123517 : Nat.Prime 123517 := lower_lucas 123517 17 2 [2, 3, 47, 73] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_47 (prCons p_sm_73 prNil)))) (by decide)
private theorem p_lg_123707 : Nat.Prime 123707 := lower_lucas 123707 17 2 [2, 11, 5623] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_5623 prNil))) (by decide)
private theorem p_lg_125471 : Nat.Prime 125471 := lower_lucas 125471 17 11 [2, 5, 12547] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_12547 prNil))) (by decide)
private theorem p_lg_126199 : Nat.Prime 126199 := lower_lucas 126199 17 3 [2, 3, 19, 41] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_sm_41 prNil)))) (by decide)
private theorem p_lg_127607 : Nat.Prime 127607 := lower_lucas 127607 17 5 [2, 63803] (prCons p_sm_2 (prCons p_sm_63803 prNil)) (by decide)
private theorem p_lg_130649 : Nat.Prime 130649 := lower_lucas 130649 17 3 [2, 7, 2333] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_2333 prNil))) (by decide)
private theorem p_lg_132361 : Nat.Prime 132361 := lower_lucas 132361 18 7 [2, 3, 5, 1103] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_1103 prNil)))) (by decide)
private theorem p_lg_132887 : Nat.Prime 132887 := lower_lucas 132887 18 5 [2, 13, 19, 269] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_19 (prCons p_sm_269 prNil)))) (by decide)
private theorem p_lg_135329 : Nat.Prime 135329 := lower_lucas 135329 18 3 [2, 4229] (prCons p_sm_2 (prCons p_sm_4229 prNil)) (by decide)
private theorem p_lg_135593 : Nat.Prime 135593 := lower_lucas 135593 18 3 [2, 17, 997] (prCons p_sm_2 (prCons p_sm_17 (prCons p_sm_997 prNil))) (by decide)
private theorem p_lg_142799 : Nat.Prime 142799 := lower_lucas 142799 18 13 [2, 71399] (prCons p_sm_2 (prCons p_sm_71399 prNil)) (by decide)
private theorem p_lg_146941 : Nat.Prime 146941 := lower_lucas 146941 18 6 [2, 3, 5, 31, 79] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_31 (prCons p_sm_79 prNil))))) (by decide)
private theorem p_lg_149033 : Nat.Prime 149033 := lower_lucas 149033 18 3 [2, 13, 1433] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_1433 prNil))) (by decide)
private theorem p_lg_153997 : Nat.Prime 153997 := lower_lucas 153997 18 2 [2, 3, 41, 313] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_313 prNil)))) (by decide)
private theorem p_lg_154927 : Nat.Prime 154927 := lower_lucas 154927 18 3 [2, 3, 19, 151] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_sm_151 prNil)))) (by decide)
private theorem p_lg_156511 : Nat.Prime 156511 := lower_lucas 156511 18 3 [2, 3, 5, 37, 47] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_37 (prCons p_sm_47 prNil))))) (by decide)
private theorem p_lg_159199 : Nat.Prime 159199 := lower_lucas 159199 18 12 [2, 3, 13, 157] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_157 prNil)))) (by decide)
private theorem p_lg_162713 : Nat.Prime 162713 := lower_lucas 162713 18 3 [2, 11, 43] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_43 prNil))) (by decide)
private theorem p_lg_163601 : Nat.Prime 163601 := lower_lucas 163601 18 6 [2, 5, 409] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_409 prNil))) (by decide)
private theorem p_lg_165173 : Nat.Prime 165173 := lower_lucas 165173 18 2 [2, 7, 17, 347] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_17 (prCons p_sm_347 prNil)))) (by decide)
private theorem p_lg_168913 : Nat.Prime 168913 := lower_lucas 168913 18 11 [2, 3, 17, 23] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_23 prNil)))) (by decide)
private theorem p_lg_170389 : Nat.Prime 170389 := lower_lucas 170389 18 2 [2, 3, 4733] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_4733 prNil))) (by decide)
private theorem p_lg_171539 : Nat.Prime 171539 := lower_lucas 171539 18 2 [2, 199, 431] (prCons p_sm_2 (prCons p_sm_199 (prCons p_sm_431 prNil))) (by decide)
private theorem p_lg_171881 : Nat.Prime 171881 := lower_lucas 171881 18 3 [2, 5, 4297] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_4297 prNil))) (by decide)
private theorem p_lg_178333 : Nat.Prime 178333 := lower_lucas 178333 18 5 [2, 3, 7, 11, 193] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_193 prNil))))) (by decide)
private theorem p_lg_183191 : Nat.Prime 183191 := lower_lucas 183191 18 7 [2, 5, 7, 2617] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_2617 prNil)))) (by decide)
private theorem p_lg_184241 : Nat.Prime 184241 := lower_lucas 184241 18 3 [2, 5, 7, 47] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_47 prNil)))) (by decide)
private theorem p_lg_184649 : Nat.Prime 184649 := lower_lucas 184649 18 3 [2, 23081] (prCons p_sm_2 (prCons p_sm_23081 prNil)) (by decide)
private theorem p_lg_185767 : Nat.Prime 185767 := lower_lucas 185767 18 3 [2, 3, 7, 4423] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_4423 prNil)))) (by decide)
private theorem p_lg_187897 : Nat.Prime 187897 := lower_lucas 187897 18 7 [2, 3, 7829] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7829 prNil))) (by decide)
private theorem p_lg_191999 : Nat.Prime 191999 := lower_lucas 191999 18 11 [2, 17, 5647] (prCons p_sm_2 (prCons p_sm_17 (prCons p_sm_5647 prNil))) (by decide)
private theorem p_lg_195977 : Nat.Prime 195977 := lower_lucas 195977 18 3 [2, 11, 17, 131] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_17 (prCons p_sm_131 prNil)))) (by decide)
private theorem p_lg_199811 : Nat.Prime 199811 := lower_lucas 199811 18 6 [2, 5, 13, 29, 53] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_13 (prCons p_sm_29 (prCons p_sm_53 prNil))))) (by decide)
private theorem p_lg_202357 : Nat.Prime 202357 := lower_lucas 202357 18 2 [2, 3, 7, 11, 73] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_73 prNil))))) (by decide)
private theorem p_lg_204667 : Nat.Prime 204667 := lower_lucas 204667 18 11 [2, 3, 7, 11, 443] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_443 prNil))))) (by decide)
private theorem p_lg_205081 : Nat.Prime 205081 := lower_lucas 205081 18 11 [2, 3, 5, 1709] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_1709 prNil)))) (by decide)
private theorem p_lg_209221 : Nat.Prime 209221 := lower_lucas 209221 18 7 [2, 3, 5, 11, 317] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_317 prNil))))) (by decide)
private theorem p_lg_211039 : Nat.Prime 211039 := lower_lucas 211039 18 3 [2, 3, 17, 2069] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_2069 prNil)))) (by decide)
private theorem p_lg_211889 : Nat.Prime 211889 := lower_lucas 211889 18 3 [2, 17, 19, 41] (prCons p_sm_2 (prCons p_sm_17 (prCons p_sm_19 (prCons p_sm_41 prNil)))) (by decide)
private theorem p_lg_214069 : Nat.Prime 214069 := lower_lucas 214069 18 2 [2, 3, 17839] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17839 prNil))) (by decide)
private theorem p_lg_214729 : Nat.Prime 214729 := lower_lucas 214729 18 13 [2, 3, 23, 389] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_23 (prCons p_sm_389 prNil)))) (by decide)
private theorem p_lg_219937 : Nat.Prime 219937 := lower_lucas 219937 18 5 [2, 3, 29, 79] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_29 (prCons p_sm_79 prNil)))) (by decide)
private theorem p_lg_221327 : Nat.Prime 221327 := lower_lucas 221327 18 5 [2, 7, 15809] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_15809 prNil))) (by decide)
private theorem p_lg_225809 : Nat.Prime 225809 := lower_lucas 225809 18 3 [2, 11, 1283] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_1283 prNil))) (by decide)
private theorem p_lg_238729 : Nat.Prime 238729 := lower_lucas 238729 18 11 [2, 3, 7, 29] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_29 prNil)))) (by decide)
private theorem p_lg_238879 : Nat.Prime 238879 := lower_lucas 238879 18 3 [2, 3, 23, 577] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_23 (prCons p_sm_577 prNil)))) (by decide)
private theorem p_lg_243953 : Nat.Prime 243953 := lower_lucas 243953 18 3 [2, 79, 193] (prCons p_sm_2 (prCons p_sm_79 (prCons p_sm_193 prNil))) (by decide)
private theorem p_lg_245977 : Nat.Prime 245977 := lower_lucas 245977 18 5 [2, 3, 37, 277] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_sm_277 prNil)))) (by decide)
private theorem p_lg_246689 : Nat.Prime 246689 := lower_lucas 246689 18 3 [2, 13, 593] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_593 prNil))) (by decide)
private theorem p_lg_253661 : Nat.Prime 253661 := lower_lucas 253661 18 3 [2, 5, 11, 1153] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_1153 prNil)))) (by decide)
private theorem p_lg_254141 : Nat.Prime 254141 := lower_lucas 254141 18 2 [2, 5, 97, 131] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_97 (prCons p_sm_131 prNil)))) (by decide)
private theorem p_lg_254911 : Nat.Prime 254911 := lower_lucas 254911 18 3 [2, 3, 5, 29, 293] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_29 (prCons p_sm_293 prNil))))) (by decide)
private theorem p_lg_258197 : Nat.Prime 258197 := lower_lucas 258197 18 2 [2, 17, 3797] (prCons p_sm_2 (prCons p_sm_17 (prCons p_sm_3797 prNil))) (by decide)
private theorem p_lg_264893 : Nat.Prime 264893 := lower_lucas 264893 19 2 [2, 47, 1409] (prCons p_sm_2 (prCons p_sm_47 (prCons p_sm_1409 prNil))) (by decide)
private theorem p_lg_266411 : Nat.Prime 266411 := lower_lucas 266411 19 10 [2, 5, 26641] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_26641 prNil))) (by decide)
private theorem p_lg_266801 : Nat.Prime 266801 := lower_lucas 266801 19 3 [2, 5, 23, 29] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_23 (prCons p_sm_29 prNil)))) (by decide)
private theorem p_lg_267551 : Nat.Prime 267551 := lower_lucas 267551 19 13 [2, 5, 5351] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_5351 prNil))) (by decide)
private theorem p_lg_274837 : Nat.Prime 274837 := lower_lucas 274837 19 2 [2, 3, 37, 619] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_sm_619 prNil)))) (by decide)
private theorem p_lg_275741 : Nat.Prime 275741 := lower_lucas 275741 19 2 [2, 5, 17, 811] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_17 (prCons p_sm_811 prNil)))) (by decide)
private theorem p_lg_276827 : Nat.Prime 276827 := lower_lucas 276827 19 2 [2, 11, 12583] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_12583 prNil))) (by decide)
private theorem p_lg_280253 : Nat.Prime 280253 := lower_lucas 280253 19 2 [2, 7, 10009] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_10009 prNil))) (by decide)
private theorem p_lg_281251 : Nat.Prime 281251 := lower_lucas 281251 19 11 [2, 3, 5] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 prNil))) (by decide)
private theorem p_lg_282059 : Nat.Prime 282059 := lower_lucas 282059 19 6 [2, 7, 20147] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_20147 prNil))) (by decide)
private theorem p_lg_282881 : Nat.Prime 282881 := lower_lucas 282881 19 3 [2, 5, 13, 17] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_13 (prCons p_sm_17 prNil)))) (by decide)
private theorem p_lg_285599 : Nat.Prime 285599 := lower_lucas 285599 19 13 [2, 142799] (prCons p_sm_2 (prCons p_lg_142799 prNil)) (by decide)
private theorem p_lg_291013 : Nat.Prime 291013 := lower_lucas 291013 19 5 [2, 3, 24251] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_24251 prNil))) (by decide)
private theorem p_lg_299011 : Nat.Prime 299011 := lower_lucas 299011 19 2 [2, 3, 5, 9967] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_9967 prNil)))) (by decide)
private theorem p_lg_316769 : Nat.Prime 316769 := lower_lucas 316769 19 3 [2, 19, 521] (prCons p_sm_2 (prCons p_sm_19 (prCons p_sm_521 prNil))) (by decide)
private theorem p_lg_316907 : Nat.Prime 316907 := lower_lucas 316907 19 2 [2, 193, 821] (prCons p_sm_2 (prCons p_sm_193 (prCons p_sm_821 prNil))) (by decide)
private theorem p_lg_319387 : Nat.Prime 319387 := lower_lucas 319387 19 2 [2, 3, 53231] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_53231 prNil))) (by decide)
private theorem p_lg_320927 : Nat.Prime 320927 := lower_lucas 320927 19 5 [2, 17, 9439] (prCons p_sm_2 (prCons p_sm_17 (prCons p_sm_9439 prNil))) (by decide)
private theorem p_lg_327619 : Nat.Prime 327619 := lower_lucas 327619 19 3 [2, 3, 6067] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_6067 prNil))) (by decide)
private theorem p_lg_328333 : Nat.Prime 328333 := lower_lucas 328333 19 2 [2, 3, 27361] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_27361 prNil))) (by decide)
private theorem p_lg_337609 : Nat.Prime 337609 := lower_lucas 337609 19 7 [2, 3, 521] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_521 prNil))) (by decide)
private theorem p_lg_344263 : Nat.Prime 344263 := lower_lucas 344263 19 6 [2, 3, 181, 317] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_181 (prCons p_sm_317 prNil)))) (by decide)
private theorem p_lg_345679 : Nat.Prime 345679 := lower_lucas 345679 19 3 [2, 3, 17, 3389] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_3389 prNil)))) (by decide)
private theorem p_lg_357983 : Nat.Prime 357983 := lower_lucas 357983 19 5 [2, 71, 2521] (prCons p_sm_2 (prCons p_sm_71 (prCons p_sm_2521 prNil))) (by decide)
private theorem p_lg_359279 : Nat.Prime 359279 := lower_lucas 359279 19 7 [2, 17, 10567] (prCons p_sm_2 (prCons p_sm_17 (prCons p_sm_10567 prNil))) (by decide)
private theorem p_lg_366383 : Nat.Prime 366383 := lower_lucas 366383 19 5 [2, 183191] (prCons p_sm_2 (prCons p_lg_183191 prNil)) (by decide)
private theorem p_lg_375407 : Nat.Prime 375407 := lower_lucas 375407 19 5 [2, 23, 8161] (prCons p_sm_2 (prCons p_sm_23 (prCons p_sm_8161 prNil))) (by decide)
private theorem p_lg_388369 : Nat.Prime 388369 := lower_lucas 388369 19 13 [2, 3, 29, 31] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_29 (prCons p_sm_31 prNil)))) (by decide)
private theorem p_lg_408337 : Nat.Prime 408337 := lower_lucas 408337 19 5 [2, 3, 47, 181] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_47 (prCons p_sm_181 prNil)))) (by decide)
private theorem p_lg_409781 : Nat.Prime 409781 := lower_lucas 409781 19 13 [2, 5, 7, 2927] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_2927 prNil)))) (by decide)
private theorem p_lg_423779 : Nat.Prime 423779 := lower_lucas 423779 19 2 [2, 211889] (prCons p_sm_2 (prCons p_lg_211889 prNil)) (by decide)
private theorem p_lg_429679 : Nat.Prime 429679 := lower_lucas 429679 19 3 [2, 3, 73, 109] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_73 (prCons p_sm_109 prNil)))) (by decide)
private theorem p_lg_439753 : Nat.Prime 439753 := lower_lucas 439753 19 5 [2, 3, 73, 251] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_73 (prCons p_sm_251 prNil)))) (by decide)
private theorem p_lg_445799 : Nat.Prime 445799 := lower_lucas 445799 19 7 [2, 137, 1627] (prCons p_sm_2 (prCons p_sm_137 (prCons p_sm_1627 prNil))) (by decide)
private theorem p_lg_446141 : Nat.Prime 446141 := lower_lucas 446141 19 2 [2, 5, 22307] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_22307 prNil))) (by decide)
private theorem p_lg_455993 : Nat.Prime 455993 := lower_lucas 455993 19 3 [2, 56999] (prCons p_sm_2 (prCons p_sm_56999 prNil)) (by decide)
private theorem p_lg_458533 : Nat.Prime 458533 := lower_lucas 458533 19 5 [2, 3, 47, 271] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_47 (prCons p_sm_271 prNil)))) (by decide)
private theorem p_lg_460903 : Nat.Prime 460903 := lower_lucas 460903 19 3 [2, 3, 13, 19, 311] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_19 (prCons p_sm_311 prNil))))) (by decide)
private theorem p_lg_464257 : Nat.Prime 464257 := lower_lucas 464257 19 7 [2, 3, 13, 31] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_31 prNil)))) (by decide)
private theorem p_lg_470471 : Nat.Prime 470471 := lower_lucas 470471 19 7 [2, 5, 7, 11, 13, 47] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_13 (prCons p_sm_47 prNil)))))) (by decide)
private theorem p_lg_470749 : Nat.Prime 470749 := lower_lucas 470749 19 2 [2, 3, 39229] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_39229 prNil))) (by decide)
private theorem p_lg_472457 : Nat.Prime 472457 := lower_lucas 472457 19 3 [2, 73, 809] (prCons p_sm_2 (prCons p_sm_73 (prCons p_sm_809 prNil))) (by decide)
private theorem p_lg_476009 : Nat.Prime 476009 := lower_lucas 476009 19 3 [2, 13, 23, 199] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_23 (prCons p_sm_199 prNil)))) (by decide)
private theorem p_lg_490057 : Nat.Prime 490057 := lower_lucas 490057 19 11 [2, 3, 7, 2917] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_2917 prNil)))) (by decide)
private theorem p_lg_496259 : Nat.Prime 496259 := lower_lucas 496259 19 2 [2, 7, 35447] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_35447 prNil))) (by decide)
private theorem p_lg_500113 : Nat.Prime 500113 := lower_lucas 500113 19 7 [2, 3, 23, 151] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_23 (prCons p_sm_151 prNil)))) (by decide)
private theorem p_lg_543217 : Nat.Prime 543217 := lower_lucas 543217 20 7 [2, 3, 11317] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11317 prNil))) (by decide)
private theorem p_lg_573817 : Nat.Prime 573817 := lower_lucas 573817 20 10 [2, 3, 23909] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_23909 prNil))) (by decide)
private theorem p_lg_580633 : Nat.Prime 580633 := lower_lucas 580633 20 15 [2, 3, 13, 1861] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_1861 prNil)))) (by decide)
private theorem p_lg_602951 : Nat.Prime 602951 := lower_lucas 602951 20 13 [2, 5, 31, 389] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_31 (prCons p_sm_389 prNil)))) (by decide)
private theorem p_lg_605597 : Nat.Prime 605597 := lower_lucas 605597 20 2 [2, 101, 1499] (prCons p_sm_2 (prCons p_sm_101 (prCons p_sm_1499 prNil))) (by decide)
private theorem p_lg_606031 : Nat.Prime 606031 := lower_lucas 606031 20 6 [2, 3, 5, 20201] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_20201 prNil)))) (by decide)
private theorem p_lg_641833 : Nat.Prime 641833 := lower_lucas 641833 20 5 [2, 3, 47, 569] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_47 (prCons p_sm_569 prNil)))) (by decide)
private theorem p_lg_643199 : Nat.Prime 643199 := lower_lucas 643199 20 7 [2, 163, 1973] (prCons p_sm_2 (prCons p_sm_163 (prCons p_sm_1973 prNil))) (by decide)
private theorem p_lg_648677 : Nat.Prime 648677 := lower_lucas 648677 20 2 [2, 7, 23167] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_23167 prNil))) (by decide)
private theorem p_lg_678299 : Nat.Prime 678299 := lower_lucas 678299 20 2 [2, 229, 1481] (prCons p_sm_2 (prCons p_sm_229 (prCons p_sm_1481 prNil))) (by decide)
private theorem p_lg_681557 : Nat.Prime 681557 := lower_lucas 681557 20 2 [2, 170389] (prCons p_sm_2 (prCons p_lg_170389 prNil)) (by decide)
private theorem p_lg_684799 : Nat.Prime 684799 := lower_lucas 684799 20 6 [2, 3, 19, 6007] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_sm_6007 prNil)))) (by decide)
private theorem p_lg_689929 : Nat.Prime 689929 := lower_lucas 689929 20 26 [2, 3, 17, 19, 89] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_19 (prCons p_sm_89 prNil))))) (by decide)
private theorem p_lg_709603 : Nat.Prime 709603 := lower_lucas 709603 20 2 [2, 3, 227, 521] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_227 (prCons p_sm_521 prNil)))) (by decide)
private theorem p_lg_718741 : Nat.Prime 718741 := lower_lucas 718741 20 2 [2, 3, 5, 11] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 prNil)))) (by decide)
private theorem p_lg_758971 : Nat.Prime 758971 := lower_lucas 758971 20 3 [2, 3, 5, 937] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_937 prNil)))) (by decide)
private theorem p_lg_820873 : Nat.Prime 820873 := lower_lucas 820873 20 10 [2, 3, 13, 877] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_877 prNil)))) (by decide)
private theorem p_lg_829193 : Nat.Prime 829193 := lower_lucas 829193 20 3 [2, 7, 13, 17, 67] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_13 (prCons p_sm_17 (prCons p_sm_67 prNil))))) (by decide)
private theorem p_lg_859321 : Nat.Prime 859321 := lower_lucas 859321 20 26 [2, 3, 5, 7, 11, 31] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_31 prNil)))))) (by decide)
private theorem p_lg_879247 : Nat.Prime 879247 := lower_lucas 879247 20 3 [2, 3, 48847] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_48847 prNil))) (by decide)
private theorem p_lg_955039 : Nat.Prime 955039 := lower_lucas 955039 20 3 [2, 3, 7, 22739] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_22739 prNil)))) (by decide)
private theorem p_lg_964927 : Nat.Prime 964927 := lower_lucas 964927 20 5 [2, 3, 107, 167] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_107 (prCons p_sm_167 prNil)))) (by decide)
private theorem p_lg_973073 : Nat.Prime 973073 := lower_lucas 973073 20 3 [2, 61, 997] (prCons p_sm_2 (prCons p_sm_61 (prCons p_sm_997 prNil))) (by decide)
private theorem p_lg_982769 : Nat.Prime 982769 := lower_lucas 982769 20 3 [2, 239, 257] (prCons p_sm_2 (prCons p_sm_239 (prCons p_sm_257 prNil))) (by decide)
private theorem p_lg_1005203 : Nat.Prime 1005203 := lower_lucas 1005203 20 2 [2, 11, 45691] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_45691 prNil))) (by decide)
private theorem p_lg_1016909 : Nat.Prime 1016909 := lower_lucas 1016909 20 2 [2, 37, 6871] (prCons p_sm_2 (prCons p_sm_37 (prCons p_sm_6871 prNil))) (by decide)
private theorem p_lg_1087241 : Nat.Prime 1087241 := lower_lucas 1087241 21 6 [2, 5, 7, 11, 353] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_353 prNil))))) (by decide)
private theorem p_lg_1149341 : Nat.Prime 1149341 := lower_lucas 1149341 21 2 [2, 5, 57467] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_57467 prNil))) (by decide)
private theorem p_lg_1155061 : Nat.Prime 1155061 := lower_lucas 1155061 21 2 [2, 3, 5, 23, 31] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_23 (prCons p_sm_31 prNil))))) (by decide)
private theorem p_lg_1160893 : Nat.Prime 1160893 := lower_lucas 1160893 21 2 [2, 3, 3583] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_3583 prNil))) (by decide)
private theorem p_lg_1205903 : Nat.Prime 1205903 := lower_lucas 1205903 21 5 [2, 602951] (prCons p_sm_2 (prCons p_lg_602951 prNil)) (by decide)
private theorem p_lg_1221937 : Nat.Prime 1221937 := lower_lucas 1221937 21 5 [2, 3, 25457] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_25457 prNil))) (by decide)
private theorem p_lg_1231387 : Nat.Prime 1231387 := lower_lucas 1231387 21 14 [2, 3, 13, 15787] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_15787 prNil)))) (by decide)
private theorem p_lg_1261489 : Nat.Prime 1261489 := lower_lucas 1261489 21 13 [2, 3, 41, 641] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_641 prNil)))) (by decide)
private theorem p_lg_1270279 : Nat.Prime 1270279 := lower_lucas 1270279 21 3 [2, 3, 70571] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_70571 prNil))) (by decide)
private theorem p_lg_1285451 : Nat.Prime 1285451 := lower_lucas 1285451 21 2 [2, 5, 47, 547] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_47 (prCons p_sm_547 prNil)))) (by decide)
private theorem p_lg_1286399 : Nat.Prime 1286399 := lower_lucas 1286399 21 7 [2, 643199] (prCons p_sm_2 (prCons p_lg_643199 prNil)) (by decide)
private theorem p_lg_1306979 : Nat.Prime 1306979 := lower_lucas 1306979 21 2 [2, 97, 6737] (prCons p_sm_2 (prCons p_sm_97 (prCons p_sm_6737 prNil))) (by decide)
private theorem p_lg_1342799 : Nat.Prime 1342799 := lower_lucas 1342799 21 17 [2, 383, 1753] (prCons p_sm_2 (prCons p_sm_383 (prCons p_sm_1753 prNil))) (by decide)
private theorem p_lg_1370143 : Nat.Prime 1370143 := lower_lucas 1370143 21 5 [2, 3, 25373] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_25373 prNil))) (by decide)
private theorem p_lg_1379173 : Nat.Prime 1379173 := lower_lucas 1379173 21 5 [2, 3, 19, 23, 263] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_sm_23 (prCons p_sm_263 prNil))))) (by decide)
private theorem p_lg_1389623 : Nat.Prime 1389623 := lower_lucas 1389623 21 5 [2, 13, 19, 29, 97] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_19 (prCons p_sm_29 (prCons p_sm_97 prNil))))) (by decide)
private theorem p_lg_1393471 : Nat.Prime 1393471 := lower_lucas 1393471 21 12 [2, 3, 5, 13, 397] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_13 (prCons p_sm_397 prNil))))) (by decide)
private theorem p_lg_1420933 : Nat.Prime 1420933 := lower_lucas 1420933 21 6 [2, 3, 118411] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_118411 prNil))) (by decide)
private theorem p_lg_1454731 : Nat.Prime 1454731 := lower_lucas 1454731 21 2 [2, 3, 5, 48491] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_48491 prNil)))) (by decide)
private theorem p_lg_1524847 : Nat.Prime 1524847 := lower_lucas 1524847 21 23 [2, 3, 254141] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_254141 prNil))) (by decide)
private theorem p_lg_1549271 : Nat.Prime 1549271 := lower_lucas 1549271 21 11 [2, 5, 154927] (prCons p_sm_2 (prCons p_sm_5 (prCons p_lg_154927 prNil))) (by decide)
private theorem p_lg_1560077 : Nat.Prime 1560077 := lower_lucas 1560077 21 2 [2, 7, 55717] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_55717 prNil))) (by decide)
private theorem p_lg_1578023 : Nat.Prime 1578023 := lower_lucas 1578023 21 5 [2, 53, 14887] (prCons p_sm_2 (prCons p_sm_53 (prCons p_sm_14887 prNil))) (by decide)
private theorem p_lg_1631957 : Nat.Prime 1631957 := lower_lucas 1631957 21 2 [2, 163, 2503] (prCons p_sm_2 (prCons p_sm_163 (prCons p_sm_2503 prNil))) (by decide)
private theorem p_lg_1638089 : Nat.Prime 1638089 := lower_lucas 1638089 21 3 [2, 83, 2467] (prCons p_sm_2 (prCons p_sm_83 (prCons p_sm_2467 prNil))) (by decide)
private theorem p_lg_1644653 : Nat.Prime 1644653 := lower_lucas 1644653 21 2 [2, 179, 2297] (prCons p_sm_2 (prCons p_sm_179 (prCons p_sm_2297 prNil))) (by decide)
private theorem p_lg_1653317 : Nat.Prime 1653317 := lower_lucas 1653317 21 2 [2, 7, 137, 431] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_137 (prCons p_sm_431 prNil)))) (by decide)
private theorem p_lg_1658387 : Nat.Prime 1658387 := lower_lucas 1658387 21 2 [2, 829193] (prCons p_sm_2 (prCons p_lg_829193 prNil)) (by decide)
private theorem p_lg_1664071 : Nat.Prime 1664071 := lower_lucas 1664071 21 13 [2, 3, 5, 55469] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_55469 prNil)))) (by decide)
private theorem p_lg_1697287 : Nat.Prime 1697287 := lower_lucas 1697287 21 3 [2, 3, 282881] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_282881 prNil))) (by decide)
private theorem p_lg_1770617 : Nat.Prime 1770617 := lower_lucas 1770617 21 3 [2, 221327] (prCons p_sm_2 (prCons p_lg_221327 prNil)) (by decide)
private theorem p_lg_1818107 : Nat.Prime 1818107 := lower_lucas 1818107 21 2 [2, 37, 79, 311] (prCons p_sm_2 (prCons p_sm_37 (prCons p_sm_79 (prCons p_sm_311 prNil)))) (by decide)
private theorem p_lg_1837027 : Nat.Prime 1837027 := lower_lucas 1837027 21 2 [2, 3, 34019] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_34019 prNil))) (by decide)
private theorem p_lg_1853617 : Nat.Prime 1853617 := lower_lucas 1853617 21 5 [2, 3, 23, 73] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_23 (prCons p_sm_73 prNil)))) (by decide)
private theorem p_lg_1882997 : Nat.Prime 1882997 := lower_lucas 1882997 21 2 [2, 470749] (prCons p_sm_2 (prCons p_lg_470749 prNil)) (by decide)
private theorem p_lg_1903801 : Nat.Prime 1903801 := lower_lucas 1903801 21 17 [2, 3, 5, 19, 167] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_19 (prCons p_sm_167 prNil))))) (by decide)
private theorem p_lg_1910989 : Nat.Prime 1910989 := lower_lucas 1910989 21 6 [2, 3, 109, 487] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_109 (prCons p_sm_487 prNil)))) (by decide)
private theorem p_lg_1913789 : Nat.Prime 1913789 := lower_lucas 1913789 21 2 [2, 37, 67, 193] (prCons p_sm_2 (prCons p_sm_37 (prCons p_sm_67 (prCons p_sm_193 prNil)))) (by decide)
private theorem p_lg_1993553 : Nat.Prime 1993553 := lower_lucas 1993553 21 3 [2, 11, 47, 241] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_47 (prCons p_sm_241 prNil)))) (by decide)
private theorem p_lg_2065577 : Nat.Prime 2065577 := lower_lucas 2065577 21 3 [2, 258197] (prCons p_sm_2 (prCons p_lg_258197 prNil)) (by decide)
private theorem p_lg_2075839 : Nat.Prime 2075839 := lower_lucas 2075839 21 17 [2, 3, 277, 1249] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_277 (prCons p_sm_1249 prNil)))) (by decide)
private theorem p_lg_2076161 : Nat.Prime 2076161 := lower_lucas 2076161 21 6 [2, 5, 811] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_811 prNil))) (by decide)
private theorem p_lg_2117777 : Nat.Prime 2117777 := lower_lucas 2117777 22 3 [2, 132361] (prCons p_sm_2 (prCons p_lg_132361 prNil)) (by decide)
private theorem p_lg_2130853 : Nat.Prime 2130853 := lower_lucas 2130853 22 2 [2, 3, 41, 61, 71] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_61 (prCons p_sm_71 prNil))))) (by decide)
private theorem p_lg_2140441 : Nat.Prime 2140441 := lower_lucas 2140441 22 11 [2, 3, 5, 17837] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_17837 prNil)))) (by decide)
private theorem p_lg_2172869 : Nat.Prime 2172869 := lower_lucas 2172869 22 2 [2, 543217] (prCons p_sm_2 (prCons p_lg_543217 prNil)) (by decide)
private theorem p_lg_2174483 : Nat.Prime 2174483 := lower_lucas 2174483 22 2 [2, 1087241] (prCons p_sm_2 (prCons p_lg_1087241 prNil)) (by decide)
private theorem p_lg_2543171 : Nat.Prime 2543171 := lower_lucas 2543171 22 2 [2, 5, 7, 47, 773] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_47 (prCons p_sm_773 prNil))))) (by decide)
private theorem p_lg_2570903 : Nat.Prime 2570903 := lower_lucas 2570903 22 5 [2, 1285451] (prCons p_sm_2 (prCons p_lg_1285451 prNil)) (by decide)
private theorem p_lg_2639069 : Nat.Prime 2639069 := lower_lucas 2639069 22 2 [2, 83, 7949] (prCons p_sm_2 (prCons p_sm_83 (prCons p_sm_7949 prNil))) (by decide)
private theorem p_lg_2664023 : Nat.Prime 2664023 := lower_lucas 2664023 22 5 [2, 43, 30977] (prCons p_sm_2 (prCons p_sm_43 (prCons p_sm_30977 prNil))) (by decide)
private theorem p_lg_2676847 : Nat.Prime 2676847 := lower_lucas 2676847 22 3 [2, 3, 446141] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_446141 prNil))) (by decide)
private theorem p_lg_2728409 : Nat.Prime 2728409 := lower_lucas 2728409 22 3 [2, 61, 5591] (prCons p_sm_2 (prCons p_sm_61 (prCons p_sm_5591 prNil))) (by decide)
private theorem p_lg_2779247 : Nat.Prime 2779247 := lower_lucas 2779247 22 5 [2, 1389623] (prCons p_sm_2 (prCons p_lg_1389623 prNil)) (by decide)
private theorem p_lg_2922221 : Nat.Prime 2922221 := lower_lucas 2922221 22 2 [2, 5, 7, 20873] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_20873 prNil)))) (by decide)
private theorem p_lg_3143561 : Nat.Prime 3143561 := lower_lucas 3143561 22 12 [2, 5, 7, 103, 109] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_103 (prCons p_sm_109 prNil))))) (by decide)
private theorem p_lg_3406147 : Nat.Prime 3406147 := lower_lucas 3406147 22 3 [2, 3, 37, 67, 229] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_sm_67 (prCons p_sm_229 prNil))))) (by decide)
private theorem p_lg_3408533 : Nat.Prime 3408533 := lower_lucas 3408533 22 2 [2, 113, 7541] (prCons p_sm_2 (prCons p_sm_113 (prCons p_sm_7541 prNil))) (by decide)
private theorem p_lg_3465667 : Nat.Prime 3465667 := lower_lucas 3465667 22 2 [2, 3, 2377] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_2377 prNil))) (by decide)
private theorem p_lg_3532381 : Nat.Prime 3532381 := lower_lucas 3532381 22 2 [2, 3, 5, 113, 521] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_113 (prCons p_sm_521 prNil))))) (by decide)
private theorem p_lg_3541987 : Nat.Prime 3541987 := lower_lucas 3541987 22 2 [2, 3, 7, 28111] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_28111 prNil)))) (by decide)
private theorem p_lg_3579629 : Nat.Prime 3579629 := lower_lucas 3579629 22 2 [2, 13, 23, 41, 73] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_23 (prCons p_sm_41 (prCons p_sm_73 prNil))))) (by decide)
private theorem p_lg_3752849 : Nat.Prime 3752849 := lower_lucas 3752849 22 3 [2, 11, 21323] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_21323 prNil))) (by decide)
private theorem p_lg_3919541 : Nat.Prime 3919541 := lower_lucas 3919541 22 2 [2, 5, 195977] (prCons p_sm_2 (prCons p_sm_5 (prCons p_lg_195977 prNil))) (by decide)
private theorem p_lg_4044893 : Nat.Prime 4044893 := lower_lucas 4044893 22 2 [2, 743, 1361] (prCons p_sm_2 (prCons p_sm_743 (prCons p_sm_1361 prNil))) (by decide)
private theorem p_lg_4078117 : Nat.Prime 4078117 := lower_lucas 4078117 22 6 [2, 3, 7, 16183] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_16183 prNil)))) (by decide)
private theorem p_lg_4250251 : Nat.Prime 4250251 := lower_lucas 4250251 23 2 [2, 3, 5, 1889] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_1889 prNil)))) (by decide)
private theorem p_lg_4328617 : Nat.Prime 4328617 := lower_lucas 4328617 23 5 [2, 3, 41, 53, 83] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_53 (prCons p_sm_83 prNil))))) (by decide)
private theorem p_lg_4345739 : Nat.Prime 4345739 := lower_lucas 4345739 23 2 [2, 2172869] (prCons p_sm_2 (prCons p_lg_2172869 prNil)) (by decide)
private theorem p_lg_4458409 : Nat.Prime 4458409 := lower_lucas 4458409 23 11 [2, 3, 185767] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_185767 prNil))) (by decide)
private theorem p_lg_4503839 : Nat.Prime 4503839 := lower_lucas 4503839 23 7 [2, 1327, 1697] (prCons p_sm_2 (prCons p_sm_1327 (prCons p_sm_1697 prNil))) (by decide)
private theorem p_lg_5071639 : Nat.Prime 5071639 := lower_lucas 5071639 23 3 [2, 3, 11, 13, 23, 257] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_13 (prCons p_sm_23 (prCons p_sm_257 prNil)))))) (by decide)
private theorem p_lg_5328047 : Nat.Prime 5328047 := lower_lucas 5328047 23 5 [2, 2664023] (prCons p_sm_2 (prCons p_lg_2664023 prNil)) (by decide)
private theorem p_lg_5361773 : Nat.Prime 5361773 := lower_lucas 5361773 23 3 [2, 13, 97, 1063] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_97 (prCons p_sm_1063 prNil)))) (by decide)
private theorem p_lg_5606333 : Nat.Prime 5606333 := lower_lucas 5606333 23 2 [2, 337, 4159] (prCons p_sm_2 (prCons p_sm_337 (prCons p_sm_4159 prNil))) (by decide)
private theorem p_lg_5689517 : Nat.Prime 5689517 := lower_lucas 5689517 23 2 [2, 7, 317, 641] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_317 (prCons p_sm_641 prNil)))) (by decide)
private theorem p_lg_5838439 : Nat.Prime 5838439 := lower_lucas 5838439 23 3 [2, 3, 973073] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_973073 prNil))) (by decide)
private theorem p_lg_6419989 : Nat.Prime 6419989 := lower_lucas 6419989 23 2 [2, 3, 178333] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_178333 prNil))) (by decide)
private theorem p_lg_6605167 : Nat.Prime 6605167 := lower_lucas 6605167 23 5 [2, 3, 37, 29753] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_sm_29753 prNil)))) (by decide)
private theorem p_lg_6646669 : Nat.Prime 6646669 := lower_lucas 6646669 23 2 [2, 3, 7, 67, 1181] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_67 (prCons p_sm_1181 prNil))))) (by decide)
private theorem p_lg_6866077 : Nat.Prime 6866077 := lower_lucas 6866077 23 2 [2, 3, 7, 11677] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_11677 prNil)))) (by decide)
private theorem p_lg_7207867 : Nat.Prime 7207867 := lower_lucas 7207867 23 2 [2, 3, 14831] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_14831 prNil))) (by decide)
private theorem p_lg_7324349 : Nat.Prime 7324349 := lower_lucas 7324349 23 2 [2, 17, 19, 5669] (prCons p_sm_2 (prCons p_sm_17 (prCons p_sm_19 (prCons p_sm_5669 prNil)))) (by decide)
private theorem p_lg_7491439 : Nat.Prime 7491439 := lower_lucas 7491439 23 3 [2, 3, 41, 10151] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_10151 prNil)))) (by decide)
private theorem p_lg_7507373 : Nat.Prime 7507373 := lower_lucas 7507373 23 2 [2, 839, 2237] (prCons p_sm_2 (prCons p_sm_839 (prCons p_sm_2237 prNil))) (by decide)
private theorem p_lg_7548953 : Nat.Prime 7548953 := lower_lucas 7548953 23 3 [2, 17, 47, 1181] (prCons p_sm_2 (prCons p_sm_17 (prCons p_sm_47 (prCons p_sm_1181 prNil)))) (by decide)
private theorem p_lg_7644919 : Nat.Prime 7644919 := lower_lucas 7644919 23 3 [2, 3, 787, 1619] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_787 (prCons p_sm_1619 prNil)))) (by decide)
private theorem p_lg_7648967 : Nat.Prime 7648967 := lower_lucas 7648967 23 5 [2, 13, 109, 2699] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_109 (prCons p_sm_2699 prNil)))) (by decide)
private theorem p_lg_7656161 : Nat.Prime 7656161 := lower_lucas 7656161 23 3 [2, 5, 109, 439] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_109 (prCons p_sm_439 prNil)))) (by decide)
private theorem p_lg_8034101 : Nat.Prime 8034101 := lower_lucas 8034101 23 2 [2, 5, 80341] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_80341 prNil))) (by decide)
private theorem p_lg_8330923 : Nat.Prime 8330923 := lower_lucas 8330923 23 2 [2, 3, 23, 20123] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_23 (prCons p_sm_20123 prNil)))) (by decide)
private theorem p_lg_8523413 : Nat.Prime 8523413 := lower_lucas 8523413 24 2 [2, 2130853] (prCons p_sm_2 (prCons p_lg_2130853 prNil)) (by decide)
private theorem p_lg_8591593 : Nat.Prime 8591593 := lower_lucas 8591593 24 7 [2, 3, 357983] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_357983 prNil))) (by decide)
private theorem p_lg_8669317 : Nat.Prime 8669317 := lower_lucas 8669317 24 5 [2, 3, 43, 53, 317] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_43 (prCons p_sm_53 (prCons p_sm_317 prNil))))) (by decide)
private theorem p_lg_8691479 : Nat.Prime 8691479 := lower_lucas 8691479 24 11 [2, 4345739] (prCons p_sm_2 (prCons p_lg_4345739 prNil)) (by decide)
private theorem p_lg_8728387 : Nat.Prime 8728387 := lower_lucas 8728387 24 14 [2, 3, 1454731] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_1454731 prNil))) (by decide)
private theorem p_lg_8818811 : Nat.Prime 8818811 := lower_lucas 8818811 24 7 [2, 5, 7, 11, 13, 881] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_13 (prCons p_sm_881 prNil)))))) (by decide)
private theorem p_lg_9120091 : Nat.Prime 9120091 := lower_lucas 9120091 24 2 [2, 3, 5, 7, 137, 317] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_137 (prCons p_sm_317 prNil)))))) (by decide)
private theorem p_lg_9249689 : Nat.Prime 9249689 := lower_lucas 9249689 24 3 [2, 7, 165173] (prCons p_sm_2 (prCons p_sm_7 (prCons p_lg_165173 prNil))) (by decide)
private theorem p_lg_9349519 : Nat.Prime 9349519 := lower_lucas 9349519 24 6 [2, 3, 53, 29401] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_53 (prCons p_sm_29401 prNil)))) (by decide)
private theorem p_lg_9498553 : Nat.Prime 9498553 := lower_lucas 9498553 24 10 [2, 3, 7, 41, 197] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_41 (prCons p_sm_197 prNil))))) (by decide)
private theorem p_lg_9550391 : Nat.Prime 9550391 := lower_lucas 9550391 24 11 [2, 5, 955039] (prCons p_sm_2 (prCons p_sm_5 (prCons p_lg_955039 prNil))) (by decide)
private theorem p_lg_9644303 : Nat.Prime 9644303 := lower_lucas 9644303 24 5 [2, 103, 46817] (prCons p_sm_2 (prCons p_sm_103 (prCons p_sm_46817 prNil))) (by decide)
private theorem p_lg_10042609 : Nat.Prime 10042609 := lower_lucas 10042609 24 7 [2, 3, 209221] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_209221 prNil))) (by decide)
private theorem p_lg_10071499 : Nat.Prime 10071499 := lower_lucas 10071499 24 3 [2, 3, 883, 1901] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_883 (prCons p_sm_1901 prNil)))) (by decide)
private theorem p_lg_10088471 : Nat.Prime 10088471 := lower_lucas 10088471 24 7 [2, 5, 7, 167, 863] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_167 (prCons p_sm_863 prNil))))) (by decide)
private theorem p_lg_10103221 : Nat.Prime 10103221 := lower_lucas 10103221 24 2 [2, 3, 5, 37, 41] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_37 (prCons p_sm_41 prNil))))) (by decide)
private theorem p_lg_11249951 : Nat.Prime 11249951 := lower_lucas 11249951 24 11 [2, 5, 71, 3169] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_71 (prCons p_sm_3169 prNil)))) (by decide)
private theorem p_lg_11267339 : Nat.Prime 11267339 := lower_lucas 11267339 24 2 [2, 569, 9901] (prCons p_sm_2 (prCons p_sm_569 (prCons p_sm_9901 prNil))) (by decide)
private theorem p_lg_11664857 : Nat.Prime 11664857 := lower_lucas 11664857 24 6 [2, 7, 17, 12253] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_17 (prCons p_sm_12253 prNil)))) (by decide)
private theorem p_lg_11677241 : Nat.Prime 11677241 := lower_lucas 11677241 24 6 [2, 5, 353, 827] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_353 (prCons p_sm_827 prNil)))) (by decide)
private theorem p_lg_11690563 : Nat.Prime 11690563 := lower_lucas 11690563 24 2 [2, 3, 13, 67, 2237] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_67 (prCons p_sm_2237 prNil))))) (by decide)
private theorem p_lg_12177409 : Nat.Prime 12177409 := lower_lucas 12177409 24 7 [2, 3, 991] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_991 prNil))) (by decide)
private theorem p_lg_12563567 : Nat.Prime 12563567 := lower_lucas 12563567 24 5 [2, 23, 113, 2417] (prCons p_sm_2 (prCons p_sm_23 (prCons p_sm_113 (prCons p_sm_2417 prNil)))) (by decide)
private theorem p_lg_12827653 : Nat.Prime 12827653 := lower_lucas 12827653 24 5 [2, 3, 23, 46477] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_23 (prCons p_sm_46477 prNil)))) (by decide)
private theorem p_lg_13104761 : Nat.Prime 13104761 := lower_lucas 13104761 24 3 [2, 5, 327619] (prCons p_sm_2 (prCons p_sm_5 (prCons p_lg_327619 prNil))) (by decide)
private theorem p_lg_13673743 : Nat.Prime 13673743 := lower_lucas 13673743 24 3 [2, 3, 43, 52999] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_43 (prCons p_sm_52999 prNil)))) (by decide)
private theorem p_lg_14701711 : Nat.Prime 14701711 := lower_lucas 14701711 24 6 [2, 3, 5, 490057] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_490057 prNil)))) (by decide)
private theorem p_lg_15310313 : Nat.Prime 15310313 := lower_lucas 15310313 24 3 [2, 1913789] (prCons p_sm_2 (prCons p_lg_1913789 prNil)) (by decide)
private theorem p_lg_15571679 : Nat.Prime 15571679 := lower_lucas 15571679 24 7 [2, 19, 409781] (prCons p_sm_2 (prCons p_sm_19 (prCons p_lg_409781 prNil))) (by decide)
private theorem p_lg_16068203 : Nat.Prime 16068203 := lower_lucas 16068203 24 2 [2, 8034101] (prCons p_sm_2 (prCons p_lg_8034101 prNil)) (by decide)
private theorem p_lg_16098233 : Nat.Prime 16098233 := lower_lucas 16098233 24 3 [2, 479, 4201] (prCons p_sm_2 (prCons p_sm_479 (prCons p_sm_4201 prNil))) (by decide)
private theorem p_lg_16171279 : Nat.Prime 16171279 := lower_lucas 16171279 24 3 [2, 3, 167, 16139] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_167 (prCons p_sm_16139 prNil)))) (by decide)
private theorem p_lg_17158489 : Nat.Prime 17158489 := lower_lucas 17158489 25 7 [2, 3, 29, 89, 277] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_29 (prCons p_sm_89 (prCons p_sm_277 prNil))))) (by decide)
private theorem p_lg_17516911 : Nat.Prime 17516911 := lower_lucas 17516911 25 3 [2, 3, 5, 37, 43, 367] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_37 (prCons p_sm_43 (prCons p_sm_367 prNil)))))) (by decide)
private theorem p_lg_17762669 : Nat.Prime 17762669 := lower_lucas 17762669 25 3 [2, 7, 11, 101, 571] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_101 (prCons p_sm_571 prNil))))) (by decide)
private theorem p_lg_18235057 : Nat.Prime 18235057 := lower_lucas 18235057 25 10 [2, 3, 7, 7753] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_7753 prNil)))) (by decide)
private theorem p_lg_18499379 : Nat.Prime 18499379 := lower_lucas 18499379 25 2 [2, 9249689] (prCons p_sm_2 (prCons p_lg_9249689 prNil)) (by decide)
private theorem p_lg_18527809 : Nat.Prime 18527809 := lower_lucas 18527809 25 37 [2, 3, 13, 571] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_571 prNil)))) (by decide)
private theorem p_lg_18666667 : Nat.Prime 18666667 := lower_lucas 18666667 25 22 [2, 3, 345679] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_345679 prNil))) (by decide)
private theorem p_lg_20828851 : Nat.Prime 20828851 := lower_lucas 20828851 25 12 [2, 3, 5, 7, 83, 239] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_83 (prCons p_sm_239 prNil)))))) (by decide)
private theorem p_lg_21619789 : Nat.Prime 21619789 := lower_lucas 21619789 25 14 [2, 3, 751, 2399] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_751 (prCons p_sm_2399 prNil)))) (by decide)
private theorem p_lg_22499903 : Nat.Prime 22499903 := lower_lucas 22499903 25 5 [2, 11249951] (prCons p_sm_2 (prCons p_lg_11249951 prNil)) (by decide)
private theorem p_lg_22570351 : Nat.Prime 22570351 := lower_lucas 22570351 25 12 [2, 3, 5, 11, 13679] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_13679 prNil))))) (by decide)
private theorem p_lg_24274969 : Nat.Prime 24274969 := lower_lucas 24274969 25 7 [2, 3, 409, 2473] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_409 (prCons p_sm_2473 prNil)))) (by decide)
private theorem p_lg_24994337 : Nat.Prime 24994337 := lower_lucas 24994337 25 3 [2, 79, 9887] (prCons p_sm_2 (prCons p_sm_79 (prCons p_sm_9887 prNil))) (by decide)
private theorem p_lg_25896347 : Nat.Prime 25896347 := lower_lucas 25896347 25 2 [2, 7, 31, 59669] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_31 (prCons p_sm_59669 prNil)))) (by decide)
private theorem p_lg_26333917 : Nat.Prime 26333917 := lower_lucas 26333917 25 2 [2, 3, 7, 251, 1249] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_251 (prCons p_sm_1249 prNil))))) (by decide)
private theorem p_lg_27438581 : Nat.Prime 27438581 := lower_lucas 27438581 25 3 [2, 5, 13, 105533] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_13 (prCons p_sm_105533 prNil)))) (by decide)
private theorem p_lg_27908341 : Nat.Prime 27908341 := lower_lucas 27908341 25 2 [2, 3, 5, 19, 24481] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_19 (prCons p_sm_24481 prNil))))) (by decide)
private theorem p_lg_30060647 : Nat.Prime 30060647 := lower_lucas 30060647 25 5 [2, 7, 11, 29, 53, 127] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_29 (prCons p_sm_53 (prCons p_sm_127 prNil)))))) (by decide)
private theorem p_lg_30158851 : Nat.Prime 30158851 := lower_lucas 30158851 25 2 [2, 3, 5, 17, 11827] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_17 (prCons p_sm_11827 prNil))))) (by decide)
private theorem p_lg_32843807 : Nat.Prime 32843807 := lower_lucas 32843807 25 5 [2, 331, 49613] (prCons p_sm_2 (prCons p_sm_331 (prCons p_sm_49613 prNil))) (by decide)
private theorem p_lg_33979873 : Nat.Prime 33979873 := lower_lucas 33979873 26 5 [2, 3, 17, 47, 443] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_47 (prCons p_sm_443 prNil))))) (by decide)
private theorem p_lg_34298423 : Nat.Prime 34298423 := lower_lucas 34298423 26 5 [2, 83, 107, 1931] (prCons p_sm_2 (prCons p_sm_83 (prCons p_sm_107 (prCons p_sm_1931 prNil)))) (by decide)
private theorem p_lg_35050709 : Nat.Prime 35050709 := lower_lucas 35050709 26 10 [2, 7, 11, 31, 3671] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_31 (prCons p_sm_3671 prNil))))) (by decide)
private theorem p_lg_35438723 : Nat.Prime 35438723 := lower_lucas 35438723 26 2 [2, 11, 23, 6367] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_23 (prCons p_sm_6367 prNil)))) (by decide)
private theorem p_lg_35525339 : Nat.Prime 35525339 := lower_lucas 35525339 26 2 [2, 17762669] (prCons p_sm_2 (prCons p_lg_17762669 prNil)) (by decide)
private theorem p_lg_36609563 : Nat.Prime 36609563 := lower_lucas 36609563 26 2 [2, 11, 1664071] (prCons p_sm_2 (prCons p_sm_11 (prCons p_lg_1664071 prNil))) (by decide)
private theorem p_lg_37171207 : Nat.Prime 37171207 := lower_lucas 37171207 26 3 [2, 3, 89, 23203] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_89 (prCons p_sm_23203 prNil)))) (by decide)
private theorem p_lg_37507433 : Nat.Prime 37507433 := lower_lucas 37507433 26 3 [2, 251, 18679] (prCons p_sm_2 (prCons p_sm_251 (prCons p_sm_18679 prNil))) (by decide)
private theorem p_lg_41797933 : Nat.Prime 41797933 := lower_lucas 41797933 26 13 [2, 3, 11, 29, 61, 179] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_29 (prCons p_sm_61 (prCons p_sm_179 prNil)))))) (by decide)
private theorem p_lg_42054539 : Nat.Prime 42054539 := lower_lucas 42054539 26 2 [2, 31, 678299] (prCons p_sm_2 (prCons p_sm_31 (prCons p_lg_678299 prNil))) (by decide)
private theorem p_lg_42552371 : Nat.Prime 42552371 := lower_lucas 42552371 26 2 [2, 5, 7, 43, 67, 211] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_43 (prCons p_sm_67 (prCons p_sm_211 prNil)))))) (by decide)
private theorem p_lg_45936967 : Nat.Prime 45936967 := lower_lucas 45936967 26 3 [2, 3, 7656161] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_7656161 prNil))) (by decide)
private theorem p_lg_46929947 : Nat.Prime 46929947 := lower_lucas 46929947 26 2 [2, 7, 29, 337] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_29 (prCons p_sm_337 prNil)))) (by decide)
private theorem p_lg_47258699 : Nat.Prime 47258699 := lower_lucas 47258699 26 2 [2, 23, 137, 7499] (prCons p_sm_2 (prCons p_sm_23 (prCons p_sm_137 (prCons p_sm_7499 prNil)))) (by decide)
private theorem p_lg_50092087 : Nat.Prime 50092087 := lower_lucas 50092087 26 11 [2, 3, 11, 758971] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_lg_758971 prNil)))) (by decide)
private theorem p_lg_50669009 : Nat.Prime 50669009 := lower_lucas 50669009 26 3 [2, 13, 47, 71, 73] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_47 (prCons p_sm_71 (prCons p_sm_73 prNil))))) (by decide)
private theorem p_lg_51088991 : Nat.Prime 51088991 := lower_lucas 51088991 26 7 [2, 5, 83, 61553] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_83 (prCons p_sm_61553 prNil)))) (by decide)
private theorem p_lg_52396481 : Nat.Prime 52396481 := lower_lucas 52396481 26 6 [2, 5, 73, 2243] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_73 (prCons p_sm_2243 prNil)))) (by decide)
private theorem p_lg_55306561 : Nat.Prime 55306561 := lower_lucas 55306561 26 11 [2, 3, 5, 53, 1087] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_53 (prCons p_sm_1087 prNil))))) (by decide)
private theorem p_lg_55544969 : Nat.Prime 55544969 := lower_lucas 55544969 26 3 [2, 461, 15061] (prCons p_sm_2 (prCons p_sm_461 (prCons p_sm_15061 prNil))) (by decide)
private theorem p_lg_56048351 : Nat.Prime 56048351 := lower_lucas 56048351 26 7 [2, 5, 43, 131, 199] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_43 (prCons p_sm_131 (prCons p_sm_199 prNil))))) (by decide)
private theorem p_lg_56812703 : Nat.Prime 56812703 := lower_lucas 56812703 26 5 [2, 101, 281251] (prCons p_sm_2 (prCons p_sm_101 (prCons p_lg_281251 prNil))) (by decide)
private theorem p_lg_57073553 : Nat.Prime 57073553 := lower_lucas 57073553 26 3 [2, 61, 58477] (prCons p_sm_2 (prCons p_sm_61 (prCons p_sm_58477 prNil))) (by decide)
private theorem p_lg_58594793 : Nat.Prime 58594793 := lower_lucas 58594793 26 3 [2, 7324349] (prCons p_sm_2 (prCons p_lg_7324349 prNil)) (by decide)
private theorem p_lg_59794633 : Nat.Prime 59794633 := lower_lucas 59794633 26 5 [2, 3, 276827] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_276827 prNil))) (by decide)
private theorem p_lg_64311859 : Nat.Prime 64311859 := lower_lucas 64311859 26 2 [2, 3, 13, 274837] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_lg_274837 prNil)))) (by decide)
private theorem p_lg_67643593 : Nat.Prime 67643593 := lower_lucas 67643593 27 5 [2, 3, 79, 35677] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_79 (prCons p_sm_35677 prNil)))) (by decide)
private theorem p_lg_69039623 : Nat.Prime 69039623 := lower_lucas 69039623 27 5 [2, 211, 163601] (prCons p_sm_2 (prCons p_sm_211 (prCons p_lg_163601 prNil))) (by decide)
private theorem p_lg_69315739 : Nat.Prime 69315739 := lower_lucas 69315739 27 2 [2, 3, 71, 162713] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_71 (prCons p_lg_162713 prNil)))) (by decide)
private theorem p_lg_69797251 : Nat.Prime 69797251 := lower_lucas 69797251 27 10 [2, 3, 5, 67, 463] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_67 (prCons p_sm_463 prNil))))) (by decide)
private theorem p_lg_70061269 : Nat.Prime 70061269 := lower_lucas 70061269 27 6 [2, 3, 5838439] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_5838439 prNil))) (by decide)
private theorem p_lg_70551739 : Nat.Prime 70551739 := lower_lucas 70551739 27 2 [2, 3, 3919541] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_3919541 prNil))) (by decide)
private theorem p_lg_70624583 : Nat.Prime 70624583 := lower_lucas 70624583 27 5 [2, 7, 23, 31333] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_23 (prCons p_sm_31333 prNil)))) (by decide)
private theorem p_lg_73179521 : Nat.Prime 73179521 := lower_lucas 73179521 27 3 [2, 5, 114343] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_114343 prNil))) (by decide)
private theorem p_lg_73237667 : Nat.Prime 73237667 := lower_lucas 73237667 27 2 [2, 17, 19, 113371] (prCons p_sm_2 (prCons p_sm_17 (prCons p_sm_19 (prCons p_sm_113371 prNil)))) (by decide)
private theorem p_lg_86479157 : Nat.Prime 86479157 := lower_lucas 86479157 27 2 [2, 21619789] (prCons p_sm_2 (prCons p_lg_21619789 prNil)) (by decide)
private theorem p_lg_91328287 : Nat.Prime 91328287 := lower_lucas 91328287 27 3 [2, 3, 7, 2174483] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_2174483 prNil)))) (by decide)
private theorem p_lg_91382449 : Nat.Prime 91382449 := lower_lucas 91382449 27 17 [2, 3, 1903801] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_1903801 prNil))) (by decide)
private theorem p_lg_92478677 : Nat.Prime 92478677 := lower_lucas 92478677 27 2 [2, 23, 1005203] (prCons p_sm_2 (prCons p_sm_23 (prCons p_lg_1005203 prNil))) (by decide)
private theorem p_lg_92716037 : Nat.Prime 92716037 := lower_lucas 92716037 27 2 [2, 7, 23, 131, 157] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_23 (prCons p_sm_131 (prCons p_sm_157 prNil))))) (by decide)
private theorem p_lg_92822207 : Nat.Prime 92822207 := lower_lucas 92822207 27 5 [2, 2389, 19427] (prCons p_sm_2 (prCons p_sm_2389 (prCons p_sm_19427 prNil))) (by decide)
private theorem p_lg_93182189 : Nat.Prime 93182189 := lower_lucas 93182189 27 2 [2, 11, 2117777] (prCons p_sm_2 (prCons p_sm_11 (prCons p_lg_2117777 prNil))) (by decide)
private theorem p_lg_102843427 : Nat.Prime 102843427 := lower_lucas 102843427 27 3 [2, 3, 7, 47, 53, 983] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_47 (prCons p_sm_53 (prCons p_sm_983 prNil)))))) (by decide)
private theorem p_lg_104214391 : Nat.Prime 104214391 := lower_lucas 104214391 27 3 [2, 3, 5, 7, 496259] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_lg_496259 prNil))))) (by decide)
private theorem p_lg_105601931 : Nat.Prime 105601931 := lower_lucas 105601931 27 2 [2, 5, 7, 953, 1583] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_953 (prCons p_sm_1583 prNil))))) (by decide)
private theorem p_lg_108127177 : Nat.Prime 108127177 := lower_lucas 108127177 27 5 [2, 3, 19, 59, 4019] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_sm_59 (prCons p_sm_4019 prNil))))) (by decide)
private theorem p_lg_108279109 : Nat.Prime 108279109 := lower_lucas 108279109 27 6 [2, 3, 7, 429679] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_429679 prNil)))) (by decide)
private theorem p_lg_109578751 : Nat.Prime 109578751 := lower_lucas 109578751 27 6 [2, 3, 5, 29221] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_29221 prNil)))) (by decide)
private theorem p_lg_111112933 : Nat.Prime 111112933 := lower_lucas 111112933 27 2 [2, 3, 7, 1031, 1283] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_1031 (prCons p_sm_1283 prNil))))) (by decide)
private theorem p_lg_112795117 : Nat.Prime 112795117 := lower_lucas 112795117 27 2 [2, 3, 7, 1342799] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_1342799 prNil)))) (by decide)
private theorem p_lg_129858511 : Nat.Prime 129858511 := lower_lucas 129858511 27 3 [2, 3, 5, 4328617] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_4328617 prNil)))) (by decide)
private theorem p_lg_132509453 : Nat.Prime 132509453 := lower_lucas 132509453 27 2 [2, 1301, 25463] (prCons p_sm_2 (prCons p_sm_1301 (prCons p_sm_25463 prNil))) (by decide)
private theorem p_lg_132777503 : Nat.Prime 132777503 := lower_lucas 132777503 27 5 [2, 11, 13, 464257] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_13 (prCons p_lg_464257 prNil)))) (by decide)
private theorem p_lg_133668043 : Nat.Prime 133668043 := lower_lucas 133668043 27 2 [2, 3, 17, 23, 227, 251] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_23 (prCons p_sm_227 (prCons p_sm_251 prNil)))))) (by decide)
private theorem p_lg_134845903 : Nat.Prime 134845903 := lower_lucas 134845903 28 3 [2, 3, 7491439] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_7491439 prNil))) (by decide)
private theorem p_lg_135002383 : Nat.Prime 135002383 := lower_lucas 135002383 28 6 [2, 3, 71, 316907] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_71 (prCons p_lg_316907 prNil)))) (by decide)
private theorem p_lg_135919493 : Nat.Prime 135919493 := lower_lucas 135919493 28 2 [2, 33979873] (prCons p_sm_2 (prCons p_lg_33979873 prNil)) (by decide)
private theorem p_lg_138079247 : Nat.Prime 138079247 := lower_lucas 138079247 28 5 [2, 69039623] (prCons p_sm_2 (prCons p_lg_69039623 prNil)) (by decide)
private theorem p_lg_139614053 : Nat.Prime 139614053 := lower_lucas 139614053 28 2 [2, 19, 1837027] (prCons p_sm_2 (prCons p_sm_19 (prCons p_lg_1837027 prNil))) (by decide)
private theorem p_lg_140004797 : Nat.Prime 140004797 := lower_lucas 140004797 28 2 [2, 2531, 13829] (prCons p_sm_2 (prCons p_sm_2531 (prCons p_sm_13829 prNil))) (by decide)
private theorem p_lg_170290499 : Nat.Prime 170290499 := lower_lucas 170290499 28 6 [2, 7, 317, 38371] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_317 (prCons p_sm_38371 prNil)))) (by decide)
private theorem p_lg_172277029 : Nat.Prime 172277029 := lower_lucas 172277029 28 6 [2, 3, 7, 11, 19, 3271] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_19 (prCons p_sm_3271 prNil)))))) (by decide)
private theorem p_lg_178551619 : Nat.Prime 178551619 := lower_lucas 178551619 28 2 [2, 3, 7, 1951, 2179] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_1951 (prCons p_sm_2179 prNil))))) (by decide)
private theorem p_lg_179131439 : Nat.Prime 179131439 := lower_lucas 179131439 28 7 [2, 71, 1261489] (prCons p_sm_2 (prCons p_sm_71 (prCons p_lg_1261489 prNil))) (by decide)
private theorem p_lg_179308141 : Nat.Prime 179308141 := lower_lucas 179308141 28 6 [2, 3, 5, 11, 263, 1033] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_263 (prCons p_sm_1033 prNil)))))) (by decide)
private theorem p_lg_180743929 : Nat.Prime 180743929 := lower_lucas 180743929 28 26 [2, 3, 2341, 3217] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_2341 (prCons p_sm_3217 prNil)))) (by decide)
private theorem p_lg_182860501 : Nat.Prime 182860501 := lower_lucas 182860501 28 2 [2, 3, 5, 17, 71, 101] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_17 (prCons p_sm_71 (prCons p_sm_101 prNil)))))) (by decide)
private theorem p_lg_183747869 : Nat.Prime 183747869 := lower_lucas 183747869 28 2 [2, 45936967] (prCons p_sm_2 (prCons p_lg_45936967 prNil)) (by decide)
private theorem p_lg_185451379 : Nat.Prime 185451379 := lower_lucas 185451379 28 2 [2, 3, 7, 47, 13421] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_47 (prCons p_sm_13421 prNil))))) (by decide)
private theorem p_lg_186570029 : Nat.Prime 186570029 := lower_lucas 186570029 28 2 [2, 31, 101, 14897] (prCons p_sm_2 (prCons p_sm_31 (prCons p_sm_101 (prCons p_sm_14897 prNil)))) (by decide)
private theorem p_lg_187214479 : Nat.Prime 187214479 := lower_lucas 187214479 28 3 [2, 3, 11, 433, 6551] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_433 (prCons p_sm_6551 prNil))))) (by decide)
private theorem p_lg_187253179 : Nat.Prime 187253179 := lower_lucas 187253179 28 3 [2, 3, 7, 4458409] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_4458409 prNil)))) (by decide)
private theorem p_lg_260032961 : Nat.Prime 260032961 := lower_lucas 260032961 28 3 [2, 5, 11, 31, 2383] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_31 (prCons p_sm_2383 prNil))))) (by decide)
private theorem p_lg_260172631 : Nat.Prime 260172631 := lower_lucas 260172631 28 15 [2, 3, 5, 29, 83, 1201] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_29 (prCons p_sm_83 (prCons p_sm_1201 prNil)))))) (by decide)
private theorem p_lg_262095221 : Nat.Prime 262095221 := lower_lucas 262095221 28 3 [2, 5, 13104761] (prCons p_sm_2 (prCons p_sm_5 (prCons p_lg_13104761 prNil))) (by decide)
private theorem p_lg_264032971 : Nat.Prime 264032971 := lower_lucas 264032971 28 10 [2, 3, 5, 73, 120563] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_73 (prCons p_lg_120563 prNil))))) (by decide)
private theorem p_lg_265282139 : Nat.Prime 265282139 := lower_lucas 265282139 28 2 [2, 11, 23, 223, 2351] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_23 (prCons p_sm_223 (prCons p_sm_2351 prNil))))) (by decide)
private theorem p_lg_266402351 : Nat.Prime 266402351 := lower_lucas 266402351 28 13 [2, 5, 5328047] (prCons p_sm_2 (prCons p_sm_5 (prCons p_lg_5328047 prNil))) (by decide)
private theorem p_lg_266458889 : Nat.Prime 266458889 := lower_lucas 266458889 28 3 [2, 19, 31, 193, 293] (prCons p_sm_2 (prCons p_sm_19 (prCons p_sm_31 (prCons p_sm_193 (prCons p_sm_293 prNil))))) (by decide)
private theorem p_lg_267373913 : Nat.Prime 267373913 := lower_lucas 267373913 28 3 [2, 13, 2570903] (prCons p_sm_2 (prCons p_sm_13 (prCons p_lg_2570903 prNil))) (by decide)
private theorem p_lg_269603387 : Nat.Prime 269603387 := lower_lucas 269603387 29 2 [2, 13, 37, 280253] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_37 (prCons p_lg_280253 prNil)))) (by decide)
private theorem p_lg_269976397 : Nat.Prime 269976397 := lower_lucas 269976397 29 2 [2, 3, 19, 31, 38197] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_sm_31 (prCons p_sm_38197 prNil))))) (by decide)
private theorem p_lg_273602731 : Nat.Prime 273602731 := lower_lucas 273602731 29 10 [2, 3, 5, 9120091] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_9120091 prNil)))) (by decide)
private theorem p_lg_279083411 : Nat.Prime 279083411 := lower_lucas 279083411 29 2 [2, 5, 27908341] (prCons p_sm_2 (prCons p_sm_5 (prCons p_lg_27908341 prNil))) (by decide)
private theorem p_lg_279739151 : Nat.Prime 279739151 := lower_lucas 279739151 29 17 [2, 5, 787, 7109] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_787 (prCons p_sm_7109 prNil)))) (by decide)
private theorem p_lg_279748811 : Nat.Prime 279748811 := lower_lucas 279748811 29 6 [2, 5, 11, 2543171] (prCons p_sm_2 (prCons p_sm_5 (prCons p_sm_11 (prCons p_lg_2543171 prNil)))) (by decide)
private theorem p_lg_280465447 : Nat.Prime 280465447 := lower_lucas 280465447 29 3 [2, 3, 4483, 10427] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_4483 (prCons p_sm_10427 prNil)))) (by decide)
private theorem p_lg_280763671 : Nat.Prime 280763671 := lower_lucas 280763671 29 3 [2, 3, 5, 11, 17, 50047] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_17 (prCons p_sm_50047 prNil)))))) (by decide)
private theorem p_lg_282449551 : Nat.Prime 282449551 := lower_lucas 282449551 29 6 [2, 3, 5, 1882997] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_1882997 prNil)))) (by decide)
private theorem p_lg_511979387 : Nat.Prime 511979387 := lower_lucas 511979387 29 2 [2, 97, 2639069] (prCons p_sm_2 (prCons p_sm_97 (prCons p_lg_2639069 prNil))) (by decide)
private theorem p_lg_515143457 : Nat.Prime 515143457 := lower_lucas 515143457 29 3 [2, 16098233] (prCons p_sm_2 (prCons p_lg_16098233 prNil)) (by decide)
private theorem p_lg_515384213 : Nat.Prime 515384213 := lower_lucas 515384213 29 2 [2, 7, 331, 55609] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_331 (prCons p_sm_55609 prNil)))) (by decide)
private theorem p_lg_515884997 : Nat.Prime 515884997 := lower_lucas 515884997 29 3 [2, 11, 2221, 5279] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_2221 (prCons p_sm_5279 prNil)))) (by decide)
private theorem p_lg_516497477 : Nat.Prime 516497477 := lower_lucas 516497477 29 2 [2, 11, 23, 47, 10859] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_23 (prCons p_sm_47 (prCons p_sm_10859 prNil))))) (by decide)
private theorem p_lg_521112499 : Nat.Prime 521112499 := lower_lucas 521112499 29 2 [2, 3, 131, 331, 2003] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_131 (prCons p_sm_331 (prCons p_sm_2003 prNil))))) (by decide)
private theorem p_lg_523236167 : Nat.Prime 523236167 := lower_lucas 523236167 29 5 [2, 17, 31, 37, 13417] (prCons p_sm_2 (prCons p_sm_17 (prCons p_sm_31 (prCons p_sm_37 (prCons p_sm_13417 prNil))))) (by decide)
private theorem p_lg_528874009 : Nat.Prime 528874009 := lower_lucas 528874009 29 7 [2, 3, 13, 83, 1571] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_83 (prCons p_sm_1571 prNil))))) (by decide)
private theorem p_lg_531731149 : Nat.Prime 531731149 := lower_lucas 531731149 29 2 [2, 3, 13, 3408533] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_lg_3408533 prNil)))) (by decide)
private theorem p_lg_534049319 : Nat.Prime 534049319 := lower_lucas 534049319 29 11 [2, 11, 24274969] (prCons p_sm_2 (prCons p_sm_11 (prCons p_lg_24274969 prNil))) (by decide)
private theorem p_lg_534182069 : Nat.Prime 534182069 := lower_lucas 534182069 29 2 [2, 7, 199, 95869] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_199 (prCons p_sm_95869 prNil)))) (by decide)
private theorem p_lg_534747827 : Nat.Prime 534747827 := lower_lucas 534747827 29 2 [2, 267373913] (prCons p_sm_2 (prCons p_lg_267373913 prNil)) (by decide)
private theorem p_lg_541091647 : Nat.Prime 541091647 := lower_lucas 541091647 30 3 [2, 3, 30060647] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_30060647 prNil))) (by decide)
private theorem p_lg_542860379 : Nat.Prime 542860379 := lower_lucas 542860379 30 2 [2, 211, 1286399] (prCons p_sm_2 (prCons p_sm_211 (prCons p_lg_1286399 prNil))) (by decide)
private theorem p_lg_543563467 : Nat.Prime 543563467 := lower_lucas 543563467 30 2 [2, 3, 1933, 46867] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1933 (prCons p_sm_46867 prNil)))) (by decide)
private theorem p_lg_544058527 : Nat.Prime 544058527 := lower_lucas 544058527 30 5 [2, 3, 11, 83, 99317] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_83 (prCons p_sm_99317 prNil))))) (by decide)
private theorem p_lg_549097979 : Nat.Prime 549097979 := lower_lucas 549097979 30 2 [2, 11, 13, 31, 61933] (prCons p_sm_2 (prCons p_sm_11 (prCons p_sm_13 (prCons p_sm_31 (prCons p_sm_61933 prNil))))) (by decide)
private theorem p_lg_551051437 : Nat.Prime 551051437 := lower_lucas 551051437 30 5 [2, 3, 13, 3532381] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_lg_3532381 prNil)))) (by decide)
private theorem p_lg_552164159 : Nat.Prime 552164159 := lower_lucas 552164159 30 7 [2, 7, 13, 97, 31277] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_13 (prCons p_sm_97 (prCons p_sm_31277 prNil))))) (by decide)
private theorem p_lg_552489887 : Nat.Prime 552489887 := lower_lucas 552489887 30 5 [2, 13, 43, 263, 1879] (prCons p_sm_2 (prCons p_sm_13 (prCons p_sm_43 (prCons p_sm_263 (prCons p_sm_1879 prNil))))) (by decide)
private theorem p_lg_553315327 : Nat.Prime 553315327 := lower_lucas 553315327 30 6 [2, 3, 73, 137, 9221] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_73 (prCons p_sm_137 (prCons p_sm_9221 prNil))))) (by decide)
private theorem p_lg_553949243 : Nat.Prime 553949243 := lower_lucas 553949243 30 6 [2, 7, 11, 29, 71, 1747] (prCons p_sm_2 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_29 (prCons p_sm_71 (prCons p_sm_1747 prNil)))))) (by decide)
private theorem p_lg_556784467 : Nat.Prime 556784467 := lower_lucas 556784467 30 2 [2, 3, 7, 47, 282059] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_47 (prCons p_lg_282059 prNil))))) (by decide)
private theorem p_lg_558320197 : Nat.Prime 558320197 := lower_lucas 558320197 30 2 [2, 3, 7, 6646669] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_6646669 prNil)))) (by decide)
private theorem p_lg_558513073 : Nat.Prime 558513073 := lower_lucas 558513073 30 5 [2, 3, 13, 61, 67, 73] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_61 (prCons p_sm_67 (prCons p_sm_73 prNil)))))) (by decide)
private theorem p_lg_559304507 : Nat.Prime 559304507 := lower_lucas 559304507 30 2 [2, 37, 109, 69341] (prCons p_sm_2 (prCons p_sm_37 (prCons p_sm_109 (prCons p_sm_69341 prNil)))) (by decide)
private theorem p_lg_563502617 : Nat.Prime 563502617 := lower_lucas 563502617 30 3 [2, 43, 1638089] (prCons p_sm_2 (prCons p_sm_43 (prCons p_lg_1638089 prNil))) (by decide)
private theorem p_lg_12233035489 : Nat.Prime 12233035489 := lower_lucas 12233035489 34 7 [2, 3, 31, 389, 10567] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_sm_389 (prCons p_sm_10567 prNil))))) (by decide)
private theorem p_lg_12234351001 : Nat.Prime 12234351001 := lower_lucas 12234351001 34 13 [2, 3, 5, 4078117] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_4078117 prNil)))) (by decide)
private theorem p_lg_12237464257 : Nat.Prime 12237464257 := lower_lucas 12237464257 34 5 [2, 3, 43, 53, 27967] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_43 (prCons p_sm_53 (prCons p_sm_27967 prNil))))) (by decide)
private theorem p_lg_12238775761 : Nat.Prime 12238775761 := lower_lucas 12238775761 34 19 [2, 3, 5, 191, 313, 853] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_191 (prCons p_sm_313 (prCons p_sm_853 prNil)))))) (by decide)
private theorem p_lg_12241455529 : Nat.Prime 12241455529 := lower_lucas 12241455529 34 17 [2, 3, 83, 631, 9739] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_83 (prCons p_sm_631 (prCons p_sm_9739 prNil))))) (by decide)
private theorem p_lg_12242758729 : Nat.Prime 12242758729 := lower_lucas 12242758729 34 7 [2, 3, 359, 1420933] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_359 (prCons p_lg_1420933 prNil)))) (by decide)
private theorem p_lg_12243668449 : Nat.Prime 12243668449 := lower_lucas 12243668449 34 7 [2, 3, 11, 47, 246689] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_47 (prCons p_lg_246689 prNil))))) (by decide)
private theorem p_lg_12250284721 : Nat.Prime 12250284721 := lower_lucas 12250284721 34 7 [2, 3, 5, 1021, 49993] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_1021 (prCons p_sm_49993 prNil))))) (by decide)
private theorem p_lg_12256925641 : Nat.Prime 12256925641 := lower_lucas 12256925641 34 19 [2, 3, 5, 263, 388369] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_263 (prCons p_lg_388369 prNil))))) (by decide)
private theorem p_lg_12260915929 : Nat.Prime 12260915929 := lower_lucas 12260915929 34 13 [2, 3, 170290499] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_170290499 prNil))) (by decide)
private theorem p_lg_12261357841 : Nat.Prime 12261357841 := lower_lucas 12261357841 34 11 [2, 3, 5, 51088991] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_51088991 prNil)))) (by decide)
private theorem p_lg_12265341961 : Nat.Prime 12265341961 := lower_lucas 12265341961 34 7 [2, 3, 5, 7433, 13751] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7433 (prCons p_sm_13751 prNil))))) (by decide)
private theorem p_lg_12266227969 : Nat.Prime 12266227969 := lower_lucas 12266227969 34 17 [2, 3, 131, 121921] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_131 (prCons p_lg_121921 prNil)))) (by decide)
private theorem p_lg_12270226321 : Nat.Prime 12270226321 := lower_lucas 12270226321 34 7 [2, 3, 5, 11, 1549271] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_lg_1549271 prNil))))) (by decide)
private theorem p_lg_12271543849 : Nat.Prime 12271543849 := lower_lucas 12271543849 34 7 [2, 3, 56812703] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_56812703 prNil))) (by decide)
private theorem p_lg_12278192209 : Nat.Prime 12278192209 := lower_lucas 12278192209 34 7 [2, 3, 13441, 19031] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13441 (prCons p_sm_19031 prNil)))) (by decide)
private theorem p_lg_12279565489 : Nat.Prime 12279565489 := lower_lucas 12279565489 34 17 [2, 3, 1741, 146941] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1741 (prCons p_lg_146941 prNil)))) (by decide)
private theorem p_lg_12280854241 : Nat.Prime 12280854241 := lower_lucas 12280854241 34 7 [2, 3, 5, 73, 116827] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_73 (prCons p_sm_116827 prNil))))) (by decide)
private theorem p_lg_12281297521 : Nat.Prime 12281297521 := lower_lucas 12281297521 34 7 [2, 3, 5, 19, 37, 83, 877] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_19 (prCons p_sm_37 (prCons p_sm_83 (prCons p_sm_877 prNil))))))) (by decide)
private theorem p_lg_12287505289 : Nat.Prime 12287505289 := lower_lucas 12287505289 34 7 [2, 3, 511979387] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_511979387 prNil))) (by decide)
private theorem p_lg_12290604793 : Nat.Prime 12290604793 := lower_lucas 12290604793 34 7 [2, 3, 5569, 91957] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5569 (prCons p_sm_91957 prNil)))) (by decide)
private theorem p_lg_12294159529 : Nat.Prime 12294159529 := lower_lucas 12294159529 34 29 [2, 3, 7, 73179521] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_73179521 prNil)))) (by decide)
private theorem p_lg_12294608041 : Nat.Prime 12294608041 := lower_lucas 12294608041 34 17 [2, 3, 5, 11, 13, 18371] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_13 (prCons p_sm_18371 prNil)))))) (by decide)
private theorem p_lg_12298589161 : Nat.Prime 12298589161 := lower_lucas 12298589161 34 7 [2, 3, 5, 11, 13, 131, 5471] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_13 (prCons p_sm_131 (prCons p_sm_5471 prNil))))))) (by decide)
private theorem p_lg_12300813169 : Nat.Prime 12300813169 := lower_lucas 12300813169 34 11 [2, 3, 7, 36609563] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_36609563 prNil)))) (by decide)
private theorem p_lg_12302582569 : Nat.Prime 12302582569 := lower_lucas 12302582569 34 11 [2, 3, 1489, 344263] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1489 (prCons p_lg_344263 prNil)))) (by decide)
private theorem p_lg_12303544969 : Nat.Prime 12303544969 := lower_lucas 12303544969 34 29 [2, 3, 11, 13, 139, 8597] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_13 (prCons p_sm_139 (prCons p_sm_8597 prNil)))))) (by decide)
private theorem p_lg_12303928057 : Nat.Prime 12303928057 := lower_lucas 12303928057 34 10 [2, 3, 7, 73237667] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_73237667 prNil)))) (by decide)
private theorem p_lg_12304811209 : Nat.Prime 12304811209 := lower_lucas 12304811209 34 13 [2, 3, 17, 30158851] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_lg_30158851 prNil)))) (by decide)
private theorem p_lg_12306130513 : Nat.Prime 12306130513 := lower_lucas 12306130513 34 7 [2, 3, 13, 29, 31, 21937] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_29 (prCons p_sm_31 (prCons p_sm_21937 prNil)))))) (by decide)
private theorem p_lg_12307468609 : Nat.Prime 12307468609 := lower_lucas 12307468609 34 11 [2, 3, 709, 30137] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_709 (prCons p_sm_30137 prNil)))) (by decide)
private theorem p_lg_12309236833 : Nat.Prime 12309236833 := lower_lucas 12309236833 34 5 [2, 3, 47, 101, 27011] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_47 (prCons p_sm_101 (prCons p_sm_27011 prNil))))) (by decide)
private theorem p_lg_12310124689 : Nat.Prime 12310124689 := lower_lucas 12310124689 34 13 [2, 3, 9498553] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_9498553 prNil))) (by decide)
private theorem p_lg_12314119249 : Nat.Prime 12314119249 := lower_lucas 12314119249 34 7 [2, 3, 181, 472457] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_181 (prCons p_lg_472457 prNil)))) (by decide)
private theorem p_lg_12315894553 : Nat.Prime 12315894553 := lower_lucas 12315894553 34 5 [2, 3, 13, 41, 320927] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_41 (prCons p_lg_320927 prNil))))) (by decide)
private theorem p_lg_12318558409 : Nat.Prime 12318558409 := lower_lucas 12318558409 34 7 [2, 3, 13, 23, 21193] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_23 (prCons p_sm_21193 prNil))))) (by decide)
private theorem p_lg_12327442321 : Nat.Prime 12327442321 := lower_lucas 12327442321 34 7 [2, 3, 5, 3853, 13331] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_3853 (prCons p_sm_13331 prNil))))) (by decide)
private theorem p_lg_12327887449 : Nat.Prime 12327887449 := lower_lucas 12327887449 34 7 [2, 3, 57073553] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_57073553 prNil))) (by decide)
private theorem p_lg_12330547969 : Nat.Prime 12330547969 := lower_lucas 12330547969 34 7 [2, 3, 73, 219937] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_73 (prCons p_lg_219937 prNil)))) (by decide)
private theorem p_lg_12331882081 : Nat.Prime 12331882081 := lower_lucas 12331882081 34 17 [2, 3, 5, 7, 71, 17231] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_71 (prCons p_sm_17231 prNil)))))) (by decide)
private theorem p_lg_12332769769 : Nat.Prime 12332769769 := lower_lucas 12332769769 34 14 [2, 3, 11, 15571679] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_lg_15571679 prNil)))) (by decide)
private theorem p_lg_12341211241 : Nat.Prime 12341211241 := lower_lucas 12341211241 34 13 [2, 3, 5, 102843427] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_102843427 prNil)))) (by decide)
private theorem p_lg_12343876729 : Nat.Prime 12343876729 := lower_lucas 12343876729 34 11 [2, 3, 151, 3406147] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_151 (prCons p_lg_3406147 prNil)))) (by decide)
private theorem p_lg_12345234529 : Nat.Prime 12345234529 := lower_lucas 12345234529 34 7 [2, 3, 11, 11690563] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_lg_11690563 prNil)))) (by decide)
private theorem p_lg_12347432281 : Nat.Prime 12347432281 := lower_lucas 12347432281 34 11 [2, 3, 5, 34298423] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_34298423 prNil)))) (by decide)
private theorem p_lg_12347876929 : Nat.Prime 12347876929 := lower_lucas 12347876929 34 7 [2, 3, 64311859] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_64311859 prNil))) (by decide)
private theorem p_lg_12349268209 : Nat.Prime 12349268209 := lower_lucas 12349268209 34 14 [2, 3, 911, 31379] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_911 (prCons p_sm_31379 prNil)))) (by decide)
private theorem p_lg_12352782577 : Nat.Prime 12352782577 := lower_lucas 12352782577 34 10 [2, 3, 2437, 105601] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_2437 (prCons p_sm_105601 prNil)))) (by decide)
private theorem p_lg_12354112081 : Nat.Prime 12354112081 := lower_lucas 12354112081 34 7 [2, 3, 5, 17158489] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_17158489 prNil)))) (by decide)
private theorem p_lg_12362549929 : Nat.Prime 12362549929 := lower_lucas 12362549929 34 17 [2, 3, 41, 12563567] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_lg_12563567 prNil)))) (by decide)
private theorem p_lg_12363442969 : Nat.Prime 12363442969 := lower_lucas 12363442969 34 7 [2, 3, 515143457] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_515143457 prNil))) (by decide)
private theorem p_lg_12367891009 : Nat.Prime 12367891009 := lower_lucas 12367891009 34 14 [2, 3, 11, 19, 71, 1447] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_19 (prCons p_sm_71 (prCons p_sm_1447 prNil)))))) (by decide)
private theorem p_lg_12369221113 : Nat.Prime 12369221113 := lower_lucas 12369221113 34 5 [2, 3, 515384213] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_515384213 prNil))) (by decide)
private theorem p_lg_12371450017 : Nat.Prime 12371450017 := lower_lucas 12371450017 34 5 [2, 3, 61, 233, 9067] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_61 (prCons p_sm_233 (prCons p_sm_9067 prNil))))) (by decide)
private theorem p_lg_12371893921 : Nat.Prime 12371893921 := lower_lucas 12371893921 34 11 [2, 3, 5, 8591593] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_8591593 prNil)))) (by decide)
private theorem p_lg_12377306737 : Nat.Prime 12377306737 := lower_lucas 12377306737 34 5 [2, 3, 9550391] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_9550391 prNil))) (by decide)
private theorem p_lg_12379456849 : Nat.Prime 12379456849 := lower_lucas 12379456849 34 23 [2, 3, 11, 17, 1379173] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_17 (prCons p_lg_1379173 prNil))))) (by decide)
private theorem p_lg_12380797249 : Nat.Prime 12380797249 := lower_lucas 12380797249 34 13 [2, 3, 191, 337609] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_191 (prCons p_lg_337609 prNil)))) (by decide)
private theorem p_lg_12381239929 : Nat.Prime 12381239929 := lower_lucas 12381239929 34 13 [2, 3, 515884997] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_515884997 prNil))) (by decide)
private theorem p_lg_12387913561 : Nat.Prime 12387913561 := lower_lucas 12387913561 34 17 [2, 3, 5, 11, 89, 35149] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_89 (prCons p_sm_35149 prNil)))))) (by decide)
private theorem p_lg_12391478977 : Nat.Prime 12391478977 := lower_lucas 12391478977 34 13 [2, 3, 17, 19, 199811] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_19 (prCons p_lg_199811 prNil))))) (by decide)
private theorem p_lg_12392813809 : Nat.Prime 12392813809 := lower_lucas 12392813809 34 14 [2, 3, 1567, 18307] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1567 (prCons p_sm_18307 prNil)))) (by decide)
private theorem p_lg_12395939449 : Nat.Prime 12395939449 := lower_lucas 12395939449 34 19 [2, 3, 516497477] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_516497477 prNil))) (by decide)
private theorem p_lg_12396818569 : Nat.Prime 12396818569 := lower_lucas 12396818569 34 13 [2, 3, 15937, 32411] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_15937 (prCons p_sm_32411 prNil)))) (by decide)
private theorem p_lg_12398154529 : Nat.Prime 12398154529 := lower_lucas 12398154529 34 11 [2, 3, 127, 1016909] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_127 (prCons p_lg_1016909 prNil)))) (by decide)
private theorem p_lg_12403946089 : Nat.Prime 12403946089 := lower_lucas 12403946089 34 11 [2, 3, 172277029] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_172277029 prNil))) (by decide)
private theorem p_lg_12411969769 : Nat.Prime 12411969769 := lower_lucas 12411969769 34 19 [2, 3, 11, 659, 7927] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_659 (prCons p_sm_7927 prNil))))) (by decide)
private theorem p_lg_12415977289 : Nat.Prime 12415977289 := lower_lucas 12415977289 34 31 [2, 3, 11, 13, 1205903] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_13 (prCons p_lg_1205903 prNil))))) (by decide)
private theorem p_lg_12416883889 : Nat.Prime 12416883889 := lower_lucas 12416883889 34 13 [2, 3, 971, 266411] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_971 (prCons p_lg_266411 prNil)))) (by decide)
private theorem p_lg_12418655209 : Nat.Prime 12418655209 := lower_lucas 12418655209 34 23 [2, 3, 19, 823, 33091] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_sm_823 (prCons p_sm_33091 prNil))))) (by decide)
private theorem p_lg_12419542273 : Nat.Prime 12419542273 := lower_lucas 12419542273 34 5 [2, 3, 16171279] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_16171279 prNil))) (by decide)
private theorem p_lg_12424892377 : Nat.Prime 12424892377 := lower_lucas 12424892377 34 10 [2, 3, 13, 19, 23, 91129] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_19 (prCons p_sm_23 (prCons p_sm_91129 prNil)))))) (by decide)
private theorem p_lg_12429352129 : Nat.Prime 12429352129 := lower_lucas 12429352129 34 11 [2, 3, 271, 238879] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_271 (prCons p_lg_238879 prNil)))) (by decide)
private theorem p_lg_12430246561 : Nat.Prime 12430246561 := lower_lucas 12430246561 34 13 [2, 3, 5, 25896347] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_25896347 prNil)))) (by decide)
private theorem p_lg_12430693537 : Nat.Prime 12430693537 := lower_lucas 12430693537 34 5 [2, 3, 83, 1560077] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_83 (prCons p_lg_1560077 prNil)))) (by decide)
private theorem p_lg_12431582689 : Nat.Prime 12431582689 := lower_lucas 12431582689 34 13 [2, 3, 7, 18499379] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_18499379 prNil)))) (by decide)
private theorem p_lg_12434301601 : Nat.Prime 12434301601 := lower_lucas 12434301601 34 13 [2, 3, 5, 7, 223, 3319] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_223 (prCons p_sm_3319 prNil)))))) (by decide)
private theorem p_lg_12436934401 : Nat.Prime 12436934401 := lower_lucas 12436934401 34 21 [2, 3, 5, 11, 727] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_727 prNil))))) (by decide)
private theorem p_lg_12439610377 : Nat.Prime 12439610377 := lower_lucas 12439610377 34 5 [2, 3, 127, 1301, 3137] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_127 (prCons p_sm_1301 (prCons p_sm_3137 prNil))))) (by decide)
private theorem p_lg_12440948809 : Nat.Prime 12440948809 := lower_lucas 12440948809 34 19 [2, 3, 6053, 85639] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_6053 (prCons p_sm_85639 prNil)))) (by decide)
private theorem p_lg_12449612689 : Nat.Prime 12449612689 := lower_lucas 12449612689 34 11 [2, 3, 1229, 211039] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1229 (prCons p_lg_211039 prNil)))) (by decide)
private theorem p_lg_12450331441 : Nat.Prime 12450331441 := lower_lucas 12450331441 34 13 [2, 3, 5, 269, 64283] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_269 (prCons p_sm_64283 prNil))))) (by decide)
private theorem p_lg_12452998609 : Nat.Prime 12452998609 := lower_lucas 12452998609 34 19 [2, 3, 86479157] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_86479157 prNil))) (by decide)
private theorem p_lg_12454337089 : Nat.Prime 12454337089 := lower_lucas 12454337089 34 7 [2, 3, 17, 163] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_163 prNil)))) (by decide)
private theorem p_lg_12457016281 : Nat.Prime 12457016281 := lower_lucas 12457016281 34 7 [2, 3, 5, 337, 102679] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_337 (prCons p_sm_102679 prNil))))) (by decide)
private theorem p_lg_12459695089 : Nat.Prime 12459695089 := lower_lucas 12459695089 34 11 [2, 3, 31, 2141, 3911] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_sm_2141 (prCons p_sm_3911 prNil))))) (by decide)
private theorem p_lg_12462820729 : Nat.Prime 12462820729 := lower_lucas 12462820729 34 11 [2, 3, 379, 1370143] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_379 (prCons p_lg_1370143 prNil)))) (by decide)
private theorem p_lg_12463757401 : Nat.Prime 12463757401 := lower_lucas 12463757401 34 11 [2, 3, 5, 17, 1221937] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_17 (prCons p_lg_1221937 prNil))))) (by decide)
private theorem p_lg_12466417057 : Nat.Prime 12466417057 := lower_lucas 12466417057 34 5 [2, 3, 129858511] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_129858511 prNil))) (by decide)
private theorem p_lg_12467764321 : Nat.Prime 12467764321 := lower_lucas 12467764321 34 14 [2, 3, 5, 11, 457, 5167] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_457 (prCons p_sm_5167 prNil)))))) (by decide)
private theorem p_lg_12469518913 : Nat.Prime 12469518913 := lower_lucas 12469518913 34 7 [2, 3, 173, 375407] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_173 (prCons p_lg_375407 prNil)))) (by decide)
private theorem p_lg_12476296537 : Nat.Prime 12476296537 := lower_lucas 12476296537 34 10 [2, 3, 11, 47258699] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_lg_47258699 prNil)))) (by decide)
private theorem p_lg_12481582129 : Nat.Prime 12481582129 := lower_lucas 12481582129 34 37 [2, 3, 260032961] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_260032961 prNil))) (by decide)
private theorem p_lg_12483816481 : Nat.Prime 12483816481 := lower_lucas 12483816481 34 7 [2, 3, 5, 8669317] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_8669317 prNil)))) (by decide)
private theorem p_lg_12484263409 : Nat.Prime 12484263409 := lower_lucas 12484263409 34 13 [2, 3, 199, 1306979] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_199 (prCons p_lg_1306979 prNil)))) (by decide)
private theorem p_lg_12488286289 : Nat.Prime 12488286289 := lower_lucas 12488286289 34 14 [2, 3, 260172631] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_260172631 prNil))) (by decide)
private theorem p_lg_12491865769 : Nat.Prime 12491865769 := lower_lucas 12491865769 34 13 [2, 3, 29, 157, 114319] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_29 (prCons p_sm_157 (prCons p_sm_114319 prNil))))) (by decide)
private theorem p_lg_12493215409 : Nat.Prime 12493215409 := lower_lucas 12493215409 34 14 [2, 3, 17, 15310313] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_lg_15310313 prNil)))) (by decide)
private theorem p_lg_12494556721 : Nat.Prime 12494556721 := lower_lucas 12494556721 34 7 [2, 3, 5, 239, 24203] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_239 (prCons p_sm_24203 prNil))))) (by decide)
private theorem p_lg_12494992921 : Nat.Prime 12494992921 := lower_lucas 12494992921 34 14 [2, 3, 5, 97, 197, 5449] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_97 (prCons p_sm_197 (prCons p_sm_5449 prNil)))))) (by decide)
private theorem p_lg_12497227801 : Nat.Prime 12497227801 := lower_lucas 12497227801 34 13 [2, 3, 5, 97, 214729] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_97 (prCons p_lg_214729 prNil))))) (by decide)
private theorem p_lg_12499016689 : Nat.Prime 12499016689 := lower_lucas 12499016689 34 7 [2, 3, 9644303] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_9644303 prNil))) (by decide)
private theorem p_lg_12503936329 : Nat.Prime 12503936329 := lower_lucas 12503936329 34 7 [2, 3, 13, 19, 593, 3557] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_19 (prCons p_sm_593 (prCons p_sm_3557 prNil)))))) (by decide)
private theorem p_lg_12505281409 : Nat.Prime 12505281409 := lower_lucas 12505281409 34 19 [2, 3, 2281, 4759] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_2281 (prCons p_sm_4759 prNil)))) (by decide)
private theorem p_lg_12505726921 : Nat.Prime 12505726921 := lower_lucas 12505726921 34 17 [2, 3, 5, 104214391] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_104214391 prNil)))) (by decide)
private theorem p_lg_12506699977 : Nat.Prime 12506699977 := lower_lucas 12506699977 34 5 [2, 3, 521112499] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_521112499 prNil))) (by decide)
private theorem p_lg_12509751433 : Nat.Prime 12509751433 := lower_lucas 12509751433 34 5 [2, 3, 307, 823, 2063] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_307 (prCons p_sm_823 (prCons p_sm_2063 prNil))))) (by decide)
private theorem p_lg_12511992937 : Nat.Prime 12511992937 := lower_lucas 12511992937 34 5 [2, 3, 19, 27438581] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_lg_27438581 prNil)))) (by decide)
private theorem p_lg_12513335257 : Nat.Prime 12513335257 := lower_lucas 12513335257 34 5 [2, 3, 31, 5606333] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_lg_5606333 prNil)))) (by decide)
private theorem p_lg_12514674841 : Nat.Prime 12514674841 := lower_lucas 12514674841 34 34 [2, 3, 5, 7069, 14753] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7069 (prCons p_sm_14753 prNil))))) (by decide)
private theorem p_lg_12515136769 : Nat.Prime 12515136769 := lower_lucas 12515136769 34 13 [2, 3, 53, 127, 269] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_53 (prCons p_sm_127 (prCons p_sm_269 prNil))))) (by decide)
private theorem p_lg_12520045129 : Nat.Prime 12520045129 := lower_lucas 12520045129 34 19 [2, 3, 607, 673, 1277] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_607 (prCons p_sm_673 (prCons p_sm_1277 prNil))))) (by decide)
private theorem p_lg_12524519593 : Nat.Prime 12524519593 := lower_lucas 12524519593 34 5 [2, 3, 13, 1559, 2861] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_1559 (prCons p_sm_2861 prNil))))) (by decide)
private theorem p_lg_12525862681 : Nat.Prime 12525862681 := lower_lucas 12525862681 34 11 [2, 3, 5, 73, 127, 139] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_73 (prCons p_sm_127 (prCons p_sm_139 prNil)))))) (by decide)
private theorem p_lg_12532590481 : Nat.Prime 12532590481 := lower_lucas 12532590481 34 7 [2, 3, 5, 3541, 14747] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_3541 (prCons p_sm_14747 prNil))))) (by decide)
private theorem p_lg_12533486089 : Nat.Prime 12533486089 := lower_lucas 12533486089 34 7 [2, 3, 107, 211, 23131] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_107 (prCons p_sm_211 (prCons p_sm_23131 prNil))))) (by decide)
private theorem p_lg_12534822169 : Nat.Prime 12534822169 := lower_lucas 12534822169 34 23 [2, 3, 11, 47, 61, 16561] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_47 (prCons p_sm_61 (prCons p_sm_16561 prNil)))))) (by decide)
private theorem p_lg_12537952849 : Nat.Prime 12537952849 := lower_lucas 12537952849 34 17 [2, 3, 41, 137, 5167] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_137 (prCons p_sm_5167 prNil))))) (by decide)
private theorem p_lg_12538849489 : Nat.Prime 12538849489 := lower_lucas 12538849489 34 7 [2, 3, 11, 37, 641833] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_37 (prCons p_lg_641833 prNil))))) (by decide)
private theorem p_lg_12543328033 : Nat.Prime 12543328033 := lower_lucas 12543328033 34 5 [2, 3, 71, 349, 5273] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_71 (prCons p_sm_349 (prCons p_sm_5273 prNil))))) (by decide)
private theorem p_lg_12548256649 : Nat.Prime 12548256649 := lower_lucas 12548256649 34 7 [2, 3, 17, 23, 47, 1237] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_23 (prCons p_sm_47 (prCons p_sm_1237 prNil)))))) (by decide)
private theorem p_lg_12550945081 : Nat.Prime 12550945081 := lower_lucas 12550945081 34 7 [2, 3, 5, 941, 111149] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_941 (prCons p_sm_111149 prNil))))) (by decide)
private theorem p_lg_12557668009 : Nat.Prime 12557668009 := lower_lucas 12557668009 34 7 [2, 3, 523236167] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_523236167 prNil))) (by decide)
private theorem p_lg_12559019377 : Nat.Prime 12559019377 := lower_lucas 12559019377 34 10 [2, 3, 1549, 168913] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1549 (prCons p_lg_168913 prNil)))) (by decide)
private theorem p_lg_12559465249 : Nat.Prime 12559465249 := lower_lucas 12559465249 34 13 [2, 3, 11, 1039, 11447] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_1039 (prCons p_sm_11447 prNil))))) (by decide)
private theorem p_lg_12563507449 : Nat.Prime 12563507449 := lower_lucas 12563507449 34 7 [2, 3, 3931, 44389] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_3931 (prCons p_sm_44389 prNil)))) (by decide)
private theorem p_lg_12565753537 : Nat.Prime 12565753537 := lower_lucas 12565753537 34 5 [2, 3, 7, 9349519] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_9349519 prNil)))) (by decide)
private theorem p_lg_12567086089 : Nat.Prime 12567086089 := lower_lucas 12567086089 34 14 [2, 3, 43, 12177409] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_43 (prCons p_lg_12177409 prNil)))) (by decide)
private theorem p_lg_12568877281 : Nat.Prime 12568877281 := lower_lucas 12568877281 34 34 [2, 3, 5, 8728387] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_8728387 prNil)))) (by decide)
private theorem p_lg_12571118761 : Nat.Prime 12571118761 := lower_lucas 12571118761 34 7 [2, 3, 5, 31, 53, 63761] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_31 (prCons p_sm_53 (prCons p_sm_63761 prNil)))))) (by decide)
private theorem p_lg_12572924521 : Nat.Prime 12572924521 := lower_lucas 12572924521 34 17 [2, 3, 5, 13, 211, 38197] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_13 (prCons p_sm_211 (prCons p_sm_38197 prNil)))))) (by decide)
private theorem p_lg_12575155441 : Nat.Prime 12575155441 := lower_lucas 12575155441 34 23 [2, 3, 5, 52396481] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_52396481 prNil)))) (by decide)
private theorem p_lg_12578307289 : Nat.Prime 12578307289 := lower_lucas 12578307289 34 13 [2, 3, 31, 563, 30029] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_sm_563 (prCons p_sm_30029 prNil))))) (by decide)
private theorem p_lg_12580570609 : Nat.Prime 12580570609 := lower_lucas 12580570609 34 7 [2, 3, 262095221] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_262095221 prNil))) (by decide)
private theorem p_lg_12584634841 : Nat.Prime 12584634841 := lower_lucas 12584634841 34 19 [2, 3, 5, 227, 153997] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_227 (prCons p_lg_153997 prNil))))) (by decide)
private theorem p_lg_12588616561 : Nat.Prime 12588616561 := lower_lucas 12588616561 34 31 [2, 3, 5, 13, 37, 109049] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_13 (prCons p_sm_37 (prCons p_sm_109049 prNil)))))) (by decide)
private theorem p_lg_12590411809 : Nat.Prime 12590411809 := lower_lucas 12590411809 34 11 [2, 3, 13, 10088471] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_lg_10088471 prNil)))) (by decide)
private theorem p_lg_12591757393 : Nat.Prime 12591757393 := lower_lucas 12591757393 34 5 [2, 3, 127, 2065577] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_127 (prCons p_lg_2065577 prNil)))) (by decide)
private theorem p_lg_12594008617 : Nat.Prime 12594008617 := lower_lucas 12594008617 34 5 [2, 3, 7, 23, 281, 1657] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_23 (prCons p_sm_281 (prCons p_sm_1657 prNil)))))) (by decide)
private theorem p_lg_12597145849 : Nat.Prime 12597145849 := lower_lucas 12597145849 34 11 [2, 3, 7, 24994337] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_lg_24994337 prNil)))) (by decide)
private theorem p_lg_12598045561 : Nat.Prime 12598045561 := lower_lucas 12598045561 34 7 [2, 3, 5, 11664857] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_11664857 prNil)))) (by decide)
private theorem p_lg_12599392489 : Nat.Prime 12599392489 := lower_lucas 12599392489 34 7 [2, 3, 167, 3143561] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_167 (prCons p_lg_3143561 prNil)))) (by decide)
private theorem p_lg_12600196801 : Nat.Prime 12600196801 := lower_lucas 12600196801 34 7 [2, 3, 5, 83, 31627] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_83 (prCons p_sm_31627 prNil))))) (by decide)
private theorem p_lg_12600870697 : Nat.Prime 12600870697 := lower_lucas 12600870697 34 5 [2, 3, 17, 101, 101929] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_101 (prCons p_sm_101929 prNil))))) (by decide)
private theorem p_lg_12602532409 : Nat.Prime 12602532409 := lower_lucas 12602532409 34 14 [2, 3, 37, 293, 48437] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_sm_293 (prCons p_sm_48437 prNil))))) (by decide)
private theorem p_lg_12606574801 : Nat.Prime 12606574801 := lower_lucas 12606574801 34 22 [2, 3, 5, 211, 49789] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_211 (prCons p_sm_49789 prNil))))) (by decide)
private theorem p_lg_12608819809 : Nat.Prime 12608819809 := lower_lucas 12608819809 34 21 [2, 3, 13, 10103221] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_lg_10103221 prNil)))) (by decide)
private theorem p_lg_12609280561 : Nat.Prime 12609280561 := lower_lucas 12609280561 34 7 [2, 3, 5, 1213, 43313] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_1213 (prCons p_sm_43313 prNil))))) (by decide)
private theorem p_lg_12610620697 : Nat.Prime 12610620697 := lower_lucas 12610620697 34 5 [2, 3, 31, 71, 238729] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_sm_71 (prCons p_lg_238729 prNil))))) (by decide)
private theorem p_lg_12612021889 : Nat.Prime 12612021889 := lower_lucas 12612021889 34 7 [2, 3, 32843807] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_32843807 prNil))) (by decide)
private theorem p_lg_12617413009 : Nat.Prime 12617413009 := lower_lucas 12617413009 34 23 [2, 3, 5557, 47303] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5557 (prCons p_sm_47303 prNil)))) (by decide)
private theorem p_lg_12618255241 : Nat.Prime 12618255241 := lower_lucas 12618255241 34 13 [2, 3, 5, 35050709] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_35050709 prNil)))) (by decide)
private theorem p_lg_12619606057 : Nat.Prime 12619606057 := lower_lucas 12619606057 34 5 [2, 3, 17, 673, 45959] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_673 (prCons p_sm_45959 prNil))))) (by decide)
private theorem p_lg_12620054401 : Nat.Prime 12620054401 := lower_lucas 12620054401 34 7 [2, 3, 5, 103, 12763] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_103 (prCons p_sm_12763 prNil))))) (by decide)
private theorem p_lg_12622301281 : Nat.Prime 12622301281 := lower_lucas 12622301281 34 11 [2, 3, 5, 101, 9643] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_101 (prCons p_sm_9643 prNil))))) (by decide)
private theorem p_lg_12624994609 : Nat.Prime 12624994609 := lower_lucas 12624994609 34 13 [2, 3, 89, 113, 26153] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_89 (prCons p_sm_113 (prCons p_sm_26153 prNil))))) (by decide)
private theorem p_lg_12625443793 : Nat.Prime 12625443793 := lower_lucas 12625443793 34 5 [2, 3, 13, 71, 7307] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_71 (prCons p_sm_7307 prNil))))) (by decide)
private theorem p_lg_12633117649 : Nat.Prime 12633117649 := lower_lucas 12633117649 34 7 [2, 3, 6899, 38149] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_6899 (prCons p_sm_38149 prNil)))) (by decide)
private theorem p_lg_12634438897 : Nat.Prime 12634438897 := lower_lucas 12634438897 34 5 [2, 3, 17, 281, 18367] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_281 (prCons p_sm_18367 prNil))))) (by decide)
private theorem p_lg_12640280161 : Nat.Prime 12640280161 := lower_lucas 12640280161 34 14 [2, 3, 5, 26333917] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_26333917 prNil)))) (by decide)
private theorem p_lg_12647026969 : Nat.Prime 12647026969 := lower_lucas 12647026969 34 7 [2, 3, 229, 929, 2477] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_229 (prCons p_sm_929 (prCons p_sm_2477 prNil))))) (by decide)
private theorem p_lg_12651978841 : Nat.Prime 12651978841 := lower_lucas 12651978841 34 7 [2, 3, 5, 83, 1270279] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_83 (prCons p_lg_1270279 prNil))))) (by decide)
private theorem p_lg_12656475289 : Nat.Prime 12656475289 := lower_lucas 12656475289 34 7 [2, 3, 58594793] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_58594793 prNil))) (by decide)
private theorem p_lg_12657836929 : Nat.Prime 12657836929 := lower_lucas 12657836929 34 7 [2, 3, 11, 23, 113, 1153] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_23 (prCons p_sm_113 (prCons p_sm_1153 prNil)))))) (by decide)
private theorem p_lg_12665926873 : Nat.Prime 12665926873 := lower_lucas 12665926873 34 5 [2, 3, 179, 982769] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_179 (prCons p_lg_982769 prNil)))) (by decide)
private theorem p_lg_12669531961 : Nat.Prime 12669531961 := lower_lucas 12669531961 34 19 [2, 3, 5, 7393, 14281] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7393 (prCons p_sm_14281 prNil))))) (by decide)
private theorem p_lg_12672231721 : Nat.Prime 12672231721 := lower_lucas 12672231721 34 22 [2, 3, 5, 105601931] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_105601931 prNil)))) (by decide)
private theorem p_lg_12672687217 : Nat.Prime 12672687217 := lower_lucas 12672687217 34 5 [2, 3, 7, 89, 423779] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_89 (prCons p_lg_423779 prNil))))) (by decide)
private theorem p_lg_12673582609 : Nat.Prime 12673582609 := lower_lucas 12673582609 34 11 [2, 3, 264032971] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_264032971 prNil))) (by decide)
private theorem p_lg_12674932849 : Nat.Prime 12674932849 := lower_lucas 12674932849 34 11 [2, 3, 347, 253661] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_347 (prCons p_lg_253661 prNil)))) (by decide)
private theorem p_lg_12676283209 : Nat.Prime 12676283209 := lower_lucas 12676283209 34 11 [2, 3, 937, 187897] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_937 (prCons p_lg_187897 prNil)))) (by decide)
private theorem p_lg_12678997081 : Nat.Prime 12678997081 := lower_lucas 12678997081 34 17 [2, 3, 5, 53, 1993553] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_53 (prCons p_lg_1993553 prNil))))) (by decide)
private theorem p_lg_12679439089 : Nat.Prime 12679439089 := lower_lucas 12679439089 34 13 [2, 3, 2239, 117979] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_2239 (prCons p_sm_117979 prNil)))) (by decide)
private theorem p_lg_12683490601 : Nat.Prime 12683490601 := lower_lucas 12683490601 34 13 [2, 3, 5, 11, 263, 7307] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_263 (prCons p_sm_7307 prNil)))))) (by decide)
private theorem p_lg_12688449937 : Nat.Prime 12688449937 := lower_lucas 12688449937 34 10 [2, 3, 17, 61, 254911] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_61 (prCons p_lg_254911 prNil))))) (by decide)
private theorem p_lg_12691599673 : Nat.Prime 12691599673 := lower_lucas 12691599673 34 5 [2, 3, 29, 18235057] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_29 (prCons p_lg_18235057 prNil)))) (by decide)
private theorem p_lg_12692976217 : Nat.Prime 12692976217 := lower_lucas 12692976217 34 7 [2, 3, 528874009] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_528874009 prNil))) (by decide)
private theorem p_lg_12698361649 : Nat.Prime 12698361649 := lower_lucas 12698361649 34 19 [2, 3, 7, 43, 379, 773] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_43 (prCons p_sm_379 (prCons p_sm_773 prNil)))))) (by decide)
private theorem p_lg_12699273361 : Nat.Prime 12699273361 := lower_lucas 12699273361 34 7 [2, 3, 5, 17, 23, 135329] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_17 (prCons p_sm_23 (prCons p_lg_135329 prNil)))))) (by decide)
private theorem p_lg_12710534761 : Nat.Prime 12710534761 := lower_lucas 12710534761 34 13 [2, 3, 5, 7, 11, 458533] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_11 (prCons p_lg_458533 prNil)))))) (by decide)
private theorem p_lg_12714141337 : Nat.Prime 12714141337 := lower_lucas 12714141337 34 5 [2, 3, 13, 2137, 19069] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_2137 (prCons p_sm_19069 prNil))))) (by decide)
private theorem p_lg_12714592201 : Nat.Prime 12714592201 := lower_lucas 12714592201 34 7 [2, 3, 5, 1153, 18379] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_1153 (prCons p_sm_18379 prNil))))) (by decide)
private theorem p_lg_12717310321 : Nat.Prime 12717310321 := lower_lucas 12717310321 34 29 [2, 3, 5, 11, 13, 123517] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_13 (prCons p_lg_123517 prNil)))))) (by decide)
private theorem p_lg_12720907489 : Nat.Prime 12720907489 := lower_lucas 12720907489 34 7 [2, 3, 132509453] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_132509453 prNil))) (by decide)
private theorem p_lg_12723615361 : Nat.Prime 12723615361 := lower_lucas 12723615361 34 11 [2, 3, 5, 197, 11213] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_197 (prCons p_sm_11213 prNil))))) (by decide)
private theorem p_lg_12726016777 : Nat.Prime 12726016777 := lower_lucas 12726016777 34 5 [2, 3, 11, 16068203] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_lg_16068203 prNil)))) (by decide)
private theorem p_lg_12730835521 : Nat.Prime 12730835521 := lower_lucas 12730835521 34 7 [2, 3, 5, 13, 337, 1009] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_13 (prCons p_sm_337 (prCons p_sm_1009 prNil)))))) (by decide)
private theorem p_lg_12733542673 : Nat.Prime 12733542673 := lower_lucas 12733542673 34 5 [2, 3, 265282139] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_265282139 prNil))) (by decide)
private theorem p_lg_12737154169 : Nat.Prime 12737154169 := lower_lucas 12737154169 34 7 [2, 3, 107, 1653317] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_107 (prCons p_lg_1653317 prNil)))) (by decide)
private theorem p_lg_12741293857 : Nat.Prime 12741293857 := lower_lucas 12741293857 34 5 [2, 3, 73, 1818107] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_73 (prCons p_lg_1818107 prNil)))) (by decide)
private theorem p_lg_12746640289 : Nat.Prime 12746640289 := lower_lucas 12746640289 34 7 [2, 3, 132777503] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_132777503 prNil))) (by decide)
private theorem p_lg_12748442401 : Nat.Prime 12748442401 := lower_lucas 12748442401 34 19 [2, 3, 5, 1770617] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_1770617 prNil)))) (by decide)
private theorem p_lg_12749350057 : Nat.Prime 12749350057 := lower_lucas 12749350057 34 5 [2, 3, 17, 19, 1644653] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_19 (prCons p_lg_1644653 prNil))))) (by decide)
private theorem p_lg_12750700681 : Nat.Prime 12750700681 := lower_lucas 12750700681 34 19 [2, 3, 5, 61, 580633] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_61 (prCons p_lg_580633 prNil))))) (by decide)
private theorem p_lg_12751153201 : Nat.Prime 12751153201 := lower_lucas 12751153201 34 7 [2, 3, 5, 3541987] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_3541987 prNil)))) (by decide)
private theorem p_lg_12752509009 : Nat.Prime 12752509009 := lower_lucas 12752509009 34 13 [2, 3, 463, 573817] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_463 (prCons p_lg_573817 prNil)))) (by decide)
private theorem p_lg_12755222209 : Nat.Prime 12755222209 := lower_lucas 12755222209 34 13 [2, 3, 83, 266801] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_83 (prCons p_lg_266801 prNil)))) (by decide)
private theorem p_lg_12757940281 : Nat.Prime 12757940281 := lower_lucas 12757940281 34 13 [2, 3, 5, 35438723] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_35438723 prNil)))) (by decide)
private theorem p_lg_12761547577 : Nat.Prime 12761547577 := lower_lucas 12761547577 34 5 [2, 3, 531731149] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_531731149 prNil))) (by decide)
private theorem p_lg_12764261329 : Nat.Prime 12764261329 := lower_lucas 12764261329 34 11 [2, 3, 7, 13, 2922221] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_13 (prCons p_lg_2922221 prNil))))) (by decide)
private theorem p_lg_12768431569 : Nat.Prime 12768431569 := lower_lucas 12768431569 34 7 [2, 3, 163, 1631957] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_163 (prCons p_lg_1631957 prNil)))) (by decide)
private theorem p_lg_12771490609 : Nat.Prime 12771490609 := lower_lucas 12771490609 34 14 [2, 3, 31, 151, 18947] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_sm_151 (prCons p_sm_18947 prNil))))) (by decide)
private theorem p_lg_12772854169 : Nat.Prime 12772854169 := lower_lucas 12772854169 34 7 [2, 3, 3343, 159199] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_3343 (prCons p_lg_159199 prNil)))) (by decide)
private theorem p_lg_12773749921 : Nat.Prime 12773749921 := lower_lucas 12773749921 34 34 [2, 3, 5, 89, 299011] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_89 (prCons p_lg_299011 prNil))))) (by decide)
private theorem p_lg_12774198649 : Nat.Prime 12774198649 := lower_lucas 12774198649 34 19 [2, 3, 53, 10042609] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_53 (prCons p_lg_10042609 prNil)))) (by decide)
private theorem p_lg_12775104409 : Nat.Prime 12775104409 := lower_lucas 12775104409 34 13 [2, 3, 11, 71, 681557] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_71 (prCons p_lg_681557 prNil))))) (by decide)
private theorem p_lg_12777819001 : Nat.Prime 12777819001 := lower_lucas 12777819001 34 11 [2, 3, 5, 89, 47857] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_89 (prCons p_sm_47857 prNil))))) (by decide)
private theorem p_lg_12778344409 : Nat.Prime 12778344409 := lower_lucas 12778344409 34 7 [2, 3, 373, 463, 3083] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_373 (prCons p_sm_463 (prCons p_sm_3083 prNil))))) (by decide)
private theorem p_lg_12780530281 : Nat.Prime 12780530281 := lower_lucas 12780530281 34 22 [2, 3, 5, 7, 5071639] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_lg_5071639 prNil))))) (by decide)
private theorem p_lg_12783241993 : Nat.Prime 12783241993 := lower_lucas 12783241993 34 5 [2, 3, 29, 73, 311, 809] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_29 (prCons p_sm_73 (prCons p_sm_311 (prCons p_sm_809 prNil)))))) (by decide)
private theorem p_lg_12787312849 : Nat.Prime 12787312849 := lower_lucas 12787312849 34 7 [2, 3, 266402351] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_266402351 prNil))) (by decide)
private theorem p_lg_12787768369 : Nat.Prime 12787768369 := lower_lucas 12787768369 34 11 [2, 3, 101, 879247] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_101 (prCons p_lg_879247 prNil)))) (by decide)
private theorem p_lg_12789122041 : Nat.Prime 12789122041 := lower_lucas 12789122041 34 7 [2, 3, 5, 35525339] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_35525339 prNil)))) (by decide)
private theorem p_lg_12790026673 : Nat.Prime 12790026673 := lower_lucas 12790026673 34 5 [2, 3, 266458889] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_266458889 prNil))) (by decide)
private theorem p_lg_12794099281 : Nat.Prime 12794099281 := lower_lucas 12794099281 34 7 [2, 3, 5, 31, 131, 13127] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_31 (prCons p_sm_131 (prCons p_sm_13127 prNil)))))) (by decide)
private theorem p_lg_12795457369 : Nat.Prime 12795457369 := lower_lucas 12795457369 34 11 [2, 3, 43, 113, 971] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_43 (prCons p_sm_113 (prCons p_sm_971 prNil))))) (by decide)
private theorem p_lg_12796813417 : Nat.Prime 12796813417 := lower_lucas 12796813417 34 5 [2, 3, 23, 43, 443, 1217] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_23 (prCons p_sm_43 (prCons p_sm_443 (prCons p_sm_1217 prNil)))))) (by decide)
private theorem p_lg_12798623449 : Nat.Prime 12798623449 := lower_lucas 12798623449 34 11 [2, 3, 13, 13673743] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_lg_13673743 prNil)))) (by decide)
private theorem p_lg_12801338569 : Nat.Prime 12801338569 := lower_lucas 12801338569 34 11 [2, 3, 1193, 149033] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1193 (prCons p_lg_149033 prNil)))) (by decide)
private theorem p_lg_12802243897 : Nat.Prime 12802243897 := lower_lucas 12802243897 34 10 [2, 3, 13, 47, 291013] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_47 (prCons p_lg_291013 prNil))))) (by decide)
private theorem p_lg_12802772929 : Nat.Prime 12802772929 := lower_lucas 12802772929 34 26 [2, 3, 11, 47, 101, 1277] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_47 (prCons p_sm_101 (prCons p_sm_1277 prNil)))))) (by decide)
private theorem p_lg_12803602369 : Nat.Prime 12803602369 := lower_lucas 12803602369 34 7 [2, 3, 251, 379, 701] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_251 (prCons p_sm_379 (prCons p_sm_701 prNil))))) (by decide)
private theorem p_lg_12804991321 : Nat.Prime 12804991321 := lower_lucas 12804991321 34 19 [2, 3, 5, 11, 73, 132887] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_73 (prCons p_lg_132887 prNil)))))) (by decide)
private theorem p_lg_12805412041 : Nat.Prime 12805412041 := lower_lucas 12805412041 34 17 [2, 3, 5, 43, 275741] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_43 (prCons p_lg_275741 prNil))))) (by decide)
private theorem p_lg_12806770177 : Nat.Prime 12806770177 := lower_lucas 12806770177 34 5 [2, 3, 2779247] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_2779247 prNil))) (by decide)
private theorem p_lg_12807678721 : Nat.Prime 12807678721 := lower_lucas 12807678721 34 7 [2, 3, 5, 613, 5441] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_613 (prCons p_sm_5441 prNil))))) (by decide)
private theorem p_lg_12808127953 : Nat.Prime 12808127953 := lower_lucas 12808127953 34 5 [2, 3, 719, 123707] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_719 (prCons p_lg_123707 prNil)))) (by decide)
private theorem p_lg_12809033353 : Nat.Prime 12809033353 := lower_lucas 12809033353 34 10 [2, 3, 6563, 27107] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_6563 (prCons p_sm_27107 prNil)))) (by decide)
private theorem p_lg_12811754209 : Nat.Prime 12811754209 := lower_lucas 12811754209 34 13 [2, 3, 11, 2269, 5347] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_2269 (prCons p_sm_5347 prNil))))) (by decide)
private theorem p_lg_12816282169 : Nat.Prime 12816282169 := lower_lucas 12816282169 34 13 [2, 3, 41, 733, 5923] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_733 (prCons p_sm_5923 prNil))))) (by decide)
private theorem p_lg_12817183657 : Nat.Prime 12817183657 := lower_lucas 12817183657 34 7 [2, 3, 534049319] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_534049319 prNil))) (by decide)
private theorem p_lg_12820369657 : Nat.Prime 12820369657 := lower_lucas 12820369657 34 5 [2, 3, 534182069] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_534182069 prNil))) (by decide)
private theorem p_lg_12821713249 : Nat.Prime 12821713249 := lower_lucas 12821713249 34 13 [2, 3, 1123, 118931] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1123 (prCons p_sm_118931 prNil)))) (by decide)
private theorem p_lg_12832132129 : Nat.Prime 12832132129 := lower_lucas 12832132129 34 13 [2, 3, 133668043] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_133668043 prNil))) (by decide)
private theorem p_lg_12833947849 : Nat.Prime 12833947849 := lower_lucas 12833947849 34 11 [2, 3, 534747827] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_534747827 prNil))) (by decide)
private theorem p_lg_12843008953 : Nat.Prime 12843008953 := lower_lucas 12843008953 34 5 [2, 3, 883, 606031] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_883 (prCons p_lg_606031 prNil)))) (by decide)
private theorem p_lg_12843463921 : Nat.Prime 12843463921 := lower_lucas 12843463921 34 11 [2, 3, 5, 7, 7644919] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_lg_7644919 prNil))))) (by decide)
private theorem p_lg_12846183241 : Nat.Prime 12846183241 := lower_lucas 12846183241 34 17 [2, 3, 5, 11, 1439, 6763] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_1439 (prCons p_sm_6763 prNil)))))) (by decide)
private theorem p_lg_12849812929 : Nat.Prime 12849812929 := lower_lucas 12849812929 34 11 [2, 3, 109, 204667] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_109 (prCons p_lg_204667 prNil)))) (by decide)
private theorem p_lg_12850264561 : Nat.Prime 12850264561 := lower_lucas 12850264561 34 11 [2, 3, 5, 7, 7648967] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_lg_7648967 prNil))))) (by decide)
private theorem p_lg_12851169889 : Nat.Prime 12851169889 := lower_lucas 12851169889 34 14 [2, 3, 41, 43, 75931] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_43 (prCons p_sm_75931 prNil))))) (by decide)
private theorem p_lg_12852995521 : Nat.Prime 12852995521 := lower_lucas 12852995521 34 23 [2, 3, 5, 17, 89, 8849] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_17 (prCons p_sm_89 (prCons p_sm_8849 prNil)))))) (by decide)
private theorem p_lg_12855255649 : Nat.Prime 12855255649 := lower_lucas 12855255649 34 7 [2, 3, 4549, 29437] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_4549 (prCons p_sm_29437 prNil)))) (by decide)
private theorem p_lg_12855716569 : Nat.Prime 12855716569 := lower_lucas 12855716569 34 7 [2, 3, 178551619] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_178551619 prNil))) (by decide)
private theorem p_lg_12863415913 : Nat.Prime 12863415913 := lower_lucas 12863415913 34 5 [2, 3, 71, 7548953] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_71 (prCons p_lg_7548953 prNil)))) (by decide)
private theorem p_lg_12867953929 : Nat.Prime 12867953929 := lower_lucas 12867953929 34 7 [2, 3, 31, 89, 373, 521] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_sm_89 (prCons p_sm_373 (prCons p_sm_521 prNil)))))) (by decide)
private theorem p_lg_12871584169 : Nat.Prime 12871584169 := lower_lucas 12871584169 34 7 [2, 3, 97, 1861, 2971] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_97 (prCons p_sm_1861 (prCons p_sm_2971 prNil))))) (by decide)
private theorem p_lg_12874761769 : Nat.Prime 12874761769 := lower_lucas 12874761769 34 29 [2, 3, 11, 241, 202357] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_241 (prCons p_lg_202357 prNil))))) (by decide)
private theorem p_lg_12879777769 : Nat.Prime 12879777769 := lower_lucas 12879777769 34 7 [2, 3, 11, 13, 3752849] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_13 (prCons p_lg_3752849 prNil))))) (by decide)
private theorem p_lg_12881580889 : Nat.Prime 12881580889 := lower_lucas 12881580889 34 13 [2, 3, 11, 53, 929, 991] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_53 (prCons p_sm_929 (prCons p_sm_991 prNil)))))) (by decide)
private theorem p_lg_12882477961 : Nat.Prime 12882477961 := lower_lucas 12882477961 34 7 [2, 3, 5, 11, 37, 7993] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_37 (prCons p_sm_7993 prNil)))))) (by decide)
private theorem p_lg_12885204649 : Nat.Prime 12885204649 := lower_lucas 12885204649 34 17 [2, 3, 8807, 60961] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_8807 (prCons p_sm_60961 prNil)))) (by decide)
private theorem p_lg_12890650393 : Nat.Prime 12890650393 := lower_lucas 12890650393 34 14 [2, 3, 31, 23767] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_sm_23767 prNil)))) (by decide)
private theorem p_lg_12891106201 : Nat.Prime 12891106201 := lower_lucas 12891106201 34 11 [2, 3, 5, 7, 62639] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_62639 prNil))))) (by decide)
private theorem p_lg_12895196737 : Nat.Prime 12895196737 := lower_lucas 12895196737 34 5 [2, 3, 47, 233, 6133] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_47 (prCons p_sm_233 (prCons p_sm_6133 prNil))))) (by decide)
private theorem p_lg_12897463609 : Nat.Prime 12897463609 := lower_lucas 12897463609 34 11 [2, 3, 179131439] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_179131439 prNil))) (by decide)
private theorem p_lg_12902915401 : Nat.Prime 12902915401 := lower_lucas 12902915401 34 7 [2, 3, 5, 43, 500113] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_43 (prCons p_lg_500113 prNil))))) (by decide)
private theorem p_lg_12909731929 : Nat.Prime 12909731929 := lower_lucas 12909731929 34 7 [2, 3, 101, 167, 31891] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_101 (prCons p_sm_167 (prCons p_sm_31891 prNil))))) (by decide)
private theorem p_lg_12910186153 : Nat.Prime 12910186153 := lower_lucas 12910186153 34 11 [2, 3, 179308141] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_179308141 prNil))) (by decide)
private theorem p_lg_12915640729 : Nat.Prime 12915640729 := lower_lucas 12915640729 34 7 [2, 3, 59794633] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_59794633 prNil))) (by decide)
private theorem p_lg_12918048337 : Nat.Prime 12918048337 := lower_lucas 12918048337 34 7 [2, 3, 131, 684799] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_131 (prCons p_lg_684799 prNil)))) (by decide)
private theorem p_lg_12923824513 : Nat.Prime 12923824513 := lower_lucas 12923824513 34 5 [2, 3, 41, 820873] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_lg_820873 prNil)))) (by decide)
private theorem p_lg_12932012641 : Nat.Prime 12932012641 := lower_lucas 12932012641 34 13 [2, 3, 5, 43, 433, 1447] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_43 (prCons p_sm_433 (prCons p_sm_1447 prNil)))))) (by decide)
private theorem p_lg_12932920753 : Nat.Prime 12932920753 := lower_lucas 12932920753 34 5 [2, 3, 31, 8691479] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_lg_8691479 prNil)))) (by decide)
private theorem p_lg_12934765009 : Nat.Prime 12934765009 := lower_lucas 12934765009 34 7 [2, 3, 11, 61, 263, 509] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_61 (prCons p_sm_263 (prCons p_sm_509 prNil)))))) (by decide)
private theorem p_lg_12938859649 : Nat.Prime 12938859649 := lower_lucas 12938859649 34 19 [2, 3, 11, 13, 2909] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_13 (prCons p_sm_2909 prNil))))) (by decide)
private theorem p_lg_12940962577 : Nat.Prime 12940962577 := lower_lucas 12940962577 34 5 [2, 3, 269603387] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_269603387 prNil))) (by decide)
private theorem p_lg_12941110201 : Nat.Prime 12941110201 := lower_lucas 12941110201 34 7 [2, 3, 5, 313, 68909] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_313 (prCons p_sm_68909 prNil))))) (by decide)
private theorem p_lg_12941565409 : Nat.Prime 12941565409 := lower_lucas 12941565409 34 7 [2, 3, 199, 225809] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_199 (prCons p_lg_225809 prNil)))) (by decide)
private theorem p_lg_12945206689 : Nat.Prime 12945206689 := lower_lucas 12945206689 34 11 [2, 3, 134845903] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_134845903 prNil))) (by decide)
private theorem p_lg_12945661129 : Nat.Prime 12945661129 := lower_lucas 12945661129 34 13 [2, 3, 97, 1853617] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_97 (prCons p_lg_1853617 prNil)))) (by decide)
private theorem p_lg_12946587217 : Nat.Prime 12946587217 := lower_lucas 12946587217 34 5 [2, 3, 233, 487, 2377] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_233 (prCons p_sm_487 (prCons p_sm_2377 prNil))))) (by decide)
private theorem p_lg_12949757329 : Nat.Prime 12949757329 := lower_lucas 12949757329 34 7 [2, 3, 73, 1433, 2579] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_73 (prCons p_sm_1433 (prCons p_sm_2579 prNil))))) (by decide)
private theorem p_lg_12952805449 : Nat.Prime 12952805449 := lower_lucas 12952805449 34 14 [2, 3, 11, 2377, 20641] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_2377 (prCons p_sm_20641 prNil))))) (by decide)
private theorem p_lg_12954765049 : Nat.Prime 12954765049 := lower_lucas 12954765049 34 11 [2, 3, 127, 4250251] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_127 (prCons p_lg_4250251 prNil)))) (by decide)
private theorem p_lg_12958867057 : Nat.Prime 12958867057 := lower_lucas 12958867057 34 10 [2, 3, 269976397] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_269976397 prNil))) (by decide)
private theorem p_lg_12960228769 : Nat.Prime 12960228769 := lower_lucas 12960228769 34 13 [2, 3, 135002383] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_135002383 prNil))) (by decide)
private theorem p_lg_12971161561 : Nat.Prime 12971161561 := lower_lucas 12971161561 34 19 [2, 3, 5, 7, 43, 421, 853] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_43 (prCons p_sm_421 (prCons p_sm_853 prNil))))))) (by decide)
private theorem p_lg_12972994081 : Nat.Prime 12972994081 := lower_lucas 12972994081 34 7 [2, 3, 5, 31, 523, 1667] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_31 (prCons p_sm_523 (prCons p_sm_1667 prNil)))))) (by decide)
private theorem p_lg_12973893433 : Nat.Prime 12973893433 := lower_lucas 12973893433 34 10 [2, 3, 439, 1231387] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_439 (prCons p_lg_1231387 prNil)))) (by decide)
private theorem p_lg_12975261241 : Nat.Prime 12975261241 := lower_lucas 12975261241 34 7 [2, 3, 5, 108127177] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_108127177 prNil)))) (by decide)
private theorem p_lg_12978030721 : Nat.Prime 12978030721 := lower_lucas 12978030721 34 7 [2, 3, 5, 317, 21323] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_317 (prCons p_sm_21323 prNil))))) (by decide)
private theorem p_lg_12980728609 : Nat.Prime 12980728609 := lower_lucas 12980728609 34 22 [2, 3, 199, 239, 2843] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_199 (prCons p_sm_239 (prCons p_sm_2843 prNil))))) (by decide)
private theorem p_lg_12983918833 : Nat.Prime 12983918833 := lower_lucas 12983918833 34 5 [2, 3, 139, 648677] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_139 (prCons p_lg_648677 prNil)))) (by decide)
private theorem p_lg_12986199529 : Nat.Prime 12986199529 := lower_lucas 12986199529 34 11 [2, 3, 541091647] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_541091647 prNil))) (by decide)
private theorem p_lg_12987569857 : Nat.Prime 12987569857 := lower_lucas 12987569857 34 5 [2, 3, 67643593] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_67643593 prNil))) (by decide)
private theorem p_lg_12988933081 : Nat.Prime 12988933081 := lower_lucas 12988933081 34 7 [2, 3, 5, 631, 171539] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_631 (prCons p_lg_171539 prNil))))) (by decide)
private theorem p_lg_12992124577 : Nat.Prime 12992124577 := lower_lucas 12992124577 34 5 [2, 3, 43, 617, 5101] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_43 (prCons p_sm_617 (prCons p_sm_5101 prNil))))) (by decide)
private theorem p_lg_12993493081 : Nat.Prime 12993493081 := lower_lucas 12993493081 34 34 [2, 3, 5, 108279109] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_108279109 prNil)))) (by decide)
private theorem p_lg_12996239881 : Nat.Prime 12996239881 := lower_lucas 12996239881 34 43 [2, 3, 5, 13, 8330923] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_13 (prCons p_lg_8330923 prNil))))) (by decide)
private theorem p_lg_12998968657 : Nat.Prime 12998968657 := lower_lucas 12998968657 34 5 [2, 3, 41, 6605167] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_lg_6605167 prNil)))) (by decide)
private theorem p_lg_13003069249 : Nat.Prime 13003069249 := lower_lucas 13003069249 34 19 [2, 3, 13, 37, 46933] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_37 (prCons p_sm_46933 prNil))))) (by decide)
private theorem p_lg_13005349801 : Nat.Prime 13005349801 := lower_lucas 13005349801 34 7 [2, 3, 5, 853, 25411] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_853 (prCons p_sm_25411 prNil))))) (by decide)
private theorem p_lg_13005821977 : Nat.Prime 13005821977 := lower_lucas 13005821977 34 5 [2, 3, 7, 617, 125471] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_617 (prCons p_lg_125471 prNil))))) (by decide)
private theorem p_lg_13011280609 : Nat.Prime 13011280609 := lower_lucas 13011280609 34 7 [2, 3, 191, 709603] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_191 (prCons p_lg_709603 prNil)))) (by decide)
private theorem p_lg_13012673977 : Nat.Prime 13012673977 := lower_lucas 13012673977 34 10 [2, 3, 3187, 6301] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_3187 (prCons p_sm_6301 prNil)))) (by decide)
private theorem p_lg_13013562889 : Nat.Prime 13013562889 := lower_lucas 13013562889 34 7 [2, 3, 180743929] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_180743929 prNil))) (by decide)
private theorem p_lg_13014935377 : Nat.Prime 13014935377 := lower_lucas 13014935377 34 5 [2, 3, 281, 964927] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_281 (prCons p_lg_964927 prNil)))) (by decide)
private theorem p_lg_13017429889 : Nat.Prime 13017429889 := lower_lucas 13017429889 34 29 [2, 3, 179, 229, 827] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_179 (prCons p_sm_229 (prCons p_sm_827 prNil))))) (by decide)
private theorem p_lg_13021776793 : Nat.Prime 13021776793 := lower_lucas 13021776793 34 15 [2, 3, 41, 73, 60427] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_73 (prCons p_sm_60427 prNil))))) (by decide)
private theorem p_lg_13028649097 : Nat.Prime 13028649097 := lower_lucas 13028649097 34 5 [2, 3, 542860379] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_542860379 prNil))) (by decide)
private theorem p_lg_13031820673 : Nat.Prime 13031820673 := lower_lucas 13031820673 34 15 [2, 3, 13, 31, 84211] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_31 (prCons p_sm_84211 prNil))))) (by decide)
private theorem p_lg_13032735601 : Nat.Prime 13032735601 := lower_lucas 13032735601 34 11 [2, 3, 5, 41, 264893] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_41 (prCons p_lg_264893 prNil))))) (by decide)
private theorem p_lg_13034103913 : Nat.Prime 13034103913 := lower_lucas 13034103913 34 5 [2, 3, 397, 455993] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_397 (prCons p_lg_455993 prNil)))) (by decide)
private theorem p_lg_13040041537 : Nat.Prime 13040041537 := lower_lucas 13040041537 34 5 [2, 3, 593, 38177] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_593 (prCons p_sm_38177 prNil)))) (by decide)
private theorem p_lg_13040955097 : Nat.Prime 13040955097 := lower_lucas 13040955097 34 10 [2, 3, 13, 41797933] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_lg_41797933 prNil)))) (by decide)
private theorem p_lg_13041456121 : Nat.Prime 13041456121 := lower_lucas 13041456121 34 17 [2, 3, 5, 7, 11, 470471] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_11 (prCons p_lg_470471 prNil)))))) (by decide)
private theorem p_lg_13042325497 : Nat.Prime 13042325497 := lower_lucas 13042325497 34 5 [2, 3, 19, 431, 66361] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_sm_431 (prCons p_sm_66361 prNil))))) (by decide)
private theorem p_lg_13045523209 : Nat.Prime 13045523209 := lower_lucas 13045523209 34 7 [2, 3, 543563467] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_543563467 prNil))) (by decide)
private theorem p_lg_13046436961 : Nat.Prime 13046436961 := lower_lucas 13046436961 34 7 [2, 3, 5, 2503, 10859] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_2503 (prCons p_sm_10859 prNil))))) (by decide)
private theorem p_lg_13048271329 : Nat.Prime 13048271329 := lower_lucas 13048271329 34 13 [2, 3, 135919493] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_135919493 prNil))) (by decide)
private theorem p_lg_13055119369 : Nat.Prime 13055119369 := lower_lucas 13055119369 34 7 [2, 3, 37, 14701711] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_lg_14701711 prNil)))) (by decide)
private theorem p_lg_13057404649 : Nat.Prime 13057404649 := lower_lucas 13057404649 34 17 [2, 3, 544058527] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_544058527 prNil))) (by decide)
private theorem p_lg_13059233017 : Nat.Prime 13059233017 := lower_lucas 13059233017 34 5 [2, 3, 4013, 135593] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_4013 (prCons p_lg_135593 prNil)))) (by decide)
private theorem p_lg_13060153849 : Nat.Prime 13060153849 := lower_lucas 13060153849 34 13 [2, 3, 7, 17, 23, 28403] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_17 (prCons p_sm_23 (prCons p_sm_28403 prNil)))))) (by decide)
private theorem p_lg_13064286049 : Nat.Prime 13064286049 := lower_lucas 13064286049 34 17 [2, 3, 11, 67, 184649] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_67 (prCons p_lg_184649 prNil))))) (by decide)
private theorem p_lg_13067011609 : Nat.Prime 13067011609 := lower_lucas 13067011609 34 17 [2, 3, 7, 67, 1160893] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_67 (prCons p_lg_1160893 prNil))))) (by decide)
private theorem p_lg_13068834721 : Nat.Prime 13068834721 := lower_lucas 13068834721 34 7 [2, 3, 5, 83, 223, 1471] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_83 (prCons p_sm_223 (prCons p_sm_1471 prNil)))))) (by decide)
private theorem p_lg_13071164761 : Nat.Prime 13071164761 := lower_lucas 13071164761 34 58 [2, 3, 5, 19, 1910989] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_19 (prCons p_lg_1910989 prNil))))) (by decide)
private theorem p_lg_13074326137 : Nat.Prime 13074326137 := lower_lucas 13074326137 34 5 [2, 3, 17, 31, 587] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_31 (prCons p_sm_587 prNil))))) (by decide)
private theorem p_lg_13080727321 : Nat.Prime 13080727321 := lower_lucas 13080727321 34 17 [2, 3, 5, 229, 476009] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_229 (prCons p_lg_476009 prNil))))) (by decide)
private theorem p_lg_13082098153 : Nat.Prime 13082098153 := lower_lucas 13082098153 34 5 [2, 3, 73, 233, 439] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_73 (prCons p_sm_233 (prCons p_sm_439 prNil))))) (by decide)
private theorem p_lg_13088961937 : Nat.Prime 13088961937 := lower_lucas 13088961937 34 5 [2, 3, 37, 359, 2281] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_sm_359 (prCons p_sm_2281 prNil))))) (by decide)
private theorem p_lg_13091708521 : Nat.Prime 13091708521 := lower_lucas 13091708521 34 13 [2, 3, 5, 11, 37, 199, 449] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_37 (prCons p_sm_199 (prCons p_sm_449 prNil))))))) (by decide)
private theorem p_lg_13099031689 : Nat.Prime 13099031689 := lower_lucas 13099031689 34 11 [2, 3, 1723, 316769] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1723 (prCons p_lg_316769 prNil)))) (by decide)
private theorem p_lg_13102695769 : Nat.Prime 13102695769 := lower_lucas 13102695769 34 19 [2, 3, 263, 2075839] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_263 (prCons p_lg_2075839 prNil)))) (by decide)
private theorem p_lg_13104074617 : Nat.Prime 13104074617 := lower_lucas 13104074617 34 10 [2, 3, 41, 523, 25463] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_523 (prCons p_sm_25463 prNil))))) (by decide)
private theorem p_lg_13105453321 : Nat.Prime 13105453321 := lower_lucas 13105453321 34 23 [2, 3, 5, 4044893] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_4044893 prNil)))) (by decide)
private theorem p_lg_13107273457 : Nat.Prime 13107273457 := lower_lucas 13107273457 34 5 [2, 3, 7253, 37649] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7253 (prCons p_sm_37649 prNil)))) (by decide)
private theorem p_lg_13108647169 : Nat.Prime 13108647169 := lower_lucas 13108647169 34 17 [2, 3, 5689517] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_5689517 prNil))) (by decide)
private theorem p_lg_13121016169 : Nat.Prime 13121016169 := lower_lucas 13121016169 34 11 [2, 3, 13, 42054539] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_lg_42054539 prNil)))) (by decide)
private theorem p_lg_13122390769 : Nat.Prime 13122390769 := lower_lucas 13122390769 34 7 [2, 3, 31, 8818811] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_lg_8818811 prNil)))) (by decide)
private theorem p_lg_13126515001 : Nat.Prime 13126515001 := lower_lucas 13126515001 34 7 [2, 3, 5, 449, 1949] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_449 (prCons p_sm_1949 prNil))))) (by decide)
private theorem p_lg_13127888953 : Nat.Prime 13127888953 := lower_lucas 13127888953 34 5 [2, 3, 409, 445799] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_409 (prCons p_lg_445799 prNil)))) (by decide)
private theorem p_lg_13131560137 : Nat.Prime 13131560137 := lower_lucas 13131560137 34 7 [2, 3, 19, 181, 389, 409] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_sm_181 (prCons p_sm_389 (prCons p_sm_409 prNil)))))) (by decide)
private theorem p_lg_13132931089 : Nat.Prime 13132931089 := lower_lucas 13132931089 34 13 [2, 3, 273602731] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_273602731 prNil))) (by decide)
private theorem p_lg_13133390161 : Nat.Prime 13133390161 := lower_lucas 13133390161 34 13 [2, 3, 5, 11, 1559, 3191] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_1559 (prCons p_sm_3191 prNil)))))) (by decide)
private theorem p_lg_13136141449 : Nat.Prime 13136141449 := lower_lucas 13136141449 34 13 [2, 3, 9403, 19403] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_9403 (prCons p_sm_19403 prNil)))) (by decide)
private theorem p_lg_13137133417 : Nat.Prime 13137133417 := lower_lucas 13137133417 34 5 [2, 3, 11, 3373, 14753] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_3373 (prCons p_sm_14753 prNil))))) (by decide)
private theorem p_lg_13142559841 : Nat.Prime 13142559841 := lower_lucas 13142559841 34 14 [2, 3, 5, 37, 41, 18049] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_37 (prCons p_sm_41 (prCons p_sm_18049 prNil)))))) (by decide)
private theorem p_lg_13143017737 : Nat.Prime 13143017737 := lower_lucas 13143017737 34 15 [2, 3, 313, 643, 907] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_313 (prCons p_sm_643 (prCons p_sm_907 prNil))))) (by decide)
private theorem p_lg_13144397689 : Nat.Prime 13144397689 := lower_lucas 13144397689 34 7 [2, 3, 17, 3579629] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_lg_3579629 prNil)))) (by decide)
private theorem p_lg_13146693169 : Nat.Prime 13146693169 := lower_lucas 13146693169 34 19 [2, 3, 7, 137, 285599] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_137 (prCons p_lg_285599 prNil))))) (by decide)
private theorem p_lg_13147149409 : Nat.Prime 13147149409 := lower_lucas 13147149409 34 31 [2, 3, 19, 7207867] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19 (prCons p_lg_7207867 prNil)))) (by decide)
private theorem p_lg_13149450121 : Nat.Prime 13149450121 := lower_lucas 13149450121 34 14 [2, 3, 5, 109578751] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_109578751 prNil)))) (by decide)
private theorem p_lg_13151273329 : Nat.Prime 13151273329 := lower_lucas 13151273329 34 7 [2, 3, 91328287] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_91328287 prNil))) (by decide)
private theorem p_lg_13153566841 : Nat.Prime 13153566841 := lower_lucas 13153566841 34 11 [2, 3, 5, 181, 605597] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_181 (prCons p_lg_605597 prNil))))) (by decide)
private theorem p_lg_13154025769 : Nat.Prime 13154025769 := lower_lucas 13154025769 34 7 [2, 3, 13, 43, 199, 379] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_43 (prCons p_sm_199 (prCons p_sm_379 prNil)))))) (by decide)
private theorem p_lg_13159072657 : Nat.Prime 13159072657 := lower_lucas 13159072657 34 5 [2, 3, 91382449] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_91382449 prNil))) (by decide)
private theorem p_lg_13165956073 : Nat.Prime 13165956073 := lower_lucas 13165956073 34 5 [2, 3, 182860501] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_182860501 prNil))) (by decide)
private theorem p_lg_13167333121 : Nat.Prime 13167333121 := lower_lucas 13167333121 34 19 [2, 3, 5, 61, 67, 839] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_61 (prCons p_sm_67 (prCons p_sm_839 prNil)))))) (by decide)
private theorem p_lg_13169169073 : Nat.Prime 13169169073 := lower_lucas 13169169073 34 5 [2, 3, 2309, 39607] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_2309 (prCons p_sm_39607 prNil)))) (by decide)
private theorem p_lg_13170087241 : Nat.Prime 13170087241 := lower_lucas 13170087241 34 7 [2, 3, 5, 41, 2676847] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_41 (prCons p_lg_2676847 prNil))))) (by decide)
private theorem p_lg_13171927849 : Nat.Prime 13171927849 := lower_lucas 13171927849 34 7 [2, 3, 47, 11677241] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_47 (prCons p_lg_11677241 prNil)))) (by decide)
private theorem p_lg_13173027289 : Nat.Prime 13173027289 := lower_lucas 13173027289 34 13 [2, 3, 19661, 27917] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_19661 (prCons p_sm_27917 prNil)))) (by decide)
private theorem p_lg_13174678081 : Nat.Prime 13174678081 := lower_lucas 13174678081 34 17 [2, 3, 5, 1524847] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_1524847 prNil)))) (by decide)
private theorem p_lg_13178351497 : Nat.Prime 13178351497 := lower_lucas 13178351497 34 5 [2, 3, 549097979] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_549097979 prNil))) (by decide)
private theorem p_lg_13178811361 : Nat.Prime 13178811361 := lower_lucas 13178811361 34 37 [2, 3, 5, 11, 13, 191999] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_13 (prCons p_lg_191999 prNil)))))) (by decide)
private theorem p_lg_13181118361 : Nat.Prime 13181118361 := lower_lucas 13181118361 34 13 [2, 3, 5, 269, 408337] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_269 (prCons p_lg_408337 prNil))))) (by decide)
private theorem p_lg_13185239953 : Nat.Prime 13185239953 := lower_lucas 13185239953 34 10 [2, 3, 239, 1149341] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_239 (prCons p_lg_1149341 prNil)))) (by decide)
private theorem p_lg_13186618009 : Nat.Prime 13186618009 := lower_lucas 13186618009 34 7 [2, 3, 149, 457, 8069] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_149 (prCons p_sm_457 (prCons p_sm_8069 prNil))))) (by decide)
private theorem p_lg_13189834369 : Nat.Prime 13189834369 := lower_lucas 13189834369 34 7 [2, 3, 31, 123113] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_31 (prCons p_lg_123113 prNil)))) (by decide)
private theorem p_lg_13192590001 : Nat.Prime 13192590001 := lower_lucas 13192590001 34 7 [2, 3, 5, 439753] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_439753 prNil)))) (by decide)
private theorem p_lg_13198103713 : Nat.Prime 13198103713 := lower_lucas 13198103713 34 10 [2, 3, 1697287] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_1697287 prNil))) (by decide)
private theorem p_lg_13199668081 : Nat.Prime 13199668081 := lower_lucas 13199668081 34 7 [2, 3, 5, 431, 127607] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_431 (prCons p_lg_127607 prNil))))) (by decide)
private theorem p_lg_13202240089 : Nat.Prime 13202240089 := lower_lucas 13202240089 34 7 [2, 3, 257, 2140441] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_257 (prCons p_lg_2140441 prNil)))) (by decide)
private theorem p_lg_13204998529 : Nat.Prime 13204998529 := lower_lucas 13204998529 34 11 [2, 3, 349, 98533] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_349 (prCons p_sm_98533 prNil)))) (by decide)
private theorem p_lg_13211433769 : Nat.Prime 13211433769 := lower_lucas 13211433769 34 11 [2, 3, 13, 971, 43609] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_971 (prCons p_sm_43609 prNil))))) (by decide)
private theorem p_lg_13217520649 : Nat.Prime 13217520649 := lower_lucas 13217520649 34 13 [2, 3, 349, 1578023] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_349 (prCons p_lg_1578023 prNil)))) (by decide)
private theorem p_lg_13218802609 : Nat.Prime 13218802609 := lower_lucas 13218802609 34 7 [2, 3, 11, 17, 89, 16547] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_17 (prCons p_sm_89 (prCons p_sm_16547 prNil)))))) (by decide)
private theorem p_lg_13224310969 : Nat.Prime 13224310969 := lower_lucas 13224310969 34 29 [2, 3, 11, 50092087] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_lg_50092087 prNil)))) (by decide)
private theorem p_lg_13225234489 : Nat.Prime 13225234489 := lower_lucas 13225234489 34 14 [2, 3, 551051437] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_551051437 prNil))) (by decide)
private theorem p_lg_13228022209 : Nat.Prime 13228022209 := lower_lucas 13228022209 34 7 [2, 3, 41, 457, 3677] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_sm_457 (prCons p_sm_3677 prNil))))) (by decide)
private theorem p_lg_13229382241 : Nat.Prime 13229382241 := lower_lucas 13229382241 34 7 [2, 3, 5, 457, 6701] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_457 (prCons p_sm_6701 prNil))))) (by decide)
private theorem p_lg_13229846569 : Nat.Prime 13229846569 := lower_lucas 13229846569 34 19 [2, 3, 183747869] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_183747869 prNil))) (by decide)
private theorem p_lg_13238137897 : Nat.Prime 13238137897 := lower_lucas 13238137897 34 5 [2, 3, 43, 12827653] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_43 (prCons p_lg_12827653 prNil)))) (by decide)
private theorem p_lg_13239038209 : Nat.Prime 13239038209 := lower_lucas 13239038209 34 14 [2, 3, 11, 47, 33343] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_47 (prCons p_sm_33343 prNil))))) (by decide)
private theorem p_lg_13240417969 : Nat.Prime 13240417969 := lower_lucas 13240417969 34 17 [2, 3, 107, 859321] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_107 (prCons p_lg_859321 prNil)))) (by decide)
private theorem p_lg_13243208281 : Nat.Prime 13243208281 := lower_lucas 13243208281 34 11 [2, 3, 5, 41, 811, 3319] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_41 (prCons p_sm_811 (prCons p_sm_3319 prNil)))))) (by decide)
private theorem p_lg_13247791681 : Nat.Prime 13247791681 := lower_lucas 13247791681 34 7 [2, 3, 5, 587, 23509] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_587 (prCons p_sm_23509 prNil))))) (by decide)
private theorem p_lg_13251939817 : Nat.Prime 13251939817 := lower_lucas 13251939817 34 10 [2, 3, 552164159] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_552164159 prNil))) (by decide)
private theorem p_lg_13253337169 : Nat.Prime 13253337169 := lower_lucas 13253337169 34 11 [2, 3, 15227, 18133] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_15227 (prCons p_sm_18133 prNil)))) (by decide)
private theorem p_lg_13254302857 : Nat.Prime 13254302857 := lower_lucas 13254302857 34 5 [2, 3, 103, 5361773] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_103 (prCons p_lg_5361773 prNil)))) (by decide)
private theorem p_lg_13255607713 : Nat.Prime 13255607713 := lower_lucas 13255607713 34 7 [2, 3, 138079247] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_138079247 prNil))) (by decide)
private theorem p_lg_13259757289 : Nat.Prime 13259757289 := lower_lucas 13259757289 34 37 [2, 3, 552489887] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_552489887 prNil))) (by decide)
private theorem p_lg_13260290137 : Nat.Prime 13260290137 := lower_lucas 13260290137 34 5 [2, 3, 29, 89, 214069] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_29 (prCons p_sm_89 (prCons p_lg_214069 prNil))))) (by decide)
private theorem p_lg_13262517529 : Nat.Prime 13262517529 := lower_lucas 13262517529 34 11 [2, 3, 13, 47, 197, 4591] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_47 (prCons p_sm_197 (prCons p_sm_4591 prNil)))))) (by decide)
private theorem p_lg_13267124449 : Nat.Prime 13267124449 := lower_lucas 13267124449 34 7 [2, 3, 883, 156511] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_883 (prCons p_lg_156511 prNil)))) (by decide)
private theorem p_lg_13271282281 : Nat.Prime 13271282281 := lower_lucas 13271282281 34 7 [2, 3, 5, 31, 67, 17749] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_31 (prCons p_sm_67 (prCons p_sm_17749 prNil)))))) (by decide)
private theorem p_lg_13273574641 : Nat.Prime 13273574641 := lower_lucas 13273574641 34 7 [2, 3, 5, 55306561] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_55306561 prNil)))) (by decide)
private theorem p_lg_13276339753 : Nat.Prime 13276339753 := lower_lucas 13276339753 34 5 [2, 3, 13, 42552371] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_lg_42552371 prNil)))) (by decide)
private theorem p_lg_13279567849 : Nat.Prime 13279567849 := lower_lucas 13279567849 34 13 [2, 3, 553315327] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_553315327 prNil))) (by decide)
private theorem p_lg_13282333681 : Nat.Prime 13282333681 := lower_lucas 13282333681 34 23 [2, 3, 5, 7, 11, 718741] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_11 (prCons p_lg_718741 prNil)))))) (by decide)
private theorem p_lg_13284641569 : Nat.Prime 13284641569 := lower_lucas 13284641569 34 21 [2, 3, 11, 17, 41, 18049] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_17 (prCons p_sm_41 (prCons p_sm_18049 prNil)))))) (by decide)
private theorem p_lg_13289248801 : Nat.Prime 13289248801 := lower_lucas 13289248801 34 17 [2, 3, 5, 205081] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_205081 prNil)))) (by decide)
private theorem p_lg_13294378681 : Nat.Prime 13294378681 := lower_lucas 13294378681 34 19 [2, 3, 5, 11, 10071499] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_lg_10071499 prNil))))) (by decide)
private theorem p_lg_13294781833 : Nat.Prime 13294781833 := lower_lucas 13294781833 34 5 [2, 3, 553949243] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_553949243 prNil))) (by decide)
private theorem p_lg_13296524281 : Nat.Prime 13296524281 := lower_lucas 13296524281 34 11 [2, 3, 5, 13, 8523413] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_13 (prCons p_lg_8523413 prNil))))) (by decide)
private theorem p_lg_13298472049 : Nat.Prime 13298472049 := lower_lucas 13298472049 34 13 [2, 3, 2467, 112303] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_2467 (prCons p_sm_112303 prNil)))) (by decide)
private theorem p_lg_13299013129 : Nat.Prime 13299013129 := lower_lucas 13299013129 34 7 [2, 3, 53, 1531, 6829] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_53 (prCons p_sm_1531 (prCons p_sm_6829 prNil))))) (by decide)
private theorem p_lg_13300317049 : Nat.Prime 13300317049 := lower_lucas 13300317049 34 11 [2, 3, 6079, 91163] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_6079 (prCons p_sm_91163 prNil)))) (by decide)
private theorem p_lg_13301239681 : Nat.Prime 13301239681 := lower_lucas 13301239681 34 39 [2, 3, 5, 41, 151, 373] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_41 (prCons p_sm_151 (prCons p_sm_373 prNil)))))) (by decide)
private theorem p_lg_13302628057 : Nat.Prime 13302628057 := lower_lucas 13302628057 34 14 [2, 3, 37, 277, 2003] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_sm_277 (prCons p_sm_2003 prNil))))) (by decide)
private theorem p_lg_13304039689 : Nat.Prime 13304039689 := lower_lucas 13304039689 34 7 [2, 3, 89, 2076161] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_89 (prCons p_lg_2076161 prNil)))) (by decide)
private theorem p_lg_13308161281 : Nat.Prime 13308161281 := lower_lucas 13308161281 34 19 [2, 3, 5, 3465667] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_3465667 prNil)))) (by decide)
private theorem p_lg_13308621889 : Nat.Prime 13308621889 := lower_lucas 13308621889 34 7 [2, 3, 69315739] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_69315739 prNil))) (by decide)
private theorem p_lg_13316929489 : Nat.Prime 13316929489 := lower_lucas 13316929489 34 7 [2, 3, 92478677] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_92478677 prNil))) (by decide)
private theorem p_lg_13322065321 : Nat.Prime 13322065321 := lower_lucas 13322065321 34 7 [2, 3, 5, 103, 359279] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_103 (prCons p_lg_359279 prNil))))) (by decide)
private theorem p_lg_13324039801 : Nat.Prime 13324039801 := lower_lucas 13324039801 34 11 [2, 3, 5, 83, 267551] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_83 (prCons p_lg_267551 prNil))))) (by decide)
private theorem p_lg_13330792561 : Nat.Prime 13330792561 := lower_lucas 13330792561 34 13 [2, 3, 5, 55544969] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_55544969 prNil)))) (by decide)
private theorem p_lg_13333094449 : Nat.Prime 13333094449 := lower_lucas 13333094449 34 21 [2, 3, 37, 7507373] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_lg_7507373 prNil)))) (by decide)
private theorem p_lg_13333551961 : Nat.Prime 13333551961 := lower_lucas 13333551961 34 13 [2, 3, 5, 111112933] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_111112933 prNil)))) (by decide)
private theorem p_lg_13340022481 : Nat.Prime 13340022481 := lower_lucas 13340022481 34 13 [2, 3, 5, 18527809] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_18527809 prNil)))) (by decide)
private theorem p_lg_13343253289 : Nat.Prime 13343253289 := lower_lucas 13343253289 34 13 [2, 3, 43, 53, 243953] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_43 (prCons p_sm_53 (prCons p_lg_243953 prNil))))) (by decide)
private theorem p_lg_13345563817 : Nat.Prime 13345563817 := lower_lucas 13345563817 34 7 [2, 3, 13, 1583, 9007] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_1583 (prCons p_sm_9007 prNil))))) (by decide)
private theorem p_lg_13351109329 : Nat.Prime 13351109329 := lower_lucas 13351109329 34 7 [2, 3, 92716037] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_92716037 prNil))) (by decide)
private theorem p_lg_13352499289 : Nat.Prime 13352499289 := lower_lucas 13352499289 34 7 [2, 3, 185451379] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_185451379 prNil))) (by decide)
private theorem p_lg_13354344841 : Nat.Prime 13354344841 := lower_lucas 13354344841 34 7 [2, 3, 5, 6469, 17203] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_6469 (prCons p_sm_17203 prNil))))) (by decide)
private theorem p_lg_13356667921 : Nat.Prime 13356667921 := lower_lucas 13356667921 34 19 [2, 3, 5, 617, 90199] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_617 (prCons p_sm_90199 prNil))))) (by decide)
private theorem p_lg_13360828801 : Nat.Prime 13360828801 := lower_lucas 13360828801 34 7 [2, 3, 5, 11, 23, 5501] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_23 (prCons p_sm_5501 prNil)))))) (by decide)
private theorem p_lg_13362827209 : Nat.Prime 13362827209 := lower_lucas 13362827209 34 11 [2, 3, 556784467] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_556784467 prNil))) (by decide)
private theorem p_lg_13363595689 : Nat.Prime 13363595689 := lower_lucas 13363595689 34 7 [2, 3, 17, 1279, 25609] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_1279 (prCons p_sm_25609 prNil))))) (by decide)
private theorem p_lg_13364057089 : Nat.Prime 13364057089 := lower_lucas 13364057089 34 7 [2, 3, 83, 17471] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_83 (prCons p_sm_17471 prNil)))) (by decide)
private theorem p_lg_13366397809 : Nat.Prime 13366397809 := lower_lucas 13366397809 34 13 [2, 3, 92822207] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_92822207 prNil))) (by decide)
private theorem p_lg_13370528449 : Nat.Prime 13370528449 := lower_lucas 13370528449 34 7 [2, 3, 1693, 13711] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1693 (prCons p_sm_13711 prNil)))) (by decide)
private theorem p_lg_13371915889 : Nat.Prime 13371915889 := lower_lucas 13371915889 34 7 [2, 3, 313, 98893] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_313 (prCons p_sm_98893 prNil)))) (by decide)
private theorem p_lg_13376618377 : Nat.Prime 13376618377 := lower_lucas 13376618377 34 5 [2, 3, 11, 50669009] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_lg_50669009 prNil)))) (by decide)
private theorem p_lg_13378009657 : Nat.Prime 13378009657 := lower_lucas 13378009657 34 5 [2, 3, 11, 419, 120941] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_419 (prCons p_lg_120941 prNil))))) (by decide)
private theorem p_lg_13381634521 : Nat.Prime 13381634521 := lower_lucas 13381634521 34 7 [2, 3, 5, 37171207] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_37171207 prNil)))) (by decide)
private theorem p_lg_13384873729 : Nat.Prime 13384873729 := lower_lucas 13384873729 34 7 [2, 3, 37, 199, 263] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_sm_199 (prCons p_sm_263 prNil))))) (by decide)
private theorem p_lg_13392738553 : Nat.Prime 13392738553 := lower_lucas 13392738553 34 7 [2, 3, 18899, 29527] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_18899 (prCons p_sm_29527 prNil)))) (by decide)
private theorem p_lg_13394339809 : Nat.Prime 13394339809 := lower_lucas 13394339809 34 17 [2, 3, 37, 101917] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_37 (prCons p_sm_101917 prNil)))) (by decide)
private theorem p_lg_13396003729 : Nat.Prime 13396003729 := lower_lucas 13396003729 34 23 [2, 3, 279083411] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_279083411 prNil))) (by decide)
private theorem p_lg_13398305881 : Nat.Prime 13398305881 := lower_lucas 13398305881 34 19 [2, 3, 5, 17, 211, 1831] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_17 (prCons p_sm_211 (prCons p_sm_1831 prNil)))))) (by decide)
private theorem p_lg_13399684729 : Nat.Prime 13399684729 := lower_lucas 13399684729 34 11 [2, 3, 558320197] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_558320197 prNil))) (by decide)
private theorem p_lg_13401072193 : Nat.Prime 13401072193 := lower_lucas 13401072193 34 7 [2, 3, 69797251] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_69797251 prNil))) (by decide)
private theorem p_lg_13402464841 : Nat.Prime 13402464841 := lower_lucas 13402464841 34 14 [2, 3, 5, 29, 83, 15467] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_29 (prCons p_sm_83 (prCons p_sm_15467 prNil)))))) (by decide)
private theorem p_lg_13402949089 : Nat.Prime 13402949089 := lower_lucas 13402949089 34 21 [2, 3, 139614053] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_139614053 prNil))) (by decide)
private theorem p_lg_13404313753 : Nat.Prime 13404313753 := lower_lucas 13404313753 34 15 [2, 3, 558513073] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_558513073 prNil))) (by decide)
private theorem p_lg_13405240249 : Nat.Prime 13405240249 := lower_lucas 13405240249 34 13 [2, 3, 17, 443, 74167] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_443 (prCons p_sm_74167 prNil))))) (by decide)
private theorem p_lg_13405714969 : Nat.Prime 13405714969 := lower_lucas 13405714969 34 14 [2, 3, 307, 397, 4583] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_307 (prCons p_sm_397 (prCons p_sm_4583 prNil))))) (by decide)
private theorem p_lg_13408063369 : Nat.Prime 13408063369 := lower_lucas 13408063369 34 19 [2, 3, 7, 47, 281, 6043] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_47 (prCons p_sm_281 (prCons p_sm_6043 prNil)))))) (by decide)
private theorem p_lg_13411262929 : Nat.Prime 13411262929 := lower_lucas 13411262929 34 19 [2, 3, 7, 1307, 30539] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_1307 (prCons p_sm_30539 prNil))))) (by decide)
private theorem p_lg_13412219761 : Nat.Prime 13412219761 := lower_lucas 13412219761 34 7 [2, 3, 5, 689929] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_689929 prNil)))) (by decide)
private theorem p_lg_13414968289 : Nat.Prime 13414968289 := lower_lucas 13414968289 34 13 [2, 3, 271, 171881] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_271 (prCons p_lg_171881 prNil)))) (by decide)
private theorem p_lg_13416824041 : Nat.Prime 13416824041 := lower_lucas 13416824041 34 14 [2, 3, 5, 4111, 27197] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_4111 (prCons p_sm_27197 prNil))))) (by decide)
private theorem p_lg_13418235217 : Nat.Prime 13418235217 := lower_lucas 13418235217 34 5 [2, 3, 93182189] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_93182189 prNil))) (by decide)
private theorem p_lg_13420994281 : Nat.Prime 13420994281 := lower_lucas 13420994281 34 17 [2, 3, 5, 19, 157, 37493] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_19 (prCons p_sm_157 (prCons p_sm_37493 prNil)))))) (by decide)
private theorem p_lg_13421919289 : Nat.Prime 13421919289 := lower_lucas 13421919289 34 23 [2, 3, 17, 103, 319387] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_103 (prCons p_lg_319387 prNil))))) (by decide)
private theorem p_lg_13423308169 : Nat.Prime 13423308169 := lower_lucas 13423308169 34 13 [2, 3, 559304507] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_559304507 prNil))) (by decide)
private theorem p_lg_13423772281 : Nat.Prime 13423772281 := lower_lucas 13423772281 34 14 [2, 3, 5, 41, 2728409] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_41 (prCons p_lg_2728409 prNil))))) (by decide)
private theorem p_lg_13426564009 : Nat.Prime 13426564009 := lower_lucas 13426564009 34 19 [2, 3, 11, 13, 31, 126199] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_sm_13 (prCons p_sm_31 (prCons p_lg_126199 prNil)))))) (by decide)
private theorem p_lg_13427479249 : Nat.Prime 13427479249 := lower_lucas 13427479249 34 11 [2, 3, 279739151] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_279739151 prNil))) (by decide)
private theorem p_lg_13427942929 : Nat.Prime 13427942929 := lower_lucas 13427942929 34 13 [2, 3, 279748811] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_279748811 prNil))) (by decide)
private theorem p_lg_13428869809 : Nat.Prime 13428869809 := lower_lucas 13428869809 34 7 [2, 3, 607, 460903] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_607 (prCons p_lg_460903 prNil)))) (by decide)
private theorem p_lg_13430728369 : Nat.Prime 13430728369 := lower_lucas 13430728369 34 13 [2, 3, 277, 112237] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_277 (prCons p_sm_112237 prNil)))) (by decide)
private theorem p_lg_13433042089 : Nat.Prime 13433042089 := lower_lucas 13433042089 34 7 [2, 3, 186570029] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_186570029 prNil))) (by decide)
private theorem p_lg_13433521537 : Nat.Prime 13433521537 := lower_lucas 13433521537 34 5 [2, 3, 1993, 5851] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1993 (prCons p_sm_5851 prNil)))) (by decide)
private theorem p_lg_13440000241 : Nat.Prime 13440000241 := lower_lucas 13440000241 34 14 [2, 3, 5, 18666667] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_18666667 prNil)))) (by decide)
private theorem p_lg_13440460513 : Nat.Prime 13440460513 := lower_lucas 13440460513 34 5 [2, 3, 140004797] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_140004797 prNil))) (by decide)
private theorem p_lg_13447417657 : Nat.Prime 13447417657 := lower_lucas 13447417657 34 5 [2, 3, 17, 19, 491, 3533] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_19 (prCons p_sm_491 (prCons p_sm_3533 prNil)))))) (by decide)
private theorem p_lg_13451604241 : Nat.Prime 13451604241 := lower_lucas 13451604241 34 7 [2, 3, 5, 56048351] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_56048351 prNil)))) (by decide)
private theorem p_lg_13451763649 : Nat.Prime 13451763649 := lower_lucas 13451763649 34 17 [2, 3, 70061269] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_70061269 prNil))) (by decide)
private theorem p_lg_13452987649 : Nat.Prime 13452987649 := lower_lucas 13452987649 34 11 [2, 3, 17516911] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_17516911 prNil))) (by decide)
private theorem p_lg_13458089041 : Nat.Prime 13458089041 := lower_lucas 13458089041 34 13 [2, 3, 5, 11, 47, 108463] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_11 (prCons p_sm_47 (prCons p_sm_108463 prNil)))))) (by decide)
private theorem p_lg_13462341457 : Nat.Prime 13462341457 := lower_lucas 13462341457 34 5 [2, 3, 280465447] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_280465447 prNil))) (by decide)
private theorem p_lg_13465513801 : Nat.Prime 13465513801 := lower_lucas 13465513801 34 21 [2, 3, 5, 139, 53819] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_139 (prCons p_sm_53819 prNil))))) (by decide)
private theorem p_lg_13466906329 : Nat.Prime 13466906329 := lower_lucas 13466906329 34 13 [2, 3, 1709, 328333] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_1709 (prCons p_lg_328333 prNil)))) (by decide)
private theorem p_lg_13476656209 : Nat.Prime 13476656209 := lower_lucas 13476656209 34 23 [2, 3, 280763671] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_280763671 prNil))) (by decide)
private theorem p_lg_13478978761 : Nat.Prime 13478978761 := lower_lucas 13478978761 34 7 [2, 3, 5, 13, 151, 57221] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_13 (prCons p_sm_151 (prCons p_sm_57221 prNil)))))) (by decide)
private theorem p_lg_13479442489 : Nat.Prime 13479442489 := lower_lucas 13479442489 34 11 [2, 3, 187214479] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_187214479 prNil))) (by decide)
private theorem p_lg_13480835737 : Nat.Prime 13480835737 := lower_lucas 13480835737 34 7 [2, 3, 97, 2297, 2521] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_97 (prCons p_sm_2297 (prCons p_sm_2521 prNil))))) (by decide)
private theorem p_lg_13482228889 : Nat.Prime 13482228889 := lower_lucas 13482228889 34 7 [2, 3, 187253179] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_187253179 prNil))) (by decide)
private theorem p_lg_13486441201 : Nat.Prime 13486441201 := lower_lucas 13486441201 34 11 [2, 3, 5, 61, 184241] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_61 (prCons p_lg_184241 prNil))))) (by decide)
private theorem p_lg_13488756529 : Nat.Prime 13488756529 := lower_lucas 13488756529 34 7 [2, 3, 13, 59, 366383] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_13 (prCons p_sm_59 (prCons p_lg_366383 prNil))))) (by decide)
private theorem p_lg_13492913569 : Nat.Prime 13492913569 := lower_lucas 13492913569 34 17 [2, 3, 23, 1637, 3733] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_23 (prCons p_sm_1637 (prCons p_sm_3733 prNil))))) (by decide)
private theorem p_lg_13494772849 : Nat.Prime 13494772849 := lower_lucas 13494772849 34 7 [2, 3, 7213, 38977] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7213 (prCons p_sm_38977 prNil)))) (by decide)
private theorem p_lg_13497095449 : Nat.Prime 13497095449 := lower_lucas 13497095449 34 11 [2, 3, 20828851] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_20828851 prNil))) (by decide)
private theorem p_lg_13499941801 : Nat.Prime 13499941801 := lower_lucas 13499941801 34 7 [2, 3, 5, 22499903] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_22499903 prNil)))) (by decide)
private theorem p_lg_13500352969 : Nat.Prime 13500352969 := lower_lucas 13500352969 34 7 [2, 3, 487, 1155061] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_487 (prCons p_lg_1155061 prNil)))) (by decide)
private theorem p_lg_13502675881 : Nat.Prime 13502675881 := lower_lucas 13502675881 34 17 [2, 3, 5, 37507433] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_37507433 prNil)))) (by decide)
private theorem p_lg_13511517001 : Nat.Prime 13511517001 := lower_lucas 13511517001 34 7 [2, 3, 5, 4503839] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_4503839 prNil)))) (by decide)
private theorem p_lg_13512439537 : Nat.Prime 13512439537 := lower_lucas 13512439537 34 5 [2, 3, 41, 6866077] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_41 (prCons p_lg_6866077 prNil)))) (by decide)
private theorem p_lg_13515824737 : Nat.Prime 13515824737 := lower_lucas 13515824737 34 5 [2, 3, 46929947] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_46929947 prNil))) (by decide)
private theorem p_lg_13518481321 : Nat.Prime 13518481321 := lower_lucas 13518481321 34 26 [2, 3, 5, 37, 389, 2609] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_37 (prCons p_sm_389 (prCons p_sm_2609 prNil)))))) (by decide)
private theorem p_lg_13519414009 : Nat.Prime 13519414009 := lower_lucas 13519414009 34 7 [2, 3, 263, 313, 2281] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_263 (prCons p_sm_313 (prCons p_sm_2281 prNil))))) (by decide)
private theorem p_lg_13520806801 : Nat.Prime 13520806801 := lower_lucas 13520806801 34 11 [2, 3, 5, 11267339] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_11267339 prNil)))) (by decide)
private theorem p_lg_13524062809 : Nat.Prime 13524062809 := lower_lucas 13524062809 34 14 [2, 3, 563502617] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_563502617 prNil))) (by decide)
private theorem p_lg_13532437921 : Nat.Prime 13532437921 := lower_lucas 13532437921 34 11 [2, 3, 5, 17, 1658387] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_17 (prCons p_lg_1658387 prNil))))) (by decide)
private theorem p_lg_13535414041 : Nat.Prime 13535414041 := lower_lucas 13535414041 34 19 [2, 3, 5, 112795117] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_112795117 prNil)))) (by decide)
private theorem p_lg_13537556881 : Nat.Prime 13537556881 := lower_lucas 13537556881 34 19 [2, 3, 5, 3623, 15569] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_3623 (prCons p_sm_15569 prNil))))) (by decide)
private theorem p_lg_13539417169 : Nat.Prime 13539417169 := lower_lucas 13539417169 34 7 [2, 3, 17, 127, 130649] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_17 (prCons p_sm_127 (prCons p_lg_130649 prNil))))) (by decide)
private theorem p_lg_13542210601 : Nat.Prime 13542210601 := lower_lucas 13542210601 34 14 [2, 3, 5, 22570351] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_22570351 prNil)))) (by decide)
private theorem p_lg_13544538121 : Nat.Prime 13544538121 := lower_lucas 13544538121 34 31 [2, 3, 5, 1393471] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_lg_1393471 prNil)))) (by decide)
private theorem p_lg_13545933889 : Nat.Prime 13545933889 := lower_lucas 13545933889 34 7 [2, 3, 70551739] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_70551739 prNil))) (by decide)
private theorem p_lg_13551522601 : Nat.Prime 13551522601 := lower_lucas 13551522601 34 13 [2, 3, 5, 7, 11, 521, 563] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_5 (prCons p_sm_7 (prCons p_sm_11 (prCons p_sm_521 (prCons p_sm_563 prNil))))))) (by decide)
private theorem p_lg_13554316609 : Nat.Prime 13554316609 := lower_lucas 13554316609 34 13 [2, 3, 7, 41, 245977] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_7 (prCons p_sm_41 (prCons p_lg_245977 prNil))))) (by decide)
private theorem p_lg_13557578449 : Nat.Prime 13557578449 := lower_lucas 13557578449 34 17 [2, 3, 282449551] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_282449551 prNil))) (by decide)
private theorem p_lg_13559016769 : Nat.Prime 13559016769 := lower_lucas 13559016769 34 17 [2, 3, 11, 6419989] (prCons p_sm_2 (prCons p_sm_3 (prCons p_sm_11 (prCons p_lg_6419989 prNil)))) (by decide)
private theorem p_lg_13559919937 : Nat.Prime 13559919937 := lower_lucas 13559919937 34 10 [2, 3, 70624583] (prCons p_sm_2 (prCons p_sm_3 (prCons p_lg_70624583 prNil))) (by decide)

private theorem cnt_n_10501 : Nat.count Nat.Prime 110603 = 10500 := by
  have hcnt : Nat.count Nat.Prime 110603 = 10500 := by
    have hs0 : Nat.count Nat.Prime 110600 = 10500 := by
      have hp : countPow 110592 3 = 1 := by decide
      rw [show (110600 : ℕ) = 110592 + 2 ^ 3 by rfl, count_add_pow 110592 3 (by omega), cum_107, hp]
    have hs1 : Nat.count Nat.Prime 110602 = 10500 := by
      have hp : countPow 110600 1 = 0 := by decide
      rw [show (110602 : ℕ) = 110600 + 2 ^ 1 by rfl, count_add_pow 110600 1 (by omega), hs0, hp]
    have hs2 : Nat.count Nat.Prime 110603 = 10500 := by
      have hp : countPow 110602 0 = 0 := by decide
      rw [show (110603 : ℕ) = 110602 + 2 ^ 0 by rfl, count_add_pow 110602 0 (by omega), hs1, hp]
    exact hs2
  exact hcnt
private theorem nth_n_10501 : Nat.nth Nat.Prime 10500 = 110603 := by
  have hq : Nat.Prime 110603 := (prime_iff_coprime_W337 110603 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10501] at hnth
private theorem case_10501 : ∃ p : ℕ, p < 10501 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10501 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10501 - 1 : ℕ) = 10500 by rfl, nth_n_10501]
  exact p_lg_12233035489
private theorem cnt_n_10502 : Nat.count Nat.Prime 110609 = 10501 := by
  have hr : countRange 110603 6 = 1 := by decide
  rw [show (110609 : ℕ) = 110603 + 6 by rfl, count_add_eq 110603 6 (by omega), cnt_n_10501, hr]
private theorem nth_n_10502 : Nat.nth Nat.Prime 10501 = 110609 := by
  have hq : Nat.Prime 110609 := (prime_iff_coprime_W337 110609 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10502] at hnth
private theorem case_10502 : ∃ p : ℕ, p < 10502 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10502 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10502 - 1 : ℕ) = 10501 by rfl, nth_n_10502]
  exact p_lg_12234351001
private theorem cnt_n_10503 : Nat.count Nat.Prime 110623 = 10502 := by
  have hr : countRange 110609 14 = 1 := by decide
  rw [show (110623 : ℕ) = 110609 + 14 by rfl, count_add_eq 110609 14 (by omega), cnt_n_10502, hr]
private theorem nth_n_10503 : Nat.nth Nat.Prime 10502 = 110623 := by
  have hq : Nat.Prime 110623 := (prime_iff_coprime_W337 110623 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10503] at hnth
private theorem case_10503 : ∃ p : ℕ, p < 10503 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10503 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10503 - 1 : ℕ) = 10502 by rfl, nth_n_10503]
  exact p_lg_12237464257
private theorem cnt_n_10504 : Nat.count Nat.Prime 110629 = 10503 := by
  have hr : countRange 110623 6 = 1 := by decide
  rw [show (110629 : ℕ) = 110623 + 6 by rfl, count_add_eq 110623 6 (by omega), cnt_n_10503, hr]
private theorem nth_n_10504 : Nat.nth Nat.Prime 10503 = 110629 := by
  have hq : Nat.Prime 110629 := (prime_iff_coprime_W337 110629 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10504] at hnth
private theorem case_10504 : ∃ p : ℕ, p < 10504 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10504 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10504 - 1 : ℕ) = 10503 by rfl, nth_n_10504]
  exact p_lg_12238775761
private theorem cnt_n_10505 : Nat.count Nat.Prime 110641 = 10504 := by
  have hr : countRange 110629 12 = 1 := by decide
  rw [show (110641 : ℕ) = 110629 + 12 by rfl, count_add_eq 110629 12 (by omega), cnt_n_10504, hr]
private theorem nth_n_10505 : Nat.nth Nat.Prime 10504 = 110641 := by
  have hq : Nat.Prime 110641 := (prime_iff_coprime_W337 110641 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10505] at hnth
private theorem case_10505 : ∃ p : ℕ, p < 10505 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10505 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10505 - 1 : ℕ) = 10504 by rfl, nth_n_10505]
  exact p_lg_12241455529
private theorem cnt_n_10506 : Nat.count Nat.Prime 110647 = 10505 := by
  have hr : countRange 110641 6 = 1 := by decide
  rw [show (110647 : ℕ) = 110641 + 6 by rfl, count_add_eq 110641 6 (by omega), cnt_n_10505, hr]
private theorem nth_n_10506 : Nat.nth Nat.Prime 10505 = 110647 := by
  have hq : Nat.Prime 110647 := (prime_iff_coprime_W337 110647 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10506] at hnth
private theorem case_10506 : ∃ p : ℕ, p < 10506 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10506 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10506 - 1 : ℕ) = 10505 by rfl, nth_n_10506]
  exact p_lg_12242758729
private theorem cnt_n_10507 : Nat.count Nat.Prime 110651 = 10506 := by
  have hr : countRange 110647 4 = 1 := by decide
  rw [show (110651 : ℕ) = 110647 + 4 by rfl, count_add_eq 110647 4 (by omega), cnt_n_10506, hr]
private theorem nth_n_10507 : Nat.nth Nat.Prime 10506 = 110651 := by
  have hq : Nat.Prime 110651 := (prime_iff_coprime_W337 110651 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10507] at hnth
private theorem case_10507 : ∃ p : ℕ, p < 10507 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10507 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10507 - 1 : ℕ) = 10506 by rfl, nth_n_10507]
  exact p_lg_12243668449
private theorem cnt_n_10508 : Nat.count Nat.Prime 110681 = 10507 := by
  have hr : countRange 110651 30 = 1 := by decide
  rw [show (110681 : ℕ) = 110651 + 30 by rfl, count_add_eq 110651 30 (by omega), cnt_n_10507, hr]
private theorem nth_n_10508 : Nat.nth Nat.Prime 10507 = 110681 := by
  have hq : Nat.Prime 110681 := (prime_iff_coprime_W337 110681 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10508] at hnth
private theorem case_10508 : ∃ p : ℕ, p < 10508 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10508 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10508 - 1 : ℕ) = 10507 by rfl, nth_n_10508]
  exact p_lg_12250284721
private theorem cnt_n_10509 : Nat.count Nat.Prime 110711 = 10508 := by
  have hr : countRange 110681 30 = 1 := by decide
  rw [show (110711 : ℕ) = 110681 + 30 by rfl, count_add_eq 110681 30 (by omega), cnt_n_10508, hr]
private theorem nth_n_10509 : Nat.nth Nat.Prime 10508 = 110711 := by
  have hq : Nat.Prime 110711 := (prime_iff_coprime_W337 110711 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10509] at hnth
private theorem case_10509 : ∃ p : ℕ, p < 10509 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10509 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10509 - 1 : ℕ) = 10508 by rfl, nth_n_10509]
  exact p_lg_12256925641
private theorem cnt_n_10510 : Nat.count Nat.Prime 110729 = 10509 := by
  have hr : countRange 110711 18 = 1 := by decide
  rw [show (110729 : ℕ) = 110711 + 18 by rfl, count_add_eq 110711 18 (by omega), cnt_n_10509, hr]
private theorem nth_n_10510 : Nat.nth Nat.Prime 10509 = 110729 := by
  have hq : Nat.Prime 110729 := (prime_iff_coprime_W337 110729 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10510] at hnth
private theorem case_10510 : ∃ p : ℕ, p < 10510 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10510 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10510 - 1 : ℕ) = 10509 by rfl, nth_n_10510]
  exact p_lg_12260915929
private theorem cnt_n_10511 : Nat.count Nat.Prime 110731 = 10510 := by
  have hr : countRange 110729 2 = 1 := by decide
  rw [show (110731 : ℕ) = 110729 + 2 by rfl, count_add_eq 110729 2 (by omega), cnt_n_10510, hr]
private theorem nth_n_10511 : Nat.nth Nat.Prime 10510 = 110731 := by
  have hq : Nat.Prime 110731 := (prime_iff_coprime_W337 110731 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10511] at hnth
private theorem case_10511 : ∃ p : ℕ, p < 10511 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10511 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10511 - 1 : ℕ) = 10510 by rfl, nth_n_10511]
  exact p_lg_12261357841
private theorem cnt_n_10512 : Nat.count Nat.Prime 110749 = 10511 := by
  have hr : countRange 110731 18 = 1 := by decide
  rw [show (110749 : ℕ) = 110731 + 18 by rfl, count_add_eq 110731 18 (by omega), cnt_n_10511, hr]
private theorem nth_n_10512 : Nat.nth Nat.Prime 10511 = 110749 := by
  have hq : Nat.Prime 110749 := (prime_iff_coprime_W337 110749 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10512] at hnth
private theorem case_10512 : ∃ p : ℕ, p < 10512 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10512 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10512 - 1 : ℕ) = 10511 by rfl, nth_n_10512]
  exact p_lg_12265341961
private theorem cnt_n_10513 : Nat.count Nat.Prime 110753 = 10512 := by
  have hr : countRange 110749 4 = 1 := by decide
  rw [show (110753 : ℕ) = 110749 + 4 by rfl, count_add_eq 110749 4 (by omega), cnt_n_10512, hr]
private theorem nth_n_10513 : Nat.nth Nat.Prime 10512 = 110753 := by
  have hq : Nat.Prime 110753 := (prime_iff_coprime_W337 110753 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10513] at hnth
private theorem case_10513 : ∃ p : ℕ, p < 10513 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10513 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10513 - 1 : ℕ) = 10512 by rfl, nth_n_10513]
  exact p_lg_12266227969
private theorem cnt_n_10514 : Nat.count Nat.Prime 110771 = 10513 := by
  have hr : countRange 110753 18 = 1 := by decide
  rw [show (110771 : ℕ) = 110753 + 18 by rfl, count_add_eq 110753 18 (by omega), cnt_n_10513, hr]
private theorem nth_n_10514 : Nat.nth Nat.Prime 10513 = 110771 := by
  have hq : Nat.Prime 110771 := (prime_iff_coprime_W337 110771 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10514] at hnth
private theorem case_10514 : ∃ p : ℕ, p < 10514 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10514 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10514 - 1 : ℕ) = 10513 by rfl, nth_n_10514]
  exact p_lg_12270226321
private theorem cnt_n_10515 : Nat.count Nat.Prime 110777 = 10514 := by
  have hr : countRange 110771 6 = 1 := by decide
  rw [show (110777 : ℕ) = 110771 + 6 by rfl, count_add_eq 110771 6 (by omega), cnt_n_10514, hr]
private theorem nth_n_10515 : Nat.nth Nat.Prime 10514 = 110777 := by
  have hq : Nat.Prime 110777 := (prime_iff_coprime_W337 110777 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10515] at hnth
private theorem case_10515 : ∃ p : ℕ, p < 10515 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10515 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10515 - 1 : ℕ) = 10514 by rfl, nth_n_10515]
  exact p_lg_12271543849
private theorem cnt_n_10516 : Nat.count Nat.Prime 110807 = 10515 := by
  have hr : countRange 110777 30 = 1 := by decide
  rw [show (110807 : ℕ) = 110777 + 30 by rfl, count_add_eq 110777 30 (by omega), cnt_n_10515, hr]
private theorem nth_n_10516 : Nat.nth Nat.Prime 10515 = 110807 := by
  have hq : Nat.Prime 110807 := (prime_iff_coprime_W337 110807 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10516] at hnth
private theorem case_10516 : ∃ p : ℕ, p < 10516 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10516 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10516 - 1 : ℕ) = 10515 by rfl, nth_n_10516]
  exact p_lg_12278192209
private theorem cnt_n_10517 : Nat.count Nat.Prime 110813 = 10516 := by
  have hr : countRange 110807 6 = 1 := by decide
  rw [show (110813 : ℕ) = 110807 + 6 by rfl, count_add_eq 110807 6 (by omega), cnt_n_10516, hr]
private theorem nth_n_10517 : Nat.nth Nat.Prime 10516 = 110813 := by
  have hq : Nat.Prime 110813 := (prime_iff_coprime_W337 110813 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10517] at hnth
private theorem case_10517 : ∃ p : ℕ, p < 10517 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10517 - 1) ^ 2 - 1) := by
  refine ⟨47, by omega, prime_p_47, ?_⟩
  rw [nth_p_47, show (10517 - 1 : ℕ) = 10516 by rfl, nth_n_10517]
  exact p_lg_12279565489
private theorem cnt_n_10518 : Nat.count Nat.Prime 110819 = 10517 := by
  have hr : countRange 110813 6 = 1 := by decide
  rw [show (110819 : ℕ) = 110813 + 6 by rfl, count_add_eq 110813 6 (by omega), cnt_n_10517, hr]
private theorem nth_n_10518 : Nat.nth Nat.Prime 10517 = 110819 := by
  have hq : Nat.Prime 110819 := (prime_iff_coprime_W337 110819 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10518] at hnth
private theorem case_10518 : ∃ p : ℕ, p < 10518 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10518 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10518 - 1 : ℕ) = 10517 by rfl, nth_n_10518]
  exact p_lg_12280854241
private theorem cnt_n_10519 : Nat.count Nat.Prime 110821 = 10518 := by
  have hr : countRange 110819 2 = 1 := by decide
  rw [show (110821 : ℕ) = 110819 + 2 by rfl, count_add_eq 110819 2 (by omega), cnt_n_10518, hr]
private theorem nth_n_10519 : Nat.nth Nat.Prime 10518 = 110821 := by
  have hq : Nat.Prime 110821 := (prime_iff_coprime_W337 110821 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10519] at hnth
private theorem case_10519 : ∃ p : ℕ, p < 10519 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10519 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10519 - 1 : ℕ) = 10518 by rfl, nth_n_10519]
  exact p_lg_12281297521
private theorem cnt_n_10520 : Nat.count Nat.Prime 110849 = 10519 := by
  have hr : countRange 110821 28 = 1 := by decide
  rw [show (110849 : ℕ) = 110821 + 28 by rfl, count_add_eq 110821 28 (by omega), cnt_n_10519, hr]
private theorem nth_n_10520 : Nat.nth Nat.Prime 10519 = 110849 := by
  have hq : Nat.Prime 110849 := (prime_iff_coprime_W337 110849 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10520] at hnth
private theorem case_10520 : ∃ p : ℕ, p < 10520 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10520 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10520 - 1 : ℕ) = 10519 by rfl, nth_n_10520]
  exact p_lg_12287505289
private theorem cnt_n_10521 : Nat.count Nat.Prime 110863 = 10520 := by
  have hr : countRange 110849 14 = 1 := by decide
  rw [show (110863 : ℕ) = 110849 + 14 by rfl, count_add_eq 110849 14 (by omega), cnt_n_10520, hr]
private theorem nth_n_10521 : Nat.nth Nat.Prime 10520 = 110863 := by
  have hq : Nat.Prime 110863 := (prime_iff_coprime_W337 110863 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10521] at hnth
private theorem case_10521 : ∃ p : ℕ, p < 10521 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10521 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10521 - 1 : ℕ) = 10520 by rfl, nth_n_10521]
  exact p_lg_12290604793
private theorem cnt_n_10522 : Nat.count Nat.Prime 110879 = 10521 := by
  have hr : countRange 110863 16 = 1 := by decide
  rw [show (110879 : ℕ) = 110863 + 16 by rfl, count_add_eq 110863 16 (by omega), cnt_n_10521, hr]
private theorem nth_n_10522 : Nat.nth Nat.Prime 10521 = 110879 := by
  have hq : Nat.Prime 110879 := (prime_iff_coprime_W337 110879 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10522] at hnth
private theorem case_10522 : ∃ p : ℕ, p < 10522 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10522 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10522 - 1 : ℕ) = 10521 by rfl, nth_n_10522]
  exact p_lg_12294159529
private theorem cnt_n_10523 : Nat.count Nat.Prime 110881 = 10522 := by
  have hr : countRange 110879 2 = 1 := by decide
  rw [show (110881 : ℕ) = 110879 + 2 by rfl, count_add_eq 110879 2 (by omega), cnt_n_10522, hr]
private theorem nth_n_10523 : Nat.nth Nat.Prime 10522 = 110881 := by
  have hq : Nat.Prime 110881 := (prime_iff_coprime_W337 110881 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10523] at hnth
private theorem case_10523 : ∃ p : ℕ, p < 10523 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10523 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10523 - 1 : ℕ) = 10522 by rfl, nth_n_10523]
  exact p_lg_12294608041
private theorem cnt_n_10524 : Nat.count Nat.Prime 110899 = 10523 := by
  have hr : countRange 110881 18 = 1 := by decide
  rw [show (110899 : ℕ) = 110881 + 18 by rfl, count_add_eq 110881 18 (by omega), cnt_n_10523, hr]
private theorem nth_n_10524 : Nat.nth Nat.Prime 10523 = 110899 := by
  have hq : Nat.Prime 110899 := (prime_iff_coprime_W337 110899 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10524] at hnth
private theorem case_10524 : ∃ p : ℕ, p < 10524 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10524 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10524 - 1 : ℕ) = 10523 by rfl, nth_n_10524]
  exact p_lg_12298589161
private theorem cnt_n_10525 : Nat.count Nat.Prime 110909 = 10524 := by
  have hr : countRange 110899 10 = 1 := by decide
  rw [show (110909 : ℕ) = 110899 + 10 by rfl, count_add_eq 110899 10 (by omega), cnt_n_10524, hr]
private theorem nth_n_10525 : Nat.nth Nat.Prime 10524 = 110909 := by
  have hq : Nat.Prime 110909 := (prime_iff_coprime_W337 110909 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10525] at hnth
private theorem case_10525 : ∃ p : ℕ, p < 10525 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10525 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10525 - 1 : ℕ) = 10524 by rfl, nth_n_10525]
  exact p_lg_12300813169
private theorem cnt_n_10526 : Nat.count Nat.Prime 110917 = 10525 := by
  have hr : countRange 110909 8 = 1 := by decide
  rw [show (110917 : ℕ) = 110909 + 8 by rfl, count_add_eq 110909 8 (by omega), cnt_n_10525, hr]
private theorem nth_n_10526 : Nat.nth Nat.Prime 10525 = 110917 := by
  have hq : Nat.Prime 110917 := (prime_iff_coprime_W337 110917 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10526] at hnth
private theorem case_10526 : ∃ p : ℕ, p < 10526 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10526 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10526 - 1 : ℕ) = 10525 by rfl, nth_n_10526]
  exact p_lg_12302582569
private theorem cnt_n_10527 : Nat.count Nat.Prime 110921 = 10526 := by
  have hr : countRange 110917 4 = 1 := by decide
  rw [show (110921 : ℕ) = 110917 + 4 by rfl, count_add_eq 110917 4 (by omega), cnt_n_10526, hr]
private theorem nth_n_10527 : Nat.nth Nat.Prime 10526 = 110921 := by
  have hq : Nat.Prime 110921 := (prime_iff_coprime_W337 110921 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10527] at hnth
private theorem case_10527 : ∃ p : ℕ, p < 10527 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10527 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10527 - 1 : ℕ) = 10526 by rfl, nth_n_10527]
  exact p_lg_12303544969
private theorem cnt_n_10528 : Nat.count Nat.Prime 110923 = 10527 := by
  have hr : countRange 110921 2 = 1 := by decide
  rw [show (110923 : ℕ) = 110921 + 2 by rfl, count_add_eq 110921 2 (by omega), cnt_n_10527, hr]
private theorem nth_n_10528 : Nat.nth Nat.Prime 10527 = 110923 := by
  have hq : Nat.Prime 110923 := (prime_iff_coprime_W337 110923 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10528] at hnth
private theorem case_10528 : ∃ p : ℕ, p < 10528 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10528 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10528 - 1 : ℕ) = 10527 by rfl, nth_n_10528]
  exact p_lg_12303928057
private theorem cnt_n_10529 : Nat.count Nat.Prime 110927 = 10528 := by
  have hr : countRange 110923 4 = 1 := by decide
  rw [show (110927 : ℕ) = 110923 + 4 by rfl, count_add_eq 110923 4 (by omega), cnt_n_10528, hr]
private theorem nth_n_10529 : Nat.nth Nat.Prime 10528 = 110927 := by
  have hq : Nat.Prime 110927 := (prime_iff_coprime_W337 110927 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10529] at hnth
private theorem case_10529 : ∃ p : ℕ, p < 10529 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10529 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10529 - 1 : ℕ) = 10528 by rfl, nth_n_10529]
  exact p_lg_12304811209
private theorem cnt_n_10530 : Nat.count Nat.Prime 110933 = 10529 := by
  have hr : countRange 110927 6 = 1 := by decide
  rw [show (110933 : ℕ) = 110927 + 6 by rfl, count_add_eq 110927 6 (by omega), cnt_n_10529, hr]
private theorem nth_n_10530 : Nat.nth Nat.Prime 10529 = 110933 := by
  have hq : Nat.Prime 110933 := (prime_iff_coprime_W337 110933 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10530] at hnth
private theorem case_10530 : ∃ p : ℕ, p < 10530 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10530 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10530 - 1 : ℕ) = 10529 by rfl, nth_n_10530]
  exact p_lg_12306130513
private theorem cnt_n_10531 : Nat.count Nat.Prime 110939 = 10530 := by
  have hr : countRange 110933 6 = 1 := by decide
  rw [show (110939 : ℕ) = 110933 + 6 by rfl, count_add_eq 110933 6 (by omega), cnt_n_10530, hr]
private theorem nth_n_10531 : Nat.nth Nat.Prime 10530 = 110939 := by
  have hq : Nat.Prime 110939 := (prime_iff_coprime_W337 110939 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10531] at hnth
private theorem case_10531 : ∃ p : ℕ, p < 10531 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10531 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10531 - 1 : ℕ) = 10530 by rfl, nth_n_10531]
  exact p_lg_12307468609
private theorem cnt_n_10532 : Nat.count Nat.Prime 110947 = 10531 := by
  have hr : countRange 110939 8 = 1 := by decide
  rw [show (110947 : ℕ) = 110939 + 8 by rfl, count_add_eq 110939 8 (by omega), cnt_n_10531, hr]
private theorem nth_n_10532 : Nat.nth Nat.Prime 10531 = 110947 := by
  have hq : Nat.Prime 110947 := (prime_iff_coprime_W337 110947 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10532] at hnth
private theorem case_10532 : ∃ p : ℕ, p < 10532 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10532 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10532 - 1 : ℕ) = 10531 by rfl, nth_n_10532]
  exact p_lg_12309236833
private theorem cnt_n_10533 : Nat.count Nat.Prime 110951 = 10532 := by
  have hr : countRange 110947 4 = 1 := by decide
  rw [show (110951 : ℕ) = 110947 + 4 by rfl, count_add_eq 110947 4 (by omega), cnt_n_10532, hr]
private theorem nth_n_10533 : Nat.nth Nat.Prime 10532 = 110951 := by
  have hq : Nat.Prime 110951 := (prime_iff_coprime_W337 110951 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10533] at hnth
private theorem case_10533 : ∃ p : ℕ, p < 10533 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10533 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10533 - 1 : ℕ) = 10532 by rfl, nth_n_10533]
  exact p_lg_12310124689
private theorem cnt_n_10534 : Nat.count Nat.Prime 110969 = 10533 := by
  have hr : countRange 110951 18 = 1 := by decide
  rw [show (110969 : ℕ) = 110951 + 18 by rfl, count_add_eq 110951 18 (by omega), cnt_n_10533, hr]
private theorem nth_n_10534 : Nat.nth Nat.Prime 10533 = 110969 := by
  have hq : Nat.Prime 110969 := (prime_iff_coprime_W337 110969 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10534] at hnth
private theorem case_10534 : ∃ p : ℕ, p < 10534 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10534 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10534 - 1 : ℕ) = 10533 by rfl, nth_n_10534]
  exact p_lg_12314119249
private theorem cnt_n_10535 : Nat.count Nat.Prime 110977 = 10534 := by
  have hr : countRange 110969 8 = 1 := by decide
  rw [show (110977 : ℕ) = 110969 + 8 by rfl, count_add_eq 110969 8 (by omega), cnt_n_10534, hr]
private theorem nth_n_10535 : Nat.nth Nat.Prime 10534 = 110977 := by
  have hq : Nat.Prime 110977 := (prime_iff_coprime_W337 110977 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10535] at hnth
private theorem case_10535 : ∃ p : ℕ, p < 10535 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10535 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10535 - 1 : ℕ) = 10534 by rfl, nth_n_10535]
  exact p_lg_12315894553
private theorem cnt_n_10536 : Nat.count Nat.Prime 110989 = 10535 := by
  have hr : countRange 110977 12 = 1 := by decide
  rw [show (110989 : ℕ) = 110977 + 12 by rfl, count_add_eq 110977 12 (by omega), cnt_n_10535, hr]
private theorem nth_n_10536 : Nat.nth Nat.Prime 10535 = 110989 := by
  have hq : Nat.Prime 110989 := (prime_iff_coprime_W337 110989 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10536] at hnth
private theorem case_10536 : ∃ p : ℕ, p < 10536 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10536 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10536 - 1 : ℕ) = 10535 by rfl, nth_n_10536]
  exact p_lg_12318558409
private theorem cnt_n_10537 : Nat.count Nat.Prime 111029 = 10536 := by
  have hr : countRange 110989 40 = 1 := by decide
  rw [show (111029 : ℕ) = 110989 + 40 by rfl, count_add_eq 110989 40 (by omega), cnt_n_10536, hr]
private theorem nth_n_10537 : Nat.nth Nat.Prime 10536 = 111029 := by
  have hq : Nat.Prime 111029 := (prime_iff_coprime_W337 111029 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10537] at hnth
private theorem case_10537 : ∃ p : ℕ, p < 10537 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10537 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10537 - 1 : ℕ) = 10536 by rfl, nth_n_10537]
  exact p_lg_12327442321
private theorem cnt_n_10538 : Nat.count Nat.Prime 111031 = 10537 := by
  have hr : countRange 111029 2 = 1 := by decide
  rw [show (111031 : ℕ) = 111029 + 2 by rfl, count_add_eq 111029 2 (by omega), cnt_n_10537, hr]
private theorem nth_n_10538 : Nat.nth Nat.Prime 10537 = 111031 := by
  have hq : Nat.Prime 111031 := (prime_iff_coprime_W337 111031 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10538] at hnth
private theorem case_10538 : ∃ p : ℕ, p < 10538 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10538 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10538 - 1 : ℕ) = 10537 by rfl, nth_n_10538]
  exact p_lg_12327887449
private theorem cnt_n_10539 : Nat.count Nat.Prime 111043 = 10538 := by
  have hr : countRange 111031 12 = 1 := by decide
  rw [show (111043 : ℕ) = 111031 + 12 by rfl, count_add_eq 111031 12 (by omega), cnt_n_10538, hr]
private theorem nth_n_10539 : Nat.nth Nat.Prime 10538 = 111043 := by
  have hq : Nat.Prime 111043 := (prime_iff_coprime_W337 111043 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10539] at hnth
private theorem case_10539 : ∃ p : ℕ, p < 10539 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10539 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10539 - 1 : ℕ) = 10538 by rfl, nth_n_10539]
  exact p_lg_12330547969
private theorem cnt_n_10540 : Nat.count Nat.Prime 111049 = 10539 := by
  have hr : countRange 111043 6 = 1 := by decide
  rw [show (111049 : ℕ) = 111043 + 6 by rfl, count_add_eq 111043 6 (by omega), cnt_n_10539, hr]
private theorem nth_n_10540 : Nat.nth Nat.Prime 10539 = 111049 := by
  have hq : Nat.Prime 111049 := (prime_iff_coprime_W337 111049 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10540] at hnth
private theorem case_10540 : ∃ p : ℕ, p < 10540 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10540 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10540 - 1 : ℕ) = 10539 by rfl, nth_n_10540]
  exact p_lg_12331882081
private theorem cnt_n_10541 : Nat.count Nat.Prime 111053 = 10540 := by
  have hr : countRange 111049 4 = 1 := by decide
  rw [show (111053 : ℕ) = 111049 + 4 by rfl, count_add_eq 111049 4 (by omega), cnt_n_10540, hr]
private theorem nth_n_10541 : Nat.nth Nat.Prime 10540 = 111053 := by
  have hq : Nat.Prime 111053 := (prime_iff_coprime_W337 111053 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10541] at hnth
private theorem case_10541 : ∃ p : ℕ, p < 10541 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10541 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10541 - 1 : ℕ) = 10540 by rfl, nth_n_10541]
  exact p_lg_12332769769
private theorem cnt_n_10542 : Nat.count Nat.Prime 111091 = 10541 := by
  have hr : countRange 111053 38 = 1 := by decide
  rw [show (111091 : ℕ) = 111053 + 38 by rfl, count_add_eq 111053 38 (by omega), cnt_n_10541, hr]
private theorem nth_n_10542 : Nat.nth Nat.Prime 10541 = 111091 := by
  have hq : Nat.Prime 111091 := (prime_iff_coprime_W337 111091 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10542] at hnth
private theorem case_10542 : ∃ p : ℕ, p < 10542 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10542 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10542 - 1 : ℕ) = 10541 by rfl, nth_n_10542]
  exact p_lg_12341211241
private theorem cnt_n_10543 : Nat.count Nat.Prime 111103 = 10542 := by
  have hr : countRange 111091 12 = 1 := by decide
  rw [show (111103 : ℕ) = 111091 + 12 by rfl, count_add_eq 111091 12 (by omega), cnt_n_10542, hr]
private theorem nth_n_10543 : Nat.nth Nat.Prime 10542 = 111103 := by
  have hq : Nat.Prime 111103 := (prime_iff_coprime_W337 111103 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10543] at hnth
private theorem case_10543 : ∃ p : ℕ, p < 10543 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10543 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10543 - 1 : ℕ) = 10542 by rfl, nth_n_10543]
  exact p_lg_12343876729
private theorem cnt_n_10544 : Nat.count Nat.Prime 111109 = 10543 := by
  have hr : countRange 111103 6 = 1 := by decide
  rw [show (111109 : ℕ) = 111103 + 6 by rfl, count_add_eq 111103 6 (by omega), cnt_n_10543, hr]
private theorem nth_n_10544 : Nat.nth Nat.Prime 10543 = 111109 := by
  have hq : Nat.Prime 111109 := (prime_iff_coprime_W337 111109 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10544] at hnth
private theorem case_10544 : ∃ p : ℕ, p < 10544 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10544 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10544 - 1 : ℕ) = 10543 by rfl, nth_n_10544]
  exact p_lg_12345234529
private theorem cnt_n_10545 : Nat.count Nat.Prime 111119 = 10544 := by
  have hr : countRange 111109 10 = 1 := by decide
  rw [show (111119 : ℕ) = 111109 + 10 by rfl, count_add_eq 111109 10 (by omega), cnt_n_10544, hr]
private theorem nth_n_10545 : Nat.nth Nat.Prime 10544 = 111119 := by
  have hq : Nat.Prime 111119 := (prime_iff_coprime_W337 111119 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10545] at hnth
private theorem case_10545 : ∃ p : ℕ, p < 10545 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10545 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10545 - 1 : ℕ) = 10544 by rfl, nth_n_10545]
  exact p_lg_12347432281
private theorem cnt_n_10546 : Nat.count Nat.Prime 111121 = 10545 := by
  have hr : countRange 111119 2 = 1 := by decide
  rw [show (111121 : ℕ) = 111119 + 2 by rfl, count_add_eq 111119 2 (by omega), cnt_n_10545, hr]
private theorem nth_n_10546 : Nat.nth Nat.Prime 10545 = 111121 := by
  have hq : Nat.Prime 111121 := (prime_iff_coprime_W337 111121 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10546] at hnth
private theorem case_10546 : ∃ p : ℕ, p < 10546 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10546 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10546 - 1 : ℕ) = 10545 by rfl, nth_n_10546]
  exact p_lg_12347876929
private theorem cnt_n_10547 : Nat.count Nat.Prime 111127 = 10546 := by
  have hr : countRange 111121 6 = 1 := by decide
  rw [show (111127 : ℕ) = 111121 + 6 by rfl, count_add_eq 111121 6 (by omega), cnt_n_10546, hr]
private theorem nth_n_10547 : Nat.nth Nat.Prime 10546 = 111127 := by
  have hq : Nat.Prime 111127 := (prime_iff_coprime_W337 111127 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10547] at hnth
private theorem case_10547 : ∃ p : ℕ, p < 10547 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10547 - 1) ^ 2 - 1) := by
  refine ⟨53, by omega, prime_p_53, ?_⟩
  rw [nth_p_53, show (10547 - 1 : ℕ) = 10546 by rfl, nth_n_10547]
  exact p_lg_12349268209
private theorem cnt_n_10548 : Nat.count Nat.Prime 111143 = 10547 := by
  have hr : countRange 111127 16 = 1 := by decide
  rw [show (111143 : ℕ) = 111127 + 16 by rfl, count_add_eq 111127 16 (by omega), cnt_n_10547, hr]
private theorem nth_n_10548 : Nat.nth Nat.Prime 10547 = 111143 := by
  have hq : Nat.Prime 111143 := (prime_iff_coprime_W337 111143 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10548] at hnth
private theorem case_10548 : ∃ p : ℕ, p < 10548 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10548 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10548 - 1 : ℕ) = 10547 by rfl, nth_n_10548]
  exact p_lg_12352782577
private theorem cnt_n_10549 : Nat.count Nat.Prime 111149 = 10548 := by
  have hr : countRange 111143 6 = 1 := by decide
  rw [show (111149 : ℕ) = 111143 + 6 by rfl, count_add_eq 111143 6 (by omega), cnt_n_10548, hr]
private theorem nth_n_10549 : Nat.nth Nat.Prime 10548 = 111149 := by
  have hq : Nat.Prime 111149 := (prime_iff_coprime_W337 111149 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10549] at hnth
private theorem case_10549 : ∃ p : ℕ, p < 10549 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10549 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10549 - 1 : ℕ) = 10548 by rfl, nth_n_10549]
  exact p_lg_12354112081
private theorem cnt_n_10550 : Nat.count Nat.Prime 111187 = 10549 := by
  have hr : countRange 111149 38 = 1 := by decide
  rw [show (111187 : ℕ) = 111149 + 38 by rfl, count_add_eq 111149 38 (by omega), cnt_n_10549, hr]
private theorem nth_n_10550 : Nat.nth Nat.Prime 10549 = 111187 := by
  have hq : Nat.Prime 111187 := (prime_iff_coprime_W337 111187 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10550] at hnth
private theorem case_10550 : ∃ p : ℕ, p < 10550 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10550 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10550 - 1 : ℕ) = 10549 by rfl, nth_n_10550]
  exact p_lg_12362549929
private theorem cnt_n_10551 : Nat.count Nat.Prime 111191 = 10550 := by
  have hr : countRange 111187 4 = 1 := by decide
  rw [show (111191 : ℕ) = 111187 + 4 by rfl, count_add_eq 111187 4 (by omega), cnt_n_10550, hr]
private theorem nth_n_10551 : Nat.nth Nat.Prime 10550 = 111191 := by
  have hq : Nat.Prime 111191 := (prime_iff_coprime_W337 111191 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10551] at hnth
private theorem case_10551 : ∃ p : ℕ, p < 10551 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10551 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10551 - 1 : ℕ) = 10550 by rfl, nth_n_10551]
  exact p_lg_12363442969
private theorem cnt_n_10552 : Nat.count Nat.Prime 111211 = 10551 := by
  have hr : countRange 111191 20 = 1 := by decide
  rw [show (111211 : ℕ) = 111191 + 20 by rfl, count_add_eq 111191 20 (by omega), cnt_n_10551, hr]
private theorem nth_n_10552 : Nat.nth Nat.Prime 10551 = 111211 := by
  have hq : Nat.Prime 111211 := (prime_iff_coprime_W337 111211 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10552] at hnth
private theorem case_10552 : ∃ p : ℕ, p < 10552 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10552 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10552 - 1 : ℕ) = 10551 by rfl, nth_n_10552]
  exact p_lg_12367891009
private theorem cnt_n_10553 : Nat.count Nat.Prime 111217 = 10552 := by
  have hr : countRange 111211 6 = 1 := by decide
  rw [show (111217 : ℕ) = 111211 + 6 by rfl, count_add_eq 111211 6 (by omega), cnt_n_10552, hr]
private theorem nth_n_10553 : Nat.nth Nat.Prime 10552 = 111217 := by
  have hq : Nat.Prime 111217 := (prime_iff_coprime_W337 111217 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10553] at hnth
private theorem case_10553 : ∃ p : ℕ, p < 10553 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10553 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10553 - 1 : ℕ) = 10552 by rfl, nth_n_10553]
  exact p_lg_12369221113
private theorem cnt_n_10554 : Nat.count Nat.Prime 111227 = 10553 := by
  have hr : countRange 111217 10 = 1 := by decide
  rw [show (111227 : ℕ) = 111217 + 10 by rfl, count_add_eq 111217 10 (by omega), cnt_n_10553, hr]
private theorem nth_n_10554 : Nat.nth Nat.Prime 10553 = 111227 := by
  have hq : Nat.Prime 111227 := (prime_iff_coprime_W337 111227 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10554] at hnth
private theorem case_10554 : ∃ p : ℕ, p < 10554 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10554 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10554 - 1 : ℕ) = 10553 by rfl, nth_n_10554]
  exact p_lg_12371450017
private theorem cnt_n_10555 : Nat.count Nat.Prime 111229 = 10554 := by
  have hr : countRange 111227 2 = 1 := by decide
  rw [show (111229 : ℕ) = 111227 + 2 by rfl, count_add_eq 111227 2 (by omega), cnt_n_10554, hr]
private theorem nth_n_10555 : Nat.nth Nat.Prime 10554 = 111229 := by
  have hq : Nat.Prime 111229 := (prime_iff_coprime_W337 111229 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10555] at hnth
private theorem case_10555 : ∃ p : ℕ, p < 10555 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10555 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10555 - 1 : ℕ) = 10554 by rfl, nth_n_10555]
  exact p_lg_12371893921
private theorem cnt_n_10556 : Nat.count Nat.Prime 111253 = 10555 := by
  have hr : countRange 111229 24 = 1 := by decide
  rw [show (111253 : ℕ) = 111229 + 24 by rfl, count_add_eq 111229 24 (by omega), cnt_n_10555, hr]
private theorem nth_n_10556 : Nat.nth Nat.Prime 10555 = 111253 := by
  have hq : Nat.Prime 111253 := (prime_iff_coprime_W337 111253 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10556] at hnth
private theorem case_10556 : ∃ p : ℕ, p < 10556 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10556 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10556 - 1 : ℕ) = 10555 by rfl, nth_n_10556]
  exact p_lg_12377306737
private theorem cnt_n_10557 : Nat.count Nat.Prime 111263 = 10556 := by
  have hr : countRange 111253 10 = 1 := by decide
  rw [show (111263 : ℕ) = 111253 + 10 by rfl, count_add_eq 111253 10 (by omega), cnt_n_10556, hr]
private theorem nth_n_10557 : Nat.nth Nat.Prime 10556 = 111263 := by
  have hq : Nat.Prime 111263 := (prime_iff_coprime_W337 111263 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10557] at hnth
private theorem case_10557 : ∃ p : ℕ, p < 10557 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10557 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10557 - 1 : ℕ) = 10556 by rfl, nth_n_10557]
  exact p_lg_12379456849
private theorem cnt_n_10558 : Nat.count Nat.Prime 111269 = 10557 := by
  have hr : countRange 111263 6 = 1 := by decide
  rw [show (111269 : ℕ) = 111263 + 6 by rfl, count_add_eq 111263 6 (by omega), cnt_n_10557, hr]
private theorem nth_n_10558 : Nat.nth Nat.Prime 10557 = 111269 := by
  have hq : Nat.Prime 111269 := (prime_iff_coprime_W337 111269 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10558] at hnth
private theorem case_10558 : ∃ p : ℕ, p < 10558 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10558 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10558 - 1 : ℕ) = 10557 by rfl, nth_n_10558]
  exact p_lg_12380797249
private theorem cnt_n_10559 : Nat.count Nat.Prime 111271 = 10558 := by
  have hr : countRange 111269 2 = 1 := by decide
  rw [show (111271 : ℕ) = 111269 + 2 by rfl, count_add_eq 111269 2 (by omega), cnt_n_10558, hr]
private theorem nth_n_10559 : Nat.nth Nat.Prime 10558 = 111271 := by
  have hq : Nat.Prime 111271 := (prime_iff_coprime_W337 111271 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10559] at hnth
private theorem case_10559 : ∃ p : ℕ, p < 10559 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10559 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10559 - 1 : ℕ) = 10558 by rfl, nth_n_10559]
  exact p_lg_12381239929
private theorem cnt_n_10560 : Nat.count Nat.Prime 111301 = 10559 := by
  have hr : countRange 111271 30 = 1 := by decide
  rw [show (111301 : ℕ) = 111271 + 30 by rfl, count_add_eq 111271 30 (by omega), cnt_n_10559, hr]
private theorem nth_n_10560 : Nat.nth Nat.Prime 10559 = 111301 := by
  have hq : Nat.Prime 111301 := (prime_iff_coprime_W337 111301 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10560] at hnth
private theorem case_10560 : ∃ p : ℕ, p < 10560 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10560 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10560 - 1 : ℕ) = 10559 by rfl, nth_n_10560]
  exact p_lg_12387913561
private theorem cnt_n_10561 : Nat.count Nat.Prime 111317 = 10560 := by
  have hr : countRange 111301 16 = 1 := by decide
  rw [show (111317 : ℕ) = 111301 + 16 by rfl, count_add_eq 111301 16 (by omega), cnt_n_10560, hr]
private theorem nth_n_10561 : Nat.nth Nat.Prime 10560 = 111317 := by
  have hq : Nat.Prime 111317 := (prime_iff_coprime_W337 111317 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10561] at hnth
private theorem case_10561 : ∃ p : ℕ, p < 10561 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10561 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10561 - 1 : ℕ) = 10560 by rfl, nth_n_10561]
  exact p_lg_12391478977
private theorem cnt_n_10562 : Nat.count Nat.Prime 111323 = 10561 := by
  have hr : countRange 111317 6 = 1 := by decide
  rw [show (111323 : ℕ) = 111317 + 6 by rfl, count_add_eq 111317 6 (by omega), cnt_n_10561, hr]
private theorem nth_n_10562 : Nat.nth Nat.Prime 10561 = 111323 := by
  have hq : Nat.Prime 111323 := (prime_iff_coprime_W337 111323 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10562] at hnth
private theorem case_10562 : ∃ p : ℕ, p < 10562 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10562 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10562 - 1 : ℕ) = 10561 by rfl, nth_n_10562]
  exact p_lg_12392813809
private theorem cnt_n_10563 : Nat.count Nat.Prime 111337 = 10562 := by
  have hr : countRange 111323 14 = 1 := by decide
  rw [show (111337 : ℕ) = 111323 + 14 by rfl, count_add_eq 111323 14 (by omega), cnt_n_10562, hr]
private theorem nth_n_10563 : Nat.nth Nat.Prime 10562 = 111337 := by
  have hq : Nat.Prime 111337 := (prime_iff_coprime_W337 111337 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10563] at hnth
private theorem case_10563 : ∃ p : ℕ, p < 10563 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10563 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10563 - 1 : ℕ) = 10562 by rfl, nth_n_10563]
  exact p_lg_12395939449
private theorem cnt_n_10564 : Nat.count Nat.Prime 111341 = 10563 := by
  have hr : countRange 111337 4 = 1 := by decide
  rw [show (111341 : ℕ) = 111337 + 4 by rfl, count_add_eq 111337 4 (by omega), cnt_n_10563, hr]
private theorem nth_n_10564 : Nat.nth Nat.Prime 10563 = 111341 := by
  have hq : Nat.Prime 111341 := (prime_iff_coprime_W337 111341 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10564] at hnth
private theorem case_10564 : ∃ p : ℕ, p < 10564 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10564 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10564 - 1 : ℕ) = 10563 by rfl, nth_n_10564]
  exact p_lg_12396818569
private theorem cnt_n_10565 : Nat.count Nat.Prime 111347 = 10564 := by
  have hr : countRange 111341 6 = 1 := by decide
  rw [show (111347 : ℕ) = 111341 + 6 by rfl, count_add_eq 111341 6 (by omega), cnt_n_10564, hr]
private theorem nth_n_10565 : Nat.nth Nat.Prime 10564 = 111347 := by
  have hq : Nat.Prime 111347 := (prime_iff_coprime_W337 111347 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10565] at hnth
private theorem case_10565 : ∃ p : ℕ, p < 10565 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10565 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10565 - 1 : ℕ) = 10564 by rfl, nth_n_10565]
  exact p_lg_12398154529
private theorem cnt_n_10566 : Nat.count Nat.Prime 111373 = 10565 := by
  have hr : countRange 111347 26 = 1 := by decide
  rw [show (111373 : ℕ) = 111347 + 26 by rfl, count_add_eq 111347 26 (by omega), cnt_n_10565, hr]
private theorem nth_n_10566 : Nat.nth Nat.Prime 10565 = 111373 := by
  have hq : Nat.Prime 111373 := (prime_iff_coprime_W337 111373 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10566] at hnth
private theorem case_10566 : ∃ p : ℕ, p < 10566 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10566 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10566 - 1 : ℕ) = 10565 by rfl, nth_n_10566]
  exact p_lg_12403946089
private theorem cnt_n_10567 : Nat.count Nat.Prime 111409 = 10566 := by
  have hr : countRange 111373 36 = 1 := by decide
  rw [show (111409 : ℕ) = 111373 + 36 by rfl, count_add_eq 111373 36 (by omega), cnt_n_10566, hr]
private theorem nth_n_10567 : Nat.nth Nat.Prime 10566 = 111409 := by
  have hq : Nat.Prime 111409 := (prime_iff_coprime_W337 111409 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10567] at hnth
private theorem case_10567 : ∃ p : ℕ, p < 10567 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10567 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10567 - 1 : ℕ) = 10566 by rfl, nth_n_10567]
  exact p_lg_12411969769
private theorem cnt_n_10568 : Nat.count Nat.Prime 111427 = 10567 := by
  have hr : countRange 111409 18 = 1 := by decide
  rw [show (111427 : ℕ) = 111409 + 18 by rfl, count_add_eq 111409 18 (by omega), cnt_n_10567, hr]
private theorem nth_n_10568 : Nat.nth Nat.Prime 10567 = 111427 := by
  have hq : Nat.Prime 111427 := (prime_iff_coprime_W337 111427 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10568] at hnth
private theorem case_10568 : ∃ p : ℕ, p < 10568 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10568 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10568 - 1 : ℕ) = 10567 by rfl, nth_n_10568]
  exact p_lg_12415977289
private theorem cnt_n_10569 : Nat.count Nat.Prime 111431 = 10568 := by
  have hr : countRange 111427 4 = 1 := by decide
  rw [show (111431 : ℕ) = 111427 + 4 by rfl, count_add_eq 111427 4 (by omega), cnt_n_10568, hr]
private theorem nth_n_10569 : Nat.nth Nat.Prime 10568 = 111431 := by
  have hq : Nat.Prime 111431 := (prime_iff_coprime_W337 111431 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10569] at hnth
private theorem case_10569 : ∃ p : ℕ, p < 10569 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10569 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10569 - 1 : ℕ) = 10568 by rfl, nth_n_10569]
  exact p_lg_12416883889
private theorem cnt_n_10570 : Nat.count Nat.Prime 111439 = 10569 := by
  have hr : countRange 111431 8 = 1 := by decide
  rw [show (111439 : ℕ) = 111431 + 8 by rfl, count_add_eq 111431 8 (by omega), cnt_n_10569, hr]
private theorem nth_n_10570 : Nat.nth Nat.Prime 10569 = 111439 := by
  have hq : Nat.Prime 111439 := (prime_iff_coprime_W337 111439 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10570] at hnth
private theorem case_10570 : ∃ p : ℕ, p < 10570 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10570 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10570 - 1 : ℕ) = 10569 by rfl, nth_n_10570]
  exact p_lg_12418655209
private theorem cnt_n_10571 : Nat.count Nat.Prime 111443 = 10570 := by
  have hr : countRange 111439 4 = 1 := by decide
  rw [show (111443 : ℕ) = 111439 + 4 by rfl, count_add_eq 111439 4 (by omega), cnt_n_10570, hr]
private theorem nth_n_10571 : Nat.nth Nat.Prime 10570 = 111443 := by
  have hq : Nat.Prime 111443 := (prime_iff_coprime_W337 111443 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10571] at hnth
private theorem case_10571 : ∃ p : ℕ, p < 10571 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10571 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10571 - 1 : ℕ) = 10570 by rfl, nth_n_10571]
  exact p_lg_12419542273
private theorem cnt_n_10572 : Nat.count Nat.Prime 111467 = 10571 := by
  have hr : countRange 111443 24 = 1 := by decide
  rw [show (111467 : ℕ) = 111443 + 24 by rfl, count_add_eq 111443 24 (by omega), cnt_n_10571, hr]
private theorem nth_n_10572 : Nat.nth Nat.Prime 10571 = 111467 := by
  have hq : Nat.Prime 111467 := (prime_iff_coprime_W337 111467 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10572] at hnth
private theorem case_10572 : ∃ p : ℕ, p < 10572 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10572 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10572 - 1 : ℕ) = 10571 by rfl, nth_n_10572]
  exact p_lg_12424892377
private theorem cnt_n_10573 : Nat.count Nat.Prime 111487 = 10572 := by
  have hr : countRange 111467 20 = 1 := by decide
  rw [show (111487 : ℕ) = 111467 + 20 by rfl, count_add_eq 111467 20 (by omega), cnt_n_10572, hr]
private theorem nth_n_10573 : Nat.nth Nat.Prime 10572 = 111487 := by
  have hq : Nat.Prime 111487 := (prime_iff_coprime_W337 111487 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10573] at hnth
private theorem case_10573 : ∃ p : ℕ, p < 10573 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10573 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10573 - 1 : ℕ) = 10572 by rfl, nth_n_10573]
  exact p_lg_12429352129
private theorem cnt_n_10574 : Nat.count Nat.Prime 111491 = 10573 := by
  have hr : countRange 111487 4 = 1 := by decide
  rw [show (111491 : ℕ) = 111487 + 4 by rfl, count_add_eq 111487 4 (by omega), cnt_n_10573, hr]
private theorem nth_n_10574 : Nat.nth Nat.Prime 10573 = 111491 := by
  have hq : Nat.Prime 111491 := (prime_iff_coprime_W337 111491 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10574] at hnth
private theorem case_10574 : ∃ p : ℕ, p < 10574 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10574 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10574 - 1 : ℕ) = 10573 by rfl, nth_n_10574]
  exact p_lg_12430246561
private theorem cnt_n_10575 : Nat.count Nat.Prime 111493 = 10574 := by
  have hr : countRange 111491 2 = 1 := by decide
  rw [show (111493 : ℕ) = 111491 + 2 by rfl, count_add_eq 111491 2 (by omega), cnt_n_10574, hr]
private theorem nth_n_10575 : Nat.nth Nat.Prime 10574 = 111493 := by
  have hq : Nat.Prime 111493 := (prime_iff_coprime_W337 111493 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10575] at hnth
private theorem case_10575 : ∃ p : ℕ, p < 10575 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10575 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10575 - 1 : ℕ) = 10574 by rfl, nth_n_10575]
  exact p_lg_12430693537
private theorem cnt_n_10576 : Nat.count Nat.Prime 111497 = 10575 := by
  have hr : countRange 111493 4 = 1 := by decide
  rw [show (111497 : ℕ) = 111493 + 4 by rfl, count_add_eq 111493 4 (by omega), cnt_n_10575, hr]
private theorem nth_n_10576 : Nat.nth Nat.Prime 10575 = 111497 := by
  have hq : Nat.Prime 111497 := (prime_iff_coprime_W337 111497 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10576] at hnth
private theorem case_10576 : ∃ p : ℕ, p < 10576 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10576 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10576 - 1 : ℕ) = 10575 by rfl, nth_n_10576]
  exact p_lg_12431582689
private theorem cnt_n_10577 : Nat.count Nat.Prime 111509 = 10576 := by
  have hr : countRange 111497 12 = 1 := by decide
  rw [show (111509 : ℕ) = 111497 + 12 by rfl, count_add_eq 111497 12 (by omega), cnt_n_10576, hr]
private theorem nth_n_10577 : Nat.nth Nat.Prime 10576 = 111509 := by
  have hq : Nat.Prime 111509 := (prime_iff_coprime_W337 111509 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10577] at hnth
private theorem case_10577 : ∃ p : ℕ, p < 10577 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10577 - 1) ^ 2 - 1) := by
  refine ⟨47, by omega, prime_p_47, ?_⟩
  rw [nth_p_47, show (10577 - 1 : ℕ) = 10576 by rfl, nth_n_10577]
  exact p_lg_12434301601
private theorem cnt_n_10578 : Nat.count Nat.Prime 111521 = 10577 := by
  have hr : countRange 111509 12 = 1 := by decide
  rw [show (111521 : ℕ) = 111509 + 12 by rfl, count_add_eq 111509 12 (by omega), cnt_n_10577, hr]
private theorem nth_n_10578 : Nat.nth Nat.Prime 10577 = 111521 := by
  have hq : Nat.Prime 111521 := (prime_iff_coprime_W337 111521 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10578] at hnth
private theorem case_10578 : ∃ p : ℕ, p < 10578 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10578 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10578 - 1 : ℕ) = 10577 by rfl, nth_n_10578]
  exact p_lg_12436934401
private theorem cnt_n_10579 : Nat.count Nat.Prime 111533 = 10578 := by
  have hr : countRange 111521 12 = 1 := by decide
  rw [show (111533 : ℕ) = 111521 + 12 by rfl, count_add_eq 111521 12 (by omega), cnt_n_10578, hr]
private theorem nth_n_10579 : Nat.nth Nat.Prime 10578 = 111533 := by
  have hq : Nat.Prime 111533 := (prime_iff_coprime_W337 111533 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10579] at hnth
private theorem case_10579 : ∃ p : ℕ, p < 10579 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10579 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10579 - 1 : ℕ) = 10578 by rfl, nth_n_10579]
  exact p_lg_12439610377
private theorem cnt_n_10580 : Nat.count Nat.Prime 111539 = 10579 := by
  have hr : countRange 111533 6 = 1 := by decide
  rw [show (111539 : ℕ) = 111533 + 6 by rfl, count_add_eq 111533 6 (by omega), cnt_n_10579, hr]
private theorem nth_n_10580 : Nat.nth Nat.Prime 10579 = 111539 := by
  have hq : Nat.Prime 111539 := (prime_iff_coprime_W337 111539 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10580] at hnth
private theorem case_10580 : ∃ p : ℕ, p < 10580 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10580 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10580 - 1 : ℕ) = 10579 by rfl, nth_n_10580]
  exact p_lg_12440948809
private theorem cnt_n_10581 : Nat.count Nat.Prime 111577 = 10580 := by
  have hr : countRange 111539 38 = 1 := by decide
  rw [show (111577 : ℕ) = 111539 + 38 by rfl, count_add_eq 111539 38 (by omega), cnt_n_10580, hr]
private theorem nth_n_10581 : Nat.nth Nat.Prime 10580 = 111577 := by
  have hq : Nat.Prime 111577 := (prime_iff_coprime_W337 111577 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10581] at hnth
private theorem case_10581 : ∃ p : ℕ, p < 10581 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10581 - 1) ^ 2 - 1) := by
  refine ⟨83, by omega, prime_p_83, ?_⟩
  rw [nth_p_83, show (10581 - 1 : ℕ) = 10580 by rfl, nth_n_10581]
  exact p_lg_12449612689
private theorem cnt_n_10582 : Nat.count Nat.Prime 111581 = 10581 := by
  have hr : countRange 111577 4 = 1 := by decide
  rw [show (111581 : ℕ) = 111577 + 4 by rfl, count_add_eq 111577 4 (by omega), cnt_n_10581, hr]
private theorem nth_n_10582 : Nat.nth Nat.Prime 10581 = 111581 := by
  have hq : Nat.Prime 111581 := (prime_iff_coprime_W337 111581 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10582] at hnth
private theorem case_10582 : ∃ p : ℕ, p < 10582 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10582 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10582 - 1 : ℕ) = 10581 by rfl, nth_n_10582]
  exact p_lg_12450331441
private theorem cnt_n_10583 : Nat.count Nat.Prime 111593 = 10582 := by
  have hr : countRange 111581 12 = 1 := by decide
  rw [show (111593 : ℕ) = 111581 + 12 by rfl, count_add_eq 111581 12 (by omega), cnt_n_10582, hr]
private theorem nth_n_10583 : Nat.nth Nat.Prime 10582 = 111593 := by
  have hq : Nat.Prime 111593 := (prime_iff_coprime_W337 111593 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10583] at hnth
private theorem case_10583 : ∃ p : ℕ, p < 10583 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10583 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10583 - 1 : ℕ) = 10582 by rfl, nth_n_10583]
  exact p_lg_12452998609
private theorem cnt_n_10584 : Nat.count Nat.Prime 111599 = 10583 := by
  have hr : countRange 111593 6 = 1 := by decide
  rw [show (111599 : ℕ) = 111593 + 6 by rfl, count_add_eq 111593 6 (by omega), cnt_n_10583, hr]
private theorem nth_n_10584 : Nat.nth Nat.Prime 10583 = 111599 := by
  have hq : Nat.Prime 111599 := (prime_iff_coprime_W337 111599 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10584] at hnth
private theorem case_10584 : ∃ p : ℕ, p < 10584 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10584 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10584 - 1 : ℕ) = 10583 by rfl, nth_n_10584]
  exact p_lg_12454337089
private theorem cnt_n_10585 : Nat.count Nat.Prime 111611 = 10584 := by
  have hr : countRange 111599 12 = 1 := by decide
  rw [show (111611 : ℕ) = 111599 + 12 by rfl, count_add_eq 111599 12 (by omega), cnt_n_10584, hr]
private theorem nth_n_10585 : Nat.nth Nat.Prime 10584 = 111611 := by
  have hq : Nat.Prime 111611 := (prime_iff_coprime_W337 111611 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10585] at hnth
private theorem case_10585 : ∃ p : ℕ, p < 10585 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10585 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10585 - 1 : ℕ) = 10584 by rfl, nth_n_10585]
  exact p_lg_12457016281
private theorem cnt_n_10586 : Nat.count Nat.Prime 111623 = 10585 := by
  have hr : countRange 111611 12 = 1 := by decide
  rw [show (111623 : ℕ) = 111611 + 12 by rfl, count_add_eq 111611 12 (by omega), cnt_n_10585, hr]
private theorem nth_n_10586 : Nat.nth Nat.Prime 10585 = 111623 := by
  have hq : Nat.Prime 111623 := (prime_iff_coprime_W337 111623 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10586] at hnth
private theorem case_10586 : ∃ p : ℕ, p < 10586 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10586 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10586 - 1 : ℕ) = 10585 by rfl, nth_n_10586]
  exact p_lg_12459695089
private theorem cnt_n_10587 : Nat.count Nat.Prime 111637 = 10586 := by
  have hr : countRange 111623 14 = 1 := by decide
  rw [show (111637 : ℕ) = 111623 + 14 by rfl, count_add_eq 111623 14 (by omega), cnt_n_10586, hr]
private theorem nth_n_10587 : Nat.nth Nat.Prime 10586 = 111637 := by
  have hq : Nat.Prime 111637 := (prime_iff_coprime_W337 111637 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10587] at hnth
private theorem case_10587 : ∃ p : ℕ, p < 10587 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10587 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10587 - 1 : ℕ) = 10586 by rfl, nth_n_10587]
  exact p_lg_12462820729
private theorem cnt_n_10588 : Nat.count Nat.Prime 111641 = 10587 := by
  have hr : countRange 111637 4 = 1 := by decide
  rw [show (111641 : ℕ) = 111637 + 4 by rfl, count_add_eq 111637 4 (by omega), cnt_n_10587, hr]
private theorem nth_n_10588 : Nat.nth Nat.Prime 10587 = 111641 := by
  have hq : Nat.Prime 111641 := (prime_iff_coprime_W337 111641 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10588] at hnth
private theorem case_10588 : ∃ p : ℕ, p < 10588 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10588 - 1) ^ 2 - 1) := by
  refine ⟨47, by omega, prime_p_47, ?_⟩
  rw [nth_p_47, show (10588 - 1 : ℕ) = 10587 by rfl, nth_n_10588]
  exact p_lg_12463757401
private theorem cnt_n_10589 : Nat.count Nat.Prime 111653 = 10588 := by
  have hr : countRange 111641 12 = 1 := by decide
  rw [show (111653 : ℕ) = 111641 + 12 by rfl, count_add_eq 111641 12 (by omega), cnt_n_10588, hr]
private theorem nth_n_10589 : Nat.nth Nat.Prime 10588 = 111653 := by
  have hq : Nat.Prime 111653 := (prime_iff_coprime_W337 111653 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10589] at hnth
private theorem case_10589 : ∃ p : ℕ, p < 10589 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10589 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10589 - 1 : ℕ) = 10588 by rfl, nth_n_10589]
  exact p_lg_12466417057
private theorem cnt_n_10590 : Nat.count Nat.Prime 111659 = 10589 := by
  have hr : countRange 111653 6 = 1 := by decide
  rw [show (111659 : ℕ) = 111653 + 6 by rfl, count_add_eq 111653 6 (by omega), cnt_n_10589, hr]
private theorem nth_n_10590 : Nat.nth Nat.Prime 10589 = 111659 := by
  have hq : Nat.Prime 111659 := (prime_iff_coprime_W337 111659 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10590] at hnth
private theorem case_10590 : ∃ p : ℕ, p < 10590 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10590 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10590 - 1 : ℕ) = 10589 by rfl, nth_n_10590]
  exact p_lg_12467764321
private theorem cnt_n_10591 : Nat.count Nat.Prime 111667 = 10590 := by
  have hr : countRange 111659 8 = 1 := by decide
  rw [show (111667 : ℕ) = 111659 + 8 by rfl, count_add_eq 111659 8 (by omega), cnt_n_10590, hr]
private theorem nth_n_10591 : Nat.nth Nat.Prime 10590 = 111667 := by
  have hq : Nat.Prime 111667 := (prime_iff_coprime_W337 111667 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10591] at hnth
private theorem case_10591 : ∃ p : ℕ, p < 10591 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10591 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10591 - 1 : ℕ) = 10590 by rfl, nth_n_10591]
  exact p_lg_12469518913
private theorem cnt_n_10592 : Nat.count Nat.Prime 111697 = 10591 := by
  have hr : countRange 111667 30 = 1 := by decide
  rw [show (111697 : ℕ) = 111667 + 30 by rfl, count_add_eq 111667 30 (by omega), cnt_n_10591, hr]
private theorem nth_n_10592 : Nat.nth Nat.Prime 10591 = 111697 := by
  have hq : Nat.Prime 111697 := (prime_iff_coprime_W337 111697 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10592] at hnth
private theorem case_10592 : ∃ p : ℕ, p < 10592 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10592 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10592 - 1 : ℕ) = 10591 by rfl, nth_n_10592]
  exact p_lg_12476296537
private theorem cnt_n_10593 : Nat.count Nat.Prime 111721 = 10592 := by
  have hr : countRange 111697 24 = 1 := by decide
  rw [show (111721 : ℕ) = 111697 + 24 by rfl, count_add_eq 111697 24 (by omega), cnt_n_10592, hr]
private theorem nth_n_10593 : Nat.nth Nat.Prime 10592 = 111721 := by
  have hq : Nat.Prime 111721 := (prime_iff_coprime_W337 111721 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10593] at hnth
private theorem case_10593 : ∃ p : ℕ, p < 10593 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10593 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10593 - 1 : ℕ) = 10592 by rfl, nth_n_10593]
  exact p_lg_12481582129
private theorem cnt_n_10594 : Nat.count Nat.Prime 111731 = 10593 := by
  have hr : countRange 111721 10 = 1 := by decide
  rw [show (111731 : ℕ) = 111721 + 10 by rfl, count_add_eq 111721 10 (by omega), cnt_n_10593, hr]
private theorem nth_n_10594 : Nat.nth Nat.Prime 10593 = 111731 := by
  have hq : Nat.Prime 111731 := (prime_iff_coprime_W337 111731 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10594] at hnth
private theorem case_10594 : ∃ p : ℕ, p < 10594 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10594 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10594 - 1 : ℕ) = 10593 by rfl, nth_n_10594]
  exact p_lg_12483816481
private theorem cnt_n_10595 : Nat.count Nat.Prime 111733 = 10594 := by
  have hr : countRange 111731 2 = 1 := by decide
  rw [show (111733 : ℕ) = 111731 + 2 by rfl, count_add_eq 111731 2 (by omega), cnt_n_10594, hr]
private theorem nth_n_10595 : Nat.nth Nat.Prime 10594 = 111733 := by
  have hq : Nat.Prime 111733 := (prime_iff_coprime_W337 111733 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10595] at hnth
private theorem case_10595 : ∃ p : ℕ, p < 10595 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10595 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10595 - 1 : ℕ) = 10594 by rfl, nth_n_10595]
  exact p_lg_12484263409
private theorem cnt_n_10596 : Nat.count Nat.Prime 111751 = 10595 := by
  have hr : countRange 111733 18 = 1 := by decide
  rw [show (111751 : ℕ) = 111733 + 18 by rfl, count_add_eq 111733 18 (by omega), cnt_n_10595, hr]
private theorem nth_n_10596 : Nat.nth Nat.Prime 10595 = 111751 := by
  have hq : Nat.Prime 111751 := (prime_iff_coprime_W337 111751 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10596] at hnth
private theorem case_10596 : ∃ p : ℕ, p < 10596 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10596 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10596 - 1 : ℕ) = 10595 by rfl, nth_n_10596]
  exact p_lg_12488286289
private theorem cnt_n_10597 : Nat.count Nat.Prime 111767 = 10596 := by
  have hr : countRange 111751 16 = 1 := by decide
  rw [show (111767 : ℕ) = 111751 + 16 by rfl, count_add_eq 111751 16 (by omega), cnt_n_10596, hr]
private theorem nth_n_10597 : Nat.nth Nat.Prime 10596 = 111767 := by
  have hq : Nat.Prime 111767 := (prime_iff_coprime_W337 111767 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10597] at hnth
private theorem case_10597 : ∃ p : ℕ, p < 10597 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10597 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10597 - 1 : ℕ) = 10596 by rfl, nth_n_10597]
  exact p_lg_12491865769
private theorem cnt_n_10598 : Nat.count Nat.Prime 111773 = 10597 := by
  have hr : countRange 111767 6 = 1 := by decide
  rw [show (111773 : ℕ) = 111767 + 6 by rfl, count_add_eq 111767 6 (by omega), cnt_n_10597, hr]
private theorem nth_n_10598 : Nat.nth Nat.Prime 10597 = 111773 := by
  have hq : Nat.Prime 111773 := (prime_iff_coprime_W337 111773 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10598] at hnth
private theorem case_10598 : ∃ p : ℕ, p < 10598 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10598 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10598 - 1 : ℕ) = 10597 by rfl, nth_n_10598]
  exact p_lg_12493215409
private theorem cnt_n_10599 : Nat.count Nat.Prime 111779 = 10598 := by
  have hr : countRange 111773 6 = 1 := by decide
  rw [show (111779 : ℕ) = 111773 + 6 by rfl, count_add_eq 111773 6 (by omega), cnt_n_10598, hr]
private theorem nth_n_10599 : Nat.nth Nat.Prime 10598 = 111779 := by
  have hq : Nat.Prime 111779 := (prime_iff_coprime_W337 111779 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10599] at hnth
private theorem case_10599 : ∃ p : ℕ, p < 10599 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10599 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10599 - 1 : ℕ) = 10598 by rfl, nth_n_10599]
  exact p_lg_12494556721
private theorem cnt_n_10600 : Nat.count Nat.Prime 111781 = 10599 := by
  have hr : countRange 111779 2 = 1 := by decide
  rw [show (111781 : ℕ) = 111779 + 2 by rfl, count_add_eq 111779 2 (by omega), cnt_n_10599, hr]
private theorem nth_n_10600 : Nat.nth Nat.Prime 10599 = 111781 := by
  have hq : Nat.Prime 111781 := (prime_iff_coprime_W337 111781 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10600] at hnth
private theorem case_10600 : ∃ p : ℕ, p < 10600 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10600 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10600 - 1 : ℕ) = 10599 by rfl, nth_n_10600]
  exact p_lg_12494992921
private theorem cnt_n_10601 : Nat.count Nat.Prime 111791 = 10600 := by
  have hr : countRange 111781 10 = 1 := by decide
  rw [show (111791 : ℕ) = 111781 + 10 by rfl, count_add_eq 111781 10 (by omega), cnt_n_10600, hr]
private theorem nth_n_10601 : Nat.nth Nat.Prime 10600 = 111791 := by
  have hq : Nat.Prime 111791 := (prime_iff_coprime_W337 111791 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10601] at hnth
private theorem case_10601 : ∃ p : ℕ, p < 10601 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10601 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10601 - 1 : ℕ) = 10600 by rfl, nth_n_10601]
  exact p_lg_12497227801
private theorem cnt_n_10602 : Nat.count Nat.Prime 111799 = 10601 := by
  have hr : countRange 111791 8 = 1 := by decide
  rw [show (111799 : ℕ) = 111791 + 8 by rfl, count_add_eq 111791 8 (by omega), cnt_n_10601, hr]
private theorem nth_n_10602 : Nat.nth Nat.Prime 10601 = 111799 := by
  have hq : Nat.Prime 111799 := (prime_iff_coprime_W337 111799 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10602] at hnth
private theorem case_10602 : ∃ p : ℕ, p < 10602 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10602 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10602 - 1 : ℕ) = 10601 by rfl, nth_n_10602]
  exact p_lg_12499016689
private theorem cnt_n_10603 : Nat.count Nat.Prime 111821 = 10602 := by
  have hr : countRange 111799 22 = 1 := by decide
  rw [show (111821 : ℕ) = 111799 + 22 by rfl, count_add_eq 111799 22 (by omega), cnt_n_10602, hr]
private theorem nth_n_10603 : Nat.nth Nat.Prime 10602 = 111821 := by
  have hq : Nat.Prime 111821 := (prime_iff_coprime_W337 111821 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10603] at hnth
private theorem case_10603 : ∃ p : ℕ, p < 10603 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10603 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10603 - 1 : ℕ) = 10602 by rfl, nth_n_10603]
  exact p_lg_12503936329
private theorem cnt_n_10604 : Nat.count Nat.Prime 111827 = 10603 := by
  have hr : countRange 111821 6 = 1 := by decide
  rw [show (111827 : ℕ) = 111821 + 6 by rfl, count_add_eq 111821 6 (by omega), cnt_n_10603, hr]
private theorem nth_n_10604 : Nat.nth Nat.Prime 10603 = 111827 := by
  have hq : Nat.Prime 111827 := (prime_iff_coprime_W337 111827 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10604] at hnth
private theorem case_10604 : ∃ p : ℕ, p < 10604 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10604 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10604 - 1 : ℕ) = 10603 by rfl, nth_n_10604]
  exact p_lg_12505281409
private theorem cnt_n_10605 : Nat.count Nat.Prime 111829 = 10604 := by
  have hr : countRange 111827 2 = 1 := by decide
  rw [show (111829 : ℕ) = 111827 + 2 by rfl, count_add_eq 111827 2 (by omega), cnt_n_10604, hr]
private theorem nth_n_10605 : Nat.nth Nat.Prime 10604 = 111829 := by
  have hq : Nat.Prime 111829 := (prime_iff_coprime_W337 111829 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10605] at hnth
private theorem case_10605 : ∃ p : ℕ, p < 10605 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10605 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10605 - 1 : ℕ) = 10604 by rfl, nth_n_10605]
  exact p_lg_12505726921
private theorem cnt_n_10606 : Nat.count Nat.Prime 111833 = 10605 := by
  have hr : countRange 111829 4 = 1 := by decide
  rw [show (111833 : ℕ) = 111829 + 4 by rfl, count_add_eq 111829 4 (by omega), cnt_n_10605, hr]
private theorem nth_n_10606 : Nat.nth Nat.Prime 10605 = 111833 := by
  have hq : Nat.Prime 111833 := (prime_iff_coprime_W337 111833 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10606] at hnth
private theorem case_10606 : ∃ p : ℕ, p < 10606 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10606 - 1) ^ 2 - 1) := by
  refine ⟨61, by omega, prime_p_61, ?_⟩
  rw [nth_p_61, show (10606 - 1 : ℕ) = 10605 by rfl, nth_n_10606]
  exact p_lg_12506699977
private theorem cnt_n_10607 : Nat.count Nat.Prime 111847 = 10606 := by
  have hr : countRange 111833 14 = 1 := by decide
  rw [show (111847 : ℕ) = 111833 + 14 by rfl, count_add_eq 111833 14 (by omega), cnt_n_10606, hr]
private theorem nth_n_10607 : Nat.nth Nat.Prime 10606 = 111847 := by
  have hq : Nat.Prime 111847 := (prime_iff_coprime_W337 111847 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10607] at hnth
private theorem case_10607 : ∃ p : ℕ, p < 10607 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10607 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10607 - 1 : ℕ) = 10606 by rfl, nth_n_10607]
  exact p_lg_12509751433
private theorem cnt_n_10608 : Nat.count Nat.Prime 111857 = 10607 := by
  have hr : countRange 111847 10 = 1 := by decide
  rw [show (111857 : ℕ) = 111847 + 10 by rfl, count_add_eq 111847 10 (by omega), cnt_n_10607, hr]
private theorem nth_n_10608 : Nat.nth Nat.Prime 10607 = 111857 := by
  have hq : Nat.Prime 111857 := (prime_iff_coprime_W337 111857 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10608] at hnth
private theorem case_10608 : ∃ p : ℕ, p < 10608 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10608 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10608 - 1 : ℕ) = 10607 by rfl, nth_n_10608]
  exact p_lg_12511992937
private theorem cnt_n_10609 : Nat.count Nat.Prime 111863 = 10608 := by
  have hr : countRange 111857 6 = 1 := by decide
  rw [show (111863 : ℕ) = 111857 + 6 by rfl, count_add_eq 111857 6 (by omega), cnt_n_10608, hr]
private theorem nth_n_10609 : Nat.nth Nat.Prime 10608 = 111863 := by
  have hq : Nat.Prime 111863 := (prime_iff_coprime_W337 111863 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10609] at hnth
private theorem case_10609 : ∃ p : ℕ, p < 10609 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10609 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10609 - 1 : ℕ) = 10608 by rfl, nth_n_10609]
  exact p_lg_12513335257
private theorem cnt_n_10610 : Nat.count Nat.Prime 111869 = 10609 := by
  have hr : countRange 111863 6 = 1 := by decide
  rw [show (111869 : ℕ) = 111863 + 6 by rfl, count_add_eq 111863 6 (by omega), cnt_n_10609, hr]
private theorem nth_n_10610 : Nat.nth Nat.Prime 10609 = 111869 := by
  have hq : Nat.Prime 111869 := (prime_iff_coprime_W337 111869 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10610] at hnth
private theorem case_10610 : ∃ p : ℕ, p < 10610 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10610 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10610 - 1 : ℕ) = 10609 by rfl, nth_n_10610]
  exact p_lg_12514674841
private theorem cnt_n_10611 : Nat.count Nat.Prime 111871 = 10610 := by
  have hr : countRange 111869 2 = 1 := by decide
  rw [show (111871 : ℕ) = 111869 + 2 by rfl, count_add_eq 111869 2 (by omega), cnt_n_10610, hr]
private theorem nth_n_10611 : Nat.nth Nat.Prime 10610 = 111871 := by
  have hq : Nat.Prime 111871 := (prime_iff_coprime_W337 111871 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10611] at hnth
private theorem case_10611 : ∃ p : ℕ, p < 10611 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10611 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10611 - 1 : ℕ) = 10610 by rfl, nth_n_10611]
  exact p_lg_12515136769
private theorem cnt_n_10612 : Nat.count Nat.Prime 111893 = 10611 := by
  have hr : countRange 111871 22 = 1 := by decide
  rw [show (111893 : ℕ) = 111871 + 22 by rfl, count_add_eq 111871 22 (by omega), cnt_n_10611, hr]
private theorem nth_n_10612 : Nat.nth Nat.Prime 10611 = 111893 := by
  have hq : Nat.Prime 111893 := (prime_iff_coprime_W337 111893 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10612] at hnth
private theorem case_10612 : ∃ p : ℕ, p < 10612 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10612 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10612 - 1 : ℕ) = 10611 by rfl, nth_n_10612]
  exact p_lg_12520045129
private theorem cnt_n_10613 : Nat.count Nat.Prime 111913 = 10612 := by
  have hr : countRange 111893 20 = 1 := by decide
  rw [show (111913 : ℕ) = 111893 + 20 by rfl, count_add_eq 111893 20 (by omega), cnt_n_10612, hr]
private theorem nth_n_10613 : Nat.nth Nat.Prime 10612 = 111913 := by
  have hq : Nat.Prime 111913 := (prime_iff_coprime_W337 111913 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10613] at hnth
private theorem case_10613 : ∃ p : ℕ, p < 10613 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10613 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10613 - 1 : ℕ) = 10612 by rfl, nth_n_10613]
  exact p_lg_12524519593
private theorem cnt_n_10614 : Nat.count Nat.Prime 111919 = 10613 := by
  have hr : countRange 111913 6 = 1 := by decide
  rw [show (111919 : ℕ) = 111913 + 6 by rfl, count_add_eq 111913 6 (by omega), cnt_n_10613, hr]
private theorem nth_n_10614 : Nat.nth Nat.Prime 10613 = 111919 := by
  have hq : Nat.Prime 111919 := (prime_iff_coprime_W337 111919 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10614] at hnth
private theorem case_10614 : ∃ p : ℕ, p < 10614 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10614 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10614 - 1 : ℕ) = 10613 by rfl, nth_n_10614]
  exact p_lg_12525862681
private theorem cnt_n_10615 : Nat.count Nat.Prime 111949 = 10614 := by
  have hr : countRange 111919 30 = 1 := by decide
  rw [show (111949 : ℕ) = 111919 + 30 by rfl, count_add_eq 111919 30 (by omega), cnt_n_10614, hr]
private theorem nth_n_10615 : Nat.nth Nat.Prime 10614 = 111949 := by
  have hq : Nat.Prime 111949 := (prime_iff_coprime_W337 111949 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10615] at hnth
private theorem case_10615 : ∃ p : ℕ, p < 10615 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10615 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10615 - 1 : ℕ) = 10614 by rfl, nth_n_10615]
  exact p_lg_12532590481
private theorem cnt_n_10616 : Nat.count Nat.Prime 111953 = 10615 := by
  have hr : countRange 111949 4 = 1 := by decide
  rw [show (111953 : ℕ) = 111949 + 4 by rfl, count_add_eq 111949 4 (by omega), cnt_n_10615, hr]
private theorem nth_n_10616 : Nat.nth Nat.Prime 10615 = 111953 := by
  have hq : Nat.Prime 111953 := (prime_iff_coprime_W337 111953 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10616] at hnth
private theorem case_10616 : ∃ p : ℕ, p < 10616 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10616 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10616 - 1 : ℕ) = 10615 by rfl, nth_n_10616]
  exact p_lg_12533486089
private theorem cnt_n_10617 : Nat.count Nat.Prime 111959 = 10616 := by
  have hr : countRange 111953 6 = 1 := by decide
  rw [show (111959 : ℕ) = 111953 + 6 by rfl, count_add_eq 111953 6 (by omega), cnt_n_10616, hr]
private theorem nth_n_10617 : Nat.nth Nat.Prime 10616 = 111959 := by
  have hq : Nat.Prime 111959 := (prime_iff_coprime_W337 111959 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10617] at hnth
private theorem case_10617 : ∃ p : ℕ, p < 10617 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10617 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10617 - 1 : ℕ) = 10616 by rfl, nth_n_10617]
  exact p_lg_12534822169
private theorem cnt_n_10618 : Nat.count Nat.Prime 111973 = 10617 := by
  have hr : countRange 111959 14 = 1 := by decide
  rw [show (111973 : ℕ) = 111959 + 14 by rfl, count_add_eq 111959 14 (by omega), cnt_n_10617, hr]
private theorem nth_n_10618 : Nat.nth Nat.Prime 10617 = 111973 := by
  have hq : Nat.Prime 111973 := (prime_iff_coprime_W337 111973 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10618] at hnth
private theorem case_10618 : ∃ p : ℕ, p < 10618 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10618 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10618 - 1 : ℕ) = 10617 by rfl, nth_n_10618]
  exact p_lg_12537952849
private theorem cnt_n_10619 : Nat.count Nat.Prime 111977 = 10618 := by
  have hr : countRange 111973 4 = 1 := by decide
  rw [show (111977 : ℕ) = 111973 + 4 by rfl, count_add_eq 111973 4 (by omega), cnt_n_10618, hr]
private theorem nth_n_10619 : Nat.nth Nat.Prime 10618 = 111977 := by
  have hq : Nat.Prime 111977 := (prime_iff_coprime_W337 111977 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10619] at hnth
private theorem case_10619 : ∃ p : ℕ, p < 10619 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10619 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10619 - 1 : ℕ) = 10618 by rfl, nth_n_10619]
  exact p_lg_12538849489
private theorem cnt_n_10620 : Nat.count Nat.Prime 111997 = 10619 := by
  have hr : countRange 111977 20 = 1 := by decide
  rw [show (111997 : ℕ) = 111977 + 20 by rfl, count_add_eq 111977 20 (by omega), cnt_n_10619, hr]
private theorem nth_n_10620 : Nat.nth Nat.Prime 10619 = 111997 := by
  have hq : Nat.Prime 111997 := (prime_iff_coprime_W337 111997 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10620] at hnth
private theorem case_10620 : ∃ p : ℕ, p < 10620 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10620 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10620 - 1 : ℕ) = 10619 by rfl, nth_n_10620]
  exact p_lg_12543328033
private theorem cnt_n_10621 : Nat.count Nat.Prime 112019 = 10620 := by
  have hr : countRange 111997 22 = 1 := by decide
  rw [show (112019 : ℕ) = 111997 + 22 by rfl, count_add_eq 111997 22 (by omega), cnt_n_10620, hr]
private theorem nth_n_10621 : Nat.nth Nat.Prime 10620 = 112019 := by
  have hq : Nat.Prime 112019 := (prime_iff_coprime_W337 112019 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10621] at hnth
private theorem case_10621 : ∃ p : ℕ, p < 10621 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10621 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10621 - 1 : ℕ) = 10620 by rfl, nth_n_10621]
  exact p_lg_12548256649
private theorem cnt_n_10622 : Nat.count Nat.Prime 112031 = 10621 := by
  have hr : countRange 112019 12 = 1 := by decide
  rw [show (112031 : ℕ) = 112019 + 12 by rfl, count_add_eq 112019 12 (by omega), cnt_n_10621, hr]
private theorem nth_n_10622 : Nat.nth Nat.Prime 10621 = 112031 := by
  have hq : Nat.Prime 112031 := (prime_iff_coprime_W337 112031 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10622] at hnth
private theorem case_10622 : ∃ p : ℕ, p < 10622 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10622 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10622 - 1 : ℕ) = 10621 by rfl, nth_n_10622]
  exact p_lg_12550945081
private theorem cnt_n_10623 : Nat.count Nat.Prime 112061 = 10622 := by
  have hr : countRange 112031 30 = 1 := by decide
  rw [show (112061 : ℕ) = 112031 + 30 by rfl, count_add_eq 112031 30 (by omega), cnt_n_10622, hr]
private theorem nth_n_10623 : Nat.nth Nat.Prime 10622 = 112061 := by
  have hq : Nat.Prime 112061 := (prime_iff_coprime_W337 112061 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10623] at hnth
private theorem case_10623 : ∃ p : ℕ, p < 10623 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10623 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10623 - 1 : ℕ) = 10622 by rfl, nth_n_10623]
  exact p_lg_12557668009
private theorem cnt_n_10624 : Nat.count Nat.Prime 112067 = 10623 := by
  have hr : countRange 112061 6 = 1 := by decide
  rw [show (112067 : ℕ) = 112061 + 6 by rfl, count_add_eq 112061 6 (by omega), cnt_n_10623, hr]
private theorem nth_n_10624 : Nat.nth Nat.Prime 10623 = 112067 := by
  have hq : Nat.Prime 112067 := (prime_iff_coprime_W337 112067 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10624] at hnth
private theorem case_10624 : ∃ p : ℕ, p < 10624 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10624 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10624 - 1 : ℕ) = 10623 by rfl, nth_n_10624]
  exact p_lg_12559019377
private theorem cnt_n_10625 : Nat.count Nat.Prime 112069 = 10624 := by
  have hr : countRange 112067 2 = 1 := by decide
  rw [show (112069 : ℕ) = 112067 + 2 by rfl, count_add_eq 112067 2 (by omega), cnt_n_10624, hr]
private theorem nth_n_10625 : Nat.nth Nat.Prime 10624 = 112069 := by
  have hq : Nat.Prime 112069 := (prime_iff_coprime_W337 112069 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10625] at hnth
private theorem case_10625 : ∃ p : ℕ, p < 10625 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10625 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10625 - 1 : ℕ) = 10624 by rfl, nth_n_10625]
  exact p_lg_12559465249
private theorem cnt_n_10626 : Nat.count Nat.Prime 112087 = 10625 := by
  have hr : countRange 112069 18 = 1 := by decide
  rw [show (112087 : ℕ) = 112069 + 18 by rfl, count_add_eq 112069 18 (by omega), cnt_n_10625, hr]
private theorem nth_n_10626 : Nat.nth Nat.Prime 10625 = 112087 := by
  have hq : Nat.Prime 112087 := (prime_iff_coprime_W337 112087 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10626] at hnth
private theorem case_10626 : ∃ p : ℕ, p < 10626 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10626 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10626 - 1 : ℕ) = 10625 by rfl, nth_n_10626]
  exact p_lg_12563507449
private theorem cnt_n_10627 : Nat.count Nat.Prime 112097 = 10626 := by
  have hr : countRange 112087 10 = 1 := by decide
  rw [show (112097 : ℕ) = 112087 + 10 by rfl, count_add_eq 112087 10 (by omega), cnt_n_10626, hr]
private theorem nth_n_10627 : Nat.nth Nat.Prime 10626 = 112097 := by
  have hq : Nat.Prime 112097 := (prime_iff_coprime_W337 112097 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10627] at hnth
private theorem case_10627 : ∃ p : ℕ, p < 10627 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10627 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10627 - 1 : ℕ) = 10626 by rfl, nth_n_10627]
  exact p_lg_12565753537
private theorem cnt_n_10628 : Nat.count Nat.Prime 112103 = 10627 := by
  have hr : countRange 112097 6 = 1 := by decide
  rw [show (112103 : ℕ) = 112097 + 6 by rfl, count_add_eq 112097 6 (by omega), cnt_n_10627, hr]
private theorem nth_n_10628 : Nat.nth Nat.Prime 10627 = 112103 := by
  have hq : Nat.Prime 112103 := (prime_iff_coprime_W337 112103 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10628] at hnth
private theorem case_10628 : ∃ p : ℕ, p < 10628 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10628 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10628 - 1 : ℕ) = 10627 by rfl, nth_n_10628]
  exact p_lg_12567086089
private theorem cnt_n_10629 : Nat.count Nat.Prime 112111 = 10628 := by
  have hr : countRange 112103 8 = 1 := by decide
  rw [show (112111 : ℕ) = 112103 + 8 by rfl, count_add_eq 112103 8 (by omega), cnt_n_10628, hr]
private theorem nth_n_10629 : Nat.nth Nat.Prime 10628 = 112111 := by
  have hq : Nat.Prime 112111 := (prime_iff_coprime_W337 112111 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10629] at hnth
private theorem case_10629 : ∃ p : ℕ, p < 10629 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10629 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10629 - 1 : ℕ) = 10628 by rfl, nth_n_10629]
  exact p_lg_12568877281
private theorem cnt_n_10630 : Nat.count Nat.Prime 112121 = 10629 := by
  have hr : countRange 112111 10 = 1 := by decide
  rw [show (112121 : ℕ) = 112111 + 10 by rfl, count_add_eq 112111 10 (by omega), cnt_n_10629, hr]
private theorem nth_n_10630 : Nat.nth Nat.Prime 10629 = 112121 := by
  have hq : Nat.Prime 112121 := (prime_iff_coprime_W337 112121 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10630] at hnth
private theorem case_10630 : ∃ p : ℕ, p < 10630 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10630 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10630 - 1 : ℕ) = 10629 by rfl, nth_n_10630]
  exact p_lg_12571118761
private theorem cnt_n_10631 : Nat.count Nat.Prime 112129 = 10630 := by
  have hr : countRange 112121 8 = 1 := by decide
  rw [show (112129 : ℕ) = 112121 + 8 by rfl, count_add_eq 112121 8 (by omega), cnt_n_10630, hr]
private theorem nth_n_10631 : Nat.nth Nat.Prime 10630 = 112129 := by
  have hq : Nat.Prime 112129 := (prime_iff_coprime_W337 112129 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10631] at hnth
private theorem case_10631 : ∃ p : ℕ, p < 10631 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10631 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10631 - 1 : ℕ) = 10630 by rfl, nth_n_10631]
  exact p_lg_12572924521
private theorem cnt_n_10632 : Nat.count Nat.Prime 112139 = 10631 := by
  have hr : countRange 112129 10 = 1 := by decide
  rw [show (112139 : ℕ) = 112129 + 10 by rfl, count_add_eq 112129 10 (by omega), cnt_n_10631, hr]
private theorem nth_n_10632 : Nat.nth Nat.Prime 10631 = 112139 := by
  have hq : Nat.Prime 112139 := (prime_iff_coprime_W337 112139 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10632] at hnth
private theorem case_10632 : ∃ p : ℕ, p < 10632 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10632 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10632 - 1 : ℕ) = 10631 by rfl, nth_n_10632]
  exact p_lg_12575155441
private theorem cnt_n_10633 : Nat.count Nat.Prime 112153 = 10632 := by
  have hr : countRange 112139 14 = 1 := by decide
  rw [show (112153 : ℕ) = 112139 + 14 by rfl, count_add_eq 112139 14 (by omega), cnt_n_10632, hr]
private theorem nth_n_10633 : Nat.nth Nat.Prime 10632 = 112153 := by
  have hq : Nat.Prime 112153 := (prime_iff_coprime_W337 112153 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10633] at hnth
private theorem case_10633 : ∃ p : ℕ, p < 10633 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10633 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10633 - 1 : ℕ) = 10632 by rfl, nth_n_10633]
  exact p_lg_12578307289
private theorem cnt_n_10634 : Nat.count Nat.Prime 112163 = 10633 := by
  have hr : countRange 112153 10 = 1 := by decide
  rw [show (112163 : ℕ) = 112153 + 10 by rfl, count_add_eq 112153 10 (by omega), cnt_n_10633, hr]
private theorem nth_n_10634 : Nat.nth Nat.Prime 10633 = 112163 := by
  have hq : Nat.Prime 112163 := (prime_iff_coprime_W337 112163 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10634] at hnth
private theorem case_10634 : ∃ p : ℕ, p < 10634 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10634 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10634 - 1 : ℕ) = 10633 by rfl, nth_n_10634]
  exact p_lg_12580570609
private theorem cnt_n_10635 : Nat.count Nat.Prime 112181 = 10634 := by
  have hr : countRange 112163 18 = 1 := by decide
  rw [show (112181 : ℕ) = 112163 + 18 by rfl, count_add_eq 112163 18 (by omega), cnt_n_10634, hr]
private theorem nth_n_10635 : Nat.nth Nat.Prime 10634 = 112181 := by
  have hq : Nat.Prime 112181 := (prime_iff_coprime_W337 112181 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10635] at hnth
private theorem case_10635 : ∃ p : ℕ, p < 10635 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10635 - 1) ^ 2 - 1) := by
  refine ⟨53, by omega, prime_p_53, ?_⟩
  rw [nth_p_53, show (10635 - 1 : ℕ) = 10634 by rfl, nth_n_10635]
  exact p_lg_12584634841
private theorem cnt_n_10636 : Nat.count Nat.Prime 112199 = 10635 := by
  have hr : countRange 112181 18 = 1 := by decide
  rw [show (112199 : ℕ) = 112181 + 18 by rfl, count_add_eq 112181 18 (by omega), cnt_n_10635, hr]
private theorem nth_n_10636 : Nat.nth Nat.Prime 10635 = 112199 := by
  have hq : Nat.Prime 112199 := (prime_iff_coprime_W337 112199 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10636] at hnth
private theorem case_10636 : ∃ p : ℕ, p < 10636 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10636 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10636 - 1 : ℕ) = 10635 by rfl, nth_n_10636]
  exact p_lg_12588616561
private theorem cnt_n_10637 : Nat.count Nat.Prime 112207 = 10636 := by
  have hr : countRange 112199 8 = 1 := by decide
  rw [show (112207 : ℕ) = 112199 + 8 by rfl, count_add_eq 112199 8 (by omega), cnt_n_10636, hr]
private theorem nth_n_10637 : Nat.nth Nat.Prime 10636 = 112207 := by
  have hq : Nat.Prime 112207 := (prime_iff_coprime_W337 112207 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10637] at hnth
private theorem case_10637 : ∃ p : ℕ, p < 10637 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10637 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10637 - 1 : ℕ) = 10636 by rfl, nth_n_10637]
  exact p_lg_12590411809
private theorem cnt_n_10638 : Nat.count Nat.Prime 112213 = 10637 := by
  have hr : countRange 112207 6 = 1 := by decide
  rw [show (112213 : ℕ) = 112207 + 6 by rfl, count_add_eq 112207 6 (by omega), cnt_n_10637, hr]
private theorem nth_n_10638 : Nat.nth Nat.Prime 10637 = 112213 := by
  have hq : Nat.Prime 112213 := (prime_iff_coprime_W337 112213 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10638] at hnth
private theorem case_10638 : ∃ p : ℕ, p < 10638 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10638 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10638 - 1 : ℕ) = 10637 by rfl, nth_n_10638]
  exact p_lg_12591757393
private theorem cnt_n_10639 : Nat.count Nat.Prime 112223 = 10638 := by
  have hr : countRange 112213 10 = 1 := by decide
  rw [show (112223 : ℕ) = 112213 + 10 by rfl, count_add_eq 112213 10 (by omega), cnt_n_10638, hr]
private theorem nth_n_10639 : Nat.nth Nat.Prime 10638 = 112223 := by
  have hq : Nat.Prime 112223 := (prime_iff_coprime_W337 112223 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10639] at hnth
private theorem case_10639 : ∃ p : ℕ, p < 10639 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10639 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10639 - 1 : ℕ) = 10638 by rfl, nth_n_10639]
  exact p_lg_12594008617
private theorem cnt_n_10640 : Nat.count Nat.Prime 112237 = 10639 := by
  have hr : countRange 112223 14 = 1 := by decide
  rw [show (112237 : ℕ) = 112223 + 14 by rfl, count_add_eq 112223 14 (by omega), cnt_n_10639, hr]
private theorem nth_n_10640 : Nat.nth Nat.Prime 10639 = 112237 := by
  have hq : Nat.Prime 112237 := (prime_iff_coprime_W337 112237 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10640] at hnth
private theorem case_10640 : ∃ p : ℕ, p < 10640 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10640 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10640 - 1 : ℕ) = 10639 by rfl, nth_n_10640]
  exact p_lg_12597145849
private theorem cnt_n_10641 : Nat.count Nat.Prime 112241 = 10640 := by
  have hr : countRange 112237 4 = 1 := by decide
  rw [show (112241 : ℕ) = 112237 + 4 by rfl, count_add_eq 112237 4 (by omega), cnt_n_10640, hr]
private theorem nth_n_10641 : Nat.nth Nat.Prime 10640 = 112241 := by
  have hq : Nat.Prime 112241 := (prime_iff_coprime_W337 112241 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10641] at hnth
private theorem case_10641 : ∃ p : ℕ, p < 10641 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10641 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10641 - 1 : ℕ) = 10640 by rfl, nth_n_10641]
  exact p_lg_12598045561
private theorem cnt_n_10642 : Nat.count Nat.Prime 112247 = 10641 := by
  have hr : countRange 112241 6 = 1 := by decide
  rw [show (112247 : ℕ) = 112241 + 6 by rfl, count_add_eq 112241 6 (by omega), cnt_n_10641, hr]
private theorem nth_n_10642 : Nat.nth Nat.Prime 10641 = 112247 := by
  have hq : Nat.Prime 112247 := (prime_iff_coprime_W337 112247 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10642] at hnth
private theorem case_10642 : ∃ p : ℕ, p < 10642 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10642 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10642 - 1 : ℕ) = 10641 by rfl, nth_n_10642]
  exact p_lg_12599392489
private theorem cnt_n_10643 : Nat.count Nat.Prime 112249 = 10642 := by
  have hr : countRange 112247 2 = 1 := by decide
  rw [show (112249 : ℕ) = 112247 + 2 by rfl, count_add_eq 112247 2 (by omega), cnt_n_10642, hr]
private theorem nth_n_10643 : Nat.nth Nat.Prime 10642 = 112249 := by
  have hq : Nat.Prime 112249 := (prime_iff_coprime_W337 112249 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10643] at hnth
private theorem case_10643 : ∃ p : ℕ, p < 10643 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10643 - 1) ^ 2 - 1) := by
  refine ⟨109, by omega, prime_p_109, ?_⟩
  rw [nth_p_109, show (10643 - 1 : ℕ) = 10642 by rfl, nth_n_10643]
  exact p_lg_12600196801
private theorem cnt_n_10644 : Nat.count Nat.Prime 112253 = 10643 := by
  have hr : countRange 112249 4 = 1 := by decide
  rw [show (112253 : ℕ) = 112249 + 4 by rfl, count_add_eq 112249 4 (by omega), cnt_n_10643, hr]
private theorem nth_n_10644 : Nat.nth Nat.Prime 10643 = 112253 := by
  have hq : Nat.Prime 112253 := (prime_iff_coprime_W337 112253 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10644] at hnth
private theorem case_10644 : ∃ p : ℕ, p < 10644 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10644 - 1) ^ 2 - 1) := by
  refine ⟨73, by omega, prime_p_73, ?_⟩
  rw [nth_p_73, show (10644 - 1 : ℕ) = 10643 by rfl, nth_n_10644]
  exact p_lg_12600870697
private theorem cnt_n_10645 : Nat.count Nat.Prime 112261 = 10644 := by
  have hr : countRange 112253 8 = 1 := by decide
  rw [show (112261 : ℕ) = 112253 + 8 by rfl, count_add_eq 112253 8 (by omega), cnt_n_10644, hr]
private theorem nth_n_10645 : Nat.nth Nat.Prime 10644 = 112261 := by
  have hq : Nat.Prime 112261 := (prime_iff_coprime_W337 112261 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10645] at hnth
private theorem case_10645 : ∃ p : ℕ, p < 10645 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10645 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10645 - 1 : ℕ) = 10644 by rfl, nth_n_10645]
  exact p_lg_12602532409
private theorem cnt_n_10646 : Nat.count Nat.Prime 112279 = 10645 := by
  have hr : countRange 112261 18 = 1 := by decide
  rw [show (112279 : ℕ) = 112261 + 18 by rfl, count_add_eq 112261 18 (by omega), cnt_n_10645, hr]
private theorem nth_n_10646 : Nat.nth Nat.Prime 10645 = 112279 := by
  have hq : Nat.Prime 112279 := (prime_iff_coprime_W337 112279 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10646] at hnth
private theorem case_10646 : ∃ p : ℕ, p < 10646 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10646 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10646 - 1 : ℕ) = 10645 by rfl, nth_n_10646]
  exact p_lg_12606574801
private theorem cnt_n_10647 : Nat.count Nat.Prime 112289 = 10646 := by
  have hr : countRange 112279 10 = 1 := by decide
  rw [show (112289 : ℕ) = 112279 + 10 by rfl, count_add_eq 112279 10 (by omega), cnt_n_10646, hr]
private theorem nth_n_10647 : Nat.nth Nat.Prime 10646 = 112289 := by
  have hq : Nat.Prime 112289 := (prime_iff_coprime_W337 112289 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10647] at hnth
private theorem case_10647 : ∃ p : ℕ, p < 10647 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10647 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10647 - 1 : ℕ) = 10646 by rfl, nth_n_10647]
  exact p_lg_12608819809
private theorem cnt_n_10648 : Nat.count Nat.Prime 112291 = 10647 := by
  have hr : countRange 112289 2 = 1 := by decide
  rw [show (112291 : ℕ) = 112289 + 2 by rfl, count_add_eq 112289 2 (by omega), cnt_n_10647, hr]
private theorem nth_n_10648 : Nat.nth Nat.Prime 10647 = 112291 := by
  have hq : Nat.Prime 112291 := (prime_iff_coprime_W337 112291 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10648] at hnth
private theorem case_10648 : ∃ p : ℕ, p < 10648 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10648 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10648 - 1 : ℕ) = 10647 by rfl, nth_n_10648]
  exact p_lg_12609280561
private theorem cnt_n_10649 : Nat.count Nat.Prime 112297 = 10648 := by
  have hr : countRange 112291 6 = 1 := by decide
  rw [show (112297 : ℕ) = 112291 + 6 by rfl, count_add_eq 112291 6 (by omega), cnt_n_10648, hr]
private theorem nth_n_10649 : Nat.nth Nat.Prime 10648 = 112297 := by
  have hq : Nat.Prime 112297 := (prime_iff_coprime_W337 112297 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10649] at hnth
private theorem case_10649 : ∃ p : ℕ, p < 10649 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10649 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10649 - 1 : ℕ) = 10648 by rfl, nth_n_10649]
  exact p_lg_12610620697
private theorem cnt_n_10650 : Nat.count Nat.Prime 112303 = 10649 := by
  have hr : countRange 112297 6 = 1 := by decide
  rw [show (112303 : ℕ) = 112297 + 6 by rfl, count_add_eq 112297 6 (by omega), cnt_n_10649, hr]
private theorem nth_n_10650 : Nat.nth Nat.Prime 10649 = 112303 := by
  have hq : Nat.Prime 112303 := (prime_iff_coprime_W337 112303 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10650] at hnth
private theorem case_10650 : ∃ p : ℕ, p < 10650 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10650 - 1) ^ 2 - 1) := by
  refine ⟨53, by omega, prime_p_53, ?_⟩
  rw [nth_p_53, show (10650 - 1 : ℕ) = 10649 by rfl, nth_n_10650]
  exact p_lg_12612021889
private theorem cnt_n_10651 : Nat.count Nat.Prime 112327 = 10650 := by
  have hr : countRange 112303 24 = 1 := by decide
  rw [show (112327 : ℕ) = 112303 + 24 by rfl, count_add_eq 112303 24 (by omega), cnt_n_10650, hr]
private theorem nth_n_10651 : Nat.nth Nat.Prime 10650 = 112327 := by
  have hq : Nat.Prime 112327 := (prime_iff_coprime_W337 112327 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10651] at hnth
private theorem case_10651 : ∃ p : ℕ, p < 10651 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10651 - 1) ^ 2 - 1) := by
  refine ⟨53, by omega, prime_p_53, ?_⟩
  rw [nth_p_53, show (10651 - 1 : ℕ) = 10650 by rfl, nth_n_10651]
  exact p_lg_12617413009
private theorem cnt_n_10652 : Nat.count Nat.Prime 112331 = 10651 := by
  have hr : countRange 112327 4 = 1 := by decide
  rw [show (112331 : ℕ) = 112327 + 4 by rfl, count_add_eq 112327 4 (by omega), cnt_n_10651, hr]
private theorem nth_n_10652 : Nat.nth Nat.Prime 10651 = 112331 := by
  have hq : Nat.Prime 112331 := (prime_iff_coprime_W337 112331 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10652] at hnth
private theorem case_10652 : ∃ p : ℕ, p < 10652 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10652 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10652 - 1 : ℕ) = 10651 by rfl, nth_n_10652]
  exact p_lg_12618255241
private theorem cnt_n_10653 : Nat.count Nat.Prime 112337 = 10652 := by
  have hr : countRange 112331 6 = 1 := by decide
  rw [show (112337 : ℕ) = 112331 + 6 by rfl, count_add_eq 112331 6 (by omega), cnt_n_10652, hr]
private theorem nth_n_10653 : Nat.nth Nat.Prime 10652 = 112337 := by
  have hq : Nat.Prime 112337 := (prime_iff_coprime_W337 112337 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10653] at hnth
private theorem case_10653 : ∃ p : ℕ, p < 10653 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10653 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10653 - 1 : ℕ) = 10652 by rfl, nth_n_10653]
  exact p_lg_12619606057
private theorem cnt_n_10654 : Nat.count Nat.Prime 112339 = 10653 := by
  have hr : countRange 112337 2 = 1 := by decide
  rw [show (112339 : ℕ) = 112337 + 2 by rfl, count_add_eq 112337 2 (by omega), cnt_n_10653, hr]
private theorem nth_n_10654 : Nat.nth Nat.Prime 10653 = 112339 := by
  have hq : Nat.Prime 112339 := (prime_iff_coprime_W337 112339 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10654] at hnth
private theorem case_10654 : ∃ p : ℕ, p < 10654 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10654 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10654 - 1 : ℕ) = 10653 by rfl, nth_n_10654]
  exact p_lg_12620054401
private theorem cnt_n_10655 : Nat.count Nat.Prime 112349 = 10654 := by
  have hr : countRange 112339 10 = 1 := by decide
  rw [show (112349 : ℕ) = 112339 + 10 by rfl, count_add_eq 112339 10 (by omega), cnt_n_10654, hr]
private theorem nth_n_10655 : Nat.nth Nat.Prime 10654 = 112349 := by
  have hq : Nat.Prime 112349 := (prime_iff_coprime_W337 112349 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10655] at hnth
private theorem case_10655 : ∃ p : ℕ, p < 10655 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10655 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10655 - 1 : ℕ) = 10654 by rfl, nth_n_10655]
  exact p_lg_12622301281
private theorem cnt_n_10656 : Nat.count Nat.Prime 112361 = 10655 := by
  have hr : countRange 112349 12 = 1 := by decide
  rw [show (112361 : ℕ) = 112349 + 12 by rfl, count_add_eq 112349 12 (by omega), cnt_n_10655, hr]
private theorem nth_n_10656 : Nat.nth Nat.Prime 10655 = 112361 := by
  have hq : Nat.Prime 112361 := (prime_iff_coprime_W337 112361 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10656] at hnth
private theorem case_10656 : ∃ p : ℕ, p < 10656 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10656 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10656 - 1 : ℕ) = 10655 by rfl, nth_n_10656]
  exact p_lg_12624994609
private theorem cnt_n_10657 : Nat.count Nat.Prime 112363 = 10656 := by
  have hr : countRange 112361 2 = 1 := by decide
  rw [show (112363 : ℕ) = 112361 + 2 by rfl, count_add_eq 112361 2 (by omega), cnt_n_10656, hr]
private theorem nth_n_10657 : Nat.nth Nat.Prime 10656 = 112363 := by
  have hq : Nat.Prime 112363 := (prime_iff_coprime_W337 112363 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10657] at hnth
private theorem case_10657 : ∃ p : ℕ, p < 10657 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10657 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10657 - 1 : ℕ) = 10656 by rfl, nth_n_10657]
  exact p_lg_12625443793
private theorem cnt_n_10658 : Nat.count Nat.Prime 112397 = 10657 := by
  have hr : countRange 112363 34 = 1 := by decide
  rw [show (112397 : ℕ) = 112363 + 34 by rfl, count_add_eq 112363 34 (by omega), cnt_n_10657, hr]
private theorem nth_n_10658 : Nat.nth Nat.Prime 10657 = 112397 := by
  have hq : Nat.Prime 112397 := (prime_iff_coprime_W337 112397 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10658] at hnth
private theorem case_10658 : ∃ p : ℕ, p < 10658 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10658 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10658 - 1 : ℕ) = 10657 by rfl, nth_n_10658]
  exact p_lg_12633117649
private theorem cnt_n_10659 : Nat.count Nat.Prime 112403 = 10658 := by
  have hr : countRange 112397 6 = 1 := by decide
  rw [show (112403 : ℕ) = 112397 + 6 by rfl, count_add_eq 112397 6 (by omega), cnt_n_10658, hr]
private theorem nth_n_10659 : Nat.nth Nat.Prime 10658 = 112403 := by
  have hq : Nat.Prime 112403 := (prime_iff_coprime_W337 112403 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10659] at hnth
private theorem case_10659 : ∃ p : ℕ, p < 10659 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10659 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10659 - 1 : ℕ) = 10658 by rfl, nth_n_10659]
  exact p_lg_12634438897
private theorem cnt_n_10660 : Nat.count Nat.Prime 112429 = 10659 := by
  have hr : countRange 112403 26 = 1 := by decide
  rw [show (112429 : ℕ) = 112403 + 26 by rfl, count_add_eq 112403 26 (by omega), cnt_n_10659, hr]
private theorem nth_n_10660 : Nat.nth Nat.Prime 10659 = 112429 := by
  have hq : Nat.Prime 112429 := (prime_iff_coprime_W337 112429 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10660] at hnth
private theorem case_10660 : ∃ p : ℕ, p < 10660 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10660 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10660 - 1 : ℕ) = 10659 by rfl, nth_n_10660]
  exact p_lg_12640280161
private theorem cnt_n_10661 : Nat.count Nat.Prime 112459 = 10660 := by
  have hr : countRange 112429 30 = 1 := by decide
  rw [show (112459 : ℕ) = 112429 + 30 by rfl, count_add_eq 112429 30 (by omega), cnt_n_10660, hr]
private theorem nth_n_10661 : Nat.nth Nat.Prime 10660 = 112459 := by
  have hq : Nat.Prime 112459 := (prime_iff_coprime_W337 112459 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10661] at hnth
private theorem case_10661 : ∃ p : ℕ, p < 10661 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10661 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10661 - 1 : ℕ) = 10660 by rfl, nth_n_10661]
  exact p_lg_12647026969
private theorem cnt_n_10662 : Nat.count Nat.Prime 112481 = 10661 := by
  have hr : countRange 112459 22 = 1 := by decide
  rw [show (112481 : ℕ) = 112459 + 22 by rfl, count_add_eq 112459 22 (by omega), cnt_n_10661, hr]
private theorem nth_n_10662 : Nat.nth Nat.Prime 10661 = 112481 := by
  have hq : Nat.Prime 112481 := (prime_iff_coprime_W337 112481 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10662] at hnth
private theorem case_10662 : ∃ p : ℕ, p < 10662 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10662 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10662 - 1 : ℕ) = 10661 by rfl, nth_n_10662]
  exact p_lg_12651978841
private theorem cnt_n_10663 : Nat.count Nat.Prime 112501 = 10662 := by
  have hr : countRange 112481 20 = 1 := by decide
  rw [show (112501 : ℕ) = 112481 + 20 by rfl, count_add_eq 112481 20 (by omega), cnt_n_10662, hr]
private theorem nth_n_10663 : Nat.nth Nat.Prime 10662 = 112501 := by
  have hq : Nat.Prime 112501 := (prime_iff_coprime_W337 112501 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10663] at hnth
private theorem case_10663 : ∃ p : ℕ, p < 10663 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10663 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10663 - 1 : ℕ) = 10662 by rfl, nth_n_10663]
  exact p_lg_12656475289
private theorem cnt_n_10664 : Nat.count Nat.Prime 112507 = 10663 := by
  have hr : countRange 112501 6 = 1 := by decide
  rw [show (112507 : ℕ) = 112501 + 6 by rfl, count_add_eq 112501 6 (by omega), cnt_n_10663, hr]
private theorem nth_n_10664 : Nat.nth Nat.Prime 10663 = 112507 := by
  have hq : Nat.Prime 112507 := (prime_iff_coprime_W337 112507 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10664] at hnth
private theorem case_10664 : ∃ p : ℕ, p < 10664 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10664 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10664 - 1 : ℕ) = 10663 by rfl, nth_n_10664]
  exact p_lg_12657836929
private theorem cnt_n_10665 : Nat.count Nat.Prime 112543 = 10664 := by
  have hr : countRange 112507 36 = 1 := by decide
  rw [show (112543 : ℕ) = 112507 + 36 by rfl, count_add_eq 112507 36 (by omega), cnt_n_10664, hr]
private theorem nth_n_10665 : Nat.nth Nat.Prime 10664 = 112543 := by
  have hq : Nat.Prime 112543 := (prime_iff_coprime_W337 112543 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10665] at hnth
private theorem case_10665 : ∃ p : ℕ, p < 10665 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10665 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10665 - 1 : ℕ) = 10664 by rfl, nth_n_10665]
  exact p_lg_12665926873
private theorem cnt_n_10666 : Nat.count Nat.Prime 112559 = 10665 := by
  have hr : countRange 112543 16 = 1 := by decide
  rw [show (112559 : ℕ) = 112543 + 16 by rfl, count_add_eq 112543 16 (by omega), cnt_n_10665, hr]
private theorem nth_n_10666 : Nat.nth Nat.Prime 10665 = 112559 := by
  have hq : Nat.Prime 112559 := (prime_iff_coprime_W337 112559 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10666] at hnth
private theorem case_10666 : ∃ p : ℕ, p < 10666 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10666 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10666 - 1 : ℕ) = 10665 by rfl, nth_n_10666]
  exact p_lg_12669531961
private theorem cnt_n_10667 : Nat.count Nat.Prime 112571 = 10666 := by
  have hr : countRange 112559 12 = 1 := by decide
  rw [show (112571 : ℕ) = 112559 + 12 by rfl, count_add_eq 112559 12 (by omega), cnt_n_10666, hr]
private theorem nth_n_10667 : Nat.nth Nat.Prime 10666 = 112571 := by
  have hq : Nat.Prime 112571 := (prime_iff_coprime_W337 112571 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10667] at hnth
private theorem case_10667 : ∃ p : ℕ, p < 10667 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10667 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10667 - 1 : ℕ) = 10666 by rfl, nth_n_10667]
  exact p_lg_12672231721
private theorem cnt_n_10668 : Nat.count Nat.Prime 112573 = 10667 := by
  have hr : countRange 112571 2 = 1 := by decide
  rw [show (112573 : ℕ) = 112571 + 2 by rfl, count_add_eq 112571 2 (by omega), cnt_n_10667, hr]
private theorem nth_n_10668 : Nat.nth Nat.Prime 10667 = 112573 := by
  have hq : Nat.Prime 112573 := (prime_iff_coprime_W337 112573 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10668] at hnth
private theorem case_10668 : ∃ p : ℕ, p < 10668 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10668 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10668 - 1 : ℕ) = 10667 by rfl, nth_n_10668]
  exact p_lg_12672687217
private theorem cnt_n_10669 : Nat.count Nat.Prime 112577 = 10668 := by
  have hr : countRange 112573 4 = 1 := by decide
  rw [show (112577 : ℕ) = 112573 + 4 by rfl, count_add_eq 112573 4 (by omega), cnt_n_10668, hr]
private theorem nth_n_10669 : Nat.nth Nat.Prime 10668 = 112577 := by
  have hq : Nat.Prime 112577 := (prime_iff_coprime_W337 112577 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10669] at hnth
private theorem case_10669 : ∃ p : ℕ, p < 10669 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10669 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10669 - 1 : ℕ) = 10668 by rfl, nth_n_10669]
  exact p_lg_12673582609
private theorem cnt_n_10670 : Nat.count Nat.Prime 112583 = 10669 := by
  have hr : countRange 112577 6 = 1 := by decide
  rw [show (112583 : ℕ) = 112577 + 6 by rfl, count_add_eq 112577 6 (by omega), cnt_n_10669, hr]
private theorem nth_n_10670 : Nat.nth Nat.Prime 10669 = 112583 := by
  have hq : Nat.Prime 112583 := (prime_iff_coprime_W337 112583 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10670] at hnth
private theorem case_10670 : ∃ p : ℕ, p < 10670 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10670 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10670 - 1 : ℕ) = 10669 by rfl, nth_n_10670]
  exact p_lg_12674932849
private theorem cnt_n_10671 : Nat.count Nat.Prime 112589 = 10670 := by
  have hr : countRange 112583 6 = 1 := by decide
  rw [show (112589 : ℕ) = 112583 + 6 by rfl, count_add_eq 112583 6 (by omega), cnt_n_10670, hr]
private theorem nth_n_10671 : Nat.nth Nat.Prime 10670 = 112589 := by
  have hq : Nat.Prime 112589 := (prime_iff_coprime_W337 112589 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10671] at hnth
private theorem case_10671 : ∃ p : ℕ, p < 10671 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10671 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10671 - 1 : ℕ) = 10670 by rfl, nth_n_10671]
  exact p_lg_12676283209
private theorem cnt_n_10672 : Nat.count Nat.Prime 112601 = 10671 := by
  have hr : countRange 112589 12 = 1 := by decide
  rw [show (112601 : ℕ) = 112589 + 12 by rfl, count_add_eq 112589 12 (by omega), cnt_n_10671, hr]
private theorem nth_n_10672 : Nat.nth Nat.Prime 10671 = 112601 := by
  have hq : Nat.Prime 112601 := (prime_iff_coprime_W337 112601 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10672] at hnth
private theorem case_10672 : ∃ p : ℕ, p < 10672 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10672 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10672 - 1 : ℕ) = 10671 by rfl, nth_n_10672]
  exact p_lg_12678997081
private theorem cnt_n_10673 : Nat.count Nat.Prime 112603 = 10672 := by
  have hr : countRange 112601 2 = 1 := by decide
  rw [show (112603 : ℕ) = 112601 + 2 by rfl, count_add_eq 112601 2 (by omega), cnt_n_10672, hr]
private theorem nth_n_10673 : Nat.nth Nat.Prime 10672 = 112603 := by
  have hq : Nat.Prime 112603 := (prime_iff_coprime_W337 112603 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10673] at hnth
private theorem case_10673 : ∃ p : ℕ, p < 10673 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10673 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10673 - 1 : ℕ) = 10672 by rfl, nth_n_10673]
  exact p_lg_12679439089
private theorem cnt_n_10674 : Nat.count Nat.Prime 112621 = 10673 := by
  have hr : countRange 112603 18 = 1 := by decide
  rw [show (112621 : ℕ) = 112603 + 18 by rfl, count_add_eq 112603 18 (by omega), cnt_n_10673, hr]
private theorem nth_n_10674 : Nat.nth Nat.Prime 10673 = 112621 := by
  have hq : Nat.Prime 112621 := (prime_iff_coprime_W337 112621 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10674] at hnth
private theorem case_10674 : ∃ p : ℕ, p < 10674 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10674 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10674 - 1 : ℕ) = 10673 by rfl, nth_n_10674]
  exact p_lg_12683490601
private theorem cnt_n_10675 : Nat.count Nat.Prime 112643 = 10674 := by
  have hr : countRange 112621 22 = 1 := by decide
  rw [show (112643 : ℕ) = 112621 + 22 by rfl, count_add_eq 112621 22 (by omega), cnt_n_10674, hr]
private theorem nth_n_10675 : Nat.nth Nat.Prime 10674 = 112643 := by
  have hq : Nat.Prime 112643 := (prime_iff_coprime_W337 112643 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10675] at hnth
private theorem case_10675 : ∃ p : ℕ, p < 10675 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10675 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10675 - 1 : ℕ) = 10674 by rfl, nth_n_10675]
  exact p_lg_12688449937
private theorem cnt_n_10676 : Nat.count Nat.Prime 112657 = 10675 := by
  have hr : countRange 112643 14 = 1 := by decide
  rw [show (112657 : ℕ) = 112643 + 14 by rfl, count_add_eq 112643 14 (by omega), cnt_n_10675, hr]
private theorem nth_n_10676 : Nat.nth Nat.Prime 10675 = 112657 := by
  have hq : Nat.Prime 112657 := (prime_iff_coprime_W337 112657 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10676] at hnth
private theorem case_10676 : ∃ p : ℕ, p < 10676 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10676 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10676 - 1 : ℕ) = 10675 by rfl, nth_n_10676]
  exact p_lg_12691599673
private theorem cnt_n_10677 : Nat.count Nat.Prime 112663 = 10676 := by
  have hr : countRange 112657 6 = 1 := by decide
  rw [show (112663 : ℕ) = 112657 + 6 by rfl, count_add_eq 112657 6 (by omega), cnt_n_10676, hr]
private theorem nth_n_10677 : Nat.nth Nat.Prime 10676 = 112663 := by
  have hq : Nat.Prime 112663 := (prime_iff_coprime_W337 112663 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10677] at hnth
private theorem case_10677 : ∃ p : ℕ, p < 10677 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10677 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10677 - 1 : ℕ) = 10676 by rfl, nth_n_10677]
  exact p_lg_12692976217
private theorem cnt_n_10678 : Nat.count Nat.Prime 112687 = 10677 := by
  have hr : countRange 112663 24 = 1 := by decide
  rw [show (112687 : ℕ) = 112663 + 24 by rfl, count_add_eq 112663 24 (by omega), cnt_n_10677, hr]
private theorem nth_n_10678 : Nat.nth Nat.Prime 10677 = 112687 := by
  have hq : Nat.Prime 112687 := (prime_iff_coprime_W337 112687 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10678] at hnth
private theorem case_10678 : ∃ p : ℕ, p < 10678 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10678 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10678 - 1 : ℕ) = 10677 by rfl, nth_n_10678]
  exact p_lg_12698361649
private theorem cnt_n_10679 : Nat.count Nat.Prime 112691 = 10678 := by
  have hr : countRange 112687 4 = 1 := by decide
  rw [show (112691 : ℕ) = 112687 + 4 by rfl, count_add_eq 112687 4 (by omega), cnt_n_10678, hr]
private theorem nth_n_10679 : Nat.nth Nat.Prime 10678 = 112691 := by
  have hq : Nat.Prime 112691 := (prime_iff_coprime_W337 112691 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10679] at hnth
private theorem case_10679 : ∃ p : ℕ, p < 10679 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10679 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10679 - 1 : ℕ) = 10678 by rfl, nth_n_10679]
  exact p_lg_12699273361
private theorem cnt_n_10680 : Nat.count Nat.Prime 112741 = 10679 := by
  have hr : countRange 112691 50 = 1 := by decide
  rw [show (112741 : ℕ) = 112691 + 50 by rfl, count_add_eq 112691 50 (by omega), cnt_n_10679, hr]
private theorem nth_n_10680 : Nat.nth Nat.Prime 10679 = 112741 := by
  have hq : Nat.Prime 112741 := (prime_iff_coprime_W337 112741 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10680] at hnth
private theorem case_10680 : ∃ p : ℕ, p < 10680 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10680 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10680 - 1 : ℕ) = 10679 by rfl, nth_n_10680]
  exact p_lg_12710534761
private theorem cnt_n_10681 : Nat.count Nat.Prime 112757 = 10680 := by
  have hr : countRange 112741 16 = 1 := by decide
  rw [show (112757 : ℕ) = 112741 + 16 by rfl, count_add_eq 112741 16 (by omega), cnt_n_10680, hr]
private theorem nth_n_10681 : Nat.nth Nat.Prime 10680 = 112757 := by
  have hq : Nat.Prime 112757 := (prime_iff_coprime_W337 112757 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10681] at hnth
private theorem case_10681 : ∃ p : ℕ, p < 10681 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10681 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10681 - 1 : ℕ) = 10680 by rfl, nth_n_10681]
  exact p_lg_12714141337
private theorem cnt_n_10682 : Nat.count Nat.Prime 112759 = 10681 := by
  have hr : countRange 112757 2 = 1 := by decide
  rw [show (112759 : ℕ) = 112757 + 2 by rfl, count_add_eq 112757 2 (by omega), cnt_n_10681, hr]
private theorem nth_n_10682 : Nat.nth Nat.Prime 10681 = 112759 := by
  have hq : Nat.Prime 112759 := (prime_iff_coprime_W337 112759 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10682] at hnth
private theorem case_10682 : ∃ p : ℕ, p < 10682 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10682 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10682 - 1 : ℕ) = 10681 by rfl, nth_n_10682]
  exact p_lg_12714592201
private theorem cnt_n_10683 : Nat.count Nat.Prime 112771 = 10682 := by
  have hr : countRange 112759 12 = 1 := by decide
  rw [show (112771 : ℕ) = 112759 + 12 by rfl, count_add_eq 112759 12 (by omega), cnt_n_10682, hr]
private theorem nth_n_10683 : Nat.nth Nat.Prime 10682 = 112771 := by
  have hq : Nat.Prime 112771 := (prime_iff_coprime_W337 112771 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10683] at hnth
private theorem case_10683 : ∃ p : ℕ, p < 10683 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10683 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10683 - 1 : ℕ) = 10682 by rfl, nth_n_10683]
  exact p_lg_12717310321
private theorem cnt_n_10684 : Nat.count Nat.Prime 112787 = 10683 := by
  have hr : countRange 112771 16 = 1 := by decide
  rw [show (112787 : ℕ) = 112771 + 16 by rfl, count_add_eq 112771 16 (by omega), cnt_n_10683, hr]
private theorem nth_n_10684 : Nat.nth Nat.Prime 10683 = 112787 := by
  have hq : Nat.Prime 112787 := (prime_iff_coprime_W337 112787 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10684] at hnth
private theorem case_10684 : ∃ p : ℕ, p < 10684 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10684 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10684 - 1 : ℕ) = 10683 by rfl, nth_n_10684]
  exact p_lg_12720907489
private theorem cnt_n_10685 : Nat.count Nat.Prime 112799 = 10684 := by
  have hr : countRange 112787 12 = 1 := by decide
  rw [show (112799 : ℕ) = 112787 + 12 by rfl, count_add_eq 112787 12 (by omega), cnt_n_10684, hr]
private theorem nth_n_10685 : Nat.nth Nat.Prime 10684 = 112799 := by
  have hq : Nat.Prime 112799 := (prime_iff_coprime_W337 112799 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10685] at hnth
private theorem case_10685 : ∃ p : ℕ, p < 10685 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10685 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10685 - 1 : ℕ) = 10684 by rfl, nth_n_10685]
  exact p_lg_12723615361
private theorem cnt_n_10686 : Nat.count Nat.Prime 112807 = 10685 := by
  have hr : countRange 112799 8 = 1 := by decide
  rw [show (112807 : ℕ) = 112799 + 8 by rfl, count_add_eq 112799 8 (by omega), cnt_n_10685, hr]
private theorem nth_n_10686 : Nat.nth Nat.Prime 10685 = 112807 := by
  have hq : Nat.Prime 112807 := (prime_iff_coprime_W337 112807 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10686] at hnth
private theorem case_10686 : ∃ p : ℕ, p < 10686 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10686 - 1) ^ 2 - 1) := by
  refine ⟨137, by omega, prime_p_137, ?_⟩
  rw [nth_p_137, show (10686 - 1 : ℕ) = 10685 by rfl, nth_n_10686]
  exact p_lg_12726016777
private theorem cnt_n_10687 : Nat.count Nat.Prime 112831 = 10686 := by
  have hr : countRange 112807 24 = 1 := by decide
  rw [show (112831 : ℕ) = 112807 + 24 by rfl, count_add_eq 112807 24 (by omega), cnt_n_10686, hr]
private theorem nth_n_10687 : Nat.nth Nat.Prime 10686 = 112831 := by
  have hq : Nat.Prime 112831 := (prime_iff_coprime_W337 112831 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10687] at hnth
private theorem case_10687 : ∃ p : ℕ, p < 10687 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10687 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10687 - 1 : ℕ) = 10686 by rfl, nth_n_10687]
  exact p_lg_12730835521
private theorem cnt_n_10688 : Nat.count Nat.Prime 112843 = 10687 := by
  have hr : countRange 112831 12 = 1 := by decide
  rw [show (112843 : ℕ) = 112831 + 12 by rfl, count_add_eq 112831 12 (by omega), cnt_n_10687, hr]
private theorem nth_n_10688 : Nat.nth Nat.Prime 10687 = 112843 := by
  have hq : Nat.Prime 112843 := (prime_iff_coprime_W337 112843 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10688] at hnth
private theorem case_10688 : ∃ p : ℕ, p < 10688 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10688 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10688 - 1 : ℕ) = 10687 by rfl, nth_n_10688]
  exact p_lg_12733542673
private theorem cnt_n_10689 : Nat.count Nat.Prime 112859 = 10688 := by
  have hr : countRange 112843 16 = 1 := by decide
  rw [show (112859 : ℕ) = 112843 + 16 by rfl, count_add_eq 112843 16 (by omega), cnt_n_10688, hr]
private theorem nth_n_10689 : Nat.nth Nat.Prime 10688 = 112859 := by
  have hq : Nat.Prime 112859 := (prime_iff_coprime_W337 112859 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10689] at hnth
private theorem case_10689 : ∃ p : ℕ, p < 10689 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10689 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10689 - 1 : ℕ) = 10688 by rfl, nth_n_10689]
  exact p_lg_12737154169
private theorem cnt_n_10690 : Nat.count Nat.Prime 112877 = 10689 := by
  have hr : countRange 112859 18 = 1 := by decide
  rw [show (112877 : ℕ) = 112859 + 18 by rfl, count_add_eq 112859 18 (by omega), cnt_n_10689, hr]
private theorem nth_n_10690 : Nat.nth Nat.Prime 10689 = 112877 := by
  have hq : Nat.Prime 112877 := (prime_iff_coprime_W337 112877 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10690] at hnth
private theorem case_10690 : ∃ p : ℕ, p < 10690 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10690 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10690 - 1 : ℕ) = 10689 by rfl, nth_n_10690]
  exact p_lg_12741293857
private theorem cnt_n_10691 : Nat.count Nat.Prime 112901 = 10690 := by
  have hr : countRange 112877 24 = 1 := by decide
  rw [show (112901 : ℕ) = 112877 + 24 by rfl, count_add_eq 112877 24 (by omega), cnt_n_10690, hr]
private theorem nth_n_10691 : Nat.nth Nat.Prime 10690 = 112901 := by
  have hq : Nat.Prime 112901 := (prime_iff_coprime_W337 112901 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10691] at hnth
private theorem case_10691 : ∃ p : ℕ, p < 10691 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10691 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10691 - 1 : ℕ) = 10690 by rfl, nth_n_10691]
  exact p_lg_12746640289
private theorem cnt_n_10692 : Nat.count Nat.Prime 112909 = 10691 := by
  have hr : countRange 112901 8 = 1 := by decide
  rw [show (112909 : ℕ) = 112901 + 8 by rfl, count_add_eq 112901 8 (by omega), cnt_n_10691, hr]
private theorem nth_n_10692 : Nat.nth Nat.Prime 10691 = 112909 := by
  have hq : Nat.Prime 112909 := (prime_iff_coprime_W337 112909 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10692] at hnth
private theorem case_10692 : ∃ p : ℕ, p < 10692 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10692 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10692 - 1 : ℕ) = 10691 by rfl, nth_n_10692]
  exact p_lg_12748442401
private theorem cnt_n_10693 : Nat.count Nat.Prime 112913 = 10692 := by
  have hr : countRange 112909 4 = 1 := by decide
  rw [show (112913 : ℕ) = 112909 + 4 by rfl, count_add_eq 112909 4 (by omega), cnt_n_10692, hr]
private theorem nth_n_10693 : Nat.nth Nat.Prime 10692 = 112913 := by
  have hq : Nat.Prime 112913 := (prime_iff_coprime_W337 112913 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10693] at hnth
private theorem case_10693 : ∃ p : ℕ, p < 10693 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10693 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10693 - 1 : ℕ) = 10692 by rfl, nth_n_10693]
  exact p_lg_12749350057
private theorem cnt_n_10694 : Nat.count Nat.Prime 112919 = 10693 := by
  have hr : countRange 112913 6 = 1 := by decide
  rw [show (112919 : ℕ) = 112913 + 6 by rfl, count_add_eq 112913 6 (by omega), cnt_n_10693, hr]
private theorem nth_n_10694 : Nat.nth Nat.Prime 10693 = 112919 := by
  have hq : Nat.Prime 112919 := (prime_iff_coprime_W337 112919 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10694] at hnth
private theorem case_10694 : ∃ p : ℕ, p < 10694 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10694 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10694 - 1 : ℕ) = 10693 by rfl, nth_n_10694]
  exact p_lg_12750700681
private theorem cnt_n_10695 : Nat.count Nat.Prime 112921 = 10694 := by
  have hr : countRange 112919 2 = 1 := by decide
  rw [show (112921 : ℕ) = 112919 + 2 by rfl, count_add_eq 112919 2 (by omega), cnt_n_10694, hr]
private theorem nth_n_10695 : Nat.nth Nat.Prime 10694 = 112921 := by
  have hq : Nat.Prime 112921 := (prime_iff_coprime_W337 112921 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10695] at hnth
private theorem case_10695 : ∃ p : ℕ, p < 10695 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10695 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10695 - 1 : ℕ) = 10694 by rfl, nth_n_10695]
  exact p_lg_12751153201
private theorem cnt_n_10696 : Nat.count Nat.Prime 112927 = 10695 := by
  have hr : countRange 112921 6 = 1 := by decide
  rw [show (112927 : ℕ) = 112921 + 6 by rfl, count_add_eq 112921 6 (by omega), cnt_n_10695, hr]
private theorem nth_n_10696 : Nat.nth Nat.Prime 10695 = 112927 := by
  have hq : Nat.Prime 112927 := (prime_iff_coprime_W337 112927 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10696] at hnth
private theorem case_10696 : ∃ p : ℕ, p < 10696 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10696 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10696 - 1 : ℕ) = 10695 by rfl, nth_n_10696]
  exact p_lg_12752509009
private theorem cnt_n_10697 : Nat.count Nat.Prime 112939 = 10696 := by
  have hr : countRange 112927 12 = 1 := by decide
  rw [show (112939 : ℕ) = 112927 + 12 by rfl, count_add_eq 112927 12 (by omega), cnt_n_10696, hr]
private theorem nth_n_10697 : Nat.nth Nat.Prime 10696 = 112939 := by
  have hq : Nat.Prime 112939 := (prime_iff_coprime_W337 112939 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10697] at hnth
private theorem case_10697 : ∃ p : ℕ, p < 10697 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10697 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10697 - 1 : ℕ) = 10696 by rfl, nth_n_10697]
  exact p_lg_12755222209
private theorem cnt_n_10698 : Nat.count Nat.Prime 112951 = 10697 := by
  have hr : countRange 112939 12 = 1 := by decide
  rw [show (112951 : ℕ) = 112939 + 12 by rfl, count_add_eq 112939 12 (by omega), cnt_n_10697, hr]
private theorem nth_n_10698 : Nat.nth Nat.Prime 10697 = 112951 := by
  have hq : Nat.Prime 112951 := (prime_iff_coprime_W337 112951 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10698] at hnth
private theorem case_10698 : ∃ p : ℕ, p < 10698 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10698 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10698 - 1 : ℕ) = 10697 by rfl, nth_n_10698]
  exact p_lg_12757940281
private theorem cnt_n_10699 : Nat.count Nat.Prime 112967 = 10698 := by
  have hr : countRange 112951 16 = 1 := by decide
  rw [show (112967 : ℕ) = 112951 + 16 by rfl, count_add_eq 112951 16 (by omega), cnt_n_10698, hr]
private theorem nth_n_10699 : Nat.nth Nat.Prime 10698 = 112967 := by
  have hq : Nat.Prime 112967 := (prime_iff_coprime_W337 112967 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10699] at hnth
private theorem case_10699 : ∃ p : ℕ, p < 10699 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10699 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10699 - 1 : ℕ) = 10698 by rfl, nth_n_10699]
  exact p_lg_12761547577
private theorem cnt_n_10700 : Nat.count Nat.Prime 112979 = 10699 := by
  have hr : countRange 112967 12 = 1 := by decide
  rw [show (112979 : ℕ) = 112967 + 12 by rfl, count_add_eq 112967 12 (by omega), cnt_n_10699, hr]
private theorem nth_n_10700 : Nat.nth Nat.Prime 10699 = 112979 := by
  have hq : Nat.Prime 112979 := (prime_iff_coprime_W337 112979 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10700] at hnth
private theorem case_10700 : ∃ p : ℕ, p < 10700 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10700 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10700 - 1 : ℕ) = 10699 by rfl, nth_n_10700]
  exact p_lg_12764261329
private theorem cnt_n_10701 : Nat.count Nat.Prime 112997 = 10700 := by
  have hr : countRange 112979 18 = 1 := by decide
  rw [show (112997 : ℕ) = 112979 + 18 by rfl, count_add_eq 112979 18 (by omega), cnt_n_10700, hr]
private theorem nth_n_10701 : Nat.nth Nat.Prime 10700 = 112997 := by
  have hq : Nat.Prime 112997 := (prime_iff_coprime_W337 112997 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10701] at hnth
private theorem case_10701 : ∃ p : ℕ, p < 10701 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10701 - 1) ^ 2 - 1) := by
  refine ⟨67, by omega, prime_p_67, ?_⟩
  rw [nth_p_67, show (10701 - 1 : ℕ) = 10700 by rfl, nth_n_10701]
  exact p_lg_12768431569
private theorem cnt_n_10702 : Nat.count Nat.Prime 113011 = 10701 := by
  have hr : countRange 112997 14 = 1 := by decide
  rw [show (113011 : ℕ) = 112997 + 14 by rfl, count_add_eq 112997 14 (by omega), cnt_n_10701, hr]
private theorem nth_n_10702 : Nat.nth Nat.Prime 10701 = 113011 := by
  have hq : Nat.Prime 113011 := (prime_iff_coprime_W337 113011 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10702] at hnth
private theorem case_10702 : ∃ p : ℕ, p < 10702 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10702 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10702 - 1 : ℕ) = 10701 by rfl, nth_n_10702]
  exact p_lg_12771490609
private theorem cnt_n_10703 : Nat.count Nat.Prime 113017 = 10702 := by
  have hr : countRange 113011 6 = 1 := by decide
  rw [show (113017 : ℕ) = 113011 + 6 by rfl, count_add_eq 113011 6 (by omega), cnt_n_10702, hr]
private theorem nth_n_10703 : Nat.nth Nat.Prime 10702 = 113017 := by
  have hq : Nat.Prime 113017 := (prime_iff_coprime_W337 113017 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10703] at hnth
private theorem case_10703 : ∃ p : ℕ, p < 10703 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10703 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10703 - 1 : ℕ) = 10702 by rfl, nth_n_10703]
  exact p_lg_12772854169
private theorem cnt_n_10704 : Nat.count Nat.Prime 113021 = 10703 := by
  have hr : countRange 113017 4 = 1 := by decide
  rw [show (113021 : ℕ) = 113017 + 4 by rfl, count_add_eq 113017 4 (by omega), cnt_n_10703, hr]
private theorem nth_n_10704 : Nat.nth Nat.Prime 10703 = 113021 := by
  have hq : Nat.Prime 113021 := (prime_iff_coprime_W337 113021 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10704] at hnth
private theorem case_10704 : ∃ p : ℕ, p < 10704 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10704 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10704 - 1 : ℕ) = 10703 by rfl, nth_n_10704]
  exact p_lg_12773749921
private theorem cnt_n_10705 : Nat.count Nat.Prime 113023 = 10704 := by
  have hr : countRange 113021 2 = 1 := by decide
  rw [show (113023 : ℕ) = 113021 + 2 by rfl, count_add_eq 113021 2 (by omega), cnt_n_10704, hr]
private theorem nth_n_10705 : Nat.nth Nat.Prime 10704 = 113023 := by
  have hq : Nat.Prime 113023 := (prime_iff_coprime_W337 113023 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10705] at hnth
private theorem case_10705 : ∃ p : ℕ, p < 10705 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10705 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10705 - 1 : ℕ) = 10704 by rfl, nth_n_10705]
  exact p_lg_12774198649
private theorem cnt_n_10706 : Nat.count Nat.Prime 113027 = 10705 := by
  have hr : countRange 113023 4 = 1 := by decide
  rw [show (113027 : ℕ) = 113023 + 4 by rfl, count_add_eq 113023 4 (by omega), cnt_n_10705, hr]
private theorem nth_n_10706 : Nat.nth Nat.Prime 10705 = 113027 := by
  have hq : Nat.Prime 113027 := (prime_iff_coprime_W337 113027 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10706] at hnth
private theorem case_10706 : ∃ p : ℕ, p < 10706 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10706 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10706 - 1 : ℕ) = 10705 by rfl, nth_n_10706]
  exact p_lg_12775104409
private theorem cnt_n_10707 : Nat.count Nat.Prime 113039 = 10706 := by
  have hr : countRange 113027 12 = 1 := by decide
  rw [show (113039 : ℕ) = 113027 + 12 by rfl, count_add_eq 113027 12 (by omega), cnt_n_10706, hr]
private theorem nth_n_10707 : Nat.nth Nat.Prime 10706 = 113039 := by
  have hq : Nat.Prime 113039 := (prime_iff_coprime_W337 113039 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10707] at hnth
private theorem case_10707 : ∃ p : ℕ, p < 10707 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10707 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10707 - 1 : ℕ) = 10706 by rfl, nth_n_10707]
  exact p_lg_12777819001
private theorem cnt_n_10708 : Nat.count Nat.Prime 113041 = 10707 := by
  have hr : countRange 113039 2 = 1 := by decide
  rw [show (113041 : ℕ) = 113039 + 2 by rfl, count_add_eq 113039 2 (by omega), cnt_n_10707, hr]
private theorem nth_n_10708 : Nat.nth Nat.Prime 10707 = 113041 := by
  have hq : Nat.Prime 113041 := (prime_iff_coprime_W337 113041 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10708] at hnth
private theorem case_10708 : ∃ p : ℕ, p < 10708 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10708 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10708 - 1 : ℕ) = 10707 by rfl, nth_n_10708]
  exact p_lg_12778344409
private theorem cnt_n_10709 : Nat.count Nat.Prime 113051 = 10708 := by
  have hr : countRange 113041 10 = 1 := by decide
  rw [show (113051 : ℕ) = 113041 + 10 by rfl, count_add_eq 113041 10 (by omega), cnt_n_10708, hr]
private theorem nth_n_10709 : Nat.nth Nat.Prime 10708 = 113051 := by
  have hq : Nat.Prime 113051 := (prime_iff_coprime_W337 113051 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10709] at hnth
private theorem case_10709 : ∃ p : ℕ, p < 10709 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10709 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10709 - 1 : ℕ) = 10708 by rfl, nth_n_10709]
  exact p_lg_12780530281
private theorem cnt_n_10710 : Nat.count Nat.Prime 113063 = 10709 := by
  have hr : countRange 113051 12 = 1 := by decide
  rw [show (113063 : ℕ) = 113051 + 12 by rfl, count_add_eq 113051 12 (by omega), cnt_n_10709, hr]
private theorem nth_n_10710 : Nat.nth Nat.Prime 10709 = 113063 := by
  have hq : Nat.Prime 113063 := (prime_iff_coprime_W337 113063 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10710] at hnth
private theorem case_10710 : ∃ p : ℕ, p < 10710 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10710 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10710 - 1 : ℕ) = 10709 by rfl, nth_n_10710]
  exact p_lg_12783241993
private theorem cnt_n_10711 : Nat.count Nat.Prime 113081 = 10710 := by
  have hr : countRange 113063 18 = 1 := by decide
  rw [show (113081 : ℕ) = 113063 + 18 by rfl, count_add_eq 113063 18 (by omega), cnt_n_10710, hr]
private theorem nth_n_10711 : Nat.nth Nat.Prime 10710 = 113081 := by
  have hq : Nat.Prime 113081 := (prime_iff_coprime_W337 113081 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10711] at hnth
private theorem case_10711 : ∃ p : ℕ, p < 10711 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10711 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10711 - 1 : ℕ) = 10710 by rfl, nth_n_10711]
  exact p_lg_12787312849
private theorem cnt_n_10712 : Nat.count Nat.Prime 113083 = 10711 := by
  have hr : countRange 113081 2 = 1 := by decide
  rw [show (113083 : ℕ) = 113081 + 2 by rfl, count_add_eq 113081 2 (by omega), cnt_n_10711, hr]
private theorem nth_n_10712 : Nat.nth Nat.Prime 10711 = 113083 := by
  have hq : Nat.Prime 113083 := (prime_iff_coprime_W337 113083 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10712] at hnth
private theorem case_10712 : ∃ p : ℕ, p < 10712 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10712 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10712 - 1 : ℕ) = 10711 by rfl, nth_n_10712]
  exact p_lg_12787768369
private theorem cnt_n_10713 : Nat.count Nat.Prime 113089 = 10712 := by
  have hr : countRange 113083 6 = 1 := by decide
  rw [show (113089 : ℕ) = 113083 + 6 by rfl, count_add_eq 113083 6 (by omega), cnt_n_10712, hr]
private theorem nth_n_10713 : Nat.nth Nat.Prime 10712 = 113089 := by
  have hq : Nat.Prime 113089 := (prime_iff_coprime_W337 113089 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10713] at hnth
private theorem case_10713 : ∃ p : ℕ, p < 10713 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10713 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10713 - 1 : ℕ) = 10712 by rfl, nth_n_10713]
  exact p_lg_12789122041
private theorem cnt_n_10714 : Nat.count Nat.Prime 113093 = 10713 := by
  have hr : countRange 113089 4 = 1 := by decide
  rw [show (113093 : ℕ) = 113089 + 4 by rfl, count_add_eq 113089 4 (by omega), cnt_n_10713, hr]
private theorem nth_n_10714 : Nat.nth Nat.Prime 10713 = 113093 := by
  have hq : Nat.Prime 113093 := (prime_iff_coprime_W337 113093 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10714] at hnth
private theorem case_10714 : ∃ p : ℕ, p < 10714 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10714 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10714 - 1 : ℕ) = 10713 by rfl, nth_n_10714]
  exact p_lg_12790026673
private theorem cnt_n_10715 : Nat.count Nat.Prime 113111 = 10714 := by
  have hr : countRange 113093 18 = 1 := by decide
  rw [show (113111 : ℕ) = 113093 + 18 by rfl, count_add_eq 113093 18 (by omega), cnt_n_10714, hr]
private theorem nth_n_10715 : Nat.nth Nat.Prime 10714 = 113111 := by
  have hq : Nat.Prime 113111 := (prime_iff_coprime_W337 113111 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10715] at hnth
private theorem case_10715 : ∃ p : ℕ, p < 10715 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10715 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10715 - 1 : ℕ) = 10714 by rfl, nth_n_10715]
  exact p_lg_12794099281
private theorem cnt_n_10716 : Nat.count Nat.Prime 113117 = 10715 := by
  have hr : countRange 113111 6 = 1 := by decide
  rw [show (113117 : ℕ) = 113111 + 6 by rfl, count_add_eq 113111 6 (by omega), cnt_n_10715, hr]
private theorem nth_n_10716 : Nat.nth Nat.Prime 10715 = 113117 := by
  have hq : Nat.Prime 113117 := (prime_iff_coprime_W337 113117 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10716] at hnth
private theorem case_10716 : ∃ p : ℕ, p < 10716 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10716 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10716 - 1 : ℕ) = 10715 by rfl, nth_n_10716]
  exact p_lg_12795457369
private theorem cnt_n_10717 : Nat.count Nat.Prime 113123 = 10716 := by
  have hr : countRange 113117 6 = 1 := by decide
  rw [show (113123 : ℕ) = 113117 + 6 by rfl, count_add_eq 113117 6 (by omega), cnt_n_10716, hr]
private theorem nth_n_10717 : Nat.nth Nat.Prime 10716 = 113123 := by
  have hq : Nat.Prime 113123 := (prime_iff_coprime_W337 113123 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10717] at hnth
private theorem case_10717 : ∃ p : ℕ, p < 10717 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10717 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10717 - 1 : ℕ) = 10716 by rfl, nth_n_10717]
  exact p_lg_12796813417
private theorem cnt_n_10718 : Nat.count Nat.Prime 113131 = 10717 := by
  have hr : countRange 113123 8 = 1 := by decide
  rw [show (113131 : ℕ) = 113123 + 8 by rfl, count_add_eq 113123 8 (by omega), cnt_n_10717, hr]
private theorem nth_n_10718 : Nat.nth Nat.Prime 10717 = 113131 := by
  have hq : Nat.Prime 113131 := (prime_iff_coprime_W337 113131 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10718] at hnth
private theorem case_10718 : ∃ p : ℕ, p < 10718 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10718 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10718 - 1 : ℕ) = 10717 by rfl, nth_n_10718]
  exact p_lg_12798623449
private theorem cnt_n_10719 : Nat.count Nat.Prime 113143 = 10718 := by
  have hr : countRange 113131 12 = 1 := by decide
  rw [show (113143 : ℕ) = 113131 + 12 by rfl, count_add_eq 113131 12 (by omega), cnt_n_10718, hr]
private theorem nth_n_10719 : Nat.nth Nat.Prime 10718 = 113143 := by
  have hq : Nat.Prime 113143 := (prime_iff_coprime_W337 113143 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10719] at hnth
private theorem case_10719 : ∃ p : ℕ, p < 10719 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10719 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10719 - 1 : ℕ) = 10718 by rfl, nth_n_10719]
  exact p_lg_12801338569
private theorem cnt_n_10720 : Nat.count Nat.Prime 113147 = 10719 := by
  have hr : countRange 113143 4 = 1 := by decide
  rw [show (113147 : ℕ) = 113143 + 4 by rfl, count_add_eq 113143 4 (by omega), cnt_n_10719, hr]
private theorem nth_n_10720 : Nat.nth Nat.Prime 10719 = 113147 := by
  have hq : Nat.Prime 113147 := (prime_iff_coprime_W337 113147 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10720] at hnth
private theorem case_10720 : ∃ p : ℕ, p < 10720 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10720 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10720 - 1 : ℕ) = 10719 by rfl, nth_n_10720]
  exact p_lg_12802243897
private theorem cnt_n_10721 : Nat.count Nat.Prime 113149 = 10720 := by
  have hr : countRange 113147 2 = 1 := by decide
  rw [show (113149 : ℕ) = 113147 + 2 by rfl, count_add_eq 113147 2 (by omega), cnt_n_10720, hr]
private theorem nth_n_10721 : Nat.nth Nat.Prime 10720 = 113149 := by
  have hq : Nat.Prime 113149 := (prime_iff_coprime_W337 113149 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10721] at hnth
private theorem case_10721 : ∃ p : ℕ, p < 10721 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10721 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10721 - 1 : ℕ) = 10720 by rfl, nth_n_10721]
  exact p_lg_12802772929
private theorem cnt_n_10722 : Nat.count Nat.Prime 113153 = 10721 := by
  have hr : countRange 113149 4 = 1 := by decide
  rw [show (113153 : ℕ) = 113149 + 4 by rfl, count_add_eq 113149 4 (by omega), cnt_n_10721, hr]
private theorem nth_n_10722 : Nat.nth Nat.Prime 10721 = 113153 := by
  have hq : Nat.Prime 113153 := (prime_iff_coprime_W337 113153 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10722] at hnth
private theorem case_10722 : ∃ p : ℕ, p < 10722 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10722 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10722 - 1 : ℕ) = 10721 by rfl, nth_n_10722]
  exact p_lg_12803602369
private theorem cnt_n_10723 : Nat.count Nat.Prime 113159 = 10722 := by
  have hr : countRange 113153 6 = 1 := by decide
  rw [show (113159 : ℕ) = 113153 + 6 by rfl, count_add_eq 113153 6 (by omega), cnt_n_10722, hr]
private theorem nth_n_10723 : Nat.nth Nat.Prime 10722 = 113159 := by
  have hq : Nat.Prime 113159 := (prime_iff_coprime_W337 113159 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10723] at hnth
private theorem case_10723 : ∃ p : ℕ, p < 10723 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10723 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10723 - 1 : ℕ) = 10722 by rfl, nth_n_10723]
  exact p_lg_12804991321
private theorem cnt_n_10724 : Nat.count Nat.Prime 113161 = 10723 := by
  have hr : countRange 113159 2 = 1 := by decide
  rw [show (113161 : ℕ) = 113159 + 2 by rfl, count_add_eq 113159 2 (by omega), cnt_n_10723, hr]
private theorem nth_n_10724 : Nat.nth Nat.Prime 10723 = 113161 := by
  have hq : Nat.Prime 113161 := (prime_iff_coprime_W337 113161 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10724] at hnth
private theorem case_10724 : ∃ p : ℕ, p < 10724 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10724 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10724 - 1 : ℕ) = 10723 by rfl, nth_n_10724]
  exact p_lg_12805412041
private theorem cnt_n_10725 : Nat.count Nat.Prime 113167 = 10724 := by
  have hr : countRange 113161 6 = 1 := by decide
  rw [show (113167 : ℕ) = 113161 + 6 by rfl, count_add_eq 113161 6 (by omega), cnt_n_10724, hr]
private theorem nth_n_10725 : Nat.nth Nat.Prime 10724 = 113167 := by
  have hq : Nat.Prime 113167 := (prime_iff_coprime_W337 113167 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10725] at hnth
private theorem case_10725 : ∃ p : ℕ, p < 10725 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10725 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10725 - 1 : ℕ) = 10724 by rfl, nth_n_10725]
  exact p_lg_12806770177
private theorem cnt_n_10726 : Nat.count Nat.Prime 113171 = 10725 := by
  have hr : countRange 113167 4 = 1 := by decide
  rw [show (113171 : ℕ) = 113167 + 4 by rfl, count_add_eq 113167 4 (by omega), cnt_n_10725, hr]
private theorem nth_n_10726 : Nat.nth Nat.Prime 10725 = 113171 := by
  have hq : Nat.Prime 113171 := (prime_iff_coprime_W337 113171 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10726] at hnth
private theorem case_10726 : ∃ p : ℕ, p < 10726 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10726 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10726 - 1 : ℕ) = 10725 by rfl, nth_n_10726]
  exact p_lg_12807678721
private theorem cnt_n_10727 : Nat.count Nat.Prime 113173 = 10726 := by
  have hr : countRange 113171 2 = 1 := by decide
  rw [show (113173 : ℕ) = 113171 + 2 by rfl, count_add_eq 113171 2 (by omega), cnt_n_10726, hr]
private theorem nth_n_10727 : Nat.nth Nat.Prime 10726 = 113173 := by
  have hq : Nat.Prime 113173 := (prime_iff_coprime_W337 113173 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10727] at hnth
private theorem case_10727 : ∃ p : ℕ, p < 10727 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10727 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10727 - 1 : ℕ) = 10726 by rfl, nth_n_10727]
  exact p_lg_12808127953
private theorem cnt_n_10728 : Nat.count Nat.Prime 113177 = 10727 := by
  have hr : countRange 113173 4 = 1 := by decide
  rw [show (113177 : ℕ) = 113173 + 4 by rfl, count_add_eq 113173 4 (by omega), cnt_n_10727, hr]
private theorem nth_n_10728 : Nat.nth Nat.Prime 10727 = 113177 := by
  have hq : Nat.Prime 113177 := (prime_iff_coprime_W337 113177 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10728] at hnth
private theorem case_10728 : ∃ p : ℕ, p < 10728 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10728 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10728 - 1 : ℕ) = 10727 by rfl, nth_n_10728]
  exact p_lg_12809033353
private theorem cnt_n_10729 : Nat.count Nat.Prime 113189 = 10728 := by
  have hr : countRange 113177 12 = 1 := by decide
  rw [show (113189 : ℕ) = 113177 + 12 by rfl, count_add_eq 113177 12 (by omega), cnt_n_10728, hr]
private theorem nth_n_10729 : Nat.nth Nat.Prime 10728 = 113189 := by
  have hq : Nat.Prime 113189 := (prime_iff_coprime_W337 113189 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10729] at hnth
private theorem case_10729 : ∃ p : ℕ, p < 10729 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10729 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10729 - 1 : ℕ) = 10728 by rfl, nth_n_10729]
  exact p_lg_12811754209
private theorem cnt_n_10730 : Nat.count Nat.Prime 113209 = 10729 := by
  have hr : countRange 113189 20 = 1 := by decide
  rw [show (113209 : ℕ) = 113189 + 20 by rfl, count_add_eq 113189 20 (by omega), cnt_n_10729, hr]
private theorem nth_n_10730 : Nat.nth Nat.Prime 10729 = 113209 := by
  have hq : Nat.Prime 113209 := (prime_iff_coprime_W337 113209 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10730] at hnth
private theorem case_10730 : ∃ p : ℕ, p < 10730 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10730 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10730 - 1 : ℕ) = 10729 by rfl, nth_n_10730]
  exact p_lg_12816282169
private theorem cnt_n_10731 : Nat.count Nat.Prime 113213 = 10730 := by
  have hr : countRange 113209 4 = 1 := by decide
  rw [show (113213 : ℕ) = 113209 + 4 by rfl, count_add_eq 113209 4 (by omega), cnt_n_10730, hr]
private theorem nth_n_10731 : Nat.nth Nat.Prime 10730 = 113213 := by
  have hq : Nat.Prime 113213 := (prime_iff_coprime_W337 113213 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10731] at hnth
private theorem case_10731 : ∃ p : ℕ, p < 10731 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10731 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10731 - 1 : ℕ) = 10730 by rfl, nth_n_10731]
  exact p_lg_12817183657
private theorem cnt_n_10732 : Nat.count Nat.Prime 113227 = 10731 := by
  have hr : countRange 113213 14 = 1 := by decide
  rw [show (113227 : ℕ) = 113213 + 14 by rfl, count_add_eq 113213 14 (by omega), cnt_n_10731, hr]
private theorem nth_n_10732 : Nat.nth Nat.Prime 10731 = 113227 := by
  have hq : Nat.Prime 113227 := (prime_iff_coprime_W337 113227 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10732] at hnth
private theorem case_10732 : ∃ p : ℕ, p < 10732 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10732 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10732 - 1 : ℕ) = 10731 by rfl, nth_n_10732]
  exact p_lg_12820369657
private theorem cnt_n_10733 : Nat.count Nat.Prime 113233 = 10732 := by
  have hr : countRange 113227 6 = 1 := by decide
  rw [show (113233 : ℕ) = 113227 + 6 by rfl, count_add_eq 113227 6 (by omega), cnt_n_10732, hr]
private theorem nth_n_10733 : Nat.nth Nat.Prime 10732 = 113233 := by
  have hq : Nat.Prime 113233 := (prime_iff_coprime_W337 113233 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10733] at hnth
private theorem case_10733 : ∃ p : ℕ, p < 10733 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10733 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10733 - 1 : ℕ) = 10732 by rfl, nth_n_10733]
  exact p_lg_12821713249
private theorem cnt_n_10734 : Nat.count Nat.Prime 113279 = 10733 := by
  have hr : countRange 113233 46 = 1 := by decide
  rw [show (113279 : ℕ) = 113233 + 46 by rfl, count_add_eq 113233 46 (by omega), cnt_n_10733, hr]
private theorem nth_n_10734 : Nat.nth Nat.Prime 10733 = 113279 := by
  have hq : Nat.Prime 113279 := (prime_iff_coprime_W337 113279 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10734] at hnth
private theorem case_10734 : ∃ p : ℕ, p < 10734 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10734 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10734 - 1 : ℕ) = 10733 by rfl, nth_n_10734]
  exact p_lg_12832132129
private theorem cnt_n_10735 : Nat.count Nat.Prime 113287 = 10734 := by
  have hr : countRange 113279 8 = 1 := by decide
  rw [show (113287 : ℕ) = 113279 + 8 by rfl, count_add_eq 113279 8 (by omega), cnt_n_10734, hr]
private theorem nth_n_10735 : Nat.nth Nat.Prime 10734 = 113287 := by
  have hq : Nat.Prime 113287 := (prime_iff_coprime_W337 113287 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10735] at hnth
private theorem case_10735 : ∃ p : ℕ, p < 10735 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10735 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10735 - 1 : ℕ) = 10734 by rfl, nth_n_10735]
  exact p_lg_12833947849
private theorem cnt_n_10736 : Nat.count Nat.Prime 113327 = 10735 := by
  have hr : countRange 113287 40 = 1 := by decide
  rw [show (113327 : ℕ) = 113287 + 40 by rfl, count_add_eq 113287 40 (by omega), cnt_n_10735, hr]
private theorem nth_n_10736 : Nat.nth Nat.Prime 10735 = 113327 := by
  have hq : Nat.Prime 113327 := (prime_iff_coprime_W337 113327 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10736] at hnth
private theorem case_10736 : ∃ p : ℕ, p < 10736 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10736 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10736 - 1 : ℕ) = 10735 by rfl, nth_n_10736]
  exact p_lg_12843008953
private theorem cnt_n_10737 : Nat.count Nat.Prime 113329 = 10736 := by
  have hr : countRange 113327 2 = 1 := by decide
  rw [show (113329 : ℕ) = 113327 + 2 by rfl, count_add_eq 113327 2 (by omega), cnt_n_10736, hr]
private theorem nth_n_10737 : Nat.nth Nat.Prime 10736 = 113329 := by
  have hq : Nat.Prime 113329 := (prime_iff_coprime_W337 113329 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10737] at hnth
private theorem case_10737 : ∃ p : ℕ, p < 10737 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10737 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10737 - 1 : ℕ) = 10736 by rfl, nth_n_10737]
  exact p_lg_12843463921
private theorem cnt_n_10738 : Nat.count Nat.Prime 113341 = 10737 := by
  have hr : countRange 113329 12 = 1 := by decide
  rw [show (113341 : ℕ) = 113329 + 12 by rfl, count_add_eq 113329 12 (by omega), cnt_n_10737, hr]
private theorem nth_n_10738 : Nat.nth Nat.Prime 10737 = 113341 := by
  have hq : Nat.Prime 113341 := (prime_iff_coprime_W337 113341 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10738] at hnth
private theorem case_10738 : ∃ p : ℕ, p < 10738 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10738 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10738 - 1 : ℕ) = 10737 by rfl, nth_n_10738]
  exact p_lg_12846183241
private theorem cnt_n_10739 : Nat.count Nat.Prime 113357 = 10738 := by
  have hr : countRange 113341 16 = 1 := by decide
  rw [show (113357 : ℕ) = 113341 + 16 by rfl, count_add_eq 113341 16 (by omega), cnt_n_10738, hr]
private theorem nth_n_10739 : Nat.nth Nat.Prime 10738 = 113357 := by
  have hq : Nat.Prime 113357 := (prime_iff_coprime_W337 113357 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10739] at hnth
private theorem case_10739 : ∃ p : ℕ, p < 10739 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10739 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10739 - 1 : ℕ) = 10738 by rfl, nth_n_10739]
  exact p_lg_12849812929
private theorem cnt_n_10740 : Nat.count Nat.Prime 113359 = 10739 := by
  have hr : countRange 113357 2 = 1 := by decide
  rw [show (113359 : ℕ) = 113357 + 2 by rfl, count_add_eq 113357 2 (by omega), cnt_n_10739, hr]
private theorem nth_n_10740 : Nat.nth Nat.Prime 10739 = 113359 := by
  have hq : Nat.Prime 113359 := (prime_iff_coprime_W337 113359 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10740] at hnth
private theorem case_10740 : ∃ p : ℕ, p < 10740 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10740 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10740 - 1 : ℕ) = 10739 by rfl, nth_n_10740]
  exact p_lg_12850264561
private theorem cnt_n_10741 : Nat.count Nat.Prime 113363 = 10740 := by
  have hr : countRange 113359 4 = 1 := by decide
  rw [show (113363 : ℕ) = 113359 + 4 by rfl, count_add_eq 113359 4 (by omega), cnt_n_10740, hr]
private theorem nth_n_10741 : Nat.nth Nat.Prime 10740 = 113363 := by
  have hq : Nat.Prime 113363 := (prime_iff_coprime_W337 113363 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10741] at hnth
private theorem case_10741 : ∃ p : ℕ, p < 10741 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10741 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10741 - 1 : ℕ) = 10740 by rfl, nth_n_10741]
  exact p_lg_12851169889
private theorem cnt_n_10742 : Nat.count Nat.Prime 113371 = 10741 := by
  have hr : countRange 113363 8 = 1 := by decide
  rw [show (113371 : ℕ) = 113363 + 8 by rfl, count_add_eq 113363 8 (by omega), cnt_n_10741, hr]
private theorem nth_n_10742 : Nat.nth Nat.Prime 10741 = 113371 := by
  have hq : Nat.Prime 113371 := (prime_iff_coprime_W337 113371 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10742] at hnth
private theorem case_10742 : ∃ p : ℕ, p < 10742 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10742 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10742 - 1 : ℕ) = 10741 by rfl, nth_n_10742]
  exact p_lg_12852995521
private theorem cnt_n_10743 : Nat.count Nat.Prime 113381 = 10742 := by
  have hr : countRange 113371 10 = 1 := by decide
  rw [show (113381 : ℕ) = 113371 + 10 by rfl, count_add_eq 113371 10 (by omega), cnt_n_10742, hr]
private theorem nth_n_10743 : Nat.nth Nat.Prime 10742 = 113381 := by
  have hq : Nat.Prime 113381 := (prime_iff_coprime_W337 113381 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10743] at hnth
private theorem case_10743 : ∃ p : ℕ, p < 10743 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10743 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10743 - 1 : ℕ) = 10742 by rfl, nth_n_10743]
  exact p_lg_12855255649
private theorem cnt_n_10744 : Nat.count Nat.Prime 113383 = 10743 := by
  have hr : countRange 113381 2 = 1 := by decide
  rw [show (113383 : ℕ) = 113381 + 2 by rfl, count_add_eq 113381 2 (by omega), cnt_n_10743, hr]
private theorem nth_n_10744 : Nat.nth Nat.Prime 10743 = 113383 := by
  have hq : Nat.Prime 113383 := (prime_iff_coprime_W337 113383 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10744] at hnth
private theorem case_10744 : ∃ p : ℕ, p < 10744 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10744 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10744 - 1 : ℕ) = 10743 by rfl, nth_n_10744]
  exact p_lg_12855716569
private theorem cnt_n_10745 : Nat.count Nat.Prime 113417 = 10744 := by
  have hr : countRange 113383 34 = 1 := by decide
  rw [show (113417 : ℕ) = 113383 + 34 by rfl, count_add_eq 113383 34 (by omega), cnt_n_10744, hr]
private theorem nth_n_10745 : Nat.nth Nat.Prime 10744 = 113417 := by
  have hq : Nat.Prime 113417 := (prime_iff_coprime_W337 113417 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10745] at hnth
private theorem case_10745 : ∃ p : ℕ, p < 10745 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10745 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10745 - 1 : ℕ) = 10744 by rfl, nth_n_10745]
  exact p_lg_12863415913
private theorem cnt_n_10746 : Nat.count Nat.Prime 113437 = 10745 := by
  have hr : countRange 113417 20 = 1 := by decide
  rw [show (113437 : ℕ) = 113417 + 20 by rfl, count_add_eq 113417 20 (by omega), cnt_n_10745, hr]
private theorem nth_n_10746 : Nat.nth Nat.Prime 10745 = 113437 := by
  have hq : Nat.Prime 113437 := (prime_iff_coprime_W337 113437 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10746] at hnth
private theorem case_10746 : ∃ p : ℕ, p < 10746 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10746 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10746 - 1 : ℕ) = 10745 by rfl, nth_n_10746]
  exact p_lg_12867953929
private theorem cnt_n_10747 : Nat.count Nat.Prime 113453 = 10746 := by
  have hr : countRange 113437 16 = 1 := by decide
  rw [show (113453 : ℕ) = 113437 + 16 by rfl, count_add_eq 113437 16 (by omega), cnt_n_10746, hr]
private theorem nth_n_10747 : Nat.nth Nat.Prime 10746 = 113453 := by
  have hq : Nat.Prime 113453 := (prime_iff_coprime_W337 113453 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10747] at hnth
private theorem case_10747 : ∃ p : ℕ, p < 10747 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10747 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10747 - 1 : ℕ) = 10746 by rfl, nth_n_10747]
  exact p_lg_12871584169
private theorem cnt_n_10748 : Nat.count Nat.Prime 113467 = 10747 := by
  have hr : countRange 113453 14 = 1 := by decide
  rw [show (113467 : ℕ) = 113453 + 14 by rfl, count_add_eq 113453 14 (by omega), cnt_n_10747, hr]
private theorem nth_n_10748 : Nat.nth Nat.Prime 10747 = 113467 := by
  have hq : Nat.Prime 113467 := (prime_iff_coprime_W337 113467 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10748] at hnth
private theorem case_10748 : ∃ p : ℕ, p < 10748 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10748 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10748 - 1 : ℕ) = 10747 by rfl, nth_n_10748]
  exact p_lg_12874761769
private theorem cnt_n_10749 : Nat.count Nat.Prime 113489 = 10748 := by
  have hr : countRange 113467 22 = 1 := by decide
  rw [show (113489 : ℕ) = 113467 + 22 by rfl, count_add_eq 113467 22 (by omega), cnt_n_10748, hr]
private theorem nth_n_10749 : Nat.nth Nat.Prime 10748 = 113489 := by
  have hq : Nat.Prime 113489 := (prime_iff_coprime_W337 113489 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10749] at hnth
private theorem case_10749 : ∃ p : ℕ, p < 10749 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10749 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10749 - 1 : ℕ) = 10748 by rfl, nth_n_10749]
  exact p_lg_12879777769
private theorem cnt_n_10750 : Nat.count Nat.Prime 113497 = 10749 := by
  have hr : countRange 113489 8 = 1 := by decide
  rw [show (113497 : ℕ) = 113489 + 8 by rfl, count_add_eq 113489 8 (by omega), cnt_n_10749, hr]
private theorem nth_n_10750 : Nat.nth Nat.Prime 10749 = 113497 := by
  have hq : Nat.Prime 113497 := (prime_iff_coprime_W337 113497 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10750] at hnth
private theorem case_10750 : ∃ p : ℕ, p < 10750 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10750 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10750 - 1 : ℕ) = 10749 by rfl, nth_n_10750]
  exact p_lg_12881580889
private theorem cnt_n_10751 : Nat.count Nat.Prime 113501 = 10750 := by
  have hr : countRange 113497 4 = 1 := by decide
  rw [show (113501 : ℕ) = 113497 + 4 by rfl, count_add_eq 113497 4 (by omega), cnt_n_10750, hr]
private theorem nth_n_10751 : Nat.nth Nat.Prime 10750 = 113501 := by
  have hq : Nat.Prime 113501 := (prime_iff_coprime_W337 113501 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10751] at hnth
private theorem case_10751 : ∃ p : ℕ, p < 10751 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10751 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10751 - 1 : ℕ) = 10750 by rfl, nth_n_10751]
  exact p_lg_12882477961
private theorem cnt_n_10752 : Nat.count Nat.Prime 113513 = 10751 := by
  have hr : countRange 113501 12 = 1 := by decide
  rw [show (113513 : ℕ) = 113501 + 12 by rfl, count_add_eq 113501 12 (by omega), cnt_n_10751, hr]
private theorem nth_n_10752 : Nat.nth Nat.Prime 10751 = 113513 := by
  have hq : Nat.Prime 113513 := (prime_iff_coprime_W337 113513 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10752] at hnth
private theorem case_10752 : ∃ p : ℕ, p < 10752 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10752 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10752 - 1 : ℕ) = 10751 by rfl, nth_n_10752]
  exact p_lg_12885204649
private theorem cnt_n_10753 : Nat.count Nat.Prime 113537 = 10752 := by
  have hr : countRange 113513 24 = 1 := by decide
  rw [show (113537 : ℕ) = 113513 + 24 by rfl, count_add_eq 113513 24 (by omega), cnt_n_10752, hr]
private theorem nth_n_10753 : Nat.nth Nat.Prime 10752 = 113537 := by
  have hq : Nat.Prime 113537 := (prime_iff_coprime_W337 113537 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10753] at hnth
private theorem case_10753 : ∃ p : ℕ, p < 10753 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10753 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10753 - 1 : ℕ) = 10752 by rfl, nth_n_10753]
  exact p_lg_12890650393
private theorem cnt_n_10754 : Nat.count Nat.Prime 113539 = 10753 := by
  have hr : countRange 113537 2 = 1 := by decide
  rw [show (113539 : ℕ) = 113537 + 2 by rfl, count_add_eq 113537 2 (by omega), cnt_n_10753, hr]
private theorem nth_n_10754 : Nat.nth Nat.Prime 10753 = 113539 := by
  have hq : Nat.Prime 113539 := (prime_iff_coprime_W337 113539 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10754] at hnth
private theorem case_10754 : ∃ p : ℕ, p < 10754 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10754 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10754 - 1 : ℕ) = 10753 by rfl, nth_n_10754]
  exact p_lg_12891106201
private theorem cnt_n_10755 : Nat.count Nat.Prime 113557 = 10754 := by
  have hr : countRange 113539 18 = 1 := by decide
  rw [show (113557 : ℕ) = 113539 + 18 by rfl, count_add_eq 113539 18 (by omega), cnt_n_10754, hr]
private theorem nth_n_10755 : Nat.nth Nat.Prime 10754 = 113557 := by
  have hq : Nat.Prime 113557 := (prime_iff_coprime_W337 113557 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10755] at hnth
private theorem case_10755 : ∃ p : ℕ, p < 10755 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10755 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10755 - 1 : ℕ) = 10754 by rfl, nth_n_10755]
  exact p_lg_12895196737
private theorem cnt_n_10756 : Nat.count Nat.Prime 113567 = 10755 := by
  have hr : countRange 113557 10 = 1 := by decide
  rw [show (113567 : ℕ) = 113557 + 10 by rfl, count_add_eq 113557 10 (by omega), cnt_n_10755, hr]
private theorem nth_n_10756 : Nat.nth Nat.Prime 10755 = 113567 := by
  have hq : Nat.Prime 113567 := (prime_iff_coprime_W337 113567 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10756] at hnth
private theorem case_10756 : ∃ p : ℕ, p < 10756 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10756 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10756 - 1 : ℕ) = 10755 by rfl, nth_n_10756]
  exact p_lg_12897463609
private theorem cnt_n_10757 : Nat.count Nat.Prime 113591 = 10756 := by
  have hr : countRange 113567 24 = 1 := by decide
  rw [show (113591 : ℕ) = 113567 + 24 by rfl, count_add_eq 113567 24 (by omega), cnt_n_10756, hr]
private theorem nth_n_10757 : Nat.nth Nat.Prime 10756 = 113591 := by
  have hq : Nat.Prime 113591 := (prime_iff_coprime_W337 113591 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10757] at hnth
private theorem case_10757 : ∃ p : ℕ, p < 10757 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10757 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10757 - 1 : ℕ) = 10756 by rfl, nth_n_10757]
  exact p_lg_12902915401
private theorem cnt_n_10758 : Nat.count Nat.Prime 113621 = 10757 := by
  have hr : countRange 113591 30 = 1 := by decide
  rw [show (113621 : ℕ) = 113591 + 30 by rfl, count_add_eq 113591 30 (by omega), cnt_n_10757, hr]
private theorem nth_n_10758 : Nat.nth Nat.Prime 10757 = 113621 := by
  have hq : Nat.Prime 113621 := (prime_iff_coprime_W337 113621 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10758] at hnth
private theorem case_10758 : ∃ p : ℕ, p < 10758 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10758 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10758 - 1 : ℕ) = 10757 by rfl, nth_n_10758]
  exact p_lg_12909731929
private theorem cnt_n_10759 : Nat.count Nat.Prime 113623 = 10758 := by
  have hr : countRange 113621 2 = 1 := by decide
  rw [show (113623 : ℕ) = 113621 + 2 by rfl, count_add_eq 113621 2 (by omega), cnt_n_10758, hr]
private theorem nth_n_10759 : Nat.nth Nat.Prime 10758 = 113623 := by
  have hq : Nat.Prime 113623 := (prime_iff_coprime_W337 113623 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10759] at hnth
private theorem case_10759 : ∃ p : ℕ, p < 10759 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10759 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10759 - 1 : ℕ) = 10758 by rfl, nth_n_10759]
  exact p_lg_12910186153
private theorem cnt_n_10760 : Nat.count Nat.Prime 113647 = 10759 := by
  have hr : countRange 113623 24 = 1 := by decide
  rw [show (113647 : ℕ) = 113623 + 24 by rfl, count_add_eq 113623 24 (by omega), cnt_n_10759, hr]
private theorem nth_n_10760 : Nat.nth Nat.Prime 10759 = 113647 := by
  have hq : Nat.Prime 113647 := (prime_iff_coprime_W337 113647 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10760] at hnth
private theorem case_10760 : ∃ p : ℕ, p < 10760 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10760 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10760 - 1 : ℕ) = 10759 by rfl, nth_n_10760]
  exact p_lg_12915640729
private theorem cnt_n_10761 : Nat.count Nat.Prime 113657 = 10760 := by
  have hr : countRange 113647 10 = 1 := by decide
  rw [show (113657 : ℕ) = 113647 + 10 by rfl, count_add_eq 113647 10 (by omega), cnt_n_10760, hr]
private theorem nth_n_10761 : Nat.nth Nat.Prime 10760 = 113657 := by
  have hq : Nat.Prime 113657 := (prime_iff_coprime_W337 113657 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10761] at hnth
private theorem case_10761 : ∃ p : ℕ, p < 10761 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10761 - 1) ^ 2 - 1) := by
  refine ⟨73, by omega, prime_p_73, ?_⟩
  rw [nth_p_73, show (10761 - 1 : ℕ) = 10760 by rfl, nth_n_10761]
  exact p_lg_12918048337
private theorem cnt_n_10762 : Nat.count Nat.Prime 113683 = 10761 := by
  have hr : countRange 113657 26 = 1 := by decide
  rw [show (113683 : ℕ) = 113657 + 26 by rfl, count_add_eq 113657 26 (by omega), cnt_n_10761, hr]
private theorem nth_n_10762 : Nat.nth Nat.Prime 10761 = 113683 := by
  have hq : Nat.Prime 113683 := (prime_iff_coprime_W337 113683 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10762] at hnth
private theorem case_10762 : ∃ p : ℕ, p < 10762 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10762 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10762 - 1 : ℕ) = 10761 by rfl, nth_n_10762]
  exact p_lg_12923824513
private theorem cnt_n_10763 : Nat.count Nat.Prime 113717 = 10762 := by
  have hr : countRange 113683 34 = 1 := by decide
  rw [show (113717 : ℕ) = 113683 + 34 by rfl, count_add_eq 113683 34 (by omega), cnt_n_10762, hr]
private theorem nth_n_10763 : Nat.nth Nat.Prime 10762 = 113717 := by
  have hq : Nat.Prime 113717 := (prime_iff_coprime_W337 113717 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10763] at hnth
private theorem case_10763 : ∃ p : ℕ, p < 10763 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10763 - 1) ^ 2 - 1) := by
  refine ⟨439, by omega, prime_p_439, ?_⟩
  rw [nth_p_439, show (10763 - 1 : ℕ) = 10762 by rfl, nth_n_10763]
  exact p_lg_12940962577
private theorem cnt_n_10764 : Nat.count Nat.Prime 113719 = 10763 := by
  have hr : countRange 113717 2 = 1 := by decide
  rw [show (113719 : ℕ) = 113717 + 2 by rfl, count_add_eq 113717 2 (by omega), cnt_n_10763, hr]
private theorem nth_n_10764 : Nat.nth Nat.Prime 10763 = 113719 := by
  have hq : Nat.Prime 113719 := (prime_iff_coprime_W337 113719 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10764] at hnth
private theorem case_10764 : ∃ p : ℕ, p < 10764 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10764 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10764 - 1 : ℕ) = 10763 by rfl, nth_n_10764]
  exact p_lg_12932012641
private theorem cnt_n_10765 : Nat.count Nat.Prime 113723 = 10764 := by
  have hr : countRange 113719 4 = 1 := by decide
  rw [show (113723 : ℕ) = 113719 + 4 by rfl, count_add_eq 113719 4 (by omega), cnt_n_10764, hr]
private theorem nth_n_10765 : Nat.nth Nat.Prime 10764 = 113723 := by
  have hq : Nat.Prime 113723 := (prime_iff_coprime_W337 113723 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10765] at hnth
private theorem case_10765 : ∃ p : ℕ, p < 10765 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10765 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10765 - 1 : ℕ) = 10764 by rfl, nth_n_10765]
  exact p_lg_12932920753
private theorem cnt_n_10766 : Nat.count Nat.Prime 113731 = 10765 := by
  have hr : countRange 113723 8 = 1 := by decide
  rw [show (113731 : ℕ) = 113723 + 8 by rfl, count_add_eq 113723 8 (by omega), cnt_n_10765, hr]
private theorem nth_n_10766 : Nat.nth Nat.Prime 10765 = 113731 := by
  have hq : Nat.Prime 113731 := (prime_iff_coprime_W337 113731 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10766] at hnth
private theorem case_10766 : ∃ p : ℕ, p < 10766 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10766 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10766 - 1 : ℕ) = 10765 by rfl, nth_n_10766]
  exact p_lg_12934765009
private theorem cnt_n_10767 : Nat.count Nat.Prime 113749 = 10766 := by
  have hr : countRange 113731 18 = 1 := by decide
  rw [show (113749 : ℕ) = 113731 + 18 by rfl, count_add_eq 113731 18 (by omega), cnt_n_10766, hr]
private theorem nth_n_10767 : Nat.nth Nat.Prime 10766 = 113749 := by
  have hq : Nat.Prime 113749 := (prime_iff_coprime_W337 113749 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10767] at hnth
private theorem case_10767 : ∃ p : ℕ, p < 10767 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10767 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10767 - 1 : ℕ) = 10766 by rfl, nth_n_10767]
  exact p_lg_12938859649
private theorem cnt_n_10768 : Nat.count Nat.Prime 113759 = 10767 := by
  have hr : countRange 113749 10 = 1 := by decide
  rw [show (113759 : ℕ) = 113749 + 10 by rfl, count_add_eq 113749 10 (by omega), cnt_n_10767, hr]
private theorem nth_n_10768 : Nat.nth Nat.Prime 10767 = 113759 := by
  have hq : Nat.Prime 113759 := (prime_iff_coprime_W337 113759 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10768] at hnth
private theorem case_10768 : ∃ p : ℕ, p < 10768 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10768 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10768 - 1 : ℕ) = 10767 by rfl, nth_n_10768]
  exact p_lg_12941110201
private theorem cnt_n_10769 : Nat.count Nat.Prime 113761 = 10768 := by
  have hr : countRange 113759 2 = 1 := by decide
  rw [show (113761 : ℕ) = 113759 + 2 by rfl, count_add_eq 113759 2 (by omega), cnt_n_10768, hr]
private theorem nth_n_10769 : Nat.nth Nat.Prime 10768 = 113761 := by
  have hq : Nat.Prime 113761 := (prime_iff_coprime_W337 113761 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10769] at hnth
private theorem case_10769 : ∃ p : ℕ, p < 10769 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10769 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10769 - 1 : ℕ) = 10768 by rfl, nth_n_10769]
  exact p_lg_12941565409
private theorem cnt_n_10770 : Nat.count Nat.Prime 113777 = 10769 := by
  have hr : countRange 113761 16 = 1 := by decide
  rw [show (113777 : ℕ) = 113761 + 16 by rfl, count_add_eq 113761 16 (by omega), cnt_n_10769, hr]
private theorem nth_n_10770 : Nat.nth Nat.Prime 10769 = 113777 := by
  have hq : Nat.Prime 113777 := (prime_iff_coprime_W337 113777 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10770] at hnth
private theorem case_10770 : ∃ p : ℕ, p < 10770 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10770 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10770 - 1 : ℕ) = 10769 by rfl, nth_n_10770]
  exact p_lg_12945206689
private theorem cnt_n_10771 : Nat.count Nat.Prime 113779 = 10770 := by
  have hr : countRange 113777 2 = 1 := by decide
  rw [show (113779 : ℕ) = 113777 + 2 by rfl, count_add_eq 113777 2 (by omega), cnt_n_10770, hr]
private theorem nth_n_10771 : Nat.nth Nat.Prime 10770 = 113779 := by
  have hq : Nat.Prime 113779 := (prime_iff_coprime_W337 113779 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10771] at hnth
private theorem case_10771 : ∃ p : ℕ, p < 10771 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10771 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10771 - 1 : ℕ) = 10770 by rfl, nth_n_10771]
  exact p_lg_12945661129
private theorem cnt_n_10772 : Nat.count Nat.Prime 113783 = 10771 := by
  have hr : countRange 113779 4 = 1 := by decide
  rw [show (113783 : ℕ) = 113779 + 4 by rfl, count_add_eq 113779 4 (by omega), cnt_n_10771, hr]
private theorem nth_n_10772 : Nat.nth Nat.Prime 10771 = 113783 := by
  have hq : Nat.Prime 113783 := (prime_iff_coprime_W337 113783 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10772] at hnth
private theorem case_10772 : ∃ p : ℕ, p < 10772 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10772 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10772 - 1 : ℕ) = 10771 by rfl, nth_n_10772]
  exact p_lg_12946587217
private theorem cnt_n_10773 : Nat.count Nat.Prime 113797 = 10772 := by
  have hr : countRange 113783 14 = 1 := by decide
  rw [show (113797 : ℕ) = 113783 + 14 by rfl, count_add_eq 113783 14 (by omega), cnt_n_10772, hr]
private theorem nth_n_10773 : Nat.nth Nat.Prime 10772 = 113797 := by
  have hq : Nat.Prime 113797 := (prime_iff_coprime_W337 113797 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10773] at hnth
private theorem case_10773 : ∃ p : ℕ, p < 10773 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10773 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10773 - 1 : ℕ) = 10772 by rfl, nth_n_10773]
  exact p_lg_12949757329
private theorem cnt_n_10774 : Nat.count Nat.Prime 113809 = 10773 := by
  have hr : countRange 113797 12 = 1 := by decide
  rw [show (113809 : ℕ) = 113797 + 12 by rfl, count_add_eq 113797 12 (by omega), cnt_n_10773, hr]
private theorem nth_n_10774 : Nat.nth Nat.Prime 10773 = 113809 := by
  have hq : Nat.Prime 113809 := (prime_iff_coprime_W337 113809 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10774] at hnth
private theorem case_10774 : ∃ p : ℕ, p < 10774 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10774 - 1) ^ 2 - 1) := by
  refine ⟨103, by omega, prime_p_103, ?_⟩
  rw [nth_p_103, show (10774 - 1 : ℕ) = 10773 by rfl, nth_n_10774]
  exact p_lg_12952805449
private theorem cnt_n_10775 : Nat.count Nat.Prime 113819 = 10774 := by
  have hr : countRange 113809 10 = 1 := by decide
  rw [show (113819 : ℕ) = 113809 + 10 by rfl, count_add_eq 113809 10 (by omega), cnt_n_10774, hr]
private theorem nth_n_10775 : Nat.nth Nat.Prime 10774 = 113819 := by
  have hq : Nat.Prime 113819 := (prime_iff_coprime_W337 113819 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10775] at hnth
private theorem case_10775 : ∃ p : ℕ, p < 10775 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10775 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10775 - 1 : ℕ) = 10774 by rfl, nth_n_10775]
  exact p_lg_12954765049
private theorem cnt_n_10776 : Nat.count Nat.Prime 113837 = 10775 := by
  have hr : countRange 113819 18 = 1 := by decide
  rw [show (113837 : ℕ) = 113819 + 18 by rfl, count_add_eq 113819 18 (by omega), cnt_n_10775, hr]
private theorem nth_n_10776 : Nat.nth Nat.Prime 10775 = 113837 := by
  have hq : Nat.Prime 113837 := (prime_iff_coprime_W337 113837 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10776] at hnth
private theorem case_10776 : ∃ p : ℕ, p < 10776 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10776 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10776 - 1 : ℕ) = 10775 by rfl, nth_n_10776]
  exact p_lg_12958867057
private theorem cnt_n_10777 : Nat.count Nat.Prime 113843 = 10776 := by
  have hr : countRange 113837 6 = 1 := by decide
  rw [show (113843 : ℕ) = 113837 + 6 by rfl, count_add_eq 113837 6 (by omega), cnt_n_10776, hr]
private theorem nth_n_10777 : Nat.nth Nat.Prime 10776 = 113843 := by
  have hq : Nat.Prime 113843 := (prime_iff_coprime_W337 113843 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10777] at hnth
private theorem case_10777 : ∃ p : ℕ, p < 10777 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10777 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10777 - 1 : ℕ) = 10776 by rfl, nth_n_10777]
  exact p_lg_12960228769
private theorem cnt_n_10778 : Nat.count Nat.Prime 113891 = 10777 := by
  have hr : countRange 113843 48 = 1 := by decide
  rw [show (113891 : ℕ) = 113843 + 48 by rfl, count_add_eq 113843 48 (by omega), cnt_n_10777, hr]
private theorem nth_n_10778 : Nat.nth Nat.Prime 10777 = 113891 := by
  have hq : Nat.Prime 113891 := (prime_iff_coprime_W337 113891 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10778] at hnth
private theorem case_10778 : ∃ p : ℕ, p < 10778 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10778 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10778 - 1 : ℕ) = 10777 by rfl, nth_n_10778]
  exact p_lg_12971161561
private theorem cnt_n_10779 : Nat.count Nat.Prime 113899 = 10778 := by
  have hr : countRange 113891 8 = 1 := by decide
  rw [show (113899 : ℕ) = 113891 + 8 by rfl, count_add_eq 113891 8 (by omega), cnt_n_10778, hr]
private theorem nth_n_10779 : Nat.nth Nat.Prime 10778 = 113899 := by
  have hq : Nat.Prime 113899 := (prime_iff_coprime_W337 113899 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10779] at hnth
private theorem case_10779 : ∃ p : ℕ, p < 10779 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10779 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10779 - 1 : ℕ) = 10778 by rfl, nth_n_10779]
  exact p_lg_12972994081
private theorem cnt_n_10780 : Nat.count Nat.Prime 113903 = 10779 := by
  have hr : countRange 113899 4 = 1 := by decide
  rw [show (113903 : ℕ) = 113899 + 4 by rfl, count_add_eq 113899 4 (by omega), cnt_n_10779, hr]
private theorem nth_n_10780 : Nat.nth Nat.Prime 10779 = 113903 := by
  have hq : Nat.Prime 113903 := (prime_iff_coprime_W337 113903 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10780] at hnth
private theorem case_10780 : ∃ p : ℕ, p < 10780 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10780 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10780 - 1 : ℕ) = 10779 by rfl, nth_n_10780]
  exact p_lg_12973893433
private theorem cnt_n_10781 : Nat.count Nat.Prime 113909 = 10780 := by
  have hr : countRange 113903 6 = 1 := by decide
  rw [show (113909 : ℕ) = 113903 + 6 by rfl, count_add_eq 113903 6 (by omega), cnt_n_10780, hr]
private theorem nth_n_10781 : Nat.nth Nat.Prime 10780 = 113909 := by
  have hq : Nat.Prime 113909 := (prime_iff_coprime_W337 113909 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10781] at hnth
private theorem case_10781 : ∃ p : ℕ, p < 10781 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10781 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10781 - 1 : ℕ) = 10780 by rfl, nth_n_10781]
  exact p_lg_12975261241
private theorem cnt_n_10782 : Nat.count Nat.Prime 113921 = 10781 := by
  have hr : countRange 113909 12 = 1 := by decide
  rw [show (113921 : ℕ) = 113909 + 12 by rfl, count_add_eq 113909 12 (by omega), cnt_n_10781, hr]
private theorem nth_n_10782 : Nat.nth Nat.Prime 10781 = 113921 := by
  have hq : Nat.Prime 113921 := (prime_iff_coprime_W337 113921 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10782] at hnth
private theorem case_10782 : ∃ p : ℕ, p < 10782 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10782 - 1) ^ 2 - 1) := by
  refine ⟨43, by omega, prime_p_43, ?_⟩
  rw [nth_p_43, show (10782 - 1 : ℕ) = 10781 by rfl, nth_n_10782]
  exact p_lg_12978030721
private theorem cnt_n_10783 : Nat.count Nat.Prime 113933 = 10782 := by
  have hr : countRange 113921 12 = 1 := by decide
  rw [show (113933 : ℕ) = 113921 + 12 by rfl, count_add_eq 113921 12 (by omega), cnt_n_10782, hr]
private theorem nth_n_10783 : Nat.nth Nat.Prime 10782 = 113933 := by
  have hq : Nat.Prime 113933 := (prime_iff_coprime_W337 113933 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10783] at hnth
private theorem case_10783 : ∃ p : ℕ, p < 10783 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10783 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10783 - 1 : ℕ) = 10782 by rfl, nth_n_10783]
  exact p_lg_12980728609
private theorem cnt_n_10784 : Nat.count Nat.Prime 113947 = 10783 := by
  have hr : countRange 113933 14 = 1 := by decide
  rw [show (113947 : ℕ) = 113933 + 14 by rfl, count_add_eq 113933 14 (by omega), cnt_n_10783, hr]
private theorem nth_n_10784 : Nat.nth Nat.Prime 10783 = 113947 := by
  have hq : Nat.Prime 113947 := (prime_iff_coprime_W337 113947 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10784] at hnth
private theorem case_10784 : ∃ p : ℕ, p < 10784 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10784 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10784 - 1 : ℕ) = 10783 by rfl, nth_n_10784]
  exact p_lg_12983918833
private theorem cnt_n_10785 : Nat.count Nat.Prime 113957 = 10784 := by
  have hr : countRange 113947 10 = 1 := by decide
  rw [show (113957 : ℕ) = 113947 + 10 by rfl, count_add_eq 113947 10 (by omega), cnt_n_10784, hr]
private theorem nth_n_10785 : Nat.nth Nat.Prime 10784 = 113957 := by
  have hq : Nat.Prime 113957 := (prime_iff_coprime_W337 113957 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10785] at hnth
private theorem case_10785 : ∃ p : ℕ, p < 10785 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10785 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10785 - 1 : ℕ) = 10784 by rfl, nth_n_10785]
  exact p_lg_12986199529
private theorem cnt_n_10786 : Nat.count Nat.Prime 113963 = 10785 := by
  have hr : countRange 113957 6 = 1 := by decide
  rw [show (113963 : ℕ) = 113957 + 6 by rfl, count_add_eq 113957 6 (by omega), cnt_n_10785, hr]
private theorem nth_n_10786 : Nat.nth Nat.Prime 10785 = 113963 := by
  have hq : Nat.Prime 113963 := (prime_iff_coprime_W337 113963 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10786] at hnth
private theorem case_10786 : ∃ p : ℕ, p < 10786 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10786 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10786 - 1 : ℕ) = 10785 by rfl, nth_n_10786]
  exact p_lg_12987569857
private theorem cnt_n_10787 : Nat.count Nat.Prime 113969 = 10786 := by
  have hr : countRange 113963 6 = 1 := by decide
  rw [show (113969 : ℕ) = 113963 + 6 by rfl, count_add_eq 113963 6 (by omega), cnt_n_10786, hr]
private theorem nth_n_10787 : Nat.nth Nat.Prime 10786 = 113969 := by
  have hq : Nat.Prime 113969 := (prime_iff_coprime_W337 113969 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10787] at hnth
private theorem case_10787 : ∃ p : ℕ, p < 10787 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10787 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10787 - 1 : ℕ) = 10786 by rfl, nth_n_10787]
  exact p_lg_12988933081
private theorem cnt_n_10788 : Nat.count Nat.Prime 113983 = 10787 := by
  have hr : countRange 113969 14 = 1 := by decide
  rw [show (113983 : ℕ) = 113969 + 14 by rfl, count_add_eq 113969 14 (by omega), cnt_n_10787, hr]
private theorem nth_n_10788 : Nat.nth Nat.Prime 10787 = 113983 := by
  have hq : Nat.Prime 113983 := (prime_iff_coprime_W337 113983 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10788] at hnth
private theorem case_10788 : ∃ p : ℕ, p < 10788 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10788 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10788 - 1 : ℕ) = 10787 by rfl, nth_n_10788]
  exact p_lg_12992124577
private theorem cnt_n_10789 : Nat.count Nat.Prime 113989 = 10788 := by
  have hr : countRange 113983 6 = 1 := by decide
  rw [show (113989 : ℕ) = 113983 + 6 by rfl, count_add_eq 113983 6 (by omega), cnt_n_10788, hr]
private theorem nth_n_10789 : Nat.nth Nat.Prime 10788 = 113989 := by
  have hq : Nat.Prime 113989 := (prime_iff_coprime_W337 113989 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10789] at hnth
private theorem case_10789 : ∃ p : ℕ, p < 10789 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10789 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10789 - 1 : ℕ) = 10788 by rfl, nth_n_10789]
  exact p_lg_12993493081
private theorem cnt_n_10790 : Nat.count Nat.Prime 114001 = 10789 := by
  have hr : countRange 113989 12 = 1 := by decide
  rw [show (114001 : ℕ) = 113989 + 12 by rfl, count_add_eq 113989 12 (by omega), cnt_n_10789, hr]
private theorem nth_n_10790 : Nat.nth Nat.Prime 10789 = 114001 := by
  have hq : Nat.Prime 114001 := (prime_iff_coprime_W337 114001 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10790] at hnth
private theorem case_10790 : ∃ p : ℕ, p < 10790 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10790 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10790 - 1 : ℕ) = 10789 by rfl, nth_n_10790]
  exact p_lg_12996239881
private theorem cnt_n_10791 : Nat.count Nat.Prime 114013 = 10790 := by
  have hr : countRange 114001 12 = 1 := by decide
  rw [show (114013 : ℕ) = 114001 + 12 by rfl, count_add_eq 114001 12 (by omega), cnt_n_10790, hr]
private theorem nth_n_10791 : Nat.nth Nat.Prime 10790 = 114013 := by
  have hq : Nat.Prime 114013 := (prime_iff_coprime_W337 114013 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10791] at hnth
private theorem case_10791 : ∃ p : ℕ, p < 10791 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10791 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10791 - 1 : ℕ) = 10790 by rfl, nth_n_10791]
  exact p_lg_12998968657
private theorem cnt_n_10792 : Nat.count Nat.Prime 114031 = 10791 := by
  have hr : countRange 114013 18 = 1 := by decide
  rw [show (114031 : ℕ) = 114013 + 18 by rfl, count_add_eq 114013 18 (by omega), cnt_n_10791, hr]
private theorem nth_n_10792 : Nat.nth Nat.Prime 10791 = 114031 := by
  have hq : Nat.Prime 114031 := (prime_iff_coprime_W337 114031 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10792] at hnth
private theorem case_10792 : ∃ p : ℕ, p < 10792 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10792 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10792 - 1 : ℕ) = 10791 by rfl, nth_n_10792]
  exact p_lg_13003069249
private theorem cnt_n_10793 : Nat.count Nat.Prime 114041 = 10792 := by
  have hr : countRange 114031 10 = 1 := by decide
  rw [show (114041 : ℕ) = 114031 + 10 by rfl, count_add_eq 114031 10 (by omega), cnt_n_10792, hr]
private theorem nth_n_10793 : Nat.nth Nat.Prime 10792 = 114041 := by
  have hq : Nat.Prime 114041 := (prime_iff_coprime_W337 114041 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10793] at hnth
private theorem case_10793 : ∃ p : ℕ, p < 10793 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10793 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10793 - 1 : ℕ) = 10792 by rfl, nth_n_10793]
  exact p_lg_13005349801
private theorem cnt_n_10794 : Nat.count Nat.Prime 114043 = 10793 := by
  have hr : countRange 114041 2 = 1 := by decide
  rw [show (114043 : ℕ) = 114041 + 2 by rfl, count_add_eq 114041 2 (by omega), cnt_n_10793, hr]
private theorem nth_n_10794 : Nat.nth Nat.Prime 10793 = 114043 := by
  have hq : Nat.Prime 114043 := (prime_iff_coprime_W337 114043 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10794] at hnth
private theorem case_10794 : ∃ p : ℕ, p < 10794 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10794 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10794 - 1 : ℕ) = 10793 by rfl, nth_n_10794]
  exact p_lg_13005821977
private theorem cnt_n_10795 : Nat.count Nat.Prime 114067 = 10794 := by
  have hr : countRange 114043 24 = 1 := by decide
  rw [show (114067 : ℕ) = 114043 + 24 by rfl, count_add_eq 114043 24 (by omega), cnt_n_10794, hr]
private theorem nth_n_10795 : Nat.nth Nat.Prime 10794 = 114067 := by
  have hq : Nat.Prime 114067 := (prime_iff_coprime_W337 114067 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10795] at hnth
private theorem case_10795 : ∃ p : ℕ, p < 10795 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10795 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10795 - 1 : ℕ) = 10794 by rfl, nth_n_10795]
  exact p_lg_13011280609
private theorem cnt_n_10796 : Nat.count Nat.Prime 114073 = 10795 := by
  have hr : countRange 114067 6 = 1 := by decide
  rw [show (114073 : ℕ) = 114067 + 6 by rfl, count_add_eq 114067 6 (by omega), cnt_n_10795, hr]
private theorem nth_n_10796 : Nat.nth Nat.Prime 10795 = 114073 := by
  have hq : Nat.Prime 114073 := (prime_iff_coprime_W337 114073 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10796] at hnth
private theorem case_10796 : ∃ p : ℕ, p < 10796 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10796 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10796 - 1 : ℕ) = 10795 by rfl, nth_n_10796]
  exact p_lg_13012673977
private theorem cnt_n_10797 : Nat.count Nat.Prime 114077 = 10796 := by
  have hr : countRange 114073 4 = 1 := by decide
  rw [show (114077 : ℕ) = 114073 + 4 by rfl, count_add_eq 114073 4 (by omega), cnt_n_10796, hr]
private theorem nth_n_10797 : Nat.nth Nat.Prime 10796 = 114077 := by
  have hq : Nat.Prime 114077 := (prime_iff_coprime_W337 114077 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10797] at hnth
private theorem case_10797 : ∃ p : ℕ, p < 10797 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10797 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10797 - 1 : ℕ) = 10796 by rfl, nth_n_10797]
  exact p_lg_13013562889
private theorem cnt_n_10798 : Nat.count Nat.Prime 114083 = 10797 := by
  have hr : countRange 114077 6 = 1 := by decide
  rw [show (114083 : ℕ) = 114077 + 6 by rfl, count_add_eq 114077 6 (by omega), cnt_n_10797, hr]
private theorem nth_n_10798 : Nat.nth Nat.Prime 10797 = 114083 := by
  have hq : Nat.Prime 114083 := (prime_iff_coprime_W337 114083 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10798] at hnth
private theorem case_10798 : ∃ p : ℕ, p < 10798 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10798 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10798 - 1 : ℕ) = 10797 by rfl, nth_n_10798]
  exact p_lg_13014935377
private theorem cnt_n_10799 : Nat.count Nat.Prime 114089 = 10798 := by
  have hr : countRange 114083 6 = 1 := by decide
  rw [show (114089 : ℕ) = 114083 + 6 by rfl, count_add_eq 114083 6 (by omega), cnt_n_10798, hr]
private theorem nth_n_10799 : Nat.nth Nat.Prime 10798 = 114089 := by
  have hq : Nat.Prime 114089 := (prime_iff_coprime_W337 114089 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10799] at hnth
private theorem case_10799 : ∃ p : ℕ, p < 10799 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10799 - 1) ^ 2 - 1) := by
  refine ⟨179, by omega, prime_p_179, ?_⟩
  rw [nth_p_179, show (10799 - 1 : ℕ) = 10798 by rfl, nth_n_10799]
  exact p_lg_13017429889
private theorem cnt_n_10800 : Nat.count Nat.Prime 114113 = 10799 := by
  have hr : countRange 114089 24 = 1 := by decide
  rw [show (114113 : ℕ) = 114089 + 24 by rfl, count_add_eq 114089 24 (by omega), cnt_n_10799, hr]
private theorem nth_n_10800 : Nat.nth Nat.Prime 10799 = 114113 := by
  have hq : Nat.Prime 114113 := (prime_iff_coprime_W337 114113 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10800] at hnth
private theorem case_10800 : ∃ p : ℕ, p < 10800 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10800 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10800 - 1 : ℕ) = 10799 by rfl, nth_n_10800]
  exact p_lg_13021776793
private theorem cnt_n_10801 : Nat.count Nat.Prime 114143 = 10800 := by
  have hr : countRange 114113 30 = 1 := by decide
  rw [show (114143 : ℕ) = 114113 + 30 by rfl, count_add_eq 114113 30 (by omega), cnt_n_10800, hr]
private theorem nth_n_10801 : Nat.nth Nat.Prime 10800 = 114143 := by
  have hq : Nat.Prime 114143 := (prime_iff_coprime_W337 114143 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10801] at hnth
private theorem case_10801 : ∃ p : ℕ, p < 10801 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10801 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10801 - 1 : ℕ) = 10800 by rfl, nth_n_10801]
  exact p_lg_13028649097
private theorem cnt_n_10802 : Nat.count Nat.Prime 114157 = 10801 := by
  have hr : countRange 114143 14 = 1 := by decide
  rw [show (114157 : ℕ) = 114143 + 14 by rfl, count_add_eq 114143 14 (by omega), cnt_n_10801, hr]
private theorem nth_n_10802 : Nat.nth Nat.Prime 10801 = 114157 := by
  have hq : Nat.Prime 114157 := (prime_iff_coprime_W337 114157 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10802] at hnth
private theorem case_10802 : ∃ p : ℕ, p < 10802 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10802 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10802 - 1 : ℕ) = 10801 by rfl, nth_n_10802]
  exact p_lg_13031820673
private theorem cnt_n_10803 : Nat.count Nat.Prime 114161 = 10802 := by
  have hr : countRange 114157 4 = 1 := by decide
  rw [show (114161 : ℕ) = 114157 + 4 by rfl, count_add_eq 114157 4 (by omega), cnt_n_10802, hr]
private theorem nth_n_10803 : Nat.nth Nat.Prime 10802 = 114161 := by
  have hq : Nat.Prime 114161 := (prime_iff_coprime_W337 114161 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10803] at hnth
private theorem case_10803 : ∃ p : ℕ, p < 10803 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10803 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10803 - 1 : ℕ) = 10802 by rfl, nth_n_10803]
  exact p_lg_13032735601
private theorem cnt_n_10804 : Nat.count Nat.Prime 114167 = 10803 := by
  have hr : countRange 114161 6 = 1 := by decide
  rw [show (114167 : ℕ) = 114161 + 6 by rfl, count_add_eq 114161 6 (by omega), cnt_n_10803, hr]
private theorem nth_n_10804 : Nat.nth Nat.Prime 10803 = 114167 := by
  have hq : Nat.Prime 114167 := (prime_iff_coprime_W337 114167 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10804] at hnth
private theorem case_10804 : ∃ p : ℕ, p < 10804 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10804 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10804 - 1 : ℕ) = 10803 by rfl, nth_n_10804]
  exact p_lg_13034103913
private theorem cnt_n_10805 : Nat.count Nat.Prime 114193 = 10804 := by
  have hr : countRange 114167 26 = 1 := by decide
  rw [show (114193 : ℕ) = 114167 + 26 by rfl, count_add_eq 114167 26 (by omega), cnt_n_10804, hr]
private theorem nth_n_10805 : Nat.nth Nat.Prime 10804 = 114193 := by
  have hq : Nat.Prime 114193 := (prime_iff_coprime_W337 114193 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10805] at hnth
private theorem case_10805 : ∃ p : ℕ, p < 10805 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10805 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10805 - 1 : ℕ) = 10804 by rfl, nth_n_10805]
  exact p_lg_13040041537
private theorem cnt_n_10806 : Nat.count Nat.Prime 114197 = 10805 := by
  have hr : countRange 114193 4 = 1 := by decide
  rw [show (114197 : ℕ) = 114193 + 4 by rfl, count_add_eq 114193 4 (by omega), cnt_n_10805, hr]
private theorem nth_n_10806 : Nat.nth Nat.Prime 10805 = 114197 := by
  have hq : Nat.Prime 114197 := (prime_iff_coprime_W337 114197 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10806] at hnth
private theorem case_10806 : ∃ p : ℕ, p < 10806 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10806 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10806 - 1 : ℕ) = 10805 by rfl, nth_n_10806]
  exact p_lg_13040955097
private theorem cnt_n_10807 : Nat.count Nat.Prime 114199 = 10806 := by
  have hr : countRange 114197 2 = 1 := by decide
  rw [show (114199 : ℕ) = 114197 + 2 by rfl, count_add_eq 114197 2 (by omega), cnt_n_10806, hr]
private theorem nth_n_10807 : Nat.nth Nat.Prime 10806 = 114199 := by
  have hq : Nat.Prime 114199 := (prime_iff_coprime_W337 114199 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10807] at hnth
private theorem case_10807 : ∃ p : ℕ, p < 10807 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10807 - 1) ^ 2 - 1) := by
  refine ⟨47, by omega, prime_p_47, ?_⟩
  rw [nth_p_47, show (10807 - 1 : ℕ) = 10806 by rfl, nth_n_10807]
  exact p_lg_13041456121
private theorem cnt_n_10808 : Nat.count Nat.Prime 114203 = 10807 := by
  have hr : countRange 114199 4 = 1 := by decide
  rw [show (114203 : ℕ) = 114199 + 4 by rfl, count_add_eq 114199 4 (by omega), cnt_n_10807, hr]
private theorem nth_n_10808 : Nat.nth Nat.Prime 10807 = 114203 := by
  have hq : Nat.Prime 114203 := (prime_iff_coprime_W337 114203 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10808] at hnth
private theorem case_10808 : ∃ p : ℕ, p < 10808 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10808 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10808 - 1 : ℕ) = 10807 by rfl, nth_n_10808]
  exact p_lg_13042325497
private theorem cnt_n_10809 : Nat.count Nat.Prime 114217 = 10808 := by
  have hr : countRange 114203 14 = 1 := by decide
  rw [show (114217 : ℕ) = 114203 + 14 by rfl, count_add_eq 114203 14 (by omega), cnt_n_10808, hr]
private theorem nth_n_10809 : Nat.nth Nat.Prime 10808 = 114217 := by
  have hq : Nat.Prime 114217 := (prime_iff_coprime_W337 114217 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10809] at hnth
private theorem case_10809 : ∃ p : ℕ, p < 10809 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10809 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10809 - 1 : ℕ) = 10808 by rfl, nth_n_10809]
  exact p_lg_13045523209
private theorem cnt_n_10810 : Nat.count Nat.Prime 114221 = 10809 := by
  have hr : countRange 114217 4 = 1 := by decide
  rw [show (114221 : ℕ) = 114217 + 4 by rfl, count_add_eq 114217 4 (by omega), cnt_n_10809, hr]
private theorem nth_n_10810 : Nat.nth Nat.Prime 10809 = 114221 := by
  have hq : Nat.Prime 114221 := (prime_iff_coprime_W337 114221 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10810] at hnth
private theorem case_10810 : ∃ p : ℕ, p < 10810 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10810 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10810 - 1 : ℕ) = 10809 by rfl, nth_n_10810]
  exact p_lg_13046436961
private theorem cnt_n_10811 : Nat.count Nat.Prime 114229 = 10810 := by
  have hr : countRange 114221 8 = 1 := by decide
  rw [show (114229 : ℕ) = 114221 + 8 by rfl, count_add_eq 114221 8 (by omega), cnt_n_10810, hr]
private theorem nth_n_10811 : Nat.nth Nat.Prime 10810 = 114229 := by
  have hq : Nat.Prime 114229 := (prime_iff_coprime_W337 114229 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10811] at hnth
private theorem case_10811 : ∃ p : ℕ, p < 10811 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10811 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10811 - 1 : ℕ) = 10810 by rfl, nth_n_10811]
  exact p_lg_13048271329
private theorem cnt_n_10812 : Nat.count Nat.Prime 114259 = 10811 := by
  have hr : countRange 114229 30 = 1 := by decide
  rw [show (114259 : ℕ) = 114229 + 30 by rfl, count_add_eq 114229 30 (by omega), cnt_n_10811, hr]
private theorem nth_n_10812 : Nat.nth Nat.Prime 10811 = 114259 := by
  have hq : Nat.Prime 114259 := (prime_iff_coprime_W337 114259 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10812] at hnth
private theorem case_10812 : ∃ p : ℕ, p < 10812 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10812 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10812 - 1 : ℕ) = 10811 by rfl, nth_n_10812]
  exact p_lg_13055119369
private theorem cnt_n_10813 : Nat.count Nat.Prime 114269 = 10812 := by
  have hr : countRange 114259 10 = 1 := by decide
  rw [show (114269 : ℕ) = 114259 + 10 by rfl, count_add_eq 114259 10 (by omega), cnt_n_10812, hr]
private theorem nth_n_10813 : Nat.nth Nat.Prime 10812 = 114269 := by
  have hq : Nat.Prime 114269 := (prime_iff_coprime_W337 114269 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10813] at hnth
private theorem case_10813 : ∃ p : ℕ, p < 10813 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10813 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10813 - 1 : ℕ) = 10812 by rfl, nth_n_10813]
  exact p_lg_13057404649
private theorem cnt_n_10814 : Nat.count Nat.Prime 114277 = 10813 := by
  have hr : countRange 114269 8 = 1 := by decide
  rw [show (114277 : ℕ) = 114269 + 8 by rfl, count_add_eq 114269 8 (by omega), cnt_n_10813, hr]
private theorem nth_n_10814 : Nat.nth Nat.Prime 10813 = 114277 := by
  have hq : Nat.Prime 114277 := (prime_iff_coprime_W337 114277 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10814] at hnth
private theorem case_10814 : ∃ p : ℕ, p < 10814 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10814 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10814 - 1 : ℕ) = 10813 by rfl, nth_n_10814]
  exact p_lg_13059233017
private theorem cnt_n_10815 : Nat.count Nat.Prime 114281 = 10814 := by
  have hr : countRange 114277 4 = 1 := by decide
  rw [show (114281 : ℕ) = 114277 + 4 by rfl, count_add_eq 114277 4 (by omega), cnt_n_10814, hr]
private theorem nth_n_10815 : Nat.nth Nat.Prime 10814 = 114281 := by
  have hq : Nat.Prime 114281 := (prime_iff_coprime_W337 114281 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10815] at hnth
private theorem case_10815 : ∃ p : ℕ, p < 10815 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10815 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10815 - 1 : ℕ) = 10814 by rfl, nth_n_10815]
  exact p_lg_13060153849
private theorem cnt_n_10816 : Nat.count Nat.Prime 114299 = 10815 := by
  have hr : countRange 114281 18 = 1 := by decide
  rw [show (114299 : ℕ) = 114281 + 18 by rfl, count_add_eq 114281 18 (by omega), cnt_n_10815, hr]
private theorem nth_n_10816 : Nat.nth Nat.Prime 10815 = 114299 := by
  have hq : Nat.Prime 114299 := (prime_iff_coprime_W337 114299 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10816] at hnth
private theorem case_10816 : ∃ p : ℕ, p < 10816 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10816 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10816 - 1 : ℕ) = 10815 by rfl, nth_n_10816]
  exact p_lg_13064286049
private theorem cnt_n_10817 : Nat.count Nat.Prime 114311 = 10816 := by
  have hr : countRange 114299 12 = 1 := by decide
  rw [show (114311 : ℕ) = 114299 + 12 by rfl, count_add_eq 114299 12 (by omega), cnt_n_10816, hr]
private theorem nth_n_10817 : Nat.nth Nat.Prime 10816 = 114311 := by
  have hq : Nat.Prime 114311 := (prime_iff_coprime_W337 114311 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10817] at hnth
private theorem case_10817 : ∃ p : ℕ, p < 10817 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10817 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10817 - 1 : ℕ) = 10816 by rfl, nth_n_10817]
  exact p_lg_13067011609
private theorem cnt_n_10818 : Nat.count Nat.Prime 114319 = 10817 := by
  have hr : countRange 114311 8 = 1 := by decide
  rw [show (114319 : ℕ) = 114311 + 8 by rfl, count_add_eq 114311 8 (by omega), cnt_n_10817, hr]
private theorem nth_n_10818 : Nat.nth Nat.Prime 10817 = 114319 := by
  have hq : Nat.Prime 114319 := (prime_iff_coprime_W337 114319 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10818] at hnth
private theorem case_10818 : ∃ p : ℕ, p < 10818 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10818 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10818 - 1 : ℕ) = 10817 by rfl, nth_n_10818]
  exact p_lg_13068834721
private theorem cnt_n_10819 : Nat.count Nat.Prime 114329 = 10818 := by
  have hr : countRange 114319 10 = 1 := by decide
  rw [show (114329 : ℕ) = 114319 + 10 by rfl, count_add_eq 114319 10 (by omega), cnt_n_10818, hr]
private theorem nth_n_10819 : Nat.nth Nat.Prime 10818 = 114329 := by
  have hq : Nat.Prime 114329 := (prime_iff_coprime_W337 114329 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10819] at hnth
private theorem case_10819 : ∃ p : ℕ, p < 10819 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10819 - 1) ^ 2 - 1) := by
  refine ⟨47, by omega, prime_p_47, ?_⟩
  rw [nth_p_47, show (10819 - 1 : ℕ) = 10818 by rfl, nth_n_10819]
  exact p_lg_13071164761
private theorem cnt_n_10820 : Nat.count Nat.Prime 114343 = 10819 := by
  have hr : countRange 114329 14 = 1 := by decide
  rw [show (114343 : ℕ) = 114329 + 14 by rfl, count_add_eq 114329 14 (by omega), cnt_n_10819, hr]
private theorem nth_n_10820 : Nat.nth Nat.Prime 10819 = 114343 := by
  have hq : Nat.Prime 114343 := (prime_iff_coprime_W337 114343 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10820] at hnth
private theorem case_10820 : ∃ p : ℕ, p < 10820 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10820 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10820 - 1 : ℕ) = 10819 by rfl, nth_n_10820]
  exact p_lg_13074326137
private theorem cnt_n_10821 : Nat.count Nat.Prime 114371 = 10820 := by
  have hr : countRange 114343 28 = 1 := by decide
  rw [show (114371 : ℕ) = 114343 + 28 by rfl, count_add_eq 114343 28 (by omega), cnt_n_10820, hr]
private theorem nth_n_10821 : Nat.nth Nat.Prime 10820 = 114371 := by
  have hq : Nat.Prime 114371 := (prime_iff_coprime_W337 114371 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10821] at hnth
private theorem case_10821 : ∃ p : ℕ, p < 10821 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10821 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10821 - 1 : ℕ) = 10820 by rfl, nth_n_10821]
  exact p_lg_13080727321
private theorem cnt_n_10822 : Nat.count Nat.Prime 114377 = 10821 := by
  have hr : countRange 114371 6 = 1 := by decide
  rw [show (114377 : ℕ) = 114371 + 6 by rfl, count_add_eq 114371 6 (by omega), cnt_n_10821, hr]
private theorem nth_n_10822 : Nat.nth Nat.Prime 10821 = 114377 := by
  have hq : Nat.Prime 114377 := (prime_iff_coprime_W337 114377 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10822] at hnth
private theorem case_10822 : ∃ p : ℕ, p < 10822 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10822 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10822 - 1 : ℕ) = 10821 by rfl, nth_n_10822]
  exact p_lg_13082098153
private theorem cnt_n_10823 : Nat.count Nat.Prime 114407 = 10822 := by
  have hr : countRange 114377 30 = 1 := by decide
  rw [show (114407 : ℕ) = 114377 + 30 by rfl, count_add_eq 114377 30 (by omega), cnt_n_10822, hr]
private theorem nth_n_10823 : Nat.nth Nat.Prime 10822 = 114407 := by
  have hq : Nat.Prime 114407 := (prime_iff_coprime_W337 114407 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10823] at hnth
private theorem case_10823 : ∃ p : ℕ, p < 10823 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10823 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10823 - 1 : ℕ) = 10822 by rfl, nth_n_10823]
  exact p_lg_13088961937
private theorem cnt_n_10824 : Nat.count Nat.Prime 114419 = 10823 := by
  have hr : countRange 114407 12 = 1 := by decide
  rw [show (114419 : ℕ) = 114407 + 12 by rfl, count_add_eq 114407 12 (by omega), cnt_n_10823, hr]
private theorem nth_n_10824 : Nat.nth Nat.Prime 10823 = 114419 := by
  have hq : Nat.Prime 114419 := (prime_iff_coprime_W337 114419 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10824] at hnth
private theorem case_10824 : ∃ p : ℕ, p < 10824 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10824 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10824 - 1 : ℕ) = 10823 by rfl, nth_n_10824]
  exact p_lg_13091708521
private theorem cnt_n_10825 : Nat.count Nat.Prime 114451 = 10824 := by
  have hr : countRange 114419 32 = 1 := by decide
  rw [show (114451 : ℕ) = 114419 + 32 by rfl, count_add_eq 114419 32 (by omega), cnt_n_10824, hr]
private theorem nth_n_10825 : Nat.nth Nat.Prime 10824 = 114451 := by
  have hq : Nat.Prime 114451 := (prime_iff_coprime_W337 114451 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10825] at hnth
private theorem case_10825 : ∃ p : ℕ, p < 10825 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10825 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10825 - 1 : ℕ) = 10824 by rfl, nth_n_10825]
  exact p_lg_13099031689
private theorem cnt_n_10826 : Nat.count Nat.Prime 114467 = 10825 := by
  have hr : countRange 114451 16 = 1 := by decide
  rw [show (114467 : ℕ) = 114451 + 16 by rfl, count_add_eq 114451 16 (by omega), cnt_n_10825, hr]
private theorem nth_n_10826 : Nat.nth Nat.Prime 10825 = 114467 := by
  have hq : Nat.Prime 114467 := (prime_iff_coprime_W337 114467 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10826] at hnth
private theorem case_10826 : ∃ p : ℕ, p < 10826 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10826 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10826 - 1 : ℕ) = 10825 by rfl, nth_n_10826]
  exact p_lg_13102695769
private theorem cnt_n_10827 : Nat.count Nat.Prime 114473 = 10826 := by
  have hr : countRange 114467 6 = 1 := by decide
  rw [show (114473 : ℕ) = 114467 + 6 by rfl, count_add_eq 114467 6 (by omega), cnt_n_10826, hr]
private theorem nth_n_10827 : Nat.nth Nat.Prime 10826 = 114473 := by
  have hq : Nat.Prime 114473 := (prime_iff_coprime_W337 114473 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10827] at hnth
private theorem case_10827 : ∃ p : ℕ, p < 10827 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10827 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10827 - 1 : ℕ) = 10826 by rfl, nth_n_10827]
  exact p_lg_13104074617
private theorem cnt_n_10828 : Nat.count Nat.Prime 114479 = 10827 := by
  have hr : countRange 114473 6 = 1 := by decide
  rw [show (114479 : ℕ) = 114473 + 6 by rfl, count_add_eq 114473 6 (by omega), cnt_n_10827, hr]
private theorem nth_n_10828 : Nat.nth Nat.Prime 10827 = 114479 := by
  have hq : Nat.Prime 114479 := (prime_iff_coprime_W337 114479 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10828] at hnth
private theorem case_10828 : ∃ p : ℕ, p < 10828 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10828 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10828 - 1 : ℕ) = 10827 by rfl, nth_n_10828]
  exact p_lg_13105453321
private theorem cnt_n_10829 : Nat.count Nat.Prime 114487 = 10828 := by
  have hr : countRange 114479 8 = 1 := by decide
  rw [show (114487 : ℕ) = 114479 + 8 by rfl, count_add_eq 114479 8 (by omega), cnt_n_10828, hr]
private theorem nth_n_10829 : Nat.nth Nat.Prime 10828 = 114487 := by
  have hq : Nat.Prime 114487 := (prime_iff_coprime_W337 114487 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10829] at hnth
private theorem case_10829 : ∃ p : ℕ, p < 10829 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10829 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10829 - 1 : ℕ) = 10828 by rfl, nth_n_10829]
  exact p_lg_13107273457
private theorem cnt_n_10830 : Nat.count Nat.Prime 114493 = 10829 := by
  have hr : countRange 114487 6 = 1 := by decide
  rw [show (114493 : ℕ) = 114487 + 6 by rfl, count_add_eq 114487 6 (by omega), cnt_n_10829, hr]
private theorem nth_n_10830 : Nat.nth Nat.Prime 10829 = 114493 := by
  have hq : Nat.Prime 114493 := (prime_iff_coprime_W337 114493 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10830] at hnth
private theorem case_10830 : ∃ p : ℕ, p < 10830 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10830 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10830 - 1 : ℕ) = 10829 by rfl, nth_n_10830]
  exact p_lg_13108647169
private theorem cnt_n_10831 : Nat.count Nat.Prime 114547 = 10830 := by
  have hr : countRange 114493 54 = 1 := by decide
  rw [show (114547 : ℕ) = 114493 + 54 by rfl, count_add_eq 114493 54 (by omega), cnt_n_10830, hr]
private theorem nth_n_10831 : Nat.nth Nat.Prime 10830 = 114547 := by
  have hq : Nat.Prime 114547 := (prime_iff_coprime_W337 114547 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10831] at hnth
private theorem case_10831 : ∃ p : ℕ, p < 10831 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10831 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10831 - 1 : ℕ) = 10830 by rfl, nth_n_10831]
  exact p_lg_13121016169
private theorem cnt_n_10832 : Nat.count Nat.Prime 114553 = 10831 := by
  have hr : countRange 114547 6 = 1 := by decide
  rw [show (114553 : ℕ) = 114547 + 6 by rfl, count_add_eq 114547 6 (by omega), cnt_n_10831, hr]
private theorem nth_n_10832 : Nat.nth Nat.Prime 10831 = 114553 := by
  have hq : Nat.Prime 114553 := (prime_iff_coprime_W337 114553 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10832] at hnth
private theorem case_10832 : ∃ p : ℕ, p < 10832 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10832 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10832 - 1 : ℕ) = 10831 by rfl, nth_n_10832]
  exact p_lg_13122390769
private theorem cnt_n_10833 : Nat.count Nat.Prime 114571 = 10832 := by
  have hr : countRange 114553 18 = 1 := by decide
  rw [show (114571 : ℕ) = 114553 + 18 by rfl, count_add_eq 114553 18 (by omega), cnt_n_10832, hr]
private theorem nth_n_10833 : Nat.nth Nat.Prime 10832 = 114571 := by
  have hq : Nat.Prime 114571 := (prime_iff_coprime_W337 114571 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10833] at hnth
private theorem case_10833 : ∃ p : ℕ, p < 10833 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10833 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10833 - 1 : ℕ) = 10832 by rfl, nth_n_10833]
  exact p_lg_13126515001
private theorem cnt_n_10834 : Nat.count Nat.Prime 114577 = 10833 := by
  have hr : countRange 114571 6 = 1 := by decide
  rw [show (114577 : ℕ) = 114571 + 6 by rfl, count_add_eq 114571 6 (by omega), cnt_n_10833, hr]
private theorem nth_n_10834 : Nat.nth Nat.Prime 10833 = 114577 := by
  have hq : Nat.Prime 114577 := (prime_iff_coprime_W337 114577 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10834] at hnth
private theorem case_10834 : ∃ p : ℕ, p < 10834 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10834 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10834 - 1 : ℕ) = 10833 by rfl, nth_n_10834]
  exact p_lg_13127888953
private theorem cnt_n_10835 : Nat.count Nat.Prime 114593 = 10834 := by
  have hr : countRange 114577 16 = 1 := by decide
  rw [show (114593 : ℕ) = 114577 + 16 by rfl, count_add_eq 114577 16 (by omega), cnt_n_10834, hr]
private theorem nth_n_10835 : Nat.nth Nat.Prime 10834 = 114593 := by
  have hq : Nat.Prime 114593 := (prime_iff_coprime_W337 114593 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10835] at hnth
private theorem case_10835 : ∃ p : ℕ, p < 10835 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10835 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10835 - 1 : ℕ) = 10834 by rfl, nth_n_10835]
  exact p_lg_13131560137
private theorem cnt_n_10836 : Nat.count Nat.Prime 114599 = 10835 := by
  have hr : countRange 114593 6 = 1 := by decide
  rw [show (114599 : ℕ) = 114593 + 6 by rfl, count_add_eq 114593 6 (by omega), cnt_n_10835, hr]
private theorem nth_n_10836 : Nat.nth Nat.Prime 10835 = 114599 := by
  have hq : Nat.Prime 114599 := (prime_iff_coprime_W337 114599 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10836] at hnth
private theorem case_10836 : ∃ p : ℕ, p < 10836 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10836 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10836 - 1 : ℕ) = 10835 by rfl, nth_n_10836]
  exact p_lg_13132931089
private theorem cnt_n_10837 : Nat.count Nat.Prime 114601 = 10836 := by
  have hr : countRange 114599 2 = 1 := by decide
  rw [show (114601 : ℕ) = 114599 + 2 by rfl, count_add_eq 114599 2 (by omega), cnt_n_10836, hr]
private theorem nth_n_10837 : Nat.nth Nat.Prime 10836 = 114601 := by
  have hq : Nat.Prime 114601 := (prime_iff_coprime_W337 114601 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10837] at hnth
private theorem case_10837 : ∃ p : ℕ, p < 10837 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10837 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10837 - 1 : ℕ) = 10836 by rfl, nth_n_10837]
  exact p_lg_13133390161
private theorem cnt_n_10838 : Nat.count Nat.Prime 114613 = 10837 := by
  have hr : countRange 114601 12 = 1 := by decide
  rw [show (114613 : ℕ) = 114601 + 12 by rfl, count_add_eq 114601 12 (by omega), cnt_n_10837, hr]
private theorem nth_n_10838 : Nat.nth Nat.Prime 10837 = 114613 := by
  have hq : Nat.Prime 114613 := (prime_iff_coprime_W337 114613 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10838] at hnth
private theorem case_10838 : ∃ p : ℕ, p < 10838 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10838 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10838 - 1 : ℕ) = 10837 by rfl, nth_n_10838]
  exact p_lg_13136141449
private theorem cnt_n_10839 : Nat.count Nat.Prime 114617 = 10838 := by
  have hr : countRange 114613 4 = 1 := by decide
  rw [show (114617 : ℕ) = 114613 + 4 by rfl, count_add_eq 114613 4 (by omega), cnt_n_10838, hr]
private theorem nth_n_10839 : Nat.nth Nat.Prime 10838 = 114617 := by
  have hq : Nat.Prime 114617 := (prime_iff_coprime_W337 114617 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10839] at hnth
private theorem case_10839 : ∃ p : ℕ, p < 10839 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10839 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10839 - 1 : ℕ) = 10838 by rfl, nth_n_10839]
  exact p_lg_13137133417
private theorem cnt_n_10840 : Nat.count Nat.Prime 114641 = 10839 := by
  have hr : countRange 114617 24 = 1 := by decide
  rw [show (114641 : ℕ) = 114617 + 24 by rfl, count_add_eq 114617 24 (by omega), cnt_n_10839, hr]
private theorem nth_n_10840 : Nat.nth Nat.Prime 10839 = 114641 := by
  have hq : Nat.Prime 114641 := (prime_iff_coprime_W337 114641 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10840] at hnth
private theorem case_10840 : ∃ p : ℕ, p < 10840 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10840 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10840 - 1 : ℕ) = 10839 by rfl, nth_n_10840]
  exact p_lg_13142559841
private theorem cnt_n_10841 : Nat.count Nat.Prime 114643 = 10840 := by
  have hr : countRange 114641 2 = 1 := by decide
  rw [show (114643 : ℕ) = 114641 + 2 by rfl, count_add_eq 114641 2 (by omega), cnt_n_10840, hr]
private theorem nth_n_10841 : Nat.nth Nat.Prime 10840 = 114643 := by
  have hq : Nat.Prime 114643 := (prime_iff_coprime_W337 114643 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10841] at hnth
private theorem case_10841 : ∃ p : ℕ, p < 10841 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10841 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10841 - 1 : ℕ) = 10840 by rfl, nth_n_10841]
  exact p_lg_13143017737
private theorem cnt_n_10842 : Nat.count Nat.Prime 114649 = 10841 := by
  have hr : countRange 114643 6 = 1 := by decide
  rw [show (114649 : ℕ) = 114643 + 6 by rfl, count_add_eq 114643 6 (by omega), cnt_n_10841, hr]
private theorem nth_n_10842 : Nat.nth Nat.Prime 10841 = 114649 := by
  have hq : Nat.Prime 114649 := (prime_iff_coprime_W337 114649 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10842] at hnth
private theorem case_10842 : ∃ p : ℕ, p < 10842 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10842 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10842 - 1 : ℕ) = 10841 by rfl, nth_n_10842]
  exact p_lg_13144397689
private theorem cnt_n_10843 : Nat.count Nat.Prime 114659 = 10842 := by
  have hr : countRange 114649 10 = 1 := by decide
  rw [show (114659 : ℕ) = 114649 + 10 by rfl, count_add_eq 114649 10 (by omega), cnt_n_10842, hr]
private theorem nth_n_10843 : Nat.nth Nat.Prime 10842 = 114659 := by
  have hq : Nat.Prime 114659 := (prime_iff_coprime_W337 114659 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10843] at hnth
private theorem case_10843 : ∃ p : ℕ, p < 10843 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10843 - 1) ^ 2 - 1) := by
  refine ⟨23, by omega, prime_p_23, ?_⟩
  rw [nth_p_23, show (10843 - 1 : ℕ) = 10842 by rfl, nth_n_10843]
  exact p_lg_13146693169
private theorem cnt_n_10844 : Nat.count Nat.Prime 114661 = 10843 := by
  have hr : countRange 114659 2 = 1 := by decide
  rw [show (114661 : ℕ) = 114659 + 2 by rfl, count_add_eq 114659 2 (by omega), cnt_n_10843, hr]
private theorem nth_n_10844 : Nat.nth Nat.Prime 10843 = 114661 := by
  have hq : Nat.Prime 114661 := (prime_iff_coprime_W337 114661 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10844] at hnth
private theorem case_10844 : ∃ p : ℕ, p < 10844 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10844 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10844 - 1 : ℕ) = 10843 by rfl, nth_n_10844]
  exact p_lg_13147149409
private theorem cnt_n_10845 : Nat.count Nat.Prime 114671 = 10844 := by
  have hr : countRange 114661 10 = 1 := by decide
  rw [show (114671 : ℕ) = 114661 + 10 by rfl, count_add_eq 114661 10 (by omega), cnt_n_10844, hr]
private theorem nth_n_10845 : Nat.nth Nat.Prime 10844 = 114671 := by
  have hq : Nat.Prime 114671 := (prime_iff_coprime_W337 114671 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10845] at hnth
private theorem case_10845 : ∃ p : ℕ, p < 10845 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10845 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10845 - 1 : ℕ) = 10844 by rfl, nth_n_10845]
  exact p_lg_13149450121
private theorem cnt_n_10846 : Nat.count Nat.Prime 114679 = 10845 := by
  have hr : countRange 114671 8 = 1 := by decide
  rw [show (114679 : ℕ) = 114671 + 8 by rfl, count_add_eq 114671 8 (by omega), cnt_n_10845, hr]
private theorem nth_n_10846 : Nat.nth Nat.Prime 10845 = 114679 := by
  have hq : Nat.Prime 114679 := (prime_iff_coprime_W337 114679 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10846] at hnth
private theorem case_10846 : ∃ p : ℕ, p < 10846 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10846 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10846 - 1 : ℕ) = 10845 by rfl, nth_n_10846]
  exact p_lg_13151273329
private theorem cnt_n_10847 : Nat.count Nat.Prime 114689 = 10846 := by
  have hr : countRange 114679 10 = 1 := by decide
  rw [show (114689 : ℕ) = 114679 + 10 by rfl, count_add_eq 114679 10 (by omega), cnt_n_10846, hr]
private theorem nth_n_10847 : Nat.nth Nat.Prime 10846 = 114689 := by
  have hq : Nat.Prime 114689 := (prime_iff_coprime_W337 114689 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10847] at hnth
private theorem case_10847 : ∃ p : ℕ, p < 10847 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10847 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10847 - 1 : ℕ) = 10846 by rfl, nth_n_10847]
  exact p_lg_13153566841
private theorem cnt_n_10848 : Nat.count Nat.Prime 114691 = 10847 := by
  have hr : countRange 114689 2 = 1 := by decide
  rw [show (114691 : ℕ) = 114689 + 2 by rfl, count_add_eq 114689 2 (by omega), cnt_n_10847, hr]
private theorem nth_n_10848 : Nat.nth Nat.Prime 10847 = 114691 := by
  have hq : Nat.Prime 114691 := (prime_iff_coprime_W337 114691 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10848] at hnth
private theorem case_10848 : ∃ p : ℕ, p < 10848 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10848 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10848 - 1 : ℕ) = 10847 by rfl, nth_n_10848]
  exact p_lg_13154025769
private theorem cnt_n_10849 : Nat.count Nat.Prime 114713 = 10848 := by
  have hr : countRange 114691 22 = 1 := by decide
  rw [show (114713 : ℕ) = 114691 + 22 by rfl, count_add_eq 114691 22 (by omega), cnt_n_10848, hr]
private theorem nth_n_10849 : Nat.nth Nat.Prime 10848 = 114713 := by
  have hq : Nat.Prime 114713 := (prime_iff_coprime_W337 114713 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10849] at hnth
private theorem case_10849 : ∃ p : ℕ, p < 10849 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10849 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10849 - 1 : ℕ) = 10848 by rfl, nth_n_10849]
  exact p_lg_13159072657
private theorem cnt_n_10850 : Nat.count Nat.Prime 114743 = 10849 := by
  have hr : countRange 114713 30 = 1 := by decide
  rw [show (114743 : ℕ) = 114713 + 30 by rfl, count_add_eq 114713 30 (by omega), cnt_n_10849, hr]
private theorem nth_n_10850 : Nat.nth Nat.Prime 10849 = 114743 := by
  have hq : Nat.Prime 114743 := (prime_iff_coprime_W337 114743 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10850] at hnth
private theorem case_10850 : ∃ p : ℕ, p < 10850 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10850 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10850 - 1 : ℕ) = 10849 by rfl, nth_n_10850]
  exact p_lg_13165956073
private theorem cnt_n_10851 : Nat.count Nat.Prime 114749 = 10850 := by
  have hr : countRange 114743 6 = 1 := by decide
  rw [show (114749 : ℕ) = 114743 + 6 by rfl, count_add_eq 114743 6 (by omega), cnt_n_10850, hr]
private theorem nth_n_10851 : Nat.nth Nat.Prime 10850 = 114749 := by
  have hq : Nat.Prime 114749 := (prime_iff_coprime_W337 114749 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10851] at hnth
private theorem case_10851 : ∃ p : ℕ, p < 10851 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10851 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10851 - 1 : ℕ) = 10850 by rfl, nth_n_10851]
  exact p_lg_13167333121
private theorem cnt_n_10852 : Nat.count Nat.Prime 114757 = 10851 := by
  have hr : countRange 114749 8 = 1 := by decide
  rw [show (114757 : ℕ) = 114749 + 8 by rfl, count_add_eq 114749 8 (by omega), cnt_n_10851, hr]
private theorem nth_n_10852 : Nat.nth Nat.Prime 10851 = 114757 := by
  have hq : Nat.Prime 114757 := (prime_iff_coprime_W337 114757 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10852] at hnth
private theorem case_10852 : ∃ p : ℕ, p < 10852 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10852 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10852 - 1 : ℕ) = 10851 by rfl, nth_n_10852]
  exact p_lg_13169169073
private theorem cnt_n_10853 : Nat.count Nat.Prime 114761 = 10852 := by
  have hr : countRange 114757 4 = 1 := by decide
  rw [show (114761 : ℕ) = 114757 + 4 by rfl, count_add_eq 114757 4 (by omega), cnt_n_10852, hr]
private theorem nth_n_10853 : Nat.nth Nat.Prime 10852 = 114761 := by
  have hq : Nat.Prime 114761 := (prime_iff_coprime_W337 114761 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10853] at hnth
private theorem case_10853 : ∃ p : ℕ, p < 10853 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10853 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10853 - 1 : ℕ) = 10852 by rfl, nth_n_10853]
  exact p_lg_13170087241
private theorem cnt_n_10854 : Nat.count Nat.Prime 114769 = 10853 := by
  have hr : countRange 114761 8 = 1 := by decide
  rw [show (114769 : ℕ) = 114761 + 8 by rfl, count_add_eq 114761 8 (by omega), cnt_n_10853, hr]
private theorem nth_n_10854 : Nat.nth Nat.Prime 10853 = 114769 := by
  have hq : Nat.Prime 114769 := (prime_iff_coprime_W337 114769 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10854] at hnth
private theorem case_10854 : ∃ p : ℕ, p < 10854 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10854 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10854 - 1 : ℕ) = 10853 by rfl, nth_n_10854]
  exact p_lg_13171927849
private theorem cnt_n_10855 : Nat.count Nat.Prime 114773 = 10854 := by
  have hr : countRange 114769 4 = 1 := by decide
  rw [show (114773 : ℕ) = 114769 + 4 by rfl, count_add_eq 114769 4 (by omega), cnt_n_10854, hr]
private theorem nth_n_10855 : Nat.nth Nat.Prime 10854 = 114773 := by
  have hq : Nat.Prime 114773 := (prime_iff_coprime_W337 114773 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10855] at hnth
private theorem case_10855 : ∃ p : ℕ, p < 10855 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10855 - 1) ^ 2 - 1) := by
  refine ⟨83, by omega, prime_p_83, ?_⟩
  rw [nth_p_83, show (10855 - 1 : ℕ) = 10854 by rfl, nth_n_10855]
  exact p_lg_13173027289
private theorem cnt_n_10856 : Nat.count Nat.Prime 114781 = 10855 := by
  have hr : countRange 114773 8 = 1 := by decide
  rw [show (114781 : ℕ) = 114773 + 8 by rfl, count_add_eq 114773 8 (by omega), cnt_n_10855, hr]
private theorem nth_n_10856 : Nat.nth Nat.Prime 10855 = 114781 := by
  have hq : Nat.Prime 114781 := (prime_iff_coprime_W337 114781 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10856] at hnth
private theorem case_10856 : ∃ p : ℕ, p < 10856 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10856 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10856 - 1 : ℕ) = 10855 by rfl, nth_n_10856]
  exact p_lg_13174678081
private theorem cnt_n_10857 : Nat.count Nat.Prime 114797 = 10856 := by
  have hr : countRange 114781 16 = 1 := by decide
  rw [show (114797 : ℕ) = 114781 + 16 by rfl, count_add_eq 114781 16 (by omega), cnt_n_10856, hr]
private theorem nth_n_10857 : Nat.nth Nat.Prime 10856 = 114797 := by
  have hq : Nat.Prime 114797 := (prime_iff_coprime_W337 114797 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10857] at hnth
private theorem case_10857 : ∃ p : ℕ, p < 10857 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10857 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10857 - 1 : ℕ) = 10856 by rfl, nth_n_10857]
  exact p_lg_13178351497
private theorem cnt_n_10858 : Nat.count Nat.Prime 114799 = 10857 := by
  have hr : countRange 114797 2 = 1 := by decide
  rw [show (114799 : ℕ) = 114797 + 2 by rfl, count_add_eq 114797 2 (by omega), cnt_n_10857, hr]
private theorem nth_n_10858 : Nat.nth Nat.Prime 10857 = 114799 := by
  have hq : Nat.Prime 114799 := (prime_iff_coprime_W337 114799 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10858] at hnth
private theorem case_10858 : ∃ p : ℕ, p < 10858 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10858 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10858 - 1 : ℕ) = 10857 by rfl, nth_n_10858]
  exact p_lg_13178811361
private theorem cnt_n_10859 : Nat.count Nat.Prime 114809 = 10858 := by
  have hr : countRange 114799 10 = 1 := by decide
  rw [show (114809 : ℕ) = 114799 + 10 by rfl, count_add_eq 114799 10 (by omega), cnt_n_10858, hr]
private theorem nth_n_10859 : Nat.nth Nat.Prime 10858 = 114809 := by
  have hq : Nat.Prime 114809 := (prime_iff_coprime_W337 114809 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10859] at hnth
private theorem case_10859 : ∃ p : ℕ, p < 10859 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10859 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10859 - 1 : ℕ) = 10858 by rfl, nth_n_10859]
  exact p_lg_13181118361
private theorem cnt_n_10860 : Nat.count Nat.Prime 114827 = 10859 := by
  have hr : countRange 114809 18 = 1 := by decide
  rw [show (114827 : ℕ) = 114809 + 18 by rfl, count_add_eq 114809 18 (by omega), cnt_n_10859, hr]
private theorem nth_n_10860 : Nat.nth Nat.Prime 10859 = 114827 := by
  have hq : Nat.Prime 114827 := (prime_iff_coprime_W337 114827 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10860] at hnth
private theorem case_10860 : ∃ p : ℕ, p < 10860 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10860 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10860 - 1 : ℕ) = 10859 by rfl, nth_n_10860]
  exact p_lg_13185239953
private theorem cnt_n_10861 : Nat.count Nat.Prime 114833 = 10860 := by
  have hr : countRange 114827 6 = 1 := by decide
  rw [show (114833 : ℕ) = 114827 + 6 by rfl, count_add_eq 114827 6 (by omega), cnt_n_10860, hr]
private theorem nth_n_10861 : Nat.nth Nat.Prime 10860 = 114833 := by
  have hq : Nat.Prime 114833 := (prime_iff_coprime_W337 114833 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10861] at hnth
private theorem case_10861 : ∃ p : ℕ, p < 10861 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10861 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10861 - 1 : ℕ) = 10860 by rfl, nth_n_10861]
  exact p_lg_13186618009
private theorem cnt_n_10862 : Nat.count Nat.Prime 114847 = 10861 := by
  have hr : countRange 114833 14 = 1 := by decide
  rw [show (114847 : ℕ) = 114833 + 14 by rfl, count_add_eq 114833 14 (by omega), cnt_n_10861, hr]
private theorem nth_n_10862 : Nat.nth Nat.Prime 10861 = 114847 := by
  have hq : Nat.Prime 114847 := (prime_iff_coprime_W337 114847 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10862] at hnth
private theorem case_10862 : ∃ p : ℕ, p < 10862 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10862 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10862 - 1 : ℕ) = 10861 by rfl, nth_n_10862]
  exact p_lg_13189834369
private theorem cnt_n_10863 : Nat.count Nat.Prime 114859 = 10862 := by
  have hr : countRange 114847 12 = 1 := by decide
  rw [show (114859 : ℕ) = 114847 + 12 by rfl, count_add_eq 114847 12 (by omega), cnt_n_10862, hr]
private theorem nth_n_10863 : Nat.nth Nat.Prime 10862 = 114859 := by
  have hq : Nat.Prime 114859 := (prime_iff_coprime_W337 114859 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10863] at hnth
private theorem case_10863 : ∃ p : ℕ, p < 10863 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10863 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10863 - 1 : ℕ) = 10862 by rfl, nth_n_10863]
  exact p_lg_13192590001
private theorem cnt_n_10864 : Nat.count Nat.Prime 114883 = 10863 := by
  have hr : countRange 114859 24 = 1 := by decide
  rw [show (114883 : ℕ) = 114859 + 24 by rfl, count_add_eq 114859 24 (by omega), cnt_n_10863, hr]
private theorem nth_n_10864 : Nat.nth Nat.Prime 10863 = 114883 := by
  have hq : Nat.Prime 114883 := (prime_iff_coprime_W337 114883 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10864] at hnth
private theorem case_10864 : ∃ p : ℕ, p < 10864 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10864 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10864 - 1 : ℕ) = 10863 by rfl, nth_n_10864]
  exact p_lg_13198103713
private theorem cnt_n_10865 : Nat.count Nat.Prime 114889 = 10864 := by
  have hr : countRange 114883 6 = 1 := by decide
  rw [show (114889 : ℕ) = 114883 + 6 by rfl, count_add_eq 114883 6 (by omega), cnt_n_10864, hr]
private theorem nth_n_10865 : Nat.nth Nat.Prime 10864 = 114889 := by
  have hq : Nat.Prime 114889 := (prime_iff_coprime_W337 114889 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10865] at hnth
private theorem case_10865 : ∃ p : ℕ, p < 10865 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10865 - 1) ^ 2 - 1) := by
  refine ⟨83, by omega, prime_p_83, ?_⟩
  rw [nth_p_83, show (10865 - 1 : ℕ) = 10864 by rfl, nth_n_10865]
  exact p_lg_13199668081
private theorem cnt_n_10866 : Nat.count Nat.Prime 114901 = 10865 := by
  have hr : countRange 114889 12 = 1 := by decide
  rw [show (114901 : ℕ) = 114889 + 12 by rfl, count_add_eq 114889 12 (by omega), cnt_n_10865, hr]
private theorem nth_n_10866 : Nat.nth Nat.Prime 10865 = 114901 := by
  have hq : Nat.Prime 114901 := (prime_iff_coprime_W337 114901 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10866] at hnth
private theorem case_10866 : ∃ p : ℕ, p < 10866 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10866 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10866 - 1 : ℕ) = 10865 by rfl, nth_n_10866]
  exact p_lg_13202240089
private theorem cnt_n_10867 : Nat.count Nat.Prime 114913 = 10866 := by
  have hr : countRange 114901 12 = 1 := by decide
  rw [show (114913 : ℕ) = 114901 + 12 by rfl, count_add_eq 114901 12 (by omega), cnt_n_10866, hr]
private theorem nth_n_10867 : Nat.nth Nat.Prime 10866 = 114913 := by
  have hq : Nat.Prime 114913 := (prime_iff_coprime_W337 114913 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10867] at hnth
private theorem case_10867 : ∃ p : ℕ, p < 10867 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10867 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10867 - 1 : ℕ) = 10866 by rfl, nth_n_10867]
  exact p_lg_13204998529
private theorem cnt_n_10868 : Nat.count Nat.Prime 114941 = 10867 := by
  have hr : countRange 114913 28 = 1 := by decide
  rw [show (114941 : ℕ) = 114913 + 28 by rfl, count_add_eq 114913 28 (by omega), cnt_n_10867, hr]
private theorem nth_n_10868 : Nat.nth Nat.Prime 10867 = 114941 := by
  have hq : Nat.Prime 114941 := (prime_iff_coprime_W337 114941 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10868] at hnth
private theorem case_10868 : ∃ p : ℕ, p < 10868 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10868 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10868 - 1 : ℕ) = 10867 by rfl, nth_n_10868]
  exact p_lg_13211433769
private theorem cnt_n_10869 : Nat.count Nat.Prime 114967 = 10868 := by
  have hr : countRange 114941 26 = 1 := by decide
  rw [show (114967 : ℕ) = 114941 + 26 by rfl, count_add_eq 114941 26 (by omega), cnt_n_10868, hr]
private theorem nth_n_10869 : Nat.nth Nat.Prime 10868 = 114967 := by
  have hq : Nat.Prime 114967 := (prime_iff_coprime_W337 114967 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10869] at hnth
private theorem case_10869 : ∃ p : ℕ, p < 10869 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10869 - 1) ^ 2 - 1) := by
  refine ⟨67, by omega, prime_p_67, ?_⟩
  rw [nth_p_67, show (10869 - 1 : ℕ) = 10868 by rfl, nth_n_10869]
  exact p_lg_13217520649
private theorem cnt_n_10870 : Nat.count Nat.Prime 114973 = 10869 := by
  have hr : countRange 114967 6 = 1 := by decide
  rw [show (114973 : ℕ) = 114967 + 6 by rfl, count_add_eq 114967 6 (by omega), cnt_n_10869, hr]
private theorem nth_n_10870 : Nat.nth Nat.Prime 10869 = 114973 := by
  have hq : Nat.Prime 114973 := (prime_iff_coprime_W337 114973 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10870] at hnth
private theorem case_10870 : ∃ p : ℕ, p < 10870 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10870 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10870 - 1 : ℕ) = 10869 by rfl, nth_n_10870]
  exact p_lg_13218802609
private theorem cnt_n_10871 : Nat.count Nat.Prime 114997 = 10870 := by
  have hr : countRange 114973 24 = 1 := by decide
  rw [show (114997 : ℕ) = 114973 + 24 by rfl, count_add_eq 114973 24 (by omega), cnt_n_10870, hr]
private theorem nth_n_10871 : Nat.nth Nat.Prime 10870 = 114997 := by
  have hq : Nat.Prime 114997 := (prime_iff_coprime_W337 114997 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10871] at hnth
private theorem case_10871 : ∃ p : ℕ, p < 10871 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10871 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10871 - 1 : ℕ) = 10870 by rfl, nth_n_10871]
  exact p_lg_13224310969
private theorem cnt_n_10872 : Nat.count Nat.Prime 115001 = 10871 := by
  have hr : countRange 114997 4 = 1 := by decide
  rw [show (115001 : ℕ) = 114997 + 4 by rfl, count_add_eq 114997 4 (by omega), cnt_n_10871, hr]
private theorem nth_n_10872 : Nat.nth Nat.Prime 10871 = 115001 := by
  have hq : Nat.Prime 115001 := (prime_iff_coprime_W337 115001 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10872] at hnth
private theorem case_10872 : ∃ p : ℕ, p < 10872 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10872 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10872 - 1 : ℕ) = 10871 by rfl, nth_n_10872]
  exact p_lg_13225234489
private theorem cnt_n_10873 : Nat.count Nat.Prime 115013 = 10872 := by
  have hr : countRange 115001 12 = 1 := by decide
  rw [show (115013 : ℕ) = 115001 + 12 by rfl, count_add_eq 115001 12 (by omega), cnt_n_10872, hr]
private theorem nth_n_10873 : Nat.nth Nat.Prime 10872 = 115013 := by
  have hq : Nat.Prime 115013 := (prime_iff_coprime_W337 115013 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10873] at hnth
private theorem case_10873 : ∃ p : ℕ, p < 10873 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10873 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10873 - 1 : ℕ) = 10872 by rfl, nth_n_10873]
  exact p_lg_13228022209
private theorem cnt_n_10874 : Nat.count Nat.Prime 115019 = 10873 := by
  have hr : countRange 115013 6 = 1 := by decide
  rw [show (115019 : ℕ) = 115013 + 6 by rfl, count_add_eq 115013 6 (by omega), cnt_n_10873, hr]
private theorem nth_n_10874 : Nat.nth Nat.Prime 10873 = 115019 := by
  have hq : Nat.Prime 115019 := (prime_iff_coprime_W337 115019 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10874] at hnth
private theorem case_10874 : ∃ p : ℕ, p < 10874 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10874 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10874 - 1 : ℕ) = 10873 by rfl, nth_n_10874]
  exact p_lg_13229382241
private theorem cnt_n_10875 : Nat.count Nat.Prime 115021 = 10874 := by
  have hr : countRange 115019 2 = 1 := by decide
  rw [show (115021 : ℕ) = 115019 + 2 by rfl, count_add_eq 115019 2 (by omega), cnt_n_10874, hr]
private theorem nth_n_10875 : Nat.nth Nat.Prime 10874 = 115021 := by
  have hq : Nat.Prime 115021 := (prime_iff_coprime_W337 115021 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10875] at hnth
private theorem case_10875 : ∃ p : ℕ, p < 10875 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10875 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10875 - 1 : ℕ) = 10874 by rfl, nth_n_10875]
  exact p_lg_13229846569
private theorem cnt_n_10876 : Nat.count Nat.Prime 115057 = 10875 := by
  have hr : countRange 115021 36 = 1 := by decide
  rw [show (115057 : ℕ) = 115021 + 36 by rfl, count_add_eq 115021 36 (by omega), cnt_n_10875, hr]
private theorem nth_n_10876 : Nat.nth Nat.Prime 10875 = 115057 := by
  have hq : Nat.Prime 115057 := (prime_iff_coprime_W337 115057 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10876] at hnth
private theorem case_10876 : ∃ p : ℕ, p < 10876 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10876 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10876 - 1 : ℕ) = 10875 by rfl, nth_n_10876]
  exact p_lg_13238137897
private theorem cnt_n_10877 : Nat.count Nat.Prime 115061 = 10876 := by
  have hr : countRange 115057 4 = 1 := by decide
  rw [show (115061 : ℕ) = 115057 + 4 by rfl, count_add_eq 115057 4 (by omega), cnt_n_10876, hr]
private theorem nth_n_10877 : Nat.nth Nat.Prime 10876 = 115061 := by
  have hq : Nat.Prime 115061 := (prime_iff_coprime_W337 115061 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10877] at hnth
private theorem case_10877 : ∃ p : ℕ, p < 10877 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10877 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10877 - 1 : ℕ) = 10876 by rfl, nth_n_10877]
  exact p_lg_13239038209
private theorem cnt_n_10878 : Nat.count Nat.Prime 115067 = 10877 := by
  have hr : countRange 115061 6 = 1 := by decide
  rw [show (115067 : ℕ) = 115061 + 6 by rfl, count_add_eq 115061 6 (by omega), cnt_n_10877, hr]
private theorem nth_n_10878 : Nat.nth Nat.Prime 10877 = 115067 := by
  have hq : Nat.Prime 115067 := (prime_iff_coprime_W337 115067 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10878] at hnth
private theorem case_10878 : ∃ p : ℕ, p < 10878 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10878 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10878 - 1 : ℕ) = 10877 by rfl, nth_n_10878]
  exact p_lg_13240417969
private theorem cnt_n_10879 : Nat.count Nat.Prime 115079 = 10878 := by
  have hr : countRange 115067 12 = 1 := by decide
  rw [show (115079 : ℕ) = 115067 + 12 by rfl, count_add_eq 115067 12 (by omega), cnt_n_10878, hr]
private theorem nth_n_10879 : Nat.nth Nat.Prime 10878 = 115079 := by
  have hq : Nat.Prime 115079 := (prime_iff_coprime_W337 115079 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10879] at hnth
private theorem case_10879 : ∃ p : ℕ, p < 10879 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10879 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10879 - 1 : ℕ) = 10878 by rfl, nth_n_10879]
  exact p_lg_13243208281
private theorem cnt_n_10880 : Nat.count Nat.Prime 115099 = 10879 := by
  have hr : countRange 115079 20 = 1 := by decide
  rw [show (115099 : ℕ) = 115079 + 20 by rfl, count_add_eq 115079 20 (by omega), cnt_n_10879, hr]
private theorem nth_n_10880 : Nat.nth Nat.Prime 10879 = 115099 := by
  have hq : Nat.Prime 115099 := (prime_iff_coprime_W337 115099 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10880] at hnth
private theorem case_10880 : ∃ p : ℕ, p < 10880 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10880 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10880 - 1 : ℕ) = 10879 by rfl, nth_n_10880]
  exact p_lg_13247791681
private theorem cnt_n_10881 : Nat.count Nat.Prime 115117 = 10880 := by
  have hr : countRange 115099 18 = 1 := by decide
  rw [show (115117 : ℕ) = 115099 + 18 by rfl, count_add_eq 115099 18 (by omega), cnt_n_10880, hr]
private theorem nth_n_10881 : Nat.nth Nat.Prime 10880 = 115117 := by
  have hq : Nat.Prime 115117 := (prime_iff_coprime_W337 115117 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10881] at hnth
private theorem case_10881 : ∃ p : ℕ, p < 10881 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10881 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10881 - 1 : ℕ) = 10880 by rfl, nth_n_10881]
  exact p_lg_13251939817
private theorem cnt_n_10882 : Nat.count Nat.Prime 115123 = 10881 := by
  have hr : countRange 115117 6 = 1 := by decide
  rw [show (115123 : ℕ) = 115117 + 6 by rfl, count_add_eq 115117 6 (by omega), cnt_n_10881, hr]
private theorem nth_n_10882 : Nat.nth Nat.Prime 10881 = 115123 := by
  have hq : Nat.Prime 115123 := (prime_iff_coprime_W337 115123 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10882] at hnth
private theorem case_10882 : ∃ p : ℕ, p < 10882 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10882 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10882 - 1 : ℕ) = 10881 by rfl, nth_n_10882]
  exact p_lg_13253337169
private theorem cnt_n_10883 : Nat.count Nat.Prime 115127 = 10882 := by
  have hr : countRange 115123 4 = 1 := by decide
  rw [show (115127 : ℕ) = 115123 + 4 by rfl, count_add_eq 115123 4 (by omega), cnt_n_10882, hr]
private theorem nth_n_10883 : Nat.nth Nat.Prime 10882 = 115127 := by
  have hq : Nat.Prime 115127 := (prime_iff_coprime_W337 115127 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10883] at hnth
private theorem case_10883 : ∃ p : ℕ, p < 10883 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10883 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10883 - 1 : ℕ) = 10882 by rfl, nth_n_10883]
  exact p_lg_13254302857
private theorem cnt_n_10884 : Nat.count Nat.Prime 115133 = 10883 := by
  have hr : countRange 115127 6 = 1 := by decide
  rw [show (115133 : ℕ) = 115127 + 6 by rfl, count_add_eq 115127 6 (by omega), cnt_n_10883, hr]
private theorem nth_n_10884 : Nat.nth Nat.Prime 10883 = 115133 := by
  have hq : Nat.Prime 115133 := (prime_iff_coprime_W337 115133 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10884] at hnth
private theorem case_10884 : ∃ p : ℕ, p < 10884 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10884 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10884 - 1 : ℕ) = 10883 by rfl, nth_n_10884]
  exact p_lg_13255607713
private theorem cnt_n_10885 : Nat.count Nat.Prime 115151 = 10884 := by
  have hr : countRange 115133 18 = 1 := by decide
  rw [show (115151 : ℕ) = 115133 + 18 by rfl, count_add_eq 115133 18 (by omega), cnt_n_10884, hr]
private theorem nth_n_10885 : Nat.nth Nat.Prime 10884 = 115151 := by
  have hq : Nat.Prime 115151 := (prime_iff_coprime_W337 115151 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10885] at hnth
private theorem case_10885 : ∃ p : ℕ, p < 10885 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10885 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10885 - 1 : ℕ) = 10884 by rfl, nth_n_10885]
  exact p_lg_13259757289
private theorem cnt_n_10886 : Nat.count Nat.Prime 115153 = 10885 := by
  have hr : countRange 115151 2 = 1 := by decide
  rw [show (115153 : ℕ) = 115151 + 2 by rfl, count_add_eq 115151 2 (by omega), cnt_n_10885, hr]
private theorem nth_n_10886 : Nat.nth Nat.Prime 10885 = 115153 := by
  have hq : Nat.Prime 115153 := (prime_iff_coprime_W337 115153 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10886] at hnth
private theorem case_10886 : ∃ p : ℕ, p < 10886 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10886 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10886 - 1 : ℕ) = 10885 by rfl, nth_n_10886]
  exact p_lg_13260290137
private theorem cnt_n_10887 : Nat.count Nat.Prime 115163 = 10886 := by
  have hr : countRange 115153 10 = 1 := by decide
  rw [show (115163 : ℕ) = 115153 + 10 by rfl, count_add_eq 115153 10 (by omega), cnt_n_10886, hr]
private theorem nth_n_10887 : Nat.nth Nat.Prime 10886 = 115163 := by
  have hq : Nat.Prime 115163 := (prime_iff_coprime_W337 115163 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10887] at hnth
private theorem case_10887 : ∃ p : ℕ, p < 10887 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10887 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10887 - 1 : ℕ) = 10886 by rfl, nth_n_10887]
  exact p_lg_13262517529
private theorem cnt_n_10888 : Nat.count Nat.Prime 115183 = 10887 := by
  have hr : countRange 115163 20 = 1 := by decide
  rw [show (115183 : ℕ) = 115163 + 20 by rfl, count_add_eq 115163 20 (by omega), cnt_n_10887, hr]
private theorem nth_n_10888 : Nat.nth Nat.Prime 10887 = 115183 := by
  have hq : Nat.Prime 115183 := (prime_iff_coprime_W337 115183 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10888] at hnth
private theorem case_10888 : ∃ p : ℕ, p < 10888 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10888 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10888 - 1 : ℕ) = 10887 by rfl, nth_n_10888]
  exact p_lg_13267124449
private theorem cnt_n_10889 : Nat.count Nat.Prime 115201 = 10888 := by
  have hr : countRange 115183 18 = 1 := by decide
  rw [show (115201 : ℕ) = 115183 + 18 by rfl, count_add_eq 115183 18 (by omega), cnt_n_10888, hr]
private theorem nth_n_10889 : Nat.nth Nat.Prime 10888 = 115201 := by
  have hq : Nat.Prime 115201 := (prime_iff_coprime_W337 115201 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10889] at hnth
private theorem case_10889 : ∃ p : ℕ, p < 10889 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10889 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10889 - 1 : ℕ) = 10888 by rfl, nth_n_10889]
  exact p_lg_13271282281
private theorem cnt_n_10890 : Nat.count Nat.Prime 115211 = 10889 := by
  have hr : countRange 115201 10 = 1 := by decide
  rw [show (115211 : ℕ) = 115201 + 10 by rfl, count_add_eq 115201 10 (by omega), cnt_n_10889, hr]
private theorem nth_n_10890 : Nat.nth Nat.Prime 10889 = 115211 := by
  have hq : Nat.Prime 115211 := (prime_iff_coprime_W337 115211 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10890] at hnth
private theorem case_10890 : ∃ p : ℕ, p < 10890 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10890 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10890 - 1 : ℕ) = 10889 by rfl, nth_n_10890]
  exact p_lg_13273574641
private theorem cnt_n_10891 : Nat.count Nat.Prime 115223 = 10890 := by
  have hr : countRange 115211 12 = 1 := by decide
  rw [show (115223 : ℕ) = 115211 + 12 by rfl, count_add_eq 115211 12 (by omega), cnt_n_10890, hr]
private theorem nth_n_10891 : Nat.nth Nat.Prime 10890 = 115223 := by
  have hq : Nat.Prime 115223 := (prime_iff_coprime_W337 115223 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10891] at hnth
private theorem case_10891 : ∃ p : ℕ, p < 10891 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10891 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10891 - 1 : ℕ) = 10890 by rfl, nth_n_10891]
  exact p_lg_13276339753
private theorem cnt_n_10892 : Nat.count Nat.Prime 115237 = 10891 := by
  have hr : countRange 115223 14 = 1 := by decide
  rw [show (115237 : ℕ) = 115223 + 14 by rfl, count_add_eq 115223 14 (by omega), cnt_n_10891, hr]
private theorem nth_n_10892 : Nat.nth Nat.Prime 10891 = 115237 := by
  have hq : Nat.Prime 115237 := (prime_iff_coprime_W337 115237 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10892] at hnth
private theorem case_10892 : ∃ p : ℕ, p < 10892 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10892 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10892 - 1 : ℕ) = 10891 by rfl, nth_n_10892]
  exact p_lg_13279567849
private theorem cnt_n_10893 : Nat.count Nat.Prime 115249 = 10892 := by
  have hr : countRange 115237 12 = 1 := by decide
  rw [show (115249 : ℕ) = 115237 + 12 by rfl, count_add_eq 115237 12 (by omega), cnt_n_10892, hr]
private theorem nth_n_10893 : Nat.nth Nat.Prime 10892 = 115249 := by
  have hq : Nat.Prime 115249 := (prime_iff_coprime_W337 115249 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10893] at hnth
private theorem case_10893 : ∃ p : ℕ, p < 10893 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10893 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10893 - 1 : ℕ) = 10892 by rfl, nth_n_10893]
  exact p_lg_13282333681
private theorem cnt_n_10894 : Nat.count Nat.Prime 115259 = 10893 := by
  have hr : countRange 115249 10 = 1 := by decide
  rw [show (115259 : ℕ) = 115249 + 10 by rfl, count_add_eq 115249 10 (by omega), cnt_n_10893, hr]
private theorem nth_n_10894 : Nat.nth Nat.Prime 10893 = 115259 := by
  have hq : Nat.Prime 115259 := (prime_iff_coprime_W337 115259 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10894] at hnth
private theorem case_10894 : ∃ p : ℕ, p < 10894 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10894 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10894 - 1 : ℕ) = 10893 by rfl, nth_n_10894]
  exact p_lg_13284641569
private theorem cnt_n_10895 : Nat.count Nat.Prime 115279 = 10894 := by
  have hr : countRange 115259 20 = 1 := by decide
  rw [show (115279 : ℕ) = 115259 + 20 by rfl, count_add_eq 115259 20 (by omega), cnt_n_10894, hr]
private theorem nth_n_10895 : Nat.nth Nat.Prime 10894 = 115279 := by
  have hq : Nat.Prime 115279 := (prime_iff_coprime_W337 115279 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10895] at hnth
private theorem case_10895 : ∃ p : ℕ, p < 10895 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10895 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10895 - 1 : ℕ) = 10894 by rfl, nth_n_10895]
  exact p_lg_13289248801
private theorem cnt_n_10896 : Nat.count Nat.Prime 115301 = 10895 := by
  have hr : countRange 115279 22 = 1 := by decide
  rw [show (115301 : ℕ) = 115279 + 22 by rfl, count_add_eq 115279 22 (by omega), cnt_n_10895, hr]
private theorem nth_n_10896 : Nat.nth Nat.Prime 10895 = 115301 := by
  have hq : Nat.Prime 115301 := (prime_iff_coprime_W337 115301 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10896] at hnth
private theorem case_10896 : ∃ p : ℕ, p < 10896 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10896 - 1) ^ 2 - 1) := by
  refine ⟨53, by omega, prime_p_53, ?_⟩
  rw [nth_p_53, show (10896 - 1 : ℕ) = 10895 by rfl, nth_n_10896]
  exact p_lg_13294378681
private theorem cnt_n_10897 : Nat.count Nat.Prime 115303 = 10896 := by
  have hr : countRange 115301 2 = 1 := by decide
  rw [show (115303 : ℕ) = 115301 + 2 by rfl, count_add_eq 115301 2 (by omega), cnt_n_10896, hr]
private theorem nth_n_10897 : Nat.nth Nat.Prime 10896 = 115303 := by
  have hq : Nat.Prime 115303 := (prime_iff_coprime_W337 115303 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10897] at hnth
private theorem case_10897 : ∃ p : ℕ, p < 10897 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10897 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10897 - 1 : ℕ) = 10896 by rfl, nth_n_10897]
  exact p_lg_13294781833
private theorem cnt_n_10898 : Nat.count Nat.Prime 115309 = 10897 := by
  have hr : countRange 115303 6 = 1 := by decide
  rw [show (115309 : ℕ) = 115303 + 6 by rfl, count_add_eq 115303 6 (by omega), cnt_n_10897, hr]
private theorem nth_n_10898 : Nat.nth Nat.Prime 10897 = 115309 := by
  have hq : Nat.Prime 115309 := (prime_iff_coprime_W337 115309 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10898] at hnth
private theorem case_10898 : ∃ p : ℕ, p < 10898 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10898 - 1) ^ 2 - 1) := by
  refine ⟨109, by omega, prime_p_109, ?_⟩
  rw [nth_p_109, show (10898 - 1 : ℕ) = 10897 by rfl, nth_n_10898]
  exact p_lg_13296524281
private theorem cnt_n_10899 : Nat.count Nat.Prime 115319 = 10898 := by
  have hr : countRange 115309 10 = 1 := by decide
  rw [show (115319 : ℕ) = 115309 + 10 by rfl, count_add_eq 115309 10 (by omega), cnt_n_10898, hr]
private theorem nth_n_10899 : Nat.nth Nat.Prime 10898 = 115319 := by
  have hq : Nat.Prime 115319 := (prime_iff_coprime_W337 115319 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10899] at hnth
private theorem case_10899 : ∃ p : ℕ, p < 10899 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10899 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10899 - 1 : ℕ) = 10898 by rfl, nth_n_10899]
  exact p_lg_13298472049
private theorem cnt_n_10900 : Nat.count Nat.Prime 115321 = 10899 := by
  have hr : countRange 115319 2 = 1 := by decide
  rw [show (115321 : ℕ) = 115319 + 2 by rfl, count_add_eq 115319 2 (by omega), cnt_n_10899, hr]
private theorem nth_n_10900 : Nat.nth Nat.Prime 10899 = 115321 := by
  have hq : Nat.Prime 115321 := (prime_iff_coprime_W337 115321 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10900] at hnth
private theorem case_10900 : ∃ p : ℕ, p < 10900 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10900 - 1) ^ 2 - 1) := by
  refine ⟨61, by omega, prime_p_61, ?_⟩
  rw [nth_p_61, show (10900 - 1 : ℕ) = 10899 by rfl, nth_n_10900]
  exact p_lg_13299013129
private theorem cnt_n_10901 : Nat.count Nat.Prime 115327 = 10900 := by
  have hr : countRange 115321 6 = 1 := by decide
  rw [show (115327 : ℕ) = 115321 + 6 by rfl, count_add_eq 115321 6 (by omega), cnt_n_10900, hr]
private theorem nth_n_10901 : Nat.nth Nat.Prime 10900 = 115327 := by
  have hq : Nat.Prime 115327 := (prime_iff_coprime_W337 115327 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10901] at hnth
private theorem case_10901 : ∃ p : ℕ, p < 10901 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10901 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10901 - 1 : ℕ) = 10900 by rfl, nth_n_10901]
  exact p_lg_13300317049
private theorem cnt_n_10902 : Nat.count Nat.Prime 115331 = 10901 := by
  have hr : countRange 115327 4 = 1 := by decide
  rw [show (115331 : ℕ) = 115327 + 4 by rfl, count_add_eq 115327 4 (by omega), cnt_n_10901, hr]
private theorem nth_n_10902 : Nat.nth Nat.Prime 10901 = 115331 := by
  have hq : Nat.Prime 115331 := (prime_iff_coprime_W337 115331 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10902] at hnth
private theorem case_10902 : ∃ p : ℕ, p < 10902 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10902 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10902 - 1 : ℕ) = 10901 by rfl, nth_n_10902]
  exact p_lg_13301239681
private theorem cnt_n_10903 : Nat.count Nat.Prime 115337 = 10902 := by
  have hr : countRange 115331 6 = 1 := by decide
  rw [show (115337 : ℕ) = 115331 + 6 by rfl, count_add_eq 115331 6 (by omega), cnt_n_10902, hr]
private theorem nth_n_10903 : Nat.nth Nat.Prime 10902 = 115337 := by
  have hq : Nat.Prime 115337 := (prime_iff_coprime_W337 115337 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10903] at hnth
private theorem case_10903 : ∃ p : ℕ, p < 10903 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10903 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10903 - 1 : ℕ) = 10902 by rfl, nth_n_10903]
  exact p_lg_13302628057
private theorem cnt_n_10904 : Nat.count Nat.Prime 115343 = 10903 := by
  have hr : countRange 115337 6 = 1 := by decide
  rw [show (115343 : ℕ) = 115337 + 6 by rfl, count_add_eq 115337 6 (by omega), cnt_n_10903, hr]
private theorem nth_n_10904 : Nat.nth Nat.Prime 10903 = 115343 := by
  have hq : Nat.Prime 115343 := (prime_iff_coprime_W337 115343 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10904] at hnth
private theorem case_10904 : ∃ p : ℕ, p < 10904 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10904 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10904 - 1 : ℕ) = 10903 by rfl, nth_n_10904]
  exact p_lg_13304039689
private theorem cnt_n_10905 : Nat.count Nat.Prime 115361 = 10904 := by
  have hr : countRange 115343 18 = 1 := by decide
  rw [show (115361 : ℕ) = 115343 + 18 by rfl, count_add_eq 115343 18 (by omega), cnt_n_10904, hr]
private theorem nth_n_10905 : Nat.nth Nat.Prime 10904 = 115361 := by
  have hq : Nat.Prime 115361 := (prime_iff_coprime_W337 115361 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10905] at hnth
private theorem case_10905 : ∃ p : ℕ, p < 10905 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10905 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10905 - 1 : ℕ) = 10904 by rfl, nth_n_10905]
  exact p_lg_13308161281
private theorem cnt_n_10906 : Nat.count Nat.Prime 115363 = 10905 := by
  have hr : countRange 115361 2 = 1 := by decide
  rw [show (115363 : ℕ) = 115361 + 2 by rfl, count_add_eq 115361 2 (by omega), cnt_n_10905, hr]
private theorem nth_n_10906 : Nat.nth Nat.Prime 10905 = 115363 := by
  have hq : Nat.Prime 115363 := (prime_iff_coprime_W337 115363 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10906] at hnth
private theorem case_10906 : ∃ p : ℕ, p < 10906 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10906 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10906 - 1 : ℕ) = 10905 by rfl, nth_n_10906]
  exact p_lg_13308621889
private theorem cnt_n_10907 : Nat.count Nat.Prime 115399 = 10906 := by
  have hr : countRange 115363 36 = 1 := by decide
  rw [show (115399 : ℕ) = 115363 + 36 by rfl, count_add_eq 115363 36 (by omega), cnt_n_10906, hr]
private theorem nth_n_10907 : Nat.nth Nat.Prime 10906 = 115399 := by
  have hq : Nat.Prime 115399 := (prime_iff_coprime_W337 115399 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10907] at hnth
private theorem case_10907 : ∃ p : ℕ, p < 10907 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10907 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10907 - 1 : ℕ) = 10906 by rfl, nth_n_10907]
  exact p_lg_13316929489
private theorem cnt_n_10908 : Nat.count Nat.Prime 115421 = 10907 := by
  have hr : countRange 115399 22 = 1 := by decide
  rw [show (115421 : ℕ) = 115399 + 22 by rfl, count_add_eq 115399 22 (by omega), cnt_n_10907, hr]
private theorem nth_n_10908 : Nat.nth Nat.Prime 10907 = 115421 := by
  have hq : Nat.Prime 115421 := (prime_iff_coprime_W337 115421 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10908] at hnth
private theorem case_10908 : ∃ p : ℕ, p < 10908 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10908 - 1) ^ 2 - 1) := by
  refine ⟨53, by omega, prime_p_53, ?_⟩
  rw [nth_p_53, show (10908 - 1 : ℕ) = 10907 by rfl, nth_n_10908]
  exact p_lg_13322065321
private theorem cnt_n_10909 : Nat.count Nat.Prime 115429 = 10908 := by
  have hr : countRange 115421 8 = 1 := by decide
  rw [show (115429 : ℕ) = 115421 + 8 by rfl, count_add_eq 115421 8 (by omega), cnt_n_10908, hr]
private theorem nth_n_10909 : Nat.nth Nat.Prime 10908 = 115429 := by
  have hq : Nat.Prime 115429 := (prime_iff_coprime_W337 115429 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10909] at hnth
private theorem case_10909 : ∃ p : ℕ, p < 10909 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10909 - 1) ^ 2 - 1) := by
  refine ⟨83, by omega, prime_p_83, ?_⟩
  rw [nth_p_83, show (10909 - 1 : ℕ) = 10908 by rfl, nth_n_10909]
  exact p_lg_13324039801
private theorem cnt_n_10910 : Nat.count Nat.Prime 115459 = 10909 := by
  have hr : countRange 115429 30 = 1 := by decide
  rw [show (115459 : ℕ) = 115429 + 30 by rfl, count_add_eq 115429 30 (by omega), cnt_n_10909, hr]
private theorem nth_n_10910 : Nat.nth Nat.Prime 10909 = 115459 := by
  have hq : Nat.Prime 115459 := (prime_iff_coprime_W337 115459 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10910] at hnth
private theorem case_10910 : ∃ p : ℕ, p < 10910 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10910 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10910 - 1 : ℕ) = 10909 by rfl, nth_n_10910]
  exact p_lg_13330792561
private theorem cnt_n_10911 : Nat.count Nat.Prime 115469 = 10910 := by
  have hr : countRange 115459 10 = 1 := by decide
  rw [show (115469 : ℕ) = 115459 + 10 by rfl, count_add_eq 115459 10 (by omega), cnt_n_10910, hr]
private theorem nth_n_10911 : Nat.nth Nat.Prime 10910 = 115469 := by
  have hq : Nat.Prime 115469 := (prime_iff_coprime_W337 115469 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10911] at hnth
private theorem case_10911 : ∃ p : ℕ, p < 10911 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10911 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10911 - 1 : ℕ) = 10910 by rfl, nth_n_10911]
  exact p_lg_13333094449
private theorem cnt_n_10912 : Nat.count Nat.Prime 115471 = 10911 := by
  have hr : countRange 115469 2 = 1 := by decide
  rw [show (115471 : ℕ) = 115469 + 2 by rfl, count_add_eq 115469 2 (by omega), cnt_n_10911, hr]
private theorem nth_n_10912 : Nat.nth Nat.Prime 10911 = 115471 := by
  have hq : Nat.Prime 115471 := (prime_iff_coprime_W337 115471 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10912] at hnth
private theorem case_10912 : ∃ p : ℕ, p < 10912 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10912 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10912 - 1 : ℕ) = 10911 by rfl, nth_n_10912]
  exact p_lg_13333551961
private theorem cnt_n_10913 : Nat.count Nat.Prime 115499 = 10912 := by
  have hr : countRange 115471 28 = 1 := by decide
  rw [show (115499 : ℕ) = 115471 + 28 by rfl, count_add_eq 115471 28 (by omega), cnt_n_10912, hr]
private theorem nth_n_10913 : Nat.nth Nat.Prime 10912 = 115499 := by
  have hq : Nat.Prime 115499 := (prime_iff_coprime_W337 115499 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10913] at hnth
private theorem case_10913 : ∃ p : ℕ, p < 10913 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10913 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10913 - 1 : ℕ) = 10912 by rfl, nth_n_10913]
  exact p_lg_13340022481
private theorem cnt_n_10914 : Nat.count Nat.Prime 115513 = 10913 := by
  have hr : countRange 115499 14 = 1 := by decide
  rw [show (115513 : ℕ) = 115499 + 14 by rfl, count_add_eq 115499 14 (by omega), cnt_n_10913, hr]
private theorem nth_n_10914 : Nat.nth Nat.Prime 10913 = 115513 := by
  have hq : Nat.Prime 115513 := (prime_iff_coprime_W337 115513 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10914] at hnth
private theorem case_10914 : ∃ p : ℕ, p < 10914 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10914 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10914 - 1 : ℕ) = 10913 by rfl, nth_n_10914]
  exact p_lg_13343253289
private theorem cnt_n_10915 : Nat.count Nat.Prime 115523 = 10914 := by
  have hr : countRange 115513 10 = 1 := by decide
  rw [show (115523 : ℕ) = 115513 + 10 by rfl, count_add_eq 115513 10 (by omega), cnt_n_10914, hr]
private theorem nth_n_10915 : Nat.nth Nat.Prime 10914 = 115523 := by
  have hq : Nat.Prime 115523 := (prime_iff_coprime_W337 115523 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10915] at hnth
private theorem case_10915 : ∃ p : ℕ, p < 10915 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10915 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10915 - 1 : ℕ) = 10914 by rfl, nth_n_10915]
  exact p_lg_13345563817
private theorem cnt_n_10916 : Nat.count Nat.Prime 115547 = 10915 := by
  have hr : countRange 115523 24 = 1 := by decide
  rw [show (115547 : ℕ) = 115523 + 24 by rfl, count_add_eq 115523 24 (by omega), cnt_n_10915, hr]
private theorem nth_n_10916 : Nat.nth Nat.Prime 10915 = 115547 := by
  have hq : Nat.Prime 115547 := (prime_iff_coprime_W337 115547 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10916] at hnth
private theorem case_10916 : ∃ p : ℕ, p < 10916 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10916 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10916 - 1 : ℕ) = 10915 by rfl, nth_n_10916]
  exact p_lg_13351109329
private theorem cnt_n_10917 : Nat.count Nat.Prime 115553 = 10916 := by
  have hr : countRange 115547 6 = 1 := by decide
  rw [show (115553 : ℕ) = 115547 + 6 by rfl, count_add_eq 115547 6 (by omega), cnt_n_10916, hr]
private theorem nth_n_10917 : Nat.nth Nat.Prime 10916 = 115553 := by
  have hq : Nat.Prime 115553 := (prime_iff_coprime_W337 115553 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10917] at hnth
private theorem case_10917 : ∃ p : ℕ, p < 10917 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10917 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10917 - 1 : ℕ) = 10916 by rfl, nth_n_10917]
  exact p_lg_13352499289
private theorem cnt_n_10918 : Nat.count Nat.Prime 115561 = 10917 := by
  have hr : countRange 115553 8 = 1 := by decide
  rw [show (115561 : ℕ) = 115553 + 8 by rfl, count_add_eq 115553 8 (by omega), cnt_n_10917, hr]
private theorem nth_n_10918 : Nat.nth Nat.Prime 10917 = 115561 := by
  have hq : Nat.Prime 115561 := (prime_iff_coprime_W337 115561 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10918] at hnth
private theorem case_10918 : ∃ p : ℕ, p < 10918 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10918 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10918 - 1 : ℕ) = 10917 by rfl, nth_n_10918]
  exact p_lg_13354344841
private theorem cnt_n_10919 : Nat.count Nat.Prime 115571 = 10918 := by
  have hr : countRange 115561 10 = 1 := by decide
  rw [show (115571 : ℕ) = 115561 + 10 by rfl, count_add_eq 115561 10 (by omega), cnt_n_10918, hr]
private theorem nth_n_10919 : Nat.nth Nat.Prime 10918 = 115571 := by
  have hq : Nat.Prime 115571 := (prime_iff_coprime_W337 115571 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10919] at hnth
private theorem case_10919 : ∃ p : ℕ, p < 10919 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10919 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10919 - 1 : ℕ) = 10918 by rfl, nth_n_10919]
  exact p_lg_13356667921
private theorem cnt_n_10920 : Nat.count Nat.Prime 115589 = 10919 := by
  have hr : countRange 115571 18 = 1 := by decide
  rw [show (115589 : ℕ) = 115571 + 18 by rfl, count_add_eq 115571 18 (by omega), cnt_n_10919, hr]
private theorem nth_n_10920 : Nat.nth Nat.Prime 10919 = 115589 := by
  have hq : Nat.Prime 115589 := (prime_iff_coprime_W337 115589 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10920] at hnth
private theorem case_10920 : ∃ p : ℕ, p < 10920 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10920 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10920 - 1 : ℕ) = 10919 by rfl, nth_n_10920]
  exact p_lg_13360828801
private theorem cnt_n_10921 : Nat.count Nat.Prime 115597 = 10920 := by
  have hr : countRange 115589 8 = 1 := by decide
  rw [show (115597 : ℕ) = 115589 + 8 by rfl, count_add_eq 115589 8 (by omega), cnt_n_10920, hr]
private theorem nth_n_10921 : Nat.nth Nat.Prime 10920 = 115597 := by
  have hq : Nat.Prime 115597 := (prime_iff_coprime_W337 115597 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10921] at hnth
private theorem case_10921 : ∃ p : ℕ, p < 10921 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10921 - 1) ^ 2 - 1) := by
  refine ⟨79, by omega, prime_p_79, ?_⟩
  rw [nth_p_79, show (10921 - 1 : ℕ) = 10920 by rfl, nth_n_10921]
  exact p_lg_13362827209
private theorem cnt_n_10922 : Nat.count Nat.Prime 115601 = 10921 := by
  have hr : countRange 115597 4 = 1 := by decide
  rw [show (115601 : ℕ) = 115597 + 4 by rfl, count_add_eq 115597 4 (by omega), cnt_n_10921, hr]
private theorem nth_n_10922 : Nat.nth Nat.Prime 10921 = 115601 := by
  have hq : Nat.Prime 115601 := (prime_iff_coprime_W337 115601 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10922] at hnth
private theorem case_10922 : ∃ p : ℕ, p < 10922 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10922 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10922 - 1 : ℕ) = 10921 by rfl, nth_n_10922]
  exact p_lg_13363595689
private theorem cnt_n_10923 : Nat.count Nat.Prime 115603 = 10922 := by
  have hr : countRange 115601 2 = 1 := by decide
  rw [show (115603 : ℕ) = 115601 + 2 by rfl, count_add_eq 115601 2 (by omega), cnt_n_10922, hr]
private theorem nth_n_10923 : Nat.nth Nat.Prime 10922 = 115603 := by
  have hq : Nat.Prime 115603 := (prime_iff_coprime_W337 115603 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10923] at hnth
private theorem case_10923 : ∃ p : ℕ, p < 10923 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10923 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10923 - 1 : ℕ) = 10922 by rfl, nth_n_10923]
  exact p_lg_13364057089
private theorem cnt_n_10924 : Nat.count Nat.Prime 115613 = 10923 := by
  have hr : countRange 115603 10 = 1 := by decide
  rw [show (115613 : ℕ) = 115603 + 10 by rfl, count_add_eq 115603 10 (by omega), cnt_n_10923, hr]
private theorem nth_n_10924 : Nat.nth Nat.Prime 10923 = 115613 := by
  have hq : Nat.Prime 115613 := (prime_iff_coprime_W337 115613 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10924] at hnth
private theorem case_10924 : ∃ p : ℕ, p < 10924 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10924 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10924 - 1 : ℕ) = 10923 by rfl, nth_n_10924]
  exact p_lg_13366397809
private theorem cnt_n_10925 : Nat.count Nat.Prime 115631 = 10924 := by
  have hr : countRange 115613 18 = 1 := by decide
  rw [show (115631 : ℕ) = 115613 + 18 by rfl, count_add_eq 115613 18 (by omega), cnt_n_10924, hr]
private theorem nth_n_10925 : Nat.nth Nat.Prime 10924 = 115631 := by
  have hq : Nat.Prime 115631 := (prime_iff_coprime_W337 115631 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10925] at hnth
private theorem case_10925 : ∃ p : ℕ, p < 10925 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10925 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10925 - 1 : ℕ) = 10924 by rfl, nth_n_10925]
  exact p_lg_13370528449
private theorem cnt_n_10926 : Nat.count Nat.Prime 115637 = 10925 := by
  have hr : countRange 115631 6 = 1 := by decide
  rw [show (115637 : ℕ) = 115631 + 6 by rfl, count_add_eq 115631 6 (by omega), cnt_n_10925, hr]
private theorem nth_n_10926 : Nat.nth Nat.Prime 10925 = 115637 := by
  have hq : Nat.Prime 115637 := (prime_iff_coprime_W337 115637 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10926] at hnth
private theorem case_10926 : ∃ p : ℕ, p < 10926 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10926 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10926 - 1 : ℕ) = 10925 by rfl, nth_n_10926]
  exact p_lg_13371915889
private theorem cnt_n_10927 : Nat.count Nat.Prime 115657 = 10926 := by
  have hr : countRange 115637 20 = 1 := by decide
  rw [show (115657 : ℕ) = 115637 + 20 by rfl, count_add_eq 115637 20 (by omega), cnt_n_10926, hr]
private theorem nth_n_10927 : Nat.nth Nat.Prime 10926 = 115657 := by
  have hq : Nat.Prime 115657 := (prime_iff_coprime_W337 115657 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10927] at hnth
private theorem case_10927 : ∃ p : ℕ, p < 10927 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10927 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10927 - 1 : ℕ) = 10926 by rfl, nth_n_10927]
  exact p_lg_13376618377
private theorem cnt_n_10928 : Nat.count Nat.Prime 115663 = 10927 := by
  have hr : countRange 115657 6 = 1 := by decide
  rw [show (115663 : ℕ) = 115657 + 6 by rfl, count_add_eq 115657 6 (by omega), cnt_n_10927, hr]
private theorem nth_n_10928 : Nat.nth Nat.Prime 10927 = 115663 := by
  have hq : Nat.Prime 115663 := (prime_iff_coprime_W337 115663 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10928] at hnth
private theorem case_10928 : ∃ p : ℕ, p < 10928 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10928 - 1) ^ 2 - 1) := by
  refine ⟨61, by omega, prime_p_61, ?_⟩
  rw [nth_p_61, show (10928 - 1 : ℕ) = 10927 by rfl, nth_n_10928]
  exact p_lg_13378009657
private theorem cnt_n_10929 : Nat.count Nat.Prime 115679 = 10928 := by
  have hr : countRange 115663 16 = 1 := by decide
  rw [show (115679 : ℕ) = 115663 + 16 by rfl, count_add_eq 115663 16 (by omega), cnt_n_10928, hr]
private theorem nth_n_10929 : Nat.nth Nat.Prime 10928 = 115679 := by
  have hq : Nat.Prime 115679 := (prime_iff_coprime_W337 115679 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10929] at hnth
private theorem case_10929 : ∃ p : ℕ, p < 10929 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10929 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10929 - 1 : ℕ) = 10928 by rfl, nth_n_10929]
  exact p_lg_13381634521
private theorem cnt_n_10930 : Nat.count Nat.Prime 115693 = 10929 := by
  have hr : countRange 115679 14 = 1 := by decide
  rw [show (115693 : ℕ) = 115679 + 14 by rfl, count_add_eq 115679 14 (by omega), cnt_n_10929, hr]
private theorem nth_n_10930 : Nat.nth Nat.Prime 10929 = 115693 := by
  have hq : Nat.Prime 115693 := (prime_iff_coprime_W337 115693 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10930] at hnth
private theorem case_10930 : ∃ p : ℕ, p < 10930 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10930 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10930 - 1 : ℕ) = 10929 by rfl, nth_n_10930]
  exact p_lg_13384873729
private theorem cnt_n_10931 : Nat.count Nat.Prime 115727 = 10930 := by
  have hr : countRange 115693 34 = 1 := by decide
  rw [show (115727 : ℕ) = 115693 + 34 by rfl, count_add_eq 115693 34 (by omega), cnt_n_10930, hr]
private theorem nth_n_10931 : Nat.nth Nat.Prime 10930 = 115727 := by
  have hq : Nat.Prime 115727 := (prime_iff_coprime_W337 115727 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10931] at hnth
private theorem case_10931 : ∃ p : ℕ, p < 10931 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10931 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10931 - 1 : ℕ) = 10930 by rfl, nth_n_10931]
  exact p_lg_13392738553
private theorem cnt_n_10932 : Nat.count Nat.Prime 115733 = 10931 := by
  have hr : countRange 115727 6 = 1 := by decide
  rw [show (115733 : ℕ) = 115727 + 6 by rfl, count_add_eq 115727 6 (by omega), cnt_n_10931, hr]
private theorem nth_n_10932 : Nat.nth Nat.Prime 10931 = 115733 := by
  have hq : Nat.Prime 115733 := (prime_iff_coprime_W337 115733 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10932] at hnth
private theorem case_10932 : ∃ p : ℕ, p < 10932 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10932 - 1) ^ 2 - 1) := by
  refine ⟨89, by omega, prime_p_89, ?_⟩
  rw [nth_p_89, show (10932 - 1 : ℕ) = 10931 by rfl, nth_n_10932]
  exact p_lg_13394339809
private theorem cnt_n_10933 : Nat.count Nat.Prime 115741 = 10932 := by
  have hr : countRange 115733 8 = 1 := by decide
  rw [show (115741 : ℕ) = 115733 + 8 by rfl, count_add_eq 115733 8 (by omega), cnt_n_10932, hr]
private theorem nth_n_10933 : Nat.nth Nat.Prime 10932 = 115741 := by
  have hq : Nat.Prime 115741 := (prime_iff_coprime_W337 115741 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10933] at hnth
private theorem case_10933 : ∃ p : ℕ, p < 10933 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10933 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10933 - 1 : ℕ) = 10932 by rfl, nth_n_10933]
  exact p_lg_13396003729
private theorem cnt_n_10934 : Nat.count Nat.Prime 115751 = 10933 := by
  have hr : countRange 115741 10 = 1 := by decide
  rw [show (115751 : ℕ) = 115741 + 10 by rfl, count_add_eq 115741 10 (by omega), cnt_n_10933, hr]
private theorem nth_n_10934 : Nat.nth Nat.Prime 10933 = 115751 := by
  have hq : Nat.Prime 115751 := (prime_iff_coprime_W337 115751 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10934] at hnth
private theorem case_10934 : ∃ p : ℕ, p < 10934 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10934 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10934 - 1 : ℕ) = 10933 by rfl, nth_n_10934]
  exact p_lg_13398305881
private theorem cnt_n_10935 : Nat.count Nat.Prime 115757 = 10934 := by
  have hr : countRange 115751 6 = 1 := by decide
  rw [show (115757 : ℕ) = 115751 + 6 by rfl, count_add_eq 115751 6 (by omega), cnt_n_10934, hr]
private theorem nth_n_10935 : Nat.nth Nat.Prime 10934 = 115757 := by
  have hq : Nat.Prime 115757 := (prime_iff_coprime_W337 115757 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10935] at hnth
private theorem case_10935 : ∃ p : ℕ, p < 10935 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10935 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10935 - 1 : ℕ) = 10934 by rfl, nth_n_10935]
  exact p_lg_13399684729
private theorem cnt_n_10936 : Nat.count Nat.Prime 115763 = 10935 := by
  have hr : countRange 115757 6 = 1 := by decide
  rw [show (115763 : ℕ) = 115757 + 6 by rfl, count_add_eq 115757 6 (by omega), cnt_n_10935, hr]
private theorem nth_n_10936 : Nat.nth Nat.Prime 10935 = 115763 := by
  have hq : Nat.Prime 115763 := (prime_iff_coprime_W337 115763 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10936] at hnth
private theorem case_10936 : ∃ p : ℕ, p < 10936 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10936 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10936 - 1 : ℕ) = 10935 by rfl, nth_n_10936]
  exact p_lg_13401072193
private theorem cnt_n_10937 : Nat.count Nat.Prime 115769 = 10936 := by
  have hr : countRange 115763 6 = 1 := by decide
  rw [show (115769 : ℕ) = 115763 + 6 by rfl, count_add_eq 115763 6 (by omega), cnt_n_10936, hr]
private theorem nth_n_10937 : Nat.nth Nat.Prime 10936 = 115769 := by
  have hq : Nat.Prime 115769 := (prime_iff_coprime_W337 115769 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10937] at hnth
private theorem case_10937 : ∃ p : ℕ, p < 10937 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10937 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10937 - 1 : ℕ) = 10936 by rfl, nth_n_10937]
  exact p_lg_13402464841
private theorem cnt_n_10938 : Nat.count Nat.Prime 115771 = 10937 := by
  have hr : countRange 115769 2 = 1 := by decide
  rw [show (115771 : ℕ) = 115769 + 2 by rfl, count_add_eq 115769 2 (by omega), cnt_n_10937, hr]
private theorem nth_n_10938 : Nat.nth Nat.Prime 10937 = 115771 := by
  have hq : Nat.Prime 115771 := (prime_iff_coprime_W337 115771 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10938] at hnth
private theorem case_10938 : ∃ p : ℕ, p < 10938 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10938 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10938 - 1 : ℕ) = 10937 by rfl, nth_n_10938]
  exact p_lg_13402949089
private theorem cnt_n_10939 : Nat.count Nat.Prime 115777 = 10938 := by
  have hr : countRange 115771 6 = 1 := by decide
  rw [show (115777 : ℕ) = 115771 + 6 by rfl, count_add_eq 115771 6 (by omega), cnt_n_10938, hr]
private theorem nth_n_10939 : Nat.nth Nat.Prime 10938 = 115777 := by
  have hq : Nat.Prime 115777 := (prime_iff_coprime_W337 115777 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10939] at hnth
private theorem case_10939 : ∃ p : ℕ, p < 10939 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10939 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10939 - 1 : ℕ) = 10938 by rfl, nth_n_10939]
  exact p_lg_13404313753
private theorem cnt_n_10940 : Nat.count Nat.Prime 115781 = 10939 := by
  have hr : countRange 115777 4 = 1 := by decide
  rw [show (115781 : ℕ) = 115777 + 4 by rfl, count_add_eq 115777 4 (by omega), cnt_n_10939, hr]
private theorem nth_n_10940 : Nat.nth Nat.Prime 10939 = 115781 := by
  have hq : Nat.Prime 115781 := (prime_iff_coprime_W337 115781 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10940] at hnth
private theorem case_10940 : ∃ p : ℕ, p < 10940 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10940 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10940 - 1 : ℕ) = 10939 by rfl, nth_n_10940]
  exact p_lg_13405240249
private theorem cnt_n_10941 : Nat.count Nat.Prime 115783 = 10940 := by
  have hr : countRange 115781 2 = 1 := by decide
  rw [show (115783 : ℕ) = 115781 + 2 by rfl, count_add_eq 115781 2 (by omega), cnt_n_10940, hr]
private theorem nth_n_10941 : Nat.nth Nat.Prime 10940 = 115783 := by
  have hq : Nat.Prime 115783 := (prime_iff_coprime_W337 115783 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10941] at hnth
private theorem case_10941 : ∃ p : ℕ, p < 10941 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10941 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10941 - 1 : ℕ) = 10940 by rfl, nth_n_10941]
  exact p_lg_13405714969
private theorem cnt_n_10942 : Nat.count Nat.Prime 115793 = 10941 := by
  have hr : countRange 115783 10 = 1 := by decide
  rw [show (115793 : ℕ) = 115783 + 10 by rfl, count_add_eq 115783 10 (by omega), cnt_n_10941, hr]
private theorem nth_n_10942 : Nat.nth Nat.Prime 10941 = 115793 := by
  have hq : Nat.Prime 115793 := (prime_iff_coprime_W337 115793 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10942] at hnth
private theorem case_10942 : ∃ p : ℕ, p < 10942 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10942 - 1) ^ 2 - 1) := by
  refine ⟨47, by omega, prime_p_47, ?_⟩
  rw [nth_p_47, show (10942 - 1 : ℕ) = 10941 by rfl, nth_n_10942]
  exact p_lg_13408063369
private theorem cnt_n_10943 : Nat.count Nat.Prime 115807 = 10942 := by
  have hr : countRange 115793 14 = 1 := by decide
  rw [show (115807 : ℕ) = 115793 + 14 by rfl, count_add_eq 115793 14 (by omega), cnt_n_10942, hr]
private theorem nth_n_10943 : Nat.nth Nat.Prime 10942 = 115807 := by
  have hq : Nat.Prime 115807 := (prime_iff_coprime_W337 115807 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10943] at hnth
private theorem case_10943 : ∃ p : ℕ, p < 10943 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10943 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10943 - 1 : ℕ) = 10942 by rfl, nth_n_10943]
  exact p_lg_13411262929
private theorem cnt_n_10944 : Nat.count Nat.Prime 115811 = 10943 := by
  have hr : countRange 115807 4 = 1 := by decide
  rw [show (115811 : ℕ) = 115807 + 4 by rfl, count_add_eq 115807 4 (by omega), cnt_n_10943, hr]
private theorem nth_n_10944 : Nat.nth Nat.Prime 10943 = 115811 := by
  have hq : Nat.Prime 115811 := (prime_iff_coprime_W337 115811 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10944] at hnth
private theorem case_10944 : ∃ p : ℕ, p < 10944 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10944 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10944 - 1 : ℕ) = 10943 by rfl, nth_n_10944]
  exact p_lg_13412219761
private theorem cnt_n_10945 : Nat.count Nat.Prime 115823 = 10944 := by
  have hr : countRange 115811 12 = 1 := by decide
  rw [show (115823 : ℕ) = 115811 + 12 by rfl, count_add_eq 115811 12 (by omega), cnt_n_10944, hr]
private theorem nth_n_10945 : Nat.nth Nat.Prime 10944 = 115823 := by
  have hq : Nat.Prime 115823 := (prime_iff_coprime_W337 115823 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10945] at hnth
private theorem case_10945 : ∃ p : ℕ, p < 10945 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10945 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10945 - 1 : ℕ) = 10944 by rfl, nth_n_10945]
  exact p_lg_13414968289
private theorem cnt_n_10946 : Nat.count Nat.Prime 115831 = 10945 := by
  have hr : countRange 115823 8 = 1 := by decide
  rw [show (115831 : ℕ) = 115823 + 8 by rfl, count_add_eq 115823 8 (by omega), cnt_n_10945, hr]
private theorem nth_n_10946 : Nat.nth Nat.Prime 10945 = 115831 := by
  have hq : Nat.Prime 115831 := (prime_iff_coprime_W337 115831 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10946] at hnth
private theorem case_10946 : ∃ p : ℕ, p < 10946 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10946 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10946 - 1 : ℕ) = 10945 by rfl, nth_n_10946]
  exact p_lg_13416824041
private theorem cnt_n_10947 : Nat.count Nat.Prime 115837 = 10946 := by
  have hr : countRange 115831 6 = 1 := by decide
  rw [show (115837 : ℕ) = 115831 + 6 by rfl, count_add_eq 115831 6 (by omega), cnt_n_10946, hr]
private theorem nth_n_10947 : Nat.nth Nat.Prime 10946 = 115837 := by
  have hq : Nat.Prime 115837 := (prime_iff_coprime_W337 115837 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10947] at hnth
private theorem case_10947 : ∃ p : ℕ, p < 10947 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10947 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10947 - 1 : ℕ) = 10946 by rfl, nth_n_10947]
  exact p_lg_13418235217
private theorem cnt_n_10948 : Nat.count Nat.Prime 115849 = 10947 := by
  have hr : countRange 115837 12 = 1 := by decide
  rw [show (115849 : ℕ) = 115837 + 12 by rfl, count_add_eq 115837 12 (by omega), cnt_n_10947, hr]
private theorem nth_n_10948 : Nat.nth Nat.Prime 10947 = 115849 := by
  have hq : Nat.Prime 115849 := (prime_iff_coprime_W337 115849 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10948] at hnth
private theorem case_10948 : ∃ p : ℕ, p < 10948 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10948 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10948 - 1 : ℕ) = 10947 by rfl, nth_n_10948]
  exact p_lg_13420994281
private theorem cnt_n_10949 : Nat.count Nat.Prime 115853 = 10948 := by
  have hr : countRange 115849 4 = 1 := by decide
  rw [show (115853 : ℕ) = 115849 + 4 by rfl, count_add_eq 115849 4 (by omega), cnt_n_10948, hr]
private theorem nth_n_10949 : Nat.nth Nat.Prime 10948 = 115853 := by
  have hq : Nat.Prime 115853 := (prime_iff_coprime_W337 115853 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10949] at hnth
private theorem case_10949 : ∃ p : ℕ, p < 10949 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10949 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10949 - 1 : ℕ) = 10948 by rfl, nth_n_10949]
  exact p_lg_13421919289
private theorem cnt_n_10950 : Nat.count Nat.Prime 115859 = 10949 := by
  have hr : countRange 115853 6 = 1 := by decide
  rw [show (115859 : ℕ) = 115853 + 6 by rfl, count_add_eq 115853 6 (by omega), cnt_n_10949, hr]
private theorem nth_n_10950 : Nat.nth Nat.Prime 10949 = 115859 := by
  have hq : Nat.Prime 115859 := (prime_iff_coprime_W337 115859 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10950] at hnth
private theorem case_10950 : ∃ p : ℕ, p < 10950 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10950 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10950 - 1 : ℕ) = 10949 by rfl, nth_n_10950]
  exact p_lg_13423308169
private theorem cnt_n_10951 : Nat.count Nat.Prime 115861 = 10950 := by
  have hr : countRange 115859 2 = 1 := by decide
  rw [show (115861 : ℕ) = 115859 + 2 by rfl, count_add_eq 115859 2 (by omega), cnt_n_10950, hr]
private theorem nth_n_10951 : Nat.nth Nat.Prime 10950 = 115861 := by
  have hq : Nat.Prime 115861 := (prime_iff_coprime_W337 115861 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10951] at hnth
private theorem case_10951 : ∃ p : ℕ, p < 10951 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10951 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10951 - 1 : ℕ) = 10950 by rfl, nth_n_10951]
  exact p_lg_13423772281
private theorem cnt_n_10952 : Nat.count Nat.Prime 115873 = 10951 := by
  have hr : countRange 115861 12 = 1 := by decide
  rw [show (115873 : ℕ) = 115861 + 12 by rfl, count_add_eq 115861 12 (by omega), cnt_n_10951, hr]
private theorem nth_n_10952 : Nat.nth Nat.Prime 10951 = 115873 := by
  have hq : Nat.Prime 115873 := (prime_iff_coprime_W337 115873 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10952] at hnth
private theorem case_10952 : ∃ p : ℕ, p < 10952 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10952 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10952 - 1 : ℕ) = 10951 by rfl, nth_n_10952]
  exact p_lg_13426564009
private theorem cnt_n_10953 : Nat.count Nat.Prime 115877 = 10952 := by
  have hr : countRange 115873 4 = 1 := by decide
  rw [show (115877 : ℕ) = 115873 + 4 by rfl, count_add_eq 115873 4 (by omega), cnt_n_10952, hr]
private theorem nth_n_10953 : Nat.nth Nat.Prime 10952 = 115877 := by
  have hq : Nat.Prime 115877 := (prime_iff_coprime_W337 115877 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10953] at hnth
private theorem case_10953 : ∃ p : ℕ, p < 10953 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10953 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10953 - 1 : ℕ) = 10952 by rfl, nth_n_10953]
  exact p_lg_13427479249
private theorem cnt_n_10954 : Nat.count Nat.Prime 115879 = 10953 := by
  have hr : countRange 115877 2 = 1 := by decide
  rw [show (115879 : ℕ) = 115877 + 2 by rfl, count_add_eq 115877 2 (by omega), cnt_n_10953, hr]
private theorem nth_n_10954 : Nat.nth Nat.Prime 10953 = 115879 := by
  have hq : Nat.Prime 115879 := (prime_iff_coprime_W337 115879 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10954] at hnth
private theorem case_10954 : ∃ p : ℕ, p < 10954 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10954 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10954 - 1 : ℕ) = 10953 by rfl, nth_n_10954]
  exact p_lg_13427942929
private theorem cnt_n_10955 : Nat.count Nat.Prime 115883 = 10954 := by
  have hr : countRange 115879 4 = 1 := by decide
  rw [show (115883 : ℕ) = 115879 + 4 by rfl, count_add_eq 115879 4 (by omega), cnt_n_10954, hr]
private theorem nth_n_10955 : Nat.nth Nat.Prime 10954 = 115883 := by
  have hq : Nat.Prime 115883 := (prime_iff_coprime_W337 115883 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10955] at hnth
private theorem case_10955 : ∃ p : ℕ, p < 10955 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10955 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10955 - 1 : ℕ) = 10954 by rfl, nth_n_10955]
  exact p_lg_13428869809
private theorem cnt_n_10956 : Nat.count Nat.Prime 115891 = 10955 := by
  have hr : countRange 115883 8 = 1 := by decide
  rw [show (115891 : ℕ) = 115883 + 8 by rfl, count_add_eq 115883 8 (by omega), cnt_n_10955, hr]
private theorem nth_n_10956 : Nat.nth Nat.Prime 10955 = 115891 := by
  have hq : Nat.Prime 115891 := (prime_iff_coprime_W337 115891 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10956] at hnth
private theorem case_10956 : ∃ p : ℕ, p < 10956 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10956 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10956 - 1 : ℕ) = 10955 by rfl, nth_n_10956]
  exact p_lg_13430728369
private theorem cnt_n_10957 : Nat.count Nat.Prime 115901 = 10956 := by
  have hr : countRange 115891 10 = 1 := by decide
  rw [show (115901 : ℕ) = 115891 + 10 by rfl, count_add_eq 115891 10 (by omega), cnt_n_10956, hr]
private theorem nth_n_10957 : Nat.nth Nat.Prime 10956 = 115901 := by
  have hq : Nat.Prime 115901 := (prime_iff_coprime_W337 115901 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10957] at hnth
private theorem case_10957 : ∃ p : ℕ, p < 10957 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10957 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10957 - 1 : ℕ) = 10956 by rfl, nth_n_10957]
  exact p_lg_13433042089
private theorem cnt_n_10958 : Nat.count Nat.Prime 115903 = 10957 := by
  have hr : countRange 115901 2 = 1 := by decide
  rw [show (115903 : ℕ) = 115901 + 2 by rfl, count_add_eq 115901 2 (by omega), cnt_n_10957, hr]
private theorem nth_n_10958 : Nat.nth Nat.Prime 10957 = 115903 := by
  have hq : Nat.Prime 115903 := (prime_iff_coprime_W337 115903 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10958] at hnth
private theorem case_10958 : ∃ p : ℕ, p < 10958 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10958 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (10958 - 1 : ℕ) = 10957 by rfl, nth_n_10958]
  exact p_lg_13433521537
private theorem cnt_n_10959 : Nat.count Nat.Prime 115931 = 10958 := by
  have hr : countRange 115903 28 = 1 := by decide
  rw [show (115931 : ℕ) = 115903 + 28 by rfl, count_add_eq 115903 28 (by omega), cnt_n_10958, hr]
private theorem nth_n_10959 : Nat.nth Nat.Prime 10958 = 115931 := by
  have hq : Nat.Prime 115931 := (prime_iff_coprime_W337 115931 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10959] at hnth
private theorem case_10959 : ∃ p : ℕ, p < 10959 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10959 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10959 - 1 : ℕ) = 10958 by rfl, nth_n_10959]
  exact p_lg_13440000241
private theorem cnt_n_10960 : Nat.count Nat.Prime 115933 = 10959 := by
  have hr : countRange 115931 2 = 1 := by decide
  rw [show (115933 : ℕ) = 115931 + 2 by rfl, count_add_eq 115931 2 (by omega), cnt_n_10959, hr]
private theorem nth_n_10960 : Nat.nth Nat.Prime 10959 = 115933 := by
  have hq : Nat.Prime 115933 := (prime_iff_coprime_W337 115933 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10960] at hnth
private theorem case_10960 : ∃ p : ℕ, p < 10960 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10960 - 1) ^ 2 - 1) := by
  refine ⟨3, by omega, prime_p_3, ?_⟩
  rw [nth_p_3, show (10960 - 1 : ℕ) = 10959 by rfl, nth_n_10960]
  exact p_lg_13440460513
private theorem cnt_n_10961 : Nat.count Nat.Prime 115963 = 10960 := by
  have hr : countRange 115933 30 = 1 := by decide
  rw [show (115963 : ℕ) = 115933 + 30 by rfl, count_add_eq 115933 30 (by omega), cnt_n_10960, hr]
private theorem nth_n_10961 : Nat.nth Nat.Prime 10960 = 115963 := by
  have hq : Nat.Prime 115963 := (prime_iff_coprime_W337 115963 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10961] at hnth
private theorem case_10961 : ∃ p : ℕ, p < 10961 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10961 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10961 - 1 : ℕ) = 10960 by rfl, nth_n_10961]
  exact p_lg_13447417657
private theorem cnt_n_10962 : Nat.count Nat.Prime 115979 = 10961 := by
  have hr : countRange 115963 16 = 1 := by decide
  rw [show (115979 : ℕ) = 115963 + 16 by rfl, count_add_eq 115963 16 (by omega), cnt_n_10961, hr]
private theorem nth_n_10962 : Nat.nth Nat.Prime 10961 = 115979 := by
  have hq : Nat.Prime 115979 := (prime_iff_coprime_W337 115979 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10962] at hnth
private theorem case_10962 : ∃ p : ℕ, p < 10962 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10962 - 1) ^ 2 - 1) := by
  refine ⟨139, by omega, prime_p_139, ?_⟩
  rw [nth_p_139, show (10962 - 1 : ℕ) = 10961 by rfl, nth_n_10962]
  exact p_lg_13451763649
private theorem cnt_n_10963 : Nat.count Nat.Prime 115981 = 10962 := by
  have hr : countRange 115979 2 = 1 := by decide
  rw [show (115981 : ℕ) = 115979 + 2 by rfl, count_add_eq 115979 2 (by omega), cnt_n_10962, hr]
private theorem nth_n_10963 : Nat.nth Nat.Prime 10962 = 115981 := by
  have hq : Nat.Prime 115981 := (prime_iff_coprime_W337 115981 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10963] at hnth
private theorem case_10963 : ∃ p : ℕ, p < 10963 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10963 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10963 - 1 : ℕ) = 10962 by rfl, nth_n_10963]
  exact p_lg_13451604241
private theorem cnt_n_10964 : Nat.count Nat.Prime 115987 = 10963 := by
  have hr : countRange 115981 6 = 1 := by decide
  rw [show (115987 : ℕ) = 115981 + 6 by rfl, count_add_eq 115981 6 (by omega), cnt_n_10963, hr]
private theorem nth_n_10964 : Nat.nth Nat.Prime 10963 = 115987 := by
  have hq : Nat.Prime 115987 := (prime_iff_coprime_W337 115987 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10964] at hnth
private theorem case_10964 : ∃ p : ℕ, p < 10964 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10964 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10964 - 1 : ℕ) = 10963 by rfl, nth_n_10964]
  exact p_lg_13452987649
private theorem cnt_n_10965 : Nat.count Nat.Prime 116009 = 10964 := by
  have hr : countRange 115987 22 = 1 := by decide
  rw [show (116009 : ℕ) = 115987 + 22 by rfl, count_add_eq 115987 22 (by omega), cnt_n_10964, hr]
private theorem nth_n_10965 : Nat.nth Nat.Prime 10964 = 116009 := by
  have hq : Nat.Prime 116009 := (prime_iff_coprime_W337 116009 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10965] at hnth
private theorem case_10965 : ∃ p : ℕ, p < 10965 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10965 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10965 - 1 : ℕ) = 10964 by rfl, nth_n_10965]
  exact p_lg_13458089041
private theorem cnt_n_10966 : Nat.count Nat.Prime 116027 = 10965 := by
  have hr : countRange 116009 18 = 1 := by decide
  rw [show (116027 : ℕ) = 116009 + 18 by rfl, count_add_eq 116009 18 (by omega), cnt_n_10965, hr]
private theorem nth_n_10966 : Nat.nth Nat.Prime 10965 = 116027 := by
  have hq : Nat.Prime 116027 := (prime_iff_coprime_W337 116027 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10966] at hnth
private theorem case_10966 : ∃ p : ℕ, p < 10966 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10966 - 1) ^ 2 - 1) := by
  refine ⟨59, by omega, prime_p_59, ?_⟩
  rw [nth_p_59, show (10966 - 1 : ℕ) = 10965 by rfl, nth_n_10966]
  exact p_lg_13462341457
private theorem cnt_n_10967 : Nat.count Nat.Prime 116041 = 10966 := by
  have hr : countRange 116027 14 = 1 := by decide
  rw [show (116041 : ℕ) = 116027 + 14 by rfl, count_add_eq 116027 14 (by omega), cnt_n_10966, hr]
private theorem nth_n_10967 : Nat.nth Nat.Prime 10966 = 116041 := by
  have hq : Nat.Prime 116041 := (prime_iff_coprime_W337 116041 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10967] at hnth
private theorem case_10967 : ∃ p : ℕ, p < 10967 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10967 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10967 - 1 : ℕ) = 10966 by rfl, nth_n_10967]
  exact p_lg_13465513801
private theorem cnt_n_10968 : Nat.count Nat.Prime 116047 = 10967 := by
  have hr : countRange 116041 6 = 1 := by decide
  rw [show (116047 : ℕ) = 116041 + 6 by rfl, count_add_eq 116041 6 (by omega), cnt_n_10967, hr]
private theorem nth_n_10968 : Nat.nth Nat.Prime 10967 = 116047 := by
  have hq : Nat.Prime 116047 := (prime_iff_coprime_W337 116047 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10968] at hnth
private theorem case_10968 : ∃ p : ℕ, p < 10968 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10968 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10968 - 1 : ℕ) = 10967 by rfl, nth_n_10968]
  exact p_lg_13466906329
private theorem cnt_n_10969 : Nat.count Nat.Prime 116089 = 10968 := by
  have hr : countRange 116047 42 = 1 := by decide
  rw [show (116089 : ℕ) = 116047 + 42 by rfl, count_add_eq 116047 42 (by omega), cnt_n_10968, hr]
private theorem nth_n_10969 : Nat.nth Nat.Prime 10968 = 116089 := by
  have hq : Nat.Prime 116089 := (prime_iff_coprime_W337 116089 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10969] at hnth
private theorem case_10969 : ∃ p : ℕ, p < 10969 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10969 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10969 - 1 : ℕ) = 10968 by rfl, nth_n_10969]
  exact p_lg_13476656209
private theorem cnt_n_10970 : Nat.count Nat.Prime 116099 = 10969 := by
  have hr : countRange 116089 10 = 1 := by decide
  rw [show (116099 : ℕ) = 116089 + 10 by rfl, count_add_eq 116089 10 (by omega), cnt_n_10969, hr]
private theorem nth_n_10970 : Nat.nth Nat.Prime 10969 = 116099 := by
  have hq : Nat.Prime 116099 := (prime_iff_coprime_W337 116099 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10970] at hnth
private theorem case_10970 : ∃ p : ℕ, p < 10970 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10970 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10970 - 1 : ℕ) = 10969 by rfl, nth_n_10970]
  exact p_lg_13478978761
private theorem cnt_n_10971 : Nat.count Nat.Prime 116101 = 10970 := by
  have hr : countRange 116099 2 = 1 := by decide
  rw [show (116101 : ℕ) = 116099 + 2 by rfl, count_add_eq 116099 2 (by omega), cnt_n_10970, hr]
private theorem nth_n_10971 : Nat.nth Nat.Prime 10970 = 116101 := by
  have hq : Nat.Prime 116101 := (prime_iff_coprime_W337 116101 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10971] at hnth
private theorem case_10971 : ∃ p : ℕ, p < 10971 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10971 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10971 - 1 : ℕ) = 10970 by rfl, nth_n_10971]
  exact p_lg_13479442489
private theorem cnt_n_10972 : Nat.count Nat.Prime 116107 = 10971 := by
  have hr : countRange 116101 6 = 1 := by decide
  rw [show (116107 : ℕ) = 116101 + 6 by rfl, count_add_eq 116101 6 (by omega), cnt_n_10971, hr]
private theorem nth_n_10972 : Nat.nth Nat.Prime 10971 = 116107 := by
  have hq : Nat.Prime 116107 := (prime_iff_coprime_W337 116107 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10972] at hnth
private theorem case_10972 : ∃ p : ℕ, p < 10972 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10972 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10972 - 1 : ℕ) = 10971 by rfl, nth_n_10972]
  exact p_lg_13480835737
private theorem cnt_n_10973 : Nat.count Nat.Prime 116113 = 10972 := by
  have hr : countRange 116107 6 = 1 := by decide
  rw [show (116113 : ℕ) = 116107 + 6 by rfl, count_add_eq 116107 6 (by omega), cnt_n_10972, hr]
private theorem nth_n_10973 : Nat.nth Nat.Prime 10972 = 116113 := by
  have hq : Nat.Prime 116113 := (prime_iff_coprime_W337 116113 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10973] at hnth
private theorem case_10973 : ∃ p : ℕ, p < 10973 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10973 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10973 - 1 : ℕ) = 10972 by rfl, nth_n_10973]
  exact p_lg_13482228889
private theorem cnt_n_10974 : Nat.count Nat.Prime 116131 = 10973 := by
  have hr : countRange 116113 18 = 1 := by decide
  rw [show (116131 : ℕ) = 116113 + 18 by rfl, count_add_eq 116113 18 (by omega), cnt_n_10973, hr]
private theorem nth_n_10974 : Nat.nth Nat.Prime 10973 = 116131 := by
  have hq : Nat.Prime 116131 := (prime_iff_coprime_W337 116131 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10974] at hnth
private theorem case_10974 : ∃ p : ℕ, p < 10974 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10974 - 1) ^ 2 - 1) := by
  refine ⟨41, by omega, prime_p_41, ?_⟩
  rw [nth_p_41, show (10974 - 1 : ℕ) = 10973 by rfl, nth_n_10974]
  exact p_lg_13486441201
private theorem cnt_n_10975 : Nat.count Nat.Prime 116141 = 10974 := by
  have hr : countRange 116131 10 = 1 := by decide
  rw [show (116141 : ℕ) = 116131 + 10 by rfl, count_add_eq 116131 10 (by omega), cnt_n_10974, hr]
private theorem nth_n_10975 : Nat.nth Nat.Prime 10974 = 116141 := by
  have hq : Nat.Prime 116141 := (prime_iff_coprime_W337 116141 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10975] at hnth
private theorem case_10975 : ∃ p : ℕ, p < 10975 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10975 - 1) ^ 2 - 1) := by
  refine ⟨37, by omega, prime_p_37, ?_⟩
  rw [nth_p_37, show (10975 - 1 : ℕ) = 10974 by rfl, nth_n_10975]
  exact p_lg_13488756529
private theorem cnt_n_10976 : Nat.count Nat.Prime 116159 = 10975 := by
  have hr : countRange 116141 18 = 1 := by decide
  rw [show (116159 : ℕ) = 116141 + 18 by rfl, count_add_eq 116141 18 (by omega), cnt_n_10975, hr]
private theorem nth_n_10976 : Nat.nth Nat.Prime 10975 = 116159 := by
  have hq : Nat.Prime 116159 := (prime_iff_coprime_W337 116159 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10976] at hnth
private theorem case_10976 : ∃ p : ℕ, p < 10976 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10976 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10976 - 1 : ℕ) = 10975 by rfl, nth_n_10976]
  exact p_lg_13492913569
private theorem cnt_n_10977 : Nat.count Nat.Prime 116167 = 10976 := by
  have hr : countRange 116159 8 = 1 := by decide
  rw [show (116167 : ℕ) = 116159 + 8 by rfl, count_add_eq 116159 8 (by omega), cnt_n_10976, hr]
private theorem nth_n_10977 : Nat.nth Nat.Prime 10976 = 116167 := by
  have hq : Nat.Prime 116167 := (prime_iff_coprime_W337 116167 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10977] at hnth
private theorem case_10977 : ∃ p : ℕ, p < 10977 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10977 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10977 - 1 : ℕ) = 10976 by rfl, nth_n_10977]
  exact p_lg_13494772849
private theorem cnt_n_10978 : Nat.count Nat.Prime 116177 = 10977 := by
  have hr : countRange 116167 10 = 1 := by decide
  rw [show (116177 : ℕ) = 116167 + 10 by rfl, count_add_eq 116167 10 (by omega), cnt_n_10977, hr]
private theorem nth_n_10978 : Nat.nth Nat.Prime 10977 = 116177 := by
  have hq : Nat.Prime 116177 := (prime_iff_coprime_W337 116177 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10978] at hnth
private theorem case_10978 : ∃ p : ℕ, p < 10978 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10978 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10978 - 1 : ℕ) = 10977 by rfl, nth_n_10978]
  exact p_lg_13497095449
private theorem cnt_n_10979 : Nat.count Nat.Prime 116189 = 10978 := by
  have hr : countRange 116177 12 = 1 := by decide
  rw [show (116189 : ℕ) = 116177 + 12 by rfl, count_add_eq 116177 12 (by omega), cnt_n_10978, hr]
private theorem nth_n_10979 : Nat.nth Nat.Prime 10978 = 116189 := by
  have hq : Nat.Prime 116189 := (prime_iff_coprime_W337 116189 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10979] at hnth
private theorem case_10979 : ∃ p : ℕ, p < 10979 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10979 - 1) ^ 2 - 1) := by
  refine ⟨53, by omega, prime_p_53, ?_⟩
  rw [nth_p_53, show (10979 - 1 : ℕ) = 10978 by rfl, nth_n_10979]
  exact p_lg_13499941801
private theorem cnt_n_10980 : Nat.count Nat.Prime 116191 = 10979 := by
  have hr : countRange 116189 2 = 1 := by decide
  rw [show (116191 : ℕ) = 116189 + 2 by rfl, count_add_eq 116189 2 (by omega), cnt_n_10979, hr]
private theorem nth_n_10980 : Nat.nth Nat.Prime 10979 = 116191 := by
  have hq : Nat.Prime 116191 := (prime_iff_coprime_W337 116191 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10980] at hnth
private theorem case_10980 : ∃ p : ℕ, p < 10980 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10980 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10980 - 1 : ℕ) = 10979 by rfl, nth_n_10980]
  exact p_lg_13500352969
private theorem cnt_n_10981 : Nat.count Nat.Prime 116201 = 10980 := by
  have hr : countRange 116191 10 = 1 := by decide
  rw [show (116201 : ℕ) = 116191 + 10 by rfl, count_add_eq 116191 10 (by omega), cnt_n_10980, hr]
private theorem nth_n_10981 : Nat.nth Nat.Prime 10980 = 116201 := by
  have hq : Nat.Prime 116201 := (prime_iff_coprime_W337 116201 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10981] at hnth
private theorem case_10981 : ∃ p : ℕ, p < 10981 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10981 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10981 - 1 : ℕ) = 10980 by rfl, nth_n_10981]
  exact p_lg_13502675881
private theorem cnt_n_10982 : Nat.count Nat.Prime 116239 = 10981 := by
  have hr : countRange 116201 38 = 1 := by decide
  rw [show (116239 : ℕ) = 116201 + 38 by rfl, count_add_eq 116201 38 (by omega), cnt_n_10981, hr]
private theorem nth_n_10982 : Nat.nth Nat.Prime 10981 = 116239 := by
  have hq : Nat.Prime 116239 := (prime_iff_coprime_W337 116239 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10982] at hnth
private theorem case_10982 : ∃ p : ℕ, p < 10982 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10982 - 1) ^ 2 - 1) := by
  refine ⟨29, by omega, prime_p_29, ?_⟩
  rw [nth_p_29, show (10982 - 1 : ℕ) = 10981 by rfl, nth_n_10982]
  exact p_lg_13511517001
private theorem cnt_n_10983 : Nat.count Nat.Prime 116243 = 10982 := by
  have hr : countRange 116239 4 = 1 := by decide
  rw [show (116243 : ℕ) = 116239 + 4 by rfl, count_add_eq 116239 4 (by omega), cnt_n_10982, hr]
private theorem nth_n_10983 : Nat.nth Nat.Prime 10982 = 116243 := by
  have hq : Nat.Prime 116243 := (prime_iff_coprime_W337 116243 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10983] at hnth
private theorem case_10983 : ∃ p : ℕ, p < 10983 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10983 - 1) ^ 2 - 1) := by
  refine ⟨19, by omega, prime_p_19, ?_⟩
  rw [nth_p_19, show (10983 - 1 : ℕ) = 10982 by rfl, nth_n_10983]
  exact p_lg_13512439537
private theorem cnt_n_10984 : Nat.count Nat.Prime 116257 = 10983 := by
  have hr : countRange 116243 14 = 1 := by decide
  rw [show (116257 : ℕ) = 116243 + 14 by rfl, count_add_eq 116243 14 (by omega), cnt_n_10983, hr]
private theorem nth_n_10984 : Nat.nth Nat.Prime 10983 = 116257 := by
  have hq : Nat.Prime 116257 := (prime_iff_coprime_W337 116257 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10984] at hnth
private theorem case_10984 : ∃ p : ℕ, p < 10984 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10984 - 1) ^ 2 - 1) := by
  refine ⟨73, by omega, prime_p_73, ?_⟩
  rw [nth_p_73, show (10984 - 1 : ℕ) = 10983 by rfl, nth_n_10984]
  exact p_lg_13515824737
private theorem cnt_n_10985 : Nat.count Nat.Prime 116269 = 10984 := by
  have hr : countRange 116257 12 = 1 := by decide
  rw [show (116269 : ℕ) = 116257 + 12 by rfl, count_add_eq 116257 12 (by omega), cnt_n_10984, hr]
private theorem nth_n_10985 : Nat.nth Nat.Prime 10984 = 116269 := by
  have hq : Nat.Prime 116269 := (prime_iff_coprime_W337 116269 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10985] at hnth
private theorem case_10985 : ∃ p : ℕ, p < 10985 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10985 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10985 - 1 : ℕ) = 10984 by rfl, nth_n_10985]
  exact p_lg_13518481321
private theorem cnt_n_10986 : Nat.count Nat.Prime 116273 = 10985 := by
  have hr : countRange 116269 4 = 1 := by decide
  rw [show (116273 : ℕ) = 116269 + 4 by rfl, count_add_eq 116269 4 (by omega), cnt_n_10985, hr]
private theorem nth_n_10986 : Nat.nth Nat.Prime 10985 = 116273 := by
  have hq : Nat.Prime 116273 := (prime_iff_coprime_W337 116273 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10986] at hnth
private theorem case_10986 : ∃ p : ℕ, p < 10986 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10986 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10986 - 1 : ℕ) = 10985 by rfl, nth_n_10986]
  exact p_lg_13519414009
private theorem cnt_n_10987 : Nat.count Nat.Prime 116279 = 10986 := by
  have hr : countRange 116273 6 = 1 := by decide
  rw [show (116279 : ℕ) = 116273 + 6 by rfl, count_add_eq 116273 6 (by omega), cnt_n_10986, hr]
private theorem nth_n_10987 : Nat.nth Nat.Prime 10986 = 116279 := by
  have hq : Nat.Prime 116279 := (prime_iff_coprime_W337 116279 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10987] at hnth
private theorem case_10987 : ∃ p : ℕ, p < 10987 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10987 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10987 - 1 : ℕ) = 10986 by rfl, nth_n_10987]
  exact p_lg_13520806801
private theorem cnt_n_10988 : Nat.count Nat.Prime 116293 = 10987 := by
  have hr : countRange 116279 14 = 1 := by decide
  rw [show (116293 : ℕ) = 116279 + 14 by rfl, count_add_eq 116279 14 (by omega), cnt_n_10987, hr]
private theorem nth_n_10988 : Nat.nth Nat.Prime 10987 = 116293 := by
  have hq : Nat.Prime 116293 := (prime_iff_coprime_W337 116293 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10988] at hnth
private theorem case_10988 : ∃ p : ℕ, p < 10988 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10988 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10988 - 1 : ℕ) = 10987 by rfl, nth_n_10988]
  exact p_lg_13524062809
private theorem cnt_n_10989 : Nat.count Nat.Prime 116329 = 10988 := by
  have hr : countRange 116293 36 = 1 := by decide
  rw [show (116329 : ℕ) = 116293 + 36 by rfl, count_add_eq 116293 36 (by omega), cnt_n_10988, hr]
private theorem nth_n_10989 : Nat.nth Nat.Prime 10988 = 116329 := by
  have hq : Nat.Prime 116329 := (prime_iff_coprime_W337 116329 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10989] at hnth
private theorem case_10989 : ∃ p : ℕ, p < 10989 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10989 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10989 - 1 : ℕ) = 10988 by rfl, nth_n_10989]
  exact p_lg_13532437921
private theorem cnt_n_10990 : Nat.count Nat.Prime 116341 = 10989 := by
  have hr : countRange 116329 12 = 1 := by decide
  rw [show (116341 : ℕ) = 116329 + 12 by rfl, count_add_eq 116329 12 (by omega), cnt_n_10989, hr]
private theorem nth_n_10990 : Nat.nth Nat.Prime 10989 = 116341 := by
  have hq : Nat.Prime 116341 := (prime_iff_coprime_W337 116341 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10990] at hnth
private theorem case_10990 : ∃ p : ℕ, p < 10990 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10990 - 1) ^ 2 - 1) := by
  refine ⟨83, by omega, prime_p_83, ?_⟩
  rw [nth_p_83, show (10990 - 1 : ℕ) = 10989 by rfl, nth_n_10990]
  exact p_lg_13535414041
private theorem cnt_n_10991 : Nat.count Nat.Prime 116351 = 10990 := by
  have hr : countRange 116341 10 = 1 := by decide
  rw [show (116351 : ℕ) = 116341 + 10 by rfl, count_add_eq 116341 10 (by omega), cnt_n_10990, hr]
private theorem nth_n_10991 : Nat.nth Nat.Prime 10990 = 116351 := by
  have hq : Nat.Prime 116351 := (prime_iff_coprime_W337 116351 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10991] at hnth
private theorem case_10991 : ∃ p : ℕ, p < 10991 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10991 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10991 - 1 : ℕ) = 10990 by rfl, nth_n_10991]
  exact p_lg_13537556881
private theorem cnt_n_10992 : Nat.count Nat.Prime 116359 = 10991 := by
  have hr : countRange 116351 8 = 1 := by decide
  rw [show (116359 : ℕ) = 116351 + 8 by rfl, count_add_eq 116351 8 (by omega), cnt_n_10991, hr]
private theorem nth_n_10992 : Nat.nth Nat.Prime 10991 = 116359 := by
  have hq : Nat.Prime 116359 := (prime_iff_coprime_W337 116359 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10992] at hnth
private theorem case_10992 : ∃ p : ℕ, p < 10992 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10992 - 1) ^ 2 - 1) := by
  refine ⟨7, by omega, prime_p_7, ?_⟩
  rw [nth_p_7, show (10992 - 1 : ℕ) = 10991 by rfl, nth_n_10992]
  exact p_lg_13539417169
private theorem cnt_n_10993 : Nat.count Nat.Prime 116371 = 10992 := by
  have hr : countRange 116359 12 = 1 := by decide
  rw [show (116371 : ℕ) = 116359 + 12 by rfl, count_add_eq 116359 12 (by omega), cnt_n_10992, hr]
private theorem nth_n_10993 : Nat.nth Nat.Prime 10992 = 116371 := by
  have hq : Nat.Prime 116371 := (prime_iff_coprime_W337 116371 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10993] at hnth
private theorem case_10993 : ∃ p : ℕ, p < 10993 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10993 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10993 - 1 : ℕ) = 10992 by rfl, nth_n_10993]
  exact p_lg_13542210601
private theorem cnt_n_10994 : Nat.count Nat.Prime 116381 = 10993 := by
  have hr : countRange 116371 10 = 1 := by decide
  rw [show (116381 : ℕ) = 116371 + 10 by rfl, count_add_eq 116371 10 (by omega), cnt_n_10993, hr]
private theorem nth_n_10994 : Nat.nth Nat.Prime 10993 = 116381 := by
  have hq : Nat.Prime 116381 := (prime_iff_coprime_W337 116381 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10994] at hnth
private theorem case_10994 : ∃ p : ℕ, p < 10994 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10994 - 1) ^ 2 - 1) := by
  refine ⟨11, by omega, prime_p_11, ?_⟩
  rw [nth_p_11, show (10994 - 1 : ℕ) = 10993 by rfl, nth_n_10994]
  exact p_lg_13544538121
private theorem cnt_n_10995 : Nat.count Nat.Prime 116387 = 10994 := by
  have hr : countRange 116381 6 = 1 := by decide
  rw [show (116387 : ℕ) = 116381 + 6 by rfl, count_add_eq 116381 6 (by omega), cnt_n_10994, hr]
private theorem nth_n_10995 : Nat.nth Nat.Prime 10994 = 116387 := by
  have hq : Nat.Prime 116387 := (prime_iff_coprime_W337 116387 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10995] at hnth
private theorem case_10995 : ∃ p : ℕ, p < 10995 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10995 - 1) ^ 2 - 1) := by
  refine ⟨5, by omega, prime_p_5, ?_⟩
  rw [nth_p_5, show (10995 - 1 : ℕ) = 10994 by rfl, nth_n_10995]
  exact p_lg_13545933889
private theorem cnt_n_10996 : Nat.count Nat.Prime 116411 = 10995 := by
  have hr : countRange 116387 24 = 1 := by decide
  rw [show (116411 : ℕ) = 116387 + 24 by rfl, count_add_eq 116387 24 (by omega), cnt_n_10995, hr]
private theorem nth_n_10996 : Nat.nth Nat.Prime 10995 = 116411 := by
  have hq : Nat.Prime 116411 := (prime_iff_coprime_W337 116411 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10996] at hnth
private theorem case_10996 : ∃ p : ℕ, p < 10996 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10996 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10996 - 1 : ℕ) = 10995 by rfl, nth_n_10996]
  exact p_lg_13551522601
private theorem cnt_n_10997 : Nat.count Nat.Prime 116423 = 10996 := by
  have hr : countRange 116411 12 = 1 := by decide
  rw [show (116423 : ℕ) = 116411 + 12 by rfl, count_add_eq 116411 12 (by omega), cnt_n_10996, hr]
private theorem nth_n_10997 : Nat.nth Nat.Prime 10996 = 116423 := by
  have hq : Nat.Prime 116423 := (prime_iff_coprime_W337 116423 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10997] at hnth
private theorem case_10997 : ∃ p : ℕ, p < 10997 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10997 - 1) ^ 2 - 1) := by
  refine ⟨13, by omega, prime_p_13, ?_⟩
  rw [nth_p_13, show (10997 - 1 : ℕ) = 10996 by rfl, nth_n_10997]
  exact p_lg_13554316609
private theorem cnt_n_10998 : Nat.count Nat.Prime 116437 = 10997 := by
  have hr : countRange 116423 14 = 1 := by decide
  rw [show (116437 : ℕ) = 116423 + 14 by rfl, count_add_eq 116423 14 (by omega), cnt_n_10997, hr]
private theorem nth_n_10998 : Nat.nth Nat.Prime 10997 = 116437 := by
  have hq : Nat.Prime 116437 := (prime_iff_coprime_W337 116437 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10998] at hnth
private theorem case_10998 : ∃ p : ℕ, p < 10998 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10998 - 1) ^ 2 - 1) := by
  refine ⟨17, by omega, prime_p_17, ?_⟩
  rw [nth_p_17, show (10998 - 1 : ℕ) = 10997 by rfl, nth_n_10998]
  exact p_lg_13557578449
private theorem cnt_n_10999 : Nat.count Nat.Prime 116443 = 10998 := by
  have hr : countRange 116437 6 = 1 := by decide
  rw [show (116443 : ℕ) = 116437 + 6 by rfl, count_add_eq 116437 6 (by omega), cnt_n_10998, hr]
private theorem nth_n_10999 : Nat.nth Nat.Prime 10998 = 116443 := by
  have hq : Nat.Prime 116443 := (prime_iff_coprime_W337 116443 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_10999] at hnth
private theorem case_10999 : ∃ p : ℕ, p < 10999 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (10999 - 1) ^ 2 - 1) := by
  refine ⟨47, by omega, prime_p_47, ?_⟩
  rw [nth_p_47, show (10999 - 1 : ℕ) = 10998 by rfl, nth_n_10999]
  exact p_lg_13559016769
private theorem cnt_n_11000 : Nat.count Nat.Prime 116447 = 10999 := by
  have hr : countRange 116443 4 = 1 := by decide
  rw [show (116447 : ℕ) = 116443 + 4 by rfl, count_add_eq 116443 4 (by omega), cnt_n_10999, hr]
private theorem nth_n_11000 : Nat.nth Nat.Prime 10999 = 116447 := by
  have hq : Nat.Prime 116447 := (prime_iff_coprime_W337 116447 (by omega) (by omega)).mpr (by decide)
  have hnth := Nat.nth_count hq
  rwa [cnt_n_11000] at hnth
private theorem case_11000 : ∃ p : ℕ, p < 11000 ∧ p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (11000 - 1) ^ 2 - 1) := by
  refine ⟨31, by omega, prime_p_31, ?_⟩
  rw [nth_p_31, show (11000 - 1 : ℕ) = 10999 by rfl, nth_n_11000]
  exact p_lg_13559919937

end OeisA238585_H2_Helpers

theorem OMA.solution : OMA.R_OeisA238585_conjecture_5_R1_H2_R1_H1_R1.H2 := by
  intro n hn1 hn2 _
  by_cases h_10750 : n ≤ 10750
  ·
    by_cases h_10625 : n ≤ 10625
    ·
      by_cases h_10562 : n ≤ 10562
      ·
        by_cases h_10531 : n ≤ 10531
        ·
          by_cases h_10515 : n ≤ 10515
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10501
            · exact OeisA238585_H2_Helpers.case_10502
            · exact OeisA238585_H2_Helpers.case_10503
            · exact OeisA238585_H2_Helpers.case_10504
            · exact OeisA238585_H2_Helpers.case_10505
            · exact OeisA238585_H2_Helpers.case_10506
            · exact OeisA238585_H2_Helpers.case_10507
            · exact OeisA238585_H2_Helpers.case_10508
            · exact OeisA238585_H2_Helpers.case_10509
            · exact OeisA238585_H2_Helpers.case_10510
            · exact OeisA238585_H2_Helpers.case_10511
            · exact OeisA238585_H2_Helpers.case_10512
            · exact OeisA238585_H2_Helpers.case_10513
            · exact OeisA238585_H2_Helpers.case_10514
            · exact OeisA238585_H2_Helpers.case_10515
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10516
            · exact OeisA238585_H2_Helpers.case_10517
            · exact OeisA238585_H2_Helpers.case_10518
            · exact OeisA238585_H2_Helpers.case_10519
            · exact OeisA238585_H2_Helpers.case_10520
            · exact OeisA238585_H2_Helpers.case_10521
            · exact OeisA238585_H2_Helpers.case_10522
            · exact OeisA238585_H2_Helpers.case_10523
            · exact OeisA238585_H2_Helpers.case_10524
            · exact OeisA238585_H2_Helpers.case_10525
            · exact OeisA238585_H2_Helpers.case_10526
            · exact OeisA238585_H2_Helpers.case_10527
            · exact OeisA238585_H2_Helpers.case_10528
            · exact OeisA238585_H2_Helpers.case_10529
            · exact OeisA238585_H2_Helpers.case_10530
            · exact OeisA238585_H2_Helpers.case_10531
        ·
          by_cases h_10546 : n ≤ 10546
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10532
            · exact OeisA238585_H2_Helpers.case_10533
            · exact OeisA238585_H2_Helpers.case_10534
            · exact OeisA238585_H2_Helpers.case_10535
            · exact OeisA238585_H2_Helpers.case_10536
            · exact OeisA238585_H2_Helpers.case_10537
            · exact OeisA238585_H2_Helpers.case_10538
            · exact OeisA238585_H2_Helpers.case_10539
            · exact OeisA238585_H2_Helpers.case_10540
            · exact OeisA238585_H2_Helpers.case_10541
            · exact OeisA238585_H2_Helpers.case_10542
            · exact OeisA238585_H2_Helpers.case_10543
            · exact OeisA238585_H2_Helpers.case_10544
            · exact OeisA238585_H2_Helpers.case_10545
            · exact OeisA238585_H2_Helpers.case_10546
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10547
            · exact OeisA238585_H2_Helpers.case_10548
            · exact OeisA238585_H2_Helpers.case_10549
            · exact OeisA238585_H2_Helpers.case_10550
            · exact OeisA238585_H2_Helpers.case_10551
            · exact OeisA238585_H2_Helpers.case_10552
            · exact OeisA238585_H2_Helpers.case_10553
            · exact OeisA238585_H2_Helpers.case_10554
            · exact OeisA238585_H2_Helpers.case_10555
            · exact OeisA238585_H2_Helpers.case_10556
            · exact OeisA238585_H2_Helpers.case_10557
            · exact OeisA238585_H2_Helpers.case_10558
            · exact OeisA238585_H2_Helpers.case_10559
            · exact OeisA238585_H2_Helpers.case_10560
            · exact OeisA238585_H2_Helpers.case_10561
            · exact OeisA238585_H2_Helpers.case_10562
      ·
        by_cases h_10593 : n ≤ 10593
        ·
          by_cases h_10577 : n ≤ 10577
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10563
            · exact OeisA238585_H2_Helpers.case_10564
            · exact OeisA238585_H2_Helpers.case_10565
            · exact OeisA238585_H2_Helpers.case_10566
            · exact OeisA238585_H2_Helpers.case_10567
            · exact OeisA238585_H2_Helpers.case_10568
            · exact OeisA238585_H2_Helpers.case_10569
            · exact OeisA238585_H2_Helpers.case_10570
            · exact OeisA238585_H2_Helpers.case_10571
            · exact OeisA238585_H2_Helpers.case_10572
            · exact OeisA238585_H2_Helpers.case_10573
            · exact OeisA238585_H2_Helpers.case_10574
            · exact OeisA238585_H2_Helpers.case_10575
            · exact OeisA238585_H2_Helpers.case_10576
            · exact OeisA238585_H2_Helpers.case_10577
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10578
            · exact OeisA238585_H2_Helpers.case_10579
            · exact OeisA238585_H2_Helpers.case_10580
            · exact OeisA238585_H2_Helpers.case_10581
            · exact OeisA238585_H2_Helpers.case_10582
            · exact OeisA238585_H2_Helpers.case_10583
            · exact OeisA238585_H2_Helpers.case_10584
            · exact OeisA238585_H2_Helpers.case_10585
            · exact OeisA238585_H2_Helpers.case_10586
            · exact OeisA238585_H2_Helpers.case_10587
            · exact OeisA238585_H2_Helpers.case_10588
            · exact OeisA238585_H2_Helpers.case_10589
            · exact OeisA238585_H2_Helpers.case_10590
            · exact OeisA238585_H2_Helpers.case_10591
            · exact OeisA238585_H2_Helpers.case_10592
            · exact OeisA238585_H2_Helpers.case_10593
        ·
          by_cases h_10609 : n ≤ 10609
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10594
            · exact OeisA238585_H2_Helpers.case_10595
            · exact OeisA238585_H2_Helpers.case_10596
            · exact OeisA238585_H2_Helpers.case_10597
            · exact OeisA238585_H2_Helpers.case_10598
            · exact OeisA238585_H2_Helpers.case_10599
            · exact OeisA238585_H2_Helpers.case_10600
            · exact OeisA238585_H2_Helpers.case_10601
            · exact OeisA238585_H2_Helpers.case_10602
            · exact OeisA238585_H2_Helpers.case_10603
            · exact OeisA238585_H2_Helpers.case_10604
            · exact OeisA238585_H2_Helpers.case_10605
            · exact OeisA238585_H2_Helpers.case_10606
            · exact OeisA238585_H2_Helpers.case_10607
            · exact OeisA238585_H2_Helpers.case_10608
            · exact OeisA238585_H2_Helpers.case_10609
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10610
            · exact OeisA238585_H2_Helpers.case_10611
            · exact OeisA238585_H2_Helpers.case_10612
            · exact OeisA238585_H2_Helpers.case_10613
            · exact OeisA238585_H2_Helpers.case_10614
            · exact OeisA238585_H2_Helpers.case_10615
            · exact OeisA238585_H2_Helpers.case_10616
            · exact OeisA238585_H2_Helpers.case_10617
            · exact OeisA238585_H2_Helpers.case_10618
            · exact OeisA238585_H2_Helpers.case_10619
            · exact OeisA238585_H2_Helpers.case_10620
            · exact OeisA238585_H2_Helpers.case_10621
            · exact OeisA238585_H2_Helpers.case_10622
            · exact OeisA238585_H2_Helpers.case_10623
            · exact OeisA238585_H2_Helpers.case_10624
            · exact OeisA238585_H2_Helpers.case_10625
    ·
      by_cases h_10687 : n ≤ 10687
      ·
        by_cases h_10656 : n ≤ 10656
        ·
          by_cases h_10640 : n ≤ 10640
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10626
            · exact OeisA238585_H2_Helpers.case_10627
            · exact OeisA238585_H2_Helpers.case_10628
            · exact OeisA238585_H2_Helpers.case_10629
            · exact OeisA238585_H2_Helpers.case_10630
            · exact OeisA238585_H2_Helpers.case_10631
            · exact OeisA238585_H2_Helpers.case_10632
            · exact OeisA238585_H2_Helpers.case_10633
            · exact OeisA238585_H2_Helpers.case_10634
            · exact OeisA238585_H2_Helpers.case_10635
            · exact OeisA238585_H2_Helpers.case_10636
            · exact OeisA238585_H2_Helpers.case_10637
            · exact OeisA238585_H2_Helpers.case_10638
            · exact OeisA238585_H2_Helpers.case_10639
            · exact OeisA238585_H2_Helpers.case_10640
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10641
            · exact OeisA238585_H2_Helpers.case_10642
            · exact OeisA238585_H2_Helpers.case_10643
            · exact OeisA238585_H2_Helpers.case_10644
            · exact OeisA238585_H2_Helpers.case_10645
            · exact OeisA238585_H2_Helpers.case_10646
            · exact OeisA238585_H2_Helpers.case_10647
            · exact OeisA238585_H2_Helpers.case_10648
            · exact OeisA238585_H2_Helpers.case_10649
            · exact OeisA238585_H2_Helpers.case_10650
            · exact OeisA238585_H2_Helpers.case_10651
            · exact OeisA238585_H2_Helpers.case_10652
            · exact OeisA238585_H2_Helpers.case_10653
            · exact OeisA238585_H2_Helpers.case_10654
            · exact OeisA238585_H2_Helpers.case_10655
            · exact OeisA238585_H2_Helpers.case_10656
        ·
          by_cases h_10671 : n ≤ 10671
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10657
            · exact OeisA238585_H2_Helpers.case_10658
            · exact OeisA238585_H2_Helpers.case_10659
            · exact OeisA238585_H2_Helpers.case_10660
            · exact OeisA238585_H2_Helpers.case_10661
            · exact OeisA238585_H2_Helpers.case_10662
            · exact OeisA238585_H2_Helpers.case_10663
            · exact OeisA238585_H2_Helpers.case_10664
            · exact OeisA238585_H2_Helpers.case_10665
            · exact OeisA238585_H2_Helpers.case_10666
            · exact OeisA238585_H2_Helpers.case_10667
            · exact OeisA238585_H2_Helpers.case_10668
            · exact OeisA238585_H2_Helpers.case_10669
            · exact OeisA238585_H2_Helpers.case_10670
            · exact OeisA238585_H2_Helpers.case_10671
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10672
            · exact OeisA238585_H2_Helpers.case_10673
            · exact OeisA238585_H2_Helpers.case_10674
            · exact OeisA238585_H2_Helpers.case_10675
            · exact OeisA238585_H2_Helpers.case_10676
            · exact OeisA238585_H2_Helpers.case_10677
            · exact OeisA238585_H2_Helpers.case_10678
            · exact OeisA238585_H2_Helpers.case_10679
            · exact OeisA238585_H2_Helpers.case_10680
            · exact OeisA238585_H2_Helpers.case_10681
            · exact OeisA238585_H2_Helpers.case_10682
            · exact OeisA238585_H2_Helpers.case_10683
            · exact OeisA238585_H2_Helpers.case_10684
            · exact OeisA238585_H2_Helpers.case_10685
            · exact OeisA238585_H2_Helpers.case_10686
            · exact OeisA238585_H2_Helpers.case_10687
      ·
        by_cases h_10718 : n ≤ 10718
        ·
          by_cases h_10702 : n ≤ 10702
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10688
            · exact OeisA238585_H2_Helpers.case_10689
            · exact OeisA238585_H2_Helpers.case_10690
            · exact OeisA238585_H2_Helpers.case_10691
            · exact OeisA238585_H2_Helpers.case_10692
            · exact OeisA238585_H2_Helpers.case_10693
            · exact OeisA238585_H2_Helpers.case_10694
            · exact OeisA238585_H2_Helpers.case_10695
            · exact OeisA238585_H2_Helpers.case_10696
            · exact OeisA238585_H2_Helpers.case_10697
            · exact OeisA238585_H2_Helpers.case_10698
            · exact OeisA238585_H2_Helpers.case_10699
            · exact OeisA238585_H2_Helpers.case_10700
            · exact OeisA238585_H2_Helpers.case_10701
            · exact OeisA238585_H2_Helpers.case_10702
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10703
            · exact OeisA238585_H2_Helpers.case_10704
            · exact OeisA238585_H2_Helpers.case_10705
            · exact OeisA238585_H2_Helpers.case_10706
            · exact OeisA238585_H2_Helpers.case_10707
            · exact OeisA238585_H2_Helpers.case_10708
            · exact OeisA238585_H2_Helpers.case_10709
            · exact OeisA238585_H2_Helpers.case_10710
            · exact OeisA238585_H2_Helpers.case_10711
            · exact OeisA238585_H2_Helpers.case_10712
            · exact OeisA238585_H2_Helpers.case_10713
            · exact OeisA238585_H2_Helpers.case_10714
            · exact OeisA238585_H2_Helpers.case_10715
            · exact OeisA238585_H2_Helpers.case_10716
            · exact OeisA238585_H2_Helpers.case_10717
            · exact OeisA238585_H2_Helpers.case_10718
        ·
          by_cases h_10734 : n ≤ 10734
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10719
            · exact OeisA238585_H2_Helpers.case_10720
            · exact OeisA238585_H2_Helpers.case_10721
            · exact OeisA238585_H2_Helpers.case_10722
            · exact OeisA238585_H2_Helpers.case_10723
            · exact OeisA238585_H2_Helpers.case_10724
            · exact OeisA238585_H2_Helpers.case_10725
            · exact OeisA238585_H2_Helpers.case_10726
            · exact OeisA238585_H2_Helpers.case_10727
            · exact OeisA238585_H2_Helpers.case_10728
            · exact OeisA238585_H2_Helpers.case_10729
            · exact OeisA238585_H2_Helpers.case_10730
            · exact OeisA238585_H2_Helpers.case_10731
            · exact OeisA238585_H2_Helpers.case_10732
            · exact OeisA238585_H2_Helpers.case_10733
            · exact OeisA238585_H2_Helpers.case_10734
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10735
            · exact OeisA238585_H2_Helpers.case_10736
            · exact OeisA238585_H2_Helpers.case_10737
            · exact OeisA238585_H2_Helpers.case_10738
            · exact OeisA238585_H2_Helpers.case_10739
            · exact OeisA238585_H2_Helpers.case_10740
            · exact OeisA238585_H2_Helpers.case_10741
            · exact OeisA238585_H2_Helpers.case_10742
            · exact OeisA238585_H2_Helpers.case_10743
            · exact OeisA238585_H2_Helpers.case_10744
            · exact OeisA238585_H2_Helpers.case_10745
            · exact OeisA238585_H2_Helpers.case_10746
            · exact OeisA238585_H2_Helpers.case_10747
            · exact OeisA238585_H2_Helpers.case_10748
            · exact OeisA238585_H2_Helpers.case_10749
            · exact OeisA238585_H2_Helpers.case_10750
  ·
    by_cases h_10875 : n ≤ 10875
    ·
      by_cases h_10812 : n ≤ 10812
      ·
        by_cases h_10781 : n ≤ 10781
        ·
          by_cases h_10765 : n ≤ 10765
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10751
            · exact OeisA238585_H2_Helpers.case_10752
            · exact OeisA238585_H2_Helpers.case_10753
            · exact OeisA238585_H2_Helpers.case_10754
            · exact OeisA238585_H2_Helpers.case_10755
            · exact OeisA238585_H2_Helpers.case_10756
            · exact OeisA238585_H2_Helpers.case_10757
            · exact OeisA238585_H2_Helpers.case_10758
            · exact OeisA238585_H2_Helpers.case_10759
            · exact OeisA238585_H2_Helpers.case_10760
            · exact OeisA238585_H2_Helpers.case_10761
            · exact OeisA238585_H2_Helpers.case_10762
            · exact OeisA238585_H2_Helpers.case_10763
            · exact OeisA238585_H2_Helpers.case_10764
            · exact OeisA238585_H2_Helpers.case_10765
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10766
            · exact OeisA238585_H2_Helpers.case_10767
            · exact OeisA238585_H2_Helpers.case_10768
            · exact OeisA238585_H2_Helpers.case_10769
            · exact OeisA238585_H2_Helpers.case_10770
            · exact OeisA238585_H2_Helpers.case_10771
            · exact OeisA238585_H2_Helpers.case_10772
            · exact OeisA238585_H2_Helpers.case_10773
            · exact OeisA238585_H2_Helpers.case_10774
            · exact OeisA238585_H2_Helpers.case_10775
            · exact OeisA238585_H2_Helpers.case_10776
            · exact OeisA238585_H2_Helpers.case_10777
            · exact OeisA238585_H2_Helpers.case_10778
            · exact OeisA238585_H2_Helpers.case_10779
            · exact OeisA238585_H2_Helpers.case_10780
            · exact OeisA238585_H2_Helpers.case_10781
        ·
          by_cases h_10796 : n ≤ 10796
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10782
            · exact OeisA238585_H2_Helpers.case_10783
            · exact OeisA238585_H2_Helpers.case_10784
            · exact OeisA238585_H2_Helpers.case_10785
            · exact OeisA238585_H2_Helpers.case_10786
            · exact OeisA238585_H2_Helpers.case_10787
            · exact OeisA238585_H2_Helpers.case_10788
            · exact OeisA238585_H2_Helpers.case_10789
            · exact OeisA238585_H2_Helpers.case_10790
            · exact OeisA238585_H2_Helpers.case_10791
            · exact OeisA238585_H2_Helpers.case_10792
            · exact OeisA238585_H2_Helpers.case_10793
            · exact OeisA238585_H2_Helpers.case_10794
            · exact OeisA238585_H2_Helpers.case_10795
            · exact OeisA238585_H2_Helpers.case_10796
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10797
            · exact OeisA238585_H2_Helpers.case_10798
            · exact OeisA238585_H2_Helpers.case_10799
            · exact OeisA238585_H2_Helpers.case_10800
            · exact OeisA238585_H2_Helpers.case_10801
            · exact OeisA238585_H2_Helpers.case_10802
            · exact OeisA238585_H2_Helpers.case_10803
            · exact OeisA238585_H2_Helpers.case_10804
            · exact OeisA238585_H2_Helpers.case_10805
            · exact OeisA238585_H2_Helpers.case_10806
            · exact OeisA238585_H2_Helpers.case_10807
            · exact OeisA238585_H2_Helpers.case_10808
            · exact OeisA238585_H2_Helpers.case_10809
            · exact OeisA238585_H2_Helpers.case_10810
            · exact OeisA238585_H2_Helpers.case_10811
            · exact OeisA238585_H2_Helpers.case_10812
      ·
        by_cases h_10843 : n ≤ 10843
        ·
          by_cases h_10827 : n ≤ 10827
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10813
            · exact OeisA238585_H2_Helpers.case_10814
            · exact OeisA238585_H2_Helpers.case_10815
            · exact OeisA238585_H2_Helpers.case_10816
            · exact OeisA238585_H2_Helpers.case_10817
            · exact OeisA238585_H2_Helpers.case_10818
            · exact OeisA238585_H2_Helpers.case_10819
            · exact OeisA238585_H2_Helpers.case_10820
            · exact OeisA238585_H2_Helpers.case_10821
            · exact OeisA238585_H2_Helpers.case_10822
            · exact OeisA238585_H2_Helpers.case_10823
            · exact OeisA238585_H2_Helpers.case_10824
            · exact OeisA238585_H2_Helpers.case_10825
            · exact OeisA238585_H2_Helpers.case_10826
            · exact OeisA238585_H2_Helpers.case_10827
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10828
            · exact OeisA238585_H2_Helpers.case_10829
            · exact OeisA238585_H2_Helpers.case_10830
            · exact OeisA238585_H2_Helpers.case_10831
            · exact OeisA238585_H2_Helpers.case_10832
            · exact OeisA238585_H2_Helpers.case_10833
            · exact OeisA238585_H2_Helpers.case_10834
            · exact OeisA238585_H2_Helpers.case_10835
            · exact OeisA238585_H2_Helpers.case_10836
            · exact OeisA238585_H2_Helpers.case_10837
            · exact OeisA238585_H2_Helpers.case_10838
            · exact OeisA238585_H2_Helpers.case_10839
            · exact OeisA238585_H2_Helpers.case_10840
            · exact OeisA238585_H2_Helpers.case_10841
            · exact OeisA238585_H2_Helpers.case_10842
            · exact OeisA238585_H2_Helpers.case_10843
        ·
          by_cases h_10859 : n ≤ 10859
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10844
            · exact OeisA238585_H2_Helpers.case_10845
            · exact OeisA238585_H2_Helpers.case_10846
            · exact OeisA238585_H2_Helpers.case_10847
            · exact OeisA238585_H2_Helpers.case_10848
            · exact OeisA238585_H2_Helpers.case_10849
            · exact OeisA238585_H2_Helpers.case_10850
            · exact OeisA238585_H2_Helpers.case_10851
            · exact OeisA238585_H2_Helpers.case_10852
            · exact OeisA238585_H2_Helpers.case_10853
            · exact OeisA238585_H2_Helpers.case_10854
            · exact OeisA238585_H2_Helpers.case_10855
            · exact OeisA238585_H2_Helpers.case_10856
            · exact OeisA238585_H2_Helpers.case_10857
            · exact OeisA238585_H2_Helpers.case_10858
            · exact OeisA238585_H2_Helpers.case_10859
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10860
            · exact OeisA238585_H2_Helpers.case_10861
            · exact OeisA238585_H2_Helpers.case_10862
            · exact OeisA238585_H2_Helpers.case_10863
            · exact OeisA238585_H2_Helpers.case_10864
            · exact OeisA238585_H2_Helpers.case_10865
            · exact OeisA238585_H2_Helpers.case_10866
            · exact OeisA238585_H2_Helpers.case_10867
            · exact OeisA238585_H2_Helpers.case_10868
            · exact OeisA238585_H2_Helpers.case_10869
            · exact OeisA238585_H2_Helpers.case_10870
            · exact OeisA238585_H2_Helpers.case_10871
            · exact OeisA238585_H2_Helpers.case_10872
            · exact OeisA238585_H2_Helpers.case_10873
            · exact OeisA238585_H2_Helpers.case_10874
            · exact OeisA238585_H2_Helpers.case_10875
    ·
      by_cases h_10937 : n ≤ 10937
      ·
        by_cases h_10906 : n ≤ 10906
        ·
          by_cases h_10890 : n ≤ 10890
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10876
            · exact OeisA238585_H2_Helpers.case_10877
            · exact OeisA238585_H2_Helpers.case_10878
            · exact OeisA238585_H2_Helpers.case_10879
            · exact OeisA238585_H2_Helpers.case_10880
            · exact OeisA238585_H2_Helpers.case_10881
            · exact OeisA238585_H2_Helpers.case_10882
            · exact OeisA238585_H2_Helpers.case_10883
            · exact OeisA238585_H2_Helpers.case_10884
            · exact OeisA238585_H2_Helpers.case_10885
            · exact OeisA238585_H2_Helpers.case_10886
            · exact OeisA238585_H2_Helpers.case_10887
            · exact OeisA238585_H2_Helpers.case_10888
            · exact OeisA238585_H2_Helpers.case_10889
            · exact OeisA238585_H2_Helpers.case_10890
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10891
            · exact OeisA238585_H2_Helpers.case_10892
            · exact OeisA238585_H2_Helpers.case_10893
            · exact OeisA238585_H2_Helpers.case_10894
            · exact OeisA238585_H2_Helpers.case_10895
            · exact OeisA238585_H2_Helpers.case_10896
            · exact OeisA238585_H2_Helpers.case_10897
            · exact OeisA238585_H2_Helpers.case_10898
            · exact OeisA238585_H2_Helpers.case_10899
            · exact OeisA238585_H2_Helpers.case_10900
            · exact OeisA238585_H2_Helpers.case_10901
            · exact OeisA238585_H2_Helpers.case_10902
            · exact OeisA238585_H2_Helpers.case_10903
            · exact OeisA238585_H2_Helpers.case_10904
            · exact OeisA238585_H2_Helpers.case_10905
            · exact OeisA238585_H2_Helpers.case_10906
        ·
          by_cases h_10921 : n ≤ 10921
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10907
            · exact OeisA238585_H2_Helpers.case_10908
            · exact OeisA238585_H2_Helpers.case_10909
            · exact OeisA238585_H2_Helpers.case_10910
            · exact OeisA238585_H2_Helpers.case_10911
            · exact OeisA238585_H2_Helpers.case_10912
            · exact OeisA238585_H2_Helpers.case_10913
            · exact OeisA238585_H2_Helpers.case_10914
            · exact OeisA238585_H2_Helpers.case_10915
            · exact OeisA238585_H2_Helpers.case_10916
            · exact OeisA238585_H2_Helpers.case_10917
            · exact OeisA238585_H2_Helpers.case_10918
            · exact OeisA238585_H2_Helpers.case_10919
            · exact OeisA238585_H2_Helpers.case_10920
            · exact OeisA238585_H2_Helpers.case_10921
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10922
            · exact OeisA238585_H2_Helpers.case_10923
            · exact OeisA238585_H2_Helpers.case_10924
            · exact OeisA238585_H2_Helpers.case_10925
            · exact OeisA238585_H2_Helpers.case_10926
            · exact OeisA238585_H2_Helpers.case_10927
            · exact OeisA238585_H2_Helpers.case_10928
            · exact OeisA238585_H2_Helpers.case_10929
            · exact OeisA238585_H2_Helpers.case_10930
            · exact OeisA238585_H2_Helpers.case_10931
            · exact OeisA238585_H2_Helpers.case_10932
            · exact OeisA238585_H2_Helpers.case_10933
            · exact OeisA238585_H2_Helpers.case_10934
            · exact OeisA238585_H2_Helpers.case_10935
            · exact OeisA238585_H2_Helpers.case_10936
            · exact OeisA238585_H2_Helpers.case_10937
      ·
        by_cases h_10968 : n ≤ 10968
        ·
          by_cases h_10952 : n ≤ 10952
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10938
            · exact OeisA238585_H2_Helpers.case_10939
            · exact OeisA238585_H2_Helpers.case_10940
            · exact OeisA238585_H2_Helpers.case_10941
            · exact OeisA238585_H2_Helpers.case_10942
            · exact OeisA238585_H2_Helpers.case_10943
            · exact OeisA238585_H2_Helpers.case_10944
            · exact OeisA238585_H2_Helpers.case_10945
            · exact OeisA238585_H2_Helpers.case_10946
            · exact OeisA238585_H2_Helpers.case_10947
            · exact OeisA238585_H2_Helpers.case_10948
            · exact OeisA238585_H2_Helpers.case_10949
            · exact OeisA238585_H2_Helpers.case_10950
            · exact OeisA238585_H2_Helpers.case_10951
            · exact OeisA238585_H2_Helpers.case_10952
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10953
            · exact OeisA238585_H2_Helpers.case_10954
            · exact OeisA238585_H2_Helpers.case_10955
            · exact OeisA238585_H2_Helpers.case_10956
            · exact OeisA238585_H2_Helpers.case_10957
            · exact OeisA238585_H2_Helpers.case_10958
            · exact OeisA238585_H2_Helpers.case_10959
            · exact OeisA238585_H2_Helpers.case_10960
            · exact OeisA238585_H2_Helpers.case_10961
            · exact OeisA238585_H2_Helpers.case_10962
            · exact OeisA238585_H2_Helpers.case_10963
            · exact OeisA238585_H2_Helpers.case_10964
            · exact OeisA238585_H2_Helpers.case_10965
            · exact OeisA238585_H2_Helpers.case_10966
            · exact OeisA238585_H2_Helpers.case_10967
            · exact OeisA238585_H2_Helpers.case_10968
        ·
          by_cases h_10984 : n ≤ 10984
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10969
            · exact OeisA238585_H2_Helpers.case_10970
            · exact OeisA238585_H2_Helpers.case_10971
            · exact OeisA238585_H2_Helpers.case_10972
            · exact OeisA238585_H2_Helpers.case_10973
            · exact OeisA238585_H2_Helpers.case_10974
            · exact OeisA238585_H2_Helpers.case_10975
            · exact OeisA238585_H2_Helpers.case_10976
            · exact OeisA238585_H2_Helpers.case_10977
            · exact OeisA238585_H2_Helpers.case_10978
            · exact OeisA238585_H2_Helpers.case_10979
            · exact OeisA238585_H2_Helpers.case_10980
            · exact OeisA238585_H2_Helpers.case_10981
            · exact OeisA238585_H2_Helpers.case_10982
            · exact OeisA238585_H2_Helpers.case_10983
            · exact OeisA238585_H2_Helpers.case_10984
          ·
            interval_cases n
            · exact OeisA238585_H2_Helpers.case_10985
            · exact OeisA238585_H2_Helpers.case_10986
            · exact OeisA238585_H2_Helpers.case_10987
            · exact OeisA238585_H2_Helpers.case_10988
            · exact OeisA238585_H2_Helpers.case_10989
            · exact OeisA238585_H2_Helpers.case_10990
            · exact OeisA238585_H2_Helpers.case_10991
            · exact OeisA238585_H2_Helpers.case_10992
            · exact OeisA238585_H2_Helpers.case_10993
            · exact OeisA238585_H2_Helpers.case_10994
            · exact OeisA238585_H2_Helpers.case_10995
            · exact OeisA238585_H2_Helpers.case_10996
            · exact OeisA238585_H2_Helpers.case_10997
            · exact OeisA238585_H2_Helpers.case_10998
            · exact OeisA238585_H2_Helpers.case_10999
            · exact OeisA238585_H2_Helpers.case_11000
