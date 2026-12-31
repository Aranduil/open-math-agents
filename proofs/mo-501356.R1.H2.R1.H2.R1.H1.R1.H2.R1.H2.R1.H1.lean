import OMAReductions.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Rank, bitset and sorting arguments adapted from @bigdegenenergy and
-- @BAIPIAOKER, in particular proofs/mo-501356.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.lean.
-- Divide the table at four different places. Each cut permits the doubled
-- summand to come from the lower part and two singles from the upper part.
-- Merge their masks before translating by one more large prime. This also
-- gives blocks of 1783 consecutive odd numbers at arbitrarily large heights.

namespace OddPrimeBlocks

open OMA.S_mo_501356

theorem prime_dvd_fac_le {m : ℕ} (hp : Nat.Prime m) (n : ℕ)
    (hd : m ∣ n.factorial) : m ≤ n := by
  induction n with
  | zero => exact (hp.not_dvd_one hd).elim
  | succ n ih =>
    rw [Nat.factorial_succ, hp.dvd_mul] at hd
    exact hd.elim (Nat.le_of_dvd (Nat.succ_pos _)) (fun h => Nat.le_succ_of_le (ih h))

theorem prime_iff_gcd {m B : ℕ} (h2 : 2 ≤ m) (hB : B < m) (hm : m < (B + 1) * (B + 1)) :
    Nat.Prime m ↔ Nat.gcd m B.factorial = 1 := by
  constructor
  · intro hp
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
      exact (Nat.not_le.mpr hB) (prime_dvd_fac_le hp B h))
  · intro h
    by_contra hnp
    have hq : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hsq : Nat.minFac m ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hqB : Nat.minFac m ≤ B := by
      by_contra hc
      have : B + 1 ≤ Nat.minFac m := by omega
      nlinarith
    have hd1 : Nat.minFac m ∣ B.factorial := Nat.dvd_factorial hq.pos hqB
    have hd2 : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hd : Nat.minFac m ∣ Nat.gcd m B.factorial := Nat.dvd_gcd hd2 hd1
    rw [h] at hd
    exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

def F : ℕ := 0x28d994b2dc2114cf472241a224f2954654b1cd75e4428b367cf31b625b46c013720c8e6c839b53d3e2fb2f95c0e73df7bb68964e411b67a8ed23e6a6f0705a162c182d598a3bbad691292e3b76d254488fc47c76aaa4b9eafdf3fdf013cfe734f5ce786d444fbc817a033b46ae6928bbf826754e1dde0cee255af13f9671c121f88e98396758cc6fbc7b6afbf8b3792b04d00c6655a6eb221b328f03bfcfbd99887b65f85aa5357774db053a63b16de9f9c047b86d985c2e11d3c24598487f3364b327f4045fd602659f1fb6088f99aabd6ab5d6d5e48fa360b75bdf53407756289a7c7fc7f81761027210ac25fce6cbb82a21f0973d17aae7371ffbae3577e0e04c1818ebf0b05a735890be1030d06f90d101c0b7ff2f8dbd9e062889c1debc297cb7fa8bed9518d3f52ea1bd1646d068d88e55fab38f896c7030a343c320ae1337978efe83eeea1ba700730496f7ad092e646774bad4c4d970b548f432bd6edf77555b103eb0a4749131e548fd906598870b956fc49524aeaf3b2758572dc287b393e2bbdecc7df35024f5bb48ed72a26ee8ef82eb4ff3a45f7429fb1fb9b45412f17d916ee5dd3dbd3a6425a1c0c182a7a540d4a34261ecf2469b3a15c0d24fa52ec91e0cdf783246eba3c2b96ff4790e23144f506285bb61da2f32f066aa5488d8642791c2576bc0a73eeffdd8f41f07ba0577ca2fb9f0a46c1b87dc9ecaec834fc02d9ff19ad7b6ecc1385a0648d6fdfa420a4a4216d5ffc879d173d33b089e8892308623bd3671b75b2b7fb13b509a2cb896e91ec13317de519662ebe7e70f2294b3f0aab3fa0b79d1712bd05b51b0f24b386e77d2edbc8027f199415e847a88f394b47536a0c8eeaac208b5f097918637ed246f84e8b475d2effb9c9cdcd61febb7c7ee3437971563f0a849170a76ae8088197d39c18937ae601bb81c18b125af7c5e955875e0f508997c073401ffb7d35ad8aa1d6802022ebc1d2a6e79e84674d1eaba230a6ef7505d8864129dbe9866f2223ee79c9b825fea12fa4a77baa3628a41da8f1f58adb64952f3f112e029a518959ad9b622a4ea2a6265f383af33936c65777d67184c6eb08ec483a147873e93fafb4394a34665e7f57d01086712836dcbd82d1a026872409622b2f3c9db103ef1a8a59f4263d1a9a1f085a50e517b06fa1cb5a27690f6ce979ec35c59bafd67fbec30f814322dbf6dab65ced38547b5c8352f45a7cb68367ad4710af7a8d1367237e8c4cdbf2f1351b7e08b223bd6e1ab7fb2945ad2babea5dac7204a7095ecaabc42a722c6d87c1b6e549a1ed505bedccd82ed5b76edda8d5e5bdc48c47fa0d8d3c849e604ef460a28c43f5af761d267f695d19b992affa53f11f643d602613f31c0740c498bb97f5b2b4f4fd016abafea3b35685a1c95d6b70c0548b3abca1291a2eab9bc49dfbc88ba7f74b92b8d6dbbc0cca6c60884f6fe388ab078af631f234dece9fca9f731a08c6e01f747edfa40009c291806baad7fe5b642174391bf4b1e008eced5c41b70794851152988f6a94874e14a2ee43d589c00a94b8663bb1e9587a2ffa9ddaf378793691956aec9f268661f879add44918488fc852777cb21c0860e2fd5308285a3cdf63881c0a5df06a64afbb64e24c7f8c8e38574d8d89872c357661b03fbb14c5535fa4c9c46eadd24106e0cc09476a01647f8582f7188681b6c0cd395e34f50216db06a2c14ed960a4a1b46a969ce6e7a07604ecf0bb9d5c426cd66955630cd26deeb1095691a41331199a9361be4c3e9a51149b72b1a4a5c224290b83e46ace55180f9c86f1a64bac6cc21a9b6aabccedda6dd535e18daf9165f78dc4f46f03f13e822e6b2d44f56ea936c2c455ae94774bcae2ab866aa9a966a57faeecabbf1fffefd8cfd8aeb958f039c842b2c8233ea7090d4b4711a230a589d231bf147c8317c1c04f6ebf53780084f028c89854ab57971902ce48a08ad54709721818b3494efae4eb1cb3a18bfe471d894c67cca13c2a86ee9267b7a6e7b8a49c6b904919277e9dc1d832097e2ed96e4b297a3081cd370896e28d8cb4966411ef5f72ed434c9edae27d4a28d1ed5896809a86d440c2d704d1b35ea98d8b4ace9b6fa9ffb7a2dfe28ef51d965530c97b6180062cde01361de8d43f716e5daf819306454259316717d5dcbc5f0591d9eeba23fe3b4a336c42e7c7866fb39e3566900a303385452682dc021b527861dd813cb1b80a622814d2f1866936e9d06a0c513448412d2b94181dfb8e48a4c4c7e462abe53f5e01ca38d0159b8cc9957e50aa98da9c57ddd71eaea2726a161436fa4f2a8117b00b6cd363c7786ff1c59522197d1a330a3a0530744f66dc836ed61230e9d75ae522a7d71faffb91832ead1b855a437f4e7fbc9fe6a1fcd991d04ff59dcd6841a2a81a718f4258274dc3c7e3bb603b36d615d6e942c6886a0c583480e5bc73ff2935d20b5875be592ee1c30ac40a553d04aa28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def P : ℕ := 0x37c6dc18f44f16b882985beb5cd6e7ad771b09ab3e4d785df0bcd817ed7a0ede900cad9faf42ab27bb108663f512b9389b2f65c28579d0ace9f80f3354709921adf549c1330181840924d3b359576cd3f25b93379dab48134fc518ae5f81ad0203a8e9552d9ab5e40647c6f0f5cef09a3c13dacce7decbeab564efa47ff8cddae6d1d64359d714808d2108341648df1a5c0a4b9a4efbdf66846473751506125e489c2a4a2a6949759bfda31e2a0a0c7beb5a491f24b911b81270f0a4cdcafe857616e85396894555618b5bbc7dd803070d60d3c489cbc2e5de4c426109317c5b7ecb1a634be51200240303d48d0d9b366be2e5e025af0d1f9a754b51b1a575f1f8ed1b2dc5dd1fbe073f7cea470ca4a2a5e9dfe700725a19ed3436791cf3319c984c8854bcd977f590153a244700

/-- P is the product of the primes below 1701 times 2⁷ · 3³ · 5 · 7.
The extra small factors suffice to make the 225th power a multiple of 1700!.
The two divisibilities suffice to transfer the coprimality test. -/
theorem support_eq (m : ℕ) : Nat.gcd m P = 1 ↔ Nat.gcd m F = 1 := by
  have hp : P ∣ F := by decide +kernel
  have hf : F ∣ Nat.pow P 225 := by decide +kernel
  change Nat.Coprime m P ↔ Nat.Coprime m F
  exact ⟨fun h => (h.pow_right 225).coprime_dvd_right hf, fun h => h.coprime_dvd_right hp⟩

def G : ℕ := 60415263063373835637355132068513997507264512000000000

theorem F_eq : Nat.factorial 1700 = F := by decide +kernel

theorem G_eq : Nat.factorial 43 = G := by decide +kernel

theorem g_eq : Nat.factorial 6 = 720 := by decide +kernel

/-- Primality test for `7 ≤ m < 1701 ^ 2`. -/
def tst (m : ℕ) : Bool :=
  Nat.beq (Nat.gcd m (cond (Nat.ble 1701 m) P (cond (Nat.ble 44 m) G 720))) 1

theorem tst_iff {m : ℕ} (h7 : 7 ≤ m) (hm : m < 2893401) :
    tst m = true ↔ Nat.Prime m := by
  unfold tst
  rw [Nat.beq_eq]
  by_cases h1 : 1701 ≤ m
  · rw [Nat.ble_eq.mpr h1, cond_true, support_eq, ← F_eq]
    exact (prime_iff_gcd (B := 1700) (by omega) (by omega) (by omega)).symm
  · have e1 : Nat.ble 1701 m = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact h1
    rw [e1, cond_false]
    by_cases h2 : 44 ≤ m
    · rw [Nat.ble_eq.mpr h2, cond_true, ← G_eq]
      exact (prime_iff_gcd (B := 43) (by omega) (by omega) (by omega)).symm
    · have e2 : Nat.ble 44 m = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact h2
      rw [e2, cond_false, ← g_eq]
      exact (prime_iff_gcd (B := 6) (by omega) (by omega) (by omega)).symm

/-- Number of primes among `2 p + 1, 2 p + 3, …` (`len` terms). -/
def cnt (p len : ℕ) : ℕ :=
  Nat.rec 0 (fun n ih => Nat.add (cond (tst (Nat.succ (Nat.mul 2 (Nat.add p n)))) 1 0) ih) len

theorem cnt_spec (p : ℕ) (hp : 3 ≤ p) : ∀ len : ℕ, 2 * (p + len) + 1 < 2893401 →
    Nat.count Nat.Prime (2 * (p + len) + 1) = Nat.count Nat.Prime (2 * p + 1) + cnt p len := by
  intro len
  induction len with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have ih' := ih (by omega)
    have hc : cnt p (n + 1) = (cond (tst (2 * (p + n) + 1)) 1 0) + cnt p n := rfl
    have e : 2 * (p + (n + 1)) + 1 = 2 * (p + n) + 1 + 1 + 1 := by ring
    have hev : ¬ Nat.Prime (2 * (p + n) + 1 + 1) := by
      intro hq
      have h2 : 2 ∣ 2 * (p + n) + 1 + 1 := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2
      omega
    rw [e, Nat.count_succ, Nat.count_succ, ih', hc, if_neg hev]
    have hiff := tst_iff (m := 2 * (p + n) + 1) (by omega) (by omega)
    by_cases hq : Nat.Prime (2 * (p + n) + 1)
    · rw [if_pos hq, hiff.2 hq, cond_true]; ring
    · have hf : tst (2 * (p + n) + 1) = false := by
        rw [Bool.eq_false_iff]; exact fun h => hq (hiff.1 h)
      rw [if_neg hq, hf, cond_false]; ring

/-- Walk through the list of half-values; `k` is the index of the previous entry `p`. -/
def walk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | w :: l, k, p =>
    (Nat.ble p w && Nat.ble w 1440581 && tst (2 * w + 1) &&
      Nat.beq (cnt p (w - p)) (2 * k + 1)) && walk l (k + 1) w

theorem walk_sound : ∀ (l : List ℕ) (k p : ℕ), 2 ≤ k → 3 ≤ p →
    Nat.count Nat.Prime (2 * p + 1) = k ^ 2 - 1 → walk l k p = true →
    ∀ w ∈ l, ∃ j, 2 ≤ j ∧ squareIndexPrime j = 2 * w + 1 := by
  intro l
  induction l with
  | nil => intro k p _ _ _ _ w hw; simp at hw
  | cons w l ih =>
    intro k p hk hp hcount h
    simp only [walk, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hs := cnt_spec p hp (w - p) (by omega)
    have e : p + (w - p) = w := by omega
    rw [e, hcount, h4] at hs
    have hk1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hc : Nat.count Nat.Prime (2 * w + 1) = (k + 1) ^ 2 - 1 := by
      rw [hs]
      have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    have hpr : Nat.Prime (2 * w + 1) := (tst_iff (by omega) (by omega)).1 h3
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · refine ⟨k + 1, by omega, ?_⟩
      unfold squareIndexPrime
      rw [← hc]
      exact Nat.nth_count hpr
    · exact ih (k + 1) w (by omega) (by omega) hc h5 v hv


/-- State of the half-prime walk at a block boundary. -/
def ending : List ℕ → ℕ → ℕ
  | [], p => p
  | w :: xs, _ => ending xs w

theorem join_walk (xs ys : List ℕ) (k p : ℕ)
    (h : walk xs k p = true)
    (t : walk ys (k + xs.length) (ending xs p) = true) :
    walk (xs ++ ys) k p = true := by
  induction xs generalizing k p with
  | nil => exact t
  | cons w xs ih =>
    rw [List.cons_append, walk, Bool.and_eq_true]
    rw [walk, Bool.and_eq_true] at h
    refine ⟨h.1, ih (k+1) w h.2 ?_⟩
    rw [List.length_cons, show k + (xs.length+1) = k+1 + xs.length by omega] at t
    exact t

/-- The prime-count checks are separated to bound the size of each kernel reduction. -/
def row0 : List ℕ := [
  11, 26, 48, 75, 113, 155, 209, 270, 330, 413,
  504, 596, 713, 809, 939, 1071, 1218, 1370, 1541, 1730,
  1901, 2105, 2318, 2525, 2759, 3003, 3240, 3498, 3786, 4080,
  4368, 4670, 4965, 5313, 5660, 6024, 6371, 6749, 7163, 7550,
  7938, 8373, 8804, 9230, 9735, 10196, 10695, 11153, 11663, 12179,
  12734, 13286, 13869, 14396, 15023, 15611, 16214, 16806, 17424, 18108,
  18750, 19436, 20115, 20820, 21471, 22248, 22994, 23763, 24518, 25271,
  26060, 26865, 27690, 28475, 29289, 30144, 31040, 31904, 32843, 33746,
  34700, 35631, 36530, 37508, 38508, 39488, 40464, 41445, 42518, 43575,
  44651, 45690, 46739, 47801, 48939, 50084, 51164, 52364, 53526, 54720,
  55931, 57149, 58395, 59618, 60815, 62090, 63359, 64640]

def row1 : List ℕ := [
  65963, 67293, 68571, 69930, 71268, 72720, 74096, 75450, 76805, 78296,
  79760, 81246, 82728, 84261, 85764, 87243, 88794, 90251, 91848, 93378,
  94956, 96546, 98214, 99836, 101493, 103151, 104784, 106490, 108240, 109914,
  111629, 113388, 115061, 116939, 118803, 120588, 122345, 124149, 125984, 127854]

def row2 : List ℕ := [
  129773, 131718, 133608, 135420, 137423, 139350, 141294, 143304, 145329, 147404,
  149508, 151526, 153474, 155618, 157704, 159695, 161783, 163844, 165971, 168158,
  170361, 172509, 174701, 176903, 179145, 181476, 183638, 186111, 188343, 190686]

def row3 : List ℕ := [
  192998, 195353, 197573, 199970, 202514, 204911, 207338, 209714, 212121, 214680,
  216990, 219489, 221918, 224565, 227106, 229670, 232331, 234876, 237389, 239954,
  242631, 245249, 247839, 250478, 253230]

def row4 : List ℕ := [
  255936, 258638, 261311, 264021, 266846, 269618, 272459, 275315, 278175, 281051,
  283935, 286725, 289599, 292490, 295329, 298284, 301205, 304184, 307109, 310100,
  313166, 316241]

def row5 : List ℕ := [
  319334, 322455, 325551, 328634, 331758, 334866, 337964, 341073, 344223, 347433,
  350699, 353835, 356963, 360341, 363501, 366780, 370026, 373556, 376860, 380205]

def row6 : List ℕ := [
  383436, 386804, 390234, 393608, 396978, 400331, 403844, 407315, 410820, 414191,
  417729, 421265, 424871, 428463, 432026, 435465, 439145, 442754]

def row7 : List ℕ := [
  446378, 450084, 453734, 457443, 461141, 464780, 468560, 472275, 476138, 480038,
  483833, 487524, 491559, 495446, 499280, 503118, 506909]

def row8 : List ℕ := [
  510720, 514691, 518664, 522620, 526745, 530808, 534801, 538853, 542859, 546869,
  550935, 554906, 558933, 563199, 567221, 571445]

def row9 : List ℕ := [
  575625, 579761, 583844, 588068, 592145, 596336, 600620, 605129, 609291, 613661,
  618219, 622494, 626915, 631155, 635448]

def row10 : List ℕ := [
  639909, 644270, 648743, 653259, 657813, 662214, 666806, 671265, 675926, 680471,
  685049, 689553, 694190, 698745]

def row11 : List ℕ := [
  703439, 708146, 712931, 717441, 722154, 726840, 731469, 736311, 741024, 745791,
  750569, 755208, 760101]

def row12 : List ℕ := [
  765018, 769995, 774908, 779724, 784736, 789699, 794726, 799791, 804650, 809708,
  814605, 819729, 824835]

def row13 : List ℕ := [
  829833, 834824, 839846, 845126, 850169, 855306, 860571, 865829, 871050, 876119,
  881615, 886844]

def row14 : List ℕ := [
  891953, 897323, 902573, 907779, 913098, 918479, 923844, 929130, 934361, 939894,
  945243, 950753]

def row15 : List ℕ := [
  956214, 961638, 967058, 972521, 978005, 983673, 989496, 995040, 1000469, 1006005,
  1011530]

def row16 : List ℕ := [
  1017105, 1022865, 1028651, 1034256, 1040013, 1045793, 1051533, 1057313, 1063095, 1068839,
  1074585]

def row17 : List ℕ := [
  1080276, 1086245, 1092141, 1097994, 1103969, 1110020, 1115868, 1121861, 1127858, 1133631,
  1139489]

def row18 : List ℕ := [
  1145675, 1151679, 1157798, 1163943, 1170129, 1176320, 1182323, 1188534, 1194621, 1200768]

def row19 : List ℕ := [
  1207026, 1213193, 1219566, 1225733, 1231916, 1238244, 1244454, 1250880, 1257110, 1263348]

def row20 : List ℕ := [
  1269714, 1276253, 1282569, 1288848, 1295174, 1301684, 1308104, 1314741, 1321089, 1327523]

def row21 : List ℕ := [
  1333991, 1340633, 1347108, 1353641, 1360073, 1366874, 1373589, 1380308, 1386849]

def row22 : List ℕ := [
  1393559, 1400300, 1406739, 1413396, 1419978, 1426823, 1433549, 1440581]

def WL : List ℕ := 3 :: (row0 ++ (row1 ++ (row2 ++ (row3 ++ (row4 ++ (row5 ++ (row6 ++ (row7 ++ (row8 ++ (row9 ++ (row10 ++ (row11 ++ (row12 ++ (row13 ++ (row14 ++ (row15 ++ (row16 ++ (row17 ++ (row18 ++ (row19 ++ (row20 ++ (row21 ++ (row22)))))))))))))))))))))))

theorem verify0 : walk row0 2 3 = true := by decide +kernel

theorem verify1 : walk row1 110 64640 = true := by decide +kernel

theorem verify2 : walk row2 150 127854 = true := by decide +kernel

theorem verify3 : walk row3 180 190686 = true := by decide +kernel

theorem verify4 : walk row4 205 253230 = true := by decide +kernel

theorem verify5 : walk row5 227 316241 = true := by decide +kernel

theorem verify6 : walk row6 247 380205 = true := by decide +kernel

theorem verify7 : walk row7 265 442754 = true := by decide +kernel

theorem verify8 : walk row8 282 506909 = true := by decide +kernel

theorem verify9 : walk row9 298 571445 = true := by decide +kernel

theorem verify10 : walk row10 313 635448 = true := by decide +kernel

theorem verify11 : walk row11 327 698745 = true := by decide +kernel

theorem verify12 : walk row12 340 760101 = true := by decide +kernel

theorem verify13 : walk row13 353 824835 = true := by decide +kernel

theorem verify14 : walk row14 365 886844 = true := by decide +kernel

theorem verify15 : walk row15 377 950753 = true := by decide +kernel

theorem verify16 : walk row16 388 1011530 = true := by decide +kernel

theorem verify17 : walk row17 399 1074585 = true := by decide +kernel

theorem verify18 : walk row18 410 1139489 = true := by decide +kernel

theorem verify19 : walk row19 420 1200768 = true := by decide +kernel

theorem verify20 : walk row20 430 1263348 = true := by decide +kernel

theorem verify21 : walk row21 440 1327523 = true := by decide +kernel

theorem verify22 : walk row22 449 1386849 = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem walk_ok : walk WL.tail 2 3 = true :=
  join_walk row0 _ _ _ verify0 (
  join_walk row1 _ _ _ verify1 (
  join_walk row2 _ _ _ verify2 (
  join_walk row3 _ _ _ verify3 (
  join_walk row4 _ _ _ verify4 (
  join_walk row5 _ _ _ verify5 (
  join_walk row6 _ _ _ verify6 (
  join_walk row7 _ _ _ verify7 (
  join_walk row8 _ _ _ verify8 (
  join_walk row9 _ _ _ verify9 (
  join_walk row10 _ _ _ verify10 (
  join_walk row11 _ _ _ verify11 (
  join_walk row12 _ _ _ verify12 (
  join_walk row13 _ _ _ verify13 (
  join_walk row14 _ _ _ verify14 (
  join_walk row15 _ _ _ verify15 (
  join_walk row16 _ _ _ verify16 (
  join_walk row17 _ _ _ verify17 (
  join_walk row18 _ _ _ verify18 (
  join_walk row19 _ _ _ verify19 (
  join_walk row20 _ _ _ verify20 (
  join_walk row21 _ _ _ verify21 (
  verify22))))))))))))))))))))))

theorem count7 : Nat.count Nat.Prime (2 * 3 + 1) = 2 ^ 2 - 1 := by decide +kernel

theorem good : ∀ w ∈ WL, ∃ j, 2 ≤ j ∧ squareIndexPrime j = 2 * w + 1 := by
  intro w hw
  have hW : WL = 3 :: WL.tail := rfl
  rw [hW] at hw
  rcases List.mem_cons.1 hw with rfl | hw
  · refine ⟨2, le_refl _, ?_⟩
    unfold squareIndexPrime
    rw [← count7]
    exact Nat.nth_count (by decide +kernel)
  · exact walk_sound WL.tail 2 3 (le_refl _) (le_refl _) count7 walk_ok w hw

def osh (x : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun v _ ih => Nat.lor (Nat.shiftLeft x v) ih) l

theorem osh_sound (x : ℕ) : ∀ (l : List ℕ) (n : ℕ), (osh x l).testBit n = true →
    ∃ v ∈ l, v ≤ n ∧ x.testBit (n - v) = true := by
  intro l
  induction l with
  | nil => intro n h; simp [osh] at h
  | cons v l ih =>
    intro n h
    have e : osh x (v :: l) = (x <<< v) ||| osh x l := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨v, List.mem_cons_self, h.1, h.2⟩
    · obtain ⟨u, hu, h'⟩ := ih n h
      exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩

/-- Bits `s, …, s + b - 1` of `x` are all set. -/
def full (x s b : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.shiftRight x s) (Nat.pow 2 b)) (Nat.sub (Nat.pow 2 b) 1)

theorem bit_of_mask (x s b : ℕ) (h : full x s b = true)
    (j : ℕ) (hj : j < b) : x.testBit (s + j) = true := by
  have h' : (x >>> s) % 2 ^ b = 2 ^ b - 1 := Nat.eq_of_beq_eq_true h
  have h3 := congrArg (fun y => Nat.testBit y j) h'
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at h3
  simpa [hj] using h3

theorem idx_le {a b u v : ℕ} (hb : 2 ≤ b) (ea : squareIndexPrime a = 2 * u + 1)
    (eb : squareIndexPrime b = 2 * v + 1) (h : u ≤ v) : a ≤ b := by
  by_contra hc
  have := OMA.R_mo_501356_R1.squareIndexPrime_strictMono (a := b) (b := a) (by omega) (by omega)
  omega

def Goal (n : ℕ) : Prop :=
  ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
      + 2 * squareIndexPrime m

theorem triple (m i j k : ℕ) (hm : 0 < m) (hi : m ≤ i) (hj : m ≤ j)
    (hk : m ≤ k) (n : ℕ)
    (e : n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
      + 2 * squareIndexPrime m) : Goal n := by
  rcases le_total j i with ji | ij
  · rcases le_total k j with kj | jk
    · exact ⟨i, j, k, m, hm, hk, kj, ji, e⟩
    rcases le_total k i with ki | ik
    · exact ⟨i, k, j, m, hm, hj, jk, ki, by omega⟩
    · exact ⟨k, i, j, m, hm, hj, ji, ik, by omega⟩
  · rcases le_total k i with ki | ik
    · exact ⟨j, i, k, m, hm, hk, ki, ij, by omega⟩
    rcases le_total k j with kj | jk
    · exact ⟨j, k, i, m, hm, hi, ik, kj, by omega⟩
    · exact ⟨k, j, i, m, hm, hi, ij, jk, by omega⟩

/-- At cut s, the bit at t records t = b + c + 2d + 2 with d below the cut. -/
def partialSums (s : ℕ) : ℕ :=
  osh (osh (osh 1 ((WL.take s).map fun d => 2 * d + 2)) (WL.drop s)) (WL.drop s)

def Translatable (bits : ℕ) : Prop :=
  ∀ t u : ℕ, bits.testBit t = true → 2 ≤ u → 1659667 ≤ squareIndexPrime u →
    Goal (2 * t + squareIndexPrime u)

theorem cut (s bound : ℕ) (hle : bound ≤ 829833)
    (small : ∀ d ∈ WL.take s, d ≤ bound) (large : ∀ x ∈ WL.drop s, bound ≤ x) :
    Translatable (partialSums s) := by
  intro t u h hu hp
  unfold partialSums at h
  obtain ⟨b, hb, hb', h₂⟩ := osh_sound _ _ _ h
  obtain ⟨c, hc, hc', h₃⟩ := osh_sound _ _ _ h₂
  obtain ⟨v, hv, hv', h₄⟩ := osh_sound _ _ _ h₃
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
  have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h₄
  have hsum : t = b + c + 2 * d + 2 := by omega
  obtain ⟨m, hm, em⟩ := good d (List.mem_of_mem_take hd)
  have hmu : m ≤ u := by
    by_contra he
    have hlt := OMA.R_mo_501356_R1.squareIndexPrime_strictMono
      (a := u) (b := m) (by omega) (by omega)
    have hd' := small d hd
    omega
  have liftHigh (x : ℕ) (hx : x ∈ WL.drop s) :
      ∃ r, m ≤ r ∧ squareIndexPrime r = 2 * x + 1 := by
    obtain ⟨r, hr, er⟩ := good x (List.mem_of_mem_drop hx)
    exact ⟨r, idx_le hr em er ((small d hd).trans (large x hx)), er⟩
  obtain ⟨j, hj, ej⟩ := liftHigh b hb
  obtain ⟨k, hk, ek⟩ := liftHigh c hc
  apply triple m u j k (by omega) hmu hj hk
  rw [ej, ek, em, hsum]
  omega

theorem merge {x y : ℕ} (hx : Translatable x) (hy : Translatable y) :
    Translatable (x ||| y) := by
  intro t u h hu hp
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (fun e => hx t u e hu hp) (fun e => hy t u e hu hp)

def triples : ℕ :=
  partialSums 100 ||| partialSums 182 ||| partialSums 270 ||| partialSums 353

theorem translate : Translatable triples := by
  unfold triples
  refine merge (merge (merge ?_ ?_) ?_) ?_
  · exact cut 100 53526 (by decide) (by decide +kernel) (by decide +kernel)
  · exact cut 182 197573 (by decide) (by decide +kernel) (by decide +kernel)
  · exact cut 270 464780 (by decide) (by decide +kernel) (by decide +kernel)
  · exact cut 353 829833 (by decide) (by decide +kernel) (by decide +kernel)

theorem consecutive : full triples 1302956 1783 = true := by decide +kernel

theorem coverage : full (osh triples (WL.drop 353)) 2002001 2930552 = true := by
  decide +kernel

/-- The translating index is independent of the finite table. -/
theorem blocks (u r : ℕ) (hu : 1289 ≤ u) (hr : r < 1783) :
    Goal (2 * (1302956 + r) + squareIndexPrime u) := by
  have hx := OMA.R_mo_501356_R1.squareIndexPrime_ge_sq (k := u) (by omega)
  have hy : 1289 ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hu 2
  exact translate _ _ (bit_of_mask _ _ _ consecutive r hr) (by omega) (by omega)

theorem interval (n : ℕ) (lo : 2002000 < n) (hi : n ≤ 4932552) : Goal (2 * n + 1) := by
  have h := bit_of_mask _ _ _ coverage (n - 2002001) (by omega)
  rw [show 2002001 + (n - 2002001) = n by omega] at h
  obtain ⟨a, ha, ha', ht⟩ := osh_sound _ _ _ h
  obtain ⟨u, hu, eu⟩ := good a (List.mem_of_mem_drop ha)
  have large : ∀ x ∈ WL.drop 353, 829833 ≤ x := by decide +kernel
  have hx := large a ha
  have rep := translate _ u ht hu (by omega)
  rw [eu, show 2 * (n - a) + (2 * a + 1) = 2 * n + 1 by omega] at rep
  exact rep

end OddPrimeBlocks

theorem OMA.solution : OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  exact OddPrimeBlocks.interval n lo (by omega)
