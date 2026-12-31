import OMAReductions.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Source: proofs/mo-501356.R1.H2.R1.H2.R1.H2.lean
-- Credit: @bigdegenenergy
-- Finite range 1000000 < n ≤ 1000500. Adapted from @bigdegenenergy's bitmask proof for
-- mo-501356.R1.H2.R1.H2.R1.H2: certifying the first 225 odd square-index primes (up to 626333,
-- using one gcd with 791 factorial per odd number) suffices to cover all 500 values in
-- (1000000, 1000500] via shifted bit masks.

namespace OMA.P_mo_501356_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.S_mo_501356

theorem prime_iff_gcd {m B : ℕ} (h2 : 2 ≤ m) (hB : B < m) (hm : m < (B + 1) * (B + 1)) :
    Nat.Prime m ↔ Nat.gcd m B.factorial = 1 := by
  constructor
  · intro hp
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
      rw [hp.dvd_factorial] at h
      omega)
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

def F : ℕ := 6010176012856712810371512421632964825311177974091267148623156661500281418469701029743181868631585401517801724376308489157339646662317963741484758672045547801795206553540996682452446227729666484569528446986466318785392011326900700029753009515396569650581724454040119386829864172249131995647511607764682113332551927814738742911038076168595069051212859151669197284008110379853419642582172439539320193639118655870392524564692824060117484544249560555077994115761508784580867598487585598391861205640496000136940549950715999441996439607238494343052034031344100660305168100644541159465279296760437347670129155653445607708446190174190445114319244426391935677798379354677573789797072894241256748197958086920509164314961959509847242236291629567600887290015614764021382030973198574396565037860398570410100760007967872209749912507272039546883007476131636505850565917785892558929153062089074279650206828357788556514157987245744400131482308152177987890239187945817748492406419069696998568377878080476219139673191921783482626704857295938875465256491801776551559517431908804276859899651365989999284309283516367076148140552365232166033590707982014455065098926568478394760321892208795134049737245697337723535300282285026270959489897630969570482982370962268889796721274399149976504274357926269177683632028224491461420332737713157772843801714175567171274467644752438971459574681173880847592733476219822729650325158588218958992066194701294716414779554600419039961707565454082673176644764492821820395039168465240210139845912890034751364697644485820905844497299423260066610353716837010644489773729417028023065728418383566002875938136028066972460536435409410263892710645597741452678198110966359925795500444648562226404441954242269502977798367864554193778650628120865945882994933760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def G : ℕ := 13763753091226345046315979581580902400000000

theorem F_eq : Nat.factorial 791 = F := by decide +kernel

theorem G_eq : Nat.factorial 37 = G := by decide +kernel

theorem g_eq : Nat.factorial 5 = 120 := by decide +kernel

/-- Primality test for `7 ≤ m < 792 ^ 2`. -/
def tst (m : ℕ) : Bool :=
  Nat.beq (Nat.gcd m (cond (Nat.ble 792 m) F (cond (Nat.ble 38 m) G 120))) 1

theorem tst_iff {m : ℕ} (h7 : 7 ≤ m) (hm : m < 627264) (h36 : m < 36 ∨ 38 ≤ m) :
    tst m = true ↔ Nat.Prime m := by
  unfold tst
  rw [Nat.beq_eq]
  by_cases h1 : 792 ≤ m
  · rw [Nat.ble_eq.mpr h1, cond_true, ← F_eq]
    exact (prime_iff_gcd (B := 791) (by omega) (by omega) (by omega)).symm
  · have e1 : Nat.ble 792 m = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact h1
    rw [e1, cond_false]
    by_cases h2 : 38 ≤ m
    · rw [Nat.ble_eq.mpr h2, cond_true, ← G_eq]
      exact (prime_iff_gcd (B := 37) (by omega) (by omega) (by omega)).symm
    · have e2 : Nat.ble 38 m = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact h2
      rw [e2, cond_false, ← g_eq]
      exact (prime_iff_gcd (B := 5) (by omega) (by omega) (by omega)).symm

/-- Number of primes among `2 p + 1, 2 p + 3, …` (`len` terms). -/
def cnt (p len : ℕ) : ℕ :=
  Nat.rec 0 (fun n ih => Nat.add (cond (tst (Nat.succ (Nat.mul 2 (Nat.add p n)))) 1 0) ih) len

theorem tst37 : tst 37 = true := by decide +kernel

theorem tst_iff' {m : ℕ} (h7 : 7 ≤ m) (hm : m < 627264) (ho : m % 2 = 1) :
    tst m = true ↔ Nat.Prime m := by
  by_cases h : m = 37
  · subst h
    exact ⟨fun _ => by norm_num, fun _ => tst37⟩
  · exact tst_iff h7 hm (by omega)

theorem cnt_spec (p : ℕ) (hp : 3 ≤ p) : ∀ len : ℕ, 2 * (p + len) + 1 < 627264 →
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
    have hiff := tst_iff' (m := 2 * (p + n) + 1) (by omega) (by omega) (by omega)
    by_cases hq : Nat.Prime (2 * (p + n) + 1)
    · rw [if_pos hq, hiff.2 hq, cond_true]; ring
    · have hf : tst (2 * (p + n) + 1) = false := by
        rw [Bool.eq_false_iff]; exact fun h => hq (hiff.1 h)
      rw [if_neg hq, hf, cond_false]; ring

/-- Walk through the list of half-values; `k` is the index of the previous entry `p`. -/
def walk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | w :: l, k, p =>
    (Nat.ble p w && Nat.ble w 313166 && tst (2 * w + 1) &&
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
    have hpr : Nat.Prime (2 * w + 1) := (tst_iff' (by omega) (by omega) (by omega)).1 h3
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · refine ⟨k + 1, by omega, ?_⟩
      unfold squareIndexPrime
      rw [← hc]
      exact Nat.nth_count hpr
    · exact ih (k + 1) w (by omega) (by omega) hc h5 v hv

/-- Half-values `(p - 1) / 2` of the first 225 odd square-index primes `p` (index `2` through `226`). -/
def WL : List ℕ := [
  3, 11, 26, 48, 75, 113, 155, 209, 270, 330, 413, 504, 596, 713, 809,
  939, 1071, 1218, 1370, 1541, 1730, 1901, 2105, 2318, 2525, 2759, 3003, 3240, 3498, 3786,
  4080, 4368, 4670, 4965, 5313, 5660, 6024, 6371, 6749, 7163, 7550, 7938, 8373, 8804, 9230,
  9735, 10196, 10695, 11153, 11663, 12179, 12734, 13286, 13869, 14396, 15023, 15611, 16214, 16806, 17424,
  18108, 18750, 19436, 20115, 20820, 21471, 22248, 22994, 23763, 24518, 25271, 26060, 26865, 27690, 28475,
  29289, 30144, 31040, 31904, 32843, 33746, 34700, 35631, 36530, 37508, 38508, 39488, 40464, 41445, 42518,
  43575, 44651, 45690, 46739, 47801, 48939, 50084, 51164, 52364, 53526, 54720, 55931, 57149, 58395, 59618,
  60815, 62090, 63359, 64640, 65963, 67293, 68571, 69930, 71268, 72720, 74096, 75450, 76805, 78296, 79760,
  81246, 82728, 84261, 85764, 87243, 88794, 90251, 91848, 93378, 94956, 96546, 98214, 99836, 101493, 103151,
  104784, 106490, 108240, 109914, 111629, 113388, 115061, 116939, 118803, 120588, 122345, 124149, 125984, 127854, 129773,
  131718, 133608, 135420, 137423, 139350, 141294, 143304, 145329, 147404, 149508, 151526, 153474, 155618, 157704, 159695,
  161783, 163844, 165971, 168158, 170361, 172509, 174701, 176903, 179145, 181476, 183638, 186111, 188343, 190686, 192998,
  195353, 197573, 199970, 202514, 204911, 207338, 209714, 212121, 214680, 216990, 219489, 221918, 224565, 227106, 229670,
  232331, 234876, 237389, 239954, 242631, 245249, 247839, 250478, 253230, 255936, 258638, 261311, 264021, 266846, 269618,
  272459, 275315, 278175, 281051, 283935, 286725, 289599, 292490, 295329, 298284, 301205, 304184, 307109, 310100, 313166]

theorem walk_ok : walk WL.tail 2 3 = true := by decide +kernel

theorem count7 : Nat.count Nat.Prime (2 * 3 + 1) = 2 ^ 2 - 1 := by decide +kernel

theorem good : ∀ w ∈ WL, ∃ j, 2 ≤ j ∧ squareIndexPrime j = 2 * w + 1 := by
  intro w hw
  have hW : WL = 3 :: WL.tail := rfl
  rw [hW] at hw
  rcases List.mem_cons.1 hw with rfl | hw
  · refine ⟨2, le_refl _, ?_⟩
    unfold squareIndexPrime
    rw [← count7]
    exact Nat.nth_count (by norm_num)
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
    rw [e, Nat.testBit_lor, Bool.or_eq_true] at h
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

def EH : List (ℕ × ℕ) := [
  (147404,145329), (151526,143304), (165971,131718), (172509,124149), (172509,141294), (174701,125984), (174701,131718), (197573,111629),
  (197573,163844), (216990,104784), (155618,141294), (157704,137423), (165971,137423), (170361,122345), (181476,135420), (183638,157704),
  (186111,137423), (190686,115061), (190686,165971), (197573,118803), (197573,125984), (219489,151526), (221918,127854), (137423,137423),
  (165971,125984), (168158,120588), (168158,143304), (179145,122345), (188343,127854), (190686,106490), (190686,122345), (195353,109914),
  (199970,113388), (202514,120588), (204911,122345), (204911,157704), (212121,101493), (212121,118803), (139350,133608), (153474,133608),
  (153474,139350), (165971,118803), (165971,143304), (170361,161783), (172509,116939), (172509,145329), (174701,137423), (181476,139350),
  (183638,145329), (197573,141294), (199970,131718), (202514,127854), (202514,137423), (202514,149508), (204911,127854), (216990,113388),
  (135420,135420), (139350,139350), (151526,125984), (151526,137423), (151526,151526), (159695,139350), (163844,141294), (165971,151526),
  (168158,139350), (172509,155618), (174701,147404), (176903,147404), (181476,145329), (181476,149508), (181476,153474), (186111,111629),
  (188343,113388), (188343,165971), (192998,135420), (197573,145329), (207338,98214), (207338,122345), (207338,127854), (214680,103151),
  (143304,137423), (149508,129773), (153474,149508), (157704,155618), (159695,111629), (161783,115061), (161783,143304), (161783,153474),
  (163844,161783), (170361,153474), (170361,163844), (174701,155618), (174701,172509), (176903,155618), (179145,104784), (179145,176903),
  (181476,108240), (181476,168158), (183638,124149), (183638,135420), (183638,139350), (183638,141294), (183638,153474), (188343,161783),
  (192998,139350), (192998,159695), (202514,153474), (204911,113388), (209714,109914), (212121,147404), (214680,85764), (216990,103151),
  (216990,109914), (216990,133608), (219489,115061), (221918,155618), (135420,129773), (137423,131718), (141294,129773), (145329,118803),
  (145329,139350), (147404,147404), (151526,145329), (153474,127854), (153474,143304), (155618,115061), (155618,139350), (155618,153474),
  (155618,155618), (157704,145329), (157704,147404), (157704,157704), (159695,127854), (159695,133608), (159695,137423), (159695,145329),
  (161783,122345), (161783,139350), (161783,159695), (163844,129773), (163844,157704), (165971,109914), (165971,159695), (165971,165971),
  (168158,157704), (168158,161783), (170361,115061), (170361,137423), (172509,172509), (176903,118803), (176903,143304), (176903,145329),
  (179145,115061), (183638,98214), (183638,131718), (186111,143304), (186111,168158), (188343,120588), (188343,131718), (188343,157704),
  (190686,137423), (195353,98214), (195353,116939), (195353,135420), (195353,145329), (195353,151526), (197573,127854), (199970,133608),
  (199970,143304), (202514,113388), (202514,118803), (202514,141294), (204911,129773), (209714,116939), (209714,133608), (216990,129773),
  (219489,143304)]

/-- Bit `n` is set when `n = a + b + c + 2 m + 2` with `a, b` in `B` and `(c, m)` in `E`. -/
def mk (B : List ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  osh (osh (osh 1 B) B) (E.map fun p => p.1 + 2 * p.2 + 2)

theorem mk_sound (B : List ℕ) (E : List (ℕ × ℕ)) (n : ℕ) (h : (mk B E).testBit n = true) :
    ∃ p ∈ E, ∃ a ∈ B, ∃ b ∈ B, a + b + p.1 + 2 * p.2 + 2 = n := by
  unfold mk at h
  obtain ⟨e, he, he1, hb⟩ := osh_sound _ _ _ h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  obtain ⟨a, ha, ha1, hc⟩ := osh_sound _ _ _ hb
  obtain ⟨b, hbm, hb1, hd⟩ := osh_sound _ _ _ hc
  have h0 : n - (p.1 + 2 * p.2 + 2) - a - b = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.1 hd
  exact ⟨p, hp, a, ha, b, hbm, by omega⟩

theorem idx_le {a b u v : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (ea : squareIndexPrime a = 2 * u + 1)
    (eb : squareIndexPrime b = 2 * v + 1) (h : u ≤ v) : a ≤ b := by
  by_contra hc
  have := OMA.R_mo_501356_R1.squareIndexPrime_strictMono (a := b) (b := a) (by omega) (by omega)
  omega

def Goal (n : ℕ) : Prop :=
  ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
      + 2 * squareIndexPrime m

theorem rep (w : ℕ) (B : List ℕ) (E : List (ℕ × ℕ)) (hB : ∀ b ∈ B, b ∈ WL) (hw : ∀ b ∈ B, w ≤ b)
    (hE : ∀ p ∈ E, p.1 ∈ WL ∧ p.2 ∈ WL ∧ p.2 ≤ p.1 ∧ p.1 ≤ w) (n : ℕ)
    (h : (mk B E).testBit n = true) : Goal n := by
  obtain ⟨p, hp, a, ha, b, hb, h0⟩ := mk_sound B E n h
  obtain ⟨p1, p2, p3, p4⟩ := hE p hp
  obtain ⟨k, hk, ek⟩ := good _ p1
  obtain ⟨m, hm, em⟩ := good _ p2
  obtain ⟨i, hi, ei⟩ := good _ (hB a ha)
  obtain ⟨j, hj, ej⟩ := good _ (hB b hb)
  have wa := hw a ha
  have wb := hw b hb
  have hmk := idx_le hm hk em ek p3
  rcases Nat.le_total a b with hab | hab
  · exact ⟨j, i, k, m, by omega, hmk, idx_le hk hi ek ei (by omega), idx_le hi hj ei ej hab,
      by rw [ei, ej, ek, em]; omega⟩
  · exact ⟨i, j, k, m, by omega, hmk, idx_le hk hj ek ej (by omega), idx_le hj hi ej ei hab,
      by rw [ei, ej, ek, em]; omega⟩

theorem subD (K : ℕ) : ∀ b ∈ WL.drop K, b ∈ WL := fun _ h => List.mem_of_mem_drop h

theorem wH : ∀ b ∈ WL.drop 191, 221918 ≤ b := by decide +kernel
theorem eH : ∀ p ∈ EH, p.1 ∈ WL ∧ p.2 ∈ WL ∧ p.2 ≤ p.1 ∧ p.1 ≤ 221918 := by decide +kernel

theorem mask_hi : full (mk (WL.drop 191) EH) 1000001 500 = true := by decide +kernel

theorem final : OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n h1 h2
  change Goal n
  have h3 := bit_of_mask _ _ _ mask_hi (n - 1000001) (by omega)
  rw [show 1000001 + (n - 1000001) = n by omega] at h3
  exact rep _ _ _ (subD 191) wH eH n h3

end OMA.P_mo_501356_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_501356_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.final
