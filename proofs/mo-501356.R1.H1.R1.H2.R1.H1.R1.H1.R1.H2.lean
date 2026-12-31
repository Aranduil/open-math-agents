import OMAReductions.R_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Source: proofs/mo-501356.R1.H1.R1.H2.R1.H2.lean
-- Credit: @bigdegenenergy
-- Finite range 1000500 < n ≤ 1001000. Adapted from @bigdegenenergy's kernel-checked
-- prime-counting and shifted-bitmask proof, using the prefix of the first 233 odd square-index
-- primes (up to 2 * 337964 + 1 = 675929 < 823^2) and pruned subsets UL, SL for the 4-sum mask.

namespace OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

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

def F : ℕ := 7782869790162253760547590293519223746609674553013345593536122073653298157198105352254558682254438745576387628038948057931145581290055622999030997662079101287677203498282709408828699275990091362343464001550777708800768245275606417612254614524232478658871523261273463149013453603792744559887975037234703785161574883537681787004423091893453151978576297956721560286771014431520615868615030126547381570730173459803469581336880469695775847425965393882051104814143351859197487889090587969132022086286129399957735258880028433861063039975363714048362296667463324827436045753684184378927098683990397549858105940446597939313839179664648236603642784941384160596782323095079065920854590722235909994734727416731885572162584194167702200689188435004857330899102366414382784312793006718495273078484721135338966250598771378293519161341824187348773689041766528617267789810690884614867236367948913264382582283312439126675357972379746999835346072482166779201443653779615159351771210721347982227675846457569691949761496825594187477101094929869350360588059530360379660564403318529094127286518366653356570741094477091395841495645615429560766544114175445809480945897364307849562128233921874947742265004273865091886236446912113910958632676096576779391852616994753214696733161539003045287696706335361121793871990374058090037140752656792011518504400878760761253025567676909517822292631952597058852882695947220337201296987976105925191616587531715217565809497000882172502888177123045798859601323233912586673805669134446756377132253396295409424453584881138064717262988475668842751137007681766357859761859842824873130319026266209109833656605752034316451209927151027836555845067196361605812244780077648674239801246497460141703735763682322694018275273777319078216221925038098497909461364400719436480081713214771679169287802091092275868056984786703480612417502620148354252800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def G : ℕ := 13763753091226345046315979581580902400000000

theorem F_eq : Nat.factorial 822 = F := by decide +kernel

theorem G_eq : Nat.factorial 37 = G := by decide +kernel

theorem g_eq : Nat.factorial 5 = 120 := by decide +kernel

/-- Primality test for `7 ≤ m < 823 ^ 2`. -/
def tst (m : ℕ) : Bool :=
  Nat.beq (Nat.gcd m (cond (Nat.ble 1444 m) F (cond (Nat.ble 38 m) G 120))) 1

theorem tst_iff {m : ℕ} (h7 : 7 ≤ m) (hm : m < 677329) (h36 : m < 36 ∨ 38 ≤ m) :
    tst m = true ↔ Nat.Prime m := by
  unfold tst
  rw [Nat.beq_eq]
  by_cases h1 : 1444 ≤ m
  · rw [Nat.ble_eq.mpr h1, cond_true, ← F_eq]
    exact (prime_iff_gcd (B := 822) (by omega) (by omega) (by omega)).symm
  · have e1 : Nat.ble 1444 m = false := by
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

theorem tst_iff' {m : ℕ} (h7 : 7 ≤ m) (hm : m < 677329) (ho : m % 2 = 1) :
    tst m = true ↔ Nat.Prime m := by
  by_cases h : m = 37
  · subst h
    exact ⟨fun _ => by norm_num, fun _ => tst37⟩
  · exact tst_iff h7 hm (by omega)

theorem cnt_spec (p : ℕ) (hp : 3 ≤ p) : ∀ len : ℕ, 2 * (p + len) + 1 < 677329 →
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
    (Nat.ble p w && Nat.ble w 337964 && tst (2 * w + 1) &&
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

/-- Half-values `(p - 1) / 2` of the first 233 odd square-index primes (`2 ≤ j ≤ 234`). -/
def WL : List ℕ := [
  3, 11, 26, 48, 75, 113, 155, 209, 270, 330, 413, 504, 596, 713, 809, 939, 1071, 1218, 1370,
  1541, 1730, 1901, 2105, 2318, 2525, 2759, 3003, 3240, 3498, 3786, 4080, 4368, 4670, 4965,
  5313, 5660, 6024, 6371, 6749, 7163, 7550, 7938, 8373, 8804, 9230, 9735, 10196, 10695, 11153,
  11663, 12179, 12734, 13286, 13869, 14396, 15023, 15611, 16214, 16806, 17424, 18108, 18750,
  19436, 20115, 20820, 21471, 22248, 22994, 23763, 24518, 25271, 26060, 26865, 27690, 28475,
  29289, 30144, 31040, 31904, 32843, 33746, 34700, 35631, 36530, 37508, 38508, 39488, 40464,
  41445, 42518, 43575, 44651, 45690, 46739, 47801, 48939, 50084, 51164, 52364, 53526, 54720,
  55931, 57149, 58395, 59618, 60815, 62090, 63359, 64640, 65963, 67293, 68571, 69930, 71268,
  72720, 74096, 75450, 76805, 78296, 79760, 81246, 82728, 84261, 85764, 87243, 88794, 90251,
  91848, 93378, 94956, 96546, 98214, 99836, 101493, 103151, 104784, 106490, 108240, 109914,
  111629, 113388, 115061, 116939, 118803, 120588, 122345, 124149, 125984, 127854, 129773,
  131718, 133608, 135420, 137423, 139350, 141294, 143304, 145329, 147404, 149508, 151526,
  153474, 155618, 157704, 159695, 161783, 163844, 165971, 168158, 170361, 172509, 174701,
  176903, 179145, 181476, 183638, 186111, 188343, 190686, 192998, 195353, 197573, 199970,
  202514, 204911, 207338, 209714, 212121, 214680, 216990, 219489, 221918, 224565, 227106,
  229670, 232331, 234876, 237389, 239954, 242631, 245249, 247839, 250478, 253230, 255936,
  258638, 261311, 264021, 266846, 269618, 272459, 275315, 278175, 281051, 283935, 286725,
  289599, 292490, 295329, 298284, 301205, 304184, 307109, 310100, 313166, 316241, 319334,
  322455, 325551, 328634, 331758, 334866, 337964]

def UL : List ℕ := [
  242631, 247839, 250478, 253230, 255936, 258638, 261311, 264021, 266846, 269618, 272459,
  275315, 278175, 281051, 283935, 289599, 292490, 295329, 298284, 301205, 304184, 307109,
  310100, 313166, 316241, 319334, 322455, 325551, 328634, 331758, 334866, 337964]

def SL : List ℕ := [
  88794, 106490, 108240, 116939, 127854, 129773, 131718, 137423, 139350, 141294, 143304, 145329,
  147404, 149508, 168158, 170361, 176903, 179145, 181476, 183638, 186111, 188343, 190686,
  192998, 195353, 197573, 199970, 202514, 204911, 207338, 209714, 214680, 216990, 219489,
  221918, 224565, 227106, 229670, 232331, 234876, 237389, 239954, 245249, 261311, 272459,
  278175, 283935, 286725, 289599, 298284, 301205, 307109, 310100, 313166, 316241, 331758,
  334866, 337964]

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

theorem UL_sub : ∀ w ∈ UL, w ∈ WL := by decide +kernel

theorem SL_sub : ∀ w ∈ SL, w ∈ WL := by decide +kernel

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

def mk (W S : List ℕ) : ℕ := osh (osh (osh (osh 1 W) W) S) S

theorem mk_sound (W S : List ℕ) (n : ℕ) (h : (mk W S).testBit n = true) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ W, ∃ d ∈ W, a + b + c + d = n := by
  unfold mk at h
  obtain ⟨a, ha, ha1, hb⟩ := osh_sound _ _ _ h
  obtain ⟨b, hbm, hb1, hc⟩ := osh_sound _ _ _ hb
  obtain ⟨c, hcm, hc1, hd⟩ := osh_sound _ _ _ hc
  obtain ⟨d, hdm, hd1, he⟩ := osh_sound _ _ _ hd
  have h0 : n - a - b - c - d = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.1 he
  exact ⟨a, ha, b, hbm, c, hcm, d, hdm, by omega⟩

theorem mk_full (W S : List ℕ) (s b n : ℕ) (h : full (mk W S) s b = true) (h1 : s ≤ n)
    (h2 : n < s + b) : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ W, ∃ d ∈ W, a + b + c + d = n := by
  have h3 := bit_of_mask (mk W S) s b h (n - s) (by omega)
  have e : s + (n - s) = n := by omega
  rw [e] at h3
  exact mk_sound W S n h3

theorem mask_ok : full (mk UL SL) 1000499 500 = true := by decide +kernel

theorem sorted4 (a b c d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    ∃ i j k m : ℕ, 2 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      squareIndexPrime a + squareIndexPrime b + squareIndexPrime c + squareIndexPrime d =
      squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + squareIndexPrime m := by
  obtain ⟨x, y, z, w, h1, h2, h3, h4, h5⟩ := OMA.R_mo_501356_R1.sort4_sum
    (fun t => squareIndexPrime (t + 1)) (a - 1) (b - 1) (c - 1) (d - 1)
    (by omega) (by omega) (by omega) (by omega)
  have e : ∀ t, 2 ≤ t → t - 1 + 1 = t := fun t ht => by omega
  simp only [e a ha, e b hb, e c hc, e d hd] at h5
  exact ⟨w + 1, z + 1, y + 1, x + 1, by omega, by omega, by omega, by omega, h5⟩

theorem final : OMA.R_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n h1 h2
  obtain ⟨a, ha, b, hbm, c, hcm, d, hdm, h0⟩ :=
    mk_full UL SL 1000499 500 (n - 2) mask_ok (by omega) (by omega)
  obtain ⟨a', ha', ea⟩ := good a (SL_sub a ha)
  obtain ⟨b', hb', eb⟩ := good b (SL_sub b hbm)
  obtain ⟨c', hc', ec⟩ := good c (UL_sub c hcm)
  obtain ⟨d', hd', ed⟩ := good d (UL_sub d hdm)
  obtain ⟨i, j, k, m, q1, q2, q3, q4, q5⟩ := sorted4 a' b' c' d' ha' hb' hc' hd'
  refine ⟨i, j, k, m, q1, q2, q3, q4, ?_⟩
  rw [← q5, ea, eb, ec, ed]
  omega

end OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.final
