import OMAReductions.R_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step mo-501356.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction mo-501356.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- Source: proofs/mo-501356.R1.H1.R1.H2.R1.H2.lean (PR #345539)
-- Credit: @bigdegenenergy
-- Credit: @huurou
-- Finite range 1000000 < n ≤ 1000500. Adapted from @bigdegenenergy's prime-counting and bitmask
-- sumset proof for 10286 < n ≤ 1000000, restricted to the first 232 odd square-index primes
-- (up to 669733 < 819^2) and a compact 85-element subset whose 4-fold sumset covers
-- n - 2 ∈ [999999, 1000498].

namespace OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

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

def F : ℕ := 17172243410561820594174467548809035127376945243863248219310616912863249349926349030814211357775909669389408253157805963821243755900600858608564119134985949730322519294882982079048833755150771206703020234931292994122493334078335694753900297664381133446791260233327085702804335452395787743883874107107412260968646467079189949745383617287593714943959954855329644347300438690119499976812362095167795603067142582646847906954799004307341566874344607060449018270185525662869744114212464616876472726451674265735754352094622704860487117488240057134269299182676449859564318638279249859152965437806391755308840784319919465059883719587545390293153215042412949773145068897117390878759427516116500812217649603644601797450020767146928634689165964432522634426756305389995666486376423033541096610377123998027736526435013469682358620878314141624943656882105095730276935089925529153814552876925995693711841367113560022358887334201295564740632488359784580643325136173773683058350269248826009409604437857535805926950876520061256925509853731584622023357466879343951024132534144452794215800576641545950416531575195428846741671931545329137682346449306320150694106064424989761767482346487458555525272779008681505374586658701928022897944223709614602606297250410207044927001748235738401273016585580715095812198049480607424947678610006292113918840050370331953265772613795972141936818840978905589150693229697992499584932867803897651045739810149575081187573808175478306676270227892161873113738929103470964149683437646916304154482209813046185857758007070176432606117614400051432705006986570018901880586973908111017356548983341990062400859874148602699478479829619739250468247975754221332263540272091413335116921060478010319861024817174688771556369834063077716110749875108128126843664650695404140755641654787063124322644997826257411026173468056916080052592967680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def G : ℕ := 13763753091226345046315979581580902400000000

theorem F_eq : Nat.factorial 818 = F := by decide +kernel

theorem G_eq : Nat.factorial 37 = G := by decide +kernel

theorem g_eq : Nat.factorial 5 = 120 := by decide +kernel

/-- Primality test for `7 ≤ m < 819 ^ 2`. -/
def tst (m : ℕ) : Bool :=
  Nat.beq (Nat.gcd m (cond (Nat.ble 819 m) F (cond (Nat.ble 38 m) G 120))) 1

theorem tst_iff {m : ℕ} (h7 : 7 ≤ m) (hm : m < 670761) (h36 : m < 36 ∨ 38 ≤ m) :
    tst m = true ↔ Nat.Prime m := by
  unfold tst
  rw [Nat.beq_eq]
  by_cases h1 : 819 ≤ m
  · rw [Nat.ble_eq.mpr h1, cond_true, ← F_eq]
    exact (prime_iff_gcd (B := 818) (by omega) (by omega) (by omega)).symm
  · have e1 : Nat.ble 819 m = false := by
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

theorem tst_iff' {m : ℕ} (h7 : 7 ≤ m) (hm : m < 670761) (ho : m % 2 = 1) :
    tst m = true ↔ Nat.Prime m := by
  by_cases h : m = 37
  · subst h
    exact ⟨fun _ => by norm_num, fun _ => tst37⟩
  · exact tst_iff h7 hm (by omega)

theorem cnt_spec (p : ℕ) (hp : 3 ≤ p) : ∀ len : ℕ, 2 * (p + len) + 1 < 670761 →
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
    (Nat.ble p w && Nat.ble w 334866 && tst (2 * w + 1) &&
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

/-- Half-values `(p - 1) / 2` of the first 232 odd square-index primes (`2 ≤ k ≤ 233`). -/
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
  272459, 275315, 278175, 281051, 283935, 286725, 289599, 292490, 295329, 298284, 301205, 304184, 307109, 310100, 313166,
  316241, 319334, 322455, 325551, 328634, 331758, 334866]

/-- Compact subset of `WL` whose 4-fold sumset covers `[999999, 1000498]`. -/
def UL : List ℕ := [
  1901, 32843, 35631, 44651, 51164, 57149, 59618, 75450, 76805, 78296, 79760, 81246, 84261, 87243, 90251,
  93378, 98214, 101493, 111629, 115061, 116939, 124149, 125984, 139350, 143304, 145329, 151526, 155618, 157704, 163844,
  165971, 172509, 176903, 179145, 181476, 186111, 188343, 190686, 192998, 197573, 199970, 202514, 207338, 209714, 212121,
  214680, 216990, 219489, 224565, 227106, 232331, 234876, 237389, 239954, 242631, 245249, 247839, 250478, 253230, 255936,
  258638, 261311, 264021, 266846, 269618, 272459, 278175, 281051, 286725, 289599, 292490, 295329, 298284, 301205, 304184,
  307109, 310100, 313166, 316241, 319334, 322455, 325551, 328634, 331758, 334866]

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

theorem mask_ok : full (mk UL UL) 999999 500 = true := by decide +kernel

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

theorem final : OMA.R_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n h1 h2
  obtain ⟨a, ha, b, hbm, c, hcm, d, hdm, h0⟩ :=
    mk_full UL UL 999999 500 (n - 2) mask_ok (by omega) (by omega)
  obtain ⟨a', ha', ea⟩ := good a (UL_sub a ha)
  obtain ⟨b', hb', eb⟩ := good b (UL_sub b hbm)
  obtain ⟨c', hc', ec⟩ := good c (UL_sub c hcm)
  obtain ⟨d', hd', ed⟩ := good d (UL_sub d hdm)
  obtain ⟨i, j, k, m, q1, q2, q3, q4, q5⟩ := sorted4 a' b' c' d' ha' hb' hc' hd'
  refine ⟨i, j, k, m, q1, q2, q3, q4, ?_⟩
  rw [← q5, ea, eb, ec, ed]
  omega

end OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.final
