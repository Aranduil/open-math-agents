import OMAReductions.R_mo_501356_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @BAIPIAOKER
-- The prime rank walk, shifts, sorting argument and prefix data are adapted from
-- @bigdegenenergy, proofs/mo-501356.R1.H1.R1.H2.R1.H2.lean at 86e842297f10.
-- For this interval we use the fourfold sumset of the first 318 odd terms.
-- The local rank test below discards multiplicities in the factorial.

namespace OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1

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

def F : ℕ := 19648642137842380307956763306201665863364220936195940157444080090443814164067525353474191815414024654617533895010804955710997797455664567614064492723017499486623446170659595504250101508066953860977971628495790114655683720363032790669116896567494902097678820088421504484122805169109824010944674170642780357818929710882918261028497580258873793084140350528254628730657202330094069471905171896437750462193920047112322773016409133094167656734178099146284828084926137526100408978315001419845264436955425033500591517865003915855061181732222844567544548201986459709610449892528048632127904074359006161705089791438518486455725802497942870188220276275899362507682882741630931862132250756544092339000502958839695616454077276775948239368702805525835041895908583498940806054936206671621441513033285001894946569801476375328729902265158789559625218278523247554308618655698507345199772723589812461659917582605515009968094228600361946816138838840097666346774858543352412694602767391609119064573986683071587289886048635142458246633392822999568612943920958373479466601118837372562457680324054194014331692872650232222667374192769062182561242309603363798150196590967881422265756246271871665727894912600068307655478639903119661240237338847913919762162101049277817977469089639451808071352926857309348462905044289663497112133156776894293075199014611052075072769154034921139658354968847879414826770041651590867424246704535312726714504456208792456746507312593022692619478398937815592254721736521858977844445187571587496262123444938119146978586692888432336960874912708733578133489726942039892185063891674909224637790615161852379895697611334947566344630108879028710758253872873717326639014129642023165385552547890378966368978081605982883820722877422189928306769846380409214866980721932428575641972818302607128595253877844876957493126128159226641037587655733946830209376209582442492156403170496560331564410527221378530433493400671085444232114412346027397882993470015543205412994974389952882790765960093896535494271137221622464317106695298639689804725014600978774278461883413051181986018968103650569791332952586436813697205624527948468514524901956195944674706118032568578608578208909455417119011950858542300383317372442517656914805802402476310997972946362364538576004999703085475681432648454140698666216878048274322023733965685803916777450983367047995189824300946303718658471963156754150651532490033633387849621395091622305343912406788604457118867886566112240402799288598138554693139816418689269969955957584164771964765596101941036995291751197488376769778621553470200992303336388094768595193346340146595909175292254151342629252417805371448741340542253641239075474844014654186371290786263076330297123725321790657910732150109335919268119933389873238018132284311716495360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def P : ℕ := 75480823857048409973398594986541540568221035025405866183705674268457088625746096712022027712003027131402289449595078944716428686648257774651936326894005676415358559489478903809774235619850927145745438439350812859952917977373427810150825087622122094595104311103882425632728489547098960311385376439274317293911387364623757559235114648976830541851317798861004532524024899417150378010013227617257941292822419154292066072061899738529488980574507003373732151880494737924490774988462130

/-- The column (m, F) has unit Smith divisor iff (m, P) does. The two
divisibilities certify identical support at every finite prime. -/
theorem support_eq (m : ℕ) : Nat.gcd m P = 1 ↔ Nat.gcd m F = 1 := by
  have hp : P ∣ F := by decide +kernel
  have hf : F ∣ Nat.pow P 1150 := by decide +kernel
  change Nat.Coprime m P ↔ Nat.Coprime m F
  exact ⟨fun h => (h.pow_right 1150).coprime_dvd_right hf, fun h => h.coprime_dvd_right hp⟩

def G : ℕ := 13763753091226345046315979581580902400000000

theorem F_eq : Nat.factorial 1150 = F := by decide +kernel

theorem G_eq : Nat.factorial 37 = G := by decide +kernel

theorem g_eq : Nat.factorial 5 = 120 := by decide +kernel

/-- Primality test for `7 ≤ m < 1151 ^ 2`. -/
def tst (m : ℕ) : Bool :=
  Nat.beq (Nat.gcd m (cond (Nat.ble 1151 m) P (cond (Nat.ble 38 m) G 120))) 1

theorem tst_iff {m : ℕ} (h7 : 7 ≤ m) (hm : m < 1324801) (h36 : m < 36 ∨ 38 ≤ m) :
    tst m = true ↔ Nat.Prime m := by
  unfold tst
  rw [Nat.beq_eq]
  by_cases h1 : 1151 ≤ m
  · rw [Nat.ble_eq.mpr h1, cond_true, support_eq, ← F_eq]
    exact (prime_iff_gcd (B := 1150) (by omega) (by omega) (by omega)).symm
  · have e1 : Nat.ble 1151 m = false := by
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

theorem tst_iff' {m : ℕ} (h7 : 7 ≤ m) (hm : m < 1324801) (ho : m % 2 = 1) :
    tst m = true ↔ Nat.Prime m := by
  by_cases h : m = 37
  · subst h
    exact ⟨fun _ => by decide +kernel, fun _ => tst37⟩
  · exact tst_iff h7 hm (by omega)

theorem cnt_spec (p : ℕ) (hp : 3 ≤ p) : ∀ len : ℕ, 2 * (p + len) + 1 < 1324801 →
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
    (Nat.ble p w && Nat.ble w 662214 && tst (2 * w + 1) &&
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

/-- Half-values `(p - 1) / 2` of the square-index primes `p` with square indices from 2² through 319². -/
def WL : List ℕ := [
  3, 11, 26, 48, 75, 113, 155, 209, 270, 330, 413,
  504, 596, 713, 809, 939, 1071, 1218, 1370, 1541, 1730, 1901,
  2105, 2318, 2525, 2759, 3003, 3240, 3498, 3786, 4080, 4368, 4670,
  4965, 5313, 5660, 6024, 6371, 6749, 7163, 7550, 7938, 8373, 8804,
  9230, 9735, 10196, 10695, 11153, 11663, 12179, 12734, 13286, 13869, 14396,
  15023, 15611, 16214, 16806, 17424, 18108, 18750, 19436, 20115, 20820, 21471,
  22248, 22994, 23763, 24518, 25271, 26060, 26865, 27690, 28475, 29289, 30144,
  31040, 31904, 32843, 33746, 34700, 35631, 36530, 37508, 38508, 39488, 40464,
  41445, 42518, 43575, 44651, 45690, 46739, 47801, 48939, 50084, 51164, 52364,
  53526, 54720, 55931, 57149, 58395, 59618, 60815, 62090, 63359, 64640, 65963,
  67293, 68571, 69930, 71268, 72720, 74096, 75450, 76805, 78296, 79760, 81246,
  82728, 84261, 85764, 87243, 88794, 90251, 91848, 93378, 94956, 96546, 98214,
  99836, 101493, 103151, 104784, 106490, 108240, 109914, 111629, 113388, 115061, 116939,
  118803, 120588, 122345, 124149, 125984, 127854, 129773, 131718, 133608, 135420, 137423,
  139350, 141294, 143304, 145329, 147404, 149508, 151526, 153474, 155618, 157704, 159695,
  161783, 163844, 165971, 168158, 170361, 172509, 174701, 176903, 179145, 181476, 183638,
  186111, 188343, 190686, 192998, 195353, 197573, 199970, 202514, 204911, 207338, 209714,
  212121, 214680, 216990, 219489, 221918, 224565, 227106, 229670, 232331, 234876, 237389,
  239954, 242631, 245249, 247839, 250478, 253230, 255936, 258638, 261311, 264021, 266846,
  269618, 272459, 275315, 278175, 281051, 283935, 286725, 289599, 292490, 295329, 298284,
  301205, 304184, 307109, 310100, 313166, 316241, 319334, 322455, 325551, 328634, 331758,
  334866, 337964, 341073, 344223, 347433, 350699, 353835, 356963, 360341, 363501, 366780,
  370026, 373556, 376860, 380205, 383436, 386804, 390234, 393608, 396978, 400331, 403844,
  407315, 410820, 414191, 417729, 421265, 424871, 428463, 432026, 435465, 439145, 442754,
  446378, 450084, 453734, 457443, 461141, 464780, 468560, 472275, 476138, 480038, 483833,
  487524, 491559, 495446, 499280, 503118, 506909, 510720, 514691, 518664, 522620, 526745,
  530808, 534801, 538853, 542859, 546869, 550935, 554906, 558933, 563199, 567221, 571445,
  575625, 579761, 583844, 588068, 592145, 596336, 600620, 605129, 609291, 613661, 618219,
  622494, 626915, 631155, 635448, 639909, 644270, 648743, 653259, 657813, 662214]

def SL : List ℕ := WL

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
    exact Nat.nth_count (by decide +kernel)
  · exact walk_sound WL.tail 2 3 (le_refl _) (le_refl _) count7 walk_ok w hw

theorem SL_sub : ∀ w ∈ SL, w ∈ WL := fun _ h => h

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

theorem mask_ok : full (mk WL SL) 1000999 1001000 = true := by decide +kernel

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

theorem final : OMA.R_mo_501356_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2
  obtain ⟨a, ha, b, hbm, c, hcm, d, hdm, h0⟩ :=
    mk_full WL SL 1000999 1001000 (n - 2) mask_ok (by omega) (by omega)
  obtain ⟨a', ha', ea⟩ := good a (SL_sub a ha)
  obtain ⟨b', hb', eb⟩ := good b (SL_sub b hbm)
  obtain ⟨c', hc', ec⟩ := good c hcm
  obtain ⟨d', hd', ed⟩ := good d hdm
  obtain ⟨i, j, k, m, q1, q2, q3, q4, q5⟩ := sorted4 a' b' c' d' ha' hb' hc' hd'
  refine ⟨i, j, k, m, q1, q2, q3, q4, ?_⟩
  rw [← q5, ea, eb, ec, ed]
  omega

end OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_501356_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1.final

