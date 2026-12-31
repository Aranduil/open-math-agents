import OMAReductions.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @BAIPIAOKER
-- The prime-counting walk, bit-shift soundness and index comparison are adapted from
-- @bigdegenenergy's proofs/mo-501356.R1.H2.R1.H2.R1.H2.lean in this repository.
-- Here we use indices 2..206 for the doubled summand and 207..319 for all
-- three single summands. This separation enforces the minimum condition before
-- sorting. The resulting mask certifies the odd case through n = 2053879.

namespace OMA.OddSquareIndex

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

def F : ℕ := 22615587100656579734458234565438117408732218297561527121218136184100830102841721681848794779541542377464781513157436504023358464871469917323788231124193141909103586542429194425391866835785063893985645344398654421968691962137850742060153547949186632314428321921773151661225348749645407436597319970409840191849588097226238918443800714877963735839845543458021077668986439881938273962162852852799850781985201974226283511741886912191386972901038992117373837125749984292541570734040566634241899366935694213559180837062619507149175420173788494097243774980486415125761627826299783975579217589587216092122558349945734777910540398675132243586641537993560166246342998035617202573314220620782250282189578905624489654538642945569116423513376929160236133222190779607280867769231573879036279181501311037181083501841499308003368117507197766783128626238580257935009220072708981954324938404851874143370565137578947776473276457119016600785375803504952413965137862183398627011487785267742096043324658672215396970658841979048969441875035139272503473498453023087874866057887781815819388790052986377310495778496420417288290147695877190572127989898353471731670876276204031517027885439458924287252807044402678622111455914528490730087513177013948921646248578307718768492066922175009031090127218812763060080803705977402685176065263450205331329554065817320938408757296294194231746766569143909206465612317940981088405307956920144948448394629096320117715229916794569119205019637177425746685184718736659683498956410894897208197704085123775138172353283514585619841967024527752348431646675710287915905008539317820517558096998051292089259947950646524648862669255319762046082750207677648642961505263217968663358770982621826190290693771928486299277652031912940607481092093183851006311894810944225290563910713866300805013137213399453378074588173511269863834263391749772801570992017229391308472020049241540941630636516831806688528950904172419346311163688610277534963325483987890229430357215522835768092171620068074912353906078942087456428989806288734282965238491805726569194509627808421910465907832287301805829824228426988772565483673831668687260218162151581532320586741855486433978473518454783185103982755438182187741198295681337823108941478565250233958666861263081583900981754658251382509328978370715944164815626633563744649317794504360308210846081855472242463487770389195580175901229593424027399913896028712029414914225750457273450843180213683730143816937437595188703621981176457476451803928697911349735419307179373652531445201113334133581580805628309121662015193408044201342141140182697078653067541637508731891460761384528195366269532893982537501282964133941066175871545460866968513355694988800856171989407845381047255252704775845643077606043331744096958870259242785686159360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def G : ℕ := 13763753091226345046315979581580902400000000

theorem F_eq : Nat.factorial 1151 = F := by decide +kernel

theorem G_eq : Nat.factorial 37 = G := by decide +kernel

theorem g_eq : Nat.factorial 5 = 120 := by decide +kernel

/-- Primality test for `7 ≤ m < 1152 ^ 2`. -/
def tst (m : ℕ) : Bool :=
  Nat.beq (Nat.gcd m (cond (Nat.ble 1152 m) F (cond (Nat.ble 38 m) G 120))) 1

theorem tst_iff {m : ℕ} (h7 : 7 ≤ m) (hm : m < 1327104) (h36 : m < 36 ∨ 38 ≤ m) :
    tst m = true ↔ Nat.Prime m := by
  unfold tst
  rw [Nat.beq_eq]
  by_cases h1 : 1152 ≤ m
  · rw [Nat.ble_eq.mpr h1, cond_true, ← F_eq]
    exact (prime_iff_gcd (B := 1151) (by omega) (by omega) (by omega)).symm
  · have e1 : Nat.ble 1152 m = false := by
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

theorem tst_iff' {m : ℕ} (h7 : 7 ≤ m) (hm : m < 1327104) (ho : m % 2 = 1) :
    tst m = true ↔ Nat.Prime m := by
  by_cases h : m = 37
  · subst h
    exact ⟨fun _ => by norm_num, fun _ => tst37⟩
  · exact tst_iff h7 hm (by omega)

theorem cnt_spec (p : ℕ) (hp : 3 ≤ p) : ∀ len : ℕ, 2 * (p + len) + 1 < 1327104 →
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
    (Nat.ble p w && Nat.ble w 663550 && tst (2 * w + 1) &&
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

/-- Half-values `(p - 1) / 2` of the square-index primes `p` for indices 2 through 319. -/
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

theorem idx_le {a b u v : ℕ} (hb : 2 ≤ b) (ea : squareIndexPrime a = 2 * u + 1)
    (eb : squareIndexPrime b = 2 * v + 1) (h : u ≤ v) : a ≤ b := by
  by_contra hc
  have := OMA.R_mo_501356_R1.squareIndexPrime_strictMono (a := b) (b := a) (by omega) (by omega)
  omega

def Goal (n : ℕ) : Prop :=
  ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
      + 2 * squareIndexPrime m

def low : List ℕ := WL.take 205
def high : List ℕ := WL.drop 205

theorem large : ∀ x ∈ high, 258638 ≤ x := by decide +kernel
theorem small : ∀ x ∈ low, x ≤ 258638 := by decide +kernel

theorem triple (m i j k : ℕ) (hm : 0 < m) (hi : m ≤ i) (hj : m ≤ j)
    (hk : m ≤ k) (n : ℕ)
    (e : 2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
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

/-- After writing the four primes as 2w+1, the bit at n represents
    n = a + b + c + 2d + 2. -/
def mask : ℕ :=
  osh (osh (osh (osh 1 (low.map fun d => 2 * d + 2)) high) high) high

theorem represent (n : ℕ) (hn : mask.testBit n = true) : Goal n := by
  unfold mask at hn
  obtain ⟨a, ha, ha', h₁⟩ := osh_sound _ _ _ hn
  obtain ⟨b, hb, hb', h₂⟩ := osh_sound _ _ _ h₁
  obtain ⟨c, hc, hc', h₃⟩ := osh_sound _ _ _ h₂
  obtain ⟨v, hv, hv', h₄⟩ := osh_sound _ _ _ h₃
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
  have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h₄
  have hsum : n = a + b + c + 2 * d + 2 := by omega
  obtain ⟨m, hm, em⟩ := good d (List.mem_of_mem_take hd)
  have liftHigh (x : ℕ) (hx : x ∈ high) :
      ∃ r, m ≤ r ∧ squareIndexPrime r = 2 * x + 1 := by
    obtain ⟨r, hr, er⟩ := good x (List.mem_of_mem_drop hx)
    exact ⟨r, idx_le hr em er ((small d hd).trans (large x hx)), er⟩
  obtain ⟨i, hi, ei⟩ := liftHigh a ha
  obtain ⟨j, hj, ej⟩ := liftHigh b hb
  obtain ⟨k, hk, ek⟩ := liftHigh c hc
  apply triple m i j k (by omega) hi hj hk
  rw [ei, ej, ek, em, hsum]
  ring

theorem coverage : full mask 1001001 1052879 = true := by decide +kernel

theorem interval (n : ℕ) (lo : 1001000 < n) (hi : n ≤ 2053879) : Goal n := by
  have h := bit_of_mask _ _ _ coverage (n - 1001001) (by omega)
  rw [show 1001001 + (n - 1001001) = n by omega] at h
  exact represent n h

end OMA.OddSquareIndex

theorem OMA.solution : OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi
  exact OMA.OddSquareIndex.interval n lo (by omega)
