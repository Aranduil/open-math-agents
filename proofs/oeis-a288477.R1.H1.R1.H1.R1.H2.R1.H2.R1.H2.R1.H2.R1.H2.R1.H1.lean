import OMAReductions.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: A288477, formalized by @trador01. Parity reduction by @Haruzame0.
-- Source: @intellicoins1 previously exhibited exponent 121 at 68688 in PrimeWitnessesBelow150504.lean.
-- Source: The Lucas certificate checker adapts our A233150 proof (#411389).

namespace OMA.P_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-!
On the multiples of 12 in (39968, 79936] the least uniform exponent
bound for the prescribed sign is 121. The upper bound uses a byte per
centre plus Lucas certificates for the large primes. The lower bound
uses 120 proper divisors at one centre, 68688. This is a finite result.
-/

private def test (p : ℕ) : Bool :=
  if p ≤ 550 then decide p.Prime else p.gcd (Nat.factorial 550) == 1

private lemma test_iff {p : ℕ} (hp : p < 302500) : test p = true ↔ p.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  next h =>
    rw [beq_iff_eq]
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hl : p.minFac ≤ 550 := by nlinarith
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
      rw [hc] at hd
      exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · intro hpr
      exact (hpr.coprime_iff_not_dvd.mpr (fun d => h (hpr.dvd_factorial.mp d))).gcd_eq_one

-- Square modulo p while the exponent is large. The fuel only affects efficiency.
private def power (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, e => a ^ e % p
  | f+1, a, e =>
    if e = 0 then 1
    else power p f (a*a % p) (e/2) * a^(e%2) % p

private lemma reduce (p a : ℕ) : ((a % p : ℕ) : ZMod p) = a :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)

private lemma power_cast (p f a e : ℕ) :
    (power p f a e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing a e with
  | zero => rw [power, reduce, Nat.cast_pow]
  | succ f ih =>
    rw [power]
    split
    next he => rw [he, pow_zero, Nat.cast_one]
    next =>
      rw [reduce, Nat.cast_mul, ih, reduce, Nat.cast_mul, Nat.cast_pow,
        ← sq, ← pow_mul, ← pow_add, show 2*(e/2)+e%2 = e by omega]

private def one (p a e : ℕ) : Bool := power p 150 a e % p == 1 % p

private lemma one_iff (p a e : ℕ) : one p a e = true ↔ (a : ZMod p)^e = 1 := by
  unfold one
  rw [beq_iff_eq, ← ZMod.natCast_eq_natCast_iff', power_cast, Nat.cast_one]

private def valid (ps : List ℕ) : Prop := ∀ p ∈ ps, Nat.Prime p

private def known (ps : List ℕ) (p : ℕ) : Bool :=
  if p < 302500 then test p else ps.contains p

private lemma known_sound {ps p} (h : valid ps) (ok : known ps p = true) : Nat.Prime p := by
  unfold known at ok
  split at ok
  next hp => exact (test_iff hp).mp ok
  next => exact h p (by simpa using ok)

private lemma factor {q : ℕ} (hq : q.Prime) {fs : List ℕ} (h : valid fs)
    (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons f fs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (h f (by simp))).mp h1))
    · exact List.mem_cons.mpr (.inr (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) h2))

-- The factors are listed with multiplicity. They have all been certified earlier.
private def check (p a : ℕ) (fs ps : List ℕ) : Bool :=
  fs.prod == p-1 && one p a (p-1) &&
    fs.all (fun q => known ps q && !one p a ((p-1)/q))

private theorem certify (p a : ℕ) (fs : List ℕ) {ps : List ℕ} (h : valid ps)
    (ok : check p a fs ps = true) : valid (p :: ps) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨hf, ha⟩, hs⟩ := ok
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · apply lucas_primality x (a : ZMod x) ((one_iff ..).mp ha)
    intro q hq hd
    rw [← hf] at hd
    have hv : valid fs := fun t ht => known_sound h (hs t ht).1
    exact mt (one_iff ..).mpr (by simp [(hs q (factor hq hv hd)).2])
  · exact h x hx

private def chain : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (p, a, fs) :: cs => check p a fs (cs.map Prod.fst) && chain cs

private theorem chain_valid (cs : List (ℕ × ℕ × List ℕ)) (h : chain cs = true) :
    valid (cs.map Prod.fst) := by
  induction cs with
  | nil => simp [valid]
  | cons c cs ih =>
    obtain ⟨p, a, fs⟩ := c
    rw [chain] at h
    obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h
    exact certify p a fs (ih ht) hp

-- Each row gives p, the base a, and the prime factors of p-1 with multiplicity.
-- Later rows justify the large factors used in earlier ones.
private def certs : List (ℕ × ℕ × List ℕ) :=
  [(2176939, 2, [2, 3, 3, 120941]),
   (1125857, 3, [2, 2, 2, 2, 2, 151, 233]),
   (2172559, 3, [2, 3, 362093]),
   (362093, 2, [2, 2, 90523]),
   (2658455991569831745807614120560757839, 11, [2, 3, 3, 147809369, 999205940265243397470522439]),
   (999205940265243397470522439, 3, [2, 3, 7, 7, 202357, 548609183, 30614443667]),
   (30614443667, 2, [2, 1171, 13071923]),
   (13071923, 2, [2, 47, 59, 2357]),
   (548609183, 5, [2, 11, 29, 157, 5477]),
   (147809369, 3, [2, 2, 2, 7, 53, 49801]),
   (330233, 3, [2, 2, 2, 7, 5897]),
   (1115237, 2, [2, 2, 278809]),
   (1114577, 3, [2, 2, 2, 2, 69661]),
   (536935171, 2, [2, 3, 5, 17897839]),
   (17897839, 3, [2, 3, 7, 7, 17, 3581]),
   (8589996979, 2, [2, 3, 1431666163]),
   (1431666163, 5, [2, 3, 3, 79537009]),
   (79537009, 7, [2, 2, 2, 2, 3, 1657021]),
   (1657021, 2, [2, 2, 3, 5, 27617]),
   (324113, 3, [2, 2, 2, 2, 47, 431]),
   (9007199254800979, 2, [2, 3, 7, 7, 7, 11, 11, 15473, 2337677]),
   (2337677, 2, [2, 2, 11, 53129]),
   (583147, 2, [2, 3, 3, 3, 10799]),
   (4251773, 2, [2, 2, 7, 151849]),
   (2153059, 2, [2, 3, 229, 1567]),
   (4249793, 3, [2, 2, 2, 2, 2, 2, 66403]),
   (33609019, 2, [2, 3, 5601503]),
   (5601503, 5, [2, 41, 68311]),
   (536924419, 2, [2, 3, 89487403]),
   (89487403, 5, [2, 3, 1607, 9281]),
   (4247561, 3, [2, 2, 2, 5, 106189]),
   (312773, 2, [2, 2, 78193]),
   (144115188075903559, 7, [2, 3, 9177607, 2617152599]),
   (2617152599, 29, [2, 37, 35366927]),
   (35366927, 5, [2, 7, 7, 167, 2161]),
   (9177607, 3, [2, 3, 3, 509867]),
   (509867, 2, [2, 7, 79, 461]),
   (308573, 2, [2, 2, 11, 7013]),
   (67154513, 3, [2, 2, 2, 2, 19, 220903]),
   (4239761, 6, [2, 2, 2, 2, 5, 7, 67, 113]),
   (304193, 3, [2, 2, 2, 2, 2, 2, 7, 7, 97]),
   (303713, 3, [2, 2, 2, 2, 2, 9491]),
   (8589975139, 2, [2, 3, 3, 1451, 328891]),
   (328891, 2, [2, 3, 5, 19, 577])]

private def large : List ℕ := certs.map Prod.fst

private theorem large_valid : valid large := chain_valid certs (by decide +kernel)


def term (m k : ℕ) : ℕ :=
  if k % 2 = 0 then m + 2 ^ k + 1 else m + 2 ^ k - 1

-- Index the admissible centres by consecutive integers, m = 12*i.
private def good (i k : ℕ) : Bool :=
  decide (1 ≤ k ∧ k ≤ 121) && known large (term (12*i) k)

private def block : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, i, b => good i (b % 256) && block n (i+1) (b / 256)

private theorem block_ok (n i b : ℕ) (h : block n i b = true)
    (j : ℕ) (lo : i ≤ j) (hi : j < i+n) : ∃ k, good j k = true := by
  induction n generalizing i b with
  | zero => omega
  | succ n ih =>
    rw [block] at h
    obtain ⟨hk, hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases hj : j = i
    · subst j
      exact ⟨_, hk⟩
    · exact ih _ _ hr (by omega) (by omega)

-- One byte for each exponent, least significant byte first. The start
-- and end of each block are determined by the preceding block sizes.
private def pieces : List (ℕ × ℕ) :=
  [(256, 0x20402030203010201020401060706010101020401030204030203010102020301020405070101020204020402030302010301040101030105010103080302020402040602020101010106030d050202010112030601040502020101050503010309030204050102040201060102030805020203010501020104120602030102040303030203080109010204020102040e030101010b0101020202020101020301040d01040203090103010502020201030501060303010202010105060303050508020104050a0602030101030204210302030302030303050103070503060103070509060202040201030105010102010b0103030103050312020401040203),
   (256, 0xa01080202020401060502030901030605070204020101020104050c060103020409010301031a020301050106020101020306020106160b010302030202010601020203010204030302040a0201060204020105050802010204080103060303010505010201030a05030305010102010402020204010603060201020104050306030201040a0103060501040b0204010203020409060a010101010204010602020308050602030101070301010101040203010203010502040204030204060f01010104010705010309050102020103010103010405020402040d020402010a0603020405080c060102040307010601080b01010107030802010a0107060302),
   (256, 0x102020406010204010101060104010302010502040608030103020203050102030105010301051106100101010b07030801040307010203080201020302020401010606070201040110060203030305020401030901070501010803010501070202040d010204030201030b0101010a02040101030204050104010139020401040103020301010306010102010307050602030203010204010c0a0102010301050302010d0a020401010102030c020406020105010a01040e010a01090902020201020402020305050202030d030605011103020107050202010301050607030101030201120503030105090202030102040101050102030705020301010204),
   (256, 0x101060e0101010401030902040a0101010308010105030104010202010302040201050101060203010502040102040301050501030103020104070806010308010202020201020406060101020204030a030602010101080104010103010401090806010d0303050101040202040103020108020102010105070201030202040603060303050312051001010505020303020106050106020402040a010e030101020308030202040501060507020402040203010201020103020204010b05010a02010505030204020303050101030702010a0503020101030b0103020107050b01010204050901040308010102010501030601090501070201020408060102),
   (256, 0x40204030605010302010105050306030901020407020102040101020401080102040203050102040901040603030204030901010408010305050202011901040301050104010401060202010102040201060503030502010204070601060101090303010105020309050101070101020407030b05010e02010501020409020403010406080302040202040104010102010401080204031d030603080201040301050104010805030203010116060109050102010101060201010101020403060106030102010302040602020301050106010309030202030202020204020406030301050703010202020201010606010402040c060301020405010202020403),
   (256, 0x105010308020101040706090601020203010402010301050203050201020403020403010406030b02010a020401030105020101020403020301010203030101040b01020403020401080f01031601070703020102010301050204010a03020301050204010d020302030b0501020104090104060f010308020101020201040201060601010407010305010301010a02030305010403020401080701030102020103020103020102010203070204030305010302020401010603030105030101020204010106060202030905020101150102040701010201030204060608020103020102020401010103020308050202040116060202010a0803030102040301),
   (256, 0x204010601020401090106010b0501030a0102040307050609020101010204030b050103090309020407010201070101010d02030c050203010502010401030603020301010103020101050806090a020201040a01020403020106010802010302040104030204050102040d010202010305020202040d01020104350203020401020406030d0307010801010303050203020403020402030501010309010d0104030c010107010302020402030201020201020406060102030b01010101080e030102040103020102010701020202040e0306020101010204130606030805010c0302010204030103050104080f020204010301010f05080a010401010a0103),
   (256, 0x4080107010307010702040803010204080103060204031d050103020401070301040e03020401090306010402010e0204010702010109050601010a030201010202040203010102040301050202010101060301020204010302030e03010101020201020103010406010406010d050302040509020403020106010305050204050102020405010204020401020306030602030101020303050106030701080201070201060302010905010401030a050e020121030a05030a030302040204080107020202040506010203050502030103090103060112020201030105060301050108010705020402040101080501020103020301030e050102030703030203),
   (256, 0xa020202030501030605010104010301020203050106020307050902010109080301040102020101010204060b020102010106030601040103030305010108010109020202040d030201010201040c140203020201020402010101030203110501020409020306010106010a05010204030805060204080b010204020401030204030a0102041402020402040102040301050603020301050202010d0802010105010602030101020301050103020105010a0307010107010302020301040603020103010106030902030b0103050202030101060301050104030204010803020109020302040104070204020204050306010201080902040101010203020302),
   (256, 0x30a0106030105050201070101020401010204020401030a01010204030701010102040b01010204010e0104020109010303050502030305010103050509020204050a01060203010202040c0602040204010103020102040b06080204070204060b08010102010e0303050202030d05010401040a060a02030202040104060302040301050601010d050203010204060903060102020105030605010204030203010102010c7903020307020403020106071003010502020104010106050c01080309050107030a010e0204030301040709010602040107120603010105030801030a010401030502030a030203020301010106020102030203070507030705),
   (256, 0x2040d0202010102040302040101020401020402020406010301050201040c03010203050301030302040d010705070102040a010202040d10060204020401010c01040101030601010302030505010602040e03070103050202010101030601040a010a030302040a010101020406010a060c0303020104010306010201050102030505010204030b0102020104020303030502030305010201020301050202020101060202010d0204010302040308030204080104010302020309030601090201020107010706010101010b010306010201040106030601020302030f0102020307050303020101010202010202030203010204050c020302010701010204),
   (256, 0x20301050103010402010702040204020405060106030105010403030202030701060204050301050701090903020401010303010306050802030103070301050a0a0307050102030305010301050a0302010702020401010204080601010302030702020202040501030101020203060506060702041502020203020102040301010201070a010201010102020108010606030905010201040e06060301010308020301010406010601080301050e02010305050601080a0302020302020306010105020407010204010705010401040a0103010309010a0609010102020101030305010201030b03060104030d020203030505010b02030105070309050303),
   (256, 0x20201010e0202010115010202040907060103010108010101020203010101030805020204070802030301040501020104010204010b0502020401020204010302040308030603080307050a0202040502020301010106010406030202010905060201020103060501030b050302010201010601020203090506020305020406030d0204020111010c030101040a01070201080201050204030801020302030d0102040b0104060107050302030b02010401010603030105010204030105010307030101020401010402020405070302040501020303050106051401020202040202030603020104070102020204010101060508090202040702040601110601),
   (3, 0x30805)]

private def cover : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | i, (n,b)::xs => block n i b && cover (i+n) xs

private theorem cover_ok (xs : List (ℕ × ℕ)) (i : ℕ) (h : cover i xs = true)
    (j : ℕ) (lo : i ≤ j) (hi : j < i + (xs.map Prod.fst).sum) :
    ∃ k, good j k = true := by
  induction xs generalizing i with
  | nil => simp at hi; omega
  | cons a xs ih =>
    obtain ⟨n,b⟩ := a
    rw [cover] at h
    obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [List.map_cons, List.sum_cons] at hi
    by_cases hj : j < i+n
    · exact block_ok _ _ _ hb _ lo hj
    · exact ih _ hr (by omega) (by omega)

private theorem covered : cover 3331 pieces = true := by decide +kernel

-- The hardest centre has no prime in the first 120 positions.
-- One proper divisor for each position starting at k = 1.
private def divisors : List ℕ :=
  [149, 73, 5, 5, 7, 197, 5, 5, 13, 7, 5, 5, 11, 241, 5,
   5, 7, 47, 5, 5, 13, 7, 5, 5, 43, 53, 5, 5, 7, 1171,
   5, 5, 11, 7, 5, 5, 241, 73, 5, 5, 7, 40693, 5, 5, 13,
   7, 5, 5, 229, 9137, 5, 5, 7, 23, 5, 5, 13, 7, 5, 5,
   241, 229, 5, 5, 7, 268669579, 5, 5, 13, 7, 5, 5, 11, 59, 5,
   5, 7, 53, 5, 5, 13, 7, 5, 5, 241, 241, 5, 5, 7, 482560242491,
   5, 5, 11, 7, 5, 5, 29, 23, 5, 5, 7, 353, 5, 5, 13,
   7, 5, 5, 43, 47, 5, 5, 7, 882157, 5, 5, 13, 7, 5, 5]

private def exclude : ℕ → List ℕ → Bool
  | _, [] => true
  | k, d::ds => decide (1 < d ∧ d < term 68688 k ∧ term 68688 k % d = 0) &&
      exclude (k+1) ds

private lemma exclude_ok (ds : List ℕ) (k : ℕ) (h : exclude k ds = true)
    (i : ℕ) (lo : k ≤ i) (hi : i < k+ds.length) : ¬ Nat.Prime (term 68688 i) := by
  induction ds generalizing k with
  | nil => simp at hi; omega
  | cons d ds ih =>
    rw [exclude, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.length_cons] at hi
    by_cases e : i = k
    · subst i
      obtain ⟨⟨hd, lt, hm⟩, _⟩ := h
      intro hp
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr hm) with h1 | h2 <;> omega
    · exact ih _ h.2 (by omega) (by omega)

/-- The optimal uniform exponent cap in this interval is exactly 121. -/
theorem sharp : IsLeast {B : ℕ | ∀ i : ℕ, 3331 ≤ i → i ≤ 6661 →
    ∃ k, 1 ≤ k ∧ k ≤ B ∧ Nat.Prime (term (12*i) k)} 121 := by
  constructor
  · intro i lo hi
    have count : (pieces.map Prod.fst).sum = 3331 := by decide +kernel
    obtain ⟨k, hk⟩ := cover_ok _ _ covered i lo (by omega)
    rw [good, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact ⟨k, hk.1.1, hk.1.2, known_sound large_valid hk.2⟩
  · intro B hb
    obtain ⟨k, hk, hl, hp⟩ := hb 5724 (by decide) (by decide)
    by_contra h
    have len : divisors.length = 120 := by decide +kernel
    exact exclude_ok divisors 1 (by decide +kernel) k hk (by omega) hp

theorem interval (m : ℕ) (lo : 39968 < m) (hi : m ≤ 79936)
    (h4 : m % 4 = 0) (h3 : m % 3 = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ (if k % 2 = 0 then (m + 2^k + 1).Prime else (m + 2^k - 1).Prime) := by
  have hd : 12 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 3)
    (Nat.dvd_iff_mod_eq_zero.mpr h4) (Nat.dvd_iff_mod_eq_zero.mpr h3)
  obtain ⟨i, rfl⟩ := hd
  obtain ⟨k, hk, _, hp⟩ := sharp.1 i (by omega) (by omega)
  refine ⟨k, hk, ?_⟩
  unfold term at hp
  by_cases h : k % 2 = 0
  · rw [if_pos h] at hp ⊢
    exact hp
  · rw [if_neg h] at hp ⊢
    exact hp

end OMA.P_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi _ h4 h3
  exact OMA.P_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.interval m lo hi h4 h3
