import OMAReductions.R_oeis_a396527_R1_H2_R1_H1_R1

-- Step
-- Credit: @shanyao114


namespace A396527R3

private def P293 : ℕ :=
  2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210

private def listProd : List ℕ → ℕ
  | [] => 1
  | a :: t => a * listProd t

private lemma dvd_listProd {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → a ∣ listProd l
  | [], h => by simp at h
  | b :: t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (dvd_listProd h) _

private lemma not_dvd_listProd {k : ℕ} :
    ∀ {l : List ℕ}, k.Prime → (∀ p ∈ l, 0 < p ∧ p < k) → ¬ k ∣ listProd l
  | [], hk, _, hd => by
    have := Nat.le_of_dvd one_pos hd
    have := hk.two_le
    omega
  | a :: t, hk, hlt, hd => by
    rcases hk.dvd_mul.mp hd with h1 | h2
    · have ha := hlt a (List.mem_cons.mpr (Or.inl rfl))
      have := Nat.le_of_dvd ha.1 h1
      omega
    · exact not_dvd_listProd hk (fun p hp => hlt p (List.mem_cons.mpr (Or.inr hp))) h2

private lemma prime_iff_gcd_eq_one {B P k : ℕ} {f : ℕ → Bool}
    (hB : 1 ≤ B)
    (hf : ∀ q ≤ B, f q = true ↔ q.Prime)
    (hP : listProd ((List.range (B + 1)).filter f) = P)
    (hk1 : B < k) (hk2 : k < (B + 1) ^ 2) :
    Nat.gcd k P = 1 ↔ k.Prime := by
  set L := (List.range (B + 1)).filter f
  constructor
  · intro hg
    by_contra hnp
    have hq : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hqB : k.minFac ≤ B := by
      by_contra h
      have hle : B + 1 ≤ k.minFac := by omega
      have hmul := Nat.mul_le_mul hle hle
      rw [sq] at hsq hk2
      omega
    have hmem : k.minFac ∈ L :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), (hf _ hqB).mpr hq⟩
    have hdP : k.minFac ∣ P := hP ▸ dvd_listProd hmem
    have hd1 : k.minFac ∣ 1 := hg ▸ Nat.dvd_gcd (Nat.minFac_dvd k) hdP
    have := Nat.le_of_dvd one_pos hd1
    have := hq.two_le
    omega
  · intro hk
    change k.Coprime P
    rw [hk.coprime_iff_not_dvd, ← hP]
    apply not_dvd_listProd hk
    intro p hp
    rcases List.mem_filter.mp hp with ⟨hr, hfp⟩
    have hpB : p ≤ B := Nat.lt_succ_iff.mp (List.mem_range.mp hr)
    exact ⟨((hf p hpB).mp hfp).pos, by omega⟩

private def isP5 (k : ℕ) : Bool :=
  Nat.beq k 2 || Nat.beq k 3 || Nat.beq k 5

private def isP17 (k : ℕ) : Bool :=
  match Nat.ble k 5 with
  | true => isP5 k
  | false => Nat.beq (Nat.gcd k 30) 1

private def isP293 (k : ℕ) : Bool :=
  match Nat.ble k 17 with
  | true => isP17 k
  | false => Nat.beq (Nat.gcd k 510510) 1


private def P839 : ℕ :=
  119441917873736754279624327669622620301969241768512770400437256821933352749330328753786286198874332289529880150835530805201173704974832847616867321322566900795516719658084998781656977298254261410976595364742312728096616387897376595450190004194312760593065814057759204404624844239838479726294898178933479869263942643734800024833814591057083385099218990

private def P853 : ℕ :=
  101883955946297451400519551502188095117579763228541393151572980069109149895178770426979702127639805442968987768662707776836601170343532419017187825088149566378575761868346503960753401635410884983563035846125192757066413778876462235919012073577748784785885139391268601357144992136582223206529548146630258328482143075105784421183243846171692127489633798470

private def isP839 (k : ℕ) : Bool :=
  match Nat.ble k 293 with
  | true => isP293 k
  | false => Nat.beq (Nat.gcd k P293) 1

private def isP853 (k : ℕ) : Bool :=
  match Nat.ble k 839 with
  | true => isP839 k
  | false => Nat.beq (Nat.gcd k P839) 1

private def isPrimeB (k : ℕ) : Bool :=
  match Nat.ble k 853 with
  | true => isP853 k
  | false => Nat.beq (Nat.gcd k P853) 1

private lemma isP5_iff {q : ℕ} (hq : q ≤ 5) : isP5 q = true ↔ q.Prime := by
  interval_cases q <;> decide

private lemma hP5 : listProd ((List.range 6).filter isP5) = 30 := by decide

private lemma isP17_iff {q : ℕ} (hq : q ≤ 17) : isP17 q = true ↔ q.Prime := by
  unfold isP17
  cases hb : Nat.ble q 5 with
  | false =>
    have hgt : 5 < q := by
      by_contra h
      have := Nat.ble_eq_true_of_le (show q ≤ 5 by omega)
      rw [this] at hb; cases hb
    simp only [Nat.beq_eq]
    exact prime_iff_gcd_eq_one (by omega) (fun _ => isP5_iff) hP5 hgt (by omega)
  | true =>
    exact isP5_iff (Nat.le_of_ble_eq_true hb)

private lemma hP17 : listProd ((List.range 18).filter isP17) = 510510 := by decide +kernel

private lemma isP293_iff {q : ℕ} (hq : q ≤ 293) : isP293 q = true ↔ q.Prime := by
  unfold isP293
  cases hb : Nat.ble q 17 with
  | false =>
    have hgt : 17 < q := by
      by_contra h
      have := Nat.ble_eq_true_of_le (show q ≤ 17 by omega)
      rw [this] at hb; cases hb
    simp only [Nat.beq_eq]
    exact prime_iff_gcd_eq_one (by omega) (fun _ => isP17_iff) hP17 hgt (by omega)
  | true =>
    exact isP17_iff (Nat.le_of_ble_eq_true hb)

private lemma hP293 : listProd ((List.range 294).filter isP293) = P293 := by decide +kernel


private lemma isP839_iff {q : ℕ} (hq : q ≤ 839) : isP839 q = true ↔ q.Prime := by
  unfold isP839
  cases hb : Nat.ble q 293 with
  | false =>
    have hgt : 293 < q := by
      by_contra h
      have := Nat.ble_eq_true_of_le (show q ≤ 293 by omega)
      rw [this] at hb; cases hb
    simp only [Nat.beq_eq]
    exact prime_iff_gcd_eq_one (by omega) (fun _ => isP293_iff) hP293 hgt (by omega)
  | true =>
    exact isP293_iff (Nat.le_of_ble_eq_true hb)

private lemma hP839 : listProd ((List.range 840).filter isP839) = P839 := by decide +kernel

private lemma isP853_iff {q : ℕ} (hq : q ≤ 853) : isP853 q = true ↔ q.Prime := by
  unfold isP853
  cases hb : Nat.ble q 839 with
  | false =>
    have hgt : 839 < q := by
      by_contra h
      have := Nat.ble_eq_true_of_le (show q ≤ 839 by omega)
      rw [this] at hb; cases hb
    simp only [Nat.beq_eq]
    exact prime_iff_gcd_eq_one (by omega) (fun _ => isP839_iff) hP839 hgt (by omega)
  | true =>
    exact isP839_iff (Nat.le_of_ble_eq_true hb)

private lemma hP853 : listProd ((List.range 854).filter isP853) = P853 := by decide +kernel

private lemma isPrimeB_iff {k : ℕ} (hk : k ≤ 710642) : isPrimeB k = true ↔ k.Prime := by
  unfold isPrimeB
  cases hb : Nat.ble k 853 with
  | false =>
    have hgt : 853 < k := by
      by_contra h
      have := Nat.ble_eq_true_of_le (show k ≤ 853 by omega)
      rw [this] at hb; cases hb
    simp only [Nat.beq_eq]
    exact prime_iff_gcd_eq_one (by omega) (fun _ => isP853_iff) hP853 hgt (by omega)
  | true =>
    exact isP853_iff (Nat.le_of_ble_eq_true hb)

private def isUTP (p : ℕ) : Bool :=
  match isPrimeB p with
  | true => isPrimeB (p - 2)
  | false => false

private lemma isUTP_iff {p : ℕ} (hp : p ≤ 710642) :
    isUTP p = true ↔ OMA.S_oeis_a396527.IsUpperTwinPrime p := by
  unfold isUTP OMA.S_oeis_a396527.IsUpperTwinPrime
  cases h : isPrimeB p with
  | false =>
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hp1
    have := (isPrimeB_iff hp).mpr hp1
    rw [h] at this; cases this
  | true =>
    have hp1 : p.Prime := (isPrimeB_iff hp).mp h
    rw [isPrimeB_iff (show p - 2 ≤ 710642 by omega)]
    exact ⟨fun hp2 => ⟨hp1, hp2⟩, fun h => h.2⟩

private def buildUTP : ℕ → List ℕ → List ℕ
  | 0, acc => 5 :: 7 :: acc
  | k + 1, acc =>
    let p := 6 * (k + 2) + 1
    match isUTP p with
    | true => buildUTP k (p :: acc)
    | false => buildUTP k acc

private lemma mem_buildUTP (k : ℕ) (acc : List ℕ) (p : ℕ) :
    p ∈ buildUTP k acc ↔
      p = 5 ∨ p = 7 ∨ (∃ j < k, p = 6 * (j + 2) + 1 ∧ isUTP p = true) ∨ p ∈ acc := by
  induction k generalizing acc with
  | zero => simp [buildUTP]
  | succ k ih =>
    simp only [buildUTP]
    cases hu : isUTP (6 * (k + 2) + 1) with
    | true =>
      rw [ih]
      constructor
      · rintro (rfl | rfl | ⟨j, hj, rfl, hp⟩ | hmem)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, rfl, hp⟩))
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact Or.inr (Or.inr (Or.inl ⟨k, by omega, rfl, hu⟩))
          · exact Or.inr (Or.inr (Or.inr hmem))
      · rintro (rfl | rfl | ⟨j, hj, rfl, hp⟩ | hmem)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, hp⟩))
          · exact Or.inr (Or.inr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (List.mem_cons.mpr (Or.inr hmem))))
    | false =>
      rw [ih]
      constructor
      · rintro (rfl | rfl | ⟨j, hj, rfl, hp⟩ | hmem)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, rfl, hp⟩))
        · exact Or.inr (Or.inr (Or.inr hmem))
      · rintro (rfl | rfl | ⟨j, hj, rfl, hp⟩ | hmem)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, hp⟩))
          · rw [hu] at hp; cases hp
        · exact Or.inr (Or.inr (Or.inr hmem))

private lemma pairwise_buildUTP (k : ℕ) (acc : List ℕ)
    (hacc : acc.Pairwise (· < ·)) (hgt : ∀ x ∈ acc, 6 * (k + 1) + 1 < x) :
    (buildUTP k acc).Pairwise (· < ·) := by
  induction k generalizing acc with
  | zero =>
    simp only [buildUTP, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨by omega, fun x hx => by have := hgt x hx; omega⟩,
      fun x hx => by have := hgt x hx; omega, hacc⟩
  | succ k ih =>
    simp only [buildUTP]
    cases isUTP (6 * (k + 2) + 1) with
    | true =>
      apply ih _ (List.pairwise_cons.mpr ⟨hgt, hacc⟩)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hgt x hx; omega
    | false =>
      exact ih _ hacc (fun x hx => by have := hgt x hx; omega)

private def utps : List ℕ := buildUTP 59219 []

private lemma utps_pairwise : utps.Pairwise (· < ·) :=
  pairwise_buildUTP 59219 [] List.Pairwise.nil (by simp)

private lemma utp_cases {p : ℕ} (hp : OMA.S_oeis_a396527.IsUpperTwinPrime p) :
    p = 5 ∨ p = 7 ∨ (13 ≤ p ∧ p % 6 = 1) := by
  rcases hp with ⟨hp1, hp2⟩
  have h4 : 4 ≤ p := by have := hp2.two_le; omega
  have hm2 : p % 2 ≠ 0 := fun h => by
    have := hp1.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hm3 : p % 3 ≠ 0 := fun h => by
    have := hp1.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hmod with h1 | h5
  · by_cases h7 : p = 7
    · exact Or.inr (Or.inl h7)
    · exact Or.inr (Or.inr ⟨by omega, h1⟩)
  · have := hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by omega))
    exact Or.inl (by omega)

private lemma utps_mem_imp {p : ℕ} (hp : p ∈ utps) :
    OMA.S_oeis_a396527.IsUpperTwinPrime p := by
  rcases (mem_buildUTP 59219 [] p).mp hp with rfl | rfl | ⟨j, hj, rfl, hu⟩ | hnil
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact (isUTP_iff (by omega)).mp hu
  · cases hnil

private lemma mem_utps_of_le {p : ℕ} (hp : OMA.S_oeis_a396527.IsUpperTwinPrime p)
    (hle : p ≤ 355321) : p ∈ utps := by
  rw [utps, mem_buildUTP]
  rcases utp_cases hp with rfl | rfl | ⟨h13, hmod⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr (Or.inl ⟨p / 6 - 2, by omega, by omega, ?_⟩))
    exact (isUTP_iff (by omega)).mpr hp

private def countWays (m : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc =>
    match Nat.ble (2 * p + 1) m with
    | false => acc
    | true =>
      match isUTP (m - p) with
      | true => countWays m ps (acc + 1)
      | false => countWays m ps acc

private lemma countWays_eq (m : ℕ) : ∀ (l : List ℕ) (acc : ℕ), l.Pairwise (· < ·) →
    countWays m l acc =
      acc + (l.filter (fun p => Nat.ble (2 * p + 1) m && isUTP (m - p))).length
  | [], acc, _ => by simp [countWays]
  | p :: ps, acc, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hlt, hps⟩
    simp only [countWays]
    cases hb : Nat.ble (2 * p + 1) m with
    | false =>
      have hge : m ≤ 2 * p := by
        by_contra h
        have := Nat.ble_eq_true_of_le (show 2 * p + 1 ≤ m by omega)
        rw [this] at hb; cases hb
      have hnil : (p :: ps).filter (fun q => Nat.ble (2 * q + 1) m && isUTP (m - q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq htrue
        have hqge : m ≤ 2 * q := by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hge
          · have := hlt q hq; omega
        rw [Bool.and_eq_true] at htrue
        have := Nat.le_of_ble_eq_true htrue.1
        omega
      rw [hnil]; simp
    | true =>
      cases hu : isUTP (m - p) with
      | false =>
        rw [countWays_eq m ps acc hps]
        simp [List.filter_cons, hb, hu]
      | true =>
        rw [countWays_eq m ps (acc + 1) hps]
        simp [List.filter_cons, hb, hu]
        omega

private lemma countWays_eq_ways {m : ℕ} (hm : m ≤ 710642) :
    countWays m utps 0 = OMA.S_oeis_a396527.ways m := by
  let pred : ℕ → Bool := fun p => Nat.ble (2 * p + 1) m && isUTP (m - p)
  let L : List ℕ := utps.filter pred
  have hnodup : L.Nodup := (utps_pairwise.imp (fun h => ne_of_lt h)).filter pred
  have hinj : Function.Injective (fun p : ℕ => (p, m - p)) := fun _ _ h => (Prod.mk.inj h).1
  have hset : (fun p : ℕ => (p, m - p)) '' (L.toFinset : Set ℕ) =
      {pq : ℕ × ℕ | pq.1 < pq.2 ∧ OMA.S_oeis_a396527.IsUpperTwinPrime pq.1 ∧
        OMA.S_oeis_a396527.IsUpperTwinPrime pq.2 ∧ pq.1 + pq.2 = m} := by
    ext ⟨a, b⟩
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset, Set.mem_setOf_eq,
      L, pred, List.mem_filter, Bool.and_eq_true, Nat.ble_eq]
    constructor
    · rintro ⟨p, ⟨hp, h2p, hu⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨by omega, utps_mem_imp hp, (isUTP_iff (by omega)).mp hu, by omega⟩
    · rintro ⟨hab, ha, hb, hsum⟩
      refine ⟨a, ⟨mem_utps_of_le ha (by omega), by omega, ?_⟩, Prod.ext rfl (by omega)⟩
      exact (isUTP_iff (by omega)).mpr (by rwa [show m - a = b by omega])
  calc countWays m utps 0
      = L.length := by rw [countWays_eq m utps 0 utps_pairwise, Nat.zero_add]
    _ = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ = (L.toFinset : Set ℕ).ncard := (Set.ncard_coe_finset L.toFinset).symm
    _ = ((fun p : ℕ => (p, m - p)) '' (L.toFinset : Set ℕ)).ncard :=
          (Set.ncard_image_of_injective _ hinj).symm
    _ = OMA.S_oeis_a396527.ways m := by rw [hset]; rfl

private def ws : List ℕ :=
  [240242, 328022, 281822, 351782, 297992, 259352, 286862, 297572, 349232, 307232,
   380732, 336842, 270272, 338522, 333272, 274892, 385562, 303032, 284132, 322142,
   327182, 358022, 367292, 335582, 286442, 278462, 339152, 334952, 318782, 378422,
   348812, 346502, 379262, 300302, 423362, 339572, 344192, 459272, 351542, 398972,
   328442, 394592, 382202, 413492, 327602, 289172, 351122, 357632, 316472, 383462,
   487412, 434702, 434072, 454412, 371282, 406562, 443942, 519092, 378842, 376532,
   463892, 314162, 436802, 475232, 450872, 411842, 457382, 404252, 507992, 360362,
   371492, 485102, 501272, 401942, 503582, 423152, 390392, 483002, 458432, 475022,
   431972, 546002, 438902, 579812, 392702, 395012, 363092, 464312, 531962, 466622,
   493922, 529832, 498962, 585482, 502322, 417692, 477752, 605642, 488072, 644672,
   589472, 478172, 580892, 434282, 494762, 473552, 521642, 710642, 522062, 576242,
   540332, 543272, 468932, 447722, 565112, 602492, 644072, 531302, 542642, 471242,
   507782, 623282, 496652, 552092, 572462, 547472, 572882, 559022, 563642, 474812,
   529622, 591362, 576032, 494342, 527102, 642182, 556922, 574772, 565952, 635252,
   549782, 513242, 621392, 584222, 677252, 594092, 651002, 678302, 606062, 554192]

private def checkAll (u : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, m :: ms =>
    match Nat.ble m 710642 with
    | false => false
    | true =>
      match Nat.beq (countWays m u 0) n with
      | false => false
      | true => checkAll u (n + 1) ms

private lemma checkAll_sound (u : List ℕ) :
    ∀ (k : ℕ) (l : List ℕ), checkAll u k l = true →
      ∀ n, k ≤ n → n < k + l.length → ∃ m ≤ 710642, countWays m u 0 = n
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | k, m :: ms, h, n, h1, h2 => by
    simp only [checkAll] at h
    cases hb : Nat.ble m 710642 with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      cases heq : Nat.beq (countWays m u 0) k with
      | false => rw [heq] at h; cases h
      | true =>
        rw [heq] at h
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · exact ⟨m, Nat.le_of_ble_eq_true hb, Nat.eq_of_beq_eq_true heq⟩
        · exact checkAll_sound u (k + 1) ms h n (by omega) (by simp at h2; omega)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
private lemma ws_ok : checkAll utps 251 ws = true := by decide +kernel

end A396527R3

theorem OMA.solution : OMA.R_oeis_a396527_R1_H2_R1_H1_R1.H2 := by
  intro n hlo hhi _
  have hlen : A396527R3.ws.length = 150 := rfl
  obtain ⟨m, hm, hcw⟩ :=
    A396527R3.checkAll_sound A396527R3.utps 251 A396527R3.ws A396527R3.ws_ok n (by omega) (by omega)
  exact ⟨m, (A396527R3.countWays_eq_ways hm).symm.trans hcw⟩
