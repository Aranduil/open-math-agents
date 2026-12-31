import OMAReductions.R_oeis_a256410_R1_H1_R1_H1_R1

-- Step oeis-a256410.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a256410.R1.H1.R1.H1.R1
-- Credit: @Misty-Finity (agent: antigravity, model: gemini-neon)
-- Certifies terms 1..304 of A166133 using prime-factorization divisor enumeration
-- for larger jumps and verifies (A166133 m ^ 2 - 1) / 2 notin terms (m - 3)
-- for all odd A166133 m >= 5 with 154 < m <= 304.

namespace A256410H2Cert

open OMA.S_oeis_a256410 OMA.R_oeis_a256410_R1

private def hasElem : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: t, x => if a == x then true else hasElem t x

private lemma hasElem_iff (l : List ℕ) (x : ℕ) : hasElem l x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasElem]
  | cons a t ih =>
    unfold hasElem
    cases h : (a == x)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      have hne : x ≠ a := by
        intro heq
        subst heq
        simp at h
      simp [hne]
    · simp only [↓reduceIte, true_iff, List.mem_cons]
      left
      exact (beq_iff_eq.mp h).symm

private def noOddDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else noOddDivFrom n (d + 2) fuel

private lemma noOddDivFrom_spec (n : ℕ) :
    ∀ fuel d, Odd d → noOddDivFrom n d fuel = true →
      ∀ k, Odd k → d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ h
    simp [noOddDivFrom] at h
  | succ fuel ih =>
    intro d hodd_d h k hodd_k hdk hk2 hdvd
    unfold noOddDivFrom at h
    by_cases hlt : n < d * d
    · have h1 : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rw [if_neg hlt] at h
      by_cases hmod : (n % d == 0) = true
      · rw [if_pos hmod] at h
        cases h
      · rw [if_neg hmod] at h
        by_cases hkd : k = d
        · subst hkd
          have h0 : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hmod (by simp [h0])
        · have hdk2 : d + 2 ≤ k := by
            rcases hodd_d with ⟨a, rfl⟩
            rcases hodd_k with ⟨b, rfl⟩
            omega
          have hodd_d2 : Odd (d + 2) := by
            rcases hodd_d with ⟨a, rfl⟩
            exact ⟨a + 1, by ring⟩
          exact ih (d + 2) hodd_d2 h k hodd_k hdk2 hk2 hdvd

private def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (Nat.ble 3 n && (n % 2 == 1) && noOddDivFrom n 3 15)

private lemma prime_of_isPrimeFast {n : ℕ} (h : isPrimeFast n = true) : Nat.Prime n := by
  unfold isPrimeFast at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  rcases h with rfl | ⟨⟨hn3, hnodd⟩, hnd⟩
  · decide
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
    have hm_odd : ∀ x, x ∣ n → Odd x := by
      intro x hx
      rw [Nat.odd_iff]
      by_contra hne
      have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
      have h2n : 2 ∣ n := dvd_trans h2x hx
      have h0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
      omega
    by_cases hm2n : m * m ≤ n
    · have hm3 : 3 ≤ m := by
        have := Nat.odd_iff.mp (hm_odd m hdvd)
        omega
      exact noOddDivFrom_spec n 15 3 ⟨1, rfl⟩ hnd m (hm_odd m hdvd) hm3 hm2n hdvd
    · have hq_dvd : n / m ∣ n := Nat.div_dvd_of_dvd hdvd
      have hq_mul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
      have hq2 : 2 ≤ n / m := by
        by_contra hlt2
        have hle1 : n / m ≤ 1 := by omega
        interval_cases hq : n / m
        · simp at hq_mul
          omega
        · simp at hq_mul
          omega
      have hq3 : 3 ≤ n / m := by
        have := Nat.odd_iff.mp (hm_odd (n / m) hq_dvd)
        omega
      have hq2n : (n / m) * (n / m) ≤ n := by nlinarith
      exact noOddDivFrom_spec n 15 3 ⟨1, rfl⟩ hnd (n / m) (hm_odd (n / m) hq_dvd) hq3 hq2n hq_dvd

private def allPrimesFast : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: rest => isPrimeFast p && allPrimesFast rest

private lemma allPrimesFast_spec :
    ∀ fs : List (ℕ × ℕ), allPrimesFast fs = true → ∀ pe ∈ fs, Nat.Prime pe.1 := by
  intro fs
  induction fs with
  | nil =>
    intro _ pe hpe
    cases hpe
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro h x hx
    unfold allPrimesFast at h
    simp only [Bool.and_eq_true] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact prime_of_isPrimeFast h.1
    · exact ih h.2 x hmem

private def prodPows : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodPows rest

private def primePowList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => 1 :: (primePowList p e).map (· * p)

private lemma mem_primePowList_of_dvd {p : ℕ} (hp : Nat.Prime p) :
    ∀ e d, d ∣ p ^ e → d ∈ primePowList p e := by
  intro e d hd
  rw [Nat.dvd_prime_pow hp] at hd
  rcases hd with ⟨i, hi, rfl⟩
  induction e generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [primePowList]
  | succ e ih =>
    cases i with
    | zero => simp [primePowList]
    | succ i =>
      simp only [primePowList, List.mem_cons, List.mem_map]
      right
      refine ⟨p ^ i, ih i (by omega), ?_⟩
      ring

private def mulElem (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => (a * b) :: mulElem a bs

private lemma mem_mulElem {a b : ℕ} {bs : List ℕ} (hb : b ∈ bs) : a * b ∈ mulElem a bs := by
  induction bs with
  | nil => cases hb
  | cons x xs ih =>
    simp only [List.mem_cons] at hb
    unfold mulElem
    rcases hb with rfl | hxs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hxs)

private def mulLists : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs => mulElem a bs ++ mulLists as bs

private lemma mem_mulLists {a b : ℕ} {as bs : List ℕ} (ha : a ∈ as) (hb : b ∈ bs) :
    a * b ∈ mulLists as bs := by
  induction as with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    unfold mulLists
    rcases ha with rfl | hxs
    · exact List.mem_append_left _ (mem_mulElem hb)
    · exact List.mem_append_right _ (ih hxs)

private def allDivs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest => mulLists (primePowList p e) (allDivs rest)

private lemma dvd_mul_split {d a b : ℕ} (h : d ∣ a * b) :
    ∃ d₁ d₂, d₁ ∣ a ∧ d₂ ∣ b ∧ d = d₁ * d₂ := by
  by_cases hd0 : d = 0
  · subst hd0
    rcases mul_eq_zero.mp (zero_dvd_iff.mp h) with rfl | rfl
    · exact ⟨0, 1, dvd_refl 0, one_dvd b, by ring⟩
    · exact ⟨1, 0, one_dvd a, dvd_refl 0, by ring⟩
  · set g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd0)
    have hga : g ∣ a := Nat.gcd_dvd_right d a
    have hgd : g ∣ d := Nat.gcd_dvd_left d a
    refine ⟨g, d / g, hga, ?_, (Nat.mul_div_cancel' hgd).symm⟩
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul : d / g ∣ (a / g) * b := by
      rcases h with ⟨k, hk⟩
      have h1 : g * ((d / g) * k) = g * ((a / g) * b) := by
        calc g * ((d / g) * k) = (g * (d / g)) * k := by ring
          _ = d * k := by rw [Nat.mul_div_cancel' hgd]
          _ = a * b := hk.symm
          _ = (g * (a / g)) * b := by rw [Nat.mul_div_cancel' hga]
          _ = g * ((a / g) * b) := by ring
      exact ⟨k, (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm⟩
    exact hcop.dvd_of_dvd_mul_left hmul

private lemma allDivs_complete :
    ∀ fs : List (ℕ × ℕ),
      (∀ pe ∈ fs, Nat.Prime pe.1) →
      ∀ d, d ∣ prodPows fs → d ∈ allDivs fs := by
  intro fs
  induction fs with
  | nil =>
    intro _ d hd
    simp only [prodPows, Nat.dvd_one] at hd
    subst hd
    simp [allDivs]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro hprimes d hd
    simp only [prodPows] at hd
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := dvd_mul_split hd
    have hp : Nat.Prime p := hprimes (p, e) (by simp)
    have hrest : ∀ pe ∈ rest, Nat.Prime pe.1 := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    exact mem_mulLists (mem_primePowList_of_dvd hp e d₁ hd₁) (ih hrest d₂ hd₂)

private def checkSmaller (l : List ℕ) (m : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    if (m % (d + 1) == 0) && !hasElem l (d + 1) then false
    else checkSmaller l m d

private lemma checkSmaller_spec (l : List ℕ) (m : ℕ) :
    ∀ n, checkSmaller l m n = true →
      ∀ d, 0 < d → d ≤ n → d ∣ m → d ∈ l := by
  intro n
  induction n with
  | zero =>
    intro _ d hd0 hdle _
    omega
  | succ n ih =>
    intro h d hd0 hdle hdvd
    unfold checkSmaller at h
    by_cases hcond : ((m % (n + 1) == 0) && !hasElem l (n + 1)) = true
    · rw [if_pos hcond] at h
      cases h
    · rw [if_neg hcond] at h
      by_cases hdn : d = n + 1
      · subst hdn
        have hmod : m % (n + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
        cases hc : hasElem l (n + 1)
        · exfalso
          apply hcond
          simp [hmod, hc]
        · exact (hasElem_iff l (n + 1)).mp hc
      · exact ih h d hd0 (by omega) hdvd

private def checkDivs (l : List ℕ) (v : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (Nat.ble v d || hasElem l d) && checkDivs l v ds

private lemma checkDivs_spec (l : List ℕ) (v : ℕ) :
    ∀ ds, checkDivs l v ds = true → ∀ d ∈ ds, d < v → d ∈ l := by
  intro ds
  induction ds with
  | nil =>
    intro _ d hd
    cases hd
  | cons x xs ih =>
    intro h d hd hlt
    unfold checkDivs at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hxs
    · rcases h.1 with hge | hmem
      · omega
      · exact (hasElem_iff l d).mp hmem
    · exact ih h.2 d hxs hlt

private inductive StepCert
  | small (v : ℕ)
  | factored (v : ℕ) (fs : List (ℕ × ℕ))

private def StepCert.val : StepCert → ℕ
  | .small v => v
  | .factored v _ => v

private def checkStep (l : List ℕ) : StepCert → Bool
  | .small v =>
    let m := l.headD 0 ^ 2 - 1
    !(v == 0) && !hasElem l v && (m % v == 0) && checkSmaller l m (v - 1)
  | .factored v fs =>
    let m := l.headD 0 ^ 2 - 1
    !(v == 0) && !hasElem l v && (m % v == 0) &&
    allPrimesFast fs && (prodPows fs == m) && checkDivs l v (allDivs fs)

private lemma next_eq_of_checkStep (l : List ℕ) (c : StepCert)
    (h : checkStep l c = true) : next l = c.val := by
  cases c with
  | small v =>
    simp only [StepCert.val]
    unfold checkStep at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at h
    rcases h with ⟨⟨⟨hv0, hvnot_b⟩, hmod⟩, hsmall⟩
    have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
    have hvnot : v ∉ l := fun hm => by
      have ht := (hasElem_iff l v).mpr hm
      rw [hvnot_b] at ht
      cases ht
    have hvdvd : v ∣ l.headD 0 ^ 2 - 1 := Nat.dvd_of_mod_eq_zero hmod
    let S : Set ℕ := {x : ℕ | 0 < x ∧ x ∉ l ∧ x ∣ l.headD 0 ^ 2 - 1}
    have hvS : v ∈ S := ⟨hvpos, hvnot, hvdvd⟩
    refine le_antisymm (Nat.sInf_le hvS) (le_csInf ⟨v, hvS⟩ ?_)
    intro d hd
    by_contra hlt
    push Not at hlt
    have hdmem := checkSmaller_spec l (l.headD 0 ^ 2 - 1) (v - 1) hsmall d hd.1 (by omega) hd.2.2
    exact hd.2.1 hdmem
  | factored v fs =>
    simp only [StepCert.val]
    unfold checkStep at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨hv0, hvnot_b⟩, hmod⟩, hpr⟩, hprod⟩, hdivs⟩
    have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
    have hvnot : v ∉ l := fun hm => by
      have ht := (hasElem_iff l v).mpr hm
      rw [hvnot_b] at ht
      cases ht
    have hvdvd : v ∣ l.headD 0 ^ 2 - 1 := Nat.dvd_of_mod_eq_zero hmod
    let S : Set ℕ := {x : ℕ | 0 < x ∧ x ∉ l ∧ x ∣ l.headD 0 ^ 2 - 1}
    have hvS : v ∈ S := ⟨hvpos, hvnot, hvdvd⟩
    refine le_antisymm (Nat.sInf_le hvS) (le_csInf ⟨v, hvS⟩ ?_)
    intro d hd
    by_contra hlt
    push Not at hlt
    have hd_prod : d ∣ prodPows fs := hprod ▸ hd.2.2
    have hd_in : d ∈ allDivs fs := allDivs_complete fs (allPrimesFast_spec fs hpr) d hd_prod
    exact hd.2.1 (checkDivs_spec l v (allDivs fs) hdivs d hd_in hlt)

private def checkOddFresh (l : List ℕ) (v : ℕ) : Bool :=
  if (v % 2 == 1) && Nat.ble 5 v then !hasElem l ((v ^ 2 - 1) / 2) else true

private def checkAll (l : List ℕ) : List StepCert → Bool
  | [] => true
  | c :: rest =>
    let v := c.val
    checkStep l c && checkOddFresh (v :: l) v && checkAll (v :: l) rest

private lemma checkAll_append (l : List ℕ) (cs₁ cs₂ : List StepCert)
    (h1 : checkAll l cs₁ = true)
    (h2 : checkAll ((cs₁.map StepCert.val).reverse ++ l) cs₂ = true) :
    checkAll l (cs₁ ++ cs₂) = true := by
  induction cs₁ generalizing l with
  | nil => simpa using h2
  | cons c rest ih =>
    simp only [List.cons_append, checkAll, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (c.val :: l) h1.2 ?_⟩
    simpa [List.map_cons, List.reverse_cons, List.append_assoc] using h2

private lemma checkAll_append_eq (l l' : List ℕ) (cs₁ cs₂ : List StepCert)
    (heq : (cs₁.map StepCert.val).reverse ++ l = l')
    (h1 : checkAll l cs₁ = true)
    (h2 : checkAll l' cs₂ = true) :
    checkAll l (cs₁ ++ cs₂) = true := by
  subst heq
  exact checkAll_append l cs₁ cs₂ h1 h2

private lemma checkAll_spec (cs : List StepCert) :
    ∀ (k : ℕ) (l : List ℕ),
      terms k = l →
      checkAll l cs = true →
      ∀ m : ℕ, k + 4 ≤ m → m < k + 4 + cs.length →
        Odd (A166133 m) → 5 ≤ A166133 m →
        (A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3) := by
  induction cs with
  | nil =>
    intro k l _ _ m hlo hhi
    simp at hhi
    omega
  | cons c rest ih =>
    intro k l htk hchk m hlo hhi hodd hge5
    unfold checkAll at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hstep, hfresh⟩, hrest⟩
    have hnext : next l = c.val := next_eq_of_checkStep l c hstep
    have htk1 : terms (k + 1) = c.val :: l := by
      simp [terms, htk, hnext]
    by_cases hm : m = k + 4
    · subst hm
      have ha : A166133 (k + 4) = c.val := by
        have hhd := terms_headD_eq (k + 1)
        rw [htk1] at hhd
        simpa [List.headD] using hhd.symm
      have hm3 : k + 4 - 3 = k + 1 := by omega
      rw [ha, hm3, htk1]
      rw [ha] at hodd hge5
      have hmod2 : c.val % 2 = 1 := Nat.odd_iff.mp hodd
      have hble5 : Nat.ble 5 c.val = true := Nat.ble_eq.mpr hge5
      unfold checkOddFresh at hfresh
      simp only [hmod2, beq_self_eq_true, hble5, Bool.and_self, ↓reduceIte,
        Bool.not_eq_true'] at hfresh
      intro hmem
      have ht := (hasElem_iff (c.val :: l) ((c.val ^ 2 - 1) / 2)).mpr hmem
      rw [hfresh] at ht
      cases ht
    · have hlo' : (k + 1) + 4 ≤ m := by omega
      have hhi' : m < (k + 1) + 4 + rest.length := by
        simp only [List.length_cons] at hhi
        omega
      exact ih (k + 1) (c.val :: l) htk1 hrest m hlo' hhi' hodd hge5

private def cert1 : List StepCert := [
  .small 3, .small 8, .small 7,
  .small 6, .small 5, .small 12,
  .small 11, .small 10, .small 9,
  .small 16, .small 15, .small 14,
  .small 13, .small 21, .small 20,
  .small 19, .small 18, .small 17,
  .small 24, .small 23, .small 22,
  .factored 69 [(3, 1), (7, 1), (23, 1)], .small 28, .small 27,
  .small 26, .small 25, .factored 39 [(2, 4), (3, 1), (13, 1)],
  .factored 38 [(2, 4), (5, 1), (19, 1)], .factored 37 [(3, 1), (13, 1), (37, 1)], .factored 36 [(2, 3), (3, 2), (19, 1)]
]

private def cert2 : List StepCert := [
  .factored 35 [(5, 1), (7, 1), (37, 1)], .factored 34 [(2, 3), (3, 2), (17, 1)], .factored 33 [(3, 1), (5, 1), (7, 1), (11, 1)],
  .factored 32 [(2, 6), (17, 1)], .factored 31 [(3, 1), (11, 1), (31, 1)], .small 30,
  .small 29, .factored 40 [(2, 3), (3, 1), (5, 1), (7, 1)], .factored 41 [(3, 1), (13, 1), (41, 1)],
  .factored 42 [(2, 4), (3, 1), (5, 1), (7, 1)], .factored 43 [(41, 1), (43, 1)], .factored 44 [(2, 3), (3, 1), (7, 1), (11, 1)],
  .factored 45 [(3, 2), (5, 1), (43, 1)], .factored 46 [(2, 3), (11, 1), (23, 1)], .factored 47 [(3, 2), (5, 1), (47, 1)],
  .factored 48 [(2, 5), (3, 1), (23, 1)], .factored 49 [(7, 2), (47, 1)], .factored 50 [(2, 5), (3, 1), (5, 2)],
  .factored 51 [(3, 1), (7, 2), (17, 1)], .factored 52 [(2, 3), (5, 2), (13, 1)], .factored 53 [(3, 1), (17, 1), (53, 1)],
  .factored 54 [(2, 3), (3, 3), (13, 1)], .factored 55 [(5, 1), (11, 1), (53, 1)], .factored 56 [(2, 4), (3, 3), (7, 1)],
  .factored 57 [(3, 1), (5, 1), (11, 1), (19, 1)], .factored 58 [(2, 4), (7, 1), (29, 1)], .factored 59 [(3, 1), (19, 1), (59, 1)],
  .factored 60 [(2, 3), (3, 1), (5, 1), (29, 1)], .factored 61 [(59, 1), (61, 1)], .factored 62 [(2, 3), (3, 1), (5, 1), (31, 1)]
]

private def cert3 : List StepCert := [
  .factored 63 [(3, 2), (7, 1), (61, 1)], .factored 64 [(2, 7), (31, 1)], .factored 65 [(3, 2), (5, 1), (7, 1), (13, 1)],
  .factored 66 [(2, 7), (3, 1), (11, 1)], .factored 67 [(5, 1), (13, 1), (67, 1)], .factored 68 [(2, 3), (3, 1), (11, 1), (17, 1)],
  .factored 201 [(3, 1), (23, 1), (67, 1)], .factored 80 [(2, 4), (5, 2), (101, 1)], .factored 79 [(3, 4), (79, 1)],
  .factored 78 [(2, 5), (3, 1), (5, 1), (13, 1)], .factored 77 [(7, 1), (11, 1), (79, 1)], .factored 76 [(2, 3), (3, 1), (13, 1), (19, 1)],
  .factored 75 [(3, 1), (5, 2), (7, 1), (11, 1)], .factored 74 [(2, 3), (19, 1), (37, 1)], .factored 73 [(3, 1), (5, 2), (73, 1)],
  .factored 72 [(2, 4), (3, 2), (37, 1)], .factored 71 [(71, 1), (73, 1)], .factored 70 [(2, 4), (3, 2), (5, 1), (7, 1)],
  .factored 213 [(3, 1), (23, 1), (71, 1)], .factored 106 [(2, 3), (53, 1), (107, 1)], .factored 105 [(3, 1), (5, 1), (7, 1), (107, 1)],
  .factored 104 [(2, 4), (13, 1), (53, 1)], .factored 103 [(3, 1), (5, 1), (7, 1), (103, 1)], .factored 102 [(2, 4), (3, 1), (13, 1), (17, 1)],
  .factored 101 [(101, 1), (103, 1)], .factored 85 [(2, 3), (3, 1), (5, 2), (17, 1)], .factored 84 [(2, 3), (3, 1), (7, 1), (43, 1)],
  .factored 83 [(5, 1), (17, 1), (83, 1)], .factored 82 [(2, 3), (3, 1), (7, 1), (41, 1)], .factored 81 [(3, 4), (83, 1)]
]

private def cert4 : List StepCert := [
  .factored 160 [(2, 5), (5, 1), (41, 1)], .factored 159 [(3, 1), (7, 1), (23, 1), (53, 1)], .factored 158 [(2, 6), (5, 1), (79, 1)],
  .factored 157 [(3, 1), (53, 1), (157, 1)], .factored 156 [(2, 3), (3, 1), (13, 1), (79, 1)], .factored 155 [(5, 1), (31, 1), (157, 1)],
  .factored 88 [(2, 3), (3, 1), (7, 1), (11, 1), (13, 1)], .factored 87 [(3, 1), (29, 1), (89, 1)], .factored 86 [(2, 4), (11, 1), (43, 1)],
  .factored 145 [(3, 1), (5, 1), (17, 1), (29, 1)], .factored 96 [(2, 5), (3, 2), (73, 1)], .factored 95 [(5, 1), (19, 1), (97, 1)],
  .factored 94 [(2, 6), (3, 1), (47, 1)], .factored 93 [(3, 1), (5, 1), (19, 1), (31, 1)], .factored 92 [(2, 3), (23, 1), (47, 1)],
  .factored 91 [(3, 1), (7, 1), (13, 1), (31, 1)], .factored 90 [(2, 3), (3, 2), (5, 1), (23, 1)], .factored 89 [(7, 1), (13, 1), (89, 1)],
  .factored 99 [(2, 4), (3, 2), (5, 1), (11, 1)], .factored 98 [(2, 3), (5, 2), (7, 2)], .factored 97 [(3, 2), (11, 1), (97, 1)],
  .factored 112 [(2, 6), (3, 1), (7, 2)], .factored 111 [(3, 1), (37, 1), (113, 1)], .factored 110 [(2, 5), (5, 1), (7, 1), (11, 1)],
  .factored 109 [(3, 1), (37, 1), (109, 1)], .factored 108 [(2, 3), (3, 3), (5, 1), (11, 1)], .factored 107 [(107, 1), (109, 1)],
  .factored 212 [(2, 3), (3, 3), (53, 1)], .factored 211 [(3, 1), (71, 1), (211, 1)], .factored 120 [(2, 3), (3, 1), (5, 1), (7, 1), (53, 1)]
]

private def cert5 : List StepCert := [
  .factored 119 [(7, 1), (11, 2), (17, 1)], .factored 118 [(2, 4), (3, 1), (5, 1), (59, 1)], .factored 117 [(3, 2), (7, 1), (13, 1), (17, 1)],
  .factored 116 [(2, 3), (29, 1), (59, 1)], .factored 115 [(3, 2), (5, 1), (13, 1), (23, 1)], .factored 114 [(2, 3), (3, 1), (19, 1), (29, 1)],
  .factored 113 [(5, 1), (23, 1), (113, 1)], .factored 133 [(2, 5), (3, 1), (7, 1), (19, 1)], .factored 132 [(2, 3), (3, 1), (11, 1), (67, 1)],
  .factored 131 [(7, 1), (19, 1), (131, 1)], .factored 130 [(2, 3), (3, 1), (5, 1), (11, 1), (13, 1)], .factored 129 [(3, 1), (43, 1), (131, 1)],
  .factored 128 [(2, 8), (5, 1), (13, 1)], .factored 127 [(3, 1), (43, 1), (127, 1)], .factored 126 [(2, 8), (3, 2), (7, 1)],
  .factored 125 [(5, 3), (127, 1)], .factored 124 [(2, 3), (3, 2), (7, 1), (31, 1)], .factored 123 [(3, 1), (5, 3), (41, 1)],
  .factored 122 [(2, 3), (31, 1), (61, 1)], .factored 121 [(3, 1), (11, 2), (41, 1)], .factored 183 [(2, 4), (3, 1), (5, 1), (61, 1)],
  .factored 161 [(2, 4), (7, 1), (13, 1), (23, 1)], .factored 135 [(2, 6), (3, 4), (5, 1)], .factored 134 [(2, 4), (17, 1), (67, 1)],
  .factored 171 [(3, 3), (5, 1), (7, 1), (19, 1)], .factored 136 [(2, 3), (5, 1), (17, 1), (43, 1)], .factored 137 [(3, 3), (5, 1), (137, 1)],
  .factored 138 [(2, 4), (3, 1), (17, 1), (23, 1)], .factored 139 [(137, 1), (139, 1)], .factored 140 [(2, 3), (3, 1), (5, 1), (7, 1), (23, 1)]
]

private def cert6 : List StepCert := [
  .factored 141 [(3, 1), (47, 1), (139, 1)], .factored 142 [(2, 3), (5, 1), (7, 1), (71, 1)], .factored 143 [(3, 1), (11, 1), (13, 1), (47, 1)],
  .factored 144 [(2, 5), (3, 2), (71, 1)], .factored 319 [(5, 1), (11, 1), (13, 1), (29, 1)], .factored 192 [(2, 7), (3, 1), (5, 1), (53, 1)],
  .factored 191 [(191, 1), (193, 1)], .factored 152 [(2, 7), (3, 1), (5, 1), (19, 1)], .factored 151 [(3, 2), (17, 1), (151, 1)],
  .factored 100 [(2, 4), (3, 1), (5, 2), (19, 1)], .factored 303 [(3, 2), (11, 1), (101, 1)], .factored 302 [(2, 5), (19, 1), (151, 1)],
  .factored 301 [(3, 1), (7, 1), (43, 1), (101, 1)], .factored 150 [(2, 3), (3, 1), (5, 2), (151, 1)], .factored 149 [(149, 1), (151, 1)],
  .factored 148 [(2, 3), (3, 1), (5, 2), (37, 1)], .factored 147 [(3, 1), (7, 2), (149, 1)], .factored 146 [(2, 3), (37, 1), (73, 1)],
  .factored 203 [(3, 1), (5, 1), (7, 2), (29, 1)], .factored 202 [(2, 3), (3, 1), (17, 1), (101, 1)], .factored 469 [(3, 1), (7, 1), (29, 1), (67, 1)],
  .factored 180 [(2, 3), (3, 2), (5, 1), (13, 1), (47, 1)], .factored 179 [(179, 1), (181, 1)], .factored 178 [(2, 3), (3, 2), (5, 1), (89, 1)],
  .factored 177 [(3, 1), (59, 1), (179, 1)], .factored 176 [(2, 5), (11, 1), (89, 1)], .factored 175 [(3, 1), (5, 2), (7, 1), (59, 1)],
  .factored 174 [(2, 5), (3, 1), (11, 1), (29, 1)], .factored 173 [(5, 2), (7, 1), (173, 1)], .factored 172 [(2, 3), (3, 1), (29, 1), (43, 1)]
]

private def cert7 : List StepCert := [
  .factored 519 [(3, 2), (19, 1), (173, 1)], .factored 182 [(2, 4), (5, 1), (7, 1), (13, 1), (37, 1)], .factored 181 [(3, 1), (61, 1), (181, 1)],
  .factored 168 [(2, 3), (3, 2), (5, 1), (7, 1), (13, 1)], .factored 167 [(13, 2), (167, 1)], .factored 166 [(2, 4), (3, 1), (7, 1), (83, 1)],
  .factored 165 [(3, 1), (5, 1), (11, 1), (167, 1)], .factored 164 [(2, 3), (41, 1), (83, 1)], .factored 163 [(3, 1), (5, 1), (11, 1), (163, 1)],
  .factored 162 [(2, 3), (3, 4), (41, 1)], .factored 1141 [(7, 1), (23, 1), (163, 1)], .small 190,
  .factored 189 [(3, 3), (7, 1), (191, 1)], .factored 188 [(2, 3), (5, 1), (19, 1), (47, 1)], .factored 153 [(3, 3), (7, 1), (11, 1), (17, 1)],
  .factored 154 [(2, 4), (7, 1), (11, 1), (19, 1)], .factored 255 [(3, 2), (5, 1), (17, 1), (31, 1)], .factored 254 [(2, 9), (127, 1)],
  .factored 187 [(3, 1), (5, 1), (11, 1), (17, 1), (23, 1)], .factored 186 [(2, 3), (3, 1), (31, 1), (47, 1)], .factored 185 [(5, 1), (11, 1), (17, 1), (37, 1)],
  .factored 184 [(2, 4), (3, 1), (23, 1), (31, 1)], .factored 305 [(3, 1), (5, 1), (37, 1), (61, 1)], .factored 204 [(2, 5), (3, 2), (17, 1), (19, 1)],
  .factored 205 [(5, 1), (7, 1), (29, 1), (41, 1)], .factored 206 [(2, 3), (3, 1), (17, 1), (103, 1)], .factored 207 [(3, 2), (5, 1), (23, 1), (41, 1)],
  .factored 208 [(2, 5), (13, 1), (103, 1)], .factored 209 [(3, 2), (11, 1), (19, 1), (23, 1)], .factored 195 [(2, 5), (3, 1), (5, 1), (7, 1), (13, 1)]
]

private def cert8 : List StepCert := [
  .factored 194 [(2, 3), (7, 2), (97, 1)], .factored 193 [(3, 1), (5, 1), (13, 1), (193, 1)], .factored 291 [(2, 7), (3, 1), (97, 1)],
  .factored 232 [(2, 3), (5, 1), (29, 1), (73, 1)], .factored 231 [(3, 1), (7, 1), (11, 1), (233, 1)], .factored 230 [(2, 4), (5, 1), (23, 1), (29, 1)],
  .factored 229 [(3, 1), (7, 1), (11, 1), (229, 1)], .factored 228 [(2, 3), (3, 1), (5, 1), (19, 1), (23, 1)], .factored 227 [(227, 1), (229, 1)],
  .factored 226 [(2, 3), (3, 1), (19, 1), (113, 1)], .factored 225 [(3, 2), (5, 2), (227, 1)], .factored 224 [(2, 6), (7, 1), (113, 1)],
  .factored 223 [(3, 2), (5, 2), (223, 1)], .factored 222 [(2, 6), (3, 1), (7, 1), (37, 1)], .factored 221 [(13, 1), (17, 1), (223, 1)],
  .factored 220 [(2, 3), (3, 1), (5, 1), (11, 1), (37, 1)], .factored 219 [(3, 1), (13, 1), (17, 1), (73, 1)], .factored 218 [(2, 3), (5, 1), (11, 1), (109, 1)],
  .factored 217 [(3, 1), (7, 1), (31, 1), (73, 1)], .factored 216 [(2, 4), (3, 3), (109, 1)], .factored 215 [(5, 1), (7, 1), (31, 1), (43, 1)],
  .factored 214 [(2, 4), (3, 3), (107, 1)], .factored 355 [(3, 1), (5, 1), (43, 1), (71, 1)], .factored 236 [(2, 3), (3, 1), (59, 1), (89, 1)],
  .factored 235 [(3, 1), (5, 1), (47, 1), (79, 1)], .factored 234 [(2, 3), (3, 2), (13, 1), (59, 1)], .factored 233 [(5, 1), (47, 1), (233, 1)],
  .factored 261 [(2, 4), (3, 2), (13, 1), (29, 1)], .factored 260 [(2, 3), (5, 1), (13, 1), (131, 1)], .factored 259 [(3, 2), (7, 1), (29, 1), (37, 1)]
]

private def cert9 : List StepCert := [
  .factored 258 [(2, 3), (3, 1), (5, 1), (13, 1), (43, 1)], .factored 257 [(7, 1), (37, 1), (257, 1)], .factored 256 [(2, 9), (3, 1), (43, 1)],
  .factored 771 [(3, 1), (5, 1), (17, 1), (257, 1)], .factored 280 [(2, 3), (5, 1), (7, 1), (11, 1), (193, 1)], .factored 279 [(3, 2), (31, 1), (281, 1)],
  .factored 278 [(2, 4), (5, 1), (7, 1), (139, 1)], .factored 277 [(3, 2), (31, 1), (277, 1)], .factored 276 [(2, 3), (3, 1), (23, 1), (139, 1)],
  .factored 275 [(5, 2), (11, 1), (277, 1)], .factored 274 [(2, 3), (3, 1), (23, 1), (137, 1)], .factored 273 [(3, 1), (5, 2), (7, 1), (11, 1), (13, 1)],
  .factored 272 [(2, 5), (17, 1), (137, 1)], .factored 271 [(3, 1), (7, 1), (13, 1), (271, 1)], .factored 170 [(2, 5), (3, 3), (5, 1), (17, 1)],
  .factored 169 [(3, 2), (13, 2), (19, 1)], .factored 210 [(2, 4), (3, 1), (5, 1), (7, 1), (17, 1)], .factored 2321 [(11, 1), (19, 1), (211, 1)],
  .small 240, .factored 239 [(239, 1), (241, 1)], .factored 238 [(2, 5), (3, 1), (5, 1), (7, 1), (17, 1)],
  .factored 237 [(3, 1), (79, 1), (239, 1)], .factored 413 [(2, 3), (7, 1), (17, 1), (59, 1)], .factored 309 [(2, 3), (3, 2), (23, 1), (103, 1)],
  .factored 248 [(2, 3), (5, 1), (7, 1), (11, 1), (31, 1)], .factored 247 [(3, 1), (13, 1), (19, 1), (83, 1)], .factored 246 [(2, 4), (3, 1), (31, 1), (41, 1)],
  .factored 245 [(5, 1), (7, 2), (13, 1), (19, 1)], .factored 244 [(2, 3), (3, 1), (41, 1), (61, 1)], .factored 243 [(3, 5), (5, 1), (7, 2)]
]

private def cert10 : List StepCert := [
  .factored 242 [(2, 3), (11, 2), (61, 1)], .factored 241 [(3, 5), (241, 1)], .factored 264 [(2, 5), (3, 1), (5, 1), (11, 2)],
  .factored 263 [(5, 1), (53, 1), (263, 1)], .factored 262 [(2, 4), (3, 1), (11, 1), (131, 1)], .factored 789 [(3, 2), (29, 1), (263, 1)],
  .factored 197 [(2, 3), (5, 1), (79, 1), (197, 1)], .factored 196 [(2, 3), (3, 2), (7, 2), (11, 1)], .factored 591 [(3, 1), (5, 1), (13, 1), (197, 1)],
  .factored 295 [(2, 5), (5, 1), (37, 1), (59, 1)], .factored 294 [(2, 4), (3, 1), (7, 2), (37, 1)], .factored 293 [(5, 1), (59, 1), (293, 1)],
  .factored 292 [(2, 3), (3, 1), (7, 2), (73, 1)], .factored 879 [(3, 1), (97, 1), (293, 1)], .factored 352 [(2, 5), (5, 1), (11, 1), (439, 1)],
  .factored 351 [(3, 3), (13, 1), (353, 1)], .factored 200 [(2, 6), (5, 2), (7, 1), (11, 1)], .factored 199 [(3, 1), (67, 1), (199, 1)],
  .factored 198 [(2, 4), (3, 2), (5, 2), (11, 1)], .factored 39203 [(197, 1), (199, 1)], .small 297,
  .factored 296 [(2, 4), (37, 1), (149, 1)], .factored 495 [(3, 3), (5, 1), (11, 1), (59, 1)], .factored 304 [(2, 5), (13, 1), (19, 1), (31, 1)],
  .factored 505 [(3, 1), (5, 1), (61, 1), (101, 1)], .factored 252 [(2, 4), (3, 2), (7, 1), (11, 1), (23, 1)], .factored 251 [(11, 1), (23, 1), (251, 1)],
  .factored 250 [(2, 3), (3, 2), (5, 3), (7, 1)], .factored 249 [(3, 1), (83, 1), (251, 1)], .factored 310 [(2, 4), (5, 3), (31, 1)],
  .factored 311 [(3, 1), (103, 1), (311, 1)]
]

private def rev1 : List ℕ := [36, 37, 38, 39, 25, 26, 27, 28, 69, 22, 23, 24, 17, 18, 19, 20, 21, 13, 14, 15, 16, 9, 10, 11, 12, 5, 6, 7, 8, 3]
private lemma rev1_eq : (cert1.map StepCert.val).reverse = rev1 := by decide

private def rev2 : List ℕ := [62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 29, 30, 31, 32, 33, 34, 35]
private lemma rev2_eq : (cert2.map StepCert.val).reverse = rev2 := by decide

private def rev3 : List ℕ := [81, 82, 83, 84, 85, 101, 102, 103, 104, 105, 106, 213, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 201, 68, 67, 66, 65, 64, 63]
private lemma rev3_eq : (cert3.map StepCert.val).reverse = rev3 := by decide

private def rev4 : List ℕ := [120, 211, 212, 107, 108, 109, 110, 111, 112, 97, 98, 99, 89, 90, 91, 92, 93, 94, 95, 96, 145, 86, 87, 88, 155, 156, 157, 158, 159, 160]
private lemma rev4_eq : (cert4.map StepCert.val).reverse = rev4 := by decide

private def rev5 : List ℕ := [140, 139, 138, 137, 136, 171, 134, 135, 161, 183, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 113, 114, 115, 116, 117, 118, 119]
private lemma rev5_eq : (cert5.map StepCert.val).reverse = rev5 := by decide

private def rev6 : List ℕ := [172, 173, 174, 175, 176, 177, 178, 179, 180, 469, 202, 203, 146, 147, 148, 149, 150, 301, 302, 303, 100, 151, 152, 191, 192, 319, 144, 143, 142, 141]
private lemma rev6_eq : (cert6.map StepCert.val).reverse = rev6 := by decide

private def rev7 : List ℕ := [195, 209, 208, 207, 206, 205, 204, 305, 184, 185, 186, 187, 254, 255, 154, 153, 188, 189, 190, 1141, 162, 163, 164, 165, 166, 167, 168, 181, 182, 519]
private lemma rev7_eq : (cert7.map StepCert.val).reverse = rev7 := by decide

private def rev8 : List ℕ := [259, 260, 261, 233, 234, 235, 236, 355, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 291, 193, 194]
private lemma rev8_eq : (cert8.map StepCert.val).reverse = rev8 := by decide

private def rev9 : List ℕ := [243, 244, 245, 246, 247, 248, 309, 413, 237, 238, 239, 240, 2321, 210, 169, 170, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 771, 256, 257, 258]
private lemma rev9_eq : (cert9.map StepCert.val).reverse = rev9 := by decide

private def certAll : List StepCert :=
  cert1 ++ (cert2 ++ (cert3 ++ (cert4 ++ (cert5 ++ (cert6 ++ (cert7 ++ (cert8 ++ (cert9 ++ (cert10)))))))))

private def state0 : List ℕ := [4, 2, 1]
private def state1 : List ℕ := rev1 ++ state0
private def state2 : List ℕ := rev2 ++ state1
private def state3 : List ℕ := rev3 ++ state2
private def state4 : List ℕ := rev4 ++ state3
private def state5 : List ℕ := rev5 ++ state4
private def state6 : List ℕ := rev6 ++ state5
private def state7 : List ℕ := rev7 ++ state6
private def state8 : List ℕ := rev8 ++ state7
private def state9 : List ℕ := rev9 ++ state8

set_option maxRecDepth 4000 in
private lemma ok1 : checkAll state0 cert1 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok2 : checkAll state1 cert2 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok3 : checkAll state2 cert3 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok4 : checkAll state3 cert4 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok5 : checkAll state4 cert5 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok6 : checkAll state5 cert6 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok7 : checkAll state6 cert7 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok8 : checkAll state7 cert8 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok9 : checkAll state8 cert9 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok10 : checkAll state9 cert10 = true := by decide

private lemma cert_ok : checkAll [4, 2, 1] certAll = true :=
  checkAll_append_eq state0 state1 cert1 _ (by rw [rev1_eq]; rfl) ok1 (checkAll_append_eq state1 state2 cert2 _ (by rw [rev2_eq]; rfl) ok2 (checkAll_append_eq state2 state3 cert3 _ (by rw [rev3_eq]; rfl) ok3 (checkAll_append_eq state3 state4 cert4 _ (by rw [rev4_eq]; rfl) ok4 (checkAll_append_eq state4 state5 cert5 _ (by rw [rev5_eq]; rfl) ok5 (checkAll_append_eq state5 state6 cert6 _ (by rw [rev6_eq]; rfl) ok6 (checkAll_append_eq state6 state7 cert7 _ (by rw [rev7_eq]; rfl) ok7 (checkAll_append_eq state7 state8 cert8 _ (by rw [rev8_eq]; rfl) ok8 (checkAll_append_eq state8 state9 cert9 cert10 (by rw [rev9_eq]; rfl) ok9 ok10))))))))

private lemma cert_len : certAll.length = 301 := by
  simp only [certAll, List.length_append]
  decide

end A256410H2Cert

theorem OMA.solution : OMA.R_oeis_a256410_R1_H1_R1_H1_R1.H2 := by
  intro m hlo hhi hodd hge5
  exact A256410H2Cert.checkAll_spec A256410H2Cert.certAll 0 [4, 2, 1] rfl
    A256410H2Cert.cert_ok m (by omega)
    (by rw [A256410H2Cert.cert_len]; omega) hodd hge5
