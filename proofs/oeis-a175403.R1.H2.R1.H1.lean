import OMAReductions.R_oeis_a175403_R1_H2_R1

/-!
# Proof of oeis-a175403.R1.H2.R1.H1

We verify that `0 ∈ Nat.digits 10 (3 ^ e)` for every `69 ≤ e < 131072`:
- For `69 ≤ e < 256`, we certify explicit zero-digit indices `i` satisfying
  `7 * i ≤ 3 * e` (hence `10 ^ i ≤ 3 ^ e` since `10 ^ 3 ≤ 3 ^ 7`) via modular
  exponentiation `3 ^ e mod 10 ^ (i + 1)`.
- For `256 ≤ e < 131072`, we track `3 ^ e mod 10 ^ 63` in 128 chunks of size
  up to 1024, checking the last 63 decimal digits in 7 blocks of 9 digits and
  verifying the 174 exponents with no zero in the last 63 digits by explicit
  modular-exponentiation witnesses `(e, i)` with `3 * i ≤ e`.
-/

namespace OeisA175403H1

open OMA.R_oeis_a175403_R1_H2_R1

private def M63 : ℕ := 10 ^ 63
private def M63_2 : ℕ := 2 * M63
private def B9 : ℕ := 10 ^ 9

private lemma place73 {i e : ℕ} (h : 7 * i ≤ 3 * e) : 10 ^ i ≤ 3 ^ e := by
  have h1 : (10 ^ i) ^ 3 ≤ (3 ^ e) ^ 3 := by
    calc (10 ^ i) ^ 3 = (10 ^ 3) ^ i := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (3 ^ 7) ^ i := Nat.pow_le_pow_left (by decide : 10 ^ 3 ≤ 3 ^ 7) i
      _ = 3 ^ (7 * i) := by rw [← pow_mul]
      _ ≤ 3 ^ (3 * e) := Nat.pow_le_pow_right (by decide : 0 < 3) h
      _ = (3 ^ e) ^ 3 := by rw [mul_comm, pow_mul]
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp h1

private lemma div_pow_mod10_of_mod_pow {x k i : ℕ} (hi : i < k) :
    ((x % 10 ^ k) / 10 ^ i) % 10 = (x / 10 ^ i) % 10 := by
  have hdvd : 10 ^ i * 10 ∣ 10 ^ k := by
    rw [← pow_succ]
    exact pow_dvd_pow 10 hi
  have hmod : (x % 10 ^ k) % (10 ^ i * 10) = x % (10 ^ i * 10) :=
    Nat.mod_mod_of_dvd x hdvd
  rw [← Nat.mod_mul_right_div_self, hmod, Nat.mod_mul_right_div_self]

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' :=
        match Nat.beq (e % 2) 1 with
        | true => (acc * b) % m
        | false => acc
      powModAux m fuel ((b * b) % m) (e / 2) acc'

private lemma powModAux_spec (fuel : ℕ) :
    ∀ (m b e acc : ℕ), 0 < m → acc < m → e < 2 ^ fuel →
      powModAux m fuel b e acc = (acc * b ^ e) % m := by
  induction fuel with
  | zero =>
    intro m b e acc _ hacc he
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [powModAux, Nat.mod_eq_of_lt hacc]
  | succ fuel ih =>
    intro m b e acc hm hacc he
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · have hbeq0 : Nat.beq e 0 = false := by
        cases h : Nat.beq e 0
        · rfl
        · exact False.elim (he0 (Nat.eq_of_beq_eq_true h))
      simp only [hbeq0]
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      by_cases hodd : e % 2 = 1
      · have hbeq1 : Nat.beq (e % 2) 1 = true := by rw [hodd]; rfl
        simp only [hbeq1]
        have hacc' : (acc * b) % m < m := Nat.mod_lt _ hm
        rw [ih m ((b * b) % m) (e / 2) ((acc * b) % m) hm hacc' hdiv_lt]
        have hpow_mod : ((b * b) % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m :=
          (Nat.pow_mod (b * b) (e / 2) m).symm
        rw [Nat.mul_mod, Nat.mod_mod, hpow_mod, ← Nat.mul_mod]
        congr 1
        have heq : e = 2 * (e / 2) + 1 := by omega
        calc (acc * b) * (b * b) ^ (e / 2)
            = acc * (b * (b ^ 2) ^ (e / 2)) := by rw [sq]; ring
          _ = acc * b ^ (2 * (e / 2) + 1) := by rw [← pow_mul, pow_succ']
          _ = acc * b ^ e := by rw [← heq]
      · have heven : e % 2 = 0 := by omega
        have hbeq1 : Nat.beq (e % 2) 1 = false := by rw [heven]; rfl
        simp only [hbeq1]
        rw [ih m ((b * b) % m) (e / 2) acc hm hacc hdiv_lt]
        have hpow_mod : ((b * b) % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m :=
          (Nat.pow_mod (b * b) (e / 2) m).symm
        rw [Nat.mul_mod, hpow_mod, ← Nat.mul_mod]
        congr 1
        have heq : e = 2 * (e / 2) := by omega
        calc acc * (b * b) ^ (e / 2)
            = acc * (b ^ 2) ^ (e / 2) := by rw [sq]
          _ = acc * b ^ (2 * (e / 2)) := by rw [← pow_mul]
          _ = acc * b ^ e := by rw [← heq]

private def mul3Mod (x : ℕ) : ℕ :=
  let y := 3 * x
  match Nat.ble M63_2 y with
  | true => y - M63_2
  | false =>
    match Nat.ble M63 y with
    | true => y - M63
    | false => y

private lemma mul3Mod_eq {x : ℕ} (hx : x < M63) : mul3Mod x = (3 * x) % M63 := by
  unfold mul3Mod
  dsimp only
  cases h2 : Nat.ble M63_2 (3 * x)
  · cases h1 : Nat.ble M63 (3 * x)
    · have hlt : 3 * x < M63 := by
        by_contra hge
        have : Nat.ble M63 (3 * x) = true := Nat.ble_eq.mpr (by omega)
        rw [this] at h1; cases h1
      exact (Nat.mod_eq_of_lt hlt).symm
    · have hge1 : M63 ≤ 3 * x := Nat.ble_eq.mp h1
      have hlt2 : 3 * x < 2 * M63 := by
        by_contra hge2
        have : Nat.ble M63_2 (3 * x) = true := Nat.ble_eq.mpr (by unfold M63_2; omega)
        rw [this] at h2; cases h2
      have hsub : (3 * x - M63) + M63 * 1 = 3 * x := by omega
      simp only
      conv_rhs => rw [← hsub]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have hge2 : 2 * M63 ≤ 3 * x := by
      have := Nat.ble_eq.mp h2
      unfold M63_2 at this
      exact this
    have hsub : (3 * x - 2 * M63) + M63 * 2 = 3 * x := by omega
    simp only
    unfold M63_2
    conv_rhs => rw [← hsub]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private def hasZeroDigits : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x =>
    match Nat.beq (x % 10) 0 with
    | true => true
    | false => hasZeroDigits k (x / 10)

private lemma hasZeroDigits_spec :
    ∀ (k x : ℕ), hasZeroDigits k x = true → ∃ i < k, (x / 10 ^ i) % 10 = 0 := by
  intro k
  induction k with
  | zero => intro x h; cases h
  | succ k ih =>
    intro x h
    unfold hasZeroDigits at h
    cases h0 : Nat.beq (x % 10) 0
    · rw [h0] at h
      obtain ⟨j, hj, hzero⟩ := ih (x / 10) h
      refine ⟨j + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hzero
    · exact ⟨0, by omega, by simpa using Nat.eq_of_beq_eq_true h0⟩

private def hasZeroBlocks : ℕ → ℕ → Bool
  | 0, _ => false
  | b + 1, x =>
    match hasZeroDigits 9 (x % B9) with
    | true => true
    | false => hasZeroBlocks b (x / B9)

private lemma hasZeroBlocks_spec :
    ∀ (b x : ℕ), hasZeroBlocks b x = true → ∃ i < 9 * b, (x / 10 ^ i) % 10 = 0 := by
  intro b
  induction b with
  | zero => intro x h; cases h
  | succ b ih =>
    intro x h
    unfold hasZeroBlocks at h
    cases h0 : hasZeroDigits 9 (x % B9)
    · rw [h0] at h
      obtain ⟨j, hj, hzero⟩ := ih (x / B9) h
      refine ⟨9 + j, by omega, ?_⟩
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      exact hzero
    · obtain ⟨i, hi, hzero⟩ := hasZeroDigits_spec 9 (x % B9) h0
      refine ⟨i, by omega, ?_⟩
      rw [← div_pow_mod10_of_mod_pow hi]
      exact hzero

private def checkExc (e i : ℕ) : Bool :=
  Nat.ble (3 * i) e &&
  Nat.beq ((powModAux (10 ^ (i + 1)) 18 3 e 1) / 10 ^ i % 10) 0

private lemma checkExc_spec {e i : ℕ} (he : e < 131072) (h : checkExc e i = true) :
    0 ∈ Nat.digits 10 (3 ^ e) := by
  simp only [checkExc, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨h3i, hzero⟩
  have hm : 0 < 10 ^ (i + 1) := by positivity
  have h1lt : 1 < 10 ^ (i + 1) := by
    have : 10 ^ 1 ≤ 10 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpow := powModAux_spec 18 (10 ^ (i + 1)) 3 e 1 hm h1lt (by omega)
  have hdig : ((3 ^ e % 10 ^ (i + 1)) / 10 ^ i) % 10 = 0 := by
    have hq := Nat.eq_of_beq_eq_true hzero
    rw [hpow, one_mul] at hq
    exact hq
  rw [div_pow_mod10_of_mod_pow (by omega : i < i + 1)] at hdig
  exact digit (place h3i) hdig

private def checkSmallExc (e i : ℕ) : Bool :=
  Nat.ble (7 * i) (3 * e) &&
  Nat.beq ((powModAux (10 ^ (i + 1)) 18 3 e 1) / 10 ^ i % 10) 0

private lemma checkSmallExc_spec {e i : ℕ} (he : e < 131072) (h : checkSmallExc e i = true) :
    0 ∈ Nat.digits 10 (3 ^ e) := by
  simp only [checkSmallExc, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨h73, hzero⟩
  have hm : 0 < 10 ^ (i + 1) := by positivity
  have h1lt : 1 < 10 ^ (i + 1) := by
    have : 10 ^ 1 ≤ 10 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpow := powModAux_spec 18 (10 ^ (i + 1)) 3 e 1 hm h1lt (by omega)
  have hdig : ((3 ^ e % 10 ^ (i + 1)) / 10 ^ i) % 10 = 0 := by
    have hq := Nat.eq_of_beq_eq_true hzero
    rw [hpow, one_mul] at hq
    exact hq
  rw [div_pow_mod10_of_mod_pow (by omega : i < i + 1)] at hdig
  exact digit (place73 h73) hdig

private def checkSmallList (e : ℕ) : List ℕ → Bool
  | [] => true
  | i :: rest => checkSmallExc e i && checkSmallList (e + 1) rest

private lemma checkSmallList_spec :
    ∀ (L : List ℕ) (e : ℕ), e + L.length ≤ 131072 → checkSmallList e L = true →
      ∀ k, e ≤ k → k < e + L.length → 0 ∈ Nat.digits 10 (3 ^ k) := by
  intro L
  induction L with
  | nil => intro e _ _ k h1 h2; simp at h2; omega
  | cons i rest ih =>
    intro e hlen hchk k h1 h2
    simp only [checkSmallList, Bool.and_eq_true] at hchk
    simp only [List.length_cons] at hlen h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact checkSmallExc_spec (by omega) hchk.1
    · exact ih (e + 1) (by omega) hchk.2 k (by omega) (by omega)

private def checkRun (x e : ℕ) (exc : List (ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | cnt + 1 =>
    match hasZeroBlocks 7 x with
    | true => checkRun (mul3Mod x) (e + 1) exc cnt
    | false =>
      match exc with
      | [] => false
      | (e', i) :: rest =>
        Nat.beq e e' && checkExc e i && checkRun (mul3Mod x) (e + 1) rest cnt

private lemma checkRun_spec (cnt : ℕ) :
    ∀ (x e : ℕ) (exc : List (ℕ × ℕ)),
      256 ≤ e → e + cnt ≤ 131072 → x = 3 ^ e % M63 →
      checkRun x e exc cnt = true →
      ∀ k, e ≤ k → k < e + cnt → 0 ∈ Nat.digits 10 (3 ^ k) := by
  induction cnt with
  | zero => intro x e exc _ _ _ _ k h1 h2; omega
  | succ cnt ih =>
    intro x e exc he hbound hx hchk k hk1 hk2
    have hMpos : 0 < M63 := by unfold M63; positivity
    have hxlt : x < M63 := by rw [hx]; exact Nat.mod_lt _ hMpos
    have hnext : mul3Mod x = 3 ^ (e + 1) % M63 := by
      rw [mul3Mod_eq hxlt, hx, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    unfold checkRun at hchk
    cases hzb : hasZeroBlocks 7 x
    · rw [hzb] at hchk
      cases exc with
      | nil => cases hchk
      | cons p rest =>
        rcases p with ⟨e', i⟩
        simp only [Bool.and_eq_true] at hchk
        rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
        · exact checkExc_spec (by omega) hchk.1.2
        · exact ih (mul3Mod x) (e + 1) rest (by omega) (by omega) hnext hchk.2 k (by omega) (by omega)
    · rw [hzb] at hchk
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · obtain ⟨i, hi, hzero⟩ := hasZeroBlocks_spec 7 x hzb
        rw [hx] at hzero
        unfold M63 at hzero
        have hi63 : i < 63 := by omega
        rw [div_pow_mod10_of_mod_pow hi63] at hzero
        exact digit (place (by omega : 3 * i ≤ e)) hzero
      · exact ih (mul3Mod x) (e + 1) exc (by omega) (by omega) hnext hchk k (by omega) (by omega)

private def checkChunk (c : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let (s, cnt, exc) := c
  checkRun (powModAux M63 18 3 s 1) s exc cnt

private lemma checkChunk_spec {s cnt : ℕ} {exc : List (ℕ × ℕ)}
    (hs : 256 ≤ s) (hbound : s + cnt ≤ 131072)
    (hchk : checkChunk (s, cnt, exc) = true) :
    ∀ k, s ≤ k → k < s + cnt → 0 ∈ Nat.digits 10 (3 ^ k) := by
  unfold checkChunk at hchk
  have hMpos : 0 < M63 := by unfold M63; positivity
  have h1lt : 1 < M63 := by unfold M63; decide
  have hpow := powModAux_spec 18 M63 3 s 1 hMpos h1lt (by omega)
  rw [one_mul] at hpow
  exact checkRun_spec cnt _ s exc hs hbound hpow hchk

private def coverEnd (pos : ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → ℕ
  | [] => pos
  | (s, cnt, _) :: rest =>
    match Nat.beq s pos with
    | true => coverEnd (pos + cnt) rest
    | false => 0

private lemma coverEnd_spec :
    ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (pos fin : ℕ),
      256 ≤ pos → 0 < fin → fin ≤ 131072 →
      coverEnd pos L = fin → L.all checkChunk = true →
      ∀ k, pos ≤ k → k < fin → 0 ∈ Nat.digits 10 (3 ^ k) := by
  intro L
  induction L with
  | nil =>
    intro pos fin _ _ _ hcov _ k h1 h2
    simp [coverEnd] at hcov
    omega
  | cons c rest ih =>
    intro pos fin hpos hfin hbound hcov hall k hk1 hk2
    rcases c with ⟨s, cnt, exc⟩
    simp only [coverEnd] at hcov
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases hbeq : Nat.beq s pos
    · simp only [hbeq] at hcov; omega
    · simp only [hbeq] at hcov
      have hs : s = pos := Nat.eq_of_beq_eq_true hbeq
      subst s
      have hmid_le : pos + cnt ≤ fin := by
        clear hall hk1 hk2 hpos hbound ih k
        have hmono : ∀ (M : List (ℕ × ℕ × List (ℕ × ℕ))) (p f : ℕ),
            0 < f → coverEnd p M = f → p ≤ f := by
          intro M
          induction M with
          | nil => intro p f _ h; simp [coverEnd] at h; omega
          | cons d ds ihM =>
            intro p f hf h
            rcases d with ⟨s', cnt', _⟩
            simp only [coverEnd] at h
            cases hb : Nat.beq s' p
            · simp only [hb] at h; omega
            · simp only [hb] at h
              have := ihM (p + cnt') f hf h
              omega
        exact hmono rest (pos + cnt) fin hfin hcov
      by_cases hlt : k < pos + cnt
      · exact checkChunk_spec hpos (by omega) hall.1 k hk1 hlt
      · exact ih (pos + cnt) fin (by omega) hfin hbound hcov hall.2 k (by omega) hk2

private def smallList : List ℕ :=
  [18, 5, 16, 12, 12, 9, 1, 14, 17, 7, 10, 1, 1, 1, 5, 4, 2, 12, 9, 3, 3, 5, 6, 2, 23, 22, 1, 6, 6, 8, 3, 1, 1, 1, 2, 2, 20, 16, 6, 15, 15, 2, 12, 12, 3, 3, 1, 4, 17, 7, 5, 1, 1, 1, 23, 12, 26, 11, 9, 5, 3, 15, 10, 29, 6, 14, 1, 56, 9, 2, 3, 1, 1, 1, 10, 24, 12, 5, 4, 4, 2, 7, 7, 22, 4, 4, 1, 23, 3, 6, 2, 1, 1, 1, 3, 6, 11, 51, 6, 23, 23, 24, 17, 6, 10, 8, 1, 6, 5, 16, 27, 1, 1, 1, 8, 8, 2, 11, 41, 4, 4, 8, 8, 2, 18, 18, 1, 23, 6, 4, 5, 1, 1, 1, 2, 2, 18, 5, 3, 3, 5, 2, 16, 26, 4, 10, 1, 3, 18, 16, 4, 1, 1, 1, 8, 3, 4, 4, 19, 15, 12, 3, 13, 9, 44, 4, 1, 19, 81, 2, 7, 1, 1, 1, 11, 15, 3, 8, 14, 15, 2, 6, 32, 10, 4, 9, 1]

private theorem small_ok : checkSmallList 69 smallList = true := by
  decide +kernel

private theorem small_len : smallList.length = 187 := by
  decide +kernel

private def batch0 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (256, 768, []),
    (1024, 1024, [(1852, 66)]),
    (2048, 1024, [(3037, 64)]),
    (3072, 1024, []),
    (4096, 1024, [(4454, 67), (4947, 83)]),
    (5120, 1024, [(5553, 69), (6091, 81)]),
    (6144, 1024, [(6758, 73)]),
    (7168, 1024, [(7193, 81), (7648, 98)])
  ]

private theorem batch0_ok : batch0.all checkChunk = true := by
  decide +kernel

private def batch1 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (8192, 1024, [(8445, 74), (8798, 81)]),
    (9216, 1024, [(9253, 66)]),
    (10240, 1024, []),
    (11264, 1024, [(11911, 69)]),
    (12288, 1024, [(12377, 70)]),
    (13312, 1024, [(14063, 65)]),
    (14336, 1024, []),
    (15360, 1024, [(15457, 65), (15564, 85)])
  ]

private theorem batch1_ok : batch1.all checkChunk = true := by
  decide +kernel

private def batch2 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (16384, 1024, [(16536, 68), (16778, 65)]),
    (17408, 1024, [(18030, 69)]),
    (18432, 1024, [(19318, 65)]),
    (19456, 1024, [(19489, 65)]),
    (20480, 1024, [(20850, 69)]),
    (21504, 1024, [(21856, 73), (21945, 65)]),
    (22528, 1024, [(22950, 63), (23254, 75), (23434, 67)]),
    (23552, 1024, [])
  ]

private theorem batch2_ok : batch2.all checkChunk = true := by
  decide +kernel

private def batch3 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (24576, 1024, []),
    (25600, 1024, [(26025, 64), (26248, 79)]),
    (26624, 1024, []),
    (27648, 1024, [(27743, 91)]),
    (28672, 1024, [(29471, 63)]),
    (29696, 1024, [(29809, 69), (29872, 65)]),
    (30720, 1024, []),
    (31744, 1024, [(31850, 65)])
  ]

private theorem batch3_ok : batch3.all checkChunk = true := by
  decide +kernel

private def batch4 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (32768, 1024, []),
    (33792, 1024, []),
    (34816, 1024, [(34967, 72), (35370, 67), (35698, 67)]),
    (35840, 1024, [(36096, 71)]),
    (36864, 1024, []),
    (37888, 1024, [(38647, 64)]),
    (38912, 1024, [(38932, 79), (39653, 64), (39833, 68)]),
    (39936, 1024, [(40737, 84), (40816, 68)])
  ]

private theorem batch4_ok : batch4.all checkChunk = true := by
  decide +kernel

private def batch5 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (40960, 1024, [(41268, 65)]),
    (41984, 1024, [(42073, 102), (42950, 90)]),
    (43008, 1024, []),
    (44032, 1024, [(44584, 90), (45026, 96)]),
    (45056, 1024, []),
    (46080, 1024, [(46133, 80), (46218, 77)]),
    (47104, 1024, []),
    (48128, 1024, [(48228, 64), (48709, 70)])
  ]

private theorem batch5_ok : batch5.all checkChunk = true := by
  decide +kernel

private def batch6 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (49152, 1024, [(49976, 71)]),
    (50176, 1024, [(50693, 103), (50697, 74)]),
    (51200, 1024, [(51974, 64)]),
    (52224, 1024, [(52668, 83), (52719, 72), (52728, 138)]),
    (53248, 1024, [(53465, 98), (53934, 63)]),
    (54272, 1024, [(54870, 96), (55191, 70)]),
    (55296, 1024, []),
    (56320, 1024, [(57023, 64)])
  ]

private theorem batch6_ok : batch6.all checkChunk = true := by
  decide +kernel

private def batch7 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (57344, 1024, [(57530, 81), (57714, 113), (57854, 64), (57939, 75), (58318, 66)]),
    (58368, 1024, []),
    (59392, 1024, []),
    (60416, 1024, [(60970, 84), (61264, 74)]),
    (61440, 1024, [(61528, 66)]),
    (62464, 1024, [(63057, 64)]),
    (63488, 1024, [(64431, 74)]),
    (64512, 1024, [(64723, 65), (64747, 68), (64748, 99), (64776, 70), (65354, 77)])
  ]

private theorem batch7_ok : batch7.all checkChunk = true := by
  decide +kernel

private def batch8 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (65536, 1024, [(65789, 68), (65888, 64), (66547, 80)]),
    (66560, 1024, [(66693, 67)]),
    (67584, 1024, [(68423, 106), (68430, 67)]),
    (68608, 1024, [(68958, 73)]),
    (69632, 1024, []),
    (70656, 1024, [(70787, 93), (70914, 94), (70951, 79), (71346, 76)]),
    (71680, 1024, [(72609, 70)]),
    (72704, 1024, [(72988, 65)])
  ]

private theorem batch8_ok : batch8.all checkChunk = true := by
  decide +kernel

private def batch9 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (73728, 1024, []),
    (74752, 1024, [(74948, 64), (75267, 93)]),
    (75776, 1024, [(76132, 68), (76579, 68)]),
    (76800, 1024, [(76956, 81), (77543, 64), (77548, 75), (77576, 70)]),
    (77824, 1024, [(78286, 98)]),
    (78848, 1024, [(78993, 66)]),
    (79872, 1024, [(80556, 64), (80719, 68)]),
    (80896, 1024, [(81198, 69), (81311, 65)])
  ]

private theorem batch9_ok : batch9.all checkChunk = true := by
  decide +kernel

private def batch10 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (81920, 1024, [(82111, 76), (82390, 63)]),
    (82944, 1024, []),
    (83968, 1024, [(84744, 64)]),
    (84992, 1024, []),
    (86016, 1024, [(86218, 69)]),
    (87040, 1024, [(87043, 70), (87778, 69)]),
    (88064, 1024, []),
    (89088, 1024, [(90046, 73)])
  ]

private theorem batch10_ok : batch10.all checkChunk = true := by
  decide +kernel

private def batch11 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (90112, 1024, [(91052, 71)]),
    (91136, 1024, [(91584, 65), (92069, 65), (92123, 75)]),
    (92160, 1024, [(92709, 74), (93136, 63)]),
    (93184, 1024, []),
    (94208, 1024, [(94293, 70)]),
    (95232, 1024, [(95871, 63), (96091, 129)]),
    (96256, 1024, []),
    (97280, 1024, [(97484, 66), (97827, 88)])
  ]

private theorem batch11_ok : batch11.all checkChunk = true := by
  decide +kernel

private def batch12 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (98304, 1024, [(98478, 67), (98670, 63), (98731, 65)]),
    (99328, 1024, []),
    (100352, 1024, []),
    (101376, 1024, [(102125, 63)]),
    (102400, 1024, []),
    (103424, 1024, [(103936, 63)]),
    (104448, 1024, []),
    (105472, 1024, [(105493, 64), (105913, 73)])
  ]

private theorem batch12_ok : batch12.all checkChunk = true := by
  decide +kernel

private def batch13 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (106496, 1024, [(107193, 67)]),
    (107520, 1024, [(108477, 66)]),
    (108544, 1024, [(108634, 65), (108788, 65), (108968, 69), (109407, 91)]),
    (109568, 1024, [(109816, 84), (109851, 64), (110348, 63)]),
    (110592, 1024, [(111608, 65)]),
    (111616, 1024, [(112057, 77), (112399, 69)]),
    (112640, 1024, []),
    (113664, 1024, [(114436, 67), (114650, 101), (114656, 93)])
  ]

private theorem batch13_ok : batch13.all checkChunk = true := by
  decide +kernel

private def batch14 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (114688, 1024, [(114827, 72)]),
    (115712, 1024, [(116365, 89)]),
    (116736, 1024, [(117345, 84), (117527, 69)]),
    (117760, 1024, [(117939, 63)]),
    (118784, 1024, []),
    (119808, 1024, [(119894, 64), (119946, 66), (120028, 68), (120070, 67), (120272, 70)]),
    (120832, 1024, [(121774, 63)]),
    (121856, 1024, [(122053, 86), (122697, 78)])
  ]

private theorem batch14_ok : batch14.all checkChunk = true := by
  decide +kernel

private def batch15 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (122880, 1024, [(123244, 63), (123496, 72), (123497, 74)]),
    (123904, 1024, []),
    (124928, 1024, [(125186, 70), (125670, 92)]),
    (125952, 1024, [(126890, 63)]),
    (126976, 1024, [(127432, 79)]),
    (128000, 1024, [(128232, 66)]),
    (129024, 1024, [(129244, 78), (129691, 78)]),
    (130048, 1024, [(130553, 73), (130752, 68)])
  ]

private theorem batch15_ok : batch15.all checkChunk = true := by
  decide +kernel

private def allChunks : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15

private theorem allChunks_cov : coverEnd 256 allChunks = 131072 := by
  decide +kernel

private theorem allChunks_ok : allChunks.all checkChunk = true := by
  simp only [allChunks, List.all_append, batch0_ok, batch1_ok, batch2_ok, batch3_ok, batch4_ok, batch5_ok, batch6_ok, batch7_ok, batch8_ok, batch9_ok, batch10_ok, batch11_ok, batch12_ok, batch13_ok, batch14_ok, batch15_ok]
  rfl

private lemma solve_H1 : OMA.R_oeis_a175403_R1_H2_R1.H1 := by
  intro e hlo hhi
  by_cases hsm : e < 256
  · exact checkSmallList_spec smallList 69 (by rw [small_len]; omega) small_ok e hlo
      (by rw [small_len]; omega)
  · exact coverEnd_spec allChunks 256 131072 (by omega) (by decide) (by decide)
      allChunks_cov allChunks_ok e (by omega) hhi

end OeisA175403H1

theorem OMA.solution : OMA.R_oeis_a175403_R1_H2_R1.H1 :=
  OeisA175403H1.solve_H1
