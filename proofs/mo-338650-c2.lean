import OMAStatements.S_mo_338650_c2

namespace OMA.S_mo_338650_c2

/- A pair (a,A) allows a numerator of size a*t and a denominator of
   size t, at a cost of A*t^s in the exponential bound. -/
private structure Rules (b s B : ℕ) (C : ℚ → ℚ → Prop) : Prop where
  start : ∀ d : ℕ, 1 ≤ d → d < b → ∃ a, C a B ∧ (d : ℚ) ≤ a
  size : ∀ {a A}, C a A → 1 ≤ a ∧ 0 ≤ A ∧ a ^ s ≤ A
  join : ∀ {a A d D}, C a A → C d D →
    ∃ c E r : ℚ, C c E ∧ 1 ≤ r ∧ a + d ≤ c * r ∧ a * d ≤ c * r ∧
      E * r ^ s ≤ A * D

private def Fits (s B : ℕ) (C : ℚ → ℚ → Prop) (k : ℕ) (p q : ℚ) : Prop :=
  ∃ a A t : ℚ, C a A ∧ 0 ≤ t ∧ |p| ≤ a * t ∧ |q| ≤ t ∧
    A * t ^ s ≤ (B : ℚ) ^ k

private def Represents (s B : ℕ) (C : ℚ → ℚ → Prop) (k : ℕ) (x : ℚ) : Prop :=
  ∃ p q : ℤ, q ≠ 0 ∧ x = (p : ℚ) / q ∧ Fits s B C k p q

private lemma productBound {p q a d : ℚ} (hp : |p| ≤ a) (hq : |q| ≤ d) :
    |p * q| ≤ a * d := by
  rw [abs_mul]
  exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)

private lemma scaleBound {s B j k : ℕ} {A D E r t u : ℚ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hD : 0 ≤ D)
    (hj : A * t ^ s ≤ (B : ℚ) ^ j) (hk : D * u ^ s ≤ (B : ℚ) ^ k)
    (h : E * r ^ s ≤ A * D) :
    E * (r * (t * u)) ^ s ≤ (B : ℚ) ^ (j + k) := by
  calc
    _ = E * r ^ s * (t ^ s * u ^ s) := by rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ A * D * (t ^ s * u ^ s) :=
      mul_le_mul_of_nonneg_right h (mul_nonneg (pow_nonneg ht s) (pow_nonneg hu s))
    _ = A * t ^ s * (D * u ^ s) := by ring
    _ ≤ (B : ℚ) ^ j * (B : ℚ) ^ k :=
      mul_le_mul hj hk (mul_nonneg hD (pow_nonneg hu s)) (pow_nonneg (Nat.cast_nonneg B) j)
    _ = _ := (pow_add _ _ _).symm

section Fractions

variable {b s B j k : ℕ} {C : ℚ → ℚ → Prop} {p q v w x y : ℚ}

private lemma fitsJoin (R : Rules b s B C)
    (h₁ : Fits s B C j p q) (h₂ : Fits s B C k v w) {z : ℚ}
    (hz : |z| ≤ |p * w| + |q * v| ∨ |z| ≤ |p * v|) :
    Fits s B C (j + k) z (q * w) := by
  obtain ⟨a, A, t, ha, ht, hp, hq, hj⟩ := h₁
  obtain ⟨d, D, u, hd, hu, hv, hw, hk⟩ := h₂
  obtain ⟨c, E, r, hc, hr, hadd, hmul, he⟩ := R.join ha hd
  have htu := mul_nonneg ht hu
  refine ⟨c, E, r * (t * u), hc, mul_nonneg (zero_le_one.trans hr) htu, ?_, ?_,
    scaleBound ht hu (R.size hd).2.1 hj hk he⟩
  · rcases hz with hz | hz
    · calc
        |z| ≤ |p * w| + |q * v| := hz
        _ ≤ a * t * u + t * (d * u) := add_le_add (productBound hp hw) (productBound hq hv)
        _ = (a + d) * (t * u) := by ring
        _ ≤ c * r * (t * u) := mul_le_mul_of_nonneg_right hadd htu
        _ = _ := mul_assoc _ _ _
    · calc
        |z| ≤ |p * v| := hz
        _ ≤ a * t * (d * u) := productBound hp hv
        _ = a * d * (t * u) := by ring
        _ ≤ c * r * (t * u) := mul_le_mul_of_nonneg_right hmul htu
        _ = _ := mul_assoc _ _ _
  · exact (productBound hq hw).trans (le_mul_of_one_le_left htu hr)

private lemma fitsDiv (R : Rules b s B C)
    (h₁ : Fits s B C j p q) (h₂ : Fits s B C k v w) :
    Fits s B C (j + k) (p * w) (q * v) := by
  obtain ⟨a, A, t, ha, ht, hp, hq, hj⟩ := h₁
  obtain ⟨d, D, u, hd, hu, hv, hw, hk⟩ := h₂
  have ha0 := zero_le_one.trans (R.size ha).1
  have hd1 := (R.size hd).1
  have he : A * d ^ s ≤ A * D :=
    mul_le_mul_of_nonneg_left (R.size hd).2.2 (R.size ha).2.1
  refine ⟨a, A, d * (t * u), ha, mul_nonneg (zero_le_one.trans hd1) (mul_nonneg ht hu),
    ?_, ?_, scaleBound ht hu (R.size hd).2.1 hj hk he⟩
  · calc
      |p * w| ≤ a * t * u := productBound hp hw
      _ = a * (t * u) := mul_assoc _ _ _
      _ ≤ a * (d * (t * u)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg ht hu) hd1) ha0
  · calc
      |q * v| ≤ t * (d * u) := productBound hq hv
      _ = d * (t * u) := by ring

private lemma repDigit (R : Rules b s B C) (d : ℕ) (h : 1 ≤ d) (h' : d < b) :
    Represents s B C 1 d := by
  obtain ⟨a, ha, hd⟩ := R.start d h h'
  refine ⟨(d : ℤ), 1, by norm_num, ?_, ?_⟩
  · rw [Int.cast_natCast, Int.cast_one, div_one]
  · rw [Int.cast_natCast, Int.cast_one]
    refine ⟨a, B, 1, ha, zero_le_one, ?_, ?_, ?_⟩
    · rw [Nat.abs_cast, mul_one]
      exact hd
    · rw [abs_one]
    · rw [one_pow, mul_one, pow_one]

private lemma repAdd (R : Rules b s B C)
    (hx : Represents s B C j x) (hy : Represents s B C k y) :
    Represents s B C (j + k) (x + y) := by
  obtain ⟨p, q, hq, rfl, h₁⟩ := hx
  obtain ⟨v, w, hw, rfl, h₂⟩ := hy
  refine ⟨p * w + q * v, q * w, mul_ne_zero hq hw, ?_, ?_⟩
  · simp only [Int.cast_add, Int.cast_mul]
    exact div_add_div _ _ (Int.cast_ne_zero.mpr hq) (Int.cast_ne_zero.mpr hw)
  · simp only [Int.cast_add, Int.cast_mul]
    exact fitsJoin R h₁ h₂ (Or.inl (abs_add_le _ _))

private lemma repSub (R : Rules b s B C)
    (hx : Represents s B C j x) (hy : Represents s B C k y) :
    Represents s B C (j + k) (x - y) := by
  obtain ⟨p, q, hq, rfl, h₁⟩ := hx
  obtain ⟨v, w, hw, rfl, h₂⟩ := hy
  refine ⟨p * w - q * v, q * w, mul_ne_zero hq hw, ?_, ?_⟩
  · simp only [Int.cast_sub, Int.cast_mul]
    exact div_sub_div _ _ (Int.cast_ne_zero.mpr hq) (Int.cast_ne_zero.mpr hw)
  · simp only [Int.cast_sub, Int.cast_mul]
    apply fitsJoin R h₁ h₂
    left
    rw [sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le ((p : ℚ) * w) (-((q : ℚ) * v))

private lemma repMul (R : Rules b s B C)
    (hx : Represents s B C j x) (hy : Represents s B C k y) :
    Represents s B C (j + k) (x * y) := by
  obtain ⟨p, q, hq, rfl, h₁⟩ := hx
  obtain ⟨v, w, hw, rfl, h₂⟩ := hy
  refine ⟨p * v, q * w, mul_ne_zero hq hw, ?_, ?_⟩
  · simp only [Int.cast_mul, div_mul_div_comm]
  · simp only [Int.cast_mul]
    exact fitsJoin R h₁ h₂ (Or.inr le_rfl)

private lemma repDiv (R : Rules b s B C)
    (hx : Represents s B C j x) (hy : Represents s B C k y) (hne : y ≠ 0) :
    Represents s B C (j + k) (x / y) := by
  obtain ⟨p, q, hq, rfl, h₁⟩ := hx
  obtain ⟨v, w, _, rfl, h₂⟩ := hy
  have hv : v ≠ 0 := by
    intro he
    apply hne
    rw [he, Int.cast_zero, zero_div]
  refine ⟨p * w, q * v, mul_ne_zero hq hv, ?_, ?_⟩
  · simp only [Int.cast_mul, div_div_div_eq]
  · simp only [Int.cast_mul]
    exact fitsDiv R h₁ h₂

private lemma represent (R : Rules b s B C) (h : Writable b k x) :
    Represents s B C k x := by
  induction h with
  | digit d h₁ h₂ => exact repDigit R d h₁ h₂
  | add _ _ ih₁ ih₂ => exact repAdd R ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact repSub R ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact repMul R ih₁ ih₂
  | div _ _ hne ih₁ ih₂ => exact repDiv R ih₁ ih₂ hne

private lemma integerBound (R : Rules b s B C) {n : ℕ} (h : Writable b k n) :
    n ^ s ≤ B ^ k := by
  obtain ⟨p, q, hq, he, a, A, t, ha, ht, hp, _, hk⟩ := represent R h
  have hq1 : (1 : ℚ) ≤ |(q : ℚ)| := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hq
  have he' : (n : ℚ) * q = p := (eq_div_iff (Int.cast_ne_zero.mpr hq)).mp he
  have hn : (n : ℚ) ≤ a * t := by
    rw [← he', abs_mul, Nat.abs_cast] at hp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg n) hq1).trans hp
  have hpow : (n : ℚ) ^ s ≤ (B : ℚ) ^ k := by
    calc
      _ ≤ (a * t) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg n) hn s
      _ = a ^ s * t ^ s := mul_pow _ _ _
      _ ≤ A * t ^ s := mul_le_mul_of_nonneg_right (R.size ha).2.2 (pow_nonneg ht s)
      _ ≤ _ := hk
  apply (Nat.cast_le (α := ℚ)).mp
  simpa only [Nat.cast_pow] using hpow

end Fractions

/- For binary digits there are three choices. The factor 4/3 is
   needed when the new numerator can be four times the old scales. -/
private def BinaryPair (a A : ℚ) : Prop :=
  (a = 1 ∧ A = 3) ∨ (a = 2 ∧ A = 9) ∨ (a = 3 ∧ A = 27)

set_option maxHeartbeats 400000 in
private lemma binaryJoin {a A d D : ℚ} (ha : BinaryPair a A) (hd : BinaryPair d D) :
    ∃ c E r : ℚ, BinaryPair c E ∧ 1 ≤ r ∧ a + d ≤ c * r ∧ a * d ≤ c * r ∧
      E * r ^ 3 ≤ A * D := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨2, 9, 1, by norm_num [BinaryPair]⟩
  · exact ⟨3, 27, 1, by norm_num [BinaryPair]⟩
  · exact ⟨3, 27, 4 / 3, by norm_num [BinaryPair]⟩
  · exact ⟨3, 27, 1, by norm_num [BinaryPair]⟩
  · exact ⟨3, 27, 4 / 3, by norm_num [BinaryPair]⟩
  · exact ⟨3, 27, 2, by norm_num [BinaryPair]⟩
  · exact ⟨3, 27, 4 / 3, by norm_num [BinaryPair]⟩
  · exact ⟨3, 27, 2, by norm_num [BinaryPair]⟩
  · exact ⟨3, 27, 3, by norm_num [BinaryPair]⟩

private lemma binaryRules : Rules 2 3 3 BinaryPair := by
  refine ⟨?_, ?_, binaryJoin⟩
  · intro d h₁ h₂
    have hd : d = 1 := by omega
    subst d
    exact ⟨1, by norm_num [BinaryPair]⟩
  · intro a A ha
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

private def LargePair (d : ℕ) (a A : ℚ) : Prop := a = d ∧ A = d

private lemma largeRules {d : ℕ} (hd : 2 ≤ d) : Rules (d + 1) 1 d (LargePair d) := by
  have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℚ) ≤ d := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro n _ hn
    refine ⟨d, ⟨rfl, rfl⟩, ?_⟩
    exact Nat.cast_le.mpr (by omega)
  · intro a A ha
    rcases ha with ⟨rfl, rfl⟩
    exact ⟨hd1, Nat.cast_nonneg d, by rw [pow_one]⟩
  · intro a A c E ha hc
    rcases ha with ⟨rfl, rfl⟩
    rcases hc with ⟨rfl, rfl⟩
    refine ⟨d, d, d, ⟨rfl, rfl⟩, hd1, ?_, le_rfl, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg d)]
    · rw [pow_one]

/- Natural-number witnesses and the minimum over all expressions. -/
private abbrev Writes (b k n : ℕ) : Prop := Writable b k (n : ℚ)

section NaturalWitnesses

variable {b i j k m n : ℕ}

private lemma writeDigit (h₁ : 1 ≤ n) (h₂ : n < b) : Writes b 1 n :=
  Writable.digit n h₁ h₂

private lemma writeAdd (hm : Writes b i m) (hn : Writes b j n) :
    Writes b (i + j) (m + n) := by
  unfold Writes
  rw [Nat.cast_add]
  exact Writable.add hm hn

private lemma writeSub (hm : Writes b i m) (hn : Writes b j n) (h : n ≤ m) :
    Writes b (i + j) (m - n) := by
  unfold Writes
  rw [Nat.cast_sub h]
  exact Writable.sub hm hn

private lemma writeMul (hm : Writes b i m) (hn : Writes b j n) :
    Writes b (i + j) (m * n) := by
  unfold Writes
  rw [Nat.cast_mul]
  exact Writable.mul hm hn

private lemma writePower (hn : Writes b i n) (k : ℕ) (hk : 1 ≤ k) :
    Writes b (i * k) (n ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change Writes b (i * (k + 1)) (n ^ (k + 1))
    by_cases h : k = 0
    · subst k
      simpa only [zero_add, mul_one, pow_one] using hn
    · have hw := writeMul (ih (by omega)) hn
      rw [pow_succ, show i * (k + 1) = i * k + i by ring]
      exact hw

private lemma minimumLe (h : Writes b k n) : complexity b n ≤ k :=
  Nat.sInf_le (s := {l | Writable b l (n : ℚ)}) (m := k) h

private lemma atMinimum (h : Writes b k n) : Writable b (complexity b n) n :=
  Nat.sInf_mem (s := {l | Writable b l (n : ℚ)}) ⟨k, h⟩

private lemma powerExact {s B : ℕ} {C : ℚ → ℚ → Prop} (R : Rules b s B C)
    (hB : 1 < B) (hw : Writes b s B) (hk : 1 ≤ k) :
    complexity b (B ^ k) = s * k := by
  have h := writePower hw k hk
  refine le_antisymm (minimumLe h) ?_
  have hp := integerBound R (atMinimum h)
  apply (pow_le_pow_iff_right₀ hB).mp
  rw [pow_mul' B s k]
  exact hp

end NaturalWitnesses

/- Horner expansion with radix d in the alphabet 1 through d. -/
private def Horner (d n : ℕ) : Prop :=
  ∃ k, Writes (d + 1) k n ∧ d ^ k ≤ d * n ^ 2

private lemma appendDigit {d q r k : ℕ} (hd : 2 ≤ d) (hr : r < d)
    (hw : Writes (d + 1) k q) :
    ∃ j, Writes (d + 1) j (r + d * q) ∧ j ≤ k + 2 := by
  have hdw : Writes (d + 1) 1 d := writeDigit (by omega) (by omega)
  have hm := writeMul hdw hw
  by_cases h : r = 0
  · subst r
    rw [zero_add]
    exact ⟨1 + k, hm, by omega⟩
  · have hrw : Writes (d + 1) 1 r := writeDigit (by omega) (by omega)
    exact ⟨1 + (1 + k), writeAdd hrw hm, by omega⟩

private lemma hornerStep {d q r : ℕ} (hd : 2 ≤ d) (hr : r < d) (hq : Horner d q) :
    Horner d (r + d * q) := by
  obtain ⟨k, hw, hk⟩ := hq
  obtain ⟨j, hw', hj⟩ := appendDigit hd hr hw
  have hle : d * q ≤ r + d * q := by omega
  refine ⟨j, hw', ?_⟩
  calc
    d ^ j ≤ d ^ (k + 2) := pow_le_pow_right₀ (by omega : 1 ≤ d) hj
    _ = d ^ k * d ^ 2 := pow_add _ _ _
    _ ≤ d * q ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_right hk (Nat.zero_le _)
    _ = d * (d * q) ^ 2 := by ring
    _ ≤ d * (r + d * q) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.zero_le _) hle 2) (Nat.zero_le _)

private lemma horner {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : 1 ≤ n → Horner d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n < d
    · refine ⟨1, writeDigit hn (by omega), ?_⟩
      rw [pow_one]
      exact le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hn)
    · have hd0 : 0 < d := by omega
      have hq : 1 ≤ n / d := Nat.div_pos (by omega) hd0
      have hw := ih (n / d) (Nat.div_lt_self (by omega) hd) hq
      have hs := hornerStep hd (Nat.mod_lt n hd0) hw
      rw [Nat.mod_add_div] at hs
      exact hs

/- Binary expansion steps. The subtraction of one in 5*n-1 allows
   both signs of the remainder when the multiplier is six. -/
private lemma wOne : Writes 2 1 1 := writeDigit (by omega) (by omega)
private lemma wTwo : Writes 2 2 2 := writeAdd wOne wOne
private lemma wThree : Writes 2 3 3 := writeAdd wTwo wOne
private lemma wFour : Writes 2 4 4 := writeMul wTwo wTwo
private lemma wFive : Writes 2 5 5 := writeAdd wFour wOne
private lemma wSix : Writes 2 5 6 := writeMul wTwo wThree
private lemma wSeven : Writes 2 6 7 := writeAdd wSix wOne
private lemma wEight : Writes 2 6 8 := writeMul wFour wTwo
private lemma wEleven : Writes 2 8 11 := writeSub (writeMul wSix wTwo) wOne (by norm_num)
private lemma wThirteen : Writes 2 8 13 := writeAdd (writeMul wSix wTwo) wOne
private lemma wTwentyTwo : Writes 2 10 22 := writeMul wEleven wTwo
private lemma wThirtyThree : Writes 2 11 33 := writeMul wEleven wThree
private lemma wSixtyFive : Writes 2 13 65 := writeAdd (writeMul wEight wEight) wOne
private lemma wSixtySeven : Writes 2 14 67 := writeAdd (writeMul wEleven wSix) wOne

private def Shifted (n : ℕ) : Prop :=
  ∃ k, Writes 2 k n ∧ 5 ^ 6 * 6 ^ k ≤ (5 * n - 1) ^ 6

private lemma shiftStep {q n m k : ℕ} (hq : Shifted q)
    (hc : 6 ^ k ≤ m ^ 6) (hs : m * (5 * q - 1) ≤ 5 * n - 1)
    (hw : ∀ i, Writes 2 i q → Writes 2 (i + k) n) : Shifted n := by
  obtain ⟨i, hi, hb⟩ := hq
  refine ⟨i + k, hw i hi, ?_⟩
  calc
    5 ^ 6 * 6 ^ (i + k) = 6 ^ k * (5 ^ 6 * 6 ^ i) := by
      rw [pow_add]
      ring
    _ ≤ m ^ 6 * (5 * q - 1) ^ 6 := mul_le_mul hc hb (Nat.zero_le _) (Nat.zero_le _)
    _ = (m * (5 * q - 1)) ^ 6 := (mul_pow _ _ _).symm
    _ ≤ (5 * n - 1) ^ 6 := pow_le_pow_left₀ (Nat.zero_le _) hs 6

private lemma shiftTwo {q : ℕ} (hq : Shifted q) : Shifted (q * 2) :=
  shiftStep (m := 2) (k := 2) hq (by norm_num) (by omega)
    (fun _ hw => writeMul hw wTwo)

private lemma shiftThree {q : ℕ} (hq : Shifted q) : Shifted (q * 3) :=
  shiftStep (m := 3) (k := 3) hq (by norm_num) (by omega)
    (fun _ hw => writeMul hw wThree)

private lemma shiftPlus {q : ℕ} (hq : Shifted q) : Shifted (q * 6 + 1) :=
  shiftStep (m := 6) (k := 6) hq (by norm_num) (by omega)
    (fun i hw => by
      have h := writeAdd (writeMul hw wSix) wOne
      rwa [show i + 5 + 1 = i + 6 by omega] at h)

private lemma shiftMinus {q : ℕ} (h : 3 ≤ q) (hq : Shifted q) : Shifted (q * 6 - 1) :=
  shiftStep (m := 6) (k := 6) hq (by norm_num) (by omega)
    (fun i hw => by
      have h := writeSub (writeMul hw wSix) wOne (by omega)
      rwa [show i + 5 + 1 = i + 6 by omega] at h)

private lemma shiftSmall (n : ℕ) (hn : 3 ≤ n) (hs : n ≤ 7) : Shifted n := by
  have h : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, wThree, by norm_num⟩
  · exact ⟨4, wFour, by norm_num⟩
  · exact ⟨5, wFive, by norm_num⟩
  · exact ⟨5, wSix, by norm_num⟩
  · exact ⟨6, wSeven, by norm_num⟩

private def Special (n : ℕ) : Prop :=
  n = 13 ∨ n = 22 ∨ n = 33 ∨ n = 65 ∨ n = 67

private lemma shiftSpecial (n : ℕ) (hs : Special n) : Shifted n := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨8, wThirteen, by norm_num⟩
  · exact ⟨10, wTwentyTwo, by norm_num⟩
  · exact ⟨11, wThirtyThree, by norm_num⟩
  · exact ⟨13, wSixtyFive, by norm_num⟩
  · exact ⟨14, wSixtySeven, by norm_num⟩

private def Reduction (n q : ℕ) : Prop :=
  n = q * 2 ∨ n = q * 3 ∨ n = q * 6 + 1 ∨ n + 1 = q * 6

private lemma reduceSix (n : ℕ) : ∃ q, Reduction n q := by
  let t := n / 6
  have ht : n % 6 + 6 * t = n := Nat.mod_add_div n 6
  have hr : n % 6 < 6 := Nat.mod_lt n (by norm_num)
  have h : n = t * 6 ∨ n = t * 6 + 1 ∨ n = t * 6 + 2 ∨ n = t * 6 + 3 ∨
      n = t * 6 + 4 ∨ n = t * 6 + 5 := by omega
  unfold Reduction
  rcases h with h | h | h | h | h | h
  · exact ⟨t * 3, Or.inl (by omega)⟩
  · exact ⟨t, Or.inr (Or.inr (Or.inl h))⟩
  · exact ⟨t * 3 + 1, Or.inl (by omega)⟩
  · exact ⟨t * 2 + 1, Or.inr (Or.inl (by omega))⟩
  · exact ⟨t * 3 + 2, Or.inl (by omega)⟩
  · exact ⟨t + 1, Or.inr (Or.inr (Or.inr (by omega)))⟩

private lemma reductionSize {n q : ℕ} (hn : 7 < n) (h₁ : n ≠ 11) (h₂ : ¬ Special n)
    (h : Reduction n q) : q < n ∧ 3 ≤ q ∧ q ≠ 11 := by
  unfold Special at h₂
  rcases h with h | h | h | h <;> omega

private lemma shiftReduction {n q : ℕ} (hq : 3 ≤ q) (h : Reduction n q)
    (hw : Shifted q) : Shifted n := by
  rcases h with h | h | h | h
  · rw [h]
    exact shiftTwo hw
  · rw [h]
    exact shiftThree hw
  · rw [h]
    exact shiftPlus hw
  · rw [show n = q * 6 - 1 by omega]
    exact shiftMinus hq hw

private lemma shiftedBound (n : ℕ) : 3 ≤ n → n ≠ 11 → Shifted n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h₁
    by_cases hs : n ≤ 7
    · exact shiftSmall n hn hs
    by_cases h₂ : Special n
    · exact shiftSpecial n h₂
    obtain ⟨q, hq⟩ := reduceSix n
    obtain ⟨hlt, hge, hne⟩ := reductionSize (by omega) h₁ h₂ hq
    exact shiftReduction hge hq (ih q hlt hge hne)

private lemma unshift {k n : ℕ} (h : 5 ^ 6 * 6 ^ k ≤ (5 * n - 1) ^ 6) :
    6 ^ k ≤ n ^ 6 := by
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℕ) < 5 ^ 6)).mp
  calc
    _ ≤ (5 * n - 1) ^ 6 := h
    _ ≤ (5 * n) ^ 6 := pow_le_pow_left₀ (Nat.zero_le _) (by omega) 6
    _ = _ := mul_pow _ _ _

private lemma binaryWitness (n : ℕ) (hn : 2 ≤ n) :
    ∃ k, Writes 2 k n ∧ 6 ^ k ≤ n ^ 6 := by
  by_cases h₂ : n = 2
  · subst n
    exact ⟨2, wTwo, by norm_num⟩
  by_cases h₁ : n = 11
  · subst n
    exact ⟨8, wEleven, by norm_num⟩
  obtain ⟨k, hw, h⟩ := shiftedBound n (by omega) h₁
  exact ⟨k, hw, unshift h⟩

/- Convert the power estimates only after obtaining the integer bounds. -/
private lemma logLower {B n s k : ℕ} (hB : 1 < B) (hn : 1 ≤ n)
    (h : n ^ s ≤ B ^ k) : (s : ℝ) * Real.logb B n ≤ k := by
  have hb : 1 < (B : ℝ) := Nat.one_lt_cast.mpr hB
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : (n : ℝ) ^ s ≤ (B : ℝ) ^ k := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le hb (pow_pos hx s) he
  simpa only [Real.logb_pow, Real.logb_self_eq_one hb, mul_one] using hl

private lemma logUpper {B y k : ℕ} (hB : 1 < B) (h : B ^ k ≤ y) :
    (k : ℝ) ≤ Real.logb B y := by
  have hb : 1 < (B : ℝ) := Nat.one_lt_cast.mpr hB
  have hb0 : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (B : ℝ) ^ k ≤ (y : ℝ) := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le hb (pow_pos hb0 k) he
  simpa only [Real.logb_pow, Real.logb_self_eq_one hb, mul_one] using hl

private lemma improvement {n : ℕ} (hn : 2 ≤ n) :
    6 * Real.logb 6 n < 3 * Real.logb 2 n := by
  have hn' : 1 < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₆ : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have h : Real.log ((2 : ℝ) ^ 2) < Real.log 6 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  rw [Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ h₆ h₂]
  linarith only [mul_lt_mul_of_pos_left h (Real.log_pos hn')]

private lemma binaryBounds (n : ℕ) (hn : 2 ≤ n) :
    3 * Real.logb 3 n ≤ complexity 2 n ∧
    (complexity 2 n : ℝ) ≤ 6 * Real.logb 6 n ∧
    6 * Real.logb 6 n < 3 * Real.logb 2 n := by
  obtain ⟨k, hw, hk⟩ := binaryWitness n hn
  have hl := integerBound binaryRules (atMinimum hw)
  have hmin : (complexity 2 n : ℝ) ≤ k := Nat.cast_le.mpr (minimumLe hw)
  refine ⟨?_, hmin.trans ?_, improvement hn⟩
  · simpa only [Nat.cast_ofNat] using logLower (by norm_num) (by omega) hl
  · simpa only [Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat] using logUpper (by norm_num) hk

private lemma hornerLog {d k n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hk : d ^ k ≤ d * n ^ 2) :
    (k : ℝ) ≤ 2 * Real.logb d n + 1 := by
  have hd' : 1 < (d : ℝ) := Nat.one_lt_cast.mpr hd
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := logUpper hd hk
  rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul hd0.ne' (pow_pos hn0 2).ne',
      Real.logb_self_eq_one hd', Real.logb_pow, Nat.cast_ofNat] at h
  linarith only [h]

private lemma largeBounds {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (hn : 1 ≤ n) :
    Real.logb d n ≤ complexity (d + 1) n ∧
    (complexity (d + 1) n : ℝ) ≤ 2 * Real.logb d n + 1 := by
  obtain ⟨k, hw, hk⟩ := horner hd n hn
  have hl := integerBound (largeRules hd) (atMinimum hw)
  have hmin : (complexity (d + 1) n : ℝ) ≤ k := Nat.cast_le.mpr (minimumLe hw)
  refine ⟨?_, hmin.trans (hornerLog hd hn hk)⟩
  simpa only [Nat.cast_one, one_mul] using logLower hd hn hl

private lemma largeExact {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    complexity (d + 1) (d ^ k) = k := by
  have hw : Writes (d + 1) 1 d := writeDigit (by omega) (by omega)
  simpa only [one_mul] using powerExact (largeRules hd) hd hw hk

theorem main_proof :
    (∀ n : ℕ, 2 ≤ n →
      3 * Real.logb 3 n ≤ complexity 2 n ∧
      (complexity 2 n : ℝ) ≤ 6 * Real.logb 6 n ∧
      6 * Real.logb 6 n < 3 * Real.logb 2 n) ∧
    (∀ k : ℕ, 1 ≤ k → complexity 2 (3 ^ k) = 3 * k) ∧
    (∀ b : ℕ, 3 ≤ b →
      (∀ n : ℕ, 1 ≤ n →
        Real.logb (b - 1) n ≤ complexity b n ∧
        (complexity b n : ℝ) ≤ 2 * Real.logb (b - 1) n + 1) ∧
      ∀ k : ℕ, 1 ≤ k → complexity b ((b - 1) ^ k) = k) := by
  refine ⟨binaryBounds, ?_, ?_⟩
  · intro k hk
    exact powerExact binaryRules (by norm_num) wThree hk
  · intro b hb
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = d + 1 := ⟨b - 1, by omega⟩
    have hd : 2 ≤ d := by omega
    have en : (d + 1 : ℕ) - 1 = d := by omega
    have er : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    simpa only [en, er] using And.intro (largeBounds hd) (largeExact hd)

end OMA.S_mo_338650_c2

theorem OMA.solution : type_of% @OMA.S_mo_338650_c2.main := OMA.S_mo_338650_c2.main_proof
