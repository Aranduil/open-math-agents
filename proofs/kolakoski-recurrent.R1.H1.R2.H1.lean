import OMAReductions.R_kolakoski_recurrent_R1_H1_R2

-- Credit: @sashaMSU

/-!
A single even return suffices for all the small windows in H1. The certificate
is computed by the kernel. Its correctness uses a prefix property of the
run expansion, so the recurrence forces the same return for every K in the
statement. No uniqueness theorem for infinite Kolakoski words is needed.
-/

namespace KReturn

-- Low bit first, a zero represents 1 and a one represents 2.
private def digit (w i : ℕ) := if w.testBit i then 2 else 1

private def join (l r : ℕ × ℕ) : ℕ × ℕ :=
  (l.1 + r.1, l.2 % (2^l.1) ||| (r.2 <<< l.1))

-- Expand 2^(h+1) runs. Splitting on even boundaries keeps each half
-- starting with a run of ones. The output pair stores length and bits.
private def expand : ℕ → ℕ → ℕ × ℕ
  | 0, w => (digit w 0 + digit w 1, (2 ^ digit w 1 - 1) <<< digit w 0)
  | h+1, w =>
    let n := 2^(h+1)
    join (expand h (w % 2^n)) (expand h (w >>> n))

private theorem left_digit (l r : ℕ × ℕ) {i : ℕ} (hi : i < l.1) :
    digit (join l r).2 i = digit l.2 i := by
  simp [digit, join, Nat.testBit_shiftLeft, hi, Nat.not_le.mpr hi]

private theorem right_digit (l r : ℕ × ℕ) (i : ℕ) :
    digit (join l r).2 (l.1+i) = digit r.2 i := by
  simp [digit, join, Nat.testBit_shiftLeft, show ¬ l.1+i < l.1 by omega]

private theorem pair_digit (w i : ℕ) (hi : i < digit w 0 + digit w 1) :
    digit (expand 0 w).2 i = if i < digit w 0 then 1 else 2 := by
  simp only [expand, digit] at *
  by_cases h : w.testBit 0 = true <;> by_cases g : w.testBit 1 = true <;>
    simp [h,g] at hi ⊢ <;>
    (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
     rcases this with rfl|rfl|rfl|rfl <;> first | decide | omega)

private def Matches (K : ℕ → ℕ) (a n w : ℕ) := ∀ j < n, K (a+j) = digit w j

private theorem correct (K s : ℕ → ℕ)
    (hs : ∀ n, s (n+1) = s n + K n)
    (hr : ∀ n i, s n ≤ i → i < s (n+1) → K i = if n % 2 = 0 then 1 else 2)
    (h a m w : ℕ) (ha : a % 2 = 0) (hm : m ≤ 2^(h+1)) (hw : Matches K a m w) :
    let r := expand h w
    s (a+m) ≤ s a + r.1 ∧
    (m = 2^(h+1) → s (a+m) = s a + r.1) ∧
    Matches K (s a) (s (a+m) - s a) r.2 := by
  induction h generalizing a m w with
  | zero =>
    have hp0 : 1 ≤ digit w 0 := by unfold digit; split <;> decide
    have hp1 : 1 ≤ digit w 1 := by unfold digit; split <;> decide
    have hz : 0 < m → K a = digit w 0 := fun h => hw 0 h
    have ho : 1 < m → K (a+1) = digit w 1 := fun h => hw 1 h
    have hlen : s (a+m) ≤ s a + (digit w 0 + digit w 1) ∧
        (m = 2 → s (a+m) = s a + (digit w 0 + digit w 1)) := by
      have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases this with rfl|rfl|rfl
      · simp
      · rw [hs, hz (by decide)]; omega
      · rw [show a+2 = a+1+1 by omega, hs, hs, hz (by decide), ho (by decide)]; omega
    refine ⟨hlen.1, hlen.2, ?_⟩
    intro i hi
    rw [pair_digit w i (by omega)]
    have hk := hz (by
      by_contra he
      have : m = 0 := by omega
      subst m
      simp at hi)
    split
    · simpa only [ha, if_true] using hr a (s a+i) (by omega) (by rw [hs]; omega)
    · have h2 := hr (a+1) (s a+i) (by rw [hs]; omega) (by
        have : m = 2 := by
          by_contra hn
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl|rfl
          · simp at hi
          · rw [hs] at hi; omega
        subst m
        rw [show a+1+1 = a+2 by omega]
        omega)
      rwa [if_neg (by omega)] at h2
  | succ h ih =>
    let n := 2^(h+1)
    let L := expand h (w % 2^n)
    let R := expand h (w >>> n)
    have hpow : 2^(h+1+1) = n+n := by rw [Nat.pow_succ]; unfold n; omega
    have hl := ih a (min m n) (w % 2^n) ha (min_le_right _ _) (by
      intro i hi
      rw [hw i (by omega)]
      simp [digit, show i < n by omega])
    change s (a+m) ≤ s a + (L.1+R.1) ∧
      (m = 2^(h+1+1) → s (a+m) = s a + (L.1+R.1)) ∧
      Matches K (s a) (s (a+m) - s a) (join L R).2
    change s (a+min m n) ≤ s a + L.1 ∧
      (min m n = n → s (a+min m n) = s a + L.1) ∧
      Matches K (s a) (s (a+min m n) - s a) L.2 at hl
    have hn : n % 2 = 0 := by unfold n; rw [Nat.pow_succ]; omega
    by_cases hmn : m ≤ n
    · rw [min_eq_left hmn] at hl
      have hn' : 0 < n := Nat.pow_pos (by decide)
      refine ⟨by omega, by omega, ?_⟩
      intro i hi
      rw [left_digit L R (by omega)]
      exact hl.2.2 i hi
    rw [min_eq_right (by omega : n ≤ m)] at hl
    have hlen := hl.2.1 rfl
    have hr' := ih (a+n) (m-n) (w >>> n) (by omega) (by change m-n ≤ n; omega) (by
      intro i hi
      rw [Nat.add_assoc, hw (n+i) (by omega)]
      simp [digit])
    rw [show a+n+(m-n) = a+m by omega] at hr'
    change s (a+m) ≤ s (a+n) + R.1 ∧
      (m-n = n → s (a+m) = s (a+n) + R.1) ∧
      Matches K (s (a+n)) (s (a+m) - s (a+n)) R.2 at hr'
    refine ⟨by omega, by omega, ?_⟩
    intro i hi
    by_cases hi' : i < L.1
    · rw [left_digit L R hi']
      exact hl.2.2 i (by omega)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi')
      rw [right_digit, ← Nat.add_assoc, ← hlen]
      exact hr'.2.2 j (by omega)

-- A fixed prefix of the expansion is forced. From the second run onward
-- the end of the first i runs is strictly past position i.
private theorem forced (K : ℕ → ℕ) (hk : OMA.S_kolakoski_recurrent.IsKolakoski K)
    (h w : ℕ) (hw : digit w 0 = 1) (hw' : digit w 1 = 2)
    (fix : (expand h w).2 % 2^(2^(h+1)) = w) :
    Matches K 0 (expand h w).1 (expand h w).2 := by
  obtain ⟨hp, h0, s, hs0, hs, hr⟩ := hk
  let n := 2^(h+1)
  let r := expand h w
  have hn : 2 ≤ n := by
    unfold n
    rw [Nat.pow_succ]
    have hpos : 0 < 2^h := Nat.pow_pos (by decide)
    omega
  have eq (i : ℕ) (hi : i < n) : digit r.2 i = digit w i := by
    have e : digit (r.2 % 2^n) i = digit r.2 i := by simp [digit,hi]
    rw [← e, show r.2 % 2^n = w from fix]
  have hs1 : s 1 = 1 := by simpa [hs0,h0] using hs 0
  have hk1 : K 1 = 2 := hr 1 1 (by omega) (by rw [hs]; have := hp 1; omega)
  have past (i : ℕ) (hi : 2 ≤ i) : i < s i := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [hs]
      by_cases h : i = 1
      · rw [h, hs1, hk1]; decide
      · have := hp i
        omega
  intro i hi
  rw [Nat.zero_add]
  change i < r.1 at hi
  change _ = digit r.2 i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hsmall : i < 2
    · rw [eq i (by omega)]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl|rfl <;> simp [h0,hw,hk1,hw']
    have hh : Matches K 0 (min i n) w := by
      intro j hj
      rw [Nat.zero_add, ih j (by omega) (by omega), eq j (by omega)]
    have H := correct K s hs hr h 0 (min i n) w rfl (min_le_right _ _) hh
    change s (0+min i n) ≤ s 0 + r.1 ∧ (min i n = n → s (0+min i n) = s 0 + r.1) ∧
      Matches K (s 0) (s (0+min i n) - s 0) r.2 at H
    simp only [hs0, Nat.zero_add, Nat.sub_zero] at H
    have hl : i < s (min i n) := by
      by_cases h : i ≤ n
      · rw [min_eq_left h]; exact past i (by omega)
      · rw [H.2.1 (min_eq_right (by omega))]; exact hi
    simpa using H.2.2 i hl

-- Iteration only produces a candidate. Its fixed-prefix test certifies it.
private def guess : ℕ → ℕ
  | 0 => 6
  | i+1 => (expand (min 13 (1 + i*3/5)) (guess i)).2

private def seed : ℕ := guess 22 % (2^(2^(13+1)))

set_option maxHeartbeats 800000 in
private theorem check_data :
    let r := expand 13 seed
    digit seed 0 = 1 ∧ digit seed 1 = 2 ∧ 24059 ≤ r.1 ∧ r.2 % (2^(2^(13+1))) = seed ∧
    (r.2 >>> 23984) % (2^75) = r.2 % (2^75) := by decide +kernel

private theorem returns (K : ℕ → ℕ) (hk : OMA.S_kolakoski_recurrent.IsKolakoski K)
    (w : ℕ) (h0 : digit w 0 = 1) (h1 : digit w 1 = 2)
    (hlen : 24059 ≤ (expand 13 w).1) (hf : (expand 13 w).2 % 2^(2^(13+1)) = w)
    (he : ((expand 13 w).2 >>> 23984) % 2^75 = (expand 13 w).2 % 2^75) :
    ∀ t < 75, K (23984+t) = K t := by
  have H := forced K hk 13 w h0 h1 hf
  have get (i : ℕ) (hi : i < 24059) : K i = digit (expand 13 w).2 i := by
    simpa using H i (by omega)
  intro t ht
  have eq := congrArg (fun z : ℕ => z.testBit t) he
  simp only [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and,
    Nat.testBit_shiftRight] at eq
  rw [get (23984+t) (by omega), get t (by omega)]
  simp only [digit, eq]

end KReturn

open KReturn

theorem OMA.solution : OMA.R_kolakoski_recurrent_R1_H1_R2.H1 := by
  intro K hk n _ hn _ _ _ _
  obtain ⟨h0,h1,hl,hf,he⟩ := check_data
  refine ⟨23984, by decide, by decide, ?_⟩
  intro t ht
  exact returns K hk seed h0 h1 hl hf he t (by omega)
