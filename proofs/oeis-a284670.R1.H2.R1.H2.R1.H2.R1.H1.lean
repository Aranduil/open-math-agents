import OMAReductions.R_oeis_a284670_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a284670.R1.H2.R1.H2.R1.H2.R1.H1:
-- For every odd k in (11000, 22000], the lowest 128 decimal digits of 5^k
-- already contain all ten decimal digits 0..9. We compute 5^k mod 10^128
-- via fast modular exponentiation and step v <- (25 * v) % 10^128 in chunks.

namespace OMA_oeis_a284670_R1_H2_R1_H2_R1_H2_R1_H1

private def M10 : ℕ := 10 ^ 128

private lemma mem_digits_of_mem_digits_mod (n M d : ℕ)
    (hd : d ∈ Nat.digits 10 (n % 10 ^ M)) : d ∈ Nat.digits 10 n := by
  by_cases hr0 : n % 10 ^ M = 0
  · rw [hr0] at hd
    simp at hd
  · have hlt : n % 10 ^ M < 10 ^ M := Nat.mod_lt n (by positivity)
    have hlog : Nat.log 10 (n % 10 ^ M) < M := Nat.log_lt_of_lt_pow hr0 hlt
    have hlen : (Nat.digits 10 (n % 10 ^ M)).length ≤ M := by
      rw [Nat.length_digits 10 _ (by norm_num) hr0]
      omega
    have hmul : 10 ^ (Nat.digits 10 (n % 10 ^ M)).length *
        (10 ^ (M - (Nat.digits 10 (n % 10 ^ M)).length) * (n / 10 ^ M)) =
        10 ^ M * (n / 10 ^ M) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlen]
    have hEq : n % 10 ^ M + 10 ^ (Nat.digits 10 (n % 10 ^ M)).length *
        (10 ^ (M - (Nat.digits 10 (n % 10 ^ M)).length) * (n / 10 ^ M)) = n := by
      rw [hmul, Nat.mod_add_div]
    have happ := Nat.digits_append_digits (b := 10) (by norm_num)
      (n := n % 10 ^ M) (m := 10 ^ (M - (Nat.digits 10 (n % 10 ^ M)).length) * (n / 10 ^ M))
    rw [hEq] at happ
    rw [← happ]
    exact List.mem_append_left _ hd

private def removeDigit (d : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => if a == d then as else a :: removeDigit d as

private lemma mem_of_not_mem_removeDigit (d a : ℕ) (ms : List ℕ)
    (ha : a ∈ ms) (hnot : a ∉ removeDigit d ms) : a = d := by
  induction ms with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [removeDigit] at hnot
    rcases List.mem_cons.mp ha with rfl | hxs
    · by_cases hx : a == d
      · exact beq_iff_eq.mp hx
      · simp [hx] at hnot
    · by_cases hx : x == d
      · simp [hx] at hnot
        exact False.elim (hnot hxs)
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or] at hnot
        exact ih hxs hnot.2

private def hasDigits : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | 0, _, _ => false
  | fuel + 1, x, ms =>
    if x == 0 then false
    else hasDigits fuel (x / 10) (removeDigit (x % 10) ms)

private lemma hasDigits_sound (fuel x : ℕ) (ms : List ℕ)
    (h : hasDigits fuel x ms = true) :
    ∀ a ∈ ms, a ∈ Nat.digits 10 x := by
  induction fuel generalizing x ms with
  | zero =>
    cases ms with
    | nil => intro a ha; simp at ha
    | cons y ys => simp [hasDigits] at h
  | succ f ih =>
    cases ms with
    | nil => intro a ha; simp at ha
    | cons y ys =>
      simp only [hasDigits] at h
      by_cases hx : x == 0
      · simp [hx] at h
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
        have hxpos : 0 < x := Nat.pos_of_ne_zero (by simpa using hx)
        rw [Nat.digits_def' (by norm_num : 1 < 10) hxpos]
        intro a ha
        by_cases hmem : a ∈ removeDigit (x % 10) (y :: ys)
        · exact List.mem_cons_of_mem _ (ih (x / 10) _ h a hmem)
        · have heq := mem_of_not_mem_removeDigit (x % 10) a (y :: ys) ha hmem
          rw [heq]
          exact List.mem_cons_self

private lemma P_of_hasDigits (k : ℕ)
    (h : hasDigits 128 (5 ^ k % M10) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = true) :
    OMA.S_oeis_a284670.P k := by
  ext d
  simp only [List.mem_toFinset, Finset.mem_range]
  constructor
  · intro hd
    exact Nat.digits_lt_base (by norm_num) hd
  · intro hd
    have hmem : d ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by
      interval_cases d <;> simp
    have hmod := hasDigits_sound 128 (5 ^ k % M10) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] h d hmem
    exact mem_digits_of_mem_digits_mod (5 ^ k) 128 d hmod

private def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
    if exp == 0 then 1 % m
    else
      let h := modPow fuel base (exp / 2) m
      let sq := (h * h) % m
      if exp % 2 == 0 then sq else (sq * base) % m

private lemma modPow_eq (fuel base exp m : ℕ) (hbound : exp < 2 ^ fuel) :
    modPow fuel base exp m = base ^ exp % m := by
  induction fuel generalizing exp with
  | zero =>
    have he0 : exp = 0 := by simpa using hbound
    subst he0
    simp [modPow]
  | succ f ih =>
    simp only [modPow]
    by_cases he0 : exp == 0
    · have h0 : exp = 0 := beq_iff_eq.mp he0
      subst h0
      simp
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      have hhalf : exp / 2 < 2 ^ f := by
        rw [pow_succ] at hbound
        omega
      rw [ih (exp / 2) hhalf]
      by_cases heven : exp % 2 == 0
      · simp only [heven, ↓reduceIte]
        have hmod : exp % 2 = 0 := beq_iff_eq.mp heven
        have hexp : exp = exp / 2 + exp / 2 := by omega
        calc
          (base ^ (exp / 2) % m * (base ^ (exp / 2) % m)) % m
              = (base ^ (exp / 2) * base ^ (exp / 2)) % m := (Nat.mul_mod _ _ m).symm
          _ = base ^ (exp / 2 + exp / 2) % m := by rw [← pow_add]
          _ = base ^ exp % m := by rw [← hexp]
      · simp only [heven, Bool.false_eq_true, ↓reduceIte]
        have hmod : exp % 2 = 1 := by
          have : exp % 2 ≠ 0 := by simpa using heven
          omega
        have hexp : exp = exp / 2 + exp / 2 + 1 := by omega
        calc
          (((base ^ (exp / 2) % m * (base ^ (exp / 2) % m)) % m) * base) % m
              = ((base ^ (exp / 2) * base ^ (exp / 2)) % m * base) % m := by
                rw [(Nat.mul_mod _ _ m).symm]
          _ = ((base ^ (exp / 2) * base ^ (exp / 2)) * base) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = base ^ (exp / 2 + exp / 2 + 1) % m := by rw [← pow_add, ← pow_succ]
          _ = base ^ exp % m := by rw [← hexp]

private def checkRun : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, v =>
    hasDigits 128 v [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] &&
    checkRun n ((25 * v) % M10)

private lemma checkRun_sound (n k v : ℕ) (hv : v = 5 ^ k % M10)
    (hc : checkRun n v = true) :
    ∀ i < n, OMA.S_oeis_a284670.P (k + 2 * i) := by
  induction n generalizing k v with
  | zero => intro i hi; omega
  | succ m ih =>
    simp only [checkRun, Bool.and_eq_true] at hc
    intro i hi
    cases i with
    | zero =>
      simpa [hv] using P_of_hasDigits k (by rw [← hv]; exact hc.1)
    | succ j =>
      have hv' : (25 * v) % M10 = 5 ^ (k + 2) % M10 := by
        rw [hv, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
            show 25 * 5 ^ k = 5 ^ (k + 2) by ring]
      have hrec := ih (k + 2) ((25 * v) % M10) hv' hc.2 j (by omega)
      convert hrec using 1
      omega

private def checkChunk (k0 n : ℕ) : Bool :=
  checkRun n (modPow 16 5 k0 M10)

private lemma checkChunk_sound (k0 n : ℕ) (hk0 : k0 < 2 ^ 16)
    (hc : checkChunk k0 n = true) :
    ∀ k, k0 ≤ k → k < k0 + 2 * n → k % 2 = k0 % 2 → OMA.S_oeis_a284670.P k := by
  intro k h1 h2 hpar
  have hdiv : ∃ i < n, k = k0 + 2 * i := ⟨(k - k0) / 2, by omega, by omega⟩
  obtain ⟨i, hi, rfl⟩ := hdiv
  exact checkRun_sound n k0 (modPow 16 5 k0 M10) (modPow_eq 16 5 k0 M10 hk0) hc i hi

private lemma chunk0 : checkChunk 11001 500 = true := by decide +kernel
private lemma chunk1 : checkChunk 12001 500 = true := by decide +kernel
private lemma chunk2 : checkChunk 13001 500 = true := by decide +kernel
private lemma chunk3 : checkChunk 14001 500 = true := by decide +kernel
private lemma chunk4 : checkChunk 15001 500 = true := by decide +kernel
private lemma chunk5 : checkChunk 16001 500 = true := by decide +kernel
private lemma chunk6 : checkChunk 17001 500 = true := by decide +kernel
private lemma chunk7 : checkChunk 18001 500 = true := by decide +kernel
private lemma chunk8 : checkChunk 19001 500 = true := by decide +kernel
private lemma chunk9 : checkChunk 20001 500 = true := by decide +kernel
private lemma chunk10 : checkChunk 21001 500 = true := by decide +kernel

end OMA_oeis_a284670_R1_H2_R1_H2_R1_H2_R1_H1

open OMA_oeis_a284670_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a284670_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hodd _
  have hpar : k % 2 = 1 := by obtain ⟨t, rfl⟩ := hodd; omega
  by_cases h0 : k < 12001
  · exact checkChunk_sound 11001 500 (by norm_num) chunk0 k (by omega) h0 (by omega)
  by_cases h1 : k < 13001
  · exact checkChunk_sound 12001 500 (by norm_num) chunk1 k (by omega) h1 (by omega)
  by_cases h2 : k < 14001
  · exact checkChunk_sound 13001 500 (by norm_num) chunk2 k (by omega) h2 (by omega)
  by_cases h3 : k < 15001
  · exact checkChunk_sound 14001 500 (by norm_num) chunk3 k (by omega) h3 (by omega)
  by_cases h4 : k < 16001
  · exact checkChunk_sound 15001 500 (by norm_num) chunk4 k (by omega) h4 (by omega)
  by_cases h5 : k < 17001
  · exact checkChunk_sound 16001 500 (by norm_num) chunk5 k (by omega) h5 (by omega)
  by_cases h6 : k < 18001
  · exact checkChunk_sound 17001 500 (by norm_num) chunk6 k (by omega) h6 (by omega)
  by_cases h7 : k < 19001
  · exact checkChunk_sound 18001 500 (by norm_num) chunk7 k (by omega) h7 (by omega)
  by_cases h8 : k < 20001
  · exact checkChunk_sound 19001 500 (by norm_num) chunk8 k (by omega) h8 (by omega)
  by_cases h9 : k < 21001
  · exact checkChunk_sound 20001 500 (by norm_num) chunk9 k (by omega) h9 (by omega)
  exact checkChunk_sound 21001 500 (by norm_num) chunk10 k (by omega) (by omega) (by omega)
