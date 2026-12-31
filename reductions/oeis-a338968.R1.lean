import OMAStatements.S_oeis_a338968

-- Reduction oeis-a338968.R1 of A338968: a(n) is the largest prime whose decimal expansion consists of the concatenation of a 1-digit prime, a 2-digit prime, a 3-digit pri
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The order-theoretic part of the conjecture is proved here: with blocks of fixed lengths, the
concatenation is monotone blockwise (`cat_le`: every k-digit prime is at most `L k`, and `L k` is
a k-digit prime by Bertrand), so the greatest element of `S n` is `L 1 ... L (n-1) q` with `q` the
largest admissible last block; it begins with `L 1 = 7`; and `n = 1, 2` are settled by `7`, `797`.
What remains are the two genuinely arithmetic inputs, for every `n ≥ 3`:
* `H1`: some n-digit prime `q` makes `L 1 ... L (n-1) q` prime (existence of `a(n)`);
* `H2`: the full concatenation `L 1 ... L n` is composite (so the last block is `< L n`).
-/

namespace OMA.R_oeis_a338968_R1

open OMA.S_oeis_a338968

theorem len_digits (m x : ℕ) (h1 : 10 ^ m ≤ x) (h2 : x < 10 ^ (m + 1)) :
    (Nat.digits 10 x).length = m + 1 := by
  have hx : x ≠ 0 := by have := Nat.one_le_pow m 10 (by norm_num); omega
  rw [Nat.length_digits 10 x (by norm_num) hx]
  congr 1
  exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2

theorem cat_step (f : ℕ → ℕ) (m : ℕ) (h1 : 10 ^ m ≤ f (m + 1)) (h2 : f (m + 1) < 10 ^ (m + 1)) :
    cat ((List.range' 1 (m + 1)).map f) = cat ((List.range' 1 m).map f) * 10 ^ (m + 1) + f (m + 1) := by
  rw [List.range'_concat, List.map_append, cat, List.foldl_append]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  have e : 1 + 1 * m = m + 1 := by ring
  rw [e, len_digits m _ h1 h2]
  simp [cat]

theorem L_spec (k : ℕ) (hk : 1 ≤ k) : (L k).Prime ∧ 10 ^ (k - 1) ≤ L k ∧ L k < 10 ^ k ∧
    ∀ p, p.Prime → p < 10 ^ k → p ≤ L k := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (10 ^ (k - 1)) (by positivity)
  have h10 : 2 * 10 ^ (k - 1) < 10 ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ]; have := Nat.one_le_pow j 10 (by norm_num); omega
  have hpk : p ≤ 10 ^ k - 1 := by omega
  have hL : (L k).Prime := Nat.findGreatest_spec (P := Nat.Prime) hpk hp
  have hpL : p ≤ L k := Nat.le_findGreatest hpk hp
  have hLle : L k ≤ 10 ^ k - 1 := Nat.findGreatest_le _
  have hpos : 0 < 10 ^ k := by positivity
  refine ⟨hL, by omega, by omega, fun q hq hq2 => Nat.le_findGreatest (by omega) hq⟩

theorem lead_digit (c k r : ℕ) (hc : 0 < c) (hr : r < 10 ^ k) :
    (Nat.digits 10 (c * 10 ^ k + r)).getLast? = (Nat.digits 10 c).getLast? := by
  induction k generalizing r with
  | zero => simp at hr; subst hr; simp
  | succ k ih =>
    have hpos : 0 < c * 10 ^ (k + 1) + r := by positivity
    rw [Nat.digits_def' (by norm_num) hpos]
    have h1 : (c * 10 ^ (k + 1) + r) / 10 = c * 10 ^ k + r / 10 := by
      rw [pow_succ, show c * (10 ^ k * 10) + r = 10 * (c * 10 ^ k) + r by ring,
        Nat.mul_add_div (by norm_num)]
    have h2 : r / 10 < 10 ^ k := by rw [pow_succ] at hr; omega
    rw [h1]
    have hne : Nat.digits 10 (c * 10 ^ k + r / 10) ≠ [] := by
      rw [Nat.digits_ne_nil_iff_ne_zero]; positivity
    rw [← ih _ h2]
    generalize Nat.digits 10 (c * 10 ^ k + r / 10) = l at hne ⊢
    cases l with
    | nil => exact absurd rfl hne
    | cons a l => simp [List.getLast?_cons_cons]

theorem cat_append (l : List ℕ) (m x : ℕ) (h1 : 10 ^ m ≤ x) (h2 : x < 10 ^ (m + 1)) :
    cat (l ++ [x]) = cat l * 10 ^ (m + 1) + x := by
  rw [cat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [len_digits m _ h1 h2]
  simp [cat]

theorem cat_le (f : ℕ → ℕ) (m : ℕ)
    (hf : ∀ k, 1 ≤ k → k ≤ m → (f k).Prime ∧ 10 ^ (k - 1) ≤ f k ∧ f k < 10 ^ k) :
    cat ((List.range' 1 m).map f) ≤ cat ((List.range' 1 m).map L) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfm := hf (m + 1) (by omega) le_rfl
    have hLm := L_spec (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hfm hLm
    rw [cat_step f m hfm.2.1 hfm.2.2, cat_step L m hLm.2.1 hLm.2.2.1]
    have h1 := ih (fun k hk hkm => hf k hk (by omega))
    have h2 := hLm.2.2.2 _ hfm.1 hfm.2.2
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2

theorem catL_pos_lead (m : ℕ) (hm : 1 ≤ m) : 0 < cat ((List.range' 1 m).map L) ∧
    (Nat.digits 10 (cat ((List.range' 1 m).map L))).getLast? = (Nat.digits 10 (L 1)).getLast? := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hLm := L_spec (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hLm
    rw [cat_step L m hLm.2.1 hLm.2.2.1]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [cat]; exact hLm.1.pos
    · obtain ⟨ih1, ih2⟩ := ih h0
      refine ⟨by positivity, ?_⟩
      rw [lead_digit _ _ _ ih1 hLm.2.2.1, ih2]

theorem key (m q : ℕ) (hq : q.Prime) (hq1 : 10 ^ m ≤ q) (hq2 : q < 10 ^ (m + 1))
    (hN : (cat ((List.range' 1 m).map L ++ [q])).Prime)
    (hmax : ∀ q', q'.Prime → 10 ^ m ≤ q' → q' < 10 ^ (m + 1) →
      (cat ((List.range' 1 m).map L ++ [q'])).Prime → q' ≤ q) :
    IsGreatest (S (m + 1)) (cat ((List.range' 1 m).map L ++ [q])) := by
  constructor
  · refine ⟨hN, fun k => if k = m + 1 then q else L k, ?_, ?_⟩
    · intro k hk hkm
      by_cases h : k = m + 1
      · subst h; simpa using ⟨hq, hq1, hq2⟩
      · simp only [h, if_false]
        exact ⟨(L_spec k hk).1, (L_spec k hk).2.1, (L_spec k hk).2.2.1⟩
    · rw [cat_step _ m (by simpa using hq1) (by simpa using hq2), cat_append _ m q hq1 hq2]
      simp only [if_true]
      congr 3
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range'_1] at hk
      simp only [show k ≠ m + 1 by omega, if_false]
  · rintro N ⟨hNp, f, hf, rfl⟩
    have hfm := hf (m + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at hfm
    rw [cat_step f m hfm.2.1 hfm.2.2] at hNp ⊢
    rw [cat_append _ m q hq1 hq2]
    have hle := cat_le f m (fun k hk hkm => hf k hk (by omega))
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have : (cat ((List.range' 1 m).map f) + 1) * 10 ^ (m + 1) ≤ cat ((List.range' 1 m).map L) * 10 ^ (m + 1) :=
        Nat.mul_le_mul_right _ hlt
      nlinarith
    · rw [heq] at hNp ⊢
      have := hmax (f (m + 1)) hfm.1 hfm.2.1 hfm.2.2 (by rwa [cat_append _ m _ hfm.2.1 hfm.2.2])
      omega

theorem L1 : L 1 = 7 := by
  have h := L_spec 1 le_rfl
  have h7 := h.2.2.2 7 (by norm_num) (by norm_num)
  obtain ⟨hp, -, hlt, -⟩ := h
  interval_cases hL : L 1 <;> first | rfl | (norm_num at hp)

theorem L2 : L 2 = 97 := by
  have h := L_spec 2 (by norm_num)
  have h7 := h.2.2.2 97 (by norm_num) (by norm_num)
  obtain ⟨hp, -, hlt, -⟩ := h
  interval_cases hL : L 2 <;> first | rfl | (norm_num at hp)

/-- Existence: for every `n ≥ 3` some `n`-digit prime `q` makes `L 1 ... L (n-1) q` prime. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ q : ℕ, q.Prime ∧ 10 ^ (n - 1) ≤ q ∧ q < 10 ^ n ∧
      (cat ((List.range' 1 (n - 1)).map L ++ [q])).Prime

/-- Compositeness: for every `n ≥ 3` the concatenation `L 1 ... L n` is not prime. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ¬ (cat ((List.range' 1 (n - 1)).map L ++ [L n])).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338968.main := by
  intro H1 H2

  have part2 : ∀ n : ℕ, 3 ≤ n → ∃ q : ℕ, q.Prime ∧ 10 ^ (n - 1) ≤ q ∧ q < L n ∧
      IsGreatest (S n) (cat ((List.range' 1 (n - 1)).map L ++ [q])) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    obtain ⟨q0, hq0, hq01, hq02, hq0N⟩ := H1 (m + 1) hn
    simp only [Nat.add_sub_cancel] at hq01 hq0N
    have hLs := L_spec (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hLs
    let P : ℕ → Prop := fun q' => q'.Prime ∧ 10 ^ m ≤ q' ∧
      (cat ((List.range' 1 m).map L ++ [q'])).Prime
    have hP0 : P q0 := ⟨hq0, hq01, hq0N⟩
    have hq0le : q0 ≤ 10 ^ (m + 1) - 1 := by omega
    set q := Nat.findGreatest P (10 ^ (m + 1) - 1) with hqdef
    have hPq : P q := Nat.findGreatest_spec hq0le hP0
    have hqle : q ≤ 10 ^ (m + 1) - 1 := Nat.findGreatest_le _
    have hpos : 0 < 10 ^ (m + 1) := by positivity
    have hq2 : q < 10 ^ (m + 1) := by omega
    have hqL : q ≤ L (m + 1) := hLs.2.2.2 q hPq.1 hq2
    have hqne : q ≠ L (m + 1) := by
      intro h
      have := H2 (m + 1) hn
      simp only [Nat.add_sub_cancel] at this
      rw [← h] at this
      exact this hPq.2.2
    refine ⟨q, hPq.1, hPq.2.1, lt_of_le_of_ne hqL hqne, ?_⟩
    exact key m q hPq.1 hPq.2.1 hq2 hPq.2.2 (fun q' h1 h2 h3 h4 =>
      Nat.le_findGreatest (by omega) ⟨h1, h2, h4⟩)
  refine ⟨?_, part2⟩
  intro n hn
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · refine ⟨7, ?_, by norm_num⟩
    have := key 0 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num [cat])
      (fun q' h1 h2 h3 h4 => by
        have := (L_spec 1 le_rfl).2.2.2 q' h1 (by simpa using h3); rwa [L1] at this)
    simpa [cat] using this
  · have h797 : cat ((List.range' 1 1).map L ++ [97]) = 797 := by
      rw [cat_append _ 1 97 (by norm_num) (by norm_num)]; simp [cat, L1]
    refine ⟨797, ?_, by norm_num⟩
    have := key 1 97 (by norm_num) (by norm_num) (by norm_num) (by rw [h797]; norm_num)
      (fun q' h1 h2 h3 h4 => by
        have := (L_spec 2 (by norm_num)).2.2.2 q' h1 (by simpa using h3); rwa [L2] at this)
    rwa [h797] at this
  · obtain ⟨q, hq, hq1, hq2, hG⟩ := part2 n h3
    refine ⟨_, hG, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hq1 hq2 ⊢
    have hLs := L_spec (m + 1) (by omega)
    rw [cat_append _ m q hq1 (by simp at hLs; omega)]
    obtain ⟨h1, h2⟩ := catL_pos_lead m (by omega)
    rw [lead_digit _ _ _ h1 (by simp at hLs; omega), h2, L1]
    norm_num

end OMA.R_oeis_a338968_R1
