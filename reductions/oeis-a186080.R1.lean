import OMAStatements.S_oeis_a186080

/-!
# Decimal palindromic fourth powers, OEIS A186080

Classify roots with arbitrary two-digit ends separated by any number of zeros.
Write the root as a * 10^m + b with 10 ≤ a < 100, b < 100, and m ≥ 2.
For m ≥ 9 the five coefficients in the binomial expansion occupy disjoint
blocks. Matching the outer five decimal digits leaves the pairs (10,1) and
(11,11). In the second pair, the next blocks fail to match. The remaining
spacings are finite.

The family (10^j + 1)^4 is recorded in OEIS A056810 by Dmitry Kamenetsky.
The same entry gives Vladimir Shevelev's exclusion for digit sum three.
See https://oeis.org/A186080 and https://oeis.org/A056810.
Lean formalization by @catallactics with OpenAI Codex.
-/

namespace OMA.R_oeis_a186080_R1

open OMA.S_oeis_a186080

private lemma padded_block {m u v : ℕ} (hu : u < 10 ^ m) (hv : 0 < v) :
    Nat.digits 10 (u + 10 ^ m * v) = Nat.digitsAppend 10 m u ++ Nat.digits 10 v := by
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) u).2 hu
  unfold Nat.digitsAppend
  rw [Nat.digits_append_zeroes_append_digits (by decide) hv, Nat.add_sub_of_le hlen]

private lemma extend_block {m w u : ℕ} (hw : w ≤ m) (hu : u < 10 ^ w) :
    Nat.digitsAppend 10 m u = Nat.digitsAppend 10 w u ++ List.replicate (m - w) 0 := by
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) u).2 hu
  simp only [Nat.digitsAppend, List.append_assoc, ← List.replicate_add]
  congr 2
  omega

private lemma matching_ends {lo mid hi : List ℕ} {w : ℕ} (hl : w ≤ lo.length)
    (hh : w ≤ hi.length) (hp : (lo ++ mid ++ hi).reverse = lo ++ mid ++ hi) :
    hi.reverse.take w = lo.take w := by
  have h := congrArg (List.take w) hp
  simpa only [List.reverse_append, List.append_assoc,
    List.take_append_of_le_length (show w ≤ hi.reverse.length by simpa),
    List.take_append_of_le_length hl] using h

private lemma strip_ends {edge core : List ℕ}
    (hp : (edge ++ core ++ edge.reverse).reverse = edge ++ core ++ edge.reverse) :
    core.reverse = core := by
  have h : edge ++ core.reverse ++ edge.reverse = edge ++ core ++ edge.reverse := by
    simpa only [List.reverse_append, List.reverse_reverse, List.append_assoc] using hp
  exact List.append_cancel_left (List.append_cancel_right h)

/-- The two outer blocks of (11 * 10^m + 11)^4 are 14641. The next two
are 58564, whose first and last digits differ. -/
private lemma eleven_blocks {m : ℕ} (hm : 5 ≤ m) :
    ¬ IsPalindrome ((11 * 10 ^ m + 11) ^ 4) := by
  intro hp
  let q := 10 ^ m
  let z := List.replicate (m - 5) (0 : ℕ)
  let a := [1, 4, 6, 4, 1]
  let b := [4, 6, 5, 8, 5]
  have hq : 10 ^ 5 ≤ q := Nat.pow_le_pow_right (by decide) hm
  have hqpos : 0 < q := by positivity
  have ha : Nat.digits 10 14641 = a := by decide
  have hb : Nat.digits 10 58564 = b := by decide
  have pa : Nat.digitsAppend 10 m 14641 = a ++ z := by rw [Nat.digitsAppend, ha]; rfl
  have pb : Nat.digitsAppend 10 m 58564 = b ++ z := by rw [Nat.digitsAppend, hb]; rfl
  have expand : (11 * q + 11) ^ 4 =
      14641 + q * (58564 + q * (87846 + q * (58564 + q * 14641))) := by ring
  unfold IsPalindrome at hp
  rw [expand, padded_block (lt_of_lt_of_le (by decide : 14641 < 10 ^ 5) hq) (by positivity),
    padded_block (lt_of_lt_of_le (by decide : 58564 < 10 ^ 5) hq) (by positivity),
    padded_block (lt_of_lt_of_le (by decide : 87846 < 10 ^ 5) hq) (by positivity),
    padded_block (lt_of_lt_of_le (by decide : 58564 < 10 ^ 5) hq) (by decide),
    pa, pb, ha] at hp
  let mid := z ++ Nat.digitsAppend 10 m 87846
  have hc := strip_ends (edge := a ++ z) (core := b ++ mid ++ b) (by
    simpa only [mid, List.reverse_append, show a.reverse = a from rfl,
      show z.reverse = z from List.reverse_replicate, List.append_assoc] using hp)
  have bad := matching_ends (lo := b) (mid := mid) (hi := b) (w := 1)
    (by decide) (by decide) hc
  exact (by decide : b.reverse.take 1 ≠ b.take 1) bad

/-- In a palindrome the leading five-digit number equals the reversal
of the final five digits, with zeros kept inside the block. -/
private lemma end_five_value {n : ℕ} (hn : 100000 ≤ n) (hp : IsPalindrome n) :
    n / 10 ^ (Nat.log 10 n - 4) =
      n % 10 * 10000 + n / 10 % 10 * 1000 + n / 100 % 10 * 100 +
      n / 1000 % 10 * 10 + n / 10000 % 10 := by
  let e := Nat.log 10 n - 4
  have hl : 5 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by decide) hn
  have he : e + 4 = Nat.log 10 n := by dsimp [e]; omega
  have hmin : 10 ^ 4 ≤ n / 10 ^ e := (Nat.le_div_iff_mul_le (by positivity)).2 (by
    rw [← pow_add, Nat.add_comm 4 e, he]
    exact Nat.pow_log_le_self 10 (by omega))
  have hmax : n / 10 ^ e < 10 ^ 5 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
    rw [← pow_add, show 5 + e = Nat.log 10 n + 1 by omega]
    exact Nat.lt_pow_succ_log_self (by decide) n)
  have hlen : (Nat.digits 10 (n / 10 ^ e)).length = 5 := by
    have h₁ := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).2 hmin
    have h₂ := (Nat.digits_length_le_iff (by decide : 1 < 10) _).2 hmax
    omega
  have splitAt (j : ℕ) (hv : 0 < n / 10 ^ j) :
      Nat.digits 10 n = Nat.digitsAppend 10 j (n % 10 ^ j) ++ Nat.digits 10 (n / 10 ^ j) := by
    simpa only [Nat.mod_add_div] using
      (padded_block (Nat.mod_lt n (by positivity : 0 < 10 ^ j)) hv)
  have lowLen := Nat.length_digitsAppend (by decide : 1 < 10) 5
    (Nat.mod_lt n (by decide : 0 < 10 ^ 5))
  have heq : (Nat.digits 10 (n / 10 ^ e)).reverse = Nat.digitsAppend 10 5 (n % 100000) := calc
    _ = (Nat.digits 10 n).reverse.take 5 := by
      rw [splitAt e (by omega), List.reverse_append, List.take_append_of_le_length (by simp [hlen])]
      simp [hlen]
    _ = (Nat.digits 10 n).take 5 := congrArg (List.take 5) hp
    _ = _ := by
      rw [splitAt 5 (Nat.div_pos hn (by decide)), List.take_append_of_le_length lowLen.ge]
      rw [List.take_of_length_le lowLen.le]
      rfl
  have low : Nat.digitsAppend 10 5 (n % 100000) =
      [n % 10, n / 10 % 10, n / 100 % 10, n / 1000 % 10, n / 10000 % 10] := by
    apply Nat.injOn_ofDigits (by decide : 1 < 10) 5
    · exact Nat.mapsTo_digitsAppend (by decide : 1 < 10) 5 (Nat.mod_lt n (by decide))
    · constructor
      · rfl
      · simp [Nat.mod_lt]
    · simp only [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits,
        Nat.ofDigits_cons, Nat.ofDigits_nil]
      omega
  rw [low] at heq
  have val := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) heq
  simp only [List.reverse_reverse, Nat.ofDigits_digits, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_nil] at val
  change n / 10 ^ e = _
  omega
set_option maxHeartbeats 4000000 in
private lemma short_spacings {m a b : ℕ} (hm : 2 ≤ m) (hm' : m < 9)
    (ha : 10 ≤ a) (ha' : a < 100) (hb : b < 100)
    (hp : IsPalindrome ((a * 10 ^ m + b) ^ 4)) : a = 10 ∧ b = 1 := by
  have table : ∀ j : Fin 9, 2 ≤ j.val → ∀ x y : Fin 100, 10 ≤ x.val →
      let n := (x.val * 10 ^ j.val + y.val) ^ 4
      n / 10 ^ (Nat.log 10 n - 4) = n % 10 * 10000 + n / 10 % 10 * 1000 +
        n / 100 % 10 * 100 + n / 1000 % 10 * 10 + n / 10000 % 10 →
      (x.val = 10 ∧ y.val = 1) ∨ (5 ≤ j.val ∧ x.val = 11 ∧ y.val = 11) := by
    rintro ⟨j, hj⟩ hj'
    change 2 ≤ j at hj'
    dsimp only
    interval_cases j <;> decide +kernel
  have hroot : 1000 ≤ a * 10 ^ m + b := calc
    1000 = 10 * 10 ^ 2 := by decide
    _ ≤ a * 10 ^ m := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by decide) hm)
    _ ≤ _ := Nat.le_add_right _ _
  have hsize := (show 100000 ≤ 1000 ^ 4 by decide).trans (Nat.pow_le_pow_left hroot 4)
  rcases table ⟨m, hm'⟩ hm ⟨a, ha'⟩ ⟨b, hb⟩ ha (end_five_value hsize hp) with h | ⟨h5, rfl, rfl⟩
  · exact h
  · exact False.elim (eleven_blocks h5 hp)

set_option maxHeartbeats 4000000 in
private lemma outer_five_digits :
    ∀ a b : Fin 100, 10 ≤ a.val →
      (Nat.digits 10 (a.val ^ 4)).reverse.take 5 =
        (Nat.digitsAppend 10 9 (b.val ^ 4)).take 5 →
      (a.val = 10 ∧ b.val = 1) ∨ (a.val = 11 ∧ b.val = 11) := by decide +kernel

private lemma end_blocks {a b m : ℕ}
    (ha : 10 ≤ a) (ha' : a < 100) (hb : b < 100) (hm : 2 ≤ m)
    (hp : IsPalindrome ((a * 10 ^ m + b) ^ 4)) : a = 10 ∧ b = 1 := by
  by_cases hj : m < 9
  · exact short_spacings hm hj ha ha' hb hp
  have h9 : 9 ≤ m := by omega
  have ha99 : a ≤ 99 := by omega
  have hb99 : b ≤ 99 := by omega
  let q := 10 ^ m
  let c₀ := b ^ 4
  let c₁ := 4 * a * b ^ 3
  let c₂ := 6 * a ^ 2 * b ^ 2
  let c₃ := 4 * a ^ 3 * b
  let c₄ := a ^ 4
  have hq : 10 ^ 9 ≤ q := Nat.pow_le_pow_right (by decide) h9
  have h₀ : c₀ < 10 ^ 9 := calc
    _ ≤ 99 ^ 4 := Nat.pow_le_pow_left hb99 _
    _ < _ := by decide
  have h₁ : c₁ < 10 ^ 9 := calc
    _ ≤ 4 * 99 * 99 ^ 3 := by
      change 4 * a * b ^ 3 ≤ 4 * 99 * 99 ^ 3
      gcongr
    _ < _ := by decide
  have h₂ : c₂ < 10 ^ 9 := calc
    _ ≤ 6 * 99 ^ 2 * 99 ^ 2 := by
      change 6 * a ^ 2 * b ^ 2 ≤ 6 * 99 ^ 2 * 99 ^ 2
      gcongr
    _ < _ := by decide
  have h₃ : c₃ < 10 ^ 9 := calc
    _ ≤ 4 * 99 ^ 3 * 99 := by
      change 4 * a ^ 3 * b ≤ 4 * 99 ^ 3 * 99
      gcongr
    _ < _ := by decide
  have apos : 0 < a := by omega
  have hpos : 0 < c₄ := pow_pos apos _
  have hqpos : 0 < q := by positivity
  have expand : (a * 10 ^ m + b) ^ 4 =
      c₀ + q * (c₁ + q * (c₂ + q * (c₃ + q * c₄))) := by
    dsimp [c₀, c₁, c₂, c₃, c₄, q]
    ring
  have spread := hp
  unfold IsPalindrome at spread
  rw [expand, padded_block (h₀.trans_le hq) (by positivity),
    padded_block (h₁.trans_le hq) (by positivity),
    padded_block (h₂.trans_le hq) (by positivity),
    padded_block (h₃.trans_le hq) hpos, extend_block h9 h₀] at spread
  let mid := List.replicate (m - 9) 0 ++ Nat.digitsAppend 10 m c₁ ++
    Nat.digitsAppend 10 m c₂ ++ Nat.digitsAppend 10 m c₃
  have hi : 5 ≤ (Nat.digits 10 c₄).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) c₄).2 (Nat.pow_le_pow_left ha 4)
  have eqEnds := matching_ends (lo := Nat.digitsAppend 10 9 c₀) (mid := mid)
    (hi := Nat.digits 10 c₄)
    (by rw [Nat.length_digitsAppend (by decide) _ h₀]; decide) hi
    (by simpa only [mid, List.append_assoc] using spread)
  rcases outer_five_digits ⟨a, ha'⟩ ⟨b, hb⟩ ha eqEnds with h | ⟨rfl, rfl⟩
  · exact h
  · exact False.elim (eleven_blocks (by omega) hp)

/-- The digits of (10^j + 1)^4 are 1,4,6,4,1 with equal zero gaps. -/
theorem standard_family {j : ℕ} (hj : 0 < j) : IsPalindrome ((10 ^ j + 1) ^ 4) := by
  let q := 10 ^ j
  let z := List.replicate (j - 1) (0 : ℕ)
  have hq : 10 ≤ q := Nat.le_self_pow (by omega) 10
  have hpos : 0 < q := by positivity
  have expand : (q + 1) ^ 4 = 1 + q * (4 + q * (6 + q * (4 + q * 1))) := by ring
  have block (d : ℕ) (hd : 0 < d) (hd' : d < 10) : Nat.digitsAppend 10 j d = [d] ++ z := by
    rw [Nat.digitsAppend, Nat.digits_of_lt 10 d hd.ne' hd']
    rfl
  unfold IsPalindrome
  rw [expand, padded_block (lt_of_lt_of_le (by decide : 1 < 10) hq) (by positivity),
    padded_block (lt_of_lt_of_le (by decide : 4 < 10) hq) (by positivity),
    padded_block (lt_of_lt_of_le (by decide : 6 < 10) hq) (by positivity),
    padded_block (lt_of_lt_of_le (by decide : 4 < 10) hq) (by decide),
    block 1 (by decide) (by decide), block 4 (by decide) (by decide),
    block 6 (by decide) (by decide), show Nat.digits 10 1 = [1] from by decide]
  simp only [List.reverse_append, List.reverse_singleton,
    show z.reverse = z from List.reverse_replicate, List.append_assoc]

/-- Exact classification for every root with at most two digits at each end
and zeros in between. A trailing block can have a leading zero. -/
theorem palindromic_fourth_iff_end_blocks {a b m : ℕ}
    (ha : 10 ≤ a) (ha' : a < 100) (hb : b < 100) (hm : 2 ≤ m) :
    IsPalindrome ((a * 10 ^ m + b) ^ 4) ↔ a = 10 ∧ b = 1 := by
  refine ⟨end_blocks ha ha' hb hm, ?_⟩
  rintro ⟨rfl, rfl⟩
  simpa only [pow_succ'] using standard_family (j := m + 1) (by omega)

private lemma short_root (k : Fin 1000) (hk : 0 < k.val) (hp : IsPalindrome (k.val ^ 4)) :
    k.val = 1 ∨ k.val = 11 ∨ k.val = 101 := by
  have tab : ∀ d : Fin 1000, 0 < d.val →
      (Nat.digits 10 (d.val ^ 4)).reverse = Nat.digits 10 (d.val ^ 4) →
      d.val = 1 ∨ d.val = 11 ∨ d.val = 101 := by decide +kernel
  exact tab k hk hp

/-- After the first two digits are removed, a remainder of at least 100
means that some digit outside the two end blocks is nonzero. -/
def H1 : Prop :=
  ∀ k : ℕ, 100 ≤ k % 10 ^ (Nat.log 10 k - 1) → Odd (Nat.digits 10 (k ^ 4)).length →
    ¬ IsPalindrome (k ^ 4)

/-- For an even-length palindrome only roots divisible by eleven remain. -/
def H2 : Prop :=
  ∀ k : ℕ, 100 ≤ k % 10 ^ (Nat.log 10 k - 1) → 11 ∣ k →
    Even (Nat.digits 10 (k ^ 4)).length → ¬ IsPalindrome (k ^ 4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186080.main := by
  intro hOdd hEven k hk hp
  by_cases hsmall : k < 1000
  · rcases short_root ⟨k, hsmall⟩ hk hp with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨1, by decide, h⟩
    · exact Or.inr ⟨2, by decide, h⟩
  have hlog : 3 ≤ Nat.log 10 k := Nat.le_log_of_pow_le (by decide) (by omega)
  let m := Nat.log 10 k - 1
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hsplit : m + 1 = Nat.log 10 k := by dsimp [m]; omega
  by_cases hb : k % 10 ^ m < 100
  · have ha : 10 ≤ k / 10 ^ m := (Nat.le_div_iff_mul_le (by positivity)).2 (by
      rw [← pow_succ', hsplit]
      exact Nat.pow_log_le_self 10 hk.ne')
    have ha' : k / 10 ^ m < 100 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
      have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 10) k
      rw [← hsplit, pow_succ', pow_succ'] at hu
      simpa only [← Nat.mul_assoc] using hu)
    have repr : k = (k / 10 ^ m) * 10 ^ m + k % 10 ^ m := (Nat.div_add_mod' k _).symm
    obtain ⟨h₁, h₂⟩ := (palindromic_fourth_iff_end_blocks ha ha' hb hm).mp (repr ▸ hp)
    exact Or.inr ⟨m + 1, by omega, by simpa only [h₁, h₂, pow_succ'] using repr⟩
  have interior : 100 ≤ k % 10 ^ m := by omega
  rcases Nat.even_or_odd (Nat.digits 10 (k ^ 4)).length with h | h
  · have hd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hp) h
    exact False.elim (hEven k interior ((by decide : Nat.Prime 11).dvd_of_dvd_pow hd) h hp)
  · exact False.elim (hOdd k interior h hp)

end OMA.R_oeis_a186080_R1
