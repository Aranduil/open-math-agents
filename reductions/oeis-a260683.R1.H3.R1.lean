import OMAReductions.R_oeis_a260683_R1
import Mathlib.Data.Nat.Digits.Lemmas

namespace OMA.R_oeis_a260683_R1_H3_R1

-- Two exponential equations for a short base-three tail with coefficients zero or one.
-- The coefficients 3 and 4 are respectively the ternary prefixes 10 and 11.
def H1 : Prop :=
  ∀ k e : ℕ, 12 < k →
    k % 4374 ∈ ({2018, 2070, 2094, 2130, 2184, 2186, 2202, 2288, 2322, 2330, 2342,
      2346, 2450, 2454, 2456, 2486, 2492, 2502, 2504, 2580, 2592, 2718, 2762, 2774,
      2904, 2936, 2942, 2972, 2988, 2996, 3080, 3132} : Finset ℕ) →
    (∀ i : ℕ, 8 ≤ i → i < 14 →
      (2 ^ (k % 3188646) % 3 ^ 14) / 3 ^ i % 3 ≠ 2) →
    ∀ tail : List ℕ, tail.length ≤ e → (∀ d ∈ tail, d ≤ 1) →
      2 ^ k ≠ 3 ^ e * 3 + Nat.ofDigits 3 tail

def H2 : Prop :=
  ∀ k e : ℕ, 12 < k →
    k % 4374 ∈ ({2018, 2070, 2094, 2130, 2184, 2186, 2202, 2288, 2322, 2330, 2342,
      2346, 2450, 2454, 2456, 2486, 2492, 2502, 2504, 2580, 2592, 2718, 2762, 2774,
      2904, 2936, 2942, 2972, 2988, 2996, 3080, 3132} : Finset ℕ) →
    (∀ i : ℕ, 8 ≤ i → i < 14 →
      (2 ^ (k % 3188646) % 3 ^ 14) / 3 ^ i % 3 ≠ 2) →
    ∀ tail : List ℕ, tail.length ≤ e → (∀ d ∈ tail, d ≤ 1) →
      2 ^ k ≠ 3 ^ e * 4 + Nat.ofDigits 3 tail

lemma mem_of_getD_two (l : List ℕ) (i : ℕ) (h : l.getD i 0 = 2) : 2 ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      rw [List.getD_cons_zero] at h
      exact List.mem_cons.mpr (Or.inl h.symm)
    | succ i =>
      rw [List.getD_cons_succ] at h
      exact List.mem_cons.mpr (Or.inr (ih i h))

lemma mem_of_digit_two (x i : ℕ) (h : x / 3 ^ i % 3 = 2) : 2 ∈ Nat.digits 3 x :=
  mem_of_getD_two _ i ((Nat.getD_digits x i (by decide : 2 ≤ 3)).trans h)

-- The modular-period argument follows @Haruzame0, who used it for the first set of
-- residues in https://github.com/lefttosolve2/open-math-agents/pull/132743.
lemma period : 2 ^ 3188646 % 3 ^ 14 = 1 := by
  rw [show (3188646 : ℕ) = 4374 * 729 by decide, pow_mul, Nat.pow_mod]
  decide +kernel

lemma reduce_suffix (k : ℕ) : 2 ^ k % 3 ^ 14 = 2 ^ (k % 3188646) % 3 ^ 14 := by
  conv_lhs => rw [← Nat.div_add_mod k 3188646, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (2 ^ 3188646), period, one_pow]
  simp

lemma digit_mod (x i : ℕ) (hi : i < 14) :
    x / 3 ^ i % 3 = (x % 3 ^ 14) / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 3 ^ 14 := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 3 ^ 14),
    Nat.mod_mod_of_dvd x hd]

lemma top_pair (x : ℕ) (hx : 3 ≤ x) : ∃ e : ℕ, 3 ≤ x / 3 ^ e ∧ x / 3 ^ e < 9 := by
  induction x using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 9
    · exact ⟨0, by simpa using hx, by simpa using hn⟩
    · obtain ⟨e, hlo, hhi⟩ := ih (n / 3) (Nat.div_lt_self (by omega) (by decide)) (by omega)
      have he : n / 3 ^ (e + 1) = (n / 3) / 3 ^ e := by
        rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm (3 ^ e) 3]
      exact ⟨e + 1, by simpa only [he] using hlo, by simpa only [he] using hhi⟩

theorem main : H1 → H2 → OMA.R_oeis_a260683_R1.H3 := by
  intro h10 h11 k hk hr
  unfold OMA.S_oeis_a260683.a260683
  apply List.count_pos_iff.mpr
  by_contra hnone
  let x : ℕ := 2 ^ k
  have hx : 3 ≤ x := by
    have h : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h
    change 3 ≤ 2 ^ k
    omega
  have hn : 2 ∉ Nat.digits 3 x := hnone
  have hs (i : ℕ) (_hlo : 8 ≤ i) (hhi : i < 14) :
      (2 ^ (k % 3188646) % 3 ^ 14) / 3 ^ i % 3 ≠ 2 := by
    intro hd
    apply hn
    apply mem_of_digit_two x i
    change 2 ^ k / 3 ^ i % 3 = 2
    rwa [digit_mod _ i hhi, reduce_suffix]
  obtain ⟨e, hlo, hhi⟩ := top_pair x hx
  have hsecond : x / 3 ^ e % 3 ≠ 2 := fun h => hn (mem_of_digit_two x e h)
  have hfirst : (x / 3 ^ e) / 3 % 3 ≠ 2 := by
    intro h
    apply hn
    apply mem_of_digit_two x (e + 1)
    simpa only [Nat.div_div_eq_div_mul, pow_succ] using h
  have hcases : x / 3 ^ e = 3 ∨ x / 3 ^ e = 4 := by omega
  let tail := (Nat.digits 3 x).take e
  have hlen : tail.length ≤ e := by
    simp only [tail, List.length_take]
    omega
  have hbits : ∀ d ∈ tail, d ≤ 1 := by
    intro d hd
    have hdFull : d ∈ Nat.digits 3 x := by
      have hm := List.mem_append_left ((Nat.digits 3 x).drop e) hd
      simpa only [tail, List.take_append_drop] using hm
    have hdlt := Nat.digits_lt_base (by decide : 1 < 3) hdFull
    have hdne : d ≠ 2 := fun heq => hn (heq ▸ hdFull)
    omega
  have hsplit : x = 3 ^ e * (x / 3 ^ e) + Nat.ofDigits 3 tail := by
    change x = 3 ^ e * (x / 3 ^ e) + Nat.ofDigits 3 ((Nat.digits 3 x).take e)
    rw [← Nat.self_mod_pow_eq_ofDigits_take e x (by decide : 2 ≤ 3), Nat.add_comm,
        Nat.mod_add_div]
  rcases hcases with h | h
  · exact h10 k e hk hr hs tail hlen hbits (by simpa only [h] using hsplit)
  · exact h11 k e hk hr hs tail hlen hbits (by simpa only [h] using hsplit)

end OMA.R_oeis_a260683_R1_H3_R1
