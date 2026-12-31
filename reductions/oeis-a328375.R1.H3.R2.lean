import OMAReductions.R_oeis_a328375_R1

/-!
# A328375: a sparse decimal sieve along arithmetic progressions

Source: https://oeis.org/A328375
Credit: @retiredrats
Following the suffix counting idea in the note of @wzwzwz9394:
-- Source: https://lefttosolve.com/p/oeis-a328375 (via LTS Wiki)

Take the leading 3r positions of a d-digit suffix, in r aligned blocks.
Among 5^(d-1) exponents at any fixed stride coprime to 5, at most
999^r can avoid all r windows when 5^d ≤ 1000^r ≤ 10^d. This bound is uniform
in the starting exponent b ≥ d and in the stride.

H1 supplies direct window certificates in the initial interval. H2 proves
the sieve. H3 asks for any remaining window after sieving at the scale of
the exponent. The count alone cannot eliminate isolated exceptions.
-/

namespace OMA.R_oeis_a328375_R1_H3_R2

open OMA.S_oeis_a328375 Finset

def H1 : Prop :=
  ∀ k : ℕ, 45000 < k → k ≤ 241608 → ∃ j : ℕ, 2^k / 10^j % 1000 = 777

def H2 : Prop :=
  ∀ d r b s : ℕ, 1 ≤ d → (5^d ≤ 1000^r ∧ 1000^r ≤ 10^d) → d ≤ b → s.Coprime 5 →
    ∃ E : Finset ℕ, #E ≤ 999^r ∧
      (∀ i ∈ E, ∀ j : ℕ, j < r →
        2^(b+s*i) / 10^(d-3*r+3*j) % 1000 ≠ 777) ∧
      ∀ i : ℕ, i < 5^(d-1) → i ∉ E → Has777 (b+s*i)

def H3 : Prop :=
  ∀ k : ℕ, 241608 < k →
    let r := Nat.log 1000 k
    let d := Nat.log 5 (1000^r)
    (∀ j : ℕ, j < r → 2^k / 10^(d-3*r+3*j) % 1000 ≠ 777) →
    ∃ t : ℕ, 2^k / 10^t % 1000 = 777

-- Window-to-digits argument adapted from @manolosake.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7db7ec1226dd53090e3b410d392b3333c903d2d/reductions/oeis-a328375.R1.H3.R1.lean
theorem low_three (n : ℕ) (h : n % 1000 = 777) :
    Nat.digits 10 n = [7, 7, 7] ++ Nat.digits 10 (n / 10 / 10 / 10) := by
  have h₀ : n % 10 = 7 := by omega
  have h₁ : n / 10 % 10 = 7 := by omega
  have h₂ : n / 10 / 10 % 10 = 7 := by omega
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show n ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show n / 10 ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show n / 10 / 10 ≠ 0 by omega),
      h₀, h₁, h₂]
  rfl

theorem window_in_digits (j n : ℕ) (h : n / 10 ^ j % 1000 = 777) :
    [7, 7, 7] <:+: Nat.digits 10 n := by
  induction j generalizing n with
  | zero =>
    rw [low_three n (by simpa using h)]
    exact List.infix_append_left
  | succ j ih =>
    have hn : n ≠ 0 := by
      rintro rfl
      simp at h
    have h' : n / 10 / 10 ^ j % 1000 = 777 := by
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h
    obtain ⟨pre, post, hp⟩ := ih (n / 10) h'
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    exact ⟨n % 10 :: pre, post, congrArg (List.cons (n % 10)) hp⟩

theorem hit (k j : ℕ) (h : 2^k / 10^j % 1000 = 777) : Has777 k := by
  simpa [Has777] using (window_in_digits j (2^k) h).reverse

theorem main : H1 → H2 → H3 → OMA.R_oeis_a328375_R1.H3 := by
  intro h₁ h₂ h₃ k hk
  by_cases small : k ≤ 241608
  · obtain ⟨j,h⟩ := h₁ k hk small
    exact hit k j h
  let r := Nat.log 1000 k
  let d := Nat.log 5 (1000^r)
  have hr : 1 ≤ r := Nat.le_log_of_pow_le (by decide) (by omega : 1000^1 ≤ k)
  have hr' : 3*r ≤ d := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) r
  have hd : 1 ≤ d := by omega
  have budget : 5^d ≤ 1000^r ∧ 1000^r ≤ 10^d := by
    refine ⟨Nat.pow_log_le_self _ (by positivity),?_⟩
    have hi := Nat.pow_le_pow_right (by decide : 0 < 10) hr'
    rw [pow_mul] at hi
    exact hi
  have hl : d ≤ k := (Nat.log_lt_self _ (by positivity : 1000^r ≠ 0)).le.trans
    (Nat.pow_log_le_self _ (by omega))
  obtain ⟨E,_,avoid,ok⟩ := h₂ d r k 1 hd budget hl (by decide)
  by_cases e : 0 ∈ E
  · have h : ∀ j : ℕ, j < r → 2^k / 10^(d-3*r+3*j) % 1000 ≠ 777 := by
      simpa only [mul_zero,add_zero] using avoid 0 e
    obtain ⟨t,ht⟩ := h₃ k (by omega) h
    exact hit k t ht
  · simpa using ok 0 (by positivity) e

end OMA.R_oeis_a328375_R1_H3_R2
