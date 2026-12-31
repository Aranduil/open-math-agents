import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1

-- Reduction OeisA259667.conjecture_1.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step OeisA259667.conjecture_1.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @Palmer-LOL

namespace OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Write k as 5 + 2 * 3^v * w or as 2 * 3^v * w - 1 with 3 ∤ w. Instead of
bounding k, use an entire block of v+1 digits starting at position v+1.
Put P = 3^(v+1), u = (4^(3^v)-1)/P and n = 2^k-1.
The first P-block is 31 mod P or (P-1)/2. For the next block b,
  b = 31/P + 32*u*w mod P     or     2*b+1 = u*w mod P.
In particular the carry 31/P matters at v = 2. Both filters are affine in w.

For each fixed v, only 2^v out of 2*3^v unit classes mod P can pass
either respective filter. Indeed u is a unit, the last ternary digit of b
has just one permitted value (the other comes from w divisible by 3),
and each of the v remaining digits has two choices. The statements below
only ask for a 2 in the quotient above both blocks for these survivors.
The integer c records the exact terms of order at least two.
-/

/-- Upper quotient for the class 5 modulo 18. -/
def H1 : Prop :=
  ∀ v w u c : ℕ,
    let P := 3 ^ (v + 1)
    2 ≤ v → ¬ 3 ∣ w → 600 < 5 + 2 * 3^v * w →
    4 ^ 3^v = 1 + P*u → u % 9 = 7 →
    (∀ i < v+1, (31/P + 32*u*w) / 3^i % 3 ≠ 2) →
    (1 + P*u)^w = 1 + P * (u*w + P*c) →
    ∃ i : ℕ, ((31/P + 32*u*w)/P + 32*c) / 3^i % 3 = 2

/-- Upper quotient for the class minus one modulo 18. -/
def H2 : Prop :=
  ∀ v w u b c : ℕ,
    let P := 3 ^ (v + 1)
    2 ≤ v → ¬ 3 ∣ w → 601 < 2 * 3^v * w →
    4 ^ 3^v = 1 + P*u → u % 9 = 7 →
    b < P → (2*b+1) % P = u*w % P →
    (∀ i < v+1, b / 3^i % 3 ≠ 2) →
    (1 + P*u)^w = 1 + P * (u*w + P*c) →
    ∃ i : ℕ, (u*w + P*c) / (2*P) / 3^i % 3 = 2

lemma second_digit {x d i : ℕ} (hi : i < d) :
    x % 3 ^ d / 3 ^ i % 3 = x / 3 ^ i % 3 := by
  have hd := Nat.pow_dvd_pow 3 (show i + 1 ≤ d by omega)
  rw [pow_succ] at hd
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

lemma plus_div {P u w c n : ℕ} (hp : 0 < P)
    (hn : n + 1 = 32 * (1 + P * (u*w + P*c))) :
    n / P = 31 / P + 32*u*w + P*(32*c) := by
  have e : n = 31 + P * (32*u*w + P*(32*c)) := by
    apply Nat.add_right_cancel (m := 1)
    rw [hn]
    ring
  rw [e, Nat.add_mul_div_left _ _ hp, add_assoc]

lemma minus_div {P Q n : ℕ} (hp : 0 < P) (hn : 2 * n + 1 = P * Q) :
    2 * (n / P) + 1 = Q := by
  have e : 2 * (n % P) + 1 + P * (2 * (n / P)) = P * Q := by
    rw [← hn]
    calc
      _ = 2 * (n % P + P * (n / P)) + 1 := by ring
      _ = _ := by rw [Nat.mod_add_div]
  have d : P ∣ 2 * (n % P) + 1 :=
    (Nat.dvd_add_iff_left (dvd_mul_right P (2 * (n / P)))).mpr ⟨Q, e⟩
  have bound := Nat.mod_lt n hp
  have r := Nat.eq_of_dvd_of_lt_two_mul (by omega) d (by omega)
  apply Nat.mul_left_cancel hp
  rw [← e, r]
  ring

lemma minus_mod {P u w c x : ℕ} (e : 2*x+1=u*w+P*c) :
    (2*(x % P)+1) % P = u*w % P := by
  have h : 2*x + 1 = 2*(x%P)+1 + P*(2*(x/P)) := by
    calc
      _ = 2*(x%P+P*(x/P))+1 := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have k := congrArg (fun a => a % P) (h.symm.trans e)
  simpa only [Nat.add_mul_mod_self_left] using k

lemma minus_top {P Q x : ℕ} (e : 2*x + 1 = Q) :
    Q / (2 * P) = x / P := by
  rw [← Nat.div_div_eq_div_mul, ← e, show (2*x+1) / 2 = x by omega]

lemma gap_factor (j : ℕ) (hj : j ≠ 0) :
    ∃ v w : ℕ, 2 ≤ v ∧ ¬ 3 ∣ w ∧ 18*j = 2*3^v*w := by
  obtain ⟨d, w, hw, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj 3 (by decide)
  refine ⟨d+2, w, by omega, hw, ?_⟩
  rw [he, pow_add]
  ring

-- Reuse the binomial and ternary digit lemmas from the merged reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/419ceb724ed00e7ac0a51cdead06181ebe917668/reductions/OeisA259667.conjecture_1.R1.H2.R1.lean
open OMA.R_OeisA259667_conjecture_1_R1_H2_R1

lemma expansion (v w : ℕ) (hv : 2 ≤ v) :
    ∃ u c : ℕ, 4 ^ 3^v = 1 + 3^(v+1) * u ∧ u % 9 = 7 ∧
      (1 + 3^(v+1) * u)^w = 1 + 3^(v+1) * (u*w + 3^(v+1)*c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
  obtain ⟨u, hu, hu9⟩ := four_pow_three_pow_succ d
  obtain ⟨c, hc⟩ := one_add_pow (3^(d+2) * u) w
  refine ⟨u, u^2*c, hu, hu9, ?_⟩
  change (1 + 3^(d+2)*u)^w = 1 + 3^(d+2) * (u*w + 3^(d+2)*(u^2*c))
  rw [hc]
  ring

lemma skip_block {x : ℕ} (h : ∀ i : ℕ, x / 3^i % 3 ≠ 2) (d : ℕ) :
    ∀ i : ℕ, x / 3^d / 3^i % 3 ≠ 2 := by
  intro i
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  exact h (d+i)

lemma filter_tail (h1 : H1) (h2 : H2) (k : ℕ) (lo : 600 < k)
    (hk : k % 18 = 5 ∨ k % 18 = 17)
    (good : ∀ i : ℕ, (2^k-1) / 3^i % 3 ≠ 2) : False := by
  let n := 2^k - 1
  have hn : n + 1 = 2^k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  rcases hk with hk | hk
  · obtain ⟨v, w, hv, hw, hgap⟩ := gap_factor (k / 18) (by omega)
    have he : k = 5 + 2 * 3^v * w := by omega
    let P := 3^(v+1)
    have hp : 0 < P := by unfold P; positivity
    obtain ⟨u, c, hu, hu9, hc⟩ := expansion v w hv
    have hn' : n + 1 = 32 * (1 + P * (u*w + P*c)) := by
      rw [hn, he, pow_add, pow_mul, pow_mul, show (2:ℕ)^2 = 4 by decide, hu, hc]
      rfl
    have hdiv := plus_div hp hn'
    have mid : ∀ i < v+1, (31/P + 32*u*w) / 3^i % 3 ≠ 2 := by
      intro i hi
      rw [← second_digit hi, ← Nat.add_mul_mod_self_left _ P (32*c), ← hdiv,
        second_digit hi]
      exact skip_block good (v+1) i
    obtain ⟨i, hi⟩ := h1 v w u c hv hw (by omega) hu hu9 mid hc
    have high : n / P / P / 3^i % 3 ≠ 2 :=
      skip_block (skip_block good (v+1)) (v+1) i
    rw [hdiv, Nat.add_mul_div_left _ _ hp] at high
    exact high hi
  · obtain ⟨v, w, hv, hw, hgap⟩ := gap_factor (k / 18 + 1) (by omega)
    have he : k + 1 = 2 * 3^v * w := by omega
    let P := 3^(v+1)
    have hp : 0 < P := by unfold P; positivity
    obtain ⟨u, c, hu, hu9, hc⟩ := expansion v w hv
    have hn' : 2*n + 1 = P * (u*w + P*c) := by
      have e : 2*(n+1) = 1 + P * (u*w + P*c) := by
        rw [hn, ← pow_succ', he, pow_mul, pow_mul, show (2:ℕ)^2 = 4 by decide, hu, hc]
      omega
    have hdiv := minus_div hp hn'
    have mid : ∀ i < v+1, n / P % P / 3^i % 3 ≠ 2 := by
      intro i hi
      rw [second_digit hi]
      exact skip_block good (v+1) i
    obtain ⟨i, hi⟩ := h2 v w u (n/P%P) c hv hw (by omega) hu hu9
      (Nat.mod_lt _ hp) (minus_mod hdiv) mid hc
    rw [minus_top hdiv] at hi
    exact skip_block (skip_block good (v+1)) (v+1) i hi

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k lo hk ha
  exfalso
  apply filter_tail h1 h2 k lo hk
  intro i hi
  exact (odd_and_no_two ha (by omega)).2 (two_mem_digits i _ hi)

end OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1
