import OMAReductions.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1

-- Reduction harshad-quotient-sequences-from-one-terminate.R1.H3.R1.H1.R1 of step harshad-quotient-sequences-from-one-terminate.R1.H3.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R1

open OMA.S_harshad_quotient_sequences_from_one_terminate

/-!
A gap argument for digit-sum quotient sequences.

For each b and K there is a uniform bound on the number of consecutive
terms of digit sum at most K on a hypothetical infinite branch from 1.
We work more generally with arbitrary bounded multipliers which share a
divisor q > 1 coprime to b. Stripping trailing zeros from a long product
leaves a large integer because it is divisible by a high power of q.
If the digit sum is small this integer has an internal block of zeros.
Splitting at that block saves at least one unit of digit sum for a whole
interval of subsequent products. This makes induction possible.

The remaining steps ask for bounds on finite prefixes only.
-/

private theorem sum_shift {b : ℕ} (hb : 1 < b) (r m : ℕ) :
    digitSum b (b ^ r * m) = digitSum b m := by
  by_cases hm : m = 0
  · simp [hm]
  unfold digitSum
  rw [Nat.digits_base_pow_mul hb (by omega : 0 < m)]
  simp

private theorem sum_split {b : ℕ} (hb : 1 < b) {r x y : ℕ}
    (hx : x < b ^ r) :
    digitSum b (x + b ^ r * y) = digitSum b x + digitSum b y := by
  have split : ∀ m n : ℕ, m < b →
      digitSum b (m + b * n) = m + digitSum b n := by
    intro m n h
    by_cases ht : m ≠ 0 ∨ n ≠ 0
    · unfold digitSum
      rw [Nat.digits_add b hb m n h ht, List.sum_cons]
    · push Not at ht
      simp [ht.1, ht.2]
  induction r generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, digitSum]
  | succ r ih =>
    have hlo := Nat.mod_lt x (by omega : 0 < b)
    have hd : x / b < b ^ r := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
      simpa [pow_succ] using hx
    have he : x + b ^ (r + 1) * y = x % b + b * (x / b + b ^ r * y) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div, pow_succ]
      ring
    have hx' : digitSum b x = x % b + digitSum b (x / b) := by
      simpa only [Nat.mod_add_div] using split (x % b) (x / b) hlo
    rw [he, split _ _ hlo, ih hd, hx', add_assoc]

private theorem sum_pos {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    0 < digitSum b n := by
  obtain ⟨e, u, hu, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' b (by omega)
  have hu' : 0 < u := Nat.pos_of_ne_zero fun h => hu (h.symm ▸ dvd_zero b)
  have h : u % b ≠ 0 := fun hz => hu (Nat.dvd_of_mod_eq_zero hz)
  rw [he, sum_shift hb]
  unfold digitSum
  rw [Nat.digits_def' hb hu', List.sum_cons]
  omega

/-- Among the bottom s blocks of width w, at least one is empty. The
upper part is positive. The low part can grow by b^w without overlap. -/
private theorem gap {b w : ℕ} (hb : 1 < b) (hw : 0 < w)
    (s u : ℕ) (hu : (b ^ w) ^ s ≤ u) (hs : digitSum b u ≤ s) :
    ∃ r l v : ℕ, 0 < r ∧ 0 < v ∧ u = l + b ^ r * v ∧ (l + 1) * b ^ w ≤ b ^ r := by
  have hr : 0 < b ^ w := by positivity
  induction s generalizing u with
  | zero =>
    rw [pow_zero] at hu
    exact False.elim ((sum_pos hb hu).not_ge hs)
  | succ s ih =>
    let c := u % b ^ w
    let y := u / b ^ w
    have hc : c < b ^ w := Nat.mod_lt _ hr
    have hy : (b ^ w) ^ s ≤ y := (Nat.le_div_iff_mul_le hr).2 (by
      simpa only [pow_succ] using hu)
    have he : u = c + b ^ w * y := (Nat.mod_add_div _ _).symm
    by_cases hz : c = 0
    · have hp : 0 < y := lt_of_lt_of_le (by positivity) hy
      exact ⟨w, 0, y, hw, hp, by simpa only [hz] using he, by simp⟩
    rw [he, sum_split hb hc] at hs
    have hcp := sum_pos hb (Nat.pos_of_ne_zero hz)
    obtain ⟨r, l, v, h1, h2, h3, h4⟩ := ih y hy (by omega)
    refine ⟨r + w, c + b ^ w * l, v, by omega, h2, ?_, ?_⟩
    · rw [he, h3, pow_add]
      ring
    · rw [pow_add]
      calc
        _ ≤ (b ^ w * (l + 1)) * b ^ w := by
          apply Nat.mul_le_mul_right
          rw [Nat.mul_succ]
          omega
        _ = (l + 1) * b ^ w * b ^ w := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h4

private theorem product_bounds {q K n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < n, 0 < f i ∧ f i ≤ K ∧ q ∣ f i) :
    0 < ∏ i ∈ Finset.range n, f i ∧
    (∏ i ∈ Finset.range n, f i) ≤ K ^ n ∧
    q ^ n ∣ ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h, h', h''⟩ := ih (fun i hi => hf i (by omega))
    obtain ⟨p, l, d⟩ := hf n (by omega)
    rw [Finset.prod_range_succ, pow_succ, pow_succ]
    exact ⟨Nat.mul_pos h p, Nat.mul_le_mul h' l, mul_dvd_mul h'' d⟩

/-- A uniform bound on low-weight runs for a general product chain.
The initial number x may be arbitrarily large. -/
theorem bounded_runs {b : ℕ} (hb : 1 < b)
    (K s : ℕ) :
    ∃ N : ℕ, ∀ q : ℕ, 1 < q → q.Coprime b → ∀ (x : ℕ) (f : ℕ → ℕ), 0 < x →
      (∀ i < N, 0 < f i ∧ f i ≤ K ∧ q ∣ f i) →
      ∃ j ≤ N, s < digitSum b (x * ∏ i ∈ Finset.range j, f i) := by
  induction s with
  | zero =>
    exact ⟨0, fun _ _ _ x _ hx _ => ⟨0, le_rfl, by simpa using sum_pos hb hx⟩⟩
  | succ s ih =>
    obtain ⟨N, win⟩ := ih
    let w := K * N + 1
    let T := b * (w * (s + 1))
    have hw : 0 < w := Nat.succ_pos _
    have hK : K ^ N < b ^ w := by
      have : K < b ^ K := Nat.lt_pow_self hb
      apply lt_of_le_of_lt (Nat.pow_le_pow_left this.le N)
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right hb (by dsimp [w]; omega)
    refine ⟨T + N, ?_⟩
    intro q hq hc
    have hT : (b ^ w) ^ (s + 1) ≤ q ^ T := by
      unfold T
      rw [← pow_mul, pow_mul q]
      exact Nat.pow_le_pow_left (Nat.lt_pow_self hq).le _
    intro x f hx hf
    by_contra! hsmall
    let y := x * ∏ i ∈ Finset.range T, f i
    obtain ⟨hp, _, hd⟩ := product_bounds (q := q) (K := K) (n := T)
      (f := f) (fun i hi => hf i (by omega))
    have hy : 0 < y := Nat.mul_pos hx hp
    have hdiv : q ^ T ∣ y := dvd_mul_of_dvd_right hd _
    obtain ⟨e, u, hu, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy.ne' b (by omega)
    rw [he] at hdiv
    have hu0 : 0 < u := Nat.pos_of_ne_zero fun h => hu (h.symm ▸ dvd_zero b)
    have hug := hT.trans (Nat.le_of_dvd hu0
      (((hc.pow_left T).pow_right e).dvd_of_dvd_mul_left hdiv))
    have hsu : digitSum b u ≤ s + 1 := by
      have hy' : digitSum b y ≤ s + 1 := hsmall T (by omega)
      rwa [he, sum_shift hb] at hy'
    obtain ⟨r, l, v, hr, hv, huv, hl⟩ := gap hb hw _ _ hug hsu
    have hl0 : 0 < l := by
      by_contra! h
      apply hu
      rw [huv, Nat.eq_zero_of_le_zero h, zero_add]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ hr.ne') _
    let g := fun i => f (T + i)
    have hg : ∀ i < N, 0 < g i ∧ g i ≤ K ∧ q ∣ g i :=
      fun i hi => hf (T + i) (by omega)
    obtain ⟨j, hj, high⟩ := win q hq hc v g hv hg
    let P := ∏ i ∈ Finset.range j, g i
    obtain ⟨hp', hle, _⟩ := product_bounds (q := q) (K := K) (n := j)
      (f := g) (fun i hi => hg i (by omega))
    have hP : P < b ^ w := by
      by_cases h : K = 0
      · have heq : j = 0 := by
          by_contra! h'
          have := hg 0 (by omega)
          omega
        simp [P, heq, one_lt_pow₀ hb hw.ne']
      · exact lt_of_le_of_lt
          (hle.trans (Nat.pow_le_pow_right (by omega : 0 < K) hj)) hK
    have hlow : l * P < b ^ r := lt_of_lt_of_le
      (lt_of_le_of_lt (Nat.mul_le_mul_left l hP.le)
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self l) (by positivity))) hl
    have hall : digitSum b (y * P) ≤ s + 1 := by
      have ht := hsmall (T + j) (by omega)
      rw [Finset.prod_range_add, ← mul_assoc] at ht
      exact ht
    rw [he, mul_assoc, sum_shift hb, huv, add_mul, mul_assoc, sum_split hb hlow] at hall
    have hpos := sum_pos hb (Nat.mul_pos hl0 hp')
    change s < digitSum b (v * P) at high
    change 0 < digitSum b (l * P) at hpos
    omega

private theorem common_factor {b : ℕ} (hb : 2 < b) {a : ℕ → ℕ}
    (h0 : a 0 = 1) (hs : IsInfiniteHarshadSeq b a) :
    ∃ q : ℕ, 1 < q ∧ q.Coprime b ∧ ∀ n ≥ 2, q ∣ digitSum b (a n) := by
  have hp (n : ℕ) : 0 < a n := by
    by_contra! he
    have hz := Nat.eq_zero_of_le_zero he
    exact (hs n).1 (by rw [(hs n).2, hz, zero_mul])
  have heq : a 1 = digitSum b (a 1) := by simpa [h0] using (hs 0).2
  have he : a 1 ≠ 1 := by simpa [h0] using (hs 0).1
  have hlt : a 1 < b := by
    by_contra! hc
    have := OMA.R_harshad_quotient_sequences_from_one_terminate_R1.digitSum_lt
      b (a 1) (by omega) hc
    omega
  let q := Nat.gcd (b - 1) (a 2)
  have hqd : q ∣ b - 1 := Nat.gcd_dvd_left _ _
  have hqa : q ∣ a 2 := Nat.gcd_dvd_right _ _
  have hm : b % (b - 1) = 1 := by
    calc
      _ = (1 + (b - 1) * 1) % (b - 1) := by congr 1; omega
      _ = 1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hq : 1 < q := by
    have hpos := Nat.pos_of_dvd_of_pos hqa (hp 2)
    by_contra! hn
    have hg : Nat.gcd (b - 1) (a 2) = 1 := by change q = 1; omega
    have hc : a 2 ≡ digitSum b (a 2) [MOD b - 1] :=
      Nat.modEq_digits_sum (b - 1) b hm (a 2)
    have he2 : a 2 = a 1 * digitSum b (a 2) := (hs 1).2
    have hprod : a 1 * a 2 ≡ 1 * a 2 [MOD b - 1] := by
      simpa only [← he2, one_mul] using hc.mul_left (a 1)
    have hmod := Nat.ModEq.cancel_right_of_coprime hg hprod
    have ht := hp 1
    obtain ⟨t, h⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ a 1 by omega)).1 hmod.symm
    have ht' : 0 < t := Nat.pos_of_ne_zero fun ht0 => by rw [ht0, mul_zero] at h; omega
    have := Nat.le_mul_of_pos_right (b - 1) ht'
    omega
  have hc : q.Coprime b := Nat.Coprime.of_dvd_left hqd
    ((Nat.coprime_self_sub_right (by omega : 1 ≤ b)).2 (Nat.coprime_one_right b)).symm
  refine ⟨q, hq, hc, ?_⟩
  intro n hn
  have hdiv : q ∣ a n := by
    induction n, hn using Nat.le_induction with
    | base => exact hqa
    | succ n hn ih =>
      rw [(hs n).2]
      exact dvd_mul_of_dvd_left ih _
  have hmb : b % q = 1 := by
    obtain ⟨t, ht⟩ := hqd
    calc
      _ = (1 + q * t) % q := by congr 1; omega
      _ = 1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  exact (Nat.dvd_iff_dvd_digits_sum q b hmb _).1 hdiv

/-- Every sufficiently long interval must contain a large digit sum.
The length bound is uniform over the branch and its starting index. -/
theorem large_in_every_window {b : ℕ} (hb : 2 ≤ b) (K : ℕ) :
    ∃ N : ℕ, ∀ a : ℕ → ℕ, a 0 = 1 → IsInfiniteHarshadSeq b a →
      ∀ n : ℕ, ∃ j ≤ N, K < digitSum b (a (n + j)) := by
  obtain ⟨N, win⟩ := bounded_runs (show 1 < b by omega) K K
  refine ⟨2 + N, ?_⟩
  intro a h0 hs n
  by_cases h : b = 2
  · subst b
    exact False.elim
      (OMA.R_harshad_quotient_sequences_from_one_terminate_R1.base_two ⟨a, h0, hs⟩)
  obtain ⟨q, hq, hc, hd⟩ := common_factor (by omega : 2 < b) h0 hs
  have hp (i : ℕ) : 0 < a i := by
    by_contra! he
    have hz := Nat.eq_zero_of_le_zero he
    exact (hs i).1 (by rw [(hs i).2, hz, zero_mul])
  by_contra! small
  let f := fun i => digitSum b (a (n + 2 + i + 1))
  have hf : ∀ i < N, 0 < f i ∧ f i ≤ K ∧ q ∣ f i := by
    intro i hi
    refine ⟨sum_pos hb (hp _), ?_, hd _ (by omega)⟩
    unfold f
    rw [show n + 2 + i + 1 = n + (2 + i + 1) by omega]
    exact small _ (by omega)
  obtain ⟨j, hj, hw⟩ := win q hq hc (a (n + 2)) f (hp _) hf
  have he : ∀ t : ℕ, a (n + 2 + t) = a (n + 2) * ∏ i ∈ Finset.range t, f i := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, (hs (n + 2 + t)).2, Finset.prod_range_succ, ← mul_assoc, ← ih]
  rw [← he, Nat.add_assoc] at hw
  exact hw.not_ge (small _ (by omega))

/-- To rule out infinite branches it suffices to bar the first exit
from a bounded multiplier alphabet on finite prefixes. -/
theorem no_escape {b : ℕ} (hb : 2 ≤ b)
    (bound : ∃ K : ℕ, 1 ≤ K ∧ ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
      (∀ i < n, a (i + 1) ≠ a i ∧ a (i + 1) = a i * digitSum b (a (i + 1)) ∧
        digitSum b (a (i + 1)) ≤ K) →
      ∀ k : ℕ, 2 ≤ k → digitSum b (a n * k) = k → k ≤ K) :
    ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq b a := by
  rintro ⟨a, h0, hs⟩
  obtain ⟨K, hK, stay⟩ := bound
  have all (n : ℕ) : digitSum b (a n) ≤ K := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        rw [h0]
        exact (Nat.digit_sum_le b 1).trans hK
      | succ n =>
        by_cases h : 2 ≤ digitSum b (a (n + 1))
        · apply stay a n h0 _ _ h
          · rw [← (hs n).2]
          · intro i hi
            exact ⟨(hs i).1, (hs i).2, ih _ (by omega)⟩
        · omega
  obtain ⟨N, hw⟩ := large_in_every_window hb K
  obtain ⟨j, _, hj⟩ := hw a h0 hs 0
  exact hj.not_ge (all _)

/-- The base-17 tree can be investigated separately. -/
def H1 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ i < n, a (i + 1) ≠ a i ∧ a (i + 1) = a i * digitSum 17 (a (i + 1)) ∧
      digitSum 17 (a (i + 1)) ≤ K) →
    ∀ k : ℕ, 2 ≤ k → digitSum 17 (a n * k) = k → k ≤ K

/-- Odd bases with two prime divisors of b−1. -/
def H2 : Prop :=
  ∀ b : ℕ, b = 7 ∨ b = 11 ∨ b = 13 ∨ b = 15 →
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ i < n, a (i + 1) ≠ a i ∧ a (i + 1) = a i * digitSum b (a (i + 1)) ∧
      digitSum b (a (i + 1)) ≤ K) →
    ∀ k : ℕ, 2 ≤ k → digitSum b (a n * k) = k → k ≤ K

/-- The large base-16 tree. -/
def H3 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ i < n, a (i + 1) ≠ a i ∧ a (i + 1) = a i * digitSum 16 (a (i + 1)) ∧
      digitSum 16 (a (i + 1)) ≤ K) →
    ∀ k : ℕ, 2 ≤ k → digitSum 16 (a n * k) = k → k ≤ K

theorem main : H1 → H2 → H3 → OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1.H1 := by
  intro h1 h2 h3 b hb hu h8 h9 h10 h12 h14 h18
  apply no_escape (by omega : 2 ≤ b)
  by_cases h : b = 17
  · subst b
    exact h1
  by_cases h' : b = 16
  · subst b
    exact h3
  exact h2 b (by omega)

end OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R1
