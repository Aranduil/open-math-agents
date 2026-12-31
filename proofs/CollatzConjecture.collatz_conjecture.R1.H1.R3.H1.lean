import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R3

-- Step CollatzConjecture.collatz_conjecture.R1.H1.R3.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H1.R3
-- Credit: @0m0l

-- Shorter proof and improved constant: @Cube-Oakley
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/349529
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402883

/-!
Retain the residue lifts of @0m0l, but weight odd steps by r³−1, just above
the square root of three. In the paired lifts the weights sum to r³ times
the old weight. Up to 2^k, large images therefore cost at most r^(2k) inputs.
Small images cost the same by distinctness, except for the final k times.
Sum the resulting cumulative bound using the change in a truncated reciprocal.
-/

open Finset Function
namespace ShortcutPacking

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => odds k x + T^[k] x % 2

def r : ℚ := 144/103

def weight (k x : ℕ) : ℚ := (r^3 - 1) ^ odds k x

lemma shift (k x b : ℕ) :
    odds k (x + 2^k*b) = odds k x ∧
    T^[k] (x + 2^k*b) = T^[k] x + 3^odds k x*b := by
  induction k generalizing b with
  | zero => simp [odds]
  | succ k ih =>
    rw [pow_succ 2, mul_assoc, odds, odds, iterate_succ_apply', iterate_succ_apply',
        (ih (2*b)).1, (ih (2*b)).2, ← mul_assoc, mul_right_comm (3^odds k x) 2 b]
    generalize T^[k] x = y
    generalize odds k x = o
    have hp : (y + 3^o*b*2) % 2 = y % 2 := by omega
    rw [hp]
    refine ⟨rfl, ?_⟩
    unfold T
    rw [hp]
    split
    · rename_i h
      rw [h, add_zero]
      omega
    · rename_i h
      rw [show y % 2 = 1 by omega, pow_succ, mul_right_comm (3^o) 3 b]
      omega

lemma pair_weight (k x : ℕ) :
    weight (k+1) x + weight (k+1) (x+2^k) = r^3 * weight k x := by
  have hs := shift k x 1
  simp only [mul_one] at hs
  simp only [weight, odds, hs.1, hs.2, pow_add]
  have ho : 3^odds k x % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with h | h
  · rw [h, show (T^[k] x + 3^odds k x) % 2 = 1 by omega]
    ring
  · rw [h, show (T^[k] x + 3^odds k x) % 2 = 0 by omega]
    ring

lemma block (k : ℕ) : ∑ x ∈ range (2^k), weight k x = (r^3)^k := by
  induction k with
  | zero => simp [weight, odds]
  | succ k ih =>
    rw [pow_succ 2, mul_two, sum_range_add]
    simp_rw [add_comm (2^k)]
    rw [← sum_add_distrib]
    simp_rw [pair_weight]
    rw [← mul_sum, ih, pow_succ' (r^3) k]

lemma small {k x : ℕ} (hx : x < 2^k) : T^[k] x < 3^odds k x := by
  induction k generalizing x with
  | zero => simpa [odds] using hx
  | succ k ih =>
    have h : T^[k] x < 2*3^odds k x := by
      by_cases e : x < 2^k
      · have := ih e
        omega
      · obtain ⟨he,ht⟩ := shift k (x-2^k) 1
        rw [pow_succ] at hx
        have := ih (x := x-2^k) (by omega)
        rw [mul_one, Nat.sub_add_cancel (by omega)] at he ht
        rw [he,ht,mul_one]
        omega
    rw [iterate_succ_apply', T, odds, pow_add]
    split
    · next h => rw [h,pow_zero]; omega
    · rw [show T^[k] x % 2 = 1 by omega, pow_one]
      omega

lemma visits {f : ℕ → ℕ} {J : ℕ} (hi : Set.InjOn f (Set.Iio J))
    (hp : ∀ i < J, 0 < f i) (he : ∀ i k, f (i+k) = T^[k] (f i)) (k : ℕ) :
    ((#((range J).filter fun i => f i < 2^k)) : ℚ) ≤ 2*(r^k)^2 + k := by
  let s := (range J).filter fun i => f i < 2^k
  let p := fun i => r^k ≤ weight k (f i)
  let u := s.filter p
  let l := s.filter fun i => ¬p i
  have h0 : 0 < r^k := by unfold r; positivity
  have large : (u.card : ℚ) ≤ (r^k)^2 := by
    apply le_of_mul_le_mul_right _ h0
    calc
      _ = ∑ _i ∈ u, r^k := by simp
      _ ≤ ∑ i ∈ u, weight k (f i) := sum_le_sum fun i h => (mem_filter.mp h).2
      _ = ∑ x ∈ u.image f, weight k x := by
        rw [sum_image]
        exact hi.mono fun i h => mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1
      _ ≤ ∑ x ∈ range (2^k), weight k x := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨i,h,rfl⟩ := mem_image.mp hx
          exact mem_range.mpr (mem_filter.mp (mem_filter.mp h).1).2
        · exact fun x _ _ => pow_nonneg (by norm_num [r]) _
      _ = _ := by rw [block, ← pow_mul, mul_comm, pow_mul, pow_succ _ 2]
  let b := ⌊(r^k)^2⌋₊
  have bounds {i : ℕ} (h : i ∈ l) : i < J ∧ f (i+k) ≤ b := by
    obtain ⟨h,hp⟩ := mem_filter.mp h
    obtain ⟨h,hx⟩ := mem_filter.mp h
    refine ⟨mem_range.mp h, Nat.le_floor ?_⟩
    rw [he]
    calc
      (T^[k] (f i) : ℚ) ≤ (3:ℚ)^odds k (f i) := by exact_mod_cast (small hx).le
      _ ≤ (weight k (f i))^2 := by
        rw [weight, ← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num [r]) _
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (by norm_num [r]) _) (le_of_not_ge hp) _
  have few : l.card ≤ (Icc 1 (b+k)).card := by
    apply card_le_card_of_injOn (fun i => if i+k < J then f (i+k) else b+(J-i))
    · intro i h
      obtain ⟨h1,h2⟩ := bounds h
      apply mem_Icc.mpr
      dsimp only
      split
      · next e => exact ⟨hp _ e, by omega⟩
      · omega
    · intro i h j h' e
      obtain ⟨h1,h2⟩ := bounds h
      obtain ⟨h3,h4⟩ := bounds h'
      dsimp only at e
      split_ifs at e with a c c
      · exact Nat.add_right_cancel (hi a c e)
      all_goals omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at few
  have h : (l.card : ℚ) ≤ b + (k:ℚ) := by exact_mod_cast few
  have e : u.card + l.card = s.card := card_filter_add_card_filter_not p
  change (s.card : ℚ) ≤ _
  rw [← e, Nat.cast_add]
  have h' : (b : ℚ) ≤ (r^k)^2 := Nat.floor_le (by positivity)
  linarith

def q := r^2 / 2
def cost (k : ℕ) : ℚ := 87 * q^k + (k+2 : ℚ) / 2^k

lemma save (k : ℕ) :
    cost (k+1) + (2*(r^(k+1))^2 + (k+1:ℚ)) / 2^(k+1) ≤ cost k := by
  have h : (87+2 : ℚ)*q ≤ 87 := by norm_num [q,r]
  have e : (r^(k+1))^2 / 2^(k+1) = q^(k+1) := by
    rw [q, div_pow, ← pow_mul, mul_comm (k+1), pow_mul]
  unfold cost
  rw [Nat.cast_succ, add_div (2*_), mul_div_assoc, e, pow_succ q, pow_succ (2:ℚ)]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ q^k by unfold q r; positivity)
  rw [div_mul_eq_div_div, div_mul_eq_div_div]
  simp only [div_eq_mul_inv]
  linarith only [h']

lemma cost_le (k : ℕ) : cost k ≤ 89 * q^k := by
  have h : (k:ℚ)+2 ≤ 2*(r^2)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      unfold r at *
      linarith
  have h' := div_le_div_of_nonneg_right h (show 0 ≤ (2:ℚ)^k by positivity)
  rw [mul_div_assoc, ← div_pow] at h'
  unfold cost q
  linarith

def truncated (f : ℕ → ℕ) (J k : ℕ) :=
  ∑ i ∈ range J, 1 / max (f i : ℚ) (2^k)

lemma spread {f : ℕ → ℕ} {J : ℕ} (hi : Set.InjOn f (Set.Iio J))
    (hp : ∀ i < J, 0 < f i) (he : ∀ i k, f (i+k) = T^[k] (f i)) (k : ℕ) :
    truncated f J k - truncated f J (k+1) ≤ cost k - cost (k+1) := by
  let p := fun i => f i < 2^(k+1)
  have h := visits hi hp he (k+1)
  rw [Nat.cast_succ] at h
  unfold truncated
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range J, if p i then (1:ℚ) / 2^(k+1) else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases e : f i < 2^(k+1)
      · rw [if_pos (show p i from e)]
        have hy : (f i:ℚ) ≤ 2^(k+1) := by exact_mod_cast e.le
        rw [max_eq_right hy, pow_succ]
        have h' := one_div_le_one_div_of_le (show 0 < (2:ℚ)^k by positivity)
          (le_max_right (f i:ℚ) _)
        rw [div_mul_eq_div_div]
        linarith
      · rw [if_neg (show ¬p i from e)]
        have hy : (2:ℚ)^(k+1) ≤ f i := by exact_mod_cast le_of_not_gt e
        have hz : (2:ℚ)^k ≤ f i := le_trans (pow_le_pow_right₀ (by norm_num) k.le_succ) hy
        rw [max_eq_left hy, max_eq_left hz, sub_self]
    _ = ((#((range J).filter p)):ℚ) / 2^(k+1) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      have ht := div_le_div_of_nonneg_right h (show 0 ≤ (2:ℚ)^(k+1) by positivity)
      exact ht.trans (le_sub_iff_add_le.mpr (by rw [add_comm]; exact save k))

lemma aggregate {f : ℕ → ℕ} {J : ℕ} (hi : Set.InjOn f (Set.Iio J))
    (hp : ∀ i < J, 0 < f i) (he : ∀ i k, f (i+k) = T^[k] (f i)) (d : ℕ) :
    truncated f J d ≤ 89 * q^d := by
  have telescopes (k : ℕ) (hk : d ≤ k) :
      truncated f J d - truncated f J k ≤ cost d - cost k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k _ ih => linarith [spread hi hp he k]
  let k := d + J
  have tail : truncated f J k ≤ cost k := by
    calc
      _ ≤ ∑ _i ∈ range J, (1:ℚ)/2^k := sum_le_sum fun i _ =>
        one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
      _ = J / (2:ℚ)^k := by simp [div_eq_mul_inv]
      _ ≤ ((k:ℚ)+2) / 2^k := by
        gcongr
        simp [k]
        linarith [Nat.cast_nonneg (α := ℚ) d]
      _ ≤ _ := le_add_of_nonneg_left (by unfold q r; positivity)
  linarith [telescopes k (by unfold k; omega), cost_le d]

/-- A finite interval suffices. No assumption on the states from time J onwards. -/
theorem reciprocal (m n J : ℕ) (hi : Set.InjOn (fun i => T^[i] n) (Set.Iio J))
    (hl : ∀ i < J, 32^m ≤ T^[i] n) :
    ∑ i ∈ range J, (1:ℚ)/(3*(T^[i] n:ℚ)) ≤ 30 * (9/10:ℚ)^m := by
  have h := aggregate hi (fun i h => lt_of_lt_of_le (by positivity) (hl i h))
    (fun i k => by rw [add_comm i, iterate_add_apply]) (5*m)
  have e : ∑ i ∈ range J, (1:ℚ)/(3*(T^[i] n:ℚ)) =
      truncated (fun i => T^[i] n) J (5*m) / 3 := by
    rw [truncated, sum_div]
    refine sum_congr rfl fun i hh => ?_
    have h' := hl i (mem_range.mp hh)
    have he : (2:ℚ)^(5*m) ≤ T^[i] n := by rw [pow_mul]; norm_num; exact_mod_cast h'
    rw [max_eq_left he]
    ring
  rw [e]
  rw [pow_mul] at h
  have h' : (q^5)^m ≤ (9/10:ℚ)^m :=
    pow_le_pow_left₀ (by norm_num [q,r]) (by norm_num [q,r]) _
  linarith [show 0 ≤ (9/10:ℚ)^m by positivity]

end ShortcutPacking

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3.H1 := by
  intro m n J hi hl
  apply (ShortcutPacking.reciprocal m n J hi hl).trans
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by norm_num)
