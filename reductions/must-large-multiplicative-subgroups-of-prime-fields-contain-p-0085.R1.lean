import OMAStatements.S_must_large_multiplicative_subgroups_of_prime_fields_contain_p_0085

-- Reduction must-large-multiplicative-subgroups-of-prime-fields-contain-p-0085.R1 of Must large multiplicative subgroups of prime fields contain an additive triple?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_must_large_multiplicative_subgroups_of_prime_fields_contain_p_0085_R1

-- For C(b) equal to the number of ordered differences b, put D(b) = t² - p C(b).
-- V is the sum of the squares of D, including the zero shift. Both estimates
-- apply only in the size and variance range left by the grid count below.
--
-- Bound the total squared fluctuation at slope one. Relative to the elementary
-- upper bound V ≤ p t (p-t)², this asks for a gain of order √(p/t).
def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ p : ℕ, ∀ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    ∀ H : Subgroup (ZMod p)ˣ, ¬ 6 ∣ Nat.card H →
      (∀ u ∈ H, (u : ZMod p) ≠ 2) →
      let t : ℝ := Nat.card H
      let D := fun b : ZMod p => t^2 - (p : ℝ) *
        (Nat.card {q : H × H // q.2.val.val - q.1.val.val = b} : ℝ)
      let V := ∑ b : ZMod p, D b ^ 2
      (p : ℝ)^2 < t^3 → t^4 ≤ ((p : ℝ) - t)^3 →
      t^2 * ((p : ℝ) - t)^2 + t^5 ≤ V →
      V^2 ≤ K * p * t^3 * ((p : ℝ) - t)^4

-- Bound the share of V carried by a downward deviation on any nonzero coset.
-- The t equal terms from bH give t D(b)² ≤ V. The requested gain for the
-- square of the positive part of D(b) is again of order √(p/t).
def H2 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ p : ℕ, ∀ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    ∀ H : Subgroup (ZMod p)ˣ, ¬ 6 ∣ Nat.card H →
      (∀ u ∈ H, (u : ZMod p) ≠ 2) →
      let t : ℝ := Nat.card H
      let D := fun b : ZMod p => t^2 - (p : ℝ) *
        (Nat.card {q : H × H // q.2.val.val - q.1.val.val = b} : ℝ)
      let V := ∑ b : ZMod p, D b ^ 2
      (p : ℝ)^2 < t^3 → t^4 ≤ ((p : ℝ) - t)^3 →
      t^2 * ((p : ℝ) - t)^2 + t^5 ≤ V →
      ∀ b : ZMod p, b ≠ 0 → (p : ℝ) * t * (max (D b) 0)^4 ≤ K * V^2

open Finset

variable {p : ℕ} [Fact p.Prime]

-- Count intersections of y = m x + b with the Cartesian square of A.
lemma first_moment (A : Finset (ZMod p)) (m : ZMod p) :
    ∑ b : ZMod p, (∑ x ∈ A, ∑ y ∈ A, if b = y - m * x then (1 : ℝ) else 0) = (A.card : ℝ) ^ 2 := by
  rw [sum_comm]
  simp_rw [show ∀ x : ZMod p, (∑ b : ZMod p, ∑ y ∈ A,
    if b = y - m * x then (1 : ℝ) else 0) = (A.card : ℝ) from by
      intro x
      rw [sum_comm]
      simp]
  simp [sq]

-- Two grid points of different abscissae determine one slope.
-- A repeated point contributes p slopes and a vertical pair contributes none.
lemma one_pair (x y u v : ZMod p) :
    (∑ m : ZMod p, ∑ b : ZMod p, (if b = y - m * x then (1 : ℝ) else 0) *
      (if b = v - m * u then (1 : ℝ) else 0)) =
        if x = u then (if y = v then (p : ℝ) else 0) else 1 := by
  simp_rw [ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ, if_true]
  by_cases h : x = u
  · subst u
    simp [ZMod.card]
  · have diff : x - u ≠ 0 := sub_ne_zero.mpr h
    have he (m : ZMod p) : y - m * x = v - m * u ↔ m = (y - v) / (x - u) := by
      rw [eq_div_iff diff]
      constructor <;> intro e <;> linear_combination -e
    simp [h, he]

lemma swap_sums {α β : Type*} (S : Finset α) (T : Finset β) (f : α → α → β → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ T, f i j k) =
    ∑ k ∈ T, ∑ i ∈ S, ∑ j ∈ S, f i j k := by
  rw [sum_comm (s := T)]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fact p.Prime] in
lemma one_row (A : Finset (ZMod p)) {x : ZMod p} (hx : x ∈ A) (y : ZMod p) (hy : y ∈ A) :
    (∑ u ∈ A, ∑ v ∈ A, if x = u then (if y = v then (p : ℝ) else 0) else 1) =
      (p : ℝ) + (A.card : ℝ) ^ 2 - A.card := by
  have h (u : ZMod p) : (∑ v ∈ A, if x = u then (if y = v then (p : ℝ) else 0) else 1) =
      (if x = u then (p : ℝ) - A.card else 0) + A.card := by
    by_cases he : x = u <;> simp [he, hy]
  simp_rw [h]
  rw [sum_add_distrib]
  simp [hx]
  ring

lemma second_moment (A : Finset (ZMod p)) :
    (∑ m : ZMod p, ∑ b : ZMod p, (∑ x ∈ A, ∑ y ∈ A, if b = y - m * x then (1 : ℝ) else 0) ^ 2) =
      (A.card : ℝ) ^ 2 * (p + (A.card : ℝ) ^ 2 - A.card) := by
  simp_rw [sq, sum_mul, mul_sum]
  rw [swap_sums]
  refine Eq.trans (b := ∑ _x ∈ A, ∑ _y ∈ A, ((p : ℝ) + (A.card : ℝ) ^ 2 - A.card)) ?_ ?_
  · refine sum_congr rfl fun x hx => ?_
    rw [swap_sums]
    refine sum_congr rfl fun y hy => ?_
    rw [swap_sums]
    simp_rw [swap_sums (univ : Finset (ZMod p)) A, one_pair]
    exact one_row A hx y hy
  · simp
    ring

-- Sum the squared deviations over every slope and intercept.
lemma variance (A : Finset (ZMod p)) :
    (∑ m : ZMod p, ∑ b : ZMod p, ((p : ℝ) *
      (∑ x ∈ A, ∑ y ∈ A, if b = y - m * x then (1 : ℝ) else 0) - (A.card : ℝ)^2)^2) =
      (p : ℝ)^2 * (A.card : ℝ)^2 * (p - A.card) := by
  simp_rw [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    first_moment, second_moment]
  simp [ZMod.card]
  ring

-- Remove the exact contribution from horizontal lines.
lemma horizontal (A : Finset (ZMod p)) :
    (∑ b : ZMod p, ((p : ℝ) *
      (∑ x ∈ A, ∑ y ∈ A, if b = y - 0 * x then (1 : ℝ) else 0) - (A.card : ℝ)^2)^2) =
      (p : ℝ) * (A.card : ℝ)^3 * (p - A.card) := by
  have hsq : ∑ b : ZMod p, (∑ x ∈ A, ∑ y ∈ A, if b = y - 0 * x then (1 : ℝ) else 0) ^ 2 = (A.card : ℝ)^3 := by
    have hf (b : ZMod p) : (∑ x ∈ A, ∑ y ∈ A, if b = y - 0 * x then (1 : ℝ) else 0) ^ 2 =
        if b ∈ A then (A.card : ℝ)^2 else 0 := by
      by_cases hb : b ∈ A <;> simp [hb]
    simp_rw [hf]
    rw [← sum_filter]
    simp
    ring
  simp_rw [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    first_moment, hsq]
  simp [ZMod.card]
  ring

lemma zero_shift (A : Finset (ZMod p)) :
    (∑ x ∈ A, ∑ y ∈ A, if 0 = y - 1 * x then (1 : ℝ) else 0) = A.card := by
  have he (x y : ZMod p) : 0 = y - 1 * x ↔ y = x := by
    rw [eq_comm, sub_eq_zero, one_mul]
  simp_rw [he, sum_ite_eq']
  simp

lemma with_zero (A : Finset (ZMod p)) (hn : 0 ∉ A) (f : ZMod p → ℝ) (hf : ∀ x, 0 ≤ f x) :
    f 0 + ∑ a ∈ A, f a ≤ ∑ a, f a := by
  rw [← sum_insert hn]
  exact sum_le_univ_sum_of_nonneg hf

lemma dilation (A : Finset (ZMod p)) (m : ZMod p) (hm : m ≠ 0)
    (ha : ∀ x ∈ A, m * x ∈ A) (b : ZMod p) :
    (∑ x ∈ A, ∑ y ∈ A, if b = y - m * x then (1 : ℝ) else 0) =
        (∑ x ∈ A, ∑ y ∈ A, if b = y - 1 * x then (1 : ℝ) else 0) := by
  have hi : Set.InjOn (fun x => m * x) A :=
    fun _ _ _ _ e => mul_left_cancel₀ hm e
  have he : A.image (fun x => m * x) = A := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr hi).ge
    simpa only [image_subset_iff] using ha
  conv_rhs => lhs; rw [← he]
  rw [sum_image hi]
  simp

-- Multiplication by any element of A permutes A. Hence the slopes
-- belonging to A each use the same amount of the total variance.
lemma slope_bound (A : Finset (ZMod p)) (hn : 0 ∉ A)
    (ha : ∀ m ∈ A, ∀ x ∈ A, m * x ∈ A) (ht : 0 < (A.card : ℝ)) :
    (∑ b : ZMod p, ((p : ℝ) *
      (∑ x ∈ A, ∑ y ∈ A, if b = y - 1 * x then (1 : ℝ) else 0) - (A.card : ℝ)^2)^2) ≤
      (p : ℝ) * A.card * (p - (A.card : ℝ))^2 := by
  let V (m : ZMod p) := ∑ b : ZMod p, ((p : ℝ) *
      (∑ x ∈ A, ∑ y ∈ A, if b = y - m * x then (1 : ℝ) else 0) - (A.card : ℝ)^2)^2
  have hm : (∑ m ∈ A, V m) = (A.card : ℝ) * V 1 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun m h => ?_
    have hne : m ≠ 0 := by rintro rfl; exact hn h
    dsimp [V]
    simp_rw [dilation A m hne (ha m h)]
  have h := with_zero A hn V (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [hm, show V 0 = _ from horizontal A, show (∑ m, V m) = _ from variance A] at h
  change V 1 ≤ _
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

-- A missing block of intercepts and the zero intercept give disjoint
-- contributions to the lower bound.
lemma shift_bound (A : Finset (ZMod p)) (hn : 0 ∉ A)
    (he : ∀ b ∈ A, (∑ x ∈ A, ∑ y ∈ A, if b = y - 1 * x then (1 : ℝ) else 0) = 0) :
    (A.card : ℝ)^2 * ((p : ℝ) - A.card)^2 + (A.card : ℝ)^5 ≤
    (∑ b : ZMod p, ((p : ℝ) *
      (∑ x ∈ A, ∑ y ∈ A, if b = y - 1 * x then (1 : ℝ) else 0) - (A.card : ℝ)^2)^2) := by
  let f (b : ZMod p) := ((p : ℝ) *
      (∑ x ∈ A, ∑ y ∈ A, if b = y - 1 * x then (1 : ℝ) else 0) - (A.card : ℝ)^2)^2
  have hb : ∑ b ∈ A, f b = (A.card : ℝ)^5 := by
    calc
      _ = ∑ _b ∈ A, (A.card : ℝ)^4 := by
        refine sum_congr rfl fun b hb => ?_
        dsimp [f]
        rw [he b hb]
        ring
      _ = _ := by simp; ring
  have h := with_zero A hn f (fun _ => sq_nonneg _)
  rw [hb] at h
  have h0 : f 0 = (A.card : ℝ)^2 * ((p : ℝ) - A.card)^2 := by
    dsimp [f]
    rw [zero_shift]
    ring
  rwa [h0] at h

lemma forbidden_size (A : Finset (ZMod p)) (hn : 0 ∉ A)
    (ha : ∀ m ∈ A, ∀ x ∈ A, m * x ∈ A) (ht : 0 < (A.card : ℝ))
    (he : ∀ b ∈ A, (∑ x ∈ A, ∑ y ∈ A, if b = y - 1 * x then (1 : ℝ) else 0) = 0) :
    (A.card : ℝ)^4 ≤ ((p : ℝ) - A.card)^3 := by
  have h := (shift_bound A hn he).trans (slope_bound A hn ha ht)
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

-- The order-six case also appears in the public note by @Harry-Jing.
-- Use elements of orders two and three separately.
lemma sixth (H : Subgroup (ZMod p)ˣ) (h : 6 ∣ Nat.card H) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, (x : ZMod p) + (y : ZMod p) = (z : ZMod p) := by
  have h2 : 2 ∣ Nat.card H := dvd_trans (by decide : 2 ∣ 6) h
  have h3 : 3 ∣ Nat.card H := dvd_trans (by decide : 3 ∣ 6) h
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 2 h2
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' 3 h3
  have hu2 : (u.val : ZMod p)^2 = 1 := by
    have eq : u^2 = 1 := hu ▸ pow_orderOf_eq_one u
    exact congrArg (fun w : H => w.val.val) eq
  have hv3 : (v.val : ZMod p)^3 = 1 := by
    have eq : v^3 = 1 := hv ▸ pow_orderOf_eq_one v
    exact congrArg (fun w : H => w.val.val) eq
  have hu1 : (u.val : ZMod p) - 1 ≠ 0 := by
    intro e
    have : u = 1 := Subtype.ext (Units.ext (sub_eq_zero.mp e))
    simp [this] at hu
  have hv1 : (v.val : ZMod p) - 1 ≠ 0 := by
    intro e
    have : v = 1 := Subtype.ext (Units.ext (sub_eq_zero.mp e))
    simp [this] at hv
  have hneg : (u.val : ZMod p) + 1 = 0 :=
    (mul_eq_zero.mp (show ((u.val : ZMod p) - 1) * (u.val.val + 1) = 0 by
      linear_combination hu2)).resolve_left hu1
  have hcycl : (v.val : ZMod p)^2 + v.val.val + 1 = 0 :=
    (mul_eq_zero.mp (show ((v.val : ZMod p) - 1) * (v.val.val^2 + v.val.val + 1) = 0 by
      linear_combination hv3)).resolve_left hv1
  refine ⟨v.val^2, H.pow_mem v.property _, v.val, v.property, u.val, u.property, ?_⟩
  rw [Units.val_pow_eq_pow_val]
  linear_combination hcycl - hneg

-- Translate back from the grid to the subgroup and its difference counts.
set_option maxHeartbeats 600000 in
lemma subgroup_data (H : Subgroup (ZMod p)ˣ)
    (h : ¬ ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, (x : ZMod p) + (y : ZMod p) = (z : ZMod p)) :
    let t : ℝ := Nat.card H
    let D := fun b : ZMod p => t^2 - (p : ℝ) *
      (Nat.card {q : H × H // q.2.val.val - q.1.val.val = b} : ℝ)
    let V := ∑ b : ZMod p, D b ^ 2
    D 1 = t^2 ∧ t^2 * ((p : ℝ) - t)^2 + t^5 ≤ V ∧ V ≤ p * t * ((p : ℝ) - t)^2 ∧
    t^4 ≤ ((p : ℝ) - t)^3 := by
  classical
  let e : H ↪ ZMod p := ⟨fun x => x.val.val, fun a b hab => Subtype.ext (Units.ext hab)⟩
  let A := univ.map e
  have hcard : A.card = Nat.card H := by simp [A, Nat.card_eq_fintype_card]
  have ht : 0 < (A.card : ℝ) := by rw [hcard]; exact_mod_cast Nat.card_pos (α := H)
  have hn : 0 ∉ A := by
    intro hm
    obtain ⟨x, _, hx⟩ := mem_map.mp hm
    exact x.val.ne_zero hx
  have ha : ∀ m ∈ A, ∀ x ∈ A, m * x ∈ A := by
    intro m hm x hx
    obtain ⟨m, _, rfl⟩ := mem_map.mp hm
    obtain ⟨x, _, rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨m * x, mem_univ _, rfl⟩
  have he : ∀ b ∈ A, (∑ x ∈ A, ∑ y ∈ A, if b = y - 1 * x then (1 : ℝ) else 0) = 0 := by
    intro b hb
    obtain ⟨b, _, rfl⟩ := mem_map.mp hb
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg ?_
    obtain ⟨x, _, rfl⟩ := mem_map.mp hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hy
    rw [one_mul]
    intro eq
    exact h ⟨b.val, b.property, x.val, x.property, y.val, y.property, eq_sub_iff_add_eq.mp eq⟩
  have hc (b : ZMod p) :
      (Nat.card {q : H × H // q.2.val.val - q.1.val.val = b} : ℝ) =
        (∑ x ∈ A, ∑ y ∈ A, if b = y - 1 * x then (1 : ℝ) else 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole, Fintype.sum_prod_type]
    simp only [A, sum_map, one_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    change (if e y - e x = b then (1 : ℝ) else 0) = _
    by_cases hx : e y - e x = b
    · rw [if_pos hx, if_pos hx.symm]
    · rw [if_neg hx, if_neg (Ne.symm hx)]
  have ho : (1 : ZMod p) ∈ A := mem_map.mpr ⟨1, mem_univ _, rfl⟩
  dsimp only
  rw [← hcard]
  simp_rw [hc, sub_sq_comm ((A.card : ℝ)^2), he 1 ho]
  exact ⟨by ring, shift_bound A hn he, slope_bound A hn ha ht, forbidden_size A hn ha ht he⟩

lemma combine_estimates {q t V A B : ℝ}
    (hq : 0 < q) (ht : 0 < t) (ha : 0 < A) (hb : 0 < B)
    (htq : t ≤ q)
    (hV : V^2 ≤ A * q * t^3 * (q - t)^4)
    (hD : q * t * (max (t^2) 0)^4 ≤ B * V^2) :
    t^6 ≤ B * A * q^4 := by
  rw [max_eq_left (sq_nonneg _)] at hD
  apply le_of_mul_le_mul_left _ (show 0 < q*t^3 by positivity)
  calc
    _ = q * t * (t^2)^4 := by ring
    _ ≤ B * V^2 := hD
    _ ≤ B * (A * q * t^3 * (q - t)^4) := mul_le_mul_of_nonneg_left hV hb.le
    _ ≤ B * (A * q * t^3 * q^4) := by
      gcongr
      exact sub_le_self q ht.le
    _ = _ := by ring

lemma large_power (ε C : ℝ) (he : 0 < ε) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → 1 < (p : ℝ) →
      ∀ t : ℝ, (p : ℝ)^((2 / 3 : ℝ) + ε) ≤ t →
        (p : ℝ)^2 < t^3 ∧ C * (p : ℝ)^4 < t^6 := by
  have h := (tendsto_rpow_atTop (by positivity : 0 < ε * 6)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp (h.eventually_gt_atTop C)
  refine ⟨P, fun p hp hq t ht => ?_⟩
  have hq0 : 0 < (p : ℝ) := by linarith
  constructor
  · refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) ht 3)
    rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_natCast (p : ℝ) 2]
    apply Real.rpow_lt_rpow_of_exponent_lt hq
    push_cast
    linarith
  · refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) ht 6)
    rw [← Real.rpow_mul_natCast hq0.le,
      show ((2 / 3 : ℝ) + ε) * (6 : ℕ) = ε * 6 + (4 : ℕ) by push_cast; ring,
      Real.rpow_add hq0, Real.rpow_natCast]
    exact mul_lt_mul_of_pos_right (hP p hp) (by positivity)

-- Each estimate by itself yields the intermediate exponent 5/7.
lemma one_estimate {q t V K : ℝ}
    (hq : 0 < q) (ht : 0 < t) (hK : 0 < K)
    (hv : t^2 * (q - t)^2 + t^5 ≤ V) (hu : V ≤ q*t*(q - t)^2)
    (h : V^2 ≤ K * q * t^3 * (q - t)^4 ∨ q*t*(t^2)^4 ≤ K * V^2) :
    t^7 ≤ K * q * (q - t)^4 := by
  have hv' : t^5 ≤ V := le_trans (le_add_of_nonneg_left (by positivity)) hv
  rcases h with ha|hb
  · apply le_of_mul_le_mul_left _ (pow_pos ht 3)
    calc
      _ = (t^5)^2 := by ring
      _ ≤ V^2 := pow_le_pow_left₀ (by positivity) hv' 2
      _ ≤ _ := ha.trans_eq (by ring)
  · apply le_of_mul_le_mul_left _ (show 0 < q*t^2 by positivity)
    calc
      _ = q*t*(t^2)^4 := by ring
      _ ≤ K*V^2 := hb
      _ ≤ K*(q*t*(q - t)^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans (by positivity) hv') hu 2) hK.le
      _ = _ := by ring

theorem main : H1 → H2 → type_of% @OMA.S_must_large_multiplicative_subgroups_of_prime_fields_contain_p_0085.main := by
  intro h₁ h₂ ε he
  obtain ⟨A, hA, h₁⟩ := h₁
  obtain ⟨B, hB, h₂⟩ := h₂
  obtain ⟨P,hP⟩ := large_power ε (B * A) he
  refine ⟨P, ?_⟩
  intro p hp hpP H ht
  let hp' : Fact p.Prime := ⟨hp⟩
  by_contra h
  have h6 : ¬ 6 ∣ Nat.card H := fun hd => h (sixth H hd)
  have h2 : ∀ u ∈ H, (u : ZMod p) ≠ 2 := by
    intro u hu heq
    exact h ⟨1, H.one_mem, 1, H.one_mem, u, hu, by simp [heq, one_add_one_eq_two]⟩
  have hq : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have ht0 : 0 < (Nat.card H : ℝ) := by exact_mod_cast Nat.card_pos (α := H)
  obtain ⟨hlo, hbig⟩ := hP p hpP hq (Nat.card H) ht
  obtain ⟨hD, hV, _, hhi⟩ := subgroup_data H h
  have htp : (Nat.card H : ℝ) ≤ (p : ℝ) := by
    by_contra! hn
    have hneg := sub_neg.mpr hn
    have : ((p : ℝ) - (Nat.card H : ℝ))^3 < 0 := by
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hneg.ne) hneg
    exact (not_lt.mpr (by positivity : 0 ≤ (Nat.card H : ℝ)^4)) (hhi.trans_lt this)
  have a := h₁ p hp H h6 h2 hlo hhi hV
  have b := h₂ p hp H h6 h2 hlo hhi hV 1 one_ne_zero
  rw [hD] at b
  exact hbig.not_ge (combine_estimates (by linarith) ht0 hA hB htp a b)

end OMA.R_must_large_multiplicative_subgroups_of_prime_fields_contain_p_0085_R1
