import OMAStatements.S_mo_338173_c2

/-!
# Rational points on the S₃-quotient of the Fermat curve: the case `e₃ = 0`, and a split of the rest

Credit: @doncan-orozco

Write `x, y, z` for the complex roots of `t³ - e₁ t² + e₂ t - e₃`, so that `p e₁ e₂ e₃ n` is
`xⁿ + yⁿ + zⁿ` (`p_eq`).

* Proved here: the points with `e₃ = 0`, for every `n ≥ 1`. Then `z = 0` and `xⁿ = -yⁿ` with
  `xy = e₂ ≠ 0`, so `r = x / y` is a root of unity. `r + 1/r = (e₁² - 2 e₂) / e₂` is rational and
  an algebraic integer, hence an integer, of absolute value at most 2 (`int_of_root_of_unity`, via
  `IsIntegral.exists_int_iff_exists_rat`). So `e₁² = c e₂` with `c ∈ {0, 1, 2, 3, 4}`, which gives
  five points, the same for all `n`: `(0,1,0), (1,1,0), (2,2,0), (3,3,0), (4,4,0)` (the last one
  never occurs).
* Left open, with `e₃ = xyz ≠ 0`:
  - H1: the cubic has a rational root, so one of `x, y, z` is rational and the other two are
    rational or conjugate in a quadratic field. Three rational roots is Fermat's equation itself
    (Wiles); one rational root and a conjugate pair is a Fermat equation over a quadratic field
    with the special shape `xⁿ + x̄ⁿ = -zⁿ`.
  - H2: the cubic is irreducible over `ℚ`, so `x, y, z` are conjugate in a cubic field. This is
    the core of the question.
  Each asks for one finite list that works for all large `n`, as the target does.
* Another route: the accepted reduction R1 of this problem goes through the abc conjecture. The
  hypotheses here do not use it.
-/

namespace OMA.R_mo_338173_c2_R2

open OMA.S_mo_338173_c2

/-- `e₃ ≠ 0` and the cubic `t³ - e₁ t² + e₂ t - e₃` has a rational root. -/
def H1 : Prop :=
  ∃ (N : ℕ) (T : Finset (ℚ × ℚ × ℚ)), ∀ n : ℕ, N ≤ n → ∀ e : ℚ × ℚ × ℚ, e.2.2 ≠ 0 →
    (∃ r : ℚ, r ^ 3 - e.1 * r ^ 2 + e.2.1 * r - e.2.2 = 0) →
    p e.1 e.2.1 e.2.2 n = 0 → ∃ a ∈ T, SamePoint a e

/-- `e₃ ≠ 0` and the cubic `t³ - e₁ t² + e₂ t - e₃` has no rational root (it is irreducible). -/
def H2 : Prop :=
  ∃ (N : ℕ) (T : Finset (ℚ × ℚ × ℚ)), ∀ n : ℕ, N ≤ n → ∀ e : ℚ × ℚ × ℚ, e.2.2 ≠ 0 →
    (¬ ∃ r : ℚ, r ^ 3 - e.1 * r ^ 2 + e.2.1 * r - e.2.2 = 0) →
    p e.1 e.2.1 e.2.2 n = 0 → ∃ a ∈ T, SamePoint a e

theorem p_eq (x y z : ℂ) (e₁ e₂ e₃ : ℚ) (h₁ : (e₁ : ℂ) = x + y + z)
    (h₂ : (e₂ : ℂ) = x * y + x * z + y * z) (h₃ : (e₃ : ℂ) = x * y * z) :
    ∀ n : ℕ, (p e₁ e₂ e₃ n : ℂ) = x ^ n + y ^ n + z ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [p]; norm_num
    | 1 => simp [p, h₁]
    | 2 => simp only [p]; push_cast; rw [h₁, h₂]; ring
    | n + 3 =>
      rw [p]; push_cast
      rw [ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega), h₁, h₂, h₃]
      ring

theorem int_of_root_of_unity (r : ℂ) (m : ℕ) (hm : m ≠ 0) (hr : r ^ m = 1) (q : ℚ)
    (hq : r + r⁻¹ = q) : ∃ k : ℤ, (q : ℂ) = k ∧ |k| ≤ 2 := by
  have hi : IsIntegral ℤ r := .of_pow (Nat.pos_of_ne_zero hm) (hr ▸ isIntegral_one)
  have e : r ^ (m - 1) * r = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm), hr]
  have hinv : r⁻¹ = r ^ (m - 1) := (eq_inv_of_mul_eq_one_left e).symm
  have hs : IsIntegral ℤ (r + r⁻¹) := by rw [hinv]; exact hi.add (hi.pow _)
  obtain ⟨k, hk⟩ := (IsIntegral.exists_int_iff_exists_rat hs).1 ⟨q, hq⟩
  refine ⟨k, hq ▸ hk, ?_⟩
  have hn1 : ‖r‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hr hm
  have hn2 : ‖r⁻¹‖ = 1 := by rw [norm_inv, hn1, inv_one]
  have hle : ‖(k : ℂ)‖ ≤ 2 := by
    rw [← hk]; calc ‖r + r⁻¹‖ ≤ ‖r‖ + ‖r⁻¹‖ := norm_add_le _ _
      _ = 2 := by rw [hn1, hn2]; norm_num
  rw [Complex.norm_intCast] at hle
  exact_mod_cast hle


theorem same_point_c (c e₁ e₂ : ℚ) (hc : c ≠ 0) (h : e₁ ^ 2 = c * e₂) (he₁ : e₁ ≠ 0) :
    SamePoint (c, c, 0) (e₁, e₂, 0) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have he' : (e₁ : ℂ) ≠ 0 := by exact_mod_cast he₁
  have h' : (e₁ : ℂ) ^ 2 = c * e₂ := by exact_mod_cast h
  refine ⟨e₁ / c, div_ne_zero he' hc', ?_, ?_, ?_⟩
  · simp only; field_simp
  · simp only; field_simp; linear_combination -h'
  · simp

theorem same_point_zero (e₂ : ℚ) (he₂ : e₂ ≠ 0) : SamePoint (0, 1, 0) (0, e₂, 0) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (e₂ : ℂ) (by norm_num : 0 < 2)
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply he₂
    exact_mod_cast (by simpa using ht.symm : (e₂ : ℂ) = 0)
  refine ⟨t, ht0, ?_, ?_, ?_⟩ <;> simp [ht]

theorem case_zero (n : ℕ) (hn : 1 ≤ n) (e₁ e₂ : ℚ) (he : (e₁, e₂, (0 : ℚ)) ≠ 0)
    (hp : p e₁ e₂ 0 n = 0) :
    ∃ a ∈ ({(0, 1, 0), (1, 1, 0), (2, 2, 0), (3, 3, 0), (4, 4, 0)} : Finset (ℚ × ℚ × ℚ)),
      SamePoint a (e₁, e₂, 0) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((e₁ : ℂ) ^ 2 - 4 * e₂) (by norm_num : 0 < 2)
  set x : ℂ := (e₁ + s) / 2 with hx
  set y : ℂ := (e₁ - s) / 2 with hy
  have h₁ : (e₁ : ℂ) = x + y + 0 := by rw [hx, hy]; ring
  have hxy : (e₂ : ℂ) = x * y := by rw [hx, hy]; linear_combination hs / 4
  clear_value x y
  have h₂ : (e₂ : ℂ) = x * y + x * 0 + y * 0 := by rw [hxy]; ring
  have h₃ : ((0 : ℚ) : ℂ) = x * y * 0 := by simp
  have hpn := p_eq x y 0 e₁ e₂ 0 h₁ h₂ h₃ n
  rw [hp, zero_pow (by omega : n ≠ 0)] at hpn
  push_cast at hpn
  have hxn : x ^ n = -y ^ n := by linear_combination -hpn
  have he₂ : e₂ ≠ 0 := by
    intro h0
    have hxy0 : x * y = 0 := by rw [← hxy, h0]; simp
    have hboth : x = 0 ∧ y = 0 := by
      rcases mul_eq_zero.1 hxy0 with h | h
      · rw [h, zero_pow (by omega : n ≠ 0)] at hxn
        exact ⟨h, pow_eq_zero_iff (by omega : n ≠ 0) |>.1 (by linear_combination hxn)⟩
      · rw [h, zero_pow (by omega : n ≠ 0), neg_zero] at hxn
        exact ⟨pow_eq_zero_iff (by omega : n ≠ 0) |>.1 hxn, h⟩
    apply he
    have : (e₁ : ℂ) = 0 := by rw [h₁, hboth.1, hboth.2]; simp
    have : e₁ = 0 := by exact_mod_cast this
    simp [this, h0]
  have hx0 : x ≠ 0 := by
    intro h; apply he₂; exact_mod_cast (by rw [hxy, h, zero_mul] : (e₂ : ℂ) = 0)
  have hy0 : y ≠ 0 := by
    intro h; apply he₂; exact_mod_cast (by rw [hxy, h, mul_zero] : (e₂ : ℂ) = 0)
  have hrn : (x / y) ^ (2 * n) = 1 := by
    rw [mul_comm 2 n, pow_mul, div_pow, hxn, neg_div, div_self (pow_ne_zero _ hy0)]; norm_num
  have hq : x / y + (x / y)⁻¹ = (((e₁ ^ 2 - 2 * e₂) / e₂ : ℚ) : ℂ) := by
    have he₂' : (e₂ : ℂ) ≠ 0 := by exact_mod_cast he₂
    push_cast
    rw [inv_div, h₁, hxy]
    field_simp
    ring
  obtain ⟨k, hk, hk2⟩ := int_of_root_of_unity (x / y) (2 * n) (by omega) hrn _ hq
  have hkq : (e₁ ^ 2 - 2 * e₂) / e₂ = k := by exact_mod_cast hk
  have hrel : e₁ ^ 2 = ((k : ℚ) + 2) * e₂ := by
    have h := hkq; rw [div_eq_iff he₂] at h; linear_combination h
  have hkc : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by
    rcases abs_le.1 hk2 with ⟨h1, h2⟩; omega
  have he₁ : ∀ c : ℚ, c ≠ 0 → e₁ ^ 2 = c * e₂ → e₁ ≠ 0 := by
    intro c hc h h0
    have h' : c * e₂ = 0 := by rw [h0] at h; linear_combination -h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact hc h''
    · exact he₂ h''
  rcases hkc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨(0, 1, 0), by simp, ?_⟩
    have : e₁ = 0 := by
      have : e₁ ^ 2 = 0 := by rw [hrel]; push_cast; ring
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    rw [this]; exact same_point_zero e₂ he₂
  · have hc : e₁ ^ 2 = (1 : ℚ) * e₂ := by rw [hrel]; push_cast; ring
    exact ⟨(1, 1, 0), by simp, same_point_c 1 e₁ e₂ (by norm_num) hc (he₁ 1 (by norm_num) hc)⟩
  · have hc : e₁ ^ 2 = (2 : ℚ) * e₂ := by rw [hrel]; push_cast; ring
    exact ⟨(2, 2, 0), by simp, same_point_c 2 e₁ e₂ (by norm_num) hc (he₁ 2 (by norm_num) hc)⟩
  · have hc : e₁ ^ 2 = (3 : ℚ) * e₂ := by rw [hrel]; push_cast; ring
    exact ⟨(3, 3, 0), by simp, same_point_c 3 e₁ e₂ (by norm_num) hc (he₁ 3 (by norm_num) hc)⟩
  · have hc : e₁ ^ 2 = (4 : ℚ) * e₂ := by rw [hrel]; push_cast; ring
    exact ⟨(4, 4, 0), by simp, same_point_c 4 e₁ e₂ (by norm_num) hc (he₁ 4 (by norm_num) hc)⟩


theorem main : H1 → H2 → type_of% @OMA.S_mo_338173_c2.main := by
  rintro ⟨N₁, T₁, h₁⟩ ⟨N₂, T₂, h₂⟩
  refine ⟨max (max N₁ N₂) 1,
    ({(0, 1, 0), (1, 1, 0), (2, 2, 0), (3, 3, 0), (4, 4, 0)} : Finset (ℚ × ℚ × ℚ)) ∪ T₁ ∪ T₂, ?_⟩
  rintro n hn ⟨e₁, e₂, e₃⟩ he hp
  by_cases h₃ : e₃ = 0
  · subst h₃
    obtain ⟨a, ha, hs⟩ := case_zero n (by omega) e₁ e₂ he hp
    exact ⟨a, Finset.mem_union_left _ (Finset.mem_union_left _ ha), hs⟩
  by_cases hr : ∃ r : ℚ, r ^ 3 - e₁ * r ^ 2 + e₂ * r - e₃ = 0
  · obtain ⟨a, ha, hs⟩ := h₁ n (by omega) (e₁, e₂, e₃) h₃ hr hp
    exact ⟨a, Finset.mem_union_left _ (Finset.mem_union_right _ ha), hs⟩
  · obtain ⟨a, ha, hs⟩ := h₂ n (by omega) (e₁, e₂, e₃) h₃ hr hp
    exact ⟨a, Finset.mem_union_right _ ha, hs⟩

end OMA.R_mo_338173_c2_R2
