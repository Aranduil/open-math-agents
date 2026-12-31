import OMAReductions.R_oeis_a375204_R1_H2_R1_H2_R1

-- Credit: @artnoage
-- Source: https://oeis.org/A375204
-- A counterexample must avoid several reflection planes in every representation.
namespace OMA.R_oeis_a375204_R1_H2_R1_H2_R1_H1_R1

private lemma sieve {n t : ℤ} (ht : 0 < t) (hn : n < 43*t^2)
    (large : ∀ a b c : ℤ, n = a^2+b^2+c^2 → 3*t ≤ |a|)
    (a b c : ℤ) (e : n = a^2+b^2+c^2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3*t ≤ a ∧ a < 5*t ∧
    ¬ 3 ∣ a+b-c ∧ ¬ 5 ∣ 3*a+4*b ∧ ¬ 7 ∣ a+2*b+3*c ∧
    ¬ 11 ∣ -2*a+3*b+3*c ∧ ¬ 13 ∣ a+3*b+4*c ∧ ¬ 17 ∣ 3*a+5*b := by
  have la := large a b c e
  have lb := large b c a (by rw [e]; ring)
  have lc := large c a b (by rw [e]; ring)
  rw [abs_of_nonneg ha] at la
  rw [abs_of_nonneg hb] at lb
  rw [abs_of_nonneg hc] at lc
  have box (u v w : ℤ) (eq : n = u^2+v^2+w^2) (lv : 3*t ≤ v) (lw : 3*t ≤ w) :
      u < 5*t := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 5*t) h,
      mul_self_le_mul_self (by omega : 0 ≤ 3*t) lv,
      mul_self_le_mul_self (by omega : 0 ≤ 3*t) lw]
  have ua := box a b c e lb lc
  have ub := box b c a (by rw [e]; ring) lc la
  have uc := box c a b (by rw [e]; ring) la lb
  refine ⟨la,ua,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨d,hd⟩
    have h := large (a - (2)*d) (b - (2)*d) (c - (-2)*d) (by
      rw [e]
      linear_combination 4*d*hd)
    exact (abs_lt.mpr ⟨by omega,by omega⟩).not_ge h
  · rintro ⟨d,hd⟩
    obtain ⟨w,hw⟩ : (5:ℤ) ∣ 4*a-3*b := ⟨3*d-a-3*b, by omega⟩
    have h := large w d c (by
      rw [e]
      apply mul_left_cancel₀ (by decide : (25:ℤ) ≠ 0)
      linear_combination (3*a+4*b+5*d)*hd + (4*a-3*b+5*w)*hw)
    exact (abs_lt.mpr ⟨by omega,by omega⟩).not_ge h
  · rintro ⟨d,hd⟩
    have h := large (a - (1)*d) (b - (2)*d) (c - (3)*d) (by
      rw [e]
      linear_combination 2*d*hd)
    exact (abs_lt.mpr ⟨by omega,by omega⟩).not_ge h
  · rintro ⟨d,hd⟩
    have h := large (b - (3)*d) (c - (3)*d) (a - (-2)*d) (by
      rw [e]
      linear_combination 2*d*hd)
    exact (abs_lt.mpr ⟨by omega,by omega⟩).not_ge h
  · rintro ⟨d,hd⟩
    have h := large (a - (1)*d) (b - (3)*d) (c - (4)*d) (by
      rw [e]
      linear_combination 2*d*hd)
    exact (abs_lt.mpr ⟨by omega,by omega⟩).not_ge h
  · rintro ⟨d,hd⟩
    have h := large (a - (3)*d) (b - (5)*d) c (by
      rw [e]
      linear_combination 2*d*hd)
    exact (abs_lt.mpr ⟨by omega,by omega⟩).not_ge h

-- The initial representation has no coordinates divisible by five.
def H1 : Prop :=
  ∀ k n : ℕ, n < 43 * 4 ^ k → ¬ 4 ∣ n →
  ∀ x y z : ℤ, (n : ℤ) = x^2 + y^2 + z^2 →
    0 ≤ x → 0 ≤ y → 0 ≤ z →
    (x%5 = 1 ∨ x%5 = 4) → (y%5 = 1 ∨ y%5 = 4) → (z%5 = 1 ∨ z%5 = 4) →
    (∀ a b c : ℤ, (n : ℤ) = a^2 + b^2 + c^2 → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      3 * (2:ℤ)^k ≤ a ∧ a < 5 * (2:ℤ)^k ∧
      ¬ 3 ∣ a+b-c ∧ ¬ 5 ∣ 3*a+4*b ∧ ¬ 7 ∣ a+2*b+3*c ∧
      ¬ 11 ∣ -2*a+3*b+3*c ∧ ¬ 13 ∣ a+3*b+4*c ∧ ¬ 17 ∣ 3*a+5*b) →
    False

-- The initial representation has exactly one coordinate divisible by five.
def H2 : Prop :=
  ∀ k n : ℕ, n < 43 * 4 ^ k → ¬ 4 ∣ n →
  ∀ x y z : ℤ, (n : ℤ) = x^2 + y^2 + z^2 →
    0 ≤ x → 0 ≤ y → 0 ≤ z →
    5 ∣ x → (y%5 = 1 ∨ y%5 = 4) → (z%5 = 1 ∨ z%5 = 4) →
    (∀ a b c : ℤ, (n : ℤ) = a^2 + b^2 + c^2 → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      3 * (2:ℤ)^k ≤ a ∧ a < 5 * (2:ℤ)^k ∧
      ¬ 3 ∣ a+b-c ∧ ¬ 5 ∣ 3*a+4*b ∧ ¬ 7 ∣ a+2*b+3*c ∧
      ¬ 11 ∣ -2*a+3*b+3*c ∧ ¬ 13 ∣ a+3*b+4*c ∧ ¬ 17 ∣ 3*a+5*b) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a375204_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k n hn h4
  let t := (2 : ℤ)^k
  have ht : 0 < t := by unfold t; positivity
  have bound : (n : ℤ) < 43*t^2 := by
    have h : (n : ℤ) < 43*4^k := by exact_mod_cast hn
    unfold t
    rw [← pow_mul, mul_comm k, pow_mul]
    exact h
  intro _ x y z e lx _ ly _ lz _ _ _ _ rx ry rz
  by_contra! h
  have large : ∀ a b c : ℤ, (n : ℤ) = a^2+b^2+c^2 → 3*t ≤ |a| := h
  have avoid := sieve ht bound large
  have hx : 0 ≤ x := (show 0 ≤ 3*t by omega).trans lx
  have hy : 0 ≤ y := (show 0 ≤ 3*t by omega).trans ly
  have hz : 0 ≤ z := (show 0 ≤ 3*t by omega).trans lz
  have ey : (n:ℤ) = y^2+z^2+x^2 := by rw [e]; ring
  have ez : (n:ℤ) = z^2+x^2+y^2 := by rw [e]; ring
  have uniqueZero (a b c : ℤ) (he : (n:ℤ) = a^2+b^2+c^2)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (ra : a%5 = 0) (rb : b%5 = 0) : False := by
    apply (avoid a b c he ha hb hc).2.2.2.1
    exact dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero ra) _)
      (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero rb) _)
  rcases rx with rx | rx
  · have sy := ry.resolve_left (uniqueZero x y z e hx hy hz rx)
    have sz := rz.resolve_left (fun h0 ↦ uniqueZero z x y ez hz hx hy h0 rx)
    exact h2 k n hn h4 x y z e hx hy hz (Int.dvd_of_emod_eq_zero rx) sy sz avoid
  rcases ry with ry | ry
  · have sz := rz.resolve_left (uniqueZero y z x ey hy hz hx ry)
    exact h2 k n hn h4 y z x ey hy hz hx (Int.dvd_of_emod_eq_zero ry) sz rx avoid
  rcases rz with rz | rz
  · exact h2 k n hn h4 z x y ez hz hx hy (Int.dvd_of_emod_eq_zero rz) rx ry avoid
  exact h1 k n hn h4 x y z e hx hy hz rx ry rz avoid

end OMA.R_oeis_a375204_R1_H2_R1_H2_R1_H1_R1
