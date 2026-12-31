import OMAStatements.S_oeis_a262536_c2
import Mathlib.NumberTheory.FLT.Four

-- Credit: @JoakimMunkhammar
-- Source: Zhi-Wei Sun, OEIS A262536, part (i).
open OMA.S_oeis_a262536_c2

namespace OMA.R_oeis_a262536_c2_R1

/-- The nonzero signed errors still possible for fourth powers, in the narrow gap region. -/
def H1 : Prop :=
  ∀ x y z : ℕ, 2 ≤ x → x ≤ y → y < z → 4 * (z-y) < y →
    (x : ℤ)^4 + (y : ℤ)^4 - (z : ℤ)^4 ∉ ({-1, 1, 2} : Finset ℤ)

/-- For higher exponents, only ordered summand bases with a small relative gap remain. -/
def H2 : Prop :=
  ∀ n x y z : ℕ, 5 ≤ n → 2 ≤ x → x ≤ y → y < z → n * (z-y) < y →
    ¬ Exception n x y z → (2 : ℤ)^n - 2 ≤ |(x : ℤ)^n + (y : ℤ)^n - (z : ℤ)^n|


/-- The constant and linear terms in the binomial expansion. -/
theorem binomial_lower (a b k : ℕ) :
    a^(k+1) + (k+1) * b * a^k ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      a^(k+1+1) + (k+1+1)*b*a^(k+1) ≤
          (a^(k+1+1) + (k+1+1)*b*a^(k+1)) + (k+1)*b^2*a^k := Nat.le_add_right _ _
      _ = (a^(k+1) + (k+1)*b*a^k)*(a+b) := by simp only [pow_succ]; ring
      _ ≤ (a+b)^(k+1+1) := by simpa only [pow_succ (a+b) (k+1)] using Nat.mul_le_mul_right (a+b) ih

/-- If the exponent times the gap reaches twice the larger summand base, the target bound holds. -/
private theorem gap_bound {x y d n : ℕ} (hxy : x ≤ y) (hy : 2 ≤ y) (hn : 2*y ≤ n*d) :
    x^n + y^n + 2^n ≤ (y+d)^n := by
  cases n with
  | zero => simp at hn; omega
  | succ k =>
    have h := binomial_lower y d k
    have h₁ : 2*y^ (k+1) ≤ (k+1)*d*y^k := by
      calc
        2*y^(k+1) = (2*y)*y^k := by simp only [pow_succ]; ring
        _ ≤ ((k+1)*d)*y^k := Nat.mul_le_mul_right _ hn
    have h₂ : x^(k+1) ≤ y^(k+1) := Nat.pow_le_pow_left hxy _
    have h₃ : 2^(k+1) ≤ y^(k+1) := Nat.pow_le_pow_left hy _
    omega

/-- Increasing a positive base by at least one increases its nth power by at least 2^n-1. -/
private theorem step_gap {y z n : ℕ} (hy : 0 < y) (hyz : y < z) (hn : 2 ≤ n) :
    y^n + 2^n ≤ z^n + 1 := by
  by_cases hy1 : y = 1
  · subst y
    have h : 2^n ≤ z^n := Nat.pow_le_pow_left (by omega) _
    simpa [add_comm] using Nat.add_le_add_right h 1
  · have hy2 : 2 ≤ y := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    change y^(k+1) + 2^(k+1) ≤ z^(k+1) + 1
    have h := binomial_lower y 1 k
    have h₁ : 2^(k+1) ≤ (k+1)*y^k := by
      calc
        2^(k+1) = 2*2^k := by rw [pow_succ, Nat.mul_comm]
        _ ≤ (k+1)*y^k := Nat.mul_le_mul hn (Nat.pow_le_pow_left hy2 _)
    have h₂ : (y+1)^(k+1) ≤ z^(k+1) := Nat.pow_le_pow_left (by omega) _
    simp only [Nat.mul_one] at h
    omega

/-- The quadratic term leaves room for an additional `2^n` when the leading two summands tie. -/
private theorem gap_bound_strong {x y d n : ℕ} (hxy : x ≤ y) (hy : 2 ≤ y) (hd : 0 < d)
    (hn : 4 ≤ n) (hsize : y ≤ n*d) : x^n + y^n + 2^n ≤ (y+d)^n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  by_cases hy2 : y = 2
  · subst y
    apply gap_bound hxy (by omega)
    calc
      2 * 2 ≤ k + 4 := by omega
      _ = (k + 4) * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ hd
  have hy3 : 3 ≤ y := by omega
  have h16 : 16 ≤ 2*y^2 := calc
    16 ≤ 2*3^2 := by decide
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy3 2)
  have cushion : 2^(k+4) ≤ 2*y^(k+2) := calc
    2^(k+4) = 16*2^k := by ring
    _ ≤ (2*y^2)*y^k := Nat.mul_le_mul h16 (Nat.pow_le_pow_left (by omega : 2 ≤ y) k)
    _ = _ := by ring
  have hs : y^(k+4) ≤ (k+4)*d*y^(k+3) := calc
    y^(k+4) = y*y^(k+3) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hsize
  have hcoef : 2 ≤ (k+3)*d^2 := by
    have h₁ : 1 ≤ d^2 := Nat.one_le_pow _ _ hd
    calc
      2 ≤ (k+3)*1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h₁
  have hc := (cushion.trans (Nat.mul_le_mul_right (y^(k+2)) hcoef))
  have hb := binomial_lower y d (k+2)
  have htotal : y^(k+4) + (k+4)*d*y^(k+3) + (k+3)*d^2*y^(k+2) ≤ (y+d)^(k+4) := calc
    _ = (y^(k+3) + (k+3)*d*y^(k+2))*(y+d) := by ring
    _ ≤ _ := by simpa only [pow_succ (y+d) (k+3)] using Nat.mul_le_mul_right (y+d) hb
  have hx := Nat.pow_le_pow_left hxy (k+4)
  omega

private theorem fourthResidue (t : ℤ) : t ^ 4 % 16 = 0 ∨ t ^ 4 % 16 = 1 := by
  have h₀ : 0 ≤ t % 16 := Int.emod_nonneg _ (by decide)
  have h₁ : t % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  have heq : t ≡ t % 16 [ZMOD 16] := by simp [Int.ModEq]
  have heq4 : t ^ 4 % 16 = (t % 16) ^ 4 % 16 := heq.pow 4
  rw [heq4]
  generalize he : t % 16 = r at *
  interval_cases r <;> decide

private theorem quartic_mod {x y z : ℕ}
    (h : |(x : ℤ)^4 + (y : ℤ)^4 - (z : ℤ)^4| < 14) :
    ((x : ℤ)^4 + (y : ℤ)^4 - (z : ℤ)^4) ∈ ({-1, 0, 1, 2} : Finset ℤ) := by
  have hx := fourthResidue (x : ℤ)
  have hy := fourthResidue (y : ℤ)
  have hz := fourthResidue (z : ℤ)
  rw [abs_lt] at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem quartic_nonzero {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (x : ℤ)^4 + (y : ℤ)^4 - (z : ℤ)^4 ≠ 0 := by
  intro h
  have he : (x : ℤ)^4 + (y : ℤ)^4 = (z : ℤ)^4 := by omega
  exact fermatLastTheoremFour x y z (by omega) (by omega) (by omega) (by exact_mod_cast he)

private theorem ordered (h₁ : H1) (h₂ : H2) {n x y z : ℕ}
    (hn : 3 < n) (hx : 0 < x) (hxy : x ≤ y) (hz : 0 < z)
    (hd : s(x,y) ≠ s(1,z)) (he : ¬ Exception n x y z) :
    (2 : ℤ)^n - 2 ≤ |(x : ℤ)^n + (y : ℤ)^n - (z : ℤ)^n| := by
  have hy : 0 < y := by omega
  rcases lt_trichotomy y z with hyz | hyz | hzy
  · by_cases hx1 : x = 1
    · subst x
      have hg : (y : ℤ)^n + 2^n ≤ (z : ℤ)^n + 1 := by
        exact_mod_cast step_gap hy hyz (by omega : 2 ≤ n)
      simpa only [Nat.cast_one, one_pow] using (show (2 : ℤ)^n - 2 ≤ |(1 : ℤ) + (y : ℤ)^n - (z : ℤ)^n| by
        have ha := neg_le_abs ((1 : ℤ) + (y : ℤ)^n - (z : ℤ)^n)
        omega)
    have hx2 : 2 ≤ x := by omega
    by_cases hnarrow : n*(z-y) < y
    · by_cases hn4 : n=4
      · subst n
        by_contra! hsmall
        have hm := quartic_mod (x:=x) (y:=y) (z:=z) (by norm_num at hsmall ⊢; exact hsmall)
        have hne := quartic_nonzero hx hy hz
        have hbad := h₁ x y z hx2 hxy hyz hnarrow
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hbad
        tauto
      · exact h₂ n x y z (by omega) hx2 hxy hyz hnarrow he
    · have hgap := gap_bound_strong (d:=z-y) hxy (show 2≤y by omega) (by omega)
          (by omega : 4≤n) (by omega : y≤n*(z-y))
      rw [Nat.add_sub_of_le (Nat.le_of_lt hyz)] at hgap
      have hgap' : (x : ℤ)^n + (y : ℤ)^n + 2^n ≤ (z : ℤ)^n := by exact_mod_cast hgap
      have ha := neg_le_abs ((x : ℤ)^n+(y : ℤ)^n-(z : ℤ)^n)
      omega
  · subst z
    have hx1 : x ≠ 1 := by intro h; apply hd; rw [h]
    have hp : (2 : ℤ)^n ≤ (x : ℤ)^n := by exact_mod_cast Nat.pow_le_pow_left (by omega : 2≤x) n
    have ha := le_abs_self ((x : ℤ)^n + (y : ℤ)^n - (y : ℤ)^n)
    omega
  · have hg : (z : ℤ)^n + 2^n ≤ (y : ℤ)^n + 1 := by
      exact_mod_cast step_gap hz hzy (by omega : 2 ≤ n)
    have hxp : 0 ≤ (x : ℤ)^n := by positivity
    have ha := le_abs_self ((x : ℤ)^n + (y : ℤ)^n - (z : ℤ)^n)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262536_c2.main := by
  intro h₁ h₂ n x y z hn hx hy hz hd he
  rcases le_total x y with hxy | hyx
  · exact ordered h₁ h₂ hn hx hxy hz hd he
  · have hd' : s(y,x) ≠ s(1,z) := by rwa [Sym2.eq_swap (a:=y) (b:=x)]
    have he' : ¬ Exception n y x z := by
      simpa only [Exception, Sym2.eq_swap (a:=y) (b:=x)] using he
    simpa only [add_comm ((y : ℤ)^n) ((x : ℤ)^n)] using ordered h₁ h₂ hn hy hyx hz hd' he'

end OMA.R_oeis_a262536_c2_R1
