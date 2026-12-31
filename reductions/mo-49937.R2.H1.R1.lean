import OMAReductions.R_mo_49937_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- The fixed abc exponent needed in @qtyan0721's reduction of Bennett's
-- fake CM question. We use the finite crossing obstruction and its
-- implication for rational abc. Both steps have separate Lean proofs.
-- Source: https://mathoverflow.net/questions/49937
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Adapted from the Lean 4.33.1 port by @laurilehtinen, @ddanila and
-- others in ABC.abc.variants.lt_constant_mul.R3, under Apache 2.0.
namespace OMA.R_mo_49937_R2_H1_R1

lemma integral_bound
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) :
    ∃ C : ℕ, 0 < C ∧ ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      c^11 ≤ C * (∏ p ∈ (a * b * c).primeFactors, p : ℕ)^12 := by
  obtain ⟨K,hK,hf⟩ := h (1/11) (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_gt (K^11)
  refine ⟨C,by exact_mod_cast (pow_pos hK 11).trans hC,?_⟩
  intro a b c ha hb hc he
  have bound := hf a b c ha hb hc he
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) bound 11
  let r := ∏ p ∈ (a*b*c).primeFactors, p
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg r),
    show (1+1/11 : ℝ)*(↑(11 : ℕ):ℝ) = (↑(12 : ℕ):ℝ) by norm_num, Real.rpow_natCast] at hp
  exact_mod_cast hp.trans (mul_le_mul_of_nonneg_right hC.le (pow_nonneg (Nat.cast_nonneg r) 12))

def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : Fin (2 ^ w), ∃ n : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ e i * ↑(∑ a, ∑ b, ∑ c, ∑ d,
             f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * n| ≤ (2 ^ (A * w))⁻¹

def H2 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : Fin (2 ^ w), ∃ n : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ e i * ↑(∑ a, ∑ b, ∑ c, ∑ d,
             f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * n| ≤ (2 ^ (A * w))⁻¹) →
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_mo_49937_R2.H1 := by
  intro h₁ h₂
  obtain ⟨C,hC,h⟩ := integral_bound (h₂ h₁)
  refine ⟨C,hC,?_⟩
  intro a b ha hb hab
  rw [Nat.radical_eq_prod_primeFactors]
  exact h a b (a+b) ha hb hab rfl

end OMA.R_mo_49937_R2_H1_R1
