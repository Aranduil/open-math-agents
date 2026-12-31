import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1

/-
# Erdős Problem 78 (`li_strongly_explicit...R1.H1.R1.H1.R1`): Li [Li23b] `acb -> nmExt` split

Splits `OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1.H1`
(high-entropy strong two-source non-malleable extractor `nmExt`, Theorem 5.1) into:

- `H1`: Existence of an explicit polynomial-time strong non-malleable correlation
  breaker with advice `acb` for two independent `(d, 0.9 d)` sources with linear
  advice length `d / c_a`, linear output length `d / c_m`, and error `2 ^ (-(d / c_e))`
  (Li [Li23b], Lemma 4.1 / Algorithm 2).
- `H2`: Li [Li23b] Algorithm 3 (`alg:nmtext`, 7 steps): converting `acb` into `nmExt`
  using inner-product two-source extractor `bip`, an asymptotically good binary code
  `Enc`, an averaging sampler `samp`, and a strong seeded extractor.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Finset ComplexityTheory

/-- Existence of an explicit polynomial-time strong non-malleable correlation breaker
with advice `acb` for two independent `(d, 0.9 d)` sources (Li [Li23b], Lemma 4.1). -/
def H1 : Prop :=
  ∃ c_a c_m c_e : ℕ, 1 ≤ c_a ∧ 1 ≤ c_m ∧ 1 ≤ c_e ∧
    ∃ acb : ℕ × ℕ × ℕ × ℕ → ℕ, IsPolyTime acb ∧
      ∀ᶠ d : ℕ in atTop,
        let a := d / c_a
        let m := d / c_m
        (∀ x < 2 ^ d, ∀ y < 2 ^ d, ∀ α < 2 ^ a, acb (2 ^ d, x, y, α) < 2 ^ m) ∧
        ∀ (α α' : ℕ), α < 2 ^ a → α' < 2 ^ a → α ≠ α' →
          ∀ (A B : Finset ℕ) (p₁ p₂ q₁ q₂ : ℕ → ℕ),
            (∀ x ∈ A, p₁ x < 2 ^ d ∧ p₂ x < 2 ^ d) →
            (∀ y ∈ B, q₁ y < 2 ^ d ∧ q₂ y < 2 ^ d) →
            (∀ u, 2 ^ (9 * d / 10) * (A.filter fun x => p₁ x = u).card ≤ A.card) →
            (∀ v, 2 ^ (9 * d / 10) * (B.filter fun y => q₁ y = v).card ≤ B.card) →
            2 ^ (d / c_e) * ∑ y ∈ B, ∑ w' ∈ range (2 ^ m), ∑ w ∈ range (2 ^ m),
              Int.natAbs
                (((2 ^ m : ℤ) * ((A.filter fun x =>
                    acb (2 ^ d, p₁ x, q₁ y, α) = w ∧
                    acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ)) -
                 ((A.filter fun x => acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ))
              ≤ 2 * A.card * B.card * 2 ^ m

/-- Conversion from a strong non-malleable correlation breaker with advice `acb` to a
high-entropy strong two-source non-malleable extractor `nmExt` (Li [Li23b], Algorithm 3 /
Theorem 5.1). -/
def H2 : Prop :=
  (∃ c_a c_m c_e : ℕ, 1 ≤ c_a ∧ 1 ≤ c_m ∧ 1 ≤ c_e ∧
    ∃ acb : ℕ × ℕ × ℕ × ℕ → ℕ, IsPolyTime acb ∧
      ∀ᶠ d : ℕ in atTop,
        let a := d / c_a
        let m := d / c_m
        (∀ x < 2 ^ d, ∀ y < 2 ^ d, ∀ α < 2 ^ a, acb (2 ^ d, x, y, α) < 2 ^ m) ∧
        ∀ (α α' : ℕ), α < 2 ^ a → α' < 2 ^ a → α ≠ α' →
          ∀ (A B : Finset ℕ) (p₁ p₂ q₁ q₂ : ℕ → ℕ),
            (∀ x ∈ A, p₁ x < 2 ^ d ∧ p₂ x < 2 ^ d) →
            (∀ y ∈ B, q₁ y < 2 ^ d ∧ q₂ y < 2 ^ d) →
            (∀ u, 2 ^ (9 * d / 10) * (A.filter fun x => p₁ x = u).card ≤ A.card) →
            (∀ v, 2 ^ (9 * d / 10) * (B.filter fun y => q₁ y = v).card ≤ B.card) →
            2 ^ (d / c_e) * ∑ y ∈ B, ∑ w' ∈ range (2 ^ m), ∑ w ∈ range (2 ^ m),
              Int.natAbs
                (((2 ^ m : ℤ) * ((A.filter fun x =>
                    acb (2 ^ d, p₁ x, q₁ y, α) = w ∧
                    acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ)) -
                 ((A.filter fun x => acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ))
              ≤ 2 * A.card * B.card * 2 ^ m) →
  ∃ c_g c_m c_e : ℕ, 1 ≤ c_g ∧ 1 ≤ c_m ∧ 1 ≤ c_e ∧
    ∃ nmExt : ℕ × ℕ × ℕ → ℕ, IsPolyTime nmExt ∧
      ∀ᶠ n : ℕ in atTop,
        let m := n / c_m
        (∀ x < 2 ^ n, ∀ y < 2 ^ n, nmExt (2 ^ n, x, y) < 2 ^ m) ∧
        ∀ (A B : Finset ℕ),
          (∀ a ∈ A, a < 2 ^ n) → (∀ b ∈ B, b < 2 ^ n) →
          2 ^ (n - n / c_g) ≤ A.card → 2 ^ (n - n / c_g) ≤ B.card →
          ∀ (f g : ℕ → ℕ),
            (∀ x < 2 ^ n, f x < 2 ^ n) → (∀ y < 2 ^ n, g y < 2 ^ n) →
            ((∀ x < 2 ^ n, f x ≠ x) ∨ (∀ y < 2 ^ n, g y ≠ y)) →
            2 ^ (n / c_e) * ∑ x ∈ A, ∑ w' ∈ range (2 ^ m), ∑ w ∈ range (2 ^ m),
              Int.natAbs
                (((2 ^ m : ℤ) * ((B.filter fun y =>
                    nmExt (2 ^ n, x, y) = w ∧ nmExt (2 ^ n, f x, g y) = w').card : ℤ)) -
                 ((B.filter fun y => nmExt (2 ^ n, f x, g y) = w').card : ℤ))
              ≤ 2 * A.card * B.card * 2 ^ m

theorem main :
    H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1.H1 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1
