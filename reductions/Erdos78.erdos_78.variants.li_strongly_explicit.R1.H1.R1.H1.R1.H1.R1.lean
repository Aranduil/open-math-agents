import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1

/-
# Erdős Problem 78 (`li_strongly_explicit.R1.H1.R1.H1.R1.H1`): Li [Li23b] `nmExt -> snmExt` split

Splits `OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1.H1`
(explicit polynomial-time strong seeded `t`-non-malleable 1-bit extractors with
`O(log w)` seed and entropy) into two independently provable components following
Xin Li (FOCS 2023, arXiv:2303.06802, Theorem 5.1 & Theorem 6.1):

- `H1`: Existence of an explicit polynomial-time strong two-source non-malleable
  extractor `nmExt` for `(n, (1 - 1/c_g) n)` sources with linear output length
  `m = n / c_m` and exponentially small error `2 ^ (-(n / c_e))` (Theorem 5.1).
- `H2`: Conversion from any such `nmExt` to explicit polynomial-time strong seeded
  `t`-non-malleable 1-bit extractors for all fixed `t ≥ 1, c ≥ 1` (Lemma 6.2 &
  Theorem 6.1, using GUV seeded extractors, averaging samplers, Raz's extractor,
  and an asymptotically good binary code).
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1

open Filter Finset ComplexityTheory

/-- Existence of an explicit polynomial-time strong two-source non-malleable extractor
for `(n, (1 - 1/c_g) n)` sources with linear output length `n / c_m` and error
`2 ^ (-(n / c_e))` (Li [Li23b], Theorem 5.1). -/
def H1 : Prop :=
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

/-- Conversion from a high-entropy strong two-source non-malleable extractor to
explicit polynomial-time strong seeded `t`-non-malleable 1-bit extractors for all
fixed `t ≥ 1` and `c ≥ 1` (Li [Li23b], Lemma 6.2 & Theorem 6.1). -/
def H2 : Prop :=
  (∃ c_g c_m c_e : ℕ, 1 ≤ c_g ∧ 1 ≤ c_m ∧ 1 ≤ c_e ∧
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
              ≤ 2 * A.card * B.card * 2 ^ m) →
  ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
    ∃ C : ℕ, 1 ≤ C ∧ ∃ snm : ℕ × ℕ × ℕ → Bool, IsPolyTime snm ∧
      ∀ᶠ w : ℕ in atTop,
        let d := C * Nat.clog 2 w
        ∀ (A : Finset ℕ), (∀ a ∈ A, a < 2 ^ w) → w ^ C ≤ A.card →
          ∀ (tamper : Fin t → Fin (2 ^ d) → Fin (2 ^ d)),
            (∀ i y, tamper i y ≠ y) →
            w ^ c * ∑ y : Fin (2 ^ d), ∑ v : Fin t → Bool,
              Int.natAbs
                (((A.filter fun x =>
                    (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧
                    snm (2 ^ w, x, y.val) = true).card : ℤ) -
                 ((A.filter fun x =>
                    (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧
                    snm (2 ^ w, x, y.val) = false).card : ℤ))
              ≤ 2 * A.card * 2 ^ d

theorem main :
    H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1.H1 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1
