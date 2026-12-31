import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1
import Mathlib.Data.Nat.Log

/-
# Erdős Problem 78 (`li_strongly_explicit.R1.H1.R1.H1`): Li [Li23b] seeded t-non-malleable extractor split

Splits `Erdos78.erdos_78.variants.li_strongly_explicit.R1.H1.R1.H1` (the `1/4`-error
strongly explicit two-source extractor on `[0, 2^w)` for min-entropy `D * log w`)
into two independently provable components following Xin Li (FOCS 2023,
arXiv:2303.06802, Section 6.1):

- `H1`: For every fixed tampering degree `t ≥ 1` and polynomial error exponent `c ≥ 1`,
  there exists a constant `C ≥ 1` and a polynomial-time strong seeded
  `t`-non-malleable 1-bit extractor `snm` with seed length `d = C * Nat.clog 2 w`,
  min-entropy threshold `w ^ C ≤ |A|`, and total variation error `≤ 1 / w ^ c`.
- `H2`: The BDT16 / CZ15 conversion from such strong seeded `t`-non-malleable
  extractors to a `1/4`-error strongly explicit two-source extractor on `[0, 2^w)`.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1

open Filter Finset ComplexityTheory

/-- Existence of explicit polynomial-time strong seeded `t`-non-malleable 1-bit extractors
for all fixed tampering degrees `t ≥ 1` and polynomial error exponents `c ≥ 1` (Li [Li23b] Thm 6.3). -/
def H1 : Prop :=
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

/-- BDT16 / CZ15 conversion from strong seeded `t`-non-malleable 1-bit extractors
with `O(log w)` seed and entropy to a `1/4`-error strongly explicit two-source extractor. -/
def H2 : Prop :=
  (∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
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
              ≤ 2 * A.card * 2 ^ d) →
  ∃ D : ℕ, ∃ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset ℕ,
      (∀ a ∈ A, a < 2 ^ w) → (∀ b ∈ B, b < 2 ^ w) →
      w ^ D ≤ A.card → w ^ D ≤ B.card →
      ∀ c : Bool, A.card * B.card ≤
        4 * ((A ×ˢ B).filter (fun z => f (2 ^ w, z.1, z.2) = c)).card

theorem main :
    H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1.H1 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1
