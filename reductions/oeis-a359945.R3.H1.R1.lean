import OMAReductions.R_oeis_a359945_R3

namespace OMA.R_oeis_a359945_R3_H1_R1
open Filter

def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    let L := Fin (2 ^ w)
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, L → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w ∧ |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : L, ∃ p : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (e i) *
           ↑(∑ a, ∑ b, ∑ c, ∑ d, f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * p| ≤ (2 ^ (A * w))⁻¹

def H2 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    let L := Fin (2 ^ w)
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, L → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w ∧ |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : L, ∃ p : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (e i) *
           ↑(∑ a, ∑ b, ∑ c, ∑ d, f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * p| ≤ (2 ^ (A * w))⁻¹) →
  ∀ (B C : ℕ) (s : Bool), 1 + B = C → 0 < B →
    let T : ℕ → ℚ := fun v => match v with|1=>0.81718|2=>0.63436|3=>0.5308|4=>0.3687|5=>0.2836|6=>0.2295|7=>0.1915|8=>0.1630|9=>0.1407|10=>0.1226|11=>0.1076|12=>0.0948|13=>0.0836|14=>0.0739|15=>0.0651|16=>0.0573|17=>0.0501|18=>0.0435|19=>0.0375|20=>0.0318|21=>0.0265|22=>0.0215|23=>0.0168|24=>0.0123|25=>0.0080|26=>0.0039|_=>0
    let F : ℕ → ℚ := fun v => match v with|1=>0.64899|2=>0.29798|3=>0.4033|4=>0.2802|5=>0.2155|6=>0.1744|7=>0.1455|8=>0.1239|9=>0.1070|10=>0.0932|11=>0.0818|12=>0.0720|13=>0.0636|14=>0.0562|15=>0.0495|16=>0.0436|17=>0.0381|18=>0.0332|19=>0.0285|20=>0.0242|21=>0.0202|22=>0.0164|23=>0.0128|24=>0.0094|25=>0.0062|26=>0.0030|_=>0
    (if s then (0.14899 : ℝ) else 0.31718) * Real.log B +
      (if s then (0.31718 : ℝ) else 0.14899) * Real.log C -
      ∑ p ∈ (B * C).primeFactors,
        (if s then (F (B.factorization p) : ℝ) + T (C.factorization p)
         else (T (B.factorization p) : ℝ) + F (C.factorization p)) * Real.log p
      ≤ max (Real.log C / 3) 8.8 + 7

theorem main : H1 → H2 → OMA.R_oeis_a359945_R3.H1 := fun h k => k h

end OMA.R_oeis_a359945_R3_H1_R1
