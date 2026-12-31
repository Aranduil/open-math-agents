import OMAReductions.R_mo_514611_R1_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_mo_514611_R1_H2_R1_H2_R1_H1_R1

open Polynomial OMA.S_mo_514611
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 7 ≤ p → p % 8 = 1 →
    (∀ q : ℕ, q.Prime → 2 < q → q < p → q ∣ p - 1 →
      IsSquare ((-1 : ZMod q) ^ ((p - 1) / 2) *
        (1 - (((p - 1) / q : ℕ) : ZMod q) ^ (((p - 1) / q) * (q - 1)) *
          (1 + (((p - 1) / q : ℕ) : ZMod q)) ^ ((p - 1) / q + 1)))) →
    (∀ q : ℕ, q.Prime → 2 < q → q < p → q ∣ p + 1 →
      IsSquare ((-1 : ZMod q) ^ ((p + 1) / 2) *
        (1 - (((p + 1) / q : ℕ) : ZMod q) ^ (((p + 1) / q) * (q - 1)) *
          (1 - (((p + 1) / q : ℕ) : ZMod q)) ^ ((p + 1) / q - 1)))) →
    letI : Fact (((f p).map (algebraMap ℚ (f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f p)⟩
    ∃ σ : (f p).Gal,
      Equiv.Perm.sign (Gal.galActionHom (f p) (f p).SplittingField σ) = -1 ∧
      ∀ x, Gal.galActionHom (f p) (f p).SplittingField σ x ≠ x

open Classical in

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 7 ≤ p → p % 8 = 1 →
    (∀ q : ℕ, q.Prime → 2 < q → q < p → q ∣ p - 1 →
      IsSquare ((-1 : ZMod q) ^ ((p - 1) / 2) *
        (1 - (((p - 1) / q : ℕ) : ZMod q) ^ (((p - 1) / q) * (q - 1)) *
          (1 + (((p - 1) / q : ℕ) : ZMod q)) ^ ((p - 1) / q + 1)))) →
    (∀ q : ℕ, q.Prime → 2 < q → q < p → q ∣ p + 1 →
      IsSquare ((-1 : ZMod q) ^ ((p + 1) / 2) *
        (1 - (((p + 1) / q : ℕ) : ZMod q) ^ (((p + 1) / q) * (q - 1)) *
          (1 - (((p + 1) / q : ℕ) : ZMod q)) ^ ((p + 1) / q - 1)))) →
    letI : Fact (((f p).map (algebraMap ℚ (f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f p)⟩
    ∃ σ : (f p).Gal,
      Equiv.Perm.sign (Gal.galActionHom (f p) (f p).SplittingField σ) = -1 ∧
      ∀ x, Gal.galActionHom (f p) (f p).SplittingField σ x ≠ x

open Classical in

theorem main : H1 → H2 → OMA.R_mo_514611_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_514611_R1_H2_R1_H2_R1_H1_R1
