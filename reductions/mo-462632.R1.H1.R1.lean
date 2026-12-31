import OMAReductions.R_mo_462632_R1
import Mathlib

/-!
# Parity through the reduced 2-Selmer group
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

Source https://mathoverflow.net/questions/462632, Question 1.
Shift the rational 2-torsion point and quotient by it. The resulting
curve is y² = (x-9p)x(x+3p). In complete 2-descent take the three
squareclasses in that order. The rational 2-torsion classes have all
four even valuation patterns at p. Divide by them to make every
valuation at p even. Signed squarefree representatives then have
support in {2,3}. The last coordinate must be positive at infinity.

H1 asks for the descent formula including the square order of the
2-torsion in Sha. Finiteness of the 2-primary part suffices for the
square via the alternating Cassels-Tate pairing. At p an unramified
triple in the local image must be trivial, since p is odd and the
four local classes from 2-torsion already exhaust that image.
The primitive congruences at 2 and 3 describe local solubility via
compactness. They include the point at infinity with n = 0.

H2 to H4 compute this local set completely for all admissible p.
-/

namespace OMA.R_mo_462632_R1_H1_R1
open OMA.S_mo_462632

/-- The arithmetic input from complete descent and the pairing. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 6 = 1 →
  ∃ (S : Finset (ℤ × ℤ × ℤ)) (k : ℕ), S.card = 2^(mordellWeilRank p + 2*k) ∧
    ∀ a b c : ℤ, (a,b,c) ∈ S ↔
      (a ∈ ({1,2,3,6,-1,-2,-3,-6} : Finset ℤ) ∧
      b ∈ ({1,2,3,6,-1,-2,-3,-6} : Finset ℤ) ∧ c ∈ ({1,2,3,6} : Finset ℤ) ∧
      a*b*c ∈ ({1,4,9,36} : Finset ℤ)) ∧
      (∀ q : ℤ, q = 2 ∨ q = 3 → ∀ m : ℕ, ∃ s t w n : ℤ,
        (n % q ≠ 0 ∨ (b * t^2) % q ≠ 0) ∧
        b*t^2 - a*s^2 ≡ 9*(p:ℤ)*n^2 [ZMOD q^m] ∧
        c*w^2 - b*t^2 ≡ 3*(p:ℤ)*n^2 [ZMOD q^m]) ∧
      IsSquare (a : ZMod p) ∧ IsSquare (b : ZMod p) ∧ IsSquare (c : ZMod p)

/-- Local upper bound, with no tests required above 3. -/
def H2 : Prop := ∀ p : ℕ, p % 6 = 1 → ∀ a b c : ℤ,
    (a ∈ ({1,2,3,6,-1,-2,-3,-6} : Finset ℤ) ∧
      b ∈ ({1,2,3,6,-1,-2,-3,-6} : Finset ℤ) ∧ c ∈ ({1,2,3,6} : Finset ℤ) ∧
      a*b*c ∈ ({1,4,9,36} : Finset ℤ)) →
    (∀ q : ℤ, q = 2 ∨ q = 3 → ∀ m : ℕ, ∃ s t w n : ℤ,
        (n % q ≠ 0 ∨ (b * t^2) % q ≠ 0) ∧
        b*t^2 - a*s^2 ≡ 9*(p:ℤ)*n^2 [ZMOD q^m] ∧
        c*w^2 - b*t^2 ≡ 3*(p:ℤ)*n^2 [ZMOD q^m]) →
    (a,b,c) ∈ (if p % 8 = 1 then ({(1,1,1),(-1,-3,3),(3,1,3),(-3,-3,1)} : Finset (ℤ × ℤ × ℤ))
      else if p % 8 = 5 then {(1,1,1),(-1,-3,3)} else {(1,1,1),(-3,-3,1)})

/-- All surviving triples lift at 2 and 3 to arbitrary precision. -/
def H3 : Prop := ∀ p : ℕ, p % 6 = 1 → ∀ a b c : ℤ,
    (a,b,c) ∈ (if p % 8 = 1 then ({(1,1,1),(-1,-3,3),(3,1,3),(-3,-3,1)} : Finset (ℤ × ℤ × ℤ))
      else if p % 8 = 5 then {(1,1,1),(-1,-3,3)} else {(1,1,1),(-3,-3,1)}) →
    ∀ q : ℤ, q = 2 ∨ q = 3 → ∀ m : ℕ, ∃ s t w n : ℤ,
        (n % q ≠ 0 ∨ (b * t^2) % q ≠ 0) ∧
        b*t^2 - a*s^2 ≡ 9*(p:ℤ)*n^2 [ZMOD q^m] ∧
        c*w^2 - b*t^2 ≡ 3*(p:ℤ)*n^2 [ZMOD q^m]

/-- The real sign, prime support and the splitting test at p. -/
def H4 : Prop := ∀ p : ℕ, p.Prime → p % 6 = 1 → RepresentedBy p 3 → ∀ a b c : ℤ,
    (a,b,c) ∈ (if p % 8 = 1 then ({(1,1,1),(-1,-3,3),(3,1,3),(-3,-3,1)} : Finset (ℤ × ℤ × ℤ))
      else if p % 8 = 5 then {(1,1,1),(-1,-3,3)} else {(1,1,1),(-3,-3,1)}) →
    (a ∈ ({1,2,3,6,-1,-2,-3,-6} : Finset ℤ) ∧
      b ∈ ({1,2,3,6,-1,-2,-3,-6} : Finset ℤ) ∧ c ∈ ({1,2,3,6} : Finset ℤ) ∧
      a*b*c ∈ ({1,4,9,36} : Finset ℤ)) ∧
    IsSquare (a : ZMod p) ∧ IsSquare (b : ZMod p) ∧ IsSquare (c : ZMod p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_462632_R1.H1 := by
  intro descent upper lift split p hp h6 rep
  obtain ⟨S,k,hc,hs⟩ := descent p hp h6
  let T := (if p % 8 = 1 then ({(1,1,1),(-1,-3,3),(3,1,3),(-3,-3,1)} : Finset (ℤ × ℤ × ℤ))
      else if p % 8 = 5 then {(1,1,1),(-1,-3,3)} else {(1,1,1),(-3,-3,1)})
  have eq : S = T := by
    ext ⟨a,b,c⟩
    rw [hs]
    constructor
    · rintro ⟨hy,hz,_⟩
      exact upper p h6 a b c hy hz
    · intro h
      obtain ⟨hy,hz⟩ := split p hp h6 rep a b c h
      exact ⟨hy,lift p h6 a b c h,hz⟩
  rw [eq] at hc
  have inj : Function.Injective (fun i : ℕ => (2:ℕ)^i) :=
    (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective
  rw [Nat.even_iff]
  by_cases h : p % 8 = 1
  · have ht : T.card = 2^2 := by dsimp [T]; rw [if_pos h]; decide
    have e := inj (ht.symm.trans hc)
    omega
  · have ht : T.card = 2^1 := by dsimp [T]; rw [if_neg h]; split <;> decide
    have e := inj (ht.symm.trans hc)
    omega

end OMA.R_mo_462632_R1_H1_R1
