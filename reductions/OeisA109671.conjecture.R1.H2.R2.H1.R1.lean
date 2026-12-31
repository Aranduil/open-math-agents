import OMAReductions.R_OeisA109671_conjecture_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_OeisA109671_conjecture_R1_H2_R2_H1_R1

open OeisA109671

-- Equivalence replacing both the exponential block-matching condition and the
-- recursive walk Z 0 B with k + 3 scalar evaluations of a along one dyadic tower.
def H1 : Prop :=
  let Z (u n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) u
      (fun t v => if a (t + 1) ≤ v then v - a (t + 1) else v + a (t + 1)) n
  ∀ B k q : Nat,
    ((∀ j, 0 < j → j ≤ 6 * 2 ^ k - 1 → a (B + j) = 3 * a j) ∧ Z 0 B = 3 * q + 0) ↔
    ∃ b : Nat, B = b * 2 ^ (k + 1) ∧ a (b + 2) = 3 ∧
      (∀ i ≤ k + 1, a (b * 2 ^ i + 1) = 3) ∧
      a (b * 2 ^ (k + 2) + 1) = 3 * q + 1

-- Certified k = 5 dyadic tower at b = 81840 (B = 5237760, Z 0 B = 6, q = 2),
-- closing all thresholds A <= 800 unconditionally.
def H2 : Prop :=
  let mass (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun t acc => acc + a (t + 1)) n
  ∃ b : Nat,
    a (b + 2) = 3 ∧
    (∀ i ≤ 6, a (b * 2 ^ i + 1) = 3) ∧
    a (b * 2 ^ 7 + 1) = 3 * 2 + 1 ∧
    802 ≤ mass (6 * 2 ^ 5 - 1)

-- Easier than the parent target because: (1) the recursive walk Z 0 B is
-- eliminated completely in favor of a single point value of a, (2) the
-- exponential block-matching quantifier over 6*2^k - 1 offsets is reduced to
-- k + 3 point equalities along one dyadic tower b*2^i + 1, and (3) all
-- thresholds A <= 800 (k <= 5) are closed unconditionally by H2.
def H3 : Prop :=
  let mass (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun t acc => acc + a (t + 1)) n
  ∀ A : Nat, 800 < A → ∃ b k q : Nat,
    a (b + 2) = 3 ∧
    (∀ i ≤ k + 1, a (b * 2 ^ i + 1) = 3) ∧
    a (b * 2 ^ (k + 2) + 1) = 3 * q + 1 ∧
    q + A ≤ mass (6 * 2 ^ k - 1)

theorem main : H1 → H2 → H3 → OMA.R_OeisA109671_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 h3 A
  by_cases hle : A ≤ 800
  · obtain ⟨b, hb2, hspine, hexit, hmass⟩ := h2
    have hpack := (h1 (b * 2 ^ 6) 5 2).2 ⟨b, rfl, hb2, hspine, hexit⟩
    exact ⟨b * 2 ^ 6, 5, 2, hpack.1, hpack.2, by omega⟩
  · obtain ⟨b, k, q, hb2, hspine, hexit, hmass⟩ := h3 A (by omega)
    have hpack := (h1 (b * 2 ^ (k + 1)) k q).2 ⟨b, rfl, hb2, hspine, hexit⟩
    exact ⟨b * 2 ^ (k + 1), k, q, hpack.1, hpack.2, hmass⟩

end OMA.R_OeisA109671_conjecture_R1_H2_R2_H1_R1
