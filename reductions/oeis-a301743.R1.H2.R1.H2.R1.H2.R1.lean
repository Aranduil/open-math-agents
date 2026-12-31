import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# A301743. Sparse failed shifts from zero-ending and nonzero-ending minimal stuck prefixes

Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini).
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The sparse-failed-shift leaf `R1.H2.R1.H2.R1.H2` is from `Window.lean`
(PR 400065); the minimal-stuck-representative compression (9-to-1 fiber bound)
is adapted from `Narrow.lean` in
https://github.com/Magicalliuning/math-research-supplements/tree/170f59d/increments/sum301.

Reduces the open leaf `oeis-a301743.R1.H2.R1.H2.R1.H2` to two disjoint regimes
of minimal stuck prefixes `y ∈ A n` (the least attained post-seed prefix in its
terminal residue class modulo `10^d`, `10^d ≤ y < 10^(d+1)`):
* `H1`: zero-ending minimal stuck prefixes (`y % 10 = 0`) have vanishing
  relative density in `A n`.
* `H2`: nonzero-ending minimal stuck prefixes (`y % 10 ≠ 0`) have vanishing
  relative density in `A n`.

Both hypotheses remain open.
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a301743
open scoped Classical

private theorem minimize_loss {P : ℕ → Prop} {x d : ℕ}
    (hpx : P x) (hi : x < 10 ^ (d + 1)) (hn : ¬ P (x % 10 ^ d)) :
    ∃ y, (P y ∧ 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
      ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z) ∧
      y ≤ x ∧ y % 10 ^ d = x % 10 ^ d := by
  have ex : ∃ v, P v ∧ v % 10 ^ d = x % 10 ^ d := ⟨x, hpx, rfl⟩
  let y := Nat.find ex
  have hey : P y ∧ y % 10 ^ d = x % 10 ^ d := Nat.find_spec ex
  have le : y ≤ x := Nat.find_min' ex ⟨hpx, rfl⟩
  have lo : 10 ^ d ≤ y := by
    by_contra! lt
    exact hn (((Nat.mod_eq_of_lt lt).symm.trans hey.2) ▸ hey.1)
  refine ⟨y, ⟨hey.1, lo, le.trans_lt hi, ?_⟩, le, hey.2⟩
  exact fun z hlt hz hP => Nat.find_min ex hlt ⟨hP, hz.trans hey.2⟩

private theorem card_loss_le_nine_mul_stuck (P : ℕ → Prop) (n : ℕ) :
    let A := (Finset.range (10 ^ n)).filter P
    let B := A.filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    let S := A.filter (fun y =>
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    B.card ≤ 9 * S.card := by
  intro A B S
  let U := Finset.Ico 1 10 ×ˢ S
  let restore : ℕ × ℕ → ℕ :=
    fun z => z.2 % 10 ^ (Nat.log 10 z.2) + 10 ^ (Nat.log 10 z.2) * z.1
  have sub : B ⊆ U.image restore := by
    intro x hx
    obtain ⟨hxA, d, hi, hno⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxR, hpx⟩ := Finset.mem_filter.mp hxA
    obtain ⟨y, sy, hle, hmod⟩ := minimize_loss hpx hi hno
    have hpow : 0 < 10 ^ d := by positivity
    have hlog : Nat.log 10 y = d :=
      (Nat.log_eq_iff (.inr ⟨by decide, (hpow.trans_le sy.2.1).ne'⟩)).mpr ⟨sy.2.1, sy.2.2.1⟩
    have hlo : 1 ≤ x / 10 ^ d :=
      (Nat.le_div_iff_mul_le hpow).mpr (by rw [one_mul]; exact sy.2.1.trans hle)
    have hhi : x / 10 ^ d < 10 :=
      (Nat.div_lt_iff_lt_mul hpow).mpr (by rw [← pow_succ']; exact hi)
    have hyS : y ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hle.trans_lt (Finset.mem_range.mp hxR)), sy.1⟩,
        d, sy.2.1, sy.2.2.1, sy.2.2.2⟩
    refine Finset.mem_image.mpr ⟨(x / 10 ^ d, y),
      Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hyS⟩, ?_⟩
    change y % 10 ^ (Nat.log 10 y) + 10 ^ (Nat.log 10 y) * (x / 10 ^ d) = x
    rw [hlog, hmod, Nat.mod_add_div]
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Nat.card_Ico]

/-- Zero-ending minimal stuck representatives (`y % 10 = 0`) have vanishing
relative density in `A n`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let S0 := fun t => (A t).filter (fun y =>
      y % 10 = 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S0 n).card ≤ (A n).card

/-- Nonzero-ending minimal stuck representatives (`y % 10 ≠ 0`) have vanishing
relative density in `A n`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let S1 := fun t => (A t).filter (fun y =>
      y % 10 ≠ 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S1 n).card ≤ (A n).card

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1_H2_R1.H2 := by
  intro h0 h1 a ha hv P A B L
  obtain ⟨N0, hN0⟩ := h0 a ha hv (18 * L)
  obtain ⟨N1, hN1⟩ := h1 a ha hv (18 * L)
  refine ⟨max N0 N1, ?_⟩
  intro n hn
  let S := (A n).filter (fun y =>
    ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
  let S0 := (A n).filter (fun y =>
    y % 10 = 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
      ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
  let S1 := (A n).filter (fun y =>
    y % 10 ≠ 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
      ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
  have hsplit : S ⊆ S0 ∪ S1 := by
    intro y hy
    obtain ⟨hyA, hst⟩ := Finset.mem_filter.mp hy
    by_cases hz : y % 10 = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyA, hz, hst⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyA, hz, hst⟩)
  have hScard : S.card ≤ S0.card + S1.card :=
    (Finset.card_le_card hsplit).trans (Finset.card_union_le S0 S1)
  have h9 : (B n).card ≤ 9 * S.card := card_loss_le_nine_mul_stuck P n
  have hbound0 : 18 * L * S0.card ≤ (A n).card := hN0 n ((le_max_left N0 N1).trans hn)
  have hbound1 : 18 * L * S1.card ≤ (A n).card := hN1 n ((le_max_right N0 N1).trans hn)
  have h2 : 2 * (L * (B n).card) ≤ 2 * (A n).card := by
    calc
      2 * (L * (B n).card) ≤ 2 * (L * (9 * S.card)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L h9)
      _ = 18 * L * S.card := by ring
      _ ≤ 18 * L * (S0.card + S1.card) := Nat.mul_le_mul_left (18 * L) hScard
      _ = 18 * L * S0.card + 18 * L * S1.card := Nat.mul_add _ _ _
      _ ≤ (A n).card + (A n).card := Nat.add_le_add hbound0 hbound1
      _ = 2 * (A n).card := by ring
  omega

end OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1
