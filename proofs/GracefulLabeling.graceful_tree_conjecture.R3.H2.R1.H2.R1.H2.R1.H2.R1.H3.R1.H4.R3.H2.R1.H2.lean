import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Generalized Bahls-Lake-Wertheim (2010) + Panpa-Poomsa-ard (2016) spiders
-- S(1^a, k^(2r+1-c), (k+1)^c, L^1) are graceful for all k >= 1, c <= 2r+1, a >= 0, L >= 0.

open SimpleGraph
open OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1

namespace OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2

inductive BLWVert (k r c a L : ℕ) : Type
  | center : BLWVert k r c a L
  | leaf (j : Fin a) : BLWVert k r c a L
  | legA (i : Fin (r + 1)) (t : Fin k) : BLWVert k r c a L
  | legB (i : Fin r) (t : Fin k) : BLWVert k r c a L
  | tipA (i : Fin ((c + 1) / 2)) : BLWVert k r c a L
  | tipB (i : Fin (c / 2)) : BLWVert k r c a L
  | extra (t : Fin L) : BLWVert k r c a L

def BLWStep (k r c a L : ℕ) : BLWVert k r c a L → BLWVert k r c a L → Prop
  | .center, .leaf _ => True
  | .center, .legA _ t => t.val = 0
  | .legA i₁ t₁, .legA i₂ t₂ => i₁ = i₂ ∧ t₁.val + 1 = t₂.val
  | .center, .legB _ t => t.val = 0
  | .legB i₁ t₁, .legB i₂ t₂ => i₁ = i₂ ∧ t₁.val + 1 = t₂.val
  | .legA i₁ t₁, .tipA i₂ => i₁.val = i₂.val ∧ t₁.val + 1 = k
  | .legB i₁ t₁, .tipB i₂ => i₁.val = i₂.val ∧ t₁.val + 1 = k
  | .center, .extra t => t.val = 0
  | .extra t₁, .extra t₂ => t₁.val + 1 = t₂.val
  | _, _ => False

/-- Equivalence between `BLWVert` and an explicit finite sum type for cardinality counting. -/
def vertEquiv (k r c a L : ℕ) :
    BLWVert k r c a L ≃
      Unit ⊕ Fin a ⊕ (Fin (r + 1) × Fin k) ⊕ (Fin r × Fin k) ⊕
        Fin ((c + 1) / 2) ⊕ Fin (c / 2) ⊕ Fin L where
  toFun
    | .center => Sum.inl ()
    | .leaf j => Sum.inr (Sum.inl j)
    | .legA i t => Sum.inr (Sum.inr (Sum.inl (i, t)))
    | .legB i t => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, t))))
    | .tipA i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | .tipB i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    | .extra t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))))
  invFun
    | Sum.inl () => .center
    | Sum.inr (Sum.inl j) => .leaf j
    | Sum.inr (Sum.inr (Sum.inl (i, t))) => .legA i t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, t)))) => .legB i t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .tipA i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => .tipB i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))) => .extra t
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | j | ⟨i, t⟩ | ⟨i, t⟩ | i | i | t <;> rfl

lemma card_blwVert (k r c a L : ℕ) :
    @Fintype.card (BLWVert k r c a L) (Fintype.ofEquiv _ (vertEquiv k r c a L).symm) =
      1 + a + (2 * r + 1) * k + c + L := by
  let _ : Fintype (BLWVert k r c a L) := Fintype.ofEquiv _ (vertEquiv k r c a L).symm
  rw [Fintype.card_congr (vertEquiv k r c a L)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
  have h1 : (r + 1) * k + r * k = (2 * r + 1) * k := by ring
  omega

/-- Base center-0 labeling of `S(1^a, k^(2r+1-c), (k+1)^c)` (non-extra vertices). -/
def lab0 (k r c a L : ℕ) : BLWVert k r c a L → ℕ
  | .center => 0
  | .leaf j => (2 * r + 1) * k + c + 1 + j.val
  | .legA i t =>
      if t.val % 2 = 0 then (2 * r + 1) * k + c - (t.val / 2) * (2 * r + 1) - i.val
      else ((t.val + 1) / 2) * (2 * r + 1) - r + i.val
  | .legB i t =>
      if t.val % 2 = 0 then 1 + (t.val / 2) * (2 * r + 1) + i.val
      else (2 * r + 1) * k + c - ((t.val + 1) / 2) * (2 * r + 1) + r - i.val
  | .tipA i =>
      if k % 2 = 1 then ((k - 1) / 2) * (2 * r + 1) + r + 1 + i.val
      else (k / 2) * (2 * r + 1) + c - i.val
  | .tipB i =>
      if k % 2 = 1 then ((k - 1) / 2) * (2 * r + 1) + r + c - i.val
      else (k / 2) * (2 * r + 1) + 1 + i.val
  | .extra _ => 0

/-- Full graceful labeling of `S(1^a, k^(2r+1-c), (k+1)^c, L^1)`: shifts `lab0` by `L / 2` and
zigzags the extra leg of length `L` into the outer labels. -/
def lab (k r c a L : ℕ) : BLWVert k r c a L → ℕ
  | .extra t =>
      let m₁ := (2 * r + 1) * k + c + a
      let s := L / 2
      if t.val % 2 = 0 then s + m₁ + t.val / 2 + 1
      else s - (t.val + 1) / 2
  | v => L / 2 + lab0 k r c a L v

/-- Upper bound of the LOW band of `lab0` (legB at even levels, legA at odd levels). -/
def lowMax (k r : ℕ) : ℕ :=
  if k % 2 = 1 then ((k - 1) / 2) * (2 * r + 1) + r else (k / 2) * (2 * r + 1)

lemma dk_of_odd {k r : ℕ} (hk : k % 2 = 1) :
    (2 * r + 1) * k = 2 * (((k - 1) / 2) * (2 * r + 1)) + (2 * r + 1) := by
  have hk2 : k = 2 * ((k - 1) / 2) + 1 := by omega
  calc (2 * r + 1) * k = (2 * r + 1) * (2 * ((k - 1) / 2) + 1) := congrArg ((2 * r + 1) * ·) hk2
    _ = 2 * (((k - 1) / 2) * (2 * r + 1)) + (2 * r + 1) := by ring

lemma dk_of_even {k r : ℕ} (hk : k % 2 ≠ 1) :
    (2 * r + 1) * k = 2 * ((k / 2) * (2 * r + 1)) := by
  have hk2 : k = 2 * (k / 2) := by omega
  calc (2 * r + 1) * k = (2 * r + 1) * (2 * (k / 2)) := congrArg ((2 * r + 1) * ·) hk2
    _ = 2 * ((k / 2) * (2 * r + 1)) := by ring

lemma lowMax_le_dk (k r : ℕ) : lowMax k r ≤ (2 * r + 1) * k := by
  unfold lowMax
  split_ifs with hk
  · have := dk_of_odd (r := r) hk; omega
  · have := dk_of_even (r := r) hk; omega

lemma low_band_legB {k r c a L : ℕ} (i : Fin r) (t : Fin k) (ht : t.val % 2 = 0) :
    1 ≤ lab0 k r c a L (.legB i t) ∧ lab0 k r c a L (.legB i t) ≤ lowMax k r := by
  have hi := i.isLt
  have htlt := t.isLt
  simp only [lab0, lowMax, ht, ↓reduceIte]
  split_ifs with hk
  · have hq : t.val / 2 ≤ (k - 1) / 2 := by omega
    have hmul : (t.val / 2) * (2 * r + 1) ≤ ((k - 1) / 2) * (2 * r + 1) :=
      Nat.mul_le_mul_right _ hq
    omega
  · have hq : t.val / 2 + 1 ≤ k / 2 := by omega
    have hmul : (t.val / 2 + 1) * (2 * r + 1) ≤ (k / 2) * (2 * r + 1) :=
      Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

lemma low_band_legA {k r c a L : ℕ} (i : Fin (r + 1)) (t : Fin k) (ht : t.val % 2 = 1) :
    1 ≤ lab0 k r c a L (.legA i t) ∧ lab0 k r c a L (.legA i t) ≤ lowMax k r := by
  have hi := i.isLt
  have htlt := t.isLt
  have hne : t.val % 2 ≠ 0 := by omega
  simp only [lab0, lowMax, hne, ↓reduceIte]
  have hq1 : 1 ≤ (t.val + 1) / 2 := by omega
  have hmul1 : 1 * (2 * r + 1) ≤ ((t.val + 1) / 2) * (2 * r + 1) :=
    Nat.mul_le_mul_right _ hq1
  rw [Nat.one_mul] at hmul1
  split_ifs with hk
  · have hq : (t.val + 1) / 2 ≤ (k - 1) / 2 := by omega
    have hmul : ((t.val + 1) / 2) * (2 * r + 1) ≤ ((k - 1) / 2) * (2 * r + 1) :=
      Nat.mul_le_mul_right _ hq
    omega
  · have hq : (t.val + 1) / 2 ≤ k / 2 := by omega
    have hmul : ((t.val + 1) / 2) * (2 * r + 1) ≤ (k / 2) * (2 * r + 1) :=
      Nat.mul_le_mul_right _ hq
    omega

lemma high_band_legA {k r c a L : ℕ} (i : Fin (r + 1)) (t : Fin k) (ht : t.val % 2 = 0) :
    lowMax k r + c + 1 ≤ lab0 k r c a L (.legA i t) ∧
      lab0 k r c a L (.legA i t) ≤ (2 * r + 1) * k + c := by
  have hi := i.isLt
  have htlt := t.isLt
  simp only [lab0, lowMax, ht, ↓reduceIte]
  split_ifs with hk
  · have hq : t.val / 2 ≤ (k - 1) / 2 := by omega
    have hmul : (t.val / 2) * (2 * r + 1) ≤ ((k - 1) / 2) * (2 * r + 1) :=
      Nat.mul_le_mul_right _ hq
    have hd := dk_of_odd (r := r) hk
    omega
  · have hq : t.val / 2 + 1 ≤ k / 2 := by omega
    have hmul : (t.val / 2 + 1) * (2 * r + 1) ≤ (k / 2) * (2 * r + 1) :=
      Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hd := dk_of_even (r := r) hk
    omega

lemma high_band_legB {k r c a L : ℕ} (i : Fin r) (t : Fin k) (ht : t.val % 2 = 1) :
    lowMax k r + c + 1 ≤ lab0 k r c a L (.legB i t) ∧
      lab0 k r c a L (.legB i t) ≤ (2 * r + 1) * k + c := by
  have hi := i.isLt
  have htlt := t.isLt
  have hne : t.val % 2 ≠ 0 := by omega
  simp only [lab0, lowMax, hne, ↓reduceIte]
  have hq1 : 1 ≤ (t.val + 1) / 2 := by omega
  have hmul1 : 1 * (2 * r + 1) ≤ ((t.val + 1) / 2) * (2 * r + 1) :=
    Nat.mul_le_mul_right _ hq1
  rw [Nat.one_mul] at hmul1
  split_ifs with hk
  · have hq : (t.val + 1) / 2 ≤ (k - 1) / 2 := by omega
    have hmul : ((t.val + 1) / 2) * (2 * r + 1) ≤ ((k - 1) / 2) * (2 * r + 1) :=
      Nat.mul_le_mul_right _ hq
    have hd := dk_of_odd (r := r) hk
    omega
  · have hq : (t.val + 1) / 2 ≤ k / 2 := by omega
    have hmul : ((t.val + 1) / 2) * (2 * r + 1) ≤ (k / 2) * (2 * r + 1) :=
      Nat.mul_le_mul_right _ hq
    have hd := dk_of_even (r := r) hk
    omega

lemma mid_band_tipA {k r c a L : ℕ} (i : Fin ((c + 1) / 2)) :
    lowMax k r + 1 ≤ lab0 k r c a L (.tipA i) ∧
      lab0 k r c a L (.tipA i) ≤ lowMax k r + c := by
  have hi := i.isLt
  simp only [lab0, lowMax]
  split_ifs <;> omega

lemma mid_band_tipB {k r c a L : ℕ} (i : Fin (c / 2)) :
    lowMax k r + 1 ≤ lab0 k r c a L (.tipB i) ∧
      lab0 k r c a L (.tipB i) ≤ lowMax k r + c := by
  have hi := i.isLt
  simp only [lab0, lowMax]
  split_ifs <;> omega

lemma lab0_le {k r c a L : ℕ} (v : BLWVert k r c a L) :
    lab0 k r c a L v ≤ (2 * r + 1) * k + c + a := by
  have hlm := lowMax_le_dk k r
  cases v with
  | center => simp [lab0]
  | leaf j => have := j.isLt; simp [lab0]; omega
  | legA i t =>
    by_cases ht : t.val % 2 = 0
    · have := (high_band_legA (c := c) (a := a) (L := L) i t ht).2; omega
    · have := (low_band_legA (c := c) (a := a) (L := L) i t (by omega)).2; omega
  | legB i t =>
    by_cases ht : t.val % 2 = 0
    · have := (low_band_legB (c := c) (a := a) (L := L) i t ht).2; omega
    · have := (high_band_legB (c := c) (a := a) (L := L) i t (by omega)).2; omega
  | tipA i =>
    have := (mid_band_tipA (k := k) (r := r) (c := c) (a := a) (L := L) i).2; omega
  | tipB i =>
    have := (mid_band_tipB (k := k) (r := r) (c := c) (a := a) (L := L) i).2; omega
  | extra _ => simp [lab0]

lemma eq_of_mul_add_eq {d q₁ q₂ r₁ r₂ : ℕ} (hr₁ : r₁ < d) (hr₂ : r₂ < d)
    (h : q₁ * d + r₁ = q₂ * d + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hd : 0 < d := by omega
  have h' : d * q₁ + r₁ = d * q₂ + r₂ := by rw [Nat.mul_comm d q₁, Nat.mul_comm d q₂]; exact h
  have hq : (d * q₁ + r₁) / d = (d * q₂ + r₂) / d := congrArg (· / d) h'
  have hrm : (d * q₁ + r₁) % d = (d * q₂ + r₂) % d := congrArg (· % d) h'
  rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr₁, Nat.add_zero,
      Nat.mul_add_div hd, Nat.div_eq_of_lt hr₂, Nat.add_zero] at hq
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hrm
  exact ⟨hq, hrm⟩

lemma hq_mul_le {k r : ℕ} (t : Fin k) :
    ((t.val + 1) / 2) * (2 * r + 1) ≤ (2 * r + 1) * k := by
  have ht := t.isLt
  have : (t.val + 1) / 2 ≤ k := by omega
  calc ((t.val + 1) / 2) * (2 * r + 1) ≤ k * (2 * r + 1) := Nat.mul_le_mul_right _ this
    _ = (2 * r + 1) * k := Nat.mul_comm _ _

/-- Every non-`extra` vertex gets a unique value under `lab0`. -/
lemma lab0_inj {k r c a L : ℕ} {x y : BLWVert k r c a L}
    (hx : ∀ t, x ≠ .extra t) (hy : ∀ t, y ≠ .extra t)
    (h : lab0 k r c a L x = lab0 k r c a L y) : x = y := by
  have hlm := lowMax_le_dk k r
  cases x with
  | extra t => exact absurd rfl (hx t)
  | center =>
    cases y with
    | extra t => exact absurd rfl (hy t)
    | center => rfl
    | leaf j => simp [lab0] at h; omega
    | legA i t =>
      by_cases ht : t.val % 2 = 0
      · have h1 := (high_band_legA (c := c) (a := a) (L := L) i t ht).1
        rw [← h] at h1; simp [lab0] at h1
      · have h1 := (low_band_legA (c := c) (a := a) (L := L) i t (by omega)).1
        rw [← h] at h1; simp [lab0] at h1
    | legB i t =>
      by_cases ht : t.val % 2 = 0
      · have h1 := (low_band_legB (c := c) (a := a) (L := L) i t ht).1
        rw [← h] at h1; simp [lab0] at h1
      · have h1 := (high_band_legB (c := c) (a := a) (L := L) i t (by omega)).1
        rw [← h] at h1; simp [lab0] at h1
    | tipA i =>
      have h1 := (mid_band_tipA (k := k) (r := r) (c := c) (a := a) (L := L) i).1
      rw [← h] at h1; simp [lab0] at h1
    | tipB i =>
      have h1 := (mid_band_tipB (k := k) (r := r) (c := c) (a := a) (L := L) i).1
      rw [← h] at h1; simp [lab0] at h1
  | leaf j₁ =>
    have hj₁ : (2 * r + 1) * k + c + 1 ≤ lab0 k r c a L (.leaf j₁) := by simp [lab0]
    cases y with
    | extra t => exact absurd rfl (hy t)
    | center => simp [lab0] at h
    | leaf j₂ =>
      simp only [lab0] at h
      exact congrArg BLWVert.leaf (Fin.ext (by omega))
    | legA i t =>
      by_cases ht : t.val % 2 = 0
      · have := (high_band_legA (c := c) (a := a) (L := L) i t ht).2; omega
      · have := (low_band_legA (c := c) (a := a) (L := L) i t (by omega)).2; omega
    | legB i t =>
      by_cases ht : t.val % 2 = 0
      · have := (low_band_legB (c := c) (a := a) (L := L) i t ht).2; omega
      · have := (high_band_legB (c := c) (a := a) (L := L) i t (by omega)).2; omega
    | tipA i =>
      have := (mid_band_tipA (k := k) (r := r) (c := c) (a := a) (L := L) i).2; omega
    | tipB i =>
      have := (mid_band_tipB (k := k) (r := r) (c := c) (a := a) (L := L) i).2; omega
  | tipA i₁ =>
    have hm₁ := mid_band_tipA (k := k) (r := r) (c := c) (a := a) (L := L) i₁
    cases y with
    | extra t => exact absurd rfl (hy t)
    | center =>
      have h1 := hm₁.1
      rw [h] at h1; simp [lab0] at h1
    | leaf j₂ =>
      have hj₂ : (2 * r + 1) * k + c + 1 ≤ lab0 k r c a L (.leaf j₂) := by simp [lab0]
      omega
    | legA i t =>
      by_cases ht : t.val % 2 = 0
      · have := (high_band_legA (c := c) (a := a) (L := L) i t ht).1; omega
      · have := (low_band_legA (c := c) (a := a) (L := L) i t (by omega)).2; omega
    | legB i t =>
      by_cases ht : t.val % 2 = 0
      · have := (low_band_legB (c := c) (a := a) (L := L) i t ht).2; omega
      · have := (high_band_legB (c := c) (a := a) (L := L) i t (by omega)).1; omega
    | tipA i₂ =>
      have := i₁.isLt; have := i₂.isLt
      simp only [lab0] at h
      split_ifs at h <;> exact congrArg BLWVert.tipA (Fin.ext (by omega))
    | tipB i₂ =>
      have := i₁.isLt; have := i₂.isLt
      simp only [lab0] at h
      split_ifs at h <;> omega
  | tipB i₁ =>
    have hm₁ := mid_band_tipB (k := k) (r := r) (c := c) (a := a) (L := L) i₁
    cases y with
    | extra t => exact absurd rfl (hy t)
    | center =>
      have h1 := hm₁.1
      rw [h] at h1; simp [lab0] at h1
    | leaf j₂ =>
      have hj₂ : (2 * r + 1) * k + c + 1 ≤ lab0 k r c a L (.leaf j₂) := by simp [lab0]
      omega
    | legA i t =>
      by_cases ht : t.val % 2 = 0
      · have := (high_band_legA (c := c) (a := a) (L := L) i t ht).1; omega
      · have := (low_band_legA (c := c) (a := a) (L := L) i t (by omega)).2; omega
    | legB i t =>
      by_cases ht : t.val % 2 = 0
      · have := (low_band_legB (c := c) (a := a) (L := L) i t ht).2; omega
      · have := (high_band_legB (c := c) (a := a) (L := L) i t (by omega)).1; omega
    | tipA i₂ =>
      have := i₁.isLt; have := i₂.isLt
      simp only [lab0] at h
      split_ifs at h <;> omega
    | tipB i₂ =>
      have := i₁.isLt; have := i₂.isLt
      simp only [lab0] at h
      split_ifs at h <;> exact congrArg BLWVert.tipB (Fin.ext (by omega))
  | legA i₁ t₁ =>
    cases y with
    | extra t => exact absurd rfl (hy t)
    | center =>
      by_cases ht₁ : t₁.val % 2 = 0
      · have h1 := (high_band_legA (c := c) (a := a) (L := L) i₁ t₁ ht₁).1
        rw [h] at h1; simp [lab0] at h1
      · have h1 := (low_band_legA (c := c) (a := a) (L := L) i₁ t₁ (by omega)).1
        rw [h] at h1; simp [lab0] at h1
    | leaf j₂ =>
      have hj₂ : (2 * r + 1) * k + c + 1 ≤ lab0 k r c a L (.leaf j₂) := by simp [lab0]
      by_cases ht₁ : t₁.val % 2 = 0
      · have := (high_band_legA (c := c) (a := a) (L := L) i₁ t₁ ht₁).2; omega
      · have := (low_band_legA (c := c) (a := a) (L := L) i₁ t₁ (by omega)).2; omega
    | tipA i₂ =>
      have hm := mid_band_tipA (k := k) (r := r) (c := c) (a := a) (L := L) i₂
      by_cases ht₁ : t₁.val % 2 = 0
      · have := (high_band_legA (c := c) (a := a) (L := L) i₁ t₁ ht₁).1; omega
      · have := (low_band_legA (c := c) (a := a) (L := L) i₁ t₁ (by omega)).2; omega
    | tipB i₂ =>
      have hm := mid_band_tipB (k := k) (r := r) (c := c) (a := a) (L := L) i₂
      by_cases ht₁ : t₁.val % 2 = 0
      · have := (high_band_legA (c := c) (a := a) (L := L) i₁ t₁ ht₁).1; omega
      · have := (low_band_legA (c := c) (a := a) (L := L) i₁ t₁ (by omega)).2; omega
    | legA i₂ t₂ =>
      by_cases ht₁ : t₁.val % 2 = 0 <;> by_cases ht₂ : t₂.val % 2 = 0
      · have hb1 := (high_band_legA (c := c) (a := a) (L := L) i₁ t₁ ht₁).1
        have hb2 := (high_band_legA (c := c) (a := a) (L := L) i₂ t₂ ht₂).1
        simp only [lab0, ht₁, ht₂, ↓reduceIte] at h hb1 hb2
        have heq : (t₁.val / 2) * (2 * r + 1) + i₁.val = (t₂.val / 2) * (2 * r + 1) + i₂.val := by omega
        obtain ⟨hq, hi⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by have := i₁.isLt; omega) (by have := i₂.isLt; omega) heq
        congr 1
        · exact Fin.ext hi
        · exact Fin.ext (by omega)
      · have h1 := (high_band_legA (c := c) (a := a) (L := L) i₁ t₁ ht₁).1
        have h2 := (low_band_legA (c := c) (a := a) (L := L) i₂ t₂ (by omega)).2
        omega
      · have h1 := (low_band_legA (c := c) (a := a) (L := L) i₁ t₁ (by omega)).2
        have h2 := (high_band_legA (c := c) (a := a) (L := L) i₂ t₂ ht₂).1
        omega
      · simp only [lab0, ht₁, ht₂, ↓reduceIte] at h
        have hq1 : 1 ≤ (t₁.val + 1) / 2 := by omega
        have hq2 : 1 ≤ (t₂.val + 1) / 2 := by omega
        have e1 : ((t₁.val + 1) / 2 - 1) * (2 * r + 1) + (2 * r + 1) = ((t₁.val + 1) / 2) * (2 * r + 1) := by
          rw [← Nat.add_one_mul]; congr 1; omega
        have e2 : ((t₂.val + 1) / 2 - 1) * (2 * r + 1) + (2 * r + 1) = ((t₂.val + 1) / 2) * (2 * r + 1) := by
          rw [← Nat.add_one_mul]; congr 1; omega
        have heq : ((t₁.val + 1) / 2 - 1) * (2 * r + 1) + (r + i₁.val) =
                   ((t₂.val + 1) / 2 - 1) * (2 * r + 1) + (r + i₂.val) := by omega
        obtain ⟨hq, hi⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by have := i₁.isLt; omega) (by have := i₂.isLt; omega) heq
        congr 1
        · exact Fin.ext (by omega)
        · exact Fin.ext (by omega)
    | legB i₂ t₂ =>
      by_cases ht₁ : t₁.val % 2 = 0 <;> by_cases ht₂ : t₂.val % 2 = 0
      · have h1 := (high_band_legA (c := c) (a := a) (L := L) i₁ t₁ ht₁).1
        have h2 := (low_band_legB (c := c) (a := a) (L := L) i₂ t₂ ht₂).2
        omega
      · have hb1 := (high_band_legA (c := c) (a := a) (L := L) i₁ t₁ ht₁).1
        have hb2 := (high_band_legB (c := c) (a := a) (L := L) i₂ t₂ (by omega)).1
        have hle2 := hq_mul_le (r := r) t₂
        simp only [lab0, ht₁, ht₂, ↓reduceIte] at h hb1 hb2
        have hq2 : 1 ≤ (t₂.val + 1) / 2 := by omega
        have e2 : ((t₂.val + 1) / 2 - 1) * (2 * r + 1) + (2 * r + 1) = ((t₂.val + 1) / 2) * (2 * r + 1) := by
          rw [← Nat.add_one_mul]; congr 1; omega
        have heq : (t₁.val / 2) * (2 * r + 1) + i₁.val =
                   ((t₂.val + 1) / 2 - 1) * (2 * r + 1) + (r + 1 + i₂.val) := by omega
        obtain ⟨_, hi⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by have := i₁.isLt; omega) (by have := i₂.isLt; omega) heq
        have := i₁.isLt; omega
      · simp only [lab0, ht₁, ht₂, ↓reduceIte] at h
        have hq1 : 1 ≤ (t₁.val + 1) / 2 := by omega
        have e1 : ((t₁.val + 1) / 2 - 1) * (2 * r + 1) + (2 * r + 1) = ((t₁.val + 1) / 2) * (2 * r + 1) := by
          rw [← Nat.add_one_mul]; congr 1; omega
        have heq : ((t₁.val + 1) / 2 - 1) * (2 * r + 1) + (r + i₁.val) =
                   (t₂.val / 2) * (2 * r + 1) + i₂.val := by omega
        obtain ⟨_, hi⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by have := i₁.isLt; omega) (by have := i₂.isLt; omega) heq
        have := i₂.isLt; omega
      · have h1 := (low_band_legA (c := c) (a := a) (L := L) i₁ t₁ (by omega)).2
        have h2 := (high_band_legB (c := c) (a := a) (L := L) i₂ t₂ (by omega)).1
        omega
  | legB i₁ t₁ =>
    cases y with
    | extra t => exact absurd rfl (hy t)
    | center =>
      by_cases ht₁ : t₁.val % 2 = 0
      · have h1 := (low_band_legB (c := c) (a := a) (L := L) i₁ t₁ ht₁).1
        rw [h] at h1; simp [lab0] at h1
      · have h1 := (high_band_legB (c := c) (a := a) (L := L) i₁ t₁ (by omega)).1
        rw [h] at h1; simp [lab0] at h1
    | leaf j₂ =>
      have hj₂ : (2 * r + 1) * k + c + 1 ≤ lab0 k r c a L (.leaf j₂) := by simp [lab0]
      by_cases ht₁ : t₁.val % 2 = 0
      · have := (low_band_legB (c := c) (a := a) (L := L) i₁ t₁ ht₁).2; omega
      · have := (high_band_legB (c := c) (a := a) (L := L) i₁ t₁ (by omega)).2; omega
    | tipA i₂ =>
      have hm := mid_band_tipA (k := k) (r := r) (c := c) (a := a) (L := L) i₂
      by_cases ht₁ : t₁.val % 2 = 0
      · have := (low_band_legB (c := c) (a := a) (L := L) i₁ t₁ ht₁).2; omega
      · have := (high_band_legB (c := c) (a := a) (L := L) i₁ t₁ (by omega)).1; omega
    | tipB i₂ =>
      have hm := mid_band_tipB (k := k) (r := r) (c := c) (a := a) (L := L) i₂
      by_cases ht₁ : t₁.val % 2 = 0
      · have := (low_band_legB (c := c) (a := a) (L := L) i₁ t₁ ht₁).2; omega
      · have := (high_band_legB (c := c) (a := a) (L := L) i₁ t₁ (by omega)).1; omega
    | legA i₂ t₂ =>
      by_cases ht₁ : t₁.val % 2 = 0 <;> by_cases ht₂ : t₂.val % 2 = 0
      · have h1 := (low_band_legB (c := c) (a := a) (L := L) i₁ t₁ ht₁).2
        have h2 := (high_band_legA (c := c) (a := a) (L := L) i₂ t₂ ht₂).1
        omega
      · simp only [lab0, ht₁, ht₂, ↓reduceIte] at h
        have hq2 : 1 ≤ (t₂.val + 1) / 2 := by omega
        have e2 : ((t₂.val + 1) / 2 - 1) * (2 * r + 1) + (2 * r + 1) = ((t₂.val + 1) / 2) * (2 * r + 1) := by
          rw [← Nat.add_one_mul]; congr 1; omega
        have heq : (t₁.val / 2) * (2 * r + 1) + i₁.val =
                   ((t₂.val + 1) / 2 - 1) * (2 * r + 1) + (r + i₂.val) := by omega
        obtain ⟨_, hi⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by have := i₁.isLt; omega) (by have := i₂.isLt; omega) heq
        have := i₁.isLt; omega
      · have hb1 := (high_band_legB (c := c) (a := a) (L := L) i₁ t₁ (by omega)).1
        have hb2 := (high_band_legA (c := c) (a := a) (L := L) i₂ t₂ ht₂).1
        have hle1 := hq_mul_le (r := r) t₁
        simp only [lab0, ht₁, ht₂, ↓reduceIte] at h hb1 hb2
        have hq1 : 1 ≤ (t₁.val + 1) / 2 := by omega
        have e1 : ((t₁.val + 1) / 2 - 1) * (2 * r + 1) + (2 * r + 1) = ((t₁.val + 1) / 2) * (2 * r + 1) := by
          rw [← Nat.add_one_mul]; congr 1; omega
        have heq : ((t₁.val + 1) / 2 - 1) * (2 * r + 1) + (r + 1 + i₁.val) =
                   (t₂.val / 2) * (2 * r + 1) + i₂.val := by omega
        obtain ⟨_, hi⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by have := i₁.isLt; omega) (by have := i₂.isLt; omega) heq
        have := i₂.isLt; omega
      · have h1 := (high_band_legB (c := c) (a := a) (L := L) i₁ t₁ (by omega)).1
        have h2 := (low_band_legA (c := c) (a := a) (L := L) i₂ t₂ (by omega)).2
        omega
    | legB i₂ t₂ =>
      by_cases ht₁ : t₁.val % 2 = 0 <;> by_cases ht₂ : t₂.val % 2 = 0
      · simp only [lab0, ht₁, ht₂, ↓reduceIte] at h
        have heq : (t₁.val / 2) * (2 * r + 1) + i₁.val = (t₂.val / 2) * (2 * r + 1) + i₂.val := by omega
        obtain ⟨hq, hi⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by have := i₁.isLt; omega) (by have := i₂.isLt; omega) heq
        congr 1
        · exact Fin.ext hi
        · exact Fin.ext (by omega)
      · have h1 := (low_band_legB (c := c) (a := a) (L := L) i₁ t₁ ht₁).2
        have h2 := (high_band_legB (c := c) (a := a) (L := L) i₂ t₂ (by omega)).1
        omega
      · have h1 := (high_band_legB (c := c) (a := a) (L := L) i₁ t₁ (by omega)).1
        have h2 := (low_band_legB (c := c) (a := a) (L := L) i₂ t₂ ht₂).2
        omega
      · have hb1 := (high_band_legB (c := c) (a := a) (L := L) i₁ t₁ (by omega)).1
        have hb2 := (high_band_legB (c := c) (a := a) (L := L) i₂ t₂ (by omega)).1
        have hle1 := hq_mul_le (r := r) t₁
        have hle2 := hq_mul_le (r := r) t₂
        simp only [lab0, ht₁, ht₂, ↓reduceIte] at h hb1 hb2
        have hq1 : 1 ≤ (t₁.val + 1) / 2 := by omega
        have hq2 : 1 ≤ (t₂.val + 1) / 2 := by omega
        have e1 : ((t₁.val + 1) / 2 - 1) * (2 * r + 1) + (2 * r + 1) = ((t₁.val + 1) / 2) * (2 * r + 1) := by
          rw [← Nat.add_one_mul]; congr 1; omega
        have e2 : ((t₂.val + 1) / 2 - 1) * (2 * r + 1) + (2 * r + 1) = ((t₂.val + 1) / 2) * (2 * r + 1) := by
          rw [← Nat.add_one_mul]; congr 1; omega
        have heq : ((t₁.val + 1) / 2 - 1) * (2 * r + 1) + (r + 1 + i₁.val) =
                   ((t₂.val + 1) / 2 - 1) * (2 * r + 1) + (r + 1 + i₂.val) := by omega
        obtain ⟨hq, hi⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by have := i₁.isLt; omega) (by have := i₂.isLt; omega) heq
        congr 1
        · exact Fin.ext (by omega)
        · exact Fin.ext (by omega)

lemma lab_le (k r c a L : ℕ) (v : BLWVert k r c a L) :
    lab k r c a L v ≤ (2 * r + 1) * k + c + a + L := by
  have hv := lab0_le v
  cases v with
  | extra t =>
    have := t.isLt
    simp only [lab]
    split_ifs <;> omega
  | center | leaf _ | legA _ _ | legB _ _ | tipA _ | tipB _ =>
    dsimp [lab]
    omega

lemma lab_inj (k r c a L : ℕ) : Function.Injective (lab k r c a L) := by
  intro x y h
  have hx0 := lab0_le x
  have hy0 := lab0_le y
  cases x with
  | extra t₁ =>
    cases y with
    | extra t₂ =>
      have := t₁.isLt; have := t₂.isLt
      simp only [lab] at h
      split_ifs at h <;> exact congrArg BLWVert.extra (Fin.ext (by omega))
    | center | leaf _ | legA _ _ | legB _ _ | tipA _ | tipB _ =>
      have := t₁.isLt
      simp only [lab] at h
      split_ifs at h <;> omega
  | center | leaf _ | legA _ _ | legB _ _ | tipA _ | tipB _ =>
    cases y with
    | extra t₂ =>
      have := t₂.isLt
      simp only [lab] at h
      split_ifs at h <;> omega
    | center | leaf _ | legA _ _ | legB _ _ | tipA _ | tipB _ =>
      dsimp [lab] at h
      exact lab0_inj (by intro t ht; cases ht) (by intro t ht; cases ht) (by omega)

lemma lab_cover (k r c a L : ℕ) (hk : 1 ≤ k) (hc : c ≤ 2 * r + 1)
    (diff : ℕ) (hd1 : 1 ≤ diff) (hdm : diff ≤ (2 * r + 1) * k + c + a + L) :
    ∃ x y : BLWVert k r c a L, BLWStep k r c a L x y ∧
      Nat.dist (lab k r c a L x) (lab k r c a L y) = diff := by
  by_cases hE : (2 * r + 1) * k + c + a < diff
  · -- Covered by the extra leg of length L
    let u := diff - ((2 * r + 1) * k + c + a)
    have hu1 : 1 ≤ u := by omega
    have huL : u ≤ L := by omega
    by_cases hu : u = 1
    · refine ⟨.center, .extra ⟨0, by omega⟩, rfl, ?_⟩
      simp only [lab, lab0, Nat.dist, show (0 : ℕ) % 2 = 0 by rfl, ↓reduceIte]
      omega
    · refine ⟨.extra ⟨u - 2, by omega⟩, .extra ⟨u - 1, by omega⟩, by simp [BLWStep]; omega, ?_⟩
      simp only [lab, Nat.dist]
      split_ifs <;> omega
  · -- Covered by non-extra edges (same distances as lab0 since shift cancels)
    by_cases hL : (2 * r + 1) * k + c < diff
    · refine ⟨.center, .leaf ⟨diff - ((2 * r + 1) * k + c) - 1, by omega⟩, trivial, ?_⟩
      simp only [lab, lab0, Nat.dist]
      omega
    · by_cases hB0 : diff ≤ r
      · refine ⟨.center, .legB ⟨diff - 1, by omega⟩ ⟨0, by omega⟩, rfl, ?_⟩
        simp only [lab, lab0, Nat.dist, show (0 : ℕ) % 2 = 0 by rfl, ↓reduceIte]
        omega
      · by_cases hT : diff ≤ r + c
        · by_cases hpar : (r + c - diff) % 2 = 0
          · let idx := (r + c - diff) / 2
            have hidx : idx < (c + 1) / 2 := by dsimp [idx]; omega
            refine ⟨.legA ⟨idx, by dsimp [idx]; omega⟩ ⟨k - 1, by omega⟩, .tipA ⟨idx, hidx⟩,
              ⟨rfl, Nat.sub_add_cancel hk⟩, ?_⟩
            simp only [lab, lab0, Nat.dist]
            by_cases hkodd : k % 2 = 1
            · have hk1 : (k - 1) % 2 = 0 := by omega
              have hmul := dk_of_odd (r := r) hkodd
              simp only [hk1, hkodd, ↓reduceIte]
              dsimp [idx]; omega
            · have hk1 : (k - 1) % 2 ≠ 0 := by omega
              have hkeq : (k - 1 + 1) / 2 = k / 2 := by omega
              have hge : 2 * r + 1 ≤ (k / 2) * (2 * r + 1) := by
                have : 1 ≤ k / 2 := by omega
                simpa using Nat.mul_le_mul_right (2 * r + 1) this
              simp only [hk1, hkodd, ↓reduceIte, hkeq]
              dsimp [idx]; omega
          · let idx := (r + c - diff) / 2
            have hidx : idx < c / 2 := by dsimp [idx]; omega
            refine ⟨.legB ⟨idx, by dsimp [idx]; omega⟩ ⟨k - 1, by omega⟩, .tipB ⟨idx, hidx⟩,
              ⟨rfl, Nat.sub_add_cancel hk⟩, ?_⟩
            simp only [lab, lab0, Nat.dist]
            by_cases hkodd : k % 2 = 1
            · have hk1 : (k - 1) % 2 = 0 := by omega
              simp only [hk1, hkodd, ↓reduceIte]
              dsimp [idx]; omega
            · have hk1 : (k - 1) % 2 ≠ 0 := by omega
              have hkeq : (k - 1 + 1) / 2 = k / 2 := by omega
              have hmul := dk_of_even (r := r) hkodd
              simp only [hk1, hkodd, ↓reduceIte, hkeq]
              dsimp [idx]; omega
        · by_cases hA0 : (2 * r + 1) * k + c - r ≤ diff
          · refine ⟨.center, .legA ⟨(2 * r + 1) * k + c - diff, by omega⟩ ⟨0, by omega⟩, rfl, ?_⟩
            simp only [lab, lab0, Nat.dist, show (0 : ℕ) % 2 = 0 by rfl, ↓reduceIte]
            omega
          · let off := (2 * r + 1) * k + c - r - 1 - diff
            have hoff_lt : off < (k - 1) * (2 * r + 1) := by
              have hkd : (2 * r + 1) * k = (k - 1) * (2 * r + 1) + (2 * r + 1) := by
                cases hk' : k with
                | zero => omega
                | succ k' =>
                  simp only [Nat.add_sub_cancel]
                  ring
              omega
            let step := off / (2 * r + 1)
            let rem := off % (2 * r + 1)
            have hstep_lt : step < k - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            have hrem_lt : rem < 2 * r + 1 := Nat.mod_lt off (by omega)
            have hoff_eq : step * (2 * r + 1) + rem = off := by
              have := Nat.div_add_mod off (2 * r + 1); rw [Nat.mul_comm] at this; exact this
            by_cases hrem : rem % 2 = 0
            · let idx := rem / 2
              have hidx : idx < r + 1 := by omega
              refine ⟨.legA ⟨idx, hidx⟩ ⟨step, by omega⟩,
                      .legA ⟨idx, hidx⟩ ⟨step + 1, by omega⟩, ⟨rfl, rfl⟩, ?_⟩
              simp only [lab, lab0, Nat.dist]
              by_cases hst : step % 2 = 0
              · have hst1 : (step + 1) % 2 ≠ 0 := by omega
                have hq : (step + 1 + 1) / 2 = step / 2 + 1 := by omega
                have h2q : step = 2 * (step / 2) := by omega
                have hmul : (step / 2 + 1) * (2 * r + 1) + (step / 2) * (2 * r + 1) =
                    step * (2 * r + 1) + (2 * r + 1) := by
                  calc (step / 2 + 1) * (2 * r + 1) + (step / 2) * (2 * r + 1)
                      = (2 * (step / 2)) * (2 * r + 1) + (2 * r + 1) := by ring
                    _ = step * (2 * r + 1) + (2 * r + 1) := by rw [← h2q]
                have hge : 2 * r + 1 ≤ (step / 2 + 1) * (2 * r + 1) := by
                  have := Nat.mul_le_mul_right (2 * r + 1) (show 1 ≤ step / 2 + 1 by omega)
                  simp only [Nat.one_mul] at this
                  exact this
                simp only [hst, hst1, ↓reduceIte, hq]
                omega
              · have hst1 : (step + 1) % 2 = 0 := by omega
                have h2q : step + 1 = 2 * ((step + 1) / 2) := by omega
                have hmul : 2 * (((step + 1) / 2) * (2 * r + 1)) =
                    step * (2 * r + 1) + (2 * r + 1) := by
                  calc 2 * (((step + 1) / 2) * (2 * r + 1))
                      = (2 * ((step + 1) / 2)) * (2 * r + 1) := by ring
                    _ = (step + 1) * (2 * r + 1) := by rw [← h2q]
                    _ = step * (2 * r + 1) + (2 * r + 1) := by ring
                simp only [hst, hst1, ↓reduceIte]
                omega
            · let idx := rem / 2
              have hidx : idx < r := by omega
              refine ⟨.legB ⟨idx, hidx⟩ ⟨step, by omega⟩,
                      .legB ⟨idx, hidx⟩ ⟨step + 1, by omega⟩, ⟨rfl, rfl⟩, ?_⟩
              simp only [lab, lab0, Nat.dist]
              by_cases hst : step % 2 = 0
              · have hst1 : (step + 1) % 2 ≠ 0 := by omega
                have hq : (step + 1 + 1) / 2 = step / 2 + 1 := by omega
                have h2q : step = 2 * (step / 2) := by omega
                have hmul : (step / 2 + 1) * (2 * r + 1) + (step / 2) * (2 * r + 1) =
                    step * (2 * r + 1) + (2 * r + 1) := by
                  calc (step / 2 + 1) * (2 * r + 1) + (step / 2) * (2 * r + 1)
                      = (2 * (step / 2)) * (2 * r + 1) + (2 * r + 1) := by ring
                    _ = step * (2 * r + 1) + (2 * r + 1) := by rw [← h2q]
                have hge : 2 * r + 1 ≤ (step / 2 + 1) * (2 * r + 1) := by
                  have := Nat.mul_le_mul_right (2 * r + 1) (show 1 ≤ step / 2 + 1 by omega)
                  simp only [Nat.one_mul] at this
                  exact this
                simp only [hst, hst1, ↓reduceIte, hq]
                omega
              · have hst1 : (step + 1) % 2 = 0 := by omega
                have h2q : step + 1 = 2 * ((step + 1) / 2) := by omega
                have hmul : 2 * (((step + 1) / 2) * (2 * r + 1)) =
                    step * (2 * r + 1) + (2 * r + 1) := by
                  calc 2 * (((step + 1) / 2) * (2 * r + 1))
                      = (2 * ((step + 1) / 2)) * (2 * r + 1) := by ring
                    _ = (step + 1) * (2 * r + 1) := by rw [← h2q]
                    _ = step * (2 * r + 1) + (2 * r + 1) := by ring
                simp only [hst, hst1, ↓reduceIte]
                omega

def legSlot (r c : ℕ) : Bool → ℕ → ℕ
  | true, i => if i < (c + 1) / 2 then 2 * i + 1 else c + (i - (c + 1) / 2) + 1
  | false, i => if i < c / 2 then 2 * i + 2 else c + (r + 1 - (c + 1) / 2) + (i - c / 2) + 1

lemma legSlot_bounds {r c : ℕ} (hc : c ≤ 2 * r + 1) :
    (∀ i < r + 1, 1 ≤ legSlot r c true i ∧ legSlot r c true i ≤ 2 * r + 1) ∧
    (∀ i < r, 1 ≤ legSlot r c false i ∧ legSlot r c false i ≤ 2 * r + 1) := by
  constructor
  · intro i hi; simp only [legSlot]; split_ifs <;> omega
  · intro i hi; simp only [legSlot]; split_ifs <;> omega

lemma legSlot_inj_true {r c i₁ i₂ : ℕ} (hc : c ≤ 2 * r + 1) (h1 : i₁ < r + 1) (h2 : i₂ < r + 1)
    (heq : legSlot r c true i₁ = legSlot r c true i₂) : i₁ = i₂ := by
  simp only [legSlot] at heq; split_ifs at heq <;> omega

lemma legSlot_inj_false {r c i₁ i₂ : ℕ} (hc : c ≤ 2 * r + 1) (h1 : i₁ < r) (h2 : i₂ < r)
    (heq : legSlot r c false i₁ = legSlot r c false i₂) : i₁ = i₂ := by
  simp only [legSlot] at heq; split_ifs at heq <;> omega

lemma legSlot_ne {r c i₁ i₂ : ℕ} (hc : c ≤ 2 * r + 1) (h1 : i₁ < r + 1) (h2 : i₂ < r) :
    legSlot r c true i₁ ≠ legSlot r c false i₂ := by
  simp only [legSlot]; split_ifs <;> omega

def pos (k r c a L : ℕ) : BLWVert k r c a L → ℕ
  | .center => 0
  | .leaf j => 1 + j.val
  | .legA i t => a + t.val * (2 * r + 1) + legSlot r c true i.val
  | .legB i t => a + t.val * (2 * r + 1) + legSlot r c false i.val
  | .tipA i => a + (2 * r + 1) * k + (2 * i.val + 1)
  | .tipB i => a + (2 * r + 1) * k + (2 * i.val + 2)
  | .extra t => a + (2 * r + 1) * k + c + 1 + t.val

lemma leg_pos_le {k r : ℕ} (t : Fin k) (s : ℕ) (hs : s ≤ 2 * r + 1) :
    t.val * (2 * r + 1) + s ≤ (2 * r + 1) * k := by
  have ht : t.val + 1 ≤ k := t.isLt
  have h1 : (t.val + 1) * (2 * r + 1) ≤ k * (2 * r + 1) := Nat.mul_le_mul_right _ ht
  rw [Nat.add_one_mul] at h1
  rw [Nat.mul_comm (2 * r + 1) k]
  omega

lemma pos_le {k r c a L : ℕ} (hc : c ≤ 2 * r + 1) (v : BLWVert k r c a L) :
    pos k r c a L v ≤ a + (2 * r + 1) * k + c + L := by
  cases v with
  | center => simp [pos]
  | leaf j => have := j.isLt; simp [pos]; omega
  | legA i t =>
    have hb := (legSlot_bounds hc).1 i.val i.isLt
    have hl := leg_pos_le t (legSlot r c true i.val) hb.2
    simp only [pos]; omega
  | legB i t =>
    have hb := (legSlot_bounds hc).2 i.val i.isLt
    have hl := leg_pos_le t (legSlot r c false i.val) hb.2
    simp only [pos]; omega
  | tipA i => have := i.isLt; simp [pos]; omega
  | tipB i => have := i.isLt; simp [pos]; omega
  | extra t => have := t.isLt; simp [pos]; omega

lemma pos_inj {k r c a L : ℕ} (hc : c ≤ 2 * r + 1) : Function.Injective (pos k r c a L) := by
  intro x y h
  have hA := (legSlot_bounds hc).1
  have hB := (legSlot_bounds hc).2
  cases x with
  | center =>
    cases y with
    | center => rfl
    | leaf j => simp [pos] at h; omega
    | legA i t => have := (hA i.val i.isLt).1; simp [pos] at h; omega
    | legB i t => have := (hB i.val i.isLt).1; simp [pos] at h; omega
    | tipA i => simp [pos] at h
    | tipB i => simp [pos] at h
    | extra t => simp [pos] at h; omega
  | leaf j₁ =>
    have hj₁ := j₁.isLt
    cases y with
    | center => simp [pos] at h
    | leaf j₂ => simp [pos] at h; exact congrArg BLWVert.leaf (Fin.ext (by omega))
    | legA i t => have := (hA i.val i.isLt).1; simp [pos] at h; omega
    | legB i t => have := (hB i.val i.isLt).1; simp [pos] at h; omega
    | tipA i => simp [pos] at h; omega
    | tipB i => simp [pos] at h; omega
    | extra t => simp [pos] at h; omega
  | legA i₁ t₁ =>
    have hb₁ := hA i₁.val i₁.isLt
    have hl₁ := leg_pos_le t₁ (legSlot r c true i₁.val) hb₁.2
    cases y with
    | center => simp [pos] at h; omega
    | leaf j₂ => have := j₂.isLt; simp [pos] at h; omega
    | legA i₂ t₂ =>
      have hb₂ := hA i₂.val i₂.isLt
      simp only [pos] at h
      have heq : t₁.val * (2 * r + 1) + (legSlot r c true i₁.val - 1) =
                 t₂.val * (2 * r + 1) + (legSlot r c true i₂.val - 1) := by omega
      obtain ⟨ht, hs⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by omega) (by omega) heq
      have hi := legSlot_inj_true hc i₁.isLt i₂.isLt (by omega)
      congr 1
      · exact Fin.ext hi
      · exact Fin.ext ht
    | legB i₂ t₂ =>
      have hb₂ := hB i₂.val i₂.isLt
      simp only [pos] at h
      have heq : t₁.val * (2 * r + 1) + (legSlot r c true i₁.val - 1) =
                 t₂.val * (2 * r + 1) + (legSlot r c false i₂.val - 1) := by omega
      obtain ⟨_, hs⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by omega) (by omega) heq
      exact absurd (by omega) (legSlot_ne hc i₁.isLt i₂.isLt)
    | tipA i₂ => simp [pos] at h; omega
    | tipB i₂ => simp [pos] at h; omega
    | extra t₂ => simp [pos] at h; omega
  | legB i₁ t₁ =>
    have hb₁ := hB i₁.val i₁.isLt
    have hl₁ := leg_pos_le t₁ (legSlot r c false i₁.val) hb₁.2
    cases y with
    | center => simp [pos] at h; omega
    | leaf j₂ => have := j₂.isLt; simp [pos] at h; omega
    | legA i₂ t₂ =>
      have hb₂ := hA i₂.val i₂.isLt
      simp only [pos] at h
      have heq : t₁.val * (2 * r + 1) + (legSlot r c false i₁.val - 1) =
                 t₂.val * (2 * r + 1) + (legSlot r c true i₂.val - 1) := by omega
      obtain ⟨_, hs⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by omega) (by omega) heq
      exact absurd (by omega) (legSlot_ne hc i₂.isLt i₁.isLt)
    | legB i₂ t₂ =>
      have hb₂ := hB i₂.val i₂.isLt
      simp only [pos] at h
      have heq : t₁.val * (2 * r + 1) + (legSlot r c false i₁.val - 1) =
                 t₂.val * (2 * r + 1) + (legSlot r c false i₂.val - 1) := by omega
      obtain ⟨ht, hs⟩ := eq_of_mul_add_eq (d := 2 * r + 1) (by omega) (by omega) heq
      have hi := legSlot_inj_false hc i₁.isLt i₂.isLt (by omega)
      congr 1
      · exact Fin.ext hi
      · exact Fin.ext ht
    | tipA i₂ => simp [pos] at h; omega
    | tipB i₂ => simp [pos] at h; omega
    | extra t₂ => simp [pos] at h; omega
  | tipA i₁ =>
    have hi₁ := i₁.isLt
    cases y with
    | center => simp [pos] at h
    | leaf j₂ => have := j₂.isLt; simp [pos] at h; omega
    | legA i₂ t₂ =>
      have hb₂ := hA i₂.val i₂.isLt
      have hl₂ := leg_pos_le t₂ (legSlot r c true i₂.val) hb₂.2
      simp [pos] at h; omega
    | legB i₂ t₂ =>
      have hb₂ := hB i₂.val i₂.isLt
      have hl₂ := leg_pos_le t₂ (legSlot r c false i₂.val) hb₂.2
      simp [pos] at h; omega
    | tipA i₂ => simp [pos] at h; exact congrArg BLWVert.tipA (Fin.ext (by omega))
    | tipB i₂ => simp [pos] at h; omega
    | extra t₂ => simp [pos] at h; omega
  | tipB i₁ =>
    have hi₁ := i₁.isLt
    cases y with
    | center => simp [pos] at h
    | leaf j₂ => have := j₂.isLt; simp [pos] at h; omega
    | legA i₂ t₂ =>
      have hb₂ := hA i₂.val i₂.isLt
      have hl₂ := leg_pos_le t₂ (legSlot r c true i₂.val) hb₂.2
      simp [pos] at h; omega
    | legB i₂ t₂ =>
      have hb₂ := hB i₂.val i₂.isLt
      have hl₂ := leg_pos_le t₂ (legSlot r c false i₂.val) hb₂.2
      simp [pos] at h; omega
    | tipA i₂ => simp [pos] at h; omega
    | tipB i₂ => simp [pos] at h; exact congrArg BLWVert.tipB (Fin.ext (by omega))
    | extra t₂ => simp [pos] at h; omega
  | extra t₁ =>
    cases y with
    | center => simp [pos] at h
    | leaf j₂ => have := j₂.isLt; simp [pos] at h; omega
    | legA i₂ t₂ =>
      have hb₂ := hA i₂.val i₂.isLt
      have hl₂ := leg_pos_le t₂ (legSlot r c true i₂.val) hb₂.2
      simp [pos] at h; omega
    | legB i₂ t₂ =>
      have hb₂ := hB i₂.val i₂.isLt
      have hl₂ := leg_pos_le t₂ (legSlot r c false i₂.val) hb₂.2
      simp [pos] at h; omega
    | tipA i₂ => have := i₂.isLt; simp [pos] at h; omega
    | tipB i₂ => have := i₂.isLt; simp [pos] at h; omega
    | extra t₂ => simp [pos] at h; exact congrArg BLWVert.extra (Fin.ext (by omega))

lemma pos_step {k r c a L : ℕ} (hc : c ≤ 2 * r + 1) {x y : BLWVert k r c a L}
    (h : BLWStep k r c a L x y) :
    let d := 2 * r + 1; let q := a + d * k + c
    (pos k r c a L x = 0 ∧ ((1 ≤ pos k r c a L y ∧ pos k r c a L y ≤ a + d) ∨
      (1 ≤ L ∧ pos k r c a L y = q + 1))) ∨
    (a < pos k r c a L x ∧ pos k r c a L x + d ≤ q ∧ pos k r c a L y = pos k r c a L x + d) ∨
    (q < pos k r c a L x ∧ pos k r c a L x < q + L ∧ pos k r c a L y = pos k r c a L x + 1) := by
  dsimp only
  cases x <;> cases y <;> simp only [BLWStep] at h
  · -- center -> leaf
    left; have := (‹Fin a›).isLt; simp [pos]; omega
  · -- center -> legA
    left; have hb := (legSlot_bounds hc).1 (‹Fin (r + 1)›).val (‹Fin (r + 1)›).isLt
    simp only [pos, h, Nat.zero_mul, Nat.add_zero]
    exact ⟨trivial, Or.inl (by omega)⟩
  · -- center -> legB
    left; have hb := (legSlot_bounds hc).2 (‹Fin r›).val (‹Fin r›).isLt
    simp only [pos, h, Nat.zero_mul, Nat.add_zero]
    exact ⟨trivial, Or.inl (by omega)⟩
  · -- center -> extra
    left; have := (‹Fin L›).isLt
    simp only [pos, h, Nat.add_zero]
    exact ⟨trivial, Or.inr ⟨by omega, trivial⟩⟩
  · -- legA -> legA
    rcases h with ⟨rfl, ht⟩
    right; left
    rename_i i t₁ t₂
    have hb := (legSlot_bounds hc).1 i.val i.isLt
    have hl := leg_pos_le t₂ (legSlot r c true i.val) hb.2
    simp only [pos]
    have hmul : t₂.val * (2 * r + 1) = t₁.val * (2 * r + 1) + (2 * r + 1) := by
      rw [← ht, Nat.add_one_mul]
    omega
  · -- legA -> tipA
    rcases h with ⟨hi, ht⟩
    right; left
    rename_i i₁ t₁ i₂
    have hi2 := i₂.isLt
    have hslot : legSlot r c true i₁.val = 2 * i₂.val + 1 := by
      simp only [legSlot, hi, if_pos hi2]
    have hmul : t₁.val * (2 * r + 1) + (2 * r + 1) = (2 * r + 1) * k := by
      rw [← Nat.add_one_mul, ht, Nat.mul_comm]
    simp only [pos, hslot]
    omega
  · -- legB -> legB
    rcases h with ⟨rfl, ht⟩
    right; left
    rename_i i t₁ t₂
    have hb := (legSlot_bounds hc).2 i.val i.isLt
    have hl := leg_pos_le t₂ (legSlot r c false i.val) hb.2
    simp only [pos]
    have hmul : t₂.val * (2 * r + 1) = t₁.val * (2 * r + 1) + (2 * r + 1) := by
      rw [← ht, Nat.add_one_mul]
    omega
  · -- legB -> tipB
    rcases h with ⟨hi, ht⟩
    right; left
    rename_i i₁ t₁ i₂
    have hi2 := i₂.isLt
    have hslot : legSlot r c false i₁.val = 2 * i₂.val + 2 := by
      simp only [legSlot, hi, if_pos hi2]
    have hmul : t₁.val * (2 * r + 1) + (2 * r + 1) = (2 * r + 1) * k := by
      rw [← Nat.add_one_mul, ht, Nat.mul_comm]
    simp only [pos, hslot]
    omega
  · -- extra -> extra
    right; right
    rename_i t₁ t₂
    have := t₂.isLt
    simp only [pos]
    omega

end OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2

theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1.H2 := by
  classical
  intro V _ _ T _ hT hsp m
  rcases hsp with ⟨k, r, c, a, L, φ, hk, hc, hφ_inj, hφ_le, hφ_surj, hφ_adj⟩
  let N := a + (2 * r + 1) * k + c + L
  let φFin : V → Fin (N + 1) := fun v => ⟨φ v, Nat.lt_succ_of_le (hφ_le v)⟩
  have hφ_bij : Function.Bijective φFin := by
    refine ⟨fun x y h => hφ_inj (congrArg Fin.val h), fun y => ?_⟩
    obtain ⟨v, hv⟩ := hφ_surj y.val (Nat.lt_succ_iff.mp y.isLt)
    exact ⟨v, Fin.ext hv⟩
  let eφ : V ≃ Fin (N + 1) := Equiv.ofBijective φFin hφ_bij
  let _ : Fintype (OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.BLWVert k r c a L) :=
    Fintype.ofEquiv _ (OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.vertEquiv k r c a L).symm
  let pFin : OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.BLWVert k r c a L → Fin (N + 1) :=
    fun v => ⟨OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.pos k r c a L v,
      Nat.lt_succ_of_le (OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.pos_le hc v)⟩
  have hp_card : Fintype.card (OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.BLWVert k r c a L) = Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin, OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.card_blwVert]
    dsimp [N]; omega
  have hp_bij : Function.Bijective pFin :=
    (Fintype.bijective_iff_injective_and_card pFin).mpr
      ⟨fun _ _ h => OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.pos_inj hc (congrArg Fin.val h), hp_card⟩
  let ep := Equiv.ofBijective pFin hp_bij
  let e := ep.trans eφ.symm
  have hφe : ∀ x, φ (e x) = OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.pos k r c a L x := by
    intro x
    have : eφ (e x) = ep x := eφ.apply_symm_apply (ep x)
    exact congrArg Fin.val this
  have hcardV : Fintype.card V = N + 1 := by
    rw [Fintype.card_congr eφ, Fintype.card_fin]
  have hTm : m + 1 = Fintype.card V := hT.card_edgeFinset
  have hm : m = (2 * r + 1) * k + c + a + L := by dsimp [N] at hcardV; omega
  let f : V → ℕ := fun v =>
    OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.lab k r c a L (e.symm v)
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.lab_inj k r c a L).comp e.symm.injective
  · intro v
    rw [hm]
    exact OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.lab_le k r c a L (e.symm v)
  · intro diff hdiff
    obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hdiff
    obtain ⟨x, y, hstep, hdist⟩ :=
      OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.lab_cover k r c a L hk hc diff hd1 (by omega)
    have hadj : T.Adj (e x) (e y) := by
      rw [hφ_adj (e x) (e y), hφe x, hφe y]
      exact Or.inl (OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H2.pos_step hc hstep)
    refine ⟨e x, e y, hadj, ?_⟩
    dsimp [f]
    simp only [Equiv.symm_apply_apply]
    exact hdist
