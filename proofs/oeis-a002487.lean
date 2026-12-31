import OMAStatements.S_oeis_a002487
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq

-- Source: https://oeis.org/A002487
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Shortening of the existing proof of Yosu Yurramendi's frequency conjecture.
-- We retain the coprime-pair argument and work with index bounds directly.

namespace OMA.CalkinWilfFrequency

open OMA.S_oeis_a002487 Finset

private theorem step (k : ℕ) :
    a k = if k % 2 = 0 then a (k / 2) else a (k / 2) + a (k / 2 + 1) := by
  match k with
  | 0 => rfl
  | 1 => simp [a.eq_1]
  | k + 2 => exact a.eq_3 k

private theorem left (k : ℕ) : a (2 * k) = a k := by
  rw [step, if_pos (by omega), show 2 * k / 2 = k by omega]

private theorem middle (k : ℕ) : a (2 * k + 1) = a k + a (k + 1) := by
  rw [step, if_neg (by omega), show (2 * k + 1) / 2 = k by omega]

private theorem right (k : ℕ) : a (2 * k + 1 + 1) = a (k + 1) := by
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, left]

private theorem valid (i : ℕ) : 0 < a (i + 1) ∧ (a i).Coprime (a (i + 1)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i = 0
    · subst i
      simp [a.eq_1, a.eq_2]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
    · have v := ih k (by omega)
      rw [left, middle]
      exact ⟨by omega, Nat.coprime_self_add_right.mpr v.2⟩
    · have v := ih k (by omega)
      rw [middle, right]
      exact ⟨v.1, Nat.coprime_add_self_left.mpr v.2⟩

/-- The order of two consecutive values determines the last binary digit.
Allowing index zero makes unequal parities impossible even at the root. -/
private theorem unique (i j : ℕ) (h : a i = a j) (g : a (i + 1) = a (j + 1)) :
    i = j := by
  by_cases hz : i + j = 0
  · omega
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' i <;>
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' j
  all_goals
    have vi := (valid i).1
    have vj := (valid j).1
    simp only [left, middle, right] at h g
  all_goals try omega
  all_goals
    have := unique i j (by omega) (by omega)
    omega
termination_by i + j
decreasing_by all_goals omega

/-- Adding multiples of the numerator to the denominator follows left edges.
A nonempty run of such edges at least doubles the index. -/
private theorem descend {i j q : ℕ} (h : a i = a j)
    (g : a (i + 1) + a i * q = a (j + 1)) : i = j ∨ 2 * i ≤ j := by
  induction q generalizing i with
  | zero => exact .inl (unique i j h (by simpa using g))
  | succ q ih =>
    rw [Nat.mul_succ] at g
    have := ih (i := 2 * i) (by rwa [left]) (by rw [middle, left]; omega)
    omega

/-- Bounded subtractive Euclid produces an index below the end of row m. -/
private theorem locate (m u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ m)
    (hv' : v ≤ m) (hc : u.Coprime v) :
    ∃ k < 2 ^ m, a k = u ∧ a (k + 1) = v := by
  induction m generalizing u v with
  | zero => omega
  | succ m ih =>
    rw [pow_succ]
    rcases lt_trichotomy u v with h | h | h
    · obtain ⟨k, hk, x, y⟩ := ih u (v - u) hu (by omega) (by omega) (by omega)
        ((Nat.coprime_sub_self_right h.le).mpr hc)
      refine ⟨2 * k, by omega, (left k).trans x, ?_⟩
      rw [middle, x, y]
      omega
    · subst v
      have h : u = 1 := by simpa using hc
      subst u
      have := Nat.two_pow_pos m
      exact ⟨1, by omega, a.eq_2, (left 1).trans a.eq_2⟩
    · obtain ⟨k, hk, x, y⟩ := ih (u - v) v (by omega) hv (by omega) (by omega)
        ((Nat.coprime_sub_self_left h.le).mpr hc)
      refine ⟨2 * k + 1, by omega, ?_, (right k).trans y⟩
      rw [middle, x, y]
      omega

private def rem (i : ℕ) := a (i + 1) % a i

/-- Extend a shorter index to row m, preserving both numerator and residue. -/
private theorem pad (m k : ℕ) (hk : 0 < k) (hu : k < 2 ^ m) :
    ∃ i, 2 ^ m ≤ 2 * i ∧ i < 2 ^ m ∧ a i = a k ∧ rem i = rem k := by
  induction m with
  | zero => simp at hu; omega
  | succ m ih =>
    rw [pow_succ] at hu ⊢
    by_cases h : 2 ^ m ≤ k
    · exact ⟨k, by omega, hu, rfl, rfl⟩
    obtain ⟨i, h₁, h₂, x, y⟩ := ih (by omega)
    refine ⟨2 * i, by omega, by omega, (left i).trans x, ?_⟩
    rw [rem, middle, left, Nat.add_mod_left]
    exact y

private def row (m n : ℕ) :=
  (Icc (2 ^ (m - 1)) (2 ^ m - 1)).filter fun k => a k = n

private theorem mem {m n i : ℕ} (hm : 0 < m) :
    i ∈ row m n ↔ 2 ^ m ≤ 2 * i ∧ i < 2 ^ m ∧ a i = n := by
  cases m with
  | zero => omega
  | succ m =>
    have := Nat.two_pow_pos m
    rw [row, mem_filter, mem_Icc, Nat.add_sub_cancel, pow_succ]
    omega

private def units (n : ℕ) := (range n).filter n.Coprime

private theorem residues {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ((row m n).image rem).card = (row m n).card ∧ (row m n).image rem ⊆ units n := by
  constructor
  · apply card_image_of_injOn
    intro i hi j hj eq
    obtain ⟨li, ui, x⟩ := (mem hm).mp hi
    obtain ⟨lj, uj, y⟩ := (mem hm).mp hj
    have h : a i = a j := x.trans y.symm
    change a (i + 1) % a i = a (j + 1) % a j at eq
    rcases le_total (a (i + 1)) (a (j + 1)) with le | le
    · rw [← h] at eq
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' le).mp eq
      have := descend (q := q) h (by omega)
      omega
    · rw [h] at eq
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' le).mp eq.symm
      have := descend (q := q) h.symm (by omega)
      omega
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    have x := ((mem hm).mp hi).2.2
    rw [units, mem_filter, mem_range, rem, ← x]
    exact ⟨Nat.mod_lt _ (by omega), by
      rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
      exact (valid i).2⟩

theorem frequency (m n : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    (row m n).card = Nat.totient n := by
  have pos : 0 < m := by omega
  obtain ⟨card, sub⟩ := residues pos hn
  change (row m n).card = (units n).card
  rw [← card]
  apply congrArg Finset.card
  refine Subset.antisymm sub ?_
  intro b hb
  rw [units, mem_filter, mem_range] at hb
  obtain ⟨v, hv, hv', hc, hmod⟩ :
      ∃ v, 0 < v ∧ v ≤ n ∧ n.Coprime v ∧ v % n = b := by
    cases b with
    | zero =>
      have : n = 1 := by simpa using hb.2
      subst n
      exact ⟨1, by decide⟩
    | succ b => exact ⟨_, by omega, hb.1.le, hb.2, Nat.mod_eq_of_lt hb.1⟩
  obtain ⟨k, hk, x, y⟩ := locate m n v hn hv hm (by omega) hc
  have kp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, a.eq_1] at x
    omega
  obtain ⟨i, li, ui, z, e⟩ := pad m k kp hk
  refine mem_image.mpr ⟨i, (mem pos).mpr ⟨li, ui, z.trans x⟩, ?_⟩
  rw [e, rem, x, y, hmod]

end OMA.CalkinWilfFrequency

theorem OMA.solution : type_of% @OMA.S_oeis_a002487.main :=
  OMA.CalkinWilfFrequency.frequency
