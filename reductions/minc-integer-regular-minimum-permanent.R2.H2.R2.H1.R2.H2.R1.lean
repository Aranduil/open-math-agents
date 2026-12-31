import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2
import Mathlib

-- Credit: @iKzN with OpenAI Codex
/-
Turn the failure of every single-cell test into necessary conditions on
minimum-cost assignments. No permanents need be evaluated to run the new
filters. Contributions are nonnegative rationals on occupied cells.
-/
namespace OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2_H2_R1

open Finset Equiv

/-- A weighted minor gap forces a supported assignment of cost below one.
This uses no conditions on the line sums, deficits or ratio of permanents. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ),
    let F (z t : Fin n) := ∑ p : Equiv.Perm (Fin n),
      if p x = h ∧ p z = t ∧ p v = i then
        ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0
    let A (z : Fin n) := ((univ.erase x).erase z).erase v
    let ok (z t : Fin n) (p : Perm (Fin n)) :=
      p x = h ∧ p z = t ∧ p v = i ∧ ∀ b ∈ A z, 0 < D (p b) b
    let rowCost (z t : Fin n) (p : Perm (Fin n)) :=
      ∑ b ∈ A z, ((r (p b) * D t b : ℕ) : ℚ) / D (p b) b
    let colCost (z : Fin n) (p : Perm (Fin n)) :=
      ∑ b ∈ A z, ((c b * D (p b) z : ℕ) : ℚ) / D (p b) b
    ∀ z t, z ≠ x → z ≠ v →
    ((∑ a, r a * F z a) < F z t → ∃ p, ok z t p ∧ rowCost z t p < 1) ∧
    ((∑ b, c b * F b t) < F z t → ∃ p, ok z t p ∧ colCost z p < 1)

/-- Middle range restricted by two families of assignment tests.
Each positive edge incident to a deficit specifies a line to omit.
The other omission must use one of the remaining units of deficit. -/
def H2 : Prop :=
  ∀ n d : ℕ, 2 ≤ d → d + 1 ≤ n →
  ∀ (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ),
    x ≠ v → h ≠ i →
    ((∑ t, r t) = d ∧ (∑ z, c z) = d ∧
      (∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1) ∧
      (∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1)) →
    (∀ j y, 0 < r j → 0 < c y → D j y = 0) →
    let A (z : Fin n) := ((univ.erase x).erase z).erase v
    let ok (z t : Fin n) (p : Perm (Fin n)) :=
      p x = h ∧ p z = t ∧ p v = i ∧ ∀ b ∈ A z, 0 < D (p b) b
    let rowCost (z t : Fin n) (p : Perm (Fin n)) :=
      ∑ b ∈ A z, ((r (p b) * D t b : ℕ) : ℚ) / D (p b) b
    let colCost (z : Fin n) (p : Perm (Fin n)) :=
      ∑ b ∈ A z, ((c b * D (p b) z : ℕ) : ℚ) / D (p b) b
    (∀ j y, 0 < D j y →
      (0 < r j → ∃ t, (if t = j then 1 else 0) < r t ∧
        ∃ p, ok y t p ∧ colCost y p < 1) ∧
      (0 < c y → ∃ z, (if z = y then 1 else 0) < c z ∧
        ∃ p, ok z j p ∧ rowCost z j p < 1)) →
    let F (z t : Fin n) := ∑ p : Equiv.Perm (Fin n),
      if p x = h ∧ p z = t ∧ p v = i then
        ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0
    (∀ j y, 0 < D j y → (0 < r j →
        ∃ t z, (if t = j then 1 else 0) < r t ∧ 0 < c z ∧ d * F z t < F y t) ∧
      (0 < c y → ∃ z t, (if z = y then 1 else 0) < c z ∧ 0 < r t ∧ d * F z t < F z j)) →
    let P := ∑ p : Equiv.Perm (Fin n), if p x = h ∧ p v = i then
      ∏ b ∈ (univ.erase x).erase v, D (p b) b else 0
    let T := ∑ z, c z * ∑ t, r t * F z t
    3 * P < 20 * (d+1) * T → (d+1) * (T+2) < 6 * P →
    ∃ j y, 0 < D j y ∧
      (∑ t, r t * F y t) + (∑ z, c z * F z j) ≤
        T + F y j

-- Remove the particular unit on the tested line before averaging.
theorem gap {I : Type} [Fintype I] [DecidableEq I]
    (w A B : I → ℕ) (u : I) (hw : 0 < w u)
    (bad : (∑ a, w a * A a) + B u < (∑ a, w a * B a) + A u) :
    ∃ a, (if a = u then 1 else 0) < w a ∧ A a < B a := by
  let v (a : I) := w a - (if a = u then 1 else 0)
  have cut (C : I → ℕ) : (∑ a, w a * C a) = (∑ a, v a * C a) + C u := by
    calc
      _ = ∑ a, (v a * C a + if a = u then C a else 0) := by
        refine sum_congr rfl fun a _ => ?_
        by_cases e : a = u
        · subst a
          simp only [v, if_true]
          conv => lhs; lhs; rw [← Nat.sub_add_cancel (show 1 ≤ w u from hw)]
          rw [add_mul, one_mul]
        · simp [v, e]
      _ = _ := by simp [sum_add_distrib]
  rw [cut A, cut B] at bad
  have cmp : ∑ a, v a * A a < ∑ a, v a * B a := by omega
  obtain ⟨a, _, ha⟩ := exists_lt_of_sum_lt cmp
  have hpos : 0 < v a := Nat.pos_of_ne_zero (by intro h; simp [h] at ha)
  exact ⟨a, by unfold v at hpos; omega, Nat.lt_of_mul_lt_mul_left ha⟩

theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2.H2 := by
  intro step remain n d hd hn D x v h i r c hx hi margins sep F localCmp P T lo up
  by_contra no
  have bad (j y : Fin n) (hy : 0 < D j y) :
      T + F y j < (∑ a, r a * F y a) + (∑ b, c b * F b j) := by
    exact lt_of_not_ge (fun e => no ⟨j, y, hy, e⟩)
  have total : T = ∑ a, r a * ∑ b, c b * F b a := by
    unfold T
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  apply no
  refine remain n d hd hn D x v h i r c hx hi margins sep ?_ localCmp lo up
  intro j y hy
  constructor
  · intro hj
    have e := bad j y hy
    rw [total] at e
    obtain ⟨t, ht, lt⟩ := gap r (fun a => ∑ b, c b * F b a) (F y) j hj e
    have live : ¬ (y = x ∨ y = v) := by
      intro he
      have z := margins.2.2.2 y
      rw [if_pos he] at z
      have l : D j y ≤ ∑ a, D a y := single_le_sum (f := fun a => D a y)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    exact ⟨t, ht, (step n D x v h i r c y t (fun h => live (.inl h))
      (fun h => live (.inr h))).2 lt⟩
  · intro hc
    obtain ⟨z, hz, lt⟩ := gap c (fun b => ∑ a, r a * F b a) (fun b => F b j)
      y hc (by rw [add_comm (∑ a, c a * F a j)]; exact bad j y hy)
    have live : ¬ (z = x ∨ z = v) := by
      intro he
      have l := margins.2.2.2 z
      rw [if_pos he] at l
      omega
    exact ⟨z, hz, (step n D x v h i r c z j (fun h => live (.inl h))
      (fun h => live (.inr h))).1 lt⟩

end OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2_H2_R1
