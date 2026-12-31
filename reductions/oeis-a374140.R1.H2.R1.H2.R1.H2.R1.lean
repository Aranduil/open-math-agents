import OMAReductions.R_oeis_a374140_R1_H2_R1_H2_R1

-- Reduction oeis-a374140.R1.H2.R1.H2.R1.H2.R1 of step oeis-a374140.R1.H2.R1.H2.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a374140_R1_H2_R1_H2_R1_H2_R1

/-!
# A quantitative sparse range and a split of the residual by variation

For W = A - J, let M(k) count weighted k-rook placements with (n-k)!
completions. Let S be the sum of W. The unconditional theorem sparse_gap gives

  238 (n-k) (M_t(k+1) - M_id(k+1)) ≥ (S_t - S_id) M_id(k)

whenever k < n and 69k ≤ 4n+6. In particular the sparse range at n=306
includes every degree from four through eighteen. The statement uses natural
numbers and keeps the positive term on the left to avoid truncated subtraction.

The sparse approach was suggested by @DoyeonKim3604 in the A374140 problem
notes of 26 December (05:19 UTC), with range n ≥ 21m - 27 for degree m.
Here the row cap is 3n²/4. Direct slot replacement works with mixed matrices.
Adjacent exclusion costs are at most (4h+5)/(14n) of the full placement sum.
The two exclusions retain 11/17, giving a diagonal margin of 1/238.

This builds on @Genbox's expansion at the all-ones matrix. Six reusable lemmas
and some elementary rewrites from the sibling cubic proof are credited below.
For higher degrees the first variation is tested only at identity. The second
condition bounds all nonlinear terms together, permitting a signed loss. No
monotonicity of derivatives at other matrices is assumed. Both conditions are open.
-/

open Finset OMA.S_oeis_a374140

section

variable {V : Type} [DecidableEq V]
  (Z : List (V → V → ℕ) → Finset V → Finset V → ℕ)
  (nil : ∀ X Y, Z [] X Y = 1)
  (cons : ∀ A L X Y, Z (A :: L) X Y =
    ∑ i ∈ X, ∑ j ∈ Y, A i j * Z L (X.erase i) (Y.erase j))

/-- Ordered mixed rook sums. Slots may carry different weight matrices. -/
theorem exists_rooks (V : Type) [DecidableEq V] :
    ∃ Z : List (V → V → ℕ) → Finset V → Finset V → ℕ,
      (∀ X Y, Z [] X Y = 1) ∧
      (∀ A L X Y, Z (A :: L) X Y =
        ∑ i ∈ X, ∑ j ∈ Y, A i j * Z L (X.erase i) (Y.erase j)) := by
  let R := List.rec (motive := fun _ : List (V → V → ℕ) => Finset V → Finset V → ℕ)
    (fun _ _ => 1) (fun A _ F X Y =>
      ∑ i ∈ X, ∑ j ∈ Y, A i j * F (X.erase i) (Y.erase j))
  exact ⟨R,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem switch_erase (X : Finset V) (f : V → V → ℕ) :
    (∑ i ∈ X, ∑ j ∈ X.erase i, f i j) = ∑ j ∈ X, ∑ i ∈ X.erase j, f i j := by
  have aux (i : V) : X.erase i = X.filter fun j => j ≠ i := by
    ext; simp [and_comm]
  simp only [aux,sum_filter]
  rw [sum_comm]
  simp only [ne_comm]

theorem erase_twice (X : Finset V) (i j : V) :
    (X.erase i).erase j = (X.erase j).erase i := by
  ext;simp [and_left_comm]

theorem pick_first {α : Type} (L : List α) (i : Fin L.length) :
    L.Perm (L[i] :: L.eraseIdx i.val) := by
  induction L with
  | nil => exact i.elim0
  | cons a L ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.val_succ,List.eraseIdx_cons_succ]
      exact ((ih j).cons a).trans (.swap _ _ _)

include nil cons in
theorem more_squares (L : List (V → V → ℕ)) {X Y X' Y' : Finset V}
    (x : X ⊆ X') (y : Y ⊆ Y') : Z L X Y ≤ Z L X' Y' := by
  induction L generalizing X Y X' Y' with
  | nil => rw [nil,nil]
  | cons A L ih =>
    rw [cons,cons]
    apply (sum_le_sum ?_).trans (sum_le_sum_of_subset x)
    intro i _
    apply (sum_le_sum ?_).trans (sum_le_sum_of_subset y)
    intro j _
    exact Nat.mul_le_mul_left _ (ih (erase_subset_erase i x) (erase_subset_erase j y))

include cons in
theorem slot_symm {L M : List (V → V → ℕ)} (p : L.Perm M) (X Y : Finset V) :
    Z L X Y = Z M X Y := by
  induction p generalizing X Y with
  | nil => rfl
  | cons A _ ih =>
    rw [cons,cons]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg (_ * ·) (ih _ _)
  | trans _ _ h₁ h₂ => exact (h₁ X Y).trans (h₂ X Y)
  | swap A B L =>
    simp only [cons, mul_sum]
    conv_lhs =>
      arg 2;ext i
      rw [sum_comm]
    rw [switch_erase]
    conv_rhs =>
      arg 2;ext i
      rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [switch_erase]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [erase_twice X j i, erase_twice Y l k, Nat.mul_left_comm]

include nil cons in
theorem mirror (L : List (V → V → ℕ)) (sym : ∀ A ∈ L, ∀ i j, A i j = A j i)
    (X Y : Finset V) : Z L X Y = Z L Y X := by
  induction L generalizing X Y with
  | nil => rw [nil,nil]
  | cons A L ih =>
    rw [cons,cons,sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [sym A List.mem_cons_self i j, ih (fun B b => sym B (List.mem_cons_of_mem _ b))]

end

section

variable {V : Type} [DecidableEq V]
  (Z : List (V → V → ℕ) → Finset V → Finset V → ℕ)
  (nil : ∀ X Y, Z [] X Y = 1)
  (cons : ∀ A L X Y, Z (A :: L) X Y =
    ∑ i ∈ X, ∑ j ∈ Y, A i j * Z L (X.erase i) (Y.erase j))

include nil cons in
/-- Mark the slot covering a specified row. Other slots use neither that row
nor its chosen column. The selected slot need not be first. -/
theorem marked_row (L : List (V → V → ℕ)) (X Y : Finset V) {i : V} (ix : i ∈ X) :
    Z L X Y = Z L (X.erase i) Y +
      ∑ p : Fin L.length, ∑ j ∈ Y,
        L[p] i j * Z (L.eraseIdx p.val) (X.erase i) (Y.erase j) := by
  induction L generalizing X Y with
  | nil => simp [nil]
  | cons A L ih =>
    simp only [List.length_cons]
    rw [cons, cons A L (X.erase i), Fin.sum_univ_succ]
    simp only [Fin.val_zero,List.eraseIdx_cons_zero,
      Fin.val_succ,List.eraseIdx_cons_succ]
    rw [← add_sum_erase X _ ix, Nat.add_left_comm]
    have body :
        (∑ x ∈ X.erase i, ∑ y ∈ Y, A x y * Z L (X.erase x) (Y.erase y)) =
        (∑ x ∈ X.erase i, ∑ y ∈ Y, A x y * Z L ((X.erase i).erase x) (Y.erase y)) +
        (∑ x ∈ X.erase i, ∑ y ∈ Y,
          ∑ p : Fin L.length, ∑ j ∈ Y.erase y,
            A x y * (L[p] i j * Z (L.eraseIdx p.val) ((X.erase i).erase x) ((Y.erase y).erase j))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x h => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [ih _ _ (mem_erase.mpr ⟨(mem_erase.mp h).1.symm,ix⟩),
        erase_twice X x i,Nat.mul_add]
      simp only [mul_sum]
    rw [body]
    conv_lhs =>
      arg 2;arg 2;arg 2;ext x
      rw [sum_comm]
    conv_lhs =>
      arg 2;arg 2
      rw [sum_comm]
    congr 2
    apply sum_congr rfl
    intro p _
    simp only [cons,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [switch_erase]
    refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
    rw [erase_twice Y y j,Nat.mul_left_comm]
    rfl

end

section

variable {n : ℕ}
  (Z : List (Fin n → Fin n → ℕ) → Finset (Fin n) → Finset (Fin n) → ℕ)
  (nil : ∀ X Y, Z [] X Y = 1)
  (cons : ∀ A L X Y, Z (A :: L) X Y =
    ∑ i ∈ X, ∑ j ∈ Y, A i j * Z L (X.erase i) (Y.erase j))

theorem lose_rows (A : Fin n → Fin n → ℕ) (row : ∀ i, 4 * ∑ j, A i j ≤ 3 * n^2)
    (X Y : Finset (Fin n)) :
    4 * (∑ i, ∑ j ∈ Y, A i j) ≤
    4 * (∑ i ∈ X, ∑ j ∈ Y, A i j) + Xᶜ.card * (3 * n^2) := by
  rw [← sum_add_sum_compl X (fun i => ∑ j ∈ Y, A i j),Nat.mul_add]
  refine Nat.add_le_add_left ?_ _
  rw [mul_sum]
  have h : ∀ i, 4 * ∑ j ∈ Y, A i j ≤ 3 * n^2 :=
    fun i => (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (subset_univ Y))).trans (row i)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := Xᶜ) fun i _ => h i

theorem available_mass (A : Fin n → Fin n → ℕ)
    (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, 4 * ∑ j, A i j ≤ 3 * n^2)
    (mass : n * n^2 ≤ 3 * (∑ i, ∑ j, A i j) + 3 * n^2)
    (k : ℕ) (short : 69 * k ≤ 4 * n + 6) (X Y : Finset (Fin n))
    (hx : X.card + k = n + 1) (hy : Y.card + k = n + 1) :
    17 * k * n^2 ≤ 4 * ∑ i ∈ X, ∑ j ∈ Y, A i j := by
  have a := lose_rows A row X Y
  have b := lose_rows A row Y univ
  have c : (∑ i ∈ Y, ∑ j, A i j) = ∑ j, ∑ i ∈ Y, A j i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sym i j
  rw [c] at b
  have cx : Xᶜ.card + 1 = k := by
    have h := card_le_univ X
    rw [card_compl,Fintype.card_fin]
    rw [Fintype.card_fin] at h
    omega
  have cy : Yᶜ.card + 1 = k := by
    have h := card_le_univ Y
    rw [card_compl,Fintype.card_fin]
    rw [Fintype.card_fin] at h
    omega
  linarith only [a,b,mass,Nat.mul_le_mul_right (n^2) short,
    congrArg (· * n^2) cx, congrArg (· * n^2) cy]

end

section

variable {n : ℕ}
  (Z : List (Fin n → Fin n → ℕ) → Finset (Fin n) → Finset (Fin n) → ℕ)
  (nil : ∀ X Y, Z [] X Y = 1)
  (cons : ∀ A L X Y, Z (A :: L) X Y =
    ∑ i ∈ X, ∑ j ∈ Y, A i j * Z L (X.erase i) (Y.erase j))

include nil cons in
theorem last_mass (A : Fin n → Fin n → ℕ)
    (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, 4 * ∑ j, A i j ≤ 3 * n^2)
    (mass : n * n^2 ≤ 3 * (∑ i, ∑ j, A i j) + 3 * n^2)
    (k : ℕ) (short : 69 * k ≤ 4 * n + 6)
    (L : List (Fin n → Fin n → ℕ)) (X Y : Finset (Fin n))
    (hx : X.card + k = n + L.length + 1) (hy : Y.card + k = n + L.length + 1) :
    17 * k * n^2 * Z L X Y ≤ 4 * Z (L ++ [A]) X Y := by
  induction L generalizing X Y with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hx hy
    rw [List.nil_append,cons]
    simp only [nil,Nat.mul_one]
    exact available_mass A sym row mass k short X Y hx hy
  | cons B L ih =>
    rw [List.cons_append,cons,cons]
    simp only [List.length_cons] at hx hy
    simp only [mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    rw [Nat.mul_left_comm, Nat.mul_left_comm 4]
    refine Nat.mul_le_mul_left _ (ih _ _ ?_ ?_)
    · rw [card_erase_of_mem hi]
      have := card_pos.mpr ⟨i,hi⟩
      omega
    · rw [card_erase_of_mem hj]
      have := card_pos.mpr ⟨j,hj⟩
      omega

include nil cons in
theorem slot_lower (L : List (Fin n → Fin n → ℕ))
    (good : ∀ A ∈ L,
      (∀ i j, A i j = A j i) ∧
      (∀ i, 4 * ∑ j, A i j ≤ 3 * n^2) ∧
      (n * n^2 ≤ 3 * (∑ i, ∑ j, A i j) + 3 * n^2) ∧
      (∀ i j, A i j ≤ n) ∧
      (∀ i j x y : Fin n, i.val + 1 = j.val → x.val + 1 = y.val → A i x = A j y))
    (short : 69 * L.length ≤ 4 * n + 6) (p : Fin L.length) :
    17 * L.length * n^2 * Z (L.eraseIdx p.val) univ univ ≤ 4 * Z L univ univ := by
  have a : L.Perm (L.eraseIdx p.val ++ [L[p]]) :=
    (pick_first L p).trans (List.perm_append_comm (l₁ := [L[p]]) (l₂ := L.eraseIdx p.val))
  have len : L.length = (L.eraseIdx p.val).length + 1 := by
    simpa using a.length_eq
  obtain ⟨sym,row,mass,_⟩ := good L[p] (List.getElem_mem p.isLt)
  rw [slot_symm Z cons a]
  have e : (univ : Finset (Fin n)).card + L.length = n + (L.eraseIdx p.val).length + 1 := by
    rw [card_univ,Fintype.card_fin];omega
  exact last_mass Z nil cons L[p] sym row mass _ short _ _ _ e e

end

section

variable {n : ℕ}
  (Z : List (Fin n → Fin n → ℕ) → Finset (Fin n) → Finset (Fin n) → ℕ)
  (nil : ∀ X Y, Z [] X Y = 1)
  (cons : ∀ A L X Y, Z (A :: L) X Y =
    ∑ i ∈ X, ∑ j ∈ Y, A i j * Z L (X.erase i) (Y.erase j))

include nil cons in
/-- For every possible state, dropping one available row costs at most 3/17
of the full mass. The set of already missing columns need not be small. -/
theorem one_loss (L : List (Fin n → Fin n → ℕ))
    (good : ∀ A ∈ L,
      (∀ i j, A i j = A j i) ∧
      (∀ i, 4 * ∑ j, A i j ≤ 3 * n^2) ∧
      (n * n^2 ≤ 3 * (∑ i, ∑ j, A i j) + 3 * n^2) ∧
      (∀ i j, A i j ≤ n) ∧
      (∀ i j x y : Fin n, i.val + 1 = j.val → x.val + 1 = y.val → A i x = A j y))
    (short : 69 * L.length ≤ 4 * n + 6)
    (X Y : Finset (Fin n)) {i : Fin n} (ix : i ∈ X) :
    17 * Z L X Y ≤ 17 * Z L (X.erase i) Y + 3 * Z L univ univ := by
  by_cases hk : L.length = 0
  · rw [List.length_eq_zero_iff.mp hk]
    simp only [nil]
    decide
  have step (p : Fin L.length) :
      (17 * L.length) * (∑ j ∈ Y,
        L[p] i j * Z (L.eraseIdx p.val) (X.erase i) (Y.erase j)) ≤ 3 * Z L univ univ := by
    let z := Z (L.eraseIdx p.val) univ univ
    have a : (∑ j ∈ Y, L[p] i j * Z (L.eraseIdx p.val) (X.erase i) (Y.erase j)) ≤
        (∑ j, L[p] i j) * z := by
      rw [sum_mul]
      exact (sum_le_sum fun j _ => Nat.mul_le_mul_left _ (more_squares Z nil cons
        _ (subset_univ (X.erase i)) (subset_univ (Y.erase j)))).trans
          (sum_le_sum_of_subset (subset_univ Y))
    apply (Nat.mul_le_mul_left (17 * L.length) a).trans
    have r := (good L[p] (List.getElem_mem p.isLt)).2.1 i
    have b := slot_lower Z nil cons L good short p
    unfold z
    linarith only [b,Nat.mul_le_mul_right (17 * L.length * Z (L.eraseIdx p.val) univ univ) r]
  have t := sum_le_sum (s := univ) (fun p _ => step p)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
  rw [marked_row Z nil cons L X Y ix,Nat.mul_add]
  refine Nat.add_le_add_left ?_ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hk)
  rw [← Nat.mul_assoc,Nat.mul_comm L.length 17]
  exact t

include nil cons in
theorem two_loss (L : List (Fin n → Fin n → ℕ))
    (good : ∀ A ∈ L,
      (∀ i j, A i j = A j i) ∧
      (∀ i, 4 * ∑ j, A i j ≤ 3 * n^2) ∧
      (n * n^2 ≤ 3 * (∑ i, ∑ j, A i j) + 3 * n^2) ∧
      (∀ i j, A i j ≤ n) ∧
      (∀ i j x y : Fin n, i.val + 1 = j.val → x.val + 1 = y.val → A i x = A j y))
    (short : 69 * L.length ≤ 4 * n + 6) (i j : Fin n) :
    11 * Z L univ univ ≤ 17 * Z L (univ.erase i) (univ.erase j) := by
  have a := one_loss Z nil cons L good short _ univ (mem_univ i)
  have b := one_loss Z nil cons L good short _ (univ.erase i) (mem_univ j)
  have h := mirror Z nil cons L (fun A m => (good A m).1)
  rw [h univ (univ.erase i),h (univ.erase j) (univ.erase i)] at b
  omega

end

section

variable {n : ℕ}

/-- A shifted weight has one exceptional endpoint and one possible cost for
each hole of the column set. No cost is charged for any other column. -/
theorem shift_sum (Y : Finset (Fin n)) (e : Equiv.Perm (Fin n)) (u : Fin n)
    (c d b : Fin n → ℕ) (z r s : ℕ)
    (cap : ∀ j, c j ≤ n) (small : ∀ j, b j ≤ z)
    (slide : ∀ j, j ≠ u → c j = d (e j))
    (reg : ∀ j ∈ Y, e j ∈ Y → j ≠ u → r * b j ≤ r * b (e j) + s) :
    r * (∑ j ∈ Y, c j * b j) ≤
      r * (∑ j ∈ Y, d j * b j) + (Yᶜ.card + 1) * (r * (n * z)) + s * ∑ j ∈ Y, c j := by
  let B := r * (n * z)
  let F (j : Fin n) := if j ∈ Y then r * (d j * b j) else B
  have t : (∑ j ∈ Y, F (e j)) ≤ r * (∑ j ∈ Y, d j * b j) + Yᶜ.card * B := by
    refine (sum_le_sum_of_subset (f := fun j => F (e j)) (subset_univ Y)).trans ?_
    rw [Equiv.sum_comp e F,← sum_add_sum_compl Y F]
    have a : (∑ j ∈ Y, F j) = r * ∑ j ∈ Y, d j * b j := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => if_pos hj
    have g : (∑ j ∈ Yᶜ, F j) = Yᶜ.card * B := by
      have w : (∑ j ∈ Yᶜ, F j) = ∑ _j ∈ Yᶜ, B :=
        sum_congr rfl fun j hj => if_neg (mem_compl.mp hj)
      rw [w,sum_const,smul_eq_mul]
    rw [a,g]
  have edge : (∑ j ∈ Y, if j = u then B else 0) ≤ B := by
    refine (sum_le_sum_of_subset (f := fun j => if j = u then B else 0) (subset_univ Y)).trans ?_
    simp
  have bound (j : Fin n) (hy : j ∈ Y) :
      r * (c j * b j) ≤ F (e j) + (if j = u then B else 0) + s * c j := by
    have ub : r * (c j * b j) ≤ B := Nat.mul_le_mul_left r (Nat.mul_le_mul (cap j) (small j))
    by_cases h : j = u
    · rw [if_pos h]
      omega
    rw [if_neg h]
    by_cases a : e j ∈ Y
    · unfold F
      rw [if_pos a]
      have hh := Nat.mul_le_mul_left (c j) (reg j hy a h)
      rw [← slide _ h]
      linarith only [hh]
    · unfold F
      rw [if_neg a]
      omega
  have w := sum_le_sum (s := Y) bound
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum] at w
  exact w.trans (by
    change _ ≤ _ + (Yᶜ.card + 1) * B + _
    rw [Nat.add_mul,Nat.one_mul]
    omega)

end

section

variable {n : ℕ}

theorem row_motion (A : Fin n → Fin n → ℕ)
    (toe : ∀ i j x y : Fin n, i.val + 1 = j.val → x.val + 1 = y.val → A i x = A j y)
    {i j : Fin n} (adj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ∃ (e : Equiv.Perm (Fin n)) (u : Fin n), ∀ x, x ≠ u →
      A i x = A j (e x) ∧ (x.val + 1 = (e x).val ∨ (e x).val + 1 = x.val) := by
  cases n with
  | zero => exact i.elim0
  | succ t =>
    rcases adj with a|a
    · refine ⟨finRotate (t + 1),Fin.last t,fun x h => ?_⟩
      have q := (coe_finRotate_of_ne_last h).symm
      exact ⟨toe _ _ _ _ a q,.inl q⟩
    · refine ⟨(finRotate (t + 1)).symm,0,fun x h => ?_⟩
      have q : ((finRotate (t+1)).symm x).val + 1 = x.val := by
        rw [coe_finRotate_symm_of_ne_zero h]
        have nz : x.val ≠ 0 := fun eq => h (Fin.ext eq)
        omega
      exact ⟨(toe _ _ _ _ a q).symm,.inr q⟩

theorem adjacent_sum (A : Fin n → Fin n → ℕ)
    (row : ∀ i, 4 * ∑ j, A i j ≤ 3 * n^2)
    (ub : ∀ i j, A i j ≤ n)
    (toe : ∀ i j x y : Fin n, i.val + 1 = j.val → x.val + 1 = y.val → A i x = A j y)
    {i j : Fin n} (adj : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (Y : Finset (Fin n)) {h : ℕ} (holes : Yᶜ.card = h) (b : Fin n → ℕ) (z : ℕ)
    (small : ∀ x, b x ≤ z)
    (reg : ∀ x ∈ Y, ∀ y ∈ Y, (x.val + 1 = y.val ∨ y.val + 1 = x.val) →
      14 * n * b x ≤ 14 * n * b y + (4 * h + 9) * z) :
    4 * (14 * n * ∑ x ∈ Y, A i x * b x) ≤
      4 * (14 * n * ∑ x ∈ Y, A j x * b x) + 17 * (4 * h + 5) * n^2 * z := by
  obtain ⟨e,u,move⟩ := row_motion A toe adj
  have a := shift_sum Y e u (A i) (A j) b z (14 * n) ((4 * h + 9) * z)
    (ub i) small (fun x hx => (move x hx).1)
    (fun x hx ex xu => reg x hx (e x) ex (move x xu).2)
  rw [holes] at a
  have t : 4 * ∑ x ∈ Y, A i x ≤ 3 * n^2 :=
    (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (subset_univ Y))).trans (row i)
  linarith only [a, Nat.mul_le_mul_right ((4 * h + 9) * z) t, Nat.zero_le (n^2*z)]

end

section

theorem add_slots (k n r q w : ℕ) (a b z : Fin k → ℕ)
    (low : ∀ p, 17*k*n^2*z p ≤ 4*w)
    (upper : ∀ p, 4 * (r * a p) ≤ 4 * (r * b p) + 17 * q * n^2 * z p) :
    r * (∑ p, a p) ≤ r * (∑ p, b p) + q * w := by
  by_cases hk : k = 0
  · subst k
    simp
  have t (p : Fin k) : (4 * k) * (r * a p) ≤ (4 * k) * (r * b p) + 4 * (q * w) := by
    linarith only [Nat.mul_le_mul_left q (low p),Nat.mul_le_mul_left k (upper p)]
  have e := sum_le_sum (s := univ) (fun p _ => t p)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k from Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hk))
  rw [Nat.mul_add,Nat.mul_comm 4 k,Nat.mul_assoc k 4 (q*w),Nat.mul_comm k 4]
  exact e

end

section

variable {n : ℕ}
  (Z : List (Fin n → Fin n → ℕ) → Finset (Fin n) → Finset (Fin n) → ℕ)
  (nil : ∀ X Y, Z [] X Y = 1)
  (cons : ∀ A L X Y, Z (A :: L) X Y =
    ∑ i ∈ X, ∑ j ∈ Y, A i j * Z L (X.erase i) (Y.erase j))

theorem one_more (X : Finset (Fin n)) {i : Fin n} (ix : i ∈ X) :
    (X.erase i)ᶜ.card = Xᶜ.card + 1 := by
  have hx := card_pos.mpr ⟨i,ix⟩
  have h := card_le_univ X
  rw [card_compl,card_compl,card_erase_of_mem ix]
  omega

include nil cons in
/-- A Lipschitz bound for adjacent exclusions. After marking the other row
and transposing, each inner product has one fewer slot and one more hole. -/
theorem hole_shift (depth : ℕ) (L : List (Fin n → Fin n → ℕ)) (len : L.length ≤ depth)
    (good : ∀ A ∈ L,
      (∀ i j, A i j = A j i) ∧
      (∀ i, 4 * ∑ j, A i j ≤ 3 * n^2) ∧
      (n * n^2 ≤ 3 * (∑ i, ∑ j, A i j) + 3 * n^2) ∧
      (∀ i j, A i j ≤ n) ∧
      (∀ i j x y : Fin n, i.val + 1 = j.val → x.val + 1 = y.val → A i x = A j y))
    (short : 69 * L.length ≤ 4 * n + 6) (h : ℕ)
    (X Y : Finset (Fin n)) (hx : Xᶜ.card + 1 = h) (hy : Yᶜ.card = h)
    {i j : Fin n} (ix : i ∈ X) (jx : j ∈ X)
    (adj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    14 * n * Z L (X.erase i) Y ≤
      14 * n * Z L (X.erase j) Y + (4 * h + 5) * Z L univ univ := by
  induction depth generalizing L h X Y i j with
  | zero =>
    have eq : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst L
    simp only [nil]
    omega
  | succ depth ih =>
    have ji : j ∈ X.erase i := mem_erase.mpr ⟨by omega,jx⟩
    have ij : i ∈ X.erase j := mem_erase.mpr ⟨by omega,ix⟩
    rw [marked_row Z nil cons L _ _ ji,marked_row Z nil cons L _ _ ij,
      erase_twice X j i,Nat.mul_add,Nat.mul_add (14*n) (Z L _ _),Nat.add_assoc]
    apply Nat.add_le_add_left
    refine add_slots L.length n (14*n) (4*h+5) (Z L univ univ) _ _
      (fun p => Z (L.eraseIdx p.val) univ univ) (slot_lower Z nil cons L good short) ?_
    intro p
    let U := (X.erase i).erase j
    let M := L.eraseIdx p.val
    obtain ⟨_,row,_,ub,toe⟩ := good L[p] (List.getElem_mem p.isLt)
    refine adjacent_sum L[p] row ub toe (Or.symm adj) Y hy
      (fun x => Z M U (Y.erase x)) (Z M univ univ)
      (fun x => more_squares Z nil cons M (subset_univ U) (subset_univ _)) ?_
    intro x xY y yY xy
    have sub : M ⊆ L := (List.eraseIdx_sublist L p.val).subset
    have sym := mirror Z nil cons M (fun A a => (good A (sub a)).1)
    have lt : M.length < L.length := by
      dsimp only [M]
      rw [List.length_eraseIdx,if_pos p.isLt]
      exact Nat.sub_lt (Nat.zero_le _ |>.trans_lt p.isLt) (by decide)
    have uh : Uᶜ.card = h + 1 := by
      dsimp only [U]
      rw [one_more _ ji,one_more _ ix,hx]
    rw [sym U (Y.erase x),sym U (Y.erase y)]
    have q := ih M (by omega) (fun A a => good A (sub a)) (by omega)
      (h+1) Y U (by omega) uh xY yY xy
    rw [show 4 * (h+1) + 5 = 4 * h + 9 by omega] at q
    exact q

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/oeis-a374140.R1.H2.R1.H2.R1.H1.lean#L668-L697 (via LTS Wiki)
lemma prefix_compare_int {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
    (r : ℕ) (hr : r ≤ n - 1) (g : ℕ → ℤ) (hg : Monotone g) :
    ∑ d ∈ Icc 1 r, g d ≤ ∑ d ∈ Icc 1 r, g (t d) := by
  let S := Icc 1 r
  let T := S.image t
  have sub : (S : Set ℕ) ⊆ Set.Icc 1 (n - 1) := by
    intro d hd
    obtain ⟨hl, hu⟩ := mem_Icc.mp hd
    exact ⟨hl, hu.trans hr⟩
  have inj := ht.injOn.mono sub
  have hc : (S \ T).card = (T \ S).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (card_image_of_injOn inj).symm
  rw [← sum_image inj]
  have hST : ∑ d ∈ S \ T, g d ≤ ∑ d ∈ T \ S, g d := by
    calc
      ∑ d ∈ S \ T, g d ≤ ∑ _d ∈ S \ T, g r :=
        sum_le_sum fun d hd => hg (mem_Icc.mp (mem_sdiff.mp hd).1).2
      _ = ∑ _d ∈ T \ S, g r := by rw [sum_const, sum_const, hc]
      _ ≤ ∑ d ∈ T \ S, g d := by
        refine sum_le_sum fun d hd => hg ?_
        obtain ⟨htd, hsd⟩ := mem_sdiff.mp hd
        obtain ⟨a, ha, rfl⟩ := mem_image.mp htd
        exact le_of_not_ge fun h => hsd (mem_Icc.mpr ⟨(ht.mapsTo (sub ha)).1, h⟩)
  have h1 := sum_sdiff (s₁ := S ∩ T) (s₂ := S) inter_subset_left (f := g)
  have h2 := sum_sdiff (s₁ := S ∩ T) (s₂ := T) inter_subset_right (f := g)
  have hs1 : S \ (S ∩ T) = S \ T := by ext x; simp
  have hs2 : T \ (S ∩ T) = T \ S := by ext x; simp
  rw [hs1] at h1; rw [hs2] at h2
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/oeis-a374140.R1.H2.R1.H2.R1.H1.lean#L755-L779 (via LTS Wiki)
lemma row_split_int {n : ℕ} (i : Fin n) (w : ℕ → ℤ) (h0 : w 0 = 0) :
    (∑ j : Fin n, w (Nat.dist i.val j.val)) =
      (∑ d ∈ Icc 1 i.val, w d) + ∑ d ∈ Icc 1 (n - 1 - i.val), w d := by
  have zero (r : ℕ) : ∑ d ∈ Icc 1 r, w d = ∑ d ∈ Icc 0 r, w d := by
    refine sum_subset (fun d hd => mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hd).2⟩) fun d hd hn => ?_
    simp only [mem_Icc] at hd hn
    rw [show d = 0 by omega, h0]
  rw [zero (n - 1 - i.val), ← sum_filter_add_sum_filter_not _ (fun j : Fin n => j.val < i.val)]
  congr 1
  · refine sum_bij (fun j _ => i.val - j.val) ?_ ?_ ?_ ?_
    · intro j hj; have := (mem_filter.mp hj).2; exact mem_Icc.mpr (by omega)
    · intro j hj k hk he; simp only [mem_filter] at hj hk; exact Fin.ext (by omega)
    · intro d hd
      rw [mem_Icc] at hd
      refine ⟨⟨i.val - d, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
    · intro j hj
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt (mem_filter.mp hj).2)]
  · refine sum_bij (fun j _ => j.val - i.val) ?_ ?_ ?_ ?_
    · intro j hj; exact mem_Icc.mpr (by omega)
    · intro j hj k hk he; simp only [mem_filter] at hj hk; exact Fin.ext (by omega)
    · intro d hd
      rw [mem_Icc] at hd
      refine ⟨⟨i.val + d, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
    · intro j hj
      rw [Nat.dist_eq_sub_of_le (Nat.le_of_not_gt (mem_filter.mp hj).2)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/oeis-a374140.R1.H2.R1.H2.R1.H1.lean#L782-L879 (via LTS Wiki)
lemma sum_toeplitz_by_dist {n : ℕ} (f : Fin n → Fin n → ℤ) (w : ℕ → ℤ)
    (hsym : ∀ i j, f i j = f j i) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else w (Nat.dist i.val j.val) * f i j) =
    ∑ d ∈ Icc 1 (n - 1), w d *
      (2 * ∑ i ∈ range (n - d),
        if h1 : i < n then if h2 : i + d < n then f ⟨i, h1⟩ ⟨i + d, h2⟩ else 0 else 0) := by
  have split_ij :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else w (Nat.dist i.val j.val) * f i j) =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then w (j.val - i.val) * f i j else 0 := by
    have hpart : ∀ i j : Fin n,
        (if i = j then (0 : ℤ) else w (Nat.dist i.val j.val) * f i j) =
        (if i.val < j.val then w (j.val - i.val) * f i j else 0) +
        (if j.val < i.val then w (i.val - j.val) * f i j else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [if_neg hij, if_pos hlt, if_neg (not_lt.mpr hlt.le), add_zero,
            Nat.dist_eq_sub_of_le hlt.le]
        · rw [if_neg hij, if_neg (not_lt.mpr hgt.le), if_pos hgt, zero_add,
            Nat.dist_comm, Nat.dist_eq_sub_of_le hgt.le]
    simp_rw [hpart, sum_add_distrib]
    have hflip :
        (∑ i : Fin n, ∑ j : Fin n, if j.val < i.val then w (i.val - j.val) * f i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then w (j.val - i.val) * f i j else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hsym j i]
    rw [hflip, two_mul]
  rw [split_ij]
  have hgroup :
      (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then w (j.val - i.val) * f i j else 0) =
      ∑ d ∈ Icc 1 (n - 1), w d *
        (∑ i ∈ range (n - d),
          if h1 : i < n then if h2 : i + d < n then f ⟨i, h1⟩ ⟨i + d, h2⟩ else 0 else 0) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then w (j.val - i.val) * f i j else 0)
        = ∑ i : Fin n, ∑ d ∈ Icc 1 (n - 1),
            if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0 := by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_filter]
          have hdite :
              (∑ d ∈ Icc 1 (n - 1), if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0) =
              ∑ d ∈ (Icc 1 (n - 1)).filter (fun d => i.val + d < n),
                if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0 := by
            symm
            refine sum_subset (filter_subset _ _) fun d hd hnd => ?_
            rw [mem_filter] at hnd
            exact dif_neg fun h => hnd ⟨hd, h⟩
          rw [hdite]
          refine sum_bij (fun j _ => j.val - i.val) ?_ ?_ ?_ ?_
          · intro j hj
            have hlt := (mem_filter.mp hj).2
            exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩
          · intro j hj k hk he
            have h1 := (mem_filter.mp hj).2
            have h2 := (mem_filter.mp hk).2
            exact Fin.ext (by omega)
          · intro d hd
            obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
            rw [mem_Icc] at hd1
            refine ⟨⟨i.val + d, hd2⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
          · intro j hj
            have hlt := (mem_filter.mp hj).2
            have hlt2 : i.val + (j.val - i.val) < n := by omega
            rw [dif_pos hlt2]
            have hfeq : (⟨i.val + (j.val - i.val), hlt2⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [hfeq]
      _ = ∑ d ∈ Icc 1 (n - 1), ∑ i : Fin n,
            if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0 := sum_comm
      _ = ∑ d ∈ Icc 1 (n - 1), w d *
            ∑ i ∈ range (n - d),
              if h1 : i < n then if h2 : i + d < n then f ⟨i, h1⟩ ⟨i + d, h2⟩ else 0 else 0 := by
          refine sum_congr rfl fun d hd => ?_
          rw [mul_sum]
          have hdite :
              (∑ i : Fin n, if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0) =
              ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.val + d < n),
                if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0 := by
            symm
            refine sum_subset (filter_subset _ _) fun i hi hni => ?_
            rw [mem_filter] at hni
            exact dif_neg fun h => hni ⟨hi, h⟩
          rw [hdite]
          refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
          · intro i hi
            have := (mem_filter.mp hi).2
            exact mem_range.mpr (by omega)
          · intro i _ k _ he; exact Fin.ext he
          · intro i hi
            rw [mem_range] at hi
            refine ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
          · intro i hi
            have hlt : i.val + d < n := (mem_filter.mp hi).2
            simp [i.isLt, hlt]
  rw [hgroup, mul_sum]
  refine sum_congr rfl fun d _ => by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/oeis-a374140.R1.H2.R1.H2.R1.H1.lean#L882-L909 (via LTS Wiki)
lemma abel_sum_zero_ends {m : ℕ} (hm : 1 ≤ m) (c P : ℕ → ℤ)
    (hP0 : P 0 = 0) (hPm : P m = 0) :
    (∑ d ∈ Icc 1 m, c d * (P d - P (d - 1))) =
      ∑ r ∈ Icc 1 (m - 1), (c r - c (r + 1)) * P r := by
  have hsplit : (∑ d ∈ Icc 1 m, c d * (P d - P (d - 1))) =
      (∑ d ∈ Icc 1 m, c d * P d) - ∑ d ∈ Icc 1 m, c d * P (d - 1) := by
    simp_rw [mul_sub, sum_sub_distrib]
  rw [hsplit]
  have h1 : (∑ d ∈ Icc 1 m, c d * P d) = ∑ r ∈ Icc 1 (m - 1), c r * P r := by
    have hm_eq : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hm_eq, sum_insert (by simp; omega), hPm, mul_zero, zero_add]
  have h2 : (∑ d ∈ Icc 1 m, c d * P (d - 1)) = ∑ r ∈ Icc 1 (m - 1), c (r + 1) * P r := by
    have hshift : (∑ d ∈ Icc 1 m, c d * P (d - 1)) =
        ∑ r ∈ Icc 0 (m - 1), c (r + 1) * P r := by
      refine sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [mem_Icc] at hd ⊢; omega
      · intro a ha b hb he; rw [mem_Icc] at ha hb; omega
      · intro r hr; rw [mem_Icc] at hr
        exact ⟨r + 1, mem_Icc.mpr (by omega), by omega⟩
      · intro d hd; rw [mem_Icc] at hd
        rw [Nat.sub_add_cancel hd.1]
    rw [hshift]
    have h0_eq : Icc 0 (m - 1) = insert 0 (Icc 1 (m - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h0_eq, sum_insert (by simp), hP0, mul_zero, zero_add]
  rw [h1, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/oeis-a374140.R1.H2.R1.H2.R1.H1.lean#L912-L918 (via LTS Wiki)
lemma sum_lin_id (n : ℕ) :
    2 * (∑ d ∈ range n, (d : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/oeis-a374140.R1.H2.R1.H2.R1.H1.lean#L920-L960 (via LTS Wiki)
lemma sum_toeplitz_id_total (n : ℕ) :
    3 * (∑ d ∈ Icc 1 (n - 1), ((d - 1 : ℕ) : ℤ) * (2 * ((n - d : ℕ) : ℤ))) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  cases n with
  | zero => simp
  | succ m =>
    have hrew :
        (∑ d ∈ Icc 1 m, ((d - 1 : ℕ) : ℤ) * (2 * ((m + 1 - d : ℕ) : ℤ))) =
        2 * ∑ k ∈ range m, (k : ℤ) * ((m - k : ℕ) : ℤ) := by
      rw [mul_sum]
      refine sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [mem_Icc] at hd; exact mem_range.mpr (by omega)
      · intro a ha b hb he; rw [mem_Icc] at ha hb; omega
      · intro k hk; rw [mem_range] at hk
        exact ⟨k + 1, mem_Icc.mpr (by omega), by omega⟩
      · intro d hd; rw [mem_Icc] at hd
        have heq : m + 1 - d = m - (d - 1) := by omega
        rw [heq]; ring
    rw [show m + 1 - 1 = m by omega, hrew]
    have hind : ∀ k : ℕ,
        6 * (∑ i ∈ range k, (i : ℤ) * ((k - i : ℕ) : ℤ)) =
          ((k : ℤ) + 1) * (k : ℤ) * ((k : ℤ) - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ r ih =>
        rw [sum_range_succ]
        have hlast : (r : ℤ) * ((r + 1 - r : ℕ) : ℤ) = (r : ℤ) := by simp
        have hstep : ∀ i ∈ range r,
            (i : ℤ) * ((r + 1 - i : ℕ) : ℤ) = (i : ℤ) * ((r - i : ℕ) : ℤ) + (i : ℤ) := by
          intro i hi
          rw [mem_range] at hi
          have hsub : ((r + 1 - i : ℕ) : ℤ) = ((r - i : ℕ) : ℤ) + 1 := by omega
          rw [hsub]; ring
        rw [sum_congr rfl hstep, sum_add_distrib, hlast]
        have hlin := sum_lin_id r
        push_cast at ih hlin ⊢
        linarith
    have hm := hind m
    push_cast at hm ⊢
    linarith

end

section

variable {n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/oeis-a374140.R1.H2.R1.H2.R1.H1.lean#L1000-L1398 (via LTS Wiki)
/-- The constant-weight specialization of grouping by distance. -/
theorem sum_weight (v : ℕ → ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, ((toep n v i j - 1 : ℕ) : ℤ)) =
      ∑ d ∈ Icc 1 (n - 1), ((v d - 1 : ℕ) : ℤ) * (2 * ((n - d : ℕ) : ℤ)) := by
  let Wnat (v : ℕ → ℕ) (i j : Fin n) : ℕ := toep n v i j - 1
  let W (v : ℕ → ℕ) (i j : Fin n) : ℤ := (Wnat v i j : ℤ)
  have hS_dist (v : ℕ → ℕ) :
      (∑ i : Fin n, ∑ j : Fin n, W v i j) =
      ∑ d ∈ Icc 1 (n - 1), ((v d - 1 : ℕ) : ℤ) * (2 * ((n - d : ℕ) : ℤ)) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, W v i j) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i = j then (0 : ℤ) else ((v (Nat.dist i.val j.val) - 1 : ℕ) : ℤ) * 1 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst h; simp [W, Wnat, toep]
      · simp [W, Wnat, toep, h]
    rw [h1, sum_toeplitz_by_dist (fun _ _ => (1 : ℤ)) (fun d => ((v d - 1 : ℕ) : ℤ)) (fun _ _ => rfl)]
    refine sum_congr rfl fun d hd => ?_
    congr 1; congr 1
    have hones :
        (∑ i ∈ range (n - d),
          if h1 : i < n then if h2 : i + d < n then (1 : ℤ) else 0 else 0) =
        ∑ _i ∈ range (n - d), (1 : ℤ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [dif_pos (by omega), dif_pos (by omega)]
    rw [hones]; simp
  exact hS_dist v

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/oeis-a374140.R1.H2.R1.H2.R1.H1.lean#L1000-L1398 (via LTS Wiki)
/-- The prefix and endpoint argument in the cubic proof, with a general
nonincreasing coefficient sequence in place of cubic coefficients. -/
theorem minimize_bands (hn : 2 ≤ n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
    (c : ℕ → ℤ) (fall : ∀ d, d ∈ Icc 1 (n - 1 - 1) → c (d+1) ≤ c d) :
    (∑ d ∈ Icc 1 (n-1), ((d-1 : ℕ) : ℤ) * c d) ≤
      ∑ d ∈ Icc 1 (n-1), ((t d-1 : ℕ) : ℤ) * c d := by
  let P (r : ℕ) : ℤ := ∑ d ∈ Icc 1 r, (((t d - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ))
  have hP0 : P 0 = 0 := by simp [P]
  have hP_nonneg (r : ℕ) (hr : r ≤ n - 1) : 0 ≤ P r := by
    dsimp [P]
    rw [sum_sub_distrib, sub_nonneg]
    exact prefix_compare_int t ht r hr (fun x => ((x - 1 : ℕ) : ℤ)) (fun x y hxy => by dsimp only; omega)
  have hP_top : P (n - 1) = 0 := by
    dsimp [P]
    rw [sum_sub_distrib, sub_eq_zero]
    have himg : (Icc 1 (n - 1)).image t = Icc 1 (n - 1) := by
      ext y
      simp only [mem_image, mem_Icc]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ht.mapsTo hx
      · intro hy; obtain ⟨x, hx, rfl⟩ := ht.surjOn hy; exact ⟨x, hx, rfl⟩
    let g : ℕ → ℤ := fun x => ((x - 1 : ℕ) : ℤ)
    change (∑ d ∈ Icc 1 (n - 1), g (t d)) = ∑ d ∈ Icc 1 (n - 1), g d
    rw [← sum_image (fun x hx y hy h => ht.injOn (mem_Icc.mp hx) (mem_Icc.mp hy) h), himg]
  have hP_step (d : ℕ) (hd : 1 ≤ d) :
      ((t d - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ) = P d - P (d - 1) := by
    dsimp [P]
    have heq : Icc 1 d = insert d (Icc 1 (d - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [heq, sum_insert (by simp; omega)]
    ring
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  have a := abel_sum_zero_ends (show 1 ≤ n-1 by omega) c P hP0 hP_top
  have b : 0 ≤ ∑ d ∈ Icc 1 (n-1), c d * (P d - P (d-1)) := by
    rw [a]
    refine sum_nonneg fun d hd => mul_nonneg (sub_nonneg.mpr (fall d hd)) ?_
    exact hP_nonneg d (by have := mem_Icc.mp hd;omega)
  refine b.trans_eq (sum_congr rfl fun d hd => ?_)
  rw [← hP_step d (mem_Icc.mp hd).1]
  ring

end

section

variable {n : ℕ}

theorem reflected_order (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) :
    Set.BijOn (fun i => n - t i) (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := ht.mapsTo hi
    exact ⟨by dsimp;omega,by dsimp;omega⟩
  · intro i hi j hj e
    have a := (ht.mapsTo hi).2
    have b := (ht.mapsTo hj).2
    dsimp at e
    exact ht.injOn hi hj (by omega)
  · intro j hj
    obtain ⟨a,b⟩ := hj
    obtain ⟨i,hi,e⟩ := ht.surjOn (show n-j ∈ Set.Icc 1 (n-1) from ⟨by omega,by omega⟩)
    exact ⟨i,hi,by dsimp;omega⟩

theorem upper_prefix (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) (r : ℕ) (hr : r ≤ n - 1) :
    2 * (∑ d ∈ Icc 1 r, ((t d - 1 : ℕ) : ℤ)) ≤
      2 * (r : ℤ) * ((n : ℤ) - 2) - r * ((r : ℤ)-1) := by
  have h := prefix_compare_int _ (reflected_order t ht) r hr
    (fun d => ((d - 1 : ℕ) : ℤ)) (fun x y hxy => by dsimp only;omega)
  have e : (∑ d ∈ Icc 1 r, ((d-1 : ℕ) : ℤ)) = ∑ d ∈ range r, (d : ℤ) := by
    refine sum_bij (fun d _ => d-1) ?_ ?_ ?_ ?_
    · intro i hi;rw [mem_Icc] at hi;rw [mem_range];omega
    · intro i hi j hj he;rw [mem_Icc] at hi hj;omega
    · intro j hj;rw [mem_range] at hj;exact ⟨j+1,mem_Icc.mpr (by omega),by omega⟩
    · intro i hi;rfl
  have a : (∑ d ∈ Icc 1 r, ((n-t d-1 : ℕ) : ℤ)) =
      ∑ d ∈ Icc 1 r, ((n : ℤ) - 2 - ((t d-1 : ℕ) : ℤ)) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨x,y⟩ := mem_Icc.mp hi
    obtain ⟨l,u⟩ := ht.mapsTo (show i ∈ Set.Icc 1 (n-1) from ⟨x,y.trans hr⟩)
    omega
  rw [e,a,sum_sub_distrib,sum_const,Nat.card_Icc,nsmul_eq_mul] at h
  rw [show r + 1 - 1 = r by omega] at h
  linarith only [h,sum_lin_id r]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/oeis-a374140.R1.H2.R1.H2.R1.H1.lean#L1000-L1398 (via LTS Wiki)
/-- Two complementary prefix lengths give a uniform 3/4 rather than 1. -/
theorem upper_row (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) (i : Fin n) :
    4 * (∑ j, (toep n t i j - 1)) ≤ 3 * n^2 := by
  let Wnat (v : ℕ → ℕ) (i j : Fin n) : ℕ := toep n v i j - 1
  have hrow_split (v : ℕ → ℕ) (g : ℕ → ℤ) (hg0 : g 0 = 0) (i : Fin n) :
      (∑ j : Fin n, g (Wnat v i j)) =
      (∑ d ∈ Icc 1 i.val, g (v d - 1)) + ∑ d ∈ Icc 1 (n - 1 - i.val), g (v d - 1) := by
    let w : ℕ → ℤ := fun d => if d = 0 then 0 else g (v d - 1)
    have strip (r : ℕ) : ∑ d ∈ Icc 1 r, w d = ∑ d ∈ Icc 1 r, g (v d - 1) :=
      sum_congr rfl fun d hd => if_neg (by have := (mem_Icc.mp hd).1; omega)
    rw [← strip, ← strip, ← row_split_int i w rfl]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp [w, Wnat, toep, hg0]
    · have hd : Nat.dist i.val j.val ≠ 0 := by
        intro he; unfold Nat.dist at he; exact h (Fin.ext (by omega))
      simp [w, Wnat, toep, h, hd]
  have x := upper_prefix t ht i.val (by omega)
  have y := upper_prefix t ht (n-1-i.val) (by omega)
  have e : 4 * (∑ j : Fin n, ((Wnat t i j : ℕ) : ℤ)) ≤ 3 * (n : ℤ)^2 := by
    rw [hrow_split t (fun a => (a : ℤ)) rfl i]
    rw [show ((n-1-i.val : ℕ) : ℤ) = (n : ℤ)-1-i.val by omega] at y
    linarith only [x,y,sq_nonneg ((i.val : ℤ) - ((n : ℤ)-1-i.val)),
      (show 1 ≤ (n : ℤ) by have := i.isLt;omega)]
  dsimp only [Wnat] at e
  exact_mod_cast e

end

section

variable {n : ℕ}

theorem total_order (hn : 2 ≤ n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) :
    (∑ i : Fin n, ∑ j : Fin n, (toep n id i j - 1)) ≤
    ∑ i : Fin n, ∑ j : Fin n, (toep n t i j - 1) := by
  have a := minimize_bands hn t ht (fun d => 2 * ((n-d : ℕ) : ℤ))
    (fun d _ => by omega)
  have h : (∑ i : Fin n, ∑ j : Fin n, ((toep n id i j - 1 : ℕ) : ℤ)) ≤
      ∑ i : Fin n, ∑ j : Fin n, ((toep n t i j - 1 : ℕ) : ℤ) := by
    rw [sum_weight id,sum_weight t]
    exact a
  exact_mod_cast h

theorem total_bound (hn : 2 ≤ n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) :
    n*n^2 ≤ 3 * (∑ i : Fin n, ∑ j : Fin n, (toep n t i j - 1)) + 3 * n^2 := by
  have h : (n : ℤ) * n^2 ≤
      3 * (∑ i : Fin n, ∑ j : Fin n, ((toep n id i j - 1 : ℕ) : ℤ)) + 3 * n^2 := by
    rw [sum_weight id]
    simp only [id_eq]
    linarith only [sum_toeplitz_id_total n,show 0 ≤ (n : ℤ) by omega]
  have e : n*n^2 ≤ 3 * (∑ i : Fin n, ∑ j : Fin n, (toep n id i j - 1)) + 3 * n^2 := by
    exact_mod_cast h
  exact e.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (total_order hn t ht)) _)

end

section

variable {n : ℕ}

theorem weight_ok (hn : 2 ≤ n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) :
    let A := fun (i j : Fin n) => toep n t i j - 1
    (∀ i j, A i j = A j i) ∧
      (∀ i, 4 * ∑ j, A i j ≤ 3 * n^2) ∧
      (n * n^2 ≤ 3 * (∑ i, ∑ j, A i j) + 3 * n^2) ∧
      (∀ i j, A i j ≤ n) ∧
      (∀ i j x y : Fin n, i.val + 1 = j.val → x.val + 1 = y.val → A i x = A j y) := by
  refine ⟨?_,upper_row t ht,total_bound hn t ht,?_,?_⟩
  · intro i j
    simp [toep,Nat.dist_comm i.val j.val,eq_comm]
  · intro i j
    by_cases e : i = j
    · simp [toep,e]
    · have h : Nat.dist i.val j.val ∈ Set.Icc 1 (n-1) := by
        unfold Nat.dist
        constructor <;> omega
      have u := (ht.mapsTo h).2
      simp only [toep,Matrix.of_apply,if_neg e]
      omega
  · intro i j x y a b
    have e : (i = x) ↔ (j = y) := by omega
    have d : Nat.dist i.val x.val = Nat.dist j.val y.val := by unfold Nat.dist;omega
    simp only [toep,Matrix.of_apply,e,d]

end

section

variable {n : ℕ}

/-- The leading term in a shorter diagonal offsets every adjacent difference.
The residual margin is 11/17 - 9/14 = 1/238 before counting both halves. -/
theorem band_margin (hn : 0 < n) (P : Fin n → Fin n → ℕ) (Z : ℕ)
    (floor : ∀ i j, 11 * Z ≤ 17 * P i j)
    (diff : ∀ i j k : Fin n, j.val + 1 = k.val →
      14*n*P i k ≤ 14*n*P i j + 9*Z)
    (d : ℕ) (hd : d < n) :
    let Q (a : ℕ) := ∑ i ∈ range (n - a),
      if h1 : i < n then if h2 : i+a < n then (P ⟨i,h1⟩ ⟨i+a,h2⟩ : ℤ) else 0 else 0
    (Z : ℤ) ≤ 238 * (Q d - Q (d+1)) := by
  let E (a i : ℕ) :=
    if h1 : i < n then if h2 : i+a < n then (P ⟨i,h1⟩ ⟨i+a,h2⟩ : ℤ) else 0 else 0
  let k := n - (d+1)
  have hk : n - d = k+1 := by dsimp only [k];omega
  have kn : k ≤ n := by omega
  have bound (i : ℕ) (hi : i ∈ range k) :
      14 * (n : ℤ) * E (d+1) i ≤ 14 * (n : ℤ) * E d i + 9 * Z := by
    have h := mem_range.mp hi
    unfold E
    simp only [dif_pos (show i < n by omega),dif_pos (show i + d < n by omega),
      dif_pos (show i + (d+1) < n by omega)]
    exact_mod_cast diff ⟨i,by omega⟩ ⟨i+d,by omega⟩ ⟨i+(d+1),by omega⟩ (by dsimp;omega)
  have last : 11 * (Z : ℤ) ≤ 17 * E d k := by
    unfold E
    rw [dif_pos (show k < n by omega),dif_pos (show k+d < n by omega)]
    exact_mod_cast floor ⟨k,by omega⟩ ⟨k+d,by omega⟩
  have a := sum_le_sum (s := range k) bound
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul] at a
  have nz : (0 : ℤ) < n := by exact_mod_cast hn
  have kZ := mul_le_mul_of_nonneg_right (show (k : ℤ) ≤ n by exact_mod_cast kn)
    (show (0 : ℤ) ≤ Z by positivity)
  change (Z : ℤ) ≤ 238 * ((∑ i ∈ range (n-d), E d i) - ∑ i ∈ range k, E (d+1) i)
  rw [hk,sum_range_succ]
  apply le_of_mul_le_mul_left _ nz
  linarith only [a,kZ,mul_le_mul_of_nonneg_left last nz.le]

end

section

variable {n : ℕ}

/-- A quantitative rearrangement bound. The unweighted excess in the matrix
sum is retained as a factor, allowing slots to be replaced one at a time. -/
theorem weighted_gap (hn : 2 ≤ n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
    (P : Fin n → Fin n → ℕ) (Z : ℕ)
    (sym : ∀ i j, P i j = P j i)
    (floor : ∀ i j, 11 * Z ≤ 17 * P i j)
    (diff : ∀ i j k : Fin n, j.val + 1 = k.val →
      14*n*P i k ≤ 14*n*P i j + 9*Z) :
    let S := fun (v : ℕ → ℕ) => ∑ i : Fin n, ∑ j, (toep n v i j - 1)
    let F := fun (v : ℕ → ℕ) => ∑ i : Fin n, ∑ j, (toep n v i j - 1) * P i j
    238 * F id + S t * Z ≤ 238 * F t + S id * Z := by
  let Q (d : ℕ) := ∑ i ∈ range (n - d),
    if h1 : i < n then if h2 : i+d < n then (P ⟨i,h1⟩ ⟨i+d,h2⟩ : ℤ) else 0 else 0
  let C (d : ℕ) := 238 * (2 * Q d) - (2 * ((n - d : ℕ) : ℤ)) * Z
  have fall (d : ℕ) (hd : d ∈ Icc 1 (n-1-1)) : C (d+1) ≤ C d := by
    obtain ⟨_,hs⟩ := mem_Icc.mp hd
    have b : (Z : ℤ) ≤ 238 * (Q d - Q (d+1)) :=
      band_margin (by omega) P Z floor diff d (by omega)
    unfold C
    rw [show ((n-(d+1) : ℕ) : ℤ) = ((n-d : ℕ) : ℤ)-1 by omega]
    linarith
  have a := minimize_bands hn t ht C fall
  let F (v : ℕ → ℕ) := ∑ i : Fin n, ∑ j, (toep n v i j-1) * P i j
  let S (v : ℕ → ℕ) := ∑ i : Fin n, ∑ j, (toep n v i j-1)
  have toC (v : ℕ → ℕ) :
      (∑ d ∈ Icc 1 (n-1), ((v d - 1 : ℕ) : ℤ) * C d) =
        238 * (F v : ℤ) - (S v : ℤ) * Z := by
    have g : (F v : ℤ) = ∑ d ∈ Icc 1 (n-1), ((v d - 1 : ℕ) : ℤ) * (2 * Q d) := by
      unfold F
      push_cast
      have e := sum_toeplitz_by_dist (fun i j => (P i j : ℤ)) (fun d => ((v d-1 : ℕ) : ℤ))
        (fun i j => congrArg Nat.cast (sym i j))
      refine Eq.trans ?_ e
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [toep,h]
    rw [g]
    unfold S
    push_cast
    rw [sum_weight v,mul_sum,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold C
    ring
  have aa : (∑ d ∈ Icc 1 (n-1), ((id d - 1 : ℕ) : ℤ) * C d) ≤
      ∑ d ∈ Icc 1 (n-1), ((t d - 1 : ℕ) : ℤ) * C d := a
  rw [toC id,toC t] at aa
  have bb : 238 * (F id : ℤ) + (S t : ℤ) * Z ≤ 238 * (F t : ℤ) + (S id : ℤ) * Z := by
    linarith only [aa]
  change 238 * F id + S t * Z ≤ 238 * F t + S id * Z
  exact_mod_cast bb

end

section

variable {n : ℕ}
  (Z : List (Fin n → Fin n → ℕ) → Finset (Fin n) → Finset (Fin n) → ℕ)
  (nil : ∀ X Y, Z [] X Y = 1)
  (cons : ∀ A L X Y, Z (A :: L) X Y =
    ∑ i ∈ X, ∑ j ∈ Y, A i j * Z L (X.erase i) (Y.erase j))

include nil cons in
theorem one_step_gap (hn : 2 ≤ n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
    (L : List (Fin n → Fin n → ℕ))
    (good : ∀ A ∈ L,
      (∀ i j, A i j = A j i) ∧
      (∀ i, 4 * ∑ j, A i j ≤ 3 * n^2) ∧
      (n * n^2 ≤ 3 * (∑ i, ∑ j, A i j) + 3 * n^2) ∧
      (∀ i j, A i j ≤ n) ∧
      (∀ i j x y : Fin n, i.val + 1 = j.val → x.val + 1 = y.val → A i x = A j y))
    (short : 69 * L.length ≤ 4 * n + 6) :
    let S := fun (v : ℕ → ℕ) => ∑ i : Fin n, ∑ j, (toep n v i j - 1)
    let W := fun (v : ℕ → ℕ) (i j : Fin n) => toep n v i j - 1
    238 * Z (W id :: L) univ univ + (S t - S id) * Z L univ univ ≤
      238 * Z (W t :: L) univ univ := by
  let P (i j : Fin n) := Z L (univ.erase i) (univ.erase j)
  have sym (i j : Fin n) : P i j = P j i :=
    mirror Z nil cons L (fun A a => (good A a).1) _ _
  have diff (i j k : Fin n) (a : j.val + 1 = k.val) :
      14*n*P i k ≤ 14*n*P i j + 9*Z L univ univ := by
    rw [sym i k,sym i j]
    have g := hole_shift Z nil cons L.length L le_rfl good short 1 univ (univ.erase i)
      (by simp) (by rw [one_more _ (mem_univ i)];simp)
      (mem_univ k) (mem_univ j) (.inr a)
    exact g
  have h := weighted_gap hn t ht P (Z L univ univ) sym (two_loss Z nil cons L good short) diff
  dsimp only at h ⊢
  rw [cons,cons,Nat.sub_mul]
  have low := Nat.mul_le_mul_right (Z L univ univ) (total_order hn t ht)
  dsimp only [P] at h
  omega

end

section

variable {n : ℕ}

theorem increasing_mixture (G : ℕ → ℕ → ℕ) (δ : ℕ)
    (step : ∀ a b, 69 * (a+b) ≤ 4*n+6 →
      238 * G a (b+1) + δ * G a b ≤ 238 * G (a+1) b)
    (a b : ℕ) (short : 69 * (a+b-1) ≤ 4*n+6) :
    238 * G 0 (a+b) + a * δ * G 0 (a+b-1) ≤ 238 * G a b := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    have h := step a b (by omega)
    have i := ih (b+1) (by omega)
    have g := ih b (by omega)
    have lo : G 0 (a+b) ≤ G a b := by omega
    rw [show a+1+b = a+(b+1) by omega,show a+(b+1)-1 = a+b by omega]
    rw [show a+(b+1)-1 = a+b by omega] at i
    linarith only [i,h,Nat.mul_le_mul_left δ lo]

end

section

variable {n : ℕ}
  (Z : List (Fin n → Fin n → ℕ) → Finset (Fin n) → Finset (Fin n) → ℕ)
  (nil : ∀ X Y, Z [] X Y = 1)
  (cons : ∀ A L X Y, Z (A :: L) X Y =
    ∑ i ∈ X, ∑ j ∈ Y, A i j * Z L (X.erase i) (Y.erase j))

include nil cons in
theorem rook_window (hn : 2 ≤ n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) (m : ℕ)
    (short : 69 * (m-1) ≤ 4 * n + 6) :
    let S := fun (v : ℕ → ℕ) => ∑ i : Fin n, ∑ j, (toep n v i j - 1)
    let W := fun (v : ℕ → ℕ) (i j : Fin n) => toep n v i j - 1
    238 * Z (List.replicate m (W id)) univ univ +
        m * (S t - S id) * Z (List.replicate (m-1) (W id)) univ univ ≤
      238 * Z (List.replicate m (W t)) univ univ := by
  let W (v : ℕ → ℕ) (i j : Fin n) := toep n v i j - 1
  let S (v : ℕ → ℕ) := ∑ i : Fin n, ∑ j, W v i j
  let G (a b : ℕ) := Z (List.replicate a (W t) ++ List.replicate b (W id)) univ univ
  have step (a b : ℕ) (small : 69 * (a+b) ≤ 4*n+6) :
      238 * G a (b+1) + (S t - S id) * G a b ≤ 238 * G (a+1) b := by
    unfold G
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,slot_symm Z cons List.perm_middle]
    refine one_step_gap Z nil cons hn t ht _ ?_ ?_
    · intro A mem
      rcases List.mem_append.mp mem with h|h
      · rw [List.eq_of_mem_replicate h]
        exact weight_ok hn t ht
      · rw [List.eq_of_mem_replicate h]
        exact weight_ok hn id (Set.bijOn_id _)
    · simpa using small
  have r := increasing_mixture G (S t - S id) step m 0 (by simpa using short)
  simpa only [G,List.replicate_zero,List.nil_append,List.append_nil,Nat.add_zero] using r

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Fix the values of a permutation only on S. All unused preimages of a
new column give equal weighted sums by swapping two unused rows. -/
theorem unused_rows (S : Finset V) {i : V} (hi : i ∉ S) (j : V)
    (f : Equiv.Perm V → ℕ)
    (fixed : ∀ σ τ : Equiv.Perm V, (∀ x ∈ S, σ x = τ x) → f σ = f τ) :
    (∑ σ : Equiv.Perm V, if σ.symm j ∉ S then f σ else 0) =
      Sᶜ.card * ∑ σ : Equiv.Perm V, if σ i = j then f σ else 0 := by
  have each (σ : Equiv.Perm V) :
      (if σ.symm j ∉ S then f σ else 0) = ∑ u ∈ Sᶜ, if σ u = j then f σ else 0 := by
    by_cases a : σ.symm j ∈ S
    · rw [if_neg (not_not.mpr a)]
      symm
      refine sum_eq_zero fun u hu => if_neg ?_
      intro e
      have t : u = σ.symm j := σ.eq_symm_apply.mpr e
      exact (mem_compl.mp hu) (t.symm ▸ a)
    · rw [sum_eq_single_of_mem (σ.symm j) (mem_compl.mpr a)]
      · simp [a]
      · intro u _ neq
        exact if_neg (fun e => neq (σ.eq_symm_apply.mpr e))
  have unif (u : V) (hu : u ∈ Sᶜ) :
      (∑ σ : Equiv.Perm V, if σ u = j then f σ else 0) =
        ∑ σ : Equiv.Perm V, if σ i = j then f σ else 0 := by
    let e : Equiv.Perm (Equiv.Perm V) :=
      { toFun := fun σ => (Equiv.swap i u).trans σ
        invFun := fun σ => (Equiv.swap i u).trans σ
        left_inv := fun σ => by ext x;simp
        right_inv := fun σ => by ext x;simp }
    rw [← Equiv.sum_comp e (fun σ => if σ i = j then f σ else 0)]
    refine sum_congr rfl fun σ _ => ?_
    have a : e σ i = σ u := by change σ (Equiv.swap i u i) = σ u;rw [Equiv.swap_apply_left]
    have b : f (e σ) = f σ := by
      apply fixed
      intro x hx
      have xi : x ≠ i := by rintro rfl;exact hi hx
      have xu : x ≠ u := by rintro rfl;exact (mem_compl.mp hu) hx
      change σ (Equiv.swap i u x) = σ x
      rw [Equiv.swap_apply_of_ne_of_ne xi xu]
    rw [a,b]
  simp_rw [each]
  rw [sum_comm]
  exact (sum_congr rfl unif).trans (by rw [sum_const,smul_eq_mul])

end

section

variable {V : Type} [DecidableEq V]

theorem mark_subset (X : Finset V) (k : ℕ) (g : Finset V → ℕ) :
    (∑ i ∈ X, ∑ S ∈ powersetCard k (X.erase i), g (insert i S)) =
      (k+1) * ∑ S ∈ powersetCard (k+1) X, g S := by
  have sub {i : V} {S : Finset V} (h : S ∈ powersetCard k (X.erase i)) : i ∉ S :=
    fun hi => notMem_erase i X ((mem_powersetCard.mp h).1 hi)
  have e (i : V) (hi : i ∈ X) :
      (∑ S ∈ powersetCard k (X.erase i), g (insert i S)) =
        ∑ S ∈ powersetCard (k+1) X, if i ∈ S then g S else 0 := by
    rw [← sum_filter]
    refine sum_bij (fun S _ => insert i S) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S h
      obtain ⟨a,b⟩ := mem_powersetCard.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (a.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem (sub h),b]⟩,mem_insert_self _ _⟩
    · intro S hs T ht eq
      have a := congrArg (fun U : Finset V => U.erase i) eq
      simpa only [erase_insert (sub hs),erase_insert (sub ht)] using a
    · intro T h
      obtain ⟨ht,it⟩ := mem_filter.mp h
      obtain ⟨inc,ct⟩ := mem_powersetCard.mp ht
      exact ⟨T.erase i,mem_powersetCard.mpr ⟨erase_subset_erase i inc,
        by rw [card_erase_of_mem it,ct,Nat.add_sub_cancel]⟩,insert_erase it⟩
  rw [sum_congr rfl e,sum_comm,mul_sum]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨inc,cs⟩ := mem_powersetCard.mp hs
  have a : X.filter (fun i => i ∈ S) = S := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨inc h,h⟩⟩
  rw [← sum_filter,a,sum_const,smul_eq_mul,cs]

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem grow_selected (W : V → V → ℕ) (S Y : Finset V) {i : V} (hi : i ∉ S) :
    let Q (T Y' : Finset V) := ∑ σ : Equiv.Perm V,
      if ∀ x ∈ T, σ x ∈ Y' then ∏ x ∈ T, W x (σ x) else 0
    (∑ j ∈ Y, W i j * Q S (Y.erase j)) = Sᶜ.card * Q (insert i S) Y := by
  let f (σ : Equiv.Perm V) :=
    if ∀ x ∈ S, σ x ∈ Y then ∏ x ∈ S, W x (σ x) else 0
  have fixed (σ τ : Equiv.Perm V) (a : ∀ x ∈ S, σ x = τ x) : f σ = f τ := by
    have h : (∀ x ∈ S, σ x ∈ Y) ↔ ∀ x ∈ S, τ x ∈ Y := by
      constructor <;> intro g x hx
      · rw [← a x hx];exact g x hx
      · rw [a x hx];exact g x hx
    unfold f
    rw [if_congr h (prod_congr rfl fun x hx => congrArg (W x) (a x hx)) rfl]
  have one (j : V) :
      (∑ σ : Equiv.Perm V, if ∀ x ∈ S, σ x ∈ Y.erase j then ∏ x ∈ S, W x (σ x) else 0) =
        Sᶜ.card * ∑ σ : Equiv.Perm V, if σ i = j then f σ else 0 := by
    rw [← unused_rows S hi j f fixed]
    refine sum_congr rfl fun σ _ => ?_
    have h : (∀ x ∈ S, σ x ∈ Y.erase j) ↔ σ.symm j ∉ S ∧ (∀ x ∈ S, σ x ∈ Y) := by
      constructor
      · intro a
        exact ⟨fun h => (mem_erase.mp (a _ h)).1 (σ.apply_symm_apply _),
          fun x hx => (mem_erase.mp (a x hx)).2⟩
      · rintro ⟨a,b⟩ x hx
        refine mem_erase.mpr ⟨?_,b x hx⟩
        intro e
        have t : x = σ.symm j := σ.eq_symm_apply.mpr e
        exact a (t ▸ hx)
    unfold f
    rw [if_congr h rfl rfl,ite_and]
  have a (σ : Equiv.Perm V) :
      (∑ j ∈ Y, W i j * (if σ i = j then f σ else 0)) =
        if ∀ x ∈ insert i S, σ x ∈ Y then ∏ x ∈ insert i S, W x (σ x) else 0 := by
    have e : (∀ x ∈ insert i S, σ x ∈ Y) ↔ σ i ∈ Y ∧ ∀ x ∈ S, σ x ∈ Y := by
      simp only [mem_insert,forall_eq_or_imp]
    rw [if_congr e rfl rfl,prod_insert hi]
    by_cases k : σ i ∈ Y
    · rw [sum_eq_single_of_mem (σ i) k]
      · simp [k,f,mul_ite]
      · intro j _ neq;rw [if_neg (Ne.symm neq),mul_zero]
    · rw [if_neg (fun h => k h.1)]
      refine sum_eq_zero fun j hj => ?_
      rw [if_neg (show σ i ≠ j by rintro rfl;exact k hj),mul_zero]
  dsimp only
  simp_rw [one,Nat.mul_left_comm (W i _) Sᶜ.card]
  rw [← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => a σ

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem selected_recur (W : V → V → ℕ) (k : ℕ) (X Y : Finset V) :
    let Q (T Y' : Finset V) := ∑ σ : Equiv.Perm V,
      if ∀ x ∈ T, σ x ∈ Y' then ∏ x ∈ T, W x (σ x) else 0
    let P (r : ℕ) (A B : Finset V) := ∑ S ∈ powersetCard r A, Q S B
    (∑ i ∈ X, ∑ j ∈ Y, W i j * P k (X.erase i) (Y.erase j)) =
      (Fintype.card V - k) * ((k+1) * P (k+1) X Y) := by
  let Q (T Y' : Finset V) := ∑ σ : Equiv.Perm V,
    if ∀ x ∈ T, σ x ∈ Y' then ∏ x ∈ T, W x (σ x) else 0
  have row (i : V) :
      (∑ j ∈ Y, W i j * ∑ S ∈ powersetCard k (X.erase i), Q S (Y.erase j)) =
      (Fintype.card V - k) * ∑ S ∈ powersetCard k (X.erase i), Q (insert i S) Y := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S h => ?_
    obtain ⟨sub,card⟩ := mem_powersetCard.mp h
    have a : i ∉ S := fun e => notMem_erase i X (sub e)
    rw [← card,← card_compl]
    exact grow_selected W S Y a
  change (∑ i ∈ X, ∑ j ∈ Y, W i j * ∑ S ∈ powersetCard k (X.erase i), Q S (Y.erase j)) =
    (Fintype.card V-k) * ((k+1) * ∑ T ∈ powersetCard (k+1) X, Q T Y)
  simp_rw [row]
  rw [← mul_sum,mark_subset X k (fun T => Q T Y)]

end

section

variable {V : Type} [Fintype V] [DecidableEq V]
  (Z : List (V → V → ℕ) → Finset V → Finset V → ℕ)
  (nil : ∀ X Y, Z [] X Y = 1)
  (cons : ∀ A L X Y, Z (A :: L) X Y =
    ∑ i ∈ X, ∑ j ∈ Y, A i j * Z L (X.erase i) (Y.erase j))

include nil cons in
theorem completions (W : V → V → ℕ) {k : ℕ} (hk : k ≤ Fintype.card V) (X Y : Finset V) :
    let Q (T Y' : Finset V) := ∑ σ : Equiv.Perm V,
      if ∀ x ∈ T, σ x ∈ Y' then ∏ x ∈ T, W x (σ x) else 0
    let P (r : ℕ) (A B : Finset V) := ∑ S ∈ powersetCard r A, Q S B
    k.factorial * P k X Y = (Fintype.card V - k).factorial * Z (List.replicate k W) X Y := by
  let Q (T Y' : Finset V) := ∑ σ : Equiv.Perm V,
    if ∀ x ∈ T, σ x ∈ Y' then ∏ x ∈ T, W x (σ x) else 0
  let P (r : ℕ) (A B : Finset V) := ∑ S ∈ powersetCard r A, Q S B
  change k.factorial * P k X Y = _
  induction k generalizing X Y with
  | zero =>
    simp [P,Q,nil,Fintype.card_perm]
  | succ k ih =>
    let n := Fintype.card V
    have step : (∑ i ∈ X, ∑ j ∈ Y, W i j * P k (X.erase i) (Y.erase j)) =
        (n-k) * ((k+1) * P (k+1) X Y) := selected_recur W k X Y
    have a (i j : V) : k.factorial * (W i j * P k (X.erase i) (Y.erase j)) =
        (n-k).factorial * (W i j * Z (List.replicate k W) (X.erase i) (Y.erase j)) := by
      rw [Nat.mul_left_comm,ih (by omega),Nat.mul_left_comm (n-k).factorial]
    have b : k.factorial * ((n-k) * ((k+1) * P (k+1) X Y)) =
        (n-k).factorial * Z (List.replicate (k+1) W) X Y := by
      rw [← step,List.replicate_succ,cons]
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => a i j
    have pos : 0 < n-k := by unfold n;omega
    have shift : (n-k).factorial = (n-k) * (n-(k+1)).factorial := by
      have eq := Nat.factorial_succ (n-(k+1))
      rw [show n-(k+1)+1 = n-k by omega] at eq
      exact eq
    rw [shift] at b
    change (k+1).factorial * _ = (n-(k+1)).factorial * _
    rw [Nat.factorial_succ]
    apply Nat.eq_of_mul_eq_mul_left pos
    exact (by ac_rfl : (n-k) * ((k+1)*k.factorial * P (k+1) X Y) =
      k.factorial * ((n-k) * ((k+1)*P (k+1) X Y))).trans (b.trans (Nat.mul_assoc _ _ _))

include nil cons in
theorem perm_rooks (W : V → V → ℕ) {k : ℕ} (hk : k ≤ Fintype.card V) :
    k.factorial * (∑ σ : Equiv.Perm V, ∑ S ∈ powersetCard k univ, ∏ i ∈ S, W i (σ i)) =
      (Fintype.card V-k).factorial * Z (List.replicate k W) univ univ := by
  rw [sum_comm]
  simpa using completions Z nil cons W hk univ univ

end

section

theorem cancel_coefficients {n k D A B C X Y Z : ℕ} (lt : k < n)
    (a : (k+1).factorial * A = (n-(k+1)).factorial * X)
    (b : (k+1).factorial * B = (n-(k+1)).factorial * Y)
    (c : k.factorial * C = (n-k).factorial * Z)
    (g : 238 * X + (k+1)*D*Z ≤ 238 * Y) :
    238 * (n-k) * A + D*C ≤ 238 * (n-k) * B := by
  have shift : (n-k).factorial = (n-k) * (n-(k+1)).factorial := by
    have eq := Nat.factorial_succ (n-(k+1))
    rw [show n-(k+1)+1 = n-k by omega] at eq
    exact eq
  have u := Nat.mul_le_mul_left (n-k).factorial g
  have x := congrArg (fun r => 238 * (n-k) * r) a
  have y := congrArg (fun r => 238 * (n-k) * r) b
  have z := congrArg (fun r => (k+1) * D * r) c
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (k+1))
  rw [Nat.factorial_succ] at x y ⊢
  rw [shift] at u z
  linarith only [x,y,z,u]

variable {n : ℕ}

/-- A quantitative sparse theorem in the original permutation normalization. -/
theorem sparse_gap (hn : 2 ≤ n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
    (k : ℕ) (lt : k < n) (short : 69*k ≤ 4*n+6) :
    let S (v : ℕ → ℕ) := ∑ i : Fin n, ∑ j, (toep n v i j - 1)
    let M (v : ℕ → ℕ) (r : ℕ) :=
      ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ powersetCard r univ, ∏ i ∈ s, (toep n v i (σ i) - 1)
    238 * (n-k) * M id (k+1) + (S t - S id)*M id k ≤ 238 * (n-k) * M t (k+1) := by
  obtain ⟨Z,nil,cons⟩ := exists_rooks (Fin n)
  let W (v : ℕ → ℕ) (i j : Fin n) := toep n v i j - 1
  have e (v : ℕ → ℕ) (m : ℕ) (h : m ≤ n) := perm_rooks Z nil cons (W v)
    (show m ≤ Fintype.card (Fin n) by simpa using h)
  simp only [Fintype.card_fin] at e
  have g := rook_window Z nil cons hn t ht (k+1) (by simpa using short)
  dsimp only at g
  simp only [Nat.add_sub_cancel] at g
  exact cancel_coefficients lt (e id (k+1) lt) (e t (k+1) lt) (e id k lt.le) g

end

section

variable {n : ℕ}

theorem exact_layers (v : ℕ → ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ σ : Equiv.Perm (Fin n), ∑ s ∈ (univ : Finset (Fin n)).powerset.filter
        (fun s => p s.card), ∏ i ∈ s, (toep n v i (σ i) - 1)) =
      ∑ m ∈ (range (n+1)).filter p,
        ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ powersetCard m univ, ∏ i ∈ s, (toep n v i (σ i) - 1) := by
  rw [sum_comm (s := (range (n+1)).filter p)]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_filter,sum_powerset,card_univ,Fintype.card_fin,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases a : p m
  · rw [if_pos a]
    refine sum_congr rfl fun s hs => if_pos ?_
    rw [(mem_powersetCard.mp hs).2]
    exact a
  · rw [if_neg a]
    refine sum_eq_zero fun s hs => if_neg ?_
    rw [(mem_powersetCard.mp hs).2]
    exact a

theorem sparse_window (hn : 305 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) :
    let K := (4*n+6)/69 + 1
    let M (v : ℕ → ℕ) :=
      ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ (univ : Finset (Fin n)).powerset.filter
        (fun s => 3 < s.card ∧ s.card ≤ K), ∏ i ∈ s, (toep n v i (σ i) - 1)
    M id ≤ M t := by
  dsimp only
  rw [exact_layers id (fun m => 3 < m ∧ m ≤ (4*n+6)/69 + 1),
    exact_layers t (fun m => 3 < m ∧ m ≤ (4*n+6)/69 + 1)]
  refine sum_le_sum fun m hm => ?_
  cases m with
  | zero => simp at hm
  | succ k =>
    simp only [mem_filter,mem_range] at hm
    have e := sparse_gap (by omega) t ht k (by omega) (by omega)
    dsimp only at e
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 238 * (n-k) from Nat.mul_pos (by decide) (by omega))
    exact le_trans (Nat.le_add_right _ _) e

end

section

variable {V : Type}  

theorem split_degree (S : Finset V) (f : Finset V → ℤ) :
    (∑ U ∈ S.powerset, f U) = f ∅ + (∑ i ∈ S, f {i}) +
        ∑ U ∈ S.powerset.filter (fun U => 1 < U.card), f U := by
  have a : (∑ U ∈ S.powerset.filter (fun U => U.card = 0), f U) = f ∅ := by
    rw [← powersetCard_eq_filter,powersetCard_zero,sum_singleton]
  have b : (∑ U ∈ S.powerset.filter (fun U => U.card = 1), f U) = ∑ i ∈ S, f {i} := by
    rw [← powersetCard_eq_filter,powersetCard_one,sum_map]
    rfl
  rw [← a,← b,sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  split_ifs <;> omega

variable [DecidableEq V]

/-- The first variation and the signed remainder are disjoint sums. -/
theorem product_parts (S : Finset V) (f g : V → ℤ) :
    (∏ i ∈ S, (g i + f i)) =
      (∏ i ∈ S, f i) + (∑ i ∈ S, g i * ∏ j ∈ S.erase i, f j) +
      ∑ U ∈ S.powerset.filter (fun U => 1 < U.card),
        (∏ i ∈ U, g i) * (∏ j ∈ S \ U, f j) := by
  rw [prod_add,split_degree]
  simp only [prod_empty,sdiff_empty,one_mul,prod_singleton,sdiff_singleton_eq_erase]

end

section

variable {n : ℕ}

theorem displacement (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) :
    (∑ d ∈ Icc 1 (n-1), ((t d : ℤ)-d)^2) =
      ∑ d ∈ Icc 1 (n-1), 2 * ((n : ℤ)-d) * ((t d : ℤ)-d) := by
  let g (d : ℕ) : ℤ := (d : ℤ)^2 - 2*(n : ℤ)*d
  have e : (∑ d ∈ Icc 1 (n-1), g (t d)) = ∑ d ∈ Icc 1 (n-1), g d := by
    refine sum_bij (fun d _ => t d) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun i hi => mem_Icc.mpr (ht.mapsTo (mem_Icc.mp hi))
    · exact fun i hi j hj a => ht.injOn (mem_Icc.mp hi) (mem_Icc.mp hj) a
    · intro j hj
      obtain ⟨i,hi,h⟩ := ht.surjOn (mem_Icc.mp hj)
      exact ⟨i,mem_Icc.mpr hi,h⟩
  apply sub_eq_zero.mp
  have h := sub_eq_zero.mpr e
  rw [← sum_sub_distrib] at h ⊢
  refine Eq.trans ?_ h
  refine sum_congr rfl fun d _ => ?_
  unfold g
  ring

/-- A lower bound for the first variation in terms of squared displacement.
Only a slope bound at the identity is required. -/
theorem tangent_bound (hn : 2 ≤ n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
    (T : ℤ) (B : ℕ → ℤ)
    (slopes : ∀ d, 1 ≤ d → d+1 < n → T + (n : ℤ)^2 * B (d+1) ≤ (n : ℤ)^2 * B d) :
    (∑ d ∈ Icc 1 (n-1), ((t d : ℤ)-d)^2) * T ≤
      2 * (n : ℤ)^2 * (∑ d ∈ Icc 1 (n-1), ((t d : ℤ)-d) * B d) := by
  let C (d : ℕ) : ℤ := (n : ℤ)^2 * B d - ((n : ℤ)-d) * T
  have a := minimize_bands hn t ht C (by
    intro d hd
    obtain ⟨x,y⟩ := mem_Icc.mp hd
    unfold C
    push_cast
    linarith only [slopes d x (by omega)])
  have b := sub_nonneg.mpr a
  rw [← sum_sub_distrib] at b
  rw [displacement t ht,sum_mul,mul_sum]
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  refine (mul_nonneg (show (0 : ℤ) ≤ 2 by decide) b).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := (mem_Icc.mp hd).1
  have k := (ht.mapsTo (mem_Icc.mp hd)).1
  rw [Nat.cast_sub h,Nat.cast_sub k]
  unfold C
  push_cast
  ring

end

section

variable {n : ℕ}

theorem first_bands (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
    (U : Finset (Finset (Fin n))) :
    let A (i j : Fin n) : ℤ := ((toep n id i j - 1 : ℕ) : ℤ)
    let V (i j : Fin n) : ℤ := ((toep n t i j - 1 : ℕ) : ℤ)
    let D (i j : Fin n) := V i j - A i j
    let B (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∑ i ∈ s,
      if Nat.dist i.val (σ i).val = d then ∏ j ∈ s.erase i, A j (σ j) else 0
    (∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∑ i ∈ s, D i (σ i) * ∏ j ∈ s.erase i, A j (σ j)) =
      ∑ d ∈ Icc 1 (n-1), ((t d : ℤ) - d) * B d := by
  let A (i j : Fin n) : ℤ := ((toep n id i j - 1 : ℕ) : ℤ)
  let V (i j : Fin n) : ℤ := ((toep n t i j - 1 : ℕ) : ℤ)
  let D (i j : Fin n) := V i j - A i j
  dsimp only
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : i = σ i
  · have d : Nat.dist i.val (σ i).val = 0 := by rw [← a];simp
    have e : D i (σ i) = 0 := by rw [← a];simp [D,V,A,toep]
    change D i (σ i) * _ = _
    rw [e,zero_mul]
    symm
    refine sum_eq_zero fun r hr => ?_
    have u := (mem_Icc.mp hr).1
    rw [if_neg (show Nat.dist i.val (σ i).val ≠ r by omega),mul_zero]
  · let r := Nat.dist i.val (σ i).val
    have hr : r ∈ Icc 1 (n-1) := by
      rw [mem_Icc]
      dsimp only [r,Nat.dist]
      constructor <;> omega
    have e : D i (σ i) = (t r : ℤ) - r := by
      have hr1 := (mem_Icc.mp hr).1
      have htr := (ht.mapsTo (mem_Icc.mp hr)).1
      simp only [D,V,A,toep,Matrix.of_apply,if_neg a,id_eq]
      dsimp only [r] at *
      omega
    change D i (σ i) * _ = _
    rw [sum_eq_single_of_mem r hr]
    · rw [if_pos rfl,e]
    · intro d _ ne
      rw [if_neg (Ne.symm ne),mul_zero]

theorem expand_tail (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
    (U : Finset (Finset (Fin n))) :
    let A (i j : Fin n) : ℤ := ((toep n id i j - 1 : ℕ) : ℤ)
    let V (i j : Fin n) : ℤ := ((toep n t i j - 1 : ℕ) : ℤ)
    let D (i j : Fin n) := V i j - A i j
    let T := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∏ i ∈ s, A i (σ i)
    let B (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∑ i ∈ s,
      if Nat.dist i.val (σ i).val = d then ∏ j ∈ s.erase i, A j (σ j) else 0
    let L := ∑ d ∈ Icc 1 (n-1), ((t d : ℤ) - d) * B d
    let R := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U,
      ∑ c ∈ s.powerset.filter (fun c => 1 < c.card),
        (∏ i ∈ c, D i (σ i)) * ∏ j ∈ s \ c, A j (σ j)
    (∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∏ i ∈ s, V i (σ i)) = T + L + R := by
  let A (i j : Fin n) : ℤ := ((toep n id i j - 1 : ℕ) : ℤ)
  let V (i j : Fin n) : ℤ := ((toep n t i j - 1 : ℕ) : ℤ)
  let D (i j : Fin n) := V i j - A i j
  have a (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
      (∏ i ∈ s, V i (σ i)) = (∏ i ∈ s, A i (σ i)) +
        (∑ i ∈ s, D i (σ i) * ∏ j ∈ s.erase i, A j (σ j)) +
        ∑ c ∈ s.powerset.filter (fun c => 1 < c.card),
          (∏ i ∈ c, D i (σ i)) * ∏ j ∈ s \ c, A j (σ j) := by
    simpa only [D,sub_add_cancel] using product_parts s (fun i => A i (σ i)) (fun i => D i (σ i))
  have r := first_bands t ht U
  dsimp only at r ⊢
  rw [← r]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun s _ => a σ s

end

section

variable {n : ℕ}

theorem cut_order (hn : 305 < n) (v : ℕ → ℕ) :
    let K := (4*n+6)/69 + 1
    let Q (p : Finset (Fin n) → Prop) [DecidablePred p] :=
      ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ (univ : Finset (Fin n)).powerset.filter p,
        ∏ i ∈ s, (toep n v i (σ i) - 1)
    Q (fun s => 3 < s.card) =
      Q (fun s => 3 < s.card ∧ s.card ≤ K) + Q (fun s => K < s.card) := by
  dsimp only
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> omega

end

/-- Identity profile. This contains no competitor t. B is the aggregate cost
of marking one entry on a band, with the other factors unchanged. -/
def H1 : Prop := ∀ n : ℕ, 305 < n →
    let K := (4*n+6)/69 + 1
    let U := (univ : Finset (Fin n)).powerset.filter (fun s => K < s.card)
    let A (i j : Fin n) : ℤ := ((toep n id i j - 1 : ℕ) : ℤ)
    let T := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∏ i ∈ s, A i (σ i)
    let B (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∑ i ∈ s,
      if Nat.dist i.val (σ i).val = d then ∏ j ∈ s.erase i, A j (σ j) else 0
    ∀ d, 1 ≤ d → d+1 < n → T + (n : ℤ)^2 * B (d+1) ≤ (n : ℤ)^2 * B d

/-- Nonlinear stability. R contains only products with at least two changed
entries. Its allowed loss is scaled by the squared displacement E. -/
def H2 : Prop := ∀ n : ℕ, 305 < n → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) →
    let K := (4*n+6)/69 + 1
    let U := (univ : Finset (Fin n)).powerset.filter (fun s => K < s.card)
    let A (i j : Fin n) : ℤ := ((toep n id i j - 1 : ℕ) : ℤ)
    let V (i j : Fin n) : ℤ := ((toep n t i j - 1 : ℕ) : ℤ)
    let D (i j : Fin n) := V i j - A i j
    let T := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∏ i ∈ s, A i (σ i)
    let E := ∑ d ∈ Icc 1 (n-1), ((t d : ℤ) - d)^2
    let R := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U,
      ∑ c ∈ s.powerset.filter (fun c => 1 < c.card),
        (∏ i ∈ c, D i (σ i)) * ∏ j ∈ s \ c, A j (σ j)
    0 ≤ E * T + 2 * (n : ℤ)^2 * R

theorem dense_interval (prof : H1) (rem : H2) (n : ℕ) (hn : 305 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) :
    let K := (4*n+6)/69 + 1
    let U := (univ : Finset (Fin n)).powerset.filter (fun s => K < s.card)
    (∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∏ i ∈ s, (toep n id i (σ i) - 1)) ≤
      ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∏ i ∈ s, (toep n t i (σ i) - 1) := by
  let K := (4*n+6)/69 + 1
  let U := (univ : Finset (Fin n)).powerset.filter (fun s => K < s.card)
  let A (i j : Fin n) : ℤ := ((toep n id i j - 1 : ℕ) : ℤ)
  let V (i j : Fin n) : ℤ := ((toep n t i j - 1 : ℕ) : ℤ)
  let D (i j : Fin n) := V i j - A i j
  let T := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∏ i ∈ s, A i (σ i)
  let B (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∑ i ∈ s,
    if Nat.dist i.val (σ i).val = d then ∏ j ∈ s.erase i, A j (σ j) else 0
  let L := ∑ d ∈ Icc 1 (n-1), ((t d : ℤ) - d) * B d
  let E := ∑ d ∈ Icc 1 (n-1), ((t d : ℤ) - d)^2
  let R := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U,
    ∑ c ∈ s.powerset.filter (fun c => 1 < c.card),
      (∏ i ∈ c, D i (σ i)) * ∏ j ∈ s \ c, A j (σ j)
  have a : E * T ≤ 2 * (n : ℤ)^2 * L :=
    tangent_bound (by omega) t ht T B (prof n hn)
  have b : 0 ≤ E * T + 2 * (n : ℤ)^2 * R := rem n hn t ht
  have h : T ≤ T + L + R := by
    have nz : (0 : ℤ) < n := by omega
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (n : ℤ)^2 by positivity)
    linarith only [a,b]
  have e : (∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, ∏ i ∈ s, V i (σ i)) = T + L + R :=
    expand_tail t ht U
  rw [← e] at h
  unfold T V A at h
  exact_mod_cast h

theorem main : H1 → H2 → OMA.R_oeis_a374140_R1_H2_R1_H2_R1.H2 := by
  intro prof rem n hn t ht
  have e := cut_order hn id
  have f := cut_order hn t
  dsimp only at e f ⊢
  rw [e,f]
  exact Nat.add_le_add (sparse_window hn t ht) (dense_interval prof rem n hn t ht)

end OMA.R_oeis_a374140_R1_H2_R1_H2_R1_H2_R1

