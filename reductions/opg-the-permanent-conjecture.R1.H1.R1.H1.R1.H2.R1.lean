import OMAReductions.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1
import Mathlib

/-!
# Two-column obstructions to Kahn's conjecture

Credit: @iKzN with OpenAI Codex

The inverse in the obstruction is an ordinary matrix inverse. The squares
are taken entry by entry. Each nonzero diagonal coefficient would be a
permanent with a tripled column, hence is not itself a legal selection.

The proof below includes the half-rank estimate of Yu in coordinate
completion form. For a statement of the classical estimate see
https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Other/KahnPermanentConjecture/
The one-column expansion generalizes column_sum in the parent reduction.
-/

namespace OMA.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1_H2_R1

open Matrix Finset Equiv

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]


-- Multilinearity in one chosen slot, with an independent expansion matrix A.
private lemma expand_col (A B : Matrix I I F) (j : I) (x : I → F) :
    (B.updateCol j (A.mulVec x)).permanent =
      ∑ k, (B.updateCol j (A.col k)).permanent * x k := by
  simp only [Matrix.permanent, Finset.sum_mul]
  rw [Finset.sum_comm (s := univ) (t := univ (α := Perm I))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have split (v : I → F) :
      ∏ l, (B.updateCol j v) (σ l) l = v (σ j) * ∏ l ∈ univ.erase j, B (σ l) l := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ j)]
    simp only [Matrix.updateCol_apply, if_true]
    congr 1
    exact Finset.prod_congr rfl fun l hl => if_neg (ne_of_mem_erase hl)
  simp_rw [split]
  change (∑ k, A (σ j) k * x k) * _ = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _

private lemma shared_row (B : Matrix I I F) {i j a : I} (h : i ≠ j)
    (hi : ∀ t, t ≠ a → B t i = 0) (hj : ∀ t, t ≠ a → B t j = 0) :
    B.permanent = 0 := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases e : σ i = a
  · have ne : σ j ≠ a := fun g => h (σ.injective (e.trans g.symm))
    exact Finset.prod_eq_zero (mem_univ j) (hj _ ne)
  · exact Finset.prod_eq_zero (mem_univ i) (hi _ e)


/-- Coordinate-completion form of the half-rank bound of Yu.
Take a smallest set of coordinate columns with which to complete A.
The corresponding cofactor functionals kill the removed columns of A
and factor a scalar identity matrix through the retained columns. -/
private theorem half {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (ha : IsUnit A.det) :
    ∃ T : Finset (Fin n), 2 * T.card ≤ n ∧
      ∃ B : Matrix (Fin n) (Fin n) F, B.permanent ≠ 0 ∧
        ∀ j ∉ T, ∀ t, B t j = A t j := by
  classical
  let good (T : Finset (Fin n)) := ∃ B : Matrix (Fin n) (Fin n) F,
    B.permanent ≠ 0 ∧ (∀ j ∉ T, ∀ t, B t j = A t j) ∧
      ∀ j ∈ T, ∃ a, ∀ t, t ≠ a → B t j = 0
  have full : good univ := by
    refine ⟨1, by simp, by simp, fun j _ => ⟨j, fun t ht => ?_⟩⟩
    exact Matrix.one_apply_ne ht
  obtain ⟨T, ht, least⟩ := Finset.exists_min_image (univ.filter good) Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, full⟩⟩
  obtain ⟨B, nz, keep, coord⟩ := (mem_filter.mp ht).2
  refine ⟨T, ?_, B, nz, keep⟩
  let D (i k : Fin n) := (B.updateCol i (A.col k)).permanent
  have van (i : ↥T) (k : Fin n) (hk : k ∈ T) : D i k = 0 := by
    by_contra ng
    let C := (B.updateCol i (A.col k)).submatrix id (Equiv.swap i.val k)
    have hc : good (T.erase k) := by
      refine ⟨C, by unfold C; rw [Matrix.permanent_permute_rows]; exact ng, ?_, ?_⟩
      · intro j hj t
        by_cases e : j = k
        · subst j
          simp [C]
        have hj' : j ∉ T := fun h => hj (mem_erase.mpr ⟨e, h⟩)
        have g : j ≠ i.val := by rintro rfl; exact hj' i.property
        simp only [C, submatrix_apply, id_eq, swap_apply_of_ne_of_ne g e, updateCol_apply,
          if_neg g]
        exact keep j hj' t
      · intro j hj
        obtain ⟨e, mem⟩ := mem_erase.mp hj
        by_cases g : j = i.val
        · subst j
          obtain ⟨a, h⟩ := coord k hk
          refine ⟨a, fun t ht' => ?_⟩
          simpa [C, e.symm] using h t ht'
        obtain ⟨a, h⟩ := coord j mem
        refine ⟨a, fun t ht' => ?_⟩
        simp only [C, submatrix_apply, id_eq, swap_apply_of_ne_of_ne g e, updateCol_apply,
          if_neg g]
        exact h t ht'
    exact (card_erase_lt_of_mem hk).not_ge (least _ (mem_filter.mpr ⟨mem_univ _, hc⟩))
  let X : Matrix (↥T) (↥(Tᶜ : Finset (Fin n))) F := Matrix.of fun i k => D i k
  let Y : Matrix (↥(Tᶜ : Finset (Fin n))) (↥T) F :=
    Matrix.of fun k j => ((A⁻¹).mulVec (B.col j)) k / B.permanent
  have xy : X * Y = 1 := by
    ext i j
    let v := (A⁻¹).mulVec (B.col j)
    have recov : A.mulVec v = B.col j := by
      unfold v
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ha, one_mulVec]
    have form : ∑ k ∈ Tᶜ, D i k * v k = (B.updateCol i (B.col j)).permanent := by
      have z : ∑ k ∈ T, D i k * v k = 0 := Finset.sum_eq_zero
        fun k hk => by rw [van i k hk, zero_mul]
      rw [← add_zero (∑ k ∈ Tᶜ, D i k * v k), ← z, sum_compl_add_sum]
      simpa only [recov] using (expand_col A B i v).symm
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [X, Y, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div]
    rw [← Finset.sum_attach Tᶜ (fun k => D i k * v k)] at form
    change (∑ k ∈ (Tᶜ : Finset (Fin n)).attach, D i k * v k) / B.permanent = _
    rw [form]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, show B.updateCol i (B.col i) = B from B.updateCol_eq_self _, div_self nz]
    rw [if_neg h]
    have ne : i.val ≠ j.val := fun e => h (Subtype.ext e)
    obtain ⟨a, hp⟩ := coord j j.property
    have z : (B.updateCol i (B.col j)).permanent = 0 :=
      shared_row _ ne (a := a)
        (fun t ht' => by rw [Matrix.updateCol_apply, if_pos rfl]; exact hp t ht')
        (fun t ht' => by rw [Matrix.updateCol_apply, if_neg ne.symm]; exact hp t ht')
    rw [z, zero_div]
  have bound := (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)
  rw [xy, Matrix.rank_one, Fintype.card_coe, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin] at bound
  omega

/-- A two-column obstruction over any field. The diagonal coefficients
have two forced zeros. Every nonzero one determines its entire cofactor
vector, and vanishing of the diagonal kills the whole two-slot form. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F), IsUnit A.det →
    (¬ ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0) →
    ∀ i j, i ≠ j →
      let d := fun k => ((A.updateCol i (A.col k)).updateCol j (A.col k)).permanent
      d i = 0 ∧ d j = 0 ∧
      (∀ a, ∑ k, d k * (A⁻¹ k a)^2 = 0) ∧
      (∀ k, d k ≠ 0 → ∀ a,
        ((A.updateCol i ((1 : Matrix (Fin n) (Fin n) F).col a)).updateCol j (A.col k)).permanent =
          d k * A⁻¹ k a) ∧
      ((∀ k, d k = 0) → ∀ u v, ((A.updateCol i u).updateCol j v).permanent = 0)


/-- Exceptional squared inverse. At least one pair has nonzero diagonal,
and all pairs obey the square relations and the prescribed cofactor tests. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [CharP F 5], Nat.card F ≤ 10 →
    ∀ (n : ℕ), 5 ≤ n → ∀ A : Matrix (Fin n) (Fin n) F, IsUnit A.det →
      (∀ i, A i i = 1) →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0) →
      (∀ T : Finset (Fin n), T.Nonempty → (∀ j ∈ T, (j : Fin n).val ≠ 0) →
        ∃ i ∉ T, ∃ j ∈ T, A i j = 1) →
      (∀ (j : Fin n) (v : Fin n → F), (A.updateCol j v).permanent = 0) →
      (∃ i j, i ≠ j ∧ ∃ k, ((A.updateCol i (A.col k)).updateCol j (A.col k)).permanent ≠ 0) →
      (∀ i j, i ≠ j →
        let d := fun k => ((A.updateCol i (A.col k)).updateCol j (A.col k)).permanent
        d i = 0 ∧ d j = 0 ∧
        (∀ a, ∑ k, d k * (A⁻¹ k a)^2 = 0) ∧
        (∀ k, d k ≠ 0 → ∀ a,
          ((A.updateCol i ((1 : Matrix (Fin n) (Fin n) F).col a)).updateCol j (A.col k)).permanent =
            d k * A⁻¹ k a)) →
      ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0

/-- Lower permanent rank. Even arbitrary replacements at two different
positions always give zero. This case starts only at order six. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [CharP F 5], Nat.card F ≤ 10 →
    ∀ (n : ℕ), 6 ≤ n → ∀ A : Matrix (Fin n) (Fin n) F, IsUnit A.det →
      (∀ i, A i i = 1) →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0) →
      (∀ T : Finset (Fin n), T.Nonempty → (∀ j ∈ T, (j : Fin n).val ≠ 0) →
        ∃ i ∉ T, ∃ j ∈ T, A i j = 1) →
      (∀ (j : Fin n) (v : Fin n → F), (A.updateCol j v).permanent = 0) →
      (∀ i j, i ≠ j → ∀ u v, ((A.updateCol i u).updateCol j v).permanent = 0) →
      ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃ F _ _ _ size n hn A ha hd hc hr hx
  by_contra none
  have polar := h₁ F n A ha none
  by_cases some : ∃ i j, i ≠ j ∧ ∃ k,
      ((A.updateCol i (A.col k)).updateCol j (A.col k)).permanent ≠ 0
  · apply none
    apply h₂ F size n hn A ha hd hc hr hx some
    intro i j h
    obtain ⟨a, b, c, e, _⟩ := polar i j h
    exact ⟨a, b, c, e⟩
  have zero (i j : Fin n) (h : i ≠ j) (u v : Fin n → F) :
      ((A.updateCol i u).updateCol j v).permanent = 0 := by
    refine (polar i j h).2.2.2.2 (fun k => ?_) u v
    exact Classical.byContradiction fun g => some ⟨i, j, h, k, g⟩
  apply none
  refine h₃ F size n ?_ A ha hd hc hr hx zero
  obtain ⟨T, small, B, nb, outside⟩ := half A ha
  by_contra! h
  have hcard : T.card ≤ 2 := by omega
  have le : 2 ≤ (univ : Finset (Fin n)).card := by simpa using (show 2 ≤ n by omega)
  obtain ⟨U, tu, _, hu⟩ := Finset.exists_subsuperset_card_eq (subset_univ T) hcard le
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hu
  have eq : (A.updateCol i (B.col i)).updateCol j (B.col j) = B := by
    ext t l
    by_cases hj : l = j
    · subst l
      simp [Matrix.col]
    by_cases hi : l = i
    · subst l
      simp [Matrix.col, hij]
    have ne : l ∉ T := fun mem => (by simpa [hi, hj] using tu mem : False)
    simp only [updateCol_apply, if_neg hj, if_neg hi]
    exact (outside l ne t).symm
  exact nb (eq ▸ zero i j hij (B.col i) (B.col j))

end OMA.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1_H2_R1
