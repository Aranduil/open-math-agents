import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-
Reduction `Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R2` of step
`Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1` - Credit: @JoseHinojosaAutonomousDev

2-generation of finite non-abelian simple groups (the Aschbacher-Guralnick theorem that `R1.H1`
states) is a classification result, but its largest infinite family is not: `PSL(2, F)` is
2-generated over every finite field by an elementary argument, proved in this file
(`sl2_two_gen`, `psl2_two_gen`, `psl_transport`). With that family settled, `H1` only has to cover
the simple groups that are neither a `PSL(2, K)` over a finite field nor an alternating group, and
`H2` covers the alternating case - elementary as well, and already proved inside the file of the
open reduction `…H4.R1.H1.R1` (pull request 126661), which splits the same step differently.
`main` combines the three cases.

Proof of the elementary part, for a field `F` with `q` elements. If a generator of the cyclic group
`Fˣ` squares to `1`, then `q <= 3`, every element is `0`, `1` or `-1`, and the two standard
transvections `E₁₂ 1`, `E₂₁ 1` generate `SL(2, F)`. Otherwise let `a` be such a generator, so
`a² ≠ 1`, and put `u := diag2 a`, `v := E₁₂ 1 * E₂₁ (-1)`.

1. `u * (v * u * v⁻¹) = E₂₁ (a⁻² - 1)`, one non-zero lower transvection (direct computation).
2. `diag2 s * E₂₁ t * (diag2 s)⁻¹ = E₂₁ (s⁻² * t)` and the same for `E₁₂` with `s²`, so for every
   `s ≠ 0` the map `t ↦ s * s * t` preserves the set `T` of lower transvection parameters in `H`.
   Every `diag2 s` is in `H` because `s = a^z` and `s ↦ diag2 s` is a group homomorphism `Fˣ → SL`.
3. `T` is an additive subgroup containing `a⁻² - 1`, and it contains `(a⁻² - 1) * y` for every `y`:
   in odd characteristic `y = ((y+1)/2)² - ((y-1)/2)²` is a difference of two squares, and in
   characteristic two every `y` is a square, since `x ↦ x²` is injective, hence bijective, on a
   finite field. Multiplying by `a⁻² - 1` and dividing by it give all of `F`: every lower
   transvection is in `H`.
4. `E₁₂ 1 = v * E₂₁ 1`, so the same argument gives every upper transvection; equivalently the
   Weyl element `E₁₂ (-1) * E₂₁ 1 * E₁₂ (-1)` lies in `H` and conjugates `E₂₁ (-t)` to `E₁₂ t`.
5. `SL2.transvection_induction` (transvections generate `SL(2, F)`) closes `SL(2, F)`; the lemma
   `twoGen_of_surjective` passes 2-generation to `PSL(2, F)` and along a group isomorphism.

Checked with Lean 4.33.1 and the pinned Mathlib; the axioms used are `propext`,
`Classical.choice`, `Quot.sound`.

Not in the pinned Mathlib: `Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean` provides
`SL2.transvection_induction` and `SL2.commutator_eq_top`, and `PSL(2, F)` with
`Matrix.ProjectiveSpecialLinearGroup.rank_two_simple`, but no 2-generation statement.
-/

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup Subgroup

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R2

variable {F : Type} [Field F]

theorem coe_inj : Function.Injective (fun A : SL(2, F) => (A : Matrix (Fin 2) (Fin 2) F)) :=
  Subtype.coe_injective


/-- Conjugation by the Weyl element swaps the two transvection directions: `w * E₂₁ x * w⁻¹ = E₁₂ (-x)`. -/
theorem conj_wword_E21 (x : F) :
    ((transvection zero_ne_one (-1) : SL(2, F)) * transvection one_ne_zero 1 * transvection zero_ne_one (-1) : SL(2, F)) * transvection one_ne_zero x * ((transvection zero_ne_one (-1) : SL(2, F)) * transvection one_ne_zero 1 * transvection zero_ne_one (-1) : SL(2, F))⁻¹ = transvection zero_ne_one (-x) := by
  apply coe_inj
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, mul_inv, pow_succ,
          pow_one, transvection_coe, transvection_inv, diag2_coe', diag2_inv, diag2n_coe,
          diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply,
          Matrix.adjugate_fin_two, Fin.isValue, neg_mul, mul_neg, neg_neg]



/-- `diag2` is multiplicative. -/
theorem diag2_mul (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    diag2 a ha * diag2 b hb = diag2 (a * b) (mul_ne_zero ha hb) := by
  apply coe_inj
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, mul_inv, pow_succ,
          pow_one, transvection_coe, transvection_inv, diag2_coe', diag2_inv, diag2n_coe,
          diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply,
          Matrix.adjugate_fin_two, Fin.isValue, neg_mul, mul_neg, neg_neg] <;> simp_all <;> field_simp <;> ring_nf

/-- `diag2 1 = 1`. -/
theorem diag2_one : diag2 (1 : F) one_ne_zero = (1 : SL(2, F)) := by
  apply coe_inj
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, mul_inv, pow_succ,
          pow_one, transvection_coe, transvection_inv, diag2_coe', diag2_inv, diag2n_coe,
          diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply,
          Matrix.adjugate_fin_two, Fin.isValue, neg_mul, mul_neg, neg_neg] <;> simp_all <;> field_simp <;> ring_nf

/-- `diag2 a⁻¹ * (v * diag2 a⁻¹ * v⁻¹) = E₂₁ (a² - 1)`; equivalently, with `s = a⁻¹`,
`diag2 s * (v * diag2 s * v⁻¹) = E₂₁ (s⁻² - 1)`. -/
theorem word_E21 (a : F) (ha : a ≠ 0) :
    (diag2 a ha)⁻¹ * ((transvection zero_ne_one 1 * transvection one_ne_zero (-1) : SL(2, F)) * (diag2 a ha)⁻¹ * (transvection zero_ne_one 1 * transvection one_ne_zero (-1) : SL(2, F))⁻¹) = transvection one_ne_zero (a * a - 1) := by
  rw [diag2_inv]
  apply coe_inj
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, mul_inv, pow_succ,
          pow_one, transvection_coe, transvection_inv, diag2_coe', diag2_inv, diag2n_coe,
          diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply,
          Matrix.adjugate_fin_two, Fin.isValue, neg_mul, mul_neg, neg_neg] <;> simp_all <;> field_simp <;> ring_nf

/-- Conjugation by `diag2 a` multiplies the upper transvection parameter by `a²`. -/
theorem conj_diag2_E12 (a : F) (ha : a ≠ 0) (x : F) :
    diag2 a ha * transvection zero_ne_one x * (diag2 a ha)⁻¹ = transvection zero_ne_one (a * a * x) := by
  rw [diag2_inv]
  apply coe_inj
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, mul_inv, pow_succ,
          pow_one, transvection_coe, transvection_inv, diag2_coe', diag2_inv, diag2n_coe,
          diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply,
          Matrix.adjugate_fin_two, Fin.isValue, neg_mul, mul_neg, neg_neg] <;> simp_all <;> field_simp <;> ring_nf

/-- Conjugation by `diag2 a` multiplies the lower transvection parameter by `a⁻²`. -/
theorem conj_diag2_E21 (a : F) (ha : a ≠ 0) (x : F) :
    diag2 a ha * transvection one_ne_zero x * (diag2 a ha)⁻¹ =
      transvection one_ne_zero (a⁻¹ * a⁻¹ * x) := by
  rw [diag2_inv]
  apply coe_inj
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, mul_inv, pow_succ,
          pow_one, transvection_coe, transvection_inv, diag2_coe', diag2_inv, diag2n_coe,
          diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply,
          Matrix.adjugate_fin_two, Fin.isValue, neg_mul, mul_neg, neg_neg] <;> simp_all <;> field_simp <;> ring_nf

/-- The other diagonal corner: `diag2n one_ne_zero a = diag2 a⁻¹`. -/
theorem diag2n_one_zero (a : F) (ha : a ≠ 0) :
    diag2n one_ne_zero a ha = diag2 a⁻¹ (inv_ne_zero ha) := by
  apply coe_inj
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2n_coe, diag2_coe', diagonal_apply, Fin.isValue,
    inv_inv]



/-! ### Part 2: powers of `diag2`, and squares in a field -/

variable [Fintype F]

/-- In characteristic two every element of `F` is a square: `x ↦ x²` is injective, hence a
bijection of the finite type `F`. -/
theorem exists_sq_of_two_eq_zero (h2 : (2 : F) = 0) (y : F) : ∃ x : F, y = x * x := by
  classical
  have hneg : ∀ z : F, -z = z := fun z =>
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
  have hinj : Function.Injective (fun x : F => x * x) := by
    intro a b hab
    dsimp only at hab
    have h : (a - b) * (a + b) = 0 := by
      rw [show (a - b) * (a + b) = a * a - b * b by ring, hab, sub_self]
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h with h | h
    · exact sub_eq_zero.mp h
    · rw [add_eq_zero_iff_eq_neg] at h
      rw [h, hneg]
  obtain ⟨x, hx⟩ := (Finite.surjective_of_injective hinj : Function.Surjective fun x : F => x * x) y
  exact ⟨x, hx.symm⟩

/-- Outside characteristic two every element of `F` is a difference of two squares. -/
theorem exists_sq_sub_sq (h2 : (2 : F) ≠ 0) (y : F) : ∃ s t : F, y = s * s - t * t :=
  ⟨(y + 1) / 2, (y - 1) / 2, by field_simp [h2]; ring⟩

/-- Inverse-free form of the word identity: `diag2 a * (v * diag2 a * v⁻¹)` is the transvection
`E₂₁ (a⁻² - 1)`, which is non-zero exactly when `a² ≠ 1`. -/
theorem word_E21' (a : F) (ha : a ≠ 0) :
    diag2 a ha * ((transvection zero_ne_one 1 * transvection one_ne_zero (-1) : SL(2, F)) * diag2 a ha * (transvection zero_ne_one 1 * transvection one_ne_zero (-1) : SL(2, F))⁻¹) = transvection one_ne_zero (a⁻¹ * a⁻¹ - 1) := by
  apply coe_inj
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, mul_inv, pow_succ,
          pow_one, transvection_coe, transvection_inv, diag2_coe', diag2_inv, diag2n_coe,
          diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply,
          Matrix.adjugate_fin_two, Fin.isValue, neg_mul, mul_neg, neg_neg] <;> simp_all <;> field_simp <;> ring_nf

/-- **Large-field case.** If the unit `g` generates `Fˣ` and `(g : F)² ≠ 1`, then `diag2 g`
together with `E₁₂(1) * E₂₁(-1)` generates `SL(2, F)`. -/
theorem sl2_two_gen_large {g : Fˣ}
    (hg : ∀ u : Fˣ, ∃ z : ℤ, g ^ z = u) (ha2 : (g : F) * (g : F) ≠ 1) :
    Subgroup.closure {diag2 (g : F) g.ne_zero, (transvection zero_ne_one 1 * transvection one_ne_zero (-1) : SL(2, F))} = ⊤ := by
  set a : F := (↑g : F)
  have ha0 : a ≠ 0 := g.ne_zero
  let H : Subgroup (SL(2, F)) := Subgroup.closure {diag2 a ha0, (transvection zero_ne_one 1 * transvection one_ne_zero (-1) : SL(2, F))}
  have hd : diag2 a ha0 ∈ H := Subgroup.subset_closure (by simp)
  have hdi : (diag2 a ha0)⁻¹ ∈ H := Subgroup.inv_mem H hd
  have hv : (transvection zero_ne_one 1 * transvection one_ne_zero (-1) : SL(2, F)) ∈ H := Subgroup.subset_closure (by simp)
  have hai0 : a⁻¹ * a⁻¹ ≠ 1 := by
    intro h
    apply ha2
    have : a * a * (a⁻¹ * a⁻¹) = 1 := by field_simp [ha0]
    rw [h] at this
    simpa using this
  have hc0 : a⁻¹ * a⁻¹ - 1 ≠ 0 := sub_ne_zero_of_ne hai0
  -- (1) one non-zero lower transvection, from the word
  have hE : transvection one_ne_zero (a⁻¹ * a⁻¹ - 1) ∈ H := by
    rw [← word_E21' a ha0]
    exact Subgroup.mul_mem H hd
      (Subgroup.mul_mem H (Subgroup.mul_mem H hv hd) (Subgroup.inv_mem H hv))
  let diag2Hom : Fˣ →* SL(2, F) :=
    { toFun := fun u => diag2 (u : F) u.ne_zero,
      map_one' := diag2_one,
      map_mul' := fun _ _ => (diag2_mul _ _ _ _).symm }
  -- (2) every diagonal matrix lies in `H`
  have hdiag : ∀ u : Fˣ, diag2Hom u ∈ H := by
    intro u
    obtain ⟨z, hz⟩ := hg u
    rw [← hz, MonoidHom.map_zpow]
    exact Subgroup.zpow_mem H hd z
  -- (3) multiplying a lower transvection parameter by a square stays in `H`
  have sqscale : ∀ (s : F) (hs : s ≠ 0) (t : F), transvection one_ne_zero t ∈ H →
      transvection one_ne_zero (s * s * t) ∈ H := by
    intro s hs t ht
    have hx : diag2 (s : F) hs ∈ H := hdiag (Units.mk0 s hs)
    have h1 : diag2 (s : F) hs * transvection one_ne_zero (s * s * t) *
        (diag2 (s : F) hs)⁻¹ = transvection one_ne_zero t := by
      rw [conj_diag2_E21]
      have : s⁻¹ * s⁻¹ * (s * s * t) = t := by field_simp [hs]
      rw [this]
    have h2 : (diag2 (s : F) hs)⁻¹ * transvection one_ne_zero t * diag2 (s : F) hs =
        transvection one_ne_zero (s * s * t) := by
      have key : (diag2 (s : F) hs)⁻¹ *
          (diag2 (s : F) hs * transvection one_ne_zero (s * s * t) * (diag2 (s : F) hs)⁻¹) *
            diag2 (s : F) hs = transvection one_ne_zero (s * s * t) := by
        group
      rw [h1] at key
      exact key
    rw [← h2]
    exact Subgroup.mul_mem H (Subgroup.mul_mem H (Subgroup.inv_mem H hx) ht) hx
  -- (4) `a⁻² - 1` times an arbitrary element occurs: write that element through squares
  have hseed : ∀ y : F, transvection one_ne_zero ((a⁻¹ * a⁻¹ - 1) * y) ∈ H := by
    intro y
    by_cases h2 : (2 : F) = 0
    · obtain ⟨s, hs⟩ := exists_sq_of_two_eq_zero h2 y
      rw [show y = s * s from hs]
      by_cases hs0 : s = 0
      · rw [hs0, mul_zero, mul_zero, transvection_coeff_zero]
        exact Subgroup.one_mem H
      · have hz := sqscale s hs0 (a⁻¹ * a⁻¹ - 1) hE
        have he : (a⁻¹ * a⁻¹ - 1) * (s * s) = s * s * (a⁻¹ * a⁻¹ - 1) := by ring
        rwa [he]
    · obtain ⟨p, q, hpq⟩ := exists_sq_sub_sq h2 y
      rw [hpq, mul_sub, sub_eq_add_neg, transvection_add]
      have h1 : transvection one_ne_zero ((a⁻¹ * a⁻¹ - 1) * (p * p)) ∈ H := by
        by_cases hp : p = 0
        · rw [hp, mul_zero, mul_zero, transvection_coeff_zero]
          exact Subgroup.one_mem H
        · have hz := sqscale p hp (a⁻¹ * a⁻¹ - 1) hE
          have he : (a⁻¹ * a⁻¹ - 1) * (p * p) = p * p * (a⁻¹ * a⁻¹ - 1) := by ring
          rwa [he]
      have h2' : transvection one_ne_zero (-((a⁻¹ * a⁻¹ - 1) * (q * q))) ∈ H := by
        by_cases hq : q = 0
        · rw [hq, mul_zero, mul_zero, neg_zero, transvection_coeff_zero]
          exact Subgroup.one_mem H
        · have hz := sqscale q hq (a⁻¹ * a⁻¹ - 1) hE
          have hn : transvection one_ne_zero (-(q * q * (a⁻¹ * a⁻¹ - 1))) ∈ H := by
            rw [← transvection_inv]
            exact Subgroup.inv_mem H hz
          have he : -((a⁻¹ * a⁻¹ - 1) * (q * q)) = -(q * q * (a⁻¹ * a⁻¹ - 1)) := by ring
          rwa [he]
      exact Subgroup.mul_mem H h1 h2'
  -- (5) every lower transvection is in `H`
  have hlower : ∀ t : F, transvection one_ne_zero t ∈ H := by
    intro t
    have := hseed (t / (a⁻¹ * a⁻¹ - 1))
    rw [mul_comm] at this
    rwa [div_mul_cancel₀ t hc0] at this
  -- (6) the Weyl element turns lower transvections into upper ones
  have hE12 : transvection zero_ne_one (1 : F) ∈ H := by
    have key : (transvection zero_ne_one 1 * transvection one_ne_zero (-1) : SL(2, F)) * transvection one_ne_zero (1 : F) = transvection zero_ne_one 1 := by
      apply coe_inj
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, mul_inv, pow_succ,
          pow_one, transvection_coe, transvection_inv, diag2_coe', diag2_inv, diag2n_coe,
          diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply,
          Matrix.adjugate_fin_two, Fin.isValue, neg_mul, mul_neg, neg_neg]
    rw [← key]
    exact Subgroup.mul_mem H hv (hlower 1)
  have hW : ((transvection zero_ne_one (-1) : SL(2, F)) * transvection one_ne_zero 1 * transvection zero_ne_one (-1) : SL(2, F)) ∈ H := by
    have hn : transvection zero_ne_one (-1 : F) ∈ H := by
      rw [← transvection_inv]
      exact Subgroup.inv_mem H hE12
    exact Subgroup.mul_mem H (Subgroup.mul_mem H hn (hlower 1)) hn
  have hupper : ∀ t : F, transvection zero_ne_one t ∈ H := by
    intro t
    have key : transvection zero_ne_one t =
        ((transvection zero_ne_one (-1) : SL(2, F)) * transvection one_ne_zero 1 * transvection zero_ne_one (-1) : SL(2, F)) * transvection one_ne_zero (-t) * ((transvection zero_ne_one (-1) : SL(2, F)) * transvection one_ne_zero 1 * transvection zero_ne_one (-1) : SL(2, F))⁻¹ := by
      rw [conj_wword_E21, neg_neg]
    rw [key]
    exact Subgroup.mul_mem H (Subgroup.mul_mem H hW (hlower (-t))) (Subgroup.inv_mem H hW)
  -- (7) transvections generate `SL(2, F)`
  refine le_antisymm le_top (fun M _ =>
    SL2.transvection_induction (P := fun X => X ∈ H) ?_
      (fun _ _ => Subgroup.mul_mem H) M)
  intro i j hij t
  have hcases : (i = (0 : Fin 2) ∧ j = 1) ∨ (i = 1 ∧ j = (0 : Fin 2)) := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hupper t
  · exact hlower t

/-- **Small-field case.** If every element of `F` is `0`, `1` or `-1`, the two standard
transvections generate `SL(2, F)`. -/
theorem sl2_two_gen_small (helem : ∀ x : F, x = 0 ∨ x = (1 : F) ∨ x = -1) :
    (Subgroup.closure ({transvection zero_ne_one (1 : F), transvection one_ne_zero (1 : F)} :
      Set (SL(2, F))) : Subgroup (SL(2, F))) = ⊤ := by
  let H : Subgroup (SL(2, F)) :=
    Subgroup.closure {transvection zero_ne_one (1 : F), transvection one_ne_zero (1 : F)}
  have h12 : transvection zero_ne_one (1 : F) ∈ H := Subgroup.subset_closure (by simp)
  have h21 : transvection one_ne_zero (1 : F) ∈ H := Subgroup.subset_closure (by simp)
  have elem : ∀ t : F, transvection zero_ne_one t ∈ H ∧ transvection one_ne_zero t ∈ H := by
    intro t
    rcases helem t with rfl | rfl | rfl
    · exact ⟨by rw [transvection_coeff_zero]; exact Subgroup.one_mem H,
        by rw [transvection_coeff_zero]; exact Subgroup.one_mem H⟩
    · exact ⟨h12, h21⟩
    · rw [← transvection_inv, ← transvection_inv]
      exact ⟨Subgroup.inv_mem H h12, Subgroup.inv_mem H h21⟩
  refine le_antisymm le_top (fun M _ =>
    SL2.transvection_induction (P := fun X => X ∈ H) ?_
      (fun _ _ => Subgroup.mul_mem H) M)
  intro i j hij t
  have hcases : (i = (0 : Fin 2) ∧ j = 1) ∨ (i = 1 ∧ j = (0 : Fin 2)) := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (elem t).1
  · exact (elem t).2

/-- **`SL(2, F)` is 2-generated for every finite field `F`.** -/
theorem sl2_two_gen : ∃ u v : SL(2, F), Subgroup.closure {u, v} = ⊤ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  by_cases hcase : (g : Fˣ) ^ 2 = 1
  · refine ⟨transvection zero_ne_one (1 : F), transvection one_ne_zero (1 : F),
      sl2_two_gen_small ?_⟩
    intro x
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have hu : (Units.mk0 x hx : Fˣ) * Units.mk0 x hx = 1 := by
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
        rw [← hz, ← mul_zpow, ← pow_two, hcase, _root_.one_zpow]
      have hx2 : x * x = 1 := by
        have := congrArg (fun u : Fˣ => (u : F)) hu
        simpa using this
      have h : (x - 1) * (x + 1) = 0 := by
        rw [show (x - 1) * (x + 1) = x * x - 1 by ring, hx2, sub_self]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (add_eq_zero_iff_eq_neg.mp h)
  · refine ⟨diag2 (g : F) g.ne_zero, (transvection zero_ne_one 1 * transvection one_ne_zero (-1) : SL(2, F)),
      sl2_two_gen_large (fun u => Subgroup.mem_zpowers_iff.mp (hg u)) ?_⟩
    intro h
    exact hcase (Units.ext (by simpa [pow_two] using h))

/-- **`PSL(2, F)` is 2-generated for every finite field `F`**: 2-generation passes to quotients. -/
theorem psl2_two_gen : ∃ u v : PSL(2, F), Subgroup.closure {u, v} = ⊤ := by
  obtain ⟨u, v, huv⟩ := @sl2_two_gen F inferInstance inferInstance
  set N : Subgroup (SL(2, F)) := Subgroup.center (SL(2, F)) with hN
  have hsur : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  refine ⟨QuotientGroup.mk' N u, QuotientGroup.mk' N v, ?_⟩
  have key : Subgroup.closure {u, v} ≤
      (Subgroup.closure {QuotientGroup.mk' N u, QuotientGroup.mk' N v}).comap
        (QuotientGroup.mk' N) := by
    refine ((Subgroup.closure_le (K := _)).mpr ?_)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  refine le_antisymm le_top ?_
  intro z _
  obtain ⟨y, rfl⟩ := hsur z
  exact key (by rw [huv]; exact Subgroup.mem_top y)

/-- 2-generation passes to a quotient along a surjective homomorphism. -/
theorem twoGen_of_surjective {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (a b : G) (hab : Subgroup.closure {a, b} = ⊤) :
    Subgroup.closure {f a, f b} = ⊤ := by
  have key : Subgroup.closure {a, b} ≤ (Subgroup.closure {f a, f b}).comap f := by
    refine ((Subgroup.closure_le (K := _)).mpr ?_)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  refine le_antisymm le_top ?_
  intro z _
  obtain ⟨y, rfl⟩ := hf z
  exact key (by rw [hab]; exact Subgroup.mem_top y)

/-- Transport of the `PSL` case. The field and its instances are parameters, so the type written in
the hypothesis is the one the proof uses. -/
theorem psl_transport (K : Type) [Field K] [Fintype K] (S : Type) [Group S]
    (e : S ≃* PSL(2, K)) : ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤ := by
  obtain ⟨u, v, huv⟩ := psl2_two_gen (F := K)
  exact ⟨e.symm u, e.symm v,
    twoGen_of_surjective (e.symm.toMonoidHom) (EquivLike.surjective e.symm) u v huv⟩

/-- Every finite non-abelian simple group that is neither some `PSL(2, K)` over a finite field `K`
nor an alternating group is 2-generated. This is the classification-dependent part. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    (∀ (K : Type) [Field K] [Fintype K], IsEmpty (S ≃* PSL(2, K))) →
    (∀ n : ℕ, 5 ≤ n → IsEmpty (S ≃* alternatingGroup (Fin n))) →
    ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤

/-- The alternating groups are 2-generated. Elementary, and proved inside the file of the open
reduction `…H4.R1.H1.R1` (pull request 126661). -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ u v : alternatingGroup (Fin n),
    Subgroup.closure ({u, v} : Set (alternatingGroup (Fin n))) = ⊤

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 S instS instF instSg hS
  classical
  by_cases hpsl : ∀ (K : Type) [Field K] [Fintype K], IsEmpty (S ≃* PSL(2, K))
  · by_cases hnalt : ∀ n : ℕ, 5 ≤ n → IsEmpty (S ≃* alternatingGroup (Fin n))
    · -- neither family: this is `H1`
      exact h1 S hS hpsl hnalt
    · -- `S` is an alternating group: `H2`, transported along the isomorphism
      push Not at hnalt
      obtain ⟨n, hn, ⟨e⟩⟩ := hnalt
      obtain ⟨u, v, huv⟩ := h2 n hn
      exact ⟨e.symm u, e.symm v,
        twoGen_of_surjective (e.symm.toMonoidHom) (EquivLike.surjective e.symm) u v huv⟩
  · -- `S` is `PSL(2, K)` for a finite field `K`: proved in this file
    push Not at hpsl
    obtain ⟨K, i1, i2, ⟨e⟩⟩ := hpsl
    exact psl_transport K S e

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R2
