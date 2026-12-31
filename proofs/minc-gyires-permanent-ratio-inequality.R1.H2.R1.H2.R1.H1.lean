import OMAReductions.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm
/-!
Proof of `minc-gyires-permanent-ratio-inequality.R1.H2.R1.H2.R1.H1`.
When `X` is supported on the block-diagonal `(U × V) ∪ (Uᶜ × Vᶜ)` with `|U| = |V|`,
averaging row `a ∈ U` and row `b ∉ U` into `Y` halves the permanent: any permutation
contributing to `Y.permanent` must map `U \ {a}` into `V` and `Uᶜ \ {b}` into `Vᶜ`,
leaving exactly one of `{σ a, σ b}` in `V` and the other in `Vᶜ`. Each of the two
cases contributes `(1 / 4) * X.permanent`, giving `2 * Y.permanent = X.permanent`.
-/

namespace OMA.P_minc_gyires_permanent_ratio_inequality_R1_H2_R1_H2_R1_H1

open Finset Matrix
open scoped BigOperators Classical

private lemma prod_half_two {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (∏ i : Fin n, if i = a ∨ i = b then (1 / 2 : ℝ) else 1) = 1 / 4 := by
  have hmem : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
  rw [← Finset.mul_prod_erase Finset.univ _ hmem]
  have hmem_b : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ _ hmem_b]
  have hrest : ∏ i ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b,
      (if i = a ∨ i = b then (1 / 2 : ℝ) else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hia, hib]
  rw [hrest]
  norm_num

private theorem h1_proof :
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (U V : Finset (Fin n)),
      U.card = V.card → (∀ i j, X i j ≠ 0 → (i ∈ U ↔ j ∈ V)) →
      ∀ a ∈ U, ∀ b ∉ U,
        let Y := Matrix.of fun i j => (X i j + X (Equiv.swap a b i) j) / 2
        2 * Y.permanent = X.permanent := by
  intro n X U V hcard hX a ha b hb Y
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hXzero : ∀ i j, ¬ (i ∈ U ↔ j ∈ V) → X i j = 0 := by
    intro i j hnot
    by_contra hne
    exact hnot (hX i j hne)
  let Good : Equiv.Perm (Fin n) → Prop := fun σ => ∀ i, i ∈ U ↔ σ i ∈ V
  let s : Equiv.Perm (Fin n) := Equiv.swap a b
  let G1 : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter Good
  let G2 : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => Good (σ * s))
  have hdisj : Disjoint G1 G2 := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have g1 : Good σ := (Finset.mem_filter.mp h1).2
    have g2 : Good (σ * s) := (Finset.mem_filter.mp h2).2
    have hsa : σ a ∈ V := (g1 a).mp ha
    have hsb : (σ * s) b ∈ V := by
      have : ¬ (b ∈ U ↔ (σ * s) b ∈ V) := by
        simp only [hb, false_iff, not_not]
        simpa [s, Equiv.Perm.mul_apply, Equiv.swap_apply_right] using hsa
      exact (this (g2 b)).elim
    exact absurd hsb (by
      have := (g2 b).not.mp hb
      exact this)
  have hY_good : ∀ σ ∈ G1, (∏ i : Fin n, Y i (σ i)) = (1 / 4 : ℝ) * ∏ i : Fin n, X i (σ i) := by
    intro σ hσ
    have g : Good σ := (Finset.mem_filter.mp hσ).2
    have hXa_b : X a (σ b) = 0 := by
      apply hXzero
      simp [ha, (g b).not.mp hb]
    have hXb_a : X b (σ a) = 0 := by
      apply hXzero
      simp [hb, (g a).mp ha]
    have hpt : ∀ i : Fin n,
        Y i (σ i) = (if i = a ∨ i = b then (1 / 2 : ℝ) else 1) * X i (σ i) := by
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [Y, Matrix.of_apply, Equiv.swap_apply_left, hXb_a, add_zero, true_or, if_true]
        ring
      · by_cases hib : i = b
        · subst hib
          simp only [Y, Matrix.of_apply, Equiv.swap_apply_right, hXa_b, add_zero, or_true, if_true]
          ring
        · simp only [Y, Matrix.of_apply, Equiv.swap_apply_of_ne_of_ne hia hib, hia, hib, or_self,
            if_false, one_mul]
          ring
    simp_rw [hpt, Finset.prod_mul_distrib, prod_half_two hab]
  have hY_swap : ∀ σ ∈ G2,
      (∏ i : Fin n, Y i (σ i)) = (1 / 4 : ℝ) * ∏ i : Fin n, X i ((σ * s) i) := by
    intro σ hσ
    set τ := σ * s
    have g : Good τ := (Finset.mem_filter.mp hσ).2
    have hσ_eq : ∀ i, σ (s i) = τ i := fun i => rfl
    have hXa_b : X a (τ b) = 0 := by
      apply hXzero
      simp [ha, (g b).not.mp hb]
    have hXb_a : X b (τ a) = 0 := by
      apply hXzero
      simp [hb, (g a).mp ha]
    have hreindex : (∏ i : Fin n, Y i (σ i)) = ∏ i : Fin n, Y (s i) (σ (s i)) :=
      (Fintype.prod_equiv s _ _ (fun _ => rfl)).symm
    rw [hreindex]
    have hpt : ∀ i : Fin n,
        Y (s i) (σ (s i)) = (if i = a ∨ i = b then (1 / 2 : ℝ) else 1) * X i (τ i) := by
      intro i
      rw [hσ_eq i]
      by_cases hia : i = a
      · subst hia
        simp only [Y, Matrix.of_apply, s, Equiv.swap_apply_left, Equiv.swap_apply_right,
          hXb_a, zero_add, true_or, if_true]
        ring
      · by_cases hib : i = b
        · subst hib
          simp only [Y, Matrix.of_apply, s, Equiv.swap_apply_right, Equiv.swap_apply_left,
            hXa_b, zero_add, or_true, if_true]
          ring
        · simp only [Y, Matrix.of_apply, s, Equiv.swap_apply_of_ne_of_ne hia hib, hia, hib,
            or_self, if_false, one_mul]
          ring
    simp_rw [hpt, Finset.prod_mul_distrib, prod_half_two hab]
  have hY_other : ∀ σ : Equiv.Perm (Fin n), σ ∉ G1 ∪ G2 → (∏ i : Fin n, Y i (σ i)) = 0 := by
    intro σ hnot
    by_contra hne
    have hne_all : ∀ i : Fin n, Y i (σ i) ≠ 0 := by
      intro i hi
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hrest : ∀ i : Fin n, i ≠ a → i ≠ b → (i ∈ U ↔ σ i ∈ V) := by
      intro i hia hib
      have hYi : Y i (σ i) = X i (σ i) := by
        simp only [Y, Matrix.of_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
        ring
      exact hX i (σ i) (hYi ▸ hne_all i)
    let Pre : Finset (Fin n) := Finset.univ.filter (fun i => σ i ∈ V)
    have hPre_card : Pre.card = U.card := by
      have himg : Pre.image σ = V := by
        ext j
        simp only [Pre, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩
      rw [← Finset.card_image_of_injective Pre σ.injective, himg, hcard]
    have hsub1 : U.erase a ⊆ Pre := by
      intro i hi
      have hia : i ≠ a := (Finset.mem_erase.mp hi).1
      have hiU : i ∈ U := (Finset.mem_erase.mp hi).2
      have hib : i ≠ b := fun h => hb (h ▸ hiU)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hrest i hia hib).mp hiU⟩
    have hsub2 : Pre \ {a, b} ⊆ U.erase a := by
      intro i hi
      have hiP : σ i ∈ V := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hnab := (Finset.mem_sdiff.mp hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnab
      exact Finset.mem_erase.mpr ⟨hnab.1, (hrest i hnab.1 hnab.2).mpr hiP⟩
    have heq_diff : Pre \ {a, b} = U.erase a := by
      refine Finset.Subset.antisymm hsub2 fun i hi => Finset.mem_sdiff.mpr ⟨hsub1 hi, ?_⟩
      have hia : i ≠ a := (Finset.mem_erase.mp hi).1
      have hiU : i ∈ U := (Finset.mem_erase.mp hi).2
      have hib : i ≠ b := fun h => hb (h ▸ hiU)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hia, hib⟩
    have hcard_inter : (Pre ∩ {a, b}).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_inter Pre ({a, b} : Finset (Fin n))
      rw [heq_diff, Finset.card_erase_of_mem ha, hPre_card] at hadd
      have hUpos : 0 < U.card := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    have hmem_a_or_b : (σ a ∈ V ∧ σ b ∉ V) ∨ (σ a ∉ V ∧ σ b ∈ V) := by
      by_cases haP : σ a ∈ V <;> by_cases hbP : σ b ∈ V
      · have h2 : Pre ∩ {a, b} = {a, b} := by
          ext i
          simp only [Pre, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            and_iff_right_iff_imp]
          intro hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact haP
          · rw [Finset.mem_singleton.mp hi']; exact hbP
        rw [h2, Finset.card_pair hab] at hcard_inter
        omega
      · exact Or.inl ⟨haP, hbP⟩
      · exact Or.inr ⟨haP, hbP⟩
      · have h0 : Pre ∩ {a, b} = ∅ := by
          ext i
          simp only [Pre, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro hi hiab
          rcases Finset.mem_insert.mp hiab with rfl | hi'
          · exact haP hi
          · exact hbP (Finset.mem_singleton.mp hi' ▸ hi)
        rw [h0, Finset.card_empty] at hcard_inter
        omega
    rcases hmem_a_or_b with ⟨haV, hbV⟩ | ⟨haV, hbV⟩
    · apply hnot
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩)
      intro i
      by_cases hia : i = a
      · subst hia; simp [ha, haV]
      · by_cases hib : i = b
        · subst hib; simp [hb, hbV]
        · exact hrest i hia hib
    · apply hnot
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩)
      intro i
      by_cases hia : i = a
      · subst hia; simp [s, ha, hbV, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      · by_cases hib : i = b
        · subst hib; simp [s, hb, haV, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        · simpa [s, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib] using hrest i hia hib
  have hX_other : ∀ σ : Equiv.Perm (Fin n), σ ∉ G1 → (∏ i : Fin n, X i (σ i)) = 0 := by
    intro σ hnot
    simp only [G1, Finset.mem_filter, Finset.mem_univ, true_and, Good] at hnot
    have hex : ∃ i : Fin n, ¬ (i ∈ U ↔ σ i ∈ V) := by
      by_contra hall
      exact hnot fun i => by by_contra h; exact hall ⟨i, h⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hXzero i (σ i) hi)
  have hperm_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      M.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) := by
    intro M
    unfold Matrix.permanent
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
    exact (Fintype.prod_equiv σ.symm _ _ fun i => by simp).symm
  have hX_perm : X.permanent = ∑ σ ∈ G1, ∏ i : Fin n, X i (σ i) := by
    rw [hperm_eq X, ← Finset.sum_subset (Finset.subset_univ G1)]
    intro σ _ hnot
    exact hX_other σ hnot
  have hG2_sum : ∑ σ ∈ G2, (∏ i : Fin n, Y i (σ i)) = (1 / 4 : ℝ) * X.permanent := by
    calc
      ∑ σ ∈ G2, (∏ i : Fin n, Y i (σ i))
        = ∑ σ ∈ G2, (1 / 4 : ℝ) * ∏ i : Fin n, X i ((σ * s) i) :=
          Finset.sum_congr rfl fun σ hσ => hY_swap σ hσ
      _ = (1 / 4 : ℝ) * ∑ σ ∈ G2, ∏ i : Fin n, X i ((σ * s) i) := by
          rw [← Finset.mul_sum]
      _ = (1 / 4 : ℝ) * ∑ τ ∈ G1, ∏ i : Fin n, X i (τ i) := by
          congr 1
          refine Finset.sum_bij (fun σ _ => σ * s) ?_ ?_ ?_ ?_
          · intro σ hσ
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
          · intro σ1 _ σ2 _ heq
            exact mul_right_cancel heq
          · intro τ hτ
            refine ⟨τ * s, ?_, by simp [s, mul_assoc]⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [s, mul_assoc] using (Finset.mem_filter.mp hτ).2
          · intro _ _
            rfl
      _ = (1 / 4 : ℝ) * X.permanent := by rw [hX_perm]
  have hG1_sum : ∑ σ ∈ G1, (∏ i : Fin n, Y i (σ i)) = (1 / 4 : ℝ) * X.permanent := by
    calc
      ∑ σ ∈ G1, (∏ i : Fin n, Y i (σ i))
        = ∑ σ ∈ G1, (1 / 4 : ℝ) * ∏ i : Fin n, X i (σ i) :=
          Finset.sum_congr rfl fun σ hσ => hY_good σ hσ
      _ = (1 / 4 : ℝ) * ∑ σ ∈ G1, ∏ i : Fin n, X i (σ i) := by rw [← Finset.mul_sum]
      _ = (1 / 4 : ℝ) * X.permanent := by rw [hX_perm]
  have hY_perm : Y.permanent = (1 / 2 : ℝ) * X.permanent := by
    rw [hperm_eq Y, ← Finset.sum_subset (Finset.subset_univ (G1 ∪ G2))]
    · rw [Finset.sum_union hdisj, hG1_sum, hG2_sum]
      ring
    · intro σ _ hnot
      exact hY_other σ hnot
  linarith

end OMA.P_minc_gyires_permanent_ratio_inequality_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1_H2_R1.H1 :=
  OMA.P_minc_gyires_permanent_ratio_inequality_R1_H2_R1_H2_R1_H1.h1_proof
