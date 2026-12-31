import OMAReductions.R_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Proof_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1_H1

open Matrix Finset
open OMA.S_minc_marcus_block_permanent_inequality (block blockPermanentMatrix)

private lemma norm_prod_sub_prod_le {α : Type*} (s : Finset α)
    (a b : α → ℂ) (m e : α → ℝ)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ m i) (hd : ∀ i ∈ s, ‖a i - b i‖ ≤ e i) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤
      (∏ i ∈ s, (m i + e i)) - (∏ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hb_s : ∀ i ∈ s, ‖b i‖ ≤ m i := fun i hi => hb i (mem_insert_of_mem hi)
    have hd_s : ∀ i ∈ s, ‖a i - b i‖ ≤ e i := fun i hi => hd i (mem_insert_of_mem hi)
    have hbx : ‖b x‖ ≤ m x := hb x (mem_insert_self x s)
    have hdx : ‖a x - b x‖ ≤ e x := hd x (mem_insert_self x s)
    have hm_nn : ∀ i ∈ s, 0 ≤ m i := fun i hi => (norm_nonneg _).trans (hb_s i hi)
    have he_nn : ∀ i ∈ s, 0 ≤ e i := fun i hi => (norm_nonneg _).trans (hd_s i hi)
    have hmx_nn : 0 ≤ m x := (norm_nonneg _).trans hbx
    have hex_nn : 0 ≤ e x := (norm_nonneg _).trans hdx
    have hpm_le : ‖∏ i ∈ s, b i‖ ≤ ∏ i ∈ s, m i := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _) hb_s
    have hih := ih hb_s hd_s
    have hpm_nn : 0 ≤ ∏ i ∈ s, m i := Finset.prod_nonneg hm_nn
    have hdiff_nn : 0 ≤ (∏ i ∈ s, (m i + e i)) - (∏ i ∈ s, m i) :=
      (norm_nonneg _).trans hih
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx]
    have hid : a x * (∏ i ∈ s, a i) - b x * (∏ i ∈ s, b i) =
        (a x - b x) * (∏ i ∈ s, b i) +
        b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) +
        (a x - b x) * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) := by ring
    rw [hid]
    have htri : ‖(a x - b x) * (∏ i ∈ s, b i) +
          b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) +
          (a x - b x) * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ ≤
        ‖a x - b x‖ * ‖∏ i ∈ s, b i‖ +
        ‖b x‖ * ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ +
        ‖a x - b x‖ * ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ := by
      calc _ ≤ ‖(a x - b x) * (∏ i ∈ s, b i) + b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ +
                ‖(a x - b x) * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ := norm_add_le _ _
        _ ≤ (‖(a x - b x) * (∏ i ∈ s, b i)‖ + ‖b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖) +
                ‖(a x - b x) * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ := by
              gcongr; exact norm_add_le _ _
        _ = _ := by simp only [norm_mul]
    have h1 : ‖a x - b x‖ * ‖∏ i ∈ s, b i‖ ≤ e x * (∏ i ∈ s, m i) :=
      mul_le_mul hdx hpm_le (norm_nonneg _) hex_nn
    have h2 : ‖b x‖ * ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤
        m x * ((∏ i ∈ s, (m i + e i)) - (∏ i ∈ s, m i)) :=
      mul_le_mul hbx hih (norm_nonneg _) hmx_nn
    have h3 : ‖a x - b x‖ * ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤
        e x * ((∏ i ∈ s, (m i + e i)) - (∏ i ∈ s, m i)) :=
      mul_le_mul hdx hih (norm_nonneg _) hex_nn
    linarith

private def blockPerm {m k : ℕ} (p : Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin k))) :
    Equiv.Perm (Fin m × Fin k) where
  toFun x := (p.1 x.1, p.2 x.1 x.2)
  invFun y := (p.1.symm y.1, (p.2 (p.1.symm y.1)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

private lemma perm_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (X : Matrix ι ι R) :
    X.permanent = ∑ σ : Equiv.Perm ι, ∏ i, X (σ i) i := rfl

private lemma blockPerm_injective {m k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (@blockPerm m k) := by
  intro p q hpq
  have h1 : p.1 = q.1 := Equiv.ext fun i => by
    have h := Equiv.Perm.ext_iff.mp hpq (i, ⟨0, by omega⟩)
    exact congrArg Prod.fst h
  have h2 : p.2 = q.2 := funext fun i => Equiv.ext fun c => by
    have h := Equiv.Perm.ext_iff.mp hpq (i, c)
    exact congrArg Prod.snd h
  exact Prod.ext h1 h2

private lemma blockPermanentMatrix_perm_eq {m k : ℕ} (hk : 1 ≤ k)
    (X : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) :
    (blockPermanentMatrix X).permanent =
      ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin k)))).image blockPerm,
        ∏ x : Fin m × Fin k, X (σ x) x := by
  classical
  rw [Finset.sum_image (fun p _ q _ h => blockPerm_injective hk h)]
  rw [perm_eq]
  simp only [blockPermanentMatrix, perm_eq, block]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.prod_prod_type]
  rfl

lemma h1_core (m k : ℕ) (hk : 2 ≤ k)
    (A B : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (M E : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ)
    (hM : ∀ i j, ‖B i j‖ ≤ M i j) (hE : ∀ i j, ‖A i j - B i j‖ ≤ E i j) :
    |(A.permanent.re - (blockPermanentMatrix A).permanent.re) -
      (B.permanent.re - (blockPermanentMatrix B).permanent.re)| ≤
        (M + E).permanent - M.permanent ∧
      ∀ i : Fin m, |(block A i i).det.re - (block B i i).det.re| ≤
        ((M + E).submatrix (Prod.mk i) (Prod.mk i)).permanent -
          (M.submatrix (Prod.mk i) (Prod.mk i)).permanent := by
  classical
  constructor
  · let S : Finset (Equiv.Perm (Fin m × Fin k)) :=
      (univ : Finset (Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin k)))).image blockPerm
    have hdiff : ∀ X : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ,
        X.permanent - (blockPermanentMatrix X).permanent =
          ∑ σ ∈ univ \ S, ∏ x : Fin m × Fin k, X (σ x) x := by
      intro X
      rw [perm_eq, blockPermanentMatrix_perm_eq (by omega) X]
      have hsub : S ⊆ univ := Finset.subset_univ S
      have hadd := Finset.sum_sdiff hsub (f := fun σ : Equiv.Perm (Fin m × Fin k) =>
        ∏ x : Fin m × Fin k, X (σ x) x)
      exact (eq_sub_of_add_eq hadd).symm
    have hre_eq : (A.permanent.re - (blockPermanentMatrix A).permanent.re) -
        (B.permanent.re - (blockPermanentMatrix B).permanent.re) =
        ((A.permanent - (blockPermanentMatrix A).permanent) -
          (B.permanent - (blockPermanentMatrix B).permanent)).re := by
      simp
    rw [hre_eq]
    have hle1 : |((A.permanent - (blockPermanentMatrix A).permanent) -
          (B.permanent - (blockPermanentMatrix B).permanent)).re| ≤
        ‖(A.permanent - (blockPermanentMatrix A).permanent) -
          (B.permanent - (blockPermanentMatrix B).permanent)‖ :=
      Complex.abs_re_le_norm _
    refine hle1.trans ?_
    rw [hdiff A, hdiff B, ← Finset.sum_sub_distrib]
    have hle2 : ‖∑ σ ∈ univ \ S, ((∏ x, A (σ x) x) - (∏ x, B (σ x) x))‖ ≤
        ∑ σ ∈ univ \ S, ‖(∏ x, A (σ x) x) - (∏ x, B (σ x) x)‖ :=
      norm_sum_le _ _
    refine hle2.trans ?_
    have hterm : ∀ σ : Equiv.Perm (Fin m × Fin k),
        ‖(∏ x, A (σ x) x) - (∏ x, B (σ x) x)‖ ≤
          (∏ x, (M + E) (σ x) x) - (∏ x, M (σ x) x) := fun σ => by
      simpa [Matrix.add_apply] using
        norm_prod_sub_prod_le univ (fun x => A (σ x) x) (fun x => B (σ x) x)
          (fun x => M (σ x) x) (fun x => E (σ x) x)
          (fun x _ => hM (σ x) x) (fun x _ => hE (σ x) x)
    have hnn : ∀ σ : Equiv.Perm (Fin m × Fin k),
        0 ≤ (∏ x, (M + E) (σ x) x) - (∏ x, M (σ x) x) := fun σ =>
      (norm_nonneg _).trans (hterm σ)
    calc ∑ σ ∈ univ \ S, ‖(∏ x, A (σ x) x) - (∏ x, B (σ x) x)‖
        ≤ ∑ σ ∈ univ \ S, ((∏ x, (M + E) (σ x) x) - (∏ x, M (σ x) x)) :=
          Finset.sum_le_sum fun σ _ => hterm σ
      _ ≤ ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin m × Fin k))),
            ((∏ x, (M + E) (σ x) x) - (∏ x, M (σ x) x)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun σ _ _ => hnn σ)
      _ = (M + E).permanent - M.permanent := by
          rw [Finset.sum_sub_distrib, ← perm_eq, ← perm_eq]
  · intro i
    have hre_eq : (block A i i).det.re - (block B i i).det.re =
        ((block A i i).det - (block B i i).det).re := by simp
    rw [hre_eq]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [perm_eq, perm_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    have hsign : Equiv.Perm.sign σ • (∏ j, block A i i (σ j) j) -
        Equiv.Perm.sign σ • (∏ j, block B i i (σ j) j) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ j, A (i, σ j) (i, j)) - (∏ j, B (i, σ j) (i, j))) := by
      simp only [Units.smul_def, zsmul_eq_mul, block]
      ring
    rw [hsign, norm_mul]
    have hsn : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsn, one_mul]
    simpa [Matrix.submatrix_apply, Matrix.add_apply] using
      norm_prod_sub_prod_le univ (fun j => A (i, σ j) (i, j)) (fun j => B (i, σ j) (i, j))
        (fun j => M (i, σ j) (i, j)) (fun j => E (i, σ j) (i, j))
        (fun j _ => hM (i, σ j) (i, j)) (fun j _ => hE (i, σ j) (i, j))

end OMA.Proof_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1.H1 :=
  OMA.Proof_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1_H1.h1_core
