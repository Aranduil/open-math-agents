import OMAStatements.S_mo_287724_c2

-- Credit: @bigdegenenergy and Claude Opus 5.5
-- Source: https://mathoverflow.net/questions/287724

open OMA.S_mo_287724_c2
open Polynomial

private noncomputable def av {ι : Type*} [Fintype ι] (f : ι → ℝ[X]) : ℝ[X] :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i

private theorem av_map {ι : Type*} [Fintype ι] (L : ℝ[X] →ₗ[ℝ] ℝ[X])
    (f : ι → ℝ[X]) : av (fun i => L (f i)) = L (av f) := by
  simp [av, map_sum]

private theorem av_const {ι : Type*} [Fintype ι] [Nonempty ι] (p : ℝ[X]) :
    av (fun _ : ι => p) = p := by
  simp [av, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Fintype.card_ne_zero]

private noncomputable def bp (m : ℕ) (p : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1),
    (p.coeff (m - k) * ((m - k).factorial : ℝ) / (m.factorial : ℝ)) •
      (Polynomial.derivative (R := ℝ)) ^ k

private theorem bp_apply (m : ℕ) (p q : ℝ[X]) : bp m p q = boxplus m q p := by
  simp [bp, boxplus, Module.End.pow_apply]

private noncomputable def mulX (a : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  LinearMap.mulLeft ℝ (X - C a)

private theorem factor_rows {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ)
    (h : ∀ i, ∑ j, A i j = a) :
    ∃ q, A.charpoly = (X - C a) * q := by
  suffices X - C a ∣ A.charpoly from this
  apply dvd_iff_isRoot.mpr
  rw [IsRoot, Matrix.eval_charpoly]
  refine Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (v := fun _ => 1) ?_ (i := ⟨0, hn⟩) (by simp)
  rw [Matrix.sub_mulVec]
  funext i
  have hA : A.mulVec (fun _ => 1) i = a := by
    simpa [Matrix.mulVec, dotProduct] using h i
  simp [hA, Matrix.scalar_apply]

private theorem av_fin_succ {α : Type*} [Fintype α] (d : ℕ)
    (f : (Fin (d + 1) → α) → ℝ[X]) :
    av f = av (fun t : Fin d → α => av (fun a : α => f (Fin.cons a t))) := by
  classical
  let e : ((Fin d → α) × α) ≃ (Fin (d + 1) → α) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (d + 1) => α))
  have hs := e.sum_comp f
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod] at hc
  unfold av
  rw [← hs, ← hc, Fintype.sum_prod_type]
  change _ • (∑ t : Fin d → α, ∑ a : α, f (Fin.cons a t)) = _
  rw [Nat.cast_mul, mul_inv_rev, mul_comm, ← smul_smul, Finset.smul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_287724_c2.main := by
  classical
  intro n hn _ pair M hM hrow _ p hp d hd
  let P := Equiv.Perm (Fin n)
  let S := fun {k : ℕ} (t : Fin k → P) => ∑ i, permConjugate (t i) M
  have rowP (s : P) (i : Fin n) : ∑ j, permConjugate s M i j = 1 := by
    exact ((s.symm).sum_comp (fun j => M (s.symm i) j)).trans (hrow _)
  have symP (s : P) : (permConjugate s M).IsSymm :=
    hM.submatrix s.symm
  have symS {k} (t : Fin k → P) : (S t).IsSymm := by
    change Matrix.transpose (∑ i, permConjugate (t i) M) = _
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ => symP (t i)
  have charP (s : P) : (permConjugate s M).charpoly = M.charpoly :=
    Matrix.charpoly_reindex s M
  have rowS {k} (t : Fin k → P) (i : Fin n) : ∑ j, S t i j = (k : ℝ) := by
    simp only [S, Matrix.sum_apply]
    rw [Finset.sum_comm]
    simp [rowP]
  have aux (k : ℕ) :
      av (fun t : Fin (k + 1) → P => (S t).charpoly) =
        mulX ((k + 1 : ℕ) : ℝ) ((fun q => boxplus (n - 1) q p)^[k] p) := by
    induction k with
    | zero =>
      rw [av_fin_succ]
      simp [S, Fin.sum_univ_succ, charP,
        av_const, mulX, hp]
    | succ k ih =>
      choose Q hQ using fun t : Fin (k + 1) → P => factor_rows hn (S t) _ (rowS t)
      change ∀ t, (S t).charpoly = mulX ((k + 1 : ℕ) : ℝ) (Q t) at hQ
      have hmean : av Q = (fun q => boxplus (n - 1) q p)^[k] p := by
        simp_rw [hQ] at ih
        rw [av_map] at ih
        exact mul_left_cancel₀ (X_sub_C_ne_zero _) ih
      rw [av_fin_succ]
      have inner (t : Fin (k + 1) → P) :
          av (fun s : P => (S (Fin.cons s t)).charpoly) =
            mulX ((k + 2 : ℕ) : ℝ) (bp (n - 1) p (Q t)) := by
        have split (s : P) : S (Fin.cons s t) = S t + permConjugate s M := by
          change (∑ i : Fin (k + 2), permConjugate ((Fin.cons s t : Fin (k + 2) → P) i) M) = _
          rw [Fin.sum_univ_succ, Fin.cons_zero, add_comm]
          simp only [Fin.cons_succ, S]
        simp_rw [split]
        rw [bp_apply, Nat.cast_succ (k + 1)]
        exact pair (S t) M ((k + 1 : ℕ) : ℝ) 1 (Q t) p (symS t) hM
          (rowS t) hrow (hQ t) hp
      simp_rw [inner]
      rw [av_map, av_map, hmean, bp_apply, Function.iterate_succ_apply']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  simpa [expectedCharpoly, av, S, mulX] using aux k
