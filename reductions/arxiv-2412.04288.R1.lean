import OMAStatements.S_arxiv_2412_04288

-- Reduction arxiv-2412.04288.R1 of Counter Example to a Strong Matroid Minor Conjecture
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2412_04288_R1

open OMA.S_arxiv_2412_04288

-- H1 (Open Characteristic-0 Frontier - Draisma Topological Matroid Minor Conjecture over Countable CharZero Type-0 Fields):
-- Restricts k to countable Type-0 fields of characteristic 0 (levelParams = []).
def H1 : Prop :=
  ∀ (k : Type) [Field k] [Countable k] [CharZero k]
    (chain : ℕ → Set (AffineInfiniteGrassmannian k)),
    Antitone chain → (∀ n, IsClosed (chain n) ∧ PermutationStable (chain n)) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → chain n = chain N

-- H2 (Open Positive-Characteristic Frontier - Draisma Topological Matroid Minor Conjecture over Countable CharP Type-0 Fields):
-- Restricts k to countable Type-0 fields of positive prime characteristic p (levelParams = []).
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (k : Type) [Field k] [Countable k] [CharP k p]
      (chain : ℕ → Set (AffineInfiniteGrassmannian k)),
      Antitone chain → (∀ n, IsClosed (chain n) ∧ PermutationStable (chain n)) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → chain n = chain N

section Helpers

universe u v

-- Part 1: Stage-extension maps and single-stage congruence modulo definingRelations

private def extendBy {m : ℕ} : (d : ℕ) → Coordinate m → Coordinate (m + d)
  | 0, s => s
  | d + 1, s => extendCoordinate (extendBy d s)

private def extendTo {m n : ℕ} (h : m ≤ n) (s : Coordinate m) : Coordinate n :=
  Nat.add_sub_of_le h ▸ extendBy (n - m) s

private lemma extendTo_refl {m : ℕ} (s : Coordinate m) :
    extendTo (le_refl m) s = s := by
  unfold extendTo
  generalize_proofs p
  revert p
  rw [Nat.sub_self]
  intro p
  rfl

private lemma extendTo_succ {m n : ℕ} (h : m ≤ n) (s : Coordinate m) :
    extendTo (Nat.le_succ_of_le h) s = extendCoordinate (extendTo h s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hsub1 : m + d - m = d := Nat.add_sub_cancel_left m d
  have hsub2 : m + d + 1 - m = d + 1 := by omega
  unfold extendTo
  generalize_proofs p1 p2
  revert p1 p2
  rw [hsub1, hsub2]
  intro p1 p2
  rfl

private lemma extendTo_step {m n : ℕ} (h : m + 1 ≤ n) (s : Coordinate m) :
    extendTo h (extendCoordinate s) = extendTo (Nat.le_of_succ_le h) s := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · obtain rfl : m = n := by omega
      rw [extendTo_refl, extendTo_succ le_rfl, extendTo_refl]
    · have hle : m + 1 ≤ n := Nat.le_of_lt_succ hlt
      rw [extendTo_succ hle, ih hle, ← extendTo_succ (Nat.le_of_succ_le hle)]

private noncomputable def extendStage {k : Type u} [Field k] (n : ℕ) :
    StagePolynomial k n →+* StagePolynomial k (n + 1) :=
  (MvPolynomial.rename (R := k) (extendCoordinate (n := n))).toRingHom

private noncomputable def extendStageTo {k : Type u} [Field k] {m n : ℕ} (h : m ≤ n) :
    StagePolynomial k m →+* StagePolynomial k n :=
  (MvPolynomial.rename (R := k) (extendTo h)).toRingHom

private lemma X_sub_extendBy_mem_span {k : Type u} [Field k] {m : ℕ} (d : ℕ) (s : Coordinate m) :
    (MvPolynomial.X ⟨m, s⟩ - MvPolynomial.X ⟨m + d, extendBy d s⟩ : AmbientPolynomial k) ∈
      Ideal.span (definingRelations k) := by
  induction d with
  | zero =>
    simp [extendBy]
  | succ d ih =>
    have hstep : (MvPolynomial.X ⟨m + d, extendBy d s⟩ -
        MvPolynomial.X ⟨m + d + 1, extendCoordinate (extendBy d s)⟩ : AmbientPolynomial k) ∈
        Ideal.span (definingRelations k) :=
      Ideal.subset_span (Or.inr ⟨m + d, extendBy d s, rfl⟩)
    have hadd := Ideal.add_mem _ ih hstep
    rw [sub_add_sub_cancel] at hadd
    exact hadd

private lemma X_sub_extendTo_mem_span {k : Type u} [Field k] {m n : ℕ} (h : m ≤ n)
    (s : Coordinate m) :
    (MvPolynomial.X ⟨m, s⟩ - MvPolynomial.X ⟨n, extendTo h s⟩ : AmbientPolynomial k) ∈
      Ideal.span (definingRelations k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have heq : extendTo (Nat.le_add_right m d) s = extendBy d s := by
    unfold extendTo
    generalize_proofs p
    revert p
    rw [Nat.add_sub_cancel_left]
    intro p
    rfl
  rw [heq]
  exact X_sub_extendBy_mem_span d s

private lemma ambient_congruent_single_stage {k : Type u} [Field k]
    (f : AmbientPolynomial k) (bound : ℕ) :
    ∃ (M : ℕ) (_ : bound ≤ M) (fM : StagePolynomial k M),
      f - liftStage M fM ∈ Ideal.span (definingRelations k) := by
  classical
  let M : ℕ := max bound (f.vars.sup Sigma.fst)
  have hbound : bound ≤ M := le_max_left _ _
  let pushM : AmbientPolynomial k →+* StagePolynomial k M :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun v =>
      if h : v.1 ≤ M then MvPolynomial.X (extendTo h v.2) else 0
  refine ⟨M, hbound, pushM f, ?_⟩
  let I : Ideal (AmbientPolynomial k) := Ideal.span (definingRelations k)
  let q : AmbientPolynomial k →+* AmbientPolynomial k ⧸ I := Ideal.Quotient.mk I
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hvar : ∀ v ∈ f.vars, q (MvPolynomial.X v) = q (liftStage M (pushM (MvPolynomial.X v))) := by
    intro v hv
    have hvM : v.1 ≤ M := le_trans (Finset.le_sup (f := Sigma.fst) hv) (le_max_right _ _)
    have hval : liftStage M (pushM (MvPolynomial.X v)) = MvPolynomial.X ⟨M, extendTo hvM v.2⟩ := by
      simp [pushM, hvM, liftStage]
    rw [hval]
    exact Ideal.Quotient.eq.mpr (X_sub_extendTo_mem_span hvM v.2)
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.monomial_eq]
  simp only [map_mul, Finsupp.prod, map_prod, map_pow]
  have hC : q (MvPolynomial.C (MvPolynomial.coeff d f)) =
      q (liftStage M (pushM (MvPolynomial.C (MvPolynomial.coeff d f)))) := by
    simp [pushM, liftStage]
  rw [hC]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have hv_mem : v ∈ f.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨d, hd, hv⟩
  rw [hvar v hv_mem]

-- Part 2: Schur-complement proof that genericMinors (n + 1) (extendStage n p) = 0

private lemma orderIsoOfFin_extendCoordinate_castSucc {n : ℕ} (s : Coordinate n) (r : Fin (n + 1)) :
    ((extendCoordinate s).val.orderIsoOfFin (extendCoordinate s).property.2 r.castSucc : ℤ) =
      (s.val.orderIsoOfFin s.property.2 r : ℤ) := by
  have hlt_all : ∀ x ∈ s.val, x < (n : ℤ) + 2 := by
    intro x hx
    have hlab := s.property.1 hx
    simp only [stageLabels, Finset.mem_union, Finset.mem_Icc] at hlab
    omega
  let e : Fin (n + 2) ≃o (extendCoordinate s).val :=
    { toFun := fun i =>
        Fin.lastCases
          ⟨(n : ℤ) + 2, Finset.mem_insert_self _ _⟩
          (fun j => ⟨(s.val.orderIsoOfFin s.property.2 j : ℤ),
            Finset.mem_insert_of_mem (s.val.orderIsoOfFin s.property.2 j).property⟩) i
      invFun := fun ⟨x, hx⟩ =>
        if h : x = (n : ℤ) + 2 then Fin.last (n + 1)
        else
          have hxs : x ∈ s.val := by
            rcases Finset.mem_insert.mp hx with rfl | hmem
            · exact absurd rfl h
            · exact hmem
          ((s.val.orderIsoOfFin s.property.2).symm ⟨x, hxs⟩).castSucc
      left_inv := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.lastCases_castSucc]
          have hne : (s.val.orderIsoOfFin s.property.2 j : ℤ) ≠ (n : ℤ) + 2 :=
            ne_of_lt (hlt_all _ (s.val.orderIsoOfFin s.property.2 j).property)
          rw [dif_neg hne]
          exact congrArg Fin.castSucc ((s.val.orderIsoOfFin s.property.2).symm_apply_apply j)
      right_inv := fun ⟨x, hx⟩ => by
        by_cases h : x = (n : ℤ) + 2
        · subst h
          simp
        · simp only [dif_neg h, Fin.lastCases_castSucc]
          ext
          simp
      map_rel_iff' := fun {a b} => by
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
        · simp
        · simp only [Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]
          constructor
          · intro hle
            have hle' : (n : ℤ) + 2 ≤ (s.val.orderIsoOfFin s.property.2 b' : ℤ) := hle
            have hlt := hlt_all _ (s.val.orderIsoOfFin s.property.2 b').property
            omega
          · intro hle
            exact absurd hle (not_le.mpr (Fin.castSucc_lt_last b'))
        · simp only [Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]
          constructor
          · intro _; exact Fin.le_last _
          · intro _; exact le_of_lt (hlt_all _ (s.val.orderIsoOfFin s.property.2 a').property)
        · simp only [Equiv.coe_fn_mk, Fin.lastCases_castSucc]
          rw [Fin.castSucc_le_castSucc_iff]
          exact (s.val.orderIsoOfFin s.property.2).map_rel_iff }
  have heq : (extendCoordinate s).val.orderIsoOfFin (extendCoordinate s).property.2 = e :=
    Subsingleton.elim _ _
  rw [heq]
  simp [e]

private lemma orderIsoOfFin_extendCoordinate_last {n : ℕ} (s : Coordinate n) :
    ((extendCoordinate s).val.orderIsoOfFin (extendCoordinate s).property.2 (Fin.last (n + 1)) : ℤ) =
      (n : ℤ) + 2 := by
  have hlt_all : ∀ x ∈ s.val, x < (n : ℤ) + 2 := by
    intro x hx
    have hlab := s.property.1 hx
    simp only [stageLabels, Finset.mem_union, Finset.mem_Icc] at hlab
    omega
  have hmem : (n : ℤ) + 2 ∈ (extendCoordinate s).val := Finset.mem_insert_self _ _
  let i := ((extendCoordinate s).val.orderIsoOfFin (extendCoordinate s).property.2).symm
    ⟨(n : ℤ) + 2, hmem⟩
  have hi_val : ((extendCoordinate s).val.orderIsoOfFin (extendCoordinate s).property.2 i : ℤ) =
      (n : ℤ) + 2 := by
    simp [i]
  have hi_last : i = Fin.last (n + 1) := by
    by_contra hne
    obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr hne
    rw [← hr, orderIsoOfFin_extendCoordinate_castSucc] at hi_val
    have hlt' := hlt_all _ (s.val.orderIsoOfFin s.property.2 r).property
    omega
  rw [← hi_last]
  exact hi_val

private lemma det_upper_unit_one {K : Type u} [CommRing K] {m : ℕ}
    (U : Matrix (Fin m) (Fin m) K)
    (hdiag : ∀ i, U i i = 1)
    (hupper : ∀ i j, j < i → U i j = 0) : U.det = 1 := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp [hdiag]
  · intro σ _ hne
    have hex : ∃ i : Fin m, i < σ i := by
      by_contra hall
      push Not at hall
      have hle : ∀ i : Fin m, (σ i).val ≤ i.val := fun i => hall i
      have hsum : ∑ i : Fin m, (σ i).val = ∑ i : Fin m, i.val :=
        Fintype.sum_equiv σ _ _ (fun _ => rfl)
      have heq : ∀ i : Fin m, (σ i).val = i.val := by
        intro i
        by_contra hne_i
        have hlt_i : (σ i).val < i.val := lt_of_le_of_ne (hle i) hne_i
        have hlt_sum : ∑ j : Fin m, (σ j).val < ∑ j : Fin m, j.val :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt_i⟩
        omega
      apply hne
      ext i
      exact heq i
    obtain ⟨i, hi⟩ := hex
    have hzero : ∏ j : Fin m, U (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hupper (σ i) i hi)
    rw [hzero, mul_zero]
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

private lemma genericMinors_extendStage {k : Type u} [Field k] (n : ℕ)
    (p : StagePolynomial k n) (hp : genericMinors n p = 0) :
    genericMinors (n + 1) (extendStage n p) = 0 := by
  let R := MvPolynomial (Fin (n + 2) × ℤ) k
  let K := FractionRing R
  let ιK : R →+* K := algebraMap R K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective R K
  let c : K := ιK (MvPolynomial.X (Fin.last (n + 1), (n : ℤ) + 2))
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hX0 : (MvPolynomial.X (Fin.last (n + 1), (n : ℤ) + 2) : R) = 0 :=
      hιK_inj (hc0.trans (map_zero ιK).symm)
    exact MvPolynomial.X_ne_zero _ hX0
  let A' : Fin (n + 1) × ℤ → K := fun ij =>
    (if ij.1 = 0 then c else 1) *
      (ιK (MvPolynomial.X (ij.1.castSucc, ij.2)) -
        ιK (MvPolynomial.X (ij.1.castSucc, (n : ℤ) + 2)) / c *
          ιK (MvPolynomial.X (Fin.last (n + 1), ij.2)))
  let ψ : MvPolynomial (Fin (n + 1) × ℤ) k →+* K :=
    MvPolynomial.eval₂Hom (ιK.comp MvPolynomial.C) A'
  have hcomp : ψ.comp (genericMinors n) = ιK.comp ((genericMinors (n + 1)).comp (extendStage n)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ψ, genericMinors, extendStage]
    · intro s
      simp only [RingHom.comp_apply, extendStage, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.rename_X, genericMinors, MvPolynomial.eval₂Hom_X']
      let M_in : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × ℤ) k) :=
        fun i j => MvPolynomial.X (i, (s.val.orderIsoOfFin s.property.2 j : ℤ))
      let M_out : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
        fun i j => MvPolynomial.X (i, ((extendCoordinate s).val.orderIsoOfFin
          (extendCoordinate s).property.2 j : ℤ))
      change ψ M_in.det = ιK M_out.det
      rw [RingHom.map_det ψ M_in, RingHom.map_det ιK M_out]
      let B : Matrix (Fin (n + 2)) (Fin (n + 2)) K := fun i r =>
        ιK (MvPolynomial.X (i, ((extendCoordinate s).val.orderIsoOfFin
          (extendCoordinate s).property.2 r : ℤ)))
      let U : Matrix (Fin (n + 2)) (Fin (n + 2)) K := fun i j =>
        if i = j then 1
        else if j = Fin.last (n + 1) then -(B i (Fin.last (n + 1)) / c)
        else 0
      have hU_det : U.det = 1 := by
        refine det_upper_unit_one U (fun i => by simp [U]) (fun i j hji => ?_)
        have hne : i ≠ j := ne_of_gt hji
        have hjlast : j ≠ Fin.last (n + 1) := ne_of_lt (lt_of_lt_of_le hji (Fin.le_last i))
        simp [U, hne, hjlast]
      have hUB_det : (U * B).det = B.det := by
        rw [Matrix.det_mul, hU_det, one_mul]
      have hUB_entry : ∀ (i r : Fin (n + 2)),
          (U * B) i r = if i = Fin.last (n + 1) then B (Fin.last (n + 1)) r
            else B i r - B i (Fin.last (n + 1)) / c * B (Fin.last (n + 1)) r := by
        intro i r
        rw [Matrix.mul_apply]
        by_cases hi : i = Fin.last (n + 1)
        · subst hi
          rw [if_pos rfl, Finset.sum_eq_single (Fin.last (n + 1))]
          · simp [U]
          · intro j _ hj
            simp [U, hj, Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hi]
          have hpair : ∑ j : Fin (n + 2), U i j * B j r =
              U i i * B i r + U i (Fin.last (n + 1)) * B (Fin.last (n + 1)) r := by
            rw [← Finset.sum_pair (f := fun j => U i j * B j r) hi]
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [U, Ne.symm hj.1, hj.2]
          rw [hpair]
          simp [U, hi]
          ring
      have hB_last_last : B (Fin.last (n + 1)) (Fin.last (n + 1)) = c := by
        dsimp only [B, c]
        rw [orderIsoOfFin_extendCoordinate_last]
      have hUB_last_col : ∀ i : Fin (n + 2),
          (U * B) i (Fin.last (n + 1)) = if i = Fin.last (n + 1) then c else 0 := by
        intro i
        rw [hUB_entry]
        by_cases hi : i = Fin.last (n + 1)
        · rw [if_pos hi, if_pos hi, hB_last_last]
        · rw [if_neg hi, if_neg hi, hB_last_last, div_mul_cancel₀ _ hc_ne, sub_self]
      have hdet_exp : (U * B).det =
          c * ((U * B).submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove).det := by
        rw [Matrix.det_succ_column (U * B) (Fin.last (n + 1)),
          Finset.sum_eq_single (Fin.last (n + 1))]
        · rw [hUB_last_col, if_pos rfl]
          have heven : (-1 : K) ^ ((Fin.last (n + 1) : ℕ) + (Fin.last (n + 1) : ℕ)) = 1 := by
            rw [← two_mul, pow_mul]
            norm_num
          rw [heven, one_mul]
        · intro i _ hi
          rw [hUB_last_col, if_neg hi, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
        (U * B).submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove
      have hM₀_entry : ∀ i r : Fin (n + 1),
          M₀ i r = ιK (MvPolynomial.X (i.castSucc, (s.val.orderIsoOfFin s.property.2 r : ℤ))) -
            ιK (MvPolynomial.X (i.castSucc, (n : ℤ) + 2)) / c *
              ιK (MvPolynomial.X (Fin.last (n + 1), (s.val.orderIsoOfFin s.property.2 r : ℤ))) := by
        intro i r
        simp only [M₀, Matrix.submatrix_apply, Fin.succAbove_last]
        rw [hUB_entry, if_neg (Fin.castSucc_ne_last i)]
        simp only [B, orderIsoOfFin_extendCoordinate_castSucc, orderIsoOfFin_extendCoordinate_last]
      have hLHS_mat :
          Matrix.of (fun i r : Fin (n + 1) =>
            ψ (MvPolynomial.X (i, (s.val.orderIsoOfFin s.property.2 r : ℤ)))) =
          M₀.updateRow 0 (c • M₀ 0) := by
        ext i r
        simp only [Matrix.of_apply, ψ, MvPolynomial.eval₂Hom_X', A', Matrix.updateRow_apply,
          Pi.smul_apply, smul_eq_mul, hM₀_entry]
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      have hLHS_det :
          (Matrix.of (fun i r : Fin (n + 1) =>
            ψ (MvPolynomial.X (i, (s.val.orderIsoOfFin s.property.2 r : ℤ))))).det =
          c * M₀.det := by
        rw [hLHS_mat, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      have hgoal_lhs : (ψ.mapMatrix M_in).det = c * M₀.det := hLHS_det
      have hgoal_rhs : (ιK.mapMatrix M_out).det = B.det := rfl
      rw [hgoal_lhs, hgoal_rhs, ← hUB_det, hdet_exp]
  have heval := RingHom.congr_fun hcomp p
  simp only [RingHom.comp_apply, hp, map_zero] at heval
  exact hιK_inj (by rw [← heval, map_zero])

private lemma genericMinors_extendStageTo {k : Type u} [Field k] {m n : ℕ} (h : m ≤ n)
    (p : StagePolynomial k m) (hp : genericMinors m p = 0) :
    genericMinors n (extendStageTo h p) = 0 := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm0
    have heq : extendStageTo (le_refl 0) p = p := by
      have hfun : (extendTo (le_refl 0) : Coordinate 0 → Coordinate 0) = id := by
        funext s; exact extendTo_refl s
      simp [extendStageTo, hfun]
    rwa [heq]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · have hfun : (extendTo (le_refl (n + 1)) : Coordinate (n + 1) → Coordinate (n + 1)) = id := by
        funext s; exact extendTo_refl s
      have heq : extendStageTo (le_refl (n + 1)) p = p := by
        simp [extendStageTo, hfun]
      rwa [heq]
    · have hle : m ≤ n := Nat.le_of_lt_succ hlt
      have hcomp : extendStageTo h p = extendStage n (extendStageTo hle p) := by
        have hfun : (extendTo h : Coordinate m → Coordinate (n + 1)) =
            extendCoordinate ∘ extendTo hle := by
          funext s; exact extendTo_succ hle s
        simp only [extendStageTo, extendStage, hfun, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_rename]
      rw [hcomp]
      exact genericMinors_extendStage n _ (ih hle)

-- Part 3: Permutation sign via Vandermonde determinant, permuteStage properties, and S_infty pullback

private lemma supportedOn_mono {g : Equiv.Perm ℤ} {m n : ℕ} (h : m ≤ n)
    (hg : SupportedOn g m) : SupportedOn g n := by
  intro i hi
  apply hg
  intro him
  apply hi
  simp only [stageLabels, Finset.mem_union, Finset.mem_Icc] at him ⊢
  omega

private lemma supportedOn_inv {g : Equiv.Perm ℤ} {n : ℕ} (hg : SupportedOn g n) :
    SupportedOn g⁻¹ n := by
  intro i hi
  have hgi := hg i hi
  exact (g.symm_apply_eq).mpr hgi.symm

private lemma perm_sign_eq_neg_one_pow_inversions {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ (Finset.univ.filter fun ij : Fin m × Fin m =>
        ij.1 < ij.2 ∧ σ ij.2 < σ ij.1).card := by
  let v : Fin m → ℤ := fun i => (i.val : ℤ)
  let P : Finset (Fin m × Fin m) := Finset.univ.filter fun ij => ij.1 < ij.2
  have hdet_eq : (Matrix.vandermonde (v ∘ σ)).det =
      (Equiv.Perm.sign σ : ℤ) * (Matrix.vandermonde v).det := by
    have hsub : Matrix.vandermonde (v ∘ σ) = (Matrix.vandermonde v).submatrix σ id := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute]
    simp
  have hprod_eq : ∀ f : Fin m → ℤ,
      (Matrix.vandermonde f).det = ∏ ij ∈ P, (f ij.2 - f ij.1) := by
    intro f
    rw [Matrix.det_vandermonde]
    have hbi : P = Finset.univ.biUnion fun i : Fin m => (Finset.Ioi i).map
        ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨i, j⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_Ioi]
      exact ⟨fun hij => ⟨i, j, hij, rfl⟩,
        by rintro ⟨a, b, hab, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hab⟩
    rw [hbi, Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_map]
      rfl
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro xy hxa hxb
      rcases Finset.mem_map.mp hxa with ⟨y₁, _, hy₁⟩
      rcases Finset.mem_map.mp hxb with ⟨y₂, _, hy₂⟩
      exact hab ((congrArg Prod.fst hy₁).trans (congrArg Prod.fst hy₂).symm)
  have hV_pos : 0 < (Matrix.vandermonde v).det := by
    rw [hprod_eq]
    refine Finset.prod_pos fun ij hij => ?_
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    exact sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hV_ne : (Matrix.vandermonde v).det ≠ 0 := ne_of_gt hV_pos
  have hsplit : (Matrix.vandermonde (v ∘ σ)).det =
      (-1 : ℤ) ^ (P.filter fun ij => σ ij.2 < σ ij.1).card *
      ∏ ij ∈ P, |(v (σ ij.2) - v (σ ij.1))| := by
    rw [hprod_eq]
    dsimp only [Function.comp_apply]
    have hterm : ∀ ij ∈ P,
        v (σ ij.2) - v (σ ij.1) =
          (if σ ij.2 < σ ij.1 then (-1 : ℤ) else 1) * |v (σ ij.2) - v (σ ij.1)| := by
      intro ij hij
      have hne : σ ij.1 ≠ σ ij.2 := σ.injective.ne (ne_of_lt (Finset.mem_filter.mp hij).2)
      by_cases hinv : σ ij.2 < σ ij.1
      · rw [if_pos hinv]
        have hneg : v (σ ij.2) - v (σ ij.1) < 0 := sub_neg.mpr (Nat.cast_lt.mpr hinv)
        rw [abs_of_neg hneg]; ring
      · rw [if_neg hinv]
        have hgt : σ ij.1 < σ ij.2 := lt_of_le_of_ne (not_lt.mp hinv) hne
        have hpos : 0 < v (σ ij.2) - v (σ ij.1) := sub_pos.mpr (Nat.cast_lt.mpr hgt)
        rw [abs_of_pos hpos, one_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have habs_eq : ∏ ij ∈ P, |v (σ ij.2) - v (σ ij.1)| = (Matrix.vandermonde v).det := by
    rw [hprod_eq]
    refine Finset.prod_bij
      (fun ij _ => if σ ij.1 < σ ij.2 then (σ ij.1, σ ij.2) else (σ ij.2, σ ij.1))
      ?_ ?_ ?_ ?_
    · intro ij hij
      have hne : σ ij.1 ≠ σ ij.2 := σ.injective.ne (ne_of_lt (Finset.mem_filter.mp hij).2)
      split_ifs with hlt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩
    · intro a ha b hb h
      have ha_lt : a.1 < a.2 := (Finset.mem_filter.mp ha).2
      have hb_lt : b.1 < b.2 := (Finset.mem_filter.mp hb).2
      split_ifs at h with h1 h2 h2
      · rcases Prod.mk.inj h with ⟨h1', h2'⟩
        exact Prod.ext (σ.injective h1') (σ.injective h2')
      · rcases Prod.mk.inj h with ⟨h1', h2'⟩
        have e1 : a.1 = b.2 := σ.injective h1'
        have e2 : a.2 = b.1 := σ.injective h2'
        omega
      · rcases Prod.mk.inj h with ⟨h1', h2'⟩
        have e1 : a.2 = b.1 := σ.injective h1'
        have e2 : a.1 = b.2 := σ.injective h2'
        omega
      · rcases Prod.mk.inj h with ⟨h1', h2'⟩
        exact Prod.ext (σ.injective h2') (σ.injective h1')
    · intro ab hab
      have hab_lt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
      have hne : σ⁻¹ ab.1 ≠ σ⁻¹ ab.2 := σ⁻¹.injective.ne (ne_of_lt hab_lt)
      by_cases hlt : σ⁻¹ ab.1 < σ⁻¹ ab.2
      · refine ⟨(σ⁻¹ ab.1, σ⁻¹ ab.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
        simp [hab_lt]
      · refine ⟨(σ⁻¹ ab.2, σ⁻¹ ab.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩, ?_⟩
        have hnot : ¬ ab.2 < ab.1 := not_lt.mpr (le_of_lt hab_lt)
        simp [hnot]
    · intro ij hij
      have hne : σ ij.1 ≠ σ ij.2 := σ.injective.ne (ne_of_lt (Finset.mem_filter.mp hij).2)
      split_ifs with hlt
      · have hpos : 0 ≤ v (σ ij.2) - v (σ ij.1) := sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt hlt))
        exact abs_of_nonneg hpos
      · have hgt : σ ij.2 < σ ij.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have hneg : v (σ ij.2) - v (σ ij.1) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr (le_of_lt hgt))
        rw [abs_of_nonpos hneg]; ring
  rw [habs_eq] at hsplit
  have hcancel : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (P.filter fun ij => σ ij.2 < σ ij.1).card :=
    mul_right_cancel₀ hV_ne (hdet_eq.symm.trans hsplit)
  rw [hcancel]
  congr 2
  ext ij
  simp [P]

private def sortingPerm {n : ℕ} (g : Equiv.Perm ℤ) (hg : SupportedOn g n) (s : Coordinate n) :
    Equiv.Perm (Fin (n + 1)) :=
  (s.val.orderIsoOfFin s.property.2).toEquiv.trans
    (({ toFun := fun x => ⟨g x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y => ⟨g⁻¹ y.val, by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.property
          have : g⁻¹ y.val = x := by rw [← hxy]; simp
          rwa [this]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp } : s.val ≃ (permuteCoordinate g hg s).val).trans
      ((permuteCoordinate g hg s).val.orderIsoOfFin (permuteCoordinate g hg s).property.2).symm.toEquiv)

private lemma sortingPerm_spec {n : ℕ} (g : Equiv.Perm ℤ) (hg : SupportedOn g n)
    (s : Coordinate n) (r : Fin (n + 1)) :
    ((permuteCoordinate g hg s).val.orderIsoOfFin (permuteCoordinate g hg s).property.2
      (sortingPerm g hg s r) : ℤ) =
    g (s.val.orderIsoOfFin s.property.2 r : ℤ) := by
  simp [sortingPerm]

private lemma inversions_eq_sign {k : Type u} [Field k] {n : ℕ} (g : Equiv.Perm ℤ)
    (hg : SupportedOn g n) (s : Coordinate n) :
    ((-1 : k) ^ (Finset.univ.filter fun ij : Fin (n + 1) × Fin (n + 1) =>
      ij.1 < ij.2 ∧ g (s.val.orderIsoOfFin s.property.2 ij.2) <
        g (s.val.orderIsoOfFin s.property.2 ij.1)).card) =
    ((Equiv.Perm.sign (sortingPerm g hg s) : ℤ) : k) := by
  have hfilter :
      (Finset.univ.filter fun ij : Fin (n + 1) × Fin (n + 1) =>
        ij.1 < ij.2 ∧ g (s.val.orderIsoOfFin s.property.2 ij.2) <
          g (s.val.orderIsoOfFin s.property.2 ij.1)) =
      (Finset.univ.filter fun ij : Fin (n + 1) × Fin (n + 1) =>
        ij.1 < ij.2 ∧ sortingPerm g hg s ij.2 < sortingPerm g hg s ij.1) := by
    ext ij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← sortingPerm_spec g hg s]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
    · exact ((permuteCoordinate g hg s).val.orderIsoOfFin _).lt_iff_lt.mp h2
    · exact ((permuteCoordinate g hg s).val.orderIsoOfFin _).lt_iff_lt.mpr h2
  rw [hfilter, perm_sign_eq_neg_one_pow_inversions]
  push_cast
  rfl

private lemma genericMinors_permuteStage {k : Type u} [Field k] {n : ℕ}
    (g : Equiv.Perm ℤ) (hg : SupportedOn g n) (f : StagePolynomial k n) :
    genericMinors n (permuteStage g hg f) =
      MvPolynomial.rename (Prod.map id g) (genericMinors n f) := by
  have hcomp : (genericMinors (k := k) n).comp (permuteStage g hg) =
      (MvPolynomial.rename (R := k) (Prod.map id g)).toRingHom.comp (genericMinors n) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [genericMinors, permuteStage]
    · intro s
      simp only [RingHom.comp_apply, permuteStage, genericMinors, MvPolynomial.eval₂Hom_X',
        map_mul, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      let ren : MvPolynomial (Fin (n + 1) × ℤ) k →+* MvPolynomial (Fin (n + 1) × ℤ) k :=
        (MvPolynomial.rename (R := k) (Prod.map id g)).toRingHom
      let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × ℤ) k) :=
        fun i j => MvPolynomial.X (i, (s.val.orderIsoOfFin s.property.2 j : ℤ))
      let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × ℤ) k) :=
        fun i j => MvPolynomial.X (i, ((permuteCoordinate g hg s).val.orderIsoOfFin
          (permuteCoordinate g hg s).property.2 j : ℤ))
      have hmat : ren.mapMatrix M₁ = M₂.submatrix id (sortingPerm g hg s) := by
        funext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
        change MvPolynomial.rename (Prod.map id g)
          (MvPolynomial.X (i, (s.val.orderIsoOfFin s.property.2 j : ℤ))) =
          MvPolynomial.X (i, ((permuteCoordinate g hg s).val.orderIsoOfFin
            (permuteCoordinate g hg s).property.2 (sortingPerm g hg s j) : ℤ))
        rw [MvPolynomial.rename_X, Prod.map_apply, id_eq, sortingPerm_spec]
      change MvPolynomial.C _ * M₂.det = ren M₁.det
      rw [RingHom.map_det ren M₁, hmat, Matrix.det_permute', inversions_eq_sign g hg s]
      simp
  exact RingHom.congr_fun hcomp f

private lemma permuteCoordinate_inv {n : ℕ} (g : Equiv.Perm ℤ) (hg : SupportedOn g n)
    (s : Coordinate n) :
    permuteCoordinate g⁻¹ (supportedOn_inv hg) (permuteCoordinate g hg s) = s := by
  apply Subtype.ext
  ext x
  simp [permuteCoordinate, Equiv.Perm.inv_def]

private lemma permuteStage_inv_comp {k : Type u} [Field k] {n : ℕ}
    (g : Equiv.Perm ℤ) (hg : SupportedOn g n) (f : StagePolynomial k n) :
    permuteStage g⁻¹ (supportedOn_inv hg) (permuteStage g hg f) = f := by
  have hcomp : (permuteStage (k := k) g⁻¹ (supportedOn_inv hg)).comp (permuteStage g hg) =
      RingHom.id (StagePolynomial k n) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [permuteStage]
    · intro s
      simp only [RingHom.comp_apply, permuteStage, MvPolynomial.eval₂Hom_X', map_mul,
        MvPolynomial.eval₂Hom_C, RingHom.id_apply]
      rw [← mul_assoc, ← map_mul, inversions_eq_sign g hg s,
        inversions_eq_sign g⁻¹ (supportedOn_inv hg) (permuteCoordinate g hg s)]
      have hperm_inv : sortingPerm g⁻¹ (supportedOn_inv hg) (permuteCoordinate g hg s) =
          (sortingPerm g hg s)⁻¹ := by
        apply Equiv.ext
        intro r
        have h1 := sortingPerm_spec g⁻¹ (supportedOn_inv hg) (permuteCoordinate g hg s) r
        have h2 := sortingPerm_spec g hg s ((sortingPerm g hg s)⁻¹ r)
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h2
        rw [permuteCoordinate_inv] at h1
        have h3 : (s.val.orderIsoOfFin s.property.2
            (sortingPerm g⁻¹ (supportedOn_inv hg) (permuteCoordinate g hg s) r) : ℤ) =
            (s.val.orderIsoOfFin s.property.2 ((sortingPerm g hg s)⁻¹ r) : ℤ) := by
          rw [h1, h2]
          exact g.symm_apply_apply _
        exact (s.val.orderIsoOfFin s.property.2).injective (Subtype.ext h3)
      rw [hperm_inv, map_inv]
      have hsign_sq : (((Equiv.Perm.sign (sortingPerm g hg s) : ℤ) : k) *
          ((((Equiv.Perm.sign (sortingPerm g hg s))⁻¹ : ℤˣ) : ℤ) : k)) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (sortingPerm g hg s)) with h | h <;> simp [h]
      rw [hsign_sq, map_one, one_mul, permuteCoordinate_inv]
  exact RingHom.congr_fun hcomp f

private lemma permuteCoordinate_extendCoordinate {n : ℕ} (g : Equiv.Perm ℤ) (hg : SupportedOn g n)
    (s : Coordinate n) :
    permuteCoordinate g (supportedOn_mono (Nat.le_succ n) hg) (extendCoordinate s) =
      extendCoordinate (permuteCoordinate g hg s) := by
  have hg_fix : g ((n : ℤ) + 2) = (n : ℤ) + 2 := by
    apply hg
    simp [stageLabels]
    omega
  apply Subtype.ext
  ext x
  simp only [permuteCoordinate, extendCoordinate, Finset.mem_map, Finset.mem_insert,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, rfl | hy, rfl⟩
    · left; exact hg_fix
    · right; exact ⟨y, hy, rfl⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨(n : ℤ) + 2, Or.inl rfl, hg_fix⟩
    · exact ⟨y, Or.inr hy, rfl⟩

private lemma inversions_extendCoordinate' {n : ℕ} (g : Equiv.Perm ℤ) (hg : SupportedOn g n)
    (s : Coordinate n) :
    (Finset.univ.filter fun ij : Fin (n + 2) × Fin (n + 2) =>
      ij.1 < ij.2 ∧
        g ((extendCoordinate s).val.orderIsoOfFin (extendCoordinate s).property.2 ij.2) <
        g ((extendCoordinate s).val.orderIsoOfFin (extendCoordinate s).property.2 ij.1)).card =
    (Finset.univ.filter fun ij : Fin (n + 1) × Fin (n + 1) =>
      ij.1 < ij.2 ∧
        g (s.val.orderIsoOfFin s.property.2 ij.2) <
        g (s.val.orderIsoOfFin s.property.2 ij.1)).card := by
  symm
  have hg_fix : g ((n : ℤ) + 2) = (n : ℤ) + 2 := by
    apply hg; simp [stageLabels]; omega
  have hg_lt : ∀ x ∈ s.val, g x < (n : ℤ) + 2 := by
    intro x hx
    have hmem : g x ∈ (permuteCoordinate g hg s).val := Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hlab := (permuteCoordinate g hg s).property.1 hmem
    simp only [stageLabels, Finset.mem_union, Finset.mem_Icc] at hlab
    omega
  refine Finset.card_bij (fun ij _ => (ij.1.castSucc, ij.2.castSucc)) ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
    refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hij.1, ?_⟩
    rw [orderIsoOfFin_extendCoordinate_castSucc, orderIsoOfFin_extendCoordinate_castSucc]
    exact hij.2
  · intro a _ b _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Fin.castSucc_injective _ h1) (Fin.castSucc_injective _ h2)
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have h1_ne : ij.1 ≠ Fin.last (n + 1) := ne_of_lt (lt_of_lt_of_le hij.1 (Fin.le_last ij.2))
    obtain ⟨i₁, hi₁⟩ := Fin.exists_castSucc_eq.mpr h1_ne
    have h2_ne : ij.2 ≠ Fin.last (n + 1) := by
      intro hlast
      rw [hlast, orderIsoOfFin_extendCoordinate_last, hg_fix, ← hi₁,
        orderIsoOfFin_extendCoordinate_castSucc] at hij
      have hlt := hg_lt _ (s.val.orderIsoOfFin s.property.2 i₁).property
      omega
    obtain ⟨i₂, hi₂⟩ := Fin.exists_castSucc_eq.mpr h2_ne
    refine ⟨(i₁, i₂), ?_, Prod.ext hi₁ hi₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hi₁, ← hi₂, Fin.castSucc_lt_castSucc_iff,
      orderIsoOfFin_extendCoordinate_castSucc, orderIsoOfFin_extendCoordinate_castSucc] at hij
    exact hij

private noncomputable def phiG {k : Type u} [Field k] (g : Equiv.Perm ℤ) (bound : ℕ)
    (hg : SupportedOn g bound) : AmbientPolynomial k →+* AmbientPolynomial k :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun v =>
    let M := max v.1 bound
    let sM := extendTo (le_max_left v.1 bound) v.2
    let hgM := supportedOn_mono (le_max_right v.1 bound) hg
    liftStage M (permuteStage g hgM (MvPolynomial.X sM))

private lemma phiG_liftStage_of_ge {k : Type u} [Field k] (g : Equiv.Perm ℤ) (bound : ℕ)
    (hg : SupportedOn g bound) {n : ℕ} (hn : bound ≤ n) (hstage : SupportedOn g n)
    (f : StagePolynomial k n) :
    phiG g bound hg (liftStage n f) = liftStage n (permuteStage g hstage f) := by
  have hcomp : (phiG (k := k) g bound hg).comp (liftStage n) =
      (liftStage n).comp (permuteStage g hstage) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [phiG, liftStage, permuteStage]
    · intro s
      have hmax : max n bound = n := max_eq_left hn
      simp only [RingHom.comp_apply, liftStage, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, phiG, MvPolynomial.eval₂Hom_X']
      generalize_proofs p1 p2
      revert p1 p2
      rw [hmax]
      intro p1 p2
      rw [extendTo_refl]
  exact RingHom.congr_fun hcomp f

private lemma phiG_mem_span_definingRelations {k : Type u} [Field k]
    (g : Equiv.Perm ℤ) (bound : ℕ) (hg : SupportedOn g bound)
    {r : AmbientPolynomial k} (hr : r ∈ definingRelations k) :
    phiG g bound hg r ∈ Ideal.span (definingRelations k) := by
  rcases hr with ⟨n, p, hmin, rfl⟩ | ⟨n, s, rfl⟩
  · let M := max n bound
    have hnM : n ≤ M := le_max_left n bound
    have hM : bound ≤ M := le_max_right n bound
    have hgM : SupportedOn g M := supportedOn_mono hM hg
    have hcomp : (phiG (k := k) g bound hg).comp (liftStage n) =
        (liftStage M).comp ((permuteStage g hgM).comp (extendStageTo hnM)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [phiG, liftStage, permuteStage, extendStageTo]
      · intro s
        simp [phiG, liftStage, extendStageTo, M]
    rw [← RingHom.comp_apply, hcomp, RingHom.comp_apply, RingHom.comp_apply]
    refine Ideal.subset_span (Or.inl ⟨M, permuteStage g hgM (extendStageTo hnM p), ?_, rfl⟩)
    rw [genericMinors_permuteStage, genericMinors_extendStageTo hnM p hmin, map_zero]
  · simp only [map_sub]
    by_cases hlt : n < bound
    · have hmax1 : max n bound = bound := max_eq_right (le_of_lt hlt)
      have hmax2 : max (n + 1) bound = bound := max_eq_right hlt
      have heq : phiG (k := k) g bound hg (MvPolynomial.X ⟨n, s⟩) =
          phiG (k := k) g bound hg (MvPolynomial.X ⟨n + 1, extendCoordinate s⟩) := by
        simp only [phiG, MvPolynomial.eval₂Hom_X']
        generalize_proofs p1 p2 p3 p4
        revert p1 p2 p3 p4
        rw [hmax1, hmax2]
        intro p1 p2 p3 p4
        rw [extendTo_step]
      rw [heq, sub_self]
      exact Ideal.zero_mem _
    · have hge : bound ≤ n := not_lt.mp hlt
      have hge1 : bound ≤ n + 1 := Nat.le_succ_of_le hge
      have hgn : SupportedOn g n := supportedOn_mono hge hg
      have hgn1 : SupportedOn g (n + 1) := supportedOn_mono hge1 hg
      have h1 : phiG (k := k) g bound hg (MvPolynomial.X ⟨n, s⟩) =
          liftStage n (permuteStage g hgn (MvPolynomial.X s)) := by
        have := phiG_liftStage_of_ge g bound hg hge hgn (MvPolynomial.X s : StagePolynomial k n)
        simpa [liftStage] using this
      have h2 : phiG (k := k) g bound hg (MvPolynomial.X ⟨n + 1, extendCoordinate s⟩) =
          liftStage (n + 1) (permuteStage g hgn1 (MvPolynomial.X (extendCoordinate s))) := by
        have := phiG_liftStage_of_ge g bound hg hge1 hgn1
          (MvPolynomial.X (extendCoordinate s) : StagePolynomial k (n + 1))
        simpa [liftStage] using this
      rw [h1, h2]
      simp only [permuteStage, MvPolynomial.eval₂Hom_X', map_mul, liftStage,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.rename_X]
      rw [inversions_extendCoordinate' g hgn s, permuteCoordinate_extendCoordinate g hgn s,
        ← mul_sub]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨n, permuteCoordinate g hgn s, rfl⟩))

private noncomputable def pullbackPoint {k : Type u} [Field k]
    (g : Equiv.Perm ℤ) (bound : ℕ) (hg : SupportedOn g bound)
    (y : AffineInfiniteGrassmannian k) : AffineInfiniteGrassmannian k :=
  ⟨PrimeSpectrum.comap (phiG g bound hg) y.val, fun r hr => by
    change phiG g bound hg r ∈ y.val.asIdeal
    have hspan : Ideal.span (definingRelations k) ≤ y.val.asIdeal :=
      Ideal.span_le.mpr y.property
    exact hspan (phiG_mem_span_definingRelations g bound hg hr)⟩

private lemma permutationRelates_pullbackPoint {k : Type u} [Field k]
    (g : Equiv.Perm ℤ) (bound : ℕ) (hg : SupportedOn g bound)
    (y : AffineInfiniteGrassmannian k) :
    PermutationRelates g bound y (pullbackPoint g bound hg y) := by
  intro n hn hstage f
  change phiG g bound hg (liftStage n f) ∈ y.val.asIdeal ↔
    liftStage n (permuteStage g hstage f) ∈ y.val.asIdeal
  rw [phiG_liftStage_of_ge g bound hg hn hstage f]

private lemma permutationRelates_symm {k : Type u} [Field k]
    {g : Equiv.Perm ℤ} {bound : ℕ} {x y : AffineInfiniteGrassmannian k}
    (hrel : PermutationRelates g bound x y) :
    PermutationRelates g⁻¹ bound y x := by
  intro n hn hstage_inv f
  have hstage : SupportedOn g n := by
    have h := supportedOn_inv hstage_inv
    simpa using h
  have h1 := hrel n hn hstage (permuteStage g⁻¹ hstage_inv f)
  have hcomp : permuteStage g hstage (permuteStage g⁻¹ hstage_inv f) = f := by
    have h := permuteStage_inv_comp g⁻¹ hstage_inv f
    simpa using h
  rw [hcomp] at h1
  exact h1.symm

-- Part 4: Functorial base change along any injective field hom phi : F ->+* k

private lemma genericMinors_map {F : Type v} {k : Type u} [Field F] [Field k]
    (φ : F →+* k) (n : ℕ) (p : StagePolynomial F n) :
    genericMinors n (MvPolynomial.map φ p) = MvPolynomial.map φ (genericMinors n p) := by
  have hcomp : (genericMinors n).comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp (genericMinors n) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [genericMinors]
    · intro s
      simp only [RingHom.comp_apply, MvPolynomial.map_X, genericMinors, MvPolynomial.eval₂Hom_X']
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × ℤ) F) :=
        fun i j => MvPolynomial.X (i, (s.val.orderIsoOfFin s.property.2 j : ℤ))
      change _ = (MvPolynomial.map φ) M.det
      rw [RingHom.map_det (MvPolynomial.map φ) M]
      congr 1
      funext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
      change MvPolynomial.X _ = (MvPolynomial.map φ) (MvPolynomial.X _)
      rw [MvPolynomial.map_X]
  exact RingHom.congr_fun hcomp p

private lemma permuteStage_map {F : Type v} {k : Type u} [Field F] [Field k]
    (φ : F →+* k) {n : ℕ} (g : Equiv.Perm ℤ) (hg : SupportedOn g n) (p : StagePolynomial F n) :
    permuteStage g hg (MvPolynomial.map φ p) = MvPolynomial.map φ (permuteStage g hg p) := by
  have hcomp : (permuteStage g hg).comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp (permuteStage g hg) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [permuteStage]
    · intro s
      simp [permuteStage]
  exact RingHom.congr_fun hcomp p

private lemma liftStage_map {F : Type v} {k : Type u} [Field F] [Field k]
    (φ : F →+* k) (n : ℕ) (p : StagePolynomial F n) :
    liftStage n (MvPolynomial.map φ p) = MvPolynomial.map φ (liftStage n p) := by
  have hcomp : (liftStage n).comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp (liftStage n) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [liftStage]
    · intro s
      simp [liftStage]
  exact RingHom.congr_fun hcomp p

private noncomputable def comapGrass {F : Type v} {k : Type u} [Field F] [Field k]
    (φ : F →+* k) (y : AffineInfiniteGrassmannian k) : AffineInfiniteGrassmannian F :=
  ⟨PrimeSpectrum.comap (MvPolynomial.map φ) y.val, fun r hr => by
    change MvPolynomial.map φ r ∈ y.val.asIdeal
    apply y.property
    rcases hr with ⟨n, p, hmin, rfl⟩ | ⟨n, s, rfl⟩
    · left
      refine ⟨n, MvPolynomial.map φ p, ?_, (liftStage_map φ n p).symm⟩
      rw [genericMinors_map, hmin, map_zero]
    · right
      exact ⟨n, s, by simp⟩⟩

private def descentIdeal {F : Type v} {k : Type u} [Field F] [Field k]
    (φ : F →+* k) (S : Set (AffineInfiniteGrassmannian k)) : Set (AmbientPolynomial F) :=
  {f | ∀ y ∈ S, MvPolynomial.map φ f ∈ y.val.asIdeal}

private def descentChain {F : Type v} {k : Type u} [Field F] [Field k]
    (φ : F →+* k) (chain : ℕ → Set (AffineInfiniteGrassmannian k)) (n : ℕ) :
    Set (AffineInfiniteGrassmannian F) :=
  {z | descentIdeal φ (chain n) ⊆ (z.val.asIdeal : Set (AmbientPolynomial F))}

private lemma descentChain_antitone {F : Type v} {k : Type u} [Field F] [Field k]
    (φ : F →+* k) {chain : ℕ → Set (AffineInfiniteGrassmannian k)} (hanti : Antitone chain) :
    Antitone (descentChain φ chain) := by
  intro m n hmn z hz f hf
  apply hz
  intro y hy
  exact hf y (hanti hmn hy)

private lemma descentChain_isClosed {F : Type v} {k : Type u} [Field F] [Field k]
    (φ : F →+* k) (chain : ℕ → Set (AffineInfiniteGrassmannian k)) (n : ℕ) :
    IsClosed (descentChain φ chain n) := by
  have heq : descentChain φ chain n =
      Subtype.val ⁻¹' PrimeSpectrum.zeroLocus (descentIdeal φ (chain n)) := by
    ext z
    rfl
  rw [heq]
  exact (PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtype_val

private lemma descentChain_permutationStable {F : Type v} {k : Type u} [Field F] [Field k]
    (φ : F →+* k) {S : Set (AffineInfiniteGrassmannian k)} (hstab : PermutationStable S) :
    PermutationStable {z : AffineInfiniteGrassmannian F |
      descentIdeal φ S ⊆ (z.val.asIdeal : Set (AmbientPolynomial F))} := by
  have hdir : ∀ (g : Equiv.Perm ℤ) (bound : ℕ) (x y : AffineInfiniteGrassmannian F),
      SupportedOn g bound → PermutationRelates g bound x y →
      descentIdeal φ S ⊆ (x.val.asIdeal : Set _) →
      descentIdeal φ S ⊆ (y.val.asIdeal : Set _) := by
    intro g bound x y hg hrel hx f hf
    obtain ⟨M, hboundM, fM, hcong⟩ := ambient_congruent_single_stage f bound
    have hstageM : SupportedOn g M := supportedOn_mono hboundM hg
    have hspan_y : Ideal.span (definingRelations F) ≤ y.val.asIdeal :=
      Ideal.span_le.mpr y.property
    have hmem_fM : liftStage M fM ∈ y.val.asIdeal → f ∈ y.val.asIdeal := by
      intro hM
      have hsub := hspan_y hcong
      have := y.val.asIdeal.add_mem hsub hM
      simpa using this
    apply hmem_fM
    rw [hrel M hboundM hstageM fM]
    apply hx
    intro w hw
    have hpull_rel := permutationRelates_pullbackPoint g bound hg w
    have hpull_mem : pullbackPoint g bound hg w ∈ S :=
      (hstab g bound w (pullbackPoint g bound hg w) hg hpull_rel).mp hw
    have hf_pull : MvPolynomial.map φ f ∈ (pullbackPoint g bound hg w).val.asIdeal :=
      hf _ hpull_mem
    have hcong_k : MvPolynomial.map φ f - liftStage M (MvPolynomial.map φ fM) ∈
        Ideal.span (definingRelations k) := by
      rw [liftStage_map, ← map_sub]
      have hmap_span : Ideal.map (MvPolynomial.map φ) (Ideal.span (definingRelations F)) ≤
          Ideal.span (definingRelations k) := by
        rw [Ideal.map_span]
        refine Ideal.span_mono ?_
        rintro _ ⟨r, hr, rfl⟩
        rcases hr with ⟨m, p, hmin, rfl⟩ | ⟨m, s, rfl⟩
        · left
          refine ⟨m, MvPolynomial.map φ p, ?_, (liftStage_map φ m p).symm⟩
          rw [genericMinors_map, hmin, map_zero]
        · right
          exact ⟨m, s, by simp⟩
      exact hmap_span (Ideal.mem_map_of_mem _ hcong)
    have hspan_pull : Ideal.span (definingRelations k) ≤
        (pullbackPoint g bound hg w).val.asIdeal :=
      Ideal.span_le.mpr (pullbackPoint g bound hg w).property
    have hfM_pull : liftStage M (MvPolynomial.map φ fM) ∈
        (pullbackPoint g bound hg w).val.asIdeal := by
      have hsub := hspan_pull hcong_k
      have := (pullbackPoint g bound hg w).val.asIdeal.sub_mem hf_pull hsub
      simpa using this
    have hperm_w := (hpull_rel M hboundM hstageM (MvPolynomial.map φ fM)).mp hfM_pull
    rwa [permuteStage_map, liftStage_map] at hperm_w
  intro g bound x y hg hrel
  exact ⟨hdir g bound x y hg hrel,
    hdir g⁻¹ bound y x (supportedOn_inv hg) (permutationRelates_symm hrel)⟩

-- Part 5: Countable subfield closure and downward Lowenheim-Skolem descent to Type 0

private lemma countable_subfield_closure {k : Type u} [Field k] {S : Set k} (hS : S.Countable) :
    Countable (Subfield.closure S) := by
  let step : Set k → Set k := fun A =>
    A ∪ {0, 1} ∪
      ((fun p : k × k => p.1 + p.2) '' (A ×ˢ A)) ∪
      ((fun p : k × k => p.1 * p.2) '' (A ×ˢ A)) ∪
      ((fun x : k => -x) '' A) ∪
      ((fun x : k => x⁻¹) '' A)
  let T : ℕ → Set k := Nat.rec S (fun _ A => step A)
  have hT_cnt : ∀ n, (T n).Countable := by
    intro n
    induction n with
    | zero => exact hS
    | succ n ih =>
      refine (((((ih.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))).union
        ((ih.prod ih).image _)).union
        ((ih.prod ih).image _)).union
        (ih.image _)).union
        (ih.image _))
  have hT_mono : ∀ {m n}, m ≤ n → T m ⊆ T n := by
    intro m n hmn
    induction n with
    | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm; exact Set.Subset.rfl
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact Set.Subset.rfl
      · exact (ih (Nat.le_of_lt_succ hlt)).trans fun x hx =>
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  let U : Set k := ⋃ n : ℕ, T n
  have hU_cnt : U.Countable := Set.countable_iUnion hT_cnt
  let K : Subfield k :=
    { carrier := U
      zero_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))⟩
      one_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr ?_)))⟩
        exact ⟨(a, b), ⟨hT_mono (le_max_left m n) hm, hT_mono (le_max_right m n) hn⟩, rfl⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr ?_))⟩
        exact ⟨(a, b), ⟨hT_mono (le_max_left m n) hm, hT_mono (le_max_right m n) hn⟩, rfl⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m + 1, Or.inl (Or.inr ⟨a, hm, rfl⟩)⟩
      inv_mem' := fun {a} ha => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m + 1, Or.inr ⟨a, hm, rfl⟩⟩ }
  have hsub : (Subfield.closure S : Set k) ⊆ U := by
    have hle : Subfield.closure S ≤ K :=
      Subfield.closure_le.mpr fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
    exact hle
  exact (hU_cnt.mono hsub).to_subtype

private lemma exists_separating_step {k : Type u} [Field k]
    {chain : ℕ → Set (AffineInfiniteGrassmannian k)}
    (hanti : Antitone chain) (hclosed : ∀ n, IsClosed (chain n))
    (hnostab : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → chain n = chain N) (N : ℕ) :
    ∃ (m : ℕ) (x : AffineInfiniteGrassmannian k) (f : AmbientPolynomial k),
      N ≤ m ∧ x ∈ chain m ∧ (∀ y ∈ chain (m + 1), f ∈ y.val.asIdeal) ∧ f ∉ x.val.asIdeal := by
  have hex_ne : ∃ n : ℕ, N ≤ n ∧ chain n ≠ chain N := by
    by_contra hall
    push Not at hall
    exact hnostab ⟨N, hall⟩
  obtain ⟨n, hNn, hne⟩ := hex_ne
  have hex_step : ∃ m : ℕ, N ≤ m ∧ chain (m + 1) ≠ chain m := by
    by_contra hall
    push Not at hall
    have hconst : ∀ d : ℕ, chain (N + d) = chain N := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, hall (N + d) (Nat.le_add_right N d), ih]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNn
    exact hne (hconst d)
  obtain ⟨m, hNm, hmne⟩ := hex_step
  have hsub : chain (m + 1) ⊆ chain m := hanti (Nat.le_succ m)
  have hex_x : ∃ x ∈ chain m, x ∉ chain (m + 1) := by
    by_contra hall
    push Not at hall
    exact hmne (Set.Subset.antisymm hsub hall)
  obtain ⟨x, hxm, hxn⟩ := hex_x
  have hcm := hclosed (m + 1)
  rw [isClosed_induced_iff] at hcm
  obtain ⟨Z, hZclosed, hZeq⟩ := hcm
  obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).mp hZclosed
  have hxnot : x.val ∉ PrimeSpectrum.zeroLocus S := by
    intro hxZ
    apply hxn
    rw [← hZeq]
    exact hxZ
  rw [PrimeSpectrum.mem_zeroLocus] at hxnot
  have hex_f : ∃ f ∈ S, f ∉ x.val.asIdeal := by
    by_contra hall
    push Not at hall
    exact hxnot hall
  obtain ⟨f, hfS, hfx⟩ := hex_f
  refine ⟨m, x, f, hNm, hxm, ?_, hfx⟩
  intro y hy
  rw [← hZeq] at hy
  exact hy hfS

private lemma lift_poly_over_subfield {k : Type u} [Field k] {S : Set k}
    (f : AmbientPolynomial k) (hf : ∀ d ∈ f.support, MvPolynomial.coeff d f ∈ S) :
    ∃ f₀ : AmbientPolynomial (Subfield.closure S),
      MvPolynomial.map (Subfield.closure S).subtype f₀ = f := by
  classical
  let f₀ : AmbientPolynomial (Subfield.closure S) :=
    ∑ d ∈ f.support, MvPolynomial.monomial d
      (if h : d ∈ f.support then ⟨MvPolynomial.coeff d f, Subfield.subset_closure (hf d h)⟩ else 0)
  refine ⟨f₀, ?_⟩
  simp only [f₀, map_sum, MvPolynomial.map_monomial]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [dif_pos hd]
  rfl

-- Converse certifying zero strengthening at universe 0
private theorem main_zero_implies_H1_H2
    (hmain : type_of% @OMA.S_arxiv_2412_04288.main.{0}) : H1 ∧ H2 :=
  ⟨fun k _ _ _ chain hanti hcs => hmain k chain hanti hcs,
   fun _ _ k _ _ _ chain hanti hcs => hmain k chain hanti hcs⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_04288.main := by
  intro h1 h2 k _ chain hanti hcs
  by_contra hnostab
  have hsep : ∀ N : ℕ, ∃ (m : ℕ) (x : AffineInfiniteGrassmannian k) (f : AmbientPolynomial k),
      N ≤ m ∧ x ∈ chain m ∧ (∀ y ∈ chain (m + 1), f ∈ y.val.asIdeal) ∧ f ∉ x.val.asIdeal :=
    fun N => exists_separating_step hanti (fun n => (hcs n).1) hnostab N
  choose mSeq xSeq fSeq hmSeq hxSeq hf_van hf_nmem using hsep
  let S : Set k := ⋃ N : ℕ, (fun d => MvPolynomial.coeff d (fSeq N)) '' ((fSeq N).support : Set _)
  have hS_cnt : S.Countable :=
    Set.countable_iUnion fun N => (Finset.countable_toSet _).image _
  let k₀ : Subfield k := Subfield.closure S
  have hk₀_cnt : Countable k₀ := countable_subfield_closure hS_cnt
  obtain ⟨fNat, hfNat⟩ := Countable.exists_injective_nat k₀
  let F : Type := Set.range fNat
  let e : k₀ ≃ F := Equiv.ofInjective fNat hfNat
  let _ : Field F := e.symm.field
  let _ : Countable F := inferInstance
  let eRing : F ≃+* k₀ := e.symm.ringEquiv
  let φ : F →+* k := k₀.subtype.comp eRing.toRingHom
  let chainF : ℕ → Set (AffineInfiniteGrassmannian F) := descentChain φ chain
  have hF_anti : Antitone chainF := descentChain_antitone φ hanti
  have hF_cs : ∀ n, IsClosed (chainF n) ∧ PermutationStable (chainF n) := fun n =>
    ⟨descentChain_isClosed φ chain n, descentChain_permutationStable φ (hcs n).2⟩
  have hF_stab : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → chainF n = chainF N := by
    obtain ⟨p, hp⟩ := CharP.exists F
    rcases eq_or_ne p 0 with rfl | hp0
    · have : CharZero F := CharP.charP_to_charZero F
      exact h1 F chainF hF_anti hF_cs
    · have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp0
      exact h2 p hp_prime F chainF hF_anti hF_cs
  obtain ⟨N, hN⟩ := hF_stab
  have hcoeff : ∀ d ∈ (fSeq N).support, MvPolynomial.coeff d (fSeq N) ∈ S := fun d hd =>
    Set.mem_iUnion.mpr ⟨N, d, hd, rfl⟩
  obtain ⟨f₀, hf₀⟩ := lift_poly_over_subfield (fSeq N) hcoeff
  let fF : AmbientPolynomial F := MvPolynomial.map eRing.symm.toRingHom f₀
  have hfF_map : MvPolynomial.map φ fF = fSeq N := by
    simp only [fF, φ, MvPolynomial.map_map]
    have hcomp : k₀.subtype.comp (eRing.toRingHom.comp eRing.symm.toRingHom) = k₀.subtype := by
      ext x
      simp [eRing]
    rw [← RingHom.comp_assoc] at *
    have hcomp' : (k₀.subtype.comp eRing.toRingHom).comp eRing.symm.toRingHom = k₀.subtype := by
      ext x
      simp [eRing]
    rw [hcomp']
    exact hf₀
  have hfF_ideal : fF ∈ descentIdeal φ (chain (mSeq N + 1)) := by
    intro y hy
    rw [hfF_map]
    exact hf_van N y hy
  let z : AffineInfiniteGrassmannian F := comapGrass φ (xSeq N)
  have hz_mem : z ∈ chainF (mSeq N) := by
    intro g hg
    exact hg (xSeq N) (hxSeq N)
  have hchain_eq : chainF (mSeq N + 1) = chainF (mSeq N) := by
    rw [hN (mSeq N + 1) (Nat.le_succ_of_le (hmSeq N)), hN (mSeq N) (hmSeq N)]
  have hz_mem1 : z ∈ chainF (mSeq N + 1) := by
    rwa [hchain_eq]
  have hfF_in_z : fF ∈ z.val.asIdeal := hz_mem1 hfF_ideal
  have hf_in_x : fSeq N ∈ (xSeq N).val.asIdeal := by
    rw [← hfF_map]
    exact hfF_in_z
  exact hf_nmem N hf_in_x

end OMA.R_arxiv_2412_04288_R1
