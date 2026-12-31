import OMAReductions.R_minc_marcus_block_permanent_inequality_R2

/-!
# Marcus's inequality on a singular face of the PSD cone

-- Credit: @iKzN
-- Parent: @bigdegenenergy, PR #377630. Statement by @JieMing-0625.
-- Uses the single-coordinate splitting idea of our PR #402741.
-- Source of the conjecture: https://yair-lavi.com/mincs-list/conjecture-9/

At fixed block count and size, it suffices to test singular matrices with a
nonempty partial sum of columns equal to zero. Only a strict inequality
under positive definiteness of all diagonal blocks remains. To see why,
the boundary pivot preserves that definiteness. Its companion has fewer
nonzero off-diagonal entries. Adding a small scalar identity to the
companion preserves its off-diagonal support, so induction and continuity
recover the weak inequality without any block definiteness assumption. Both permanents split with
the same two terms because the block products are permutation monomials.

H2 remains open. This is a reduction of the full inequality with its
equality clause, for every pair of sizes in the parent step.
-/

namespace OMA.R_minc_marcus_block_permanent_inequality_R2_H2_R1

open Matrix Finset
open OMA.S_minc_marcus_block_permanent_inequality (IsHermitianPSD IsHermitianPD block blockPermanentMatrix)

variable {m k : ℕ}

private lemma row_per {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    A.permanent = ∑ σ : Equiv.Perm ι, ∏ i, A i (σ i) := by
  rw [← permanent_transpose]
  rfl

private def bundle (σ : Equiv.Perm (Fin m)) (τ : Fin m → Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin m × Fin k) :=
  (Equiv.prodCongrRight τ).trans (Equiv.prodCongr σ (Equiv.refl _))

private lemma group_per (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) :
    (blockPermanentMatrix A).permanent =
      ∑ σ : Equiv.Perm (Fin m), ∑ τ : Fin m → Equiv.Perm (Fin k),
        ∏ p, A p (bundle σ τ p) := by
  rw [row_per]
  apply sum_congr rfl
  intro σ _
  change (∏ i, (block A i (σ i)).permanent) = _
  simp only [row_per]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro τ _
  rw [Fintype.prod_prod_type]
  rfl

private lemma independent_blocks (hk : 2 ≤ k)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (off : ∀ i j, i ≠ j → block A i j = 0) :
    A.permanent = (blockPermanentMatrix A).permanent := by
  let _ : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  have eq : blockPermanentMatrix A = diagonal (fun i => (block A i i).permanent) := by
    ext i j
    change (block A i j).permanent = _
    by_cases h : i = j
    · subst j; simp
    · simp [off i j h,h]
  rw [eq,permanent_diagonal,row_per]
  simp only [row_per]
  rw [Fintype.prod_sum]
  symm
  apply Fintype.sum_of_injective (fun τ : Fin m → Equiv.Perm (Fin k) => Equiv.prodCongrRight τ)
  · intro τ υ h
    funext i
    apply Equiv.ext
    intro a
    exact congrArg (fun e : Equiv.Perm (Fin m × Fin k) => (e (i,a)).2) h
  · intro σ h
    by_cases keep : ∀ p, (σ p).1 = p.1
    · exfalso
      let f (i : Fin m) (a : Fin k) := (σ (i,a)).2
      have inj (i : Fin m) : Function.Injective (f i) := by
        intro a b hab
        have he : σ (i,a) = σ (i,b) :=
          Prod.ext ((keep (i,a)).trans (keep (i,b)).symm) hab
        exact congrArg Prod.snd (σ.injective he)
      apply h
      refine ⟨fun i => Equiv.ofBijective (f i) ⟨inj i,Finite.injective_iff_surjective.mp (inj i)⟩,?_⟩
      apply Equiv.ext
      intro p
      exact Prod.ext (keep p).symm rfl
    · obtain ⟨p,hp⟩ := not_forall.mp keep
      exact prod_eq_zero (mem_univ p)
        (congrArg (fun X => X p.2 (σ p).2) (off p.1 (σ p).1 (Ne.symm hp)))
  · intro τ
    rw [Fintype.prod_prod_type]
    rfl

private lemma scale_term (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) (d : (Fin m × Fin k) → ℂ)
    (σ : Equiv.Perm (Fin m × Fin k)) :
    (∏ i, ((diagonal d)ᴴ * A * diagonal d) i (σ i)) =
      (∏ i, (Complex.normSq (d i) : ℂ)) * (∏ i, A i (σ i)) := by
  simp only [diagonal_conjTranspose,mul_diagonal,diagonal_mul,prod_mul_distrib,
    Complex.normSq_eq_conj_mul_self,Complex.star_def,Pi.star_apply]
  rw [Equiv.prod_comp σ d]
  ring

private lemma peel_term (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) (i : Fin m × Fin k) (t : ℂ)
    (σ : Equiv.Perm (Fin m × Fin k)) :
    let B := A - Matrix.single i i t
    let C : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ := Matrix.of fun j k =>
      if j = i then (if k = i then t else 0) else (if k = i then 0 else A j k)
    (∏ j, A j (σ j)) = (∏ j, B j (σ j)) + ∏ j, C j (σ j) := by
  intro B C
  have be : (∏ j ∈ univ.erase i, B j (σ j)) = ∏ j ∈ univ.erase i, A j (σ j) := by
    apply prod_congr rfl
    intro j hj
    simp [B,(mem_erase.mp hj).1.symm]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => B j (σ j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => C j (σ j)) (mem_univ i),be]
  by_cases hi : σ i = i
  · have ce : (∏ j ∈ univ.erase i, C j (σ j)) = ∏ j ∈ univ.erase i, A j (σ j) := by
      apply prod_congr rfl
      intro j hj
      have ne := (mem_erase.mp hj).1
      have q : σ j ≠ i := fun e => ne (σ.injective (e.trans hi.symm))
      simp [C,ne,q]
    rw [ce]
    simp [B,C,hi,sub_mul]
  · simp [B,C,hi,Ne.symm hi]

/-- A boundary pivot that preserves strict definiteness within every block.
The second matrix isolates the pivot coordinate. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ),
    IsHermitianPSD A → IsUnit A →
    (∃ i j : Fin m, i ≠ j ∧ block A i j ≠ 0) →
    ∃ (p : Fin m × Fin k) (t : ℂ),
      let B := A - Matrix.single p p t
      let C := Matrix.of fun r s =>
        if r = p then (if s = p then t else 0) else (if s = p then 0 else A r s)
      (∃ q, q ≠ p ∧ A p q ≠ 0) ∧ IsHermitianPSD B ∧
      (∃ x, x ≠ 0 ∧ B *ᵥ x = 0) ∧ (∀ i, IsHermitianPD (block B i i)) ∧ IsHermitianPSD C

/-- The outstanding test is strictly positive on singular matrices with
positive definite diagonal blocks. The kernel vector is an indicator. -/
def H2 : Prop :=
  ∀ (m k : ℕ), 2 ≤ m → 2 ≤ k → (m ≠ 2 ∨ k ≠ 2) →
    ∀ A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ,
      IsHermitianPSD A → (∀ i, IsHermitianPD (block A i i)) →
      ∀ S : Finset (Fin m × Fin k), S.Nonempty → (∀ i, ∑ j ∈ S, A i j = 0) →
        (blockPermanentMatrix A).permanent.re < A.permanent.re

section Boundary

private lemma change_psd {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ}
    (ha : IsHermitianPSD A) (T : Matrix ι ι ℂ) : IsHermitianPSD (Tᴴ * A * T) := by
  refine ⟨isHermitian_conjTranspose_mul_mul T ha.1,fun x => ?_⟩
  change 0 ≤ (star x ⬝ᵥ ((Tᴴ * A * T) *ᵥ x)).re
  have t : 0 ≤ (star (T *ᵥ x) ⬝ᵥ (A *ᵥ (T *ᵥ x))).re := ha.2 _
  simpa only [star_mulVec,dotProduct_mulVec,vecMul_vecMul] using t

private lemma change_pd {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (ha : IsHermitianPD A) (d : ι → ℂ) (hd : ∀ i, d i ≠ 0) :
    IsHermitianPD ((diagonal d)ᴴ * A * diagonal d) := by
  let T := diagonal d
  refine ⟨isHermitian_conjTranspose_mul_mul T ha.1,fun x hx => ?_⟩
  have nx : T *ᵥ x ≠ 0 := by
    intro h
    apply hx
    funext j
    have e := congrFun h j
    simpa [T,mulVec,dotProduct,diagonal_apply,ite_mul,hd] using e
  change 0 < (star x ⬝ᵥ ((Tᴴ * A * T) *ᵥ x)).re
  have t : 0 < (star (T *ᵥ x) ⬝ᵥ (A *ᵥ (T *ᵥ x))).re := ha.2 _ nx
  simpa only [star_mulVec,dotProduct_mulVec,vecMul_vecMul] using t

private lemma singular (h : H2) (hm : 2 ≤ m) (hk : 2 ≤ k) (sz : m ≠ 2 ∨ k ≠ 2)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (ha : IsHermitianPSD A) (pd : ∀ i, IsHermitianPD (block A i i))
    (v : Fin m × Fin k → ℂ) (nv : v ≠ 0) (hv : A *ᵥ v = 0) :
    (blockPermanentMatrix A).permanent.re < A.permanent.re := by
  let d := fun p => if v p = 0 then 1 else v p
  let S := univ.filter (fun p => v p ≠ 0)
  have hd (p) : d p ≠ 0 := by unfold d; split <;> simp [*]
  have ne : S.Nonempty := by
    obtain ⟨p,hp⟩ : ∃ p, v p ≠ 0 := Function.ne_iff.mp nv
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  let B := (diagonal d)ᴴ * A * diagonal d
  have entry (p q) : B p q = star (d p) * A p q * d q := by
    simp [B,diagonal_conjTranspose]
  have sums (p) : ∑ q ∈ S, B p q = 0 := by
    calc
      _ = star (d p) * (A *ᵥ v) p := by
        unfold S
        rw [sum_filter]
        simp only [mulVec,dotProduct,mul_sum]
        apply sum_congr rfl
        intro q _
        by_cases e : v q = 0 <;> simp [e,entry,d,mul_assoc]
      _ = 0 := by simp [hv]
  have posBlocks (i) : IsHermitianPD (block B i i) := by
    have e : block B i i = (diagonal (fun a => d (i,a)))ᴴ * block A i i *
        diagonal (fun a => d (i,a)) := by
      ext a b
      simp [block,entry,diagonal_conjTranspose]
    rw [e]
    exact change_pd (pd i) _ (fun a => hd (i,a))
  have th := h m k hm hk sz B (change_psd ha _) posBlocks S ne sums
  let r := ∏ p, Complex.normSq (d p)
  have pos : 0 < r := prod_pos fun p _ => Complex.normSq_pos.mpr (hd p)
  have ea : B.permanent = (r : ℂ) * A.permanent := by
    simp only [row_per,B,scale_term,r,Complex.ofReal_prod,mul_sum]
  have eb : (blockPermanentMatrix B).permanent = (r : ℂ) * (blockPermanentMatrix A).permanent := by
    simp only [group_per,B,scale_term,r,Complex.ofReal_prod,mul_sum]
  rw [ea,eb,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at th
  exact (mul_lt_mul_iff_right₀ pos).mp th

open Filter
open scoped Topology

private lemma shift {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (ha : IsHermitianPSD A) (s : ℝ) (hs : 0 < s) :
    IsHermitianPD (A + (s:ℂ) • (1 : Matrix ι ι ℂ)) := by
  refine ⟨?_,fun x nx => ?_⟩
  · change (A + (s:ℂ) • (1 : Matrix ι ι ℂ))ᴴ = _
    simp [ha.1.eq]
  have e : star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum,dotProduct,Pi.star_apply,Complex.normSq_eq_conj_mul_self,
      Complex.star_def]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp nx
  have pos := sum_pos' (s := univ) (f := fun i => Complex.normSq (x i))
    (fun _ _ => Complex.normSq_nonneg _) ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩
  change 0 < (star x ⬝ᵥ ((A + (s:ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x)).re
  simp only [add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,e,
    smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re]
  exact add_pos_of_nonneg_of_pos (ha.2 x) (mul_pos hs pos)

private noncomputable def edges (X : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) :=
  univ.filter fun p : (Fin m × Fin k) × (Fin m × Fin k) => p.1 ≠ p.2 ∧ X p.1 p.2 ≠ 0

private lemma weak (hk : 2 ≤ k) (X : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hx : IsHermitianPSD X)
    (strict : ∀ Y : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ, IsHermitianPSD Y →
      edges Y = edges X → (∃ i j, i ≠ j ∧ block Y i j ≠ 0) →
      (∀ i, IsHermitianPD (block Y i i)) →
      (blockPermanentMatrix Y).permanent.re < Y.permanent.re) :
    (blockPermanentMatrix X).permanent.re ≤ X.permanent.re := by
  let D (s : ℝ) := X + (s:ℂ) • (1 : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
  have d0 : D 0 = X := by simp [D]
  have cp : Continuous (fun s => (D s).permanent.re) := by
    simp only [row_per,D]
    fun_prop
  have cq : Continuous (fun s => (blockPermanentMatrix (D s)).permanent.re) := by
    simp only [group_per,D]
    fun_prop
  rw [← d0]
  refine le_of_tendsto_of_tendsto
    (cq.continuousWithinAt (s := Set.Ioi (0 : ℝ)))
    (cp.continuousWithinAt (s := Set.Ioi (0 : ℝ))) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  by_cases cross : ∃ i j, i ≠ j ∧ block (D s) i j ≠ 0
  · have pd : IsHermitianPD (D s) := shift hx s hs
    have ps : IsHermitianPSD (D s) := by
      refine ⟨pd.1,fun x => ?_⟩
      by_cases h : x = 0
      · simp [h]
      · exact (pd.2 x h).le
    have same : edges (D s) = edges X := by
      ext p
      simp only [edges,mem_filter]
      by_cases e : p.1 = p.2
      · simp [e]
      · simp [D,e]
    refine (strict _ ps same cross ?_).le
    intro i
    have sub : IsHermitianPSD (block X i i) := by
      refine ⟨hx.1.submatrix (fun j => (i,j)),fun x => ?_⟩
      let v : Fin m × Fin k → ℂ := fun r => if r.1 = i then x r.2 else 0
      have e : star v ⬝ᵥ (X *ᵥ v) = star x ⬝ᵥ ((block X i i) *ᵥ x) := by
        rw [dotProduct,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ i)]
        · simp [mulVec,v,block,dotProduct,Fintype.sum_prod_type,mul_ite]
        · intro j _ hj
          simp [v,hj]
      change 0 ≤ (star x ⬝ᵥ ((block X i i) *ᵥ x)).re
      rw [← e]
      exact hx.2 _
    have blk : block (D s) i i = block X i i + (s:ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
      ext a b
      simp [block,D,Matrix.one_apply]
    rw [blk]
    exact shift sub s hs
  · have off : ∀ i j, i ≠ j → block (D s) i j = 0 :=
      fun i j h => Classical.byContradiction fun e => cross ⟨i,j,h,e⟩
    exact (congrArg Complex.re (independent_blocks hk _ off)).symm.le

end Boundary

theorem main : H1 → H2 → OMA.R_minc_marcus_block_permanent_inequality_R2.H2 := by
  intro pivot test m k hm hk sz A ha
  have claim (n : ℕ) (X : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) (hx : IsHermitianPSD X) (size : (edges X).card ≤ n)
      (cross : ∃ i j, i ≠ j ∧ block X i j ≠ 0) (pdX : ∀ i, IsHermitianPD (block X i i)) :
      (blockPermanentMatrix X).permanent.re < X.permanent.re := by
    induction n using Nat.strong_induction_on generalizing X with
    | h n ih =>
      by_cases hu : IsUnit X
      · obtain ⟨p,t,⟨q,ne,nz⟩,hb,⟨v,nv,hv⟩,pd,hc⟩ := pivot m k X hx hu cross
        let B := X - Matrix.single p p t
        let C : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ := Matrix.of fun r s =>
          if r = p then (if s = p then t else 0) else (if s = p then 0 else X r s)
        have smaller : edges C ⊂ edges X := by
          refine ⟨?_,fun h => ?_⟩
          · intro u e
            obtain ⟨hu',neq,non⟩ := mem_filter.mp e
            refine mem_filter.mpr ⟨hu',neq,fun eq => non ?_⟩
            by_cases h : u.1 = p
            · simp [C,h,show u.2 ≠ p from ne_of_ne_of_eq neq.symm h]
            · simp [C,h,eq]
          · have bad := h (show (p,q) ∈ edges X from mem_filter.mpr ⟨mem_univ _,ne.symm,nz⟩)
            exact (mem_filter.mp bad).2.2 (by simp [C,ne])
        have c := weak hk C hc (fun Y hy e => ih (edges C).card
          (lt_of_lt_of_le (card_lt_card smaller) size) Y hy (by rw [e]))
        have b := singular test hm hk sz B hb pd v nv hv
        have split (σ : Equiv.Perm (Fin m × Fin k)) :
            (∏ r, X r (σ r)) = (∏ r, B r (σ r)) + ∏ r, C r (σ r) :=
          peel_term X p t σ
        have hp : X.permanent = B.permanent + C.permanent := by
          simp only [row_per,split,sum_add_distrib]
        have hg : (blockPermanentMatrix X).permanent =
            (blockPermanentMatrix B).permanent + (blockPermanentMatrix C).permanent := by
          simp only [group_per,split,sum_add_distrib]
        rw [hp,hg,Complex.add_re,Complex.add_re]
        exact add_lt_add_of_lt_of_le b c
      · have ni := mt mulVec_injective_iff_isUnit.mp hu
        unfold Function.Injective at ni
        push Not at ni
        obtain ⟨x,y,hxy,ne⟩ := ni
        exact singular test hm hk sz X hx pdX (x-y) (sub_ne_zero.mpr ne) (by simp [mulVec_sub,hxy])
  refine ⟨weak hk A ha (fun Y hy _ => claim _ Y hy le_rfl), fun pd => ⟨?_,?_⟩⟩
  · intro eq i j ne
    by_contra h
    exact (claim _ A ha le_rfl ⟨i,j,ne,h⟩ pd).ne eq.symm
  · intro off
    rw [independent_blocks hk A off]

end OMA.R_minc_marcus_block_permanent_inequality_R2_H2_R1
