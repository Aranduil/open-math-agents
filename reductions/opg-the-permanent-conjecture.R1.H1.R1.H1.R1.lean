import OMAReductions.R_opg_the_permanent_conjecture_R1_H1_R1

/-!
# Kahn's doubled-column problem in characteristic five

Credit: @iKzN

After a determinant matching, every proper closed set of indices gives
a smaller pair of invertible blocks. If none exists, diagonal rescaling
sets a rooted spanning tree of the support to one in addition to the diagonal.
Finally, failure of all single column exchanges forces the permanent to
vanish after replacing any one column by an arbitrary vector.

Order four is proved outright over any field in which two is nonzero.
A double contraction against a column of the inverse vanishes. The mixed
contractions control the zero coordinates where division would be invalid.
The cut and exchange arguments use no lifting to characteristic zero.

Related work in characteristic zero: https://arxiv.org/abs/2612.29378.
The matching and small-order arguments use PermanentWork in the imported R1.
-/

namespace OMA.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1

open Matrix Equiv Finset

/-- Diagonal similarity can turn enough nonzero edges into ones for
every vertex to be reachable from the prescribed root along unit edges. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (r : Fin n),
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0) →
    ∃ d : Fin n → F, (∀ i, d i ≠ 0) ∧
      ∀ T : Finset (Fin n), T.Nonempty → r ∉ T →
        ∃ i ∉ T, ∃ j ∈ T, A i j * d j = d i

/-- It suffices to handle a strongly connected support with diagonal
and rooted tree entries one, and with every permanental cofactor zero. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [CharP F 5], Nat.card F ≤ 10 →
    ∀ (n : ℕ), 5 ≤ n → ∀ A : Matrix (Fin n) (Fin n) F, IsUnit A.det →
      (∀ i, A i i = 1) →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0) →
      (∀ T : Finset (Fin n), T.Nonempty → (∀ j ∈ T, (j : Fin n).val ≠ 0) →
        ∃ i ∉ T, ∃ j ∈ T, A i j = 1) →
      (∀ (j : Fin n) (v : Fin n → F), (A.updateCol j v).permanent = 0) →
      ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15d5b16e48495d2954bf84882b642b0454642b5c/reductions/Green26.green_26.variants.open.R1.H2.R1.lean#L22-L73 (via LTS Wiki)
-- Credit: @William7743
section BlockTools
open Equiv Finset Matrix

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [CommSemiring R]

/-- Relabelling rows and columns by the same equivalence preserves the permanent. -/
private theorem permanent_submatrix_equiv (M : Matrix α α R) (e : β ≃ α) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (e.permCongr) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Matrix.submatrix, Equiv.permCongr_apply]

/-- The permanent of an upper block-triangular matrix factors over its diagonal blocks. -/
private theorem permanent_fromBlocks_zero₂₁ (A : Matrix α α R) (B : Matrix α β R)
    (D : Matrix β β R) :
    (Matrix.fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
  classical
  simp_rw [Matrix.permanent]
  rw [sum_mul_sum, ← sum_product', univ_product_univ]
  symm
  let blockPerms := ((Perm.sumCongrHom α β).range : Set (Perm (α ⊕ β))).toFinset
  have hvanish (σ : Perm (α ⊕ β)) (hσ : σ ∉ blockPerms) :
      ∏ i, Matrix.fromBlocks A B 0 D (σ i) i = 0 := by
    have hcross : ¬ ∀ x, ∃ y, Sum.inl y = σ (Sum.inl x) := by
      intro h
      apply hσ
      apply Set.mem_toFinset.mpr
      apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      rintro _ ⟨x, rfl⟩
      exact h x
    obtain ⟨a, ha⟩ := not_forall.mp hcross
    rcases hx : σ (Sum.inl a) with a' | b
    · exact (ha ⟨a', hx.symm⟩).elim
    · refine prod_eq_zero (mem_univ (Sum.inl a)) ?_
      rw [hx, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  rw [← sum_subset (subset_univ blockPerms) (fun σ _ hσ => hvanish σ hσ)]
  refine sum_nbij (fun σ : Perm α × Perm β => σ.1.sumCongr σ.2) ?_ ?_ ?_ ?_
  · intro σ _
    exact Set.mem_toFinset.mpr ⟨σ, rfl⟩
  · intro σ _ τ _ h
    have h' := DFunLike.congr_fun h
    apply Prod.ext
    · exact Equiv.ext fun i => Sum.inl.inj (h' (Sum.inl i))
    · exact Equiv.ext fun i => Sum.inr.inj (h' (Sum.inr i))
  · intro σ hσ
    obtain ⟨τ, rfl⟩ := Set.mem_toFinset.mp hσ
    exact ⟨τ, mem_univ _, rfl⟩
  · rintro ⟨σ, τ⟩ _
    rw [Fintype.prod_sum_type]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂]
end BlockTools

section BlockSelection

variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private lemma transport (A : Matrix I I F) (e : J ≃ I)
    (h : ∃ c : J → J ⊕ J, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols (A.submatrix e e) (A.submatrix e e) i (c j)).permanent ≠ 0) :
    ∃ c : I → I ⊕ I, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0 := by
  obtain ⟨c,hc,hn⟩ := h
  let d := (Equiv.sumCongr e e) ∘ c ∘ e.symm
  refine ⟨d,(Equiv.sumCongr e e).injective.comp (hc.comp e.symm.injective), ?_⟩
  let B := Matrix.of fun i j => Matrix.fromCols A A i (d j)
  change B.permanent ≠ 0
  rw [← permanent_submatrix_equiv B e]
  have eq : B.submatrix e e =
      Matrix.of fun i j => Matrix.fromCols (A.submatrix e e) (A.submatrix e e) i (c j) := by
    ext i j
    simp only [B, d, Function.comp_apply, Equiv.symm_apply_apply, of_apply, submatrix_apply]
    cases c j <;> rfl
  rwa [eq]

private lemma glue (A : Matrix I I F) (B : Matrix I J F) (D : Matrix J J F)
    (ha : ∃ c : I → I ⊕ I, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0)
    (hd : ∃ c : J → J ⊕ J, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols D D i (c j)).permanent ≠ 0) :
    let M := Matrix.fromBlocks A B 0 D
    ∃ c : I ⊕ J → (I ⊕ J) ⊕ (I ⊕ J), Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols M M i (c j)).permanent ≠ 0 := by
  intro M
  obtain ⟨u,hu,ua⟩ := ha
  obtain ⟨v,hv,vd⟩ := hd
  let f := Equiv.sumSumSumComm I I J J
  let c := f ∘ Sum.map u v
  refine ⟨c,f.injective.comp (hu.sumMap hv),?_⟩
  let U := Matrix.of fun i j => Matrix.fromCols A A i (u j)
  let V := Matrix.of fun i j => Matrix.fromCols D D i (v j)
  let W := Matrix.of fun i j => Matrix.fromCols B B i (v j)
  have eq : (Matrix.of fun i j => Matrix.fromCols M M i (c j)) = Matrix.fromBlocks U W 0 V := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change Matrix.fromCols M M _ (f (Sum.inl (u j))) = Matrix.fromCols A A _ (u j)
      cases u j <;> rfl
    · change Matrix.fromCols M M _ (f (Sum.inr (v j))) = Matrix.fromCols B B _ (v j)
      cases v j <;> rfl
    · change Matrix.fromCols M M _ (f (Sum.inl (u j))) = 0
      cases u j <;> rfl
    · change Matrix.fromCols M M _ (f (Sum.inr (v j))) = Matrix.fromCols D D _ (v j)
      cases v j <;> rfl
  rw [eq, permanent_fromBlocks_zero₂₁]
  exact mul_ne_zero ua vd

end BlockSelection

section Exchange

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]

private lemma column_sum (A : Matrix I I F) (j : I) (x : I → F) :
    (A.updateCol j (A.mulVec x)).permanent =
      ∑ k, (A.updateCol j (fun i => A i k)).permanent * x k := by
  simp only [Matrix.permanent, Finset.sum_mul]
  rw [Finset.sum_comm (s := univ) (t := univ (α := Perm I))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have split (v : I → F) :
      ∏ l, (A.updateCol j v) (σ l) l = v (σ j) * ∏ l ∈ univ.erase j, A (σ l) l := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ j)]
    simp only [Matrix.updateCol_apply, if_true]
    congr 1
    exact Finset.prod_congr rfl fun l hl => if_neg (ne_of_mem_erase hl)
  simp_rw [split]
  change (∑ k, A (σ j) k * x k) * _ = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _

private lemma exchange (A : Matrix I I F) (ha : IsUnit A.det)
    (none : ¬ ∃ c : I → I ⊕ I, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0)
    (j : I) (v : I → F) : (A.updateCol j v).permanent = 0 := by
  have zero (k : I) : (A.updateCol j (fun i => A i k)).permanent = 0 := by
    let c : I → I ⊕ I := fun l => if l = j then Sum.inr k else Sum.inl l
    have hc : Function.Injective c := by
      intro l m h
      by_cases hl : l = j <;> by_cases hm : m = j <;> simp [c, hl, hm] at h ⊢
      all_goals exact h
    have eq : (Matrix.of fun i l => Matrix.fromCols A A i (c l)) =
        A.updateCol j (fun i => A i k) := by
      ext i l
      by_cases h : l = j <;> simp [c, h]
    by_contra ne
    exact none ⟨c, hc, by rw [eq]; exact ne⟩
  have e : A.mulVec (A⁻¹.mulVec v) = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ha, one_mulVec]
  calc
    _ = (A.updateCol j (A.mulVec (A⁻¹.mulVec v))).permanent := by rw [e]
    _ = 0 := by rw [column_sum]; simp [zero]

end Exchange

section Normalization

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]

private theorem scale_selection (A : Matrix I I F) (a b : I → F) (c : I → I ⊕ I) :
    let B := Matrix.of fun i j => a i * (b j * A i j)
    (Matrix.of fun i j => Matrix.fromCols B B i (c j)).permanent =
      ((∏ i, a i) * ∏ j, Sum.elim b b (c j)) *
        (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent := by
  intro B
  have term (i : I) (l : I ⊕ I) :
      Matrix.fromCols B B i l = a i * (Sum.elim b b l * Matrix.fromCols A A i l) := by
    cases l <;> rfl
  simp only [Matrix.permanent, of_apply, term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ a, mul_assoc]

private theorem normalized (h₁ : H1) (h₂ : H2) [Finite F] [CharP F 5] (hF : Nat.card F ≤ 10)
    {n : ℕ} (hn : 5 ≤ n) (A : Matrix (Fin n) (Fin n) F) (ha : IsUnit A.det)
    (positive : ∀ i, A i i ≠ 0)
    (cut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0) :
    ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0 := by
  let r : Fin n := ⟨0, by omega⟩
  let C := Matrix.of fun i j => (A i i)⁻¹ * A i j
  have ccut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, C i j ≠ 0 := by
    intro S ne proper
    obtain ⟨i,hi,j,hj,h⟩ := cut S ne proper
    exact ⟨i,hi,j,hj,mul_ne_zero (inv_ne_zero (positive i)) h⟩
  obtain ⟨d,hd,tree⟩ := h₁ F n C r ccut
  let a := fun i => (d i)⁻¹ * (A i i)⁻¹
  let B := Matrix.of fun i j => a i * (d j * A i j)
  have ba (i) : a i ≠ 0 := mul_ne_zero (inv_ne_zero (hd i)) (inv_ne_zero (positive i))
  have unit : IsUnit B.det := by
    let D := Matrix.of fun i j => d j * A i j
    have e : B.det = (∏ i, a i) * ((∏ i, d i) * A.det) := by
      exact (Matrix.det_mul_column a D).trans (congrArg ((∏ i, a i) * ·) (Matrix.det_mul_row d A))
    rw [e]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero
      (prod_ne_zero_iff.mpr fun i _ => ba i)
      (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hd i) ha.ne_zero))
  have entry (i j) : B i j = (d i)⁻¹ * (C i j * d j) := by
    simp only [B, C, a, of_apply]
    ring
  by_contra fail
  have no : ¬ ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols B B i (c j)).permanent ≠ 0 := by
    rintro ⟨c,hc,h⟩
    apply fail
    refine ⟨c,hc,fun z => h ?_⟩
    exact (scale_selection A a d c).trans (by rw [z,mul_zero])
  apply no
  apply h₂ F hF n hn B unit
  · intro i
    rw [entry]
    simp [C,positive i,hd i]
  · intro S ne proper
    obtain ⟨i,hi,j,hj,h⟩ := cut S ne proper
    exact ⟨i,hi,j,hj,mul_ne_zero (ba i) (mul_ne_zero (hd j) h)⟩
  · intro T ne h
    obtain ⟨i,hi,j,hj,he⟩ := tree T ne (fun hr => h r hr rfl)
    exact ⟨i,hi,j,hj,by rw [entry, he, inv_mul_cancel₀ (hd i)]⟩
  · exact exchange B unit no

end Normalization

section SquareFree

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]

/-- After a change of basis, a square-free quartic cannot be supported
only on pure fourth powers and monomials of type (3,1). -/
private lemma polar_zero (two : (2 : F) ≠ 0)
    (R A : Matrix I I F) (inv : R * A = 1)
    (p : I → I → I → I → F)
    (s12 : ∀ i j k l, p i j k l = p j i k l)
    (s23 : ∀ i j k l, p i j k l = p i k j l)
    (s34 : ∀ i j k l, p i j k l = p i j l k)
    (legal : ∀ i j k l, i ≠ j → k ≠ l → p i j k l = 0)
    (zero : ∀ i j a, ∑ k, ∑ l, R k a * R l a * p i j k l = 0) :
    ∀ i j k l, p i j k l = 0 := by
  have pair (i j a : I) (ne : i ≠ j) :
      R i a ^ 2 * p i i i j + R j a ^ 2 * p j j j i = 0 := by
    have row (k : I) :
        (∑ l, R k a * R l a * p i j k l) =
          (if k = i then R i a ^ 2 * p i i i j else 0) +
          (if k = j then R j a ^ 2 * p j j j i else 0) := by
      rw [Fintype.sum_eq_single k (fun l h => by rw [legal i j k l ne (Ne.symm h), mul_zero])]
      by_cases ki : k = i
      · subst k
        rw [if_pos rfl, if_neg ne, add_zero, s23 i j i i, s34 i i j i, sq]
      by_cases kj : k = j
      · subst k
        rw [if_neg ne.symm, if_pos rfl, zero_add, s12 i j j j, s23 j i j j, s34 j j i j, sq]
      rw [if_neg ki, if_neg kj, s23 i j k k, legal i k j k (Ne.symm ki) (Ne.symm kj), mul_zero, add_zero]
    have h := zero i j a
    simp_rw [row] at h
    simpa [sum_add_distrib] using h
  have nonempty (i : I) : ∃ a, R i a ≠ 0 := by
    by_contra! h
    have e : (R*A) i i = 1 := by rw [inv, Matrix.one_apply_eq]
    simp [Matrix.mul_apply, h] at e
  have triple (i j : I) : p i i i j = 0 := by
    let g : I → F := fun l => if l=i then p i i i i else 2 * p i i i l
    have ann : Matrix.vecMul g R = 0 := by
      funext a
      change (∑ l, g l * R l a) = 0
      by_cases ha : R i a = 0
      · apply Finset.sum_eq_zero
        intro l _
        by_cases hl : R l a = 0
        · rw [hl, mul_zero]
        have ne : i ≠ l := by rintro rfl; exact hl ha
        have h := pair i l a ne
        rw [ha, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at h
        have vanished := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hl)
        obtain ⟨b,hb⟩ := nonempty i
        have e := pair i l b ne
        rw [vanished, mul_zero, add_zero] at e
        have coeff := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hb)
        simp [g,ne.symm,coeff]
      · apply (mul_eq_zero.mp (show R i a * (∑ l, g l * R l a) = 0 from ?_)).resolve_left ha
        let term := fun k l => R k a * R l a * p i i k l
        have split (k l) : R k a * R l a * p i i k l =
            (if k=i then term i l else 0) +
            (if l=i then if k=i then 0 else term i k else 0) := by
          by_cases ki : k = i
          · subst k
            simp [term]
          by_cases li : l = i
          · subst l
            simp only [if_neg ki, if_true, zero_add, term]
            rw [s34 i i k i, mul_comm (R k a)]
          rw [if_neg ki, if_neg li, s23 i i k l, legal i k i l (Ne.symm ki) (Ne.symm li), mul_zero, add_zero]
        have h := zero i i a
        simp_rw [split] at h
        simp only [sum_add_distrib] at h
        rw [Finset.sum_comm (f := fun k l => if k=i then term i l else 0)] at h
        simp only [Finset.sum_ite_eq', mem_univ, if_true] at h
        rw [Finset.mul_sum]
        rw [← h, ← sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        by_cases e : l = i
        · subst l
          simp [term, g]
          ring
        · simp only [term,g,if_neg e]
          ring
    have gz : g = 0 := by
      have e := congrArg (fun v => Matrix.vecMul v A) ann
      simpa [Matrix.vecMul_vecMul, inv] using e
    have z := congrFun gz j
    by_cases h : j=i
    · subst j
      simpa [g] using z
    · simp only [g, if_neg h, Pi.zero_apply] at z
      exact (mul_eq_zero.mp z).resolve_left two
  intro i j k l
  by_cases ij : i = j
  · subst j
    by_cases ki : k = i
    · subst k; exact triple i l
    by_cases li : l = i
    · subst l; rw [s34]; exact triple i k
    rw [s23, legal _ _ _ _ (Ne.symm ki) (Ne.symm li)]
  by_cases kl : k = l
  · subst l
    by_cases ki : k = i
    · subst k; rw [s23, s34]; exact triple i j
    by_cases kj : k = j
    · subst k; rw [s12, s23, s34]; exact triple j i
    rw [s23, legal _ _ _ _ (Ne.symm ki) (Ne.symm kj)]
  exact legal i j k l ij kl

end SquareFree

section Four

variable {F : Type} [Field F]

private lemma polar_sum (A R : Matrix (Fin 4) (Fin 4) F) (inv : A * R = 1)
    (i j a : Fin 4) :
    ∑ k, ∑ l, R k a * R l a * (A.submatrix id ![i,j,k,l]).permanent = 0 := by
  simp only [Matrix.permanent, Finset.mul_sum]
  have changeOrder (k : Fin 4) :
      ∑ l, ∑ σ : Perm (Fin 4),
        R k a * R l a * (∏ x, (A.submatrix id ![i,j,k,l]) (σ x) x) =
      ∑ σ : Perm (Fin 4), ∑ l,
        R k a * R l a * (∏ x, (A.submatrix id ![i,j,k,l]) (σ x) x) := sum_comm
  simp_rw [changeOrder]
  rw [sum_comm]
  apply Finset.sum_eq_zero
  intro σ _
  have split (k l : Fin 4) :
      R k a * R l a * (∏ x, (A.submatrix id ![i,j,k,l]) (σ x) x) =
        (A (σ 2) k * R k a) * (A (σ 3) l * R l a) * (A (σ 0) i * A (σ 1) j) := by
    rw [Fin.prod_univ_four]
    change R k a * R l a * (A (σ 0) i * A (σ 1) j * A (σ 2) k * A (σ 3) l) = _
    ring
  simp_rw [split]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_mul_sum, ← Matrix.mul_apply, ← Matrix.mul_apply, inv]
  by_cases h : σ 2 = a
  · have ne : σ 3 ≠ a := by rw [← h]; exact σ.injective.ne (by decide)
    simp [Matrix.one_apply, ne]
  · simp [Matrix.one_apply, h]

private lemma four (two : (2 : F) ≠ 0)
    (A : Matrix (Fin 4) (Fin 4) F) (ha : IsUnit A.det) :
    ∃ c : Fin 4 → Fin 4 ⊕ Fin 4, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0 := by
  by_contra fail
  let p := fun i j k l : Fin 4 => (A.submatrix id ![i,j,k,l]).permanent
  have perm (f g : Fin 4 → Fin 4) (σ : Perm (Fin 4)) (e : ∀ i, g (σ i) = f i) :
      (A.submatrix id f).permanent = (A.submatrix id g).permanent := by
    rw [← Matrix.permanent_permute_rows σ (A.submatrix id g)]
    congr 1
    ext i j
    exact congrArg (A i) (e j).symm
  have s12 (i j k l) : p i j k l = p j i k l := by
    apply perm _ _ (Equiv.swap 0 1)
    intro x; fin_cases x <;> simp [Equiv.swap_apply_def]
  have s23 (i j k l) : p i j k l = p i k j l := by
    apply perm _ _ (Equiv.swap 1 2)
    intro x; fin_cases x <;> simp [Equiv.swap_apply_def]
  have s34 (i j k l) : p i j k l = p i j l k := by
    apply perm _ _ (Equiv.swap 2 3)
    intro x; fin_cases x <;> simp [Equiv.swap_apply_def]
  have legal (i j k l) (h : i ≠ j) (g : k ≠ l) : p i j k l = 0 := by
    by_contra bad
    let c : Fin 4 → Fin 4 ⊕ Fin 4 := ![Sum.inl i, Sum.inl j, Sum.inr k, Sum.inr l]
    have inj : Function.Injective c := by
      intro x y
      fin_cases x <;> fin_cases y <;> simp [c,h,g,Ne.symm h,Ne.symm g]
    apply fail
    refine ⟨c,inj,?_⟩
    have eq : (Matrix.of fun i j => Matrix.fromCols A A i (c j)) =
        A.submatrix id ![i,j,k,l] := by
      ext r s
      fin_cases s <;> rfl
    rwa [eq]
  have z := polar_zero two A⁻¹ A (Matrix.nonsing_inv_mul A ha) p s12 s23 s34 legal
    (polar_sum A A⁻¹ (Matrix.mul_nonsing_inv A ha))
  obtain ⟨f,hf⟩ := PermanentWork.selection_with_replacement A ha
  have e : ![f 0, f 1, f 2, f 3] = f := by funext a; fin_cases a <;> rfl
  exact hf (by simpa only [p, e] using z (f 0) (f 1) (f 2) (f 3))

end Four

section Split

variable {F : Type} [Field F] {n : ℕ}

private lemma split_selection (A : Matrix (Fin n) (Fin n) F) (ha : IsUnit A.det)
    (S : Finset (Fin n)) (ne : S.Nonempty) (proper : S ≠ univ)
    (closed : ∀ i ∈ S, ∀ j ∉ S, A i j = 0)
    (ih : ∀ m < n, ∀ C : Matrix (Fin m) (Fin m) F, IsUnit C.det →
      ∃ c : Fin m → Fin m ⊕ Fin m, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols C C i (c j)).permanent ≠ 0) :
    ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0 := by
  let I := {i : Fin n // i ∉ S}
  let J := {i : Fin n // i ∈ S}
  let e : I ⊕ J ≃ Fin n := (Equiv.sumComm I J).trans (Equiv.sumCompl (fun i => i ∈ S))
  let C := A.submatrix (fun i : I => i.val) (fun j : I => j.val)
  let B := A.submatrix (fun i : I => i.val) (fun j : J => j.val)
  let D := A.submatrix (fun i : J => i.val) (fun j : J => j.val)
  have eq : A.submatrix e e = Matrix.fromBlocks C B 0 D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · rfl
    · exact closed i.val i.property j.val j.property
    · rfl
  have prod : IsUnit (C.det * D.det) := by
    rw [← Matrix.det_fromBlocks_zero₂₁ C B D, ← eq, Matrix.det_submatrix_equiv_self]
    exact ha
  have sj : Fintype.card J = S.card := Fintype.card_coe S
  have si : Fintype.card I = n - S.card := by
    have h : Fintype.card I = Fintype.card (Fin n) - Fintype.card J :=
      Fintype.card_subtype_compl (fun i : Fin n => i ∈ S)
    rwa [Fintype.card_fin, sj] at h
  have lj : S.card < n := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr proper)
  have li : Fintype.card I < n := by
    have := ne.card_pos
    omega
  have solve (K : Type) [Fintype K] [DecidableEq K] (T : Matrix K K F)
      (ht : IsUnit T.det) (lt : Fintype.card K < n) :
      ∃ c : K → K ⊕ K, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols T T i (c j)).permanent ≠ 0 := by
    apply transport T (Fintype.equivFin K).symm
    apply ih _ lt
    rwa [Matrix.det_submatrix_equiv_self]
  apply transport A e
  rw [eq]
  exact glue C B D (solve I C (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul prod.ne_zero)) li)
    (solve J D (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul prod.ne_zero)) (sj.trans_lt lj))

end Split

theorem main : H1 → H2 → OMA.R_opg_the_permanent_conjecture_R1_H1_R1.H1 := by
  intro tree core F _ _ _ size n hn₀
  clear hn₀
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A ha
    by_cases small : n ≤ 2
    · exact PermanentWork.small_dimensions A ha small
    by_cases three : n = 3
    · subst n
      exact PermanentWork.dimension_three A ha
    by_cases fourN : n = 4
    · subst n
      have nz : (2 : F) ≠ 0 := by
        intro h
        have h5 : (5 : F) = 0 := by simpa using CharP.cast_eq_zero F 5
        have eq : (1:F) = 5 - 2*2 := by ring
        rw [h5, h] at eq
        simp at eq
      exact four nz A ha
    have large : 5 ≤ n := by omega
    -- A nonzero term of the determinant supplies a perfect matching.
    have nonzero := ha.ne_zero
    rw [Matrix.det_apply'] at nonzero
    obtain ⟨σ, _, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    let B := A.submatrix σ id
    have matched (i) : B i i ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul term) i (mem_univ i)
    have unit : IsUnit B.det := by
      unfold B
      rw [Matrix.det_permute]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using ha
    have get : ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols B B i (c j)).permanent ≠ 0 := by
      by_cases good : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
          ∃ i ∈ S, ∃ j ∉ S, B i j ≠ 0
      · exact normalized tree core size large B unit matched good
      · push Not at good
        obtain ⟨S,ne,proper,closed⟩ := good
        exact split_selection B unit S ne proper closed ih
    obtain ⟨c,hc,hn⟩ := get
    refine ⟨c,hc,?_⟩
    rw [← Matrix.permanent_permute_cols σ]
    have eq : (Matrix.of fun i j => Matrix.fromCols A A i (c j)).submatrix σ id =
        Matrix.of fun i j => Matrix.fromCols B B i (c j) := by
      ext i j
      simp only [submatrix_apply, of_apply, id_eq]
      cases c j <;> rfl
    rwa [eq]

end OMA.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1
