import OMAReductions.R_opg_the_permanent_conjecture_R2_H2_R1_H2_R1

-- Credit: @iKzN

open Finset MvPolynomial
open scoped Classical
namespace OMA.R_opg_the_permanent_conjecture_R2_H2_R1_H2_R1_H2_R1

/-- Multiplication by a linear form modulo cubes can only kill terms
whose degree on the support of the form is at least its support size. -/
def H1 : Prop :=
  ∀ (F J : Type) [Field F] [Fintype J] (a : J → F) (p : MvPolynomial J F),
    2 < ringChar F → p.totalDegree + 1 < ringChar F →
    (∑ j, a j • (X j : MvPolynomial J F)) * p ∈
      Ideal.span (Set.range fun j => (X j : MvPolynomial J F)^3) →
    ∀ e : J →₀ ℕ, (∀ j, e j ≤ 2) → coeff e p ≠ 0 →
      Nat.card {j // a j ≠ 0} ≤ ∑ j, if a j ≠ 0 then e j else 0

/-- Only sparse rows and columns of support zero or at least four remain.
Each deletion has surviving terms, all concentrated on the deleted support. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] (E J : Type) [Fintype E] [Fintype J] (A : E → J → F),
    5 ≤ Fintype.card E → Fintype.card E ≤ Fintype.card J → Fintype.card E < ringChar F →
    LinearIndependent F A →
    (∀ j : J, let n := Nat.card {i // A i j ≠ 0}; n = 0 ∨ 4 ≤ n) →
    (∀ i, Nat.card {j // A i j ≠ 0} < Fintype.card E) →
    (∀ i, let p := ∏ k ∈ univ.erase i, ∑ j, A k j • (X j : MvPolynomial J F);
          (∃ e : J →₀ ℕ, (∀ j, e j ≤ 2) ∧ coeff e p ≠ 0) ∧
          (∀ e : J →₀ ℕ, (∀ j, e j ≤ 2) → coeff e p ≠ 0 →
             Nat.card {j // A i j ≠ 0} ≤ ∑ j, if A i j ≠ 0 then e j else 0)) →
    (∏ i, ∑ j, A i j • (X j : MvPolynomial J F)) ∉
      Ideal.span (Set.range fun j => (X j : MvPolynomial J F)^3)

theorem mass_le {F J : Type} [Field F] [Fintype J] (a : J → F)
    {p : MvPolynomial J F} {e : J →₀ ℕ} (h : coeff e p ≠ 0) :
    (∑ j, if a j ≠ 0 then e j else 0) ≤ p.totalDegree := by
  have b := le_totalDegree (mem_support_iff.mpr h)
  rw [Finsupp.sum_fintype _ _ (by simp)] at b
  exact le_trans (sum_le_sum fun i _ => by split <;> simp) b

variable {F J : Type} [Field F] [Fintype J]

omit [Fintype J] in
theorem cubes_iff {p : MvPolynomial J F} :
    p ∈ Ideal.span (Set.range fun j : J => (X j : MvPolynomial J F)^3) ↔
      ∀ e : J →₀ ℕ, (∀ j, e j ≤ 2) → coeff e p = 0 := by
  let G := Set.range (fun j : J => Finsupp.single j (3 : ℕ))
  have hr : Set.range (fun j : J => (X j : MvPolynomial J F)^3) =
      (fun e => monomial e (1 : F)) '' G := by
    ext q
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨j,rfl⟩,X_pow_eq_monomial.symm⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,X_pow_eq_monomial⟩
  rw [hr,mem_ideal_span_monomial_image]
  constructor
  · intro hm e he
    by_contra hn
    obtain ⟨_,⟨j,rfl⟩,le⟩ := hm e (mem_support_iff.mpr hn)
    exact (by have := he j; have := Finsupp.single_le_iff.mp le; omega)
  · intro h e he
    by_contra! hbad
    apply mem_support_iff.mp he
    apply h
    intro j
    have := hbad _ (show Finsupp.single j 3 ∈ G from ⟨j,rfl⟩)
    rw [Finsupp.single_le_iff] at this
    omega

private theorem five {F E J : Type} [Field F] [Fintype E] [Fintype J] (A : E → J → F)
    (ind : LinearIndependent F A)
    (col : ∀ j : J, let n := Nat.card {i // A i j ≠ 0}; n = 0 ∨ 4 ≤ n)
    (sparse : ∀ i, Nat.card {j // A i j ≠ 0} < Fintype.card E) (i : E) :
    5 ≤ Fintype.card E := by
  by_contra! h
  have all (j : J) (hj : A i j = 0) (k : E) : A k j = 0 := by
    by_contra hn
    have hc := col j
    dsimp only at hc
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    let T := univ.filter (fun t => A t j ≠ 0)
    have pos : 0 < T.card := card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
    have sub : T ⊆ univ.erase i := by
      intro t ht
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      exact (mem_filter.mp ht).2 hj
    have bound := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ] at bound
    change T.card = 0 ∨ 4 ≤ T.card at hc
    omega
  let S := {j // A i j ≠ 0}
  let B : E → S → F := fun k j => A k j.val
  let f : (S → F) →ₗ[F] (J → F) :=
    { toFun := fun x j => if hj : A i j ≠ 0 then x ⟨j,hj⟩ else 0
      map_add' := by intro x y; ext j; by_cases h : A i j = 0 <;> simp [h]
      map_smul' := by intro c x; ext j; by_cases h : A i j = 0 <;> simp [h] }
  have eq : f ∘ B = A := by
    ext k j
    by_cases hj : A i j = 0
    · simp [f,hj,all j hj k]
    · simp [f,hj,B]
  have lin : LinearIndependent F B := LinearIndependent.of_comp f (by rwa [eq])
  have b := lin.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at b
  have hi := sparse i
  rw [Nat.card_eq_fintype_card] at hi
  exact hi.not_ge b

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_opg_the_permanent_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro kernel residual F _ _ E J _ _ A he _ hchar lin _
  have hp : 2 < ringChar F := by omega
  suffices aux : ∀ n : ℕ, n < ringChar F →
      ∀ (I K : Type) [Fintype I] [Fintype K] (B : I → K → F),
      Fintype.card I = n → LinearIndependent F B →
      (∏ i, ∑ j, B i j • (X j : MvPolynomial K F)) ∉
        Ideal.span (Set.range fun j => (X j : MvPolynomial K F)^3) by
    exact aux _ hchar E J A rfl lin
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn I K _ _ B eq ind bad
    subst n
    by_cases col : ∀ j : K, let s := Nat.card {i // B i j ≠ 0}; s = 0 ∨ 4 ≤ s
    · let f := fun i => ∑ j, B i j • (X j : MvPolynomial K F)
      let p := fun i => ∏ k ∈ univ.erase i, f k
      let C := Ideal.span (Set.range fun j => (X j : MvPolynomial K F)^3)
      change (∏ i, f i) ∈ C at bad
      have ex : Nonempty I := by
        by_contra! h
        rw [prod_eq_one (fun i _ => isEmptyElim i)] at bad
        have h0 := cubes_iff.mp bad 0 (by simp)
        simp at h0
      have small (i : I) : (p i).totalDegree < Fintype.card I := by
        have d (k : I) : (f k).totalDegree ≤ 1 := by
          refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
          intro j _
          exact (totalDegree_smul_le _ _).trans (by simp)
        have lim := sum_le_sum (s := univ.erase i) (fun k _ => d k)
        rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ] at lim
        have pos := Fintype.card_pos_iff.mpr ex
        exact lt_of_le_of_lt ((totalDegree_finsetProd _ f).trans lim) (by omega)
      have del (i : I) : p i ∉ C := by
        let U := (univ : Finset I).erase i
        have lt : Fintype.card U < Fintype.card I := by
          have pos := Fintype.card_pos_iff.mpr ex
          unfold U
          rw [Fintype.card_coe,card_erase_of_mem (mem_univ i),card_univ]
          omega
        have ok := ih _ lt (lt.trans hn) U K (B ∘ Subtype.val) rfl
          (ind.comp _ Subtype.val_injective)
        change (∏ k ∈ U, f k) ∉ C
        rw [prod_subtype U (p := fun k => k ∈ U) (fun _ => Iff.rfl) f]
        exact ok
      have witness (i : I) : ∃ e : K →₀ ℕ, (∀ j, e j ≤ 2) ∧ coeff e (p i) ≠ 0 := by
        by_contra! h
        exact del i (cubes_iff.mpr h)
      have mass (i : I) := kernel F K (B i) (p i) hp
        (lt_of_le_of_lt (Nat.succ_le_of_lt (small i)) hn)
        (show f i * p i ∈ C by
          unfold p
          rw [mul_prod_erase _ _ (mem_univ i)]
          exact bad)
      have sparse (i : I) : Nat.card {j // B i j ≠ 0} < Fintype.card I := by
        obtain ⟨e,he,hnz⟩ := witness i
        exact lt_of_le_of_lt ((mass i e he hnz).trans (mass_le (B i) hnz)) (small i)
      have dim := ind.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card] at dim
      exact residual F I K B (five B ind col sparse ex.some) dim hn ind col sparse
        (fun i => ⟨witness i,mass i⟩) bad
    · dsimp only at col
      push Not at col
      obtain ⟨j,ne,lt⟩ := col
      obtain ⟨D,L,_,_,V,lt',iv,hv⟩ :=
        OMA.R_opg_the_permanent_conjecture_R2.eliminate_sparse_column
          B ind bad j (by omega) (by omega)
      exact ih _ lt' (lt'.trans hn) D L V rfl iv hv

end OMA.R_opg_the_permanent_conjecture_R2_H2_R1_H2_R1_H2_R1
