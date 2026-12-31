import OMAReductions.R_minc_lieb_permanental_dominance_conjecture_R1

/-!
# Lieb's general subgroup inequality on the zero-sum face

-- Credit: @iKzN
-- Source: https://yair-lavi.com/mincs-list/conjecture-42/
-- Parent: @PaulClark4AWC, PR #353920.
-- Related: G. W. Soules, An approach to the permanental-dominance conjecture
-- (1994), https://doi.org/10.1016/0024-3795(94)90117-1, treats a related
-- zero-row-sum reduction for the real permanent-on-top problem.

For a fixed complex character and dimension, decompose all permutation
monomials at once into a singular term and a term with fewer off-diagonal
nonzeros (a one-coordinate PSD split, H1). A kernel vector can be perturbed
to full support by a small congruence, then diagonal congruence makes that
vector constant. Finally add a small multiple of a fixed Gram matrix to
make the kernel exactly the constants. H2 is the remaining dominance
inequality for this smaller class. No induction on the subgroup is needed.
-/

open Matrix Finset Filter
open scoped Topology
open OMA.S_minc_lieb_permanental_dominance_conjecture
namespace OMA.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1
variable {n : ℕ}

private lemma congr_psd {A : Matrix (Fin n) (Fin n) ℂ} (ha : IsHermitianPSD A)
    (T : Matrix (Fin n) (Fin n) ℂ) : IsHermitianPSD (Tᴴ * A * T) := by
  refine ⟨isHermitian_conjTranspose_mul_mul T ha.1,fun x => ?_⟩
  simpa only [star_mulVec,dotProduct_mulVec,vecMul_vecMul] using ha.2 (T *ᵥ x)

private lemma extend_zero (F : Matrix (Fin n) (Fin n) ℂ → ℝ) (cf : Continuous F)
    (h : ∀ X, IsHermitianPSD X → X *ᵥ (fun _ => 1) = 0 →
      (∀ x : Fin n → ℂ, X *ᵥ x = 0 → ∀ i j, x i = x j) → 0 ≤ F X)
    (A) (ha : IsHermitianPSD A) (hz : A *ᵥ (fun _ => 1) = 0) (k : Fin n) : 0 ≤ F A := by
  let D := (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.of (fun _ j => if j = k then 1 else 0)
  have dx (x : Fin n → ℂ) (i : Fin n) : (D *ᵥ x) i = x i - x k := by
    unfold D
    rw [sub_mulVec,one_mulVec]
    simp [mulVec,dotProduct,ite_mul]
  have dz : D *ᵥ (fun _ => 1) = 0 := by ext i; simp [dx]
  let B (s : ℝ) := A + (s:ℂ) • (Dᴴ * D)
  have b0 : B 0 = A := by simp [B]
  have c : Continuous (fun s => F (B s)) := cf.comp (show Continuous B by unfold B; fun_prop)
  have lim : Tendsto (fun s => F (B s)) (𝓝[>] 0) (𝓝 (F A)) := by
    rw [← b0]
    exact c.continuousWithinAt
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have q (x : Fin n → ℂ) : (star x ⬝ᵥ (B s *ᵥ x)).re =
      (star x ⬝ᵥ (A *ᵥ x)).re + s * ∑ i, Complex.normSq ((D *ᵥ x) i) := by
    have e : star x ⬝ᵥ ((Dᴴ * D) *ᵥ x) = star (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by
      rw [← mulVec_mulVec,dotProduct_mulVec,star_mulVec]
    simp only [B,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,e,smul_eq_mul]
    have eq : star (D *ᵥ x) ⬝ᵥ (D *ᵥ x) =
        ((∑ i, Complex.normSq ((D *ᵥ x) i) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum,dotProduct,Pi.star_apply,Complex.normSq_eq_conj_mul_self,
        Complex.star_def]
    rw [eq]
    simp
  apply h
  · refine ⟨?_,fun x => ?_⟩
    · change (A + (s:ℂ) • (Dᴴ * D))ᴴ = _
      simp [B,ha.1.eq]
    rw [q]
    exact add_nonneg (ha.2 x) (mul_nonneg hs.le (sum_nonneg fun _ _ => Complex.normSq_nonneg _))
  · simp [B,add_mulVec,smul_mulVec,hz,← mulVec_mulVec,dz]
  · intro x ex i j
    have eq := q x
    rw [ex,dotProduct_zero,Complex.zero_re] at eq
    have ez (l) : (D *ᵥ x) l = 0 := by
      by_contra ne
      have pos := sum_pos' (s := univ) (f := fun i => Complex.normSq ((D *ᵥ x) i))
        (fun _ _ => Complex.normSq_nonneg _) ⟨l,mem_univ _,Complex.normSq_pos.mpr ne⟩
      exact (add_pos_of_nonneg_of_pos (ha.2 x) (mul_pos hs pos)).ne eq
    exact (sub_eq_zero.mp ((dx x i).symm.trans (ez i))).trans
      (sub_eq_zero.mp ((dx x j).symm.trans (ez j))).symm

private lemma extend_kernel (F : Matrix (Fin n) (Fin n) ℂ → ℝ) (cf : Continuous F)
    (diag : ∀ X (d : Fin n → ℂ), (∀ i, d i ≠ 0) →
      0 ≤ F ((diagonal d)ᴴ * X * diagonal d) → 0 ≤ F X)
    (h : ∀ X, IsHermitianPSD X → X *ᵥ (fun _ => 1) = 0 → 0 ≤ F X)
    (A) (ha : IsHermitianPSD A) (v : Fin n → ℂ) (ne : v ≠ 0) (hv : A *ᵥ v = 0) :
    0 ≤ F A := by
  obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp ne
  let z : Fin n → ℂ := fun i => if v i = 0 then 1 else 0
  let d (s : ℝ) : Fin n → ℂ := fun i => v i + s * z i
  let T (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
    1 - Matrix.of fun i j => if j = k then (s:ℂ) * z i / v k else 0
  have move (s) : T s *ᵥ d s = v := by
    funext i
    unfold T
    rw [sub_mulVec,one_mulVec]
    simp [mulVec,dotProduct,d,z,hk,ite_mul]
  let B (s : ℝ) := (T s)ᴴ * A * T s
  have t0 : T 0 = 1 := by ext i j; simp [T]
  have b0 : B 0 = A := by simp [B,t0]
  have ct : Continuous T := by
    apply continuous_matrix
    intro i j
    simp only [T,Matrix.sub_apply,of_apply]
    split <;> fun_prop
  have c : Continuous (fun s => F (B s)) :=
    cf.comp (show Continuous B by unfold B; fun_prop)
  have lim : Tendsto (fun s => F (B s)) (𝓝[>] 0) (𝓝 (F A)) := by
    rw [← b0]
    exact c.continuousWithinAt
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have dn (i) : d s i ≠ 0 := by
    by_cases hi : v i = 0
    · simp [d,z,hi,hs.ne']
    · simp [d,z,hi]
  apply diag _ (d s) dn
  apply h _ (congr_psd (congr_psd ha (T s)) _)
  have aux : diagonal (d s) *ᵥ (fun _ => 1) = d s := by
    funext i
    simp [mulVec,dotProduct,diagonal_apply]
  rw [← mulVec_mulVec,aux,← mulVec_mulVec]
  simp [← mulVec_mulVec,move,hv]

private lemma scale_term (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (∏ i, ((diagonal d)ᴴ * A * diagonal d) i (σ i)) =
      (∏ i, (Complex.normSq (d i) : ℂ)) * (∏ i, A i (σ i)) := by
  simp only [diagonal_conjTranspose,mul_diagonal,diagonal_mul,prod_mul_distrib,
    Complex.normSq_eq_conj_mul_self,Complex.star_def,Pi.star_apply]
  rw [Equiv.prod_comp σ d]
  ring

private lemma preserve (G : Subgroup (Equiv.Perm (Fin n))) [Fintype ↥G] (χ : G → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    0 ≤ (χ 1 * perC ((diagonal d)ᴴ * A * diagonal d)).re -
      (generalizedMatrixFunction G χ ((diagonal d)ᴴ * A * diagonal d)).re →
    0 ≤ (χ 1 * perC A).re - (generalizedMatrixFunction G χ A).re := by
  let c := ∏ i, Complex.normSq (d i)
  have hc : 0 < c := prod_pos fun i _ => Complex.normSq_pos.mpr (hd i)
  let B := (diagonal d)ᴴ * A * diagonal d
  have hp : χ 1 * perC B = c * (χ 1 * perC A) := by
    rw [mul_left_comm]
    simp only [B,perC,scale_term,c,Complex.ofReal_prod,← mul_sum]
  have hg : generalizedMatrixFunction G χ B = c * generalizedMatrixFunction G χ A := by
    simp only [B,generalizedMatrixFunction,c,Complex.ofReal_prod,mul_sum,scale_term]
    exact sum_congr rfl fun σ _ => mul_left_comm _ _ _
  intro h
  change 0 ≤ (χ 1 * perC B).re - (generalizedMatrixFunction G χ B).re at h
  rw [hp,hg,Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_sub] at h
  exact nonneg_of_mul_nonneg_right h hc

private lemma peel_term (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (t : ℂ)
    (σ : Equiv.Perm (Fin n)) :
    let B := A - Matrix.single i i t
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k =>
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

private lemma diagonal_gap (G : Subgroup (Equiv.Perm (Fin n))) [Fintype ↥G] (χ : G → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (off : ∀ i j, i ≠ j → A i j = 0) :
    0 ≤ (χ 1 * perC A).re - (generalizedMatrixFunction G χ A).re := by
  have vanish (σ : Equiv.Perm (Fin n)) (ne : σ ≠ 1) : ∏ i, A i (σ i) = 0 := by
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! h
      exact ne (Equiv.ext h)
    exact prod_eq_zero (mem_univ i) (off i _ hi.symm)
  unfold perC generalizedMatrixFunction
  rw [sum_eq_single_of_mem (1 : Equiv.Perm (Fin n)) (mem_univ _) (fun σ _ h => vanish σ h),
      sum_eq_single_of_mem (1 : G) (mem_univ _) (fun σ _ h => by
        rw [vanish σ.val (fun e => h (Subtype.ext e)),mul_zero])]
  exact sub_nonneg.mpr le_rfl

/-- Remove one nonnegative diagonal pivot until a kernel appears, isolating the
pivot in a second PSD matrix. This is purely a statement about the PSD cone. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), IsHermitianPSD A → ∀ i : Fin n,
    ∃ t : ℂ, IsHermitianPSD (A - Matrix.single i i t) ∧
      (∃ x : Fin n → ℂ, x ≠ 0 ∧ (A - Matrix.single i i t) *ᵥ x = 0) ∧
      IsHermitianPSD (Matrix.of fun j k =>
        if j = i then (if k = i then t else 0) else (if k = i then 0 else A j k))

/-- The remaining dominance test has exactly the constants as its kernel. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))) [Fintype ↥G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (A : Matrix (Fin n) (Fin n) ℂ),
    IsHermitianPSD A → A *ᵥ (fun _ => 1) = 0 →
    (∀ x : Fin n → ℂ, A *ᵥ x = 0 → ∀ i j, x i = x j) →
    (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re ≥
      (generalizedMatrixFunction G (reprChar V ρ) A).re

theorem main : H1 → H2 → OMA.R_minc_lieb_permanental_dominance_conjecture_R1.H2 := by
  intro cut core n hn G _ V _ _ _ _ ρ A ha
  let χ := reprChar V ρ
  let F (X : Matrix (Fin n) (Fin n) ℂ) :=
    (χ 1 * perC X).re - (generalizedMatrixFunction G χ X).re
  have cf : Continuous F := by
    unfold F perC generalizedMatrixFunction
    fun_prop
  have center (X) (hx : IsHermitianPSD X) (hz : X *ᵥ (fun _ => 1) = 0) : 0 ≤ F X :=
    extend_zero F cf (fun Y hy z k => sub_nonneg.mpr (core n hn G V ρ Y hy z k))
      X hx hz ⟨0, by omega⟩
  have singular (X) (hx : IsHermitianPSD X) (v) (ne : v ≠ 0) (eh : X *ᵥ v = 0) : 0 ≤ F X :=
    extend_kernel F cf (preserve G χ) center X hx v ne eh
  let E (X : Matrix (Fin n) (Fin n) ℂ) :=
    univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ X p.1 p.2 ≠ 0
  have all (m : ℕ) (X) (hx : IsHermitianPSD X) (size : (E X).card ≤ m) : 0 ≤ F X := by
    induction m using Nat.strong_induction_on generalizing X with
    | h m ih =>
      by_cases off : ∀ i j, i ≠ j → X i j = 0
      · exact diagonal_gap G χ X off
      push Not at off
      obtain ⟨i,j,ne,nz⟩ := off
      obtain ⟨t,hb,⟨v,nv,hv⟩,hc⟩ := cut n X hx i
      let B := X - Matrix.single i i t
      let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r k =>
        if r = i then (if k = i then t else 0) else (if k = i then 0 else X r k)
      have smaller : E C ⊂ E X := by
        refine ⟨?_,fun h => ?_⟩
        · intro p hp
          obtain ⟨hu,neq,e⟩ := mem_filter.mp hp
          refine mem_filter.mpr ⟨hu,neq,fun eq => e ?_⟩
          by_cases h : p.1 = i
          · simp [C,h,show p.2 ≠ i by exact ne_of_ne_of_eq neq.symm h]
          · simp [C,h,eq]
        · have bad := h (show (i,j) ∈ E X from mem_filter.mpr ⟨mem_univ _,ne,nz⟩)
          exact (mem_filter.mp bad).2.2 (by simp [C,ne.symm])
      have c : 0 ≤ F C :=
        ih (E C).card (lt_of_lt_of_le (card_lt_card smaller) size) C hc le_rfl
      have b : 0 ≤ F B := singular B hb v nv hv
      have split (σ : Equiv.Perm (Fin n)) :
          (∏ r, X r (σ r)) = (∏ r, B r (σ r)) + ∏ r, C r (σ r) :=
        peel_term X i t σ
      have hp : perC X = perC B + perC C := by
        simp only [perC,split,sum_add_distrib]
      have hg : generalizedMatrixFunction G χ X =
          generalizedMatrixFunction G χ B + generalizedMatrixFunction G χ C := by
        simp only [generalizedMatrixFunction,split,mul_add,sum_add_distrib]
      have eq : F X = F B + F C := by
        unfold F
        rw [hp,hg,mul_add,Complex.add_re,Complex.add_re]
        ring
      rw [eq]
      exact add_nonneg b c
  exact sub_nonneg.mp (all _ A ha le_rfl)

end OMA.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1
