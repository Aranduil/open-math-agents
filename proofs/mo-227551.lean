import OMAStatements.S_mo_227551

section
/- 用双曲基记录辛群的权重。q 取为一致化元的逆元，故范数大于一。 -/
noncomputable section
open scoped Classical
open OMA.S_mo_227551 Matrix
namespace Jac
abbrev Id (n : ℕ) := Fin n ⊕ Fin n
abbrev Sp (n : ℕ) (K : Type) [Field K] := Matrix.symplecticGroup (Fin n) K
abbrev V (n : ℕ) (K : Type) := Id n → K

variable {n : ℕ} {K : Type}
def ord : Id n → ℕ := Sum.elim (fun i => i.val) (fun i => 2*n - 1 - i.val)
def ht (d : Fin n → ℕ) (i : Fin n) := ∑ j ∈ Finset.Ici i, d j
def wt (d : Fin n → ℕ) : Id n → ℤ :=
  Sum.elim (fun i => (ht d i : ℤ)) (fun i => -(ht d i : ℤ))

section Field
variable [Field K]
def vec (v : V n K) : JacobiGroup n K := ⟨⟨v,0⟩,1⟩
def cen (n : ℕ) (t : K) : JacobiGroup n K := ⟨⟨0,t⟩,1⟩
def sp (g : Sp n K) : JacobiGroup n K := ⟨⟨0,0⟩,g⟩

def tor (q : K) (hq : q ≠ 0) (d : Fin n → ℕ) : Sp n K :=
  ⟨Matrix.diagonal (fun i => q ^ wt d i), by
    rw [show (fun i => q ^ wt d i) = Sum.elim (fun i => q ^ (ht d i : ℤ))
      (fun i => q ^ (-(ht d i : ℤ))) by funext i; cases i <;> rfl]
    rw [← Matrix.fromBlocks_diagonal, SymplecticGroup.fromBlocks_mem_iff]
    simp [Matrix.diagonal_mul_diagonal, hq]⟩
end Field

section Norm
variable [NontriviallyNormedField K]
def integral (g : Sp n K) := ∀ i j, ‖g.1 i j‖ ≤ 1
def near (r : ℝ) (g : Sp n K) :=
  ∀ i j, ‖g.1 i j - (1 : Matrix (Id n) (Id n) K) i j‖ ≤ r
def lat (v : V n K) := ∀ i, ‖v i‖ ≤ 1
def patch (r : ℝ) (x : JacobiGroup n K) :=
  lat x.left.vec ∧ ‖x.left.center‖ ≤ 1 ∧ near r x.right
def discrete (q : K) := 1 < ‖q‖ ∧ ∀ t : K, t ≠ 0 → ∃ i : ℤ, ‖t‖ = ‖q‖ ^ i
end Norm
end Jac
end
end

section
/- 取子群不动空间的正交投影。作用在具有开稳定子的向量上时，可用有限商上的平均计算投影。 -/
namespace OMA.S_mo_227551.Fixed

variable {G H : Type*} [Group G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

def fixedSpace (U : G →* (H →L[ℂ] H)) (L : Subgroup G) : Submodule ℂ H where
  carrier := {x | ∀ g ∈ L, U g x = x}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy g hg; simp [hx g hg, hy g hg]
  smul_mem' := by intro c x hx g hg; simp [hx g hg]

omit [CompleteSpace H] in
lemma fixedSpace_closed (U : G →* (H →L[ℂ] H)) (L : Subgroup G) :
    IsClosed (fixedSpace U L : Set H) := by
  have heq : (fixedSpace U L : Set H) = ⋂ g : L, {x | U g x = x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h g => h g g.property, fun h g hg => h ⟨g, hg⟩⟩
  rw [heq]
  exact isClosed_iInter fun g => isClosed_eq (U g).continuous continuous_id

instance fixedSpace_complete (U : G →* (H →L[ℂ] H)) (L : Subgroup G) :
    CompleteSpace (fixedSpace U L) := (fixedSpace_closed U L).completeSpace_coe

noncomputable def fixed (U : G →* (H →L[ℂ] H)) (L : Subgroup G) : H →L[ℂ] H :=
  (fixedSpace U L).starProjection

lemma fixed_isStarProjection (U : G →* (H →L[ℂ] H)) (L : Subgroup G) :
    IsStarProjection (fixed U L) := isStarProjection_starProjection

lemma fixed_apply_eq_self_iff (U : G →* (H →L[ℂ] H)) (L : Subgroup G) (x : H) :
    fixed U L x = x ↔ ∀ g ∈ L, U g x = x :=
  Submodule.starProjection_eq_self_iff

lemma mul_fixed (U : G →* (H →L[ℂ] H)) (L : Subgroup G) {g : G} (hg : g ∈ L) :
    U g * fixed U L = fixed U L := by
  ext x
  exact (Submodule.starProjection_apply_mem (fixedSpace U L) x) g hg

lemma fixed_mul (U : G →* (H →L[ℂ] H))
    (hU : ∀ g, star (U g) = U g⁻¹) (L : Subgroup G) {g : G} (hg : g ∈ L) :
    fixed U L * U g = fixed U L := by
  have h := congrArg star (mul_fixed U L (L.inv_mem hg))
  simpa only [star_mul, (fixed_isStarProjection U L).isSelfAdjoint.star_eq,
    hU, inv_inv] using h

lemma fixed_mem (U : G →* (H →L[ℂ] H)) (L : Subgroup G)
    (M : VonNeumannAlgebra H) (hM : ∀ g, U g ∈ M) : fixed U L ∈ M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff (fixed_isStarProjection U L) M).mpr
  intro T hT
  rw [show (fixed U L).range = fixedSpace U L from Submodule.range_starProjection _]
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx g hg
  change U g (T x) = T x
  calc
    U g (T x) = T (U g x) := DFunLike.congr_fun
      (VonNeumannAlgebra.mem_commutant_iff.mp hT (U g) (hM g)) x
    _ = T x := congrArg T (hx g hg)

lemma commute_starProjection_of_invariant (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (T : H →L[ℂ] H) (hT : ∀ x ∈ S, T x ∈ S)
    (hsT : ∀ x ∈ S, star T x ∈ S) :
    S.starProjection * T = T * S.starProjection := by
  have h₁ : S.starProjection * T * S.starProjection = T * S.starProjection := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (hT _ (S.starProjection_apply_mem x))
  have h₂ : S.starProjection * star T * S.starProjection = star T * S.starProjection := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (hsT _ (S.starProjection_apply_mem x))
  have h₃ := congrArg star h₂
  have h₄ : S.starProjection * T * S.starProjection = S.starProjection * T := by
    simpa only [star_mul, star_star, (isSelfAdjoint_starProjection S).star_eq, mul_assoc] using h₃
  exact h₄.symm.trans h₁

lemma commute_fixed (U : G →* (H →L[ℂ] H)) (L : Subgroup G) (T : H →L[ℂ] H)
    (hT : ∀ g ∈ L, U g * T = T * U g)
    (hsT : ∀ g ∈ L, U g * star T = star T * U g) :
    fixed U L * T = T * fixed U L := by
  apply commute_starProjection_of_invariant
  · intro x hx g hg
    calc
      U g (T x) = T (U g x) := DFunLike.congr_fun (hT g hg) x
      _ = T x := congrArg T (hx g hg)
  · intro x hx g hg
    calc
      U g (star T x) = star T (U g x) := DFunLike.congr_fun (hsT g hg) x
      _ = star T x := congrArg (fun y => (star T) y) (hx g hg)

lemma fixed_mul_eq_average (U : G →* (H →L[ℂ] H))
    (hU : ∀ g, star (U g) = U g⁻¹) (L : Subgroup G)
    (K : Subgroup L) [Fintype (L ⧸ K)] (b : H →L[ℂ] H)
    (hb : ∀ k : K, U (k : L) * b = b) :
    fixed U L * b = (Fintype.card (L ⧸ K) : ℂ)⁻¹ •
      ∑ q : L ⧸ K, U (q.out : G) * b := by
  classical
  let f : L ⧸ K → (H →L[ℂ] H) := fun q => U (q.out : G) * b
  have hrep (g : L) (q : L ⧸ K) (hg : QuotientGroup.mk g = q) : U (g : G) * b = f q := by
    have hk : q.out⁻¹ * g ∈ K :=
      QuotientGroup.eq.mp ((QuotientGroup.out_eq' q).trans hg.symm)
    have heq := hb ⟨q.out⁻¹ * g, hk⟩
    calc
      U (g : G) * b = U (q.out : G) * (U ((q.out⁻¹ * g : L) : G) * b) := by
        rw [← mul_assoc, ← map_mul]
        simp
      _ = f q := by rw [heq]
  have htransport (g : L) (q : L ⧸ K) : U (g : G) * f q = f (g • q) := by
    change U (g : G) * (U (q.out : G) * b) = _
    rw [← mul_assoc, ← map_mul]
    exact hrep (g * q.out) (g • q) (MulAction.Quotient.mk_smul_out K g q)
  let E : H →L[ℂ] H := (Fintype.card (L ⧸ K) : ℂ)⁻¹ • ∑ q, f q
  have hinv (g : L) : U (g : G) * E = E := by
    dsimp [E]
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (htransport g)
  have hpe : fixed U L * E = E := by
    ext x
    apply (fixed_apply_eq_self_iff U L (E x)).mpr
    intro g hg
    exact DFunLike.congr_fun (hinv ⟨g, hg⟩) x
  have hpe' : fixed U L * E = fixed U L * b := by
    dsimp [E, f]
    rw [mul_smul_comm, Finset.mul_sum]
    have hterm (q : L ⧸ K) :
        fixed U L * (U (q.out : G) * b) = fixed U L * b := by
      rw [← mul_assoc, fixed_mul U hU L q.out.property]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast Fintype.card_ne_zero (α := L ⧸ K)
  exact hpe'.symm.trans hpe

lemma sandwich_fixed_mem_span_of_finite_quotient (U : G →* (H →L[ℂ] H))
    (hU : ∀ g, star (U g) = U g⁻¹) (L : Subgroup G)
    (K : Subgroup L) [Finite (L ⧸ K)] (a b : H →L[ℂ] H)
    (hb : ∀ k : K, U (k : L) * b = b) :
    a * fixed U L * b ∈ Submodule.span ℂ (Set.range (fun g : L => a * U g * b)) := by
  classical
  letI := Fintype.ofFinite (L ⧸ K)
  rw [mul_assoc, fixed_mul_eq_average U hU L K b hb, mul_smul_comm, Finset.mul_sum]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro q hq
  apply Submodule.subset_span
  exact ⟨q.out, mul_assoc _ _ _⟩

lemma sandwich_fixed_mem_span [TopologicalSpace G] [IsTopologicalGroup G]
    (U : G →* (H →L[ℂ] H)) (hU : ∀ g, star (U g) = U g⁻¹)
    (L L' : Subgroup G) (hL : IsCompact (L : Set G)) (hL' : IsOpen (L' : Set G))
    (a b : H →L[ℂ] H) (hb : ∀ l ∈ L', U l * b = b) :
    a * fixed U L * b ∈ Submodule.span ℂ (Set.range (fun g : L => a * U g * b)) := by
  let K : Subgroup L := L'.comap L.subtype
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hK : IsOpen (K : Set L) := hL'.preimage continuous_subtype_val
  letI : Finite (L ⧸ K) := K.quotient_finite_of_isOpen hK
  exact sandwich_fixed_mem_span_of_finite_quotient U hU L K a b
    (fun k => hb k k.property)

end OMA.S_mo_227551.Fixed
end

section
/- 在有限个向量上同时逼近。对角作用的轨道闭线性包给出双交换子的强稠密性。 -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace OMA.S_mo_227551

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
variable (μ : Measure G) [μ.IsMulLeftInvariant]

lemma leftRegularOp_mul (g h : G) :
    leftRegularOp μ (g * h) = leftRegularOp μ g * leftRegularOp μ h := by
  apply ContinuousLinearMap.ext
  intro f
  change Lp.compMeasurePreserving ((g * h)⁻¹ * ·) _ f =
    Lp.compMeasurePreserving (g⁻¹ * ·) _
      (Lp.compMeasurePreserving (h⁻¹ * ·) _ f)
  have he : ((g * h)⁻¹ * ·) = (h⁻¹ * ·) ∘ (g⁻¹ * ·) := by
    funext x
    simp [mul_assoc]
  simp only [he]
  exact Lp.compMeasurePreserving_comp_apply f
    (measurePreserving_mul_left μ h⁻¹) (measurePreserving_mul_left μ g⁻¹)

lemma leftRegularOp_one : leftRegularOp μ (1 : G) = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  change Lp.compMeasurePreserving ((1 : G)⁻¹ * ·) _ f = f
  have he : ((1 : G)⁻¹ * ·) = id := by funext x; simp
  simp only [he]
  exact Lp.compMeasurePreserving_id_apply f

lemma leftRegularOp_star (g : G) : star (leftRegularOp μ g) = leftRegularOp μ g⁻¹ := by
  have hn : ∀ f, ‖leftRegularOp μ g f‖ = ‖f‖ := by
    intro f
    exact Lp.norm_compMeasurePreserving f _
  have hs : star (leftRegularOp μ g) * leftRegularOp μ g = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp hn
  calc
    star (leftRegularOp μ g) = star (leftRegularOp μ g) *
        (leftRegularOp μ g * leftRegularOp μ g⁻¹) := by
      rw [← leftRegularOp_mul, mul_inv_cancel, leftRegularOp_one, mul_one]
    _ = leftRegularOp μ g⁻¹ := by rw [← mul_assoc, hs, one_mul]

namespace Density

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

abbrev Tuple (ι : Type*) (H : Type*) := PiLp 2 (fun _ : ι => H)

noncomputable def diag (a : H →L[ℂ] H) : Tuple ι H →L[ℂ] Tuple ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => a ∘L PiLp.proj 2 (fun _ : ι => H) i)

@[local simp] lemma diag_apply (a : H →L[ℂ] H) (x : Tuple ι H) (i : ι) :
    diag a x i = a (x i) := rfl

lemma diag_star (a : H →L[ℂ] H) :
    diag (ι := ι) (star a) = star (diag (ι := ι) a) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply, diag_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

noncomputable def insert [DecidableEq ι] (j : ι) : H →L[ℂ] Tuple ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : ι => H) j

@[local simp] lemma insert_apply [DecidableEq ι] (j : ι) (x : H) :
    insert j x = PiLp.single 2 j x := rfl

lemma diag_insert [DecidableEq ι] (a : H →L[ℂ] H) (j : ι) (x : H) :
    diag a (insert j x) = insert j (a x) := by
  apply PiLp.ext
  intro i
  by_cases h : i = j
  · subst i; simp
  · simp [h]

lemma sum_insert [DecidableEq ι] (x : Tuple ι H) :
    ∑ j, insert j (x j) = x := by
  apply PiLp.ext
  intro i
  change (∑ j, insert j (x j)) i = x i
  simp

noncomputable def entry [DecidableEq ι] (P : Tuple ι H →L[ℂ] Tuple ι H)
    (i j : ι) : H →L[ℂ] H :=
  PiLp.proj 2 (fun _ : ι => H) i ∘L P ∘L insert j

@[local simp] lemma entry_apply [DecidableEq ι] (P : Tuple ι H →L[ℂ] Tuple ι H)
    (i j : ι) (x : H) : entry P i j x = P (insert j x) i := rfl

lemma entry_commutes [DecidableEq ι] (P : Tuple ι H →L[ℂ] Tuple ι H)
    (a : H →L[ℂ] H) (h : diag a * P = P * diag a) (i j : ι) :
    a * entry P i j = entry P i j * a := by
  apply ContinuousLinearMap.ext
  intro x
  have he := congrArg (fun T : Tuple ι H →L[ℂ] Tuple ι H => T (insert j x) i) h
  simpa only [mul_apply_eq_comp, diag_apply, diag_insert, entry_apply] using he

lemma diag_commutes [DecidableEq ι] (P : Tuple ι H →L[ℂ] Tuple ι H)
    (a : H →L[ℂ] H) (h : ∀ i j, a * entry P i j = entry P i j * a) :
    diag a * P = P * diag a := by
  apply ContinuousLinearMap.ext
  intro x
  have hs : x = ∑ j, insert j (x j) := (sum_insert x).symm
  rw [hs]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply PiLp.ext
  intro i
  simpa only [mul_apply_eq_comp, diag_apply, diag_insert, entry_apply]
    using congrArg (fun T : H →L[ℂ] H => T (x j)) (h i j)

lemma projection_commutes (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (T : H →L[ℂ] H)
    (hT : ∀ x ∈ K, T x ∈ K) (hTs : ∀ x ∈ K, star T x ∈ K) :
    T * K.starProjection = K.starProjection * T := by
  apply ContinuousLinearMap.ext
  intro x
  apply Eq.symm
  apply K.eq_starProjection_of_mem_orthogonal
  · exact hT _ (K.starProjection_apply_mem x)
  · change T x - T (K.starProjection x) ∈ Kᗮ
    rw [← map_sub]
    have hi : Kᗮ ∈ Module.End.invtSubmodule T.toLinearMap :=
      ContinuousLinearMap.orthogonal_mem_invtSubmodule hTs
    exact hi (K.sub_starProjection_mem_orthogonal x)

noncomputable def evaluation (v : ι → H) :
    (H →L[ℂ] H) →ₗ[ℂ] Tuple ι H where
  toFun a := WithLp.toLp 2 (fun i => a (v i))
  map_add' a b := by apply PiLp.ext; intro i; rfl
  map_smul' c a := by apply PiLp.ext; intro i; rfl

@[local simp] lemma evaluation_apply (v : ι → H) (a : H →L[ℂ] H) (i : ι) :
    evaluation v a i = a (v i) := rfl

end Density

lemma leftRegularOp_mul_mem_span (g : G) {b : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hb : b ∈ Submodule.span ℂ (Set.range (leftRegularOp μ))) :
    leftRegularOp μ g * b ∈ Submodule.span ℂ (Set.range (leftRegularOp μ)) := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨h, rfl⟩ := hb
    rw [← leftRegularOp_mul]
    exact Submodule.subset_span ⟨g * h, rfl⟩
  | zero => simpa using (Submodule.span ℂ (Set.range (leftRegularOp μ))).zero_mem
  | add b c hb hc ib ic =>
    simpa only [mul_add] using
      (Submodule.span ℂ (Set.range (leftRegularOp μ))).add_mem ib ic
  | smul c b hb ib =>
    simpa only [mul_smul_comm] using
      (Submodule.span ℂ (Set.range (leftRegularOp μ))).smul_mem c ib

theorem strong_density :
    ∀ a ∈ leftRegularVonNeumannAlgebra μ,
    ∀ (ι : Type) [Fintype ι] (v : ι → Lp ℂ 2 μ),
      (fun i => a (v i)) ∈ closure
        ((fun b : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => fun i => b (v i)) ''
          (↑(Submodule.span ℂ (Set.range (leftRegularOp μ))) :
            Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))) := by
  classical
  intro a ha ι _ v
  let H := Lp ℂ 2 μ
  let S : Submodule ℂ (H →L[ℂ] H) := Submodule.span ℂ (Set.range (leftRegularOp μ))
  let ev := Density.evaluation v
  let W : Submodule ℂ (Density.Tuple ι H) := S.map ev
  let K := W.topologicalClosure
  -- 轨道闭线性包对每个群算子不变。
  have hinv (g : G) : ∀ x ∈ K, Density.diag (leftRegularOp μ g) x ∈ K := by
    have hw : Set.MapsTo (Density.diag (ι := ι) (leftRegularOp μ g))
        (W : Set (Density.Tuple ι H)) (W : Set (Density.Tuple ι H)) := by
      rintro x ⟨b, hb, rfl⟩
      refine ⟨leftRegularOp μ g * b, leftRegularOp_mul_mem_span μ g hb, ?_⟩
      apply PiLp.ext
      intro i
      rfl
    exact hw.closure (Density.diag (leftRegularOp μ g)).continuous
  have hp (g : G) : Density.diag (leftRegularOp μ g) * K.starProjection =
      K.starProjection * Density.diag (leftRegularOp μ g) := by
    apply Density.projection_commutes K _ (hinv g)
    rw [← Density.diag_star, leftRegularOp_star]
    exact hinv g⁻¹
  -- 投影的每个矩阵元都属于左正则表示的交换子代数。
  have he (i j : ι) : Density.entry K.starProjection i j ∈
      StarSubalgebra.centralizer ℂ (Set.range (leftRegularOp μ)) := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ ⟨g, rfl⟩
    constructor
    · exact Density.entry_commutes K.starProjection _ (hp g) i j
    · rw [leftRegularOp_star]
      exact Density.entry_commutes K.starProjection _ (hp g⁻¹) i j
  -- 双交换子中的算子因此与整个有限直和投影交换。
  have hap : Density.diag a * K.starProjection = K.starProjection * Density.diag a := by
    apply Density.diag_commutes
    intro i j
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp ha _ (he i j)).1.symm
  have h1 : (1 : H →L[ℂ] H) ∈ S := by
    rw [← leftRegularOp_one μ]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hv : ev 1 ∈ K := W.le_topologicalClosure (show ev 1 ∈ W from ⟨1, h1, rfl⟩)
  have hfix : K.starProjection (ev 1) = ev 1 := K.starProjection_eq_self_iff.mpr hv
  have hmem : ev a ∈ K := by
    apply K.starProjection_eq_self_iff.mp
    have hh := congrArg (fun T : Density.Tuple ι H →L[ℂ] Density.Tuple ι H => T (ev 1)) hap
    have hea : Density.diag a (ev 1) = ev a := by
      apply PiLp.ext
      intro i
      rfl
    simpa only [mul_apply_eq_comp, hfix, hea] using hh.symm
  have hc : ev a ∈ closure (W : Set (Density.Tuple ι H)) := hmem
  have hout := (image_closure_subset_closure_image
    (PiLp.continuous_ofLp 2 (fun _ : ι => H))) ⟨ev a, hc, rfl⟩
  have hset : WithLp.ofLp '' (W : Set (Density.Tuple ι H)) =
      (fun b : H →L[ℂ] H => fun i => b (v i)) '' (S : Set (H →L[ℂ] H)) := by
    rw [show (W : Set (Density.Tuple ι H)) = ev '' (S : Set _) from Submodule.map_coe _ _,
      ← Set.image_comp]
    rfl
  rw [hset] at hout
  exact hout

end OMA.S_mo_227551

end
end

section
noncomputable section

open MeasureTheory OMA.S_mo_227551

namespace Jac.Smooth

theorem continuous_leftRegularOp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (f : Lp ℂ 2 μ) :
    Continuous (fun g : G => leftRegularOp μ g f) := by
  let translation : C(G, C(G, G)) :=
    (ContinuousMap.mk (fun p : G × G => p.1⁻¹ * p.2)
      (continuous_fst.inv.mul continuous_snd)).curry
  have hpres : ∀ g : G, MeasurePreserving (translation g) μ μ :=
    fun g => measurePreserving_mul_left μ g⁻¹
  exact (continuous_const : Continuous (fun _ : G => f)).compMeasurePreservingLp
    translation.continuous hpres (by norm_num)

end Jac.Smooth

end
end

section
/- 逐个变量使用强连续性，把交错恒等式延拓到整个 von Neumann 代数。 -/
namespace OMA.S_mo_227551.SOTExtension

open scoped BigOperators

lemma word_update_factor {I R : Type*} [DecidableEq I] [Monoid R]
    (a : R) (x : I → R) (j : I) (l : List I)
    (hl : l.Nodup) (hj : j ∈ l) :
    ∃ p q : R, ∀ c : R,
      (l.map (fun i => a * Function.update x j c i)).prod * a = p * c * q := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨hin, hln⟩ := List.nodup_cons.mp hl
    by_cases hij : i = j
    · subst i
      refine ⟨a, (l.map (fun i => a * x i)).prod * a, ?_⟩
      intro c
      have he : l.map (fun i => a * Function.update x j c i) =
          l.map (fun i => a * x i) := by
        apply List.map_congr_left
        intro k hk
        have hkj : k ≠ j := by
          intro he
          subst k
          exact hin hk
        simp [Function.update_of_ne hkj]
      simp [he, mul_assoc]
    · have hjl : j ∈ l := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      obtain ⟨p, q, hpq⟩ := ih hln hjl
      refine ⟨(a * x i) * p, q, ?_⟩
      intro c
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne hij]
      calc
        (a * x i * (l.map (fun k => a * Function.update x j c k)).prod) * a
            = (a * x i) * ((l.map (fun k => a * Function.update x j c k)).prod * a) := by
                simp only [mul_assoc]
        _ = (a * x i) * (p * c * q) := by rw [hpq]
        _ = ((a * x i) * p) * c * q := by simp only [mul_assoc]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma standard_identity_update
    (S : Set (H →L[ℂ] H)) (M : VonNeumannAlgebra H)
    (h : ∀ b ∈ M, ∀ (ι : Type) [Fintype ι] (v : ι → H),
      (fun i => b (v i)) ∈ closure ((fun c : H →L[ℂ] H => fun i => c (v i)) '' S))
    (a : H →L[ℂ] H) (n : ℕ) (x : Fin (n+1) → (H →L[ℂ] H))
    (j : Fin (n+1)) (b : H →L[ℂ] H) (hb : b ∈ M)
    (hz : ∀ c ∈ S,
      ∑ σ : Equiv.Perm (Fin (n+1)), (Equiv.Perm.sign σ : ℤ) •
        ((List.ofFn (fun i => a * Function.update x j c (σ i))).prod * a) = 0) :
    ∑ σ : Equiv.Perm (Fin (n+1)), (Equiv.Perm.sign σ : ℤ) •
      ((List.ofFn (fun i => a * Function.update x j b (σ i))).prod * a) = 0 := by
  classical
  have hfac : ∀ σ : Equiv.Perm (Fin (n+1)), ∃ p q : H →L[ℂ] H,
      ∀ c : H →L[ℂ] H,
        (List.ofFn (fun i => a * Function.update x j c (σ i))).prod * a = p * c * q := by
    intro σ
    have hm : j ∈ List.ofFn σ :=
      List.mem_ofFn.mpr ⟨σ.symm j, σ.apply_symm_apply j⟩
    obtain ⟨p, q, hpq⟩ := word_update_factor a x j (List.ofFn σ)
      (List.nodup_ofFn.mpr σ.injective) hm
    refine ⟨p, q, ?_⟩
    intro c
    simpa only [List.map_ofFn, Function.comp_def] using hpq c
  choose p q hpq using hfac
  ext v
  let w : Equiv.Perm (Fin (n+1)) → H := fun σ => q σ v
  let F : (Equiv.Perm (Fin (n+1)) → H) → H :=
    fun y => ∑ σ, (Equiv.Perm.sign σ : ℤ) • p σ (y σ)
  have hF : Continuous F := by
    unfold F
    apply continuous_finsetSum
    intro σ _
    have hc : Continuous (fun y : Equiv.Perm (Fin (n+1)) → H => p σ (y σ)) :=
      (p σ).continuous.comp (continuous_apply σ)
    exact hc.const_smul (Equiv.Perm.sign σ : ℤ)
  have heval (c : H →L[ℂ] H) :
      (∑ σ : Equiv.Perm (Fin (n+1)), (Equiv.Perm.sign σ : ℤ) •
        ((List.ofFn (fun i => a * Function.update x j c (σ i))).prod * a)) v =
        F (fun σ => c (w σ)) := by
    simp only [hpq, F, w, sum_apply, smul_apply, mul_apply_eq_comp]
  have hclosed : IsClosed {y | F y = 0} := isClosed_eq hF continuous_const
  have hsub : ((fun c : H →L[ℂ] H => fun σ => c (w σ)) '' S) ⊆ {y | F y = 0} := by
    rintro y ⟨c, hc, rfl⟩
    change F (fun σ => c (w σ)) = 0
    rw [← heval c, hz c hc]
    rfl
  have hzero := closure_minimal hsub hclosed (h b hb _ w)
  change F (fun σ => b (w σ)) = 0 at hzero
  rw [heval]
  exact hzero

theorem standard_identity_of_finite_vector_dense
    (S : Set (H →L[ℂ] H)) (M : VonNeumannAlgebra H)
    (h : ∀ b ∈ M, ∀ (ι : Type) [Fintype ι] (v : ι → H),
      (fun i => b (v i)) ∈ closure ((fun c : H →L[ℂ] H => fun i => c (v i)) '' S))
    (a : H →L[ℂ] H) (n : ℕ)
    (hz : ∀ x : Fin (n+1) → (H →L[ℂ] H), (∀ i, x i ∈ S) →
      ∑ σ : Equiv.Perm (Fin (n+1)), (Equiv.Perm.sign σ : ℤ) •
        ((List.ofFn (fun i => a * x (σ i))).prod * a) = 0) :
    ∀ x : Fin (n+1) → (H →L[ℂ] H), (∀ i, x i ∈ M) →
      ∑ σ : Equiv.Perm (Fin (n+1)), (Equiv.Perm.sign σ : ℤ) •
        ((List.ofFn (fun i => a * x (σ i))).prod * a) = 0 := by
  classical
  have hind : ∀ t : Finset (Fin (n+1)), ∀ x : Fin (n+1) → (H →L[ℂ] H),
      (∀ i ∈ t, x i ∈ M) → (∀ i ∉ t, x i ∈ S) →
      ∑ σ : Equiv.Perm (Fin (n+1)), (Equiv.Perm.sign σ : ℤ) •
        ((List.ofFn (fun i => a * x (σ i))).prod * a) = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro x _ hs
      exact hz x (fun i => hs i (by simp))
    | @insert j t hj ih =>
      intro x hm hs
      have hu := standard_identity_update S M h a n x j (x j)
        (hm j (Finset.mem_insert_self _ _))
      simp only [Function.update_eq_self] at hu
      apply hu
      intro c hc
      apply ih (Function.update x j c)
      · intro i hi
        have hij : i ≠ j := by
          intro he
          subst i
          exact hj hi
        simpa [Function.update_of_ne hij] using hm i (Finset.mem_insert_of_mem hi)
      · intro i hi
        by_cases hij : i = j
        · subst i
          simpa using hc
        · simpa [Function.update_of_ne hij] using hs i (by simp [hi, hij])
  intro x hx
  exact hind Finset.univ x (fun i _ => hx i) (by simp)

end OMA.S_mo_227551.SOTExtension
end

section
/- 在交换环上将矩阵按矩阵单位展开。变量个数超过矩阵单位个数时，交错和为零。 -/
namespace OMA.S_mo_227551.MatPI

open scoped BigOperators

theorem matrix_standard_identity
    {C : Type*} [CommRing C] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : Fintype.card ι * Fintype.card ι < n + 1)
    (A : Fin (n + 1) → Matrix ι ι C) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign σ : ℤ) •
      (List.ofFn (fun i => A (σ i))).prod) = 0 := by
  classical
  let f := MultilinearMap.alternatization
    (MultilinearMap.mkPiAlgebraFin C (n + 1) (Matrix ι ι C))
  have hf : f = 0 := by
    apply (Matrix.stdBasis C ι ι).ext_alternating
    intro w hw
    have hc := Fintype.card_le_of_injective w hw
    simp only [Fintype.card_fin, Fintype.card_prod] at hc
    omega
  have hz := congrArg (fun g => g A) hf
  simpa [Units.smul_def,f, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply] using hz

def columnMap {R C : Type*} [Ring R] [CommRing C]
    {ι : Type*} [Fintype ι] (φ : C →+* R) (v : ι → R) (j : ι) :
    Matrix ι ι C →+ R where
  toFun A := ∑ k, v k * φ (A k j)
  map_zero' := by simp
  map_add' A B := by simp [mul_add, Finset.sum_add_distrib]

end OMA.S_mo_227551.MatPI
end

section
/- 选取沿尽可能少的方向保持非零的算子 a，再选其中一个极大方向集 s。
沿 s 充分远移后，左乘作用可用交换环上的有限矩阵表示。极小性允许消去最后的平移因子。 -/
noncomputable section
open Filter
open scoped Classical
namespace JacobiCone
variable {R I : Type} [Ring R] [Algebra ℂ R] [Fintype I]

def ray (s : Set I) (m : ℕ) : I → ℕ := fun i => if i ∈ s then m else 0

def along (s : Set I) (d : I → ℕ) : Prop := ∀ i, i ∉ s → d i = 0

def tiles (D : (I → ℕ) → R) (B Z : Set R) (s : Set I) (N : ℕ) : Set R :=
  {w | ∃ b ∈ B, ∃ l ∈ B, ∃ d : I → ℕ, ∃ z ∈ Z, (∀ i ∈ s, N ≤ d i) ∧
    (∀ c, along s c → Commute (D c) l) ∧ w = b * D d * l * z}

structure Frame (R I : Type) [Ring R] [Algebra ℂ R] where
  A : Submodule ℂ R
  e : R
  D : (I → ℕ) → R
  B : Set R
  Z : Set R
  bf : B.Finite
  be : e ∈ B
  ba : B ⊆ A
  da : ∀ d, D d ∈ A
  d0 : D 0 = e
  de : e ≠ 0
  ae : ∀ a ∈ A, a * e = a
  am : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A
  dd : ∀ d c, D (d + c) = D d * D c
  zz : ∀ z ∈ Z, ∀ w ∈ Z, Commute z w
  dz : ∀ d, ∀ z ∈ Z, Commute (D d) z
  tail : ∀ a ∈ A, ∀ s : Set I, ∀ N : ℕ, ∀ᶠ m in atTop,
    a * D (ray s m) ∈ Submodule.span ℂ (tiles D B Z s N)

namespace Frame

variable (F : Frame R I)

def dead (a : R) (s : Set I) : Prop :=
  ∃ m, ∀ b ∈ F.B, a * b * F.D (ray s m) = 0

lemma dead_le {a : R} {s : Set I} (h : F.dead a s) :
    ∀ᶠ N in atTop, ∀ b ∈ F.B, ∀ d : I → ℕ, (∀ i ∈ s, N ≤ d i) →
      a * b * F.D d = 0 := by
  obtain ⟨m,hm⟩ := h
  filter_upwards [eventually_ge_atTop m] with N hN
  intro b hb d hd
  have le : ray s m ≤ d := fun i => by
    by_cases hi : i ∈ s
    · simpa [ray,hi] using hN.trans (hd i hi)
    · simp [ray,hi]
  calc
    _ = a * b * F.D (ray s m + (d - ray s m)) := by rw [add_tsub_cancel_of_le le]
    _ = 0 := by rw [F.dd, ← mul_assoc, hm b hb, zero_mul]

lemma extremal : ∃ a ∈ F.A, a ≠ 0 ∧ ∃ s : Set I, ¬ F.dead a s ∧
    (∀ t, s ⊂ t → F.dead a t) ∧
    (∀ y : R, y * a ∈ F.A → F.dead (y * a) s → y * a = 0) := by
  obtain ⟨a,⟨ha,ha0⟩,hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun a : R => a ∈ F.A ∧ a ≠ 0) (fun a => {s | ¬ F.dead a s})
    ⟨F.e,F.ba F.be,F.de⟩
  have hne : {s | ¬ F.dead a s}.Nonempty := by
    refine ⟨∅, ?_⟩
    rintro ⟨m,hm⟩
    have h := hm F.e F.be
    rw [show ray (∅ : Set I) m = 0 by ext; simp [ray], F.d0, F.ae a ha, F.ae a ha] at h
    exact ha0 h
  obtain ⟨s, hs, hs'⟩ := (Set.toFinite _).exists_maximal hne
  refine ⟨a,ha,ha0,s,hs,fun t ht => by
    by_contra hn
    exact ht.2 (hs' hn ht.1), ?_⟩
  intro y hy hd
  by_contra hn
  apply (hmin (j := y * a) ⟨hy,hn⟩ ?_ hs) hd
  intro t hyt ht
  obtain ⟨m,hm⟩ := ht
  exact hyt ⟨m,fun b hb => by rw [mul_assoc y, mul_assoc y, hm b hb,mul_zero]⟩

def gens (s : Set I) : Set R := F.Z ∪ F.D '' {d | along s d}
abbrev scalars (s : Set I) : Subalgebra ℂ R := Algebra.adjoin ℂ (F.gens s)

lemma comm (s : Set I) : IsMulCommutative (F.scalars s) := by
  apply Algebra.isMulCommutative_adjoin
  rintro x (hx|⟨c,_,rfl⟩) y (hy|⟨d,_,rfl⟩)
  · exact F.zz _ hx _ hy
  · exact (F.dz _ _ hx).symm
  · exact F.dz _ _ hy
  · rw [← F.dd, ← F.dd, add_comm]

abbrev Idx (N : ℕ) := F.B × (I → Fin (N+1)) × F.B
def vec (a : R) (N : ℕ) (j : F.Idx N) : R :=
  a * (j.1.1 * F.D (fun i => (j.2.1 i).val) * j.2.2.1)

lemma vecA (a : R) (ha : a ∈ F.A) (N : ℕ) (j : F.Idx N) : F.vec a N j ∈ F.A :=
  F.am _ ha _ (F.am _ (F.am _ (F.ba j.1.2) _ (F.da _)) _ (F.ba j.2.2.2))

lemma finite_action {a : R} {s : Set I} (hs : ∀ t, s ⊂ t → F.dead a t) [Fintype F.B] :
    ∃ N, ∀ u ∈ F.A, ∀ᶠ m in atTop,
      ∃ c : F.Idx N → F.scalars s,
        a * u * F.D (ray s m) = ∑ j, F.vec a N j * (c j).val := by
  have hb : ∀ᶠ N in atTop, ∀ i, i ∉ s → ∀ b ∈ F.B, ∀ d : I → ℕ,
      (∀ j ∈ insert i s, N ≤ d j) → a * b * F.D d = 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ s
    · exact Eventually.of_forall fun _ h => (h hi).elim
    · exact (F.dead_le (hs (insert i s) (Set.ssubset_insert hi))).mono fun _ h _ => h
  obtain ⟨N,hN⟩ := hb.exists
  refine ⟨N,fun u hu => ?_⟩
  filter_upwards [F.tail u hu s N] with m hm
  rw [mul_assoc]
  generalize u * F.D (ray s m) = w at hm ⊢
  induction hm using Submodule.span_induction with
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    exact ⟨c+d,by simp [mul_add,hc,hd,Finset.sum_add_distrib]⟩
  | smul r x _ hx =>
    obtain ⟨c,hc⟩ := hx
    exact ⟨r • c,by simp [hc,Finset.smul_sum]⟩
  | mem w hw =>
    obtain ⟨b,hb,l,hl,d,z,hz,hd,hc,rfl⟩ := hw
    by_cases hsmall : ∀ i, i ∉ s → d i ≤ N
    · let p := fun i => if i ∈ s then 0 else d i
      let q := fun i => if i ∈ s then d i else 0
      have hp (i) : p i < N+1 := by
        by_cases hi : i ∈ s
        · simp [p,hi]
        · exact Nat.lt_succ_of_le (by simpa [p,hi] using hsmall i hi)
      have hq : along s q := fun i hi => by simp [q,hi]
      have he : d = p + q := by ext i; by_cases hi : i ∈ s <;> simp [p,q,hi]
      let k : F.Idx N := (⟨b,hb⟩, fun i => ⟨p i,hp i⟩, ⟨l,hl⟩)
      let r : F.scalars s := ⟨F.D q * z,mul_mem (Algebra.subset_adjoin (Or.inr ⟨q,hq,rfl⟩))
        (Algebra.subset_adjoin (Or.inl hz))⟩
      refine ⟨fun j => if k = j then r else 0, ?_⟩
      simp only [apply_ite Subtype.val, ZeroMemClass.coe_zero, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      change a * (b * F.D d * l * z) = a * (b * F.D p * l) * (F.D q * z)
      rw [he,F.dd, mul_assoc b _ l, mul_assoc (F.D p), (hc q hq).eq]
      simp only [mul_assoc]
    · push Not at hsmall
      obtain ⟨i,hi,hdi⟩ := hsmall
      have hx := hN i hi b hb d (by
        rintro j (rfl | hj)
        · exact hdi.le
        · exact hd j hj)
      exact ⟨0,by rw [← mul_assoc, ← mul_assoc, ← mul_assoc,hx]; simp⟩

open OMA.S_mo_227551.MatPI

lemma delayed_prod {C J τ : Type} [CommRing C] [Fintype J]
    (φ : C →+* R) (v : J → R) (r : C)
    (t : τ → R) (A : τ → Matrix J J C)
    (h : ∀ i j, t i * v j * φ r = ∑ k, v k * φ (A i k j))
    (l : List τ) (j : J) :
    (l.map t).prod * v j * φ r ^ l.length = columnMap φ v j (l.map A).prod := by
  induction l generalizing j with
  | nil => simp [columnMap,Matrix.one_apply]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons,pow_succ]
    rw [← mul_assoc, mul_assoc (t i),mul_assoc (t i),ih]
    change t i * (∑ k, v k * φ ((l.map A).prod k j)) * φ r =
      ∑ k, v k * φ ((A i * (l.map A).prod) k j)
    rw [Finset.mul_sum, Finset.sum_mul]
    have hh (k : J) (c : C) : t i * (v k * φ c) * φ r =
        (∑ z, v z * φ (A i z k)) * φ c := by
      rw [← h i k]
      simp only [mul_assoc,← map_mul,mul_comm c r]
    simp_rw [hh, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply,map_sum,map_mul,Finset.mul_sum,mul_assoc]

lemma delayed_pi {C J : Type} [CommRing C] [Fintype J] (φ : C →+* R) (v : J → R)
    (r : C) {n : ℕ} (hn : Fintype.card J * Fintype.card J < n + 1)
    (t : Fin (n+1) → R)
    (h : ∀ i j, ∃ c : J → C, t i * v j * φ r = ∑ k, v k * φ (c k)) (j : J) :
    (∑ σ : Equiv.Perm (Fin (n+1)), (Equiv.Perm.sign σ : ℤ) •
      (List.ofFn (fun i => t (σ i))).prod) * v j * φ r ^ (n+1) = 0 := by
  choose c hc using h
  let A : Fin (n+1) → Matrix J J C := fun i k j => c i j k
  have hp (σ : Equiv.Perm (Fin (n+1))) :
      (List.ofFn (fun i => t (σ i))).prod * v j * φ r ^ (n+1) =
        columnMap φ v j (List.ofFn (fun i => A (σ i))).prod := by
    simpa only [List.map_ofFn, List.length_ofFn,Function.comp_def] using
      delayed_prod φ v r t A hc (List.ofFn σ) j
  rw [Finset.sum_mul,Finset.sum_mul]
  simp_rw [smul_mul_assoc,hp,← map_zsmul]
  rw [← map_sum,matrix_standard_identity hn A,map_zero]

lemma ray_pow (s : Set I) (m n : ℕ) : F.D (ray s m) ^ (n+1) = F.D (ray s (m * (n+1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,← F.dd]
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [ray,hi,Nat.mul_succ]

open scoped IsMulCommutative in
theorem identity : ∃ a ∈ F.A, a ≠ 0 ∧ ∃ n : ℕ, ∀ x : Fin (n+1) → R, (∀ i, x i ∈ F.A) →
    ∑ σ : Equiv.Perm (Fin (n+1)), (Equiv.Perm.sign σ : ℤ) •
      ((List.ofFn (fun i => a * x (σ i))).prod * a) = 0 := by
  letI := F.bf.fintype
  obtain ⟨a,ha,ha0,s,_,hs,he⟩ := F.extremal
  obtain ⟨N,hN⟩ := F.finite_action hs
  let n := Fintype.card (F.Idx N) * Fintype.card (F.Idx N)
  refine ⟨a,ha,ha0,n,fun x hx => ?_⟩
  let t := fun i => a * x i
  have ht (i) : t i ∈ F.A := F.am _ ha _ (hx i)
  let y := ∑ σ : Equiv.Perm (Fin (n+1)), (Equiv.Perm.sign σ : ℤ) •
      (List.ofFn (fun i => t (σ i))).prod
  have hy : y * a ∈ F.A := by
    unfold y
    rw [Finset.sum_mul]
    apply F.A.sum_mem
    intro σ _
    rw [smul_mul_assoc]
    apply F.A.smul_of_tower_mem
    suffices ∀ l : List (Fin (n+1)), (l.map t).prod * a ∈ F.A by
      simpa only [List.map_ofFn,Function.comp_def] using this (List.ofFn σ)
    intro l
    induction l with
    | nil => simpa using ha
    | cons i l ih => simpa only [List.map_cons,List.prod_cons,mul_assoc] using F.am _ (ht i) _ ih
  have hc : IsMulCommutative (F.scalars s) := F.comm s
  have hall : ∀ᶠ m in atTop, ∀ i j, ∃ c : F.Idx N → F.scalars s,
      t i * F.vec a N j * F.D (ray s m) = ∑ k, F.vec a N k * (c k).val := by
    simp only [Filter.eventually_all]
    intro i j
    simpa only [t, mul_assoc] using hN _ (F.am _ (hx i) _ (F.vecA a ha N j))
  obtain ⟨m,hm⟩ := hall.exists
  let r : F.scalars s := ⟨F.D (ray s m),Algebra.subset_adjoin (Or.inr
    ⟨_,show along s (ray s m) from fun i hi => by simp [ray,hi],rfl⟩)⟩
  suffices y * a = 0 by
    simpa only [y,t,Finset.sum_mul,smul_mul_assoc] using this
  apply he _ hy
  refine ⟨m * (n+1), fun b hb => ?_⟩
  let j : F.Idx N := (⟨b,hb⟩,fun _ => 0,⟨F.e,F.be⟩)
  have hv : F.vec a N j = a * b := by
    change a * (b * F.D 0 * F.e) = _
    rw [F.d0,F.ae _ (F.ba hb),F.ae _ (F.ba hb)]
  have hpi : y * F.vec a N j * F.D (ray s m) ^ (n+1) = 0 :=
    delayed_pi (F.scalars s).val.toRingHom (F.vec a N) r (Nat.lt_succ_self n) t hm j
  rw [hv,F.ray_pow, ← mul_assoc y] at hpi
  exact hpi

end Frame
end JacobiCone
end
end

section
/- 把表示压缩到中心投影与紧开子群不动投影的乘积上，用有限平均控制压缩算子的乘法。 -/
noncomputable section
open OMA.S_mo_227551 OMA.S_mo_227551.Fixed Filter
open scoped Classical
namespace JacobiCone

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure Cut (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  U : G →* (H →L[ℂ] H)
  unitary : ∀ g, star (U g) = U g⁻¹
  L : Subgroup G
  compact : IsCompact (L : Set G)
  opened : IsOpen (L : Set G)
  p : H →L[ℂ] H
  proj : IsStarProjection p
  center : ∀ g, U g * p = p * U g
  nonzero : fixed U L * p ≠ 0

namespace Cut
variable (C : Cut G H)

def e := fixed C.U C.L * C.p
def op (g : G) := C.e * C.U g * C.e
def space : Submodule ℂ (H →L[ℂ] H) := Submodule.span ℂ (Set.range C.op)
lemma mem (g : G) : C.op g ∈ C.space := Submodule.subset_span ⟨g,rfl⟩

lemma fp : fixed C.U C.L * C.p = C.p * fixed C.U C.L :=
  commute_fixed _ _ _ (fun g _ => C.center g)
    (fun g _ => by rw [C.proj.isSelfAdjoint.star_eq,C.center])

lemma estar : IsStarProjection C.e :=
  (fixed_isStarProjection C.U C.L).mul C.proj C.fp

lemma ee : C.e * C.e = C.e := C.estar.isIdempotentElem.eq
lemma pe : C.p * C.e = C.e := by
  unfold e
  rw [C.fp,← mul_assoc,C.proj.isIdempotentElem.eq]

lemma fixedL {g : G} (hg : g ∈ C.L) : C.U g * C.e = C.e := by
  rw [e,← mul_assoc,mul_fixed C.U _ hg]

lemma fixedR {g : G} (hg : g ∈ C.L) : C.e * C.U g = C.e := by
  rw [e,C.fp,mul_assoc,fixed_mul C.U C.unitary _ hg]

lemma op_one : C.op 1 = C.e := by rw [op,map_one,mul_one,C.ee]

lemma lr (b : (H →L[ℂ] H)) (hb : b ∈ C.space) : C.e * b = b ∧ b * C.e = b := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    unfold op
    exact ⟨by rw [← mul_assoc,← mul_assoc,C.ee],by rw [mul_assoc,C.ee]⟩
  | zero => simp
  | add x y _ _ hx hy => simp [mul_add,add_mul,hx.1,hx.2,hy.1,hy.2]
  | smul r x _ hx => simp [smul_mul_assoc,mul_smul_comm,hx.1,hx.2]

lemma conjOpen (g : G) : IsOpen ((C.L.comap (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) :=
  C.opened.preimage (show Continuous (fun x => g * x * g⁻¹) by fun_prop)

lemma average (g : G) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (k : J → C.L), ∀ h : G,
      C.op g * C.op h =
        (Fintype.card J : ℂ)⁻¹ • ∑ j, C.op (g * (k j : G) * h) := by
  let L' := C.L.comap (MulAut.conj g).toMonoidHom
  let K := L'.comap C.L.subtype
  letI : CompactSpace C.L := isCompact_iff_compactSpace.mp C.compact
  have ho : IsOpen (K : Set C.L) := (C.conjOpen g).preimage continuous_subtype_val
  letI : Finite (C.L ⧸ K) := K.quotient_finite_of_isOpen ho
  letI := Fintype.ofFinite (C.L ⧸ K)
  let b := C.U g⁻¹ * C.e
  have hb (k : K) : C.U (k.val : G) * b = b := by
    have hk : g * (k.val : G) * g⁻¹ ∈ C.L := k.property
    unfold b
    calc
      _ = C.U g⁻¹ * (C.U (g * (k.val : G) * g⁻¹) * C.e) := by
        rw [← mul_assoc,← map_mul,← mul_assoc,← map_mul]
        simp [mul_assoc]
      _ = _ := by rw [C.fixedL hk]
  have hav := congrArg star (fixed_mul_eq_average C.U C.unitary C.L K b hb)
  simp only [b,star_mul,C.unitary,inv_inv,C.estar.isSelfAdjoint.star_eq,
    (fixed_isStarProjection C.U C.L).isSelfAdjoint.star_eq,star_smul,star_inv₀,
    star_natCast,star_sum] at hav
  refine ⟨C.L ⧸ K,inferInstance,inferInstance,fun j => j.out⁻¹,fun h => ?_⟩
  have hpe : C.p * (C.U h * C.e) = C.U h * C.e := by
    rw [← mul_assoc, ← C.center,mul_assoc,C.pe]
  calc
    _ = C.e * C.U g * fixed C.U C.L * (C.U h * C.e) := by
      rw [op,op,← mul_assoc,← mul_assoc,mul_assoc _ C.e C.e,C.ee,
        mul_assoc _ (C.U h),mul_assoc _ C.e,mul_assoc _ (fixed C.U C.L)]
      have hh : C.e * (C.U h * C.e) = fixed C.U C.L * (C.U h * C.e) := by
        change (fixed C.U C.L * C.p) * (C.U h * C.e) = _
        rw [mul_assoc,hpe]
      rw [hh]
    _ = _ := by
      rw [hav,smul_mul_assoc,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [op,map_mul,Subgroup.coe_inv,mul_assoc]

lemma mul_mem (x : (H →L[ℂ] H)) (hx : x ∈ C.space) (y : (H →L[ℂ] H)) (hy : y ∈ C.space) :
    x * y ∈ C.space := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact C.space.add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact C.space.smul_mem _ hx
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact C.space.add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact C.space.smul_mem _ hx
    | mem y hy =>
      obtain ⟨h,rfl⟩ := hy
      obtain ⟨J,fj,nj,k,hk⟩ := C.average g
      rw [hk]
      exact C.space.smul_mem _ (C.space.sum_mem fun j _ => C.mem _)

lemma remove (a g b : G) (ha : a ∈ C.L) (hb : b ∈ C.L) : C.op (a*g*b) = C.op g := by
  simp only [op,map_mul]
  rw [← mul_assoc _ _ (C.U b), ← mul_assoc C.e, C.fixedR ha, mul_assoc, C.fixedL hb]

lemma split (g h : G) (hs : ∀ x ∈ C.L, ∃ y ∈ C.L, ∃ z ∈ C.L, g*x*h = y*g*h*z) :
    C.op g * C.op h = C.op (g*h) := by
  obtain ⟨J,fj,nj,k,hk⟩ := C.average g
  have he (j : J) : C.op (g * (k j : G) * h) = C.op (g*h) := by
    obtain ⟨y,hy,z,hz,he⟩ := hs _ (k j).property
    rw [he,mul_assoc y g h,C.remove _ _ _ hy hz]
  rw [hk]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
      inv_mul_cancel₀ _,one_smul]
  exact_mod_cast Fintype.card_ne_zero (α := J)

lemma finite_image (K : Set G) (hK : IsCompact K) : (C.op '' K).Finite := by
  have hloc : IsLocallyConstant C.op := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(C.opened.preimage (continuous_const.mul continuous_id)).mem_nhds
      (show g ∈ (fun x : G => g⁻¹*x) ⁻¹' (C.L : Set G) by
        simp only [Set.mem_preimage,inv_mul_cancel]; exact C.L.one_mem)] with h hh
    have hv := C.fixedL (g := g⁻¹*h) hh
    have hw := congrArg (fun z => C.U g * z) hv
    simp only [← mul_assoc,← map_mul,mul_inv_cancel,one_mul] at hw
    simp only [op,mul_assoc,hw]
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [← Set.range_domRestrict]
  exact (hloc.comp_continuous continuous_subtype_val).range_finite

end Cut
end JacobiCone
end
end

section
noncomputable section
open OMA.S_mo_227551 OMA.S_mo_227551.Fixed Filter
open scoped Classical
namespace JacobiCone.Cut
variable {G H I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (C : Cut G H)

lemma e_comm {g : G} (hg : ∀ t ∈ C.L, g * t * g⁻¹ ∈ C.L)
    (hi : ∀ t ∈ C.L, g⁻¹ * t * g⁻¹⁻¹ ∈ C.L) : C.e * C.U g = C.U g * C.e := by
  have hf (u : G) (hu : ∀ t ∈ C.L, u⁻¹ * t * u⁻¹⁻¹ ∈ C.L) :
      ∀ x ∈ fixedSpace C.U C.L, C.U u x ∈ fixedSpace C.U C.L := by
    intro x hx t ht
    have he := congrArg (C.U u) (hx _ (hu t ht))
    simp only [inv_inv,← ContinuousLinearMap.mul_apply,← map_mul,← mul_assoc,
      mul_inv_cancel,one_mul] at he
    exact (show C.U t (C.U u x) = C.U u x by simpa only [map_mul, ContinuousLinearMap.mul_apply] using he)
  have hc : fixed C.U C.L * C.U g = C.U g * fixed C.U C.L := by
    apply commute_starProjection_of_invariant
    · exact hf g hi
    · rw [C.unitary]
      exact hf _ (by simpa using hg)
  rw [e,mul_assoc,← C.center,← mul_assoc,hc,mul_assoc]

lemma op_mul_left {g : G} (hc : C.e * C.U g = C.U g * C.e) (h : G) :
    C.op (g * h) = C.op g * C.op h := by
  simp only [op,map_mul]
  simp only [← mul_assoc,hc,mul_assoc (C.U g) C.e C.e,C.ee]

lemma op_mul_right {g : G} (hc : C.e * C.U g = C.U g * C.e) (h : G) :
    C.op (h * g) = C.op h * C.op g := by
  simp only [op,map_mul,mul_assoc,← hc,← mul_assoc C.e C.e,C.ee]

lemma tail_space (d : (I → ℕ) → G) (B Z : Set (H →L[ℂ] H))
    (htail : ∀ g : G, ∀ s : Set I, ∀ N : ℕ, ∀ᶠ m in atTop,
      C.op (g * d (ray s m)) ∈ Submodule.span ℂ (tiles (C.op ∘ d) B Z s N))
    (a : (H →L[ℂ] H)) (ha : a ∈ C.space) (s : Set I) (N : ℕ) :
    ∀ᶠ m in atTop, a * (C.op ∘ d) (ray s m) ∈
      Submodule.span ℂ (tiles (C.op ∘ d) B Z s N) := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with m hm hn
    rw [add_mul]
    exact Submodule.add_mem _ hm hn
  | smul r x _ hx =>
    filter_upwards [hx] with m hm
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hm
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    obtain ⟨J,fj,nj,k,hk⟩ := C.average g
    filter_upwards [Filter.eventually_all.mpr (fun j => htail (g * (k j : G)) s N)] with m hm
    rw [Function.comp_apply,hk]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => hm j)

def asFrame (d : (I → ℕ) → G) (K : Set G) (Z : Set (H →L[ℂ] H))
    (hk : IsCompact K) (hk1 : (1:G) ∈ K)
    (hd0 : d 0 = 1) (hdm : ∀ a b, d (a+b) = d a * d b)
    (hsplit : ∀ a b, ∀ x ∈ C.L, ∃ y ∈ C.L, ∃ z ∈ C.L,
      d a * x * d b = y * d a * d b * z)
    (hzz : ∀ z ∈ Z, ∀ w ∈ Z, Commute z w)
    (hdz : ∀ a, ∀ z ∈ Z, Commute (C.op (d a)) z)
    (htail : ∀ g : G, ∀ s : Set I, ∀ N : ℕ, ∀ᶠ m in atTop,
      C.op (g * d (ray s m)) ∈ Submodule.span ℂ (tiles (C.op ∘ d) (C.op '' K) Z s N)) :
    Frame (H →L[ℂ] H) I where
  A := C.space
  e := C.e
  D := C.op ∘ d
  B := C.op '' K
  Z := Z
  bf := C.finite_image K hk
  be := ⟨1,hk1,C.op_one⟩
  ba := by rintro _ ⟨g,_,rfl⟩; exact C.mem g
  da := fun _ => C.mem _
  d0 := by rw [Function.comp_apply,hd0,C.op_one]
  de := C.nonzero
  ae := fun a ha => (C.lr a ha).2
  am := C.mul_mem
  dd := by intro a b; simp only [Function.comp_apply,hdm,C.split _ _ (hsplit a b)]
  zz := hzz
  dz := hdz
  tail := C.tail_space _ _ _ htail

lemma eae_mem (x : (H →L[ℂ] H)) (hx : x ∈ Submodule.span ℂ (Set.range C.U)) :
    C.e * x * C.e ∈ C.space := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨g,rfl⟩ := hx; exact C.mem g
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm,smul_mul_assoc]; exact C.space.smul_mem _ hx

lemma opPI [Fintype I] (F : Frame (H →L[ℂ] H) I) (hF : F.A = C.space) :
    ∃ a ∈ C.space, a ≠ 0 ∧ ∃ n : ℕ, ∀ x : Fin (n+1) → (H →L[ℂ] H),
    (∀ i, x i ∈ Submodule.span ℂ (Set.range C.U)) →
    ∑ σ : Equiv.Perm (Fin (n+1)), (Equiv.Perm.sign σ : ℤ) •
      ((List.ofFn (fun i => a * x (σ i))).prod * a) = 0 := by
  have hid := F.identity
  rw [hF] at hid
  obtain ⟨a,ha,ha0,n,hn⟩ := hid
  obtain ⟨hl,hr⟩ := C.lr a ha
  refine ⟨a,ha,ha0,n,fun x hx => ?_⟩
  let y := fun i => C.e * x i * C.e
  have he (l : List (Fin (n+1))) :
      (l.map (fun i => a * y i)).prod * a = (l.map (fun i => a * x i)).prod * a ∧
      C.e * ((l.map (fun i => a * x i)).prod * a) = (l.map (fun i => a * x i)).prod * a := by
    induction l with
    | nil => simp [hl]
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons,mul_assoc _ (List.prod _) a]
      constructor
      · rw [ih.1]
        unfold y
        rw [← mul_assoc a, ← mul_assoc a,hr,mul_assoc (a * x i),ih.2]
      · rw [← mul_assoc,← mul_assoc C.e,hl]
  have hp (σ : Equiv.Perm (Fin (n+1))) :
      (List.ofFn (fun i => a * y (σ i))).prod * a =
      (List.ofFn (fun i => a * x (σ i))).prod * a := by
    simpa only [List.map_ofFn, Function.comp_def] using (he (List.ofFn σ)).1
  simpa only [hp] using hn y (fun i => C.eae_mem _ (hx i))

end JacobiCone.Cut
end
end

section
noncomputable section
open scoped Classical
open OMA.S_mo_227551 Matrix
namespace Jac
variable {K : Type} [NontriviallyNormedField K]

def scaleD (n : ℕ) (t : K) : Matrix (Id n) (Id n) K :=
  Matrix.diagonal (Sum.elim (fun _ => t) (fun _ => 1))

@[local simp] theorem scaleD_transpose (n : ℕ) (t : K) : (scaleD n t)ᵀ = scaleD n t :=
  by simp [scaleD]

@[local simp] theorem scaleD_inv_mul (n : ℕ) (t : K) (ht : t ≠ 0) :
    scaleD n t⁻¹ * scaleD n t = 1 := by
  rw [scaleD, scaleD, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst j; cases i <;> simp [ht]
  · rfl

@[local simp] theorem scaleD_mul_inv (n : ℕ) (t : K) (ht : t ≠ 0) :
    scaleD n t * scaleD n t⁻¹ = 1 := by
  simpa using scaleD_inv_mul n t⁻¹ (inv_ne_zero ht)

theorem scaleD_J (n : ℕ) (t : K) :
    scaleD n t * Matrix.J (Fin n) K * scaleD n t = t • Matrix.J (Fin n) K := by
  ext i j
  cases i <;> cases j <;>
    simp [scaleD, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.J,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, mul_comm]

theorem scale_form (n : ℕ) (t : K) (v w : V n K) :
    symplecticForm n K (scaleD n t *ᵥ v) (scaleD n t *ᵥ w) =
      t * symplecticForm n K v w := by
  unfold symplecticForm
  calc
    (scaleD n t *ᵥ v) ⬝ᵥ (Matrix.J (Fin n) K *ᵥ (scaleD n t *ᵥ w))
        = v ⬝ᵥ ((scaleD n t * Matrix.J (Fin n) K * scaleD n t) *ᵥ w) := by
          rw [← Matrix.vecMul_transpose, scaleD_transpose, ← Matrix.dotProduct_mulVec]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = t * (v ⬝ᵥ (Matrix.J (Fin n) K *ᵥ w)) := by
      rw [scaleD_J, Matrix.smul_mulVec, dotProduct_smul]
      rfl

def scaleH (n : ℕ) (t : K) (ht : t ≠ 0) : MulAut (HeisenbergGroup n K) where
  toFun a := ⟨scaleD n t *ᵥ a.vec, t * a.center⟩
  invFun a := ⟨scaleD n t⁻¹ *ᵥ a.vec, t⁻¹ * a.center⟩
  left_inv a := by
    cases a
    simp [Matrix.mulVec_mulVec, ht]
  right_inv a := by
    cases a
    simp [Matrix.mulVec_mulVec, ht]
  map_mul' a b := by
    change HeisenbergGroup.mk (scaleD n t *ᵥ (a.vec + b.vec))
      (t * (a.center + b.center + (2 : K)⁻¹ * symplecticForm n K a.vec b.vec)) =
      HeisenbergGroup.mk (scaleD n t *ᵥ a.vec + scaleD n t *ᵥ b.vec)
      (t*a.center + t*b.center + (2 : K)⁻¹ *
        symplecticForm n K (scaleD n t *ᵥ a.vec) (scaleD n t *ᵥ b.vec))
    rw [Matrix.mulVec_add, scale_form]
    congr 1
    ring

def scaleSpFun (n : ℕ) (t : K) (ht : t ≠ 0) (g : Sp n K) : Sp n K :=
  ⟨scaleD n t * g.1 * scaleD n t⁻¹, by
    apply SymplecticGroup.mem_iff'.mpr
    calc
      (scaleD n t * g.1 * scaleD n t⁻¹)ᵀ * Matrix.J (Fin n) K *
          (scaleD n t * g.1 * scaleD n t⁻¹) =
          scaleD n t⁻¹ * (g.1ᵀ * (scaleD n t * Matrix.J (Fin n) K * scaleD n t) * g.1) *
            scaleD n t⁻¹ := by
              simp only [Matrix.transpose_mul, scaleD_transpose, Matrix.mul_assoc]
      _ = t • (scaleD n t⁻¹ * (g.1ᵀ * Matrix.J (Fin n) K * g.1) * scaleD n t⁻¹) := by
        rw [scaleD_J]
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = Matrix.J (Fin n) K := by
        rw [(SymplecticGroup.mem_iff').mp g.property, scaleD_J, smul_smul]
        simp [ht]⟩

theorem scaleSpFun_inv (n : ℕ) (t : K) (ht : t ≠ 0) (g : Sp n K) :
    scaleSpFun n t⁻¹ (inv_ne_zero ht) (scaleSpFun n t ht g) = g := by
  apply Subtype.ext
  change scaleD n t⁻¹ * (scaleD n t * g.1 * scaleD n t⁻¹) * scaleD n (t⁻¹)⁻¹ = g.1
  simp only [inv_inv]
  calc
    _ = (scaleD n t⁻¹ * scaleD n t) * g.1 * (scaleD n t⁻¹ * scaleD n t) := by
      simp only [Matrix.mul_assoc]
    _ = g.1 := by rw [scaleD_inv_mul n t ht]; simp

def scaleSp (n : ℕ) (t : K) (ht : t ≠ 0) : MulAut (Sp n K) where
  toFun := scaleSpFun n t ht
  invFun := scaleSpFun n t⁻¹ (inv_ne_zero ht)
  left_inv := scaleSpFun_inv n t ht
  right_inv g := by simpa using scaleSpFun_inv n t⁻¹ (inv_ne_zero ht) g
  map_mul' g h := by
    apply Subtype.ext
    change scaleD n t * (g.1 * h.1) * scaleD n t⁻¹ =
      (scaleD n t * g.1 * scaleD n t⁻¹) * (scaleD n t * h.1 * scaleD n t⁻¹)
    symm
    calc
      _ = scaleD n t * g.1 * (scaleD n t⁻¹ * scaleD n t) * h.1 * scaleD n t⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [scaleD_inv_mul n t ht]; simp [Matrix.mul_assoc]

def scale (n : ℕ) (t : K) (ht : t ≠ 0) : MulAut (JacobiGroup n K) :=
  SemidirectProduct.congr (scaleH n t ht) (scaleSp n t ht) (fun g => by
    apply MulEquiv.ext
    intro a
    change HeisenbergGroup.mk (scaleD n t *ᵥ (g.1 *ᵥ a.vec)) (t*a.center) =
      HeisenbergGroup.mk ((scaleD n t * g.1 * scaleD n t⁻¹) *ᵥ (scaleD n t *ᵥ a.vec)) (t*a.center)
    congr 1
    simp only [Matrix.mulVec_mulVec]
    congr 1
    symm
    calc
      _ = scaleD n t * g.1 * (scaleD n t⁻¹ * scaleD n t) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [scaleD_inv_mul n t ht]; simp)

@[local simp] theorem scale_vec_inl (n : ℕ) (t : K) (ht : t ≠ 0)
    (x : JacobiGroup n K) (i : Fin n) :
    (scale n t ht x).left.vec (Sum.inl i) = t * x.left.vec (Sum.inl i) := by
  change (scaleD n t *ᵥ x.left.vec) (Sum.inl i) = _
  simp [scaleD, Matrix.mulVec_diagonal]

@[local simp] theorem scale_vec_inr (n : ℕ) (t : K) (ht : t ≠ 0)
    (x : JacobiGroup n K) (i : Fin n) :
    (scale n t ht x).left.vec (Sum.inr i) = x.left.vec (Sum.inr i) := by
  change (scaleD n t *ᵥ x.left.vec) (Sum.inr i) = _
  simp [scaleD, Matrix.mulVec_diagonal]

@[local simp] theorem scale_center (n : ℕ) (t : K) (ht : t ≠ 0)
    (x : JacobiGroup n K) : (scale n t ht x).left.center = t * x.left.center := rfl

theorem continuous_scale (n : ℕ) (t : K) (ht : t ≠ 0) : Continuous (scale n t ht) := by
  have hL : Continuous (fun x : JacobiGroup n K => x.left) :=
    continuous_fst.comp (continuous_induced_dom (f := fun x : JacobiGroup n K => (x.left, x.right)))
  have hR : Continuous (fun x : JacobiGroup n K => x.right) :=
    continuous_snd.comp (continuous_induced_dom (f := fun x : JacobiGroup n K => (x.left, x.right)))
  have hV : Continuous (fun x : JacobiGroup n K => x.left.vec) :=
    (continuous_fst.comp (continuous_induced_dom (f := fun a : HeisenbergGroup n K => (a.vec,a.center)))).comp hL
  have hZ : Continuous (fun x : JacobiGroup n K => x.left.center) :=
    (continuous_snd.comp (continuous_induced_dom (f := fun a : HeisenbergGroup n K => (a.vec,a.center)))).comp hL
  rw [continuous_induced_rng, continuous_prodMk]
  constructor
  · rw [continuous_induced_rng, continuous_prodMk]
    exact ⟨continuous_const.matrix_mulVec hV, continuous_const.mul hZ⟩
  · rw [continuous_induced_rng]
    exact (continuous_const.matrix_mul (continuous_subtype_val.comp hR)).matrix_mul continuous_const

@[local simp] theorem scale_cen (n : ℕ) (t : K) (ht : t ≠ 0) (u : K) :
    scale n t ht (cen n u) = cen n (t*u) := by
  apply SemidirectProduct.ext
  · change HeisenbergGroup.mk (scaleD n t *ᵥ 0) (t*u) = HeisenbergGroup.mk 0 (t*u)
    simp
  · change scaleSp n t ht 1 = 1
    exact map_one _

end Jac
end
end

section
/- 在给定的非零中心投影下，寻找两个相邻中心球的不动投影之差非零的层。 -/
noncomputable section
open scoped Classical
open OMA.S_mo_227551 OMA.S_mo_227551.Fixed
open Set Topology Matrix
namespace Jac.Center

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

lemma cen_zero : cen n (0 : K) = 1 := rfl

lemma cen_add (s t : K) : cen n (s + t) = cen n s * cen n t := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, cen, map_one, MulAut.one_apply]
    change HeisenbergGroup.mk 0 (s + t) =
      HeisenbergGroup.mk (0 + 0) (s + t + (2 : K)⁻¹ * symplecticForm n K 0 0)
    simp [symplecticForm]
  · simp [cen]

lemma cen_neg (t : K) : cen n (-t) = (cen n t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cen_add]
  simp [cen_zero]

lemma cen_comm (t : K) (g : JacobiGroup n K) : cen n t * g = g * cen n t := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, cen, map_one, MulAut.one_apply]
    change HeisenbergGroup.mk (0 + g.left.vec)
      (t + g.left.center + (2 : K)⁻¹ * symplecticForm n K 0 g.left.vec) =
      HeisenbergGroup.mk (g.left.vec + g.right.1 *ᵥ 0)
      (g.left.center + t + (2 : K)⁻¹ * symplecticForm n K g.left.vec (g.right.1 *ᵥ 0))
    simp [symplecticForm, add_comm]
  · simp [cen]

lemma continuous_cen : Continuous (cen n : K → JacobiGroup n K) := by
  rw [continuous_induced_rng]
  apply Continuous.prodMk _ continuous_const
  rw [continuous_induced_rng]
  exact continuous_const.prodMk continuous_id

variable [IsUltrametricDist K]

def ballSubgroup (r : ℝ) (hr : 0 ≤ r) : Subgroup (JacobiGroup n K) where
  carrier := {g | ∃ t : K, ‖t‖ ≤ r ∧ g = cen n t}
  one_mem' := ⟨0, by simpa using hr, cen_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s+t, (IsUltrametricDist.norm_add_le_max s t).trans (max_le hs ht), (cen_add s t).symm⟩
  inv_mem' := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨-t, by simpa using ht, (cen_neg t).symm⟩

lemma ballSubgroup_mono {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) :
    ballSubgroup (n := n) (K := K) r hr ≤ ballSubgroup s hs := by
  rintro g ⟨t, ht, rfl⟩
  exact ⟨t, ht.trans hrs, rfl⟩

section Hilbert
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : JacobiGroup n K →* (H →L[ℂ] H))
  (hU : ∀ g, star (U g) = U g⁻¹)

include hU in
lemma fixed_ball_comm (r : ℝ) (hr : 0 ≤ r) (g : JacobiGroup n K) :
    fixed U (ballSubgroup r hr) * U g = U g * fixed U (ballSubgroup r hr) := by
  apply commute_fixed
  · rintro _ ⟨t, ht, rfl⟩
    rw [← map_mul, ← map_mul, cen_comm]
  · rintro _ ⟨t, ht, rfl⟩
    rw [hU, ← map_mul, ← map_mul, cen_comm]

lemma fixed_nested {L L' : Subgroup (JacobiGroup n K)} (h : L ≤ L') :
    fixed U L * fixed U L' = fixed U L' := by
  ext x
  apply (fixed_apply_eq_self_iff U L _).mpr
  intro g hg
  exact Submodule.starProjection_apply_mem (fixedSpace U L') x g (h hg)

end Hilbert

section Convex
variable {G H : Type} [Group G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 800000 in
lemma convex_orbit_fixed (U : G →* (H →L[ℂ] H))
    (hU : ∀ g, star (U g) = U g⁻¹) (L : Subgroup G) (x : H) :
    ∃ y ∈ closure (convexHull ℝ (Set.range (fun g : L => U g x))),
      ∀ g ∈ L, U g y = y := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  let S := closure (convexHull ℝ (Set.range (fun g : L => U g x)))
  have hcv : Convex ℝ S := (convex_convexHull ℝ _).closure
  have hne : S.Nonempty := ⟨x, subset_closure (subset_convexHull ℝ _ ⟨1, by simp⟩)⟩
  have hinv (g : G) (hg : g ∈ L) : ∀ y ∈ S, U g y ∈ S := by
    apply closure_minimal _ (isClosed_closure.preimage (U g).continuous)
    apply convexHull_min _ (hcv.linear_preimage ((U g).restrictScalars ℝ).toLinearMap)
    rintro y ⟨k, rfl⟩
    apply subset_closure
    apply subset_convexHull
    exact ⟨⟨g*k, L.mul_mem hg k.property⟩, by simp [map_mul, mul_apply_eq_comp]⟩
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne
    isClosed_closure.isComplete hcv (0 : H)
  refine ⟨y, hy, ?_⟩
  intro g hg
  have hu : U g ∈ unitary (H →L[ℂ] H) := by
    constructor <;> simp [hU, ← map_mul]
  have hn := (U g).norm_map_of_mem_unitary hu y
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hcv hy).mp hmin (U g y) (hinv g hg y hy)
  simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hi
  have hupp := real_inner_le_norm (U g y) y
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) hn.le
  simp only [RCLike.re_to_real]
  rw [real_inner_comm] at hupp ⊢
  rw [hn] at hupp
  nlinarith only [hi, hupp]

end Convex

section Main
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : JacobiGroup n K →* (H →L[ℂ] H))

noncomputable def radiusProjection (q : K) (k : ℤ) : H →L[ℂ] H :=
  fixed U (ballSubgroup (‖q‖ ^ k) (zpow_nonneg (norm_nonneg q) k))

set_option maxHeartbeats 800000 in
lemma small_projection_nonzero (q : K) (hd : discrete q)
    (hU : ∀ g, star (U g) = U g⁻¹)
    (hC : ∀ x, Continuous (fun g => U g x))
    (z : H →L[ℂ] H) (hz : IsStarProjection z) (hz0 : z ≠ 0)
    (hzc : ∀ g, U g * z = z * U g) :
    ∃ k : ℤ, radiusProjection U q k * z ≠ 0 := by
  have hex : ∃ a : H, z a ≠ 0 := by
    by_contra! h
    apply hz0
    ext a
    exact h a
  obtain ⟨a, ha⟩ := hex
  let x := z a
  have hx : x ≠ 0 := ha
  have hzx : z x = x := DFunLike.congr_fun hz.isIdempotentElem.eq a
  have hc : Continuous (fun t : K => U (cen n t) x) := (hC x).comp continuous_cen
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0 : K)))
    (‖x‖ / 2) (by positivity)
  obtain ⟨b, hb, hbδ⟩ := NormedField.exists_norm_lt K hδ
  obtain ⟨k, hk⟩ := hd.2 b (norm_pos_iff.mp hb)
  let L := ballSubgroup (n := n) (K := K) (‖q‖ ^ k) (zpow_nonneg (norm_nonneg q) k)
  let Z : Submodule ℝ H := LinearMap.ker ((z.restrictScalars ℝ - 1).toLinearMap)
  have hZclosed : IsClosed (Z : Set H) := (z.restrictScalars ℝ - 1).isClosed_ker
  obtain ⟨y, hy, hfix⟩ := convex_orbit_fixed U hU L x
  have hyZ : y ∈ Z := by
    apply closure_minimal _ hZclosed hy
    apply convexHull_min _ Z.convex
    rintro w ⟨g, rfl⟩
    change z (U g x) - U g x = 0
    have hh : U g (z x) = z (U g x) := DFunLike.congr_fun (hzc g) x
    rw [← hh, hzx, sub_self]
  have hzy : z y = y := sub_eq_zero.mp hyZ
  have hyball : y ∈ Metric.closedBall x (‖x‖ / 2) := by
    apply closure_minimal _ Metric.isClosed_closedBall hy
    apply convexHull_min _ (convex_closedBall x (‖x‖ / 2))
    rintro w ⟨g, rfl⟩
    rcases g.property with ⟨t, ht, heq⟩
    have htδ : dist t 0 < δ := by
      simpa only [dist_zero_right] using ht.trans_lt (hk ▸ hbδ)
    have hh := hclose htδ
    simpa only [heq, cen_zero, map_one, ContinuousLinearMap.one_apply,
      Metric.mem_closedBall] using hh.le
  have hy0 : y ≠ 0 := by
    intro hh
    rw [hh, Metric.mem_closedBall, dist_zero_left] at hyball
    have := norm_pos_iff.mpr hx
    linarith
  refine ⟨k, ?_⟩
  intro hh
  apply hy0
  have hf : radiusProjection U q k y = y := (fixed_apply_eq_self_iff U L y).mpr hfix
  have he := DFunLike.congr_fun hh y
  simpa only [mul_apply_eq_comp, hzy, hf, ContinuousLinearMap.zero_apply] using he

set_option maxHeartbeats 800000 in
lemma exists_projection_step (q : K) (hd : discrete q)
    (hU : ∀ g, star (U g) = U g⁻¹)
    (hC : ∀ x, Continuous (fun g => U g x))
    (hnofix : ∀ x, (∀ t, U (cen n t) x = x) → x = 0)
    (z : H →L[ℂ] H) (hz : IsStarProjection z) (hz0 : z ≠ 0)
    (hzc : ∀ g, U g * z = z * U g) :
    ∃ k : ℤ, (radiusProjection U q k - radiusProjection U q (k+1)) * z ≠ 0 := by
  obtain ⟨k, hk⟩ := small_projection_nonzero U q hd hU hC z hz hz0 hzc
  by_contra! h
  have heq (j : ℤ) : radiusProjection U q j * z = radiusProjection U q (j+1) * z := by
    exact sub_eq_zero.mp (by simpa only [sub_mul] using h j)
  have heqn (j : ℕ) : radiusProjection U q (k+j) * z = radiusProjection U q k * z := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc, ← heq, ih]
  apply hk
  ext x
  apply hnofix
  intro t
  by_cases ht : t = 0
  · simp [ht, cen_zero]
  obtain ⟨m, hm⟩ := hd.2 t ht
  let j := (m-k).toNat
  have hmk : m ≤ k + (j : ℤ) := by dsimp [j]; omega
  have htmem : cen n t ∈ ballSubgroup (‖q‖ ^ (k+(j : ℤ)))
      (zpow_nonneg (norm_nonneg q) (k+(j : ℤ))) :=
    ⟨t, hm ▸ zpow_le_zpow_right₀ hd.1.le hmk, rfl⟩
  rw [← heqn j]
  have hh : U (cen n t) * (radiusProjection U q (k+(j : ℤ)) * z) =
      radiusProjection U q (k+(j : ℤ)) * z := by
    rw [← mul_assoc]
    exact congrArg (fun T : H →L[ℂ] H => T * z) (mul_fixed U _ htmem)
  exact DFunLike.congr_fun hh x

set_option maxHeartbeats 800000 in
theorem exists_central_shell (q : K) (hd : discrete q)
    (M : VonNeumannAlgebra H)
    (hU : ∀ g, star (U g) = U g⁻¹) (hM : ∀ g, U g ∈ M)
    (hC : ∀ x, Continuous (fun g => U g x))
    (hnofix : ∀ x, (∀ t, U (cen n t) x = x) → x = 0)
    (z : H →L[ℂ] H) (hzM : z ∈ M) (hzc : z ∈ M.commutant)
    (hz : IsStarProjection z) (hz0 : z ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ ∃ p : H →L[ℂ] H,
      p ∈ M ∧ IsStarProjection p ∧ p ≠ 0 ∧ p * z = p ∧
      (∀ g, U g * p = p * U g) ∧
      (∀ u : K, ‖u‖ ≤ 1 → U (cen n (t*u)) * p = p) ∧
      (∀ x, p x = x → (∀ u : K, ‖u‖ ≤ ‖q‖ → U (cen n (t*u)) x = x) → x = 0) := by
  have hzcU (g) : U g * z = z * U g :=
    VonNeumannAlgebra.mem_commutant_iff.mp hzc (U g) (hM g)
  obtain ⟨k, hk⟩ := exists_projection_step U q hd hU hC hnofix z hz hz0 hzcU
  let P := radiusProjection U q k
  let Q := radiusProjection U q (k+1)
  have hP : IsStarProjection P := fixed_isStarProjection U _
  have hQ : IsStarProjection Q := fixed_isStarProjection U _
  have hPM : P ∈ M := fixed_mem U _ M hM
  have hQM : Q ∈ M := fixed_mem U _ M hM
  have hPQ : P * Q = Q := fixed_nested U
    (ballSubgroup_mono _ _ (zpow_le_zpow_right₀ hd.1.le (by omega : k ≤ k+1)))
  have hQP : Q * P = Q := by
    have hh := congrArg star hPQ
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using hh
  have hDM : P - Q ∈ M := M.sub_mem hPM hQM
  have hDz : Commute (P-Q) z :=
    VonNeumannAlgebra.mem_commutant_iff.mp hzc (P-Q) hDM
  let p := (P-Q) * z
  have hproj : IsStarProjection p := (hQ.sub_of_mul_eq_right hP hPQ).mul hz hDz
  have hPp : P * p = p := by
    dsimp [p]
    rw [← mul_assoc, mul_sub, hP.isIdempotentElem.eq, hPQ]
  have hQp : Q * p = 0 := by
    dsimp [p]
    rw [← mul_assoc, mul_sub, hQP, hQ.isIdempotentElem.eq, sub_self, zero_mul]
  have hq : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hd.1)
  let t := q ^ k
  have ht : t ≠ 0 := zpow_ne_zero k hq
  have htn : ‖t‖ = ‖q‖ ^ k := norm_zpow q k
  have hrnext : ‖q‖ ^ (k+1) = ‖t‖ * ‖q‖ := by
    rw [htn, zpow_add₀ (norm_ne_zero_iff.mpr hq), zpow_one]
  refine ⟨t, ht, p, M.mul_mem hDM hzM, hproj, hk, ?_, ?_, ?_, ?_⟩
  · dsimp [p]
    rw [mul_assoc, hz.isIdempotentElem.eq]
  · intro g
    have hPg : P * U g = U g * P := fixed_ball_comm U hU _ _ g
    have hQg : Q * U g = U g * Q := fixed_ball_comm U hU _ _ g
    dsimp [p]
    rw [← mul_assoc, mul_sub, ← hPg, ← hQg, ← sub_mul, mul_assoc, hzcU, ← mul_assoc]
  · intro u hu
    have huL : cen n (t*u) ∈ ballSubgroup (‖q‖ ^ k) (zpow_nonneg (norm_nonneg q) k) := by
      refine ⟨t*u, ?_, rfl⟩
      rw [norm_mul, ← htn]
      simpa using mul_le_mul_of_nonneg_left hu (norm_nonneg t)
    have hh : U (cen n (t*u)) * P = P := mul_fixed U _ huL
    calc
      U (cen n (t*u)) * p = U (cen n (t*u)) * (P * p) := by rw [hPp]
      _ = p := by rw [← mul_assoc, hh, hPp]
  · intro x hpx hfx
    have hQx : Q x = x := by
      apply (fixed_apply_eq_self_iff U _ x).mpr
      rintro g ⟨s, hs, rfl⟩
      have hsu : ‖s/t‖ ≤ ‖q‖ := by
        rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr ht)]
        rw [hrnext, mul_comm] at hs
        exact hs
      have hh := hfx (s/t) hsu
      have hts : t * (s/t) = s := by field_simp
      simpa only [hts] using hh
    have hh := DFunLike.congr_fun hQp x
    simpa only [mul_apply_eq_comp, hpx, hQx, ContinuousLinearMap.zero_apply] using hh

end Main
end Jac.Center
end
end

section
/- 利用 Heisenberg 交换子逐步扩大保持向量不动的格，直到得到标准自对偶格。 -/
noncomputable section
open scoped Classical
open OMA.S_mo_227551 Matrix
namespace Jac.Vacuum
variable {n : ℕ} {K : Type}

section Algebra
variable [Field K]

lemma omega_add_right (v w u : V n K) : (symplecticForm n K) v (w+u) = (symplecticForm n K) v w + (symplecticForm n K) v u := by
  simp [symplecticForm, Matrix.mulVec_add, dotProduct_add]
lemma omega_zero_left (v : V n K) : (symplecticForm n K) 0 v = 0 := by simp [symplecticForm]
lemma omega_zero_right (v : V n K) : (symplecticForm n K) v 0 = 0 := by simp [symplecticForm]
lemma omega_formula (v w : V n K) :
    (symplecticForm n K) v w = ∑ i : Fin n, (v (Sum.inr i) * w (Sum.inl i) - v (Sum.inl i) * w (Sum.inr i)) := by
  simp [symplecticForm, dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.one_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_eq_add_neg, add_comm]
lemma omega_skew (v w : V n K) : (symplecticForm n K) v w = -(symplecticForm n K) w v := by
  rw [omega_formula, omega_formula, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma omega_self (v : V n K) : (symplecticForm n K) v v = 0 := by
  rw [omega_formula]
  simp [mul_comm]
lemma cen_add (s t : K) : cen n (s+t) = cen n s * cen n t := by
  change SemidirectProduct.inl _ = SemidirectProduct.inl _ * SemidirectProduct.inl _
  rw [← map_mul]
  congr 1
  change HeisenbergGroup.mk 0 (s+t) = HeisenbergGroup.mk (0+0) (s+t+(2:K)⁻¹*(symplecticForm n K) 0 0)
  simp [omega_zero_left]
lemma cen_zero : cen n (0 : K) = 1 := by rfl
lemma vec_zero : vec (0 : V n K) = 1 := by rfl
lemma cen_vec (t : K) (v : V n K) : cen n t * vec v = vec v * cen n t := by
  change SemidirectProduct.inl _ * SemidirectProduct.inl _ = SemidirectProduct.inl _ * SemidirectProduct.inl _
  rw [← map_mul, ← map_mul]
  congr 1
  change HeisenbergGroup.mk (0+v) (t+0+(2:K)⁻¹*(symplecticForm n K) 0 v) =
    HeisenbergGroup.mk (v+0) (0+t+(2:K)⁻¹*(symplecticForm n K) v 0)
  simp [omega_zero_left, omega_zero_right]
lemma vec_mul (v w : V n K) :
    vec v * vec w = cen n ((2:K)⁻¹ * (symplecticForm n K) v w) * vec (v+w) := by
  change SemidirectProduct.inl _ * SemidirectProduct.inl _ = SemidirectProduct.inl _ * SemidirectProduct.inl _
  rw [← map_mul, ← map_mul]
  congr 1
  change HeisenbergGroup.mk (v+w) (0+0+(2:K)⁻¹*(symplecticForm n K) v w) =
    HeisenbergGroup.mk (0+(v+w)) ((2:K)⁻¹*(symplecticForm n K) v w+0+(2:K)⁻¹*(symplecticForm n K) 0 (v+w))
  simp [omega_zero_left]
lemma vec_comm (h2 : (2:K) ≠ 0) (v w : V n K) :
    vec v * vec w = cen n ((symplecticForm n K) v w) * (vec w * vec v) := by
  rw [vec_mul v w, vec_mul w v, ← mul_assoc, ← cen_add,
    omega_skew w v, add_comm w v]
  congr 2
  field_simp
  ring
end Algebra

section Elimination
variable {D A H I : Type*} [AddCommGroup D] [AddCommGroup A]
  [AddCommGroup H] [Module ℂ H]

lemma eliminate (C : A → H →ₗ[ℂ] H)
    (C0 : ∀ x, C 0 x = x)
    (Cadd : ∀ a b x, C (a+b) x = C a (C b x))
    (W : Submodule ℂ H) (CW : ∀ a x, x ∈ W → C a x ∈ W)
    (S : Finset I) (f : I → D →+ A)
    (sep : ∀ i ∈ S, ∀ z ∈ W, (∀ s, C (f i s) z = z) → z = 0)
    (z : H) (hz : z ∈ W) (b : I → H) (hb : ∀ i ∈ S, b i ∈ W)
    (heq : ∀ u, z + ∑ i ∈ S, C (f i u) (b i) = 0) : z = 0 := by
  classical
  induction S using Finset.induction_on generalizing z b with
  | empty => simpa using heq 0
  | @insert i S hi ih =>
    apply sep i (Finset.mem_insert_self _ _) z hz
    intro s
    let z' := z - C (f i s) z
    let b' := fun j => C (f j s) (b j) - C (f i s) (b j)
    have hz' : z' ∈ W := W.sub_mem hz (CW _ _ hz)
    have hb' : ∀ j ∈ S, b' j ∈ W := by
      intro j hj
      exact W.sub_mem (CW _ _ (hb j (Finset.mem_insert_of_mem hj)))
        (CW _ _ (hb j (Finset.mem_insert_of_mem hj)))
    have comm (a c : A) (w : H) : C a (C c w) = C c (C a w) := by
      rw [← Cadd, ← Cadd, add_comm]
    have heq' : ∀ u, z' + ∑ j ∈ S, C (f j u) (b' j) = 0 := by
      intro u
      have h1 := heq (u+s)
      have h2 := congrArg (C (f i s)) (heq u)
      simp only [Finset.sum_insert hi, map_add, map_sum, map_zero] at h1 h2
      have h3 := congrArg₂ (fun a b : H => a-b) h1 h2
      simp only [map_add, Cadd] at h3
      rw [comm (f i u) (f i s) (b i)] at h3
      have hh : ∀ j, C (f j u) (b' j) =
          C (f j u) (C (f j s) (b j)) - C (f i s) (C (f j u) (b j)) := by
        intro j
        simp only [b', map_sub, comm (f j u) (f i s)]
      simp_rw [hh]
      rw [Finset.sum_sub_distrib]
      dsimp [z']
      convert h3 using 1 <;> abel
    have hh := ih (fun j hj => sep j (Finset.mem_insert_of_mem hj)) z' hz' b' hb' heq'
    exact (sub_eq_zero.mp hh).symm
end Elimination

section Norm
variable [NontriviallyNormedField K] [IsUltrametricDist K]

lemma sum_norm_bound {I : Type*} (S : Finset I) (f : I → K) {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ i ∈ S, ‖f i‖ ≤ R) : ‖∑ i ∈ S, f i‖ ≤ R := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hR
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))))

lemma omega_bound {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    {v w : V n K} (hv : ∀ i, ‖v i‖ ≤ R) (hw : ∀ i, ‖w i‖ ≤ S) :
    ‖(symplecticForm n K) v w‖ ≤ R*S := by
  rw [omega_formula]
  apply sum_norm_bound _ _ (mul_nonneg hR hS)
  intro i hi
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_neg, norm_mul, norm_mul]
  exact max_le (mul_le_mul (hv _) (hw _) (norm_nonneg _) hR)
    (mul_le_mul (hv _) (hw _) (norm_nonneg _) hR)

def ballSub (R : ℝ) (hR : 0 ≤ R) : AddSubgroup (V n K) where
  carrier := {v | ∀ i, ‖v i‖ ≤ R}
  zero_mem' := by simpa using fun _ : Id n => hR
  add_mem' := by
    intro v w hv hw i
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv i) (hw i))
  neg_mem' := by intro v hv i; simpa using hv i

lemma ballSub_set (R : ℝ) (hR : 0 ≤ R) :
    (ballSub (n:=n) (K:=K) R hR : Set (V n K)) = Metric.closedBall 0 R := by
  ext v
  change (∀ i, ‖v i‖ ≤ R) ↔ dist v 0 ≤ R
  rw [dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hR).symm

lemma ballSub_open (R : ℝ) (hR : 0 < R) :
    IsOpen (ballSub (n:=n) (K:=K) R hR.le : Set (V n K)) := by
  rw [ballSub_set]
  exact IsUltrametricDist.isOpen_closedBall _ hR.ne'

abbrev lattice := ballSub (n:=n) (K:=K) 1 zero_le_one

def small (a : K) : AddSubgroup (lattice (n:=n) (K:=K)) :=
  (ballSub ‖a‖ (norm_nonneg a)).comap (lattice.subtype)

lemma finite_small [ProperSpace K] (a : K) (ha : a ≠ 0) :
    Finite (lattice (n:=n) (K:=K) ⧸ small (n:=n) a) := by
  have hc : IsCompact (lattice (n:=n) (K:=K) : Set (V n K)) := by
    rw [ballSub_set]
    exact isCompact_closedBall _ _
  letI : CompactSpace (lattice (n:=n) (K:=K)) := isCompact_iff_compactSpace.mp hc
  apply AddSubgroup.quotient_finite_of_isOpen
  exact (ballSub_open ‖a‖ (norm_pos_iff.mpr ha)).preimage continuous_subtype_val

lemma discrete_gap {q t : K} (hd : discrete q) (ht : 1 < ‖t‖) : ‖q‖ ≤ ‖t‖ := by
  obtain ⟨j, hj⟩ := hd.2 t (by intro h; rw [h, norm_zero] at ht; linarith)
  rw [hj] at ht ⊢
  have hjp : (0 : ℤ) < j := (one_lt_zpow_iff_right₀ hd.1).mp ht
  simpa using zpow_le_zpow_right₀ hd.1.le (show (1 : ℤ) ≤ j by omega)

lemma omega_single_left (v : V n K) (i : Fin n) (c : K) :
    (symplecticForm n K) v (Pi.single (Sum.inl i) c) = v (Sum.inr i) * c := by
  rw [omega_formula]
  simp [Pi.single_apply, Finset.sum_ite_eq', mul_ite]
lemma omega_single_right (v : V n K) (i : Fin n) (c : K) :
    (symplecticForm n K) v (Pi.single (Sum.inr i) c) = -(v (Sum.inl i) * c) := by
  rw [omega_formula]
  simp [Pi.single_apply, Finset.sum_ite_eq', mul_ite, Finset.sum_neg_distrib]

lemma pairing_surjective {q a : K} (hd : discrete q) (ha : a ≠ 0)
    (v : V n K) (hv : ¬ ∀ i, ‖v i‖ ≤ ‖a‖)
    (t : K) (ht : ‖t‖ ≤ ‖q‖) :
    ∃ u : V n K, (∀ i, ‖u i‖ ≤ ‖a‖⁻¹) ∧ (symplecticForm n K) v u = t := by
  push_neg at hv
  obtain ⟨i, hi⟩ := hv
  have hva : v i ≠ 0 := by
    intro h
    rw [h, norm_zero] at hi
    exact (not_lt_of_ge (norm_nonneg a)) hi
  have hgap : ‖q‖ ≤ ‖v i‖ / ‖a‖ := by
    rw [← norm_div]
    apply discrete_gap hd
    rw [norm_div]
    exact (one_lt_div (norm_pos_iff.mpr ha)).mpr hi
  have hbound : ‖t / v i‖ ≤ ‖a‖⁻¹ := by
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hva)).mpr
    calc
      ‖t‖ ≤ ‖q‖ := ht
      _ ≤ ‖v i‖ / ‖a‖ := hgap
      _ = ‖a‖⁻¹ * ‖v i‖ := by ring
  cases i with
  | inl j =>
    refine ⟨Pi.single (Sum.inr j) (-t / v (Sum.inl j)), ?_, ?_⟩
    · intro k
      by_cases hk : k = Sum.inr j
      · subst k; simpa using hbound
      · simp [Pi.single_apply, hk, inv_nonneg.mpr (norm_nonneg a)]
    · rw [omega_single_right]
      field_simp
  | inr j =>
    refine ⟨Pi.single (Sum.inl j) (t / v (Sum.inr j)), ?_, ?_⟩
    · intro k
      by_cases hk : k = Sum.inl j
      · subst k; simpa using hbound
      · simp [Pi.single_apply, hk, inv_nonneg.mpr (norm_nonneg a)]
    · rw [omega_single_left]
      field_simp
end Norm

section Averaging
variable {L H : Type*} [AddCommGroup L] [AddCommGroup H] [Module ℂ H]

def representative (P : AddSubgroup L) (j : L ⧸ P) : L :=
  if j = 0 then 0 else (QuotientAddGroup.mk'_surjective P j).choose

lemma representative_spec (P : AddSubgroup L) (j : L ⧸ P) :
    QuotientAddGroup.mk' P (representative P j) = j := by
  classical
  unfold representative
  split_ifs with h
  · simp [h]
  · exact (QuotientAddGroup.mk'_surjective P j).choose_spec

lemma representative_zero (P : AddSubgroup L) : representative P 0 = 0 := by
  simp [representative]

lemma average_fixed (P : AddSubgroup L) [Fintype (L ⧸ P)]
    (T : L → H →ₗ[ℂ] H) (W : Submodule ℂ H)
    (TW : ∀ v z, z ∈ W → T v z ∈ W)
    (Tadd : ∀ v w z, z ∈ W → T (v+w) z = T v (T w z))
    (z : H) (hz : z ∈ W) (hP : ∀ p ∈ P, T p z = z) :
    (∑ j : L ⧸ P, T (representative P j) z) ∈ W ∧
    ∀ v, T v (∑ j : L ⧸ P, T (representative P j) z) =
      ∑ j : L ⧸ P, T (representative P j) z := by
  classical
  refine ⟨W.sum_mem (fun j hj => TW _ _ hz), ?_⟩
  have horbit (v : L) : T (representative P (QuotientAddGroup.mk' P v)) z = T v z := by
    let p := representative P (QuotientAddGroup.mk' P v) - v
    have hp : p ∈ P := by
      apply (QuotientAddGroup.eq_zero_iff p).mp
      change QuotientAddGroup.mk' P p = 0
      dsimp only [p]
      rw [map_sub, representative_spec, sub_self]
    have hv : representative P (QuotientAddGroup.mk' P v) = v+p := by dsimp [p]; abel
    rw [hv, Tadd _ _ _ hz, hP _ hp]
  intro v
  rw [map_sum]
  calc
    (∑ j : L ⧸ P, T v (T (representative P j) z)) =
        ∑ j : L ⧸ P, T (representative P (QuotientAddGroup.mk' P v + j)) z := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Tadd _ _ _ hz, ← horbit (v + representative P j), map_add, representative_spec]
    _ = ∑ j : L ⧸ P, T (representative P j) z := by
      exact Equiv.sum_comp (Equiv.addLeft (QuotientAddGroup.mk' P v))
        (fun j : L ⧸ P => T (representative P j) z)
end Averaging

section Representation
variable [NontriviallyNormedField K] [IsUltrametricDist K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : JacobiGroup n K →* (H →L[ℂ] H))

lemma apply_mul (g h : JacobiGroup n K) (z : H) : U (g*h) z = U g (U h z) := by
  rw [map_mul]; rfl
lemma apply_one (z : H) : U 1 z = z := by simp
lemma apply_injective (g : JacobiGroup n K) : Function.Injective (U g) := by
  intro x y h
  have hh := congrArg (U g⁻¹) h
  simpa only [← apply_mul, inv_mul_cancel, apply_one] using hh
lemma center_vector (t : K) (v : V n K) (z : H) :
    U (cen n t) (U (vec v) z) = U (vec v) (U (cen n t) z) := by
  rw [← apply_mul, ← apply_mul, cen_vec]

lemma lattice_add (W : Submodule ℂ H)
    (hW : ∀ g, ∀ z ∈ W, U g z ∈ W)
    (hO : ∀ z ∈ W, ∀ t : K, ‖t‖ ≤ 1 → U (cen n t) z = z)
    (h2 : ‖(2:K)‖ = 1) (v w : lattice (n:=n) (K:=K))
    (z : H) (hz : z ∈ W) :
    U (vec ((v+w : lattice (n:=n) (K:=K)) : V n K)) z = U (vec v) (U (vec w) z) := by
  rw [← apply_mul, vec_mul, apply_mul]
  symm
  apply hO _ (hW _ _ hz)
  rw [norm_mul, norm_inv, h2, inv_one, one_mul]
  simpa using omega_bound zero_le_one zero_le_one v.property w.property

lemma translated_small_fixed (W : Submodule ℂ H)
    (hW : ∀ g, ∀ z ∈ W, U g z ∈ W)
    (hO : ∀ z ∈ W, ∀ t : K, ‖t‖ ≤ 1 → U (cen n t) z = z)
    (h2 : ‖(2:K)‖ = 1) {a : K} (ha : a ≠ 0)
    (x : H) (hx : x ∈ W)
    (hxP : ∀ p : V n K, (∀ i, ‖p i‖ ≤ ‖a‖) → U (vec p) x = x)
    (u : V n K) (hu : ∀ i, ‖u i‖ ≤ ‖a‖⁻¹)
    (p : V n K) (hp : ∀ i, ‖p i‖ ≤ ‖a‖) :
    U (vec p) (U (vec u) x) = U (vec u) x := by
  have htwo : (2:K) ≠ 0 := by intro h; simpa [h] using h2
  rw [← apply_mul, vec_comm htwo, apply_mul, apply_mul, hxP p hp]
  apply hO _ (hW _ _ hx)
  simpa [mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha)] using
    omega_bound (norm_nonneg a) (inv_nonneg.mpr (norm_nonneg a)) hp hu

theorem exists_lattice_fixed [ProperSpace K] (q : K) (hd : discrete q)
    (h2 : ‖(2:K)‖ = 1) (W : Submodule ℂ H)
    (hW : ∀ g, ∀ z ∈ W, U g z ∈ W)
    (hO : ∀ z ∈ W, ∀ t : K, ‖t‖ ≤ 1 → U (cen n t) z = z)
    (hqO : ∀ z ∈ W, (∀ t : K, ‖t‖ ≤ ‖q‖ → U (cen n t) z = z) → z = 0)
    (x : H) (hx : x ∈ W) (hx0 : x ≠ 0)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hxr : ∀ v : V n K, (∀ i, ‖v i‖ ≤ r) → U (vec v) x = x) :
    ∃ y ∈ W, y ≠ 0 ∧ ∀ v : V n K, lat v → U (vec v) y = y := by
  classical
  obtain ⟨a, ha0, har⟩ := NormedField.exists_norm_lt K hr0
  have ha : a ≠ 0 := norm_pos_iff.mp ha0
  have hxP : ∀ p : V n K, (∀ i, ‖p i‖ ≤ ‖a‖) → U (vec p) x = x :=
    fun p hp => hxr p (fun i => (hp i).trans har.le)
  let L := lattice (n:=n) (K:=K)
  let P : AddSubgroup L := small a
  let D := ballSub (n:=n) (K:=K) ‖a‖⁻¹ (inv_nonneg.mpr ha0.le)
  let Q := L ⧸ P
  letI : Finite Q := finite_small a ha
  letI : Fintype Q := Fintype.ofFinite Q
  let T : L → H →ₗ[ℂ] H := fun v => (U (vec v)).toLinearMap
  let C : K → H →ₗ[ℂ] H := fun t => (U (cen n t)).toLinearMap
  let rep : Q → L := representative P
  let b : Q → H := fun j => U (vec (rep j)) x
  let f : Q → D →+ K := fun j =>
    { toFun := fun u => (symplecticForm n K) (rep j) u
      map_zero' := omega_zero_right _
      map_add' := fun u v => omega_add_right _ _ _ }
  let avg : D → H := fun u => ∑ j : Q, U (vec (rep j)) (U (vec u) x)
  have havg (u : D) : avg u ∈ W ∧ ∀ v : L, U (vec v) (avg u) = avg u := by
    apply average_fixed P T W
      (fun v z hz => hW _ _ hz)
      (fun v w z hz => lattice_add U W hW hO h2 v w z hz)
      (U (vec u) x) (hW _ _ hx)
    intro p hp
    exact translated_small_fixed U W hW hO h2 ha x hx hxP u u.property p hp
  by_contra hno
  have hzero (u : D) : avg u = 0 := by
    by_contra hu
    apply hno
    refine ⟨avg u, (havg u).1, hu, ?_⟩
    intro v hv
    exact (havg u).2 ⟨v, hv⟩
  have htwo : (2:K) ≠ 0 := by intro h; simpa [h] using h2
  have heq (u : D) : ∑ j : Q, C (f j u) (b j) = 0 := by
    apply apply_injective U (vec u)
    rw [map_zero, map_sum]
    calc
      (∑ j : Q, U (vec u) (C (f j u) (b j))) = avg u := by
        apply Finset.sum_congr rfl
        intro j hj
        change U (vec u) (U (cen n ((symplecticForm n K) (rep j) u)) (U (vec (rep j)) x)) = _
        rw [← center_vector, ← apply_mul U (vec u) (vec (rep j)),
          ← apply_mul, ← vec_comm htwo, apply_mul]
      _ = 0 := hzero u
  have hrep0 : rep 0 = 0 := representative_zero P
  have hb0 : b 0 = x := by simp [b, hrep0, vec_zero, apply_one]
  have hf0 (u : D) : f 0 u = 0 := by
    change (symplecticForm n K) (rep 0) u = 0
    rw [hrep0]
    exact omega_zero_left _
  have C0 (z : H) : C 0 z = z := by simp [C, cen_zero]
  have Cadd (s t : K) (z : H) : C (s+t) z = C s (C t z) := by
    change U (cen n (s+t)) z = U (cen n s) (U (cen n t) z)
    rw [cen_add, apply_mul]
  have hsep : ∀ j ∈ (Finset.univ : Finset Q).erase 0,
      ∀ z ∈ W, (∀ u : D, C (f j u) z = z) → z = 0 := by
    intro j hj z hz hfix
    apply hqO z hz
    intro t ht
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hjP : ¬ ∀ i, ‖(rep j : V n K) i‖ ≤ ‖a‖ := by
      intro h
      have hm : rep j ∈ P := h
      have he : QuotientAddGroup.mk' P (rep j) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr hm
      change QuotientAddGroup.mk' P (representative P j) = 0 at he
      rw [representative_spec] at he
      exact hj0 he
    obtain ⟨u, hu, hut⟩ := pairing_surjective (n:=n) (K:=K) hd ha (rep j : V n K) hjP t ht
    have hh := hfix ⟨u, hu⟩
    change U (cen n ((symplecticForm n K) (rep j) u)) z = z at hh
    rwa [hut] at hh
  have hconst (u : D) : x + ∑ j ∈ (Finset.univ : Finset Q).erase 0, C (f j u) (b j) = 0 := by
    have h := heq u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Q)), hf0, hb0, C0] at h
    exact h
  exact hx0 (eliminate C C0 Cadd W (fun t z hz => hW _ _ hz)
    (Finset.univ.erase 0) f hsep x hx b
    (fun j hj => hW _ _ hx) hconst)

end Representation
end Jac.Vacuum
end
end

section
/- 用闭凸包中范数最小的点构造不动向量，同时保留给定中心分量。 -/
noncomputable section
open scoped Classical Matrix.Norms.Elementwise
open OMA.S_mo_227551 OMA.S_mo_227551.Fixed Matrix
namespace Jac.Nonzero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma norm_rep {G : Type*} [Group G] (U : G →* (H →L[ℂ] H))
    (hU : ∀ g, star (U g) = U g⁻¹) (g : G) (x : H) : ‖U g x‖ = ‖x‖ := by
  apply (U g).norm_map_iff_adjoint_comp_self.mpr
  change star (U g) * U g = 1
  rw [hU, ← map_mul, inv_mul_cancel, map_one]

lemma hull_invariant (S : Set H) (T : H →L[ℂ] H) (hT : ∀ x ∈ S, T x ∈ S) :
    ∀ x ∈ closedConvexHull ℝ S, T x ∈ closedConvexHull ℝ S := by
  apply closedConvexHull_min
  · intro x hx
    exact subset_closedConvexHull (hT x hx)
  · exact convex_closedConvexHull.linear_preimage (T.restrictScalars ℝ).toLinearMap
  · exact isClosed_closedConvexHull.preimage T.continuous

lemma exists_fixed_in_hull {ι : Type*} (S : Set H) (hne : S.Nonempty)
    (T : ι → H →L[ℂ] H) (hT : ∀ i, ∀ x ∈ S, T i x ∈ S)
    (hnorm : ∀ i x, ‖T i x‖ = ‖x‖) :
    ∃ y ∈ closedConvexHull ℝ S, ∀ i, T i y = y := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  rcases exists_norm_eq_iInf_of_complete_convex
    (hne.mono subset_closedConvexHull) isClosed_closedConvexHull.isComplete
    convex_closedConvexHull (0 : H) with ⟨y, hy, hmin⟩
  refine ⟨y, hy, fun i => ?_⟩
  have hiy := hull_invariant S (T i) (hT i) y hy
  have hmin' : ‖(0 : H) - T i y‖ = ⨅ w : closedConvexHull ℝ S, ‖(0 : H) - w‖ := by
    simpa only [zero_sub, norm_neg, hnorm] using hmin
  have h₁ := (norm_eq_iInf_iff_real_inner_le_zero convex_closedConvexHull hy).mp hmin
    (T i y) hiy
  have h₂ := (norm_eq_iInf_iff_real_inner_le_zero convex_closedConvexHull hiy).mp hmin' y hy
  apply sub_eq_zero.mp
  apply real_inner_self_nonpos.mp
  simp only [zero_sub, inner_neg_left, inner_sub_right] at h₁ h₂
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

lemma hull_projected (S : Set H) (p : H →L[ℂ] H) (hS : ∀ x ∈ S, p x = x) :
    ∀ x ∈ closedConvexHull ℝ S, p x = x := by
  apply closedConvexHull_min hS
  · change Convex ℝ {x | p x = x}
    intro x hx y hy a b ha hb hab
    change p (a • x + b • y) = a • x + b • y
    change (p.restrictScalars ℝ) (a • x + b • y) = _
    rw [map_add, map_smul, map_smul]
    change a • p x + b • p y = _
    rw [hx, hy]
  · exact isClosed_eq p.continuous continuous_id

lemma hull_nonzero (S : Set H) (x : H) (hx : x ≠ 0)
    (hS : ∀ z ∈ S, ‖z - x‖ ≤ ‖x‖ / 2) :
    ∀ z ∈ closedConvexHull ℝ S, z ≠ 0 := by
  have hs : closedConvexHull ℝ S ⊆ Metric.closedBall x (‖x‖ / 2) :=
    closedConvexHull_min (by intro z hz; simpa only [Metric.mem_closedBall, dist_eq_norm] using hS z hz)
      (convex_closedBall x _) Metric.isClosed_closedBall
  intro z hz heq
  have h := hs hz
  rw [heq, Metric.mem_closedBall, dist_zero_left] at h
  have := norm_pos_iff.mpr hx
  linarith

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

lemma continuous_vec : Continuous (vec : V n K → JacobiGroup n K) := by
  rw [continuous_induced_rng]
  apply Continuous.prodMk _ continuous_const
  rw [continuous_induced_rng]
  exact continuous_id.prodMk continuous_const

lemma continuous_sp : Continuous (sp : Sp n K → JacobiGroup n K) := by
  rw [continuous_induced_rng]
  exact continuous_const.prodMk continuous_id

lemma vec_zero : vec (0 : V n K) = 1 := rfl
lemma sp_one : sp (1 : Sp n K) = 1 := rfl

lemma heis_mul (a b : HeisenbergGroup n K) :
    a * b = ⟨a.vec + b.vec, a.center + b.center + (2 : K)⁻¹ * symplecticForm n K a.vec b.vec⟩ := rfl

lemma vec_mul_vec (v w : V n K) :
    vec v * vec w = vec (v + w) * cen n ((2 : K)⁻¹ * symplecticForm n K v w) := by
  apply SemidirectProduct.ext
  · simp [vec, cen, SemidirectProduct.mul_left, heis_mul, symplecticForm]
  · simp [vec, cen]

lemma decompose (g : JacobiGroup n K) :
    g = vec g.left.vec * cen n g.left.center * sp g.right := by
  apply SemidirectProduct.ext
  · simp [vec, cen, sp, SemidirectProduct.mul_left, heis_mul, symplecticForm]
  · simp [vec, cen, sp]

lemma small_cocycle : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ v w : V n K, (∀ i, ‖v i‖ ≤ r) → (∀ i, ‖w i‖ ≤ r) →
      ‖(2 : K)⁻¹ * symplecticForm n K v w‖ ≤ 1 := by
  have hcont : Continuous (fun z : V n K × V n K =>
      (2 : K)⁻¹ * symplecticForm n K z.1 z.2) :=
    continuous_const.mul (continuous_fst.dotProduct (continuous_const.matrix_mulVec continuous_snd))
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0, 0))) 1 zero_lt_one
  let r := min (δ / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
  refine ⟨r, hr, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro v w hv hw
  have hv' : dist v 0 ≤ r := (dist_pi_le_iff hr.le).mpr (by simpa using hv)
  have hw' : dist w 0 ≤ r := (dist_pi_le_iff hr.le).mpr (by simpa using hw)
  have hdist : dist (v, w) (0, 0) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt hv' (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)),
      lt_of_le_of_lt hw' (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))⟩
  have := hd hdist
  simpa [symplecticForm] using this.le

lemma center_fixes (U : JacobiGroup n K →* (H →L[ℂ] H)) (p : H →L[ℂ] H)
    (ho : ∀ t : K, ‖t‖ ≤ 1 → U (cen n t) * p = p)
    {x : H} (hx : p x = x) {t : K} (ht : ‖t‖ ≤ 1) : U (cen n t) x = x := by
  calc
    U (cen n t) x = U (cen n t) (p x) := by rw [hx]
    _ = p x := DFunLike.congr_fun (ho t ht) x
    _ = x := hx

lemma projected_orbit (U : JacobiGroup n K →* (H →L[ℂ] H)) (p : H →L[ℂ] H)
    (hc : ∀ g, U g * p = p * U g) {x : H} (hx : p x = x)
    (g : JacobiGroup n K) : p (U g x) = U g x := by
  calc
    p (U g x) = U g (p x) := (DFunLike.congr_fun (hc g) x).symm
    _ = U g x := by rw [hx]

lemma exists_small_vec_fixed [IsUltrametricDist K]
    (U : JacobiGroup n K →* (H →L[ℂ] H))
    (hU : ∀ g, star (U g) = U g⁻¹) (hC : ∀ x, Continuous (fun g => U g x))
    (p : H →L[ℂ] H) (hc : ∀ g, U g * p = p * U g)
    (ho : ∀ t : K, ‖t‖ ≤ 1 → U (cen n t) * p = p)
    (x : H) (hx : p x = x) (hx0 : x ≠ 0) :
    ∃ z : H, p z = z ∧ z ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ v : V n K, (∀ i, ‖v i‖ ≤ r) → U (vec v) z = z := by
  obtain ⟨a, ha, ha1, hac⟩ := small_cocycle (n := n) (K := K)
  have hcont := (hC x).comp continuous_vec
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0))
    (‖x‖ / 2) (half_pos (norm_pos_iff.mpr hx0))
  let r := min (δ / 2) a
  have hr : 0 < r := lt_min (half_pos hδ) ha
  have hra : r ≤ a := min_le_right _ _
  let B : Set (V n K) := {v | ∀ i, ‖v i‖ ≤ r}
  let S : Set H := (fun v => U (vec v) x) '' B
  have hne : S.Nonempty := ⟨U (vec (0 : V n K)) x, 0, (by intro i; simpa using hr.le), rfl⟩
  have hinv (v : B) : ∀ z ∈ S, U (vec v.val) z ∈ S := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨v.val + w, ?_, ?_⟩
    · intro i
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (v.property i) (hw i))
    · have heq := center_fixes U p ho hx (hac v.val w
        (fun i => (v.property i).trans hra) (fun i => (hw i).trans hra))
      calc
        U (vec (v.val + w)) x = U (vec (v.val + w)) (U (cen n
            ((2 : K)⁻¹ * symplecticForm n K v.val w)) x) := by rw [heq]
        _ = U (vec v.val) (U (vec w) x) := by
          rw [← mul_apply_eq_comp, ← map_mul, ← vec_mul_vec, map_mul, mul_apply_eq_comp]
  obtain ⟨z, hz, hfix⟩ := exists_fixed_in_hull S hne
    (fun v : B => U (vec v.val)) hinv (fun v z => norm_rep U hU _ z)
  have hnear : ∀ z ∈ S, ‖z - x‖ ≤ ‖x‖ / 2 := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : dist v 0 ≤ r := (dist_pi_le_iff hr.le).mpr (by intro i; simpa using hv i)
    have h := hd (lt_of_le_of_lt hv' (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)))
    simpa only [Function.comp_apply, vec_zero, map_one, one_apply_eq_self, dist_eq_norm] using h.le
  exact ⟨z, hull_projected S p (by rintro _ ⟨v, hv, rfl⟩; exact projected_orbit U p hc hx _) z hz,
    hull_nonzero S x hx0 hnear z hz, r, hr, hra.trans_lt ha1, fun v hv => hfix ⟨v, hv⟩⟩

lemma exists_patch_fixed_of_lattice
    (U : JacobiGroup n K →* (H →L[ℂ] H))
    (hU : ∀ g, star (U g) = U g⁻¹) (hC : ∀ x, Continuous (fun g => U g x))
    (p : H →L[ℂ] H) (hc : ∀ g, U g * p = p * U g)
    (ho : ∀ t : K, ‖t‖ ≤ 1 → U (cen n t) * p = p)
    (L : ℝ → Subgroup (JacobiGroup n K))
    (hL : ∀ r, 0 < r → r < 1 → ∀ x, x ∈ L r ↔ patch r x)
    (y : H) (hy : p y = y) (hy0 : y ≠ 0)
    (hyv : ∀ v : V n K, lat v → U (vec v) y = y) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ fixed U (L r) * p ≠ 0 := by
  have hcont := (hC y).comp continuous_sp
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 1))
    (‖y‖ / 2) (half_pos (norm_pos_iff.mpr hy0))
  let r := min (δ / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let S : Set H := Set.range (fun g : L r => U g y)
  have hne : S.Nonempty := Set.range_nonempty _
  have hnear : ∀ z ∈ S, ‖z - y‖ ≤ ‖y‖ / 2 := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨hgv, hgc, hgs⟩ := (hL r hr hr1 g).mp g.property
    have hdist : dist g.val.right (1 : Sp n K) ≤ r := by
      change dist g.val.right.val (1 : Matrix (Id n) (Id n) K) ≤ r
      apply (dist_pi_le_iff hr.le).mpr
      intro i
      apply (dist_pi_le_iff hr.le).mpr
      intro j
      simpa only [dist_eq_norm] using hgs i j
    have hb := hd (lt_of_le_of_lt hdist (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)))
    have hb' : ‖U (sp g.val.right) y - y‖ ≤ ‖y‖ / 2 := by
      simpa only [Function.comp_apply, sp_one, map_one, one_apply_eq_self, dist_eq_norm] using hb.le
    let a := vec g.val.left.vec * cen n g.val.left.center
    have haf : U a y = y := by
      dsimp [a]
      rw [map_mul, mul_apply_eq_comp, center_fixes U p ho hy hgc, hyv _ hgv]
    calc
      ‖U g.val y - y‖ = ‖U a (U (sp g.val.right) y - y)‖ := by
        rw [map_sub, haf, ← mul_apply_eq_comp, ← map_mul]
        change ‖U g.val y - y‖ =
          ‖U (vec g.val.left.vec * cen n g.val.left.center * sp g.val.right) y - y‖
        rw [← decompose g.val]
      _ = ‖U (sp g.val.right) y - y‖ := norm_rep U hU _ _
      _ ≤ ‖y‖ / 2 := hb'
  have hinv (g : L r) : ∀ z ∈ S, U g z ∈ S := by
    rintro _ ⟨k, rfl⟩
    exact ⟨g * k, by simp only [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]⟩
  obtain ⟨z, hz, hfix⟩ := exists_fixed_in_hull S hne
    (fun g : L r => U g) hinv (fun g z => norm_rep U hU _ z)
  have hpz : p z = z := hull_projected S p
    (by rintro _ ⟨g, rfl⟩; exact projected_orbit U p hc hy _) z hz
  have hz0 := hull_nonzero S y hy0 hnear z hz
  have hfz : fixed U (L r) z = z :=
    (fixed_apply_eq_self_iff U (L r) z).mpr (fun g hg => hfix ⟨g, hg⟩)
  refine ⟨r, hr, hr1, fun heq => hz0 ?_⟩
  have he := DFunLike.congr_fun heq z
  simpa only [mul_apply_eq_comp, hpz, hfz, ContinuousLinearMap.zero_apply] using he

lemma exists_fixed_mul_ne_zero [IsUltrametricDist K] [ProperSpace K]
    (U : JacobiGroup n K →* (H →L[ℂ] H))
    (hU : ∀ g, star (U g) = U g⁻¹) (hC : ∀ x, Continuous (fun g => U g x))
    (p : H →L[ℂ] H) (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (hc : ∀ g, U g * p = p * U g)
    (ho : ∀ t : K, ‖t‖ ≤ 1 → U (cen n t) * p = p)
    (L : ℝ → Subgroup (JacobiGroup n K))
    (hL : ∀ r, 0 < r → r < 1 → ∀ x, x ∈ L r ↔ patch r x)
    (hv : ∀ x : H, p x = x → x ≠ 0 → ∀ r : ℝ, 0 < r → r < 1 →
      (∀ v : V n K, (∀ i, ‖v i‖ ≤ r) → U (vec v) x = x) →
      ∃ y : H, p y = y ∧ y ≠ 0 ∧ ∀ v : V n K, lat v → U (vec v) y = y) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ fixed U (L r) * p ≠ 0 := by
  have hex : ∃ x : H, p x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hp0 (ContinuousLinearMap.ext h)
  obtain ⟨x, hx⟩ := hex
  have hpx : p (p x) = p x := DFunLike.congr_fun hp.isIdempotentElem.eq x
  obtain ⟨z, hpz, hz0, r, hr, hr1, hzv⟩ :=
    exists_small_vec_fixed U hU hC p hc ho (p x) hpx hx
  obtain ⟨y, hpy, hy0, hyv⟩ := hv z hpz hz0 r hr hr1 hzv
  exact exists_patch_fixed_of_lattice U hU hC p hc ho L hL y hpy hy0 hyv

end Jac.Nonzero
end
end

section
/- 把反单调的对角赋值写成相邻差的尾和，得到由非负整数向量参数化的半群。 -/
noncomputable section
open scoped Classical
open Matrix
namespace Jac.Weight
variable {n : ℕ}

@[local simp] theorem ht_zero (i : Fin n) : ht (0 : Fin n → ℕ) i = 0 := by
  simp [ht]

theorem ht_add (d c : Fin n → ℕ) (i : Fin n) :
    ht (d + c) i = ht d i + ht c i := by
  simp [ht, Finset.sum_add_distrib]

@[local simp] theorem wt_zero (i : Id n) : wt (0 : Fin n → ℕ) i = 0 := by
  cases i <;> simp [wt]

theorem wt_add (d c : Fin n → ℕ) (i : Id n) :
    wt (d + c) i = wt d i + wt c i := by
  cases i <;> simp [wt, ht_add, Nat.cast_add, add_comm]

theorem ht_antitone (d : Fin n → ℕ) : Antitone (ht d) := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset
  intro k hk
  exact Finset.mem_Ici.mpr (le_trans hij (Finset.mem_Ici.mp hk))

theorem wt_antitone (d : Fin n → ℕ) (i j : Id n)
    (h : ord i ≤ ord j) : wt d j ≤ wt d i := by
  rcases i with i | i <;> rcases j with j | j
  · change (ht d j : ℤ) ≤ (ht d i : ℤ)
    exact_mod_cast ht_antitone d (show i ≤ j from h)
  · change -(ht d j : ℤ) ≤ (ht d i : ℤ)
    omega
  · simp only [ord, Sum.elim_inl, Sum.elim_inr] at h
    have hi := i.isLt
    have hj := j.isLt
    omega
  · change -(ht d j : ℤ) ≤ -(ht d i : ℤ)
    have hji : j ≤ i := by
      simp only [ord, Sum.elim_inr] at h
      have hi := i.isLt
      have hj := j.isLt
      change j.val ≤ i.val
      omega
    have hh := ht_antitone d hji
    omega

@[local simp] theorem tor_zero {K : Type} [Field K] (q : K) (hq : q ≠ 0) :
    tor q hq (0 : Fin n → ℕ) = 1 := by
  apply Subtype.ext
  change Matrix.diagonal (fun i => q ^ wt (0 : Fin n → ℕ) i) = 1
  simp

theorem tor_add {K : Type} [Field K] (q : K) (hq : q ≠ 0)
    (d c : Fin n → ℕ) : tor q hq (d + c) = tor q hq d * tor q hq c := by
  apply Subtype.ext
  change Matrix.diagonal (fun i => q ^ wt (d + c) i) =
    Matrix.diagonal (fun i => q ^ wt d i) * Matrix.diagonal (fun i => q ^ wt c i)
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp [wt_add, zpow_add₀ hq]

def ray (s : Set (Fin n)) (m : ℕ) (i : Fin n) : ℕ := if i ∈ s then m else 0

theorem ht_ray (s : Set (Fin n)) (m : ℕ) (i : Fin n) :
    ht (ray s m) i = m * ht (ray s 1) i := by
  unfold ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ s <;> simp [ray, hj]

theorem wt_ray (s : Set (Fin n)) (m : ℕ) (i : Id n) :
    wt (ray s m) i = (m : ℤ) * wt (ray s 1) i := by
  cases i with
  | inl i =>
    change (ht (ray s m) i : ℤ) = (m : ℤ) * (ht (ray s 1) i : ℤ)
    rw [ht_ray s m i, Nat.cast_mul]
  | inr i =>
    change -(ht (ray s m) i : ℤ) = (m : ℤ) * -(ht (ray s 1) i : ℤ)
    rw [ht_ray s m i, Nat.cast_mul, mul_neg]

theorem wt_eq_of_ray_eq (s : Set (Fin n)) (c : Fin n → ℕ)
    (hc : ∀ i, i ∉ s → c i = 0) (i j : Id n)
    (h : wt (ray s 1) i = wt (ray s 1) j) : wt c i = wt c j := by
  let M : ℕ := ∑ k, c k
  have hbound (k : Fin n) : c k ≤ ray s M k := by
    by_cases hk : k ∈ s
    · simp only [ray, if_pos hk]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    · simp [ray, hk, hc k hk]
  let e : Fin n → ℕ := fun k => ray s M k - c k
  have he : c + e = ray s M := by
    funext k
    exact Nat.add_sub_of_le (hbound k)
  have hsum : wt c i + wt e i = wt c j + wt e j := by
    rw [← wt_add, ← wt_add, he, wt_ray s M i, wt_ray s M j, h]
  rcases le_total (ord i) (ord j) with hij | hji
  · have h₁ := wt_antitone c i j hij
    have h₂ := wt_antitone e i j hij
    omega
  · have h₁ := wt_antitone c j i hji
    have h₂ := wt_antitone e j i hji
    omega

theorem ht_last (d : Fin (n+1) → ℕ) : ht d (Fin.last n) = d (Fin.last n) := by
  have hset : Finset.Ici (Fin.last n) = {Fin.last n} := by
    ext j
    simp only [Finset.mem_Ici, Finset.mem_singleton]
    constructor
    · intro h
      apply Fin.ext
      have hj := j.isLt
      change n ≤ j.val at h
      simp only [Fin.val_last]
      omega
    · rintro rfl
      exact le_rfl
  simp [ht, hset]

theorem ht_step (d : Fin (n+1) → ℕ) (i : Fin n) :
    ht d i.castSucc = d i.castSucc + ht d i.succ := by
  have hset : Finset.Ioi i.castSucc = Finset.Ici i.succ := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ]
    omega
  unfold ht
  rw [← Finset.Ioi_insert, Finset.sum_insert]
  · rw [hset]
  · simp

theorem exists_ht (e : Fin n → ℕ) (he : Antitone e) :
    ∃ d : Fin n → ℕ, ∀ i, ht d i = e i := by
  cases n with
  | zero => exact ⟨e, fun i => Fin.elim0 i⟩
  | succ n =>
    let d : Fin (n+1) → ℕ :=
      Fin.lastCases (e (Fin.last n)) (fun i => e i.castSucc - e i.succ)
    refine ⟨d, ?_⟩
    intro i
    induction i using Fin.reverseInduction with
    | last => simp [ht_last, d]
    | cast i ih =>
      rw [ht_step, ih]
      have hh : e i.succ ≤ e i.castSucc := he (by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        omega)
      simpa [d] using Nat.sub_add_cancel hh

theorem coord_bound (d d' : Fin n → ℕ) (C : ℤ)
    (h : ∀ i, |wt d (Sum.inl i) - wt d' (Sum.inl i)| ≤ C) :
    ∀ i, |(d i : ℤ) - (d' i : ℤ)| ≤ 2 * C := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i
    cases i using Fin.lastCases with
    | last =>
      have hh := h (Fin.last n)
      simp only [wt, Sum.elim_inl, ht_last] at hh
      have hC : 0 ≤ C := le_trans (abs_nonneg _) hh
      omega
    | cast i =>
      have h₀ := h i.castSucc
      have h₁ := h i.succ
      simp only [wt, Sum.elim_inl, ht_step, Nat.cast_add] at h₀ h₁
      have h₀' := abs_le.mp h₀
      have h₁' := abs_le.mp h₁
      apply abs_le.mpr
      constructor <;> omega

theorem diagonal_cartan {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (q : K) (hq : q ≠ 0) (hdisc : discrete q) (t : Fin n → K)
    (htone : ∀ i, 1 ≤ ‖t i‖) (htanti : Antitone (fun i => ‖t i‖)) :
    ∃ d : Fin n → ℕ, ∃ k : Sp n K, integral k ∧
      Matrix.diagonal (Sum.elim t (fun i => (t i)⁻¹)) = k.1 * (tor q hq d).1 := by
  have ht0 (i : Fin n) : t i ≠ 0 := by
    intro hh
    have hi := htone i
    norm_num [hh] at hi
  choose z hz using fun i => hdisc.2 (t i) (ht0 i)
  have hzpos (i : Fin n) : 0 ≤ z i := by
    apply (one_le_zpow_iff_right₀ hdisc.1).mp
    rw [← hz i]
    exact htone i
  let e : Fin n → ℕ := fun i => (z i).toNat
  have hez (i : Fin n) : (e i : ℤ) = z i := Int.toNat_of_nonneg (hzpos i)
  have heanti : Antitone e := by
    intro i j hij
    have hh := htanti hij
    change ‖t j‖ ≤ ‖t i‖ at hh
    rw [hz i, hz j] at hh
    have hh' := (zpow_le_zpow_iff_right₀ hdisc.1).mp hh
    have hi := hez i
    have hj := hez j
    omega
  obtain ⟨d, hd⟩ := exists_ht e heanti
  have hn (i : Fin n) : ‖t i‖ = ‖q‖ ^ (ht d i : ℤ) := by
    rw [hd, hez]
    exact hz i
  let u : Fin n → K := fun i => t i / q ^ (ht d i : ℤ)
  have hu0 (i : Fin n) : u i ≠ 0 := div_ne_zero (ht0 i) (zpow_ne_zero _ hq)
  have hu (i : Fin n) : ‖u i‖ = 1 := by
    dsimp [u]
    rw [norm_div, norm_zpow, hn]
    exact div_self (ne_of_gt (zpow_pos (lt_trans zero_lt_one hdisc.1) _))
  have hsp : Matrix.diagonal (Sum.elim u (fun i => (u i)⁻¹)) ∈
      Matrix.symplecticGroup (Fin n) K := by
    rw [← Matrix.fromBlocks_diagonal, SymplecticGroup.fromBlocks_mem_iff]
    simp [Matrix.diagonal_mul_diagonal, hu0]
  let k : Sp n K := ⟨Matrix.diagonal (Sum.elim u (fun i => (u i)⁻¹)), hsp⟩
  refine ⟨d, k, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      cases i <;> simp [k, hu, norm_inv]
    · simp [k, hij]
  · change Matrix.diagonal (Sum.elim t (fun i => (t i)⁻¹)) =
      Matrix.diagonal (Sum.elim u (fun i => (u i)⁻¹)) *
        Matrix.diagonal (fun i => q ^ wt d i)
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have hf (j : Fin n) : u j * q ^ (ht d j : ℤ) = t j :=
      div_mul_cancel₀ _ (zpow_ne_zero _ hq)
    cases i with
    | inl i => exact (hf i).symm
    | inr i =>
      change (t i)⁻¹ = (u i)⁻¹ * q ^ (-(ht d i : ℤ))
      rw [_root_.zpow_neg, ← mul_inv]
      exact congrArg Inv.inv (hf i).symm

end Jac.Weight
end
end

section
/- 由标准格、中心单位球和辛群的同余子群组成紧开子群。 -/
noncomputable section
open scoped Classical
open OMA.S_mo_227551 Matrix
namespace Jac
namespace Patch
variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

lemma add_bound {a b : K} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a + b‖ ≤ r := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

lemma sum_bound {ι : Type*} (s : Finset ι) (f : ι → K) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_bound (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

def mb (r : ℝ) (A : Matrix (Id n) (Id n) K) : Prop := ∀ i j, ‖A i j‖ ≤ r

lemma mb_mul {a b : ℝ} {A B : Matrix (Id n) (Id n) K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : mb a A) (hB : mb b B) : mb (a*b) (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply sum_bound Finset.univ _ (mul_nonneg ha hb)
  intro l _
  rw [norm_mul]
  exact mul_le_mul (hA i l) (hB l j) (norm_nonneg _) ha

lemma mb_one : mb 1 (1 : Matrix (Id n) (Id n) K) := by
  intro i j
  simp only [Matrix.one_apply]
  split <;> simp

lemma mb_J : mb 1 (Matrix.J (Fin n) K) := by
  intro i j
  cases i <;> cases j <;>
    simp [Matrix.J, Matrix.one_apply] <;>
    split <;> simp

lemma mb_neg {A : Matrix (Id n) (Id n) K} {r : ℝ} (hA : mb r A) : mb r (-A) := by
  simpa [mb] using hA

lemma integral_inv {k : Sp n K} (hk : integral k) : integral k⁻¹ := by
  change mb 1 (k⁻¹ : Sp n K).val
  rw [SymplecticGroup.coe_inv]
  have hT : mb 1 k.val.transpose := fun i j => hk j i
  simpa using mb_mul (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
    (show mb 1 ((-Matrix.J (Fin n) K) * k.val.transpose) by
      simpa using mb_mul (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
        (mb_neg mb_J) hT) mb_J

lemma near_integral {r : ℝ} (hr : r ≤ 1) {k : Sp n K} (hk : near r k) : integral k := by
  intro i j
  have he : k.val i j = (k.val i j - (1 : Matrix (Id n) (Id n) K) i j) +
      (1 : Matrix (Id n) (Id n) K) i j := by ring
  rw [he]
  exact add_bound ((hk i j).trans hr) (mb_one i j)

lemma near_one {r : ℝ} (hr : 0 ≤ r) : near r (1 : Sp n K) := by
  intro i j
  simpa using hr

lemma near_mul {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) {a b : Sp n K}
    (ha : near r a) (hb : near r b) : near r (a*b) := by
  have hm : mb r ((a.val - 1) * b.val) := by
    simpa only [mul_one] using mb_mul (A := a.val - 1) (B := b.val) hr
      (by norm_num : (0:ℝ) ≤ 1) (fun i j => ha i j) (near_integral hr1 hb)
  have he : (a*b).val - 1 = (a.val - 1) * b.val + (b.val - 1) := by
    change a.val * b.val - 1 = _
    noncomm_ring
  change mb r ((a*b).val - 1)
  rw [he]
  exact fun i j => add_bound (hm i j) (hb i j)

lemma near_inv {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) {a : Sp n K}
    (ha : near r a) : near r a⁻¹ := by
  have hm : mb r ((a⁻¹ : Sp n K).val * (a.val - 1)) := by
    simpa only [one_mul] using mb_mul (A := (a⁻¹ : Sp n K).val) (B := a.val - 1)
      (by norm_num : (0:ℝ) ≤ 1) hr (integral_inv (near_integral hr1 ha)) ha
  have he : (a⁻¹ : Sp n K).val * (a.val - 1) = -((a⁻¹ : Sp n K).val - 1) := by
    rw [mul_sub]
    have hh : (a⁻¹ : Sp n K).val * a.val = 1 := congrArg Subtype.val (inv_mul_cancel a)
    rw [hh, mul_one]
    abel
  rw [he] at hm
  intro i j
  simpa only [Matrix.neg_apply, Matrix.sub_apply, norm_neg] using hm i j

lemma near_conj {r : ℝ} (hr : 0 ≤ r) {a k : Sp n K}
    (hk : integral k) (ha : near r a) : near r (k*a*k⁻¹) := by
  have hm : mb r (k.val * (a.val - 1) * (k⁻¹ : Sp n K).val) := by
    have h : mb r (k.val * (a.val - 1)) := by
      simpa only [one_mul] using mb_mul (A := k.val) (B := a.val - 1)
        (by norm_num : (0:ℝ) ≤ 1) hr hk ha
    simpa using mb_mul hr (by norm_num : (0:ℝ) ≤ 1) h (integral_inv hk)
  have he : (k*a*k⁻¹).val - 1 = k.val * (a.val - 1) * (k⁻¹ : Sp n K).val := by
    change k.val * a.val * (k⁻¹ : Sp n K).val - 1 = _
    rw [mul_sub, sub_mul, mul_one]
    have hh : k.val * (k⁻¹ : Sp n K).val = 1 := congrArg Subtype.val (mul_inv_cancel k)
    rw [hh]
  change mb r ((k*a*k⁻¹).val - 1)
  rwa [he]

lemma lat_add {v w : V n K} (hv : lat v) (hw : lat w) : lat (v+w) :=
  fun i => add_bound (hv i) (hw i)
lemma lat_neg {v : V n K} (hv : lat v) : lat (-v) := by simpa [lat] using hv
lemma lat_zero : lat (0 : V n K) := by simp [lat]
lemma lat_mulVec {A : Matrix (Id n) (Id n) K} {v : V n K}
    (hA : mb 1 A) (hv : lat v) : lat (A *ᵥ v) := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply sum_bound Finset.univ _ (by norm_num : (0:ℝ) ≤ 1)
  intro j _
  rw [norm_mul]
  exact (mul_le_mul (hA i j) (hv j) (norm_nonneg _) (by norm_num)).trans (by norm_num)
lemma form_bound {v w : V n K} (hv : lat v) (hw : lat w) :
    ‖symplecticForm n K v w‖ ≤ 1 := by
  have hj := lat_mulVec mb_J hw
  unfold symplecticForm dotProduct
  apply sum_bound Finset.univ _ (by norm_num : (0:ℝ) ≤ 1)
  intro i _
  rw [norm_mul]
  exact (mul_le_mul (hv i) (hj i) (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma patch_one {r : ℝ} (hr : 0 ≤ r) : patch r (1 : JacobiGroup n K) :=
  ⟨lat_zero, by change ‖(0 : K)‖ ≤ 1; norm_num, near_one hr⟩

lemma patch_mul (h2 : ‖(2 : K)‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {x y : JacobiGroup n K} (hx : patch r x) (hy : patch r y) : patch r (x*y) := by
  have hv : lat (x.right.val *ᵥ y.left.vec) := lat_mulVec (near_integral hr1 hx.2.2) hy.1
  refine ⟨lat_add hx.1 hv, ?_, near_mul hr hr1 hx.2.2 hy.2.2⟩
  change ‖x.left.center + y.left.center + (2:K)⁻¹ *
    symplecticForm n K x.left.vec (x.right.val *ᵥ y.left.vec)‖ ≤ 1
  apply add_bound (add_bound hx.2.1 hy.2.1)
  simpa [norm_mul, norm_inv, h2] using form_bound hx.1 hv

lemma patch_inv {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {x : JacobiGroup n K} (hx : patch r x) : patch r x⁻¹ := by
  refine ⟨lat_mulVec (integral_inv (near_integral hr1 hx.2.2)) (lat_neg hx.1), ?_,
    near_inv hr hr1 hx.2.2⟩
  change ‖-x.left.center‖ ≤ 1
  simpa using hx.2.1

lemma heis_ext {a b : HeisenbergGroup n K} (hv : a.vec = b.vec)
    (hz : a.center = b.center) : a = b := by
  cases a
  cases b
  simp_all

lemma sp_conj (k : Sp n K) (x : JacobiGroup n K) :
    sp k * x * (sp k)⁻¹ = ⟨⟨k.val *ᵥ x.left.vec,x.left.center⟩,k*x.right*k⁻¹⟩ := by
  apply SemidirectProduct.ext
  · apply heis_ext
    · change (0 + k.val *ᵥ x.left.vec) +
        (k.val * x.right.val) *ᵥ ((k⁻¹ : Sp n K).val *ᵥ (-0)) = k.val *ᵥ x.left.vec
      simp
    · change (0 + x.left.center + (2:K)⁻¹ * symplecticForm n K 0 (k.val *ᵥ x.left.vec)) +
        -0 + (2:K)⁻¹ * symplecticForm n K (0 + k.val *ᵥ x.left.vec)
          ((k.val * x.right.val) *ᵥ ((k⁻¹ : Sp n K).val *ᵥ (-0))) = x.left.center
      simp [symplecticForm]
  · rfl

lemma patch_conj {r : ℝ} (hr : 0 ≤ r) {k : Sp n K} (hk : integral k)
    (x : JacobiGroup n K) (hx : patch r x) : patch r (sp k * x * (sp k)⁻¹) := by
  rw [sp_conj]
  exact ⟨lat_mulVec hk hx.1, hx.2.1, near_conj hr hk hx.2.2⟩

lemma scalar_bound_open {X : Type*} [TopologicalSpace X] {f : X → K}
    (hf : Continuous f) {r : ℝ} (hr : r ≠ 0) : IsOpen {x | ‖f x‖ ≤ r} := by
  simpa only [Metric.closedBall, Set.preimage_setOf_eq, dist_zero_right] using
    (IsUltrametricDist.isOpen_closedBall (0 : K) hr).preimage hf

lemma near_open {r : ℝ} (hr : 0 < r) : IsOpen {k : Sp n K | near r k} := by
  unfold near
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply scalar_bound_open _ (ne_of_gt hr)
  exact (continuous_subtype_val.matrix_elem i j).sub continuous_const

lemma near_closed (r : ℝ) : IsClosed {k : Sp n K | near r k} := by
  unfold near
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_le _ continuous_const
  exact ((continuous_subtype_val.matrix_elem i j).sub continuous_const).norm

lemma sp_closed : IsClosed (Matrix.symplecticGroup (Fin n) K :
    Set (Matrix (Id n) (Id n) K)) := by
  have he : (Matrix.symplecticGroup (Fin n) K : Set (Matrix (Id n) (Id n) K)) =
      (fun A : Matrix (Id n) (Id n) K => A * Matrix.J (Fin n) K * A.transpose) ⁻¹'
        {Matrix.J (Fin n) K} := by
    ext A
    exact SymplecticGroup.mem_iff
  rw [he]
  exact isClosed_singleton.preimage
    ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose)

lemma integral_compact [ProperSpace K] : IsCompact {k : Sp n K | integral k} := by
  have hscalar : IsCompact {z : K | ‖z‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : K) 1
  have hrow : IsCompact {v : Id n → K | ∀ j, ‖v j‖ ≤ 1} :=
    isCompact_pi_infinite (s := fun _ : Id n => {z : K | ‖z‖ ≤ 1}) (fun _ => hscalar)
  have hbox : IsCompact {A : Matrix (Id n) (Id n) K | ∀ i j, ‖A i j‖ ≤ 1} :=
    isCompact_pi_infinite (s := fun _ : Id n => {v : Id n → K | ∀ j, ‖v j‖ ≤ 1})
      (fun _ => hrow)
  exact sp_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hbox

lemma near_compact [ProperSpace K] {r : ℝ} (hr1 : r ≤ 1) :
    IsCompact {k : Sp n K | near r k} :=
  integral_compact.of_isClosed_subset (near_closed r) (fun _ hk => near_integral hr1 hk)

lemma lat_compact [ProperSpace K] : IsCompact {v : V n K | lat v} := by
  apply isCompact_pi_infinite (s := fun _ : Id n => {z : K | ‖z‖ ≤ 1})
  intro i
  simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : K) 1

lemma left_continuous : Continuous (fun x : JacobiGroup n K => x.left) :=
  continuous_fst.comp (continuous_induced_dom (f := fun x : JacobiGroup n K => (x.left,x.right)))
lemma right_continuous : Continuous (fun x : JacobiGroup n K => x.right) :=
  continuous_snd.comp (continuous_induced_dom (f := fun x : JacobiGroup n K => (x.left,x.right)))
lemma vec_continuous : Continuous (fun x : JacobiGroup n K => x.left.vec) :=
  (continuous_fst.comp (continuous_induced_dom
    (f := fun x : HeisenbergGroup n K => (x.vec,x.center)))).comp left_continuous
lemma center_continuous : Continuous (fun x : JacobiGroup n K => x.left.center) :=
  (continuous_snd.comp (continuous_induced_dom
    (f := fun x : HeisenbergGroup n K => (x.vec,x.center)))).comp left_continuous

lemma patch_open {r : ℝ} (hr : 0 < r) : IsOpen {x : JacobiGroup n K | patch r x} := by
  have hv : IsOpen {x : JacobiGroup n K | lat x.left.vec} := by
    unfold lat
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite (fun i =>
      scalar_bound_open ((continuous_apply i).comp vec_continuous) (by norm_num))
  exact hv.inter ((scalar_bound_open center_continuous (by norm_num)).inter
    ((near_open hr).preimage right_continuous))

def coordinates : JacobiGroup n K ≃ₜ (V n K × K) × Sp n K where
  toFun x := ((x.left.vec,x.left.center),x.right)
  invFun p := ⟨⟨p.1.1,p.1.2⟩,p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := (vec_continuous.prodMk center_continuous).prodMk right_continuous
  continuous_invFun := by
    rw [continuous_induced_rng, continuous_prodMk]
    refine ⟨?_, continuous_snd⟩
    rw [continuous_induced_rng]
    exact continuous_fst

lemma patch_compact [ProperSpace K] {r : ℝ} (hr1 : r ≤ 1) :
    IsCompact {x : JacobiGroup n K | patch r x} := by
  have hc : IsCompact ({v : V n K | lat v} ×ˢ {z : K | ‖z‖ ≤ 1}) :=
    lat_compact.prod (by simpa [Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : K) 1)
  have h := (hc.prod (near_compact hr1)).image (coordinates (n := n) (K := K)).symm.continuous
  convert h using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_prod]
  constructor
  · intro hx
    exact ⟨((x.left.vec,x.left.center),x.right), ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩, rfl⟩
  · rintro ⟨p,⟨⟨hv,hz⟩,hg⟩,rfl⟩
    exact ⟨hv,hz,hg⟩

end Patch

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def patchGroup (h2 : ‖(2 : K)‖ = 1) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    OpenSubgroup (JacobiGroup n K) where
  carrier := {x | patch r x}
  one_mem' := Patch.patch_one hr.le
  mul_mem' := Patch.patch_mul h2 hr.le hr1.le
  inv_mem' := Patch.patch_inv hr.le hr1.le
  isOpen' := Patch.patch_open hr

lemma patch_normalized {r : ℝ} (hr : 0 < r) {k : Sp n K} (hk : integral k) :
    ∀ x : JacobiGroup n K, patch r x → patch r (sp k * x * (sp k)⁻¹) :=
  Patch.patch_conj hr.le hk

lemma integral_inv {k : Sp n K} (hk : integral k) : integral k⁻¹ := Patch.integral_inv hk
lemma integral_isCompact [ProperSpace K] : IsCompact {k : Sp n K | integral k} :=
  Patch.integral_compact
lemma near_isOpen {r : ℝ} (hr : 0 < r) : IsOpen {k : Sp n K | near r k} :=
  Patch.near_open hr

end Jac
end
end

section
noncomputable section
open scoped Classical
open Matrix Filter Topology
namespace Jac.Block
variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

lemma tor_inv_matrix (q : K) (hq : q ≠ 0) (c : Fin n → ℕ) :
    (tor q hq c)⁻¹.val = Matrix.diagonal (fun i => q ^ (-wt c i)) := by
  let D : Matrix (Id n) (Id n) K := Matrix.diagonal (fun i => q ^ (-wt c i))
  have hD : D * (tor q hq c).val = 1 := by
    change Matrix.diagonal _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal, Matrix.one_apply, _root_.zpow_neg, zpow_ne_zero _ hq]
  have hT : (tor q hq c).val * (tor q hq c)⁻¹.val = 1 :=
    congrArg Subtype.val (mul_inv_cancel (tor q hq c))
  calc
    (tor q hq c)⁻¹.val = (D * (tor q hq c).val) * (tor q hq c)⁻¹.val := by rw [hD, Matrix.one_mul]
    _ = D := by rw [Matrix.mul_assoc, hT, Matrix.mul_one]

lemma tor_conj_entry (q : K) (hq : q ≠ 0) (c : Fin n → ℕ)
    (w : Sp n K) (i j : Id n) :
    (tor q hq c * w * (tor q hq c)⁻¹).val i j =
      q ^ (wt c i - wt c j) * w.val i j := by
  change ((tor q hq c).val * w.val * (tor q hq c)⁻¹.val) i j = _
  rw [tor_inv_matrix]
  change (Matrix.diagonal (fun k => q ^ wt c k) * w.val * Matrix.diagonal (fun k => q ^ (-wt c k))) i j = _
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [zpow_sub₀ hq, _root_.zpow_neg]
  ring

lemma commute_tor (q : K) (hq : q ≠ 0) (a : Id n → ℤ)
    (l : Sp n K) (hl : ∀ i j, a i ≠ a j → l.val i j = 0)
    (c : Fin n → ℕ) (hc : ∀ i j, a i = a j → wt c i = wt c j) :
    Commute (tor q hq c) l := by
  apply Subtype.ext
  ext i j
  change (Matrix.diagonal (fun k => q ^ wt c k) * l.val) i j = (l.val * Matrix.diagonal (fun k => q ^ wt c k)) i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : a i = a j
  · rw [hc i j h, mul_comm]
  · rw [hl i j h, mul_zero, zero_mul]

lemma inverse_blocks (a : Id n → ℤ) (l : Sp n K)
    (hl : ∀ i j, a i ≠ a j → l.val i j = 0) :
    ∀ i j, a i ≠ a j → l⁻¹.val i j = 0 := by
  intro i j hij
  let e : Matrix (Id n) (Id n) K := Matrix.diagonal (fun k => if a k = a i then 1 else 0)
  have he : l.val * e = e * l.val := by
    ext k t
    simp only [e, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hkt : a k = a t
    · rw [hkt]; ring
    · rw [hl k t hkt, zero_mul, mul_zero]
  have hleft : l⁻¹.val * l.val = 1 := congrArg Subtype.val (inv_mul_cancel l)
  have hright : l.val * l⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel l)
  have hinv : e * l⁻¹.val = l⁻¹.val * e := by
    calc
      e * l⁻¹.val = (l⁻¹.val * l.val) * e * l⁻¹.val := by rw [hleft, Matrix.one_mul]
      _ = l⁻¹.val * (l.val * e) * l⁻¹.val  := by simp only [Matrix.mul_assoc]
      _ = l⁻¹.val * (e * l.val) * l⁻¹.val := by rw [he]
      _ = l⁻¹.val * e := by simp only [Matrix.mul_assoc, hright, Matrix.mul_one]
  have hh := congrArg (fun A : Matrix (Id n) (Id n) K => A i j) hinv
  simpa [e, Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hij] using hh

lemma exists_blocks (q : K) (hq : q ≠ 0) (hqnorm : 1 < ‖q‖)
    (a : Id n → ℤ)
    (ha : ∀ m : ℕ, ∃ f : Fin n → ℕ, ∀ i, wt f i = (m : ℤ) * a i)
    (w : Sp n K) (hw : integral w)
    (htri : ∀ i j, a j < a i → w.val i j = 0) :
    ∃ l : Sp n K, integral l ∧
      (∀ i j, a i ≠ a j → l.val i j = 0) ∧
      (∀ i j, a i = a j → l.val i j = w.val i j) := by
  choose f hf using ha
  let B : Matrix (Id n) (Id n) K := fun i j => if a i = a j then w.val i j else 0
  let g : ℕ → Sp n K := fun m => tor q hq (f m) * w * (tor q hq (f m))⁻¹
  have hlim : Tendsto (fun m => (g m).val) atTop (𝓝 B) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [g, tor_conj_entry, hf]
    by_cases he : a i = a j
    · simpa [B, he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => w.val i j) atTop (𝓝 (w.val i j)))
    · by_cases hlt : a i < a j
      · have hp : Tendsto (fun m : ℕ => (q ^ (a i - a j)) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
            rw [norm_zpow]
            exact zpow_lt_one_of_neg₀ hqnorm (sub_neg.mpr hlt))
        have hpow (m : ℕ) : q ^ ((m : ℤ) * a i - (m : ℤ) * a j) = (q ^ (a i - a j)) ^ m := by
          rw [← mul_sub, mul_comm, _root_.zpow_mul, zpow_natCast]
        simpa only [B, if_neg he, hpow, zero_mul] using hp.mul_const (w.val i j)
      · have hz := htri i j (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm he))
        simpa [hz, B, he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : K)) atTop (𝓝 0))
  have hclosed : IsClosed (Matrix.symplecticGroup (Fin n) K : Set (Matrix (Id n) (Id n) K)) := by
    have heq : (Matrix.symplecticGroup (Fin n) K : Set (Matrix (Id n) (Id n) K)) =
        {A | A * Matrix.J (Fin n) K * Aᵀ = Matrix.J (Fin n) K} := by
      ext A
      exact SymplecticGroup.mem_iff
    rw [heq]
    exact isClosed_eq ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose) continuous_const
  have hB : B ∈ Matrix.symplecticGroup (Fin n) K :=
    hclosed.mem_of_tendsto hlim (Eventually.of_forall fun m => (g m).property)
  refine ⟨⟨B, hB⟩, ?_, ?_, ?_⟩
  · intro i j
    change ‖B i j‖ ≤ 1
    dsimp [B]
    split_ifs
    · exact hw i j
    · simp
  · intro i j hij
    exact if_neg hij
  · intro i j hij
    exact if_pos hij

lemma right_block_limit (q : K) (hq : q ≠ 0) (hqnorm : 1 < ‖q‖)
    (d : ℕ → Fin n → ℕ) (a : Id n → ℤ)
    (ha : ∀ m : ℕ, ∃ f : Fin n → ℕ, ∀ i, wt f i = (m : ℤ) * a i)
    (hd : ∀ i j, a i < a j →
      Tendsto (fun m => ‖q‖ ^ (wt (d m) i - wt (d m) j)) atTop (𝓝 0))
    (w : Sp n K) (hw : integral w)
    (htri : ∀ i j, a j < a i → w.val i j = 0) :
    ∃ l : Sp n K, integral l ∧
      (∀ i j, a i ≠ a j → l.val i j = 0) ∧
      ∀ r : ℝ, 0 < r → ∀ᶠ m in atTop,
        near r (tor q hq (d m) * w * l⁻¹ * (tor q hq (d m))⁻¹) := by
  obtain ⟨l, hlint, hlblock, hleq⟩ := exists_blocks q hq hqnorm a ha w hw htri
  refine ⟨l, hlint, hlblock, ?_⟩
  have hinv := inverse_blocks a l hlblock
  let v : Sp n K := w * l⁻¹
  have hv (i j : Id n) (hij : ¬ a i < a j) :
      v.val i j = (1 : Matrix (Id n) (Id n) K) i j := by
    have heq : v.val i j = (l.val * l⁻¹.val) i j := by
      change (w.val * l⁻¹.val) i j = _
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkj : a k = a j
      · by_cases hik : a i = a k
        · rw [hleq i k hik]
        · have hki : a k < a i := lt_of_le_of_ne (hkj ▸ le_of_not_gt hij) (Ne.symm hik)
          rw [htri i k hki, hlblock i k hik]
      · rw [hinv k j hkj, mul_zero, mul_zero]
    rw [heq]
    exact congrArg (fun g : Sp n K => g.val i j) (mul_inv_cancel l)
  have hlim (i j : Id n) :
      Tendsto (fun m => ‖(tor q hq (d m) * v * (tor q hq (d m))⁻¹).val i j -
        (1 : Matrix (Id n) (Id n) K) i j‖) atTop (𝓝 0) := by
    simp only [tor_conj_entry]
    by_cases hij : a i < a j
    · have hne : i ≠ j := by intro h; subst j; exact (lt_irrefl _ hij)
      simp only [Matrix.one_apply_ne hne, sub_zero, norm_mul, norm_zpow]
      simpa only [zero_mul] using (hd i j hij).mul_const ‖v.val i j‖
    · rw [hv i j hij]
      have hz (m : ℕ) : q ^ (wt (d m) i - wt (d m) j) *
          (1 : Matrix (Id n) (Id n) K) i j - (1 : Matrix (Id n) (Id n) K) i j = 0 := by
        by_cases he : i = j
        · subst j; simp
        · simp [Matrix.one_apply_ne he]
      simp only [hz, norm_zero]
      exact tendsto_const_nhds
  intro r hr
  have hevent : ∀ i j, ∀ᶠ m in atTop,
      ‖(tor q hq (d m) * v * (tor q hq (d m))⁻¹).val i j -
        (1 : Matrix (Id n) (Id n) K) i j‖ ≤ r := by
    intro i j
    exact ((hlim i j).eventually (gt_mem_nhds hr)).mono fun m hm => le_of_lt hm
  have hall := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hevent i))
  filter_upwards [hall] with m hm
  intro i j
  simpa only [v, mul_assoc] using hm i j

end Jac.Block
end
end

section
/- 通过中心作用排除格条件不相容的 Heisenberg 平移。 -/
noncomputable section
open scoped Classical
open OMA.S_mo_227551 Matrix
namespace Jac.Elim
variable {n : ℕ} {K : Type}
section Algebra
variable [Field K]

lemma omega_formula (u v : V n K) :
    symplecticForm n K u v =
      ∑ i : Fin n, (u (.inr i) * v (.inl i) - u (.inl i) * v (.inr i)) := by
  simp [symplecticForm, dotProduct, Matrix.mulVec, Matrix.J,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
    Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

lemma omega_swap (u v : V n K) :
    symplecticForm n K v u = -symplecticForm n K u v := by
  rw [omega_formula, omega_formula, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma omega_self (u : V n K) : symplecticForm n K u u = 0 := by
  rw [omega_formula]
  simp [mul_comm]

omit [Field K] in
lemma heis_ext {a b : HeisenbergGroup n K}
    (hv : a.vec = b.vec) (hc : a.center = b.center) : a = b := by
  cases a
  cases b
  simp_all

lemma mul_vec (a b : JacobiGroup n K) :
    (a * b).left.vec = a.left.vec + a.right.1 *ᵥ b.left.vec := rfl

lemma mul_center (a b : JacobiGroup n K) :
    (a * b).left.center = a.left.center + b.left.center +
      (2 : K)⁻¹ * symplecticForm n K a.left.vec (a.right.1 *ᵥ b.left.vec) := rfl

@[local simp] lemma omega_zero_right (u : V n K) : symplecticForm n K u 0 = 0 := by
  simp [symplecticForm]

@[local simp] lemma omega_zero_left (u : V n K) : symplecticForm n K 0 u = 0 := by
  simp [symplecticForm]

lemma group_small (u w : V n K) (g : Sp n K) :
    vec (u + g.1 *ᵥ w) * sp g =
      vec u * sp g * vec w * cen n (-(2 : K)⁻¹ * symplecticForm n K u (g.1 *ᵥ w)) := by
  apply SemidirectProduct.ext
  · apply heis_ext
    · simp only [mul_vec, SemidirectProduct.mul_right, vec, sp, cen,
        one_mul, mul_one, show (1 : Sp n K).1 = 1 from rfl,
        Matrix.one_mulVec, Matrix.mulVec_zero, add_zero, zero_add]
    · simp only [mul_center, mul_vec, SemidirectProduct.mul_right, vec, sp, cen,
        one_mul, mul_one, show (1 : Sp n K).1 = 1 from rfl,
        Matrix.one_mulVec, Matrix.mulVec_zero, add_zero, zero_add,
        omega_zero_right, omega_zero_left, mul_zero]
      ring
  · simp [vec, sp, cen]

lemma group_large (h2 : (2 : K) ≠ 0) (u v w : V n K) (g : Sp n K)
    (hw : g.1 *ᵥ w = u) :
    vec u * (vec v * sp g) =
      cen n (symplecticForm n K u v) * (vec v * sp g) * vec w := by
  apply SemidirectProduct.ext
  · apply heis_ext
    · simp only [mul_vec, SemidirectProduct.mul_right, vec, sp, cen,
        one_mul, mul_one, show (1 : Sp n K).1 = 1 from rfl,
        Matrix.one_mulVec, Matrix.mulVec_zero, add_zero, zero_add, hw]
      exact add_comm u v
    · simp only [mul_center, mul_vec, SemidirectProduct.mul_right, vec, sp, cen,
        one_mul, mul_one, show (1 : Sp n K).1 = 1 from rfl,
        Matrix.one_mulVec, Matrix.mulVec_zero, add_zero, zero_add,
        omega_zero_right, omega_zero_left, mul_zero, hw]
      rw [omega_swap u v]
      field_simp [h2]
      <;> ring
  · simp [vec, sp, cen]

lemma omega_single_left (i : Fin n) (a : K) (v : V n K) :
    symplecticForm n K (Pi.single (.inl i) a) v = -a * v (.inr i) := by
  rw [omega_formula]
  simp [Pi.single_apply, ite_mul, Finset.sum_neg_distrib]

lemma omega_single_right (i : Fin n) (a : K) (v : V n K) :
    symplecticForm n K (Pi.single (.inr i) a) v = a * v (.inl i) := by
  rw [omega_formula]
  simp [Pi.single_apply, ite_mul]

lemma diag_nonzero (f : Id n → K)
    (hf : ∀ i : Fin n, f (.inl i) * f (.inr i) = 1) (i : Id n) : f i ≠ 0 := by
  cases i with
  | inl i => exact left_ne_zero_of_mul_eq_one (hf i)
  | inr i => exact right_ne_zero_of_mul_eq_one (hf i)

end Algebra

section Norm
variable [NontriviallyNormedField K]

lemma discrete_gap {q x : K} (hd : discrete q) (hx : 1 < ‖x‖) : ‖q‖ ≤ ‖x‖ := by
  have hx0 : x ≠ 0 := by intro h; norm_num [h] at hx
  obtain ⟨k, hk⟩ := hd.2 x hx0
  have hkpos : 0 < k := (one_lt_zpow_iff_right₀ hd.1).mp (hk ▸ hx)
  rw [hk]
  simpa using zpow_le_zpow_right₀ hd.1.le (show (1 : ℤ) ≤ k by omega)

lemma lat_single (i : Id n) (a : K) (ha : ‖a‖ ≤ 1) : lat (Pi.single i a) := by
  intro j
  by_cases h : j = i
  · subst j; simpa using ha
  · simp [h]

lemma split_lat (v : V n K) (g : Sp n K) (f : Id n → K)
    (hg : g.1 = Matrix.diagonal f)
    (hf : ∀ i : Fin n, f (.inl i) * f (.inr i) = 1)
    (hv : ∀ i, ‖v i‖ ≤ max 1 ‖f i‖) :
    ∃ u w : V n K, lat u ∧ lat w ∧ v = u + g.1 *ᵥ w := by
  let u : V n K := fun i => if ‖v i‖ ≤ 1 then v i else 0
  let w : V n K := fun i => if ‖v i‖ ≤ 1 then 0 else v i / f i
  refine ⟨u, w, ?_, ?_, ?_⟩
  · intro i
    dsimp [u]
    split_ifs with h
    · exact h
    · simp
  · intro i
    dsimp [w]
    split_ifs with h
    · simp
    · rw [norm_div]
      apply (div_le_one (norm_pos_iff.mpr (diag_nonzero f hf i))).mpr
      rcases le_max_iff.mp (hv i) with hi | hi
      · exact (h hi).elim
      · exact hi
  · funext i
    simp only [Pi.add_apply, hg, Matrix.mulVec_diagonal]
    dsimp [u, w]
    split_ifs with h
    · simp
    · simp [← mul_div_assoc, diag_nonzero f hf i]

lemma large_witness {q : K} (hd : discrete q) (v : V n K) (g : Sp n K)
    (f : Id n → K) (hg : g.1 = Matrix.diagonal f)
    (hf : ∀ i : Fin n, f (.inl i) * f (.inr i) = 1)
    (i : Id n) (hi : max 1 ‖f i‖ < ‖v i‖)
    (t : K) (ht : ‖t‖ ≤ ‖q‖) :
    ∃ u w : V n K, lat u ∧ lat w ∧ g.1 *ᵥ w = u ∧
      symplecticForm n K u v = t := by
  have hv : 1 < ‖v i‖ := lt_of_le_of_lt (le_max_left _ _) hi
  have hv0 : v i ≠ 0 := by intro h; norm_num [h] at hv
  have hvpos : 0 < ‖v i‖ := norm_pos_iff.mpr hv0
  have hfpos : 0 < ‖f i‖ := norm_pos_iff.mpr (diag_nonzero f hf i)
  have hqv : ‖q‖ ≤ ‖v i‖ := discrete_gap hd hv
  have hqf : ‖q‖ * ‖f i‖ ≤ ‖v i‖ := by
    apply (le_div_iff₀ hfpos).mp
    have hratio : 1 < ‖v i / f i‖ := by
      rw [norm_div, lt_div_iff₀ hfpos, one_mul]
      exact lt_of_le_of_lt (le_max_right _ _) hi
    simpa only [norm_div] using discrete_gap hd hratio
  let a := t / v i
  have ha : ‖a‖ ≤ 1 := by
    dsimp [a]
    rw [norm_div]
    exact (div_le_one hvpos).mpr (ht.trans hqv)
  have haf : ‖a * f i‖ ≤ 1 := by
    dsimp [a]
    rw [norm_mul, norm_div, div_mul_eq_mul_div]
    exact (div_le_one hvpos).mpr
      ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans hqf)
  cases i with
  | inl j =>
    refine ⟨Pi.single (.inr j) a, Pi.single (.inr j) (a * f (.inl j)),
      lat_single _ _ ha, lat_single _ _ haf, ?_, ?_⟩
    · rw [hg, Matrix.diagonal_mulVec_single]
      congr 1
      calc
        f (.inr j) * (a * f (.inl j)) = a * (f (.inl j) * f (.inr j)) := by ring
        _ = a := by rw [hf, mul_one]
    · rw [omega_single_right]
      exact div_mul_cancel₀ t hv0
  | inr j =>
    refine ⟨Pi.single (.inl j) (-a), Pi.single (.inl j) (-a * f (.inr j)),
      lat_single _ _ (by simpa using ha), lat_single _ _ (by simpa using haf), ?_, ?_⟩
    · rw [hg, Matrix.diagonal_mulVec_single]
      congr 1
      calc
        f (.inl j) * (-a * f (.inr j)) = -a * (f (.inl j) * f (.inr j)) := by ring
        _ = -a := by rw [hf, mul_one]
    · rw [omega_single_left, neg_neg]
      exact div_mul_cancel₀ t hv0

variable {R : Type} [Ring R]

lemma small_sandwich (U : JacobiGroup n K →* R) (e : R)
    (hl : ∀ u : V n K, lat u → e * U (vec u) = e)
    (hr : ∀ u : V n K, lat u → U (vec u) * e = e)
    (hc : ∀ t : K, U (cen n t) * e = e * U (cen n t))
    (u w : V n K) (hu : lat u) (hw : lat w) (g : Sp n K) :
    ∃ t : K, e * U (vec (u + g.1 *ᵥ w) * sp g) * e =
      e * U (sp g) * e * U (cen n t) := by
  let t := -(2 : K)⁻¹ * symplecticForm n K u (g.1 *ᵥ w)
  refine ⟨t, ?_⟩
  rw [group_small]
  change e * U (vec u * sp g * vec w * cen n t) * e = _
  simp only [map_mul]
  calc
    e * (U (vec u) * U (sp g) * U (vec w) * U (cen n t)) * e =
        e * U (vec u) * U (sp g) * U (vec w) * (U (cen n t) * e) := by
      simp only [mul_assoc]
    _ = e * U (vec u) * U (sp g) * (U (vec w) * e) * U (cen n t) := by
      rw [hc]
      simp only [mul_assoc]
    _ = e * U (sp g) * e * U (cen n t) := by rw [hl u hu, hr w hw]

lemma large_sandwich (h2 : (2 : K) ≠ 0)
    (U : JacobiGroup n K →* R) (e : R)
    (hl : ∀ u : V n K, lat u → e * U (vec u) = e)
    (hr : ∀ u : V n K, lat u → U (vec u) * e = e)
    (hc : ∀ t : K, U (cen n t) * e = e * U (cen n t))
    (u v w : V n K) (g : Sp n K) (hu : lat u) (hw : lat w)
    (hgw : g.1 *ᵥ w = u) :
    U (cen n (symplecticForm n K u v)) * (e * U (vec v * sp g) * e) =
      e * U (vec v * sp g) * e := by
  let t := symplecticForm n K u v
  let x := vec v * sp g
  change U (cen n t) * (e * U x * e) = e * U x * e
  calc
    U (cen n t) * (e * U x * e) = e * U (cen n t) * U x * e := by
      rw [← mul_assoc, ← mul_assoc, hc]
    _ = e * U (cen n t) * U x * (U (vec w) * e) := by rw [hr w hw]
    _ = e * U (cen n t * x * vec w) * e := by simp only [map_mul, mul_assoc]
    _ = e * U (vec u * x) * e := by rw [group_large h2 u v w g hgw]
    _ = e * U x * e := by rw [map_mul, ← mul_assoc, hl u hu]

theorem eliminate (h2 : (2 : K) ≠ 0) {q : K} (hd : discrete q)
    (U : JacobiGroup n K →* R) (e : R)
    (hl : ∀ u : V n K, lat u → e * U (vec u) = e)
    (hr : ∀ u : V n K, lat u → U (vec u) * e = e)
    (hc : ∀ t : K, U (cen n t) * e = e * U (cen n t))
    (hkill : ∀ b : R, (∀ t : K, ‖t‖ ≤ ‖q‖ → U (cen n t) * (e*b) = e*b) → e*b = 0)
    (v : V n K) (g : Sp n K) (f : Id n → K)
    (hg : g.1 = Matrix.diagonal f)
    (hf : ∀ i : Fin n, f (.inl i) * f (.inr i) = 1) :
    ∃ t : K, e * U (vec v * sp g) * e = 0 ∨
      e * U (vec v * sp g) * e = e * U (sp g) * e * U (cen n t) := by
  by_cases hv : ∀ i, ‖v i‖ ≤ max 1 ‖f i‖
  · obtain ⟨u, w, hu, hw, hvw⟩ := split_lat v g f hg hf hv
    obtain ⟨t, ht⟩ := small_sandwich U e hl hr hc u w hu hw g
    refine ⟨t, Or.inr ?_⟩
    rw [hvw]
    exact ht
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    refine ⟨0, Or.inl ?_⟩
    rw [mul_assoc]
    apply hkill
    intro t ht
    obtain ⟨u, w, hu, hw, hgw, huv⟩ := large_witness hd v g f hg hf i hi t ht
    simpa only [huv, mul_assoc] using large_sandwich h2 U e hl hr hc u v w g hu hw hgw
end Norm
end Jac.Elim
end
end

section
noncomputable section
open scoped Classical
open OMA.S_mo_227551 Matrix
namespace Jac.Split
variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

private lemma sum_bound {ι : Type*} (s : Finset ι) (f : ι → K) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc hf

private lemma add_bound {u v : K} {c : ℝ} (hu : ‖u‖ ≤ c) (hv : ‖v‖ ≤ c) :
    ‖u + v‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max u v).trans (max_le hu hv)

private lemma mul_bound {u v : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u*v‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ hu (norm_nonneg _) hv

private lemma matrix_mul_bound {A B : Matrix (Id n) (Id n) K}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ∀ i j, ‖(A*B) i j‖ ≤ 1 := by
  intro i j
  exact sum_bound Finset.univ _ (by norm_num) (fun k _ => mul_bound (hA i k) (hB k j))

private lemma J_bound : ∀ i j : Id n, ‖Matrix.J (Fin n) K i j‖ ≤ 1 := by
  intro i j
  cases i <;> cases j <;> simp [Matrix.J, Matrix.one_apply]
  all_goals split_ifs <;> norm_num

private lemma near_integral {r : ℝ} (hr : r < 1) {a : Sp n K} (ha : near r a) :
    integral a := by
  intro i j
  have h1 : ‖(1 : Matrix (Id n) (Id n) K) i j‖ ≤ 1 := by
    simp only [Matrix.one_apply]
    split_ifs <;> norm_num
  have he : a.1 i j = (a.1 i j - (1 : Matrix (Id n) (Id n) K) i j) +
      (1 : Matrix (Id n) (Id n) K) i j := by ring
  rw [he]
  exact add_bound ((ha i j).trans hr.le) h1

private lemma integral_inv {a : Sp n K} (ha : integral a) : integral a⁻¹ := by
  intro i j
  rw [SymplecticGroup.coe_inv]
  apply matrix_mul_bound _ J_bound i j
  apply matrix_mul_bound
  · intro k l
    simpa using (J_bound (n := n) (K := K) k l)
  · intro k l
    exact ha l k

private lemma action_lat {A : Matrix (Id n) (Id n) K} {v : V n K}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hv : lat v) : lat (A *ᵥ v) := by
  intro i
  exact sum_bound Finset.univ _ (by norm_num) (fun j _ => mul_bound (hA i j) (hv j))

private lemma form_bound {v w : V n K} (hv : lat v) (hw : lat w) :
    ‖symplecticForm n K v w‖ ≤ 1 := by
  exact sum_bound Finset.univ _ (by norm_num)
    (fun i _ => mul_bound (hv i) (action_lat J_bound hw i))

private lemma diagonal_inv {g : Sp n K} {f : Id n → K}
    (hg : g.1 = Matrix.diagonal f) (hf : ∀ i, f i ≠ 0) :
    (g⁻¹ : Sp n K).1 = Matrix.diagonal (fun i => (f i)⁻¹) := by
  rw [SymplecticGroup.coe_inv', hg]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  simp [hf]

private lemma conjugate_near {r : ℝ} (hr : 0 ≤ r) {g a : Sp n K} {f : Id n → K}
    (hg : g.1 = Matrix.diagonal f) (hf : ∀ i, f i ≠ 0) (ha : near r a)
    (hcontract : ∀ i j, i ≠ j → a.1 i j ≠ 0 → ‖f i‖ ≤ ‖f j‖) :
    near r (g*a*g⁻¹) := by
  intro i j
  change ‖((g.1*a.1)*(g⁻¹ : Sp n K).1) i j - (1 : Matrix (Id n) (Id n) K) i j‖ ≤ r
  rw [hg, diagonal_inv hg hf, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst j
    simpa [Matrix.one_apply, mul_assoc, mul_comm, mul_left_comm, hf] using ha i i
  · simp only [Matrix.one_apply, if_neg hij, sub_zero]
    by_cases haz : a.1 i j = 0
    · simp [haz, hr]
    · have hc : ‖f i‖ * ‖f j‖⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (norm_pos_iff.mpr (hf j))]
        exact hcontract i j hij haz
      have hentry : ‖a.1 i j‖ ≤ r := by simpa [Matrix.one_apply, hij] using ha i j
      rw [norm_mul, norm_mul, norm_inv]
      calc
        ‖f i‖ * ‖a.1 i j‖ * ‖f j‖⁻¹ = (‖f i‖ * ‖f j‖⁻¹) * ‖a.1 i j‖ := by ring
        _ ≤ 1 * ‖a.1 i j‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ ≤ r := by simpa using hentry

private lemma sp_mul (a b : Sp n K) : sp (a*b) = sp a * sp b := by
  apply SemidirectProduct.ext
  · change HeisenbergGroup.mk 0 0 = HeisenbergGroup.mk (0 + a.1 *ᵥ 0)
      (0 + 0 + (2:K)⁻¹ * symplecticForm n K 0 (a.1 *ᵥ 0))
    simp [symplecticForm]
  · rfl

private lemma sp_one : sp (1 : Sp n K) = 1 := rfl

private lemma sp_inv (a : Sp n K) : sp a⁻¹ = (sp a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← sp_mul, inv_mul_cancel, sp_one]

private lemma conjugate_components (g : Sp n K) (x : JacobiGroup n K) :
    sp g * x * sp g⁻¹ = ⟨⟨g.1 *ᵥ x.left.vec, x.left.center⟩, g*x.right*g⁻¹⟩ := by
  apply SemidirectProduct.ext
  · change HeisenbergGroup.mk ((0 + g.1 *ᵥ x.left.vec) + (g*x.right).1 *ᵥ 0)
      ((0 + x.left.center + (2:K)⁻¹ * symplecticForm n K 0 (g.1 *ᵥ x.left.vec)) + 0 +
       (2:K)⁻¹ * symplecticForm n K (0 + g.1 *ᵥ x.left.vec) ((g*x.right).1 *ᵥ 0)) = _
    simp [symplecticForm]
  · rfl

theorem patch_split
    (h2 : ‖(2 : K)‖ = 1) (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hlu : ∀ s : Sp n K, near r s → ∃ a b : Sp n K,
      s = a*b ∧ near r a ∧ near r b ∧
      (∀ i j, ord i < ord j → a.1 i j = 0) ∧
      (∀ i j, ord j < ord i → b.1 i j = 0))
    (g h : Sp n K) (f f' : Id n → K)
    (hg : g.1 = Matrix.diagonal f) (hh : h.1 = Matrix.diagonal f')
    (hf : ∀ i, f i ≠ 0) (hf' : ∀ i, f' i ≠ 0)
    (hmono : ∀ i j, ord i ≤ ord j → ‖f j‖ ≤ ‖f i‖)
    (hmono' : ∀ i j, ord i ≤ ord j → ‖f' j‖ ≤ ‖f' i‖)
    (hsmall : ∀ i : Fin n, ‖f (.inr i)‖ ≤ 1)
    (hlarge : ∀ i : Fin n, 1 ≤ ‖f' (.inl i)‖) :
    ∀ x : JacobiGroup n K, patch r x → ∃ y z : JacobiGroup n K,
      patch r y ∧ patch r z ∧ sp g * x * sp h = y * sp g * sp h * z := by
  intro x hx
  obtain ⟨a, b, hab, ha, hb, halow, hbup⟩ := hlu x.right hx.2.2
  have hai : integral a := near_integral hr1 ha
  let w : V n K := (a⁻¹ : Sp n K).1 *ᵥ x.left.vec
  have hw : lat w := action_lat (integral_inv hai) hx.1
  let u : V n K := Sum.elim (fun _ => 0) (fun i => w (.inr i))
  let v : V n K := Sum.elim (fun i => w (.inl i)) (fun _ => 0)
  have hu : lat u := by
    intro i
    cases i with
    | inl i => simp [u]
    | inr i => exact hw (.inr i)
  have hv : lat v := by
    intro i
    cases i with
    | inl i => exact hw (.inl i)
    | inr i => simp [v]
  have huv : u+v = w := by
    funext i
    cases i <;> simp [u, v]
  let p : V n K := a.1 *ᵥ u
  let q : V n K := a.1 *ᵥ v
  have hp : lat p := action_lat hai hu
  have hq : lat q := action_lat hai hv
  have hpq : p+q = x.left.vec := by
    change a.1 *ᵥ u + a.1 *ᵥ v = x.left.vec
    rw [← Matrix.mulVec_add, huv]
    change a.1 *ᵥ ((a⁻¹ : Sp n K).1 *ᵥ x.left.vec) = x.left.vec
    rw [Matrix.mulVec_mulVec]
    change (a*a⁻¹ : Sp n K).1 *ᵥ x.left.vec = x.left.vec
    simp
  have hpzero : ∀ i : Fin n, p (.inl i) = 0 := by
    intro i
    change ∑ j, a.1 (.inl i) j * u j = 0
    apply Finset.sum_eq_zero
    intro j _
    cases j with
    | inl j => simp [u]
    | inr j =>
      rw [halow (.inl i) (.inr j) (by
        dsimp [ord]
        have hi := i.isLt
        have hj := j.isLt
        omega)]
      simp
  let c : K := x.left.center - (2:K)⁻¹ * symplecticForm n K p q
  have hc : ‖c‖ ≤ 1 := by
    dsimp only [c]
    rw [sub_eq_add_neg]
    apply add_bound hx.2.1
    rw [norm_neg]
    apply mul_bound
    · rw [norm_inv, h2, inv_one]
    · exact form_bound hp hq
  let A : JacobiGroup n K := ⟨⟨p,c⟩,a⟩
  let B : JacobiGroup n K := ⟨⟨v,0⟩,b⟩
  have hAB : x = A*B := by
    apply SemidirectProduct.ext
    · change x.left = HeisenbergGroup.mk (p+a.1 *ᵥ v)
        (c+0+(2:K)⁻¹ * symplecticForm n K p (a.1 *ᵥ v))
      cases he : x.left with
      | mk vx tx =>
        simp only [HeisenbergGroup.mk.injEq]
        constructor
        · simpa only [he] using hpq.symm
        · change tx = c+0+(2:K)⁻¹ * symplecticForm n K p q
          dsimp [c]
          rw [he]
          simp
    · exact hab
  let y : JacobiGroup n K := sp g*A*sp g⁻¹
  let z : JacobiGroup n K := sp h⁻¹*B*sp h
  refine ⟨y, z, ?_, ?_, ?_⟩
  · change patch r (sp g*A*sp g⁻¹)
    rw [conjugate_components]
    change lat (g.1 *ᵥ p) ∧ ‖c‖ ≤ 1 ∧ near r (g*a*g⁻¹)
    refine ⟨?_, hc, ?_⟩
    · intro i
      rw [hg, Matrix.mulVec_diagonal]
      cases i with
      | inl i => simp [hpzero i]
      | inr i => exact mul_bound (hsmall i) (hp (.inr i))
    · apply conjugate_near hr.le hg hf ha
      intro i j _ hij
      apply hmono j i
      exact le_of_not_gt (fun hlt => hij (halow i j hlt))
  · change patch r (sp h⁻¹*B*sp h)
    have hzform := conjugate_components h⁻¹ B
    simp only [inv_inv] at hzform
    rw [hzform]
    change lat ((h⁻¹ : Sp n K).1 *ᵥ v) ∧ ‖(0:K)‖ ≤ 1 ∧ near r (h⁻¹*b*h)
    refine ⟨?_, by simp, ?_⟩
    · intro i
      rw [diagonal_inv hh hf', Matrix.mulVec_diagonal]
      cases i with
      | inl i =>
        apply mul_bound _ (hv (.inl i))
        rw [norm_inv]
        exact (inv_le_one₀ (norm_pos_iff.mpr (hf' (.inl i)))).mpr (hlarge i)
      | inr i => simp [v]
    · have hbn : near r (h⁻¹*b*(h⁻¹)⁻¹) := by
        apply conjugate_near hr.le (diagonal_inv hh hf') (fun i => inv_ne_zero (hf' i)) hb
        intro i j _ hij
        simp only [norm_inv]
        apply (inv_le_inv₀ (norm_pos_iff.mpr (hf' i)) (norm_pos_iff.mpr (hf' j))).mpr
        apply hmono' i j
        exact le_of_not_gt (fun hlt => hij (hbup i j hlt))
      simpa only [inv_inv] using hbn
  · rw [hAB]
    change sp g*(A*B)*sp h = (sp g*A*sp g⁻¹)*sp g*sp h*(sp h⁻¹*B*sp h)
    rw [sp_inv, sp_inv]
    group

end Jac.Split
end
end

section
/- 沿射线作 Cartan 分解。对右因子取收敛子列，利用权重差界确定极限矩阵的零块。 -/
noncomputable section
open Filter Topology Matrix
open scoped Classical
namespace Jac
open Weight
variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

lemma integral_mul {a b : Sp n K} (ha : integral a) (hb : integral b) : integral (a*b) := by
  change Patch.mb 1 (a.1 * b.1)
  simpa only [one_mul] using Patch.mb_mul zero_le_one zero_le_one
    (show Patch.mb 1 a.1 from ha) (show Patch.mb 1 b.1 from hb)

lemma gap_zero (q : K) (hq : 1 < ‖q‖) (s : Set (Fin n)) (u : ℕ → ℕ)
    (hu : Tendsto u atTop atTop) (d : ℕ → Fin n → ℕ)
    (C : ℤ) (hc : ∀ᶠ m in atTop, ∀ i,
      |wt (d m) i - wt (ray s (u m)) i| ≤ C)
    (i j : Id n) (hij : wt (ray s 1) i < wt (ray s 1) j) :
    Tendsto (fun m => ‖q‖ ^ (wt (d m) i - wt (d m) j)) atTop (𝓝 0) := by
  have hq0 := zero_lt_one.trans hq
  let b := wt (ray s 1) i - wt (ray s 1) j
  have hb : b < 0 := sub_neg.mpr hij
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (zpow_pos hq0 b).le
    (zpow_lt_one_of_neg₀ hq hb)).comp hu
  apply squeeze_zero' (Eventually.of_forall (fun m => (zpow_pos hq0 _).le))
    (g := fun m => ‖q‖ ^ (2*C) * (‖q‖ ^ b) ^ u m)
  · filter_upwards [hc] with m hm
    have hi := abs_le.mp (hm i)
    have hj := abs_le.mp (hm j)
    rw [wt_ray] at hi hj
    rw [← zpow_natCast,← _root_.zpow_mul, ← zpow_add₀ hq0.ne']
    apply zpow_le_zpow_right₀ hq.le
    dsimp [b]
    nlinarith
  · simpa [Function.comp_def] using hl.const_mul (‖q‖ ^ (2*C))

def Far (q : K) (hq : q ≠ 0) (r : ℝ) (s : Set (Fin n)) (N : ℕ) (x : Sp n K) : Prop :=
  ∃ (k l v : Sp n K) (d : Fin n → ℕ), integral k ∧ integral l ∧ near r v ∧
    (∀ i ∈ s, N ≤ d i) ∧
    (∀ c : Fin n → ℕ, (∀ i, i ∉ s → c i = 0) → Commute (tor q hq c) l) ∧
    x = k * tor q hq d * l * v

lemma ray_decomp [ProperSpace K] (q : K) (hq : q ≠ 0) (hd : discrete q) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1)
    (cart : ∀ x : Sp n K, ∃ k l : Sp n K, ∃ d : Fin n → ℕ, integral k ∧ integral l ∧
      x = k * tor q hq d * l)
    (cmp : ∀ (d D : ℕ → Fin n → ℕ) (g : Sp n K) (k u : ℕ → Sp n K) (w : Sp n K),
      (∀ m, integral (k m)) → Tendsto u atTop (𝓝 w) →
      (∀ m, g * tor q hq (d m) = k m * tor q hq (D m) * u m) →
      (∃ C : ℤ, ∀ᶠ m in atTop, ∀ i, |wt (D m) i - wt (d m) i| ≤ C) ∧
      (∀ i j, Tendsto (fun m => ‖q‖ ^ (wt (d m) j - wt (d m) i)) atTop (𝓝 0) → w.1 i j = 0))
    (g : Sp n K) (s : Set (Fin n)) (N : ℕ) :
    ∀ᶠ m in atTop, Far q hq r s N (g * tor q hq (ray s m)) := by
  by_contra h
  have hbad : ∀ m : ℕ, ∃ j ≥ m, ¬ Far q hq r s N (g * tor q hq (ray s j)) := by
    intro m
    by_contra! hf
    exact h (eventually_atTop.2 ⟨m,hf⟩)
  choose f hf hnot using hbad
  choose k u D hk hu he using fun m => cart (g * tor q hq (ray s (f m)))
  letI : FirstCountableTopology (Matrix (Id n) (Id n) K) :=
    inferInstanceAs (FirstCountableTopology (Id n → Id n → K))
  letI : FirstCountableTopology (Sp n K) := TopologicalSpace.firstCountableTopology_induced
    (Sp n K) (Matrix (Id n) (Id n) K) Subtype.val
  obtain ⟨w,hw,φ,hφ,hlim⟩ := integral_isCompact.tendsto_subseq (x := u) hu
  have ht : Tendsto (f ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hf tendsto_id).comp hφ.tendsto_atTop
  let b := fun m => ray s (f (φ m))
  let c := D ∘ φ
  obtain ⟨⟨C,hC⟩,hzero⟩ := cmp b c g (k ∘ φ) (u ∘ φ) w (fun m => hk _) hlim
    (fun m => he _)
  have hb (i j : Id n) (hij : wt (ray s 1) j < wt (ray s 1) i) : w.1 i j = 0 := by
    apply hzero
    exact gap_zero q hd.1 s (f ∘ φ) ht b 0 (by simp [b]) j i hij
  obtain ⟨l,hl,hlz,hlm⟩ := Block.right_block_limit q hq hd.1 c (wt (ray s 1))
    (fun m => ⟨ray s m,wt_ray s m⟩) (gap_zero q hd.1 s (f ∘ φ) ht c C hC) w hw hb
  have huv : ∀ᶠ m in atTop, near r (w⁻¹ * u (φ m)) := by
    have hc : Continuous (fun a : Sp n K => w⁻¹ * a) := by
      rw [continuous_induced_rng]
      exact continuous_const.matrix_mul continuous_subtype_val
    have hconv := (hc.tendsto w).comp hlim
    exact hconv.eventually ((near_isOpen hr).mem_nhds
      (show w⁻¹ * w ∈ {a : Sp n K | near r a} by rw [inv_mul_cancel]; exact Patch.near_one hr.le))
  obtain ⟨m,hm,hv,hcm,hfm⟩ :=
    ((hlm r hr).and (huv.and (hC.and (ht.eventually (eventually_ge_atTop
      (N + (2*C).toNat)))))).exists
  let t := tor q hq (c m)
  apply hnot (φ m)
  refine ⟨k (φ m) * (t * w * l⁻¹ * t⁻¹),l,w⁻¹ * u (φ m),c m,
    integral_mul (hk _) (Patch.near_integral hr1.le hm),hl,hv,?_,?_,?_⟩
  · intro i hi
    have hi' := coord_bound (c m) (b m) C (fun j => hcm (.inl j)) i
    simp only [b, ray, if_pos hi] at hi'
    change N + (2*C).toNat ≤ f (φ m) at hfm
    have hi0 := (abs_le.mp hi').1
    omega
  · exact fun d hds => Block.commute_tor q hq _ _ hlz d (wt_eq_of_ray_eq s d hds)
  · rw [he]
    change k (φ m) * t * u (φ m) =
      k (φ m) * (t * w * l⁻¹ * t⁻¹) * t * l * (w⁻¹ * u (φ m))
    group

end Jac
end
end

section
/- 将分解和消元应用到双陪集，验证有限矩阵作用所需的条件。 -/
noncomputable section
open Filter Matrix OMA.S_mo_227551 JacobiCone
open scoped Classical
namespace Jac.Link
variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma sp_mul (k l : Sp n K) : sp (k*l) = sp k * sp l := by
  apply SemidirectProduct.ext
  · apply Elim.heis_ext
    · simp only [Elim.mul_vec,sp,Matrix.mulVec_zero,add_zero]
    · simp only [Elim.mul_center,sp,Elim.omega_zero_left,mul_zero,add_zero]
  · rfl

lemma sp_inv (k : Sp n K) : sp k⁻¹ = (sp k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← sp_mul,inv_mul_cancel]
  rfl

lemma coords (x : (JacobiGroup n K)) : x = vec x.left.vec * sp x.right * cen n x.left.center := by
  apply SemidirectProduct.ext
  · apply Elim.heis_ext
    · simp only [Elim.mul_vec,SemidirectProduct.mul_right,vec,sp,cen,
        Matrix.mulVec_zero,add_zero]
    · simp only [Elim.mul_center,Elim.mul_vec,SemidirectProduct.mul_right,vec,sp,cen,
        Matrix.mulVec_zero,add_zero,zero_add,Elim.omega_zero_right,mul_zero]
  · simp [sp,cen,vec]

lemma express (x : (JacobiGroup n K)) (k d l : Sp n K) (hx : x.right = k*d*l) :
    ∃ v t, x = sp k * (vec v * sp d) * cen n t * sp l := by
  let y := (sp k)⁻¹ * x * (sp l)⁻¹
  have hy : y.right = d := by
    change k⁻¹ * x.right * l⁻¹ = d
    rw [hx]
    group
  refine ⟨y.left.vec,y.left.center,?_⟩
  have h := coords y
  rw [hy] at h
  rw [mul_assoc (sp k) _ (cen _ _),← h]
  unfold y
  group

def maxK : Set (JacobiGroup n K) := (sp : Sp n K → (JacobiGroup n K)) '' {k | integral k}
lemma compK : IsCompact (maxK (n := n) (K := K)) := by
  apply integral_isCompact.image
  rw [continuous_induced_rng]
  exact continuous_const.prodMk continuous_id

variable (C : JacobiCone.Cut (JacobiGroup n K) H) {r : ℝ} (hr : 0 < r)
  (hL : ∀ x : JacobiGroup n K, x ∈ C.L ↔ patch r x)

lemma central_e (u : K) : C.e * C.U (cen n u) = C.U (cen n u) * C.e := by
  apply C.e_comm
  · intro x hx; rw [Center.cen_comm u x,mul_assoc,mul_inv_cancel,mul_one]; exact hx
  · intro x hx
    have h : Commute (cen n u) x := Center.cen_comm _ _
    rw [h.inv_left.eq,mul_assoc,mul_inv_cancel,mul_one]; exact hx

lemma central_op (u : K) (x : (JacobiGroup n K)) : Commute (C.op x) (C.U (cen n u)) := by
  have hx : Commute (C.U x) (C.U (cen n u)) := by
    rw [commute_iff_eq,← map_mul,← map_mul, Center.cen_comm u x]
  have he : Commute C.e (C.U (cen n u)) := central_e C _
  exact (he.mul_left hx).mul_left he

lemma append_center (x : (JacobiGroup n K)) (u : K) : C.op (x * cen n u) = C.op x * C.U (cen n u) := by
  simp only [Cut.op,map_mul,mul_assoc,central_e C]

include C hr hL in
lemma int_comm {k : Sp n K} (hk : integral k) : C.e * C.U (sp k) = C.U (sp k) * C.e := by
  apply C.e_comm
  · exact fun x hx => (hL _).2 (patch_normalized hr hk _ ((hL _).1 hx))
  · rw [← sp_inv]
    exact fun x hx => (hL _).2 (patch_normalized hr (integral_inv hk) _ ((hL _).1 hx))

include C hr hL in
lemma vanishes {v : Sp n K} (hv : near r v) (x : (JacobiGroup n K)) : C.op (x * sp v) = C.op x := by
  have hv' : sp v ∈ C.L := (hL _).2 ⟨Patch.lat_zero,by change ‖(0:K)‖ ≤ 1; simp,hv⟩
  simp only [Cut.op,map_mul,mul_assoc,C.fixedL hv']

def diagonalOp (q : K) (hq : q ≠ 0) (d : Fin n → ℕ) : (JacobiGroup n K) := sp (tor q hq d)

include C hr hL in
lemma to_tiles (q : K) (hq : q ≠ 0) (hd : discrete q) (h2 : (2 : K) ≠ 0)
    (hkill : ∀ x : H, C.p x = x → (∀ u : K, ‖u‖ ≤ ‖q‖ → C.U (cen n u) x = x) → x = 0)
    (s : Set (Fin n)) (N : ℕ) (x : (JacobiGroup n K)) (hx : Far q hq r s N x.right) :
    C.op x ∈ Submodule.span ℂ (tiles (C.op ∘ diagonalOp q hq) (C.op '' maxK)
      (Set.range fun t : K => C.U (cen n t)) s N) := by
  obtain ⟨k,l,w,d,hk,hl,hw,hdN,hcl,hx⟩ := hx
  rw [mul_assoc _ l w] at hx
  obtain ⟨v,t,hxt⟩ := express x k _ _ hx
  have hc := int_comm C hr hL hk
  have hc' := int_comm C hr hL hl
  have hvec (u : V n K) (hu : lat u) : vec u ∈ C.L :=
    (hL _).2 ⟨hu,by change ‖(0:K)‖ ≤ 1; simp,Patch.near_one hr.le⟩
  have hkill' (b : (H →L[ℂ] H)) (hb : ∀ t : K, ‖t‖ ≤ ‖q‖ → C.U (cen n t) * (C.e*b) = C.e*b) :
      C.e * b = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    exact hkill ((C.e*b) y) (DFunLike.congr_fun (show C.p * (C.e*b) = C.e*b by
      rw [← mul_assoc,C.pe]) y) (fun u hu => DFunLike.congr_fun (hb u hu) y)
  obtain ⟨a,he⟩ := Elim.eliminate h2 hd C.U C.e (fun u hu => C.fixedR (hvec u hu))
    (fun u hu => C.fixedL (hvec u hu)) (fun t => (central_e C t).symm)
    hkill' v (tor q hq d) (fun i => q ^ wt d i) rfl
    (fun i => by simp [wt,hq])
  change C.op (vec v * sp (tor q hq d)) = 0 ∨
    C.op (vec v * sp (tor q hq d)) = C.op (sp (tor q hq d)) * C.U (cen n a) at he
  rw [hxt,sp_mul,← mul_assoc _ (sp l),vanishes C hr hL hw,C.op_mul_right hc',
      append_center C,C.op_mul_left hc]
  rcases he with he | he
  · rw [he,mul_zero,zero_mul,zero_mul];exact Submodule.zero_mem _
  · rw [he]
    apply Submodule.subset_span
    refine ⟨_,⟨_,⟨k,hk,rfl⟩,rfl⟩,_,⟨_,⟨l,hl,rfl⟩,rfl⟩,d,_,⟨a+t,rfl⟩,hdN,?_,?_⟩
    · intro c hcs
      change C.op (sp (tor q hq c)) * C.op (sp l) = C.op (sp l) * C.op (sp (tor q hq c))
      rw [← C.op_mul_right hc',← C.op_mul_left hc',← sp_mul,← sp_mul,(hcl c hcs).eq]
    · change _ = C.op (sp k) * C.op (sp (tor q hq d)) * C.op (sp l) * C.U (cen n (a + t))
      rw [Center.cen_add,map_mul]
      have ct := (central_op C t (sp l)).eq.symm
      have ca := (central_op C a (sp l)).eq.symm
      simp only [mul_assoc,ct,ca]
      rw [← mul_assoc (C.U (cen n a)),ca,mul_assoc]
end Jac.Link
end
end

section
noncomputable section
open OMA.S_mo_227551 Matrix JacobiCone Filter
open scoped Classical
namespace Jac.Link
variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma split_diag (q : K) (hq : q ≠ 0) (hd : discrete q) (h2 : ‖(2:K)‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hlu : ∀ g : Sp n K, near r g → ∃ a b : Sp n K,
      g = a*b ∧ near r a ∧ near r b ∧
      (∀ i j, ord i < ord j → a.1 i j = 0) ∧
      (∀ i j, ord j < ord i → b.1 i j = 0))
    (a b : Fin n → ℕ) (x : (JacobiGroup n K)) (hx : patch r x) :
    ∃ y, patch r y ∧ ∃ z, patch r z ∧
      diagonalOp q hq a * x * diagonalOp q hq b =
      y * diagonalOp q hq a * diagonalOp q hq b * z := by
  have hm (d : Fin n → ℕ) (i j : Id n) (hij : ord i ≤ ord j) :
      ‖q ^ wt d j‖ ≤ ‖q ^ wt d i‖ := by
    rw [norm_zpow,norm_zpow]
    exact zpow_le_zpow_right₀ hd.1.le (Weight.wt_antitone _ _ _ hij)
  have hl (i : Fin n) : ‖q ^ wt a (.inr i)‖ ≤ 1 := by
    rw [norm_zpow]
    exact zpow_le_one_of_nonpos₀ hd.1.le (neg_nonpos.mpr (Int.ofNat_nonneg _))
  have hh (i : Fin n) : 1 ≤ ‖q ^ wt b (.inl i)‖ := by
    rw [norm_zpow]
    exact one_le_zpow₀ hd.1.le (Int.ofNat_nonneg _)
  obtain ⟨y,z,hy,hz,he⟩ := Split.patch_split h2 r hr hr1 hlu (tor q hq a) (tor q hq b)
    (fun i => q ^ wt a i) (fun i => q ^ wt b i) rfl rfl
    (fun _ => zpow_ne_zero _ hq) (fun _ => zpow_ne_zero _ hq) (hm a) (hm b) hl hh x hx
  exact ⟨y,hy,z,hz,he⟩

lemma obtain_pi (C : Cut (JacobiGroup n K) H) (q : K) (hq : q ≠ 0) (hd : discrete q) (h2 : ‖(2:K)‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (hL : ∀ x, x ∈ C.L ↔ patch r x)
    (hcen : ∀ (u : K) (x : (JacobiGroup n K)), cen n u * x = x * cen n u)
    (hkill : ∀ x : H, C.p x = x → (∀ u : K, ‖u‖ ≤ ‖q‖ → C.U (cen n u) x = x) → x = 0)
    (hlu : ∀ g : Sp n K, near r g → ∃ a b : Sp n K,
      g = a*b ∧ near r a ∧ near r b ∧
      (∀ i j, ord i < ord j → a.1 i j = 0) ∧
      (∀ i j, ord j < ord i → b.1 i j = 0))
    (hfar : ∀ g : Sp n K, ∀ s : Set (Fin n), ∀ N : ℕ, ∀ᶠ m in atTop,
      Far q hq r s N (g * tor q hq (Weight.ray s m))) :
    ∃ a ∈ C.space, a ≠ 0 ∧ ∃ k : ℕ, ∀ x : Fin (k+1) → (H →L[ℂ] H),
    (∀ i, x i ∈ Submodule.span ℂ (Set.range C.U)) →
    ∑ σ : Equiv.Perm (Fin (k+1)), (Equiv.Perm.sign σ : ℤ) •
      ((List.ofFn (fun i => a * x (σ i))).prod * a) = 0 := by
  have hd0 : diagonalOp q hq (0 : Fin n → ℕ) = 1 := by
    rw [diagonalOp,Weight.tor_zero]; rfl
  have hdm (a b : Fin n → ℕ) :
      diagonalOp q hq (a+b) = diagonalOp q hq a * diagonalOp q hq b := by
    rw [diagonalOp,Weight.tor_add,sp_mul]; rfl
  have hk1 : (1 : (JacobiGroup n K)) ∈ maxK :=
    ⟨1,show integral (1 : Sp n K) from Patch.mb_one,rfl⟩
  let Z := Set.range (fun t => C.U (cen n t))
  have hzz : ∀ z ∈ Z, ∀ w ∈ Z, Commute z w := by
    rintro z ⟨u,rfl⟩ w ⟨v,rfl⟩
    rw [commute_iff_eq,← map_mul,← map_mul,hcen]
  have hdz : ∀ a : Fin n → ℕ, ∀ z ∈ Z, Commute (C.op (diagonalOp q hq a)) z := by
    rintro a z ⟨u,rfl⟩
    exact central_op C _ _
  have h2' : (2 : K) ≠ 0 := norm_ne_zero_iff.mp (h2.symm ▸ one_ne_zero)
  have htail (x : (JacobiGroup n K)) (s : Set (Fin n)) (N : ℕ) : ∀ᶠ m in atTop,
      C.op (x * diagonalOp q hq (JacobiCone.ray s m)) ∈
        Submodule.span ℂ (tiles (C.op ∘ diagonalOp q hq) (C.op '' maxK) Z s N) := by
    filter_upwards [hfar x.right s N] with m hm
    exact to_tiles C hr hL q hq hd h2' hkill s N _ hm
  have hsplit (a b : Fin n → ℕ) (x : (JacobiGroup n K)) (hx : x ∈ C.L) :
      ∃ y ∈ C.L, ∃ z ∈ C.L, diagonalOp q hq a * x * diagonalOp q hq b =
      y * diagonalOp q hq a * diagonalOp q hq b * z := by
    obtain ⟨y,hy,z,hz,he⟩ := split_diag q hq hd h2 r hr hr1 hlu a b x ((hL _).1 hx)
    exact ⟨y,(hL _).2 hy,z,(hL _).2 hz,he⟩
  exact C.opPI (C.asFrame (diagonalOp q hq) maxK Z compK hk1 hd0 hdm hsplit hzz hdz htail) rfl

end Jac.Link
end
end

section
/- 用辛行列变换把最大范数的元素移到主元位置，分离一对双曲坐标后归纳。 -/
namespace OMA.S_mo_227551.Cartan

open Matrix

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K]

@[local simp] abbrev unitVec {ι : Type*} [DecidableEq ι] (i : ι) : ι → K := Pi.single i 1

def EntryBounded (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ 1

lemma entryBounded_one : EntryBounded (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma entryBounded_mul [IsUltrametricDist K]
    {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K}
    (hA : EntryBounded A) (hB : EntryBounded B) : EntryBounded (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
  intro k _
  rw [norm_mul]
  exact mul_le_one₀ (hA i k) (norm_nonneg _) (hB k j)

lemma entryBounded_J : EntryBounded (Matrix.J (Fin n) K) := by
  intro i j
  cases i <;> cases j <;>
    simp only [Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.neg_apply, norm_neg]
  all_goals simp [Matrix.one_apply]
  all_goals split_ifs <;> norm_num

lemma entryBounded_inv [IsUltrametricDist K]
    {g : Matrix.symplecticGroup (Fin n) K} (hg : EntryBounded g.1) :
    EntryBounded (g⁻¹).1 := by
  rw [show (g⁻¹).1 = -Matrix.J (Fin n) K * g.1ᵀ * Matrix.J (Fin n) K from
    SymplecticGroup.coe_inv g]
  apply entryBounded_mul _ entryBounded_J
  apply entryBounded_mul
  · intro i j
    simpa using (entryBounded_J (n := n) (K := K) i j)
  · intro i j
    exact hg j i

def pairedDiagonal (t : Fin n → K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.diagonal (Sum.elim t (fun i => (t i)⁻¹))

def HasDecomposition (g : Matrix.symplecticGroup (Fin n) K) : Prop :=
  ∃ (k₁ k₂ : Matrix.symplecticGroup (Fin n) K) (t : Fin n → K),
    EntryBounded k₁.1 ∧ EntryBounded k₂.1 ∧
    (∀ i, 1 ≤ ‖t i‖) ∧ Antitone (fun i => ‖t i‖) ∧
    g.1 = k₁.1 * pairedDiagonal t * k₂.1

lemma pairedDiagonal_one : pairedDiagonal (fun _ : Fin n => (1 : K)) = 1 := by
  unfold pairedDiagonal
  have h : Sum.elim (fun _ : Fin n => (1 : K)) (fun _ => (1 : K)⁻¹) =
      fun _ : Fin n ⊕ Fin n => (1 : K) := by
    funext i
    cases i <;> simp
  rw [h, Matrix.diagonal_one]

lemma hasDecomposition_of_entryBounded (g : Matrix.symplecticGroup (Fin n) K)
    (hg : EntryBounded g.1) : HasDecomposition g := by
  refine ⟨g, 1, fun _ => 1, hg, entryBounded_one, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j hij
    exact le_rfl
  · rw [pairedDiagonal_one]
    simp

lemma hasDecomposition_zero (g : Matrix.symplecticGroup (Fin 0) K) :
    HasDecomposition g := by
  apply hasDecomposition_of_entryBounded
  intro i
  exact Sum.elim Fin.elim0 Fin.elim0 i

section Elementary

variable [IsUltrametricDist K]

private lemma norm_add_le_one {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a + b‖ ≤ 1 := by
  exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

private lemma norm_sub_le_one {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a - b‖ ≤ 1 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_le_one ha (show ‖-b‖ ≤ 1 by simpa)

private lemma norm_single_le_one {ι : Type*} [DecidableEq ι] (p i : ι) :
    ‖(Pi.single p (1 : K) : ι → K) i‖ ≤ 1 := by
  by_cases h : i = p <;> simp [Pi.single_apply, h]

private lemma bounded_mul_general {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι K} {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ r) :
    ∀ i j, ‖(A * B) i j‖ ≤ r := by
  intro i j
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr
  intro k _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hA i k) (norm_nonneg _)).trans (by simpa using hB k j)

private lemma bounded_mulVec_general {ι : Type*} [Fintype ι]
    {A : Matrix ι ι K} {v : ι → K}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∀ i, ‖(A *ᵥ v) i‖ ≤ 1 := by
  intro i
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
  intro j _
  rw [norm_mul]
  exact mul_le_one₀ (hA i j) (norm_nonneg _) (hv j)

def glEmbed (A B : Matrix (Fin n) (Fin n) K) (h : A * B = 1) :
    Matrix.symplecticGroup (Fin n) K :=
  ⟨Matrix.fromBlocks A 0 0 Bᵀ, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simp, ?_⟩
    have h' : B * A = 1 := mul_eq_one_comm.mp h
    simpa only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero,
      ← Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose h'⟩

lemma glEmbed_bounded (A B : Matrix (Fin n) (Fin n) K) (h : A * B = 1)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    EntryBounded (glEmbed A B h).1 := by
  intro i j
  cases i with
  | inl i => cases j with
    | inl j => exact hA i j
    | inr j => simp [glEmbed]
  | inr i => cases j with
    | inl j => simp [glEmbed]
    | inr j => exact hB j i

def lowerShear (C : Matrix (Fin n) (Fin n) K) (h : Cᵀ = C) :
    Matrix.symplecticGroup (Fin n) K :=
  ⟨Matrix.fromBlocks 1 0 C 1, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [h]⟩

lemma lowerShear_bounded (C : Matrix (Fin n) (Fin n) K) (h : Cᵀ = C)
    (hC : ∀ i j, ‖C i j‖ ≤ 1) : EntryBounded (lowerShear C h).1 := by
  intro i j
  cases i with
  | inl i => cases j with
    | inl j => simp [lowerShear, Matrix.one_apply]; split_ifs <;> norm_num
    | inr j => simp [lowerShear]
  | inr i => cases j with
    | inl j => exact hC i j
    | inr j => simp [lowerShear, Matrix.one_apply]; split_ifs <;> norm_num

def symmetricColumn (p : Fin n) (y : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i = p then y j else if j = p then y i else 0

lemma symmetricColumn_symm (p : Fin n) (y : Fin n → K) :
    (symmetricColumn p y)ᵀ = symmetricColumn p y := by
  ext i j
  by_cases hi : i = p <;> by_cases hj : j = p <;> simp [symmetricColumn, hi, hj, Matrix.transpose_apply]

lemma symmetricColumn_col (p : Fin n) (y : Fin n → K) :
    symmetricColumn p y *ᵥ Pi.single p 1 = y := by
  ext i
  simp only [Matrix.mulVec_single_one]
  by_cases hi : i = p <;> simp [symmetricColumn, hi]

lemma symmetricColumn_bounded (p : Fin n) (y : Fin n → K)
    (hy : ∀ i, ‖y i‖ ≤ 1) : ∀ i j, ‖symmetricColumn p y i j‖ ≤ 1 := by
  intro i j
  unfold symmetricColumn
  split_ifs <;> simp_all

def columnAdd (p : Fin n) (u : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  1 + Matrix.vecMulVec u (Pi.single p 1)

lemma columnAdd_inv (p : Fin n) (u : Fin n → K) (hu : u p = 0) :
    columnAdd p u * columnAdd p (-u) = 1 := by
  unfold columnAdd
  have hh : Matrix.vecMulVec u (Pi.single p 1) * Matrix.vecMulVec u (Pi.single p 1) = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec]
    simp [single_dotProduct, hu]
  rw [Matrix.neg_vecMulVec]
  noncomm_ring [hh]

lemma columnAdd_bounded (p : Fin n) (u : Fin n → K) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∀ i j, ‖columnAdd p u i j‖ ≤ 1 := by
  intro i j
  apply norm_add_le_one
  · simp [Matrix.one_apply]; split_ifs <;> norm_num
  · rw [Matrix.vecMulVec_apply, norm_mul]
    exact mul_le_one₀ (hu i) (norm_nonneg _) (norm_single_le_one p j)

lemma columnAdd_column (p : Fin n) (u : Fin n → K) :
    columnAdd p u *ᵥ Pi.single p 1 = Pi.single p 1 + u := by
  ext i
  simp [columnAdd, Matrix.add_mulVec, Matrix.mulVec_single_one, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

lemma columnAdd_row (p : Fin n) (u : Fin n → K) (hu : u p = 0) :
    (columnAdd p u) p = Pi.single p 1 := by
  ext j
  simp [columnAdd, Matrix.vecMulVec_apply, hu, Matrix.one_apply, Pi.single_apply, eq_comm]

lemma exists_bounded_transport (p : Fin n) (v : Fin n ⊕ Fin n → K)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hp : v (Sum.inl p) = 1) :
    ∃ k : Matrix.symplecticGroup (Fin n) K,
      EntryBounded k.1 ∧ (∀ i, k.1 i (Sum.inl p) = v i) ∧
      (∀ j, k.1 (Sum.inl p) j = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (Sum.inl p) j) := by
  let e : Fin n → K := Pi.single p 1
  let u : Fin n → K := (fun i => v (Sum.inl i)) - e
  have hu : u p = 0 := by simp [u, e, hp]
  have hub : ∀ i, ‖u i‖ ≤ 1 := fun i => norm_sub_le_one (hv _) (norm_single_le_one p i)
  let A := columnAdd p u
  let B := columnAdd p (-u)
  have hAB : A * B = 1 := columnAdd_inv p u hu
  have hA := columnAdd_bounded p u hub
  have hB := columnAdd_bounded p (-u) (fun i => by simpa using hub i)
  let y : Fin n → K := Aᵀ *ᵥ (fun i => v (Sum.inr i))
  have hy : ∀ i, ‖y i‖ ≤ 1 := bounded_mulVec_general (fun i j => hA j i) (fun i => hv _)
  let C := symmetricColumn p y
  let k := glEmbed A B hAB * lowerShear C (symmetricColumn_symm p y)
  refine ⟨k, entryBounded_mul (glEmbed_bounded A B hAB hA hB)
    (lowerShear_bounded C (symmetricColumn_symm p y) (symmetricColumn_bounded p y hy)), ?_, ?_⟩
  · have hcol : k.1 *ᵥ Sum.elim e 0 = v := by
      change (Matrix.fromBlocks A 0 0 Bᵀ * Matrix.fromBlocks 1 0 C 1) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
        add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
      change Sum.elim (A *ᵥ e) (Bᵀ *ᵥ (C *ᵥ e)) = v
      have hc : C *ᵥ e = y := symmetricColumn_col p y
      rw [hc]
      have hBy : Bᵀ *ᵥ y = fun i => v (Sum.inr i) := by
        dsimp [y]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAB, Matrix.transpose_one,
          Matrix.one_mulVec]
      rw [hBy]
      have hAe : A *ᵥ e = fun i => v (Sum.inl i) := by
        rw [show A = columnAdd p u from rfl, columnAdd_column]
        ext i
        simp [u, e]
      rw [hAe]
      ext i
      cases i <;> rfl
    have he : Sum.elim e (0 : Fin n → K) = unitVec (K := K) (Sum.inl p) := by
      ext i
      cases i <;> simp [e, Pi.single_apply]
    rw [he, Matrix.mulVec_single_one] at hcol
    exact congrFun hcol
  · intro j
    change ((Matrix.fromBlocks A 0 0 Bᵀ * Matrix.fromBlocks 1 0 C 1) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (Sum.inl p) j = _
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.mul_zero,
      zero_add]
    cases j with
    | inl j => simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (columnAdd_row p u hu) j
    | inr j => simp

end Elementary

section Pivot
variable [IsUltrametricDist K]

def spTranspose (g : Matrix.symplecticGroup (Fin n) K) : Matrix.symplecticGroup (Fin n) K :=
  ⟨g.1ᵀ, SymplecticGroup.transpose_mem g.2⟩

lemma spTranspose_bounded {g : Matrix.symplecticGroup (Fin n) K} (hg : EntryBounded g.1) :
    EntryBounded (spTranspose g).1 := fun i j => hg j i

private lemma bounded_mul_right {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι K} {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ i j, ‖A i j‖ ≤ r) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ∀ i j, ‖(A * B) i j‖ ≤ r := by
  intro i j
  simpa only [← Matrix.transpose_mul, Matrix.transpose_apply] using
    bounded_mul_general hr (A := Bᵀ) (B := Aᵀ) (fun i j => hB j i) (fun i j => hA j i) j i

lemma bounded_double_mul {g k l : Matrix.symplecticGroup (Fin n) K}
    {r : ℝ} (hr : 0 ≤ r) (hk : EntryBounded k.1) (hl : EntryBounded l.1)
    (hg : ∀ i j, ‖g.1 i j‖ ≤ r) : ∀ i j, ‖(k * g * l).1 i j‖ ≤ r :=
  bounded_mul_right hr (bounded_mul_general hr hk hg) hl

def pairPerm (σ : Equiv.Perm (Fin n)) : Matrix.symplecticGroup (Fin n) K :=
  glEmbed (σ.permMatrix K) (σ⁻¹.permMatrix K) (by rw [← Matrix.permMatrix_mul]; simp)

lemma pairPerm_bounded (σ : Equiv.Perm (Fin n)) : EntryBounded (pairPerm (K := K) σ).1 := by
  apply glEmbed_bounded
  all_goals
    intro i j
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    split_ifs <;> simp

lemma exists_bounded_basis_transport (p : Fin n) (q : Fin n ⊕ Fin n) :
    ∃ k : Matrix.symplecticGroup (Fin n) K,
      EntryBounded k.1 ∧ (∀ i, k.1 i (Sum.inl p) = unitVec (K := K) q i) := by
  have aux (j : Fin n) : ∃ k : Matrix.symplecticGroup (Fin n) K,
      EntryBounded k.1 ∧ k.1 *ᵥ unitVec (K := K) (Sum.inl p) = unitVec (K := K) (Sum.inl j) := by
    refine ⟨pairPerm (Equiv.swap p j), pairPerm_bounded _, ?_⟩
    rw [Matrix.mulVec_single_one]
    ext i
    cases i with
    | inl i =>
      change (Equiv.swap p j).permMatrix K i p = _
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq, unitVec, Pi.single_apply, Sum.inl.injEq]
      simp [Equiv.swap_apply_eq_iff]
    | inr i => simp [pairPerm, glEmbed]
  cases q with
  | inl j =>
    obtain ⟨k, hk, he⟩ := aux j
    rw [Matrix.mulVec_single_one] at he
    exact ⟨k, hk, congrFun he⟩
  | inr j =>
    obtain ⟨k, hk, he⟩ := aux j
    refine ⟨SymplecticGroup.symJ (Fin n) K * k, entryBounded_mul entryBounded_J hk, ?_⟩
    have h : (SymplecticGroup.symJ (Fin n) K * k).1 *ᵥ unitVec (K := K) (Sum.inl p) =
        unitVec (K := K) (Sum.inr j) := by
      change (Matrix.J (Fin n) K * k.1) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_single_one]
      ext i
      cases i <;> simp [Matrix.J, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [Matrix.mulVec_single_one] at h
    exact congrFun h

lemma hasDecomposition_of_bounded_factors (g k l : Matrix.symplecticGroup (Fin n) K)
    (hk : EntryBounded k.1) (hl : EntryBounded l.1)
    (h : HasDecomposition (k * g * l)) : HasDecomposition g := by
  obtain ⟨a, b, t, ha, hb, ht, hs, he⟩ := h
  refine ⟨k⁻¹ * a, b * l⁻¹, t, entryBounded_mul (entryBounded_inv hk) ha,
    entryBounded_mul hb (entryBounded_inv hl), ht, hs, ?_⟩
  have hh : g = k⁻¹ * (k * g * l) * l⁻¹ := by group
  calc
    g.1 = (k⁻¹ * (k * g * l) * l⁻¹).1 := congrArg Subtype.val hh
    _ = (k⁻¹).1 * (a.1 * pairedDiagonal t * b.1) * (l⁻¹).1 := by
      change (k⁻¹).1 * (k * g * l).1 * (l⁻¹).1 = _
      rw [he]
    _ = _ := by simp only [Submonoid.coe_mul, Matrix.mul_assoc]

lemma diagonal_bound_of_decomposition (g k l : Matrix.symplecticGroup (Fin n) K)
    (t : Fin n → K) (hk : EntryBounded k.1) (hl : EntryBounded l.1)
    (he : g.1 = k.1 * pairedDiagonal t * l.1) {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ i j, ‖g.1 i j‖ ≤ r) : ∀ i, ‖t i‖ ≤ r := by
  have hki : (k⁻¹).1 * k.1 = 1 := congrArg Subtype.val (inv_mul_cancel k)
  have hli : l.1 * (l⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel l)
  have hd : (k⁻¹ * g * l⁻¹).1 = pairedDiagonal t := by
    change (k⁻¹).1 * g.1 * (l⁻¹).1 = _
    rw [he]
    simp only [← Matrix.mul_assoc, hki, Matrix.one_mul]
    rw [Matrix.mul_assoc, hli, Matrix.mul_one]
  intro i
  have h := bounded_double_mul hr (entryBounded_inv hk) (entryBounded_inv hl) hg (Sum.inl i) (Sum.inl i)
  simpa [hd, pairedDiagonal] using h

end Pivot

section Reduction
variable [IsUltrametricDist K]

lemma exists_column_reduction (g : Matrix.symplecticGroup (Fin n) K)
    (p : Fin n) (a : K) (ha : a ≠ 0) (hee : g.1 (Sum.inl p) (Sum.inl p) = a)
    (hg : ∀ i, ‖g.1 i (Sum.inl p)‖ ≤ ‖a‖) :
    ∃ k : Matrix.symplecticGroup (Fin n) K,
      EntryBounded k.1 ∧
      (∀ i, (k * g).1 i (Sum.inl p) = a * unitVec (K := K) (Sum.inl p) i) ∧
      (∀ j, k.1 (Sum.inl p) j = unitVec (K := K) (Sum.inl p) j) := by
  let e : Fin n ⊕ Fin n → K := unitVec (K := K) (Sum.inl p)
  let v : Fin n ⊕ Fin n → K := fun i => g.1 i (Sum.inl p) / a
  have hv : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    dsimp [v]
    rw [norm_div, div_le_one (norm_pos_iff.mpr ha)]
    exact hg i
  have hp : v (Sum.inl p) = 1 := by simp [v, hee, ha]
  obtain ⟨l, hl, hc, hr⟩ := exists_bounded_transport p v hv hp
  refine ⟨l⁻¹, entryBounded_inv hl, ?_, ?_⟩
  · have hcol : g.1 *ᵥ e = a • (l.1 *ᵥ e) := by
      ext i
      simp only [e, Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul, hc]
      change g.1 i (Sum.inl p) = a * l.1 i (Sum.inl p)
      rw [hc]
      dsimp [v]
      field_simp [ha]
    have hi : (l⁻¹).1 * l.1 = 1 := congrArg Subtype.val (inv_mul_cancel l)
    have h : (l⁻¹ * g).1 *ᵥ e = a • e := by
      change ((l⁻¹).1 * g.1) *ᵥ e = _
      rw [← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hi, Matrix.one_mulVec]
    rw [Matrix.mulVec_single_one] at h
    exact congrFun h
  · have hrow : e ᵥ* l.1 = e := by
      rw [Matrix.single_one_vecMul]
      ext j
      change l.1 (Sum.inl p) j = e j
      rw [hr]
      simp [e, Matrix.one_apply, Pi.single_apply, eq_comm]
    have hi : l.1 * (l⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel l)
    have h : e ᵥ* (l⁻¹).1 = e := by
      calc
        e ᵥ* (l⁻¹).1 = (e ᵥ* l.1) ᵥ* (l⁻¹).1 := by rw [hrow]
        _ = e := by rw [Matrix.vecMul_vecMul, hi, Matrix.vecMul_one]
    rw [Matrix.single_one_vecMul] at h
    exact congrFun h

lemma exists_row_column_reduction (g : Matrix.symplecticGroup (Fin n) K)
    (p : Fin n) (a : K) (ha : a ≠ 0) (hee : g.1 (Sum.inl p) (Sum.inl p) = a)
    (hg : ∀ i j, ‖g.1 i j‖ ≤ ‖a‖) :
    ∃ k l : Matrix.symplecticGroup (Fin n) K,
      EntryBounded k.1 ∧ EntryBounded l.1 ∧
      (∀ i, (k * g * l).1 i (Sum.inl p) = a * unitVec (K := K) (Sum.inl p) i) ∧
      (∀ j, (k * g * l).1 (Sum.inl p) j = a * unitVec (K := K) (Sum.inl p) j) := by
  obtain ⟨k, hk, hc, _⟩ := exists_column_reduction g p a ha hee (fun i => hg i _)
  let b := k * g
  have hb : ∀ i j, ‖b.1 i j‖ ≤ ‖a‖ := bounded_mul_general (norm_nonneg a) hk hg
  have hbee : b.1 (Sum.inl p) (Sum.inl p) = a := by simpa [b] using hc (Sum.inl p)
  obtain ⟨l, hl, hrc, hrow⟩ := exists_column_reduction (spTranspose b) p a ha hbee
    (fun i => hb _ i)
  refine ⟨k, spTranspose l, hk, spTranspose_bounded hl, ?_, ?_⟩
  · intro i
    change (b.1 * l.1ᵀ) i (Sum.inl p) = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hrow]
    simpa [dotProduct, b, Pi.single_apply] using hc i
  · intro j
    have h := hrc j
    change (l.1 * b.1ᵀ) j (Sum.inl p) = _ at h
    change (b.1 * l.1ᵀ) (Sum.inl p) j = _
    change ((l.1 * b.1ᵀ)ᵀ) (Sum.inl p) j = _ at h
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h

lemma paired_row_of_column (g : Matrix.symplecticGroup (Fin n) K)
    (p : Fin n) (a : K) (ha : a ≠ 0)
    (hc : ∀ i, g.1 i (Sum.inl p) = a * unitVec (K := K) (Sum.inl p) i) :
    ∀ j, g.1 (Sum.inr p) j = a⁻¹ * unitVec (K := K) (Sum.inr p) j := by
  intro j
  have h := congrFun₂ ((SymplecticGroup.mem_iff').mp g.2) (Sum.inl p) j
  rw [Matrix.mul_assoc, Matrix.mul_apply] at h
  simp only [Matrix.transpose_apply, hc] at h
  have hsum : (∑ x, (a * unitVec (K := K) (Sum.inl p) x) * (Matrix.J (Fin n) K * g.1) x j) =
      a * (Matrix.J (Fin n) K * g.1) (Sum.inl p) j := by
    simp [Pi.single_apply, mul_ite]
  rw [hsum] at h
  have hJ : (Matrix.J (Fin n) K * g.1) (Sum.inl p) j = -g.1 (Sum.inr p) j := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [Matrix.J, Matrix.one_apply]
  rw [hJ] at h
  have he : Matrix.J (Fin n) K (Sum.inl p) j = -unitVec (K := K) (Sum.inr p) j := by
    cases j <;> simp [Matrix.J, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [he] at h
  have hh : a * g.1 (Sum.inr p) j = unitVec (K := K) (Sum.inr p) j := by linear_combination -h
  calc
    g.1 (Sum.inr p) j = a⁻¹ * (a * g.1 (Sum.inr p) j) := by field_simp
    _ = _ := by rw [hh]

lemma paired_column_of_row (g : Matrix.symplecticGroup (Fin n) K)
    (p : Fin n) (a : K) (ha : a ≠ 0)
    (hr : ∀ j, g.1 (Sum.inl p) j = a * unitVec (K := K) (Sum.inl p) j) :
    ∀ i, g.1 i (Sum.inr p) = a⁻¹ * unitVec (K := K) (Sum.inr p) i :=
  paired_row_of_column (spTranspose g) p a ha hr

end Reduction

section Blocks

def splitIndex (n : ℕ) : ((Unit ⊕ Unit) ⊕ (Fin n ⊕ Fin n)) ≃
    (Fin (n + 1) ⊕ Fin (n + 1)) where
  toFun := Sum.elim (Sum.elim (fun _ => Sum.inl 0) (fun _ => Sum.inr 0))
    (Sum.map Fin.succ Fin.succ)
  invFun := Sum.elim
    (Fin.cases (Sum.inl (Sum.inl ())) (fun i => Sum.inr (Sum.inl i)))
    (Fin.cases (Sum.inl (Sum.inr ())) (fun i => Sum.inr (Sum.inr i)))
  left_inv := by
    rintro ((u | u) | (i | i)) <;> simp
  right_inv := by
    rintro (i | i) <;> refine Fin.cases ?_ (fun j => ?_) i <;> rfl

lemma J_split : (Matrix.J (Fin (n + 1)) K).submatrix (splitIndex n) (splitIndex n) =
    Matrix.fromBlocks (Matrix.J Unit K) 0 0 (Matrix.J (Fin n) K) := by
  ext i j
  rcases i with ((⟨⟩ | ⟨⟩) | (i | i)) <;>
    rcases j with ((⟨⟩ | ⟨⟩) | (j | j)) <;>
    simp [splitIndex, Matrix.J, Matrix.one_apply, eq_comm]

def blockJoin (H : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K)
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K :=
  (Matrix.fromBlocks H 0 0 A).submatrix (splitIndex n).symm (splitIndex n).symm

lemma blockJoin_split (H : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K)
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    (blockJoin H A).submatrix (splitIndex n) (splitIndex n) = Matrix.fromBlocks H 0 0 A := by
  ext i j
  simp [blockJoin, Matrix.submatrix_apply]

lemma split_injective : Function.Injective
    (fun A : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K =>
      A.submatrix (splitIndex n) (splitIndex n)) := by
  intro A B h
  ext i j
  obtain ⟨i, rfl⟩ := (splitIndex n).surjective i
  obtain ⟨j, rfl⟩ := (splitIndex n).surjective j
  exact congrFun₂ h i j

lemma blockJoin_mul (H G : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K)
    (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    blockJoin H A * blockJoin G B = blockJoin (H * G) (A * B) := by
  apply split_injective
  dsimp only
  rw [Matrix.submatrix_mul _ _ _ _ _ (splitIndex n).bijective]
  simp [blockJoin_split, Matrix.fromBlocks_multiply]

lemma blockJoin_transpose (H : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K)
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    (blockJoin H A)ᵀ = blockJoin Hᵀ Aᵀ := by
  simp [blockJoin, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]

lemma blockJoin_J : blockJoin (Matrix.J Unit K) (Matrix.J (Fin n) K) =
    Matrix.J (Fin (n + 1)) K := by
  apply split_injective
  dsimp only
  rw [blockJoin_split, J_split]

lemma blockJoin_mem (H : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K)
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (hH : H ∈ Matrix.symplecticGroup Unit K)
    (hA : A ∈ Matrix.symplecticGroup (Fin n) K) :
    blockJoin H A ∈ Matrix.symplecticGroup (Fin (n + 1)) K := by
  rw [SymplecticGroup.mem_iff, ← blockJoin_J, blockJoin_transpose,
    blockJoin_mul, blockJoin_mul, (SymplecticGroup.mem_iff.mp hH),
    (SymplecticGroup.mem_iff.mp hA)]

def extendSp (g : Matrix.symplecticGroup (Fin n) K) : Matrix.symplecticGroup (Fin (n + 1)) K :=
  ⟨blockJoin 1 g.1, blockJoin_mem 1 g.1 (one_mem _) g.2⟩

lemma extendSp_bounded (g : Matrix.symplecticGroup (Fin n) K) (hg : EntryBounded g.1) :
    EntryBounded (extendSp g).1 := by
  intro i j
  obtain ⟨i, rfl⟩ := (splitIndex n).surjective i
  obtain ⟨j, rfl⟩ := (splitIndex n).surjective j
  change ‖((blockJoin 1 g.1).submatrix (splitIndex n) (splitIndex n)) i j‖ ≤ 1
  rw [blockJoin_split]
  rcases i with (i | i) <;> rcases j with (j | j)
  · simp [Matrix.one_apply]; split_ifs <;> norm_num
  · simp
  · simp
  · exact hg i j

def headDiagonal (a : K) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K :=
  Matrix.diagonal (Sum.elim (fun _ => a) (fun _ => a⁻¹))

lemma pairedDiagonal_cons (a : K) (t : Fin n → K) :
    pairedDiagonal (Fin.cons a t) = blockJoin (headDiagonal a) (pairedDiagonal t) := by
  apply split_injective
  dsimp only
  rw [blockJoin_split]
  ext i j
  rcases i with ((⟨⟩ | ⟨⟩) | (i | i)) <;>
    rcases j with ((⟨⟩ | ⟨⟩) | (j | j)) <;>
    simp [pairedDiagonal, headDiagonal, splitIndex, Matrix.diagonal_apply, eq_comm]

lemma tail_symplectic (g : Matrix.symplecticGroup (Fin (n + 1)) K)
    (a : K)
    (hc : ∀ i, g.1 i (Sum.inl 0) = a * unitVec (K := K) (Sum.inl 0) i)
    (hr : ∀ j, g.1 (Sum.inl 0) j = a * unitVec (K := K) (Sum.inl 0) j)
    (hfc : ∀ i, g.1 i (Sum.inr 0) = a⁻¹ * unitVec (K := K) (Sum.inr 0) i)
    (hfr : ∀ j, g.1 (Sum.inr 0) j = a⁻¹ * unitVec (K := K) (Sum.inr 0) j) :
    ∃ h : Matrix.symplecticGroup (Fin n) K,
      g.1 = blockJoin (headDiagonal a) h.1 ∧
      (∀ i j, h.1 i j = g.1 (Sum.map Fin.succ Fin.succ i) (Sum.map Fin.succ Fin.succ j)) := by
  let A := g.1.submatrix (Sum.map Fin.succ Fin.succ) (Sum.map Fin.succ Fin.succ)
  have he : g.1 = blockJoin (headDiagonal a) A := by
    apply split_injective
    dsimp only
    rw [blockJoin_split]
    ext i j
    rcases i with ((⟨⟩ | ⟨⟩) | (i | i)) <;>
      rcases j with ((⟨⟩ | ⟨⟩) | (j | j)) <;>
      simp [Matrix.submatrix_apply, splitIndex, headDiagonal, Matrix.diagonal_apply,
        hc, hr, hfc, hfr, Pi.single_apply, A]
  have hA : A ∈ Matrix.symplecticGroup (Fin n) K := by
    apply SymplecticGroup.mem_iff.mpr
    have hp := (SymplecticGroup.mem_iff.mp g.2)
    rw [he, ← blockJoin_J, blockJoin_transpose, blockJoin_mul, blockJoin_mul] at hp
    have hh := congrArg (fun M => (M.submatrix (splitIndex n) (splitIndex n)).toBlocks₂₂) hp
    simpa only [blockJoin_split, Matrix.toBlocks_fromBlocks₂₂] using hh
  exact ⟨⟨A, hA⟩, he, fun _ _ => rfl⟩

end Blocks

section Induction
variable [IsUltrametricDist K]

lemma hasDecomposition_join (g : Matrix.symplecticGroup (Fin (n + 1)) K)
    (h : Matrix.symplecticGroup (Fin n) K) (a : K)
    (ha : 1 ≤ ‖a‖) (he : g.1 = blockJoin (headDiagonal a) h.1)
    (hb : ∀ i j, ‖h.1 i j‖ ≤ ‖a‖) (hd : HasDecomposition h) : HasDecomposition g := by
  obtain ⟨l, r, t, hl, hr, ht, hs, hd⟩ := hd
  have htmax := diagonal_bound_of_decomposition h l r t hl hr hd (norm_nonneg a) hb
  refine ⟨extendSp l, extendSp r, Fin.cons a t, extendSp_bounded l hl,
    extendSp_bounded r hr, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ha
    · exact ht j
  · intro i j hij
    revert j
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j hj
      refine Fin.cases ?_ (fun j => ?_) j
      · exact le_rfl
      · exact htmax j
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        simp at hij
      · intro hij
        exact hs (Fin.succ_le_succ_iff.mp hij)
  · rw [he, hd, pairedDiagonal_cons]
    change blockJoin (headDiagonal a) (l.1 * pairedDiagonal t * r.1) =
      blockJoin 1 l.1 * blockJoin (headDiagonal a) (pairedDiagonal t) * blockJoin 1 r.1
    rw [blockJoin_mul, blockJoin_mul]
    simp

lemma exists_maximal_pivot (g : Matrix.symplecticGroup (Fin (n + 1)) K)
    (hu : ¬ EntryBounded g.1) :
    ∃ (k l : Matrix.symplecticGroup (Fin (n + 1)) K) (a : K),
      EntryBounded k.1 ∧ EntryBounded l.1 ∧ 1 < ‖a‖ ∧
      (k * g * l).1 (Sum.inl 0) (Sum.inl 0) = a ∧
      (∀ i j, ‖(k * g * l).1 i j‖ ≤ ‖a‖) := by
  classical
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ij : (Fin (n + 1) ⊕ Fin (n + 1)) × (Fin (n + 1) ⊕ Fin (n + 1)) =>
      ‖g.1 ij.1 ij.2‖) Finset.univ_nonempty
  have hbound : ∀ x y, ‖g.1 x y‖ ≤ ‖g.1 i j‖ := fun x y => hmax (x, y) (Finset.mem_univ _)
  have hlarge : 1 < ‖g.1 i j‖ := by
    by_contra hh
    exact hu (fun x y => (hbound x y).trans (le_of_not_gt hh))
  obtain ⟨u, hub, huc⟩ := exists_bounded_basis_transport (K := K) (0 : Fin (n + 1)) i
  obtain ⟨v, hvb, hvc⟩ := exists_bounded_basis_transport (K := K) (0 : Fin (n + 1)) j
  refine ⟨spTranspose u, v, g.1 i j, spTranspose_bounded hub, hvb, hlarge, ?_,
    bounded_double_mul (norm_nonneg _) (spTranspose_bounded hub) hvb hbound⟩
  change (u.1ᵀ * g.1 * v.1) (Sum.inl 0) (Sum.inl 0) = _
  simp [Matrix.mul_apply, Matrix.transpose_apply, huc, hvc, Pi.single_apply]

theorem cartan (g : Matrix.symplecticGroup (Fin n) K) :
    HasDecomposition g := by
  classical
  induction n with
  | zero => exact hasDecomposition_zero g
  | succ n ih =>
    by_cases hg : EntryBounded g.1
    · exact hasDecomposition_of_entryBounded g hg
    obtain ⟨u, v, a, hu, hv, ha, he, hb⟩ := exists_maximal_pivot g hg
    apply hasDecomposition_of_bounded_factors g u v hu hv
    have hane : a ≠ 0 := by
      intro hz
      norm_num [hz] at ha
    obtain ⟨k, l, hk, hl, hc, hr⟩ := exists_row_column_reduction (u * g * v) 0 a hane he hb
    apply hasDecomposition_of_bounded_factors (u * g * v) k l hk hl
    let b := k * (u * g * v) * l
    have hfc := paired_column_of_row b 0 a hane hr
    have hfr := paired_row_of_column b 0 a hane hc
    obtain ⟨h, hbh, htail⟩ := tail_symplectic b a hc hr hfc hfr
    have hbb := bounded_double_mul (norm_nonneg a) hk hl hb
    have hhb : ∀ i j, ‖h.1 i j‖ ≤ ‖a‖ := by
      intro i j
      rw [htail]
      exact hbb _ _
    exact hasDecomposition_join b h a ha.le hbh hhb (ih h)

end Induction

end OMA.S_mo_227551.Cartan
end

section
/- 由行列式展开选取置换，再按权重排序，以控制沿射线的 Cartan 参数差。 -/
open Filter
open scoped Topology

namespace OMA.S_mo_227551.Asym

theorem antitone_le_of_perm {I : Type*} [Fintype I] [LinearOrder I]
    {f g : I → ℝ} (hf : Antitone f) (hg : Antitone g)
    (σ : Equiv.Perm I) (h : ∀ i, f i ≤ g (σ i)) : ∀ i, f i ≤ g i := by
  classical
  intro i
  by_contra hi
  have hi' : g i < f i := lt_of_not_ge hi
  let s : Finset I := Finset.univ.filter (fun j => j ≤ i)
  have himem : i ∈ s := by simp [s]
  have hmap : Set.MapsTo σ (s : Set I) ((s.erase i : Finset I) : Set I) := by
    intro j hj
    have hji : j ≤ i := (Finset.mem_filter.mp hj).2
    have hσ : σ j < i := by
      by_contra hn
      have ht := hg (le_of_not_gt hn)
      have hh := h j
      have hf' := hf hji
      linarith
    exact Finset.mem_erase.mpr ⟨ne_of_lt hσ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.le⟩⟩
  have hc : s.card ≤ (s.erase i).card :=
    Finset.card_le_card_of_injOn σ hmap (fun _ _ _ _ he => σ.injective he)
  exact (Finset.card_erase_lt_of_mem himem).not_ge hc

theorem exists_perm_entry_ne_zero {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (M : Matrix I I K) (hM : M.det ≠ 0) :
    ∃ σ : Equiv.Perm I, ∀ i, M (σ i) i ≠ 0 := by
  classical
  rw [Matrix.det_apply'] at hM
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  refine ⟨σ, ?_⟩
  have hp : (∏ i, M (σ i) i) ≠ 0 := (mul_ne_zero_iff.mp hσ).2
  intro i
  exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)

theorem eventually_uniform_norm_lower_bound {K I : Type*} [NormedField K] [Fintype I]
    (w : ℕ → I → K) (w₀ : I → K)
    (hw : ∀ i, Tendsto (fun m => w m i) atTop (𝓝 (w₀ i)))
    (h₀ : ∀ i, w₀ i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ i, c ≤ ‖w m i‖ := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hI =>
    letI := hI
    exact ⟨1, zero_lt_one, Eventually.of_forall (fun _ i => isEmptyElim i)⟩
  | inr hI =>
    letI := hI
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun i => ‖w₀ i‖) Finset.univ_nonempty
    have hi : 0 < ‖w₀ i‖ := norm_pos_iff.mpr (h₀ i)
    refine ⟨‖w₀ i‖ / 2, half_pos hi, Filter.eventually_all.mpr ?_⟩
    intro j
    apply (hw j).norm.eventually
    apply eventually_ge_nhds
    exact (half_lt_self hi).trans_le (hmin j (Finset.mem_univ j))

theorem matrix_weight_bound {K I : Type*} [NormedField K] [Fintype I] [LinearOrder I]
    (F G : ℕ → I → ℝ) (M : ℕ → Matrix I I K) (M₀ : Matrix I I K)
    (hFpos : ∀ m i, 0 < F m i) (hF : ∀ m, Antitone (F m))
    (hG : ∀ m, Antitone (G m))
    (hM : ∀ i j, Tendsto (fun m => M m i j) atTop (𝓝 (M₀ i j)))
    (hdet : M₀.det ≠ 0) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ m i j, F m i * ‖M m i j‖ ≤ C * G m j) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m in atTop, ∀ i, F m i ≤ A * G m i := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_entry_ne_zero M₀ hdet
  obtain ⟨c, hc, hevent⟩ := eventually_uniform_norm_lower_bound
    (fun m i => M m (σ i) i) (fun i => M₀ (σ i) i)
    (fun i => hM (σ i) i) hσ
  refine ⟨C / c, div_pos hC hc, ?_⟩
  filter_upwards [hevent] with m hm
  have hperm : ∀ i, F m (σ i) ≤ (C / c) * G m i := by
    intro i
    calc
      F m (σ i) ≤ (C * G m i) / c := (le_div_iff₀ hc).mpr <| calc
        F m (σ i) * c ≤ F m (σ i) * ‖M m (σ i) i‖ :=
          mul_le_mul_of_nonneg_left (hm i) (hFpos m (σ i)).le
        _ ≤ C * G m i := hbound m (σ i) i
      _ = (C / c) * G m i := by ring
  apply antitone_le_of_perm (hF m)
    (fun i j hij => mul_le_mul_of_nonneg_left (hG m hij) (div_pos hC hc).le) σ.symm
  intro i
  simpa using hperm (σ.symm i)

end OMA.S_mo_227551.Asym

open Filter Matrix
open scoped Topology
namespace Jac.Compare
noncomputable section
variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

lemma ord_injective : Function.Injective (@Jac.ord n) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [Jac.ord, Fin.ext_iff] using h
    | inr j => simp only [Jac.ord, Sum.elim_inl, Sum.elim_inr] at h; have := i.isLt; have := j.isLt; omega
  | inr i =>
    cases j with
    | inl j => simp only [Jac.ord, Sum.elim_inl, Sum.elim_inr] at h; have := i.isLt; have := j.isLt; omega
    | inr j =>
      have hij : i.val = j.val := by
        simp only [Jac.ord, Sum.elim_inr] at h
        have := i.isLt; have := j.isLt; omega
      exact congrArg Sum.inr (Fin.ext hij)

lemma continuous_inv_val : Continuous (fun x : Sp n K => (x⁻¹).1) := by
  simp only [SymplecticGroup.coe_inv]
  exact (continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul continuous_const

lemma continuous_entry (i j : Id n) : Continuous (fun x : Sp n K => x.1 i j) := by
  exact (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous (fun x : Sp n K => x.1)))

lemma det_val_ne_zero (x : Sp n K) : x.1.det ≠ 0 := by
  have h : x.1 * (x⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel x)
  have hd : x.1.det * (x⁻¹).1.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  exact (mul_ne_zero_iff.mp (hd ▸ one_ne_zero)).1

lemma integral_mul_bound (g : Sp n K) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Sp n K, integral b → ∀ i j,
      ‖(b * g).1 i j‖ ≤ C ∧ ‖(g * b).1 i j‖ ≤ C := by
  classical
  let B : ℝ := ∑ i : Id n, ∑ j : Id n, ‖g.1 i j‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb : ∀ i j, ‖g.1 i j‖ ≤ B := by
    intro i j
    exact (Finset.single_le_sum (fun k _ => norm_nonneg (g.1 i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => norm_nonneg (g.1 k l))) (Finset.mem_univ i))
  refine ⟨(Fintype.card (Id n) : ℝ) * B + 1, by positivity, ?_⟩
  intro b hint i j
  constructor
  · change ‖∑ l, b.1 i l * g.1 l j‖ ≤ _
    calc
      _ ≤ ∑ l : Id n, ‖b.1 i l * g.1 l j‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Id n, B := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hint i l) (norm_nonneg _)).trans (by simpa using hb l j)
      _ ≤ _ := by simp
  · change ‖∑ l, g.1 i l * b.1 l j‖ ≤ _
    calc
      _ ≤ ∑ l : Id n, ‖g.1 i l * b.1 l j‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Id n, B := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hint l j) (norm_nonneg _)).trans (by simpa using hb i l)
      _ ≤ _ := by simp

lemma weighted_entry_bounds (q : K) (hq : q ≠ 0)
    (d D : ℕ → Fin n → ℕ) (g : Sp n K) (k u : ℕ → Sp n K)
    (hk : ∀ m, integral (k m)) (hki : ∀ m, integral ((k m)⁻¹))
    (heq : ∀ m, g * tor q hq (d m) = k m * tor q hq (D m) * u m) :
    ∃ C : ℝ, 0 < C ∧ ∀ m i j,
      ‖q‖ ^ wt (D m) i * ‖(u m).1 i j‖ ≤ C * ‖q‖ ^ wt (d m) j ∧
      ‖q‖ ^ wt (d m) i * ‖((u m)⁻¹).1 i j‖ ≤ C * ‖q‖ ^ wt (D m) j := by
  classical
  obtain ⟨C, hC, hCg⟩ := integral_mul_bound g
  obtain ⟨B, hB, hBg⟩ := integral_mul_bound g⁻¹
  refine ⟨max C B, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro m i j
  have h1 : tor q hq (D m) * u m = ((k m)⁻¹ * g) * tor q hq (d m) := by
    calc
      _ = (k m)⁻¹ * (k m * tor q hq (D m) * u m) := by simp [mul_assoc]
      _ = _ := by rw [← heq]; simp [mul_assoc]
  have h2 : tor q hq (d m) * (u m)⁻¹ = (g⁻¹ * k m) * tor q hq (D m) := by
    calc
      _ = g⁻¹ * (g * tor q hq (d m)) * (u m)⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [heq]; simp [mul_assoc]
  have he1 := congrArg (fun x : Sp n K => x.1 i j) h1
  have he2 := congrArg (fun x : Sp n K => x.1 i j) h2
  change (Matrix.diagonal (fun l => q ^ wt (D m) l) * (u m).1) i j =
    (((k m)⁻¹ * g).1 * Matrix.diagonal (fun l => q ^ wt (d m) l)) i j at he1
  change (Matrix.diagonal (fun l => q ^ wt (d m) l) * ((u m)⁻¹).1) i j =
    ((g⁻¹ * k m).1 * Matrix.diagonal (fun l => q ^ wt (D m) l)) i j at he2
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he1 he2
  have hn1 := congrArg norm he1
  have hn2 := congrArg norm he2
  simp only [norm_mul, norm_zpow] at hn1 hn2
  constructor
  · rw [hn1]
    exact mul_le_mul_of_nonneg_right ((hCg _ (hki m) i j).1.trans (le_max_left _ _)) (by positivity)
  · rw [hn2]
    exact mul_le_mul_of_nonneg_right ((hBg _ (hk m) i j).2.trans (le_max_right _ _)) (by positivity)

set_option maxHeartbeats 400000 in
lemma weight_ratio_comparison (q : K) (hq : q ≠ 0) (hq1 : 1 < ‖q‖)
    (d D : ℕ → Fin n → ℕ) (g : Sp n K) (k u : ℕ → Sp n K) (w : Sp n K)
    (hk : ∀ m, integral (k m)) (hki : ∀ m, integral ((k m)⁻¹))
    (hu : Tendsto u atTop (𝓝 w))
    (heq : ∀ m, g * tor q hq (d m) = k m * tor q hq (D m) * u m)
    (hanti : ∀ (p : Fin n → ℕ) (i j : Id n), ord i ≤ ord j → wt p j ≤ wt p i) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m in atTop, ∀ i,
      ‖q‖ ^ wt (D m) i ≤ A * ‖q‖ ^ wt (d m) i ∧
      ‖q‖ ^ wt (d m) i ≤ A * ‖q‖ ^ wt (D m) i := by
  let base : LinearOrder (Id n) := LinearOrder.lift' ord ord_injective
  letI ordOrder : LinearOrder (Id n) :=
    { base.toPartialOrder with
      le_total := base.le_total
      toDecidableLE := base.toDecidableLE
      toDecidableLT := base.toDecidableLT
      toDecidableEq := inferInstance
      compare := fun a b => @compareOfLessAndEq (Id n) a b base.toLT
        (base.toDecidableLT a b) inferInstance
      compare_eq_compareOfLessAndEq := by intros; rfl }
  letI : Preorder (Id n) := ordOrder.toPreorder
  letI : LE (Id n) := ordOrder.toLE
  classical
  have hqpos : 0 < ‖q‖ := zero_lt_one.trans hq1
  let F : ℕ → Id n → ℝ := fun m i => ‖q‖ ^ wt (D m) i
  let G : ℕ → Id n → ℝ := fun m i => ‖q‖ ^ wt (d m) i
  have hFpos : ∀ m i, 0 < F m i := fun m i => zpow_pos hqpos _
  have hGpos : ∀ m i, 0 < G m i := fun m i => zpow_pos hqpos _
  have hF : ∀ m, Antitone (F m) := by
    intro m i j hij
    exact zpow_le_zpow_right₀ hq1.le (hanti (D m) i j hij)
  have hG : ∀ m, Antitone (G m) := by
    intro m i j hij
    exact zpow_le_zpow_right₀ hq1.le (hanti (d m) i j hij)
  have huc : ∀ i j, Tendsto (fun m => (u m).1 i j) atTop (𝓝 (w.1 i j)) := by
    intro i j
    exact ((continuous_entry i j).tendsto w).comp hu
  have hv : ∀ i j, Tendsto (fun m => ((u m)⁻¹).1 i j) atTop (𝓝 ((w⁻¹).1 i j)) := by
    intro i j
    exact ((continuous_apply j).comp ((continuous_apply i).comp (continuous_inv_val (n := n) (K := K)))).continuousAt.tendsto.comp hu
  obtain ⟨C, hC, hb⟩ := weighted_entry_bounds q hq d D g k u hk hki heq
  obtain ⟨A, hA, hea⟩ := OMA.S_mo_227551.Asym.matrix_weight_bound F G
    (fun m => (u m).1) w.1 hFpos hF hG huc (det_val_ne_zero w) C hC
    (fun m i j => (hb m i j).1)
  obtain ⟨B, hB, heb⟩ := OMA.S_mo_227551.Asym.matrix_weight_bound G F
    (fun m => ((u m)⁻¹).1) (w⁻¹).1 hGpos hG hF hv (det_val_ne_zero w⁻¹) C hC
    (fun m i j => (hb m i j).2)
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hea, heb] with m ham hbm
  intro i
  exact ⟨(ham i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hGpos m i).le),
    (hbm i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hFpos m i).le)⟩

theorem weight_difference_bounded_and_limit_zero (q : K) (hq : q ≠ 0) (hq1 : 1 < ‖q‖)
    (d D : ℕ → Fin n → ℕ) (g : Sp n K) (k u : ℕ → Sp n K) (w : Sp n K)
    (hk : ∀ m, integral (k m)) (hki : ∀ m, integral ((k m)⁻¹))
    (hu : Tendsto u atTop (𝓝 w))
    (heq : ∀ m, g * tor q hq (d m) = k m * tor q hq (D m) * u m)
    (hanti : ∀ (p : Fin n → ℕ) (i j : Id n), ord i ≤ ord j → wt p j ≤ wt p i) :
    (∃ C : ℤ, ∀ᶠ m in atTop, ∀ i, |wt (D m) i - wt (d m) i| ≤ C) ∧
    (∀ i j, Tendsto (fun m => ‖q‖ ^ (wt (d m) j - wt (d m) i)) atTop (𝓝 0) →
      w.1 i j = 0) := by
  obtain ⟨A, hA, hcomp⟩ := weight_ratio_comparison q hq hq1 d D g k u w hk hki hu heq hanti
  have hqpos : 0 < ‖q‖ := zero_lt_one.trans hq1
  have hqne : ‖q‖ ≠ 0 := ne_of_gt hqpos
  constructor
  · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt A hq1
    refine ⟨(N : ℤ), ?_⟩
    filter_upwards [hcomp] with m hm
    intro i
    have hp : ∀ a b : ℤ, ‖q‖ ^ a ≤ A * ‖q‖ ^ b → a - b ≤ (N : ℤ) := by
      intro a b hab
      apply (zpow_le_zpow_iff_right₀ hq1).mp
      calc
        ‖q‖ ^ (a - b) = ‖q‖ ^ a / ‖q‖ ^ b := zpow_sub₀ hqne _ _
        _ ≤ A := (div_le_iff₀ (zpow_pos hqpos b)).mpr hab
        _ ≤ ‖q‖ ^ (N : ℤ) := by simpa using hN.le
    exact abs_le.mpr ⟨by have := hp _ _ (hm i).2; omega, hp _ _ (hm i).1⟩
  · intro i j hij
    obtain ⟨C, hC, hb⟩ := weighted_entry_bounds q hq d D g k u hk hki heq
    have hmajor : ∀ᶠ m in atTop, ‖(u m).1 i j‖ ≤
        (A * C) * ‖q‖ ^ (wt (d m) j - wt (d m) i) := by
      filter_upwards [hcomp] with m hm
      have hstep : ‖q‖ ^ wt (d m) i * ‖(u m).1 i j‖ ≤ (A * C) * ‖q‖ ^ wt (d m) j := calc
        _ ≤ (A * ‖q‖ ^ wt (D m) i) * ‖(u m).1 i j‖ :=
          mul_le_mul_of_nonneg_right (hm i).2 (norm_nonneg _)
        _ = A * (‖q‖ ^ wt (D m) i * ‖(u m).1 i j‖) := by ring
        _ ≤ A * (C * ‖q‖ ^ wt (d m) j) := mul_le_mul_of_nonneg_left (hb m i j).1 hA.le
        _ = _ := by ring
      calc
        _ ≤ ((A * C) * ‖q‖ ^ wt (d m) j) / ‖q‖ ^ wt (d m) i :=
          (le_div_iff₀ (zpow_pos hqpos _)).mpr (by simpa [mul_comm] using hstep)
        _ = _ := by rw [zpow_sub₀ hqne]; ring
    have hzero : Tendsto (fun m => ‖(u m).1 i j‖) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall (fun m => norm_nonneg _)) hmajor
      simpa using hij.const_mul (A * C)
    have hentry : Tendsto (fun m => (u m).1 i j) atTop (𝓝 (w.1 i j)) :=
      ((continuous_entry i j).tendsto w).comp hu
    exact norm_eq_zero.mp (tendsto_nhds_unique hentry.norm hzero)

end
end Jac.Compare
end

section
/- 在单位元附近作三角分解，用唯一性证明两个三角因子均保持辛形式。 -/
namespace OMA.S_mo_227551.LU

open Matrix
open scoped Matrix.Norms.Elementwise NNReal

section General
variable {ι K : Type*} [Fintype ι] [DecidableEq ι]
variable [NontriviallyNormedField K] [IsUltrametricDist K]

def lower (key : ι → ℕ) (X : Matrix ι ι K) : Matrix ι ι K :=
  fun i j => if key j < key i then X i j else 0

def upper (key : ι → ℕ) (X : Matrix ι ι K) : Matrix ι ι K :=
  fun i j => if key j < key i then 0 else X i j

lemma split_add (key : ι → ℕ) (X : Matrix ι ι K) :
    lower key X + upper key X = X := by
  ext i j
  simp only [lower, upper, Matrix.add_apply]
  split <;> simp

lemma entry_le (X : Matrix ι ι K) (i j : ι) : ‖X i j‖ ≤ ‖X‖ :=
  (Matrix.norm_le_iff (norm_nonneg X)).mp le_rfl i j

lemma lower_norm (key : ι → ℕ) (X : Matrix ι ι K) : ‖lower key X‖ ≤ ‖X‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg X)).mpr
  intro i j
  simp only [lower]
  split
  · exact entry_le X i j
  · simpa using norm_nonneg X

lemma upper_norm (key : ι → ℕ) (X : Matrix ι ι K) : ‖upper key X‖ ≤ ‖X‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg X)).mpr
  intro i j
  simp only [upper]
  split
  · simpa using norm_nonneg X
  · exact entry_le X i j

lemma lower_sub (key : ι → ℕ) (X Y : Matrix ι ι K) :
    lower key (X - Y) = lower key X - lower key Y := by
  ext i j
  simp only [lower, Matrix.sub_apply]
  split <;> simp

lemma upper_sub (key : ι → ℕ) (X Y : Matrix ι ι K) :
    upper key (X - Y) = upper key X - upper key Y := by
  ext i j
  simp only [upper, Matrix.sub_apply]
  split <;> simp

lemma add_bound (X Y : Matrix ι ι K) : ‖X + Y‖ ≤ max ‖X‖ ‖Y‖ := by
  apply (Matrix.norm_le_iff (le_trans (norm_nonneg X) (le_max_left _ _))).mpr
  intro i j
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (entry_le X i j) (entry_le Y i j))

lemma sub_bound (X Y : Matrix ι ι K) : ‖X - Y‖ ≤ max ‖X‖ ‖Y‖ := by
  simpa [sub_eq_add_neg] using add_bound X (-Y)

lemma mul_bound (X Y : Matrix ι ι K) : ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := by
  apply (Matrix.norm_le_iff (mul_nonneg (norm_nonneg X) (norm_nonneg Y))).mpr
  intro i j
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg X) (norm_nonneg Y))
  intro k _
  rw [norm_mul]
  exact mul_le_mul (entry_le X i k) (entry_le Y k j) (norm_nonneg _) (norm_nonneg _)

def step (key : ι → ℕ) (E X : Matrix ι ι K) : Matrix ι ι K :=
  E - lower key X * upper key X

lemma step_bound (key : ι → ℕ) {E X : Matrix ι ι K} {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hE : ‖E‖ ≤ r) (hX : ‖X‖ ≤ r) :
    ‖step key E X‖ ≤ r := by
  apply (sub_bound _ _).trans
  apply max_le hE
  calc
    ‖lower key X * upper key X‖ ≤ ‖lower key X‖ * ‖upper key X‖ := mul_bound _ _
    _ ≤ r * r := mul_le_mul ((lower_norm _ _).trans hX) ((upper_norm _ _).trans hX)
      (norm_nonneg _) hr
    _ ≤ r := mul_le_of_le_one_right hr hr1

lemma step_dist (key : ι → ℕ) (E : Matrix ι ι K) {X Y : Matrix ι ι K} {r : ℝ}
    (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) :
    dist (step key E X) (step key E Y) ≤ r * dist X Y := by
  rw [dist_eq_norm, dist_eq_norm]
  have heq : step key E X - step key E Y =
      -((lower key (X-Y)) * upper key X + lower key Y * upper key (X-Y)) := by
    rw [lower_sub, upper_sub]
    unfold step
    noncomm_ring
  rw [heq, norm_neg]
  apply (add_bound _ _).trans
  apply max_le
  · calc
      _ ≤ ‖lower key (X-Y)‖ * ‖upper key X‖ := mul_bound _ _
      _ ≤ ‖X-Y‖ * r := mul_le_mul (lower_norm _ _) ((upper_norm _ _).trans hX)
        (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  · exact (mul_bound _ _).trans (mul_le_mul ((lower_norm _ _).trans hY)
      (upper_norm _ _) (norm_nonneg _) hr)

theorem matrix_gauss [CompleteSpace K] (key : ι → ℕ) (G : Matrix ι ι K)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hG : ‖G - 1‖ ≤ r) :
    ∃ A B : Matrix ι ι K, G = A * B ∧ ‖A - 1‖ ≤ r ∧ ‖B - 1‖ ≤ r ∧
      (∀ i j, key i ≤ key j → (A - 1) i j = 0) ∧
      (∀ i j, key j < key i → B i j = 0) := by
  let S := Metric.closedBall (0 : Matrix ι ι K) r
  have hScomplete : IsComplete S := by
    change IsComplete (Metric.closedBall (0 : ι → ι → K) r)
    exact Metric.isClosed_closedBall.isComplete
  have hmap : Set.MapsTo (step key (G-1)) S S := by
    intro X hX
    simpa [S] using step_bound key hr.le hr1.le hG (by simpa [S] using hX)
  have hc : ContractingWith (⟨r, hr.le⟩ : ℝ≥0) (hmap.restrict (step key (G-1)) S S) := by
    refine ⟨hr1, LipschitzWith.of_dist_le_mul ?_⟩
    intro X Y
    have hX : ‖(X : Matrix ι ι K)‖ ≤ r := by
      have hx : dist (X : Matrix ι ι K) 0 ≤ r := X.property
      rwa [dist_zero_right] at hx
    have hY : ‖(Y : Matrix ι ι K)‖ ≤ r := by
      have hy : dist (Y : Matrix ι ι K) 0 ≤ r := Y.property
      rwa [dist_zero_right] at hy
    change dist (step key (G-1) X.val) (step key (G-1) Y.val) ≤ r * dist X.val Y.val
    exact step_dist (ι := ι) (K := K) key (G-1) (r := r) hr.le hX hY
  obtain ⟨X, hX, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    hScomplete hmap hc
    (Metric.mem_closedBall_self hr.le) (edist_ne_top _ _)
  have hXr : ‖X‖ ≤ r := by simpa [S] using hX
  refine ⟨1 + lower key X, 1 + upper key X, ?_, ?_, ?_, ?_, ?_⟩
  · have he : G - 1 - lower key X * upper key X = X := hfix
    have hs := split_add key X
    have he' : G = X + lower key X * upper key X + 1 :=
      eq_add_of_sub_eq (eq_add_of_sub_eq he)
    calc
      G = 1 + X + lower key X * upper key X := by
        simpa only [add_assoc, add_comm, add_left_comm] using he'
      _ = 1 + (lower key X + upper key X) + lower key X * upper key X := by rw [hs]
      _ = (1 + lower key X) * (1 + upper key X) := by noncomm_ring
  · simpa using (lower_norm key X).trans hXr
  · simpa using (upper_norm key X).trans hXr
  · intro i j hij
    simp [lower, not_lt.mpr hij]
  · intro i j hij
    have hne : i ≠ j := by intro h; subst j; omega
    simp [upper, hij, Matrix.one_apply, hne]

lemma near_mul {A B : Matrix ι ι K} {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hA : ‖A-1‖ ≤ r) (hB : ‖B-1‖ ≤ r) : ‖A*B-1‖ ≤ r := by
  have he : A*B-1 = (A-1) + (B-1) + (A-1)*(B-1) := by noncomm_ring
  rw [he]
  apply (add_bound _ _).trans
  refine max_le ((add_bound _ _).trans (max_le hA hB)) ?_
  calc
    _ ≤ ‖A-1‖ * ‖B-1‖ := mul_bound _ _
    _ ≤ r*r := mul_le_mul hA hB (norm_nonneg _) hr
    _ ≤ r := mul_le_of_le_one_right hr hr1

lemma identity_unique (key : ι → ℕ) {A B : Matrix ι ι K} {r : ℝ}
    (hr1 : r < 1) (hB : ‖B-1‖ ≤ r) (hAB : A*B=1)
    (hA : ∀ i j, key i ≤ key j → (A-1) i j = 0)
    (hU : ∀ i j, key j < key i → B i j = 0) : A=1 ∧ B=1 := by
  have hl : lower key ((A-1)+(B-1)) = A-1 := by
    ext i j
    by_cases hij : key j < key i
    · have hne : i ≠ j := by intro h; subst j; omega
      simp [lower, hij, hU i j hij, Matrix.one_apply, hne]
    · simp [lower, hij, hA i j (by omega)]
  have he : (A-1)+(B-1) = -((A-1)*(B-1)) := by
    calc
      _ = (A*B-1) - (A-1)*(B-1) := by noncomm_ring
      _ = _ := by rw [hAB]; simp
  have hn : ‖A-1‖ ≤ ‖A-1‖ * r := by
    calc
      _ = ‖lower key ((A-1)+(B-1))‖ := congrArg norm hl.symm
      _ ≤ ‖(A-1)+(B-1)‖ := lower_norm _ _
      _ = ‖(A-1)*(B-1)‖ := by rw [he, norm_neg]
      _ ≤ ‖A-1‖ * ‖B-1‖ := mul_bound _ _
      _ ≤ ‖A-1‖ * r := mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  have hn0 : ‖A-1‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_not_gt
    intro ht
    exact (not_lt_of_ge hn) (mul_lt_of_lt_one_right ht hr1)
  have ha : A = 1 := sub_eq_zero.mp (norm_eq_zero.mp hn0)
  exact ⟨ha, by simpa [ha] using hAB⟩

lemma lower_mul (key : ι → ℕ) {A B : Matrix ι ι K}
    (hA : ∀ i j, key i ≤ key j → (A-1) i j = 0)
    (hB : ∀ i j, key i ≤ key j → (B-1) i j = 0) :
    ∀ i j, key i ≤ key j → (A*B-1) i j = 0 := by
  intro i j hij
  have he : A*B-1 = (A-1)+(B-1)+(A-1)*(B-1) := by noncomm_ring
  rw [he, Matrix.add_apply, Matrix.add_apply, hA i j hij, hB i j hij, zero_add,
    zero_add, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : key i ≤ key k
  · rw [hA i k hik, zero_mul]
  · rw [hB k j (by omega), mul_zero]

lemma upper_mul (key : ι → ℕ) {A B : Matrix ι ι K}
    (hA : ∀ i j, key j < key i → A i j = 0)
    (hB : ∀ i j, key j < key i → B i j = 0) :
    ∀ i j, key j < key i → (A*B) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : key k < key i
  · rw [hA i k hik, zero_mul]
  · rw [hB k j (by omega), mul_zero]

end General

def key {n : ℕ} : Fin n ⊕ Fin n → ℕ
  | .inl i => i.val
  | .inr i => 2*n-1-i.val

lemma key_swap {n : ℕ} (i : Fin n ⊕ Fin n) :
    key i + key (Sum.swap i) = 2*n-1 := by
  cases i with
  | inl i => simp only [key, Sum.swap_inl]; omega
  | inr i => simp only [key, Sum.swap_inr]; omega

section Symplectic
variable {n : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

def adj (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := -(Matrix.J (Fin n) K) * Aᵀ * (Matrix.J (Fin n) K)

lemma adj_apply_ll (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (i j : Fin n) :
    adj A (.inl i) (.inl j) = A (.inr j) (.inr i) := by
  simp [adj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.one_apply]

lemma adj_apply_lr (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (i j : Fin n) :
    adj A (.inl i) (.inr j) = -A (.inl j) (.inr i) := by
  simp [adj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.one_apply]

lemma adj_apply_rl (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (i j : Fin n) :
    adj A (.inr i) (.inl j) = -A (.inr j) (.inl i) := by
  simp [adj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.one_apply]

lemma adj_apply_rr (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (i j : Fin n) :
    adj A (.inr i) (.inr j) = A (.inl j) (.inl i) := by
  simp [adj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.one_apply]

lemma adj_one : adj (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = 1 := by
  simp [adj, Matrix.neg_mul, Matrix.J_squared]

lemma adj_sub (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : adj (A-B) = adj A - adj B := by
  unfold adj
  rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma adj_mul (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : adj (A*B) = adj B * adj A := by
  unfold adj
  rw [Matrix.transpose_mul]
  have hj : (Matrix.J (Fin n) K) * -(Matrix.J (Fin n) K) = 1 := by rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
  calc
    -(Matrix.J (Fin n) K) * (Bᵀ * Aᵀ) * (Matrix.J (Fin n) K) = (-(Matrix.J (Fin n) K) * Bᵀ) * ((Matrix.J (Fin n) K) * -(Matrix.J (Fin n) K)) * Aᵀ * (Matrix.J (Fin n) K) := by rw [hj]; simp [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma adj_norm (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : ‖adj A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  cases i <;> cases j <;>
    simp only [adj_apply_ll, adj_apply_lr, adj_apply_rl, adj_apply_rr, norm_neg] <;>
    exact entry_le A _ _

lemma adj_near {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} {r : ℝ} (hA : ‖A-1‖ ≤ r) :
    ‖adj A-1‖ ≤ r := by
  rw [← adj_one, ← adj_sub]
  exact (adj_norm _).trans hA

lemma adj_entry_zero {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} {i j : (Fin n ⊕ Fin n)}
    (h : A (Sum.swap j) (Sum.swap i) = 0) : adj A i j = 0 := by
  cases i <;> cases j <;>
    simp only [adj_apply_ll, adj_apply_lr, adj_apply_rl, adj_apply_rr] <;>
    simpa using h

lemma adj_lower {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K}
    (hA : ∀ i j, key i ≤ key j → (A-1) i j = 0) :
    ∀ i j, key i ≤ key j → (adj A-1) i j = 0 := by
  intro i j hij
  rw [← adj_one, ← adj_sub]
  apply adj_entry_zero
  apply hA
  have hi := key_swap i
  have hj := key_swap j
  omega

lemma adj_upper {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K}
    (hA : ∀ i j, key j < key i → A i j = 0) :
    ∀ i j, key j < key i → adj A i j = 0 := by
  intro i j hij
  apply adj_entry_zero
  apply hA
  have hi := key_swap i
  have hj := key_swap j
  omega

lemma mem_of_adj_mul {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hA : adj A * A = 1) :
    A ∈ Matrix.symplecticGroup (Fin n) K := by
  apply SymplecticGroup.mem_iff'.mpr
  have hj : (Matrix.J (Fin n) K) * -(Matrix.J (Fin n) K) = 1 := by rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
  calc
    Aᵀ * (Matrix.J (Fin n) K) * A = (Matrix.J (Fin n) K) * (adj A * A) := by
      unfold adj
      simp only [← Matrix.mul_assoc, hj, Matrix.one_mul]
    _ = (Matrix.J (Fin n) K) := by rw [hA, Matrix.mul_one]

theorem symplectic_gauss [ProperSpace K] (g : Matrix.symplecticGroup (Fin n) K)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (_h2 : ‖(2 : K)‖ = 1)
    (hg : ∀ i j, ‖g.1 i j - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i j‖ ≤ r) :
    ∃ a b : Matrix.symplecticGroup (Fin n) K,
      g = a*b ∧
      (∀ i j, ‖a.1 i j - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i j‖ ≤ r) ∧
      (∀ i j, ‖b.1 i j - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i j‖ ≤ r) ∧
      (∀ i j, key i < key j → a.1 i j = 0) ∧
      (∀ i j, key j < key i → b.1 i j = 0) := by
  have hgn : ‖g.1-1‖ ≤ r := (Matrix.norm_le_iff hr.le).mpr hg
  obtain ⟨A, B, hAB, hA, hB, hL, hU⟩ := matrix_gauss key g.1 hr hr1 hgn
  have hgadj : g.1 * adj g.1 = 1 := by
    change (g * g⁻¹).1 = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    simp
  rw [hAB, adj_mul] at hgadj
  have hcycle : (adj A * A) * (B * adj B) = 1 := by
    have hfirst : A * ((B * adj B) * adj A) = 1 := by
      simpa only [Matrix.mul_assoc] using hgadj
    have hsecond := _root_.mul_eq_one_comm.mp hfirst
    apply _root_.mul_eq_one_comm.mp
    simpa only [Matrix.mul_assoc] using hsecond
  have hBn : ‖B * adj B - 1‖ ≤ r := near_mul hr.le hr1.le hB (adj_near hB)
  obtain ⟨hAA, hBB⟩ := identity_unique key hr1 hBn hcycle
    (lower_mul key (adj_lower hL) hL) (upper_mul key hU (adj_upper hU))
  let a : Matrix.symplecticGroup (Fin n) K := ⟨A, mem_of_adj_mul hAA⟩
  let b : Matrix.symplecticGroup (Fin n) K :=
    ⟨B, mem_of_adj_mul (_root_.mul_eq_one_comm.mp hBB)⟩
  refine ⟨a, b, Subtype.ext hAB, (Matrix.norm_le_iff hr.le).mp hA,
    (Matrix.norm_le_iff hr.le).mp hB, ?_, hU⟩
  intro i j hij
  have hne : i ≠ j := by intro h; subst j; omega
  have h := hL i j hij.le
  simpa [Matrix.sub_apply, Matrix.one_apply, hne, a] using h

end Symplectic
end OMA.S_mo_227551.LU
end

section
/- 先用连续函数演算和支撑投影把交错恒等式转移到非零投影。
若压缩代数不交换，则用两个正交子空间间的非零算子把恒等式次数降低一阶。 -/
namespace OMA.S_mo_227551.PI

open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

noncomputable def rangeSupport (a : H →L[ℂ] H) : H →L[ℂ] H :=
  a.range.topologicalClosure.starProjection

lemma rangeSupport_isStarProjection (a : H →L[ℂ] H) :
    IsStarProjection (rangeSupport a) :=
  isStarProjection_starProjection

lemma rangeSupport_mul (a : H →L[ℂ] H) : rangeSupport a * a = a := by
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr
    (a.range.le_topologicalClosure ⟨x, rfl⟩)

lemma mul_rangeSupport_eq_zero_iff (a b : H →L[ℂ] H) :
    b * rangeSupport a = 0 ↔ b * a = 0 := by
  constructor
  · intro h
    calc
      b * a = b * (rangeSupport a * a) := by rw [rangeSupport_mul]
      _ = (b * rangeSupport a) * a := (mul_assoc _ _ _).symm
      _ = 0 := by rw [h, zero_mul]
  · intro h
    have hk : a.range.topologicalClosure ≤ b.ker := by
      apply Submodule.topologicalClosure_minimal _ _ b.isClosed_ker
      rintro _ ⟨x, rfl⟩
      change b (a x) = 0
      exact DFunLike.congr_fun h x
    ext x
    exact hk (a.range.topologicalClosure.starProjection_apply_mem x)

lemma rangeSupport_ne_zero {a : H →L[ℂ] H} (ha : a ≠ 0) :
    rangeSupport a ≠ 0 := by
  intro he
  apply ha
  have := rangeSupport_mul a
  simpa only [he, zero_mul] using this.symm

lemma rangeSupport_mem (M : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (ha : a ∈ M) : rangeSupport a ∈ M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff (rangeSupport_isStarProjection a) M).mpr
  intro y hy
  rw [rangeSupport, Submodule.range_starProjection]
  change ∀ x ∈ a.range.topologicalClosure, y x ∈ a.range.topologicalClosure
  have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hy) a ha
  have hclosed : IsClosed {x : H | y x ∈ a.range.topologicalClosure} :=
    a.range.isClosed_topologicalClosure.preimage y.continuous
  intro x hx
  apply closure_minimal (s := (a.range : Set H)) _ hclosed hx
  rintro _ ⟨z, rfl⟩
  apply a.range.le_topologicalClosure
  refine ⟨y z, ?_⟩
  exact DFunLike.congr_fun hcomm z

def SandwichPI (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) (m : ℕ) : Prop :=
  ∀ x : Fin m → (H →L[ℂ] H), (∀ i, x i ∈ M) →
    ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
      ((List.ofFn (fun i => a * x (σ i))).prod * a) = 0

private lemma sandwich_list (a c d : H →L[ℂ] H) (xs : List (H →L[ℂ] H)) :
    (xs.map (fun x => (c * a * d) * x)).prod * (c * a * d) =
      c * ((xs.map (fun x => a * (d * x * c))).prod * a) * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih]
    simp only [mul_assoc]

lemma SandwichPI.mul_left_right {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    {m : ℕ} (h : SandwichPI M a m) {c d : H →L[ℂ] H}
    (hc : c ∈ M) (hd : d ∈ M) : SandwichPI M (c * a * d) m := by
  intro x hx
  have hzero := h (fun i => d * x i * c) (fun i => mul_mem (mul_mem hd (hx i)) hc)
  have heq : ∀ σ : Equiv.Perm (Fin m),
      (List.ofFn (fun i => (c * a * d) * x (σ i))).prod * (c * a * d) =
        c * ((List.ofFn (fun i => a * (d * x (σ i) * c))).prod * a) * d := by
    intro σ
    simpa only [List.map_ofFn, Function.comp_def] using sandwich_list a c d (List.ofFn (fun i => x (σ i)))
  have hscaled := congrArg (fun t : H →L[ℂ] H => c * t * d) hzero
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    mul_zero, zero_mul] at hscaled
  simpa only [heq] using hscaled

lemma SandwichPI.mul_star_self {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    {m : ℕ} (h : SandwichPI M a m) (ha : a ∈ M) :
    SandwichPI M (a * star a) m := by
  simpa only [one_mul] using h.mul_left_right (one_mem M) (star_mem ha)

lemma cfc_mem (M : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (ha : a ∈ M) (f : ℝ → ℝ) : cfc f a ∈ M := by
  rw [← M.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro y hy
  have hcomm : Commute a y := (VonNeumannAlgebra.mem_commutant_iff.mp hy) a ha
  exact (hcomm.cfc_real f).eq.symm

lemma exists_projection_right_factor (M : VonNeumannAlgebra H)
    {b : H →L[ℂ] H} (hbM : b ∈ M) (hb : 0 ≤ b) (hb0 : b ≠ 0) :
    ∃ e d : H →L[ℂ] H, e ∈ M ∧ IsStarProjection e ∧ e ≠ 0 ∧ d ∈ M ∧ b * d = e := by
  letI : Nontrivial (H →L[ℂ] H) := ⟨⟨b, 0, hb0⟩⟩
  have hbsa : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb
  let ε : ℝ := ‖b‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr hb0)
  let f : ℝ → ℝ := fun t => max (t - ε) 0
  let g : ℝ → ℝ := fun t => (max t ε)⁻¹
  have hf : Continuous f := (continuous_id.sub continuous_const).max continuous_const
  have hg : Continuous g := (continuous_id.max continuous_const).inv₀
    (fun t => ne_of_gt (lt_of_lt_of_le hε (le_max_right t ε)))
  let c := cfc f b
  let d := cfc g b
  have hc0 : c ≠ 0 := by
    intro hc
    have hbound := norm_apply_le_norm_cfc f b
      (CStarAlgebra.norm_mem_spectrum_of_nonneg hb) hf.continuousOn hbsa
    change ‖f ‖b‖‖ ≤ ‖c‖ at hbound
    rw [hc, norm_zero] at hbound
    have hfpos : 0 < f ‖b‖ := lt_of_lt_of_le (by dsimp [ε]; linarith [norm_pos_iff.mpr hb0])
      (le_max_left _ _)
    exact (not_lt_of_ge hbound) (norm_pos_iff.mpr (ne_of_gt hfpos))
  have hbdc : b * d * c = c := by
    change b * cfc g b * cfc f b = cfc f b
    nth_rw 1 [← cfc_id' ℝ b hbsa]
    rw [← cfc_mul (fun t : ℝ => t) g b continuous_id.continuousOn hg.continuousOn,
      ← cfc_mul (fun t : ℝ => t * g t) f b (continuous_id.mul hg).continuousOn hf.continuousOn]
    apply cfc_congr
    intro t ht
    dsimp [f, g]
    by_cases htε : t ≤ ε
    · rw [max_eq_right (sub_nonpos.mpr htε), mul_zero]
    · have hεt : ε ≤ t := le_of_lt (lt_of_not_ge htε)
      rw [max_eq_left hεt, mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le hε hεt)), one_mul]
  let e := rangeSupport c
  have heq : b * d * e = e := by
    have hzero : (b * d - 1) * c = 0 := by rw [sub_mul, hbdc, one_mul, sub_self]
    have hezero := (mul_rangeSupport_eq_zero_iff c (b * d - 1)).mpr hzero
    change (b * d - 1) * e = 0 at hezero
    simpa only [sub_mul, one_mul, sub_eq_zero] using hezero
  refine ⟨e, d * e, rangeSupport_mem M (cfc_mem M hbM f),
    rangeSupport_isStarProjection c, rangeSupport_ne_zero hc0,
    mul_mem (cfc_mem M hbM g) (rangeSupport_mem M (cfc_mem M hbM f)), ?_⟩
  simpa only [mul_assoc] using heq

lemma SandwichPI.exists_projection {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    {m : ℕ} (h : SandwichPI M a m) (haM : a ∈ M) (ha0 : a ≠ 0) :
    ∃ e : H →L[ℂ] H, e ∈ M ∧ IsStarProjection e ∧ e ≠ 0 ∧
      SandwichPI M e m ∧ ∀ p : H →L[ℂ] H, p * e ≠ 0 → p * a ≠ 0 := by
  obtain ⟨e, d, heM, he, he0, hdM, hde⟩ := exists_projection_right_factor M
    (mul_mem haM (star_mem haM)) (mul_star_self_nonneg a)
    ((CStarRing.mul_star_self_ne_zero_iff a).mpr ha0)
  refine ⟨e, heM, he, he0, ?_, ?_⟩
  · have hpi := (h.mul_star_self haM).mul_left_right (one_mem M) hdM
    simpa only [one_mul, hde] using hpi
  · intro p hpe hpa
    apply hpe
    rw [← hde, ← mul_assoc, ← mul_assoc, hpa, zero_mul, zero_mul]

noncomputable abbrev initialSupport (a : H →L[ℂ] H) : H →L[ℂ] H :=
  rangeSupport (star a)

lemma initialSupport_mul_eq_zero_iff (a b : H →L[ℂ] H) :
    initialSupport a * b = 0 ↔ a * b = 0 := by
  have h := mul_rangeSupport_eq_zero_iff (star a) (star b)
  have he := (rangeSupport_isStarProjection (star a)).isSelfAdjoint.star_eq
  constructor
  · intro hzero
    have hh : star b * rangeSupport (star a) = 0 := by
      simpa only [initialSupport, star_mul, he, star_zero] using congrArg star hzero
    have hz := congrArg star (h.mp hh)
    simpa only [star_mul, star_star, star_zero] using hz
  · intro hzero
    have hh : star b * star a = 0 := by
      simpa only [star_mul, star_zero] using congrArg star hzero
    have hz := congrArg star (h.mpr hh)
    simpa only [initialSupport, star_mul, star_star, he, star_zero] using hz

private lemma alternating_first {R : Type*} [Ring R] {m : ℕ}
    (q y : R) (z : Fin m → R) (hqy : q * y = 0)
    (hqz : ∀ i, q * z i = z i) :
    (1 - q) * (∑ σ : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign σ : ℤ) •
      (List.ofFn (fun i => (Fin.cons y z : Fin (m + 1) → R) (σ i))).prod) * q =
    y * (∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℤ) •
      (List.ofFn (fun i => z (τ i))).prod) * q := by
  classical
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have hterm (j : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
      (Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (j, τ)) : ℤ) •
        ((1 - q) * (List.ofFn (fun i => (Fin.cons y z : Fin (m + 1) → R)
          (Equiv.Perm.decomposeFin.symm (j, τ) i))).prod * q) =
      if j = 0 then (Equiv.Perm.sign τ : ℤ) •
        (y * (List.ofFn (fun i => z (τ i))).prod * q) else 0 := by
    induction j using Fin.cases with
    | zero =>
      simp only [List.ofFn_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
        Fin.cons_zero, Fin.cons_succ, List.prod_cons,
        Equiv.Perm.decomposeFin.symm_sign, ite_true, one_mul]
      rw [← mul_assoc (1 - q) y, sub_mul, one_mul, hqy, sub_zero]
    | succ j =>
      simp only [List.ofFn_succ, List.prod_cons, Equiv.Perm.decomposeFin_symm_apply_zero,
        Fin.cons_succ, Fin.succ_ne_zero, ite_false]
      rw [← mul_assoc (1 - q) (z j), sub_mul, one_mul, hqz, sub_self,
        zero_mul, zero_mul, smul_zero]
  simp_rw [hterm]
  simp

private lemma prod_left_absorb {R : Type*} [Monoid R] (e q : R)
    (heq : e * q = q) (xs : List R) :
    e * ((xs.map (fun x => q * x)).prod * q) =
      (xs.map (fun x => q * x)).prod * q := by
  cases xs with
  | nil => simpa using heq
  | cons x xs => simp only [List.map_cons, List.prod_cons, ← mul_assoc, heq]

private lemma prod_insert_right {R : Type*} [Monoid R] (e q : R)
    (heq : e * q = q) (xs : List R) :
    (xs.map (fun x => q * x * e)).prod * q =
      (xs.map (fun x => q * x)).prod * q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [mul_assoc] at ih
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [ih, prod_left_absorb e q heq]

/- 一个非零的正交连接算子给出交错恒等式的一阶下降。 -/
set_option maxHeartbeats 800000 in
lemma SandwichPI.descend {M : VonNeumannAlgebra H} {e q y : H →L[ℂ] H}
    {m : ℕ} (h : SandwichPI M e (m + 1)) (hqM : q ∈ M) (hyM : y ∈ M)
    (heM : e ∈ M) (heq : e * q = q) (hey : e * y = y)
    (hqq : q * q = q) (hqy : q * y = 0)
    (hcancel : ∀ t : H →L[ℂ] H, y * t = 0 → q * t = 0) :
    SandwichPI M q m := by
  classical
  intro x hx
  let z : Fin m → (H →L[ℂ] H) := fun i => q * x i * e
  let v : Fin (m + 1) → (H →L[ℂ] H) := Fin.cons y z
  have hvM : ∀ i, v i ∈ M := by
    intro i
    induction i using Fin.cases with
    | zero => exact hyM
    | succ i => exact mul_mem (mul_mem hqM (hx i)) heM
  have hev : ∀ i, e * v i = v i := by
    intro i
    induction i using Fin.cases with
    | zero => exact hey
    | succ i => change e * (q * x i * e) = q * x i * e
                simp only [← mul_assoc, heq]
  have hz := h v hvM
  simp only [hev] at hz
  have hbase : (∑ σ : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign σ : ℤ) •
      (List.ofFn (fun i => v (σ i))).prod) * e = 0 := by
    simpa only [Finset.sum_mul, smul_mul_assoc] using hz
  let A : H →L[ℂ] H := ∑ σ : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign σ : ℤ) •
    (List.ofFn (fun i => v (σ i))).prod
  let B : H →L[ℂ] H := ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
    (List.ofFn (fun i => z (σ i))).prod
  change A * e = 0 at hbase
  have hqz : ∀ i, q * z i = z i := by
    intro i
    dsimp [z]
    simp only [← mul_assoc, hqq]
  have hfirst : (1 - q) * A * q = y * B * q :=
    alternating_first q y z hqy hqz
  have hzero : y * B * q = 0 := by
    calc
      y * B * q = (1 - q) * A * q := hfirst.symm
      _ = (1 - q) * (A * (e * q)) := by rw [heq, mul_assoc]
      _ = (1 - q) * (A * e) * q := by simp only [mul_assoc]
      _ = 0 := by rw [hbase, mul_zero, zero_mul]
  have hprod (σ : Equiv.Perm (Fin m)) :
      (List.ofFn (fun i => z (σ i))).prod * q =
        (List.ofFn (fun i => q * x (σ i))).prod * q := by
    simpa only [List.map_ofFn, Function.comp_def] using
      prod_insert_right e q heq (List.ofFn (fun i => x (σ i)))
  rw [mul_assoc] at hzero
  have hsum : B * q =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
        ((List.ofFn (fun i => q * x (σ i))).prod * q) := by
    dsimp only [B]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [smul_mul_assoc, hprod]
  rw [hsum] at hzero
  have hresult := hcancel _ hzero
  have hleft (σ : Equiv.Perm (Fin m)) :
      q * ((List.ofFn (fun i => q * x (σ i))).prod * q) =
        (List.ofFn (fun i => q * x (σ i))).prod * q := by
    simpa only [List.map_ofFn, Function.comp_def] using
      prod_left_absorb q q hqq (List.ofFn (fun i => x (σ i)))
  have hsumleft :
      q * (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
        ((List.ofFn (fun i => q * x (σ i))).prod * q)) =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
        ((List.ofFn (fun i => q * x (σ i))).prod * q) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_smul_comm, hleft]
  rwa [hsumleft] at hresult

private lemma real_smul_mem (M : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (ha : a ∈ M) (t : ℝ) : t • a ∈ M := by
  change t • a ∈ M.toStarSubalgebra
  simpa only [algebraMap_smul] using
    M.toStarSubalgebra.smul_mem ha (algebraMap ℝ ℂ t)

private lemma posPart_mul_eq_zero {b t : H →L[ℂ] H} (hb : IsSelfAdjoint b)
    (hbt : b * t = 0) : b⁺ * t = 0 := by
  have hc : IsSelfAdjoint b⁺ := IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg b)
  have hparts : b⁺ * t = b⁻ * t := by
    apply sub_eq_zero.mp
    rw [← sub_mul, CFC.posPart_sub_negPart b hb, hbt]
  apply (CStarRing.star_mul_self_eq_zero_iff (b⁺ * t)).mp
  rw [star_mul, hc.star_eq, mul_assoc, hparts]
  rw [← mul_assoc b⁺ b⁻, CFC.posPart_mul_negPart, zero_mul, mul_zero]

/- 用正部的支撑投影，将自伴算子减去一个两点谱算子后使范数减半。 -/
set_option maxHeartbeats 800000 in
lemma spectral_half_approx (M : VonNeumannAlgebra H) {q b : H →L[ℂ] H}
    (hqM : q ∈ M) (hq : IsStarProjection q) (hbM : b ∈ M)
    (hb : IsSelfAdjoint b) (hqb : q * b = b) :
    ∃ e : H →L[ℂ] H, e ∈ M ∧ IsStarProjection e ∧ q * e = e ∧
      IsSelfAdjoint (b - ‖b‖ • e + (‖b‖ / 2 : ℝ) • q) ∧
      q * (b - ‖b‖ • e + (‖b‖ / 2 : ℝ) • q) =
        b - ‖b‖ • e + (‖b‖ / 2 : ℝ) • q ∧
      ‖b - ‖b‖ • e + (‖b‖ / 2 : ℝ) • q‖ ≤ ‖b‖ / 2 := by
  let c : H →L[ℂ] H := b⁺
  let e := rangeSupport c
  have hc : IsSelfAdjoint c := IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg b)
  have hccfc : c = cfc (fun t : ℝ => max t 0) b := by
    change cfcₙ (fun t : ℝ => max t 0) b = cfc (fun t : ℝ => max t 0) b
    exact cfcₙ_eq_cfc (by fun_prop) (by simp)
  have hcM : c ∈ M := by rw [hccfc]; exact cfc_mem M hbM _
  have he : IsStarProjection e := rangeSupport_isStarProjection c
  have heM := rangeSupport_mem M hcM
  have hee : e * e = e := he.isIdempotentElem.eq
  have hqq : q * q = q := hq.isIdempotentElem.eq
  have hbq : b * q = b := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq, hb.star_eq] using congrArg star hqb
  have hcq : c * q = c := by
    have hh := posPart_mul_eq_zero hb (t := 1 - q) (by rw [mul_sub, mul_one, hbq, sub_self])
    change c * (1 - q) = 0 at hh
    exact (sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hh)).symm
  have hqc : q * c = c := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq, hc.star_eq] using congrArg star hcq
  have hqe : q * e = e := by
    have hh : (1 - q) * c = 0 := by rw [sub_mul, one_mul, hqc, sub_self]
    have hh' := (mul_rangeSupport_eq_zero_iff c (1 - q)).mpr hh
    change (1 - q) * e = 0 at hh'
    exact (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hh')).symm
  have heq : e * q = e := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq, he.isSelfAdjoint.star_eq]
      using congrArg star hqe
  have hec : e * c = c := rangeSupport_mul c
  have hde : b⁻ * e = 0 :=
    (mul_rangeSupport_eq_zero_iff c b⁻).mpr (CFC.negPart_mul_posPart b)
  have hed : e * b⁻ = 0 := by
    have hd : IsSelfAdjoint b⁻ := IsSelfAdjoint.of_nonneg (CFC.negPart_nonneg b)
    simpa only [star_mul, he.isSelfAdjoint.star_eq, hd.star_eq, star_zero]
      using congrArg star hde
  have heb : e * b = c := by
    nth_rw 1 [← CFC.posPart_sub_negPart b hb]
    change e * (c - b⁻) = c
    rw [mul_sub, hec, hed, sub_zero]
  have hbe : b * e = c := by
    simpa only [star_mul, he.isSelfAdjoint.star_eq, hb.star_eq, hc.star_eq]
      using congrArg star heb
  let N : ℝ := ‖b‖
  let r : H →L[ℂ] H := b - N • e + (N / 2) • q
  have hr : IsSelfAdjoint r :=
    (hb.sub ((IsSelfAdjoint.all N).smul he.isSelfAdjoint)).add
      ((IsSelfAdjoint.all (N / 2)).smul hq.isSelfAdjoint)
  have hqr : q * r = r := by
    dsimp [r]
    simp only [mul_add, mul_sub, mul_smul_comm, hqb, hqe, hqq]
  have hrsq : r * r = (b * b - N • (c + c - b)) + (N / 2) ^ 2 • q := by
    dsimp [r]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_smul, heb, hbe, hqb, hbq, heq, hqe, hee, hqq]
    module
  have hnonpos : b * b - N • (c + c - b) ≤ 0 := by
    nontriviality (H →L[ℂ] H)
    have hh : cfc (fun t : ℝ => t * t - N * (max t 0 + max t 0 - t)) b ≤ 0 := by
      apply cfc_nonpos
      intro t ht
      have htN : |t| ≤ N := by simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ht
      rcases le_total 0 t with ht0 | ht0
      · rw [max_eq_left ht0]
        have htN' := (abs_le.mp htN).2
        nlinarith [mul_nonneg ht0 (sub_nonneg.mpr htN')]
      · rw [max_eq_right ht0]
        have htN' := (abs_le.mp htN).1
        nlinarith [mul_nonneg (neg_nonneg.mpr ht0) (show 0 ≤ N + t by linarith)]
    rw [cfc_sub (fun t : ℝ => t * t) (fun t : ℝ => N * (max t 0 + max t 0 - t)) b
      (by fun_prop) (by fun_prop)] at hh
    rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) b (by fun_prop) (by fun_prop),
      cfc_const_mul N (fun t : ℝ => max t 0 + max t 0 - t) b (by fun_prop)] at hh
    rw [cfc_sub (fun t : ℝ => max t 0 + max t 0) (fun t : ℝ => t) b
      (by fun_prop) (by fun_prop),
      cfc_add b (fun t : ℝ => max t 0) (fun t : ℝ => max t 0) (by fun_prop) (by fun_prop)] at hh
    simpa only [cfc_id' ℝ b hb, ← hccfc] using hh
  have hrupper : r * r ≤ algebraMap ℝ (H →L[ℂ] H) ((N / 2) ^ 2) := by
    rw [hrsq]
    calc
      (b * b - N • (c + c - b)) + (N / 2) ^ 2 • q ≤ (N / 2) ^ 2 • q :=
        add_le_of_nonpos_left hnonpos
      _ ≤ (N / 2) ^ 2 • (1 : H →L[ℂ] H) :=
        smul_le_smul_of_nonneg_left hq.le_one (sq_nonneg _)
      _ = algebraMap ℝ (H →L[ℂ] H) ((N / 2) ^ 2) := by simp [Algebra.smul_def]
  have hrnorm := (CStarAlgebra.norm_le_iff_le_algebraMap (r * r) (sq_nonneg (N / 2))
    hr.mul_self_nonneg).mpr hrupper
  rw [hr.norm_mul_self] at hrnorm
  refine ⟨e, heM, he, hqe, hr, hqr, ?_⟩
  change ‖r‖ ≤ N / 2
  have hN : 0 ≤ N := norm_nonneg b
  nlinarith [norm_nonneg r]

private lemma commute_selfAdjoint_of_commute_projections
    (M : VonNeumannAlgebra H) {q b x : H →L[ℂ] H}
    (hqM : q ∈ M) (hq : IsStarProjection q) (hbM : b ∈ M) (hb : IsSelfAdjoint b)
    (hqb : q * b = b) (hqx : q * x = x) (hxq : x * q = x)
    (hpcomm : ∀ p ∈ M, IsStarProjection p → q * p = p → Commute p x) :
    Commute b x := by
  have hiter : ∀ n : ℕ, ∃ r : H →L[ℂ] H,
      r ∈ M ∧ IsSelfAdjoint r ∧ q * r = r ∧
        r * x - x * r = b * x - x * b ∧ ‖r‖ ≤ ‖b‖ * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨b, hbM, hb, hqb, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨r, hrM, hr, hqr, hcomm, hnorm⟩ := ih
      obtain ⟨e, heM, he, hqe, hr', hqr', hnorm'⟩ := spectral_half_approx M hqM hq hrM hr hqr
      refine ⟨r - ‖r‖ • e + (‖r‖ / 2 : ℝ) • q,
        add_mem (sub_mem hrM (real_smul_mem M heM _)) (real_smul_mem M hqM _),
        hr', hqr', ?_, ?_⟩
      · have hecomm := (hpcomm e heM he hqe).eq
        simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
          hecomm, hqx, hxq]
        convert hcomm using 1 <;> module
      · calc
          _ ≤ ‖r‖ / 2 := hnorm'
          _ ≤ (‖b‖ * (1 / 2 : ℝ) ^ n) / 2 := div_le_div_of_nonneg_right hnorm (by norm_num)
          _ = ‖b‖ * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hbound : ∀ n : ℕ, ‖b * x - x * b‖ ≤ (2 * ‖b‖ * ‖x‖) * (1 / 2 : ℝ) ^ n := by
    intro n
    obtain ⟨r, _, _, _, hcomm, hnorm⟩ := hiter n
    rw [← hcomm]
    calc
      ‖r * x - x * r‖ ≤ ‖r * x‖ + ‖x * r‖ := norm_sub_le _ _
      _ ≤ ‖r‖ * ‖x‖ + ‖x‖ * ‖r‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (2 * ‖b‖ * ‖x‖) * (1 / 2 : ℝ) ^ n := by
        nlinarith [mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)]
  have ht : Filter.Tendsto (fun n : ℕ => (2 * ‖b‖ * ‖x‖) * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using Filter.Tendsto.const_mul (2 * ‖b‖ * ‖x‖)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hz : b * x - x * b = 0 := norm_eq_zero.mp
    (le_antisymm (ge_of_tendsto ht (Filter.Eventually.of_forall hbound)) (norm_nonneg _))
  exact sub_eq_zero.mp hz

private lemma abelian_of_no_square_zero (M : VonNeumannAlgebra H) {q : H →L[ℂ] H}
    (hqM : q ∈ M) (hq : IsStarProjection q)
    (hnil : ∀ y ∈ M, q * y = y → y * q = y → y * y = 0 → y = 0) :
    IsAbelianProjection M q := by
  have hqq : q * q = q := hq.isIdempotentElem.eq
  have hpcomm : ∀ p ∈ M, IsStarProjection p → q * p = p →
      ∀ x ∈ M, q * x = x → x * q = x → Commute p x := by
    intro p hpM hp hqp x hxM hqx hxq
    have hpq : p * q = p := by
      simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
        using congrArg star hqp
    have hpp : p * p = p := hp.isIdempotentElem.eq
    have hleft : (q - p) * x * p = 0 := by
      apply hnil _ (mul_mem (mul_mem (sub_mem hqM hpM) hxM) hpM)
      · simp only [mul_sub, ← mul_assoc, hqq, hqp]
      · simp only [mul_assoc, hpq]
      · calc
          ((q - p) * x * p) * ((q - p) * x * p) =
              (q - p) * x * (p * q - p * p) * x * p := by noncomm_ring
          _ = 0 := by rw [hpq, hpp, sub_self, mul_zero, zero_mul, zero_mul]
    have hright : p * x * (q - p) = 0 := by
      apply hnil _ (mul_mem (mul_mem hpM hxM) (sub_mem hqM hpM))
      · simp only [← mul_assoc, hqp]
      · simp only [mul_sub, sub_mul, mul_assoc, hqq, hpq]
      · calc
          (p * x * (q - p)) * (p * x * (q - p)) =
              p * x * (q * p - p * p) * x * (q - p) := by noncomm_ring
          _ = 0 := by rw [hqp, hpp, sub_self, mul_zero, zero_mul, zero_mul]
    have hl : x * p = p * x * p := by
      simpa only [sub_mul, hqx, sub_eq_zero] using hleft
    have hr : p * x = p * x * p := by
      simpa only [mul_sub, mul_assoc, hxq, sub_eq_zero] using hright
    exact hr.trans hl.symm
  refine ⟨hqM, hq, ?_⟩
  intro a ha b hb
  let u := q * a * q
  let x := q * b * q
  have huM : u ∈ M := mul_mem (mul_mem hqM ha) hqM
  have hxM : x ∈ M := mul_mem (mul_mem hqM hb) hqM
  have hqu : q * u = u := by dsimp [u]; simp only [← mul_assoc, hqq]
  have huq : u * q = u := by dsimp [u]; simp only [mul_assoc, hqq]
  have hqx : q * x = x := by dsimp [x]; simp only [← mul_assoc, hqq]
  have hxq : x * q = x := by dsimp [x]; simp only [mul_assoc, hqq]
  have hqsu : q * star u = star u := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq] using congrArg star huq
  have hreM : (realPart u : H →L[ℂ] H) ∈ M := by
    rw [realPart_apply_coe]
    exact real_smul_mem M (add_mem huM (star_mem huM)) _
  have himM : (imaginaryPart u : H →L[ℂ] H) ∈ M := by
    rw [imaginaryPart_apply_coe]
    exact M.toStarSubalgebra.smul_mem (real_smul_mem M (sub_mem huM (star_mem huM)) _) _
  have hqre : q * (realPart u : H →L[ℂ] H) = (realPart u : H →L[ℂ] H) := by
    simp only [realPart_apply_coe, mul_smul_comm, mul_add, hqu, hqsu]
  have hqim : q * (imaginaryPart u : H →L[ℂ] H) = (imaginaryPart u : H →L[ℂ] H) := by
    simp only [imaginaryPart_apply_coe, mul_smul_comm, mul_sub, hqu, hqsu]
  have hre := commute_selfAdjoint_of_commute_projections M hqM hq hreM (realPart u).property
    hqre hqx hxq (fun p hp hps hqp => hpcomm p hp hps hqp x hxM hqx hxq)
  have him := commute_selfAdjoint_of_commute_projections M hqM hq himM (imaginaryPart u).property
    hqim hqx hxq (fun p hp hps hqp => hpcomm p hp hps hqp x hxM hqx hxq)
  have hh := hre.add_left (him.smul_left Complex.I)
  simpa only [realPart_add_I_smul_imaginaryPart] using hh

lemma projection_pi_exists_abelian (M : VonNeumannAlgebra H) (m : ℕ) :
    ∀ q : H →L[ℂ] H, q ∈ M → IsStarProjection q → q ≠ 0 → SandwichPI M q m →
      ∃ p : H →L[ℂ] H, IsAbelianProjection M p ∧ p ≠ 0 ∧ p * q = p := by
  classical
  induction m with
  | zero =>
    intro q hqM hq hq0 hpi
    have hz := hpi (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    have hqzero : q = 0 := by simpa using hz
    exact (hq0 hqzero).elim
  | succ m ih =>
    intro q hqM hq hq0 hpi
    by_cases hab : IsAbelianProjection M q
    · exact ⟨q, hab, hq0, hq.isIdempotentElem.eq⟩
    have hnil : ¬ ∀ y ∈ M, q * y = y → y * q = y → y * y = 0 → y = 0 := by
      intro hnil
      exact hab (abelian_of_no_square_zero M hqM hq hnil)
    push_neg at hnil
    obtain ⟨y, hyM, hqy, hyq, hyy, hy0⟩ := hnil
    let r := initialSupport y
    have hrM : r ∈ M := rangeSupport_mem M (star_mem hyM)
    have hr : IsStarProjection r := rangeSupport_isStarProjection (star y)
    have hr0 : r ≠ 0 := rangeSupport_ne_zero (star_ne_zero.mpr hy0)
    have hqsy : q * star y = star y := by
      simpa only [star_mul, hq.isSelfAdjoint.star_eq] using congrArg star hyq
    have hqr : q * r = r := by
      have hh : (1 - q) * star y = 0 := by rw [sub_mul, one_mul, hqsy, sub_self]
      have hh' := (mul_rangeSupport_eq_zero_iff (star y) (1 - q)).mpr hh
      change (1 - q) * r = 0 at hh'
      exact (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hh')).symm
    have hrq : r * q = r := by
      simpa only [star_mul, hq.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq]
        using congrArg star hqr
    have hry : r * y = 0 := (initialSupport_mul_eq_zero_iff y y).mpr hyy
    have hrpi : SandwichPI M r m := hpi.descend hrM hyM hqM hqr hqy
      hr.isIdempotentElem.eq hry (fun t ht => (initialSupport_mul_eq_zero_iff y t).mpr ht)
    obtain ⟨p, hp, hp0, hpr⟩ := ih r hrM hr hr0 hrpi
    refine ⟨p, hp, hp0, ?_⟩
    calc
      p * q = (p * r) * q := by rw [hpr]
      _ = p * (r * q) := mul_assoc _ _ _
      _ = p := by rw [hrq, hpr]

theorem exists_abelianProjection_of_sandwich_pi (M : VonNeumannAlgebra H)
    {a : H →L[ℂ] H} (haM : a ∈ M) (ha0 : a ≠ 0)
    (hpi : ∃ n : ℕ, ∀ x : Fin (n + 1) → (H →L[ℂ] H), (∀ i, x i ∈ M) →
      ∑ σ : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign σ : ℤ) •
        ((List.ofFn (fun i => a * x (σ i))).prod * a) = 0) :
    ∃ p : H →L[ℂ] H, IsAbelianProjection M p ∧ p ≠ 0 ∧ p * a ≠ 0 := by
  obtain ⟨n, hn⟩ := hpi
  have h : SandwichPI M a (n + 1) := hn
  obtain ⟨e, heM, he, he0, hepi, hdetect⟩ := h.exists_projection haM ha0
  obtain ⟨p, hp, hp0, hpe⟩ := projection_pi_exists_abelian M (n + 1) e heM he he0 hepi
  exact ⟨p, hp, hp0, hdetect p (by rwa [hpe])⟩

end OMA.S_mo_227551.PI
end

section
/- 非紧中心在左正则表示中没有非零不动向量，并且局部域的赋值给出所需的离散范数。 -/
open OMA.S_mo_227551 MeasureTheory
open scoped ENNReal

namespace Jac.Local

theorem no_fixed_of_coordinate {G A : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [NoncompactSpace A] [LocallyCompactSpace A] [SigmaCompactSpace A]
    [TopologicalSpace.PseudoMetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure G} [μ.IsMulLeftInvariant] (q : G → A) (hq : Measurable q)
    (c : A → G) (hc : ∀ t x, q (c t * x) = t + q x) (f : Lp ℂ 2 μ)
    (hf : ∀ t, leftRegularOp μ (c t)⁻¹ f = f) : f = 0 := by
  let w : G → ℝ≥0∞ := fun x => ‖‖f x‖ ^ 2‖ₑ
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have : IsFiniteMeasure (μ.withDensity w) :=
    isFiniteMeasure_withDensity hi.hasFiniteIntegral.ne
  let ν := (μ.withDensity w).map q
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have : ν.IsAddLeftInvariant := by
    constructor
    intro t
    have he : (fun x => f (c t * x)) =ᵐ[μ] f := by
      have h := hf t
      change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (c t)⁻¹⁻¹) f = f at h
      rw [inv_inv] at h
      exact (Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ (c t))).symm.trans
        (by rw [h])
    ext s hs
    have ht : Measurable (t + ·) := measurable_const_add t
    unfold ν
    rw [Measure.map_apply ht hs, Measure.map_apply hq (ht hs), Measure.map_apply hq hs,
      withDensity_apply _ (hq (ht hs)), withDensity_apply _ (hq hs),
      ← lintegral_indicator (hq (ht hs)), ← lintegral_indicator (hq hs),
      ← lintegral_mul_left_eq_self (μ := μ) ((q ⁻¹' s).indicator w) (c t)]
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    by_cases hsx : t + q x ∈ s
    · rw [Set.indicator_of_mem (show x ∈ q ⁻¹' (t + ·) ⁻¹' s from hsx),
        Set.indicator_of_mem (show c t * x ∈ q ⁻¹' s by rwa [Set.mem_preimage, hc])]
      simp only [w, hx]
    · rw [Set.indicator_of_notMem (show x ∉ q ⁻¹' (t + ·) ⁻¹' s from hsx),
        Set.indicator_of_notMem (show c t * x ∉ q ⁻¹' s by rwa [Set.mem_preimage, hc])]
  have hz : ν = 0 := by
    by_contra h
    have : NeZero ν := ⟨h⟩
    exact (measure_ne_top ν Set.univ) (measure_univ_of_isAddLeftInvariant ν)
  have hw : μ.withDensity w = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Set.preimage_univ (f := q),
      ← Measure.map_apply hq MeasurableSet.univ]
    exact congrArg (fun m : Measure A => m Set.univ) hz
  have hw' : w =ᵐ[μ] 0 := (withDensity_eq_zero_iff hi.aestronglyMeasurable.enorm).mp hw
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
  filter_upwards [hw'] with x hx
  simpa [w] using hx

variable {n : ℕ} {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

open ValuativeRel in
theorem no_fixed_central {μ : Measure (JacobiGroup n K)} [μ.IsMulLeftInvariant]
    (f : Lp ℂ 2 μ) (hf : ∀ t : K, leftRegularOp μ (cen n t)⁻¹ f = f) : f = 0 := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  let := isUniformAddGroup_of_addCommGroup (G := K)
  let : (Valued.v (R := K)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  have : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  refine no_fixed_of_coordinate (fun x : JacobiGroup n K => x.left.center) ?_
    (cen n) ?_ f hf
  · have hl : Continuous (fun x : JacobiGroup n K => x.left) :=
      continuous_fst.comp (continuous_induced_dom (f := fun x : JacobiGroup n K =>
        (x.left, x.right)))
    have hz : Continuous (fun y : HeisenbergGroup n K => y.center) :=
      continuous_snd.comp (continuous_induced_dom (f := fun y : HeisenbergGroup n K =>
        (y.vec, y.center)))
    exact (hz.comp hl).measurable
  · intro t x
    change t + x.left.center + (2 : K)⁻¹ * symplecticForm n K 0 _ = t + x.left.center
    simp [symplecticForm]

end Jac.Local

namespace Jac.Local
open OMA.S_mo_227551 MeasureTheory

lemma norm_two {K : Type} [NormedField K] (hchar : 2 < ringChar K) : ‖(2 : K)‖ = 1 := by
  let p := ringChar K
  have hp : p ≠ 0 := by dsimp [p]; omega
  letI : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp⟩
  have hx : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide) hchar ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hfin : IsOfFinOrder (2 : ZMod p) := (isUnit_iff_ne_zero.mpr hx).isOfFinOrder
  have hnorm := (φ.toMonoidHom.isOfFinOrder hfin).norm_eq_one
  change ‖φ (2 : ZMod p)‖ = 1 at hnorm
  simpa only [map_ofNat] using hnorm

section Valued
open ValuativeRel
open scoped Valued
variable (K : Type) [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K] [(Valued.v (R := K)).RankOne]

lemma exists_discrete : ∃ q : K, discrete q := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ValueGroupWithZero K)ˣ)
  obtain ⟨q, hq⟩ := valuation_surjective (g : ValueGroupWithZero K)
  have hq0 : q ≠ 0 := by
    intro h
    exact g.ne_zero (hq.symm.trans (by simp [h]))
  have hpowers : ∀ t : K, t ≠ 0 → ∃ i : ℤ, ‖t‖ = ‖q‖ ^ i := by
    intro t ht
    obtain ⟨i, hi⟩ := hg (Units.mk0 (valuation K t) (by simpa using ht))
    have hv : valuation K (q ^ i) = valuation K t := by
      simpa [map_zpow₀, hq] using congrArg Units.val hi
    refine ⟨i, ?_⟩
    rw [← norm_zpow]
    apply le_antisymm
    · apply Valued.toNormedField.norm_le_iff.mpr
      exact hv.ge
    · apply Valued.toNormedField.norm_le_iff.mpr
      exact hv.le
  have hq1 : ‖q‖ ≠ 1 := by
    intro he
    obtain ⟨t, ht⟩ := NormedField.exists_one_lt_norm K
    obtain ⟨i, hi⟩ := hpowers t (norm_pos_iff.mp (zero_lt_one.trans ht))
    simp [he] at hi
    linarith
  rcases lt_or_gt_of_ne hq1 with hsmall | hlarge
  · refine ⟨q⁻¹, ?_, ?_⟩
    · rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hsmall
    · intro t ht
      obtain ⟨i, hi⟩ := hpowers t ht
      exact ⟨-i, by simpa using hi⟩
  · exact ⟨q, hlarge, hpowers⟩
end Valued

lemma heis_embedding {n : ℕ} {K : Type} [TopologicalSpace K] :
    Topology.IsEmbedding (fun x : HeisenbergGroup n K => (x.vec, x.center)) :=
  ⟨⟨rfl⟩, by intro ⟨v,z⟩ ⟨w,t⟩ h; cases h; rfl⟩

lemma jac_embedding {n : ℕ} {K : Type} [Field K] [TopologicalSpace K] :
    Topology.IsEmbedding (fun x : JacobiGroup n K => (x.left, x.right)) :=
  ⟨⟨rfl⟩, by intro ⟨v,z⟩ ⟨w,t⟩ h; cases h; rfl⟩

open ValuativeRel in
theorem reduce_main
    (generic : ∀ (n : ℕ), 0 < n → ∀ (K : Type) [NontriviallyNormedField K]
      [IsUltrametricDist K] [ProperSpace K] [LocallyCompactSpace (JacobiGroup n K)]
      [T2Space (JacobiGroup n K)] [SecondCountableTopology (JacobiGroup n K)],
      ‖(2 : K)‖ = 1 → ∀ q : K, discrete q →
      (∀ f : Lp ℂ 2 (Measure.haar : Measure (JacobiGroup n K)),
        (∀ t : K, leftRegularOp Measure.haar (cen n t)⁻¹ f = f) → f = 0) →
      IsTypeI (leftRegularVonNeumannAlgebra
        (Measure.haar : Measure (JacobiGroup n K)))) :
    type_of% @OMA.S_mo_227551.main := by
  intro n hn K _ _ _ _ hchar
  let := IsTopologicalAddGroup.rightUniformSpace K
  let := isUniformAddGroup_of_addCommGroup (G := K)
  let : (Valued.v (R := K)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  have : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have : IsUltrametricDist K := inferInstance
  have : T2Space (HeisenbergGroup n K) := heis_embedding.t2Space
  have : SecondCountableTopology (HeisenbergGroup n K) :=
    heis_embedding.secondCountableTopology
  have : SecondCountableTopology (Matrix (Id n) (Id n) K) :=
    inferInstanceAs (SecondCountableTopology (Id n → Id n → K))
  have : SecondCountableTopology (Matrix.symplecticGroup (Fin n) K) :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix (Id n) (Id n) K)
      (fun g : Matrix.symplecticGroup (Fin n) K => g.1)
  have : T2Space (JacobiGroup n K) := jac_embedding.t2Space
  have : SecondCountableTopology (JacobiGroup n K) := jac_embedding.secondCountableTopology
  obtain ⟨q, hq⟩ := exists_discrete K
  exact generic n hn K (norm_two hchar) q hq (fun f hf => no_fixed_central f hf)

end Jac.Local
end

section
open OMA.S_mo_227551 MeasureTheory
namespace JacobiReduction
section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {p z : H →L[ℂ] H}

/-- 将交换投影限制到中心直和项。 -/
theorem abelian_cut (hp : IsAbelianProjection M p) (hz : z ∈ M) (hc : z ∈ M.commutant)
    (hs : IsStarProjection z) : IsAbelianProjection M (p * z) := by
  have h := VonNeumannAlgebra.mem_commutant_iff.mp hc
  refine ⟨mul_mem hp.1 hz, hp.2.1.mul hs (h p hp.1), ?_⟩
  intro a ha b hb
  have e (x : H →L[ℂ] H) (hx : x ∈ M) :
      p * z * x * (p * z) = p * (z * x * z) * p := by
    rw [mul_assoc p z x, mul_assoc p (z * x) (p * z), h p hp.1]
    simp only [mul_assoc]
  rw [e a ha, e b hb]
  exact hp.2.2 _ (mul_mem (mul_mem hz ha) hz) _ (mul_mem (mul_mem hz hb) hz)

end Projection
theorem regular_mem {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) :
    leftRegularOp μ g ∈ leftRegularVonNeumannAlgebra μ := by
  change leftRegularOp μ g ∈ (StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range (leftRegularOp μ)) :
      Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
  rw [StarSubalgebra.coe_centralizer_centralizer]
  exact Set.subset_centralizer_centralizer (Or.inl ⟨g, rfl⟩)

end JacobiReduction
end

section
/- 归一化中心作用，构造非零压缩，再把所得交换投影限制到最初给定的中心分量。 -/
noncomputable section
open OMA.S_mo_227551 OMA.S_mo_227551.Fixed JacobiCone MeasureTheory
open scoped Classical
namespace Jac.TopProof
variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma prepare (q : K) (hd : discrete q) (h2 : ‖(2 : K)‖ = 1)
    (U : (JacobiGroup n K) →* (H →L[ℂ] H)) (hU : ∀ g, star (U g) = U g⁻¹)
    (hC : ∀ x, Continuous (fun g => U g x))
    (p : (H →L[ℂ] H)) (hp : IsStarProjection p) (hp0 : p ≠ 0) (hc : ∀ g, U g * p = p * U g)
    (ho : ∀ u : K, ‖u‖ ≤ 1 → U (cen n u) * p = p)
    (hk : ∀ x, p x = x → (∀ u : K, ‖u‖ ≤ ‖q‖ → U (cen n u) x = x) → x = 0) :
    ∃ (C : Cut (JacobiGroup n K) H) (r : ℝ), 0 < r ∧ r < 1 ∧ C.U = U ∧ C.p = p ∧
      ∀ x, x ∈ C.L ↔ patch r x := by
  let W : Submodule ℂ H := LinearMap.ker (p - 1).toLinearMap
  have mem (x : H) : x ∈ W ↔ p x = x := by
    change p x - x = 0 ↔ _
    exact sub_eq_zero
  have hw : ∀ g, ∀ x ∈ W, U g x ∈ W := by
    intro g x hx
    rw [mem] at hx ⊢
    exact (DFunLike.congr_fun (hc g).symm x).trans (congrArg (U g) hx)
  have ho' : ∀ x ∈ W, ∀ t : K, ‖t‖ ≤ 1 → U (cen n t) x = x := by
    intro x hx t ht
    have he := DFunLike.congr_fun (ho t ht) x
    change U (cen n t) (p x) = p x at he
    rwa [(mem x).mp hx] at he
  let L (r : ℝ) := if h : 0 < r ∧ r < 1 then
    (patchGroup (n := n) h2 r h.1 h.2).toSubgroup else ⊥
  have hl (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (x : (JacobiGroup n K)) : x ∈ L r ↔ patch r x := by
    rw [show L r = (patchGroup (n := n) h2 r hr hr1).toSubgroup from dif_pos ⟨hr,hr1⟩]
    rfl
  obtain ⟨r,hr,hr1,hn⟩ := Nonzero.exists_fixed_mul_ne_zero U hU hC p hp hp0 hc ho L hl
    (by
      intro x hx hx0 a ha ha1 hax
      obtain ⟨y,hy,hy0,hyv⟩ := Vacuum.exists_lattice_fixed U q hd h2 W hw ho'
        (fun z hz => hk z ((mem _).1 hz)) x ((mem _).2 hx) hx0 a ha ha1 hax
      exact ⟨y,(mem _).1 hy,hy0,hyv⟩)
  have hs : (L r : Set (JacobiGroup n K)) = {x | patch r x} := Set.ext (hl r hr hr1)
  have hco : IsCompact (L r : Set (JacobiGroup n K)) := hs.symm ▸ Patch.patch_compact hr1.le
  have hop : IsOpen (L r : Set (JacobiGroup n K)) := hs.symm ▸ Patch.patch_open hr
  exact ⟨⟨U,hU,L r,hco,hop,p,hp,hc,hn⟩,r,hr,hr1,rfl,rfl,hl r hr hr1⟩

lemma space_mem (M : VonNeumannAlgebra H) (C : Cut (JacobiGroup n K) H)
    (hu : ∀ g, C.U g ∈ M) (hp : C.p ∈ M) (a : (H →L[ℂ] H)) (ha : a ∈ C.space) : a ∈ M := by
  have he : C.e ∈ M := mul_mem (fixed_mem C.U C.L M hu) hp
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact mul_mem (mul_mem he (hu g)) he
  | zero => exact zero_mem M
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | smul r _ _ hx => exact M.toStarSubalgebra.smul_mem hx r

lemma abstract_typeI (q : K) (hd : discrete q) (h2 : ‖(2 : K)‖ = 1)
    (M : VonNeumannAlgebra H) (U : (JacobiGroup n K) →* (H →L[ℂ] H)) (hU : ∀ g, star (U g) = U g⁻¹)
    (hM : ∀ g, U g ∈ M) (hC : ∀ x, Continuous (fun g => U g x))
    (hfix : ∀ x, (∀ t : K, U (cen n t) x = x) → x = 0)
    (hden : ∀ b ∈ M, ∀ (ι : Type) [Fintype ι] (v : ι → H),
      (fun i => b (v i)) ∈ closure ((fun c : (H →L[ℂ] H) => fun i => c (v i)) ''
        (↑(Submodule.span ℂ (Set.range U)) : Set (H →L[ℂ] H))))
    (hpoly : ∀ (C : Cut (JacobiGroup n K) H) (r : ℝ), 0 < r → r < 1 → (∀ x, x ∈ C.L ↔ patch r x) →
      (∀ x, C.p x = x → (∀ u : K, ‖u‖ ≤ ‖q‖ → C.U (cen n u) x = x) → x = 0) →
      ∃ a ∈ C.space, a ≠ 0 ∧ ∃ k : ℕ, ∀ x : Fin (k+1) → (H →L[ℂ] H),
        (∀ i, x i ∈ Submodule.span ℂ (Set.range C.U)) →
        ∑ σ : Equiv.Perm (Fin (k+1)), (Equiv.Perm.sign σ : ℤ) •
          ((List.ofFn (fun i => a * x (σ i))).prod * a) = 0)
    (hproj : ∀ a ∈ M, a ≠ 0 → (∃ k : ℕ, ∀ x : Fin (k+1) → (H →L[ℂ] H), (∀ i, x i ∈ M) →
        ∑ σ : Equiv.Perm (Fin (k+1)), (Equiv.Perm.sign σ : ℤ) •
          ((List.ofFn (fun i => a * x (σ i))).prod * a) = 0) →
      ∃ b, IsAbelianProjection M b ∧ b ≠ 0 ∧ b * a ≠ 0) : IsTypeI M := by
  intro z hz hzc hzp hz0
  obtain ⟨t,ht,p,hp,hpp,hp0,hpz,hpc,hpo,hpk⟩ :=
    Center.exists_central_shell U q hd M hU hM hC hfix z hz hzc hzp hz0
  let V := U.comp (scale n t ht).toMonoidHom
  have hv (g) : star (V g) = V g⁻¹ := by
    change star (U (scale n t ht g)) = U (scale n t ht g⁻¹)
    rw [map_inv (scale n t ht),hU]
  have hvC (x) : Continuous (fun g => V g x) := (hC x).comp (continuous_scale n t ht)
  have ho (u : K) (hu : ‖u‖ ≤ 1) : V (cen n u) * p = p := by
    change U (scale n t ht (cen n u)) * p = p
    rw [scale_cen]
    exact hpo u hu
  have hk (x) (hx : p x = x) (hy : ∀ u, ‖u‖ ≤ ‖q‖ → V (cen n u) x = x) : x = 0 := by
    apply hpk _ hx
    intro u hu
    rw [← scale_cen n t ht u]
    exact hy u hu
  obtain ⟨C,r,hr,hr1,he,hcp,hl⟩ := prepare q hd h2 V hv hvC p hpp hp0
    (fun g => hpc _) ho hk
  have heq : Set.range C.U = Set.range U := by
    rw [he]
    exact (scale n t ht).surjective.range_comp U
  have hm (g) : C.U g ∈ M := by rw [he]; exact hM _
  obtain ⟨a,ha,ha0,k,hPI⟩ := hpoly C r hr hr1 hl (by rw [hcp,he]; exact hk)
  have ham := space_mem M C hm (by rwa [hcp]) a ha
  rw [heq] at hPI
  have hext := SOTExtension.standard_identity_of_finite_vector_dense _ M hden a k hPI
  obtain ⟨b,hb,_,hba⟩ := hproj _ ham ha0 ⟨k,hext⟩
  have haz : a*z = a := by
    have hez : C.e * z = C.e := by rw [Cut.e,hcp,mul_assoc,hpz]
    calc
      a*z = a * C.e * z := by rw [(C.lr a ha).2]
      _ = a := by rw [mul_assoc,hez,(C.lr a ha).2]
  refine ⟨b*z,JacobiReduction.abelian_cut hb hz hzc hzp,?_,by rw [mul_assoc,hzp.isIdempotentElem.eq]⟩
  intro h
  apply hba
  calc
    b*a = b * (a*z) := by rw [haz]
    _ = 0 := by rw [VonNeumannAlgebra.mem_commutant_iff.mp hzc a ham,← mul_assoc,h,zero_mul]

end Jac.TopProof
end
end

section
noncomputable section
open OMA.S_mo_227551 JacobiCone MeasureTheory Filter Matrix
namespace Jac.TopProof

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]

lemma decompose (q : K) (hq : q ≠ 0) (hd : discrete q) (x : Sp n K) :
    ∃ k l : Sp n K, ∃ d : Fin n → ℕ, integral k ∧ integral l ∧ x = k * tor q hq d * l := by
  obtain ⟨k,l,t,hk,hl,h1,hmon,hx⟩ := Cartan.cartan x
  obtain ⟨d,a,ha,he⟩ := Weight.diagonal_cartan q hq hd t h1 hmon
  refine ⟨k*a,l,d,integral_mul hk ha,hl,?_⟩
  apply Subtype.ext
  change x.1 = k.1 * _ * l.1 at hx
  change x.1 = k.1 * a.1 * (tor q hq d).1 * l.1
  rw [hx,Cartan.pairedDiagonal,he,Matrix.mul_assoc k.1 a.1]

lemma decomposition_eventually (q : K) (hq : q ≠ 0) (hd : discrete q)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (g : Sp n K) (s : Set (Fin n)) (N : ℕ) :
    ∀ᶠ m in atTop, Far q hq r s N (g * tor q hq (Weight.ray s m)) := by
  refine ray_decomp q hq hd r hr hr1 (decompose q hq hd) ?_ g s N
  intro d D a k u w hk hu he
  exact Compare.weight_difference_bounded_and_limit_zero q hq hd.1 d D a k u w hk
    (fun m => integral_inv (hk m)) hu he Weight.wt_antitone

lemma upper_lower (h2 : ‖(2:K)‖ = 1) (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (g : Sp n K) (hg : near r g) :
    ∃ a b : Sp n K, g = a*b ∧ near r a ∧ near r b ∧
      (∀ i j, ord i < ord j → a.1 i j = 0) ∧
      (∀ i j, ord j < ord i → b.1 i j = 0) := by
  have he : (@LU.key n) = ord := by funext i; cases i <;> rfl
  rw [← he]
  exact LU.symplectic_gauss g hr hr1 h2 hg

theorem regular_typeI
    [LocallyCompactSpace (JacobiGroup n K)] [T2Space (JacobiGroup n K)]
    [SecondCountableTopology (JacobiGroup n K)] (h2 : ‖(2:K)‖ = 1) (q : K) (hd : discrete q)
    (hf : ∀ f : Lp ℂ 2 (Measure.haar : Measure (JacobiGroup n K)),
       (∀ t : K, leftRegularOp Measure.haar (cen n t)⁻¹ f = f) → f = 0) :
    IsTypeI (leftRegularVonNeumannAlgebra (Measure.haar : Measure (JacobiGroup n K))) := by
  let μ := (Measure.haar : Measure (JacobiGroup n K))
  let U : JacobiGroup n K →* (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    ⟨⟨leftRegularOp μ,leftRegularOp_one μ⟩,leftRegularOp_mul μ⟩
  have hfix (x) (hx : ∀ t, U (cen n t) x = x) : x = 0 :=
    hf x (fun t => by rw [← Center.cen_neg]; exact hx _)
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hd.1))
  refine abstract_typeI q hd h2 (leftRegularVonNeumannAlgebra μ) U
    (leftRegularOp_star μ) (JacobiReduction.regular_mem μ)
    (Smooth.continuous_leftRegularOp μ) hfix (strong_density μ) ?_ ?_
  · intro C r hr hr1 hL hkill
    exact Link.obtain_pi C q hq hd h2 r hr hr1 hL Center.cen_comm hkill
      (upper_lower h2 r hr hr1) (decomposition_eventually q hq hd r hr hr1)
  · intro a ha ha0 hpi
    exact PI.exists_abelianProjection_of_sandwich_pi _ ha ha0 hpi

end Jac.TopProof
end

theorem OMA.solution : type_of% @OMA.S_mo_227551.main := by
  apply Jac.Local.reduce_main
  intro n _ K _ _ _ _ _ _ h2 q hd hf
  exact Jac.TopProof.regular_typeI h2 q hd hf
end

