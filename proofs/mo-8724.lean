import OMAStatements.S_mo_8724
-- Earlier partial proof by: claude-opus-5-6, claude-opus-5-5-high
open OMA.S_mo_8724 CategoryTheory
open scoped Manifold ContDiff

namespace OMA.S_mo_8724

section Part4

noncomputable def chains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

def incl {X : Type} [TopologicalSpace X] (U : Set X) : TopCat.of U ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def SmallSimplices : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    ∀ n : ℕ,
      (∀ z : (chains.obj (TopCat.of X)).X n, (∀ m, (chains.obj (TopCat.of X)).d n m z = 0) →
        ∃ (a : (chains.obj (TopCat.of U)).X n) (b : (chains.obj (TopCat.of V)).X n)
          (w : (chains.obj (TopCat.of X)).X (n + 1)),
          z = (chains.map (incl U)).f n a + (chains.map (incl V)).f n b
            + (chains.obj (TopCat.of X)).d (n + 1) n w) ∧
      (∀ (a : (chains.obj (TopCat.of U)).X n) (b : (chains.obj (TopCat.of V)).X n)
          (w : (chains.obj (TopCat.of X)).X (n + 1)),
        (chains.map (incl U)).f n a + (chains.map (incl V)).f n b
            = (chains.obj (TopCat.of X)).d (n + 1) n w →
        ∃ (a' : (chains.obj (TopCat.of U)).X (n + 1)) (b' : (chains.obj (TopCat.of V)).X (n + 1)),
          (chains.map (incl U)).f n a + (chains.map (incl V)).f n b
            = (chains.obj (TopCat.of X)).d (n + 1) n
                ((chains.map (incl U)).f (n + 1) a' + (chains.map (incl V)).f (n + 1) b'))

namespace SmallChains

abbrev Dl (n : ℕ) := stdSimplex ℝ (Fin n)

noncomputable def aff {n m : ℕ} (v : Fin n → Dl m) : C(Dl n, Dl m) where
  toFun t := ⟨fun j => ∑ i, t.1 i * (v i).1 j,
    fun j => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((v i).2.1 j), by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (v _).2.2, mul_one, t.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

theorem aff_val {n m : ℕ} (v : Fin n → Dl m) (t : Dl n) (j : Fin m) :
    (aff v t).1 j = ∑ i, t.1 i * (v i).1 j := rfl

noncomputable def vx {n : ℕ} (i : Fin n) : Dl n := stdSimplex.vertex i

theorem vx_val {n : ℕ} (i j : Fin n) : (vx i).1 j = if j = i then 1 else 0 := by
  simp [vx, Pi.single_apply]

theorem aff_vx {n m : ℕ} (v : Fin n → Dl m) (i : Fin n) : aff v (vx i) = v i := by
  apply Subtype.ext
  funext j
  rw [aff_val]
  simp [vx_val]

theorem aff_id {n : ℕ} : aff (vx : Fin n → Dl n) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun t => Subtype.ext (funext fun j => ?_)
  rw [aff_val]
  simp [vx_val]

theorem aff_aff {n m l : ℕ} (v : Fin m → Dl l) (w : Fin n → Dl m) (t : Dl n) :
    aff v (aff w t) = aff (fun i => aff v (w i)) t := by
  refine Subtype.ext (funext fun j => ?_)
  simp only [aff_val, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem aff_comp {n m l : ℕ} (v : Fin m → Dl l) (w : Fin n → Dl m) :
    (aff v).comp (aff w) = aff (fun i => aff v (w i)) :=
  ContinuousMap.ext fun t => aff_aff v w t

noncomputable def bc {n m : ℕ} (v : Fin (n + 1) → Dl m) : Dl m := aff v stdSimplex.barycenter

abbrev L (n m : ℕ) := (Fin n → Dl m) →₀ ℤ

theorem ext_on {α M : Type*} [AddCommGroup M] (F G : (α →₀ ℤ) →ₗ[ℤ] M)
    (h : ∀ a, F (Finsupp.single a 1) = G (Finsupp.single a 1)) (c : α →₀ ℤ) : F c = G c := by
  have : F = G := Finsupp.lhom_ext' fun a => LinearMap.ext_ring (h a)
  rw [this]

noncomputable def dL {n m : ℕ} : L (n + 1) m →ₗ[ℤ] L n m :=
  Finsupp.linearCombination ℤ fun v =>
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (fun k => v (i.succAbove k)) 1

noncomputable def cn {n m : ℕ} (b : Dl m) : L n m →ₗ[ℤ] L (n + 1) m :=
  Finsupp.linearCombination ℤ fun v => Finsupp.single (Fin.cons b v : Fin (n + 1) → Dl m) 1

noncomputable def pL {n m l : ℕ} (w : Fin m → Dl l) : L n m →ₗ[ℤ] L n l :=
  Finsupp.linearCombination ℤ fun v => Finsupp.single (fun k => aff w (v k)) 1

theorem dL_single {n m : ℕ} (v : Fin (n + 1) → Dl m) : dL (Finsupp.single v 1) =
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (fun k => v (i.succAbove k)) 1 := by
  rw [dL, Finsupp.linearCombination_single, one_smul]

theorem cn_single {n m : ℕ} (b : Dl m) (v : Fin n → Dl m) : cn b (Finsupp.single v 1) =
    Finsupp.single (Fin.cons b v : Fin (n + 1) → Dl m) 1 := by
  rw [cn, Finsupp.linearCombination_single, one_smul]

theorem pL_single {n m l : ℕ} (w : Fin m → Dl l) (v : Fin n → Dl m) : pL w (Finsupp.single v 1) =
    Finsupp.single (fun k => aff w (v k)) 1 := by
  rw [pL, Finsupp.linearCombination_single, one_smul]

theorem dL_cn_zero {m : ℕ} (b : Dl m) (c : L 0 m) : dL (cn b c) = c := by
  refine ext_on (dL ∘ₗ cn b) LinearMap.id (fun v => ?_) c
  rw [LinearMap.comp_apply, cn_single, dL_single]
  simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, LinearMap.id_apply]
  congr 1

theorem dL_cn {n m : ℕ} (b : Dl m) (c : L (n + 1) m) : dL (cn b c) = c - cn b (dL c) := by
  refine ext_on (dL ∘ₗ cn b) (LinearMap.id - cn b ∘ₗ dL) (fun v => ?_) c
  rw [LinearMap.comp_apply, cn_single, dL_single, Fin.sum_univ_succ, LinearMap.sub_apply,
    LinearMap.comp_apply, dL_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp [Fin.zero_succAbove]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : (fun k => (Fin.cons b v : Fin (n + 2) → Dl m) (i.succ.succAbove k))
        = (Fin.cons b (fun k => v (i.succAbove k)) : Fin (n + 1) → Dl m) := by
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · simp
      · simp [Fin.succ_succAbove_succ]
    rw [h, map_smul, cn_single, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

theorem single_eq_cn {n m : ℕ} (v : Fin (n + 1) → Dl m) :
    Finsupp.single v (1 : ℤ) = cn (v 0) (Finsupp.single (fun k => v k.succ) 1) := by
  rw [cn_single]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem dL_dL {m : ℕ} : ∀ {n : ℕ} (c : L (n + 2) m), dL (dL c) = 0
  | 0, c => by
    refine ext_on (dL ∘ₗ dL) 0 (fun v => ?_) c
    rw [LinearMap.comp_apply, single_eq_cn, dL_cn, map_sub, dL_cn_zero, sub_self,
      LinearMap.zero_apply]
  | n + 1, c => by
    refine ext_on (dL ∘ₗ dL) 0 (fun v => ?_) c
    rw [LinearMap.comp_apply, single_eq_cn, dL_cn, map_sub, dL_cn, dL_dL, map_zero, sub_zero,
      sub_self, LinearMap.zero_apply]

noncomputable def sd (m : ℕ) : (n : ℕ) → L n m →ₗ[ℤ] L n m
  | 0 => LinearMap.id
  | n + 1 => Finsupp.linearCombination ℤ fun v => cn (bc v) (sd m n (dL (Finsupp.single v 1)))

noncomputable def th (m : ℕ) : (n : ℕ) → L n m →ₗ[ℤ] L (n + 1) m
  | 0 => 0
  | n + 1 => Finsupp.linearCombination ℤ fun v =>
      cn (bc v) (Finsupp.single v 1 - th m n (dL (Finsupp.single v 1)))

theorem sd_zero {m : ℕ} (c : L 0 m) : sd m 0 c = c := rfl

theorem th_zero {m : ℕ} (c : L 0 m) : th m 0 c = 0 := rfl

theorem sd_succ {n m : ℕ} (v : Fin (n + 1) → Dl m) : sd m (n + 1) (Finsupp.single v 1) =
    cn (bc v) (sd m n (dL (Finsupp.single v 1))) := by
  rw [sd, Finsupp.linearCombination_single, one_smul]

theorem th_succ {n m : ℕ} (v : Fin (n + 1) → Dl m) : th m (n + 1) (Finsupp.single v 1) =
    cn (bc v) (Finsupp.single v 1 - th m n (dL (Finsupp.single v 1))) := by
  rw [th, Finsupp.linearCombination_single, one_smul]

theorem dL_sd {m : ℕ} : ∀ {n : ℕ} (c : L (n + 1) m), dL (sd m (n + 1) c) = sd m n (dL c)
  | 0, c => by
    refine ext_on (dL ∘ₗ sd m 1) (sd m 0 ∘ₗ dL) (fun v => ?_) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, sd_succ, dL_cn_zero]
  | n + 1, c => by
    refine ext_on (dL ∘ₗ sd m (n + 2)) (sd m (n + 1) ∘ₗ dL) (fun v => ?_) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, sd_succ, dL_cn, dL_sd, dL_dL, map_zero,
      map_zero, sub_zero]

theorem dL_th {m : ℕ} : ∀ {n : ℕ} (c : L (n + 1) m),
    dL (th m (n + 1) c) = c - sd m (n + 1) c - th m n (dL c)
  | 0, c => by
    refine ext_on (dL ∘ₗ th m 1) (LinearMap.id - sd m 1 - th m 0 ∘ₗ dL) (fun v => ?_) c
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [th_succ, sd_succ, dL_cn, th_zero, sub_zero, sub_zero, sd_zero]
  | n + 1, c => by
    refine ext_on (dL ∘ₗ th m (n + 2)) (LinearMap.id - sd m (n + 2) - th m (n + 1) ∘ₗ dL)
      (fun v => ?_) c
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [th_succ, sd_succ, dL_cn, map_sub dL, dL_th, dL_dL, map_zero, sub_zero, sub_sub_cancel]
    abel

theorem pL_dL {n m l : ℕ} (w : Fin m → Dl l) (c : L (n + 1) m) : pL w (dL c) = dL (pL w c) := by
  refine ext_on (pL w ∘ₗ dL) (dL ∘ₗ pL w) (fun v => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pL_single, dL_single, dL_single, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, pL_single]

theorem pL_cn {n m l : ℕ} (w : Fin m → Dl l) (b : Dl m) (c : L n m) :
    pL w (cn b c) = cn (aff w b) (pL w c) := by
  refine ext_on (pL w ∘ₗ cn b) (cn (aff w b) ∘ₗ pL w) (fun v => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pL_single, cn_single, cn_single, pL_single]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem bc_aff {n m l : ℕ} (w : Fin m → Dl l) (v : Fin (n + 1) → Dl m) :
    bc (fun k => aff w (v k)) = aff w (bc v) := (aff_aff w v _).symm

theorem pL_sd {m l : ℕ} (w : Fin m → Dl l) : ∀ {n : ℕ} (c : L n m),
    pL w (sd m n c) = sd l n (pL w c)
  | 0, c => rfl
  | n + 1, c => by
    refine ext_on (pL w ∘ₗ sd m (n + 1)) (sd l (n + 1) ∘ₗ pL w) (fun v => ?_) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, sd_succ, pL_cn, pL_sd, pL_dL, pL_single,
      sd_succ, bc_aff]

theorem pL_th {m l : ℕ} (w : Fin m → Dl l) : ∀ {n : ℕ} (c : L n m),
    pL w (th m n c) = th l n (pL w c)
  | 0, c => by rw [th_zero, th_zero, map_zero]
  | n + 1, c => by
    refine ext_on (pL w ∘ₗ th m (n + 1)) (th l (n + 1) ∘ₗ pL w) (fun v => ?_) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, th_succ, pL_cn, map_sub, pL_th, pL_dL,
      pL_single, th_succ, bc_aff]

abbrev A (n : ℕ) (X : Type) [TopologicalSpace X] := C(Dl n, X) →₀ ℤ

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable def pA {n : ℕ} (f : C(X, Y)) : A n X →ₗ[ℤ] A n Y :=
  Finsupp.linearCombination ℤ fun s => Finsupp.single (f.comp s) 1

noncomputable def R {n m : ℕ} (s : C(Dl m, X)) : L n m →ₗ[ℤ] A n X :=
  Finsupp.linearCombination ℤ fun v => Finsupp.single (s.comp (aff v)) 1

noncomputable def dA {n : ℕ} : A (n + 1) X →ₗ[ℤ] A n X :=
  Finsupp.linearCombination ℤ fun s => ∑ i : Fin (n + 1),
    (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (s.comp (aff fun k => vx (i.succAbove k))) 1

noncomputable def SA {n : ℕ} : A n X →ₗ[ℤ] A n X :=
  Finsupp.linearCombination ℤ fun s => R s (sd n n (Finsupp.single vx 1))

noncomputable def TA {n : ℕ} : A n X →ₗ[ℤ] A (n + 1) X :=
  Finsupp.linearCombination ℤ fun s => R s (th n n (Finsupp.single vx 1))

theorem pA_single {n : ℕ} (f : C(X, Y)) (s : C(Dl n, X)) :
    pA f (Finsupp.single s 1) = Finsupp.single (f.comp s) 1 := by
  rw [pA, Finsupp.linearCombination_single, one_smul]

theorem R_single {n m : ℕ} (s : C(Dl m, X)) (v : Fin n → Dl m) :
    R s (Finsupp.single v 1) = Finsupp.single (s.comp (aff v)) 1 := by
  rw [R, Finsupp.linearCombination_single, one_smul]

theorem dA_single {n : ℕ} (s : C(Dl (n + 1), X)) :
    dA (Finsupp.single s 1) = ∑ i : Fin (n + 1),
    (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (s.comp (aff fun k => vx (i.succAbove k))) 1 := by
  rw [dA, Finsupp.linearCombination_single, one_smul]

theorem single_eq_R {n : ℕ} (s : C(Dl n, X)) :
    Finsupp.single s (1 : ℤ) = R s (Finsupp.single vx 1) := by
  rw [R_single, aff_id, ContinuousMap.comp_id]

theorem ext_A {n : ℕ} {M : Type*} [AddCommGroup M] (F G : A n X →ₗ[ℤ] M)
    (h : ∀ (s : C(Dl n, X)) (c : L n n), F (R s c) = G (R s c)) (x : A n X) : F x = G x :=
  ext_on F G (fun s => by rw [single_eq_R, h]) x

theorem pA_R {n m : ℕ} (f : C(X, Y)) (s : C(Dl m, X)) (c : L n m) :
    pA f (R s c) = R (f.comp s) c :=
  ext_on (pA f ∘ₗ R s) (R (f.comp s)) (fun v => by
    rw [LinearMap.comp_apply, R_single, pA_single, R_single, ContinuousMap.comp_assoc]) c

theorem R_pL {n m l : ℕ} (s : C(Dl l, X)) (w : Fin m → Dl l) (c : L n m) :
    R s (pL w c) = R (s.comp (aff w)) c :=
  ext_on (R s ∘ₗ pL w) (R (s.comp (aff w))) (fun v => by
    rw [LinearMap.comp_apply, R_single, pL_single, R_single, ContinuousMap.comp_assoc,
      aff_comp]) c

theorem pL_vx {n m : ℕ} (v : Fin n → Dl m) :
    pL v (Finsupp.single vx 1) = Finsupp.single v (1 : ℤ) := by
  rw [pL_single]
  simp only [aff_vx]

theorem dA_R {n m : ℕ} (s : C(Dl m, X)) (c : L (n + 1) m) : dA (R s c) = R s (dL c) :=
  ext_on (dA ∘ₗ R s) (R s ∘ₗ dL) (fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, R_single, dA_single, dL_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, R_single, ContinuousMap.comp_assoc, aff_comp]
    simp only [aff_vx]) c

theorem SA_R {n m : ℕ} (s : C(Dl m, X)) (c : L n m) : SA (R s c) = R s (sd m n c) :=
  ext_on (SA ∘ₗ R s) (R s ∘ₗ sd m n) (fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, R_single, SA,
      Finsupp.linearCombination_single, one_smul, ← R_pL, pL_sd, pL_vx]) c

theorem TA_R {n m : ℕ} (s : C(Dl m, X)) (c : L n m) : TA (R s c) = R s (th m n c) :=
  ext_on (TA ∘ₗ R s) (R s ∘ₗ th m n) (fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, R_single, TA,
      Finsupp.linearCombination_single, one_smul, ← R_pL, pL_th, pL_vx]) c

theorem dA_dA {n : ℕ} (x : A (n + 2) X) : dA (dA x) = 0 :=
  ext_A (dA ∘ₗ dA) 0 (fun s c => by
    rw [LinearMap.comp_apply, dA_R, dA_R, dL_dL, map_zero, LinearMap.zero_apply]) x

theorem dA_SA {n : ℕ} (x : A (n + 1) X) : dA (SA x) = SA (dA x) :=
  ext_A (dA ∘ₗ SA) (SA ∘ₗ dA) (fun s c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, dA_R, SA_R, SA_R, dA_R, dL_sd]) x

theorem dA_TA {n : ℕ} (x : A (n + 1) X) : dA (TA x) = x - SA x - TA (dA x) :=
  ext_A (dA ∘ₗ TA) (LinearMap.id - SA - TA ∘ₗ dA) (fun s c => by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [dA_R, SA_R, TA_R, TA_R, dA_R, dL_th, map_sub, map_sub]) x

theorem TA_zero (x : A 0 X) : TA x = 0 :=
  ext_A TA 0 (fun s c => by rw [TA_R, th_zero, map_zero, LinearMap.zero_apply]) x

theorem pA_SA {n : ℕ} (f : C(X, Y)) (x : A n X) : pA f (SA x) = SA (pA f x) :=
  ext_A (pA f ∘ₗ SA) (SA ∘ₗ pA f) (fun s c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, SA_R, pA_R, pA_R, SA_R]) x

theorem pA_TA {n : ℕ} (f : C(X, Y)) (x : A n X) : pA f (TA x) = TA (pA f x) :=
  ext_A (pA f ∘ₗ TA) (TA ∘ₗ pA f) (fun s c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TA_R, pA_R, pA_R, TA_R]) x

end

theorem map_supp {α M : Type*} [AddCommGroup M] (F : (α →₀ ℤ) →ₗ[ℤ] M) (N : Submodule ℤ M)
    (s : Set α) (h : ∀ a ∈ s, F (Finsupp.single a 1) ∈ N) (c : α →₀ ℤ)
    (hc : c ∈ Finsupp.supported ℤ ℤ s) : F c ∈ N := by
  rw [Finsupp.supported_eq_span_single] at hc
  have : Submodule.span ℤ ((fun i => Finsupp.single i (1 : ℤ)) '' s) ≤ N.comap F := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  exact this hc

theorem aff_mem {n m : ℕ} (v : Fin n → Dl m) (t : Dl n) (K : Set (Fin m → ℝ))
    (hK : Convex ℝ K) (h : ∀ i, (v i).1 ∈ K) : (aff v t).1 ∈ K := by
  have e : (aff v t).1 = ∑ i, t.1 i • (v i).1 := by
    funext j
    rw [aff_val, Finset.sum_apply]
    rfl
  rw [e]
  exact hK.sum_mem (fun i _ => t.2.1 i) t.2.2 (fun i _ => h i)

theorem dist_bc {n m : ℕ} (v : Fin (n + 1) → Dl m) (D : ℝ)
    (h : ∀ i j, dist (v i) (v j) ≤ D) (k : Fin (n + 1)) :
    dist (bc v).1 (v k).1 ≤ (n / (n + 1) : ℝ) * D := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have e : (bc v).1 - (v k).1 = ((n : ℝ) + 1)⁻¹ • ∑ i, ((v i).1 - (v k).1) := by
    funext j
    have : (bc v).1 j = ∑ i, ((n : ℝ) + 1)⁻¹ * (v i).1 j := by
      rw [bc, aff_val]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [stdSimplex.barycenter_apply, Fintype.card_fin]
      push_cast
      rfl
    rw [Pi.sub_apply, this, ← Finset.mul_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have b : ‖∑ i, ((v i).1 - (v k).1)‖ ≤ n * D := by
    rw [Fin.sum_univ_succAbove _ k, sub_self, zero_add]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ D fun i _ => ?_).trans ?_
    · rw [← dist_eq_norm]
      exact h _ _
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [dist_eq_norm, e, norm_smul, norm_inv, Real.norm_of_nonneg hn.le]
  calc ((n : ℝ) + 1)⁻¹ * ‖∑ i, ((v i).1 - (v k).1)‖ ≤ ((n : ℝ) + 1)⁻¹ * (n * D) := by gcongr
    _ = (n / (n + 1) : ℝ) * D := by ring

theorem ratio_mono (n : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    (n / (n + 1) : ℝ) * D ≤ (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) * D := by
  refine mul_le_mul_of_nonneg_right ?_ hD
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

theorem sd_mesh (m : ℕ) : ∀ (n : ℕ) (v : Fin n → Dl m) (D : ℝ), 0 ≤ D →
    (∀ i j, dist (v i) (v j) ≤ D) → sd m n (Finsupp.single v 1) ∈ Finsupp.supported ℤ ℤ
      {u : Fin n → Dl m | (∀ i j, dist (u i) (u j) ≤ (n / (n + 1) : ℝ) * D) ∧
        ∀ K : Set (Fin m → ℝ), Convex ℝ K → (∀ i, (v i).1 ∈ K) → ∀ i, (u i).1 ∈ K}
  | 0, v, D, h0, h => by
    rw [sd_zero]
    exact Finsupp.single_mem_supported ℤ 1 ⟨fun i => i.elim0, fun _ _ _ i => i.elim0⟩
  | n + 1, v, D, h0, h => by
    rw [sd_succ, dL_single, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    refine map_supp (cn (bc v)) _ _ ?_ _
      (sd_mesh m n (fun k => v (i.succAbove k)) D h0 fun _ _ => h _ _)
    rintro u ⟨h1, h2⟩
    rw [cn_single]
    refine Finsupp.single_mem_supported ℤ 1 ?_
    have hr := ratio_mono n D h0
    have hb : ∀ j, dist (bc v) (u j) ≤ (n / (n + 1) : ℝ) * D := fun j => by
      have := h2 (Metric.closedBall (bc v).1 ((n / (n + 1) : ℝ) * D)) (convex_closedBall _ _)
        (fun k => by
          rw [Metric.mem_closedBall, dist_comm]
          exact dist_bc v D h _) j
      rw [Metric.mem_closedBall, dist_comm] at this
      exact this
    constructor
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · rw [dist_self]
          positivity
        · rw [Fin.cons_zero, Fin.cons_succ]
          exact (hb j).trans hr
      · refine Fin.cases ?_ (fun j => ?_) j
        · rw [Fin.cons_zero, Fin.cons_succ, dist_comm]
          exact (hb i).trans hr
        · rw [Fin.cons_succ, Fin.cons_succ]
          exact (h1 i j).trans hr
    · intro K hK hv j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero]
        exact aff_mem v _ K hK hv
      · rw [Fin.cons_succ]
        exact h2 K hK (fun k => hv _) j

theorem sd_iter (m n : ℕ) (v : Fin n → Dl m) (D : ℝ) (h0 : 0 ≤ D)
    (h : ∀ i j, dist (v i) (v j) ≤ D) : ∀ k : ℕ, (sd m n)^[k] (Finsupp.single v 1) ∈
      Finsupp.supported ℤ ℤ
        {u : Fin n → Dl m | ∀ i j, dist (u i) (u j) ≤ (n / (n + 1) : ℝ) ^ k * D}
  | 0 => by
    refine Finsupp.single_mem_supported ℤ 1 ?_
    intro i j
    rw [pow_zero, one_mul]
    exact h i j
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    refine map_supp (sd m n) _ _ (fun u hu => ?_) _ (sd_iter m n v D h0 h k)
    refine Finsupp.supported_mono ?_ (sd_mesh m n u _ (by positivity) hu)
    rintro w ⟨hw, -⟩ i j
    rw [pow_succ']
    exact (hw i j).trans (le_of_eq (by ring))

section
variable {X : Type} [TopologicalSpace X]

def ic (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def Sm (U V : Set X) (n : ℕ) : Submodule ℤ (A n X) :=
  LinearMap.range (pA (ic U)) ⊔ LinearMap.range (pA (ic V))

theorem mem_Sm {U V : Set X} {n : ℕ} {x : A n X} :
    x ∈ Sm U V n ↔ ∃ a b, x = pA (ic U) a + pA (ic V) b := by
  constructor
  · intro h
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩ := Submodule.mem_sup.1 h
    exact ⟨a, b, h.symm⟩
  · rintro ⟨a, b, rfl⟩
    exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩

theorem SA_Sm {U V : Set X} {n : ℕ} {x : A n X} (h : x ∈ Sm U V n) : SA x ∈ Sm U V n := by
  obtain ⟨a, b, rfl⟩ := mem_Sm.1 h
  exact mem_Sm.2 ⟨SA a, SA b, by rw [map_add, pA_SA, pA_SA]⟩

theorem TA_Sm {U V : Set X} {n : ℕ} {x : A n X} (h : x ∈ Sm U V n) : TA x ∈ Sm U V (n + 1) := by
  obtain ⟨a, b, rfl⟩ := mem_Sm.1 h
  exact mem_Sm.2 ⟨TA a, TA b, by rw [map_add, pA_TA, pA_TA]⟩

theorem single_mem_Sm_left {U V : Set X} {n : ℕ} (s : C(Dl n, X)) (h : ∀ t, s t ∈ U) :
    Finsupp.single s (1 : ℤ) ∈ Sm U V n := by
  refine Submodule.mem_sup_left ⟨Finsupp.single ⟨fun t => ⟨s t, h t⟩,
    s.continuous.subtype_mk h⟩ 1, ?_⟩
  rw [pA_single]
  rfl

theorem single_mem_Sm_right {U V : Set X} {n : ℕ} (s : C(Dl n, X)) (h : ∀ t, s t ∈ V) :
    Finsupp.single s (1 : ℤ) ∈ Sm U V n := by
  refine Submodule.mem_sup_right ⟨Finsupp.single ⟨fun t => ⟨s t, h t⟩,
    s.continuous.subtype_mk h⟩ 1, ?_⟩
  rw [pA_single]
  rfl

theorem SA_iter_R {n m : ℕ} (s : C(Dl m, X)) (c : L n m) (k : ℕ) :
    SA^[k] (R s c) = R s ((sd m n)^[k] c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, SA_R, ih, Function.iterate_succ_apply]

theorem exists_iter_single {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} (s : C(Dl (n + 1), X)) :
    ∃ k : ℕ, SA^[k] (Finsupp.single s (1 : ℤ)) ∈ Sm U V (n + 1) := by
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set (Dl (n + 1))))
    (c := fun b : Bool => s ⁻¹' (if b then U else V)) isCompact_univ
    (fun b => by
      cases b
      · exact hV.preimage s.continuous
      · exact hU.preimage s.continuous)
    (fun x _ => by
      have : s x ∈ U ∪ V := hUV ▸ Set.mem_univ _
      rcases this with h | h
      · exact Set.mem_iUnion.2 ⟨true, h⟩
      · exact Set.mem_iUnion.2 ⟨false, h⟩)
  have hq : (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hq
  refine ⟨k, ?_⟩
  rw [single_eq_R, SA_iter_R]
  refine map_supp (R s) _ _ (fun u hu => ?_) _ (sd_iter (n + 1) (n + 1) vx 1 zero_le_one
    (fun i j => (Metric.dist_le_diam_of_mem (bounded_stdSimplex _) (vx i).2 (vx j).2).trans
      diam_stdSimplex_le) k)
  rw [R_single]
  have hball : ∀ t, aff u t ∈ Metric.ball (u 0) δ := fun t =>
    aff_mem u t (Metric.ball (u 0).1 δ) (convex_ball _ _) (fun i =>
      lt_of_le_of_lt ((hu i 0).trans (le_of_eq (mul_one _))) hk)
  obtain ⟨b, hb⟩ := H (u 0) (Set.mem_univ _)
  cases b
  · exact single_mem_Sm_right _ fun t => hb (hball t)
  · exact single_mem_Sm_left _ fun t => hb (hball t)

theorem iter_mono {U V : Set X} {n : ℕ} {x : A n X} {k : ℕ} (h : SA^[k] x ∈ Sm U V n) (l : ℕ) :
    SA^[l + k] x ∈ Sm U V n := by
  induction l with
  | zero => rwa [zero_add]
  | succ l ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply']
    exact SA_Sm ih

theorem exists_iter {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} (x : A (n + 1) X) : ∃ k : ℕ, SA^[k] x ∈ Sm U V (n + 1) := by
  have it : ∀ (k : ℕ) (x : A (n + 1) X), SA^[k] x = (SA ^ k : A (n + 1) X →ₗ[ℤ] A (n + 1) X) x :=
    fun k x => (Module.End.pow_apply _ _ _).symm
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨l + k, ?_⟩
    have h1 := iter_mono hk l
    have h2 := iter_mono hl k
    rw [add_comm k l] at h2
    rw [it] at h1 h2 ⊢
    rw [map_add]
    exact Submodule.add_mem _ h1 h2
  | single s a =>
    obtain ⟨k, hk⟩ := exists_iter_single hU hV hUV s
    refine ⟨k, ?_⟩
    have : Finsupp.single s a = a • Finsupp.single s (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [it] at hk ⊢
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ hk

theorem half_one {U V : Set X} {n : ℕ} (k : ℕ) : ∀ x : A (n + 1) X, (n = 0 ∨ dA x = 0) →
    SA^[k] x ∈ Sm U V (n + 1) → ∃ s ∈ Sm U V (n + 1), ∃ w, x = s + dA w := by
  induction k with
  | zero => exact fun x _ h => ⟨x, h, 0, by rw [map_zero, add_zero]⟩
  | succ k ih =>
    intro x hx h
    obtain ⟨s, hs, w, e⟩ := ih (SA x) (hx.imp id fun h => by rw [dA_SA, h, map_zero]) h
    have t : TA (dA x) = 0 := by
      rcases hx with rfl | h
      · exact TA_zero _
      · rw [h, map_zero]
    refine ⟨s, hs, w + TA x, ?_⟩
    rw [map_add, dA_TA, t, e]
    abel

theorem half_two {U V : Set X} {n : ℕ} (k : ℕ) : ∀ w : A (n + 2) X, dA w ∈ Sm U V (n + 1) →
    SA^[k] w ∈ Sm U V (n + 2) → ∃ s ∈ Sm U V (n + 2), dA s = dA w := by
  induction k with
  | zero => exact fun w _ h => ⟨w, h, rfl⟩
  | succ k ih =>
    intro w hw h
    obtain ⟨s, hs, e⟩ := ih (SA w) (by rw [dA_SA]; exact SA_Sm hw) h
    refine ⟨s + TA (dA w), Submodule.add_mem _ hs (TA_Sm hw), ?_⟩
    rw [map_add, e, dA_TA, dA_dA, map_zero, dA_SA]
    abel

end

section
open Simplicial Limits

theorem ext_mod {α M : Type*} [AddCommGroup M] [Module ℤ M] (F G : (α →₀ ℤ) →ₗ[ℤ] M)
    (h : ∀ a, F (Finsupp.single a 1) = G (Finsupp.single a 1)) (c : α →₀ ℤ) : F c = G c := by
  have : F = G := Finsupp.lhom_ext' fun a => LinearMap.ext_ring (h a)
  rw [this]

theorem lc_single {S α M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] (f : α → M)
    (a : α) : Finsupp.linearCombination S f (Finsupp.single a 1) = f a := by
  rw [Finsupp.linearCombination_single, one_smul]

theorem map_eq_aff {n m : ℕ} (f : Fin n → Fin m) (t : Dl n) :
    stdSimplex.map f t = aff (fun k => vx (f k)) t := by
  refine Subtype.ext (funext fun j => ?_)
  rw [aff_val]
  change FunOnFinite.linearMap ℝ ℝ f t.1 j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vx_val]
  simp only [eq_comm, mul_ite, mul_one, mul_zero]

variable (X : Type) [TopologicalSpace X]

noncomputable def sx (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ ≃ C(Dl (n + 1), X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)

theorem sx_face (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (i : Fin (n + 2)) :
    sx X n ((TopCat.toSSet.obj (TopCat.of X)).δ i x)
      = (sx X (n + 1) x).comp (aff fun k => vx (i.succAbove k)) := by
  refine ContinuousMap.ext fun t => ?_
  rw [ContinuousMap.comp_apply, ← map_eq_aff]
  rfl

theorem sx_map {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    sx Y n ((TopCat.toSSet.map (TopCat.ofHom f)).app _ x) = f.comp (sx X n x) := rfl

noncomputable def gn (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (chains.obj (TopCat.of X)).X n :=
  (SSet.ιChainComplex (TopCat.toSSet.obj (TopCat.of X)) (R := ModuleCat.of ℤ ℤ) x).hom (1 : ℤ)

noncomputable def Phi (n : ℕ) : A (n + 1) X →ₗ[ℤ] (chains.obj (TopCat.of X)).X n :=
  Finsupp.linearCombination ℤ fun s => gn X n ((sx X n).symm s)

theorem Phi_single (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    Phi X n (Finsupp.single (sx X n x) 1) = gn X n x :=
  (lc_single _ _).trans (congrArg (gn X n) (Equiv.symm_apply_apply _ _))

noncomputable def Psi (n : ℕ) :
    (chains.obj (TopCat.of X)).X n ⟶ ModuleCat.of ℤ (A (n + 1) X) :=
  (SSet.isColimitChainComplexXCofan (TopCat.toSSet.obj (TopCat.of X)) (ModuleCat.of ℤ ℤ) n).desc
    (Cofan.mk _ fun x => ModuleCat.ofHom
      (LinearMap.toSpanSingleton ℤ (A (n + 1) X) (Finsupp.single (sx X n x) 1)))

theorem Psi_gn (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (Psi X n).hom (gn X n x) = Finsupp.single (sx X n x) 1 := by
  have h := (SSet.isColimitChainComplexXCofan (TopCat.toSSet.obj (TopCat.of X))
    (ModuleCat.of ℤ ℤ) n).fac (Cofan.mk _ fun x => ModuleCat.ofHom
      (LinearMap.toSpanSingleton ℤ (A (n + 1) X) (Finsupp.single (sx X n x) 1))) ⟨x⟩
  have h' := congrArg (fun f => f.hom (1 : ℤ)) h
  refine h'.trans ?_
  change (1 : ℤ) • Finsupp.single (sx X n x) (1 : ℤ) = _
  rw [one_smul]

theorem Psi_Phi (n : ℕ) (x : A (n + 1) X) : (Psi X n).hom (Phi X n x) = x :=
  ext_on ((Psi X n).hom ∘ₗ Phi X n) LinearMap.id (fun s => by
    obtain ⟨y, rfl⟩ := (sx X n).surjective s
    rw [LinearMap.comp_apply, Phi_single, Psi_gn, LinearMap.id_apply]) x

theorem ext_ch (n : ℕ) {M : ModuleCat.{0} ℤ} (F G : (chains.obj (TopCat.of X)).X n ⟶ M)
    (h : ∀ x, F.hom (gn X n x) = G.hom (gn X n x)) : F = G := by
  refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of X))
    (R := ModuleCat.of ℤ ℤ) fun x => ?_
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  exact h x

theorem Phi_Psi (n : ℕ) (z : (chains.obj (TopCat.of X)).X n) :
    Phi X n ((Psi X n).hom z) = z := by
  have : Psi X n ≫ ModuleCat.ofHom (Phi X n) = 𝟙 _ := ext_ch X n _ _ fun x => by
    change Phi X n ((Psi X n).hom (gn X n x)) = gn X n x
    rw [Psi_gn, Phi_single]
  exact congrArg (fun f => f.hom z) this

theorem d_gn (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    ((chains.obj (TopCat.of X)).d (n + 1) n).hom (gn X (n + 1) x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        gn X n ((TopCat.toSSet.obj (TopCat.of X)).δ i x) := by
  have h := congrArg (fun f => f.hom (1 : ℤ))
    (SSet.ιChainComplex_d (TopCat.toSSet.obj (TopCat.of X)) (ModuleCat.of ℤ ℤ) x)
  refine h.trans ?_
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul]
  rfl

theorem d_Phi (n : ℕ) (x : A (n + 2) X) :
    ((chains.obj (TopCat.of X)).d (n + 1) n).hom (Phi X (n + 1) x) = Phi X n (dA x) :=
  ext_mod (((chains.obj (TopCat.of X)).d (n + 1) n).hom ∘ₗ Phi X (n + 1)) (Phi X n ∘ₗ dA)
    (fun s => by
      obtain ⟨y, rfl⟩ := (sx X (n + 1)).surjective s
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Phi_single, d_gn, dA_single, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sx_face]
      refine (congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z) (Phi_single X n _)).symm.trans ?_
      exact (map_zsmul (Phi X n) _ _).symm) x

theorem map_Phi {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) (x : A (n + 1) X) :
    ((chains.map (TopCat.ofHom f)).f n).hom (Phi X n x) = Phi Y n (pA f x) :=
  ext_mod (((chains.map (TopCat.ofHom f)).f n).hom ∘ₗ Phi X n) (Phi Y n ∘ₗ pA f)
    (fun s => by
      obtain ⟨y, rfl⟩ := (sx X n).surjective s
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Phi_single, pA_single, ← sx_map, Phi_single]
      have h := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of ℤ ℤ) y
      exact congrArg (fun g => g.hom (1 : ℤ)) h) x

end

end SmallChains

open SmallChains in
theorem smallSimplices : SmallSimplices := by
  intro X _ U V hU hV hUV n
  constructor
  · intro z hz
    obtain ⟨x, rfl⟩ : ∃ x, z = Phi X n x := ⟨_, (Phi_Psi X n z).symm⟩
    have hx : n = 0 ∨ dA x = 0 := by
      cases n with
      | zero => exact Or.inl rfl
      | succ n =>
        right
        have h : Phi X n (dA x) = 0 := (d_Phi X n x).symm.trans (hz n)
        rw [← Psi_Phi X n (dA x), h, map_zero]
    obtain ⟨k, hk⟩ := exists_iter hU hV hUV x
    obtain ⟨s, hs, w, e⟩ := half_one k x hx hk
    obtain ⟨a, b, rfl⟩ := mem_Sm.1 hs
    refine ⟨Phi U n a, Phi V n b, Phi X (n + 1) w, ?_⟩
    have h1 := map_Phi U (ic U) n a
    have h2 := map_Phi V (ic V) n b
    have h3 := d_Phi X n w
    rw [e, map_add, map_add, ← h1, ← h2, ← h3]
    rfl
  · intro a b w h
    obtain ⟨a, rfl⟩ : ∃ x, a = Phi U n x := ⟨_, (Phi_Psi U n a).symm⟩
    obtain ⟨b, rfl⟩ : ∃ x, b = Phi V n x := ⟨_, (Phi_Psi V n b).symm⟩
    obtain ⟨w, rfl⟩ : ∃ x, w = Phi X (n + 1) x := ⟨_, (Phi_Psi X (n + 1) w).symm⟩
    have h' : Phi X n (pA (ic U) a + pA (ic V) b) = Phi X n (dA w) := by
      rw [map_add, ← map_Phi U (ic U) n a, ← map_Phi V (ic V) n b, ← d_Phi X n w]
      exact h
    have hw : dA w = pA (ic U) a + pA (ic V) b := by
      rw [← Psi_Phi X n (dA w), ← h', Psi_Phi]
    obtain ⟨k, hk⟩ := exists_iter hU hV hUV w
    obtain ⟨s, hs, e⟩ := half_two k w (mem_Sm.2 ⟨a, b, hw⟩) hk
    obtain ⟨a', b', rfl⟩ := mem_Sm.1 hs
    refine ⟨Phi U (n + 1) a', Phi V (n + 1) b', h.trans ?_⟩
    have h1 := map_Phi U (ic U) (n + 1) a'
    have h2 := map_Phi V (ic V) (n + 1) b'
    have h3 : (chains.map (incl U)).f (n + 1) (Phi U (n + 1) a')
        + (chains.map (incl V)).f (n + 1) (Phi V (n + 1) b')
        = Phi X (n + 1) (pA (ic U) a' + pA (ic V) b') := by
      rw [map_add, ← h1, ← h2]
      rfl
    rw [h3]
    exact (d_Phi X n w).trans ((congrArg (Phi X n) e.symm).trans (d_Phi X n _).symm)
end Part4

def TopHomologyEmbeds (n : ℕ) : Prop :=
  ∀ X : ManifoldData n, CompactSpace X.Carrier → ConnectedSpace X.Carrier →
    ∃ φ : (integerHomology n).obj (TopCat.of X.Carrier) →ₗ[ℤ] ℤ, Function.Injective φ

section Part5
namespace TopH

open Topology
open scoped Simplicial

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Cn (X : Type) [TopologicalSpace X] (j : ℕ) : Type := (chains.obj (TopCat.of X)).X j

noncomputable def bd (X : Type) [TopologicalSpace X] (j : ℕ) : Cn X (j + 1) →ₗ[ℤ] Cn X j :=
  ((chains.obj (TopCat.of X)).d (j + 1) j).hom

noncomputable def bdp (X : Type) [TopologicalSpace X] (j : ℕ) : Cn X j →ₗ[ℤ] Cn X (j - 1) :=
  ((chains.obj (TopCat.of X)).d j (j - 1)).hom

noncomputable def push (f : C(X, Y)) (j : ℕ) : Cn X j →ₗ[ℤ] Cn Y j :=
  ((chains.map (TopCat.ofHom f)).f j).hom

theorem bdp_succ (j : ℕ) (z : Cn X (j + 1)) : bdp X (j + 1) z = bd X j z := rfl

theorem bdp_zero (z : Cn X 0) : bdp X 0 z = 0 := by
  have h : (chains.obj (TopCat.of X)).d 0 (0 - 1) = 0 :=
    (chains.obj (TopCat.of X)).shape 0 (0 - 1) (by simp)
  exact congrArg (fun g => g.hom z) h

theorem bdp_bd (j : ℕ) (z : Cn X (j + 1)) : bdp X j (bd X j z) = 0 :=
  congrArg (fun g => g.hom z) ((chains.obj (TopCat.of X)).d_comp_d (j + 1) j (j - 1))

theorem bd_bd (j : ℕ) (z : Cn X (j + 2)) : bd X j (bd X (j + 1) z) = 0 :=
  bdp_bd (j + 1) z

theorem push_bdp (f : C(X, Y)) (j : ℕ) (z : Cn X j) :
    push f (j - 1) (bdp X j z) = bdp Y j (push f j z) :=
  (congrArg (fun g => g.hom z) ((chains.map (TopCat.ofHom f)).comm j (j - 1))).symm

theorem push_bd (f : C(X, Y)) (j : ℕ) (z : Cn X (j + 1)) :
    push f j (bd X j z) = bd Y j (push f (j + 1) z) :=
  push_bdp f (j + 1) z

theorem push_id (j : ℕ) (z : Cn X j) : push (ContinuousMap.id X) j z = z := by
  have h : chains.map (TopCat.ofHom (ContinuousMap.id X)) = 𝟙 _ := chains.map_id _
  exact congrArg (fun q : (chains.obj _ ⟶ chains.obj _) => (q.f j).hom z) h

theorem push_comp (g : C(Y, Z)) (f : C(X, Y)) (j : ℕ) (z : Cn X j) :
    push (g.comp f) j z = push g j (push f j z) := by
  have h : chains.map (TopCat.ofHom (g.comp f)) =
    chains.map (TopCat.ofHom f) ≫ chains.map (TopCat.ofHom g) := chains.map_comp _ _
  exact congrArg (fun q : (chains.obj _ ⟶ chains.obj _) => (q.f j).hom z) h

abbrev Dl (j : ℕ) : Type := stdSimplex ℝ (Fin (j + 1))

noncomputable def gen {j : ℕ} (σ : C(Dl j, X)) : Cn X j :=
  (SSet.ιChainComplex (X := TopCat.toSSet.obj (TopCat.of X)) (R := ModuleCat.of ℤ ℤ)
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j⦌)).symm σ)).hom (1 : ℤ)

theorem push_gen (f : C(X, Y)) {j : ℕ} (σ : C(Dl j, X)) : push f j (gen σ) = gen (f.comp σ) :=
  congrArg (fun q : (ModuleCat.of ℤ ℤ ⟶ (chains.obj (TopCat.of Y)).X j) => q.hom (1 : ℤ)) (SSet.ι_chainComplexMap_f _ _
    (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j⦌)).symm σ))

theorem lin_ext {M : Type} [AddCommGroup M] {_ : Module ℤ M} {j : ℕ} (f g : Cn X j →ₗ[ℤ] M)
    (h : ∀ σ : C(Dl j, X), f (gen σ) = g (gen σ)) : f = g := by
  have : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of X))
      (R := ModuleCat.of ℤ ℤ) (fun x => ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    obtain ⟨σ, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j⦌)).symm.surjective x
    exact h σ
  exact congrArg ModuleCat.Hom.hom this

theorem lin_desc {M : Type} [AddCommGroup M] {inst : Module ℤ M} {j : ℕ} (g : C(Dl j, X) → M) :
    ∃ L : Cn X j →ₗ[ℤ] M, ∀ σ, L (gen σ) = g σ := by
  let e := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j⦌)
  let hc := SSet.isColimitChainComplexXCofan (TopCat.toSSet.obj (TopCat.of X))
    (ModuleCat.of ℤ ℤ) j
  let s : Limits.Cofan (fun _ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋j⦌) =>
      ModuleCat.of ℤ ℤ) :=
    Limits.Cofan.mk (ModuleCat.of ℤ M)
      (fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M (g (e x))))
  refine ⟨(hc.desc s).hom, fun σ => ?_⟩
  have h := congrArg (fun g => g.hom (1 : ℤ)) (hc.fac s ⟨e.symm σ⟩)
  refine Eq.trans h ?_
  exact (show LinearMap.toSpanSingleton ℤ M (g (e (e.symm σ))) 1 = g σ by
    rw [Equiv.apply_symm_apply, LinearMap.toSpanSingleton_apply]; exact @one_smul ℤ M _ inst.toDistribMulAction.toMulAction (g σ))

theorem gen_induction {j : ℕ} (M : Submodule ℤ (Cn X j)) (h : ∀ σ : C(Dl j, X), gen σ ∈ M)
    (z : Cn X j) : z ∈ M := by
  have := lin_ext M.mkQ 0 (fun σ => (Submodule.Quotient.mk_eq_zero M).2 (h σ))
  exact (Submodule.Quotient.mk_eq_zero M).1 (DFunLike.congr_fun this z)

def inc (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def Ch (S : Set X) (j : ℕ) : Submodule ℤ (Cn X j) := LinearMap.range (push (inc S) j)

theorem gen_mem {j : ℕ} (σ : C(Dl j, X)) (S : Set X) (h : ∀ t, σ t ∈ S) : gen σ ∈ Ch S j :=
  ⟨gen ⟨fun t => ⟨σ t, h t⟩, by fun_prop⟩, by rw [push_gen]; rfl⟩

open Classical in
theorem exists_proj (S : Set X) (j : ℕ) : ∃ P : Cn X j →ₗ[ℤ] Cn X j,
    ∀ σ : C(Dl j, X), P (gen σ) = if ∀ t, σ t ∈ S then gen σ else 0 := lin_desc _

noncomputable def P (S : Set X) (j : ℕ) : Cn X j →ₗ[ℤ] Cn X j := (exists_proj S j).choose

theorem P_pos {S : Set X} {j : ℕ} (σ : C(Dl j, X)) (h : ∀ t, σ t ∈ S) : P S j (gen σ) = gen σ := by
  rw [P, (exists_proj S j).choose_spec, if_pos h]

theorem P_neg {S : Set X} {j : ℕ} (σ : C(Dl j, X)) (h : ¬ ∀ t, σ t ∈ S) : P S j (gen σ) = 0 := by
  rw [P, (exists_proj S j).choose_spec, if_neg h]

theorem P_mem (S : Set X) (j : ℕ) (z : Cn X j) : P S j z ∈ Ch S j := by
  refine gen_induction ((Ch S j).comap (P S j)) (fun σ => ?_) z
  rw [Submodule.mem_comap]
  by_cases h : ∀ t, σ t ∈ S
  · rw [P_pos σ h]; exact gen_mem σ S h
  · rw [P_neg σ h]; exact Submodule.zero_mem _

theorem P_push (f : C(X, Y)) (S : Set Y) (j : ℕ) (z : Cn X j) :
    P S j (push f j z) = push f j (P (f ⁻¹' S) j z) := by
  have := lin_ext ((P S j).comp (push f j)) ((push f j).comp (P (f ⁻¹' S) j)) (fun σ => by
    simp only [LinearMap.comp_apply, push_gen]
    by_cases h : ∀ t, σ t ∈ f ⁻¹' S
    · rw [P_pos σ h, push_gen, P_pos (S := S) (f.comp σ) h]
    · rw [P_neg σ h, map_zero, P_neg (S := S) (f.comp σ) h])
  exact LinearMap.congr_fun this z

theorem P_univ (j : ℕ) (z : Cn X j) : P Set.univ j z = z :=
  LinearMap.congr_fun (lin_ext (P Set.univ j) LinearMap.id
    (fun σ => P_pos σ fun _ => Set.mem_univ _)) z

theorem P_eq {S : Set X} {j : ℕ} {z : Cn X j} (h : z ∈ Ch S j) : P S j z = z := by
  obtain ⟨y, rfl⟩ := h
  have : (inc S) ⁻¹' S = Set.univ := Set.eq_univ_of_forall fun x => x.2
  rw [P_push, this, P_univ]

theorem Ch_univ (j : ℕ) (z : Cn X j) : z ∈ Ch (Set.univ : Set X) j := by
  rw [← P_univ j z]; exact P_mem _ _ _

theorem push_mem (f : C(X, Y)) {S : Set X} {T : Set Y} (h : ∀ x ∈ S, f x ∈ T) {j : ℕ} {z : Cn X j}
    (hz : z ∈ Ch S j) : push f j z ∈ Ch T j := by
  obtain ⟨y, rfl⟩ := hz
  refine ⟨push ⟨fun x : S => (⟨f x, h x x.2⟩ : T), by fun_prop⟩ j y, ?_⟩
  rw [← push_comp, ← push_comp]
  rfl

theorem Ch_mono {S T : Set X} (h : S ⊆ T) {j : ℕ} {z : Cn X j} (hz : z ∈ Ch S j) : z ∈ Ch T j := by
  have := push_mem (ContinuousMap.id X) (S := S) (T := T) (fun x hx => h hx) hz
  rwa [push_id] at this

theorem Ch_inter {S T : Set X} {j : ℕ} {z : Cn X j} (h1 : z ∈ Ch S j) (h2 : z ∈ Ch T j) :
    z ∈ Ch (S ∩ T) j := by
  have := lin_ext ((P S j).comp (P T j)) (P (S ∩ T) j) (fun σ => by
    simp only [LinearMap.comp_apply]
    by_cases h : ∀ t, σ t ∈ T
    · by_cases h' : ∀ t, σ t ∈ S
      · rw [P_pos σ h, P_pos σ h', P_pos (S := S ∩ T) σ fun t => ⟨h' t, h t⟩]
      · rw [P_pos σ h, P_neg σ h', P_neg (S := S ∩ T) σ fun q => h' fun t => (q t).1]
    · rw [P_neg σ h, map_zero, P_neg (S := S ∩ T) σ fun q => h fun t => (q t).2])
  have h3 := LinearMap.congr_fun this z
  rw [LinearMap.comp_apply, P_eq h2, P_eq h1] at h3
  rw [h3]; exact P_mem _ _ _

theorem Ch_empty {j : ℕ} {z : Cn X j} (h : z ∈ Ch (∅ : Set X) j) : z = 0 := by
  have := lin_ext (P (∅ : Set X) j) 0 (fun σ =>
    P_neg σ fun q => q (Classical.choice inferInstance))
  rw [← P_eq h, this]; rfl

theorem push_inj (f : C(X, Y)) (hf : Function.Injective f) (j : ℕ) :
    Function.Injective (push f j) := by
  classical
  obtain ⟨L, hL⟩ := lin_desc (X := Y) (M := Cn X j) (j := j)
    (fun σ => if h : ∃ τ : C(Dl j, X), f.comp τ = σ then gen h.choose else 0)
  have := lin_ext (L.comp (push f j)) LinearMap.id (fun σ => by
    have h : ∃ τ : C(Dl j, X), f.comp τ = f.comp σ := ⟨σ, rfl⟩
    rw [LinearMap.comp_apply, push_gen, hL, dif_pos h, LinearMap.id_apply]
    congr 1
    ext t
    exact hf (DFunLike.congr_fun h.choose_spec t))
  intro a b hab
  have ha := LinearMap.congr_fun this a
  have hb := LinearMap.congr_fun this b
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
  rw [← ha, ← hb, hab]

theorem mem_of_push (f : C(X, Y)) (hf : Function.Injective f) {S : Set Y} {j : ℕ} {z : Cn X j}
    (h : push f j z ∈ Ch S j) : z ∈ Ch (f ⁻¹' S) j := by
  have h1 := P_eq h
  rw [P_push] at h1
  rw [← push_inj f hf j h1]; exact P_mem _ _ _

theorem lift_range (f : C(X, Y)) (hf : IsEmbedding f) {j : ℕ} {z : Cn Y j}
    (h : z ∈ Ch (Set.range f) j) : ∃ y, push f j y = z := by
  have key : ∀ z : Cn Y j, P (Set.range f) j z ∈ LinearMap.range (push f j) := by
    refine gen_induction ((LinearMap.range (push f j)).comap (P (Set.range f) j)) (fun σ => ?_)
    rw [Submodule.mem_comap]
    by_cases h : ∀ t, σ t ∈ Set.range f
    · rw [P_pos σ h]
      choose τ hτ using h
      refine ⟨gen ⟨τ, hf.isInducing.continuous_iff.2 ?_⟩, ?_⟩
      · have : f ∘ τ = σ := funext hτ
        rw [this]; exact σ.continuous
      · rw [push_gen]; congr 1; ext t; exact hτ t
    · rw [P_neg σ h]; exact Submodule.zero_mem _
  have := key z
  rwa [P_eq h] at this

theorem exists_compact (j : ℕ) (z : Cn X j) : ∃ T : Set X, IsCompact T ∧ z ∈ Ch T j := by
  let M : Submodule ℤ (Cn X j) :=
    { carrier := {z | ∃ T : Set X, IsCompact T ∧ z ∈ Ch T j}
      zero_mem' := ⟨∅, isCompact_empty, Submodule.zero_mem _⟩
      add_mem' := by
        rintro a b ⟨S, hS, ha⟩ ⟨T, hT, hb⟩
        exact ⟨S ∪ T, hS.union hT, Submodule.add_mem _ (Ch_mono Set.subset_union_left ha)
          (Ch_mono Set.subset_union_right hb)⟩
      smul_mem' := by
        rintro c a ⟨S, hS, ha⟩
        exact ⟨S, hS, Submodule.smul_mem _ _ ha⟩ }
  exact gen_induction M (fun σ => ⟨Set.range σ, isCompact_range σ.continuous,
    gen_mem σ _ fun t => ⟨t, rfl⟩⟩) z

theorem exists_compact_sub {S : Set X} {j : ℕ} {z : Cn X j} (h : z ∈ Ch S j) :
    ∃ T : Set X, IsCompact T ∧ T ⊆ S ∧ z ∈ Ch T j := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨T, hT, hy⟩ := exists_compact j y
  refine ⟨inc S '' T, hT.image (inc S).continuous, ?_, push_mem (T := inc S '' T) _ (fun x hx => ⟨x, hx, rfl⟩) hy⟩
  rintro _ ⟨x, _, rfl⟩
  exact x.2

theorem bd_mem {S : Set X} {j : ℕ} {z : Cn X (j + 1)} (h : z ∈ Ch S (j + 1)) :
    bd X j z ∈ Ch S j := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨bd _ j y, push_bd _ _ _⟩

noncomputable def Zr (X : Type) [TopologicalSpace X] (K : Set X) (j : ℕ) : Submodule ℤ (Cn X j) :=
  (Ch Kᶜ (j - 1)).comap (bdp X j)

noncomputable def Br (X : Type) [TopologicalSpace X] (K : Set X) (j : ℕ) : Submodule ℤ (Cn X j) :=
  LinearMap.range (bd X j) ⊔ Ch Kᶜ j

theorem mem_Br {K : Set X} {j : ℕ} {z : Cn X j} :
    z ∈ Br X K j ↔ ∃ w : Cn X (j + 1), ∃ a ∈ Ch Kᶜ j, z = bd X j w + a := by
  rw [Br, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, a, ha, rfl⟩
    exact ⟨w, a, ha, rfl⟩
  · rintro ⟨w, a, ha, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, a, ha, rfl⟩

theorem bd_mem_Br (K : Set X) {j : ℕ} (w : Cn X (j + 1)) : bd X j w ∈ Br X K j :=
  mem_Br.2 ⟨w, 0, Submodule.zero_mem _, (add_zero _).symm⟩

theorem Ch_mem_Br {K : Set X} {j : ℕ} {a : Cn X j} (h : a ∈ Ch Kᶜ j) : a ∈ Br X K j :=
  Submodule.mem_sup_right h

theorem Zr_anti {K L : Set X} (h : K ⊆ L) {j : ℕ} {z : Cn X j} (hz : z ∈ Zr X L j) :
    z ∈ Zr X K j :=
  Ch_mono (Set.compl_subset_compl.2 h) hz

theorem Br_anti {K L : Set X} (h : K ⊆ L) {j : ℕ} {z : Cn X j} (hz : z ∈ Br X L j) :
    z ∈ Br X K j := by
  obtain ⟨w, a, ha, rfl⟩ := mem_Br.1 hz
  exact mem_Br.2 ⟨w, a, Ch_mono (Set.compl_subset_compl.2 h) ha, rfl⟩

theorem Br_empty {j : ℕ} (z : Cn X j) : z ∈ Br X ∅ j :=
  Ch_mem_Br (by rw [Set.compl_empty]; exact Ch_univ j z)

theorem bdp_mem {S : Set X} {j : ℕ} {z : Cn X j} (h : z ∈ Ch S j) : bdp X j z ∈ Ch S (j - 1) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨bdp _ j y, push_bdp _ _ _⟩

theorem inj_inc (S : Set X) : Function.Injective (inc S) := Subtype.val_injective

theorem small1 (h : SmallSimplices) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {j : ℕ}
    {c : Cn X j} (hc : c ∈ Ch (U ∪ V) j) (hd : bdp X j c = 0) :
    ∃ a ∈ Ch U j, ∃ b ∈ Ch V j, ∃ w ∈ Ch (U ∪ V) (j + 1), c = a + b + bd X j w := by
  obtain ⟨c', rfl⟩ := hc
  let U' : Set ↥(U ∪ V) := inc (U ∪ V) ⁻¹' U
  let V' : Set ↥(U ∪ V) := inc (U ∪ V) ⁻¹' V
  have hd' : bdp _ j c' = 0 := by
    apply push_inj (inc (U ∪ V)) (inj_inc _)
    rw [push_bdp, hd, map_zero]
  have hm : ∀ m, (chains.obj (TopCat.of ↥(U ∪ V))).d j m c' = 0 := by
    intro m
    by_cases hj : m + 1 = j
    · subst hj; exact hd'
    · have : (chains.obj (TopCat.of ↥(U ∪ V))).d j m = 0 :=
        (chains.obj (TopCat.of ↥(U ∪ V))).shape j m (by simpa using hj)
      rw [this]; rfl
  obtain ⟨a, b, w, e⟩ := (h ↥(U ∪ V) U' V' (hU.preimage (inc _).continuous)
    (hV.preimage (inc _).continuous) (Set.eq_univ_of_forall fun x => x.2) j).1 c' hm
  have e' : c' = push (inc U') j a + push (inc V') j b + bd _ j w := e
  refine ⟨push (inc (U ∪ V)) j (push (inc U') j a), push_mem (S := U') _ (fun x hx => hx) ⟨a, rfl⟩,
    push (inc (U ∪ V)) j (push (inc V') j b), push_mem (S := V') _ (fun x hx => hx) ⟨b, rfl⟩,
    push (inc (U ∪ V)) (j + 1) w, ⟨w, rfl⟩, ?_⟩
  rw [← push_bd, ← map_add, ← map_add, ← e']

theorem small2 (h : SmallSimplices) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {j : ℕ}
    {a b : Cn X j} {w : Cn X (j + 1)} (ha : a ∈ Ch U j) (hb : b ∈ Ch V j)
    (hw : w ∈ Ch (U ∪ V) (j + 1)) (e : a + b = bd X j w) :
    ∃ a' ∈ Ch U (j + 1), ∃ b' ∈ Ch V (j + 1), a + b = bd X j (a' + b') := by
  obtain ⟨w', rfl⟩ := hw
  let U' : Set ↥(U ∪ V) := inc (U ∪ V) ⁻¹' U
  let V' : Set ↥(U ∪ V) := inc (U ∪ V) ⁻¹' V
  obtain ⟨a0, rfl⟩ := Ch_mono (Set.subset_union_left (t := V)) ha
  obtain ⟨b0, rfl⟩ := Ch_mono (Set.subset_union_right (s := U)) hb
  obtain ⟨a1, rfl⟩ : a0 ∈ Ch U' j := mem_of_push _ (inj_inc _) ha
  obtain ⟨b1, rfl⟩ : b0 ∈ Ch V' j := mem_of_push _ (inj_inc _) hb
  have e' : push (inc U') j a1 + push (inc V') j b1 = bd _ j w' := by
    apply push_inj (inc (U ∪ V)) (inj_inc _)
    rw [map_add, e, push_bd]
  obtain ⟨a', b', e2⟩ := (h ↥(U ∪ V) U' V' (hU.preimage (inc _).continuous)
    (hV.preimage (inc _).continuous) (Set.eq_univ_of_forall fun x => x.2) j).2 a1 b1 w' e'
  have e3 : push (inc U') j a1 + push (inc V') j b1 =
    bd _ j (push (inc U') (j + 1) a' + push (inc V') (j + 1) b') := e2
  refine ⟨push (inc (U ∪ V)) _ (push (inc U') _ a'), push_mem (S := U') _ (fun x hx => hx) ⟨a', rfl⟩,
    push (inc (U ∪ V)) _ (push (inc V') _ b'), push_mem (S := V') _ (fun x hx => hx) ⟨b', rfl⟩, ?_⟩
  rw [← map_add, ← map_add, e3, push_bd]

theorem mv (h : SmallSimplices) {K L : Set X} (hK : IsClosed K) (hL : IsClosed L) {j : ℕ}
    (hz : ∀ c ∈ Zr X (K ∩ L) (j + 1), c ∈ Br X (K ∩ L) (j + 1)) {z : Cn X j}
    (h1 : z ∈ Br X K j) (h2 : z ∈ Br X L j) : z ∈ Br X (K ∪ L) j := by
  obtain ⟨w1, u, hu, e1⟩ := mem_Br.1 h1
  obtain ⟨w2, v, hv, e2⟩ := mem_Br.1 h2
  have e : bd X j (w1 - w2) = -u + v := by
    rw [map_sub]
    have h3 := e1.symm.trans e2
    rw [← sub_eq_zero] at h3 ⊢
    rw [← h3]; abel
  have hy : w1 - w2 ∈ Zr X (K ∩ L) (j + 1) := by
    change bd X j (w1 - w2) ∈ Ch (K ∩ L)ᶜ j
    rw [e]
    exact Submodule.add_mem _ (Submodule.neg_mem _
      (Ch_mono (Set.compl_subset_compl.2 Set.inter_subset_left) hu))
      (Ch_mono (Set.compl_subset_compl.2 Set.inter_subset_right) hv)
  obtain ⟨x, c, hc, e3⟩ := mem_Br.1 (hz _ hy)
  have e4 : -u + v = bd X j c := by rw [← e, e3, map_add, bd_bd, zero_add]
  rw [Set.compl_inter] at hc
  obtain ⟨a', ha', b', hb', e5⟩ := small2 h hK.isOpen_compl hL.isOpen_compl
    (Submodule.neg_mem _ hu) hv hc e4
  rw [map_add] at e5
  have e6 : u + bd X j a' = v - bd X j b' := by
    have : u + bd X j a' - (v - bd X j b') = (bd X j a' + bd X j b') - (-u + v) := by abel
    rw [← sub_eq_zero, this, e5, sub_self]
  refine mem_Br.2 ⟨w1 - a', u + bd X j a', ?_, ?_⟩
  · rw [Set.compl_union]
    exact Ch_inter (Submodule.add_mem _ hu (bd_mem ha'))
      (by rw [e6]; exact Submodule.sub_mem _ hv (bd_mem hb'))
  · rw [e1, map_sub]; abel

def VV (n : ℕ) (K : Set X) : Prop :=
  (∀ j, n < j → ∀ z ∈ Zr X K j, z ∈ Br X K j) ∧
    ∀ z ∈ Zr X K n, (∀ x ∈ K, z ∈ Br X {x} n) → z ∈ Br X K n

theorem VV_union (h : SmallSimplices) {n : ℕ} {K L : Set X} (hK : IsClosed K) (hL : IsClosed L)
    (h1 : VV n K) (h2 : VV n L) (h3 : VV n (K ∩ L)) : VV n (K ∪ L) := by
  refine ⟨fun j hj z hz => ?_, fun z hz hx => ?_⟩
  · exact mv h hK hL (h3.1 (j + 1) (by omega)) (h1.1 j hj z (Zr_anti Set.subset_union_left hz))
      (h2.1 j hj z (Zr_anti Set.subset_union_right hz))
  · exact mv h hK hL (h3.1 (n + 1) (by omega))
      (h1.2 z (Zr_anti Set.subset_union_left hz) fun x hxK => hx x (Or.inl hxK))
      (h2.2 z (Zr_anti Set.subset_union_right hz) fun x hxK => hx x (Or.inr hxK))

theorem VV_iUnion (h : SmallSimplices) {n : ℕ} (G : Set X → Prop)
    (hG : ∀ B, G B → IsClosed B ∧ VV n B) (hi : ∀ A B, G A → G B → G (A ∩ B)) {ι : Type}
    (s : Finset ι) : ∀ B : ι → Set X, (∀ i ∈ s, G (B i)) → VV n (⋃ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro B _
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨fun j _ z _ => Br_empty z, fun z _ _ => Br_empty z⟩
  | insert i s hs ih =>
    intro B hB
    rw [Finset.set_biUnion_insert]
    have hi0 := hB i (Finset.mem_insert_self _ _)
    have hB' : ∀ k ∈ s, G (B k) := fun k hk => hB k (Finset.mem_insert_of_mem hk)
    refine VV_union h (hG _ hi0).1 ?_ (hG _ hi0).2 (ih B hB') ?_
    · exact s.finite_toSet.isClosed_biUnion fun k hk => (hG _ (hB' k hk)).1
    · have : B i ∩ ⋃ k ∈ s, B k = ⋃ k ∈ s, B i ∩ B k := by
        rw [Set.inter_iUnion₂]
      rw [this]
      exact ih _ fun k hk => hi _ _ hi0 (hB' k hk)

theorem push_Ch_compl (f : C(X, Y)) (hf : Function.Injective f) (L : Set X) {j : ℕ} {y : Cn X j}
    (hy : y ∈ Ch Lᶜ j) : push f j y ∈ Ch (f '' L)ᶜ j :=
  push_mem f (fun x hx => by rintro ⟨x', h1, h2⟩; exact hx (hf h2 ▸ h1)) hy

theorem Ch_compl_of_push (f : C(X, Y)) (hf : Function.Injective f) (L : Set X) {j : ℕ} {y : Cn X j}
    (hy : push f j y ∈ Ch (f '' L)ᶜ j) : y ∈ Ch Lᶜ j := by
  have h1 := mem_of_push f hf hy
  have h2 : f ⁻¹' (f '' L)ᶜ ⊆ Lᶜ := fun x hx hxL => hx (Set.mem_image_of_mem f hxL)
  exact Ch_mono h2 h1

theorem exc_push (f : C(X, Y)) (hf : Function.Injective f) {L : Set X} {j : ℕ} {y : Cn X j}
    (hy : y ∈ Br X L j) : push f j y ∈ Br Y (f '' L) j := by
  obtain ⟨w, a, ha, rfl⟩ := mem_Br.1 hy
  exact mem_Br.2 ⟨push f _ w, push f j a, push_Ch_compl f hf L ha, by rw [map_add, push_bd]⟩

theorem cover_univ (f : C(X, Y)) (L : Set X) : Set.range f ∪ (f '' L)ᶜ = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  by_cases hy : y ∈ f '' L
  · exact Or.inl (Set.image_subset_range _ _ hy)
  · exact Or.inr hy

theorem exc_inj (h : SmallSimplices) (f : C(X, Y)) (hf : IsOpenEmbedding f) {L : Set X}
    (hL : IsClosed (f '' L)) {j : ℕ} {y : Cn X j} (hy : push f j y ∈ Br Y (f '' L) j) :
    y ∈ Br X L j := by
  obtain ⟨w, b, hb, e⟩ := mem_Br.1 hy
  have e1 : push f j y + -b = bd Y j w := by rw [e]; abel
  obtain ⟨a', ha', b', hb', e2⟩ := small2 h hf.isOpen_range hL.isOpen_compl
    (push_mem f (S := Set.univ) (T := Set.range f) (fun x _ => ⟨x, rfl⟩) (Ch_univ j y)) (Submodule.neg_mem _ hb)
    (by rw [cover_univ]; exact Ch_univ _ _) e1
  obtain ⟨x, rfl⟩ := lift_range f hf.isEmbedding ha'
  refine mem_Br.2 ⟨x, y - bd X j x, ?_, by abel⟩
  apply Ch_compl_of_push f hf.injective
  have e3 : push f j (y - bd X j x) = b + bd Y j b' := by
    rw [map_add] at e2
    rw [map_sub, push_bd, ← sub_eq_zero]
    have : push f j y - bd Y j (push f (j + 1) x) - (b + bd Y j b') =
      (push f j y + -b) - (bd Y j (push f (j + 1) x) + bd Y j b') := by abel
    rw [this, e2, sub_self]
  rw [e3]
  exact Submodule.add_mem _ hb (bd_mem hb')

theorem exc_surj (h : SmallSimplices) (f : C(X, Y)) (hf : IsOpenEmbedding f) {L : Set X}
    (hL : IsClosed (f '' L)) {j : ℕ} {z : Cn Y j} (hz : z ∈ Zr Y (f '' L) j) :
    ∃ y ∈ Zr X L j, z - push f j y ∈ Br Y (f '' L) j := by
  have h1 : ∃ a' ∈ Ch (Set.range f) j, ∃ b' ∈ Ch (f '' L)ᶜ j, bdp Y j (z - (a' + b')) = 0 := by
    cases j with
    | zero => exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, bdp_zero _⟩
    | succ j =>
      have e1 : 0 + bd Y j z = bd Y j z := zero_add _
      obtain ⟨a', ha', b', hb', e2⟩ := small2 (j := j) h hf.isOpen_range hL.isOpen_compl
        (Submodule.zero_mem _) hz (by rw [cover_univ]; exact Ch_univ _ _) e1
      refine ⟨a', ha', b', hb', ?_⟩
      have e2 : 0 + bd Y j z = bd Y j (a' + b') := e2
      rw [bdp_succ, map_sub, ← e2, zero_add, sub_self]
  obtain ⟨a', ha', b', hb', e⟩ := h1
  obtain ⟨a, ha, b, hb, w, -, e3⟩ := small1 h hf.isOpen_range hL.isOpen_compl
    (by rw [cover_univ]; exact Ch_univ _ _) e
  obtain ⟨y, hy⟩ := lift_range f hf.isEmbedding (Submodule.add_mem _ ha ha')
  have e4 : z = push f j y + bd Y j w + (b + b') := by
    rw [hy]
    calc z = z - (a' + b') + (a' + b') := by abel
      _ = _ := by rw [e3]; abel
  refine ⟨y, ?_, mem_Br.2 ⟨w, b + b', Submodule.add_mem _ hb hb', by nth_rewrite 1 [e4]; abel⟩⟩
  apply Ch_compl_of_push f hf.injective
  have e5 : bdp Y j (push f j y) = bdp Y j z - bdp Y j (b + b') := by
    nth_rewrite 1 [e4]
    rw [map_add, map_add, bdp_bd]; abel
  rw [push_bdp, e5]
  exact Submodule.sub_mem _ hz (bdp_mem (Submodule.add_mem _ hb hb'))

theorem htpy (H : C(unitInterval × X, Y)) (f g : C(X, Y)) (h0 : ∀ x, H (0, x) = f x)
    (h1 : ∀ x, H (1, x) = g x) {j : ℕ} {z : Cn X j} (hz : bdp X j z = 0) :
    ∃ w : Cn Y (j + 1), push f j z = push g j z + bd Y j w := by
  let F : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) :=
    { toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }
  let h : Homotopy (chains.map (TopCat.ofHom f)) (chains.map (TopCat.ofHom g)) :=
    F.singularChainComplexFunctorObjMap (ModuleCat.of ℤ ℤ)
  have hc := h.comm j
  rw [Homotopy.prevD_chainComplex] at hc
  have e : push f j z = (dNext j h.hom).hom z + bd Y j ((h.hom j (j + 1)).hom z) + push g j z :=
    congrArg (fun q : (chains.obj (TopCat.of X)).X j ⟶ (chains.obj (TopCat.of Y)).X j => q.hom z) hc
  have hd : (dNext j h.hom).hom z = 0 := by
    cases j with
    | zero => rw [Homotopy.dNext_zero_chainComplex]; rfl
    | succ i =>
      rw [Homotopy.dNext_succ_chainComplex]
      change (h.hom i (i + 1)).hom (bdp X (i + 1) z) = 0
      rw [hz, map_zero]
  refine ⟨(h.hom j (j + 1)).hom z, ?_⟩
  rw [e, hd, zero_add, add_comm]

theorem htpy_on (H : C(unitInterval × X, Y)) (f g : C(X, Y)) (h0 : ∀ x, H (0, x) = f x)
    (h1 : ∀ x, H (1, x) = g x) {S : Set X} {T : Set Y} (hH : ∀ t, ∀ x ∈ S, H (t, x) ∈ T) {j : ℕ}
    {z : Cn X j} (hzS : z ∈ Ch S j) (hz : bdp X j z = 0) :
    ∃ w ∈ Ch T (j + 1), push f j z = push g j z + bd Y j w := by
  obtain ⟨y, rfl⟩ := hzS
  have hy : bdp _ j y = 0 := by
    apply push_inj (inc S) (inj_inc _)
    rw [push_bdp, hz, map_zero]
  let H' : C(unitInterval × S, T) :=
    ⟨fun p => ⟨H (p.1, p.2), hH p.1 p.2 p.2.2⟩, by fun_prop⟩
  let f' : C(S, T) := ⟨fun x => ⟨f x, by rw [← h0]; exact hH 0 x x.2⟩, by fun_prop⟩
  let g' : C(S, T) := ⟨fun x => ⟨g x, by rw [← h1]; exact hH 1 x x.2⟩, by fun_prop⟩
  obtain ⟨w, hw⟩ := htpy H' f' g' (fun x => Subtype.ext (h0 x)) (fun x => Subtype.ext (h1 x)) hy
  refine ⟨push (inc T) _ w, ⟨w, rfl⟩, ?_⟩
  have := congrArg (push (inc T) j) hw
  rw [map_add, push_bd, ← push_comp, ← push_comp] at this
  rw [← push_comp, ← push_comp]
  exact this

theorem gen_rel {R : Type} [Ring R] (S : ShortComplex (ModuleCat.{0} R)) {H : ModuleCat.{0} R}
    (e : S.homology ≅ H) : ∃ ρ : S.X₂ → H → Prop,
      (∀ a h b k, ρ a h → ρ b k → ρ (a - b) (h - k)) ∧
      (∀ h, ∃ z, S.g.hom z = 0 ∧ ρ z h) ∧ (∀ z, S.g.hom z = 0 → ∃ h, ρ z h) ∧
      ∀ z h, ρ z h → (h = 0 ↔ ∃ w, S.f.hom w = z) := by
  let q : LinearMap.ker S.g.hom →ₗ[R] S.moduleCatLeftHomologyData.H :=
    (LinearMap.range S.moduleCatToCycles).mkQ
  let E : S.moduleCatLeftHomologyData.H ≃ₗ[R] H :=
    (S.moduleCatHomologyIso.symm ≪≫ e).toLinearEquiv
  have hq : ∀ z, q z = 0 ↔ ∃ w, S.f.hom w = (z : S.X₂) := by
    intro z
    refine (Submodule.Quotient.mk_eq_zero (LinearMap.range S.moduleCatToCycles)).trans ?_
    constructor
    · rintro ⟨w, hw⟩; exact ⟨w, congrArg Subtype.val hw⟩
    · rintro ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩
  refine ⟨fun z h => ∃ c : LinearMap.ker S.g.hom, (c : S.X₂) = z ∧ E (q c) = h, ?_, ?_, ?_, ?_⟩
  · rintro _ _ _ _ ⟨c, rfl, rfl⟩ ⟨d, rfl, rfl⟩
    exact ⟨c - d, rfl, by rw [map_sub, map_sub]⟩
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mkQ_surjective (LinearMap.range S.moduleCatToCycles) (E.symm h)
    exact ⟨c, c.2, c, rfl, (congrArg E hc).trans (E.apply_symm_apply h)⟩
  · intro z hz
    exact ⟨_, ⟨z, hz⟩, rfl, rfl⟩
  · rintro _ _ ⟨c, rfl, rfl⟩
    rw [← hq c]
    exact E.map_eq_zero_iff

theorem exists_rel (X : Type) [TopologicalSpace X] (j : ℕ) :
    ∃ ρ : Cn X j → (integerHomology j).obj (TopCat.of X) → Prop,
      (∀ a h b k, ρ a h → ρ b k → ρ (a - b) (h - k)) ∧
      (∀ h, ∃ z, bdp X j z = 0 ∧ ρ z h) ∧ (∀ z, bdp X j z = 0 → ∃ h, ρ z h) ∧
      ∀ z h, ρ z h → (h = 0 ↔ ∃ w, bd X j w = z) := by
  have h1 : (ComplexShape.down ℕ).prev j = j + 1 := ChainComplex.prev ℕ j
  have h2 : (ComplexShape.down ℕ).next j = j - 1 := by
    cases j with
    | zero => exact ChainComplex.next_nat_zero
    | succ i => exact ChainComplex.next_nat_succ i
  exact gen_rel ((chains.obj (TopCat.of X)).sc' (j + 1) j (j - 1))
    (H := (integerHomology j).obj (TopCat.of X)) (ShortComplex.homologyMapIso
      ((chains.obj (TopCat.of X)).isoSc' (j + 1) j (j - 1) h1 h2)).symm

def EmbZ {M : Type} [AddCommGroup M] (Z B : Set M) : Prop :=
  ∃ φ : M → ℤ, (∀ a ∈ Z, ∀ b ∈ Z, φ (a - b) = φ a - φ b) ∧ ∀ z ∈ Z, φ z = 0 ↔ z ∈ B

theorem EmbZ.transfer {M N : Type} [AddCommGroup M] [AddCommGroup N] {Z' B' : Set M} {Z B : Set N}
    (h : EmbZ Z B) (R : M → N → Prop) (hZ' : ∀ a ∈ Z', ∀ b ∈ Z', a - b ∈ Z')
    (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a - b ∈ Z) (h0 : 0 ∈ B')
    (hR : ∀ m n m' n', R m n → R m' n' → R (m - m') (n - n'))
    (h1 : ∀ m ∈ Z', ∃ n ∈ Z, R m n)
    (h2 : ∀ m ∈ Z', ∀ n ∈ Z, R m n → (n ∈ B ↔ m ∈ B')) : EmbZ Z' B' := by
  classical
  obtain ⟨φ, h3, h4⟩ := h
  let f : M → ℤ := fun m => if hm : m ∈ Z' then φ (h1 m hm).choose else 0
  have key : ∀ m ∈ Z', ∀ n ∈ Z, R m n → f m = φ n := by
    intro m hm n hn hmn
    have h5 := (h1 m hm).choose_spec
    have h6 : f m = φ (h1 m hm).choose := dif_pos hm
    have h7 := (h4 _ (hZ _ h5.1 _ hn)).2
      ((h2 _ (hZ' m hm m hm) _ (hZ _ h5.1 _ hn) (hR _ _ _ _ h5.2 hmn)).2 (by rwa [sub_self]))
    rw [h3 _ h5.1 _ hn] at h7
    rw [h6]; omega
  refine ⟨f, fun a ha b hb => ?_, fun z hz => ?_⟩
  · obtain ⟨n, hn, hr⟩ := h1 a ha
    obtain ⟨n', hn', hr'⟩ := h1 b hb
    rw [key a ha n hn hr, key b hb n' hn' hr',
      key _ (hZ' a ha b hb) _ (hZ n hn n' hn') (hR _ _ _ _ hr hr'), h3 n hn n' hn']
  · obtain ⟨n, hn, hr⟩ := h1 z hz
    rw [key z hz n hn hr, h4 n hn, h2 z hz n hn hr]

theorem bounds_in {S : Set X} {q : X} (hq : q ∈ S) (H : C(unitInterval × X, X))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = q) (hS : ∀ t, ∀ x ∈ S, H (t, x) ∈ S) {j : ℕ}
    {z : Cn X j} (hz : z ∈ Ch S j) {w : Cn X (j + 1)} (e : z = bd X j w) :
    ∃ w' ∈ Ch S (j + 1), z = bd X j w' := by
  obtain ⟨x, hx, ex⟩ := htpy_on H (ContinuousMap.id X) (ContinuousMap.const X q) h0 h1 hS hz
    (by rw [e, bdp_bd])
  rw [push_id] at ex
  refine ⟨push (ContinuousMap.const X q) _ w + x, Submodule.add_mem _
    (push_mem _ (S := Set.univ) (T := S) (fun _ _ => hq) (Ch_univ _ _)) hx, ?_⟩
  rw [map_add, ← push_bd, ← e, ← ex]

theorem unit_acyclic {j : ℕ} {z : Cn Unit (j + 1)} (hz : bd Unit j z = 0) :
    ∃ w, z = bd Unit (j + 1) w := by
  obtain ⟨ρ, -, -, h2, h3⟩ := exists_rel Unit (j + 1)
  have h1 : Limits.IsZero ((integerHomology (j + 1)).obj (TopCat.of Unit)) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) (j + 1) (ModuleCat.of ℤ ℤ) (TopCat.of Unit) (Nat.succ_ne_zero j)
  have := ModuleCat.subsingleton_of_isZero h1
  obtain ⟨h, hh⟩ := h2 z hz
  obtain ⟨w, hw⟩ := (h3 z h hh).1 (Subsingleton.elim _ _)
  exact ⟨w, hw.symm⟩

theorem acyclic {q : X} (H : C(unitInterval × X, X))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = q) {j : ℕ}
    {z : Cn X (j + 1)} (hz : bd X j z = 0) : ∃ w, z = bd X (j + 1) w := by
  obtain ⟨x, ex⟩ := htpy H (ContinuousMap.id X)
    ((ContinuousMap.const Unit q).comp (ContinuousMap.const X ())) h0 h1 (z := z) hz
  obtain ⟨w, hw⟩ := unit_acyclic (z := push (ContinuousMap.const X ()) (j + 1) z)
    (by rw [← push_bd, hz, map_zero])
  refine ⟨push (ContinuousMap.const Unit q) _ w + x, ?_⟩
  rw [push_id, push_comp, hw, push_bd] at ex
  rw [map_add, ← ex]

section Vector

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def contr (q : V) : C(unitInterval × V, V) :=
  ⟨fun p => (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • q, by fun_prop⟩

theorem contr_zero (q x : V) : contr q (0, x) = x := by simp [contr]

theorem contr_one (q x : V) : contr q (1, x) = q := by simp [contr]

theorem vacyclic {j : ℕ} {z : Cn V (j + 1)} (hz : bd V j z = 0) : ∃ w, z = bd V (j + 1) w :=
  acyclic (contr 0) (contr_zero 0) (contr_one 0) hz

theorem exists_scale {K T : Set V} (hb : Bornology.IsBounded K) (hT : IsCompact T) {y : V}
    (hy : y ∉ T) : ∃ s : ℝ, 1 ≤ s ∧ ∀ p ∈ T, y + s • (p - y) ∉ K := by
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl y hy
  obtain ⟨R, hR, h2⟩ := hb.subset_closedBall_lt 0 y
  have hs : 1 ≤ 1 + R / δ := by have := div_pos hR hδ; linarith
  refine ⟨1 + R / δ, hs, fun p hp hpK => ?_⟩
  have h3 : δ ≤ ‖p - y‖ := by
    by_contra h
    exact h1 (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 h) hp
  have h4 := h2 hpK
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith)] at h4
  have h5 : (1 + R / δ) * δ ≤ (1 + R / δ) * ‖p - y‖ :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have h6 : (1 + R / δ) * δ = δ + R := by field_simp
  linarith

theorem convex_inj {K : Set V} (hK : Convex ℝ K) (hb : Bornology.IsBounded K) {y : V} (hy : y ∈ K)
    {j : ℕ} {z : Cn V (j + 1)} (hz : z ∈ Zr V K (j + 1)) (h : z ∈ Br V {y} (j + 1)) :
    z ∈ Br V K (j + 1) := by
  obtain ⟨w, a, ha, e⟩ := mem_Br.1 h
  obtain ⟨T, hT, hTy, haT⟩ := exists_compact_sub ha
  obtain ⟨s, hs1, hs⟩ := exists_scale hb hT (y := y) fun h => hTy h rfl
  let m : C(V, V) := ⟨fun p => y + s • (p - y), by fun_prop⟩
  let H : C(unitInterval × V, V) :=
    ⟨fun p => y + (1 + (p.1 : ℝ) * (s - 1)) • (p.2 - y), by fun_prop⟩
  have hc : bd V j z = bd V j a := by rw [e, map_add, bd_bd, zero_add]
  have hzK : bd V j z ∈ Ch Kᶜ j := hz
  have hH : ∀ t, ∀ x ∈ Kᶜ, H (t, x) ∈ Kᶜ := by
    intro t x hx hq
    apply hx
    have hc1 : 1 ≤ 1 + (t : ℝ) * (s - 1) := by
      have := mul_nonneg t.2.1 (sub_nonneg.2 hs1); linarith
    have h1 := hK.add_smul_sub_mem hy hq
      (t := (1 + (t : ℝ) * (s - 1))⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ hc1⟩
    have h2 : H (t, x) - y = (1 + (t : ℝ) * (s - 1)) • (x - y) := add_sub_cancel_left _ _
    rwa [h2, inv_smul_smul₀ (by positivity), add_sub_cancel] at h1
  obtain ⟨x, hx, ex⟩ := htpy_on H (ContinuousMap.id V) m (fun x => by simp [H])
    (fun x => by simp [H, m]) hH hzK (bdp_bd _ _)
  rw [push_id] at ex
  have e2 : bd V j z = bd V j (push m (j + 1) a + x) := by
    rw [map_add, ← push_bd, ← hc]; exact ex
  have hb : push m (j + 1) a + x ∈ Ch Kᶜ (j + 1) :=
    Submodule.add_mem _ (push_mem m (T := Kᶜ) hs haT) hx
  obtain ⟨u, hu⟩ := vacyclic (z := z - (push m (j + 1) a + x)) (by rw [map_sub, e2, sub_self])
  exact mem_Br.2 ⟨u, _, hb, by rw [← hu]; abel⟩

theorem sub_mem_Zr {K : Set X} {j : ℕ} {a b : Cn X j} (ha : a ∈ Zr X K j) (hb : b ∈ Zr X K j) :
    a - b ∈ Zr X K j := Submodule.sub_mem _ ha hb

def Up (pr : V →L[ℝ] W) (t : V →L[ℝ] ℝ) : Set V := {p | pr p ≠ 0 ∨ 0 < t p}

theorem isOpen_Up (pr : V →L[ℝ] W) (t : V →L[ℝ] ℝ) : IsOpen (Up pr t) :=
  (isOpen_ne.preimage pr.continuous).union (isOpen_lt continuous_const t.continuous)

theorem Up_bounds {pr : V →L[ℝ] W} {t : V →L[ℝ] ℝ} {q : V} (hq : pr q = 0) (ht : t q = 1) {j : ℕ}
    {z : Cn V j} (hz : z ∈ Ch (Up pr t) j) {w : Cn V (j + 1)} (e : z = bd V j w) :
    ∃ w' ∈ Ch (Up pr t) (j + 1), z = bd V j w' := by
  refine bounds_in (q := q) (Or.inr (by rw [ht]; exact one_pos)) (contr q) (contr_zero q)
    (contr_one q) ?_ hz e
  intro r p hp
  have h1 : pr (contr q (r, p)) = (1 - (r : ℝ)) • pr p := by simp [contr, hq]
  have h2 : t (contr q (r, p)) = (1 - (r : ℝ)) * t p + r := by simp [contr, ht]
  have h3 := r.2.1
  have h4 := r.2.2
  rcases h4.lt_or_eq with h5 | h5
  · rcases hp with hp | hp
    · left
      rw [h1]
      exact smul_ne_zero (by linarith) hp
    · right
      rw [h2]
      have := mul_pos (sub_pos.2 h5) hp
      linarith
  · right
    rw [h2, h5]; norm_num

structure Split (pr : V →L[ℝ] W) (t : V →L[ℝ] ℝ) (u : W →L[ℝ] V) (q : V) : Prop where
  pr_q : pr q = 0
  t_q : t q = 1
  pr_u : ∀ x, pr (u x) = x
  t_u : ∀ x, t (u x) = 0
  eq : ∀ p, p = u (pr p) + t p • q

theorem Split.union {pr : V →L[ℝ] W} {t : V →L[ℝ] ℝ} {u : W →L[ℝ] V} {q : V}
    (S : Split pr t u q) : Up pr t ∪ Up pr (-t) = {(0 : V)}ᶜ := by
  ext p
  simp only [Up, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff,
    neg_apply, Left.neg_pos_iff]
  constructor
  · rintro ((h | h) | (h | h)) rfl <;> simp at h
  · intro hp
    by_cases h1 : pr p = 0
    · have h2 : t p ≠ 0 := by
        intro h2
        apply hp
        rw [S.eq p, h1, h2]; simp
      rcases lt_or_gt_of_ne h2 with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h1)

theorem inter_ne {pr : V →L[ℝ] W} {t : V →L[ℝ] ℝ} {p : V} (h : p ∈ Up pr t ∩ Up pr (-t)) :
    pr p ≠ 0 := by
  intro h0
  rcases h with ⟨h1 | h1, h2 | h2⟩
  · exact h1 h0
  · exact h1 h0
  · exact h2 h0
  · rw [neg_apply] at h2; linarith

def cpr (pr : V →L[ℝ] W) : C(V, W) := ⟨pr, pr.continuous⟩

def Rl (pr : V →L[ℝ] W) (t : V →L[ℝ] ℝ) (j : ℕ) (z : Cn V (j + 1)) (y : Cn W j) : Prop :=
  ∃ a ∈ Ch (Up pr t) j, ∃ b ∈ Ch (Up pr (-t)) j, ∃ w ∈ Ch (Up pr t ∪ Up pr (-t)) (j + 1),
    bd V j z = a + b + bd V j w ∧ y = push (cpr pr) j a

theorem Rl_sub {pr : V →L[ℝ] W} {t : V →L[ℝ] ℝ} {j : ℕ} {z z' : Cn V (j + 1)} {y y' : Cn W j}
    (h : Rl pr t j z y) (h' : Rl pr t j z' y') : Rl pr t j (z - z') (y - y') := by
  obtain ⟨a, ha, b, hb, w, hw, e, rfl⟩ := h
  obtain ⟨a', ha', b', hb', w', hw', e', rfl⟩ := h'
  refine ⟨a - a', Submodule.sub_mem _ ha ha', b - b', Submodule.sub_mem _ hb hb', w - w',
    Submodule.sub_mem _ hw hw', ?_, (map_sub _ _ _).symm⟩
  rw [map_sub, map_sub, e, e']; abel

theorem Rl_total (h : SmallSimplices) {pr : V →L[ℝ] W} {t : V →L[ℝ] ℝ} {u : W →L[ℝ] V} {q : V}
    (S : Split pr t u q) {j : ℕ} {z : Cn V (j + 1)} (hz : z ∈ Zr V {0} (j + 1)) :
    ∃ y ∈ Zr W {0} j, Rl pr t j z y := by
  have hz' : bd V j z ∈ Ch (Up pr t ∪ Up pr (-t)) j := by rw [S.union]; exact hz
  obtain ⟨a, ha, b, hb, w, hw, e⟩ := small1 h (isOpen_Up pr t) (isOpen_Up pr (-t)) hz' (bdp_bd _ _)
  refine ⟨push (cpr pr) j a, ?_, a, ha, b, hb, w, hw, e, rfl⟩
  have e1 : bdp V j a = -bdp V j b := by
    have := congrArg (bdp V j) e
    rw [bdp_bd, map_add, map_add, bdp_bd, add_zero] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h1 : bdp V j a ∈ Ch (Up pr t ∩ Up pr (-t)) (j - 1) :=
    Ch_inter (bdp_mem ha) (by rw [e1]; exact Submodule.neg_mem _ (bdp_mem hb))
  change bdp W j (push (cpr pr) j a) ∈ Ch {(0 : W)}ᶜ (j - 1)
  rw [← push_bdp]
  exact push_mem (cpr pr) (T := {(0 : W)}ᶜ) (fun p hp => inter_ne hp) h1

theorem Rl_back (h : SmallSimplices) {pr : V →L[ℝ] W} {t : V →L[ℝ] ℝ} {u : W →L[ℝ] V} {q : V}
    (S : Split pr t u q) {j : ℕ} {z : Cn V (j + 1)} {y : Cn W j} (hR : Rl pr t j z y)
    (hz : z ∈ Br V {0} (j + 1)) : y ∈ Br W {0} j := by
  obtain ⟨a, ha, b, hb, w, hw, e, rfl⟩ := hR
  obtain ⟨x, c, hc, rfl⟩ := mem_Br.1 hz
  rw [← S.union] at hc
  rw [map_add, bd_bd, zero_add] at e
  have e1 : a + b = bd V j (c - w) := by rw [map_sub, e]; abel
  obtain ⟨a', ha', b', hb', e2⟩ := small2 h (isOpen_Up pr t) (isOpen_Up pr (-t)) ha hb
    (Submodule.sub_mem _ hc hw) e1
  rw [map_add] at e2
  have e3 : a - bd V j a' = -(b - bd V j b') := by
    rw [← sub_eq_zero]
    have : a - bd V j a' - -(b - bd V j b') = (a + b) - (bd V j a' + bd V j b') := by abel
    rw [this, e2, sub_self]
  have h1 : a - bd V j a' ∈ Ch (Up pr t ∩ Up pr (-t)) j :=
    Ch_inter (Submodule.sub_mem _ ha (bd_mem ha'))
      (by rw [e3]; exact Submodule.neg_mem _ (Submodule.sub_mem _ hb (bd_mem hb')))
  refine mem_Br.2 ⟨push (cpr pr) _ a', push (cpr pr) j (a - bd V j a'),
    push_mem (cpr pr) (T := {(0 : W)}ᶜ) (fun p hp => inter_ne hp) h1, ?_⟩
  rw [map_sub, push_bd]; abel

theorem Rl_forth {pr : V →L[ℝ] W} {t : V →L[ℝ] ℝ} {u : W →L[ℝ] V} {q : V}
    (S : Split pr t u q) {j : ℕ} {z : Cn V (j + 1)} {y : Cn W j} (hR : Rl pr t j z y)
    (hy : y ∈ Br W {0} j) : z ∈ Br V {0} (j + 1) := by
  obtain ⟨a, ha, b, hb, w, hw, e, rfl⟩ := hR
  obtain ⟨y1, c, hc, e1⟩ := mem_Br.1 hy
  let s : C(W, V) := ⟨fun x => u x + q, by fun_prop⟩
  let H : C(unitInterval × V, V) :=
    ⟨fun p => u (pr p.2) + ((1 - (p.1 : ℝ)) * t p.2 + p.1) • q, by fun_prop⟩
  have H0 : ∀ x, H (0, x) = ContinuousMap.id V x := fun x => by
    simpa [H] using (S.eq x).symm
  have H1 : ∀ x, H (1, x) = (s.comp (cpr pr)) x := fun x => by simp [H, s, cpr]
  have HS : ∀ r, ∀ x ∈ Up pr t ∩ Up pr (-t), H (r, x) ∈ Up pr t ∩ Up pr (-t) := by
    intro r x hx
    have h1 : pr (H (r, x)) = pr x := by simp [H, S.pr_u, S.pr_q]
    have h2 := inter_ne hx
    rw [← h1] at h2
    exact ⟨Or.inl h2, Or.inl h2⟩
  have hs : ∀ x ∈ ({0}ᶜ : Set W), s x ∈ Up pr t ∩ Up pr (-t) := by
    intro x hx
    have h1 : pr (s x) = x := by simp [s, S.pr_u, S.pr_q]
    have h2 : pr (s x) ≠ 0 := by rw [h1]; exact hx
    exact ⟨Or.inl h2, Or.inl h2⟩
  have claim : ∃ g ∈ Ch (Up pr t ∩ Up pr (-t)) j, ∃ x, a - g = bd V j x := by
    cases j with
    | zero =>
      obtain ⟨k, ek⟩ := htpy H _ _ H0 H1 (bdp_zero a)
      rw [push_id, push_comp, e1, map_add, push_bd] at ek
      refine ⟨push s 0 c, push_mem s hs hc, push s _ y1 + k, ?_⟩
      rw [map_add]; nth_rewrite 1 [ek]; abel
    | succ i =>
      have e2 : bd V i a = -bd V i b := by
        have := congrArg (bd V i) e
        rw [bd_bd, map_add, map_add, bd_bd, add_zero] at this
        exact eq_neg_of_add_eq_zero_left this.symm
      have h1 : bd V i a ∈ Ch (Up pr t ∩ Up pr (-t)) i :=
        Ch_inter (bd_mem ha) (by rw [e2]; exact Submodule.neg_mem _ (bd_mem hb))
      obtain ⟨k, hk, ek⟩ := htpy_on H _ _ H0 H1 HS h1 (bdp_bd _ _)
      rw [push_id, push_comp, push_bd (cpr pr), e1, map_add, bd_bd, zero_add, push_bd,
        ← map_add] at ek
      obtain ⟨x, hx⟩ := vacyclic (z := a - (push s (i + 1) c + k)) (by rw [map_sub, ← ek, sub_self])
      exact ⟨_, Submodule.add_mem _ (push_mem s hs hc) hk, x, hx⟩
  obtain ⟨g, hg, x, hx⟩ := claim
  obtain ⟨d, hd, ed⟩ := Up_bounds S.pr_q S.t_q
    (Submodule.sub_mem _ ha (Ch_mono Set.inter_subset_left hg)) hx
  have hx' : b + g = bd V j (z - w - x) := by
    rw [map_sub, map_sub, ← hx, e]; abel
  obtain ⟨d', hd', ed'⟩ := Up_bounds (pr := pr) (t := -t) (q := -q) (by rw [map_neg, S.pr_q, neg_zero])
    (by rw [neg_apply, map_neg, S.t_q, neg_neg])
    (Submodule.add_mem _ hb (Ch_mono Set.inter_subset_right hg)) hx'
  have e5 : bd V j (z - (d + d' + w)) = 0 := by
    rw [map_sub, map_add, map_add, ← ed, ← ed', e]; abel
  obtain ⟨v, hv⟩ := vacyclic e5
  refine mem_Br.2 ⟨v, d + d' + w, ?_, by rw [← hv]; abel⟩
  rw [← S.union]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Ch_mono Set.subset_union_left hd)
    (Ch_mono Set.subset_union_right hd')) hw

variable (V) in
def EE (n : ℕ) : Prop :=
  EmbZ (Zr V {0} n : Set (Cn V n)) (Br V {0} n) ∧
    ∀ j, n < j → ∀ z ∈ Zr V {0} j, z ∈ Br V {0} j

theorem EE_step (h : SmallSimplices) {pr : V →L[ℝ] W} {t : V →L[ℝ] ℝ} {u : W →L[ℝ] V} {q : V}
    (S : Split pr t u q) {n : ℕ} (hW : EE W n) : EE V (n + 1) := by
  constructor
  · exact hW.1.transfer (Rl pr t n) (fun a ha b hb => sub_mem_Zr ha hb)
      (fun a ha b hb => sub_mem_Zr ha hb) (Submodule.zero_mem _) (fun _ _ _ _ => Rl_sub)
      (fun z hz => Rl_total h S hz) (fun z _ y _ hR => ⟨Rl_forth S hR, Rl_back h S hR⟩)
  · intro j hj z hz
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨y, hy, hR⟩ := Rl_total h S hz
    exact Rl_forth S hR (hW.2 i (by omega) y hy)

theorem EE_zero [Subsingleton V] : EE V 0 := by
  have hK : ({0}ᶜ : Set V) = ∅ := by
    ext x; simp [Subsingleton.elim x 0]
  have hZ : ∀ {j : ℕ} {z : Cn V j}, z ∈ Zr V {0} j → bdp V j z = 0 := by
    intro j z hz
    have hz : bdp V j z ∈ Ch {(0 : V)}ᶜ (j - 1) := hz
    rw [hK] at hz
    exact Ch_empty hz
  constructor
  · obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_rel V 0
    have hE : EmbZ (Set.univ : Set ((integerHomology 0).obj (TopCat.of V))) {0} := by
      let ε := (TopCat.of V).singularHomology₀ε (ModuleCat.of ℤ ℤ)
      have : PathConnectedSpace (TopCat.of V) := inferInstanceAs (PathConnectedSpace V)
      have hε : IsIso ε := inferInstance
      have hi : Function.Injective ε.hom := ((ModuleCat.mono_iff_injective ε).1 inferInstance)
      refine ⟨fun x => ε.hom x, fun a _ b _ => map_sub ε.hom a b, fun x _ => ?_⟩
      exact ⟨fun hx => hi (hx.trans (map_zero ε.hom).symm), fun hx => by
        rw [Set.mem_singleton_iff.1 hx]; exact map_zero ε.hom⟩
    refine hE.transfer ρ (fun a ha b hb => sub_mem_Zr ha hb) (fun _ _ _ _ => trivial)
      (Submodule.zero_mem _) (fun a h b k => h1 a h b k) ?_ ?_
    · intro z hz
      obtain ⟨h, hh⟩ := h3 z (hZ hz)
      exact ⟨h, trivial, hh⟩
    · intro z _ h _ hh
      rw [Set.mem_singleton_iff, h4 z h hh]
      constructor
      · rintro ⟨w, rfl⟩; exact bd_mem_Br _ w
      · intro hz
        obtain ⟨w, a, ha, rfl⟩ := mem_Br.1 hz
        rw [hK] at ha
        exact ⟨w, by rw [Ch_empty ha, add_zero]⟩
  · intro j hj z hz
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨w, hw⟩ := vacyclic (hZ hz)
    rw [hw]; exact bd_mem_Br _ w

theorem exists_split [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (e : Module.finrank ℝ V = Module.finrank ℝ W + 1) :
    ∃ (pr : V →L[ℝ] W) (t : V →L[ℝ] ℝ) (u : W →L[ℝ] V) (q : V), Split pr t u q := by
  have L : V ≃L[ℝ] (W × ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by rw [Module.finrank_prod, Module.finrank_self, e])
  refine ⟨(ContinuousLinearMap.fst ℝ _ _).comp L.toContinuousLinearMap,
    (ContinuousLinearMap.snd ℝ _ _).comp L.toContinuousLinearMap,
    L.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _), L.symm (0, 1),
    ⟨by simp, by simp, fun x => by simp, fun x => by simp, fun p => ?_⟩⟩
  have h1 : (((L p).1, (0 : ℝ)) + (L p).2 • ((0 : W), (1 : ℝ))) = L p :=
    Prod.ext (by simp) (by simp)
  have h2 : L.symm ((L p).1, (0 : ℝ)) + (L p).2 • L.symm ((0 : W), (1 : ℝ)) = p := by
    rw [← map_smul, ← map_add, h1, L.symm_apply_apply]
  exact h2.symm

theorem EE_model (h : SmallSimplices) (n : ℕ) : EE (Model n) n := by
  induction n with
  | zero => exact EE_zero
  | succ n ih =>
    obtain ⟨pr, t, u, q, S⟩ := exists_split (V := Model (n + 1)) (W := Model n)
      (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin])
    exact EE_step h S ih

omit [NormedSpace ℝ V] in
theorem vanish_at (h : SmallSimplices) {n : ℕ} (hV : EE V n) (y : V) {j : ℕ} (hj : n < j)
    {z : Cn V j} (hz : z ∈ Zr V {y} j) : z ∈ Br V {y} j := by
  let f : C(V, V) := ⟨fun x => x + y, by fun_prop⟩
  have hf : IsOpenEmbedding f := (Homeomorph.addRight y).isOpenEmbedding
  have h0 : f '' {0} = {y} := by rw [Set.image_singleton]; simp [f]
  rw [← h0] at hz ⊢
  obtain ⟨x, hx, hzx⟩ := exc_surj h f hf (by rw [h0]; exact isClosed_singleton) hz
  have := Submodule.add_mem _ hzx (exc_push f hf.injective (hV.2 j hj x hx))
  rwa [sub_add_cancel] at this

def LL (n : ℕ) (K : Set X) : Prop :=
  (∀ j, n < j → ∀ z ∈ Zr X K j, z ∈ Br X K j) ∧
    ∀ y ∈ K, ∀ z ∈ Zr X K n, z ∈ Br X {y} n → z ∈ Br X K n

theorem LL.toVV {n : ℕ} {K : Set X} (h : LL n K) : VV n K := by
  refine ⟨h.1, fun z hz hx => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact Br_empty z
  · exact h.2 y hy z hz (hx y hy)

theorem LL_convex (h : SmallSimplices) {n : ℕ} (hn : 1 ≤ n) (hV : EE V n) {K : Set V}
    (hK : Convex ℝ K) (hb : Bornology.IsBounded K) : LL n K := by
  constructor
  · intro j hj z hz
    rcases K.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact Br_empty z
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact convex_inj hK hb hy hz
        (vanish_at h hV y hj (Zr_anti (Set.singleton_subset_iff.2 hy) hz))
  · intro y hy z hz hzy
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    exact convex_inj hK hb hy hz hzy

end Vector

theorem push_Zr (f : C(X, Y)) (hf : Function.Injective f) {L : Set X} {j : ℕ} {y : Cn X j}
    (hy : y ∈ Zr X L j) : push f j y ∈ Zr Y (f '' L) j := by
  change bdp Y j (push f j y) ∈ Ch (f '' L)ᶜ (j - 1)
  rw [← push_bdp]
  exact push_Ch_compl f hf L hy

theorem point_iff (h : SmallSimplices) [T1Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f)
    {l : X} {j : ℕ} {z : Cn Y j} {y : Cn X j} (hzy : z - push f j y ∈ Br Y {f l} j) :
    y ∈ Br X {l} j ↔ z ∈ Br Y {f l} j := by
  have hl : f '' {l} = {f l} := Set.image_singleton
  constructor
  · intro hy
    have h1 := exc_push f hf.injective hy
    rw [hl] at h1
    have := Submodule.add_mem _ hzy h1
    rwa [sub_add_cancel] at this
  · intro hz
    apply exc_inj h f hf (by rw [hl]; exact isClosed_singleton)
    rw [hl]
    have := Submodule.sub_mem _ hz hzy
    rwa [sub_sub_cancel] at this

theorem LL_push (h : SmallSimplices) [T1Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) {n : ℕ}
    {L : Set X} (hL : IsClosed (f '' L)) (hV : LL n L) : LL n (f '' L) := by
  have key : ∀ {j : ℕ} {z : Cn Y j} {y : Cn X j}, z - push f j y ∈ Br Y (f '' L) j →
      y ∈ Br X L j → z ∈ Br Y (f '' L) j := by
    intro j z y h1 h2
    have := Submodule.add_mem _ h1 (exc_push f hf.injective h2)
    rwa [sub_add_cancel] at this
  refine ⟨fun j hj z hz => ?_, ?_⟩
  · obtain ⟨y, hy, hzy⟩ := exc_surj h f hf hL hz
    exact key hzy (hV.1 j hj y hy)
  · rintro _ ⟨l, hl, rfl⟩ z hz hx
    obtain ⟨y, hy, hzy⟩ := exc_surj h f hf hL hz
    have h2 : z - push f n y ∈ Br Y {f l} n :=
      Br_anti (Set.singleton_subset_iff.2 (Set.mem_image_of_mem f hl)) hzy
    exact key hzy (hV.2 l hl y hy ((point_iff h f hf h2).2 hx))

theorem LL_pull (h : SmallSimplices) (f : C(X, Y)) (hf : IsOpenEmbedding f) {n : ℕ}
    {L : Set X} (hL : IsClosed (f '' L)) (hV : LL n (f '' L)) : LL n L := by
  refine ⟨fun j hj y hy => exc_inj h f hf hL (hV.1 j hj _ (push_Zr f hf.injective hy)),
    fun l hl y hy hx => ?_⟩
  refine exc_inj h f hf hL (hV.2 (f l) (Set.mem_image_of_mem f hl) _ (push_Zr f hf.injective hy) ?_)
  have := exc_push f hf.injective hx
  rwa [Set.image_singleton] at this

section Charts

variable {W : Type} [TopologicalSpace W] {n : ℕ}

def Gd (f : C(W, X)) (g : C(W, Model n)) (B : Set X) : Prop :=
  ∃ L : Set W, B = f '' L ∧ IsCompact (g '' L) ∧ Convex ℝ (g '' L)

variable {f : C(W, X)} {g : C(W, Model n)}

theorem Gd.isCompact (hg : IsOpenEmbedding g) {B : Set X} (hB : Gd f g B) : IsCompact B := by
  obtain ⟨L, rfl, h1, -⟩ := hB
  exact (hg.isEmbedding.isCompact_iff.2 h1).image f.continuous

theorem Gd.inter (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) {A B : Set X} (hA : Gd f g A)
    (hB : Gd f g B) : Gd f g (A ∩ B) := by
  obtain ⟨L, rfl, h1, h2⟩ := hA
  obtain ⟨M, rfl, h3, h4⟩ := hB
  refine ⟨L ∩ M, (Set.image_inter hf.injective).symm, ?_, ?_⟩
  · rw [Set.image_inter hg.injective]; exact h1.inter h3
  · rw [Set.image_inter hg.injective]; exact h2.inter h4

theorem Gd.LL [T2Space X] (h : SmallSimplices) (hn : 1 ≤ n) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) {B : Set X} (hB : Gd f g B) : LL n B := by
  have hc := (hB.isCompact hg).isClosed
  obtain ⟨L, rfl, h1, h2⟩ := hB
  exact LL_push h f hf hc (LL_pull h g hg h1.isClosed
    (LL_convex h hn (EE_model h n) h2 h1.isBounded))

theorem Gd.exists (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) {x : X}
    (hx : x ∈ Set.range f) {O : Set X} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ B, Gd f g B ∧ B ∈ 𝓝 x ∧ B ⊆ O := by
  obtain ⟨w, rfl⟩ := hx
  have h1 : IsOpen (g '' (f ⁻¹' O)) := hg.isOpenMap _ (hO.preimage f.continuous)
  obtain ⟨r, hr, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h1.mem_nhds ⟨w, hxO, rfl⟩)
  have h3 : g '' (g ⁻¹' Metric.closedBall (g w) r) = Metric.closedBall (g w) r := by
    rw [Set.image_preimage_eq_inter_range]
    exact Set.inter_eq_left.2 (h2.trans (Set.image_subset_range _ _))
  refine ⟨f '' (g ⁻¹' Metric.closedBall (g w) r), ⟨_, rfl, ?_, ?_⟩, ?_, ?_⟩
  · rw [h3]; exact isCompact_closedBall _ _
  · rw [h3]; exact convex_closedBall _ _
  · exact hf.isOpenMap.image_mem_nhds
      (g.continuous.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr))
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨v', hv', e⟩ := h2 hv
    rw [← hg.injective e]; exact hv'

theorem VV_chart [T2Space X] (h : SmallSimplices) (hn : 1 ≤ n) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) {K : Set X} (hK : IsCompact K) (hKf : K ⊆ Set.range f) :
    VV n K := by
  have key : ∀ {j : ℕ} {z : Cn X j}, z ∈ Zr X K j → ∃ (t : Finset X) (B : X → Set X),
      (∀ x ∈ t, x ∈ K ∧ Gd f g (B x) ∧ x ∈ B x) ∧ K ⊆ (⋃ x ∈ t, B x) ∧
        z ∈ Zr X (⋃ x ∈ t, B x) j := by
    intro j z hz
    obtain ⟨T, hT, hTK, hzT⟩ := exists_compact_sub (S := Kᶜ) hz
    have h1 : ∀ x : X, ∃ B, x ∈ K → Gd f g B ∧ B ∈ 𝓝 x ∧ B ⊆ Tᶜ := by
      intro x
      by_cases hx : x ∈ K
      · obtain ⟨B, hB⟩ := Gd.exists hf hg (hKf hx) hT.isClosed.isOpen_compl
          (fun hxT => hTK hxT hx)
        exact ⟨B, fun _ => hB⟩
      · exact ⟨∅, fun h => absurd h hx⟩
    choose B hB using h1
    obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover B fun x hx => (hB x hx).2.1
    refine ⟨t, B, fun x hx => ⟨ht x hx, (hB x (ht x hx)).1,
      mem_of_mem_nhds (hB x (ht x hx)).2.1⟩, htK, ?_⟩
    refine Ch_mono (fun y hy hyB => ?_) hzT
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 hyB
    exact (hB x (ht x hx)).2.2 hyx hy
  have hU : ∀ (t : Finset X) (B : X → Set X), (∀ x ∈ t, x ∈ K ∧ Gd f g (B x) ∧ x ∈ B x) →
      VV n (⋃ x ∈ t, B x) := fun t B hB =>
    VV_iUnion h (Gd f g) (fun A hA => ⟨(hA.isCompact hg).isClosed, (hA.LL h hn hf hg).toVV⟩)
      (fun _ _ hA hA' => hA.inter hf hg hA') t B fun x hx => (hB x hx).2.1
  constructor
  · intro j hj z hz
    obtain ⟨t, B, hB, hKB, hzB⟩ := key hz
    exact Br_anti hKB ((hU t B hB).1 j hj z hzB)
  · intro z hz hx
    obtain ⟨t, B, hB, hKB, hzB⟩ := key hz
    refine Br_anti hKB ((hU t B hB).2 z hzB fun y hy => ?_)
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 hy
    refine Br_anti (Set.singleton_subset_iff.2 hyx) (((hB x hxt).2.1.LL h hn hf hg).2 x
      (hB x hxt).2.2 z (Zr_anti (Set.subset_biUnion_of_mem (u := B) hxt) hzB) (hx x (hB x hxt).1))

end Charts

def Chd (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ x : X, ∃ (W : Type) (_ : TopologicalSpace W) (f : C(W, X)) (g : C(W, Model n)),
    IsOpenEmbedding f ∧ IsOpenEmbedding g ∧ x ∈ Set.range f

theorem VV_compact [T2Space X] (h : SmallSimplices) {n : ℕ} (hn : 1 ≤ n) (hX : Chd X n)
    {K : Set X} (hK : IsCompact K) : VV n K := by
  let G : Set X → Prop := fun B => IsCompact B ∧ VV n B ∧ ∀ A, IsCompact A → A ⊆ B → VV n A
  have h1 : ∀ x : X, ∃ B, B ∈ 𝓝 x ∧ IsCompact B ∧ ∀ A, IsCompact A → A ⊆ B → VV n A := by
    intro x
    obtain ⟨W, _, f, g, hf, hg, hx⟩ := hX x
    obtain ⟨B, hB, hBx, -⟩ := Gd.exists hf hg hx isOpen_univ trivial
    refine ⟨B, hBx, hB.isCompact hg, fun A hA hAB => VV_chart h hn hf hg hA (hAB.trans ?_)⟩
    obtain ⟨L, rfl, -⟩ := hB
    exact Set.image_subset_range _ _
  choose B hB1 hB2 hB3 using h1
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover B fun x _ => hB1 x
  have h2 : K = ⋃ x ∈ t, K ∩ B x := by
    rw [← Set.inter_iUnion₂]; exact (Set.inter_eq_left.2 ht).symm
  rw [h2]
  refine VV_iUnion h G (fun A hA => ⟨hA.1.isClosed, hA.2.1⟩) ?_ t _ fun x _ => ?_
  · intro A A' hA hA'
    have hc := hA.1.inter hA'.1
    exact ⟨hc, hA.2.2 _ hc Set.inter_subset_left,
      fun C hC hCA => hA.2.2 C hC (hCA.trans Set.inter_subset_left)⟩
  · have hc := hK.inter (hB2 x)
    exact ⟨hc, hB3 x _ hc Set.inter_subset_right,
      fun C hC hCA => hB3 x C hC (hCA.trans Set.inter_subset_right)⟩

theorem EmbZ_push (h : SmallSimplices) [T1Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) {n : ℕ}
    {x : X} (hE : EmbZ (Zr X {x} n : Set (Cn X n)) (Br X {x} n)) :
    EmbZ (Zr Y {f x} n : Set (Cn Y n)) (Br Y {f x} n) := by
  have hl : f '' {x} = {f x} := Set.image_singleton
  refine hE.transfer (fun z y => z - push f n y ∈ Br Y {f x} n) (fun a ha b hb => sub_mem_Zr ha hb)
    (fun a ha b hb => sub_mem_Zr ha hb) (Submodule.zero_mem _) ?_ ?_ ?_
  · intro a b c d h1 h2
    have := Submodule.sub_mem _ h1 h2
    have e : a - c - push f n (b - d) = a - push f n b - (c - push f n d) := by
      rw [map_sub]; abel
    rw [e]; exact this
  · intro z hz
    have hz : z ∈ Zr Y {f x} n := hz
    rw [← hl] at hz
    obtain ⟨y, hy, hzy⟩ := exc_surj h f hf (by rw [hl]; exact isClosed_singleton) hz
    rw [hl] at hzy
    exact ⟨y, hy, hzy⟩
  · intro z _ y _ hzy
    exact point_iff h f hf hzy

theorem EmbZ_pull (h : SmallSimplices) [T1Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) {n : ℕ}
    {x : X} (hE : EmbZ (Zr Y {f x} n : Set (Cn Y n)) (Br Y {f x} n)) :
    EmbZ (Zr X {x} n : Set (Cn X n)) (Br X {x} n) := by
  refine hE.transfer (fun y z => z = push f n y) (fun a ha b hb => sub_mem_Zr ha hb)
    (fun a ha b hb => sub_mem_Zr ha hb) (Submodule.zero_mem _) ?_ ?_ ?_
  · rintro a _ c _ rfl rfl
    exact (map_sub _ _ _).symm
  · intro y hy
    refine ⟨_, ?_, rfl⟩
    have := push_Zr f hf.injective hy
    rwa [Set.image_singleton] at this
  · rintro y _ _ _ rfl
    exact (point_iff h f hf (by rw [sub_self]; exact Submodule.zero_mem _)).symm

theorem EmbZ_point [T2Space X] (h : SmallSimplices) {n : ℕ} (hX : Chd X n) (x : X) :
    EmbZ (Zr X {x} n : Set (Cn X n)) (Br X {x} n) := by
  obtain ⟨W, _, f, g, hf, hg, w, rfl⟩ := hX x
  apply EmbZ_push h f hf
  apply EmbZ_pull h g hg
  let T : C(Model n, Model n) := ⟨fun x => x + g w, by fun_prop⟩
  have h1 := EmbZ_push h T (Homeomorph.addRight (g w)).isOpenEmbedding (EE_model h n).1
  have h2 : T 0 = g w := zero_add _
  rwa [h2] at h1

theorem point_univ [T2Space X] [ConnectedSpace X] (h : SmallSimplices) {n : ℕ} (hn : 1 ≤ n)
    (hX : Chd X n) {z : Cn X n} (hz : z ∈ Zr X Set.univ n) {x : X} (hx : z ∈ Br X {x} n) (y : X) :
    z ∈ Br X {y} n := by
  have h1 : ∀ x : X, ∃ B ∈ 𝓝 x, ∀ y ∈ B, ∀ y' ∈ B, z ∈ Br X {y} n → z ∈ Br X {y'} n := by
    intro x
    obtain ⟨W, _, f, g, hf, hg, hx⟩ := hX x
    obtain ⟨B, hB, hBx, -⟩ := Gd.exists hf hg hx isOpen_univ trivial
    exact ⟨B, hBx, fun y hy y' hy' hzy => Br_anti (Set.singleton_subset_iff.2 hy')
      ((hB.LL h hn hf hg).2 y hy z (Zr_anti (Set.subset_univ _) hz) hzy)⟩
  have h2 : IsClopen {y | z ∈ Br X {y} n} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · obtain ⟨B, hB, hB'⟩ := h1 x
      exact Filter.mem_of_superset hB fun y hy hy' => hx (hB' y hy x (mem_of_mem_nhds hB) hy')
    · obtain ⟨B, hB, hB'⟩ := h1 x
      exact Filter.mem_of_superset hB fun y hy => hB' x (mem_of_mem_nhds hB) y hy hx
  have h3 := h2.eq_univ ⟨x, hx⟩
  exact (Set.ext_iff.1 h3 y).2 trivial

theorem embeds [T2Space X] [CompactSpace X] [ConnectedSpace X] (h : SmallSimplices) {n : ℕ}
    (hn : 1 ≤ n) (hX : Chd X n) :
    ∃ φ : (integerHomology n).obj (TopCat.of X) →ₗ[ℤ] ℤ, Function.Injective φ := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have h1 : EmbZ (Zr X Set.univ n : Set (Cn X n)) (Br X Set.univ n) := by
    refine (EmbZ_point h hX x).transfer (fun a b => a = b) (fun a ha b hb => sub_mem_Zr ha hb)
      (fun a ha b hb => sub_mem_Zr ha hb) (Submodule.zero_mem _) ?_ ?_ ?_
    · rintro _ _ _ _ rfl rfl; rfl
    · intro z hz; exact ⟨z, Zr_anti (Set.subset_univ _) hz, rfl⟩
    · rintro z hz _ _ rfl
      exact ⟨fun hx => (VV_compact h hn hX isCompact_univ).2 z hz
        fun y _ => point_univ h hn hX hz hx y, fun hx => Br_anti (Set.subset_univ _) hx⟩
  obtain ⟨ρ, h2, h3, h4, h5⟩ := exists_rel X n
  have h6 : EmbZ (Set.univ : Set ((integerHomology n).obj (TopCat.of X))) {0} := by
    refine h1.transfer (fun a b => ρ b a) (fun _ _ _ _ => trivial)
      (fun a ha b hb => sub_mem_Zr ha hb) rfl (fun a b c d => h2 b a d c) ?_ ?_
    · intro c _
      obtain ⟨z, hz, hzc⟩ := h3 c
      refine ⟨z, ?_, hzc⟩
      change bdp X n z ∈ Ch (Set.univ : Set X)ᶜ (n - 1)
      rw [hz]; exact Submodule.zero_mem _
    · intro c _ z _ hzc
      rw [Set.mem_singleton_iff, h5 z c hzc]
      constructor
      · intro hz
        obtain ⟨w, a, ha, rfl⟩ := mem_Br.1 hz
        rw [Set.compl_univ] at ha
        exact ⟨w, by rw [Ch_empty ha, add_zero]⟩
      · rintro ⟨w, rfl⟩; exact bd_mem_Br _ w
  obtain ⟨φ, h7, h8⟩ := h6
  let ψ := AddMonoidHom.ofMapSub φ fun a b => h7 a trivial b trivial
  refine ⟨{ toFun := ψ, map_add' := ψ.map_add, map_smul' := fun c a => ?_ }, fun a b hab => ?_⟩
  · simpa using map_intCast_smul ψ ℤ ℤ c a
  · have h9 : φ a = φ b := hab
    have h10 : φ (a - b) = 0 := by rw [h7 a trivial b trivial, h9, sub_self]
    exact sub_eq_zero.1 ((h8 _ trivial).1 h10)

theorem chd_of_charts {n : ℕ} [ChartedSpace (Model n) X] : Chd X n := by
  intro x
  let e := chartAt (Model n) x
  exact ⟨e.source, inferInstance, inc e.source,
    ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩,
    e.open_source.isOpenEmbedding_subtypeVal, e.isOpenEmbedding_restrict,
    ⟨⟨x, mem_chart_source _ x⟩, rfl⟩⟩

theorem small_rel (h : SmallSimplices) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {j : ℕ}
    {c : Cn X j} (hc : c ∈ Ch (U ∪ V) j) {p q : Cn X (j - 1)} (hp : p ∈ Ch U (j - 1))
    (hq : q ∈ Ch V (j - 1)) (e : p + q = bdp X j c) :
    ∃ a ∈ Ch U j, ∃ b ∈ Ch V j, ∃ w : Cn X (j + 1), c = a + b + bd X j w := by
  have h1 : ∃ a' ∈ Ch U j, ∃ b' ∈ Ch V j, bdp X j (c - (a' + b')) = 0 := by
    cases j with
    | zero => exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, bdp_zero _⟩
    | succ i =>
      obtain ⟨a', ha', b', hb', e2⟩ := small2 (j := i) h hU hV hp hq hc e
      refine ⟨a', ha', b', hb', ?_⟩
      rw [map_sub, ← e, sub_eq_zero]
      exact e2
  obtain ⟨a', ha', b', hb', e1⟩ := h1
  obtain ⟨a, ha, b, hb, w, -, e2⟩ := small1 h hU hV (Submodule.sub_mem _ hc
    (Submodule.add_mem _ (Ch_mono Set.subset_union_left ha')
      (Ch_mono Set.subset_union_right hb'))) e1
  refine ⟨a + a', Submodule.add_mem _ ha ha', b + b', Submodule.add_mem _ hb hb', w, ?_⟩
  calc c = c - (a' + b') + (a' + b') := by abel
    _ = _ := by rw [e2]; abel

theorem glue (h : SmallSimplices) {K L : Set X} (hK : IsClosed K) (hL : IsClosed L) {j : ℕ}
    {x y : Cn X j} (hx : x ∈ Zr X K j) (hy : y ∈ Zr X L j) (hxy : x - y ∈ Br X (K ∩ L) j) :
    ∃ z ∈ Zr X (K ∪ L) j, z - x ∈ Br X K j ∧ z - y ∈ Br X L j := by
  obtain ⟨w, c, hc, e⟩ := mem_Br.1 hxy
  rw [Set.compl_inter] at hc
  have e1 : bdp X j x + -bdp X j y = bdp X j c := by
    rw [← sub_eq_add_neg, ← map_sub, e, map_add, bdp_bd, zero_add]
  obtain ⟨a, ha, b, hb, w', e2⟩ := small_rel h hK.isOpen_compl hL.isOpen_compl hc hx
    (Submodule.neg_mem _ hy) e1
  have e3 : x - a - bd X j (w + w') = y + b := by
    have h1 : x = y + (bd X j w + (a + b + bd X j w')) := by rw [← e2, ← e]; abel
    rw [map_add]; nth_rewrite 1 [h1]; abel
  refine ⟨y + b, ?_, mem_Br.2 ⟨-(w + w'), -a, Submodule.neg_mem _ ha, ?_⟩,
    Ch_mem_Br (by rw [add_sub_cancel_left]; exact hb)⟩
  · change bdp X j (y + b) ∈ Ch (K ∪ L)ᶜ (j - 1)
    rw [Set.compl_union]
    refine Ch_inter ?_ (by rw [map_add]; exact Submodule.add_mem _ hy (bdp_mem hb))
    rw [← e3, map_sub, map_sub, bdp_bd, sub_zero]
    exact Submodule.sub_mem _ hx (bdp_mem ha)
  · rw [← e3, map_neg]; abel

def Sec (n : ℕ) (o : X → Cn X n) (K : Set X) (z : Cn X n) : Prop :=
  z ∈ Zr X K n ∧ ∀ x ∈ K, z - o x ∈ Br X {x} n

theorem Sec.mono {n : ℕ} {o : X → Cn X n} {K L : Set X} (hKL : K ⊆ L) {z : Cn X n}
    (hz : Sec n o L z) : Sec n o K z :=
  ⟨Zr_anti hKL hz.1, fun x hx => hz.2 x (hKL hx)⟩

theorem Sec.unique [T2Space X] (h : SmallSimplices) {n : ℕ} (hn : 1 ≤ n) (hX : Chd X n)
    {o : X → Cn X n} {K : Set X} (hK : IsCompact K) {z z' : Cn X n} (hz : Sec n o K z)
    (hz' : Sec n o K z') : z - z' ∈ Br X K n := by
  refine (VV_compact h hn hX hK).2 _ (sub_mem_Zr hz.1 hz'.1) fun x hx => ?_
  have := Submodule.sub_mem _ (hz.2 x hx) (hz'.2 x hx)
  rwa [sub_sub_sub_cancel_right] at this

theorem Sec.union [T2Space X] (h : SmallSimplices) {n : ℕ} (hn : 1 ≤ n) (hX : Chd X n)
    {o : X → Cn X n} {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) {x y : Cn X n}
    (hx : Sec n o K x) (hy : Sec n o L y) : ∃ z, Sec n o (K ∪ L) z := by
  obtain ⟨z, hz, h1, h2⟩ := glue h hK.isClosed hL.isClosed hx.1 hy.1
    (Sec.unique h hn hX (hK.inter hL) (hx.mono Set.inter_subset_left)
      (hy.mono Set.inter_subset_right))
  refine ⟨z, hz, fun p hp => ?_⟩
  rcases hp with hp | hp
  · have := Submodule.add_mem _ (Br_anti (Set.singleton_subset_iff.2 hp) h1) (hx.2 p hp)
    rwa [sub_add_sub_cancel] at this
  · have := Submodule.add_mem _ (Br_anti (Set.singleton_subset_iff.2 hp) h2) (hy.2 p hp)
    rwa [sub_add_sub_cancel] at this

theorem Sec.exists_compact [T2Space X] (h : SmallSimplices) {n : ℕ} (hn : 1 ≤ n) (hX : Chd X n)
    {o : X → Cn X n} (ho : ∀ x, ∃ U ∈ 𝓝 x, ∃ u, Sec n o U u) {K : Set X} (hK : IsCompact K) :
    ∃ z, Sec n o K z := by
  classical
  have h1 : ∀ x, ∃ B, B ∈ 𝓝 x ∧ IsCompact B ∧ ∃ u, Sec n o B u := by
    intro x
    obtain ⟨U, hU, u, hu⟩ := ho x
    obtain ⟨W, _, f, g, hf, hg, hx⟩ := hX x
    obtain ⟨B, hB, hBx, hBU⟩ := Gd.exists hf hg hx isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
    exact ⟨B, hBx, hB.isCompact hg, u, hu.mono (hBU.trans interior_subset)⟩
  choose B hB1 hB2 hB3 using h1
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover B fun x _ => hB1 x
  have h2 : ∀ s : Finset X, IsCompact (⋃ x ∈ s, B x) ∧ ∃ z, Sec n o (⋃ x ∈ s, B x) z := by
    intro s
    refine ⟨s.isCompact_biUnion fun x _ => hB2 x, ?_⟩
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, Submodule.zero_mem _, fun x hx => ?_⟩
      simp at hx
    | insert i s _ ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨u, hu⟩ := hB3 i
      rw [Finset.set_biUnion_insert]
      exact Sec.union h hn hX (hB2 i) (s.isCompact_biUnion fun x _ => hB2 x) hu hz
  obtain ⟨z, hz⟩ := (h2 t).2
  exact ⟨z, hz.mono ht⟩

theorem mem_Zr_univ {j : ℕ} {z : Cn X j} : z ∈ Zr X Set.univ j ↔ bdp X j z = 0 := by
  constructor
  · intro hz
    have h1 : bdp X j z ∈ Ch (Set.univ : Set X)ᶜ (j - 1) := hz
    rw [Set.compl_univ] at h1
    exact Ch_empty h1
  · intro hz
    change bdp X j z ∈ Ch (Set.univ : Set X)ᶜ (j - 1)
    rw [hz]; exact Submodule.zero_mem _

theorem exists_fundamental_cycle [T2Space X] [CompactSpace X] (h : SmallSimplices) {n : ℕ}
    (hn : 1 ≤ n) (hX : Chd X n) (o : X → Cn X n)
    (ho : ∀ x, ∃ U ∈ 𝓝 x, ∃ u ∈ Zr X U n, ∀ y ∈ U, u - o y ∈ Br X {y} n) :
    ∃ z : Cn X n, bdp X n z = 0 ∧ ∀ x, z - o x ∈ Br X {x} n := by
  obtain ⟨z, hz⟩ := Sec.exists_compact h hn hX (o := o)
    (fun x => by obtain ⟨U, hU, u, hu, hu'⟩ := ho x; exact ⟨U, hU, u, hu, hu'⟩) isCompact_univ
  exact ⟨z, mem_Zr_univ.1 hz.1, fun x => hz.2 x trivial⟩

end TopH

theorem topHomologyEmbeds_of_small (h : SmallSimplices) (n : ℕ) (hn : 1 ≤ n) :
    TopHomologyEmbeds n := by
  intro X hc hcon
  have := X.hausdorff
  exact TopH.embeds h hn TopH.chd_of_charts
end Part5

section Reduction

noncomputable def ClosedOrientedManifold.neg {n : ℕ} (X : ClosedOrientedManifold n) :
    ClosedOrientedManifold n :=
  { X with orientation := X.orientation.trans (LinearEquiv.neg ℤ) }

theorem degree_neg {n : ℕ} (X X₀ : ClosedOrientedManifold n) (f : C(X.Carrier, X₀.Carrier)) :
    degree X.neg X₀ f = - degree X X₀ f := by
  have h : (X.orientation.trans (LinearEquiv.neg ℤ)).symm 1 = - X.orientation.symm 1 := by
    rw [LinearEquiv.symm_apply_eq]
    simp
  change X₀.orientation (((integerHomology n).map (TopCat.ofHom f))
    ((X.orientation.trans (LinearEquiv.neg ℤ)).symm 1)) = _
  rw [h, map_neg, map_neg]
  rfl

theorem degree_id {n : ℕ} (X : ClosedOrientedManifold n) :
    degree X X (ContinuousMap.id _) = 1 := by
  unfold degree
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  exact X.orientation.apply_symm_apply 1

theorem map_fundamental {n : ℕ} (X Y : ClosedOrientedManifold n) (f : C(X.Carrier, Y.Carrier)) :
    ((integerHomology n).map (TopCat.ofHom f)) (X.orientation.symm 1) =
      degree X Y f • Y.orientation.symm 1 := by
  apply Y.orientation.injective
  rw [map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rfl

theorem degree_comp {n : ℕ} (X Y Z : ClosedOrientedManifold n)
    (f : C(X.Carrier, Y.Carrier)) (g : C(Y.Carrier, Z.Carrier)) :
    degree X Z (g.comp f) = degree X Y f * degree Y Z g := by
  have h : ((integerHomology n).map (TopCat.ofHom (g.comp f))) (X.orientation.symm 1) =
      ((integerHomology n).map (TopCat.ofHom g))
        (((integerHomology n).map (TopCat.ofHom f)) (X.orientation.symm 1)) := by
    rw [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp]
    rfl
  change Z.orientation (((integerHomology n).map (TopCat.ofHom (g.comp f)))
    (X.orientation.symm 1)) = _
  rw [h, map_fundamental X Y f, map_zsmul, map_zsmul, smul_eq_mul]
  rfl

def Dominated {n : ℕ} (X₀ : ClosedOrientedManifold n) : Prop :=
  ∃ (X : ClosedOrientedManifold n) (Y : ManifoldData (n - 2)),
    IsSmooth X.toManifoldData ∧ IsSmooth Y ∧
      HasSurfaceFibration X.toManifoldData Y ∧
      ∃ f : C(X.Carrier, X₀.Carrier), 0 < degree X X₀ f

theorem dominated_trans {n : ℕ} (X₁ X₀ : ClosedOrientedManifold n) (g : C(X₁.Carrier, X₀.Carrier))
    (hg : degree X₁ X₀ g ≠ 0) (h : Dominated X₁) : Dominated X₀ := by
  obtain ⟨X, Y, hX, hY, hF, f, hf⟩ := h
  have hd := degree_comp X X₁ X₀ f g
  rcases lt_or_gt_of_ne hg with h | h
  · refine ⟨X.neg, Y, hX, hY, hF, g.comp f, ?_⟩
    have h1 := degree_neg X X₀ (g.comp f)
    have h2 := mul_neg_of_pos_of_neg hf h
    rw [← hd] at h2
    exact (neg_pos.mpr h2).trans_eq h1.symm
  · exact ⟨X, Y, hX, hY, hF, g.comp f, by rw [hd]; exact mul_pos hf h⟩

noncomputable def ManifoldData.transport {n : ℕ} (X : ManifoldData n)
    (X₀ : ClosedOrientedManifold n) (h : X.Carrier ≃ₜ X₀.Carrier) : ClosedOrientedManifold n :=
  { X with
    compact := by have := X₀.compact; exact h.symm.compactSpace
    connected := by have := X₀.connected; exact h.symm.surjective.connectedSpace h.symm.continuous
    orientation := ((integerHomology n).mapIso (TopCat.isoOfHomeo h)).toLinearEquiv.trans
      X₀.orientation }

def euclideanData (m : ℕ) : ManifoldData m where
  Carrier := Model m

theorem euclideanData_smooth (m : ℕ) : IsSmooth (euclideanData m) :=
  instIsManifoldModelSpace (I := 𝓘(ℝ, Model m))

def pointData : ManifoldData (2 - 2) := euclideanData (2 - 2)

theorem subsingleton_model : Subsingleton (Model (2 - 2)) :=
  ⟨fun a b => by ext i; exact Fin.elim0 i⟩

theorem point_fibration (X : ManifoldData 2) [Nonempty X.Carrier] :
    IsSmooth pointData ∧ HasSurfaceFibration X pointData := by
  refine ⟨euclideanData_smooth _, fun _ => (show Model (2 - 2) from 0),
    fun y => ⟨Classical.arbitrary _, subsingleton_model.elim _ _⟩, contMDiff_const,
    fun x v => ⟨0, subsingleton_model.elim _ _⟩⟩

def Carried (n : ℕ) : Prop :=
  ∀ X₀ : ClosedOrientedManifold n, ∃ (X : ManifoldData n) (Y : ManifoldData (n - 2)),
    CompactSpace X.Carrier ∧ ConnectedSpace X.Carrier ∧ IsSmooth X ∧ IsSmooth Y ∧
      HasSurfaceFibration X Y ∧ ∃ (f : C(X.Carrier, X₀.Carrier))
        (c : (integerHomology n).obj (TopCat.of X.Carrier)),
          ((integerHomology n).map (TopCat.ofHom f)) c ≠ 0

theorem equiv_int_of_embeds {M : Type*} [AddCommGroup M] [Module ℤ M] (φ : M →ₗ[ℤ] ℤ)
    (hφ : Function.Injective φ) {c : M} (hc : c ≠ 0) : Nonempty (M ≃ₗ[ℤ] ℤ) := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (LinearMap.range φ)).principal
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h1 : φ c ∈ LinearMap.range φ := ⟨c, rfl⟩
    rw [hd] at h1
    have h2 : φ c = 0 := by simpa using h1
    exact hc (hφ (by rw [h2, map_zero]))
  exact ⟨(LinearEquiv.ofInjective φ hφ).trans ((LinearEquiv.ofEq _ _ hd).trans
    (LinearEquiv.toSpanNonzeroSingleton ℤ ℤ d hd0).symm)⟩

theorem main_of_embeds_of_carried (A : ∀ n, 2 ≤ n → TopHomologyEmbeds n)
    (B : ∀ n, 2 ≤ n → Carried n) : type_of% @OMA.S_mo_8724.main := by
  intro n hn X₀
  obtain ⟨X, Y, hc, hcon, hX, hY, hF, f, c, hfc⟩ := B n hn X₀
  obtain ⟨φ, hφ⟩ := A n hn X hc hcon
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hfc (map_zero _)
  obtain ⟨e⟩ := equiv_int_of_embeds φ hφ hc0
  let X' : ClosedOrientedManifold n := { X with compact := hc, connected := hcon, orientation := e }
  have hd : degree X' X₀ f ≠ 0 := by
    intro h0
    let L : (integerHomology n).obj (TopCat.of X.Carrier) →ₗ[ℤ] ℤ :=
      X₀.orientation.toLinearMap.comp ((integerHomology n).map (TopCat.ofHom f)).hom
    have h1 : L (e.symm 1) = 0 := h0
    have h2 : c = e c • e.symm 1 := by
      apply e.injective
      rw [map_zsmul, LinearEquiv.apply_symm_apply]; simp
    have h3 : L c = 0 := by
      calc L c = L (e c • e.symm 1) := by rw [← h2]
        _ = e c • L (e.symm 1) := map_zsmul _ _ _
        _ = 0 := by rw [h1]; simp
    exact hfc (X₀.orientation.injective (h3.trans (map_zero _).symm))
  exact dominated_trans X' X₀ f hd
    ⟨X', Y, hX, hY, hF, ContinuousMap.id _, by rw [degree_id]; exact one_pos⟩
end Reduction

theorem topHomologyEmbeds (n : ℕ) (hn : 2 ≤ n) : TopHomologyEmbeds n :=
  topHomologyEmbeds_of_small smallSimplices n (by omega)

theorem main_of_carried (B : ∀ n, 2 ≤ n → Carried n) : type_of% @OMA.S_mo_8724.main :=
  main_of_embeds_of_carried topHomologyEmbeds B

namespace TopH

theorem pi_zero_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (η : K.cycles n) :
    (K.homologyπ n).hom η = 0 ↔ ∃ w : K.X (n + 1), (K.d (n + 1) n).hom w = (K.iCycles n).hom η := by
  have hp : (ComplexShape.down ℕ).prev n = n + 1 := ChainComplex.prev ℕ n
  have hi : Function.Injective (K.iCycles n).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have ht : ∀ w, (K.iCycles n).hom ((K.toCycles (n + 1) n).hom w) = (K.d (n + 1) n).hom w :=
    fun w => congrArg (fun g => g.hom w) (K.toCycles_i (n + 1) n)
  have hex := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ (n + 1) n)) (K.homologyIsCokernel (n + 1) n hp)
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex η h
    exact ⟨w, by rw [← ht]; exact congrArg _ hw⟩
  · rintro ⟨w, hw⟩
    have : (K.toCycles (n + 1) n).hom w = η := hi (by rw [ht, hw])
    rw [← this]
    exact congrArg (fun g => g.hom w) (K.toCycles_comp_homologyπ (n + 1) n)

theorem exists_cycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (z : K.X n)
    (hz : (K.d n (n - 1)).hom z = 0) : ∃ η : K.cycles n, (K.iCycles n).hom η = z := by
  have hn : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => exact ChainComplex.next_nat_zero
    | succ i => exact ChainComplex.next_nat_succ i
  have hex := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk _ _ (K.iCycles_d n (n - 1))) (K.cyclesIsKernel n (n - 1) hn)
  exact (ShortComplex.moduleCat_exact_iff _).1 hex z hz

theorem map_pi_zero_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (n : ℕ) (η : (chains.obj (TopCat.of X)).cycles n) :
    ((integerHomology n).map (TopCat.ofHom f)).hom
        (((chains.obj (TopCat.of X)).homologyπ n).hom η) = 0 ↔
      ∃ w, bd Y n w = push f n (((chains.obj (TopCat.of X)).iCycles n).hom η) := by
  have h1 : ((integerHomology n).map (TopCat.ofHom f)).hom
        (((chains.obj (TopCat.of X)).homologyπ n).hom η) =
      ((chains.obj (TopCat.of Y)).homologyπ n).hom
        ((HomologicalComplex.cyclesMap (chains.map (TopCat.ofHom f)) n).hom η) :=
    congrArg (fun g => g.hom η)
      (HomologicalComplex.homologyπ_naturality (chains.map (TopCat.ofHom f)) n)
  have h2 : ((chains.obj (TopCat.of Y)).iCycles n).hom
        ((HomologicalComplex.cyclesMap (chains.map (TopCat.ofHom f)) n).hom η) =
      push f n (((chains.obj (TopCat.of X)).iCycles n).hom η) :=
    congrArg (fun g => g.hom η)
      (HomologicalComplex.cyclesMap_i (chains.map (TopCat.ofHom f)) n)
  rw [h1]
  exact (pi_zero_iff (chains.obj (TopCat.of Y)) n _).trans
    ⟨fun ⟨w, hw⟩ => ⟨w, hw.trans h2⟩, fun ⟨w, hw⟩ => ⟨w, hw.trans h2.symm⟩⟩

theorem P_off {X : Type} [TopologicalSpace X] {S : Set X} {j : ℕ} {z : Cn X j}
    (h : z ∈ Ch Sᶜ j) : P S j z = 0 := by
  obtain ⟨y, rfl⟩ := h
  have h1 : (inc Sᶜ) ⁻¹' S = ∅ := Set.eq_empty_of_forall_notMem fun x hx => x.2 hx
  rw [P_push, h1, Ch_empty (P_mem ∅ j y), map_zero]

theorem P_bdp {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsClopen S) (j : ℕ) (z : Cn X j) :
    bdp X j (P S j z) = P S (j - 1) (bdp X j z) := by
  have := lin_ext ((bdp X j).comp (P S j)) ((P S (j - 1)).comp (bdp X j)) (fun σ => by
    simp only [LinearMap.comp_apply]
    by_cases h : ∀ t, σ t ∈ S
    · rw [P_pos σ h, P_eq (bdp_mem (gen_mem σ S h))]
    · have h' : ∀ t, σ t ∈ Sᶜ := by
        push Not at h
        obtain ⟨t, ht⟩ := h
        have hc : IsClopen (σ ⁻¹' Sᶜ) := hS.compl.preimage σ.continuous
        have : PreconnectedSpace (Dl j) :=
          Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
        intro s
        have h2 := hc.eq_univ ⟨t, ht⟩
        exact (h2.symm ▸ Set.mem_univ s : s ∈ σ ⁻¹' Sᶜ)
      rw [P_neg σ h, map_zero, P_off (bdp_mem (gen_mem σ _ h'))])
  exact LinearMap.congr_fun this z

theorem sum_components {X : Type} [TopologicalSpace X] [Fintype (ConnectedComponents X)] (j : ℕ)
    (z : Cn X j) :
    ∑ q : ConnectedComponents X, P (ConnectedComponents.mk ⁻¹' {q}) j z = z := by
  classical
  have := lin_ext (∑ q : ConnectedComponents X, P (ConnectedComponents.mk ⁻¹' {q}) j)
    LinearMap.id (fun σ => by
      have : PreconnectedSpace (Dl j) :=
        Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
      let t0 : Dl j := Classical.choice inferInstance
      have hq : ∀ t, ConnectedComponents.mk (σ t) = ConnectedComponents.mk (σ t0) := fun t =>
        ConnectedComponents.coe_eq_coe'.2
          ((isPreconnected_range σ.continuous).subset_connectedComponent ⟨t0, rfl⟩ ⟨t, rfl⟩)
      rw [LinearMap.sum_apply, Finset.sum_eq_single (ConnectedComponents.mk (σ t0))]
      · rw [P_pos (S := ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (σ t0)}) σ hq]; rfl
      · intro q _ hne
        exact P_neg (S := ConnectedComponents.mk ⁻¹' {q}) σ fun h => hne (h t0).symm
      · intro h; exact absurd (Finset.mem_univ _) h)
  have h2 := LinearMap.congr_fun this z
  rwa [LinearMap.sum_apply] at h2

theorem exists_component {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [LocallyConnectedSpace X] (f : C(X, Y)) (n : ℕ) (c : (integerHomology n).obj (TopCat.of X))
    (hc : ((integerHomology n).map (TopCat.ofHom f)) c ≠ 0) :
    ∃ (x : X) (c' : (integerHomology n).obj (TopCat.of (connectedComponent x))),
      ((integerHomology n).map (TopCat.ofHom (f.comp (inc (connectedComponent x))))) c' ≠ 0 := by
  classical
  have : Finite (ConnectedComponents X) := inferInstance
  have := Fintype.ofFinite (ConnectedComponents X)
  obtain ⟨η, rfl⟩ := (ModuleCat.epi_iff_surjective ((chains.obj (TopCat.of X)).homologyπ n)).1
    inferInstance c
  have hη : bdp X n (((chains.obj (TopCat.of X)).iCycles n).hom η) = 0 :=
    congrArg (fun g => g.hom η) ((chains.obj (TopCat.of X)).iCycles_d n (n - 1))
  set z := ((chains.obj (TopCat.of X)).iCycles n).hom η with hz
  by_contra hcon
  push Not at hcon
  apply hc
  refine (map_pi_zero_iff f n η).2 ?_
  have key : ∀ q : ConnectedComponents X,
      ∃ w, bd Y n w = push f n (P (ConnectedComponents.mk ⁻¹' {q}) n z) := by
    intro q
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    have hS : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set X)
        = connectedComponent x := connectedComponents_preimage_singleton
    have hcl : IsClopen (connectedComponent x) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    rw [hS]
    obtain ⟨y, hy⟩ := P_mem (connectedComponent x) n z
    have hy0 : bdp _ n y = 0 := by
      apply push_inj (inc (connectedComponent x)) (inj_inc _)
      rw [push_bdp, hy, P_bdp hcl, hη, map_zero, map_zero]
    obtain ⟨ζ, hζ⟩ := exists_cycle (chains.obj (TopCat.of (connectedComponent x))) n y hy0
    obtain ⟨w, hw⟩ := (map_pi_zero_iff (f.comp (inc (connectedComponent x))) n ζ).1
      (hcon x _)
    refine ⟨w, ?_⟩
    rw [hw, hζ, push_comp, hy]
  choose w hw using key
  refine ⟨∑ q, w q, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun q _ => hw q, ← map_sum, sum_components]

end TopH

section Components
open TopologicalSpace Topology

theorem hasMFDerivAt_val {k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model k) M]
    (U : Opens M) (x : U) :
    HasMFDerivAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) (Subtype.val : U → M) x
      (ContinuousLinearMap.id ℝ (Model k)) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h1 := U.chartAt_subtype_val_symm_eventuallyEq (H := Model k) (x := x)
  have h2 : (chartAt (Model k) x.1) ∘ (chartAt (Model k) x.1).symm
      =ᶠ[𝓝 (chartAt (Model k) x.1 x.1)] id :=
    (chartAt (Model k) x.1).eventually_right_inverse' (mem_chart_source _ _)
  have h3 : writtenInExtChartAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) x (Subtype.val : U → M)
      =ᶠ[𝓝 (chartAt (Model k) x.1 x.1)] id := by
    filter_upwards [h1, h2] with y hy hy2
    rw [← hy2]
    exact congrArg (chartAt (Model k) x.1) hy.symm
  have h4 : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) x (Subtype.val : U → M))
      (ContinuousLinearMap.id ℝ (Model k)) (chartAt (Model k) x.1 x.1) :=
    (hasFDerivAt_id _).congr_of_eventuallyEq h3
  exact h4.hasFDerivWithinAt

theorem isOpenMap_of_surjective_mfderiv {a b : ℕ} {M N : Type} [TopologicalSpace M]
    [ChartedSpace (Model a) M] [TopologicalSpace N] [ChartedSpace (Model b) N] {p : M → N}
    (hp : ContMDiff 𝓘(ℝ, Model a) 𝓘(ℝ, Model b) ∞ p)
    (hs : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, Model a) 𝓘(ℝ, Model b) p x)) : IsOpenMap p := by
  rw [isOpenMap_iff_nhds_le]
  intro x
  let φ := chartAt (Model a) x
  let ψ := chartAt (Model b) (p x)
  let g : Model a → Model b := ψ ∘ p ∘ φ.symm
  have hx : x ∈ φ.source := mem_chart_source _ x
  have hy : p x ∈ ψ.source := mem_chart_source _ (p x)
  have hφ : φ.symm (φ x) = x := φ.left_inv hx
  have hg : ContDiffAt ℝ ∞ g (φ x) := by
    have := (contMDiffAt_iff.1 (hp x)).2
    have h2 := this.contDiffAt (by simp)
    exact h2
  have hd : mfderiv 𝓘(ℝ, Model a) 𝓘(ℝ, Model b) p x = fderiv ℝ g (φ x) := by
    have h := (hp x).mdifferentiableAt (by simp)
    rw [h.mfderiv]
    simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    rfl
  have h1 : Filter.map g (𝓝 (φ x)) = 𝓝 (g (φ x)) := by
    refine (hg.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj ?_
    rw [LinearMap.range_eq_top]
    have := hs x
    rw [hd] at this
    exact this
  have hgx : g (φ x) = ψ (p x) := by
    change ψ (p (φ.symm (φ x))) = _
    rw [hφ]
  have h2 : Filter.map ψ.symm (𝓝 (ψ (p x))) = 𝓝 (p x) := ψ.symm_map_nhds_eq hy
  have h3 : Filter.map φ.symm (𝓝 (φ x)) = 𝓝 x := φ.symm_map_nhds_eq hx
  have hc : ContinuousAt (p ∘ φ.symm) (φ x) := by
    refine ContinuousAt.comp ?_ (φ.continuousAt_symm (φ.map_source hx))
    exact hp.continuous.continuousAt
  have h4 : ψ.symm ∘ g =ᶠ[𝓝 (φ x)] p ∘ φ.symm := by
    have : ∀ᶠ y in 𝓝 (φ x), (p ∘ φ.symm) y ∈ ψ.source := by
      apply hc.eventually_mem
      change ψ.source ∈ 𝓝 (p (φ.symm (φ x)))
      rw [hφ]
      exact ψ.open_source.mem_nhds hy
    filter_upwards [this] with y hy'
    exact ψ.left_inv hy'
  calc 𝓝 (p x) = Filter.map ψ.symm (Filter.map g (𝓝 (φ x))) := by rw [h1, hgx, h2]
    _ = Filter.map (p ∘ φ.symm) (𝓝 (φ x)) := by rw [Filter.map_map]; exact Filter.map_congr h4
    _ = Filter.map p (𝓝 x) := by rw [← Filter.map_map, h3]
    _ ≤ Filter.map p (𝓝 x) := le_rfl

noncomputable def ManifoldData.restrict {k : ℕ} (X : ManifoldData k) (U : Opens X.Carrier) : ManifoldData k :=
  letI := X.hausdorff
  letI := X.secondCountable
  { Carrier := U }

theorem restrict_smooth {k : ℕ} (X : ManifoldData k) (U : Opens X.Carrier) (h : IsSmooth X) :
    IsSmooth (X.restrict U) := by
  have : IsManifold 𝓘(ℝ, Model k) ∞ X.Carrier := h
  change IsManifold 𝓘(ℝ, Model k) ∞ U
  infer_instance

theorem restrict_fibration {n : ℕ} (X : ManifoldData n) (Y : ManifoldData (n - 2))
    (hF : HasSurfaceFibration X Y) (U : Opens X.Carrier) :
    ∃ V : Opens Y.Carrier, HasSurfaceFibration (X.restrict U) (Y.restrict V) := by
  obtain ⟨p, -, hp, hs⟩ := hF
  let V : Opens Y.Carrier := ⟨p '' U, isOpenMap_of_surjective_mfderiv hp hs _ U.2⟩
  let q : U → V := fun x => ⟨p x, x, x.2, rfl⟩
  have hq : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model (n - 2)) ∞ q := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hp.comp contMDiff_subtype_val
  refine ⟨V, q, ?_, hq, fun x => ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · have h1 : HasMFDerivAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model (n - 2)) q x
        (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model (n - 2)) q x) :=
      (hq.mdifferentiable (by simp) x).hasMFDerivAt
    have h2 := (hasMFDerivAt_val V (q x)).comp x h1
    have h3 := ((hp.mdifferentiable (by simp) x.1).hasMFDerivAt).comp x (hasMFDerivAt_val U x)
    have h4 := hasMFDerivAt_unique h2 h3
    intro v
    obtain ⟨u, hu⟩ := hs x.1 v
    exact ⟨u, (DFunLike.congr_fun h4 u).trans hu⟩

end Components

theorem carried_of_disconnected {n : ℕ}
    (H : ∀ X₀ : ClosedOrientedManifold n, ∃ (X : ManifoldData n) (Y : ManifoldData (n - 2)),
      CompactSpace X.Carrier ∧ IsSmooth X ∧ IsSmooth Y ∧ HasSurfaceFibration X Y ∧
        ∃ (f : C(X.Carrier, X₀.Carrier)) (c : (integerHomology n).obj (TopCat.of X.Carrier)),
          ((integerHomology n).map (TopCat.ofHom f)) c ≠ 0) : Carried n := by
  intro X₀
  obtain ⟨X, Y, hc, hX, hY, hF, f, c, hfc⟩ := H X₀
  have : LocallyConnectedSpace X.Carrier :=
    ChartedSpace.locallyConnectedSpace (Model n) X.Carrier
  obtain ⟨x, c', hc'⟩ := TopH.exists_component f n c hfc
  let U : TopologicalSpace.Opens X.Carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  obtain ⟨V, hV⟩ := restrict_fibration X Y hF U
  refine ⟨X.restrict U, Y.restrict V, ?_, ?_, restrict_smooth X U hX, restrict_smooth Y V hY, hV,
    f.comp (TopH.inc (connectedComponent x)), c', hc'⟩
  · exact isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  · exact Subtype.connectedSpace isConnected_connectedComponent

end OMA.S_mo_8724

section Part6
open Finset

namespace Helper6

section Polytope

variable {α : Type*} [DecidableEq α]

noncomputable def lam (x : α → ℝ) (B : Finset α) : ℝ := ∑ i ∈ B, x i - (B.card : ℝ) ^ 2

theorem card_split (A B : Finset α) :
    (A.card : ℝ) = (A \ B).card + (A ∩ B).card ∧ (B.card : ℝ) = (B \ A).card + (A ∩ B).card ∧
      ((A ∪ B).card : ℝ) = (A \ B).card + (B \ A).card + (A ∩ B).card := by
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  have h3 := card_union_add_card_inter A B
  rw [inter_comm B A] at h2
  refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> omega

theorem lam_add (x : α → ℝ) (A B : Finset α) :
    lam x A + lam x B
      = lam x (A ∪ B) + lam x (A ∩ B) + 2 * ((A \ B).card : ℝ) * ((B \ A).card : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := card_split A B
  have h := sum_union_inter (s₁ := A) (s₂ := B) (f := x)
  unfold lam
  rw [h1, h2, h3]
  linear_combination -h

theorem one_le_card_sdiff {β : Type*} [DecidableEq β] {A B : Finset β} (h : ¬ A ⊆ B) :
    (1 : ℝ) ≤ ((A \ B).card : ℝ) := by
  have : (A \ B).Nonempty := by
    rw [nonempty_iff_ne_empty]
    exact fun h' => h (sdiff_eq_empty_iff_subset.mp h')
  exact_mod_cast this.card_pos

variable [Fintype α]

structure IsWall (c : Finset (Finset α)) : Prop where
  ne : c.Nonempty
  chain : ∀ A ∈ c, ∀ B ∈ c, A ⊆ B ∨ B ⊆ A
  proper : ∀ A ∈ c, A.Nonempty ∧ A ≠ univ

noncomputable def ell (δ : ℝ) (x : α → ℝ) (c : Finset (Finset α)) : ℝ :=
  ∑ B ∈ c, lam x B - δ * (c.card : ℝ) ^ 2

theorem ell_add (δ : ℝ) (x : α → ℝ) (c d : Finset (Finset α)) :
    ell δ x c + ell δ x d
      = ell δ x (c ∪ d) + ell δ x (c ∩ d) + 2 * δ * ((c \ d).card : ℝ) * ((d \ c).card : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := card_split c d
  have h := sum_union_inter (s₁ := c) (s₂ := d) (f := lam x)
  unfold ell
  rw [h1, h2, h3]
  linear_combination -h

theorem IsWall.card_le {c : Finset (Finset α)} (hc : IsWall c) : c.card ≤ Fintype.card α := by
  have h : c.card ≤ (Icc 1 (Fintype.card α)).card := by
    refine card_le_card_of_injOn Finset.card ?_ ?_
    · intro A hA
      have := (hc.proper A hA).1.card_pos
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨this, card_le_univ A⟩
    · intro A hA B hB hAB
      rcases hc.chain A hA B hB with h | h
      · exact eq_of_subset_of_card_le h (le_of_eq hAB.symm)
      · exact (eq_of_subset_of_card_le h (le_of_eq hAB)).symm
  simpa using h

theorem near_nested {δ : ℝ} (hδ : 0 < δ) (hδ' : δ * (1 + (Fintype.card α : ℝ) ^ 2) ≤ 1)
    {x : α → ℝ} (h0 : lam x univ = 0) (hx : ∀ c, IsWall c → 0 ≤ ell δ x c)
    {c d : Finset (Finset α)} (hc : IsWall c) (hd : IsWall d)
    (hcd : ell δ x c + ell δ x d < 2 * δ) : c ⊆ d ∨ d ⊆ c := by
  by_contra hn
  push Not at hn
  have hlam : ∀ B : Finset α, 0 ≤ lam x B := by
    intro B
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [lam]
    by_cases hu : B = univ
    · rw [hu, h0]
    have := hx {B} ⟨singleton_nonempty _, by simp, by simpa using ⟨hB, hu⟩⟩
    simp only [ell, sum_singleton, card_singleton, Nat.cast_one, one_pow, mul_one] at this
    linarith
  by_cases hch : ∀ A ∈ c ∪ d, ∀ B ∈ c ∪ d, A ⊆ B ∨ B ⊆ A
  · have h1 : 0 ≤ ell δ x (c ∪ d) := hx _ ⟨hc.ne.mono subset_union_left, hch, fun A hA => by
      rcases mem_union.mp hA with h | h
      · exact hc.proper A h
      · exact hd.proper A h⟩
    have h2 : 0 ≤ ell δ x (c ∩ d) := by
      rcases (c ∩ d).eq_empty_or_nonempty with h | h
      · simp [h, ell]
      · exact hx _ ⟨h, fun A hA B hB => hc.chain A (mem_inter.mp hA).1 B (mem_inter.mp hB).1,
          fun A hA => hc.proper A (mem_inter.mp hA).1⟩
    have h3 := one_le_card_sdiff hn.1
    have h4 := one_le_card_sdiff hn.2
    have h5 := ell_add δ x c d
    have h6 : 1 ≤ ((c \ d).card : ℝ) * ((d \ c).card : ℝ) := one_le_mul_of_one_le_of_one_le h3 h4
    nlinarith
  · push Not at hch
    obtain ⟨A, hA, B, hB, hAB, hBA⟩ := hch
    have key : ∀ A ∈ c, ∀ B ∈ d, ¬ A ⊆ B → ¬ B ⊆ A → False := by
      intro A hA B hB hAB hBA
      have h1 : lam x A ≤ ∑ B ∈ c, lam x B := single_le_sum (fun B _ => hlam B) hA
      have h2 : lam x B ≤ ∑ B ∈ d, lam x B := single_le_sum (fun B _ => hlam B) hB
      have h3 := one_le_mul_of_one_le_of_one_le (one_le_card_sdiff hAB) (one_le_card_sdiff hBA)
      have h4 := lam_add x A B
      have h5 := hlam (A ∪ B)
      have h6 := hlam (A ∩ B)
      have h7 : (c.card : ℝ) ^ 2 ≤ (Fintype.card α : ℝ) ^ 2 := by
        have : (c.card : ℝ) ≤ Fintype.card α := by exact_mod_cast hc.card_le
        gcongr
      have h8 : (d.card : ℝ) ^ 2 ≤ (Fintype.card α : ℝ) ^ 2 := by
        have : (d.card : ℝ) ≤ Fintype.card α := by exact_mod_cast hd.card_le
        gcongr
      have h9 := mul_le_mul_of_nonneg_left h7 hδ.le
      have h10 := mul_le_mul_of_nonneg_left h8 hδ.le
      unfold ell at hcd
      nlinarith
    rcases mem_union.mp hA with h | h <;> rcases mem_union.mp hB with h' | h'
    · exact (hc.chain A h B h').elim hAB hBA
    · exact key A h B h' hAB hBA
    · exact key B h' A h hBA hAB
    · exact (hd.chain A h B h').elim hAB hBA

end Polytope

section Core

theorem list_prod_mul {G C : Type*} [Monoid G] (a b : C → G) (l : List C)
    (h : ∀ c ∈ l, ∀ d ∈ l, Commute (b c) (a d)) :
    (l.map a).prod * (l.map b).prod = (l.map fun c => a c * b c).prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have h1 : Commute (b c) (l.map a).prod := by
      refine Commute.list_prod_right _ _ fun g hg => ?_
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
      exact h c (by simp) d (by simp [hd])
    have ih' := ih fun c hc d hd => h c (by simp [hc]) d (by simp [hd])
    simp only [List.map_cons, List.prod_cons]
    rw [← ih', mul_assoc, ← mul_assoc _ (b c), ← h1.eq]
    simp only [mul_assoc]

variable {C B F : Type*} [Fintype C] [TopologicalSpace B] [TopologicalSpace F]

def factor (h : C → F ≃ₜ F) (i j : C → Bool) (c : C) : F ≃ₜ F := if i c = j c then 1 else h c

noncomputable def change (h : C → F ≃ₜ F) (i j : C → Bool) : F ≃ₜ F :=
  ((univ : Finset C).toList.map (factor h i j)).prod

def side (b : Bool) (t : ℝ) : ℝ := if b then t else -t

theorem abs_lt_of_sides {b b' : Bool} {t η : ℝ} (hb : b ≠ b') (h : -η < side b t)
    (h' : -η < side b' t) : |t| < η := by
  cases b <;> cases b' <;> simp_all [side, abs_lt]

noncomputable def wallCore (y : C → B → ℝ) (hy : ∀ c, Continuous (y c)) {η : ℝ} (hη : 0 < η)
    (h : C → F ≃ₜ F) (h2 : ∀ c, h c * h c = 1)
    (near : ∀ x c d, |y c x| < η → |y d x| < η → Commute (h c) (h d)) :
    FiberBundleCore (C → Bool) B F where
  baseSet i := {x | ∀ c, -η < side (i c) (y c x)}
  isOpen_baseSet i := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun c => isOpen_lt continuous_const ?_
    cases i c
    · exact (hy c).neg
    · exact hy c
  indexAt x c := decide (0 ≤ y c x)
  mem_baseSet_at x c := by
    by_cases hc : 0 ≤ y c x
    · simp only [side, hc, decide_true, if_true]; linarith
    · simp only [side, hc, decide_false, Bool.false_eq_true, if_false]; linarith
  coordChange i j _ := change h i j
  coordChange_self i x _ v := by
    have : change h i i = 1 := by
      unfold change
      apply List.prod_eq_one
      intro g hg
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hg
      simp [factor]
    rw [this]; rfl
  continuousOn_coordChange i j := ((change h i j).continuous.comp continuous_snd).continuousOn
  coordChange_comp i j k x hx v := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    have key : change h j k * change h i j = change h i k := by
      unfold change
      rw [list_prod_mul]
      · congr 1
        refine List.map_congr_left fun c _ => ?_
        unfold factor
        cases hic : i c <;> cases hjc : j c <;> cases hkc : k c <;> simp [h2]
      · intro c _ d _
        unfold factor
        split_ifs with h3 h4 h4
        · exact Commute.one_left _
        · exact Commute.one_left _
        · exact Commute.one_right _
        · exact near x c d (abs_lt_of_sides h3 (hi c) (hj c)) (abs_lt_of_sides h4 (hj d) (hk d))
    rw [← key]; rfl

end Core

section Sheets

variable {S : Type*}

theorem signed_sum_zero {M : Type*} [AddCommGroup M] [Fintype S] (t : Equiv.Perm S)
    (h : t * t = 1) (sgn : S → ℤ) (hs : ∀ s, sgn (t s) = - sgn s) (g : S → M)
    (hg : ∀ s, g (t s) = g s) (h0 : ∀ s, sgn s ≠ 0) : ∑ s, sgn s • g s = 0 := by
  refine Finset.sum_involution (fun s _ => t s) (fun s _ => ?_) (fun s _ _ hts => ?_)
    (fun s _ => mem_univ _) (fun s _ => ?_)
  · rw [hs, hg, neg_smul, add_neg_cancel]
  · have := hs s
    rw [hts] at this
    exact h0 s (by omega)
  · rw [← Equiv.Perm.mul_apply, h]; rfl

end Sheets

section HalfTwist

open Complex

noncomputable def lm (z : ℂ) : ℝ := Real.smoothTransition (9 - normSq z)

noncomputable def ro (t : ℝ) : ℂ := exp (t * I)

theorem ro_add (s t : ℝ) : ro (s + t) = ro s * ro t := by
  unfold ro; rw [← Complex.exp_add]; push_cast; ring_nf

theorem ro_zero : ro 0 = 1 := by simp [ro]

theorem ro_pi : ro Real.pi = -1 := by simp [ro]

theorem normSq_ro (t : ℝ) : normSq (ro t) = 1 := by
  rw [Complex.normSq_eq_norm_sq, ro, Complex.norm_exp_ofReal_mul_I]; norm_num

end HalfTwist

section Flat

open scoped Manifold ContDiff
open Bundle

variable {ι B F EB EF : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace B] [TopologicalSpace F]
  [ChartedSpace EB B] [ChartedSpace EF F]

abbrev flatCharts (Z : FiberBundleCore ι B F) : ChartedSpace (ModelProd EB EF) Z.TotalSpace :=
  @ChartedSpace.comp (ModelProd EB EF) _ (B × F) _ Z.TotalSpace _ (prodChartedSpace EB B EF F)
    (FiberBundle.chartedSpace' (F := F) (E := Z.Fiber))

theorem flat_smooth [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EF) ∞ F]
    (Z : FiberBundleCore ι B F) (g : ι → ι → F → F) (hg : ∀ i j b, Z.coordChange i j b = g i j)
    (hs : ∀ i j, ContMDiff 𝓘(ℝ, EF) 𝓘(ℝ, EF) ∞ (g i j)) :
    @IsManifold ℝ _ (EB × EF) _ _ (ModelProd EB EF) _ (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) ∞ Z.TotalSpace _
      (flatCharts Z) := by
  let _ := flatCharts (EB := EB) (EF := EF) Z
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, c, hc, rfl⟩ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, c', hc', rfl⟩
  have h1 := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) (n := ∞)
    (IsManifold.subset_maximalAtlas hc)
  have h2 := contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) (n := ∞)
    (IsManifold.subset_maximalAtlas hc')
  have h3 : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) ∞
      (fun p : B × F => (p.1, g i j p.2)) := contMDiff_fst.prodMk ((hs i j).comp contMDiff_snd)
  have key : ∀ p : B × F, p.1 ∈ Z.baseSet i ∩ Z.baseSet j →
      (Z.localTriv j) ((Z.localTriv i).toOpenPartialHomeomorph.symm p) = (p.1, g i j p.2) := by
    intro p hp
    rw [Z.localTriv_symm_apply, Z.localTriv_apply]
    refine Prod.ext rfl ?_
    have := Z.coordChange_comp i (Z.indexAt p.1) j p.1 ⟨⟨hp.1, Z.mem_baseSet_at p.1⟩, hp.2⟩ p.2
    simpa only [hg] using this
  have h4 := h2.comp (s := c.target ∩ c.symm ⁻¹' ((fun p : B × F => (p.1, g i j p.2)) ⁻¹' c'.source))
    (h3.comp_contMDiffOn (h1.mono Set.inter_subset_left)) fun _ hx => hx.2
  let o : ModelProd EB EF := ((0 : EB), (0 : EF))
  have h5 := (contMDiffOn_iff.mp h4).2 o o
  refine h5.congr_mono ?_ ?_
  · rintro p ⟨hp, -⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Set.mem_inter_iff, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply] at hp
    have h6 := key (c.symm p) ⟨by simpa using hp.1.2, by
      have := hp.2.1
      simpa [Z.localTriv_symm_apply] using this⟩
    simp only [mfld_simps]
    exact congrArg c' h6
  · rintro p ⟨hp, -⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Set.mem_inter_iff, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply] at hp
    have h6 := key (c.symm p) ⟨by simpa using hp.1.2, by
      have := hp.2.1
      simpa [Z.localTriv_symm_apply] using this⟩
    have h8 := hp.2.2
    change (Z.localTriv j) ((Z.localTriv i).toOpenPartialHomeomorph.symm (c.symm p)) ∈ c'.source at h8
    rw [h6] at h8
    simp only [mfld_simps]
    exact ⟨trivial, ⟨hp.1.1, h8⟩, trivial⟩

theorem flat_hasMFDerivAt (Z : FiberBundleCore ι B F) (x : Z.TotalSpace) :
    letI := flatCharts (EB := EB) (EF := EF) Z
    ContMDiffAt (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) 𝓘(ℝ, EB) ∞ Z.proj x ∧
      HasMFDerivAt (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) 𝓘(ℝ, EB) Z.proj x (ContinuousLinearMap.fst ℝ EB EF) := by
  let _ := flatCharts (EB := EB) (EF := EF) Z
  have hw : ∀ p ∈ (extChartAt (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) x).target,
      writtenInExtChartAt (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) 𝓘(ℝ, EB) x Z.proj p = p.1 := by
    intro p hp
    have hc : chartAt (ModelProd EB EF) x = (Z.localTrivAt x.proj).toOpenPartialHomeomorph.trans
      (chartAt (ModelProd EB EF) ((Z.localTrivAt x.proj) x)) := rfl
    simp only [extChartAt, hc, mfld_simps] at hp
    simp only [writtenInExtChartAt, extChartAt, hc, mfld_simps]
    exact (congrArg (chartAt EB x.proj)
      ((Z.localTrivAt x.proj).proj_symm_apply' hp.2)).trans ((chartAt EB x.proj).right_inv hp.1.1)
  have hn : (extChartAt (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) x).target ∈
      nhds (extChartAt (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) x x) := extChartAt_target_mem_nhds x
  have he : writtenInExtChartAt (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) 𝓘(ℝ, EB) x Z.proj
      =ᶠ[nhds (extChartAt (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) x x)] Prod.fst :=
    Filter.eventually_of_mem hn hw
  constructor
  · rw [contMDiffAt_iff]
    refine ⟨Z.continuous_proj.continuousAt, ?_⟩
    exact (contDiffAt_fst.congr_of_eventuallyEq he).contDiffWithinAt
  · refine ⟨Z.continuous_proj.continuousAt, ?_⟩
    exact (hasFDerivAt_fst.congr_of_eventuallyEq he).hasFDerivWithinAt

theorem flat_t2 [T2Space B] [T2Space F] (Z : FiberBundleCore ι B F) : T2Space Z.TotalSpace := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : Z.proj x = Z.proj y
  · let e := Z.localTriv (Z.indexAt (Z.proj x))
    have hx : x ∈ e.source := (Z.mem_localTriv_source _ _).mpr (Z.mem_baseSet_at _)
    have hy : y ∈ e.source := (Z.mem_localTriv_source _ _).mpr (by
      change Z.proj y ∈ _
      rw [← h]; exact Z.mem_baseSet_at _)
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation fun h' => hxy (e.injOn hx hy h')
    refine ⟨e.source ∩ e ⁻¹' u, e.source ∩ e ⁻¹' v,
      e.toOpenPartialHomeomorph.isOpen_inter_preimage hu,
      e.toOpenPartialHomeomorph.isOpen_inter_preimage hv, ⟨hx, hxu⟩, ⟨hy, hyv⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨-, hz⟩ ⟨-, hz'⟩
    exact Set.disjoint_left.mp huv hz hz'
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation h
    exact ⟨Z.proj ⁻¹' u, Z.proj ⁻¹' v, hu.preimage Z.continuous_proj, hv.preimage Z.continuous_proj,
      hxu, hyv, huv.preimage _⟩

theorem flat_compact [CompactSpace B] [T2Space B] [CompactSpace F] (Z : FiberBundleCore ι B F) :
    CompactSpace Z.TotalSpace := by
  have h : ∀ b : B, ∃ K ∈ nhds b, IsCompact (Z.proj ⁻¹' K) := by
    intro b
    let e := Z.localTriv (Z.indexAt b)
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds
      ((Z.isOpen_baseSet (Z.indexAt b)).mem_nhds (Z.mem_baseSet_at b))
    refine ⟨K, hK, ?_⟩
    have h1 : IsCompact (K ×ˢ (Set.univ : Set F)) := hKc.prod isCompact_univ
    have h2 : K ×ˢ (Set.univ : Set F) ⊆ e.target := by
      rw [e.target_eq]; exact Set.prod_mono hKs subset_rfl
    have h3 := h1.image_of_continuousOn (e.toOpenPartialHomeomorph.continuousOn_symm.mono h2)
    convert h3 using 1
    ext x
    constructor
    · intro hx
      have hxs : x ∈ e.source := e.mem_source.mpr (hKs hx)
      exact ⟨e x, ⟨by rw [e.coe_fst hxs]; exact hx, trivial⟩, e.toOpenPartialHomeomorph.left_inv hxs⟩
    · rintro ⟨p, hp, rfl⟩
      change Z.proj _ ∈ K
      rw [e.proj_symm_apply (h2 hp)]; exact hp.1
  choose K hK hKc using h
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover K fun b _ => hK b
  refine ⟨(s.isCompact_biUnion fun b _ => hKc b).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
  obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (Z.proj x)))
  exact Set.mem_iUnion₂.mpr ⟨b, hb, hxb⟩

end Flat

section Rechart

open scoped Manifold ContDiff
open Bundle OMA.S_mo_8724

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev rechart (L : (E₁ × E₂) ≃L[ℝ] F) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ModelProd E₁ E₂) M] : ChartedSpace F M where
  atlas := (fun e : OpenPartialHomeomorph M (ModelProd E₁ E₂) =>
    e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas (ModelProd E₁ E₂) M
  chartAt x := (chartAt (ModelProd E₁ E₂) x).trans L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ x, rfl⟩

theorem rechart_smooth (L : (E₁ × E₂) ≃L[ℝ] F) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ModelProd E₁ E₂) M] [IsManifold (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ∞ M] :
    @IsManifold ℝ _ F _ _ F _ 𝓘(ℝ, F) ∞ M _ (rechart L M) := by
  let _ := rechart L M
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have h := (contDiffGroupoid ∞ (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂))).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℝ ∞ ((𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ∘ (e.symm.trans e') ∘
      (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)).symm)
      ((𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)).symm ⁻¹' (e.symm.trans e').source) :=
    ContDiffOn.mono h.1 fun p hp => ⟨hp, by simp⟩
  have h2 := L.contDiff.comp_contDiffOn (h1.comp (s := L.symm ⁻¹'
    ((𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)).symm ⁻¹' (e.symm.trans e').source))
    L.symm.contDiff.contDiffOn fun _ hy => hy)
  refine h2.mono ?_
  intro y hy
  have hy1 := hy.1
  simp only [Set.mem_preimage, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, Set.mem_inter_iff] at hy1 ⊢
  simpa using hy1

theorem rechart_contMDiff (L : (E₁ × E₂) ≃L[ℝ] F) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ModelProd E₁ E₂) M] [IsManifold (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ∞ M] :
    letI := rechart L M
    ContMDiff (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, F) ∞ (id : M → M) ∧
      ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ∞ (id : M → M) := by
  let _ := rechart L M
  have := rechart_smooth L M
  constructor
  · intro x
    refine contMDiffAt_iff_target.2 ⟨continuousAt_id, ?_⟩
    exact L.contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (n := ∞) (x := x))
  · intro x
    refine contMDiffAt_iff_target.2 ⟨continuousAt_id, ?_⟩
    have h := L.symm.contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, F)) (n := ∞) (x := x))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    exact (L.symm_apply_apply _).symm

end Rechart

section Final

open scoped Manifold ContDiff
open Bundle OMA.S_mo_8724

theorem flat_fibration {ι : Type} {n : ℕ} (F : ManifoldData 2) (Y : ManifoldData (n - 2))
    (hF : IsSmooth F) (hY : IsSmooth Y) (cF : CompactSpace F.Carrier) (cY : CompactSpace Y.Carrier)
    (nF : Nonempty F.Carrier) (L : (Model (n - 2) × Model 2) ≃L[ℝ] Model n)
    (Z : FiberBundleCore ι Y.Carrier F.Carrier) (g : ι → ι → F.Carrier → F.Carrier)
    (hg : ∀ i j b, Z.coordChange i j b = g i j)
    (hs : ∀ i j, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (g i j)) :
    ∃ (X : ManifoldData n) (_ : X.Carrier ≃ₜ Z.TotalSpace),
      CompactSpace X.Carrier ∧ IsSmooth X ∧ HasSurfaceFibration X Y := by
  have := Y.hausdorff
  have := F.hausdorff
  have : IsManifold 𝓘(ℝ, Model 2) ∞ F.Carrier := hF
  have : IsManifold 𝓘(ℝ, Model (n - 2)) ∞ Y.Carrier := hY
  have hT2 : T2Space Z.TotalSpace := flat_t2 Z
  have hK : CompactSpace Z.TotalSpace := flat_compact Z
  let _ := flatCharts (EB := Model (n - 2)) (EF := Model 2) Z
  have := flat_smooth (EB := Model (n - 2)) (EF := Model 2) Z g hg hs
  let _ := rechart L Z.TotalSpace
  have hX := rechart_smooth L Z.TotalSpace
  obtain ⟨h1, h2⟩ := rechart_contMDiff L Z.TotalSpace
  have : SecondCountableTopology Z.TotalSpace :=
    ChartedSpace.secondCountable_of_sigmaCompact (Model n) Z.TotalSpace
  refine ⟨{ Carrier := Z.TotalSpace }, Homeomorph.refl _, hK, hX, Z.proj, ?_, ?_, ?_⟩
  · exact fun b => ⟨⟨b, nF.some⟩, rfl⟩
  · exact ContMDiff.comp (g := Z.proj) (f := id)
      (fun x => (flat_hasMFDerivAt (EB := Model (n - 2)) (EF := Model 2) Z x).1) h2
  · intro x v
    have hd := (flat_hasMFDerivAt (EB := Model (n - 2)) (EF := Model 2) Z x).2
    have hp : MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model (n - 2)) Z.proj x :=
      (ContMDiff.comp (g := Z.proj) (f := id)
        (fun x => (flat_hasMFDerivAt (EB := Model (n - 2)) (EF := Model 2) Z x).1) h2).mdifferentiableAt
          (by simp)
    have hi := (h1.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have hc := hp.hasMFDerivAt.comp x hi
    have he := hasMFDerivAt_unique hc hd
    exact ⟨_, (DFunLike.congr_fun he ((v, 0) : Model (n - 2) × Model 2))⟩

theorem change_smooth {C F : Type*} [Fintype C] [TopologicalSpace F] [ChartedSpace (Model 2) F]
    (h : C → F ≃ₜ F) (hs : ∀ c, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (h c)) (i j : C → Bool) :
    ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (change h i j) := by
  unfold change
  induction (univ : Finset C).toList with
  | nil => exact contMDiff_id
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons]
    refine ContMDiff.comp (g := factor h i j c) (f := (l.map (factor h i j)).prod) ?_ ih
    unfold factor
    split_ifs
    · exact contMDiff_id
    · exact hs c

theorem core_map {ι B F T : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace T]
    (Z : FiberBundleCore ι B F) (φ : ι → B × F → T)
    (hφ : ∀ i, ContinuousOn (φ i) (Z.baseSet i ×ˢ Set.univ))
    (hc : ∀ i j, ∀ b ∈ Z.baseSet i ∩ Z.baseSet j, ∀ v, φ j (b, Z.coordChange i j b v) = φ i (b, v)) :
    ∃ f : C(Z.TotalSpace, T), ∀ i, ∀ b ∈ Z.baseSet i, ∀ v,
      f ((Z.localTriv i).toOpenPartialHomeomorph.symm (b, v)) = φ i (b, v) := by
  have key : ∀ i, ∀ x : Z.TotalSpace, x.1 ∈ Z.baseSet i →
      φ i (Z.localTriv i x) = φ (Z.indexAt x.1) (x.1, x.2) := fun i x hx => by
    rw [Z.localTriv_apply]
    exact hc _ _ _ ⟨Z.mem_baseSet_at _, hx⟩ _
  refine ⟨⟨fun x => φ (Z.indexAt x.1) (x.1, x.2), ?_⟩, fun i b hb v => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    let i := Z.indexAt x.1
    have hx : x ∈ (Z.localTriv i).source := (Z.mem_localTriv_source _ _).mpr (Z.mem_baseSet_at _)
    have h1 : ContinuousOn (fun x => φ i (Z.localTriv i x)) (Z.localTriv i).source :=
      (hφ i).comp (Z.localTriv i).continuousOn fun x hx => by
        have := (Z.localTriv i).map_source hx
        rwa [(Z.localTriv i).target_eq] at this
    refine (h1.congr fun x hx => (key i x ?_).symm).continuousAt
      ((Z.localTriv i).open_source.mem_nhds hx)
    exact (Z.mem_localTriv_source _ _).mp hx
  · change φ (Z.indexAt b) (b, Z.coordChange i (Z.indexAt b) b v) = _
    exact hc _ _ _ ⟨hb, Z.mem_baseSet_at _⟩ _

end Final

section LevelSet

open scoped Manifold ContDiff
open OMA.S_mo_8724

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem complete_to_equiv {k : ℕ} (hk : Module.finrank ℝ E = Module.finrank ℝ W + k)
    (f : E →L[ℝ] W) (hf : Function.Surjective f) :
    ∃ (P : E →L[ℝ] Model k) (e : E ≃L[ℝ] W × Model k), (e : E →L[ℝ] W × Model k) = f.prod P := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f : E →ₗ[ℝ] W)
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h1
  have h2 : Module.finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] W)) = Module.finrank ℝ (Model k) := by
    rw [finrank_euclideanSpace_fin]; omega
  let eK : LinearMap.ker (f : E →ₗ[ℝ] W) ≃ₗ[ℝ] Model k := LinearEquiv.ofFinrankEq _ _ h2
  obtain ⟨P, hP⟩ := LinearMap.exists_extend (p := LinearMap.ker (f : E →ₗ[ℝ] W)) eK.toLinearMap
  let g : E →ₗ[ℝ] W × Model k := (f : E →ₗ[ℝ] W).prod P
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv1 : f v = 0 := congrArg Prod.fst hv
    have hv2 : P v = 0 := congrArg Prod.snd hv
    have hv3 := LinearMap.congr_fun hP ⟨v, hv1⟩
    have hv4 : eK ⟨v, hv1⟩ = 0 := by
      rw [← hv2]; exact hv3.symm
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff eK).mp hv4)
  have hd : Module.finrank ℝ E = Module.finrank ℝ (W × Model k) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, hk]
  refine ⟨LinearMap.toContinuousLinearMap P,
    (LinearEquiv.ofInjectiveOfFinrankEq g hg hd).toContinuousLinearEquiv, ?_⟩
  ext v <;> rfl

theorem exists_straight {k : ℕ} (hk : Module.finrank ℝ E = Module.finrank ℝ W + k) {G : E → W}
    (hG : ContDiff ℝ ∞ G) (p : E) (hp : Function.Surjective (fderiv ℝ G p)) :
    ∃ Φ : OpenPartialHomeomorph E (W × Model k), p ∈ Φ.source ∧ (∀ x, (Φ x).1 = G x) ∧
      ContDiff ℝ ∞ Φ ∧ ∀ y ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm y := by
  obtain ⟨P, e, he⟩ := complete_to_equiv hk (fderiv ℝ G p) hp
  have hφ : ContDiff ℝ ∞ (fun x => (G x, P x)) := hG.prodMk P.contDiff
  have h1 : HasStrictFDerivAt (fun x => (G x, P x)) (e : E →L[ℝ] W × Model k) p := by
    rw [he]
    exact (hG.contDiffAt.hasStrictFDerivAt (by simp)).prodMk P.hasStrictFDerivAt
  let U : Set E := fderiv ℝ (fun x => (G x, P x)) ⁻¹'
    Set.range ((↑) : (E ≃L[ℝ] W × Model k) → E →L[ℝ] W × Model k)
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen.preimage (hφ.continuous_fderiv (by simp))
  refine ⟨(h1.toOpenPartialHomeomorph _).restrOpen U hU,
    ⟨h1.mem_toOpenPartialHomeomorph_source, ⟨e, h1.hasFDerivAt.fderiv.symm⟩⟩, fun x => rfl, hφ, ?_⟩
  intro y hy
  have h2 := ((h1.toOpenPartialHomeomorph _).restrOpen U hU).map_target hy
  obtain ⟨e', he'⟩ := h2.2
  refine OpenPartialHomeomorph.contDiffAt_symm _ hy (f₀' := e') ?_ hφ.contDiffAt
  rw [he']
  exact (hφ.differentiable (by simp) _).hasFDerivAt

noncomputable def levelChart {k : ℕ} {G : E → W} (p : {x // G x = 0})
    (Φ : OpenPartialHomeomorph E (W × Model k)) (h : ∀ x, (Φ x).1 = G x) :
    OpenPartialHomeomorph {x // G x = 0} (Model k) := by
  classical
  have h0 : ∀ v : Model k, ((0 : W), v) ∈ Φ.target → G (Φ.symm (0, v)) = 0 := fun v hv => by
    rw [← h, Φ.right_inv hv]
  exact
  { toFun := fun x => (Φ x.1).2
    invFun := fun v => if hv : G (Φ.symm (0, v)) = 0 then ⟨_, hv⟩ else p
    source := Subtype.val ⁻¹' Φ.source
    target := (fun v => ((0 : W), v)) ⁻¹' Φ.target
    map_source' := fun x hx => by
      have h1 : ((0 : W), (Φ x.1).2) = Φ x.1 := Prod.ext (by rw [h, x.2]) rfl
      change ((0 : W), (Φ x.1).2) ∈ Φ.target
      rw [h1]; exact Φ.map_source hx
    map_target' := fun v hv => by
      rw [dif_pos (h0 v hv)]; exact Φ.map_target hv
    left_inv' := fun x hx => by
      have h1 : ((0 : W), (Φ x.1).2) = Φ x.1 := Prod.ext (by rw [h, x.2]) rfl
      have h2 : Φ.symm (0, (Φ x.1).2) = x.1 := by rw [h1]; exact Φ.left_inv hx
      have h3 : G (Φ.symm (0, (Φ x.1).2)) = 0 := by rw [h2]; exact x.2
      rw [dif_pos h3]; exact Subtype.ext h2
    right_inv' := fun v hv => by
      rw [dif_pos (h0 v hv)]
      change (Φ (Φ.symm (0, v))).2 = v
      rw [Φ.right_inv hv]
    open_source := Φ.open_source.preimage continuous_subtype_val
    open_target := Φ.open_target.preimage (by fun_prop)
    continuousOn_toFun := continuous_snd.comp_continuousOn
      (Φ.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
    continuousOn_invFun := by
      refine (Topology.IsInducing.continuousOn_iff
        (g := (Subtype.val : {x // G x = 0} → E)) ⟨rfl⟩).mpr ?_
      have h1 : ContinuousOn (fun v : Model k => Φ.symm ((0 : W), v))
          ((fun v => ((0 : W), v)) ⁻¹' Φ.target) :=
        Φ.continuousOn_symm.comp (by fun_prop) fun _ hv => hv
      refine h1.congr fun v hv => ?_
      simp only [Function.comp_apply]
      rw [dif_pos (h0 v hv)] }

theorem levelChart_symm {k : ℕ} {G : E → W} (p : {x // G x = 0})
    (Φ : OpenPartialHomeomorph E (W × Model k)) (h : ∀ x, (Φ x).1 = G x) {v : Model k}
    (hv : ((0 : W), v) ∈ Φ.target) :
    ((levelChart p Φ h).symm v : E) = Φ.symm (0, v) := by
  classical
  have h0 : G (Φ.symm (0, v)) = 0 := by rw [← h, Φ.right_inv hv]
  change ((if hv : G (Φ.symm (0, v)) = 0 then ⟨_, hv⟩ else p : {x // G x = 0}) : E) = _
  rw [dif_pos h0]

theorem level_set {k : ℕ} (hk : Module.finrank ℝ E = Module.finrank ℝ W + k) {G : E → W}
    (hG : ContDiff ℝ ∞ G) (hreg : ∀ p, G p = 0 → Function.Surjective (fderiv ℝ G p)) :
    ∃ cs : ChartedSpace (Model k) {x // G x = 0},
      @IsManifold ℝ _ (Model k) _ _ (Model k) _ 𝓘(ℝ, Model k) ∞ {x // G x = 0} _ cs := by
  choose Φ h1 h2 h3 h4 using fun p : {x // G x = 0} => exists_straight hk hG p.1 (hreg p.1 p.2)
  let cs : ChartedSpace (Model k) {x // G x = 0} :=
    { atlas := Set.range fun p => levelChart p (Φ p) (h2 p)
      chartAt := fun p => levelChart p (Φ p) (h2 p)
      mem_chart_source := h1
      chart_mem_atlas := fun p => ⟨p, rfl⟩ }
  refine ⟨cs, ?_⟩
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  have key : ContDiffOn ℝ ∞ (fun v : Model k => (Φ q ((Φ p).symm ((0 : W), v))).2)
      ((fun v => ((0 : W), v)) ⁻¹' (Φ p).target) := by
    intro v hv
    have h5 : ContDiffAt ℝ ∞ (fun v : Model k => (Φ p).symm ((0 : W), v)) v :=
      ContDiffAt.comp v (h4 p _ hv) (contDiff_const.prodMk contDiff_id).contDiffAt
    exact (contDiff_snd.contDiffAt.comp v ((h3 q).contDiffAt.comp v h5)).contDiffWithinAt
  refine key.congr_mono ?_ ?_
  · rintro v ⟨hv, -⟩
    simp only [mfld_simps] at hv
    have h6 := levelChart_symm p (Φ p) (h2 p) (v := v) hv.1
    simp only [mfld_simps]
    change (Φ q ((levelChart p (Φ p) (h2 p)).symm v : E)).2 = _
    rw [h6]
  · rintro v ⟨hv, -⟩
    simp only [mfld_simps] at hv
    exact hv.1

end LevelSet

section Base

open scoped ContDiff

theorem chain_solve {β : Type*} [DecidableEq β] (a : Finset β → ℝ) (T : Finset (Finset β))
    (h1 : ∀ A ∈ T, A.Nonempty) (h2 : ∀ A ∈ T, ∀ B ∈ T, A ⊆ B ∨ B ⊆ A) :
    ∃ x : β → ℝ, ∀ A ∈ T, ∑ i ∈ A, x i = a A := by
  induction T using Finset.induction_on_max_value (Finset.card : Finset β → ℕ) with
  | empty => exact ⟨0, by simp⟩
  | insert A s hA hmax ih =>
    obtain ⟨x, hx⟩ := ih (fun B hB => h1 B (mem_insert_of_mem hB))
      fun B hB D hD => h2 B (mem_insert_of_mem hB) D (mem_insert_of_mem hD)
    have hlt : ∀ B ∈ s, B ⊂ A := fun B hB => by
      have hne : B ≠ A := fun h => hA (h ▸ hB)
      rcases h2 B (mem_insert_of_mem hB) A (mem_insert_self _ _) with h | h
      · exact h.ssubset_of_ne hne
      · exact absurd (eq_of_subset_of_card_le h (hmax B hB)).symm hne
    obtain ⟨i, hiA, his⟩ : ∃ i ∈ A, ∀ B ∈ s, i ∉ B := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · obtain ⟨i, hi⟩ := h1 A (mem_insert_self _ _)
        exact ⟨i, hi, by simp⟩
      · obtain ⟨B, hB, hBm⟩ := s.exists_max_image Finset.card hs
        obtain ⟨i, hi, hi'⟩ := exists_of_ssubset (hlt B hB)
        refine ⟨i, hi, fun D hD hiD => hi' ?_⟩
        rcases h2 D (mem_insert_of_mem hD) B (mem_insert_of_mem hB) with h | h
        · exact h hiD
        · exact (eq_of_subset_of_card_le h (hBm D hD)) ▸ hiD
    refine ⟨fun j => x j + if j = i then a A - ∑ j ∈ A, x j else 0, fun B hB => ?_⟩
    rw [sum_add_distrib, sum_ite_eq']
    rcases mem_insert.mp hB with rfl | hB
    · rw [if_pos hiA]; ring
    · rw [if_neg (his B hB), hx B hB, add_zero]

variable {α : Type*} [DecidableEq α] [Fintype α]

abbrev Wall (α : Type*) [DecidableEq α] [Fintype α] := {c : Finset (Finset α) // IsWall c}

noncomputable instance : Fintype (Wall α) := Fintype.ofFinite _

noncomputable def baseEq (δ : ℝ) (p : (α → ℝ) × (Wall α → ℝ)) : ℝ × (Wall α → ℝ) :=
  (lam p.1 univ, fun c => p.2 c ^ 2 - ell δ p.1 c.1)

theorem baseEq_contDiff (δ : ℝ) : ContDiff ℝ ∞ (baseEq (α := α) δ) := by
  unfold baseEq lam ell lam
  refine ContDiff.prodMk (by fun_prop) (contDiff_pi.mpr fun c => ?_)
  fun_prop

theorem baseEq_nonneg {δ : ℝ} {p : (α → ℝ) × (Wall α → ℝ)} (hp : baseEq δ p = 0) :
    lam p.1 univ = 0 ∧ (∀ c : Wall α, p.2 c ^ 2 = ell δ p.1 c.1) ∧
      ∀ c, IsWall c → 0 ≤ ell δ p.1 c := by
  have h1 : ∀ c : Wall α, p.2 c ^ 2 = ell δ p.1 c.1 := fun c =>
    sub_eq_zero.mp (congrFun (congrArg Prod.snd hp) c)
  exact ⟨congrArg Prod.fst hp, h1, fun c hc => h1 ⟨c, hc⟩ ▸ sq_nonneg _⟩

theorem lam_line (x v : α → ℝ) (t : ℝ) (B : Finset α) :
    lam (x + t • v) B = lam x B + t * ∑ i ∈ B, v i := by
  simp only [lam, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]; ring

theorem baseEq_fderiv (δ : ℝ) (p v : (α → ℝ) × (Wall α → ℝ)) :
    fderiv ℝ (baseEq δ) p v
      = (∑ i, v.1 i, fun c => 2 * p.2 c * v.2 c - ∑ B ∈ c.1, ∑ i ∈ B, v.1 i) := by
  have h1 : HasDerivAt (fun t : ℝ => baseEq δ (p + t • v)) (fderiv ℝ (baseEq δ) p v) 0 := by
    have h := ((baseEq_contDiff (α := α) δ).differentiable (by simp) (p + (0 : ℝ) • v)).hasFDerivAt
    have h' : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h2 := h.comp_hasDerivAt (0 : ℝ) h'
    simp only [zero_smul, add_zero] at h2
    exact h2
  refine h1.unique ?_
  have key : ∀ A B D : ℝ, HasDerivAt (fun t : ℝ => A + t * B + t ^ 2 * D) B 0 := fun A B D => by
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const B).const_add A).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const D)).congr_deriv (by simp)
  refine HasDerivAt.prodMk ?_ (hasDerivAt_pi.mpr fun c => ?_)
  · refine (key (lam p.1 univ) (∑ i, v.1 i) 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    change lam (p.1 + t • v.1) univ = _
    rw [lam_line]; ring
  · refine (key (p.2 c ^ 2 - ell δ p.1 c.1) _ (v.2 c ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    change (p.2 c + t * v.2 c) ^ 2 - ell δ (p.1 + t • v.1) c.1 = _
    simp only [ell, lam_line, sum_add_distrib, ← mul_sum]; ring

theorem baseEq_regular {δ : ℝ} (hδ : 0 < δ) (hδ' : δ * (1 + (Fintype.card α : ℝ) ^ 2) ≤ 1)
    [Nonempty α] (p : (α → ℝ) × (Wall α → ℝ)) (hp : baseEq δ p = 0) :
    Function.Surjective (fderiv ℝ (baseEq δ) p) := by
  obtain ⟨h0, hy, hx⟩ := baseEq_nonneg hp
  rintro ⟨t, s⟩
  classical
  let act : Finset (Finset (Finset α)) :=
    (univ.filter fun c : Wall α => p.2 c = 0).image Subtype.val
  have hact : ∀ c ∈ act, ∃ h : IsWall c, p.2 ⟨c, h⟩ = 0 := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
    exact ⟨d.2, (mem_filter.mp hd).2⟩
  have hnest : ∀ c ∈ act, ∀ d ∈ act, c ⊆ d ∨ d ⊆ c := fun c hc d hd => by
    obtain ⟨h1, h2⟩ := hact c hc
    obtain ⟨h3, h4⟩ := hact d hd
    refine near_nested hδ hδ' h0 hx h1 h3 ?_
    have h5 := hy ⟨c, h1⟩
    have h6 := hy ⟨d, h3⟩
    rw [h2] at h5; rw [h4] at h6
    simp only at h5 h6
    rw [← h5, ← h6]; linarith
  obtain ⟨a, ha⟩ := chain_solve (fun c => if h : IsWall c then -s ⟨c, h⟩ else 0) act
    (fun c hc => (hact c hc).1.ne) hnest
  have hproper : ∀ B ∈ act.biUnion id, B.Nonempty ∧ B ≠ univ := fun B hB => by
    obtain ⟨c, hc, hBc⟩ := mem_biUnion.mp hB
    exact (hact c hc).1.proper B hBc
  obtain ⟨v, hv⟩ := chain_solve (fun B => if B = univ then t else a B)
    (insert univ (act.biUnion id)) (fun B hB => by
      rcases mem_insert.mp hB with rfl | hB
      · exact univ_nonempty
      · exact (hproper B hB).1) (fun B hB D hD => by
      rcases mem_insert.mp hB with rfl | hB
      · exact Or.inr (subset_univ _)
      rcases mem_insert.mp hD with rfl | hD
      · exact Or.inl (subset_univ _)
      obtain ⟨c, hc, hBc⟩ := mem_biUnion.mp hB
      obtain ⟨d, hd, hDd⟩ := mem_biUnion.mp hD
      rcases hnest c hc d hd with h | h
      · exact (hact d hd).1.chain B (h hBc) D hDd
      · exact (hact c hc).1.chain B hBc D (h hDd))
  refine ⟨(v, fun c => if p.2 c = 0 then 0
    else (s c + ∑ B ∈ c.1, ∑ i ∈ B, v i) / (2 * p.2 c)), ?_⟩
  rw [baseEq_fderiv]
  refine Prod.ext ?_ (funext fun c => ?_)
  · simpa using hv univ (mem_insert_self _ _)
  · by_cases hc : p.2 c = 0
    · have hca : c.1 ∈ act := mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩
      have h1 : ∑ B ∈ c.1, ∑ i ∈ B, v i = ∑ B ∈ c.1, a B := sum_congr rfl fun B hB => by
        have hB' : B ∈ act.biUnion id := mem_biUnion.mpr ⟨c.1, hca, hB⟩
        rw [hv B (mem_insert_of_mem hB'), if_neg (hproper B hB').2]
      have h2 := ha c.1 hca
      rw [dif_pos c.2] at h2
      simp only [hc, h1, h2]; simp
    · simp only [hc, if_false]
      field_simp
      ring

theorem base_compact {δ : ℝ} (hδ : 0 < δ) : CompactSpace {p // baseEq (α := α) δ p = 0} := by
  have hcl : IsClosed {p | baseEq (α := α) δ p = 0} :=
    isClosed_singleton.preimage (baseEq_contDiff δ).continuous
  let M : ℝ := (Fintype.card α : ℝ) ^ 2
  let K : ℝ := (Fintype.card (Finset α) : ℝ) * M
  have hM : 0 ≤ M := sq_nonneg _
  refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hcl
    (((Metric.isBounded_Icc (fun _ : α => (0 : ℝ)) (fun _ => M)).prod
      (Metric.isBounded_Icc (fun _ : Wall α => -(1 + K)) (fun _ => 1 + K))).subset ?_))
  intro p hp
  obtain ⟨h0, hy, hx⟩ := baseEq_nonneg hp
  have h1 : ∀ i, 0 ≤ p.1 i := fun i => by
    by_cases hu : ({i} : Finset α) = univ
    · rw [← hu] at h0
      simp only [lam, sum_singleton, card_singleton, Nat.cast_one, one_pow] at h0
      linarith
    · have := hx {{i}} ⟨singleton_nonempty _, by simp, by simpa using hu⟩
      simp only [ell, lam, sum_singleton, card_singleton, Nat.cast_one, one_pow, mul_one] at this
      linarith
  have h2 : ∑ i, p.1 i = M := by
    have := h0
    simp only [lam, card_univ] at this
    exact sub_eq_zero.mp this
  have h3 : ∀ B : Finset α, lam p.1 B ≤ M := fun B => by
    have h4 : ∑ i ∈ B, p.1 i ≤ ∑ i, p.1 i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h1 i
    unfold lam
    nlinarith [sq_nonneg (B.card : ℝ)]
  have h5 : ∀ c : Wall α, p.2 c ^ 2 ≤ K := fun c => by
    have h6 : ∑ B ∈ c.1, lam p.1 B ≤ (c.1.card : ℝ) * M := by
      simpa using sum_le_card_nsmul c.1 (lam p.1) M fun B _ => h3 B
    have h7 : (c.1.card : ℝ) ≤ Fintype.card (Finset α) := by exact_mod_cast card_le_univ c.1
    have h8 := mul_le_mul_of_nonneg_right h7 hM
    have h9 := mul_nonneg hδ.le (sq_nonneg (c.1.card : ℝ))
    rw [hy c]; unfold ell
    linarith
  refine ⟨⟨h1, fun i => ?_⟩, fun c => ?_, fun c => ?_⟩
  · rw [← h2]
    exact single_le_sum (fun j _ => h1 j) (mem_univ i)
  · have := h5 c
    change -(1 + K) ≤ p.2 c
    nlinarith [sq_nonneg (p.2 c + 1), sq_nonneg (p.2 c)]
  · have := h5 c
    change p.2 c ≤ 1 + K
    nlinarith [sq_nonneg (p.2 c - 1), sq_nonneg (p.2 c)]

end Base

section Assembly

open scoped Manifold ContDiff
open OMA.S_mo_8724

variable {α : Type} [DecidableEq α] [Fintype α]

theorem base_near {δ : ℝ} (hδ : 0 < δ) (hδ' : δ * (1 + (Fintype.card α : ℝ) ^ 2) ≤ 1)
    (p : {p // baseEq (α := α) δ p = 0}) (c d : Wall α) (hc : |p.1.2 c| < √δ)
    (hd : |p.1.2 d| < √δ) : c.1 ⊆ d.1 ∨ d.1 ⊆ c.1 := by
  obtain ⟨h0, hy, hx⟩ := baseEq_nonneg p.2
  refine near_nested hδ hδ' h0 hx c.2 d.2 ?_
  have key : ∀ t : ℝ, |t| < √δ → t ^ 2 < δ := fun t ht => by
    rw [← sq_abs, ← Real.sq_sqrt hδ.le]
    exact pow_lt_pow_left₀ ht (abs_nonneg _) (by norm_num)
  have h1 := key _ hc
  have h2 := key _ hd
  rw [hy] at h1 h2
  linarith

theorem model_equiv {a b n : ℕ} (h : a + b = n) :
    Nonempty ((Model a × Model b) ≃L[ℝ] Model n) :=
  ⟨ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, h])⟩

noncomputable def baseCore {F : Type} [TopologicalSpace F] {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ * (1 + (Fintype.card α : ℝ) ^ 2) ≤ 1) (h : Wall α → F ≃ₜ F)
    (h2 : ∀ c, h c * h c = 1) (hc : ∀ c d : Wall α, c.1 ⊆ d.1 → Commute (h c) (h d)) :
    FiberBundleCore (Wall α → Bool) {p // baseEq (α := α) δ p = 0} F :=
  wallCore (fun c p => p.1.2 c) (fun c => by fun_prop) (Real.sqrt_pos.mpr hδ) h h2
    fun p c d hpc hpd => (base_near hδ hδ' p c d hpc hpd).elim (hc c d) fun hdc => (hc d c hdc).symm

theorem carried_bundle {n : ℕ} (hn : 2 ≤ n) (F : ManifoldData 2) (hF : IsSmooth F)
    (cF : CompactSpace F.Carrier) (nF : Nonempty F.Carrier) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1)
    (h : Wall (Fin (n - 1)) → F.Carrier ≃ₜ F.Carrier) (h2 : ∀ c, h c * h c = 1)
    (hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d))
    (hs : ∀ c, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (h c)) :
    ∃ (X : ManifoldData n) (Y : ManifoldData (n - 2))
      (_ : X.Carrier ≃ₜ (baseCore hδ hδ' h h2 hc).TotalSpace),
      CompactSpace X.Carrier ∧ CompactSpace Y.Carrier ∧ IsSmooth X ∧ IsSmooth Y ∧
        HasSurfaceFibration X Y := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have hk : Module.finrank ℝ ((Fin (n - 1) → ℝ) × (Wall (Fin (n - 1)) → ℝ))
      = Module.finrank ℝ (ℝ × (Wall (Fin (n - 1)) → ℝ)) + (n - 2) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self,
      Fintype.card_fin]
    omega
  obtain ⟨cs, hcs⟩ := level_set hk (baseEq_contDiff (α := Fin (n - 1)) δ)
    (baseEq_regular hδ hδ')
  let Y : ManifoldData (n - 2) := { Carrier := {p // baseEq (α := Fin (n - 1)) δ p = 0} }
  have cY : CompactSpace Y.Carrier := base_compact hδ
  obtain ⟨L⟩ := model_equiv (a := n - 2) (b := 2) (n := n) (by omega)
  obtain ⟨X, e, hX, hXs, hXf⟩ := flat_fibration F Y hF hcs cF cY nF L (baseCore hδ hδ' h h2 hc)
    (fun i j => change h i j) (fun _ _ _ => rfl) (change_smooth h hs)
  exact ⟨X, Y, e, hX, cY, hXs, hcs, hXf⟩

end Assembly

section HalfTwist
open Complex
open scoped ContDiff
theorem contDiff_normSq' : ContDiff ℝ ∞ (fun z : ℂ => normSq z) := by
  simp only [normSq_apply]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

theorem contDiff_ro : ContDiff ℝ ∞ ro := by
  unfold ro
  exact (ofRealCLM.contDiff.mul contDiff_const).cexp

theorem contDiff_lm : ContDiff ℝ ∞ lm :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_normSq')

noncomputable def rot (s : ℝ) (z : ℂ) : ℂ := ro (s * (Real.pi * lm z)) * z

theorem contDiff_rot (s : ℝ) : ContDiff ℝ ∞ (rot s) :=
  (contDiff_ro.comp (contDiff_const.mul (contDiff_const.mul contDiff_lm))).mul contDiff_id

theorem rot_rot (s : ℝ) (z : ℂ) : rot (-s) (rot s z) = z := by
  have h : lm (rot s z) = lm z := by unfold lm rot; rw [normSq_mul, normSq_ro, one_mul]
  unfold rot at h ⊢
  rw [h, ← mul_assoc, ← ro_add, neg_mul, neg_add_cancel, ro_zero, one_mul]

end HalfTwist

section Transplant

open Complex
open scoped Manifold ContDiff

variable {J EF F F' : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  [TopologicalSpace F] [ChartedSpace EF F] [TopologicalSpace F'] [ChartedSpace EF F']

structure Frame (J : Type*) (EF F : Type*) [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [TopologicalSpace F] [ChartedSpace EF F] (N : Set ℂ) where
  E : J → OpenPartialHomeomorph F ℂ
  target_eq : ∀ j, (E j).target = N
  smooth : ∀ j, ContMDiffOn 𝓘(ℝ, EF) 𝓘(ℝ, ℂ) ∞ (E j) (E j).source
  smooth_symm : ∀ j, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, EF) ∞ (E j).symm N
  disj : ∀ i j x, x ∈ (E i).source → x ∈ (E j).source → i = j

variable {N : Set ℂ}

theorem Frame.symm_source (P : Frame J EF F N) (j : J) {z : ℂ} (hz : z ∈ N) :
    (P.E j).symm z ∈ (P.E j).source ∧ P.E j ((P.E j).symm z) = z := by
  have h : z ∈ (P.E j).target := by rw [P.target_eq]; exact hz
  exact ⟨(P.E j).map_target h, (P.E j).right_inv h⟩

theorem Frame.mem_N (P : Frame J EF F N) {j : J} {x : F} (hx : x ∈ (P.E j).source) :
    P.E j x ∈ N := (P.target_eq j).subset ((P.E j).map_source hx)

open Classical in
noncomputable def glue (P : Frame J EF F N) (P' : Frame J EF F' N) (b : ℂ → ℂ) (k : F → F')
    (x : F) : F' :=
  if h : ∃ j, x ∈ (P.E j).source then (P'.E h.choose).symm (b (P.E h.choose x)) else k x

theorem glue_in (P : Frame J EF F N) (P' : Frame J EF F' N) (b : ℂ → ℂ) (k : F → F') {j : J}
    {x : F} (hx : x ∈ (P.E j).source) : glue P P' b k x = (P'.E j).symm (b (P.E j x)) := by
  have h : ∃ j, x ∈ (P.E j).source := ⟨j, hx⟩
  unfold glue
  rw [dif_pos h, P.disj _ _ x h.choose_spec hx]

end Transplant

end Helper6
end Part6

namespace OMA.S_mo_8724

end OMA.S_mo_8724

namespace Helper2

variable {Ω I : Type*} [PartialOrder Ω] [DecidableLT Ω]

def twist (w : Ω) (μ : Ω → Equiv.Perm I) : Ω → Equiv.Perm I :=
  fun γ => if γ < w then μ w * μ γ * μ w else μ γ

def move (w : Ω) (p : (Ω → Equiv.Perm I) × I) : (Ω → Equiv.Perm I) × I :=
  (twist w p.1, p.1 w p.2)

theorem twist_self (w : Ω) (μ : Ω → Equiv.Perm I) : twist w μ w = μ w := by
  simp [twist]

theorem move_move (w : Ω) (p : (Ω → Equiv.Perm I) × I) (h : ∀ w, p.1 w * p.1 w = 1) :
    move w (move w p) = p := by
  obtain ⟨μ, σ⟩ := p
  have hw := h w
  simp only at hw
  refine Prod.ext (funext fun γ => ?_) ?_
  · by_cases hγ : γ < w
    · simp only [move, twist, hγ, lt_irrefl, if_true, if_false]
      calc μ w * (μ w * μ γ * μ w) * μ w = (μ w * μ w) * μ γ * (μ w * μ w) := by group
        _ = μ γ := by rw [hw]; group
    · simp [move, twist, hγ]
  · change (twist w μ w) (μ w σ) = σ
    rw [twist_self, ← Equiv.Perm.mul_apply, hw]; rfl

theorem move_comm {a₁ a₂ : Ω} (h12 : a₁ < a₂) (p : (Ω → Equiv.Perm I) × I)
    (h : ∀ w, p.1 w * p.1 w = 1) :
    move a₁ (move a₂ p) = move a₂ (move a₁ p) := by
  obtain ⟨μ, σ⟩ := p
  have h2 : μ a₂ * μ a₂ = 1 := h a₂
  have h21 : ¬ a₂ < a₁ := lt_asymm h12
  have key : ∀ x, μ a₂ (μ a₂ x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, h2]; rfl
  refine Prod.ext (funext fun γ => Equiv.ext fun x => ?_) ?_
  · by_cases h1 : γ < a₁
    · have h3 : γ < a₂ := h1.trans h12
      simp [move, twist, h1, h3, h12, h21, key]
    · by_cases h3 : γ < a₂ <;> simp [move, twist, h1, h3, h21]
  · simp [move, twist, h12, h21, key]

structure Admissible (R : Ω → I → I → Prop) (sgn : I → ℤ) (μ : Ω → Equiv.Perm I) : Prop where
  invol : ∀ w, μ w * μ w = 1
  face : ∀ w σ, R w σ (μ w σ)
  sign : ∀ w σ, sgn (μ w σ) = - sgn σ

theorem Admissible.twist {R : Ω → I → I → Prop} {sgn : I → ℤ} {μ : Ω → Equiv.Perm I}
    (hR : ∀ w, Equivalence (R w)) (mono : ∀ {γ w}, γ < w → ∀ σ τ, R w σ τ → R γ σ τ)
    (h : Admissible R sgn μ) (w : Ω) : Admissible R sgn (twist w μ) := by
  refine ⟨fun γ => ?_, fun γ σ => ?_, fun γ σ => ?_⟩ <;> by_cases hγ : γ < w <;>
    simp only [Helper2.twist, hγ, if_true, if_false]
  · calc μ w * μ γ * μ w * (μ w * μ γ * μ w)
        = μ w * μ γ * (μ w * μ w) * μ γ * μ w := by group
      _ = μ w * (μ γ * μ γ) * μ w := by rw [h.invol w]; group
      _ = 1 := by rw [h.invol γ, mul_one, h.invol w]
  · exact h.invol γ
  · simp only [Equiv.Perm.mul_apply]
    exact (hR γ).trans (mono hγ _ _ (h.face w σ))
      ((hR γ).trans (h.face γ _) (mono hγ _ _ (h.face w _)))
  · exact h.face γ σ
  · simp only [Equiv.Perm.mul_apply, h.sign]; ring
  · exact h.sign γ σ

end Helper2

namespace OMA.S_mo_8724
namespace SmallChains

def P : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin (n + 1) × P n

noncomputable instance fintypeP : ∀ n, Fintype (P n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := fintypeP n
    inferInstanceAs (Fintype (Fin (n + 1) × P n))

def sg : (n : ℕ) → P n → ℤ
  | 0 => fun _ => 1
  | n + 1 => fun (q : Fin (n + 1) × P n) => (-1) ^ (q.1 : ℕ) * sg n q.2

noncomputable def fl {m : ℕ} : (n : ℕ) → (Fin n → Dl m) → P n → Fin n → Dl m
  | 0 => fun v _ => v
  | n + 1 => fun v (q : Fin (n + 1) × P n) =>
      (Fin.cons (bc v) (fl n (fun k => v (q.1.succAbove k)) q.2) : Fin (n + 1) → Dl m)

def mv : (n : ℕ) → Fin n → P (n + 1) → P (n + 1)
  | 0 => fun a => a.elim0
  | n + 1 => fun a => Fin.cases (motive := fun _ => P (n + 2) → P (n + 2))
      (fun (q : Fin (n + 2) × (Fin (n + 1) × P n)) =>
        ((q.1.succAbove q.2.1, (q.2.1.predAbove q.1, q.2.2)) :
          Fin (n + 2) × (Fin (n + 1) × P n)))
      (fun a (q : Fin (n + 2) × P (n + 1)) => ((q.1, mv n a q.2) : Fin (n + 2) × P (n + 1))) a

theorem sg_unit : ∀ (n : ℕ) (q : P n), sg n q = 1 ∨ sg n q = -1
  | 0, _ => Or.inl rfl
  | n + 1, q => by
    obtain ⟨i, q⟩ := q
    change (-1) ^ (i : ℕ) * sg n q = 1 ∨ (-1) ^ (i : ℕ) * sg n q = -1
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> rcases sg_unit n q with h' | h' <;>
      rw [h, h'] <;> simp

theorem mv_mv : ∀ (n : ℕ) (a : Fin n) (q : P (n + 1)), mv n a (mv n a q) = q
  | 0, a, _ => a.elim0
  | n + 1, a, q => by
    refine Fin.cases ?_ (fun a => ?_) a
    · obtain ⟨i, j, q⟩ := q
      change (((i.succAbove j).succAbove (j.predAbove i),
        ((j.predAbove i).predAbove (i.succAbove j), q)) : Fin (n + 2) × (Fin (n + 1) × P n))
          = (i, (j, q))
      rw [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
    · obtain ⟨i, q⟩ := q
      change ((i, mv n a (mv n a q)) : Fin (n + 2) × P (n + 1)) = (i, q)
      rw [mv_mv n a q]

theorem sg_mv : ∀ (n : ℕ) (a : Fin n) (q : P (n + 1)), sg (n + 1) (mv n a q) = - sg (n + 1) q
  | 0, a, _ => a.elim0
  | n + 1, a, q => by
    refine Fin.cases ?_ (fun a => ?_) a
    · obtain ⟨i, j, q⟩ := q
      change (-1 : ℤ) ^ (i.succAbove j : ℕ) * ((-1) ^ (j.predAbove i : ℕ) * sg n q)
        = - ((-1) ^ (i : ℕ) * ((-1) ^ (j : ℕ) * sg n q))
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, Fin.neg_one_pow_succAbove_add_predAbove,
        neg_mul]
    · obtain ⟨i, q⟩ := q
      change (-1 : ℤ) ^ (i : ℕ) * sg (n + 1) (mv n a q) = - ((-1) ^ (i : ℕ) * sg (n + 1) q)
      rw [sg_mv n a q, mul_neg]

theorem fl_mv {m : ℕ} : ∀ (n : ℕ) (a : Fin n) (v : Fin (n + 1) → Dl m) (q : P (n + 1))
    (c : Fin (n + 1)), c ≠ a.succ → fl (n + 1) v (mv n a q) c = fl (n + 1) v q c
  | 0, a, _, _, _ => a.elim0
  | n + 1, a, v, q, c => by
    refine Fin.cases (fun hc => ?_) (fun a hc => ?_) a
    · obtain ⟨i, j, q⟩ := q
      revert hc
      refine Fin.cases (fun _ => rfl) (fun c => ?_) c
      refine Fin.cases (fun hc => absurd rfl hc) (fun c _ => ?_) c
      change fl n (fun k => v ((i.succAbove j).succAbove ((j.predAbove i).succAbove k))) q c
        = fl n (fun k => v (i.succAbove (j.succAbove k))) q c
      simp only [Fin.succAbove_succAbove_succAbove_predAbove]
    · obtain ⟨i, q⟩ := q
      revert hc
      refine Fin.cases (fun _ => rfl) (fun c hc => ?_) c
      exact fl_mv n a (fun k => v (i.succAbove k)) q c fun h => hc (congrArg Fin.succ h)

theorem sd_single {m : ℕ} : ∀ (n : ℕ) (v : Fin n → Dl m),
    sd m n (Finsupp.single v 1) = ∑ q : P n, sg n q • Finsupp.single (fl n v q) 1
  | 0, v => by
    rw [sd_zero]
    change _ = ∑ q : Unit, (1 : ℤ) • Finsupp.single v (1 : ℤ)
    simp
  | n + 1, v => by
    rw [sd_succ, dL_single, map_sum, map_sum]
    change _ = ∑ q : Fin (n + 1) × P n, ((-1 : ℤ) ^ (q.1 : ℕ) * sg n q.2) •
      Finsupp.single (Fin.cons (bc v) (fl n (fun k => v (q.1.succAbove k)) q.2) :
        Fin (n + 1) → Dl m) (1 : ℤ)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, sd_single n, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, cn_single, smul_smul]

theorem fl_aff {m l : ℕ} (w : Fin m → Dl l) : ∀ (n : ℕ) (v : Fin n → Dl m) (q : P n),
    fl n (fun k => aff w (v k)) q = fun k => aff w (fl n v q k)
  | 0, _, _ => rfl
  | n + 1, v, q => by
    obtain ⟨i, q⟩ := q
    funext c
    refine Fin.cases (bc_aff w v) (fun c => ?_) c
    exact congrFun (fl_aff w n (fun k => v (i.succAbove k)) q) c

theorem aff_congr {n m : ℕ} (v w : Fin n → Dl m) (a : Fin n) (h : ∀ c, c ≠ a → v c = w c)
    (p : Dl n) (hp : p.1 a = 0) : aff v p = aff w p := by
  refine Subtype.ext (funext fun j => ?_)
  rw [aff_val, aff_val]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c = a
  · rw [hc, hp, zero_mul, zero_mul]
  · rw [h c hc]

theorem exists_tail {n : ℕ} (p : Dl (n + 1)) (hp : p.1 0 = 0) : ∃ t : Dl n,
    ∀ (m : ℕ) (b : Dl m) (u : Fin n → Dl m),
      aff (Fin.cons b u : Fin (n + 1) → Dl m) p = aff u t := by
  refine ⟨⟨fun k => p.1 k.succ, fun k => p.2.1 _, ?_⟩, fun m b u => ?_⟩
  · have := p.2.2
    rwa [Fin.sum_univ_succ, hp, zero_add] at this
  · refine Subtype.ext (funext fun j => ?_)
    have h0 : p.1 0 * ((Fin.cons b u : Fin (n + 1) → Dl m) 0).1 j = 0 := by rw [hp, zero_mul]
    rw [aff_val, aff_val, Fin.sum_univ_succ, h0, zero_add]
    rfl

theorem exists_pairing {F β : Type*} [Fintype F] (s : F → ℤ) (hs : ∀ f, s f = 1 ∨ s f = -1)
    (g : F → β) (h : ∑ f, s f • Finsupp.single (g f) (1 : ℤ) = 0) :
    ∃ r : F → F, (∀ f, r (r f) = f) ∧ (∀ f, s (r f) = - s f) ∧ ∀ f, g (r f) = g f := by
  classical
  have key : ∀ b, Nonempty ({f // g f = b ∧ s f = 1} ≃ {f // g f = b ∧ s f = -1}) := by
    intro b
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have h1 := DFunLike.congr_fun h b
    rw [Finsupp.finsetSum_apply, Finsupp.zero_apply] at h1
    have h2 : ∀ f, (s f • Finsupp.single (g f) (1 : ℤ)) b
        = (if g f = b ∧ s f = 1 then 1 else 0) - (if g f = b ∧ s f = -1 then 1 else 0) := by
      intro f
      rw [Finsupp.smul_apply, Finsupp.single_apply]
      by_cases hb : g f = b <;> rcases hs f with h | h <;> simp [hb, h]
    rw [Finset.sum_congr rfl fun f _ => h2 f, Finset.sum_sub_distrib, Finset.sum_boole,
      Finset.sum_boole] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast sub_eq_zero.1 h1
  let e := fun b => (key b).some
  let r : F → F := fun f => if hf : s f = 1 then (e (g f) ⟨f, rfl, hf⟩).1
    else ((e (g f)).symm ⟨f, rfl, (hs f).resolve_left hf⟩).1
  have r1 : ∀ b (z : {f // g f = b ∧ s f = 1}), r z.1 = (e b z).1 := by
    rintro _ ⟨f, rfl, hf⟩
    exact dif_pos hf
  have r2 : ∀ b (z : {f // g f = b ∧ s f = -1}), r z.1 = ((e b).symm z).1 := by
    rintro _ ⟨f, rfl, hf⟩
    exact dif_neg (by rw [hf]; decide)
  have r3 : ∀ f, r (r f) = f ∧ s (r f) = - s f ∧ g (r f) = g f := by
    intro f
    rcases hs f with hf | hf
    · have a := r1 (g f) ⟨f, rfl, hf⟩
      have b := (e (g f) ⟨f, rfl, hf⟩).2
      have c := r2 (g f) (e (g f) ⟨f, rfl, hf⟩)
      rw [Equiv.symm_apply_apply] at c
      change r f = _ at a
      rw [a]
      exact ⟨c, by rw [b.2, hf], b.1⟩
    · have a := r2 (g f) ⟨f, rfl, hf⟩
      have b := ((e (g f)).symm ⟨f, rfl, hf⟩).2
      have c := r1 (g f) ((e (g f)).symm ⟨f, rfl, hf⟩)
      rw [Equiv.apply_symm_apply] at c
      change r f = _ at a
      rw [a]
      exact ⟨c, by rw [b.2, hf, neg_neg], b.1⟩
  exact ⟨r, fun f => (r3 f).1, fun f => (r3 f).2.1, fun f => (r3 f).2.2⟩

theorem exists_signed {α : Type} (x : α →₀ ℤ) : ∃ (J : Type) (_ : Fintype J) (ε : J → ℤ)
    (τ : J → α), (∀ j, ε j = 1 ∨ ε j = -1) ∧ x = ∑ j, ε j • Finsupp.single (τ j) (1 : ℤ) := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨Empty, inferInstance, fun j => j.elim, fun j => j.elim, fun j => j.elim,
      by simp⟩
  | add x y hx hy =>
    obtain ⟨J, _, ε, τ, h, rfl⟩ := hx
    obtain ⟨K, _, η, υ, k, rfl⟩ := hy
    refine ⟨J ⊕ K, inferInstance, Sum.elim ε η, Sum.elim τ υ, ?_, ?_⟩
    · rintro (j | j)
      · exact h j
      · exact k j
    · rw [Fintype.sum_sum_type]
      rfl
  | single s a =>
    rcases Int.natAbs_eq a with h | h
    · refine ⟨Fin a.natAbs, inferInstance, fun _ => 1, fun _ => s, fun _ => Or.inl rfl, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, Finsupp.smul_single,
        nsmul_eq_mul, mul_one]
      exact congrArg _ h
    · refine ⟨Fin a.natAbs, inferInstance, fun _ => -1, fun _ => s, fun _ => Or.inr rfl, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, neg_one_smul,
        ← Finsupp.single_neg, Finsupp.smul_single, nsmul_eq_mul, mul_neg_one]
      exact congrArg _ h

theorem coloured_cycle {X : Type} [TopologicalSpace X] (n : ℕ) (x : A (n + 1) X)
    (hx : dA x = 0) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (sgn : I → ℤ)
      (σ : I → C(stdSimplex ℝ (Fin (n + 1)), X)) (ν : Fin (n + 1) → Equiv.Perm I)
      (x' : A (n + 1) X) (y : A (n + 2) X),
      (∀ i, sgn i = 1 ∨ sgn i = -1) ∧ (∀ a, ν a * ν a = 1) ∧
      (∀ a i, sgn (ν a i) = - sgn i) ∧
      (∀ a i (p : stdSimplex ℝ (Fin (n + 1))), p a = 0 → σ i p = σ (ν a i) p) ∧
      x' = ∑ i, sgn i • Finsupp.single (σ i) (1 : ℤ) ∧ x - x' = dA y := by
  classical
  obtain ⟨J, _, ε, τ, hε, rfl⟩ := exists_signed x
  obtain ⟨r, r1, r2, r3⟩ := exists_pairing
    (fun f : J × Fin (n + 1) => ε f.1 * (-1 : ℤ) ^ (f.2 : ℕ))
    (fun f => by
      rcases hε f.1 with h | h <;> rcases neg_one_pow_eq_or ℤ (f.2 : ℕ) with h' | h' <;>
        simp only [h, h'] <;> simp)
    (fun f => (τ f.1).comp (aff fun k => vx (f.2.succAbove k))) (by
      rw [← hx, map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, dA_single, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm)
  let sgn : J × P (n + 1) → ℤ := fun i => ε i.1 * sg (n + 1) i.2
  let σ : J × P (n + 1) → C(Dl (n + 1), X) := fun i => (τ i.1).comp (aff (fl (n + 1) vx i.2))
  have key : ∀ a : Fin (n + 1), ∃ f : J × P (n + 1) → J × P (n + 1), (∀ i, f (f i) = i) ∧
      (∀ i, sgn (f i) = - sgn i) ∧ ∀ i (p : Dl (n + 1)), p.1 a = 0 → σ i p = σ (f i) p := by
    intro a
    refine Fin.cases ?_ (fun a => ?_) a
    · let f : J × (Fin (n + 1) × P n) → J × (Fin (n + 1) × P n) :=
        fun i => ((r (i.1, i.2.1)).1, ((r (i.1, i.2.1)).2, i.2.2))
      refine ⟨f, ?_, ?_, ?_⟩
      · rintro ⟨j, i, q⟩
        change ((r (r (j, i))).1, ((r (r (j, i))).2, q)) = (j, (i, q))
        rw [r1]
      · rintro ⟨j, i, q⟩
        change ε (r (j, i)).1 * ((-1 : ℤ) ^ ((r (j, i)).2 : ℕ) * sg n q)
          = - (ε j * ((-1 : ℤ) ^ (i : ℕ) * sg n q))
        rw [← mul_assoc, ← mul_assoc, r2 (j, i), neg_mul]
      · rintro ⟨j, i, q⟩ p hp
        obtain ⟨t, ht⟩ := exists_tail p hp
        have e : ∀ (j : J) (i : Fin (n + 1)), σ (j, (i, q)) p
            = ((τ j).comp (aff fun k => vx (i.succAbove k))) (aff (fl n vx q) t) := by
          intro j i
          change τ j (aff (Fin.cons (bc vx) (fl n (fun k => vx (i.succAbove k)) q) :
            Fin (n + 1) → Dl (n + 1)) p) = τ j (aff _ (aff _ t))
          have := fl_aff (fun k => vx (i.succAbove k)) n vx q
          simp only [aff_vx] at this
          rw [ht, aff_aff, this]
        refine (e j i).trans (Eq.trans ?_ (e (r (j, i)).1 (r (j, i)).2).symm)
        exact (DFunLike.congr_fun (r3 (j, i)) _).symm
    · refine ⟨fun i => (i.1, mv n a i.2), fun i => ?_, fun i => ?_, fun i p hp => ?_⟩
      · exact Prod.ext rfl (mv_mv n a i.2)
      · change ε i.1 * sg (n + 1) (mv n a i.2) = - (ε i.1 * sg (n + 1) i.2)
        rw [sg_mv, mul_neg]
      · exact congrArg (τ i.1) (aff_congr _ _ a.succ
          (fun c hc => (fl_mv n a vx i.2 c hc).symm) p hp)
  choose f f1 f2 f3 using key
  refine ⟨J × P (n + 1), inferInstance, inferInstance, sgn, σ,
    fun a => ⟨f a, f a, f1 a, f1 a⟩, _, TA (∑ j, ε j • Finsupp.single (τ j) (1 : ℤ)), ?_,
    fun a => Equiv.ext (f1 a), f2, f3, rfl, ?_⟩
  · intro i
    change ε i.1 * sg (n + 1) i.2 = 1 ∨ ε i.1 * sg (n + 1) i.2 = -1
    rcases hε i.1 with h | h <;> rcases sg_unit (n + 1) i.2 with h' | h' <;> rw [h, h'] <;> simp
  · rw [dA_TA, hx, map_zero, sub_zero]
    congr 1
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, single_eq_R, SA_R, sd_single, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, R_single, smul_smul]

end SmallChains

end OMA.S_mo_8724

namespace OMA.S_mo_8724
namespace TopH

variable {n : ℕ} {X : Type} [TopologicalSpace X] {I : Type} [Fintype I]

/-- A signed simplicial presentation with a pairing for each colour. -/
structure Painted (n : ℕ) (I X : Type) [TopologicalSpace X] where
  sign : I → ℤ
  cell : I → C(Dl n, X)
  swap : Fin (n + 1) → Equiv.Perm I
  unit : ∀ i, sign i = 1 ∨ sign i = -1
  sq : ∀ a, swap a * swap a = 1
  neg : ∀ a i, sign (swap a i) = -sign i
  agree : ∀ a i (p : Dl n), p.1 a = 0 → cell i p = cell (swap a i) p

noncomputable def mass (e : I → ℤ) (s : I → C(Dl n, X)) : Cn X n :=
  ∑ i, e i • gen (s i)

/-- No positive multiple of this chain is a boundary. -/
def Essential (z : Cn X n) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ w, bd X n w ≠ k • z

theorem Essential.of_sub {z z' : Cn X n} (h : Essential z)
    {y : Cn X (n + 1)} (he : z - z' = bd X n y) : Essential z' := by
  intro k hk w hw
  apply h k hk (w + k • y)
  rw [map_add, map_nsmul, hw, ← he, ← smul_add, add_sub_cancel]

theorem Essential.smul {z : Cn X n} (h : Essential z) {k : ℕ} (hk : 0 < k) :
    Essential (k • z) := by
  intro m hm w
  rw [smul_smul]
  exact h _ (Nat.mul_pos hm hk) w

theorem essential_cycle (M : ClosedOrientedManifold n) :
    ∃ z : Cn M.Carrier n, bdp _ n z = 0 ∧ Essential z := by
  let K := chains.obj (TopCat.of M.Carrier)
  obtain ⟨η, hη⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).1
    inferInstance (M.orientation.symm 1)
  refine ⟨(K.iCycles n).hom η, congrArg (fun g => g.hom η) (K.iCycles_d n (n - 1)), ?_⟩
  intro k hk w hw
  have h0 : (K.homologyπ n).hom (k • η) = 0 :=
    (pi_zero_iff K n _).2 ⟨w, by rw [map_nsmul]; exact hw⟩
  rw [map_nsmul, hη] at h0
  have h : M.orientation (k • M.orientation.symm 1) = 0 := (congrArg M.orientation h0).trans (map_zero _)
  rw [map_nsmul, LinearEquiv.apply_symm_apply, nsmul_eq_mul, mul_one] at h
  exact (Nat.cast_ne_zero.mpr hk.ne') h

theorem mass_eq (e : I → ℤ) (s : I → C(Dl n, X)) :
    SmallChains.Phi X n (∑ i, e i • Finsupp.single (s i) (1 : ℤ)) = mass e s := by
  rw [map_sum, mass]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, SmallChains.Phi, SmallChains.lc_single]
  rfl

theorem painted_essential (hn : 1 ≤ n) (M : ClosedOrientedManifold n) :
    ∃ (I : Type) (_ : Fintype I) (u : Painted n I M.Carrier), Essential (mass u.sign u.cell) := by
  obtain ⟨z, hz, he⟩ := essential_cycle M
  obtain ⟨x, rfl⟩ : ∃ x, z = SmallChains.Phi M.Carrier n x :=
    ⟨_, (SmallChains.Phi_Psi M.Carrier n z).symm⟩
  have hx : SmallChains.dA x = 0 := by
    cases n with
    | zero => omega
    | succ m =>
      have h : SmallChains.Phi M.Carrier m (SmallChains.dA x) = 0 :=
        (SmallChains.d_Phi M.Carrier m x).symm.trans hz
      rw [← SmallChains.Psi_Phi M.Carrier m (SmallChains.dA x), h, map_zero]
  obtain ⟨I, hI, _, e, s, ν, x', y, h1, h2, h3, h4, rfl, h5⟩ :=
    SmallChains.coloured_cycle n x hx
  refine ⟨I, hI, ⟨e, s, ν, h1, h2, h3, h4⟩, he.of_sub (y := SmallChains.Phi _ (n + 1) y) ?_⟩
  change SmallChains.Phi M.Carrier n x - mass e s = _
  rw [← mass_eq, ← map_sub, h5]
  exact (SmallChains.d_Phi M.Carrier n y).symm

theorem detected {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (z : Cn X n) (hz : bdp _ n z = 0) (he : Essential (push f n z)) :
    ∃ c : (integerHomology n).obj (TopCat.of X),
      ((integerHomology n).map (TopCat.ofHom f)) c ≠ 0 := by
  obtain ⟨η, hη⟩ := exists_cycle (chains.obj (TopCat.of X)) n z hz
  refine ⟨((chains.obj (TopCat.of X)).homologyπ n).hom η, fun h => ?_⟩
  obtain ⟨w, hw⟩ := (map_pi_zero_iff f n η).1 h
  exact he 1 one_pos w (by rw [hη] at hw; rw [one_smul]; exact hw)

end TopH
end OMA.S_mo_8724

namespace OMA.S_mo_8724.TopH

open Finset

abbrev Face (n : ℕ) := {w : Finset (Fin (n + 1)) // w ≠ univ}

def OnFace {n : ℕ} (w : Face n) (p : Dl n) : Prop := ∀ i ∉ w.val, p.1 i = 0

/-- A signed family with commuting involutions at incident walls of the permutohedron. -/
structure Sheets (n : ℕ) (S X : Type) [TopologicalSpace X] where
  sign : S → ℤ
  cell : S → C(Dl n, X)
  step : Face n → Equiv.Perm S
  unit : ∀ s, sign s = 1 ∨ sign s = -1
  sq : ∀ w, step w * step w = 1
  neg : ∀ w s, sign (step w s) = -sign s
  agree : ∀ w s p, OnFace w p → cell s p = cell (step w s) p
  commute : ∀ v w, v ≤ w → Commute (step v) (step w)

variable {I S X : Type} [TopologicalSpace X] {n : ℕ}

open Helper2 in
theorem Painted.sheets [Fintype I] (u : Painted n I X) :
    ∃ (S : Type) (_ : Fintype S) (d : Sheets n S X) (k : ℕ), 0 < k ∧
      mass d.sign d.cell = k • mass u.sign u.cell ∧
      ∃ a : S → I, ∀ s, d.cell s = u.cell (a s) := by
  classical
  let R := fun (w : Face n) (i j : I) => ∀ p : Dl n, OnFace w p → u.cell i p = u.cell j p
  have hr : ∀ w, Equivalence (R w) := fun w =>
    ⟨fun _ _ _ => rfl, fun h _ hp => (h _ hp).symm, fun h g _ hp => (h _ hp).trans (g _ hp)⟩
  have hm : ∀ {v w}, v < w → ∀ i j, R w i j → R v i j :=
    fun {v w} h i j e p hp => e p fun a ha => hp a fun h' => ha ((show v.val ⊆ w.val from h.le) h')
  let H := {μ : Face n → Equiv.Perm I // Admissible R u.sign μ}
  have hH : Nonempty H := by
    have pick : ∀ w : Face n, ∃ a, a ∉ w.val := fun w => by
      by_contra! hh
      exact w.property (eq_univ_of_forall hh)
    choose a ha using pick
    refine ⟨fun w => u.swap (a w), fun w => u.sq _, fun w i p hp => u.agree _ i p (hp _ (ha w)),
      fun w => u.neg _⟩
  let t : Face n → H × I → H × I := fun w p =>
    (⟨twist w p.1.val, Admissible.twist hr hm p.1.property w⟩, p.1.val w p.2)
  let val : H × I → (Face n → Equiv.Perm I) × I := fun p => (p.1.val, p.2)
  have inj : Function.Injective val := fun p q he =>
    Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (@Prod.snd (Face n → Equiv.Perm I) I) he)
  have ht : ∀ w, Function.Involutive (t w) := fun w p =>
    inj (move_move w (val p) p.1.property.invol)
  let T : Face n → Equiv.Perm (H × I) := fun w => ⟨t w, t w, ht w, ht w⟩
  have comm : ∀ v w, v ≤ w → Commute (T v) (T w) := by
    intro v w h
    rcases h.eq_or_lt with rfl | h'
    · exact Commute.refl _
    exact Equiv.ext fun p => inj (move_comm h' (val p) p.1.property.invol)
  let d : Sheets n (H × I) X :=
    ⟨fun p => u.sign p.2, fun p => u.cell p.2, T, fun p => u.unit _,
      fun w => Equiv.ext (ht w), fun w p => p.1.property.sign w p.2,
      fun w p => p.1.property.face w p.2, comm⟩
  let _ : Fintype H := Fintype.ofFinite _
  refine ⟨H × I, inferInstance, d, Fintype.card H, Fintype.card_pos, ?_, Prod.snd, fun _ => rfl⟩
  unfold mass
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_const (s := (univ : Finset H)) (∑ i, u.sign i • gen (u.cell i))).trans
    (by rw [card_univ])

theorem sheets_essential (hn : 1 ≤ n) (M : ClosedOrientedManifold n) :
    ∃ (S : Type) (_ : Fintype S) (d : Sheets n S M.Carrier), Essential (mass d.sign d.cell) := by
  obtain ⟨I, _, u, hu⟩ := painted_essential hn M
  obtain ⟨S, _, d, k, hk, hd, _⟩ := u.sheets
  exact ⟨S, inferInstance, d, hd.symm ▸ hu.smul hk⟩

end OMA.S_mo_8724.TopH

namespace OMA.S_mo_8724.SmallChains

open Filter Topology

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

/-- A signed sum of singular simplices, in the concrete free abelian group. -/
noncomputable def total [Fintype S] (e : S → ℤ) (f : S → C(Dl n, X)) : A n X :=
  ∑ i, e i • Finsupp.single (f i) 1

theorem pA_total [Fintype S] (e : S → ℤ) (f : S → C(Dl n, X)) (g : C(X, Y)) :
    pA g (total e f) = total e (fun i => g.comp (f i)) := by
  simp only [total, map_sum, map_zsmul, pA_single]

theorem pA_iter (g : C(X, Y)) (k : ℕ) (x : A n X) :
    pA g (SA^[k] x) = SA^[k] (pA g x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', pA_SA, ih, Function.iterate_succ_apply']

theorem dA_iter (k : ℕ) (x : A (n + 1) X) :
    dA (SA^[k] x) = SA^[k] (dA x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', dA_SA, ih, Function.iterate_succ_apply']

theorem iter_homol (k : ℕ) (x : A (n + 1) X) (hx : dA x = 0) :
    ∃ w, x - SA^[k] x = dA w := by
  induction k generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (SA x) (by rw [dA_SA, hx, map_zero])
    refine ⟨TA x + w, ?_⟩
    rw [Function.iterate_succ_apply, map_add, dA_TA, hx, map_zero, ← hw]
    abel

noncomputable def facet (i : Fin (n + 1)) : C(Dl n, Dl (n + 1)) :=
  aff fun k => vx (i.succAbove k)

theorem facet_zero (i : Fin (n + 1)) (p : Dl n) : (facet i p).1 i = 0 := by
  simp [facet, aff_val, vx_val]

/-- Subdivision makes a linear relation which holds locally on a simplex apply to every piece. -/
theorem small_kernel {M : Type} [AddCommGroup M] [Module ℤ M]
    (L : A (n + 1) X →ₗ[ℤ] M) (s : C(Dl (n + 1), X))
    (h : ∀ p : Dl (n + 1), ∃ U ∈ 𝓝 p, ∀ v : C(Dl (n + 1), Dl (n + 1)),
      (∀ t, v t ∈ U) → L (Finsupp.single (s.comp v) 1) = 0) :
    ∀ᶠ k : ℕ in atTop, L (SA^[k] (Finsupp.single s (1 : ℤ))) = 0 := by
  choose U hU hu using h
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set (Dl (n + 1))))
    (c := fun p => interior (U p)) isCompact_univ (fun _ => isOpen_interior)
    (fun x _ => Set.mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩)
  have hq : (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hq
  filter_upwards [eventually_ge_atTop k] with j hj
  rw [single_eq_R, SA_iter_R]
  change R s _ ∈ LinearMap.ker L
  refine map_supp (R s) _ _ (fun u hu' => ?_) _ (sd_iter (n + 1) (n + 1) vx 1 zero_le_one
    (fun i j => (Metric.dist_le_diam_of_mem (bounded_stdSimplex _) (vx i).2 (vx j).2).trans
      diam_stdSimplex_le) j)
  rw [R_single, LinearMap.mem_ker]
  obtain ⟨p, hp⟩ := H (u 0) (Set.mem_univ _)
  refine hu p (aff u) fun t => interior_subset (hp ?_)
  have hlt := lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) hq.le hj) hk
  exact aff_mem u t (Metric.ball (u 0).1 δ) (convex_ball _ _) fun i =>
    lt_of_le_of_lt ((hu' i 0).trans (le_of_eq (mul_one _))) hlt

variable [Fintype S]

/-- Boundary identifications may vary with the point, provided each holds on a neighbourhood. -/
theorem local_cycle (e : S → ℤ) (he : ∀ s, e s ≠ 0) (f : S → C(Dl (n + 2), X))
    (h : ∀ i : Fin (n + 2), ∀ p : Dl (n + 1), ∃ u : Equiv.Perm S, u * u = 1 ∧
      (∀ s, e (u s) = -e s) ∧ ∀ᶠ t in 𝓝 p, ∀ s, f (u s) (facet i t) = f s (facet i t)) :
    ∃ k : ℕ, dA (SA^[k] (total e f)) = 0 := by
  let L : A (n + 1) (Dl (n + 2)) →ₗ[ℤ] A (n + 1) X := ∑ s, e s • pA (f s)
  have hsmall : ∀ᶠ k : ℕ in atTop, ∀ i : Fin (n + 2),
      L (SA^[k] (Finsupp.single (facet i) 1)) = 0 := by
    rw [eventually_all]
    intro i
    refine small_kernel L (facet i) fun p => ?_
    obtain ⟨u, h1, h2, h3⟩ := h i p
    refine ⟨_, h3, fun v hv => ?_⟩
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, pA_single]
    refine Helper6.signed_sum_zero u h1 e h2 _ (fun s => ?_) he
    exact congrArg (fun g => Finsupp.single g (1 : ℤ))
      (ContinuousMap.ext fun t => hv t s)
  obtain ⟨k, hk⟩ := hsmall.exists
  refine ⟨k, ?_⟩
  rw [dA_iter, ← Module.End.pow_apply]
  simp only [total, map_sum, map_zsmul, dA_single, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have hi := hk i
  simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, pA_iter, pA_single] at hi
  have hi' := congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z) hi
  rw [smul_zero, Finset.smul_sum] at hi'
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) hi'
  rw [smul_comm, Module.End.pow_apply]
  rfl

end OMA.S_mo_8724.SmallChains

namespace OMA.S_mo_8724.SmallChains
open Filter Topology

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} [Fintype S]

theorem paired_cycle (e : S → ℤ) (he : ∀ s, e s ≠ 0) (f : S → C(Dl (n + 2), X))
    (h : ∀ i : Fin (n + 2), ∃ u : Equiv.Perm S, u * u = 1 ∧
      (∀ s, e (u s) = -e s) ∧ ∀ s (p : Dl (n + 2)), p.val i = 0 → f (u s) p = f s p) :
    dA (total e f) = 0 := by
  simp only [total, map_sum, map_zsmul, dA_single, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨u, h1, h2, h3⟩ := h i
  refine Helper6.signed_sum_zero u h1 e h2 _ (fun s => ?_) he
  have hh : (f (u s)).comp (facet i) = (f s).comp (facet i) :=
    ContinuousMap.ext fun p => h3 s _ (facet_zero i p)
  exact congrArg (fun g => (-1 : ℤ) ^ (i : ℕ) • Finsupp.single g (1 : ℤ)) hh

theorem phi_cycle {x : A (n + 2) X} (hx : dA x = 0) :
    TopH.bdp _ (n + 1) (Phi X (n + 1) x) = 0 :=
  (d_Phi X n x).trans (by rw [hx, map_zero])

theorem phi_iter {x : A (n + 1) X} (hx : dA x = 0)
    (he : TopH.Essential (Phi X n x)) (k : ℕ) :
    TopH.Essential (Phi X n (SA^[k] x)) := by
  obtain ⟨w, hw⟩ := iter_homol k x hx
  refine he.of_sub (y := Phi X (n + 1) w) ?_
  rw [← map_sub, hw]
  exact (d_Phi X n w).symm

theorem detect_local (e : S → ℤ) (he : ∀ s, e s ≠ 0) (f : S → C(Dl (n + 2), X))
    (h : ∀ i : Fin (n + 2), ∀ p : Dl (n + 1), ∃ u : Equiv.Perm S, u * u = 1 ∧
      (∀ s, e (u s) = -e s) ∧ ∀ᶠ t in 𝓝 p, ∀ s, f (u s) (facet i t) = f s (facet i t))
    (g : C(X, Y)) (ht : dA (total e (fun s => g.comp (f s))) = 0)
    (hm : TopH.Essential (TopH.mass e (fun s => g.comp (f s)))) :
    ∃ c : (integerHomology (n + 1)).obj (TopCat.of X),
      ((integerHomology (n + 1)).map (TopCat.ofHom g)) c ≠ 0 := by
  obtain ⟨k, hk⟩ := local_cycle e he f h
  refine TopH.detected g _ (phi_cycle hk) ?_
  unfold TopH.push
  rw [map_Phi, pA_iter, pA_total]
  exact phi_iter ht (by rw [total, TopH.mass_eq]; exact hm) k

theorem mass_push (g : C(X, Y)) (e : S → ℤ) (f : S → C(Dl (n + 1), X)) :
    TopH.push g n (TopH.mass e f) = TopH.mass e (fun s => g.comp (f s)) := by
  simp only [TopH.mass, map_sum, map_zsmul, TopH.push_gen]

/-- Package the homotopies as simplices in the path space. -/
theorem paths_essential (e : S → ℤ) (f : S → C(Dl (n + 2), C(unitInterval, Y)))
    (h : dA (total e f) = 0) (g g' : S → C(Dl (n + 2), Y))
    (h0 : ∀ s p, f s p 0 = g s p) (h1 : ∀ s p, f s p 1 = g' s p)
    (he : TopH.Essential (TopH.mass e g)) : TopH.Essential (TopH.mass e g') := by
  let ev : unitInterval → C(C(unitInterval, Y), Y) := fun t =>
    ⟨fun q => q t, continuous_id.eval continuous_const⟩
  have hh := phi_cycle h
  rw [total, TopH.mass_eq] at hh
  obtain ⟨w, hw⟩ := TopH.htpy (X := C(unitInterval, Y))
    ⟨fun q => q.2 q.1, continuous_snd.eval continuous_fst⟩
    (ev 0) (ev 1) (fun _ => rfl) (fun _ => rfl) hh
  have g0 : (fun s => (ev 0).comp (f s)) = g := funext fun s => ContinuousMap.ext (h0 s)
  have g1 : (fun s => (ev 1).comp (f s)) = g' := funext fun s => ContinuousMap.ext (h1 s)
  rw [mass_push, mass_push, g0, g1] at hw
  exact he.of_sub (y := w) (by rw [hw]; abel)

end OMA.S_mo_8724.SmallChains

namespace Helper6.RankTile

open Finset Topology
open OMA.S_mo_8724
noncomputable section

abbrev Cut (α : Type) [Fintype α] := {B : Finset α // B.Nonempty ∧ B ≠ univ}

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A strict gap in the ordered list of simplex coordinates. -/
def Gap (r : ℝ) (p : stdSimplex ℝ α) (B : Cut α) : Prop :=
  ∀ i ∈ B.val, ∀ j ∉ B.val, 1 < r * (p.val j - p.val i)

theorem gap_open (r : ℝ) (B : Cut α) : IsOpen {p : stdSimplex ℝ α | Gap r p B} := by
  simp only [Gap, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun hi =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun hj =>
      isOpen_lt continuous_const ?_
  exact continuous_const.mul (((continuous_apply j).comp continuous_subtype_val).sub
    ((continuous_apply i).comp continuous_subtype_val))

theorem has_gap (p : stdSimplex ℝ α) {a : α} (ha : p.val a = 0) :
    ∃ (r : ℝ) (B : Cut α), 0 < r ∧ Gap r p B := by
  let D := univ.filter fun j => 0 < p.val j
  have hn : D.Nonempty := by
    by_contra! h
    have h0 : ∀ i, p.val i = 0 := fun i => le_antisymm (le_of_not_gt fun hi =>
      (Finset.notMem_empty i) (h ▸ (mem_filter.mpr ⟨mem_univ _, hi⟩ : i ∈ D))) (p.2.1 i)
    have h1 := p.2.2
    simp [h0] at h1
  obtain ⟨b, hb, hmin⟩ := D.exists_min_image p.val hn
  have hpos := (mem_filter.mp hb).2
  have hB : Dᶜ ≠ univ := by
    intro he
    exact (mem_compl.mp (show b ∈ Dᶜ from he.symm ▸ mem_univ b)) hb
  refine ⟨2 / p.val b, ⟨Dᶜ, ⟨a, mem_compl.mpr (by simp [D, ha])⟩, hB⟩, by positivity, ?_⟩
  intro i hi j hj
  have hi' : p.val i = 0 := le_antisymm
    (le_of_not_gt fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩)) (p.2.1 i)
  have hj' : j ∈ D := Classical.byContradiction fun h => hj (mem_compl.mpr h)
  rw [hi', sub_zero, div_mul_eq_mul_div, lt_div_iff₀ hpos]
  linarith [hmin j hj']

theorem gap_scale (α : Type) [Fintype α] [DecidableEq α] :
    ∃ r : ℝ, 0 < r ∧ ∀ p : stdSimplex ℝ α, ∀ a, p.val a = 0 → ∃ B : Cut α, Gap r p B := by
  let U := fun r : ℝ => {p : stdSimplex ℝ α | ∀ a, 0 < p.val a} ∪
    ⋃ B : Cut α, {p | Gap r p B}
  have hU : ∀ r, IsOpen (U r) := by
    intro r
    refine IsOpen.union ?_ (isOpen_iUnion (gap_open r))
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)
  have hc : (Set.univ : Set (stdSimplex ℝ α)) ⊆ ⋃ r, U r := by
    intro p _
    by_cases h : ∀ a, 0 < p.val a
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl h⟩
    push Not at h
    obtain ⟨a, ha⟩ := h
    obtain ⟨r, B, hr, hg⟩ := has_gap p (le_antisymm ha (p.2.1 a))
    exact Set.mem_iUnion.mpr ⟨r, Or.inr (Set.mem_iUnion.mpr ⟨B, hg⟩)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hc
  let r : ℝ := 1 + ∑ x ∈ s, |x|
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, fun p a ha => ?_⟩
  obtain ⟨x, hx, hp⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
  rcases hp with h | h
  · exact absurd (h a) ha.not_gt
  obtain ⟨B, hB⟩ := Set.mem_iUnion.mp h
  have hxr : |x| ≤ r := by
    have h1 := single_le_sum (f := fun x : ℝ => |x|) (fun z _ => abs_nonneg z) hx
    unfold r; linarith
  by_cases hxp : 0 ≤ x
  · refine ⟨B, fun i hi j hj => ?_⟩
    have H := hB i hi j hj
    have h1 : 0 ≤ p.val j - p.val i := by
      by_contra! h2
      linarith [mul_nonpos_of_nonneg_of_nonpos hxp h2.le]
    exact H.trans_le (mul_le_mul_of_nonneg_right ((le_abs_self x).trans hxr) h1)
  · let B' : Cut α := ⟨B.valᶜ, by simpa [nonempty_iff_ne_empty] using B.property.2,
      by simpa using B.property.1.ne_empty⟩
    refine ⟨B', fun i hi j hj => ?_⟩
    have hj' : j ∈ B.val := Classical.byContradiction fun h => hj (mem_compl.mpr h)
    have H := hB j hj' i (mem_compl.mp hi)
    have h1 : 0 ≤ p.val j - p.val i := by
      by_contra! h2
      nlinarith
    have hx' : -x ≤ r := (neg_le_abs x).trans hxr
    nlinarith [mul_le_mul_of_nonneg_right hx' h1]

def ramp (t : ℝ) := max 0 (min 2 (1 + t))

theorem ramp_add (t : ℝ) : ramp t + ramp (-t) = 2 := by
  unfold ramp
  rcases le_total t (-1) with h | h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by norm_num)]; norm_num
  rcases le_total t 1 with h' | h'
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num), min_eq_right (by linarith),
      max_eq_left (by linarith)]; norm_num

/-- Replace the ranks of coordinates by a continuous pairwise comparison. -/
def rank (r : ℝ) (p : stdSimplex ℝ α) (i : α) : ℝ := ∑ j, ramp (r * (p.val i - p.val j))

theorem rank_cont (r : ℝ) : Continuous (rank (α := α) r) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.max (continuous_const.min (continuous_const.add (continuous_const.mul
    (((continuous_apply i).comp continuous_subtype_val).sub
      ((continuous_apply j).comp continuous_subtype_val)))))

theorem rank_lam (r : ℝ) (p : stdSimplex ℝ α) (B : Finset α) :
    lam (rank r p) B = ∑ i ∈ B, ∑ j ∈ Bᶜ, ramp (r * (p.val i - p.val j)) := by
  let g (i j : α) := ramp (r * (p.val i - p.val j))
  have hd : ∑ i ∈ B, ∑ j ∈ B, g i j = (B.card : ℝ)^2 := by
    have h1 : (∑ i ∈ B, ∑ j ∈ B, g i j) + (∑ i ∈ B, ∑ j ∈ B, g j i) =
        ∑ _i ∈ B, ∑ _j ∈ B, (2 : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold g
      rw [show r * (p.val j - p.val i) = -(r * (p.val i - p.val j)) by ring, ramp_add]
    rw [sum_comm (f := fun i j => g j i)] at h1
    simp only [sum_const, nsmul_eq_mul] at h1
    nlinarith
  have h2 : ∀ i, rank r p i = (∑ j ∈ B, g i j) + ∑ j ∈ Bᶜ, g i j :=
    fun i => (sum_add_sum_compl B (g i)).symm
  unfold lam
  simp only [h2, sum_add_distrib, hd, add_sub_cancel_left]
  rfl

theorem rank_total (r : ℝ) (p : stdSimplex ℝ α) : lam (rank r p) univ = 0 := by
  simp [rank_lam]

theorem rank_nonneg (r : ℝ) (p : stdSimplex ℝ α) (B : Finset α) :
    0 ≤ lam (rank r p) B := by
  rw [rank_lam]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_left _ _

theorem rank_gap {r : ℝ} {p : stdSimplex ℝ α} {B : Cut α} (h : Gap r p B) :
    lam (rank r p) B.val = 0 := by
  rw [rank_lam]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  unfold ramp
  exact max_eq_left ((min_le_right _ _).trans (by nlinarith [h i hi j (mem_compl.mp hj)]))

end
end Helper6.RankTile

namespace Helper6.RankTile

open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {x : α → ℝ}

theorem nested (hx : ∀ A, 0 ≤ lam x A) {A B : Finset α}
    (hA : lam x A < 1) (hB : lam x B < 1) : A ⊆ B ∨ B ⊆ A := by
  by_contra! h
  have := one_le_mul_of_one_le_of_one_le (one_le_card_sdiff h.1) (one_le_card_sdiff h.2)
  nlinarith [lam_add x A B, hx (A ∩ B), hx (A ∪ B)]

theorem low (hx : ∀ A, 0 ≤ lam x A) {A : Finset α} (hA : lam x A < 1/2)
    {i j : α} (hi : i ∈ A) (hj : j ∉ A) : x i + 1 < x j := by
  have h1 := hx (A.erase i)
  have h2 := hx (insert j A)
  have h3 : (↑(A.erase i).card : ℝ) + 1 = A.card := by exact_mod_cast card_erase_add_one hi
  have h4 : (↑(insert j A).card : ℝ) = (A.card : ℝ) + 1 := by exact_mod_cast card_insert_of_notMem hj
  have h5 := add_sum_erase A x hi
  unfold lam at *
  rw [sum_insert hj, h4] at h2
  rw [show ((A.erase i).card : ℝ) = A.card - (1 : ℝ) by linarith] at h1
  nlinarith

def weight (x : α → ℝ) (i : α) := ∏ j, max 0 (x i + 1 - x j)

theorem weight_nn (x : α → ℝ) (i : α) : 0 ≤ weight x i :=
  prod_nonneg fun _ _ => le_max_left _ _

theorem weight_pos [Nonempty α] (x : α → ℝ) : 0 < ∑ i, weight x i := by
  obtain ⟨i, hi, hm⟩ := univ.exists_max_image x univ_nonempty
  refine sum_pos' (fun i _ => weight_nn x i) ⟨i, hi, prod_pos fun j hj => ?_⟩
  exact lt_of_lt_of_le (by linarith [hm j hj]) (le_max_right _ (x i + 1 - x j))

def point [Nonempty α] (x : α → ℝ) : stdSimplex ℝ α :=
  ⟨fun i => weight x i / ∑ j, weight x j,
    fun i => div_nonneg (weight_nn _ _) (weight_pos x).le, by
      rw [← Finset.sum_div, div_self (weight_pos x).ne']⟩

theorem point_cont [Nonempty α] : Continuous (point (α := α)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => Continuous.div ?_ ?_ (fun x =>
    (weight_pos x).ne')) _
  · unfold weight; fun_prop
  · unfold weight; fun_prop

theorem point_zero [Nonempty α] (hx : ∀ A, 0 ≤ lam x A) (B : Cut α)
    (hB : lam x B.val < 1/2) {i : α} (hi : i ∈ B.val) : (point x).val i = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ B.val := by
    by_contra! h
    exact B.property.2 (eq_univ_of_forall h)
  have h : weight x i = 0 :=
    prod_eq_zero (mem_univ j) (max_eq_left (by linarith [low hx hB hi hj]))
  simp [point, h]

theorem gap_mem {r : ℝ} (hr : 0 < r) {p : stdSimplex ℝ α} {B : Cut α} (h : Gap r p B)
    {a : α} (ha : p.val a = 0) : a ∈ B.val := by
  by_contra hh
  obtain ⟨i, hi⟩ := B.property.1
  have h1 := h i hi a hh
  rw [ha] at h1
  nlinarith [p.2.1 i]

end
end Helper6.RankTile

namespace Helper6.RankTile
open Finset
open scoped ContDiff Manifold
open OMA.S_mo_8724
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

def equations (p : (α → ℝ) × (Cut α → ℝ)) : ℝ × (Cut α → ℝ) :=
  (lam p.1 univ, fun B => p.2 B ^ 2 - lam p.1 B.val)

abbrev Space (α : Type) [Fintype α] := {p // equations (α := α) p = 0}

theorem smooth_eq : ContDiff ℝ ∞ (equations (α := α)) := by
  unfold equations lam
  refine ContDiff.prodMk (by fun_prop) (contDiff_pi.mpr fun c => ?_)
  fun_prop

theorem spec {p : (α → ℝ) × (Cut α → ℝ)} (hp : equations p = 0) :
    lam p.1 univ = 0 ∧ (∀ c : Cut α, p.2 c ^ 2 = lam p.1 c.val) ∧ ∀ B, 0 ≤ lam p.1 B := by
  have h0 : lam p.1 univ = 0 := congrArg Prod.fst hp
  have h1 : ∀ c : Cut α, p.2 c ^ 2 = lam p.1 c.val := fun c =>
    sub_eq_zero.mp (congrFun (congrArg Prod.snd hp) c)
  refine ⟨h0, h1, fun B => ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hb
  · simp [lam]
  by_cases h : B = univ
  · rw [h, h0]
  exact (h1 ⟨B, hb, h⟩) ▸ sq_nonneg _

theorem derivative (p v : (α → ℝ) × (Cut α → ℝ)) :
    fderiv ℝ equations p v =
      (∑ i, v.1 i, fun c => 2 * p.2 c * v.2 c - ∑ i ∈ c.val, v.1 i) := by
  have h1 : HasDerivAt (fun t : ℝ => equations (p + t • v)) (fderiv ℝ equations p v) 0 := by
    have h := ((smooth_eq (α := α)).differentiable (by simp) (p + (0 : ℝ) • v)).hasFDerivAt
    have h' : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h2 := h.comp_hasDerivAt (0 : ℝ) h'
    simp only [zero_smul, add_zero] at h2
    exact h2
  refine h1.unique ?_
  have key : ∀ A B D : ℝ, HasDerivAt (fun t : ℝ => A + t * B + t ^ 2 * D) B 0 := fun A B D => by
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const B).const_add A).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const D)).congr_deriv (by simp)
  refine HasDerivAt.prodMk ?_ (hasDerivAt_pi.mpr fun c => ?_)
  · refine (key (lam p.1 univ) (∑ i, v.1 i) 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    change lam (p.1 + t • v.1) univ = _
    rw [lam_line]; ring
  · refine (key (p.2 c ^ 2 - lam p.1 c.val) _ (v.2 c ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    change (p.2 c + t * v.2 c) ^ 2 - lam (p.1 + t • v.1) c.val = _
    rw [lam_line]; ring

theorem regular [Nonempty α] (p : (α → ℝ) × (Cut α → ℝ)) (hp : equations p = 0) :
    Function.Surjective (fderiv ℝ equations p) := by
  obtain ⟨h0, hy, hx⟩ := spec hp
  rintro ⟨t, s⟩
  classical
  let act := (univ.filter fun c : Cut α => p.2 c = 0).image Subtype.val
  have hact : ∀ B ∈ act, B.Nonempty ∧ B ≠ univ ∧ lam p.1 B < 1 := by
    intro B hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    exact ⟨c.2.1, c.2.2, by rw [← hy c, (mem_filter.mp hc).2]; norm_num⟩
  let g := fun B : Finset α => if h : B.Nonempty ∧ B ≠ univ then -s ⟨B, h⟩ else t
  obtain ⟨v, hv⟩ := chain_solve g (insert univ act) (fun B hB => by
    rcases mem_insert.mp hB with rfl | hB
    · exact univ_nonempty
    · exact (hact _ hB).1) (fun B hB D hD => by
      rcases mem_insert.mp hB with rfl | hB
      · exact Or.inr (subset_univ _)
      rcases mem_insert.mp hD with rfl | hD
      · exact Or.inl (subset_univ _)
      exact nested hx (hact _ hB).2.2 (hact _ hD).2.2)
  refine ⟨(v, fun c => if p.2 c = 0 then 0 else (s c + ∑ i ∈ c.val, v i) / (2 * p.2 c)), ?_⟩
  rw [derivative]
  refine Prod.ext ?_ (funext fun c => ?_)
  · simpa [g] using hv univ (mem_insert_self _ _)
  · by_cases hc : p.2 c = 0
    · have hca : c.val ∈ act := mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩
      have hh := hv c.val (mem_insert_of_mem hca)
      simp only [g, dif_pos c.property] at hh
      simp [hc, hh]
    · simp only [hc, if_false]
      field_simp
      ring

theorem compact : CompactSpace (Space α) := by
  have hcl : IsClosed {p | equations (α := α) p = 0} :=
    isClosed_singleton.preimage smooth_eq.continuous
  let M : ℝ := (Fintype.card α : ℝ) ^ 2
  refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hcl
    (((Metric.isBounded_Icc (fun _ : α => (0 : ℝ)) (fun _ => M)).prod
      (Metric.isBounded_Icc (fun _ : Cut α => -(1 + M)) (fun _ => 1 + M))).subset ?_))
  intro p hp
  obtain ⟨h0, hy, hx⟩ := spec hp
  have h1 : ∀ i, 0 ≤ p.1 i := fun i => by
    have := hx {i}
    simp only [lam, sum_singleton, card_singleton, Nat.cast_one, one_pow] at this
    linarith
  have h2 : ∑ i, p.1 i = M := by
    simp only [lam, card_univ] at h0
    exact sub_eq_zero.mp h0
  have h3 : ∀ c : Cut α, p.2 c ^ 2 ≤ M := fun c => by
    have h4 : ∑ i ∈ c.val, p.1 i ≤ ∑ i, p.1 i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h1 i
    rw [hy]; unfold lam
    nlinarith [sq_nonneg (c.val.card : ℝ)]
  refine ⟨⟨h1, fun i => ?_⟩, fun c => ?_, fun c => ?_⟩
  · rw [← h2]
    exact single_le_sum (fun j _ => h1 j) (mem_univ i)
  · change -(1 + M) ≤ p.2 c
    nlinarith [h3 c, sq_nonneg (p.2 c + 1)]
  · change p.2 c ≤ 1 + M
    nlinarith [h3 c, sq_nonneg (p.2 c - 1)]

end
end Helper6.RankTile

namespace Helper6.RankTile

open Finset Filter Topology
open OMA.S_mo_8724 OMA.S_mo_8724.TopH
open scoped Manifold ContDiff
noncomputable section

variable {n : ℕ} {S X : Type} [TopologicalSpace S] [DiscreteTopology S] [TopologicalSpace X]

abbrev Ix (n : ℕ) := Fin (n + 1)
abbrev Panel (n : ℕ) := Cut (Ix n)
abbrev Bit (n : ℕ) := Panel n → Bool

def label (B : Panel n) : Face n :=
  ⟨B.valᶜ, fun h => by
    obtain ⟨i, hi⟩ := B.property.1
    exact mem_compl.mp (show i ∈ B.valᶜ from h.symm ▸ mem_univ i) hi⟩

theorem label_antitone {A B : Panel n} (h : A.val ⊆ B.val) : label B ≤ label A :=
  show B.valᶜ ⊆ A.valᶜ from compl_le_compl h

variable (d : Sheets n S X)

def act (B : Panel n) : S ≃ₜ S where
  toEquiv := d.step (label B)
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

theorem act_sq (B : Panel n) : act d B * act d B = 1 :=
  Homeomorph.ext fun s => DFunLike.congr_fun (d.sq (label B)) s

theorem close_lam (z : Space (Ix n)) (B : Panel n) (h : |z.val.2 B| < 1/2) :
    lam z.val.1 B.val < 1/2 := by
  rw [← (spec z.property).2.1 B, ← sq_abs]
  nlinarith [abs_nonneg (z.val.2 B)]

theorem act_comm (z : Space (Ix n)) (A B : Panel n)
    (hA : |z.val.2 A| < 1/2) (hB : |z.val.2 B| < 1/2) : Commute (act d A) (act d B) := by
  have ha := close_lam z A hA
  have hb := close_lam z B hB
  have comm : Commute (d.step (label A)) (d.step (label B)) := by
    rcases nested (spec z.property).2.2 (A := A.val) (B := B.val) (by linarith) (by linarith) with h | h
    · exact (d.commute _ _ (label_antitone h)).symm
    · exact d.commute _ _ (label_antitone h)
  exact Homeomorph.ext fun s => DFunLike.congr_fun comm.eq s

def cover : FiberBundleCore (Bit n) (Space (Ix n)) S :=
  wallCore (fun B z => z.val.2 B) (fun _ => by fun_prop)
    (show (0 : ℝ) < 1/2 by norm_num) (act d) (act_sq d) (act_comm d)

def landing (r : ℝ) (i : Bit n) (p : Dl n) : Space (Ix n) :=
  ⟨(rank r p, fun B => side (i B) (Real.sqrt (lam (rank r p) B.val))), by
    refine Prod.ext (rank_total _ _) (funext fun B => ?_)
    change side (i B) (Real.sqrt (lam (rank r p) B.val)) ^ 2 - lam (rank r p) B.val = 0
    cases i B <;> simp [side, Real.sq_sqrt (rank_nonneg r p B.val)]⟩

theorem landing_cont (r : ℝ) (i : Bit n) : Continuous (landing r i) := by
  refine Continuous.subtype_mk ((rank_cont r).prodMk (continuous_pi fun B => ?_)) _
  have hc : Continuous (fun p : Dl n => Real.sqrt (lam (rank r p) B.val)) := by
    have H : Continuous (rank (α := Ix n) r) := rank_cont r
    unfold lam
    fun_prop
  cases i B
  · exact hc.neg
  · exact hc

theorem lands (r : ℝ) (i : Bit n) (p : Dl n) : landing r i p ∈ (cover d).baseSet i := by
  intro B
  change -(1/2 : ℝ) < side (i B) (side (i B) (Real.sqrt (lam (rank r p) B.val)))
  have h := Real.sqrt_nonneg (lam (rank r p) B.val)
  cases i B <;> simp only [side, Bool.false_eq_true, if_false, if_true, neg_neg] <;> linarith

/-- A continuous parametrisation of a lifted simplex. -/
def entry (r : ℝ) (a : Bit n × S) : C(Dl n, (cover d).TotalSpace) where
  toFun p := ((cover d).localTriv a.1).toOpenPartialHomeomorph.symm (landing r a.1 p, a.2)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p
    have ha : (landing r a.1 p, a.2) ∈ ((cover d).localTriv a.1).target :=
      ⟨lands d r a.1 p, trivial⟩
    exact ContinuousAt.comp (f := fun q => (landing r a.1 q, a.2)) (x := p)
      (((cover d).localTriv a.1).toOpenPartialHomeomorph.symm.continuousAt ha)
      ((landing_cont r a.1).prodMk continuous_const).continuousAt

def turn (B : Panel n) (i : Bit n) : Bit n := fun A => if A = B then !(i A) else i A

theorem change_turn (B : Panel n) (i : Bit n) : change (act d) i (turn B i) = act d B := by
  have aux : ∀ l : List (Panel n), l.Nodup → B ∈ l →
      (l.map (factor (act d) i (turn B i))).prod = act d B := by
    intro l
    induction l with
    | nil => simp
    | cons A l ih =>
      intro ha hc
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp ha
      rw [List.map_cons, List.prod_cons]
      by_cases h : A = B
      · subst A
        have he : (l.map (factor (act d) i (turn B i))).prod = 1 := by
          apply List.prod_eq_one
          intro f hf
          obtain ⟨E, he, rfl⟩ := List.mem_map.mp hf
          have hne : E ≠ B := fun h => hd (h ▸ he)
          simp [factor, turn, hne]
        rw [he, mul_one]
        unfold factor turn
        cases h' : i B <;> simp [h']
      · rw [ih hnd ((List.mem_cons.mp hc).resolve_left (Ne.symm h))]
        simp [factor, turn, h]
  exact aux _ (Finset.nodup_toList _) (by simp)

def switch (B : Panel n) : Equiv.Perm (Bit n × S) :=
  (show Function.Involutive (fun a : Bit n × S => (turn B a.1, d.step (label B) a.2)) from
    fun a => Prod.ext (funext fun c => by by_cases h : c = B <;> simp [turn, h])
      (DFunLike.congr_fun (d.sq (label B)) a.2)).toPerm _

theorem switch_squared (B : Panel n) : switch d B * switch d B = 1 :=
  Equiv.ext fun a => Prod.ext (funext fun c => by
    change turn B (turn B a.1) c = _
    by_cases h : c = B <;> simp [turn, h]) (DFunLike.congr_fun (d.sq (label B)) a.2)

theorem seam {r : ℝ} {p : Dl n} {B : Panel n} (h : Gap r p B) (a : Bit n × S) :
    entry d r (switch d B a) p = entry d r a p := by
  have hl : landing r (turn B a.1) p = landing r a.1 p := by
    refine Subtype.ext (Prod.ext rfl (funext fun A => ?_))
    by_cases he : A = B
    · subst A
      simp [landing, rank_gap h, side]
    · simp [landing, turn, he]
  let Z := cover d
  let j := turn B a.1
  have hj : landing r a.1 p ∈ Z.baseSet j := hl ▸ lands d r j p
  have h1 : Z.coordChange a.1 j (landing r a.1 p) a.2 = d.step (label B) a.2 :=
    DFunLike.congr_fun (change_turn d B a.1) a.2
  change (Z.localTriv j).toOpenPartialHomeomorph.symm (landing r (turn B a.1) p, d.step (label B) a.2) = _
  rw [hl, ← h1]
  exact congrArg (fun v => (⟨landing r a.1 p, v⟩ : Z.TotalSpace))
    (Z.coordChange_comp a.1 j (Z.indexAt _) _ ⟨⟨lands d r a.1 p, hj⟩, Z.mem_baseSet_at _⟩ a.2)

end
end Helper6.RankTile

namespace Helper6.RankTile

open Finset Filter Topology
open OMA.S_mo_8724 OMA.S_mo_8724.TopH
open scoped Manifold ContDiff
noncomputable section
variable {n : ℕ} {S X : Type} [TopologicalSpace S] [DiscreteTopology S] [TopologicalSpace X]
variable (d : Sheets n S X)

theorem project : ∃ g : C((cover d).TotalSpace, X), ∀ r a p,
    g (entry d r a p) = d.cell a.2 (point (rank r p)) := by
  let φ := fun (_ : Bit n) (u : Space (Ix n) × S) => d.cell u.2 (point u.1.val.1)
  have hc : ∀ i, Continuous (φ i) := by
    intro i
    have hs : Continuous d.cell := continuous_of_discreteTopology
    exact (hs.comp continuous_snd).eval (point_cont.comp (by fun_prop))
  have hc' : ∀ i j, ∀ z ∈ (cover d).baseSet i ∩ (cover d).baseSet j, ∀ s,
      φ j (z, (cover d).coordChange i j z s) = φ i (z, s) := by
    intro i j z hz s
    change d.cell (change (act d) i j s) (point z.val.1) = d.cell s (point z.val.1)
    unfold change
    induction (univ : Finset (Panel n)).toList with
    | nil => rfl
    | cons B l ih =>
      rw [List.map_cons, List.prod_cons]
      refine Eq.trans ?_ ih
      unfold factor
      split_ifs with h
      · rfl
      have hb := close_lam z B (abs_lt_of_sides h (hz.1 B) (hz.2 B))
      refine (d.agree (label B) _ _ ?_).symm
      intro b hb'
      exact point_zero (spec z.property).2.2 B hb
        (Classical.byContradiction fun h' => hb' (mem_compl.mpr h'))
  obtain ⟨g, hg⟩ := core_map (cover d) φ (fun i => (hc i).continuousOn) hc'
  exact ⟨g, fun r a p => hg a.1 _ (lands d r a.1 p) a.2⟩

def segment (h : C(Dl n, Dl n)) : C(Dl n × unitInterval, Dl n) where
  toFun u := ⟨(1 - u.2.val) • u.1.val + u.2.val • (h u.1).val,
    convex_stdSimplex ℝ _ u.1.property (h u.1).property (sub_nonneg.mpr u.2.2.2)
      u.2.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop

theorem segment_zero (h : C(Dl n, Dl n)) (p : Dl n) : segment h (p, 0) = p := by
  apply Subtype.ext
  simp [segment]

theorem segment_one (h : C(Dl n, Dl n)) (p : Dl n) : segment h (p, 1) = h p := by
  apply Subtype.ext
  simp [segment]

def opp (a : Ix (n + 1)) : Face (n + 1) := label ⟨{a}, singleton_nonempty a, by
  intro h
  have ht := congrArg Finset.card h
  simp [Ix] at ht⟩

end
end Helper6.RankTile

namespace Helper6.RankTile

open Finset Filter Topology
open OMA.S_mo_8724 OMA.S_mo_8724.TopH
open scoped Manifold ContDiff
noncomputable section
variable {n : ℕ} {S X : Type} [TopologicalSpace X]

theorem opp_iff (a : Ix (n + 1)) (p : Dl (n + 1)) (ha : p.val a = 0) :
    OnFace (opp a) p := by
  intro i hi
  have hia : i = a := by
    by_contra h
    exact hi (mem_compl.mpr (mt mem_singleton.mp h))
  rwa [hia]

theorem nonzero (d : Sheets n S X) (s : S) : d.sign s ≠ 0 := by
  rcases d.unit s with h | h <;> omega

theorem comparison [Fintype S] (d : Sheets (n + 1) S X)
    (he : Essential (mass d.sign d.cell)) (h : C(Dl (n + 1), Dl (n + 1)))
    (hh : ∀ p : Dl (n + 1), ∀ a, p.val a = 0 → (h p).val a = 0) :
    Essential (mass d.sign (fun s => (d.cell s).comp h)) := by
  let H := fun s => ((d.cell s).comp (segment h)).curry
  have hc : SmallChains.dA (SmallChains.total d.sign H) = 0 := by
    apply SmallChains.paired_cycle _ (nonzero d)
    intro a
    refine ⟨d.step (opp a), d.sq _, d.neg _, fun s p hp => ContinuousMap.ext fun t => ?_⟩
    refine (d.agree (opp a) s (segment h (p, t)) (opp_iff a _ ?_)).symm
    simp [segment, hp, hh p a hp]
  exact SmallChains.paths_essential _ H hc d.cell _ (fun s p => by
      change d.cell s (segment h (p, 0)) = _
      rw [segment_zero]) (fun s p => by
      change d.cell s (segment h (p, 1)) = d.cell s (h p)
      rw [segment_one]) he

variable [TopologicalSpace S] [DiscreteTopology S] [Fintype S]

theorem survives (d : Sheets (n + 1) S X) (he : Essential (mass d.sign d.cell)) :
    ∃ (g : C((cover d).TotalSpace, X))
      (c : (integerHomology (n + 1)).obj (TopCat.of (cover d).TotalSpace)),
      ((integerHomology (n + 1)).map (TopCat.ofHom g)) c ≠ 0 := by
  obtain ⟨r, hr, hg⟩ := gap_scale (Ix (n + 1))
  let h : C(Dl (n + 1), Dl (n + 1)) := ⟨fun p => point (rank r p), point_cont.comp (rank_cont r)⟩
  have hh : ∀ p : Dl (n + 1), ∀ a, p.val a = 0 → (h p).val a = 0 := by
    intro p a hp
    obtain ⟨B, hb⟩ := hg p a hp
    exact point_zero (rank_nonneg r p) B (by rw [rank_gap hb]; norm_num) (gap_mem hr hb hp)
  obtain ⟨g, gentry⟩ := project d
  let e := fun a : Bit (n + 1) × S => d.sign a.2
  have en : ∀ a, e a ≠ 0 := fun a => nonzero d a.2
  have ge : (fun a => g.comp (entry d r a)) = fun a => (d.cell a.2).comp h :=
    funext fun a => ContinuousMap.ext fun p => gentry _ _ _
  refine ⟨g, SmallChains.detect_local e en (entry d r) ?_ g ?_ ?_⟩
  · intro i p
    obtain ⟨B, hb⟩ := hg _ i (SmallChains.facet_zero i p)
    refine ⟨switch d B, switch_squared d B, fun a => d.neg (label B) a.2, ?_⟩
    filter_upwards [((gap_open r B).preimage (SmallChains.facet i).continuous).mem_nhds hb]
      with t ht a
    exact seam d ht a
  · rw [ge]
    apply SmallChains.paired_cycle e en
    intro a
    let u : Equiv.Perm (Bit (n + 1) × S) :=
      Equiv.prodCongr (Equiv.refl _) (d.step (opp a))
    refine ⟨u, Equiv.ext (fun s => Prod.ext rfl (DFunLike.congr_fun (d.sq (opp a)) s.2)),
      fun s => d.neg _ s.2, fun s p hp => ?_⟩
    exact (d.agree _ s.2 _ (opp_iff a _ (hh p a hp))).symm
  · rw [ge]
    have hm : mass e (fun a => (d.cell a.2).comp h) =
        Fintype.card (Bit (n + 1)) • mass d.sign (fun s => (d.cell s).comp h) := by
      unfold mass
      rw [Fintype.sum_prod_type]
      exact (sum_const (s := (univ : Finset (Bit (n + 1))))
        (∑ s, d.sign s • gen ((d.cell s).comp h))).trans (by rw [card_univ])
    rw [hm]
    exact (comparison d he h hh).smul Fintype.card_pos

end
end Helper6.RankTile

namespace Helper6.RankTile
open OMA.S_mo_8724
open scoped Manifold ContDiff
variable {S : Type} [TopologicalSpace S] [DiscreteTopology S]

variable {ι B : Type} [TopologicalSpace B] (Z : FiberBundleCore ι B S)

/-- Each sheet of a bundle chart projects homeomorphically to its base. -/
def sheet (i : ι) (s : S) : OpenPartialHomeomorph Z.TotalSpace B where
  toFun := Z.proj
  invFun b := (Z.localTriv i).toOpenPartialHomeomorph.symm (b, s)
  source := (Z.localTriv i).source ∩ (Z.localTriv i) ⁻¹' (Prod.snd ⁻¹' {s})
  target := Z.baseSet i
  map_source' := fun _ hx => hx.1
  map_target' := by
    intro b hb
    have h : (b, s) ∈ (Z.localTriv i).target := ⟨hb, trivial⟩
    refine ⟨(Z.localTriv i).toOpenPartialHomeomorph.map_target h, ?_⟩
    change ((Z.localTriv i).toOpenPartialHomeomorph
      ((Z.localTriv i).toOpenPartialHomeomorph.symm (b, s))).2 = s
    rw [(Z.localTriv i).toOpenPartialHomeomorph.right_inv h]
  left_inv' := by
    intro x hx
    have he : (Z.proj x, s) = Z.localTriv i x := Prod.ext rfl (Eq.symm hx.2)
    rw [he]
    exact (Z.localTriv i).toOpenPartialHomeomorph.left_inv hx.1
  right_inv' := fun _ _ => rfl
  open_source := (Z.localTriv i).toOpenPartialHomeomorph.isOpen_inter_preimage
    ((isOpen_discrete {s}).preimage continuous_snd)
  open_target := Z.isOpen_baseSet i
  continuousOn_toFun := Z.continuous_proj.continuousOn
  continuousOn_invFun :=
    (Z.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hb => ⟨hb, trivial⟩

theorem sheet_change (i j : ι) (s : S) (b : B) (hb : b ∈ Z.baseSet i ∩ Z.baseSet j) :
    (sheet Z j (Z.coordChange i j b s)).symm b = (sheet Z i s).symm b :=
  congrArg (fun v => (⟨b, v⟩ : Z.TotalSpace))
    (Z.coordChange_comp i j (Z.indexAt b) b ⟨hb, Z.mem_baseSet_at b⟩ s)

variable {k : ℕ} [ChartedSpace (Model k) B]

def liftedChart (x : Z.TotalSpace) : OpenPartialHomeomorph Z.TotalSpace (Model k) :=
  (sheet Z (Z.indexAt x.1) x.2).trans (chartAt (Model k) x.1)

abbrev liftedCharts : ChartedSpace (Model k) Z.TotalSpace where
  atlas := Set.range (liftedChart Z)
  chartAt := liftedChart Z
  mem_chart_source x := by
    refine ⟨⟨Z.mem_baseSet_at _, ?_⟩, mem_chart_source _ _⟩
    exact Z.coordChange_self (Z.indexAt x.1) x.1 (Z.mem_baseSet_at _) x.2
  chart_mem_atlas x := ⟨x, rfl⟩

theorem lifted_smooth [IsManifold 𝓘(ℝ, Model k) ∞ B] :
    @IsManifold ℝ _ (Model k) _ _ (Model k) _ 𝓘(ℝ, Model k) ∞ Z.TotalSpace _ (liftedCharts Z) := by
  let _ := liftedCharts (k := k) Z
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  have h := (contDiffGroupoid ∞ 𝓘(ℝ, Model k)).compatible
    (chart_mem_atlas (Model k) x.1) (chart_mem_atlas (Model k) y.1)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  exact h.1.mono fun _ hv => ⟨⟨hv.1.1.1, hv.1.2.2⟩, hv.2⟩

end Helper6.RankTile

namespace Helper6.RankTile
open OMA.S_mo_8724 OMA.S_mo_8724.TopH
open scoped Manifold ContDiff

/-- A closed smooth representative, without assuming that the target is smoothable. -/
theorem smooth_carrier {n : ℕ} (M : ClosedOrientedManifold (n + 1)) :
    ∃ (D : ManifoldData (n + 1)), CompactSpace D.Carrier ∧ IsSmooth D ∧
      ∃ (g : C(D.Carrier, M.Carrier))
        (c : (integerHomology (n + 1)).obj (TopCat.of D.Carrier)),
        ((integerHomology (n + 1)).map (TopCat.ofHom g)) c ≠ 0 := by
  obtain ⟨S, hS, d, he⟩ := sheets_essential (Nat.succ_pos n) M
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  let α := Ix (n + 1)
  have hk : Module.finrank ℝ ((α → ℝ) × (Cut α → ℝ)) =
      Module.finrank ℝ (ℝ × (Cut α → ℝ)) + (n + 1) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_self, α, Ix, Fintype.card_fin]
    omega
  obtain ⟨cs, hcs⟩ := level_set hk (smooth_eq (α := α)) regular
  have hc : CompactSpace (Space α) := compact
  have ht2 : T2Space (cover d).TotalSpace := flat_t2 _
  have hcp : CompactSpace (cover d).TotalSpace := flat_compact _
  let _ := liftedCharts (k := n + 1) (cover d)
  have hsec : SecondCountableTopology (cover d).TotalSpace :=
    ChartedSpace.secondCountable_of_sigmaCompact (Model (n + 1)) _
  exact ⟨{ Carrier := (cover d).TotalSpace }, hcp, lifted_smooth (k := n + 1) _, survives d he⟩

end Helper6.RankTile

namespace OMA.S_mo_8724
open Helper6.RankTile

theorem dominated_of_survivor {n : ℕ} (hn : 2 ≤ n) (M : ClosedOrientedManifold n)
    (X : ManifoldData n) (hc : CompactSpace X.Carrier) (hX : IsSmooth X)
    (g : C(X.Carrier, M.Carrier)) (c : (integerHomology n).obj (TopCat.of X.Carrier))
    (he : ((integerHomology n).map (TopCat.ofHom g)) c ≠ 0) :
    ∃ (D : ClosedOrientedManifold n) (_ : IsSmooth D.toManifoldData)
      (f : C(D.Carrier, M.Carrier)), 0 < degree D M f := by
  have : LocallyConnectedSpace X.Carrier :=
    ChartedSpace.locallyConnectedSpace (Model n) X.Carrier
  obtain ⟨x, c', hc'⟩ := TopH.exists_component g n c he
  let U : TopologicalSpace.Opens X.Carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let D := X.restrict U
  have hD : IsSmooth D := restrict_smooth X U hX
  have hcp : CompactSpace D.Carrier :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hco : ConnectedSpace D.Carrier := Subtype.connectedSpace isConnected_connectedComponent
  let f : C(D.Carrier, M.Carrier) := g.comp (TopH.inc (connectedComponent x))
  obtain ⟨φ, hφ⟩ := topHomologyEmbeds n hn D hcp hco
  have hne : c' ≠ 0 := fun hz => hc' (by rw [hz, map_zero])
  obtain ⟨e⟩ := equiv_int_of_embeds φ hφ hne
  let D' : ClosedOrientedManifold n := {D with compact := hcp, connected := hco, orientation := e}
  have hd : degree D' M f ≠ 0 := by
    intro h
    have hb : ((integerHomology n).map (TopCat.ofHom f)) (D'.orientation.symm 1) = 0 :=
      M.orientation.injective (h.trans (map_zero _).symm)
    have h1 : c' = D'.orientation c' • D'.orientation.symm 1 := by
      apply D'.orientation.injective
      rw [map_zsmul, LinearEquiv.apply_symm_apply]; simp
    apply hc'
    change ((integerHomology n).map (TopCat.ofHom f)) c' = 0
    rw [h1, map_zsmul, hb]
    apply M.orientation.injective
    rw [map_zsmul, map_zero, smul_eq_mul, mul_zero]
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨D'.neg, hD, f, by rw [degree_neg]; exact neg_pos.mpr h⟩
  · exact ⟨D', hD, f, h⟩

theorem smooth_dominates {n : ℕ} (hn : 2 ≤ n) (M : ClosedOrientedManifold n) :
    ∃ (D : ClosedOrientedManifold n) (_ : IsSmooth D.toManifoldData)
      (f : C(D.Carrier, M.Carrier)), 0 < degree D M f := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨X, hc, hX, g, c, he⟩ := smooth_carrier M
    exact dominated_of_survivor hn M X hc hX g c he

/-- The full boundary case, with a topological target. -/
theorem all_surfaces (M : ClosedOrientedManifold 2) : Dominated M := by
  obtain ⟨D, hD, f, hf⟩ := smooth_dominates (le_refl 2) M
  have := D.connected
  obtain ⟨hy, hp⟩ := point_fibration D.toManifoldData
  exact ⟨D, pointData, hD, hy, hp, f, hf⟩

end OMA.S_mo_8724

namespace OMA.S_mo_8724.TopH

open Topology

variable {n : ℕ} {I : Type} (ν : Fin (n + 1) → Equiv.Perm I)

/-- Identify sheets along the paired facets, keeping the simplex coordinates. -/
def FacetRel (x y : Σ _ : I, Dl n) : Prop :=
  ∃ (a : Fin (n + 1)) (i : I) (p : Dl n),
    p.1 a = 0 ∧ x = ⟨i, p⟩ ∧ y = ⟨ν a i, p⟩

abbrev Gluing := Quot (FacetRel ν)

namespace Gluing

def incl (i : I) : C(Dl n, Gluing ν) :=
  ⟨fun p => Quot.mk (FacetRel ν) ⟨i, p⟩,
    continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : I => Dl n) (i := i))⟩

theorem incl_eq (a : Fin (n + 1)) (i : I) (p : Dl n) (hp : p.1 a = 0) :
    incl ν i p = incl ν (ν a i) p := by
  change Quot.mk (FacetRel ν) ⟨i, p⟩ = Quot.mk (FacetRel ν) ⟨ν a i, p⟩
  exact Quot.sound ⟨a, i, p, hp, rfl, rfl⟩

theorem exists_incl (x : Gluing ν) : ∃ (i : I) (p : Dl n), incl ν i p = x := by
  obtain ⟨⟨i, p⟩, rfl⟩ := Quot.exists_rep x
  exact ⟨i, p, rfl⟩

variable {Z : Type} [TopologicalSpace Z]

def desc (σ : I → C(Dl n, Z))
    (hσ : ∀ a i (p : Dl n), p.1 a = 0 → σ i p = σ (ν a i) p) : C(Gluing ν, Z) := by
  let f : (Σ _ : I, Dl n) → Z := fun x => σ x.1 x.2
  have hf : ∀ x y, FacetRel ν x y → f x = f y := by
    rintro _ _ ⟨a, i, p, hp, rfl, rfl⟩
    exact hσ a i p hp
  exact ⟨Quot.lift f hf, continuous_quot_lift hf (continuous_sigma fun i => (σ i).continuous)⟩

def coord : C(Gluing ν, Dl n) :=
  desc ν (fun _ => ContinuousMap.id _) (fun _ _ _ _ => rfl)

theorem coord_incl (i : I) (p : Dl n) : coord ν (incl ν i p) = p := rfl

instance : T1Space (Gluing ν) where
  t1 x := by
    have hq : IsQuotientMap (Quot.mk (FacetRel ν)) := isQuotientMap_quot_mk
    apply hq.isCoinducing.isClosed_preimage.mp
    apply isClosed_sigma_iff.mpr
    intro i
    change IsClosed ((incl ν i) ⁻¹' {x})
    have hs : (incl ν i) ⁻¹' {x} ⊆ {coord ν x} := by
      intro p hp
      exact congrArg (coord ν) (show incl ν i p = x from hp)
    exact ((Set.finite_singleton _).subset hs).isClosed

theorem interior_injective (p : Dl n) (hp : ∀ a, 0 < p.1 a) :
    Function.Injective (fun i => incl ν i p) := by
  classical
  intro i j h
  let f : (Σ _ : I, Dl n) → I := fun x => if x.2 = p then x.1 else i
  have hf : ∀ x y, FacetRel ν x y → f x = f y := by
    rintro _ _ ⟨a, k, q, hq, rfl, rfl⟩
    have hne : q ≠ p := by
      rintro rfl
      exact (hp a).ne' hq
    simp [f, hne]
  have e := congrArg (Quot.lift f hf) h
  change f ⟨i, p⟩ = f ⟨j, p⟩ at e
  simpa [f] using e

noncomputable def center (i : I) : Gluing ν := incl ν i stdSimplex.barycenter

theorem bary_pos (a : Fin (n + 1)) : 0 < (stdSimplex.barycenter : Dl n).1 a := by
  rw [stdSimplex.barycenter_apply, Fintype.card_fin]
  positivity

theorem center_injective : Function.Injective (center ν) :=
  interior_injective ν _ bary_pos

theorem incl_eq_center_iff (i j : I) (p : Dl n) :
    incl ν i p = center ν j ↔ i = j ∧ p = stdSimplex.barycenter := by
  constructor
  · intro h
    have hp : p = stdSimplex.barycenter := congrArg (coord ν) h
    subst p
    exact ⟨center_injective ν h, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end Gluing
end OMA.S_mo_8724.TopH

namespace OMA.S_mo_8724.TopH.Gluing

open CategoryTheory

variable {X : Type} [TopologicalSpace X]

theorem br_finite [T1Space X] (h : SmallSimplices) {S : Set X} (hs : S.Finite)
    {j : ℕ} {z : Cn X j} (hz : ∀ x ∈ S, z ∈ Br X {x} j) : z ∈ Br X S j := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact Br_empty z
  | @insert x S hx hs ih =>
    rw [Set.insert_eq] at hz ⊢
    refine mv h isClosed_singleton hs.isClosed ?_ (hz x (Or.inl rfl))
      (ih fun y hy => hz y (Or.inr hy))
    rw [Set.singleton_inter_of_notMem hx]
    exact fun c _ => Br_empty c

/-- Every cycle in the indicated degree bounds inside the same set. -/
def Fills (S : Set X) (j : ℕ) : Prop :=
  ∀ z ∈ Ch S j, bdp X j z = 0 → ∃ w ∈ Ch S (j + 1), z = bd X j w

theorem fills_empty (j : ℕ) : Fills (∅ : Set X) j := by
  intro z hz _
  exact ⟨0, Submodule.zero_mem _, by rw [Ch_empty hz, map_zero]⟩

theorem fills_finite [T1Space X] {S : Set X} (hs : S.Finite) {j : ℕ} (hj : 0 < j) :
    Fills S j := by
  have : Finite S := hs.to_subtype
  intro z hz hd
  obtain ⟨y, rfl⟩ := hz
  have hy : bdp S j y = 0 := by
    apply push_inj (inc S) (inj_inc _)
    rw [push_bdp, hd, map_zero]
  obtain ⟨ρ, -, -, h2, h3⟩ := exists_rel S j
  have h1 : Limits.IsZero ((integerHomology j).obj (TopCat.of S)) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) j (ModuleCat.of ℤ ℤ) (TopCat.of S) hj.ne'
  have := ModuleCat.subsingleton_of_isZero h1
  obtain ⟨u, hu⟩ := h2 y hy
  obtain ⟨w, hw⟩ := (h3 y u hu).1 (Subsingleton.elim _ _)
  exact ⟨push (inc S) _ w, ⟨w, rfl⟩, by rw [← push_bd, hw]⟩

theorem fills_of_homotopy [T1Space X] {S : Set X} (H : C(unitInterval × S, X))
    (h0 : ∀ x, H (0, x) = x.1) (hS : ∀ t x, H (t, x) ∈ S)
    (h1 : (Set.range fun x => H (1, x)).Finite) {j : ℕ} (hj : 0 < j) :
    Fills S j := by
  intro z hz hd
  obtain ⟨y, rfl⟩ := hz
  have hy : bdp S j y = 0 := by
    apply push_inj (inc S) (inj_inc _)
    rw [push_bdp, hd, map_zero]
  let g : C(S, X) := ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨u, hu, eu⟩ := htpy_on H (inc S) g h0 (fun _ => rfl)
    (S := Set.univ) (T := S) (fun t x _ => hS t x) (Ch_univ _ y) hy
  have hg : push g j y ∈ Ch (Set.range g) j :=
    push_mem g (S := Set.univ) (T := Set.range g) (fun x _ => ⟨x, rfl⟩) (Ch_univ _ y)
  have hdg : bdp X j (push g j y) = 0 := by rw [← push_bdp, hy, map_zero]
  obtain ⟨v, hv, ev⟩ := fills_finite (S := Set.range g) h1 hj _ hg hdg
  have hs : Set.range g ⊆ S := by
    rintro _ ⟨x, rfl⟩
    exact hS 1 x
  exact ⟨v + u, Submodule.add_mem _ (Ch_mono hs hv) hu, by rw [eu, ev, map_add]⟩

/-- The vanishing portion of Mayer–Vietoris for open sets. -/
theorem fills_union (h : SmallSimplices) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {j : ℕ} (hu : Fills U (j + 1)) (hv : Fills V (j + 1)) (hi : Fills (U ∩ V) j) :
    Fills (U ∪ V) (j + 1) := by
  intro z hz hd
  obtain ⟨a, ha, b, hb, w, hw, e⟩ := small1 h hU hV hz hd
  have ed : bd X j a + bd X j b = 0 := by
    rw [e, map_add, bdp_bd, add_zero, map_add] at hd
    exact hd
  have he : bd X j a = -bd X j b := eq_neg_of_add_eq_zero_left ed
  have ham : bd X j a ∈ Ch (U ∩ V) j :=
    Ch_inter (bd_mem ha) (by rw [he]; exact Submodule.neg_mem _ (bd_mem hb))
  obtain ⟨v, hv', ev⟩ := hi _ ham (bdp_bd _ _)
  have ha' : a - v ∈ Ch U (j + 1) := Submodule.sub_mem _ ha (Ch_mono Set.inter_subset_left hv')
  have hb' : b + v ∈ Ch V (j + 1) := Submodule.add_mem _ hb (Ch_mono Set.inter_subset_right hv')
  obtain ⟨r, hr, er⟩ := hu _ ha' (by rw [bdp_succ, map_sub, ← ev, sub_self])
  obtain ⟨s, hs, es⟩ := hv _ hb' (by rw [bdp_succ, map_add, ← ev, he, add_neg_cancel])
  refine ⟨r + s + w, Submodule.add_mem _ (Submodule.add_mem _
    (Ch_mono Set.subset_union_left hr) (Ch_mono Set.subset_union_right hs)) hw, ?_⟩
  rw [e, map_add, map_add, ← er, ← es]
  abel

/-- A cover by at most j + 1 sets with acyclic intersections in positive degrees
has zero homology in degree j if no point belongs to j + 1 of its members. -/
theorem fills_cover (h : SmallSimplices) {ι : Type} (s : Finset ι) :
    ∀ U : ι → Set X, (∀ i, IsOpen (U i)) →
    (∀ t : Finset ι, t.Nonempty → ∀ k, 0 < k → Fills (⋂ i ∈ t, U i) k) →
    ∀ j, s.card ≤ j + 1 → (s.card = j + 1 → (⋂ i ∈ s, U i) = ∅) →
    Fills (⋃ i ∈ s, U i) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro U _ _ j _ _
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact fills_empty _
  | insert a s ha ih =>
    intro U ho hf j hc hl
    rw [Finset.card_insert_of_notMem ha] at hc hl
    cases j with
    | zero =>
      have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst s
      have he := hl (by simp)
      rw [Finset.insert_empty, Finset.set_biInter_singleton] at he
      rw [Finset.insert_empty, Finset.set_biUnion_singleton, he]
      exact fills_empty _
    | succ j =>
      rw [Finset.set_biUnion_insert]
      have hu := hf {a} (Finset.singleton_nonempty _) (j + 1) (Nat.succ_pos _)
      rw [Finset.set_biInter_singleton] at hu
      have hv := ih U ho hf (j + 1) (by omega) (by intro; omega)
      refine fills_union h (ho a) (isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i) hu hv ?_
      rw [Set.inter_iUnion₂]
      have eq : ∀ t : Finset ι, t.Nonempty →
          (⋂ i ∈ t, U a ∩ U i) = ⋂ i ∈ insert a t, U i := by
        rintro t ⟨v, hv'⟩
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
        constructor
        · intro hx i hi
          rcases hi with rfl | hi
          · exact (hx v hv').1
          · exact (hx i hi).2
        · intro hx i hi
          exact ⟨hx a (Or.inl rfl), hx i (Or.inr hi)⟩
      refine ih (fun i => U a ∩ U i) (fun i => (ho a).inter (ho i)) ?_ j (by omega) ?_
      · intro t ht k hk
        rw [eq t ht]
        exact hf _ (Finset.insert_nonempty _ _) k hk
      · intro he
        rw [eq s (Finset.card_pos.mp (by omega))]
        exact hl (by omega)

end OMA.S_mo_8724.TopH.Gluing

namespace OMA.S_mo_8724.TopH.Gluing

open Topology

variable {n : ℕ} {I : Type} (ν : Fin (n + 1) → Equiv.Perm I)

noncomputable def blend (q : Dl n) : C(Dl n × unitInterval, Dl n) where
  toFun x := ⟨(1 - (x.2 : ℝ)) • x.1.1 + (x.2 : ℝ) • q.1,
    (convex_stdSimplex ℝ (Fin (n + 1))) x.1.2 q.2
      (sub_nonneg.mpr x.2.2.2) x.2.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

theorem blend_zero (p q : Dl n) : blend q (p, 0) = p := by
  apply Subtype.ext
  change (1 - ((0 : unitInterval) : ℝ)) • p.1 + ((0 : unitInterval) : ℝ) • q.1 = p.1
  simp

theorem blend_one (p q : Dl n) : blend q (p, 1) = q := by
  apply Subtype.ext
  change (1 - ((1 : unitInterval) : ℝ)) • p.1 + ((1 : unitInterval) : ℝ) • q.1 = q.1
  simp

theorem blend_gt {p q : Dl n} {a : Fin (n + 1)} {r : ℝ} (t : unitInterval)
    (hp : r < p.1 a) (hq : r < q.1 a) : r < (blend q (p, t)).1 a :=
  (convex_Ioi (𝕜 := ℝ) r) (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr hq)
    (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

/-- Descend the straight paths on an open subset of the quotient. Facets that
meet this subset must contain the common target in simplex coordinates. -/
theorem deform {S : Set (Gluing ν)} (hS : IsOpen S) (q : Dl n)
    (hq : ∀ a i p, incl ν i p ∈ S → p.1 a = 0 → q.1 a = 0) :
    ∃ H : C(unitInterval × S, Gluing ν),
      ∀ t i p (hp : incl ν i p ∈ S),
        H (t, ⟨incl ν i p, hp⟩) = incl ν i (blend q (p, t)) := by
  classical
  let F : (Σ _ : I, Dl n) → C(unitInterval, Gluing ν) :=
    fun x => ((incl ν x.1).comp (blend q)).curry x.2
  have hF : Continuous F :=
    continuous_sigma fun i => ((incl ν i).comp (blend q)).curry.continuous
  let G : (Σ _ : I, Dl n) → C(unitInterval, Gluing ν) := fun x =>
    if Quot.mk (FacetRel ν) x ∈ S then F x
    else ContinuousMap.const _ (Quot.mk (FacetRel ν) x)
  have hG : ∀ x y, FacetRel ν x y → G x = G y := by
    rintro _ _ ⟨a, i, p, hp, rfl, rfl⟩
    have he := incl_eq ν a i p hp
    change (if incl ν i p ∈ S then F ⟨i, p⟩ else ContinuousMap.const _ (incl ν i p)) =
      (if incl ν (ν a i) p ∈ S then F ⟨ν a i, p⟩ else ContinuousMap.const _ (incl ν (ν a i) p))
    rw [← he]
    by_cases hs : incl ν i p ∈ S
    · rw [if_pos hs, if_pos hs]
      apply ContinuousMap.ext
      intro t
      change incl ν i (blend q (p, t)) = incl ν (ν a i) (blend q (p, t))
      apply incl_eq ν a
      change (1 - (t : ℝ)) * p.1 a + (t : ℝ) * q.1 a = 0
      rw [hp, hq a i p hs hp, mul_zero, mul_zero, add_zero]
    · rw [if_neg hs, if_neg hs]
  let D : Gluing ν → C(unitInterval, Gluing ν) := Quot.lift G hG
  have hD : ContinuousOn D S := by
    have hr : IsQuotientMap (Quot.mk (FacetRel ν)) := isQuotientMap_quot_mk
    rw [hr.continuousOn_isOpen_iff hS]
    apply hF.continuousOn.congr
    intro x hx
    change G x = F x
    exact if_pos hx
  have hc : Continuous (fun x : S => D x.1) := hD.domRestrict
  refine ⟨⟨fun x => D x.2.1 x.1, (hc.comp continuous_snd).eval continuous_fst⟩, ?_⟩
  intro t i p hp
  exact congrArg (fun g : C(unitInterval, Gluing ν) => g t)
    (show G ⟨i, p⟩ = F ⟨i, p⟩ from if_pos hp)

end OMA.S_mo_8724.TopH.Gluing

namespace OMA.S_mo_8724.TopH.Gluing

variable {n : ℕ} {I : Type} (ν : Fin (n + 1) → Equiv.Perm I)

/-- The regions cut out by the coordinates above their mean cover precisely
the complement of the top-dimensional barycentres. -/
def above (a : Fin (n + 1)) : Set (Gluing ν) :=
  {x | (stdSimplex.barycenter : Dl n).1 a < (coord ν x).1 a}

theorem isOpen_above (a : Fin (n + 1)) : IsOpen (above ν a) :=
  isOpen_lt continuous_const
    ((continuous_apply a).comp (continuous_subtype_val.comp (coord ν).continuous))

theorem cover : (Set.range (center ν))ᶜ = ⋃ a, above ν a := by
  ext x
  rw [Set.mem_compl_iff, Set.mem_iUnion]
  constructor
  · intro hx
    by_contra hn
    let p := coord ν x
    let b : Dl n := stdSimplex.barycenter
    have hle : ∀ a ∈ Finset.univ, p.1 a ≤ b.1 a :=
      fun a _ => le_of_not_gt fun h => hn ⟨a, h⟩
    have he : p = b := Subtype.ext (funext fun a =>
      (Finset.sum_eq_sum_iff_of_le hle).mp (p.2.2.trans b.2.2.symm) a (Finset.mem_univ a))
    obtain ⟨i, t, ht⟩ := exists_incl ν x
    have et : t = b := (congrArg (coord ν) ht).trans he
    exact hx ⟨i, (congrArg (incl ν i) et.symm).trans ht⟩
  · rintro ⟨a, ha⟩ ⟨i, rfl⟩
    exact (lt_irrefl ((stdSimplex.barycenter : Dl n).1 a)) ha

theorem inter_empty : (⋂ a ∈ (Finset.univ : Finset (Fin (n + 1))), above ν a) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  let b : Dl n := stdSimplex.barycenter
  let p := coord ν x
  have hlt : (∑ a, b.1 a) < ∑ a, p.1 a :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a ha => Set.mem_iInter₂.mp hx a ha
  rw [b.2.2, p.2.2] at hlt
  exact (lt_irrefl _) hlt

theorem face_center (s : Finset (Fin (n + 1))) (hs : s.Nonempty) (hne : s ≠ Finset.univ) :
    ∃ q : Dl n, (∀ a ∈ s, (stdSimplex.barycenter : Dl n).1 a < q.1 a) ∧
      ∀ a ∉ s, q.1 a = 0 := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hl : (s.card : ℝ) < (Fintype.card (Fin (n + 1)) : ℝ) := by
    exact_mod_cast (Finset.card_lt_iff_ne_univ s).mpr hne
  let u : Fin (n + 1) → ℝ := fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0
  have hsum : (∑ a, u a) = 1 := by
    dsimp only [u]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']
  have hu : ∀ a, 0 ≤ u a := by
    intro a
    dsimp only [u]
    split
    · exact (inv_pos.mpr hp).le
    · exact le_rfl
  refine ⟨⟨u, hu, hsum⟩, ?_, ?_⟩
  · intro a ha
    change (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ < u a
    rw [show u a = (s.card : ℝ)⁻¹ from if_pos ha]
    exact (inv_lt_inv₀ (hp.trans hl) hp).mpr hl
  · intro a ha
    exact if_neg ha

theorem fills_above [Fintype I] (s : Finset (Fin (n + 1))) (hs : s.Nonempty)
    (j : ℕ) (hj : 0 < j) : Fills (⋂ a ∈ s, above ν a) j := by
  by_cases he : s = Finset.univ
  · rw [he, inter_empty]
    exact fills_empty _
  obtain ⟨q, hq, hzero⟩ := face_center s hs he
  let S : Set (Gluing ν) := ⋂ a ∈ s, above ν a
  have hS : IsOpen S := isOpen_biInter_finset fun a _ => isOpen_above ν a
  have hm : ∀ a i p, incl ν i p ∈ S → p.1 a = 0 → q.1 a = 0 := by
    intro a i p hp hp0
    apply hzero
    intro ha
    have h : (stdSimplex.barycenter : Dl n).1 a < p.1 a := Set.mem_iInter₂.mp hp a ha
    exact ((bary_pos a).trans h).ne' hp0
  obtain ⟨H, hH⟩ := deform ν hS q hm
  have lift : ∀ x : S, ∃ (i : I) (p : Dl n) (hp : incl ν i p ∈ S),
      x = ⟨incl ν i p, hp⟩ := by
    rintro ⟨x, hx⟩
    obtain ⟨i, p, rfl⟩ := exists_incl ν x
    exact ⟨i, p, hx, rfl⟩
  refine fills_of_homotopy H ?_ ?_ ?_ hj
  · intro x
    obtain ⟨i, p, hp, rfl⟩ := lift x
    exact (hH 0 i p hp).trans (congrArg (incl ν i) (blend_zero p q))
  · intro t x
    obtain ⟨i, p, hp, rfl⟩ := lift x
    rw [hH t i p hp]
    refine Set.mem_iInter₂.mpr fun a ha => ?_
    exact blend_gt (p := p) (q := q) (a := a) t (Set.mem_iInter₂.mp hp a ha) (hq a ha)
  · refine (Set.finite_range (fun i => incl ν i q)).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, p, hp, rfl⟩ := lift x
    exact ⟨i, ((hH 1 i p hp).trans (congrArg (incl ν i) (blend_one p q))).symm⟩

/-- Top cycles on a finite facet gluing are detected at the barycentres. -/
theorem detect [Fintype I] {z : Cn (Gluing ν) n} (hz : bdp (Gluing ν) n z = 0)
    (hloc : ∀ i, z ∈ Br (Gluing ν) {center ν i} n) :
    ∃ w, z = bd (Gluing ν) n w := by
  have hcent : z ∈ Br (Gluing ν) (Set.range (center ν)) n :=
    br_finite smallSimplices (Set.finite_range (center ν)) (z := z)
      (by rintro _ ⟨i, rfl⟩; exact hloc i)
  obtain ⟨w, a, ha, e⟩ := mem_Br.mp hcent
  have hda : bdp (Gluing ν) n a = 0 := by
    rw [e, map_add, bdp_bd, zero_add] at hz
    exact hz
  have hvan : Fills (⋃ i, above ν i) n := by
    simpa using fills_cover smallSimplices (Finset.univ : Finset (Fin (n + 1)))
      (above ν) (isOpen_above ν) (fills_above ν) n (by simp) (fun _ => inter_empty ν)
  rw [cover ν] at ha
  obtain ⟨u, -, eu⟩ := hvan a ha hda
  exact ⟨w + u, by rw [map_add, ← eu, e]⟩

end OMA.S_mo_8724.TopH.Gluing

namespace Helper6.Polygon

open scoped Manifold ContDiff Topology
open OMA.S_mo_8724 Bundle

noncomputable section

abbrev Plane := ℝ × ℝ

variable {C S : Type}

/-- Closed tile in the plane. -/
def region (l : C → Plane → ℝ) : Set Plane := {x | ∀ c, 0 ≤ l c x}

/-- The signed square roots attach all copies of the tile without boundary. -/
def eqs (l : C → Plane → ℝ) (p : Plane × (C → ℝ)) : C → ℝ := fun c => p.2 c ^ 2 - l c p.1

abbrev Double (l : C → Plane → ℝ) := {p // eqs l p = 0}

/-- Independence of the active differentials in the equivalent interpolation form. -/
structure Regular (l : C → Plane → ℝ) : Prop where
  smooth : ∀ c, ContDiff ℝ ∞ (l c)
  compact : IsCompact (region l)
  independent : ∀ x ∈ region l, ∀ b : C → ℝ, ∃ v : Plane, ∀ c,
    l c x = 0 → fderiv ℝ (l c) x v = b c

structure Laws (l : C → Plane → ℝ) (t : C → S → S) : Prop where
  inv : ∀ c, Function.Involutive (t c)
  comm : ∀ x ∈ region l, ∀ c d, l c x = 0 → l d x = 0 → Function.Commute (t c) (t d)

variable {l : C → Plane → ℝ} {t : C → S → S}

theorem square (p : Double l) (c : C) : p.1.2 c ^ 2 = l c p.1.1 :=
  sub_eq_zero.mp (congrFun p.2 c)

theorem in_region (p : Double l) : p.1.1 ∈ region l := fun c => by
  rw [← square p c]
  exact sq_nonneg _

def tile (i : C → Bool) (x : region l) : Double l :=
  ⟨(x.1, fun c => side (i c) (Real.sqrt (l c x.1))), by
    funext c
    change side (i c) (Real.sqrt (l c x.1)) ^ 2 - l c x.1 = 0
    cases i c <;> simp [side, Real.sq_sqrt (x.2 c)]⟩

theorem continuous_tile (i : C → Bool)
    (hl : ∀ c, Continuous (l c)) : Continuous (tile (l := l) i) := by
  refine Continuous.subtype_mk (continuous_subtype_val.prodMk (continuous_pi fun c => ?_)) _
  change Continuous (fun x : region l => side (i c) (Real.sqrt (l c x.1)))
  cases i c
  · exact ((hl c).comp continuous_subtype_val).sqrt.neg
  · exact ((hl c).comp continuous_subtype_val).sqrt

theorem along {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : E → W}
    (hG : ContDiff ℝ ∞ G) (p v : E) :
    HasDerivAt (fun u : ℝ => G (p + u • v)) (fderiv ℝ G p v) 0 := by
  have h := (hG.differentiable (by simp) (p + (0 : ℝ) • v)).hasFDerivAt
  have h' : HasDerivAt (fun u : ℝ => p + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 := h.comp_hasDerivAt (0 : ℝ) h'
  simp only [zero_smul, add_zero] at h2
  exact h2

section Construction

variable [Fintype C]

theorem Regular.eqs_smooth (D : Regular l) : ContDiff ℝ ∞ (eqs l) := by
  refine contDiff_pi.mpr fun c => ?_
  unfold eqs
  exact ContDiff.sub (by fun_prop) ((D.smooth c).comp contDiff_fst)

theorem Regular.eqs_deriv (D : Regular l) (p v : Plane × (C → ℝ)) :
    fderiv ℝ (eqs l) p v = fun c => 2 * p.2 c * v.2 c - fderiv ℝ (l c) p.1 v.1 := by
  refine (along D.eqs_smooth p v).unique (hasDerivAt_pi.mpr fun c => ?_)
  have h : HasDerivAt (fun u : ℝ => p.2 c + u * v.2 c) (v.2 c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2 c)).const_add (p.2 c)
  have h2 : HasDerivAt (fun u : ℝ => (p.2 c + u * v.2 c) ^ 2) (2 * p.2 c * v.2 c) 0 :=
    (h.pow 2).congr_deriv (by simp)
  exact h2.sub (along (D.smooth c) p.1 v.1)

theorem Regular.eqs_regular (D : Regular l) (p : Plane × (C → ℝ)) (hp : eqs l p = 0) :
    Function.Surjective (fderiv ℝ (eqs l) p) := by
  intro b
  obtain ⟨v, hv⟩ := D.independent p.1 (in_region ⟨p, hp⟩) (fun c => -b c)
  refine ⟨(v, fun c => (b c + fderiv ℝ (l c) p.1 v) / (2 * p.2 c)), ?_⟩
  rw [D.eqs_deriv]
  funext c
  change 2 * p.2 c * ((b c + fderiv ℝ (l c) p.1 v) / (2 * p.2 c)) -
    fderiv ℝ (l c) p.1 v = b c
  by_cases hc : p.2 c = 0
  · have h : l c p.1 = 0 := by
      have h1 : p.2 c ^ 2 = l c p.1 := square ⟨p, hp⟩ c
      rw [← h1, hc]
      norm_num
    simp [hc, hv c h]
  · field_simp
    ring

theorem Regular.double_compact (D : Regular l) : CompactSpace (Double l) := by
  have hcl : IsClosed {p | eqs l p = 0} := isClosed_singleton.preimage D.eqs_smooth.continuous
  have h : ∀ c, ∃ m : ℝ, ∀ x ∈ region l, l c x ≤ m := fun c => by
    obtain ⟨m, hm⟩ := D.compact.bddAbove_image (D.smooth c).continuous.continuousOn
    exact ⟨m, fun x hx => hm (Set.mem_image_of_mem _ hx)⟩
  choose m hm using h
  refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hcl
    ((D.compact.isBounded.prod
      (Metric.isBounded_Icc (fun c => -(1 + m c)) (fun c => 1 + m c))).subset ?_))
  intro p hp
  have hx : p.1 ∈ region l := in_region ⟨p, hp⟩
  have h2 : ∀ c, p.2 c ^ 2 ≤ m c := fun c =>
    (square ⟨p, hp⟩ c).trans_le (hm c _ hx)
  refine ⟨hx, fun c => ?_, fun c => ?_⟩
  · change -(1 + m c) ≤ p.2 c
    nlinarith [h2 c, sq_nonneg (p.2 c + 1)]
  · change p.2 c ≤ 1 + m c
    nlinarith [h2 c, sq_nonneg (p.2 c - 1)]

theorem Regular.dimension (C : Type) [Fintype C] :
    Module.finrank ℝ (Plane × (C → ℝ)) = Module.finrank ℝ (C → ℝ) + 2 := by
  simp only [Plane, Module.finrank_prod, Module.finrank_self]
  omega

/-- The collar width is independent of the sheet action. -/
theorem Regular.collar (D : Regular l) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : Double l, ∀ c d, |p.1.2 c| < η → |p.1.2 d| < η →
      ∃ x ∈ region l, l c x = 0 ∧ l d x = 0 := by
  have := D.double_compact
  have e : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ c d : C, ∀ p : Double l, |p.1.2 c| < η → |p.1.2 d| < η →
      ∃ x ∈ region l, l c x = 0 ∧ l d x = 0 := by
    refine Filter.eventually_all.mpr fun c => Filter.eventually_all.mpr fun d => ?_
    by_cases h : ∃ x ∈ region l, l c x = 0 ∧ l d x = 0
    · exact Filter.Eventually.of_forall fun _ _ _ _ => h
    have hpos : ∀ p ∈ (Set.univ : Set (Double l)), 0 < max |p.1.2 c| |p.1.2 d| := by
      intro p _
      by_contra! hn
      obtain ⟨hc, hd⟩ := max_le_iff.mp hn
      apply h
      refine ⟨p.1.1, in_region p, ?_, ?_⟩
      · rw [← square p c, abs_nonpos_iff.mp hc]
        norm_num
      · rw [← square p d, abs_nonpos_iff.mp hd]
        norm_num
    obtain ⟨r, hr, hmin⟩ := isCompact_univ.exists_forall_le' (by fun_prop) hpos
    filter_upwards [Ioo_mem_nhdsGT hr] with η hη p hc hd
    exact ((hmin p trivial).not_gt ((max_lt hc hd).trans hη.2)).elim
  obtain ⟨η, hη, he⟩ := ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and e).exists
  exact ⟨η, hη, fun p c d => he c d p⟩

variable [TopologicalSpace S] [DiscreteTopology S]

def Laws.action (T : Laws l t) (c : C) : S ≃ₜ S where
  toFun := t c
  invFun := t c
  left_inv := T.inv c
  right_inv := T.inv c
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- In a signed chamber the fibre coordinate lies in S. Changing the sign of c
acts by t c. Only walls sharing a point of the tile need commute. -/
def Regular.core (D : Regular l) (T : Laws l t) :
    FiberBundleCore (C → Bool) (Double l) S :=
  wallCore (fun c p => p.1.2 c) (fun c => by fun_prop) D.collar.choose_spec.1 T.action
    (fun c => Homeomorph.ext (T.inv c)) fun p c d hc hd => by
      obtain ⟨x, hx, hc', hd'⟩ := D.collar.choose_spec.2 p c d hc hd
      exact Homeomorph.ext (T.comm x hx c d hc' hd')

theorem Regular.covering (D : Regular l) (T : Laws l t) : IsCoveringMap (D.core T).proj :=
  FiberBundle.isCoveringMap (F := S) (E := (D.core T).Fiber)

theorem Regular.tile_mem (D : Regular l) (T : Laws l t) (i : C → Bool) (x : region l) :
    tile i x ∈ (D.core T).baseSet i := by
  intro c
  change -D.collar.choose < side (i c) (side (i c) (Real.sqrt (l c x.1)))
  have h := D.collar.choose_spec.1
  have hr := Real.sqrt_nonneg (l c x.1)
  cases i c <;> simp only [side, Bool.false_eq_true, if_false, if_true, neg_neg] <;>
    exact lt_of_lt_of_le (neg_lt_zero.mpr h) hr

/-- Choose the straightening maps explicitly so the resulting smooth structure
can be tested in ambient coordinates. -/
theorem Regular.straight (D : Regular l) (p : Double l) :
    ∃ Φ : OpenPartialHomeomorph (Plane × (C → ℝ)) ((C → ℝ) × Model 2), p.1 ∈ Φ.source ∧
      (∀ u, (Φ u).1 = eqs l u) ∧ ContDiff ℝ ∞ Φ ∧ ∀ y ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm y :=
  exists_straight (Regular.dimension C) D.eqs_smooth p.1 (D.eqs_regular p.1 p.2)

def Regular.coordinate (D : Regular l) (p : Double l) :=
  levelChart p (D.straight p).choose (D.straight p).choose_spec.2.1

abbrev Regular.levelAtlas (D : Regular l) : ChartedSpace (Model 2) (Double l) where
  atlas := Set.range D.coordinate
  chartAt := D.coordinate
  mem_chart_source p := (D.straight p).choose_spec.1
  chart_mem_atlas p := ⟨p, rfl⟩

theorem Regular.unpack_smooth (D : Regular l) (p : Double l) (v : Model 2)
    (hv : v ∈ (D.coordinate p).target) :
    ContDiffAt ℝ ∞ (fun u => ((D.coordinate p).symm u).1) v := by
  have h : ContDiffAt ℝ ∞ (fun u => (D.straight p).choose.symm (0, u)) v :=
    ContDiffAt.comp v ((D.straight p).choose_spec.2.2.2 (0, v) hv)
      (contDiff_const.prodMk contDiff_id).contDiffAt
  refine h.congr_of_eventuallyEq (Filter.eventually_of_mem
    ((D.coordinate p).open_target.mem_nhds hv) fun u hu => ?_)
  exact levelChart_symm p _ (D.straight p).choose_spec.2.1 hu

theorem Regular.levelAtlas_smooth (D : Regular l) :
    letI := D.levelAtlas
    IsManifold 𝓘(ℝ, Model 2) ∞ (Double l) := by
  let _ := D.levelAtlas
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ v hv
  have h := (D.straight q).choose_spec.2.2.1.contDiffAt.comp v (D.unpack_smooth p v hv.1.1)
  exact (contDiff_snd.contDiffAt.comp v h).contDiffWithinAt
theorem Regular.val_smooth (D : Regular l) :
    letI := D.levelAtlas
    ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Plane × (C → ℝ)) ∞
      (Subtype.val : Double l → Plane × (C → ℝ)) := by
  let _ := D.levelAtlas
  intro p
  rw [contMDiffAt_iff_source]
  have h := D.unpack_smooth p _ ((D.coordinate p).map_source (D.straight p).choose_spec.1)
  exact h.contMDiffAt.contMDiffWithinAt

section Cover

variable {ι B : Type} [TopologicalSpace B] (Z : FiberBundleCore ι B S)

/-- Each sheet of a bundle chart projects homeomorphically to its base. -/
def sheet (i : ι) (s : S) : OpenPartialHomeomorph Z.TotalSpace B where
  toFun := Z.proj
  invFun b := (Z.localTriv i).toOpenPartialHomeomorph.symm (b, s)
  source := (Z.localTriv i).source ∩ (Z.localTriv i) ⁻¹' (Prod.snd ⁻¹' {s})
  target := Z.baseSet i
  map_source' := fun _ hx => hx.1
  map_target' := by
    intro b hb
    have h : (b, s) ∈ (Z.localTriv i).target := ⟨hb, trivial⟩
    refine ⟨(Z.localTriv i).toOpenPartialHomeomorph.map_target h, ?_⟩
    change ((Z.localTriv i).toOpenPartialHomeomorph
      ((Z.localTriv i).toOpenPartialHomeomorph.symm (b, s))).2 = s
    rw [(Z.localTriv i).toOpenPartialHomeomorph.right_inv h]
  left_inv' := by
    intro x hx
    have he : (Z.proj x, s) = Z.localTriv i x := Prod.ext rfl (Eq.symm hx.2)
    rw [he]
    exact (Z.localTriv i).toOpenPartialHomeomorph.left_inv hx.1
  right_inv' := fun _ _ => rfl
  open_source := (Z.localTriv i).toOpenPartialHomeomorph.isOpen_inter_preimage
    ((isOpen_discrete {s}).preimage continuous_snd)
  open_target := Z.isOpen_baseSet i
  continuousOn_toFun := Z.continuous_proj.continuousOn
  continuousOn_invFun :=
    (Z.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hb => ⟨hb, trivial⟩

theorem sheet_change (i j : ι) (s : S) (b : B) (hb : b ∈ Z.baseSet i ∩ Z.baseSet j) :
    (sheet Z j (Z.coordChange i j b s)).symm b = (sheet Z i s).symm b :=
  congrArg (fun v => (⟨b, v⟩ : Z.TotalSpace))
    (Z.coordChange_comp i j (Z.indexAt b) b ⟨hb, Z.mem_baseSet_at b⟩ s)

variable [ChartedSpace (Model 2) B]

def liftedChart (x : Z.TotalSpace) : OpenPartialHomeomorph Z.TotalSpace (Model 2) :=
  (sheet Z (Z.indexAt x.1) x.2).trans (chartAt (Model 2) x.1)

abbrev liftedCharts : ChartedSpace (Model 2) Z.TotalSpace where
  atlas := Set.range (liftedChart Z)
  chartAt := liftedChart Z
  mem_chart_source x := by
    refine ⟨⟨Z.mem_baseSet_at _, ?_⟩, mem_chart_source _ _⟩
    exact Z.coordChange_self (Z.indexAt x.1) x.1 (Z.mem_baseSet_at _) x.2
  chart_mem_atlas x := ⟨x, rfl⟩

theorem lifted_smooth [IsManifold 𝓘(ℝ, Model 2) ∞ B] :
    @IsManifold ℝ _ (Model 2) _ _ (Model 2) _ 𝓘(ℝ, Model 2) ∞ Z.TotalSpace _ (liftedCharts Z) := by
  let _ := liftedCharts Z
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  have h := (contDiffGroupoid ∞ 𝓘(ℝ, Model 2)).compatible
    (chart_mem_atlas (Model 2) x.1) (chart_mem_atlas (Model 2) y.1)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  exact h.1.mono fun _ hv => ⟨⟨hv.1.1.1, hv.1.2.2⟩, hv.2⟩

/-- A continuous lift is smooth at a point exactly when the base map is. -/
theorem lifted_iff {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {f : M → Z.TotalSpace} {x : M}
    (hf : ContinuousAt f x) :
    letI := liftedCharts Z
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Model 2) ∞ f x ↔
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Model 2) ∞ (Z.proj ∘ f) x := by
  let _ := liftedCharts Z
  rw [contMDiffAt_iff_target, contMDiffAt_iff_target (f := Z.proj ∘ f)]
  exact ⟨fun h => ⟨Z.continuous_proj.continuousAt.comp hf, h.2⟩, fun h => ⟨hf, h.2⟩⟩

theorem projection_smooth :
    letI := liftedCharts Z
    ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ Z.proj := by
  let _ := liftedCharts Z
  intro x
  exact (lifted_iff Z (E := Model 2) (f := id) (x := x) continuousAt_id).mp contMDiffAt_id

end Cover

variable [Finite S]

def Regular.surfaceOver (D : Regular l) (T : Laws l t) [ChartedSpace (Model 2) (Double l)] :
    ManifoldData 2 := by
  have := D.double_compact
  have := flat_compact (D.core T)
  have := flat_t2 (D.core T)
  let _ := liftedCharts (D.core T)
  have := ChartedSpace.secondCountable_of_sigmaCompact (Model 2) (D.core T).TotalSpace
  exact { Carrier := (D.core T).TotalSpace }

def Regular.surface (D : Regular l) (T : Laws l t) : ManifoldData 2 :=
  letI := D.levelAtlas
  D.surfaceOver T
theorem Regular.surface_smooth (D : Regular l) (T : Laws l t) : IsSmooth (D.surface T) := by
  let _ := D.levelAtlas
  have := D.levelAtlas_smooth
  exact lifted_smooth (D.core T)
theorem Regular.surface_compact (D : Regular l) (T : Laws l t) : CompactSpace (D.surface T).Carrier := by
  have := D.double_compact
  exact flat_compact (D.core T)
theorem Regular.surface_nonempty (D : Regular l) (T : Laws l t) [Nonempty S]
    (hne : (region l).Nonempty) : Nonempty (D.surface T).Carrier := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨(⟨tile (fun _ => true) ⟨x, hx⟩, Classical.arbitrary S⟩ : (D.core T).TotalSpace)⟩

end Construction

section Ambient

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] [Finite S]

/-- The underlying point of the plane with all of its signed square roots. -/
def Regular.ambient (D : Regular l) (T : Laws l t) (y : (D.surface T).Carrier) :
    Plane × (C → ℝ) := (D.core T).proj y |>.val

theorem Regular.ambient_smooth (D : Regular l) (T : Laws l t) :
    ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Plane × (C → ℝ)) ∞ (D.ambient T) := by
  let _ := D.levelAtlas
  let _ := liftedCharts (D.core T)
  exact D.val_smooth.comp (projection_smooth (D.core T))

/-- Local smoothness into the surface reduces to the ordinary smoothness of
the plane coordinates and the signed square roots of a continuous lift. -/
theorem Regular.smooth_iff (D : Regular l) (T : Laws l t)
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] {f : M → (D.surface T).Carrier} {x : M} (hf : ContinuousAt f x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Model 2) ∞ f x ↔
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Plane × (C → ℝ)) ∞ (D.ambient T ∘ f) x := by
  refine ⟨fun h => (D.ambient_smooth T _).comp x h, fun h => contMDiffAt_iff_target.mpr ⟨hf, ?_⟩⟩
  let p := (D.core T).proj (f x)
  have hΦ : ContDiff ℝ ∞ (fun u => ((D.straight p).choose u).2) :=
    contDiff_snd.comp (D.straight p).choose_spec.2.2.1
  exact hΦ.contMDiff.contMDiffAt.comp x h

end Ambient

section Tiles

open Classical

/-- Toggle only the bit at c. -/
def toggle (i : C → Bool) (c : C) (d : C) : Bool := if d = c then !(i d) else i d

theorem tile_eq {i j : C → Bool} (x : region l) :
    tile i x = tile j x ↔ ∀ c, i c ≠ j c → l c x.1 = 0 := by
  constructor
  · intro he c hc
    have h : side (i c) (Real.sqrt (l c x.1)) = side (j c) (Real.sqrt (l c x.1)) :=
      congrArg (fun p : Double l => p.1.2 c) he
    have hz : Real.sqrt (l c x.1) = 0 := by
      cases hi : i c <;> cases hj : j c <;> simp [hi, hj, side] at h hc <;> linarith
    exact (Real.sq_sqrt (x.2 c)).symm.trans (by rw [hz]; norm_num)
  · intro h
    refine Subtype.ext (Prod.ext rfl (funext fun c => ?_))
    change side (i c) (Real.sqrt (l c x.1)) = side (j c) (Real.sqrt (l c x.1))
    by_cases hc : i c = j c
    · rw [hc]
    · simp [h c hc, side]

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S]

theorem change_toggle (T : Laws l t) (i : C → Bool) (c : C) :
    change T.action i (toggle i c) = T.action c := by
  have aux : ∀ a : List C, a.Nodup → c ∈ a →
      (a.map (factor T.action i (toggle i c))).prod = T.action c := by
    intro a
    induction a with
    | nil => simp
    | cons d a ih =>
      intro ha hc
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp ha
      rw [List.map_cons, List.prod_cons]
      by_cases h : d = c
      · subst d
        have he : (a.map (factor T.action i (toggle i c))).prod = 1 := by
          apply List.prod_eq_one
          intro f hf
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
          have hne : e ≠ c := fun h => hd (h ▸ he)
          simp [factor, toggle, hne]
        rw [he, mul_one]
        unfold factor toggle
        cases h' : i c <;> simp [h']
      · rw [ih hnd ((List.mem_cons.mp hc).resolve_left (Ne.symm h))]
        simp [factor, toggle, h]
  exact aux _ (Finset.nodup_toList _) (by simp)

def Regular.place (D : Regular l) (T : Laws l t) (i : C → Bool) (s : S) (x : region l) :
    (D.core T).TotalSpace := (sheet (D.core T) i s).symm (tile i x)

theorem Regular.place_continuous (D : Regular l) (T : Laws l t) (i : C → Bool) (s : S) :
    Continuous (D.place T i s) := by
  have h := continuous_tile i fun c => (D.smooth c).continuous
  exact continuous_iff_continuousAt.mpr fun x =>
    ((sheet (D.core T) i s).symm.continuousAt (D.tile_mem T i x)).comp h.continuousAt

theorem Regular.place_surj (D : Regular l) (T : Laws l t) (y : (D.core T).TotalSpace) :
    ∃ i s x, D.place T i s x = y := by
  let i := (D.core T).indexAt y.1
  let x : region l := ⟨y.1.1.1, in_region y.1⟩
  have h : tile i x = y.1 := by
    refine Subtype.ext (Prod.ext rfl (funext fun c => ?_))
    change side (decide (0 ≤ y.1.1.2 c)) (Real.sqrt (l c y.1.1.1)) = y.1.1.2 c
    rw [← square y.1 c, Real.sqrt_sq_eq_abs]
    by_cases he : 0 ≤ y.1.1.2 c
    · simp [side, he, abs_of_nonneg he]
    · simp [side, he, abs_of_neg (lt_of_not_ge he)]
  refine ⟨i, y.2, x, ?_⟩
  unfold Regular.place
  rw [h]
  exact (sheet (D.core T) i y.2).left_inv ⟨(D.core T).mem_baseSet_at _,
    (D.core T).coordChange_self i _ ((D.core T).mem_baseSet_at _) _⟩

theorem Regular.place_eq (D : Regular l) (T : Laws l t) {i j : C → Bool} {s u : S}
    {x y : region l} :
    D.place T i s x = D.place T j u y ↔
      x = y ∧ (∀ c, i c ≠ j c → l c x.1 = 0) ∧ change T.action i j s = u := by
  let Z := D.core T
  constructor
  · intro h
    have he : tile i x = tile j y := congrArg Z.proj h
    have hxy : x = y := Subtype.ext (congrArg (fun p : Double l => p.1.1) he)
    subst y
    refine ⟨rfl, (tile_eq x).mp he, ?_⟩
    have hi := D.tile_mem T i x
    have hj := D.tile_mem T j x
    rw [← he] at hj
    have htr := sheet_change Z i j s _ ⟨hi, hj⟩
    unfold Regular.place at h
    rw [← he] at h
    let e := (Z.localTriv j).toOpenPartialHomeomorph
    have he' : (tile i x, Z.coordChange i j (tile i x) s) = (tile i x, u) :=
      e.symm.injOn ⟨hj, trivial⟩ ⟨hj, trivial⟩ (htr.trans h)
    exact congrArg Prod.snd he'
  · rintro ⟨rfl, hc, rfl⟩
    have he := (tile_eq x).mpr hc
    have hj := D.tile_mem T j x
    rw [← he] at hj
    unfold Regular.place
    rw [← he]
    exact (sheet_change Z i j s _ ⟨D.tile_mem T i x, hj⟩).symm

end Tiles

section Descent

open Classical
variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] {X : Type*}

/-- Compatibility under single wall crossings implies compatibility on all
multiple intersections. No ordering of the incident walls needs to be chosen. -/
theorem Laws.transport (T : Laws l t) {i j : C → Bool} {x : region l}
    (hx : ∀ c, i c ≠ j c → l c x.1 = 0) (f : (C → Bool) → S → X)
    (hf : ∀ a s c, l c x.1 = 0 → f a s = f (toggle a c) (t c s)) (s : S) :
    f i s = f j (change T.action i j s) := by
  let upd (a : List C) (c : C) := if c ∈ a then j c else i c
  have aux : ∀ a : List C, a.Nodup →
      f i s = f (upd a) ((a.map (factor T.action i j)).prod s) := by
    intro a
    induction a with
    | nil =>
      intro _
      have he : upd [] = i := by funext c; simp [upd]
      rw [he]
      rfl
    | cons c a ih =>
      intro hnd
      obtain ⟨hc, ha⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.prod_cons, Homeomorph.mul_apply, ih ha]
      by_cases h : i c = j c
      · have he : upd (c :: a) = upd a := by
          funext d
          by_cases hd : d = c
          · subst d
            simp [upd, h]
          · simp [upd, hd]
        rw [he, factor, if_pos h]
        rfl
      · have he : upd (c :: a) = toggle (upd a) c := by
          funext d
          by_cases hd : d = c
          · subst d
            cases hi : i c <;> cases hj : j c <;> simp_all [upd, toggle]
          · simp [upd, toggle, hd]
        rw [he, factor, if_neg h]
        exact hf _ _ _ (hx _ h)
  have he : upd Finset.univ.toList = j := by funext c; simp [upd]
  have h := aux Finset.univ.toList (Finset.nodup_toList _)
  rw [he] at h
  exact h

variable [Finite S] [TopologicalSpace X]

/-- Closed tiles present the surface as a quotient of a finite disjoint union. -/
def Regular.tiles (D : Regular l) (T : Laws l t) :
    C(((C → Bool) × S) × region l, (D.core T).TotalSpace) :=
  ⟨fun z => D.place T z.1.1 z.1.2 z.2,
    continuous_prod_of_discrete_left.mpr fun z => D.place_continuous T z.1 z.2⟩

theorem Regular.tiles_quotient (D : Regular l) (T : Laws l t) :
    Topology.IsQuotientMap (D.tiles T) := by
  have := isCompact_iff_compactSpace.mp D.compact
  have := flat_t2 (D.core T)
  refine Topology.IsQuotientMap.of_surjective_continuous ?_ (D.tiles T).continuous
  intro z
  obtain ⟨i, s, x, h⟩ := D.place_surj T z
  exact ⟨((i, s), x), h⟩

/-- Only equality on the actual edge or hole circle is required. -/
theorem Regular.descend (D : Regular l) (T : Laws l t)
    (φ : (C → Bool) → S → C(region l, X))
    (hφ : ∀ i s (x : region l) c, l c x.1 = 0 → φ i s x = φ (toggle i c) (t c s) x) :
    ∃ f : C((D.core T).TotalSpace, X), ∀ i s x, f (D.place T i s x) = φ i s x := by
  let g : C(((C → Bool) × S) × region l, X) :=
    ⟨fun z => φ z.1.1 z.1.2 z.2,
      continuous_prod_of_discrete_left.mpr fun z => (φ z.1 z.2).continuous⟩
  have hg : Function.FactorsThrough g (D.tiles T) := by
    rintro ⟨⟨i, s⟩, x⟩ ⟨⟨j, u⟩, y⟩ h
    change D.place T i s x = D.place T j u y at h
    obtain ⟨rfl, hx, rfl⟩ := (D.place_eq T).mp h
    exact T.transport (x := x) hx (fun a v => φ a v x) (fun a v => hφ a v x) s
  have hq := D.tiles_quotient T
  exact ⟨hq.lift g hg, fun i s x =>
    DFunLike.congr_fun (hq.lift_comp g hg) ((i, s), x)⟩

end Descent

section Interior

open Classical

def strict (l : C → Plane → ℝ) : Set Plane := {x | ∀ c, 0 < l c x}

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S]

variable [Finite S]

end Interior

section SheetMaps

variable {U : Type} [Fintype C] [TopologicalSpace S] [DiscreteTopology S]
  [TopologicalSpace U] [DiscreteTopology U] {u : C → U → U}

end SheetMaps

section Chambers

variable {A : Type} {w : A → C → S → S}

variable [Fintype C] [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace S] [DiscreteTopology S] [Finite S]

end Chambers

end
end Helper6.Polygon

namespace Helper6
open Finset

abbrev CutWall (n : ℕ) := Wall (Fin (n - 1))
abbrev Chord (n : ℕ) := Fin (n + 1) × Fin (n + 1)

variable {n : ℕ}

/-- The augmented list of a subset of the inner vertices. -/
def marked (A : Finset (Fin (n - 1))) (a : Fin (n + 1)) : Prop :=
  a.val = 0 ∨ a.val = n ∨ ∃ i ∈ A, i.val + 1 = a.val

structure Gap (A : Finset (Fin (n - 1))) (d : Chord n) : Prop where
  left : marked A d.1
  right : marked A d.2
  skip : ∀ a, marked A a → ¬ (d.1 < a ∧ a < d.2)

def IsCut (c : CutWall n) (d : Chord n) : Prop :=
  d.1.val + 1 < d.2.val ∧ ∃ A ∈ c.1, Gap A d

def Uncrossed (d e : Chord n) : Prop :=
  d.2 ≤ e.1 ∨ e.2 ≤ d.1 ∨
  (d.1 ≤ e.1 ∧ e.2 ≤ d.2) ∨ (e.1 ≤ d.1 ∧ d.2 ≤ e.2)

theorem marked_mono {A B : Finset (Fin (n - 1))} (h : A ⊆ B) {a : Fin (n + 1)}
    (ha : marked A a) : marked B a := by
  rcases ha with h | h | ⟨i, hi, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨i, ‹A ⊆ B› hi, h⟩)

theorem cuts_uncrossed {c : CutWall n} {d e : Chord n} (hd : IsCut c d) (he : IsCut c e) :
    Uncrossed d e := by
  obtain ⟨hd, A, hA, ga⟩ := hd
  obtain ⟨he, B, hB, gb⟩ := he
  have hchain := c.property.chain A hA B hB
  unfold Uncrossed
  rcases hchain with h | h
  · have hl := gb.skip _ (marked_mono h ga.left)
    have hr := gb.skip _ (marked_mono h ga.right)
    omega
  · have hl := ga.skip _ (marked_mono h gb.left)
    have hr := ga.skip _ (marked_mono h gb.right)
    omega

theorem IsCut.mono {c c' : CutWall n} {d : Chord n} (h : IsCut c d) (hcc : c.1 ⊆ c'.1) :
    IsCut c' d := by
  obtain ⟨hs, A, hA, hg⟩ := h
  exact ⟨hs, A, hcc hA, hg⟩

theorem IsCut.lt {c : CutWall n} {d : Chord n} (h : IsCut c d) : d.1 < d.2 := by
  have := h.1
  omega

theorem IsCut.outer {c : CutWall n} {d : Chord n} (h : IsCut c d) :
    0 < d.1.val ∨ d.2.val < n := by
  obtain ⟨_, A, hA, hg⟩ := h
  obtain ⟨i, hi⟩ := (c.property.proper _ hA).1
  let a : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  have hskip := hg.skip a (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  change ¬ (d.1.val < i.val + 1 ∧ i.val + 1 < d.2.val) at hskip
  omega

theorem cut_of_missing {c : CutWall n} {A : Finset (Fin (n - 1))} (hA : A ∈ c.1)
    {i : Fin (n - 1)} (hi : i ∉ A) :
    ∃ d : Chord n, IsCut c d ∧ d.1.val < i.val + 1 ∧ i.val + 1 < d.2.val ∧ Gap A d := by
  classical
  let L := univ.filter fun a : Fin (n + 1) => marked A a ∧ a.val < i.val + 1
  let R := univ.filter fun a : Fin (n + 1) => marked A a ∧ i.val + 1 < a.val
  have hL : L.Nonempty :=
    ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, Or.inl rfl, Nat.succ_pos _⟩⟩
  have hR : R.Nonempty :=
    ⟨⟨n, by omega⟩, mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl rfl), by dsimp; omega⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image L Fin.val hL
  obtain ⟨b, hb, hmin⟩ := exists_min_image R Fin.val hR
  obtain ⟨hma, hai⟩ := (mem_filter.mp ha).2
  obtain ⟨hmb, hib⟩ := (mem_filter.mp hb).2
  have hgap : Gap A (a,b) := by
    refine ⟨hma, hmb, ?_⟩
    intro v hv h
    change a < v ∧ v < b at h
    rcases lt_trichotomy v.val (i.val + 1) with hlt | heq | hgt
    · have := hmax v (mem_filter.mpr ⟨mem_univ _, hv, hlt⟩)
      omega
    · rcases hv with h0 | hn | ⟨j, hj, he⟩
      · omega
      · omega
      · have : j = i := by omega
        exact hi (this ▸ hj)
    · have := hmin v (mem_filter.mpr ⟨mem_univ _, hv, hgt⟩)
      omega
  exact ⟨(a,b), ⟨show a.val + 1 < b.val by omega, A, hA, hgap⟩, hai, hib, hgap⟩

theorem cut_exists (c : CutWall n) : ∃ d, IsCut c d := by
  obtain ⟨A, hA⟩ := c.property.ne
  have hn := (c.property.proper A hA).2
  have hne : ∃ i, i ∉ A := by
    by_contra! h
    exact hn (eq_univ_of_forall h)
  obtain ⟨i, hi⟩ := hne
  obtain ⟨d, hd, _⟩ := cut_of_missing hA hi
  exact ⟨d, hd⟩

/-- Negative selects the inner interval. Positive selects the outer interval. -/
def keeps (d : Chord n) (t : ℝ) (a : Fin (n + 1)) : Prop :=
  (t < 0 → d.1 ≤ a ∧ a ≤ d.2) ∧ (0 < t → a ≤ d.1 ∨ d.2 ≤ a)

def ends (d : Chord n) : Finset (Fin (n + 1)) := {d.1, d.2}

def GoodLabel (s : Finset (Fin (n + 1))) : Prop := s.Nonempty ∧ s ≠ univ

theorem ends_good (hn : 2 ≤ n) (d : Chord n) : GoodLabel (ends d) := by
  refine ⟨⟨d.1, by simp [ends]⟩, ?_⟩
  have h : (ends d).card ≤ 2 := by
    unfold ends
    exact (card_insert_le _ _).trans (by simp)
  intro he
  rw [he, card_univ, Fintype.card_fin] at h
  omega

theorem ends_sub {d : Chord n} {s : Finset (Fin (n + 1))} (h : d.1 ∈ s ∧ d.2 ∈ s) :
    ends d ⊆ s := by
  intro i hi
  simp only [ends, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact h.1
  · exact h.2

/-- Two separation laws for chord equations at one point of the polygon. -/
structure CutPosition (s : Chord n → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  apart : ∀ {d e : Chord n}, d.1 < d.2 → e.1 < e.2 → d.2 ≤ e.1 →
    s d ≤ r → s e ≤ r → False
  nested : ∀ {d e : Chord n}, d.1 < d.2 → e.1 ≤ d.1 → d.2 ≤ e.2 →
    d ≠ e → s d ≤ r → s e < -r

section Positions

variable {s : Chord n → ℝ} {r : ℝ} {c c' : CutWall n} {d e : Chord n}

theorem CutPosition.separate (h : CutPosition s r) (hd : d.1 < d.2) (he : e.1 < e.2)
    (hde : Uncrossed d e) (hs : |s d| ≤ r) (ht : |s e| ≤ r) : d = e := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hs
  obtain ⟨he₁, he₂⟩ := abs_le.mp ht
  by_contra hn
  rcases hde with h1 | h2 | ⟨h3, h4⟩ | ⟨h5, h6⟩
  · exact h.apart hd he h1 hd₂ he₂
  · exact h.apart he hd h2 he₂ hd₂
  · exact (h.nested he h3 h4 (Ne.symm hn) he₂).not_ge hd₁
  · exact (h.nested hd h5 h6 hn hd₂).not_ge he₁

theorem CutPosition.keeps_ends (h : CutPosition s r) (hd : d.1 < d.2) (he : e.1 < e.2)
    (hde : Uncrossed d e) (hs : |s d| ≤ r) :
    keeps e (s e) d.1 ∧ keeps e (s e) d.2 := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hs
  have hi : s e < 0 → e.1 ≤ d.1 ∧ d.2 ≤ e.2 := by
    intro ht
    have hu := ht.le.trans h.pos.le
    rcases hde with h1 | h2 | ⟨h3, h4⟩ | h5
    · exact (h.apart hd he h1 hd₂ hu).elim
    · exact (h.apart he hd h2 hu hd₂).elim
    · by_cases hn : e = d
      · subst e
        exact ⟨le_rfl, le_rfl⟩
      · exact ((h.nested he h3 h4 hn hu).not_ge hd₁).elim
    · exact h5
  have ho : 0 < s e → (d.1 ≤ e.1 ∨ e.2 ≤ d.1) ∧ (d.2 ≤ e.1 ∨ e.2 ≤ d.2) := by
    intro ht
    rcases hde with h1 | h2 | ⟨h3, h4⟩ | ⟨h5, h6⟩
    · omega
    · omega
    · omega
    · by_cases hn : d = e
      · subst e
        exact ⟨Or.inl le_rfl, Or.inr le_rfl⟩
      · exact ((h.nested hd h5 h6 hn hd₂).not_ge ((neg_nonpos.mpr h.pos.le).trans ht.le)).elim
  exact ⟨⟨fun t => ⟨(hi t).1, hd.le.trans (hi t).2⟩, fun t => (ho t).1⟩,
    ⟨fun t => ⟨(hi t).1.trans hd.le, (hi t).2⟩, fun t => (ho t).2⟩⟩

/-- Colours left after cutting by all the chords of a wall. -/
noncomputable def regionLabel (c : CutWall n) (s : Chord n → ℝ) : Finset (Fin (n + 1)) := by
  classical
  exact univ.filter fun a => ∀ d, IsCut c d → keeps d (s d) a

theorem mem_regionLabel {a : Fin (n + 1)} :
    a ∈ regionLabel c s ↔ ∀ d, IsCut c d → keeps d (s d) a := by
  classical
  simp [regionLabel]

theorem regionLabel_anti (h : c.1 ⊆ c'.1) : regionLabel c' s ⊆ regionLabel c s :=
  fun _ ha => mem_regionLabel.mpr fun d hd => mem_regionLabel.mp ha d (hd.mono h)

theorem regionLabel_ends (h : CutPosition s r) (hd : d.1 < d.2)
    (hde : ∀ e, IsCut c e → Uncrossed d e) (hs : |s d| ≤ r) :
    ends d ⊆ regionLabel c s := by
  apply ends_sub
  exact ⟨mem_regionLabel.mpr fun e he => (h.keeps_ends hd he.lt (hde e he) hs).1,
    mem_regionLabel.mpr fun e he => (h.keeps_ends hd he.lt (hde e he) hs).2⟩

/-- A minimal negative cut gives two colours. In the absence of negative cuts
the closing side gives two colours. -/
theorem regionLabel_pair (hn : 2 ≤ n) (h : CutPosition s r) (c : CutWall n) :
    ∃ d : Chord n, d.1.val + 1 < d.2.val ∧ ends d ⊆ regionLabel c s := by
  classical
  let T := univ.filter fun d => IsCut c d ∧ s d < 0
  by_cases ht : T.Nonempty
  · obtain ⟨d, hd, hm⟩ := exists_min_image T (fun d => d.2.val - d.1.val) ht
    obtain ⟨hcut, hneg⟩ := (mem_filter.mp hd).2
    have hd' := hcut.lt
    have hk : ∀ e, IsCut c e → keeps e (s e) d.1 ∧ keeps e (s e) d.2 := by
      intro e he
      have he' := he.lt
      have hi : s e < 0 → e.1 ≤ d.1 ∧ d.2 ≤ e.2 := by
        intro ht'
        have hh : d.2.val - d.1.val ≤ e.2.val - e.1.val :=
          hm e (mem_filter.mpr ⟨mem_univ _, he, ht'⟩)
        rcases cuts_uncrossed hcut he with h1 | h2 | h3 | h4
        · exact (h.apart hd' he' h1 (hneg.le.trans h.pos.le) (ht'.le.trans h.pos.le)).elim
        · exact (h.apart he' hd' h2 (ht'.le.trans h.pos.le) (hneg.le.trans h.pos.le)).elim
        · omega
        · exact h4
      have ho : 0 < s e → (d.1 ≤ e.1 ∨ e.2 ≤ d.1) ∧ (d.2 ≤ e.1 ∨ e.2 ≤ d.2) := by
        intro ht'
        have hne : d ≠ e := by
          rintro rfl
          exact hneg.not_ge ht'.le
        rcases cuts_uncrossed hcut he with h1 | h2 | h3 | ⟨h4, h5⟩
        · omega
        · omega
        · omega
        · have hb := h.nested hd' h4 h5 hne (hneg.le.trans h.pos.le)
          exact (hb.not_ge ((neg_nonpos.mpr h.pos.le).trans ht'.le)).elim
      exact ⟨⟨fun t => ⟨(hi t).1, hd'.le.trans (hi t).2⟩, fun t => (ho t).1⟩,
        ⟨fun t => ⟨(hi t).1.trans hd'.le, (hi t).2⟩, fun t => (ho t).2⟩⟩
    exact ⟨d, hcut.1, ends_sub ⟨mem_regionLabel.mpr fun e he => (hk e he).1,
      mem_regionLabel.mpr fun e he => (hk e he).2⟩⟩
  · have hnonneg : ∀ e, IsCut c e → ¬s e < 0 :=
      fun e he ht' => ht ⟨e, mem_filter.mpr ⟨mem_univ _, he, ht'⟩⟩
    refine ⟨(⟨0, by omega⟩, ⟨n, by omega⟩), show 0 + 1 < n by omega, ends_sub ⟨?_, ?_⟩⟩
    · exact mem_regionLabel.mpr fun e he =>
        ⟨fun ht' => (hnonneg e he ht').elim, fun _ => Or.inl (Nat.zero_le _)⟩
    · exact mem_regionLabel.mpr fun e he =>
        ⟨fun ht' => (hnonneg e he ht').elim, fun _ => Or.inr (Nat.le_of_lt_succ e.2.isLt)⟩

theorem regionLabel_proper (ha : ∀ d, IsCut c d → s d ≠ 0) :
    regionLabel c s ≠ univ := by
  intro h
  obtain ⟨d, hd⟩ := cut_exists c
  have hall : ∀ a : Fin (n + 1), keeps d (s d) a := fun a =>
    mem_regionLabel.mp (show a ∈ regionLabel c s by rw [h]; exact mem_univ _) d hd
  rcases lt_or_gt_of_ne (ha d hd) with hneg | hpos
  · have h₁ : d.1.val ≤ 0 := ((hall ⟨0, by omega⟩).1 hneg).1
    have h₂ : n ≤ d.2.val := ((hall ⟨n, by omega⟩).1 hneg).2
    have := hd.outer
    omega
  · have := hd.1
    have hu := (hall ⟨d.1.val + 1, by omega⟩).2 hpos
    change d.1.val + 1 ≤ d.1.val ∨ d.2.val ≤ d.1.val + 1 at hu
    omega

end Positions
end Helper6
namespace Helper6
open Finset
variable {n : ℕ} {s : Chord n → ℝ} {r : ℝ} {c c' : CutWall n} {d e : Chord n}
  {L L' : Finset (Fin (n + 1))}

noncomputable def band (r : ℝ) (c : CutWall n) : ℝ := r / (c.1.card + 1 : ℝ)

theorem band_pos (hr : 0 < r) (c : CutWall n) : 0 < band r c := by
  unfold band
  positivity

theorem band_le (hr : 0 < r) (c : CutWall n) : band r c ≤ r :=
  div_le_self hr.le (by simp)

theorem band_strict (hr : 0 < r) (hc : c.1 ⊂ c'.1) : band r c' < band r c := by
  apply div_lt_div_of_pos_left hr (by positivity)
  exact add_lt_add_left (Nat.cast_lt.mpr (card_lt_card hc)) _

/-- Closed facets over a given wall. An arc belongs both to its strip and
to the neighbouring region. -/
def Hits (r : ℝ) (c : CutWall n) (s : Chord n → ℝ) (L : Finset (Fin (n + 1))) : Prop :=
  ((∀ d, IsCut c d → band r c ≤ |s d|) ∧ L = regionLabel c s) ∨
  ∃ d, IsCut c d ∧ |s d| ≤ band r c ∧ L = ends d

theorem Hits.good (hL : Hits r c s L) (hn : 2 ≤ n) (h : CutPosition s r) : GoodLabel L := by
  rcases hL with ⟨ha, rfl⟩ | ⟨d, _, _, rfl⟩
  · obtain ⟨d, _, hd⟩ := regionLabel_pair hn h c
    exact ⟨(ends_good hn d).1.mono hd, regionLabel_proper fun e he =>
      abs_pos.mp ((band_pos h.pos c).trans_le (ha e he))⟩
  · exact ends_good hn d

/-- Uniform across every strip of the common finer dissection, even when
the coarser wall has no cut there. -/
theorem Hits.ends_subset (hL : Hits r c s L) (h : CutPosition s r)
    (hd : d.1 < d.2) (hde : ∀ e, IsCut c e → Uncrossed d e) (hs : |s d| ≤ r) :
    ends d ⊆ L := by
  rcases hL with ⟨_, rfl⟩ | ⟨e, he, ht, rfl⟩
  · exact regionLabel_ends h hd hde hs
  · rw [h.separate hd he.lt (hde _ he) hs (ht.trans (band_le h.pos c))]

theorem Hits.compare (hL : Hits r c s L) (hL' : Hits r c' s L') (h : CutPosition s r)
    (hc : c.1 ⊆ c'.1) : L ⊆ L' ∨ L' ⊆ L := by
  rcases hL with ⟨_, rfl⟩ | ⟨d, hd, ht, rfl⟩
  · rcases hL' with ⟨_, rfl⟩ | ⟨d, hd, ht, rfl⟩
    · exact Or.inr (regionLabel_anti hc)
    · exact Or.inr (regionLabel_ends h hd.lt (fun e he => cuts_uncrossed hd (he.mono hc))
        (ht.trans (band_le h.pos c')))
  · exact Or.inl (hL'.ends_subset h hd.lt (fun e he => cuts_uncrossed (hd.mono hc) he)
      (ht.trans (band_le h.pos c)))

theorem arcs_disjoint (h : CutPosition s r) (hc : c.1 ⊂ c'.1) (hd : IsCut c d)
    (he : IsCut c' e) (hs : |s d| = band r c) (ht : |s e| = band r c') : False := by
  have hh := h.separate hd.lt he.lt (cuts_uncrossed (hd.mono hc.1) he)
    (hs.le.trans (band_le h.pos c)) (ht.le.trans (band_le h.pos c'))
  rw [hh, ht] at hs
  exact (band_strict h.pos hc).ne hs

def IsBorder (d : Chord n) : Prop :=
  d.1 < d.2 ∧ (d.1.val + 1 = d.2.val ∨ (d.1.val = 0 ∧ d.2.val = n))

theorem IsBorder.uncrossed (hb : IsBorder d) (_he : e.1 < e.2) : Uncrossed d e := by
  unfold IsBorder at hb
  unfold Uncrossed
  omega

theorem Hits.border_subset (hL : Hits r c s L) (h : CutPosition s r)
    (hb : IsBorder d) (hs : s d = 0) : ends d ⊆ L :=
  hL.ends_subset h hb.1 (fun _ he => hb.uncrossed he.lt) (by rw [hs, abs_zero]; exact h.pos.le)

theorem Hits.corner_mem (hL : Hits r c s L) {a : Fin (n + 1)} (hr : 0 < r)
    (ha : ∀ e, IsCut c e → keeps e (s e) a ∧ (|s e| ≤ r → a ∈ ends e)) : a ∈ L := by
  rcases hL with ⟨_, rfl⟩ | ⟨e, he, ht, rfl⟩
  · exact mem_regionLabel.mpr fun d hd => (ha d hd).1
  · exact (ha e he).2 (ht.trans (band_le hr c))

end Helper6
namespace Helper6

variable {n : ℕ} {p : ℝ × ℝ} {τ r : ℝ} {d e : Chord n}

/-- The chord through (a,a²), (b,b²) has equation parSign = 0.
For a repeated endpoint this gives the tangent. -/
noncomputable def parSign (p : ℝ × ℝ) (d : Chord n) : ℝ :=
  p.2 - (d.1.val + d.2.val : ℝ) * p.1 + (d.1.val : ℝ) * d.2.val

/-- The polygon has its original sides plus a small truncation at each vertex.
The absolute value gives both adjacent side inequalities, with duplicates. -/
structure InPanel (n : ℕ) (τ : ℝ) (p : ℝ × ℝ) : Prop where
  top : p.2 ≤ (n : ℝ) * p.1
  tangent : ∀ a : Fin (n + 1), τ ≤ parSign p (a,a)
  adjacent : ∀ a : Fin (n + 1), |p.1 - a.val| ≤ parSign p (a,a)

structure CutScale (n : ℕ) (τ r : ℝ) : Prop where
  pos : 0 < r
  wide : (2 * (n : ℝ) + 1) * r < τ
  small : (2 * (n : ℝ) + 2) * τ < 1

theorem scale_exists (n : ℕ) : ∃ τ r, CutScale n τ r := by
  let τ := 1 / (2 * (n : ℝ) + 3)
  let r := τ / (2 * (n : ℝ) + 2)
  have ht : 0 < τ := by unfold τ; positivity
  have hr : 0 < r := by unfold r; positivity
  have et : (2 * (n : ℝ) + 3) * τ = 1 := by unfold τ; field_simp
  have er : (2 * (n : ℝ) + 2) * r = τ := by unfold r; field_simp
  exact ⟨τ, r, hr, by linarith, by linarith⟩

theorem CutScale.lt (h : CutScale n τ r) : r < τ := by
  nlinarith only [h.wide, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.pos.le]

theorem par_middle (h : CutScale n τ r) (hd : d.1 < d.2)
    (hl : τ ≤ parSign p (d.1,d.1)) (hr : τ ≤ parSign p (d.2,d.2)) (hs : parSign p d ≤ r) :
    2 * r < p.1 - d.1.val ∧ 2 * r < (d.2.val : ℝ) - p.1 := by
  have hd' : (d.1.val : ℝ) < d.2.val := by exact_mod_cast (show d.1.val < d.2.val from hd)
  have hn : (d.2.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ d.2.isLt
  have hb : (d.2.val : ℝ) - d.1.val ≤ n := by
    exact sub_le_self _ (Nat.cast_nonneg _ ) |>.trans hn
  have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2 * r by linarith [h.pos])
  simp only [parSign] at hl hr hs
  constructor
  · by_contra! hx
    have ht := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hd'.le)
    linarith only [h.wide, hl, hs, hh, ht]
  · by_contra! hx
    have ht := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hd'.le)
    linarith only [h.wide, hr, hs, hh, ht]

theorem par_nested (h : CutScale n τ r) (hd : d.1 < d.2)
    (hl : τ ≤ parSign p (d.1,d.1)) (hr : τ ≤ parSign p (d.2,d.2))
    (ha : e.1 ≤ d.1) (hb : d.2 ≤ e.2) (hne : d ≠ e) (hs : parSign p d ≤ r) :
    parSign p e < -r := by
  obtain ⟨hx, hy⟩ := par_middle h hd hl hr hs
  have ha' : (e.1.val : ℝ) ≤ d.1.val := by exact_mod_cast (show e.1.val ≤ d.1.val from ha)
  have hb' : (d.2.val : ℝ) ≤ e.2.val := by exact_mod_cast (show d.2.val ≤ e.2.val from hb)
  have hx' : 2 * r < p.1 - e.1.val := by linarith only [hx, ha']
  have hy0 : 0 ≤ (d.2.val : ℝ) - p.1 := by linarith only [hy, h.pos]
  have hx0 : 0 ≤ p.1 - e.1.val := by linarith only [hx', h.pos]
  unfold parSign at hs ⊢
  by_cases he : e.1 = d.1
  · have hlt : d.2 < e.2 := lt_of_le_of_ne hb fun he' => hne (Prod.ext he.symm he')
    have h1 : (d.2.val : ℝ) + 1 ≤ e.2.val := by exact_mod_cast (show d.2.val + 1 ≤ e.2.val from hlt)
    have h2 := mul_le_mul_of_nonneg_right h1 hx0
    have h3 := mul_nonneg (sub_nonneg.mpr ha') hy0
    linarith only [hs, h2, h3, hx']
  · have hlt := lt_of_le_of_ne ha he
    have h1 : (e.1.val : ℝ) + 1 ≤ d.1.val := by exact_mod_cast (show e.1.val + 1 ≤ d.1.val from hlt)
    have h2 := mul_le_mul_of_nonneg_right h1 hy0
    have h3 := mul_nonneg (sub_nonneg.mpr hb') hx0
    linarith only [hs, h2, h3, hy]

theorem InPanel.position (hp : InPanel n τ p) (h : CutScale n τ r) :
    CutPosition (parSign p : Chord n → ℝ) r := by
  refine ⟨h.pos, ?_, ?_⟩
  · intro d e hd he hde hs ht
    have hdx := (par_middle h hd (hp.tangent _) (hp.tangent _) hs).2
    have hex := (par_middle h he (hp.tangent _) (hp.tangent _) ht).1
    have hle : (d.2.val : ℝ) ≤ e.1.val := by exact_mod_cast (show d.2.val ≤ e.1.val from hde)
    linarith only [hdx, hex, hle, h.pos]
  · intro d e hd
    exact par_nested h hd (hp.tangent _) (hp.tangent _)

theorem CutScale.tiny (h : CutScale n τ r) : 2 * τ < 1 := by
  nlinarith only [h.small, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (h.pos.trans h.lt).le]

theorem InPanel.corner (hp : InPanel n τ p) (h : CutScale n τ r)
    {a : Fin (n + 1)} (ha : parSign p (a,a) = τ) (hd : d.1 < d.2) :
    keeps d (parSign p d) a ∧ (|parSign p d| ≤ r → a ∈ ends d) := by
  have ht := hp.adjacent a
  rw [ha] at ht
  have hi : parSign p d ≤ r → d.1 ≤ a ∧ a ≤ d.2 := by
    intro hs
    obtain ⟨hx, hy⟩ := par_middle h hd (hp.tangent _) (hp.tangent _) hs
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp ht
    constructor
    · by_contra! hn
      have h1 : (a.val : ℝ) + 1 ≤ d.1.val := by exact_mod_cast (show a.val + 1 ≤ d.1.val from hn)
      linarith only [h1, hx, hx₂, h.tiny, h.pos]
    · by_contra! hn
      have h1 : (d.2.val : ℝ) + 1 ≤ a.val := by exact_mod_cast (show d.2.val + 1 ≤ a.val from hn)
      linarith only [h1, hy, hx₁, h.tiny, h.pos]
  have ho : -r ≤ parSign p d → a ≤ d.1 ∨ d.2 ≤ a := by
    intro hs
    by_contra! hn
    have h1 : (d.1.val : ℝ) + 1 ≤ a.val := by
      exact_mod_cast (show d.1.val + 1 ≤ a.val from hn.1)
    have h2 : (a.val : ℝ) + 1 ≤ d.2.val := by
      exact_mod_cast (show a.val + 1 ≤ d.2.val from hn.2)
    have h3 := one_le_mul_of_one_le_of_one_le
      (show 1 ≤ (a.val : ℝ) - d.1.val by linarith)
      (show 1 ≤ (d.2.val : ℝ) - a.val by linarith)
    have hb : |2 * (a.val : ℝ) - d.1.val - d.2.val| ≤ 2 * n := by
      have hu : (a.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ a.isLt
      have hv : (d.2.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ d.2.isLt
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d.1.val]
    have hx := mul_le_mul hb ht (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hx
    have hh := le_trans (le_abs_self _) hx
    simp only [parSign] at ha hs
    linarith only [hh, hs, ha, h3, h.small, h.lt]
  refine ⟨⟨fun hs => hi (hs.le.trans h.pos.le), fun hs => ho ((neg_nonpos.mpr h.pos.le).trans hs.le)⟩, ?_⟩
  intro hs
  have hlo := hi (abs_le.mp hs).2
  have hup := ho (abs_le.mp hs).1
  simp only [ends, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem Hits.at_corner {c : CutWall n} {L : Finset (Fin (n + 1))}
    (hL : Hits r c (parSign p) L) (hp : InPanel n τ p) (h : CutScale n τ r)
    {a : Fin (n + 1)} (ha : parSign p (a,a) = τ) : a ∈ L :=
  hL.corner_mem h.pos fun _ he => hp.corner h ha he.lt

end Helper6
namespace Helper6
variable {n : ℕ} {p : ℝ × ℝ} {τ r t : ℝ} {d : Chord n}

/-- Any two different integral abscissae have squared distance at least one. -/
theorem sep_sq {a b : Fin (n + 1)} (hab : a ≠ b) : 1 ≤ ((a.val : ℝ) - b.val)^2 := by
  rcases lt_or_gt_of_ne hab with h | h
  · have : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from h)
    nlinarith [sq_nonneg ((a.val : ℝ) + 1 - b.val)]
  · have : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast (show b.val + 1 ≤ a.val from h)
    nlinarith [sq_nonneg ((b.val : ℝ) + 1 - a.val)]

theorem par_off_ends (h : CutScale n τ r) (hd : d.1 < d.2)
    (hl : τ ≤ parSign p (d.1,d.1)) (hr : τ ≤ parSign p (d.2,d.2))
    (hs : |parSign p d| ≤ r) (hskip : parSign p d = 0 ∨ d.1.val + 1 < d.2.val)
    {v : Fin (n + 1)} (hv : v ≠ d.1) (hw : v ≠ d.2) :
    τ < parSign p (v,v) ∧ |p.1 - v.val| < parSign p (v,v) := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  obtain ⟨hx, hy⟩ := par_middle h hd hl hr hs₂
  have hx0 : 0 < p.1 - d.1.val := by linarith only [hx, h.pos]
  have hy0 : 0 < (d.2.val : ℝ) - p.1 := by linarith only [hy, h.pos]
  have hd' : (d.1.val : ℝ) < d.2.val := by exact_mod_cast (show d.1.val < d.2.val from hd)
  have h1 : 1 + parSign p d ≤ parSign p (v,v) := by
    have hL := mul_le_mul_of_nonneg_left (sep_sq hv) hy0.le
    have hR := mul_le_mul_of_nonneg_left (sep_sq hw) hx0.le
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hd')
    simp only [parSign]
    linarith only [hL, hR]
  have h2 : (p.1 - v.val)^2 + max 0 (-parSign p d) < parSign p (v,v) := by
    have hprod : max 0 (-parSign p d) < (p.1 - d.1.val) * ((d.2.val : ℝ) - p.1) + parSign p d := by
      rcases hskip with hz | hs'
      · rw [hz, neg_zero, max_self, add_zero]
        exact mul_pos hx0 hy0
      · have hlen : (d.1.val : ℝ) + 2 ≤ d.2.val := by
          exact_mod_cast (show d.1.val + 2 ≤ d.2.val by omega)
        have hxy : 2 * r < (p.1 - d.1.val) * ((d.2.val : ℝ) - p.1) := by
          rcases le_total 1 (p.1 - (d.1.val : ℝ)) with hh | hh
          · exact hy.trans_le (le_mul_of_one_le_left hy0.le hh)
          · exact hx.trans_le (le_mul_of_one_le_right hx0.le (by linarith only [hlen, hh]))
        exact max_lt (by linarith only [hxy, hs₁, h.pos]) (by linarith only [hxy, hs₁])
    simp only [parSign] at hprod ⊢
    linarith only [hprod]
  refine ⟨by linarith only [h1, hs₁, h.tiny, h.lt], ?_⟩
  have h3 := sq_nonneg (|p.1 - (v.val : ℝ)| - 1)
  rw [← sq_abs] at h2
  linarith only [h1, h2, h3, le_max_right (0 : ℝ) (-parSign p d)]

theorem par_left (p : ℝ × ℝ) (d : Chord n) :
    parSign p (d.1,d.1) = parSign p d + ((d.2.val : ℝ) - d.1.val) * (p.1 - d.1.val) := by
  simp only [parSign]
  ring

theorem par_right (p : ℝ × ℝ) (d : Chord n) :
    parSign p (d.2,d.2) = parSign p d + ((d.2.val : ℝ) - d.1.val) * (d.2.val - p.1) := by
  simp only [parSign]
  ring

/-- The line of a cut, or an original side, is clipped only by its two
endpoint tangent inequalities. -/
theorem par_clip (h : CutScale n τ r) (hd : d.1 < d.2) (hs : |parSign p d| ≤ r)
    (hdiag : parSign p d = 0 ∨ (d.1.val + 1 < d.2.val ∧ (0 < d.1.val ∨ d.2.val < n))) :
    InPanel n τ p ↔ τ ≤ parSign p (d.1,d.1) ∧ τ ≤ parSign p (d.2,d.2) := by
  refine ⟨fun hp => ⟨hp.tangent _, hp.tangent _⟩, ?_⟩
  rintro ⟨hl, hr⟩
  have hskip := hdiag.imp_right And.left
  have htop : p.2 ≤ (n : ℝ) * p.1 := by
    let roof : Chord n := (⟨0, by omega⟩, ⟨n, by omega⟩)
    have hb : parSign p roof ≤ 0 := by
      by_cases hn : d = roof
      · rw [hn] at hdiag
        rcases hdiag with h0 | ⟨_, h1⟩
        · exact h0.le
        · simp [roof] at h1
      have he := par_nested h hd hl hr (e := roof) (Nat.zero_le _)
        (Nat.le_of_lt_succ d.2.isLt) hn (abs_le.mp hs).2
      exact he.le.trans (neg_nonpos.mpr h.pos.le)
    simpa [roof, parSign, sub_nonpos] using hb
  obtain ⟨hx, hy⟩ := par_middle h hd hl hr (abs_le.mp hs).2
  have hbound : ∀ z : ℝ, 2 * r < z → z ≤ parSign p d + (d.2.val - (d.1.val : ℝ)) * z := by
    intro z hz
    have hp : 0 < z := by linarith only [h.pos, hz]
    rcases hskip with h0 | h2
    · have hh : (d.1.val : ℝ) + 1 ≤ d.2.val := by
        exact_mod_cast (show d.1.val + 1 ≤ d.2.val from hd)
      rw [h0, zero_add]
      exact le_mul_of_one_le_left hp.le (by linarith only [hh])
    · have hh : (d.1.val : ℝ) + 2 ≤ d.2.val := by
        exact_mod_cast (show d.1.val + 2 ≤ d.2.val by omega)
      have ht := mul_le_mul_of_nonneg_right hh hp.le
      linarith only [ht, hz, h.pos, (abs_le.mp hs).1]
  refine ⟨htop, ?_, ?_⟩
  · intro a
    by_cases h1 : a = d.1
    · exact h1.symm ▸ hl
    by_cases h2 : a = d.2
    · exact h2.symm ▸ hr
    exact (par_off_ends h hd hl hr hs hskip h1 h2).1.le
  · intro a
    by_cases h1 : a = d.1
    · subst a
      rw [abs_of_pos (show 0 < p.1 - d.1.val by linarith only [hx, h.pos]), par_left p d]
      exact hbound _ hx
    by_cases h2 : a = d.2
    · subst a
      rw [abs_sub_comm, abs_of_pos (show 0 < (d.2.val : ℝ) - p.1 by linarith only [hy, h.pos]), par_right p d]
      exact hbound _ hy
    exact (par_off_ends h hd hl hr hs hskip h1 h2).2.le

end Helper6
namespace Helper6
open Finset

variable {n : ℕ} {δ τ r : ℝ} {x : Fin (n - 1) → ℝ} {p : ℝ × ℝ}
  {L L' : Finset (Fin (n + 1))}

/-- Points of Q × D in the affine coordinates of the two factors. -/
structure OnTile (δ τ : ℝ) (x : Fin (n - 1) → ℝ) (p : ℝ × ℝ) : Prop where
  total : lam x univ = 0
  base : ∀ c, IsWall c → 0 ≤ ell δ x c
  panel : InPanel n τ p

/-- All incident facet labels including the vertical sides of the polygon. -/
def LabelAt (δ τ r : ℝ) (x : Fin (n - 1) → ℝ) (p : ℝ × ℝ) (L : Finset (Fin (n + 1))) : Prop :=
  (∃ a : Fin (n + 1), parSign p (a,a) = τ ∧ L = {a}) ∨
  (∃ d : Chord n, IsBorder d ∧ parSign p d = 0 ∧ L = ends d) ∨
  ∃ c : CutWall n, ell δ x c.1 = 0 ∧ Hits r c (parSign p) L

theorem LabelAt.good (hL : LabelAt δ τ r x p L) (hn : 2 ≤ n) (h : CutScale n τ r)
    (hp : InPanel n τ p) : GoodLabel L := by
  rcases hL with ⟨a, _, rfl⟩ | ⟨d, _, _, rfl⟩ | ⟨c, _, hL⟩
  · refine ⟨singleton_nonempty _, ?_⟩
    intro he
    have hh := congrArg Finset.card he
    rw [card_singleton, card_univ, Fintype.card_fin] at hh
    omega
  · exact ends_good hn d
  · exact hL.good hn (hp.position h)

theorem LabelAt.corner (hL : LabelAt δ τ r x p L) (h : CutScale n τ r)
    (hp : InPanel n τ p) {a : Fin (n + 1)} (ha : parSign p (a,a) = τ) : a ∈ L := by
  rcases hL with ⟨b, hb, rfl⟩ | ⟨d, hd, hs, rfl⟩ | ⟨c, _, hL⟩
  · have hx := hp.adjacent a
    have hy := hp.adjacent b
    rw [ha, abs_le] at hx
    rw [hb, abs_le] at hy
    rw [mem_singleton]
    rcases lt_trichotomy a b with h1 | h1 | h1
    · have : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from h1)
      linarith [h.tiny]
    · exact h1
    · have : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast (show b.val + 1 ≤ a.val from h1)
      linarith [h.tiny]
  · exact (hp.corner h ha hd.1).2 (by rw [hs, abs_zero]; exact h.pos.le)
  · exact hL.at_corner hp h ha

theorem LabelAt.compare (hL : LabelAt δ τ r x p L) (hL' : LabelAt δ τ r x p L')
    (h : CutScale n τ r) (hδ : 0 < δ)
    (hδ' : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) (hp : OnTile δ τ x p) :
    L ⊆ L' ∨ L' ⊆ L := by
  have hs := hp.panel.position h
  have hcor : ∀ {a : Fin (n + 1)}, parSign p (a,a) = τ → a ∈ L := fun {_} ha => hL.corner h hp.panel ha
  rcases hL with ⟨a, ha, rfl⟩ | ⟨d, hd, hd0, rfl⟩ | ⟨c, hc, hL⟩
  · exact Or.inl (singleton_subset_iff.mpr (hL'.corner h hp.panel ha))
  · rcases hL' with ⟨a, ha, rfl⟩ | ⟨e, he, he0, rfl⟩ | ⟨c', _, hL'⟩
    · exact Or.inr (singleton_subset_iff.mpr (hcor ha))
    · have hde := hs.separate hd.1 he.1 (hd.uncrossed he.1)
        (by rw [hd0, abs_zero]; exact h.pos.le) (by rw [he0, abs_zero]; exact h.pos.le)
      exact Or.inl (by rw [hde])
    · exact Or.inl (hL'.border_subset hs hd hd0)
  · rcases hL' with ⟨a, ha, rfl⟩ | ⟨e, he, he0, rfl⟩ | ⟨c', hc', hL'⟩
    · exact Or.inr (singleton_subset_iff.mpr (hcor ha))
    · exact Or.inr (hL.border_subset hs he he0)
    · rcases near_nested hδ hδ' hp.total hp.base c.property c'.property (by linarith) with h1 | h2
      · exact hL.compare hL' hs h1
      · exact (hL'.compare hL hs h2).symm

end Helper6
namespace Helper6
open Finset Filter Topology

section
variable {X : Type*} [TopologicalSpace X] {n : ℕ} {δ τ r : ℝ} {p : X → ℝ × ℝ}

theorem par_cont (hp : Continuous p) (d : Chord n) :
    Continuous fun z => parSign (p z) d := by
  unfold parSign
  fun_prop

theorem regionLabel_local (hp : Continuous p) {c : CutWall n} {z : X}
    (ha : ∀ d, IsCut c d → parSign (p z) d ≠ 0) :
    ∀ᶠ y in 𝓝 z, regionLabel c (parSign (p y)) = regionLabel c (parSign (p z)) := by
  have hh : ∀ᶠ y in 𝓝 z, ∀ d, IsCut c d → ∀ a, keeps d (parSign (p y) d) a ↔
      keeps d (parSign (p z) d) a := by
    refine eventually_all.mpr fun d => ?_
    by_cases hd : IsCut c d
    · have ht := (par_cont hp d).continuousAt (x := z)
      rcases lt_or_gt_of_ne (ha d hd) with h | h
      · filter_upwards [ht.eventually (gt_mem_nhds h)] with y hy _ a
        change parSign (p y) d < 0 at hy
        simp [keeps, h, hy, h.not_gt, hy.not_gt]
      · filter_upwards [ht.eventually (lt_mem_nhds h)] with y hy _ a
        change 0 < parSign (p y) d at hy
        simp [keeps, h, hy, h.not_gt, hy.not_gt]
    · exact Eventually.of_forall fun _ h => (hd h).elim
  filter_upwards [hh] with y hy
  ext a
  rw [mem_regionLabel, mem_regionLabel]
  exact ⟨fun h d hd => (hy d hd a).mp (h d hd), fun h d hd => (hy d hd a).mpr (h d hd)⟩

theorem closed_hits (hr : 0 < r) (hp : Continuous p) (c : CutWall n)
    (L : Finset (Fin (n + 1))) : IsClosed {z | Hits r c (parSign (p z)) L} := by
  refine isClosed_iff_frequently.mpr fun z hz => ?_
  change ∃ᶠ y in 𝓝 z, Hits r c (parSign (p y)) L at hz
  unfold Hits at hz
  rcases frequently_or_distrib.mp hz with h | h
  · have ha : ∀ d, IsCut c d → band r c ≤ |parSign (p z) d| := by
      intro d hd
      exact isClosed_iff_frequently.mp (isClosed_le continuous_const (par_cont hp d).abs) z
        (h.mono fun _ hy => hy.1 d hd)
    have he := regionLabel_local hp (c := c) (z := z) fun d hd =>
      abs_pos.mp ((band_pos hr c).trans_le (ha d hd))
    obtain ⟨y, hy, heq⟩ := (h.and_eventually he).exists
    exact Or.inl ⟨ha, hy.2.trans heq⟩
  · obtain ⟨d, hd⟩ := frequently_exists.mp h
    obtain ⟨y, hcut, _, heq⟩ := hd.exists
    exact Or.inr ⟨d, hcut, isClosed_iff_frequently.mp
      (isClosed_le (par_cont hp d).abs continuous_const) z (hd.mono fun _ hy => hy.2.1), heq⟩

theorem closed_labelAt (hr : 0 < r) (hp : Continuous p)
    {x : X → Fin (n - 1) → ℝ} (hx : Continuous x) (L : Finset (Fin (n + 1))) :
    IsClosed {z | LabelAt δ τ r (x z) (p z) L} := by
  refine isClosed_iff_frequently.mpr fun z hz => ?_
  change ∃ᶠ y in 𝓝 z, LabelAt δ τ r (x y) (p y) L at hz
  unfold LabelAt at hz
  rcases frequently_or_distrib.mp hz with h | h
  · obtain ⟨a, ha⟩ := frequently_exists.mp h
    obtain ⟨_, _, he⟩ := ha.exists
    exact Or.inl ⟨a, isClosed_iff_frequently.mp (isClosed_eq (par_cont hp (a,a)) continuous_const)
      z (ha.mono fun _ hy => hy.1), he⟩
  rcases frequently_or_distrib.mp h with h | h
  · obtain ⟨d, hd⟩ := frequently_exists.mp h
    obtain ⟨_, hb, _, he⟩ := hd.exists
    exact Or.inr (Or.inl ⟨d, hb, isClosed_iff_frequently.mp
      (isClosed_eq (par_cont hp d) continuous_const) z (hd.mono fun _ hy => hy.2.1), he⟩)
  · obtain ⟨c, hc⟩ := frequently_exists.mp h
    have hc' : Continuous fun y => ell δ (x y) c.1 := by unfold ell lam; fun_prop
    exact Or.inr (Or.inr ⟨c, isClosed_iff_frequently.mp (isClosed_eq hc' continuous_const)
      z (hc.mono fun _ hy => hy.1),
      isClosed_iff_frequently.mp (closed_hits hr hp c L) z (hc.mono fun _ hy => hy.2)⟩)
end

end Helper6
namespace Helper6
open Finset Filter Topology

abbrev Tile (n : ℕ) (δ τ : ℝ) :=
  {z : (Fin (n - 1) → ℝ) × ℝ × ℝ // OnTile (n := n) δ τ z.1 z.2}

abbrev TileTarget (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

variable {n : ℕ} {δ τ r : ℝ}

def TileFaces (r : ℝ) (z : Tile n δ τ) (L : Finset (Fin (n + 1))) : Prop :=
  LabelAt δ τ r z.val.1 z.val.2 L

def Respects (r : ℝ) (u : Tile n δ τ → TileTarget n) : Prop :=
  ∀ z L, TileFaces r z L → ∀ a, a ∉ L → (u z).val a = 0

theorem tile_common_colour (hn : 2 ≤ n) (h : CutScale n τ r) (hδ : 0 < δ)
    (hδ' : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) (z : Tile n δ τ) :
    ∃ a, ∀ L, TileFaces r z L → a ∈ L := by
  classical
  let F := univ.filter (TileFaces r z)
  by_cases hf : F.Nonempty
  · obtain ⟨L, hL, hmin⟩ := exists_min_image F Finset.card hf
    have hL' : LabelAt δ τ r z.val.1 z.val.2 L := (mem_filter.mp hL).2
    obtain ⟨a, ha⟩ := (hL'.good hn h z.property.panel).1
    refine ⟨a, fun L' h' => ?_⟩
    rcases hL'.compare h' h hδ hδ' z.property with h1 | h2
    · exact h1 ha
    · have he := eq_of_subset_of_card_le h2 (hmin L' (mem_filter.mpr ⟨mem_univ _, h'⟩))
      exact he.symm ▸ ha
  · exact ⟨0, fun L hL => (hf ⟨L, mem_filter.mpr ⟨mem_univ _, hL⟩⟩).elim⟩

end Helper6
namespace Helper6
open Finset
variable {n k : ℕ} {δ τ r : ℝ} {s : Chord n → ℝ} {c : CutWall n}

/-- A maximal flag of the boundary of the simplex, starting at colour zero. -/
def firstColours (n k : ℕ) := univ.filter fun a : Fin (n + 1) => a.val ≤ k

theorem first_mem {v : Fin (n + 1)} : v ∈ firstColours n k ↔ v.val ≤ k := by
  simp [firstColours]

theorem first_region (hn : 2 ≤ n) (h : CutPosition s r) (hk : k < n)
    (hh : Hits r c s (firstColours n k)) :
    2 ≤ k ∧ firstColours n k = regionLabel c s ∧
      (∀ d, IsCut c d → k ≤ d.1.val ∨ d.1.val = 0 ∧ k ≤ d.2.val) ∧
      ∃ A ∈ c.val, ∃ i ∈ A, i.val + 1 = k ∧ ∀ j ∈ A, k ≤ j.val + 1 := by
  obtain ⟨ha, he⟩ : (∀ d, IsCut c d → band r c ≤ |s d|) ∧ firstColours n k = regionLabel c s := by
    rcases hh with h1 | ⟨d, hd, _, he⟩
    · exact h1
    · have h1 : d.2.val ≤ k := first_mem.mp (by rw [he]; simp [ends])
      let v : Fin (n + 1) := ⟨d.1.val + 1, by have := hd.1; omega⟩
      have h2 : v ∈ firstColours n k := first_mem.mpr (by have := hd.1; dsimp [v]; omega)
      rw [he] at h2
      simp only [ends, mem_insert, mem_singleton, Fin.ext_iff, v] at h2
      have := hd.1
      omega
  have hk2 : 2 ≤ k := by
    obtain ⟨d, hlen, hd⟩ := regionLabel_pair hn h c
    have : d.2.val ≤ k := first_mem.mp (by rw [he]; exact hd (by simp [ends]))
    omega
  have hg : ∀ d, IsCut c d → s d ≠ 0 := fun d hd =>
    abs_pos.mp ((band_pos h.pos c).trans_le (ha d hd))
  have hkeep : ∀ d, IsCut c d → ∀ a : Fin (n + 1), a.val ≤ k → keeps d (s d) a :=
    fun d hd a ha => mem_regionLabel.mp (show a ∈ regionLabel c s by rw [← he]; exact first_mem.mpr ha) d hd
  have hneg : ∀ d, IsCut c d → s d < 0 → d.1.val = 0 ∧ k ≤ d.2.val := by
    intro d hd ht
    have h1 : d.1.val ≤ 0 := ((hkeep d hd ⟨0, by omega⟩ (Nat.zero_le _)).1 ht).1
    have h2 : k ≤ d.2.val := ((hkeep d hd ⟨k, by omega⟩ le_rfl).1 ht).2
    omega
  have hpos : ∀ d, IsCut c d → 0 < s d → k ≤ d.1.val := by
    intro d hd ht
    by_contra! hlt
    have hu := (hkeep d hd ⟨d.1.val + 1, by omega⟩ hlt).2 ht
    change d.1.val + 1 ≤ d.1.val ∨ d.2.val ≤ d.1.val + 1 at hu
    have := hd.1
    omega
  refine ⟨hk2, he, ?_, ?_⟩
  · intro d hd
    exact (lt_or_gt_of_ne (hg d hd)).elim (fun h => Or.inr (hneg d hd h))
      (fun h => Or.inl (hpos d hd h))
  classical
  let T := univ.filter fun d => IsCut c d ∧ s d < 0
  have ht : T.Nonempty := by
    by_contra hnone
    let a : Fin (n + 1) := ⟨n, by omega⟩
    have hm : a ∈ regionLabel c s := mem_regionLabel.mpr fun d hd =>
      ⟨fun hs => (hnone ⟨d, mem_filter.mpr ⟨mem_univ _, hd, hs⟩⟩).elim,
       fun _ => Or.inr (Nat.le_of_lt_succ d.2.isLt)⟩
    rw [← he] at hm
    exact hk.not_ge (first_mem.mp hm)
  obtain ⟨d, hd, hdmin⟩ := exists_min_image T (fun d => d.2.val) ht
  obtain ⟨hdc, hdn⟩ := (mem_filter.mp hd).2
  obtain ⟨hd0, hdk⟩ := hneg d hdc hdn
  have hm : d.2 ∈ regionLabel c s := by
    refine mem_regionLabel.mpr fun e hec => ⟨fun ht => ?_, fun ht => ?_⟩
    · have := (hneg e hec ht).1
      exact ⟨by omega, hdmin e (mem_filter.mpr ⟨mem_univ _, hec, ht⟩)⟩
    · have := hpos e hec ht
      have hde := cuts_uncrossed hdc hec
      unfold Uncrossed at hde
      omega
  rw [← he] at hm
  have hd2 := le_antisymm (first_mem.mp hm) hdk
  obtain ⟨_, A, hA, hg⟩ := hdc
  rcases hg.right with h0 | hn' | ⟨i, hi, heq⟩
  · omega
  · omega
  refine ⟨A, hA, i, hi, heq.trans hd2, fun j hj => ?_⟩
  have hs := hg.skip ⟨j.val + 1, by omega⟩ (Or.inr (Or.inr ⟨j, hj, rfl⟩))
  change ¬ (d.1.val < j.val + 1 ∧ j.val + 1 < d.2.val) at hs
  omega

end Helper6
namespace Helper6
open Finset
variable {n k : ℕ} {δ τ r : ℝ} {x : Fin (n - 1) → ℝ} {p : ℝ × ℝ} {c : CutWall n}

def tailSet (n k : ℕ) := univ.filter fun i : Fin (n - 1) => k ≤ i.val + 1

def tailChain (n k : ℕ) := (Ico k n).image (tailSet n)

theorem mem_tailSet {i : Fin (n - 1)} : i ∈ tailSet n k ↔ k ≤ i.val + 1 := by
  simp [tailSet]

theorem mem_tailChain {A : Finset (Fin (n - 1))} :
    A ∈ tailChain n k ↔ ∃ j, k ≤ j ∧ j < n ∧ tailSet n j = A := by
  simp only [tailChain, mem_image, mem_Ico, and_assoc]

def FullFlag (δ τ r : ℝ) (x : Fin (n - 1) → ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ k, k < n → LabelAt δ τ r x p (firstColours n k)

theorem first_singleton {a : Fin (n + 1)} (hk : k < n) (he : firstColours n k = {a}) :
    k = 0 ∧ a.val = 0 := by
  have hh : ∀ j, j ≤ k → j = a.val := by
    intro j hj
    let v : Fin (n + 1) := ⟨j, by omega⟩
    have hv : v ∈ firstColours n k := first_mem.mpr hj
    rw [he, mem_singleton] at hv
    exact congrArg Fin.val hv
  have h0 := hh 0 (Nat.zero_le _)
  have hk' := hh k le_rfl
  omega

theorem first_side {d : Chord n} (hk : k < n) (hd : IsBorder d)
    (he : firstColours n k = ends d) : k = 1 ∧ d.1.val = 0 ∧ d.2.val = 1 := by
  have hh : ∀ j, j ≤ k → j = d.1.val ∨ j = d.2.val := by
    intro j hj
    let v : Fin (n + 1) := ⟨j, by omega⟩
    have hv : v ∈ firstColours n k := first_mem.mpr hj
    rw [he] at hv
    simpa only [ends, mem_insert, mem_singleton, Fin.ext_iff, v] using hv
  have h0 := hh 0 (Nat.zero_le _)
  have hk' := hh k le_rfl
  have hi : d.2.val ≤ k := first_mem.mp (by rw [he]; simp [ends])
  unfold IsBorder at hd
  omega

theorem FullFlag.panel (hf : FullFlag (n := n) δ τ r x p) (hn : 2 ≤ n)
    (h : CutScale n τ r) (hp : InPanel n τ p) : p = (τ,τ) := by
  have hs := hp.position h
  have h0 : p.2 = τ := by
    rcases hf 0 (by omega) with ⟨a, ha, he⟩ | ⟨d, hd, _, he⟩ | ⟨c, _, hc⟩
    · have := (first_singleton (by omega) he).2
      simpa [parSign, this] using ha
    · have := (first_side (by omega) hd he).1
      omega
    · have := (first_region hn hs (by omega) hc).1
      omega
  rcases hf 1 (by omega) with ⟨a, _, he⟩ | ⟨d, hd, hd0, he⟩ | ⟨c, _, hc⟩
  · have := (first_singleton (by omega) he).1
    omega
  · obtain ⟨_, h1, h2⟩ := first_side (by omega) hd he
    simp [parSign, h1, h2] at hd0
    exact Prod.ext (by change p.1 = τ; linarith) h0
  · have := (first_region hn hs (by omega) hc).1
    omega

theorem FullFlag.wall (hf : FullFlag (n := n) δ τ r x p) (hk : 2 ≤ k) (hkn : k < n) :
    ∃ c : CutWall n, ell δ x c.1 = 0 ∧ Hits r c (parSign p) (firstColours n k) := by
  rcases hf k hkn with ⟨a, _, he⟩ | ⟨d, hd, _, he⟩ | hh
  · have := (first_singleton hkn he).1
    omega
  · have := (first_side hkn hd he).1
    omega
  · exact hh

/-- The minimum marked elements determine the entire chain. -/
theorem tailChain_forced
    (hcuts : ∀ d, IsCut c d → k ≤ d.1.val ∨ d.1.val = 0 ∧ k ≤ d.2.val)
    (hmin : ∀ j, k ≤ j → j < n →
      ∃ A ∈ c.val, ∃ i ∈ A, i.val + 1 = j ∧ ∀ l ∈ A, j ≤ l.val + 1) :
    c.val = tailChain n k := by
  have hup : ∀ A ∈ c.val, ∀ i ∈ A, ∀ l : Fin (n - 1),
      i.val < l.val → k ≤ l.val + 1 → l ∈ A := by
    intro A hA i hi l hlt hkl
    obtain ⟨B, hB, b, hb, hb', hsmall⟩ := hmin (l.val + 1) hkl (by omega)
    have hbl : b = l := by omega
    rcases c.property.chain A hA B hB with h | h
    · have := hsmall i (h hi)
      omega
    · exact h (hbl ▸ hb)
  have hlo : ∀ A ∈ c.val, ∀ i ∈ A, k ≤ i.val + 1 := by
    intro A hA i hi
    by_contra! hlt
    have hne : ∃ l, l ∉ A := by
      by_contra! hall
      exact (c.property.proper A hA).2 (eq_univ_of_forall hall)
    obtain ⟨l, hl⟩ := hne
    have hkl : l.val + 1 < k := lt_of_not_ge fun hu => hl (hup A hA i hi l (by omega) hu)
    obtain ⟨d, hd, hleft, hright, hg⟩ := cut_of_missing hA hl
    have h := hcuts d hd
    have hs := hg.skip ⟨i.val + 1, by omega⟩ (Or.inr (Or.inr ⟨i, hi, rfl⟩))
    change ¬ (d.1.val < i.val + 1 ∧ i.val + 1 < d.2.val) at hs
    omega
  have heq : ∀ A ∈ c.val, ∀ i ∈ A, (∀ l ∈ A, i.val ≤ l.val) → tailSet n (i.val + 1) = A := by
    intro A hA i hi him
    ext l
    rw [mem_tailSet]
    constructor
    · intro hle
      by_cases h : i = l
      · exact h ▸ hi
      · have := hlo A hA i hi
        exact hup A hA i hi l (by omega) (by omega)
    · intro hl
      exact Nat.succ_le_succ (him l hl)
  ext A
  rw [mem_tailChain]
  constructor
  · intro hA
    obtain ⟨i, hi, him⟩ := exists_min_image A Fin.val (c.property.proper A hA).1
    exact ⟨i.val + 1, hlo A hA i hi, by omega, heq A hA i hi him⟩
  · rintro ⟨j, hj, hjn, rfl⟩
    obtain ⟨B, hB, i, hi, hji, hm⟩ := hmin j hj hjn
    have he := heq B hB i hi (fun l hl => by have := hm l hl; omega)
    rw [← hji, he]
    exact hB

theorem FullFlag.forces (hf : FullFlag (n := n) δ τ r x p) (h : CutScale n τ r)
    (hδ : 0 < δ) (hδ' : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1)
    (hp : OnTile (n := n) δ τ x p) (hk : 2 ≤ k) (hkn : k < n) (hc : ell δ x c.1 = 0)
    (hh : Hits r c (parSign p) (firstColours n k)) : c.val = tailChain n k := by
  have hn : 2 ≤ n := by omega
  obtain ⟨_, he, hd, _⟩ := first_region hn (hp.panel.position h) hkn hh
  refine tailChain_forced hd ?_
  intro j hj hjn
  obtain ⟨c', hc', hh'⟩ := hf.wall (hk.trans hj) hjn
  obtain ⟨_, he', _, A, hA, i, hi, hi', hmin⟩ := first_region hn (hp.panel.position h) hjn hh'
  by_cases hkj : k = j
  · rw [← hkj]
    exact (first_region hn (hp.panel.position h) hkn hh).2.2.2
  rcases near_nested hδ hδ' hp.total hp.base c.property c'.property (by linarith) with h1 | h2
  · have hsub : firstColours n j ⊆ firstColours n k := by
      rw [he, he']
      exact regionLabel_anti h1
    let a : Fin (n + 1) := ⟨j, by omega⟩
    have : j ≤ k := first_mem.mp (hsub (show a ∈ firstColours n j from first_mem.mpr le_rfl))
    omega
  · exact ⟨A, h2 hA, i, hi, hi', hmin⟩

end Helper6
namespace Helper6
open Finset

/-- A sharp bound off a complete chain. Insert the last missing element
and use the modular defect against the corresponding member of the chain. -/
theorem chain_bound {α : Type*} [DecidableEq α] {m n : ℕ} (hm : m ≤ n)
    (T : ℕ → Finset α) (hT : T n = ∅) (hmn : ∀ j, m ≤ j → j < n → T j ⊆ T m)
    (hstep : ∀ j, m ≤ j → j < n → ∃ i, T j = insert i (T (j + 1)))
    (f : Finset α → ℝ) {g : ℝ} (hg : 0 ≤ g)
    (hF : ∀ j, m ≤ j → j ≤ n → 0 ≤ f (T j) ∧ f (T j) ≤ g)
    (hdef : ∀ A B, ¬A ⊆ B → ¬B ⊆ A → f (A ∪ B) + f (A ∩ B) + 2*g ≤ f A + f B)
    (A : Finset α) (hA : A ⊆ T m) :
    0 ≤ f A ∧ (f A < g → ∃ j, m ≤ j ∧ j ≤ n ∧ A = T j) := by
  refine strongDownwardInductionOn (p := fun B => B ⊆ T m →
      0 ≤ f B ∧ (f B < g → ∃ j, m ≤ j ∧ j ≤ n ∧ B = T j))
      (n := (T m).card) A ?_ (card_le_card hA) hA
  · intro B ih _ hB
    classical
    by_cases he : ∃ j, m ≤ j ∧ j ≤ n ∧ B = T j
    · obtain ⟨j, hj, hjn, rfl⟩ := he
      exact ⟨(hF j hj hjn).1, fun _ => ⟨j, hj, hjn, rfl⟩⟩
    let S := (Icc m n).filter fun j => ¬T j ⊆ B
    have hS : S.Nonempty := ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hm⟩,
      fun h => he ⟨m, le_rfl, hm, Subset.antisymm hB h⟩⟩⟩
    obtain ⟨j, hj, hjmax⟩ := exists_max_image S id hS
    obtain ⟨hj', hmiss⟩ := mem_filter.mp hj
    obtain ⟨hmj, hjn⟩ := mem_Icc.mp hj'
    have hjlt : j < n := lt_of_le_of_ne hjn fun h => hmiss (by rw [h, hT]; exact empty_subset _)
    have hnext : T (j+1) ⊆ B := by
      by_contra h
      have : j+1 ≤ j := hjmax (j+1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hjlt⟩, h⟩)
      omega
    obtain ⟨i, hstep'⟩ := hstep j hmj hjlt
    have hi : i ∉ B := fun h => hmiss (by rw [hstep']; exact insert_subset h hnext)
    have hint : B ∩ T j = T (j+1) := by
      rw [hstep']
      ext a
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨ha, rfl | hb⟩
        · exact (hi ha).elim
        · exact hb
      · exact fun ha => ⟨hnext ha, Or.inr ha⟩
    have hbad : ¬B ⊆ T j := fun h => he ⟨j+1, by omega, hjlt,
      by rw [← hint, inter_eq_left.mpr h]⟩
    have hu : B ∪ T j ⊆ T m := union_subset hB (hmn j hmj hjlt)
    have hu' : B ⊂ B ∪ T j := ⟨subset_union_left, fun h => hmiss (subset_union_right.trans h)⟩
    have h1 := (ih (card_le_card hu) hu' hu).1
    have h2 := hdef B (T j) hbad hmiss
    rw [hint] at h2
    have hb : g ≤ f B := by
      linarith only [h1, h2, (hF j hmj hjn).2, (hF (j+1) (by omega) hjlt).1]
    exact ⟨hg.trans hb, fun h => (h.not_ge hb).elim⟩

end Helper6
namespace Helper6
open Finset
variable {n k j : ℕ} {δ : ℝ} {x y : Fin (n - 1) → ℝ}

theorem tailSet_one (n : ℕ) : tailSet n 1 = univ :=
  eq_univ_of_forall fun i => mem_tailSet.mpr (Nat.succ_pos i.val)

theorem tailSet_last (n : ℕ) : tailSet n n = ∅ := by
  ext i
  simp only [mem_tailSet, notMem_empty, iff_false]
  omega

theorem tailChain_last (n : ℕ) : tailChain n n = ∅ := by simp [tailChain]

theorem tailSet_anti (h : k ≤ j) : tailSet n j ⊆ tailSet n k :=
  fun _ hi => mem_tailSet.mpr (h.trans (mem_tailSet.mp hi))

theorem tailChain_anti (h : k ≤ j) : tailChain n j ⊆ tailChain n k := by
  intro A hA
  obtain ⟨i, hi, hin, rfl⟩ := mem_tailChain.mp hA
  exact mem_tailChain.mpr ⟨i, h.trans hi, hin, rfl⟩

theorem tailSet_nonempty (hk : 1 ≤ k) (hkn : k < n) : (tailSet n k).Nonempty :=
  ⟨⟨k-1, by omega⟩, mem_tailSet.mpr (show k ≤ k - 1 + 1 by omega)⟩

theorem tailSet_proper (hk : 2 ≤ k) (hkn : k < n) : tailSet n k ≠ univ := by
  intro he
  let i : Fin (n-1) := ⟨0, by omega⟩
  have : k ≤ 0 + 1 := mem_tailSet.mp (show i ∈ tailSet n k by rw [he]; exact mem_univ _)
  omega

theorem tailSet_step {i : Fin (n-1)} (hi : i.val + 1 = k) :
    tailSet n k = insert i (tailSet n (k+1)) := by
  ext l
  rw [mem_insert, mem_tailSet, mem_tailSet]
  omega

theorem tailChain_step (hkn : k < n) :
    tailChain n k = insert (tailSet n k) (tailChain n (k+1)) := by
  ext A
  rw [mem_insert, mem_tailChain, mem_tailChain]
  constructor
  · rintro ⟨j, hj, hjn, rfl⟩
    rcases eq_or_lt_of_le hj with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨j, h, hjn, rfl⟩
  · rintro (rfl | ⟨j, hj, hjn, rfl⟩)
    · exact ⟨k, le_rfl, hkn, rfl⟩
    · exact ⟨j, by omega, hjn, rfl⟩

theorem tailSet_not_next (hk : 1 ≤ k) (hkn : k < n) :
    tailSet n k ∉ tailChain n (k+1) := by
  intro h
  obtain ⟨j, hj, _, he⟩ := mem_tailChain.mp h
  let i : Fin (n-1) := ⟨k-1, by omega⟩
  have hi : i ∈ tailSet n k := mem_tailSet.mpr (show k ≤ k - 1 + 1 by omega)
  rw [← he, mem_tailSet] at hi
  change j ≤ k-1+1 at hi
  omega

theorem tailChain_wall (hk : 2 ≤ k) (hkn : k < n) : IsWall (tailChain n k) := by
  refine ⟨⟨_, mem_tailChain.mpr ⟨k, le_rfl, hkn, rfl⟩⟩, ?_, ?_⟩
  · intro A hA B hB
    obtain ⟨i, _, _, rfl⟩ := mem_tailChain.mp hA
    obtain ⟨j, _, _, rfl⟩ := mem_tailChain.mp hB
    exact (le_total j i).imp tailSet_anti tailSet_anti
  · intro A hA
    obtain ⟨i, hi, hin, rfl⟩ := mem_tailChain.mp hA
    exact ⟨tailSet_nonempty (by omega) hin, tailSet_proper (by omega) hin⟩

def TailPoint (δ : ℝ) (x : Fin (n - 1) → ℝ) : Prop :=
  lam x univ = 0 ∧ ∀ k, 2 ≤ k → k ≤ n → ell δ x (tailChain n k) = 0

theorem tailPoint_exists (hn : 2 ≤ n) (δ : ℝ) : ∃ x, TailPoint (n := n) δ x := by
  let C := (Ico 2 n).image (tailChain n)
  obtain ⟨b, hb⟩ := chain_solve (fun c => δ * (c.card : ℝ)^2) C (by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
    exact (tailChain_wall (mem_Ico.mp hj).1 (mem_Ico.mp hj).2).ne) (by
    intro c hc d hd
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    obtain ⟨j, _, rfl⟩ := mem_image.mp hd
    exact (le_total j i).imp tailChain_anti tailChain_anti)
  let a := fun A : Finset (Fin (n-1)) => (A.card : ℝ)^2 + if A = univ then 0 else b A
  obtain ⟨x, hx⟩ := chain_solve a (tailChain n 1) (by
    intro A hA
    obtain ⟨i, hi, hin, rfl⟩ := mem_tailChain.mp hA
    exact tailSet_nonempty hi hin) (by
    intro A hA B hB
    obtain ⟨i, _, _, rfl⟩ := mem_tailChain.mp hA
    obtain ⟨j, _, _, rfl⟩ := mem_tailChain.mp hB
    exact (le_total j i).imp tailSet_anti tailSet_anti)
  refine ⟨x, ?_, ?_⟩
  · have hu : univ ∈ tailChain n 1 := mem_tailChain.mpr ⟨1, le_rfl, hn, tailSet_one _⟩
    simp [lam, hx _ hu, a]
  · intro j hj hjn
    rcases eq_or_lt_of_le hjn with rfl | hjlt
    · simp [tailChain_last, ell]
    have hmem : tailChain n j ∈ C := mem_image.mpr ⟨j, mem_Ico.mpr ⟨hj, hjlt⟩, rfl⟩
    apply sub_eq_zero.mpr
    rw [← hb _ hmem]
    refine sum_congr rfl fun A hA => ?_
    have hne := ((tailChain_wall hj hjlt).proper A hA).2
    have ha := hx A (tailChain_anti (show 1 ≤ j by omega) hA)
    simp [lam, ha, a, hne]

theorem TailPoint.diff (hx : TailPoint (n := n) δ x) (hk : 2 ≤ k) (hkn : k < n) :
    lam x (tailSet n k) =
      δ * ((tailChain n k).card : ℝ)^2 - δ * ((tailChain n (k+1)).card : ℝ)^2 := by
  have h1 := hx.2 k hk hkn.le
  have h2 := hx.2 (k+1) (by omega) hkn
  unfold ell at h1 h2
  have hs : ∑ A ∈ tailChain n k, lam x A =
      lam x (tailSet n k) + ∑ A ∈ tailChain n (k+1), lam x A := by
    rw [tailChain_step hkn, sum_insert (tailSet_not_next (by omega) hkn)]
  linarith only [hs, h1, h2]

theorem TailPoint.unique (hx : TailPoint (n := n) δ x) (hy : TailPoint (n := n) δ y) :
    x = y := by
  have hs : ∀ j, 1 ≤ j → j ≤ n → ∑ i ∈ tailSet n j, x i = ∑ i ∈ tailSet n j, y i := by
    intro j hj hjn
    suffices he : lam x (tailSet n j) = lam y (tailSet n j) from by
      unfold lam at he
      linarith only [he]
    by_cases h : j = 1
    · rw [h, tailSet_one, hx.1, hy.1]
    rcases eq_or_lt_of_le hjn with rfl | hjlt
    · simp [tailSet_last, lam]
    · rw [hx.diff (by omega) hjlt, hy.diff (by omega) hjlt]
  funext i
  have h1 := hs (i.val+1) (by omega) (by omega)
  have h2 := hs (i.val+1+1) (by omega) (by omega)
  have hi : i ∉ tailSet n (i.val+1+1) := by rw [mem_tailSet]; omega
  rw [tailSet_step (i := i) rfl, sum_insert hi, sum_insert hi, h2] at h1
  exact add_right_cancel h1

end Helper6
namespace Helper6
open Finset
variable {n k : ℕ} {δ : ℝ} {x : Fin (n - 1) → ℝ}

theorem wall_small {α : Type} [Fintype α] [DecidableEq α] (hδ : 0 < δ)
    (hδ' : δ * (1 + (Fintype.card α : ℝ) ^ 2) ≤ 1) {c : Finset (Finset α)} (hc : IsWall c) :
    δ * (c.card : ℝ)^2 < 1 := by
  have hle : (c.card : ℝ) ≤ Fintype.card α := by exact_mod_cast hc.card_le
  have hlt : (c.card : ℝ)^2 < 1 + (Fintype.card α : ℝ)^2 := by
    have : (c.card : ℝ)^2 ≤ (Fintype.card α : ℝ)^2 := by gcongr
    linarith
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hδ) hδ'

theorem TailPoint.bounds (hx : TailPoint (n := n) δ x) (hn : 2 ≤ n)
    (hδ : 0 < δ) (hδ' : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1)
    (A : Finset (Fin (n-1))) :
    0 ≤ lam x A ∧ (lam x A < 1 → ∃ j, 1 ≤ j ∧ j ≤ n ∧ A = tailSet n j) := by
  refine chain_bound (m := 1) (n := n) (by omega) (tailSet n) (tailSet_last _)
    (fun _ hj _ => tailSet_anti hj) ?_ (lam x) zero_le_one ?_ ?_ A (by rw [tailSet_one]; exact subset_univ _)
  · intro j hj hjn
    let i : Fin (n-1) := ⟨j-1, by omega⟩
    exact ⟨i, tailSet_step (show j-1+1 = j by omega)⟩
  · intro j hj hjn
    by_cases h : j = 1
    · rw [h, tailSet_one, hx.1]
      exact ⟨le_rfl, zero_le_one⟩
    rcases eq_or_lt_of_le hjn with rfl | hjlt
    · simp [tailSet_last, lam]
    have hj2 : 2 ≤ j := by omega
    rw [hx.diff hj2 hjlt]
    constructor
    · apply sub_nonneg.mpr
      have hc := card_le_card (tailChain_anti (n := n) (Nat.le_succ j))
      gcongr
    · exact (sub_le_self _ (by positivity)).trans
        (wall_small hδ hδ' (tailChain_wall hj2 hjlt)).le
  · intro B C hb hc
    rw [lam_add x B C]
    have := one_le_mul_of_one_le_of_one_le
      (one_le_card_sdiff hb) (one_le_card_sdiff hc)
    linarith

theorem TailPoint.feasible (hx : TailPoint (n := n) δ x) (hn : 2 ≤ n)
    (hδ : 0 < δ) (hδ' : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1)
    (c : Finset (Finset (Fin (n-1)))) (hc : IsWall c) :
    0 ≤ ell δ x c ∧ (ell δ x c = 0 → ∃ j, 2 ≤ j ∧ j < n ∧ c = tailChain n j) := by
  by_cases h : c ⊆ tailChain n 2
  · have hb := chain_bound hn (tailChain n) (tailChain_last _) (fun _ hj _ => tailChain_anti hj)
      (fun j _ hjn => ⟨tailSet n j, tailChain_step hjn⟩) (ell δ x) hδ.le (by
        intro j hj hjn
        rw [hx.2 j hj hjn]
        exact ⟨le_rfl, hδ.le⟩) (by
        intro A B ha hb
        rw [ell_add δ x A B]
        have ht := one_le_mul_of_one_le_of_one_le (one_le_card_sdiff ha) (one_le_card_sdiff hb)
        linarith only [mul_le_mul_of_nonneg_left ht hδ.le]) c h
    refine ⟨hb.1, fun he => ?_⟩
    obtain ⟨j, hj, hjn, hh⟩ := hb.2 (he.trans_lt hδ)
    refine ⟨j, hj, lt_of_le_of_ne hjn ?_, hh⟩
    intro hj'
    rw [hj', tailChain_last] at hh
    exact hc.ne.ne_empty hh
  · have hbig : 1 ≤ ∑ A ∈ c, lam x A := by
      by_contra! hsum
      apply h
      intro A hA
      have hle : lam x A ≤ ∑ B ∈ c, lam x B :=
        single_le_sum (fun B _ => (hx.bounds hn hδ hδ' B).1) hA
      obtain ⟨j, hj, hjn, he⟩ := (hx.bounds hn hδ hδ' A).2 (hle.trans_lt hsum)
      have hh := hc.proper A hA
      have hj1 : j ≠ 1 := fun h => hh.2 (by rw [he, h, tailSet_one])
      have hj2 : j ≠ n := fun h => hh.1.ne_empty (by rw [he, h, tailSet_last])
      exact mem_tailChain.mpr ⟨j, by omega, by omega, he.symm⟩
    have hpos : 0 < ell δ x c := sub_pos.mpr ((wall_small hδ hδ' hc).trans_le hbig)
    exact ⟨hpos.le, fun he => (hpos.ne' he).elim⟩

end Helper6
namespace Helper6
open Finset
variable {n k : ℕ} {δ τ r : ℝ} {x : Fin (n - 1) → ℝ} {c : CutWall n} {d : Chord n}

theorem corner_panel (hn : 2 ≤ n) (h : CutScale n τ r) : InPanel n τ (τ,τ) := by
  let d : Chord n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have h0 : parSign (τ,τ) d = 0 := by simp [parSign, d]
  apply (par_clip h (d := d) (by exact Nat.zero_lt_one)
    (by rw [h0, abs_zero]; exact h.pos.le) (Or.inl h0)).mpr
  simp [parSign, d]
  linarith [h.tiny]

theorem tail_cut (he : c.val = tailChain n k) (hk : 2 ≤ k) (hd : IsCut c d) :
    d.1.val = 0 ∧ k ≤ d.2.val := by
  obtain ⟨hlen, A, hA, hg⟩ := hd
  rw [he] at hA
  obtain ⟨j, hj, hjn, rfl⟩ := mem_tailChain.mp hA
  have h0 : d.1.val = 0 := by
    rcases hg.left with ha | ha | ⟨i, hi, hia⟩
    · exact ha
    · omega
    · have hji := mem_tailSet.mp hi
      let l : Fin (n-1) := ⟨i.val+1, by omega⟩
      have hl : l ∈ tailSet n j := mem_tailSet.mpr (show j ≤ i.val+1+1 by omega)
      have hs := hg.skip ⟨l.val+1, by omega⟩ (Or.inr (Or.inr ⟨l, hl, rfl⟩))
      change ¬ (d.1.val < i.val+1+1 ∧ i.val+1+1 < d.2.val) at hs
      omega
  refine ⟨h0, ?_⟩
  rcases hg.right with ha | ha | ⟨i, hi, hia⟩
  · omega
  · omega
  · have := mem_tailSet.mp hi
    omega

theorem tail_start (he : c.val = tailChain n k) (hk : 2 ≤ k) (hkn : k < n) :
    ∃ d, IsCut c d ∧ d.2.val = k := by
  let i : Fin (n-1) := ⟨k-1, by omega⟩
  have hi : i.val + 1 = k := by change k-1+1=k; omega
  have hm : i ∈ tailSet n k := mem_tailSet.mpr hi.ge
  have hA : tailSet n k ∈ c.val := by rw [he]; exact mem_tailChain.mpr ⟨k, le_rfl, hkn, rfl⟩
  let d : Chord n := (⟨0, by omega⟩, ⟨k, by omega⟩)
  refine ⟨d, ⟨show 0+1 < k by omega, tailSet n k, hA,
    ⟨Or.inl rfl, Or.inr (Or.inr ⟨i, hm, hi⟩), ?_⟩⟩, rfl⟩
  intro v hv hs
  change 0 < v.val ∧ v.val < k at hs
  rcases hv with hv | hv | ⟨l, hl, hle⟩
  · omega
  · omega
  · have := mem_tailSet.mp hl
    omega

theorem hits_tail_iff (h : CutScale n τ r) (he : c.val = tailChain n k)
    (hk : 2 ≤ k) (hkn : k < n) {L : Finset (Fin (n + 1))} :
    Hits r c (parSign (τ,τ)) L ↔ L = firstColours n k := by
  have hs : ∀ d, IsCut c d → parSign (τ,τ) d < -r := by
    intro d hd
    obtain ⟨h0, h1⟩ := tail_cut he hk hd
    have h2 : (2 : ℝ) ≤ d.2.val := by exact_mod_cast hk.trans h1
    simp only [parSign, h0, Nat.cast_zero, zero_add, zero_mul, add_zero]
    linarith only [h.lt, mul_le_mul_of_nonneg_right h2 (h.pos.trans h.lt).le]
  have hn : ∀ d, IsCut c d → parSign (τ,τ) d < 0 :=
    fun d hd => (hs d hd).trans (neg_neg_of_pos h.pos)
  have ha : ∀ d, IsCut c d → band r c < |parSign (τ,τ) d| := by
    intro d hd
    rw [abs_of_neg (hn d hd)]
    exact (band_le h.pos c).trans_lt (by linarith only [hs d hd])
  have hlabel : regionLabel c (parSign (τ,τ)) = firstColours n k := by
    ext a
    rw [mem_regionLabel, first_mem]
    constructor
    · intro hall
      obtain ⟨d, hd, hdk⟩ := tail_start he hk hkn
      rw [← hdk]
      exact ((hall d hd).1 (hn d hd)).2
    · intro hle d hd
      obtain ⟨hd0, hd2⟩ := tail_cut he hk hd
      exact ⟨fun _ => ⟨by omega, hle.trans hd2⟩, fun hpos => ((hn d hd).not_ge hpos.le).elim⟩
  constructor
  · rintro (⟨_, hL⟩ | ⟨d, hd, ht, _⟩)
    · exact hL.trans hlabel
    · exact ((ha d hd).not_ge ht).elim
  · intro hL
    exact Or.inl ⟨fun d hd => (ha d hd).le, hL.trans hlabel.symm⟩

theorem TailPoint.flag (hx : TailPoint (n := n) δ x) (hn : 2 ≤ n) (h : CutScale n τ r) :
    FullFlag (n := n) δ τ r x (τ,τ) := by
  intro j hj
  by_cases h0 : j = 0
  · let a : Fin (n+1) := ⟨0, by omega⟩
    refine Or.inl ⟨a, by simp [parSign, a], ?_⟩
    ext i
    rw [first_mem, mem_singleton, Fin.ext_iff]
    change i.val ≤ j ↔ i.val = 0
    omega
  by_cases h1 : j = 1
  · let d : Chord n := (⟨0, by omega⟩, ⟨1, by omega⟩)
    refine Or.inr (Or.inl ⟨d, ⟨Nat.zero_lt_one, Or.inl rfl⟩, by simp [parSign, d], ?_⟩)
    ext i
    simp only [first_mem, ends, mem_insert, mem_singleton, Fin.ext_iff, d]
    omega
  have hj2 : 2 ≤ j := by omega
  let c : CutWall n := ⟨tailChain n j, tailChain_wall hj2 hj⟩
  exact Or.inr (Or.inr ⟨c, hx.2 j hj2 hj.le, (hits_tail_iff h (c := c) rfl hj2 hj).mpr rfl⟩)

theorem FullFlag.tail {p : ℝ × ℝ} (hf : FullFlag (n := n) δ τ r x p)
    (hp : OnTile (n := n) δ τ x p) (h : CutScale n τ r)
    (hδ : 0 < δ) (hδ' : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) :
    TailPoint (n := n) δ x := by
  refine ⟨hp.total, fun k hk hkn => ?_⟩
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp [tailChain_last, ell]
  obtain ⟨c, hc, hh⟩ := hf.wall hk hlt
  rw [← hf.forces h hδ hδ' hp hk hlt hc hh]
  exact hc

/-- The standard maximal flag in the target boundary has exactly one
preimage in the labelled tile. -/
theorem unique_flag (hn : 2 ≤ n) (h : CutScale n τ r)
    (hδ : 0 < δ) (hδ' : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) :
    ∃! z : Tile n δ τ, ∀ k, k < n → TileFaces r z (firstColours n k) := by
  obtain ⟨x, hx⟩ := tailPoint_exists hn δ
  let z : Tile n δ τ := ⟨(x, (τ,τ)),
    hx.1, fun c hc => (hx.feasible hn hδ hδ' c hc).1, corner_panel hn h⟩
  refine ⟨z, hx.flag hn h, ?_⟩
  intro y hy
  have hf : FullFlag (n := n) δ τ r y.val.1 y.val.2 := hy
  exact Subtype.ext (Prod.ext ((hf.tail y.property h hδ hδ').unique hx)
    (hf.panel hn h y.property.panel))

end Helper6
namespace Helper6
open Finset

abbrev TileAmbient (n : ℕ) := (Fin (n-1) → ℝ) × ℝ × ℝ
variable {n : ℕ} {δ τ r : ℝ}

/-- Defining equations of the facets through the flag point in increasing
order of their labels. -/
noncomputable def flagValue (δ τ : ℝ) (z : TileAmbient n) (k : ℕ) : ℝ :=
  if k = 0 then z.2.2 - τ else if k = 1 then z.2.2 - z.2.1 else ell δ z.1 (tailChain n k)

noncomputable def flagChart (δ τ : ℝ) (z : TileAmbient n) : ℝ × (Fin n → ℝ) :=
  (lam z.1 univ, fun k => flagValue (n := n) δ τ z k.val)

noncomputable def flagLinear (n : ℕ) : TileAmbient n →ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toFun z := (∑ i, z.1 i, fun k => if k.val = 0 then z.2.2 else
    if k.val = 1 then z.2.2 - z.2.1 else ∑ A ∈ tailChain n k.val, ∑ i ∈ A, z.1 i)
  map_add' x y := by
    apply Prod.ext
    · simp [sum_add_distrib]
    · funext k
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
      split_ifs <;> ring
  map_smul' a x := by
    apply Prod.ext
    · simp [mul_sum]
    · funext k
      simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [mul_sum, mul_sub]

theorem flagChart_add (δ τ : ℝ) (z w : TileAmbient n) :
    flagChart (n := n) δ τ (z+w) = flagChart (n := n) δ τ z + flagLinear n w := by
  have h : ∀ A, lam (z.1+w.1) A = lam z.1 A + ∑ i ∈ A, w.1 i := by
    intro A
    simp only [lam, Pi.add_apply, sum_add_distrib]
    ring
  apply Prod.ext
  · exact h _
  · funext k
    simp only [flagChart, flagValue, flagLinear, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
      Prod.snd_add, Pi.add_apply, ell, h, sum_add_distrib]
    split_ifs <;> ring

theorem flagChart_zero (hn : 2 ≤ n) (z : TileAmbient n) :
    flagChart (n := n) δ τ z = 0 ↔ TailPoint (n := n) δ z.1 ∧ z.2 = (τ,τ) := by
  constructor
  · intro he
    have hz : ∀ k, k < n → flagValue (n := n) δ τ z k = 0 :=
      fun k hk => congrFun (congrArg Prod.snd he) ⟨k,hk⟩
    refine ⟨⟨congrArg Prod.fst he, ?_⟩, ?_⟩
    · intro k hk hkn
      rcases eq_or_lt_of_le hkn with rfl | hl
      · simp [tailChain_last, ell]
      simpa [flagValue, show k ≠ 0 by omega, show k ≠ 1 by omega] using hz k hl
    · have h0 := hz 0 (by omega)
      have h1 := hz 1 (by omega)
      simp [flagValue] at h0 h1
      exact Prod.ext (by change z.2.1 = τ; linarith) (by change z.2.2 = τ; linarith)
  · rintro ⟨hx, hp⟩
    apply Prod.ext
    · exact hx.1
    · funext k
      change flagValue (n := n) δ τ z k.val = 0
      unfold flagValue
      split_ifs
      · simp [hp]
      · simp [hp]
      · exact hx.2 k.val (by omega) k.isLt.le

/-- The affine equations at the distinguished flag really are coordinates,
including the affine hull equation as the first coordinate. -/
theorem flag_homeomorph (hn : 2 ≤ n) (δ τ : ℝ) :
    ∃ H : TileAmbient n ≃ₜ ℝ × (Fin n → ℝ), ∀ z, H z = flagChart (n := n) δ τ z := by
  obtain ⟨x, hx⟩ := tailPoint_exists hn δ
  let z : TileAmbient n := (x,τ,τ)
  have hz : flagChart (n := n) δ τ z = 0 := (flagChart_zero hn z).mpr ⟨hx, rfl⟩
  have hi : Function.Injective (flagLinear n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hh := flagChart_add δ τ z w
    rw [hz, hw, add_zero] at hh
    obtain ⟨hy, hp⟩ := (flagChart_zero hn (z+w)).mp hh
    have he : z + w = z := Prod.ext (hy.unique hx) hp
    exact add_left_cancel (he.trans (add_zero z).symm)
  have hdim : Module.finrank ℝ (TileAmbient n) = Module.finrank ℝ (ℝ × (Fin n → ℝ)) := by
    simp [TileAmbient, Module.finrank_prod]
    omega
  let E := ((flagLinear n).linearEquivOfInjective hi hdim).toContinuousLinearEquiv
  refine ⟨E.toHomeomorph.trans (Homeomorph.addLeft (flagChart (n := n) δ τ 0)), ?_⟩
  intro w
  change flagChart (n := n) δ τ 0 + flagLinear n w = flagChart (n := n) δ τ w
  simpa only [zero_add] using (flagChart_add δ τ (0 : TileAmbient n) w).symm

end Helper6
namespace Helper6
open Finset Filter Topology
variable {n : ℕ} {δ τ r : ℝ} {x : Fin (n-1) → ℝ}

theorem panel_local (hn : 2 ≤ n) (h : CutScale n τ r) :
    ∀ᶠ p in 𝓝 ((τ,τ) : ℝ × ℝ), InPanel n τ p ↔ τ ≤ p.2 ∧ p.1 ≤ p.2 := by
  have ht := h.pos.trans h.lt
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h1 : ∀ᶠ p in 𝓝 ((τ,τ) : ℝ × ℝ), p.2 < (n : ℝ)*p.1 :=
    continuous_snd.continuousAt.eventually_lt (continuous_const.mul continuous_fst).continuousAt
      (show τ < (n : ℝ)*τ by simpa using mul_lt_mul_of_pos_right hn' ht)
  have h2 : ∀ᶠ p in 𝓝 ((τ,τ) : ℝ × ℝ), 2*p.1 < 1 :=
    (continuous_const.mul continuous_fst).continuousAt.eventually_lt continuousAt_const h.tiny
  have h3 : ∀ᶠ p in 𝓝 ((τ,τ) : ℝ × ℝ), 0 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt ht
  filter_upwards [h1, h2, h3] with p hp hl hr
  constructor
  · intro hP
    have h4 := hP.tangent ⟨0, by omega⟩
    have h5 := hP.adjacent ⟨0, by omega⟩
    simp [parSign, abs_of_pos hr] at h4 h5
    exact ⟨h4,h5⟩
  · rintro ⟨hτ, hy⟩
    refine ⟨hp.le, ?_, ?_⟩
    · intro a
      by_cases ha : a.val = 0
      · simpa [parSign, ha] using hτ
      have hb : (1 : ℝ) ≤ a.val := by exact_mod_cast (show 1 ≤ a.val by omega)
      have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) a.val)
        (show 0 ≤ a.val - 2*p.1 by linarith)
      simp only [parSign]
      linarith only [hh, hτ]
    · intro a
      by_cases ha : a.val = 0
      · simpa [parSign, ha, abs_of_pos hr] using hy
      have hb : (1 : ℝ) ≤ a.val := by exact_mod_cast (show 1 ≤ a.val by omega)
      have hh := mul_nonneg (sub_nonneg.mpr hb)
        (show 0 ≤ a.val - 2*p.1 by linarith)
      rw [abs_of_neg (show p.1 - a.val < 0 by linarith)]
      simp only [parSign]
      linarith only [hh, hy]

/-- Near the distinguished flag the tile is exactly the positive orthant
inside its affine hull. -/
theorem TailPoint.orthant (hx : TailPoint (n := n) δ x) (hn : 2 ≤ n) (h : CutScale n τ r)
    (hδ : 0 < δ) (hδ' : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) :
    ∀ᶠ z in 𝓝 ((x,τ,τ) : TileAmbient n),
      OnTile (n := n) δ τ z.1 z.2 ↔ (flagChart (n := n) δ τ z).1 = 0 ∧
        ∀ i, 0 ≤ (flagChart (n := n) δ τ z).2 i := by
  have hw : ∀ᶠ z in 𝓝 ((x,τ,τ) : TileAmbient n), ∀ c : CutWall n,
      ell δ x c.1 ≠ 0 → 0 ≤ ell δ z.1 c.1 := by
    refine eventually_all.mpr fun c => ?_
    by_cases hc : ell δ x c.1 = 0
    · exact Eventually.of_forall fun _ he => (he hc).elim
    have hpos := lt_of_le_of_ne (hx.feasible hn hδ hδ' c.1 c.property).1 (Ne.symm hc)
    have hc' : Continuous fun z : TileAmbient n => ell δ z.1 c.1 := by unfold ell lam; fun_prop
    exact ((hc'.continuousAt (x := (x,τ,τ))).eventually (lt_mem_nhds hpos)).mono
      fun _ hy _ => le_of_lt hy
  have hp : ∀ᶠ z in 𝓝 ((x,τ,τ) : TileAmbient n), InPanel n τ z.2 ↔ τ ≤ z.2.2 ∧ z.2.1 ≤ z.2.2 :=
    (show ContinuousAt (fun z : TileAmbient n => z.2) (x,τ,τ) from
      continuous_snd.continuousAt).eventually (panel_local hn h)
  filter_upwards [hw, hp] with z hwall hpanel
  constructor
  · intro hz
    refine ⟨hz.total, fun i => ?_⟩
    change 0 ≤ flagValue (n := n) δ τ z i.val
    unfold flagValue
    split_ifs
    · exact sub_nonneg.mpr (hpanel.mp hz.panel).1
    · exact sub_nonneg.mpr (hpanel.mp hz.panel).2
    · exact hz.base _ (tailChain_wall (by omega) i.isLt)
  · rintro ⟨h0, hs⟩
    have ht : ∀ k, k < n → 0 ≤ flagValue (n := n) δ τ z k := fun k hk => hs ⟨k,hk⟩
    refine ⟨h0, ?_, hpanel.mpr ⟨?_, ?_⟩⟩
    · intro c hc
      by_cases he : ell δ x c = 0
      · obtain ⟨j, hj, hjn, rfl⟩ := (hx.feasible hn hδ hδ' c hc).2 he
        simpa [flagValue, show j ≠ 0 by omega, show j ≠ 1 by omega] using ht j hjn
      · exact hwall ⟨c,hc⟩ he
    · simpa [flagValue, sub_nonneg] using ht 0 (by omega)
    · simpa [flagValue, sub_nonneg] using ht 1 (by omega)

end Helper6

namespace OMA.S_mo_8724.TopH
open Finset Topology Filter

variable {n : ℕ} {X Y I S : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map of pairs takes a relative boundary to a relative boundary. -/
theorem push_relative (f : C(X, Y)) {K : Set X} {L : Set Y} (h : f ⁻¹' L ⊆ K)
    {z : Cn X n} (hz : z ∈ Br X K n) : push f n z ∈ Br Y L n := by
  obtain ⟨w, a, ha, rfl⟩ := mem_Br.mp hz
  exact mem_Br.mpr ⟨push f _ w, push f n a, push_mem f (S := Kᶜ) (T := Lᶜ) (fun _ hx he => hx (h he)) ha,
    by rw [map_add, push_bd]⟩

theorem singleton_phi (σ : C(Dl n, X)) :
    SmallChains.Phi X n (Finsupp.single σ 1) = gen σ := by
  rw [SmallChains.Phi, SmallChains.lc_single]
  rfl

theorem simplex_boundary (σ : C(Dl (n+1), X)) :
    bd X n (gen σ) = ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • gen (σ.comp (SmallChains.facet i)) := by
  rw [← singleton_phi]
  refine (SmallChains.d_Phi X n _).trans ?_
  rw [SmallChains.dA_single, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, singleton_phi]
  rfl

theorem simplex_local (p : Dl n) (hp : ∀ i, 0 < p.val i) :
    gen (ContinuousMap.id (Dl n)) ∈ Zr (Dl n) {p} n := by
  rw [Zr, Submodule.mem_comap]
  cases n with
  | zero => rw [bdp_zero]; exact Submodule.zero_mem _
  | succ n =>
    rw [bdp_succ, simplex_boundary]
    apply Submodule.sum_mem
    intro i _
    refine (Ch ({p}ᶜ : Set (Dl (n+1))) n).toAddSubgroup.zsmul_mem ?_ _
    apply gen_mem
    intro t he
    change SmallChains.facet i t = p at he
    exact (hp i).ne' (he ▸ SmallChains.facet_zero i t)

namespace Gluing

/-- A common open part of the standard simplex on which inverse branches are given. -/
structure Patch (n : ℕ) where
  U : Set (Dl n)
  op : IsOpen U
  has : stdSimplex.barycenter ∈ U

variable (B : Patch n)

noncomputable def Patch.mid : B.U := ⟨stdSimplex.barycenter, B.has⟩

theorem Patch.restrict :
    ∃ y ∈ Zr B.U {B.mid} n,
      gen (ContinuousMap.id _) - push (inc B.U) n y ∈ Br (Dl n) {stdSimplex.barycenter} n := by
  have he : (inc B.U) '' {B.mid} = {stdSimplex.barycenter} := by rw [Set.image_singleton]; rfl
  rw [← he]
  exact exc_surj smallSimplices _ B.op.isOpenEmbedding_subtypeVal
    (by rw [he]; exact isClosed_singleton) (by rw [he]; exact simplex_local _ bary_pos)

noncomputable def Patch.piece : Cn B.U n := B.restrict.choose

variable {ν : Fin (n+1) → Equiv.Perm I}

theorem Patch.at_centre (i : I) :
    gen (incl ν i) - push ((incl ν i).comp (inc B.U)) n B.piece ∈
      Br (Gluing ν) {center ν i} n := by
  have h : (incl ν i) ⁻¹' {center ν i} ⊆ {stdSimplex.barycenter} :=
    fun p hp => ((incl_eq_center_iff ν i i p).mp hp).2
  have key := push_relative _ h B.restrict.choose_spec.2
  rw [map_sub, push_gen, ContinuousMap.comp_id, ← push_comp] at key
  exact key

theorem Patch.at_any (i j : I) :
    gen (incl ν i) - push ((incl ν i).comp (inc B.U)) n B.piece ∈
      Br (Gluing ν) {center ν j} n := by
  by_cases hij : i = j
  · subst j
    exact B.at_centre i
  have h : (incl ν i) ⁻¹' {center ν j} ⊆ {stdSimplex.barycenter} :=
    fun p hp => False.elim (hij ((incl_eq_center_iff ν i j p).mp hp).1)
  have key := push_relative _ h B.restrict.choose_spec.2
  rw [map_sub, push_gen, ContinuousMap.comp_id, ← push_comp] at key
  exact key

/-- All the preimages of the centres, with local inverse maps. -/
structure Branches (ν : Fin (n+1) → Equiv.Perm I) (a : S → I) (f : C(X, Gluing ν))
    (B : Patch n) where
  lift : S → C(B.U, X)
  eqn : ∀ s p, f (lift s p) = incl ν (a s) p.val
  separate : Function.Injective (fun s => lift s B.mid)
  full : ∀ x i, f x = center ν i → ∃ s, lift s B.mid = x

variable {B} {a : S → I} {f : C(X, Gluing ν)}

theorem Branches.off (D : Branches ν a f B) {s t : S} (h : s ≠ t) (p : B.U) :
    D.lift s p ≠ D.lift t B.mid := by
  intro he
  have he' := congrArg (fun x => coord ν (f x)) he
  simp only [D.eqn, coord_incl] at he'
  have hp : p = B.mid := Subtype.ext he'
  exact h (D.separate (by rwa [hp] at he))

variable [Fintype S]

theorem Branches.local_sum (D : Branches ν a f B) (e : S → ℤ) {z : Cn X n}
    (hz : ∀ s, z - e s • push (D.lift s) n B.piece ∈ Br X {D.lift s B.mid} n)
    (s : S) :
    z - (∑ t, e t • push (D.lift t) n B.piece) ∈ Br X {D.lift s B.mid} n := by
  classical
  rw [← add_sum_erase _ _ (mem_univ s), ← sub_sub]
  refine Submodule.sub_mem _ (hz s) (Submodule.sum_mem _ fun t ht => ?_)
  refine (Br X {D.lift s B.mid} n).toAddSubgroup.zsmul_mem ?_ (e t)
  apply Ch_mem_Br
  exact push_mem (D.lift t) (S := Set.univ) (T := {D.lift s B.mid}ᶜ)
    (fun p _ => D.off (mem_erase.mp ht).1 p)
    (Ch_univ _ _)

theorem Branches.count [T1Space X] (D : Branches ν a f B) (e : S → ℤ) {z : Cn X n}
    (hz : ∀ s, z - e s • push (D.lift s) n B.piece ∈ Br X {D.lift s B.mid} n)
    (i : I) :
    push f n z - mass e (fun s => incl ν (a s)) ∈ Br (Gluing ν) {center ν i} n := by
  let R := Set.range fun s => D.lift s B.mid
  have hR : f ⁻¹' {center ν i} ⊆ R := fun x hx => D.full x i hx
  have h := push_relative f hR (br_finite smallSimplices (Set.finite_range _)
    (z := z - ∑ t, e t • push (D.lift t) n B.piece)
    (by rintro _ ⟨s, rfl⟩; exact D.local_sum e hz s))
  rw [map_sub, map_sum] at h
  have ht : (∑ t, push f n (e t • push (D.lift t) n B.piece)) -
      mass e (fun s => incl ν (a s)) ∈ Br (Gluing ν) {center ν i} n := by
    unfold mass
    rw [← sum_sub_distrib]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_zsmul, ← push_comp]
    have hc : f.comp (D.lift s) = (incl ν (a s)).comp (inc B.U) := ContinuousMap.ext (D.eqn s)
    rw [hc]
    have hneg := Submodule.neg_mem _ (B.at_any (ν := ν) (a s) i)
    rw [neg_sub] at hneg
    have hmul := (Br (Gluing ν) {center ν i} n).toAddSubgroup.zsmul_mem hneg (e s)
    rw [zsmul_sub] at hmul
    exact hmul
  have := Submodule.add_mem _ h ht
  rwa [sub_add_sub_cancel] at this

/-- Counting inverse branches is enough to push a top cycle through the glued space. -/
theorem Branches.degree [T1Space X] [Fintype I] (D : Branches ν a f B) (e : S → ℤ)
    {z : Cn X n} (hc : bdp X n z = 0)
    (hz : ∀ s, z - e s • push (D.lift s) n B.piece ∈ Br X {D.lift s B.mid} n)
    (ht : bdp _ n (mass e (fun s => incl ν (a s))) = 0) :
    ∃ w, push f n z - mass e (fun s => incl ν (a s)) = bd (Gluing ν) n w := by
  apply detect ν _ (D.count e hz)
  rw [map_sub, ← push_bdp, hc, ht, map_zero, sub_zero]

end Gluing
end OMA.S_mo_8724.TopH

namespace OMA.S_mo_8724.TopH
open Finset Topology

variable {n : ℕ} {X I S : Type} [TopologicalSpace X]

/-- Use the quotient with exactly the original facet pairings as an intermediate target.
All agreements on faces now hold before mapping into the given manifold. -/
def Painted.lifted (u : Painted n I X) : Painted n I (Gluing u.swap) :=
  ⟨u.sign, Gluing.incl u.swap, u.swap, u.unit, u.sq, u.neg, Gluing.incl_eq u.swap⟩

theorem Painted.cycle [Fintype I] (u : Painted (n + 1) I X) :
    bdp X (n+1) (mass u.sign u.cell) = 0 := by
  have h := SmallChains.paired_cycle u.sign
    (fun i => by rcases u.unit i with h | h <;> omega) u.cell
    (fun i => ⟨u.swap i, u.sq i, u.neg i, fun s p h => (u.agree i s p h).symm⟩)
  have hc := SmallChains.phi_cycle h
  rwa [SmallChains.total, mass_eq] at hc

/-- Local degree data can be checked in an atlas, independently of the global fundamental cycle. -/
def OrientAt (X : Type) [TopologicalSpace X] (n : ℕ) (o : X → Cn X n) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, ∃ z ∈ Zr X U n, ∀ y ∈ U, z - o y ∈ Br X {y} n

namespace Gluing

variable {ν : Fin (n+1) → Equiv.Perm I} {B : Patch n} {a : S → I} {f : C(X, Gluing ν)}

/-- A tile cover carrying compatible local orientations. -/
def Branches.Signed (D : Branches ν a f B) (e : S → ℤ) : Prop :=
  ∃ o : X → Cn X n, OrientAt X n o ∧ ∀ s,
    o (D.lift s B.mid) - e s • push (D.lift s) n B.piece ∈ Br X {D.lift s B.mid} n

theorem Branches.survivor [T2Space X] [CompactSpace X] [Fintype I] [Fintype S]
    {Z : Type} [TopologicalSpace Z] (hn : 1 ≤ n) (hx : Chd X n)
    (D : Branches ν a f B) (e : S → ℤ) (ho : D.Signed e)
    (ht : bdp _ n (mass e (fun s => incl ν (a s))) = 0)
    (g : C(Gluing ν, Z)) (he : Essential (push g n (mass e (fun s => incl ν (a s))))) :
    ∃ c : (integerHomology n).obj (TopCat.of X),
      ((integerHomology n).map (TopCat.ofHom (g.comp f))) c ≠ 0 := by
  obtain ⟨o, hloc, hs⟩ := ho
  obtain ⟨z, hz, hzo⟩ := exists_fundamental_cycle smallSimplices hn hx o hloc
  have heq : ∀ s, z - e s • push (D.lift s) n B.piece ∈ Br X {D.lift s B.mid} n := by
    intro s
    have := Submodule.add_mem _ (hzo _) (hs s)
    rwa [sub_add_sub_cancel] at this
  obtain ⟨w, hw⟩ := D.degree e hz heq ht
  refine detected (g.comp f) z hz (he.of_sub (y := -push g (n+1) w) ?_)
  rw [push_comp, map_neg, ← push_bd, ← hw, map_sub, neg_sub]

end Gluing

def Resolves (n : ℕ) : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] [Nonempty S]
    (ν : Fin (n+1) → Equiv.Perm I) (a : S → I) (d : Sheets n S (Gluing ν)),
    (∀ s, d.cell s = Gluing.incl ν (a s)) →
    ∃ (E : ManifoldData n) (Y : ManifoldData (n-2)), CompactSpace E.Carrier ∧
      IsSmooth E ∧ IsSmooth Y ∧ HasSurfaceFibration E Y ∧
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (B : Gluing.Patch n)
        (f : C(E.Carrier, Gluing ν))
        (D : Gluing.Branches ν (fun s : J × S => a s.2) f B),
        D.Signed (fun s => d.sign s.2)

theorem carried_of_resolves (H : Resolves (n+1)) : Carried (n+1) := by
  apply carried_of_disconnected
  intro M
  obtain ⟨I, _, u, he⟩ := painted_essential (Nat.succ_pos n) M
  obtain ⟨S, _, d, k, hk, hd, a, ha⟩ := u.lifted.sheets
  let g := Gluing.desc u.swap u.cell u.agree
  have hg : push g (n+1) (mass u.lifted.sign u.lifted.cell) = mass u.sign u.cell :=
    SmallChains.mass_push g u.lifted.sign u.lifted.cell
  have ess : Essential (push g (n+1) (mass d.sign d.cell)) := by
    rw [hd, map_nsmul, hg]
    exact he.smul hk
  have hne : Nonempty S := by
    by_contra! h
    exact ess 1 one_pos 0 (by simp [mass])
  obtain ⟨E, Y, hc, hE, hY, hF, J, _, _, B, f, D, ho⟩ := H I S u.swap a d ha
  have h2 : mass (fun s : J × S => d.sign s.2)
      (fun s => Gluing.incl u.swap (a s.2)) = Fintype.card J • mass d.sign d.cell := by
    unfold mass
    rw [Fintype.sum_prod_type]
    have ht : ∀ s, d.cell s = Gluing.incl u.swap (a s) := ha
    simp only [← ht, sum_const, card_univ]
  have := E.hausdorff
  refine ⟨E, Y, hc, hE, hY, hF, g.comp f, D.survivor (Nat.succ_pos n) chd_of_charts
    _ ho ?_ g ?_⟩
  · rw [h2, hd, map_nsmul, map_nsmul, u.lifted.cycle, smul_zero, smul_zero]
  · rw [h2, map_nsmul]
    exact ess.smul Fintype.card_pos

end OMA.S_mo_8724.TopH

namespace OMA.S_mo_8724
open TopH

theorem carried_of_dominated {n : ℕ} (H : ∀ M : ClosedOrientedManifold n, Dominated M) :
    Carried n := by
  intro M
  obtain ⟨D, Y, hD, hY, hF, f, h⟩ := H M
  refine ⟨D.toManifoldData, Y, D.compact, D.connected, hD, hY, hF, f,
    D.orientation.symm 1, fun he => h.ne' ?_⟩
  exact (congrArg M.orientation he).trans (map_zero _)

/-- It suffices to resolve the finitely paired simplices in dimensions above two. -/
theorem main_of_resolves (H : ∀ n, 3 ≤ n → Resolves n) : type_of% @OMA.S_mo_8724.main := by
  apply main_of_carried
  intro n hn
  rcases hn.eq_or_lt with rfl | hn'
  · exact carried_of_dominated all_surfaces
  cases n with
  | zero => omega
  | succ m => exact carried_of_resolves (H _ hn')

end OMA.S_mo_8724

namespace Helper6
open Finset Topology Filter
variable {n : ℕ} {δ τ r : ℝ}

/-- Force a zero on a neighbourhood of every forbidden colour while keeping the
map and its entire inverse image unchanged over an open central set. -/
theorem simplex_collar (n : ℕ) :
    ∃ (g : C(TileTarget n, TileTarget n)) (U : Set (TileTarget n)),
      IsOpen U ∧ stdSimplex.barycenter ∈ U ∧
      (∀ y ∈ U, ∀ x, g x = y ↔ x = y) ∧
      ∀ x a, x.val a = 0 → ∀ᶠ z in 𝓝 x, (g z).val a = 0 := by
  let N : ℝ := Fintype.card (Fin (n+1))
  have hn : 0 < N := by unfold N; positivity
  let b := 1 / (4*N)
  have hb : 0 < b := by unfold b; positivity
  have hN : N * b = 1 / 4 := by unfold b; field_simp
  let w := fun (x : TileTarget n) (i : Fin (n+1)) => max 0 (min (x.val i) (2*(x.val i - b)))
  have hev : ∀ i, Continuous fun x : TileTarget n => x.val i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hc : ∀ i, Continuous fun x => w x i := fun i =>
    continuous_const.max ((hev i).min (continuous_const.mul ((hev i).sub continuous_const)))
  have hw : ∀ x i, 0 ≤ w x i := fun _ _ => le_max_left _ _
  have hw' : ∀ (x : TileTarget n) i, x.val i - b ≤ w x i := by
    intro x i
    rcases le_total (x.val i) b with h|h
    · exact (sub_nonpos.mpr h).trans (hw _ _)
    · exact le_max_of_le_right (le_min (sub_le_self _ hb.le) (by linarith))
  let D := fun x => ∑ i, w x i
  have hD : ∀ x, 3/4 ≤ D x := by
    intro x
    have h := sum_le_sum (s := univ) fun i _ => hw' x i
    rw [sum_sub_distrib, x.property.2, sum_const, card_univ, nsmul_eq_mul] at h
    change 1 - N*b ≤ D x at h
    linarith
  have hp : ∀ x, 0 < D x := fun x => lt_of_lt_of_le (by norm_num) (hD x)
  have hd : Continuous D := continuous_finsetSum _ fun i _ => hc i
  let g : C(TileTarget n, TileTarget n) := {
    toFun := fun x => ⟨fun i => w x i / D x, fun i => div_nonneg (hw x i) (hp x).le, by
      rw [← sum_div]; exact div_self (hp x).ne'⟩
    continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
      (hc i).div hd fun x => (hp x).ne') _ }
  let U := {x : TileTarget n | ∀ a, 3*b < x.val a}
  have fixed : ∀ x : TileTarget n, (∀ a, 2*b ≤ x.val a) → g x = x := by
    intro x hx
    have h : ∀ a, w x a = x.val a := fun a => by
      unfold w
      rw [min_eq_left (by linarith [hx a]), max_eq_right (x.property.1 a)]
    have h1 : D x = 1 := by simp only [D,h,x.property.2]
    exact Subtype.ext (funext fun a => show w x a / D x = _ by rw [h, h1, div_one])
  refine ⟨g,U,?_,?_,?_,?_⟩
  · simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hev i)
  · intro a
    rw [stdSimplex.barycenter_apply]
    change 3*b < N⁻¹
    rw [← one_div, lt_div_iff₀ hn]
    nlinarith
  · intro y hy x
    change ∀ i, 3*b < y.val i at hy
    constructor
    · rintro rfl
      refine (fixed x fun a => ?_).symm
      have ha := hy a
      change 3*b < w x a / D x at ha
      rw [lt_div_iff₀ (hp x)] at ha
      have hu : w x a ≤ x.val a := max_le (x.property.1 a) (min_le_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left (hD x) hb.le]
    · rintro rfl
      exact fixed x fun i => by linarith [hy i]
  · intro x a hx
    have h := hev a
    filter_upwards [(isOpen_lt h continuous_const).mem_nhds (show x.val a < b by rw [hx]; exact hb)]
      with z hz
    change z.val a < b at hz
    have h0 : w z a = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (by linarith))
    change w z a / D z = 0
    rw [h0, zero_div]

theorem collared_map (u : C(Tile n δ τ, TileTarget n)) (hu : Respects r u) :
    ∃ (v : C(Tile n δ τ, TileTarget n)) (U : Set (TileTarget n)),
      IsOpen U ∧ stdSimplex.barycenter ∈ U ∧ (∀ y ∈ U, ∀ z, v z = y ↔ u z = y) ∧
      ∀ z L, TileFaces r z L → ∀ᶠ p in 𝓝 z, ∀ a ∉ L, (v p).val a = 0 := by
  obtain ⟨g,U,ho,hU,hg,hz⟩ := simplex_collar n
  refine ⟨g.comp u,U,ho,hU,fun y hy z => hg _ hy _,fun z L hL => ?_⟩
  apply eventually_all.mpr
  intro a
  by_cases h : a ∈ L
  · exact Eventually.of_forall fun p ha => (ha h).elim
  · filter_upwards [u.continuous.continuousAt.eventually (hz _ a (hu z L hL a h))] with y hy
    exact fun _ => hy

end Helper6

namespace Helper6
open Filter Topology
noncomputable section
variable {C P B F T : Type} [TopologicalSpace P] [TopologicalSpace B]
  [TopologicalSpace F] [TopologicalSpace T]

/-- Disjoint open supports for finitely many changes to a single map. -/
structure Changes (C P T : Type) [TopologicalSpace P] [TopologicalSpace T] where
  original : C(P, T)
  piece : C → C(P, T)
  support : C → Set P
  isOpen : ∀ i, IsOpen (support i)
  unique : ∀ i j p, p ∈ support i → p ∈ support j → i = j
  outside : ∀ i p, p ∉ support i → piece i p = original p

namespace Changes
variable (H : Changes C P T)

open Classical in
def value (p : P) : T :=
  if h : ∃ i, p ∈ H.support i then H.piece h.choose p else H.original p

theorem value_on {i : C} {p : P} (h : p ∈ H.support i) : H.value p = H.piece i p := by
  have he : ∃ i, p ∈ H.support i := ⟨i,h⟩
  rw [value, dif_pos he, H.unique _ _ _ he.choose_spec h]

theorem value_off {p : P} (h : ∀ i, p ∉ H.support i) : H.value p = H.original p := by
  rw [value, dif_neg (not_exists.mpr h)]

theorem continuous [Finite C] : Continuous H.value := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : ∃ i, p ∈ H.support i
  · obtain ⟨i, hi⟩ := h
    exact (H.piece i).continuous.continuousAt.congr
      (EventuallyEq.symm ((H.isOpen i).eventually_mem hi |>.mono fun _ hy => H.value_on hy))
  push Not at h
  rw [ContinuousAt, H.value_off h]
  refine tendsto_def.mpr fun s hs => ?_
  have ho := H.original.continuous.continuousAt.preimage_mem_nhds hs
  have hp : ∀ᶠ y in 𝓝 p, ∀ i, H.piece i y ∈ s := eventually_all.mpr fun i =>
    (H.piece i).continuous.continuousAt.preimage_mem_nhds (by rwa [H.outside i p (h i)])
  filter_upwards [ho, hp] with y hy hs'
  change H.value y ∈ s
  by_cases he : ∃ j, y ∈ H.support j
  · obtain ⟨j,hj⟩ := he
    rw [H.value_on hj]; exact hs' j
  · rw [H.value_off (not_exists.mp he)]; exact hy

end Changes

variable [Fintype C] (y : C → B → ℝ) (hy : ∀ c, Continuous (y c)) {η : ℝ} (hη : 0 < η)
  (h : C → F ≃ₜ F) (h2 : ∀ c, h c * h c = 1)
  (near : ∀ x c d, |y c x| < η → |y d x| < η → Commute (h c) (h d))

/-- Midpoint values on disjoint active ribbons descend across the wall charts. -/
theorem wall_map (H : Changes C (B × F) T)
    (masks : ∀ x c, |y c x| < η → ∀ s d, (x,s) ∈ H.support d ↔ (x,h c s) ∈ H.support d)
    (pieces : ∀ x c, |y c x| < η → ∀ s d, (x,s) ∈ H.support d →
      H.piece d (x,h c s) = H.piece d (x,s))
    (ext : ∀ x c, |y c x| < η → ∀ s, (∀ d, (x,s) ∉ H.support d) →
      H.original (x,h c s) = H.original (x,s)) :
    ∃ g : C((wallCore y hy hη h h2 near).TotalSpace,T),
      ∀ i, ∀ x ∈ (wallCore y hy hη h h2 near).baseSet i, ∀ s,
        g (((wallCore y hy hη h h2 near).localTriv i).toOpenPartialHomeomorph.symm (x,s)) =
          H.value (x,s) := by
  refine core_map _ (fun _ => H.value) (fun _ => H.continuous.continuousOn) ?_
  intro i j x hx s
  change H.value (x,change h i j s) = H.value (x,s)
  unfold change
  induction (Finset.univ : Finset C).toList with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons]
    refine Eq.trans ?_ ih
    unfold factor
    split_ifs with he
    · rfl
    let t := (l.map (factor h i j)).prod s
    have hc := abs_lt_of_sides he (hx.1 c) (hx.2 c)
    change H.value (x,h c t) = H.value (x,t)
    by_cases hu : ∃ d, (x,t) ∈ H.support d
    · obtain ⟨d,hd⟩ := hu
      rw [H.value_on ((masks x c hc t d).mp hd), H.value_on hd]
      exact pieces x c hc t d hd
    · have ht := not_exists.mp hu
      rw [H.value_off (fun d => mt (masks x c hc t d).mpr (ht d)), H.value_off ht]
      exact ext x c hc t ht

end
end Helper6

namespace OMA.S_mo_8724.TopH
open Filter Topology

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X W : Type} [TopologicalSpace X] [TopologicalSpace W]

/-- A local class at a point extends across any bounded set in a vector space. -/
theorem grow {K : Set V} (hb : Bornology.IsBounded K) {y : V}
    {z : Cn V (n+1)} (hz : z ∈ Zr V {y} (n+1)) :
    ∃ w ∈ Zr V K (n+1), z - w ∈ Br V {y} (n+1) := by
  have hz' : bd V n z ∈ Ch {y}ᶜ n := hz
  obtain ⟨T,hT,hTy,hbT⟩ := exists_compact_sub hz'
  obtain ⟨s,hs1,hs⟩ := exists_scale hb hT (y := y) fun h => hTy h rfl
  let m : C(V,V) := ⟨fun p => y + s • (p-y), by fun_prop⟩
  let H : C(unitInterval × V,V) :=
    ⟨fun p => y + (1 + (p.1 : ℝ) * (s-1)) • (p.2-y), by fun_prop⟩
  have ho : ∀ t, ∀ x ∈ ({y}ᶜ : Set V), H (t,x) ∈ ({y}ᶜ : Set V) := by
    intro t x hx he
    have ha : 0 < 1 + (t : ℝ) * (s-1) :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg t.property.1 (sub_nonneg.mpr hs1))
    change y + (1 + (t : ℝ) * (s-1)) • (x-y) = y at he
    exact hx (sub_eq_zero.mp ((smul_eq_zero.mp (add_left_cancel (he.trans (add_zero y).symm))).resolve_left ha.ne'))
  obtain ⟨u,hu,he⟩ := htpy_on H (ContinuousMap.id V) m (fun x => by simp [H])
    (fun x => by simp [H,m]) ho hz' (bdp_bd _ _)
  rw [push_id] at he
  refine ⟨z-u,?_,by rw [sub_sub_cancel]; exact Ch_mem_Br hu⟩
  rw [Zr, Submodule.mem_comap, bdp_succ, map_sub, he, add_sub_cancel_right]
  exact push_mem m (S := T) (T := Kᶜ) hs hbT

variable [T2Space X] {f : C(W,X)} {g : C(W,Model n)} {B : Set X}

theorem Gd.extend (hn : 1 ≤ n) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hB : Gd f g B) {x : X} (hx : x ∈ B) {z : Cn X n} (hz : z ∈ Zr X {x} n) :
    ∃ w ∈ Zr X B n, z - w ∈ Br X {x} n := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  obtain ⟨L,rfl,hc,_⟩ := hB
  obtain ⟨u,hu,rfl⟩ := hx
  have h1 : f '' {u} = {f u} := Set.image_singleton
  rw [← h1] at hz
  obtain ⟨v,hv,hev⟩ := exc_surj smallSimplices f hf (by rw [h1]; exact isClosed_singleton) hz
  have hv' := push_Zr g hg.injective hv
  rw [Set.image_singleton] at hv'
  obtain ⟨a,ha,hea⟩ := grow hc.isBounded hv'
  obtain ⟨b,hb,heb⟩ := exc_surj smallSimplices g hg hc.isClosed ha
  have hi : push g (m+1) (v-b) ∈ Br _ (g '' {u}) (m+1) := by
    have h := Submodule.add_mem _ hea (Br_anti
      (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem g hu)) heb)
    rw [map_sub, Set.image_singleton]
    rwa [sub_add_sub_cancel] at h
  have hvb := exc_inj smallSimplices g hg (by rw [Set.image_singleton]; exact isClosed_singleton) hi
  have h := Submodule.add_mem _ hev (exc_push f hf.injective hvb)
  refine ⟨push f _ b, push_Zr f hf.injective hb,?_⟩
  rw [map_sub, sub_add_sub_cancel,h1] at h
  exact h

/-- Local orientation data on an open part of a manifold. -/
def OrientOn (A : Set X) (n : ℕ) (o : X → Cn X n) : Prop :=
  ∀ x ∈ A, ∃ U ∈ 𝓝 x, ∃ z ∈ Zr X U n, ∀ y ∈ U ∩ A, z - o y ∈ Br X {y} n

theorem locally_constant (hn : 1 ≤ n) (hX : Chd X n) {x : X} {U : Set X} (hU : U ∈ 𝓝 x)
    {z : Cn X n} (hz : z ∈ Zr X U n) :
    ∀ᶠ y in 𝓝 x, z ∈ Br X {x} n ↔ z ∈ Br X {y} n := by
  obtain ⟨W,_,f,g,hf,hg,hx⟩ := hX x
  obtain ⟨V,hV,hVx,hVU⟩ := Gd.exists hf hg hx isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  have h := (hV.LL smallSimplices hn hf hg).2
  have hz' := Zr_anti (hVU.trans interior_subset) hz
  have hv := mem_of_mem_nhds hVx
  filter_upwards [hVx] with y hy
  exact ⟨fun he => Br_anti (Set.singleton_subset_iff.mpr hy) (h x hv _ hz' he),
    fun he => Br_anti (Set.singleton_subset_iff.mpr hv) (h y hy _ hz' he)⟩

theorem agree_on (hn : 1 ≤ n) (hX : Chd X n) {A : Set X} {o : X → Cn X n}
    (ho : OrientOn A n o) {U : Set X} (hU : IsOpen U) (hc : IsPreconnected (U ∩ A))
    {z : Cn X n} (hz : z ∈ Zr X U n) {x : X} (hx : x ∈ U ∩ A)
    (he : z - o x ∈ Br X {x} n) :
    ∀ y ∈ U ∩ A, z - o y ∈ Br X {y} n := by
  let P := fun t => z - o t ∈ Br X {t} n
  intro y hy
  refine (hc.induction₂' (fun a b => P a → P b) ?_ (fun _ _ _ _ _ _ u v => v ∘ u) hx hy) he
  intro b hb
  obtain ⟨V,hV,w,hw,hw'⟩ := ho b hb.2
  have eq : ∀ t ∈ V ∩ A, P t ↔ z - w ∈ Br X {t} n := by
    intro t ht
    constructor
    · intro h
      have := Submodule.sub_mem _ h (hw' _ ht)
      rwa [sub_sub_sub_cancel_right] at this
    · intro h
      have := Submodule.add_mem _ h (hw' _ ht)
      rwa [sub_add_sub_cancel] at this
  have h1 := locally_constant hn hX (inter_mem (hU.mem_nhds hb.1) hV)
    (sub_mem_Zr (Zr_anti Set.inter_subset_left hz) (Zr_anti Set.inter_subset_right hw))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, mem_nhdsWithin_of_mem_nhds hV,
    self_mem_nhdsWithin] with t ht htV htA
  have h2 := (eq b ⟨mem_of_mem_nhds hV,hb.2⟩).trans (ht.trans (eq t ⟨htV, htA.2⟩).symm)
  exact ⟨h2.mp,h2.mpr⟩

/-- Orientations extend uniquely in local homology through a closed set
whose removal leaves arbitrarily small connected neighbourhood complements. -/
theorem extend_orient (hn : 1 ≤ n) (hX : Chd X n) {A : Set X} (hd : Dense A)
    (ht : ∀ x, ∀ U ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPreconnected (V ∩ A))
    {o : X → Cn X n} (ho : OrientOn A n o) :
    ∃ q, OrientAt X n q ∧ ∀ x ∈ A, q x - o x ∈ Br X {x} n := by
  have mid : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ z ∈ Zr X U n,
      ∀ y ∈ U ∩ A, z - o y ∈ Br X {y} n := by
    intro x
    obtain ⟨W,_,f,g,hf,hg,hx⟩ := hX x
    obtain ⟨B,hB,hBx,_⟩ := Gd.exists hf hg hx isOpen_univ trivial
    obtain ⟨U,hU,hxU,hUB,hc⟩ := ht x B hBx
    obtain ⟨a,haU,ha⟩ := hd.inter_open_nonempty U hU ⟨x,hxU⟩
    obtain ⟨V,hV,w,hw,hw'⟩ := ho a ha
    have hav := mem_of_mem_nhds hV
    obtain ⟨z,hz,hz'⟩ := hB.extend hn hf hg (hUB haU) (Zr_anti (Set.singleton_subset_iff.mpr hav) hw)
    refine ⟨U,hU,hxU,z,Zr_anti hUB hz,agree_on hn hX ho hU hc (Zr_anti hUB hz) ⟨haU,ha⟩ ?_⟩
    have h := Submodule.sub_mem _ (hw' a ⟨hav,ha⟩) hz'
    rwa [sub_sub_sub_cancel_left] at h
  choose U hU hx z hz he using mid
  refine ⟨z, fun x => ⟨U x,(hU x).mem_nhds (hx x),z x,hz x,?_⟩,fun x h => he x x ⟨hx x,h⟩⟩
  intro y hy
  have h := locally_constant hn hX (inter_mem ((hU x).mem_nhds hy) ((hU y).mem_nhds (hx y)))
    (sub_mem_Zr (Zr_anti Set.inter_subset_left (hz x)) (Zr_anti Set.inter_subset_right (hz y)))
  have hu := inter_mem ((hU x).mem_nhds hy) ((hU y).mem_nhds (hx y))
  obtain ⟨a,ha,ha'⟩ := mem_closure_iff_nhds.mp (hd y) _ (inter_mem hu h)
  refine ha.2.mpr ?_
  have hsub := Submodule.sub_mem _ (he x a ⟨ha.1.1,ha'⟩) (he y a ⟨ha.1.2,ha'⟩)
  rwa [sub_sub_sub_cancel_right] at hsub

end OMA.S_mo_8724.TopH

namespace OMA.S_mo_8724.TopH
open Finset Filter Topology
variable {X I S : Type} [TopologicalSpace X] {n : ℕ}

namespace Gluing
variable [T2Space X] {ν : Fin (n+1) → Equiv.Perm I} {B : Patch n} {a : S → I}
  {f : C(X,Gluing ν)}

theorem Branches.signed_on (D : Branches ν a f B) (e : S → ℤ) (hn : 1 ≤ n) (hX : Chd X n)
    {A : Set X} (hd : Dense A)
    (ht : ∀ x, ∀ U ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPreconnected (V ∩ A))
    (hin : ∀ s, D.lift s B.mid ∈ A) {o : X → Cn X n} (ho : OrientOn A n o)
    (he : ∀ s, o (D.lift s B.mid) - e s • push (D.lift s) n B.piece ∈
      Br X {D.lift s B.mid} n) : D.Signed e := by
  obtain ⟨q,hq,h⟩ := extend_orient hn hX hd ht ho
  refine ⟨q,hq,fun s => ?_⟩
  have hsum := Submodule.add_mem _ (h _ (hin s)) (he s)
  rwa [sub_add_sub_cancel] at hsum

end Gluing
end OMA.S_mo_8724.TopH

namespace Helper6.Ribbon
open Complex
open scoped Manifold ContDiff
noncomputable section

/-- Squared radius decreases from strip to cell. The transition occurs in [8,9]. -/
def annulus : Set ℂ := {z | 7 < normSq z ∧ normSq z < 10}
def band : Set ℂ := {z | 8 ≤ normSq z ∧ normSq z ≤ 9}

theorem open_annulus : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_normSq).inter
    (isOpen_lt continuous_normSq continuous_const)

theorem band_sub : band ⊆ annulus := fun _ h =>
  ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩

theorem compact_band : IsCompact band := by
  have hc : IsClosed band := (isClosed_le continuous_const continuous_normSq).inter
    (isClosed_le continuous_normSq continuous_const)
  refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset hc fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have h : ‖z‖ ^ 2 ≤ 9 := by rw [← Complex.normSq_eq_norm_sq]; exact hz.2
  nlinarith

theorem radius (s : ℝ) (z : ℂ) : normSq (rot s z) = normSq z := by
  rw [rot, normSq_mul, normSq_ro, one_mul]

theorem mem_rot (s : ℝ) (z : ℂ) : rot s z ∈ annulus ↔ z ∈ annulus := by
  simp only [annulus, Set.mem_ofPred_eq, radius]

theorem band_rot (s : ℝ) (z : ℂ) : rot s z ∈ Ribbon.band ↔ z ∈ Ribbon.band := by
  simp only [Ribbon.band, Set.mem_ofPred_eq, radius]

theorem rot_add (s t : ℝ) (z : ℂ) : rot s (rot t z) = rot (s + t) z := by
  have h : lm (rot t z) = lm z := by unfold lm; rw [radius]
  unfold rot at h ⊢
  rw [h, ← mul_assoc, ← ro_add, add_mul]

theorem commute (s t : ℝ) : Function.Commute (rot s) (rot t) := by
  intro z
  rw [rot_add, rot_add, add_comm]

theorem rot_unit (s : ℝ) {a : ℂ} (ha : normSq a = 1) (z : ℂ) :
    rot s (a * z) = a * rot s z := by
  have h : lm (a * z) = lm z := by unfold lm; rw [normSq_mul, ha, one_mul]
  rw [rot, h, rot, mul_left_comm]

theorem rot_neg (s : ℝ) (z : ℂ) : rot s (-z) = -rot s z := by
  simp only [rot, lm, normSq_neg, mul_neg]

theorem rot_back (s : ℝ) (z : ℂ) : rot s (rot (-s) z) = z := by
  rw [rot_add, add_neg_cancel, rot, zero_mul, ro_zero, one_mul]

def turn (s : ℝ) : ℂ ≃ₜ ℂ where
  toFun := rot s
  invFun := rot (-s)
  left_inv := rot_rot s
  right_inv := rot_back s
  continuous_toFun := (contDiff_rot s).continuous
  continuous_invFun := (contDiff_rot (-s)).continuous

theorem strip (s : ℝ) {z : ℂ} (hz : 9 ≤ normSq z) : rot s z = z := by
  have h : lm z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [rot, h, mul_zero, mul_zero, ro_zero, one_mul]

theorem cell {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ} (hz : normSq z ≤ 8) :
    rot s z = -z := by
  have h : lm z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h1 : rot 1 z = -z := by rw [rot, h, mul_one, one_mul, ro_pi, neg_one_mul]
  rcases hs with rfl | rfl
  · exact h1
  · have h2 := rot_rot 1 z
    rw [h1, rot_neg] at h2
    exact neg_eq_iff_eq_neg.mp h2

/-- One traversal has angular length π/4. -/
def point (r t : ℝ) : ℂ := ro (Real.pi * t / 4) * (r : ℂ)

theorem radius_point (r t : ℝ) : normSq (point r t) = r * r := by
  rw [point, normSq_mul, normSq_ro, one_mul, normSq_ofReal]

theorem four (r t : ℝ) : point r (t + 4) = -point r t := by
  unfold point
  rw [show Real.pi * (t + 4) / 4 = Real.pi + Real.pi * t / 4 by ring, ro_add,
    ro_pi, neg_one_mul, neg_mul]

theorem eight (r t : ℝ) : point r (t + 8) = point r t := by
  rw [show t + 8 = t + 4 + 4 by ring, four, four, neg_neg]

/-- All nonzero radii have period exactly eight. -/
theorem point_eq {r : ℝ} (hr : r ≠ 0) (t u : ℝ) :
    point r t = point r u ↔ ∃ n : ℤ, t = u + (n : ℝ) * 8 := by
  unfold point ro
  rw [mul_left_inj' (ofReal_ne_zero.mpr hr), Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have hi := congrArg Complex.im h
    simp at hi
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith only [hi]
  · rw [h]
    push_cast
    ring

theorem point_arg (z : ℂ) : point ‖z‖ (4 * arg z / Real.pi) = z := by
  rw [point, show Real.pi * (4 * arg z / Real.pi) / 4 = arg z by
    field_simp [Real.pi_ne_zero], ro, mul_comm, Complex.norm_mul_exp_arg_mul_I]

theorem point_add (r a t : ℝ) :
    ro (Real.pi * a / 4) * point r t = point r (a + t) := by
  unfold point
  rw [← mul_assoc, ← ro_add, mul_add, add_div]

/-- Local inverse in a window of length eight about a chosen phase origin. -/
def readPhase (a : ℝ) (z : ℂ) : ℝ × ℝ :=
  let w := ro (Real.pi * (-a) / 4) * z
  (‖w‖, a + 4 * arg w / Real.pi)

theorem point_readPhase (a : ℝ) (z : ℂ) :
    point (readPhase a z).1 (readPhase a z).2 = z := by
  dsimp only [readPhase]
  rw [← point_add, point_arg, ← mul_assoc, ← ro_add,
    show Real.pi * a / 4 + Real.pi * (-a) / 4 = 0 by ring, ro_zero, one_mul]

theorem readPhase_point {r a t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Ioo (a-4) (a+4)) :
    readPhase a (point r t) = (r,t) ∧ ContDiffAt ℝ ∞ (readPhase a) (point r t) := by
  let θ := Real.pi * (-a + t) / 4
  have hp : (r, θ) ∈ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    have h1 := mul_lt_mul_of_pos_left ht.1 Real.pi_pos
    have h2 := mul_lt_mul_of_pos_left ht.2 Real.pi_pos
    exact ⟨hr, by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
  let f := fun z : ℂ => ro (Real.pi * (-a) / 4) * z
  have he : Complex.polarCoord.symm (r,θ) = f (point r t) := by
    rw [Complex.polarCoord_symm_apply]
    dsimp only [f, θ]
    rw [point_add, point, ro, exp_ofReal_mul_I, mul_comm]
  have hi := Complex.polarCoord.right_inv hp
  have hz := Complex.polarCoord.map_target hp
  rw [he, Complex.polarCoord_apply] at hi
  rw [he, Complex.polarCoord_source] at hz
  constructor
  · change (‖f (point r t)‖, a + 4 * arg (f (point r t)) / Real.pi) = (r,t)
    obtain ⟨h1,h2⟩ := Prod.mk.inj hi
    rw [h1,h2]
    congr 1
    unfold θ
    field_simp [Real.pi_ne_zero]
    ring
  · have hf : ContDiffAt ℝ ∞ f (point r t) := contDiffAt_const.mul contDiffAt_id
    have hl : ContDiffAt ℝ ∞ Complex.log (f (point r t)) :=
      (Complex.contDiffAt_log hz).restrict_scalars ℝ
    have ha : ContDiffAt ℝ ∞ arg (f (point r t)) := by
      rw [show arg = imCLM ∘ Complex.log from (funext Complex.log_im).symm]
      exact imCLM.contDiff.contDiffAt.comp _ hl
    exact (hf.norm ℂ (slitPlane_ne_zero hz)).prodMk
      (contDiffAt_const.add ((contDiffAt_const.mul (ha.comp _ hf)).div_const Real.pi))

/-- The signed distance parameter from B. Opposite phases have identical coordinates. -/
def signed (z : ℂ) : ℝ := (z ^ 2).re / normSq z

theorem signed_neg (z : ℂ) : signed (-z) = signed z := by
  rw [signed, neg_sq, normSq_neg, signed]

theorem signed_bound (z : ℂ) : |signed z| ≤ 1 := by
  by_cases hz : z = 0
  · simp [signed, hz]
  rw [signed, abs_div, abs_of_nonneg (normSq_nonneg z), div_le_iff₀ (normSq_pos.mpr hz), one_mul]
  exact (abs_re_le_norm (z ^ 2)).trans
    ((Complex.norm_pow z 2).trans (Complex.normSq_eq_norm_sq z).symm).le

theorem smooth_signed : ContDiffOn ℝ ∞ signed annulus := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => (z ^ 2).re) :=
    reCLM.contDiff.comp (contDiff_id.pow 2)
  exact h.contDiffOn.div contDiff_normSq'.contDiffOn fun z hz =>
    ne_of_gt (lt_trans (by norm_num) hz.1)

theorem square_point (r t : ℝ) :
    point r t ^ 2 = ro (Real.pi * t / 2) * ((r * r : ℝ) : ℂ) := by
  rw [point, mul_pow, ← ofReal_pow, sq (ro _), ← ro_add,
    show Real.pi * t / 4 + Real.pi * t / 4 = Real.pi * t / 2 by ring, sq]

theorem signed_point {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    signed (point r t) = Real.cos (Real.pi * t / 2) := by
  rw [signed, radius_point, square_point, re_mul_ofReal, ro, exp_ofReal_mul_I_re,
    mul_div_cancel_right₀ _ (mul_ne_zero hr hr)]

/-- Fold back to the physical segment, with B at one and the hole at zero. -/
def folded (z : ℂ) := 1 - signed z ^ 2

theorem folded_mem (z : ℂ) : folded z ∈ unitInterval := by
  have h := signed_bound z
  unfold folded
  constructor
  · nlinarith [sq_abs (signed z), abs_nonneg (signed z)]
  · linarith [sq_nonneg (signed z)]

theorem smooth_folded : ContDiffOn ℝ ∞ folded annulus :=
  contDiffOn_const.sub (smooth_signed.pow 2)

def holeRoot (t : ℝ) := Real.sin (Real.pi / 2 * t)
def vertexRoot (t : ℝ) := Real.cos (Real.pi / 2 * t)

theorem fold_eq {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    folded (point r t) = holeRoot t ^ 2 ∧ 1 - folded (point r t) = vertexRoot t ^ 2 ∧
    folded (point r t) = (1 - Real.cos (Real.pi * t)) / 2 := by
  unfold folded holeRoot vertexRoot
  rw [signed_point hr, show Real.pi * t / 2 = Real.pi / 2 * t by ring]
  have h1 := Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
  have h2 := Real.cos_two_mul (Real.pi / 2 * t)
  rw [show 2 * (Real.pi / 2 * t) = Real.pi * t by ring] at h2
  exact ⟨by linarith, by ring, by linarith⟩

/-- The second signed boundary coordinate. Both are smooth on the annulus, including seams. -/
def signedHole (z : ℂ) := (z ^ 2).im / normSq z

theorem smooth_signedHole : ContDiffOn ℝ ∞ signedHole annulus := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => (z ^ 2).im) :=
    imCLM.contDiff.comp (contDiff_id.pow 2)
  exact h.contDiffOn.div contDiff_normSq'.contDiffOn fun z hz =>
    ne_of_gt (lt_trans (by norm_num) hz.1)

theorem signed_roots {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    signedHole (point r t) = holeRoot t ∧ signed (point r t) = vertexRoot t := by
  constructor
  · rw [signedHole, radius_point, square_point, im_mul_ofReal, ro, exp_ofReal_mul_I_im,
      mul_div_cancel_right₀ _ (mul_ne_zero hr hr), holeRoot,
      show Real.pi * t / 2 = Real.pi / 2 * t by ring]
  · rw [signed_point hr, vertexRoot, show Real.pi * t / 2 = Real.pi / 2 * t by ring]

theorem boundary_squares {z : ℂ} (hz : z ≠ 0) :
    signedHole z ^ 2 = folded z ∧ signed z ^ 2 = 1 - folded z := by
  have hr := norm_ne_zero_iff.mpr hz
  have h := signed_roots hr (4 * arg z / Real.pi)
  have h' := fold_eq hr (4 * arg z / Real.pi)
  rw [point_arg] at h h'
  rw [h.1, h.2]
  exact ⟨h'.1.symm, h'.2.1.symm⟩

/-- The physical interval identifies exactly the translates and mirrors of each traversal. -/
theorem folded_eq_iff {r : ℝ} (hr : r ≠ 0) (t u : ℝ) :
    folded (point r t) = folded (point r u) ↔
      ∃ k : ℤ, u = 2 * (k : ℝ) + t ∨ u = 2 * (k : ℝ) - t := by
  have h : ∀ x y : ℝ, (1-x)/2 = (1-y)/2 ↔ x = y :=
    fun x y => ⟨fun _ => by linarith, fun _ => by linarith⟩
  rw [(fold_eq hr t).2.2, (fold_eq hr u).2.2, h, Real.cos_eq_cos_iff]
  refine exists_congr fun k => ?_
  constructor
  · rintro (he | he)
    · left; apply mul_left_cancel₀ Real.pi_ne_zero; linarith only [he]
    · right; apply mul_left_cancel₀ Real.pi_ne_zero; linarith only [he]
  · rintro (rfl | rfl)
    · left; ring
    · right; ring

theorem traversal_unique {r : ℝ} (hr : r ≠ 0) (x : unitInterval) :
    ∃! t : unitInterval, folded (point r t) = (x : ℝ) := by
  have hx : 1 - 2 * (x : ℝ) ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
  obtain ⟨θ,hθ,he⟩ := Real.surjOn_cos hx
  have hp := Real.pi_pos
  have ht : θ / Real.pi ∈ unitInterval :=
    ⟨div_nonneg hθ.1 hp.le, div_le_one_of_le₀ hθ.2 hp.le⟩
  refine ⟨⟨θ / Real.pi,ht⟩, ?_, ?_⟩
  · change folded (point r (θ / Real.pi)) = (x : ℝ)
    rw [(fold_eq hr _).2.2, mul_div_cancel₀ _ hp.ne', he]
    ring
  · intro t h
    rw [(fold_eq hr _).2.2] at h
    have hθ' : Real.pi * (t : ℝ) ∈ Set.Icc (0:ℝ) Real.pi :=
      ⟨mul_nonneg hp.le t.2.1, mul_le_of_le_one_right hp.le t.2.2⟩
    have he' : Real.pi * (t : ℝ) = θ := Real.injOn_cos hθ' hθ (by linarith)
    apply Subtype.ext
    exact (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans he')

/-- Edge parameter on one traversal, measured away from B. -/
def segment (t : unitInterval) : unitInterval :=
  ⟨vertexRoot t, by
    have hπ : 0 ≤ Real.pi / 2 := by positivity
    have h1 := mul_nonneg hπ t.2.1
    have h2 := mul_le_mul_of_nonneg_left t.2.2 hπ
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩, Real.cos_le_one _⟩⟩

/-- Interpolate in the abstract interval before mapping either edge into the target. -/
def blend (s : ℝ) (u : unitInterval) (z : ℂ) :=
  (1 - (u : ℝ)) * signed z + (u : ℝ) * signed (rot s z)

theorem continuous_blend (s : ℝ) : ContinuousOn
    (fun p : unitInterval × ℂ => blend s p.1 p.2) (Set.univ ×ˢ annulus) := by
  have hu : Continuous (fun p : unitInterval × ℂ => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hv := smooth_signed.continuousOn
  refine ((continuous_const.sub hu).continuousOn.mul (hv.comp continuousOn_snd ?_)).add
    (hu.continuousOn.mul (hv.comp ((contDiff_rot s).continuous.comp continuous_snd).continuousOn ?_))
  · exact fun _ hp => hp.2
  · exact fun p hp => (mem_rot s p.2).mpr hp.2

theorem blend_zero (s : ℝ) (z : ℂ) : blend s 0 z = signed z := by simp [blend]
theorem blend_one (s : ℝ) (z : ℂ) : blend s 1 z = signed (rot s z) := by simp [blend]

theorem stationary {s : ℝ} (hs : s = 1 ∨ s = -1) (u : unitInterval) {z : ℂ}
    (hz : normSq z ≤ 8 ∨ 9 ≤ normSq z) : blend s u z = signed z := by
  unfold blend
  rcases hz with h | h
  · rw [cell hs h, signed_neg]; ring
  · rw [strip s h]; ring

section Edges
variable {Z : Type*} [TopologicalSpace Z] (f g : C(unitInterval, Z))

/-- Both paths start at B and run towards the respective copies of the hole. -/
def walk (x : ℝ) : Z :=
  if 0 ≤ x then f (Set.projIcc 0 1 zero_le_one x) else g (Set.projIcc 0 1 zero_le_one (-x))

theorem continuous_walk (h : f 0 = g 0) : Continuous (walk f g) := by
  unfold walk
  have hp : Continuous (Set.projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
  refine Continuous.if_le (f.continuous.comp hp)
    (g.continuous.comp (hp.comp continuous_neg)) continuous_const continuous_id ?_
  intro x hx
  change (0 : ℝ) = x at hx
  subst x
  simp only [neg_zero, Set.projIcc_left]
  exact h

def deform (s : ℝ) (p : unitInterval × ℂ) := walk f g (blend s p.1 p.2)

theorem relative (h : f 0 = g 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ContinuousOn (deform f g s) (Set.univ ×ˢ annulus) ∧ ∀ z : ℂ,
      deform f g s (0,z) = walk f g (signed z) ∧
      deform f g s (1,z) = walk f g (signed (rot s z)) ∧
      (normSq z ≤ 8 ∨ 9 ≤ normSq z → ∀ u, deform f g s (u,z) = walk f g (signed z)) := by
  refine ⟨(continuous_walk f g h).comp_continuousOn (continuous_blend s), fun z => ?_⟩
  exact ⟨congrArg (walk f g) (blend_zero s z), congrArg (walk f g) (blend_one s z),
    fun hz u => congrArg (walk f g) (stationary hs u hz)⟩

theorem deform_range (s : ℝ) (p : unitInterval × ℂ) :
    deform f g s p ∈ Set.range f ∪ Set.range g := by
  unfold deform walk
  split
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

theorem deform_short (a : Z) (s : ℝ) (p : unitInterval × ℂ) :
    deform (ContinuousMap.const _ a) (ContinuousMap.const _ a) s p = a := by
  unfold deform walk
  split <;> rfl

theorem deform_return (s : ℝ) (u : unitInterval) (z : ℂ) :
    deform f g (-s) (unitInterval.symm u, rot s z) = deform f g s (u,z) := by
  apply congrArg (walk f g)
  simp only [blend, unitInterval.coe_symm_eq, rot_rot]
  ring

end Edges

section Charts

variable {J E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace F] [ChartedSpace E F] [TopologicalSpace G] [ChartedSpace E G]

/-- The closed region on which an exterior sheet permutation needs to be replaced. -/
def locus (P : Frame J E F annulus) : Set F := ⋃ j, (P.E j).symm '' band

theorem closed_locus [Finite J] [T2Space F] (P : Frame J E F annulus) :
    IsClosed (locus P) := by
  refine isClosed_iUnion_of_finite fun j => (compact_band.image_of_continuousOn ?_).isClosed
  exact (P.E j).continuousOn_symm.mono (by rw [P.target_eq]; exact band_sub)

theorem locus_iff (P : Frame J E F annulus) {j : J} {x : F} (hx : x ∈ (P.E j).source) :
    x ∈ locus P ↔ P.E j x ∈ Ribbon.band := by
  constructor
  · intro h
    obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp h
    obtain ⟨hi,he⟩ := P.symm_source i (band_sub hz)
    obtain rfl := P.disj i j _ hi hx
    rwa [he]
  · exact fun h => Set.mem_iUnion.mpr ⟨j,_,h,(P.E j).left_inv hx⟩

variable (P : Frame J E F annulus) (Q : Frame J E G annulus)

/-- The exterior data required on the two collars in the given charts. -/
structure Exterior (k : F → G) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ k (locus P)ᶜ
  outer : ∀ j, ∀ z ∈ annulus, 9 < normSq z → k ((P.E j).symm z) = (Q.E j).symm z
  inner : ∀ j, ∀ z ∈ annulus, normSq z < 8 → k ((P.E j).symm z) = (Q.E j).symm (-z)

variable {P Q} {k : F → G} {l : G → F} {s : ℝ}

theorem exterior_cases {z : ℂ} (hz : z ∉ band) : normSq z < 8 ∨ 9 < normSq z :=
  or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun h' => hz ⟨le_of_not_gt h,h'⟩

theorem outside (hk : Exterior P Q k) (hs : s = 1 ∨ s = -1) {x : F} (hx : x ∉ locus P) :
    glue P Q (rot s) k x = k x := by
  by_cases h : ∃ j, x ∈ (P.E j).source
  · obtain ⟨j,hj⟩ := h
    have he := P.mem_N hj
    rw [glue_in P Q (rot s) k hj]
    rcases exterior_cases (mt (locus_iff P hj).mpr hx) with h1 | h1
    · rw [cell hs h1.le, ← hk.inner j _ he h1, (P.E j).left_inv hj]
    · rw [strip s h1.le, ← hk.outer j _ he h1, (P.E j).left_inv hj]
  · unfold glue; rw [dif_neg h]

theorem smooth_glue [Finite J] [T2Space F] (hk : Exterior P Q k) (hs : s = 1 ∨ s = -1) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (glue P Q (rot s) k) := by
  intro x
  by_cases h : ∃ j, x ∈ (P.E j).source
  · obtain ⟨j,hj⟩ := h
    have hi : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y => (Q.E j).symm (rot s (P.E j y)))
        (P.E j).source :=
      (Q.smooth_symm j).comp ((contDiff_rot s).contMDiff.comp_contMDiffOn (P.smooth j))
        fun _ hy => (mem_rot s _).mpr (P.mem_N hy)
    exact (hi.congr fun _ hy => glue_in P Q (rot s) k hy).contMDiffAt ((P.E j).open_source.mem_nhds hj)
  · have hx : x ∈ (locus P)ᶜ := by
      intro hm
      obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hm
      exact h ⟨j,(P.symm_source j (band_sub hz)).1⟩
    exact (hk.smooth.congr fun _ hy => outside hk hs hy).contMDiffAt
      ((closed_locus P).isOpen_compl.mem_nhds hx)

theorem undo_glue (hk : Exterior P Q k) (hl : Exterior Q P l)
    (hkl : ∀ x ∉ locus P, k x ∉ locus Q ∧ l (k x) = x)
    (hs : s = 1 ∨ s = -1) {t : ℝ} (ht : t = 1 ∨ t = -1) (hinv : ∀ z, rot t (rot s z) = z)
    (x : F) : glue Q P (rot t) l (glue P Q (rot s) k x) = x := by
  by_cases hx : x ∈ locus P
  · obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨h1,h2⟩ := P.symm_source j (band_sub hz)
    obtain ⟨h3,h4⟩ := Q.symm_source j ((mem_rot s z).mpr (band_sub hz))
    rw [glue_in P Q (rot s) k h1, h2, glue_in Q P (rot t) l h3, h4, hinv]
  · rw [outside hk hs hx, outside hl ht (hkl x hx).1, (hkl x hx).2]

/-- The same chart formula works in the reverse direction with the opposite sign. -/
theorem transplant [Finite J] [T2Space F] [T2Space G]
    (hk : Exterior P Q k) (hl : Exterior Q P l)
    (hkl : ∀ x ∉ locus P, k x ∉ locus Q ∧ l (k x) = x)
    (hlk : ∀ x ∉ locus Q, l x ∉ locus P ∧ k (l x) = x) (hs : s = 1 ∨ s = -1) :
    ∃ h : F ≃ₜ G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h.symm ∧
      (∀ j, ∀ z ∈ annulus, h ((P.E j).symm z) = (Q.E j).symm (rot s z)) ∧
      (∀ x ∉ locus P, h x = k x) ∧
      (∀ j, ∀ z ∈ annulus, h.symm ((Q.E j).symm z) = (P.E j).symm (rot (-s) z)) ∧
      ∀ x ∉ locus Q, h.symm x = l x := by
  have ht : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  have h1 := smooth_glue hk hs
  have h2 := smooth_glue hl ht
  refine ⟨{ toFun := glue P Q (rot s) k
            invFun := glue Q P (rot (-s)) l
            left_inv := undo_glue hk hl hkl hs ht (rot_rot s)
            right_inv := undo_glue hl hk hlk ht hs (rot_back s)
            continuous_toFun := h1.continuous
            continuous_invFun := h2.continuous }, h1, h2, fun j z hz => ?_,
    fun _ hx => outside hk hs hx, fun j z hz => ?_, fun _ hx => outside hl ht hx⟩
  · obtain ⟨h3,h4⟩ := P.symm_source j hz
    exact (glue_in P Q (rot s) k h3).trans (by rw [h4])
  · obtain ⟨h3,h4⟩ := Q.symm_source j hz
    exact (glue_in Q P (rot (-s)) l h3).trans (by rw [h4])

/-- A nested sheet permutation may permute annuli and move their phase origins.
It transports source and destination by the same rotation. -/
def Carries (A B : Frame J E F annulus) (U : Set F) (d : F → F) : Prop :=
  ∀ j, ∃ i a, normSq a = 1 ∧ ∀ z ∈ Ribbon.band,
    (A.E j).symm z ∉ U ∧ (B.E j).symm z ∉ U ∧
    d ((A.E j).symm z) = (A.E i).symm (a * z) ∧
    d ((B.E j).symm z) = (B.E i).symm (a * z)

theorem commute_inside {A B : Frame J E F annulus} {U : Set F} {d h b : F → F}
    (hi : ∀ j, ∀ z ∈ annulus, h ((A.E j).symm z) = (B.E j).symm (rot s z))
    (ho : ∀ x ∉ U, b x = d x) (hc : Carries A B U d) {x : F} (hx : x ∈ locus A) :
    b (h x) = h (b x) := by
  obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨i,a,ha,hj⟩ := hc j
  have hw := (band_rot s z).mpr hz
  have hz' : a * z ∈ annulus := by
    simp only [annulus, Set.mem_ofPred_eq, normSq_mul, ha, one_mul]
    exact band_sub hz
  rw [hi j z (band_sub hz), ho _ (hj _ hw).2.1, (hj _ hw).2.2.2,
    ho _ (hj _ hz).1, (hj _ hz).2.2.1, hi i _ hz', rot_unit s ha]

theorem transplant_commute {K : Type*} {A B : Frame J E F annulus}
    {C D : Frame K E F annulus} {t : ℝ} {a b c d : F → F}
    (ha : ∀ j, ∀ z ∈ annulus, a ((A.E j).symm z) = (B.E j).symm (rot s z))
    (hc : ∀ x ∉ locus A, a x = c x)
    (hb : ∀ j, ∀ z ∈ annulus, b ((C.E j).symm z) = (D.E j).symm (rot t z))
    (hd : ∀ x ∉ locus C, b x = d x)
    (hc' : Carries C D (locus A) c) (hd' : Carries A B (locus C) d)
    (hout : ∀ x ∉ locus A, x ∉ locus C → c x ∉ locus C ∧ d x ∉ locus A ∧ d (c x) = c (d x)) :
    Function.Commute b a := by
  intro x
  by_cases h : x ∈ locus A
  · exact commute_inside ha hd hd' h
  by_cases h' : x ∈ locus C
  · exact (commute_inside hb hc hc' h').symm
  obtain ⟨h1,h2,h3⟩ := hout x h h'
  rw [hc x h, hd _ h1, h3, hd x h', hc _ h2]

end Charts

section Homotopy
variable {J E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace F] [ChartedSpace E F] [TopologicalSpace Z]

/-- The supported homotopy on the surface. A constant pair of paths handles a short ribbon. -/
theorem glue_relative [Finite J] [T2Space F] (P : Frame J E F annulus)
    (a b : C(F,Z)) (f g : J → C(unitInterval,Z)) (h : ∀ j, f j 0 = g j 0)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (ha : ∀ j, ∀ z ∈ annulus, a ((P.E j).symm z) = walk (f j) (g j) (signed z))
    (hb : ∀ j, ∀ z ∈ annulus, b ((P.E j).symm z) = walk (f j) (g j) (signed (rot s z)))
    (hout : ∀ x ∉ locus P, a x = b x) :
    ∃ H : a.HomotopyRel b (locus P)ᶜ, ∀ j, ∀ z ∈ annulus, ∀ u,
      H (u, (P.E j).symm z) = deform (f j) (g j) s (u,z) := by
  classical
  let H : unitInterval × F → Z := fun p =>
    if hx : ∃ j, p.2 ∈ (P.E j).source then
      deform (f hx.choose) (g hx.choose) s (p.1, P.E hx.choose p.2)
    else a p.2
  have hi : ∀ j, ∀ x ∈ (P.E j).source, ∀ u,
      H (u,x) = deform (f j) (g j) s (u,P.E j x) := by
    intro j x hx u
    have hx' : ∃ i, x ∈ (P.E i).source := ⟨j,hx⟩
    dsimp only [H]
    rw [dif_pos hx', P.disj _ _ x hx'.choose_spec hx]
  have ho : ∀ x ∉ locus P, ∀ u, H (u,x) = a x := by
    intro x hx u
    by_cases hx' : ∃ i, x ∈ (P.E i).source
    · obtain ⟨j,hj⟩ := hx'
      have he := P.mem_N hj
      have hz := (exterior_cases (mt (locus_iff P hj).mpr hx)).imp le_of_lt le_of_lt
      rw [hi j x hj u, ((relative _ _ (h j) hs).2 _).2.2 hz u, ← ha j _ he,
        (P.E j).left_inv hj]
    · dsimp only [H]
      rw [dif_neg hx']
  have hc : Continuous H := by
    rw [continuous_iff_continuousAt]
    rintro ⟨u,x⟩
    by_cases hx : x ∈ locus P
    · obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
      have hj := (P.symm_source j (band_sub hz)).1
      have he : ContinuousOn (fun p : unitInterval × F => (p.1, P.E j p.2))
          (Set.univ ×ˢ (P.E j).source) :=
        continuousOn_fst.prodMk ((P.E j).continuousOn.comp continuousOn_snd fun _ hp => hp.2)
      have hD := (relative _ _ (h j) hs).1.comp he fun p hp =>
        ⟨Set.mem_univ _, P.mem_N hp.2⟩
      have hH : ContinuousOn H (Set.univ ×ˢ (P.E j).source) :=
        hD.congr fun p hp => hi j p.2 hp.2 p.1
      exact hH.continuousAt ((isOpen_univ.prod (P.E j).open_source).mem_nhds
        ⟨Set.mem_univ u,hj⟩)
    · have hH : ContinuousOn H (Set.univ ×ˢ (locus P)ᶜ) :=
        (a.continuous.comp continuous_snd).continuousOn.congr fun p hp => ho p.2 hp.2 p.1
      exact hH.continuousAt ((isOpen_univ.prod (closed_locus P).isOpen_compl).mem_nhds
        ⟨Set.mem_univ u,hx⟩)
  have hab : ∀ x, H (0,x) = a x ∧ H (1,x) = b x := by
    intro x
    by_cases hx : x ∈ locus P
    · obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hj,he⟩ := P.symm_source j (band_sub hz)
      rw [hi j _ hj 0, hi j _ hj 1, he, ha j z (band_sub hz), hb j z (band_sub hz)]
      exact ⟨((relative _ _ (h j) hs).2 z).1, ((relative _ _ (h j) hs).2 z).2.1⟩
    · exact ⟨ho x hx 0, (ho x hx 1).trans (hout x hx)⟩
  refine ⟨{ toFun := H
            continuous_toFun := hc
            map_zero_left := fun x => (hab x).1
            map_one_left := fun x => (hab x).2
            prop' := fun u x hx => ho x hx u }, fun j z hz u => ?_⟩
  obtain ⟨hj,he⟩ := P.symm_source j hz
  exact (hi j _ hj u).trans (by rw [he])

end Homotopy

end
end Helper6.Ribbon

namespace Helper6
open Finset Filter Topology
variable {n : ℕ} {δ τ r : ℝ}

namespace FlagMap

set_option maxHeartbeats 900000 in
/-- Only the facets through the flag can occur sufficiently close to it. -/
theorem incident (hn : 2 ≤ n) (h : CutScale n τ r) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1)
    {x : Fin (n-1) → ℝ} (hx : TailPoint (n := n) δ x) :
    ∀ᶠ z in 𝓝 ((x,τ,τ) : TileAmbient n), ∀ L, LabelAt (n := n) δ τ r z.1 z.2 L →
      ∃ i : Fin n, L = firstColours n i.val ∧ (flagChart (n := n) δ τ z).2 i = 0 := by
  let b : TileAmbient n := (x,τ,τ)
  have aux : ∀ S : Set (TileAmbient n), IsClosed S → ∀ᶠ z in 𝓝 b, z ∈ S → b ∈ S := by
    intro S hs
    by_cases he : b ∈ S
    · exact Eventually.of_forall fun _ _ => he
    exact (hs.isOpen_compl.eventually_mem he).mono fun _ hy hz => (hy hz).elim
  have hp : ∀ᶠ z in 𝓝 b, ∀ (d : Chord n) (t : ℝ), t = τ ∨ t = 0 → parSign z.2 d = t → parSign b.2 d = t := by
    refine eventually_all.mpr fun d => ?_
    have hc := par_cont (X := TileAmbient n) continuous_snd d
    filter_upwards [aux _ (isClosed_eq hc (continuous_const (y := τ))),
      aux _ (isClosed_eq hc (continuous_const (y := (0 : ℝ))))] with z ht hz t he hzt
    rcases he with rfl | rfl
    · exact ht hzt
    · exact hz hzt
  have hw : ∀ᶠ z in 𝓝 b, ∀ (c : CutWall n) L,
      ell δ z.1 c.val = 0 → Hits r c (parSign z.2) L →
      ell δ x c.val = 0 ∧ Hits r c (parSign (τ,τ)) L := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun L => ?_
    have hc : Continuous fun z : TileAmbient n => ell δ z.1 c.val := by unfold ell lam; fun_prop
    filter_upwards [aux _ (isClosed_eq hc (continuous_const (y := (0 : ℝ)))),
      aux _ (closed_hits h.pos continuous_snd c L)] with z he hh ha ht
    exact ⟨he ha, hh ht⟩
  filter_upwards [hp, hw] with z hz hw L hL
  have hP := corner_panel hn h
  rcases hL with ⟨a,ha,rfl⟩ | ⟨d,hd,hd0,rfl⟩ | ⟨c,hc,hh⟩
  · have ha' : LabelAt (n := n) δ τ r x (τ,τ) {a} :=
      Or.inl ⟨a,hz _ _ (Or.inl rfl) ha,rfl⟩
    have he := mem_singleton.mp (ha'.corner h hP (a := 0) (by simp [parSign]))
    subst a
    refine ⟨⟨0,by omega⟩, ?_, ?_⟩
    · ext i
      rw [mem_singleton, first_mem, Fin.ext_iff]
      change i.val = 0 ↔ i.val ≤ 0
      omega
    · simpa [flagChart, flagValue, parSign, sub_eq_zero] using ha
  · let e : Chord n := (⟨0,by omega⟩,⟨1,by omega⟩)
    have he : e.1 < e.2 := Nat.zero_lt_one
    have hd' : parSign (τ,τ) d = 0 := hz _ _ (Or.inr rfl) hd0
    have heq := (hP.position h).separate hd.1 he (hd.uncrossed he)
      (by rw [hd', abs_zero]; exact h.pos.le) (by simpa [parSign,e] using h.pos.le)
    subst d
    refine ⟨⟨1,by omega⟩, ?_, ?_⟩
    · ext i
      simp only [first_mem, ends, mem_insert, mem_singleton, Fin.ext_iff, e]
      omega
    · simpa [flagChart, flagValue, parSign, e] using hd0
  · obtain ⟨hc', hh'⟩ := hw c L hc hh
    obtain ⟨j,hj,hjn,hj'⟩ := (hx.feasible hn hδ hb c.val c.property).2 hc'
    refine ⟨⟨j,hjn⟩, (hits_tail_iff h hj' hj hjn).mp hh', ?_⟩
    simpa [flagChart, flagValue, show j ≠ 0 by omega, show j ≠ 1 by omega, hj'] using hc

def Separates (i : Fin n) (L : Finset (Fin (n+1))) : Prop :=
  firstColours n i.val ⊆ L ∧ i.succ ∉ L

theorem sep_self (i : Fin n) : Separates i (firstColours n i.val) :=
  ⟨Finset.Subset.refl _, fun h => (Nat.lt_succ_self i.val).not_ge (first_mem.mp h)⟩

theorem sep_index {i j : Fin n} (h : Separates i (firstColours n j.val)) : i = j := by
  have h1 := first_mem.mp (h.1 (show i.castSucc ∈ firstColours n i.val from first_mem.mpr le_rfl))
  have h2 := mt first_mem.mpr h.2
  change i.val ≤ j.val at h1
  change ¬ i.val + 1 ≤ j.val at h2
  exact Fin.ext (by omega)

theorem forces {z : Tile n δ τ} (hn : 2 ≤ n) (h : CutScale n τ r) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1)
    (hs : ∀ i : Fin n, ∃ L, Separates i L ∧ TileFaces r z L) :
    flagChart (n := n) δ τ z.val = 0 := by
  have hf : FullFlag (n := n) δ τ r z.val.1 z.val.2 := by
    intro k hk
    let i : Fin n := ⟨k,hk⟩
    obtain ⟨L,hL,hl⟩ := hs i
    suffices L = firstColours n k by rw [← this]; exact hl
    refine Finset.Subset.antisymm ?_ hL.1
    intro a ha
    apply first_mem.mpr
    by_contra! he
    let j : Fin n := ⟨a.val-1,by omega⟩
    have hj : j.succ = a := Fin.ext (show a.val - 1 + 1 = a.val by omega)
    obtain ⟨K,hK,hk'⟩ := hs j
    rcases LabelAt.compare hl hk' h hδ hb z.property with h1 | h2
    · exact hK.2 (by rw [hj]; exact h1 ha)
    · have ha' : k + 1 ≠ a.val := by
        intro heq
        apply hL.2
        rw [show i.succ = a from Fin.ext heq]
        exact ha
      exact hL.2 (h2 (hK.1 (first_mem.mpr (show k+1 ≤ a.val-1 by omega))))
  obtain ⟨x,hx⟩ := tailPoint_exists hn δ
  let b : Tile n δ τ := ⟨(x,τ,τ),hx.1,
    fun c hc => (hx.feasible hn hδ hb c hc).1,corner_panel hn h⟩
  have heq : z = b := (unique_flag hn h hδ hb).unique hf (hx.flag hn h)
  rw [heq]
  exact (flagChart_zero hn b.val).mpr ⟨hx,rfl⟩

variable (H : TileAmbient n ≃ₜ ℝ × (Fin n → ℝ))

theorem box (hH : ∀ z, H z = flagChart (n := n) δ τ z)
    (hn : 2 ≤ n) (h : CutScale n τ r) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ z : Tile n δ τ, ‖(H z.val).2‖ ≤ 3*ε →
        (∀ i, 0 ≤ (H z.val).2 i) ∧ ∀ L, TileFaces r z L →
          ∃ i : Fin n, L = firstColours n i.val ∧ (H z.val).2 i = 0) ∧
      ∀ v : Fin n → ℝ, ‖v‖ ≤ ε → (∀ i, 0 ≤ v i) →
        OnTile (n := n) δ τ (H.symm (0,v)).1 (H.symm (0,v)).2 := by
  obtain ⟨x,hx⟩ := tailPoint_exists hn δ
  have h0 : H (x,τ,τ) = 0 := by rw [hH]; exact (flagChart_zero hn _).mpr ⟨hx,rfl⟩
  let g := fun v : Fin n → ℝ => H.symm (0,v)
  have hg : Continuous g := H.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have he := hg.continuousAt (x := 0)
  have hg0 : g 0 = (x,τ,τ) := H.symm_apply_eq.mpr h0.symm
  rw [ContinuousAt, hg0] at he
  obtain ⟨R,hR,hr⟩ := Metric.eventually_nhds_iff.mp
    (he.eventually ((hx.orthant hn h hδ hb).and (incident hn h hδ hb hx)))
  refine ⟨R/4,by positivity,?_,?_⟩
  · intro z hz
    have hv := hr (show dist (H z.val).2 0 < R by rw [dist_zero_right]; linarith)
    have hz0 : (H z.val).1 = 0 := by rw [hH]; exact z.property.total
    have hz' : g (H z.val).2 = z.val := H.symm_apply_eq.mpr (Prod.ext hz0.symm rfl)
    rw [hz', ← hH] at hv
    exact ⟨(hv.1.mp z.property).2, hv.2⟩
  · intro v hv hp
    have ht := (hr (show dist v 0 < R by rw [dist_zero_right]; linarith)).1
    rw [← hH, show H (g v) = (0,v) from H.apply_symm_apply _] at ht
    exact ht.mpr ⟨rfl,hp⟩

variable {ε : ℝ}

set_option maxHeartbeats 900000 in
/-- A continuous penalty for each label. In the inner box, only the prefixes
can have penalty below ε and their penalties are the chart coordinates. -/
theorem penalties (h : CutScale n τ r) (he : 0 < ε)
    (hl : ∀ z : Tile n δ τ, ‖(H z.val).2‖ ≤ 3*ε →
      (∀ i, 0 ≤ (H z.val).2 i) ∧ ∀ L, TileFaces r z L →
        ∃ i : Fin n, L = firstColours n i.val ∧ (H z.val).2 i = 0) :
    ∃ d : Finset (Fin (n+1)) → Tile n δ τ → ℝ, (∀ L, Continuous (d L)) ∧
      (∀ L z, 0 ≤ d L z) ∧ (∀ z L, TileFaces r z L → d L z = 0) ∧
      (∀ (z : Tile n δ τ) L, 2*ε < ‖(H z.val).2‖ → d L z = 0 → TileFaces r z L) ∧
      ∀ z : Tile n δ τ, ‖(H z.val).2‖ ≤ 2*ε →
        (∀ i : Fin n, d (firstColours n i.val) z = (H z.val).2 i) ∧
        ∀ L, d L z < ε → ∃ i : Fin n, L = firstColours n i.val := by
  classical
  let B := fun L => {z : Tile n δ τ | TileFaces r z L}
  let D := fun L (z : Tile n δ τ) =>
    if (B L).Nonempty then Metric.infDist z (B L) else (1 : ℝ)
  have hc : ∀ L, Continuous (D L) := by
    intro L
    unfold D
    split_ifs
    · exact Metric.continuous_infDist_pt _
    · exact continuous_const
  have hd : ∀ L z, 0 ≤ D L z ∧ (D L z = 0 ↔ TileFaces r z L) := by
    intro L z
    have hB : IsClosed (B L) :=
      closed_labelAt h.pos continuous_subtype_val.snd continuous_subtype_val.fst L
    unfold D
    split
    · rename_i ht
      exact ⟨Metric.infDist_nonneg, (hB.mem_iff_infDist_zero ht).symm⟩
    · rename_i ht
      exact ⟨zero_le_one, iff_of_false one_ne_zero fun hz => ht ⟨z,hz⟩⟩
  let f := fun (L : Finset (Fin (n+1))) (z : Tile n δ τ) =>
    if u : ∃ i : Fin n, L = firstColours n i.val then |(H z.val).2 u.choose| else ε
  have hf : ∀ i : Fin n, ∀ z, f (firstColours n i.val) z = |(H z.val).2 i| := by
    intro i z
    have hu : ∃ j : Fin n, firstColours n i.val = firstColours n j.val := ⟨i,rfl⟩
    have hij : i = hu.choose := by
      apply sep_index
      rw [← hu.choose_spec]
      exact sep_self i
    unfold f
    rw [dif_pos hu, ← hij]
  let a := fun z : Tile n δ τ => max 0 (‖(H z.val).2‖ - 2*ε)
  let d := fun L z => a z * D L z + max 0 (1 - a z / ε) * f L z
  have hnn : ∀ L z, 0 ≤ max 0 (1 - a z / ε) * f L z := by
    intro L z
    refine mul_nonneg (le_max_left _ _) ?_
    unfold f
    split
    · exact abs_nonneg _
    · exact he.le
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · intro L
    have hfc : Continuous (f L) := by unfold f; split_ifs <;> fun_prop
    have ha : Continuous a := by unfold a; fun_prop
    exact (ha.mul (hc L)).add ((continuous_const.max
      (continuous_const.sub (ha.div_const ε))).mul hfc)
  · intro L z
    exact add_nonneg (mul_nonneg (le_max_left _ _) (hd L z).1) (hnn L z)
  · intro z L hz
    unfold d
    rw [(hd L z).2.mpr hz, mul_zero, zero_add]
    by_cases hs : ‖(H z.val).2‖ ≤ 3*ε
    · obtain ⟨i,rfl,hi⟩ := (hl z hs).2 L hz
      rw [hf,hi,abs_zero,mul_zero]
    · have ha : ε ≤ a z := le_max_of_le_right (by linarith)
      have hh : 1 - a z / ε ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ he).mpr (by simpa using ha))
      rw [max_eq_left hh,zero_mul]
  · intro z L hs hz
    have ha : 0 < a z := lt_max_of_lt_right (sub_pos.mpr hs)
    apply (hd L z).2.mp
    by_contra hne
    have hh := mul_pos ha (lt_of_le_of_ne (hd L z).1 (Ne.symm hne))
    exact (add_pos_of_pos_of_nonneg hh (hnn L z)).ne' hz
  · intro z hs
    have ha : a z = 0 := max_eq_left (sub_nonpos.mpr hs)
    have eq : ∀ L, d L z = f L z := by intro L; simp [d,ha]
    refine ⟨fun i => ?_, fun L hh => ?_⟩
    · rw [eq,hf,abs_of_nonneg ((hl z (by linarith)).1 i)]
    · rw [eq] at hh
      by_contra hnone
      simp [f,hnone] at hh

set_option maxHeartbeats 900000 in
/-- The cap falls at least as low as the cheapest separator of one of the
adjacent pairs outside the coordinate box. -/
theorem cap (hH : ∀ z, H z = flagChart (n := n) δ τ z)
    (hn : 2 ≤ n) (h : CutScale n τ r) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) (he : 0 < ε)
    (d : Finset (Fin (n+1)) → Tile n δ τ → ℝ) (hc : ∀ L, Continuous (d L))
    (hd : ∀ L z, 0 ≤ d L z)
    (ho : ∀ (z : Tile n δ τ) L, 2*ε < ‖(H z.val).2‖ → d L z = 0 → TileFaces r z L)
    (hi : ∀ z : Tile n δ τ, ‖(H z.val).2‖ ≤ 2*ε →
      (∀ i : Fin n, d (firstColours n i.val) z = (H z.val).2 i) ∧
      ∀ L, d L z < ε → ∃ i : Fin n, L = firstColours n i.val) :
    ∃ t : Tile n δ τ → ℝ, Continuous t ∧ (∀ z, 0 < t z) ∧ (∀ z, t z ≤ ε) ∧
      (∀ z : Tile n δ τ, ‖(H z.val).2‖ ≤ ε → t z = ε) ∧
      ∀ z, (∀ i : Fin n, ∃ L, Separates i L ∧ d L z < t z) → ‖(H z.val).2‖ ≤ 2*ε := by
  classical
  let S := fun i : Fin n => univ.filter (Separates i)
  have hs : ∀ i, (S i).Nonempty := fun i => ⟨_,mem_filter.mpr ⟨mem_univ _,sep_self i⟩⟩
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  let m := fun i z => (S i).inf' (hs i) (fun L => d L z)
  let M := fun z => univ.sup' hu (fun i => m i z)
  have cm : ∀ i, Continuous (m i) :=
    fun i => Continuous.finset_inf'_apply (f := d) (hs i) fun L _ => hc L
  have cM : Continuous M := Continuous.finset_sup'_apply (f := m) hu fun i _ => cm i
  have hM : ∀ z, M z ≤ 0 → ‖(H z.val).2‖ = 0 := by
    intro z hz
    have hall : ∀ i : Fin n, ∃ L, Separates i L ∧ d L z = 0 := by
      intro i
      obtain ⟨L,hL,heq⟩ := exists_mem_eq_inf' (hs i) (fun L => d L z)
      have hm : m i z ≤ M z := le_sup' (fun j => m j z) (mem_univ i)
      change m i z = d L z at heq
      rw [heq] at hm
      exact ⟨L,(mem_filter.mp hL).2,le_antisymm (hm.trans hz) (hd L z)⟩
    rcases le_or_gt ‖(H z.val).2‖ (2*ε) with ht | ht
    · have heq : (H z.val).2 = 0 := by
        funext i
        obtain ⟨L,hL,hzL⟩ := hall i
        obtain ⟨j,rfl⟩ := (hi z ht).2 L (hzL.trans_lt he)
        have hij := sep_index hL
        subst j
        exact ((hi z ht).1 i).symm.trans hzL
      rw [heq,norm_zero]
    · have hf : flagChart (n := n) δ τ z.val = 0 := by
        apply forces hn h hδ hb
        intro i
        obtain ⟨L,hL,hzL⟩ := hall i
        exact ⟨L,hL,ho z L ht hzL⟩
      rw [hH,hf]
      exact norm_zero
  let t := fun z : Tile n δ τ => min ε (max (2*ε - ‖(H z.val).2‖) (M z))
  refine ⟨t,continuous_const.min ((continuous_const.sub
    (H.continuous.comp continuous_subtype_val).snd.norm).max cM),?_,
    fun _ => min_le_left _ _,?_,?_⟩
  · intro z
    apply lt_min he
    rcases lt_or_ge 0 (M z) with hpos | hneg
    · exact lt_max_of_lt_right hpos
    · exact lt_max_of_lt_left (by rw [hM z hneg]; linarith)
  · intro z hz
    exact min_eq_left (le_max_of_le_left (by linarith))
  · intro z hz
    have hm : M z < t z := (sup'_lt_iff (f := fun i => m i z) hu).mpr fun i _ => by
      obtain ⟨L,hL,hzL⟩ := hz i
      exact (inf'_le (fun K => d K z) (show L ∈ S i from
        mem_filter.mpr ⟨mem_univ _,hL⟩)).trans_lt hzL
    by_contra! hbad
    have hm' := hm.trans_le (min_le_right _ _)
    rcases lt_max_iff.mp hm' with hlt | hlt
    · have hz0 := hM z (by linarith)
      linarith
    · exact lt_irrefl _ hlt

structure Weights (r ε : ℝ) (w : Tile n δ τ → Fin (n+1) → ℝ) : Prop where
  cont : ∀ a, Continuous fun z => w z a
  nn : ∀ z a, 0 ≤ w z a
  bound : ∀ z a, w z a ≤ ε
  pos : ∀ z, ∃ a, 0 < w z a
  face : ∀ z L, TileFaces r z L → ∀ a, a ∉ L → w z a = 0
  extract : ∀ z, StrictAnti (w z) →
    w z 0 = ε ∧ ∀ i : Fin n, (H z.val).2 i = w z i.succ
  recover : ∀ z : Tile n δ τ, ‖(H z.val).2‖ ≤ ε → StrictAnti (H z.val).2 →
    w z 0 = ε ∧ ∀ i : Fin n, (H z.val).2 i = w z i.succ

set_option maxHeartbeats 900000 in
theorem weights (hH : ∀ z, H z = flagChart (n := n) δ τ z)
    (hn : 2 ≤ n) (h : CutScale n τ r) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) (he : 0 < ε)
    (hl : ∀ z : Tile n δ τ, ‖(H z.val).2‖ ≤ 3*ε →
      (∀ i, 0 ≤ (H z.val).2 i) ∧ ∀ L, TileFaces r z L →
        ∃ i : Fin n, L = firstColours n i.val ∧ (H z.val).2 i = 0) :
    ∃ w : Tile n δ τ → Fin (n+1) → ℝ, Weights H r ε w := by
  classical
  obtain ⟨d,hc,hd,hf,ho,hi⟩ := penalties H h he hl
  obtain ⟨t,ct,ht,ht',hts,htf⟩ := cap H hH hn h hδ hb he d hc hd ho hi
  let E := fun a : Fin (n+1) => univ.filter fun L : Finset (Fin (n+1)) => a ∉ L
  have hE : ∀ a, (E a).Nonempty := fun a => ⟨∅,mem_filter.mpr ⟨mem_univ _,notMem_empty _⟩⟩
  let w := fun z a => min (t z) ((E a).inf' (hE a) (fun L => d L z))
  have hw : ∀ z a, w z a ≤ t z := fun z a => min_le_left _ _
  have hwe : ∀ z a, w z a ≤ ε := fun z a => (hw z a).trans (ht' z)
  have hwn : ∀ z a, 0 ≤ w z a := fun z a => le_min (ht z).le
    ((le_inf'_iff (hE a) (fun K => d K z)).mpr fun L _ => hd L z)
  have hwd : ∀ z L a, a ∉ L → w z a ≤ d L z := fun z L a ha =>
    (min_le_right _ _).trans (inf'_le (fun K => d K z)
      (show L ∈ E a from mem_filter.mpr ⟨mem_univ _,ha⟩))
  have low : ∀ (z : Tile n δ τ), ‖(H z.val).2‖ ≤ ε →
      ∀ (a : Fin (n+1)) (b : ℝ), b ≤ ε →
        (∀ i : Fin n, i.val < a.val → b ≤ (H z.val).2 i) → b ≤ w z a := by
    intro z hz a b hb' hba
    refine le_min (hb'.trans_eq (hts z hz).symm) ((le_inf'_iff (hE a) (fun K => d K z)).mpr fun L hL => ?_)
    rcases lt_or_ge (d L z) ε with hlt | hge
    · obtain ⟨j,rfl⟩ := (hi z (by linarith)).2 L hlt
      rw [(hi z (by linarith)).1 j]
      exact hba j (lt_of_not_ge (mt first_mem.mpr (mem_filter.mp hL).2))
    · exact hb'.trans hge
  have hw0 : ∀ z : Tile n δ τ, ‖(H z.val).2‖ ≤ ε → w z 0 = ε :=
    fun z hz => le_antisymm (hwe z 0) (low z hz 0 ε le_rfl fun i hi => by change i.val < 0 at hi; omega)
  refine ⟨w,fun a => ct.min (Continuous.finset_inf'_apply (f := d) (hE a)
    fun L _ => hc L),hwn,hwe,?_,?_,?_,?_⟩
  · intro z
    suffices ∃ a : Fin (n+1), ∀ L, a ∉ L → 0 < d L z by
      obtain ⟨a,ha⟩ := this
      exact ⟨a,lt_min (ht z) ((lt_inf'_iff (f := fun K => d K z) (hE a)).mpr fun L hL => ha L (mem_filter.mp hL).2)⟩
    rcases le_or_gt ‖(H z.val).2‖ (2*ε) with hs | hs
    · refine ⟨0,fun L ha => lt_of_le_of_ne (hd L z) fun heq => ?_⟩
      obtain ⟨i,rfl⟩ := (hi z hs).2 L (heq.symm.trans_lt he)
      exact ha (first_mem.mpr (Nat.zero_le _))
    · obtain ⟨a,ha⟩ := tile_common_colour hn h hδ hb z
      exact ⟨a,fun L hL => lt_of_le_of_ne (hd L z) fun heq => hL (ha L (ho z L hs heq.symm))⟩
  · intro z L hL a ha
    exact le_antisymm ((hwd z L a ha).trans_eq (hf z L hL)) (hwn z a)
  · intro z hs
    have step : ∀ i : Fin n, ∃ L, Separates i L ∧ d L z = w z i.succ ∧ d L z < t z := by
      intro i
      have hlt : w z i.succ < t z := (hs (show (0 : Fin (n+1)) < i.succ from Nat.succ_pos i.val)).trans_le (hw z 0)
      obtain ⟨L,hL,heq⟩ := exists_mem_eq_inf' (hE i.succ) (fun K => d K z)
      have heq' : d L z = w z i.succ := by
        unfold w at hlt ⊢
        rw [heq] at hlt ⊢
        exact (min_eq_right (lt_of_not_ge fun hle =>
          hlt.not_ge (le_min le_rfl hle)).le).symm
      refine ⟨L,⟨?_, (mem_filter.mp hL).2⟩,heq',heq'.trans_lt hlt⟩
      intro a ha
      by_contra ha'
      have ha'' : a < i.succ := Nat.lt_succ_of_le (first_mem.mp ha)
      exact (hs ha'').not_ge ((hwd z L a ha').trans_eq heq')
    have hz := htf z fun i => by obtain ⟨L,hL,_,htL⟩ := step i; exact ⟨L,hL,htL⟩
    have heq : ∀ i : Fin n, (H z.val).2 i = w z i.succ := by
      intro i
      obtain ⟨L,hL,hv,htL⟩ := step i
      obtain ⟨j,rfl⟩ := (hi z hz).2 L (htL.trans_le (ht' z))
      have hij := sep_index hL
      subst j
      exact ((hi z hz).1 i).symm.trans hv
    refine ⟨hw0 z ((pi_norm_le_iff_of_nonneg he.le).mpr fun i => ?_),heq⟩
    rw [heq,Real.norm_eq_abs,abs_of_nonneg (hwn _ _)]
    exact hwe _ _
  · intro z hz hs
    refine ⟨hw0 z hz,fun i => le_antisymm ?_ ?_⟩
    · have hb' := (pi_norm_le_iff_of_nonneg he.le).mp hz i
      rw [Real.norm_eq_abs] at hb'
      apply low z hz _ _ ((le_abs_self _).trans hb')
      exact fun j hj => hs.antitone (show j ≤ i from Nat.le_of_lt_succ hj)
    · rw [← (hi z (by linarith)).1 i]
      exact hwd z _ _ (sep_self i).2

set_option maxHeartbeats 900000 in
/-- In the selected sector the mass left over from the last n coordinates
is assigned to colour zero. Thus normalization is the identity there. -/
theorem normalize {w : Tile n δ τ → Fin (n+1) → ℝ} (hw : Weights H r ε w)
    (he : 0 < ε) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ u : C(Tile n δ τ, TileTarget n), Respects r u ∧
      ∀ y : TileTarget n, (∀ a, 0 < y.val a) →
        (∀ i : Fin n, s i * y.val i.succ < ε * y.val 0) →
        StrictAnti (fun i => s i * y.val i.succ) →
        ‖(fun i => s i * y.val i.succ)‖ ≤ ε →
        ∀ z : Tile n δ τ, u z = y ↔ (H z.val).2 = fun i => s i * y.val i.succ := by
  let f := fun (z : Tile n δ τ) (i : Fin n) => w z i.succ / s i
  let S := fun z => ∑ i, f z i
  let v : Tile n δ τ → Fin (n+1) → ℝ := fun z =>
    Fin.cons (α := fun _ => ℝ) (w z 0 / ε * max 0 (1-S z)) (f z)
  let D := fun z => ∑ a, v z a
  have h0 : ∀ z, v z 0 = w z 0 / ε * max 0 (1-S z) := by intro z; simp [v]
  have hi : ∀ z (i : Fin n), v z i.succ = f z i := by intro z i; simp [v]
  have hsum : ∀ z, D z = v z 0 + S z := by
    intro z
    simp only [D,Fin.sum_univ_succ,hi,S]
  have hf : ∀ z i, 0 ≤ f z i := fun z i => div_nonneg (hw.nn _ _) (hs i).le
  have hS : ∀ z, 0 ≤ S z := fun z => sum_nonneg fun i _ => hf z i
  have hn : ∀ z a, 0 ≤ v z a := by
    intro z a
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [h0]
      exact mul_nonneg (div_nonneg (hw.nn _ _) he.le) (le_max_left _ _)
    · rw [hi]
      exact hf _ _
  have hD : ∀ z, 0 < D z := by
    intro z
    rcases lt_or_eq_of_le (hS z) with hpos | hzero
    · rw [hsum]
      exact add_pos_of_nonneg_of_pos (hn _ _) hpos
    obtain ⟨a,ha⟩ := hw.pos z
    revert ha
    refine Fin.cases ?_ (fun i => ?_) a
    · intro ha
      rw [hsum,h0,← hzero]
      simpa using div_pos ha he
    · intro ha
      have ht : 0 < S z := sum_pos' (fun j _ => hf z j)
        ⟨i,mem_univ _,div_pos ha (hs i)⟩
      exact (ht.ne hzero).elim
  have cf : ∀ i, Continuous fun z => f z i := fun i => (hw.cont i.succ).div_const _
  have cS : Continuous S := continuous_finsetSum _ fun i _ => cf i
  have cv : ∀ a, Continuous fun z => v z a := by
    intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp only [h0]
      exact ((hw.cont 0).div_const ε).mul (continuous_const.max (continuous_const.sub cS))
    · simp only [hi]
      exact cf i
  have cD : Continuous D := continuous_finsetSum _ fun a _ => cv a
  let u : C(Tile n δ τ, TileTarget n) := {
    toFun := fun z => ⟨fun a => v z a / D z,fun a => div_nonneg (hn _ _) (hD z).le,by
      rw [← Finset.sum_div]
      exact div_self (hD z).ne'⟩
    continuous_toFun := Continuous.subtype_mk
      (continuous_pi fun a => (cv a).div cD fun z => (hD z).ne') _ }
  refine ⟨u,?_,?_⟩
  · intro z L hL a
    have hz := hw.face z L hL
    refine Fin.cases ?_ (fun i => ?_) a
    · intro ha
      change v z 0 / D z = 0
      rw [h0,hz 0 ha,zero_div,zero_mul,zero_div]
    · intro ha
      change v z i.succ / D z = 0
      rw [hi]
      simp [f,hz _ ha]
  intro y hy hy0 hy' hsize z
  constructor
  · intro hz
    have hv : ∀ a, v z a = y.val a * D z := fun a =>
      (div_eq_iff (hD z).ne').mp (congrArg (fun q : TileTarget n => q.val a) hz)
    have hw' : ∀ i : Fin n, w z i.succ = s i * y.val i.succ * D z := by
      intro i
      have hvi := hv i.succ
      rw [hi] at hvi
      unfold f at hvi
      rw [(div_eq_iff (hs i).ne').mp hvi]
      ring
    have hle : y.val 0 * D z ≤ w z 0 / ε := by
      rw [← hv,h0]
      exact mul_le_of_le_one_right (div_nonneg (hw.nn _ _) he.le)
        (max_le zero_le_one (sub_le_self _ (hS z)))
    have hsa : StrictAnti (w z) := by
      intro a b
      refine Fin.cases ?_ (fun i => ?_) a
      · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j _ => ?_) b
        rw [hw']
        have hbound := (le_div_iff₀ he).mp hle
        exact (mul_lt_mul_of_pos_right (hy0 j) (hD z)).trans_le
          (le_trans (le_of_eq (by ring)) hbound)
      · refine Fin.cases (fun h => by change i.val + 1 < 0 at h; omega) (fun j h => ?_) b
        rw [hw',hw']
        exact mul_lt_mul_of_pos_right (hy' (show i < j from Nat.lt_of_succ_lt_succ h)) (hD z)
    obtain ⟨hw0,hwi⟩ := hw.extract z hsa
    have hv0 : 0 < v z 0 := by rw [hv]; exact mul_pos (hy 0) (hD z)
    have hDz : D z = 1 := by
      rw [hsum]
      rw [h0,hw0,div_self he.ne',one_mul] at hv0 ⊢
      rcases le_total 0 (1-S z) with h1 | h1
      · rw [max_eq_right h1]; ring
      · rw [max_eq_left h1] at hv0
        exact (lt_irrefl _ hv0).elim
    funext i
    rw [hwi,hw',hDz,mul_one]
  · intro hz
    have hrec := hw.recover z (by rw [hz]; exact hsize) (by rw [hz]; exact hy')
    have hfi : ∀ i : Fin n, f z i = y.val i.succ := by
      intro i
      unfold f
      rw [← hrec.2 i,hz]
      exact mul_div_cancel_left₀ _ (hs i).ne'
    have hsy : y.val 0 + S z = 1 := by
      have eq := y.property.2
      rw [Fin.sum_univ_succ] at eq
      simpa only [S,hfi] using eq
    have hv0 : v z 0 = y.val 0 := by
      rw [h0,hrec.1,div_self he.ne',one_mul,max_eq_right (show 0 ≤ 1 - S z by linarith [hy 0])]
      linarith
    have hDz : D z = 1 := by rw [hsum,hv0,hsy]
    apply Subtype.ext
    funext a
    change v z a / D z = y.val a
    rw [hDz,div_one]
    refine Fin.cases hv0 (fun i => (hi z i).trans (hfi i)) a

set_option maxHeartbeats 900000 in
theorem sector (n : ℕ) (he : 0 < ε) :
    ∃ (s : Fin n → ℝ) (U : Set (TileTarget n)), (∀ i, 0 < s i) ∧ IsOpen U ∧
      stdSimplex.barycenter ∈ U ∧ ∀ y ∈ U, (∀ a, 0 < y.val a) ∧
        (∀ i : Fin n, s i * y.val i.succ < ε * y.val 0) ∧
        StrictAnti (fun i => s i * y.val i.succ) ∧ ‖(fun i => s i * y.val i.succ)‖ < ε := by
  let s := fun i : Fin n => ε / ((i.val : ℝ) + 2)
  have hs : ∀ i, 0 < s i := by intro i; unfold s; positivity
  have hl : ∀ i, s i < ε := fun i => div_lt_self he (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
  have hd : StrictAnti s := by
    intro i j hij
    exact div_lt_div_of_pos_left he (by positivity)
      (add_lt_add_left (by exact_mod_cast (show i.val < j.val from hij)) _)
  let b : TileTarget n := stdSimplex.barycenter
  have hb : ∀ i, 0 < b.val i := by
    intro i
    unfold b
    rw [stdSimplex.barycenter_apply,Fintype.card_fin]
    positivity
  have heq : ∀ i j, b.val i = b.val j := fun i j => by simp [b,stdSimplex.barycenter_apply]
  have c : ∀ a, Continuous fun y : TileTarget n => y.val a :=
    fun a => (continuous_apply a).comp continuous_subtype_val
  have cp : ∀ i : Fin n, Continuous fun y : TileTarget n => s i * y.val i.succ :=
    fun i => continuous_const.mul (c i.succ)
  have hp : ∀ᶠ y in 𝓝 b, ∀ a, 0 < y.val a :=
    eventually_all.mpr fun a => continuousAt_const.eventually_lt (c a).continuousAt (hb a)
  have h0 : ∀ᶠ y in 𝓝 b, ∀ i : Fin n, s i * y.val i.succ < ε * y.val 0 := by
    refine eventually_all.mpr fun i => (cp i).continuousAt.eventually_lt
      (continuous_const.mul (c 0)).continuousAt ?_
    change s i * b.val i.succ < ε * b.val 0
    rw [heq i.succ 0]
    exact mul_lt_mul_of_pos_right (hl i) (hb 0)
  have ha : ∀ᶠ y in 𝓝 b, ∀ i j : Fin n, i < j → s j * y.val j.succ < s i * y.val i.succ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hlt : s j * b.val j.succ < s i * b.val i.succ := by
        rw [heq j.succ i.succ]
        exact mul_lt_mul_of_pos_right (hd hij) (hb _)
      exact ((cp j).continuousAt.eventually_lt (cp i).continuousAt hlt).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨U,hU,ho,hb'⟩ := mem_nhds_iff.mp (hp.and (h0.and ha))
  refine ⟨s,U,hs,ho,hb',fun y hy => ?_⟩
  obtain ⟨hy',h0',ha'⟩ := hU hy
  refine ⟨hy',h0',fun {i j} => ha' i j,(pi_norm_lt_iff he).mpr fun i => ?_⟩
  have hy0 : y.val 0 ≤ 1 :=
    (single_le_sum (f := y.val) (fun a _ => y.property.1 a) (mem_univ 0)).trans_eq y.property.2
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (hs i) (hy' _))]
  exact (h0' i).trans_le (mul_le_of_le_one_right he.le hy0)

end FlagMap

set_option maxHeartbeats 900000 in
/-- Over an open neighbourhood of the barycenter the whole preimage is a
single chart in the relative interior of the tile. The inverse in flag
coordinates is the restriction of a positive diagonal linear map. -/
theorem tile_regular (hn : 2 ≤ n) (h : CutScale n τ r) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) :
    ∃ (u : C(Tile n δ τ, TileTarget n)) (s : Fin n → ℝ) (U : Set (TileTarget n)),
      Respects r u ∧ (∀ i, 0 < s i) ∧ IsOpen U ∧ stdSimplex.barycenter ∈ U ∧
      (∀ y ∈ U, (∀ a, 0 < y.val a) ∧ (∃! z, u z = y) ∧ ∀ z : Tile n δ τ,
        u z = y ↔ flagChart (n := n) δ τ z.val = (0, fun i => s i * y.val i.succ)) ∧
      (∀ z : Tile n δ τ, u z ∈ U → (∀ L, ¬ TileFaces r z L) ∧
        ∀ᶠ p in 𝓝 z.val, OnTile (n := n) δ τ p.1 p.2 ↔ lam p.1 univ = 0) ∧
      ∃ e : ↥(u ⁻¹' U) ≃ₜ ↥U, (∀ z, (e z).val = u z.val) ∧ ∀ y,
        flagChart (n := n) δ τ (e.symm y).val.val = (0,fun i => s i * y.val.val i.succ) := by
  obtain ⟨H,hH⟩ := flag_homeomorph hn δ τ
  obtain ⟨ε,he,hl,hbox⟩ := FlagMap.box H hH hn h hδ hb
  obtain ⟨w,hw⟩ := FlagMap.weights H hH hn h hδ hb he hl
  obtain ⟨s,U,hs,ho,hu,hU⟩ := FlagMap.sector n he
  obtain ⟨u,hr,hf⟩ := FlagMap.normalize H hw he s hs
  let v := fun (y : TileTarget n) (i : Fin n) => s i * y.val i.succ
  have hv : ∀ y ∈ U, ∀ i, 0 < v y i := fun y hy i => mul_pos (hs i) ((hU y hy).1 _)
  have eq : ∀ y ∈ U, ∀ z : Tile n δ τ, u z = y ↔ H z.val = (0,v y) := by
    intro y hy z
    obtain ⟨h1,h2,h3,h4⟩ := hU y hy
    rw [hf y h1 h2 h3 h4.le z]
    have hz0 : (H z.val).1 = 0 := by rw [hH]; exact z.property.total
    exact ⟨fun ht => Prod.ext hz0 ht,fun ht => congrArg Prod.snd ht⟩
  let back : U → Tile n δ τ := fun y => ⟨H.symm (0,v y.val),
    hbox _ (hU y.val y.property).2.2.2.le (fun i => (hv _ y.property i).le)⟩
  have hback : ∀ y : U, u (back y) = y.val :=
    fun y => (eq _ y.property _).mpr (H.apply_symm_apply _)
  have uniq : ∀ (y : U) (z : Tile n δ τ), u z = y.val → z = back y := by
    intro y z hz
    exact Subtype.ext (H.injective (((eq _ y.property z).mp hz).trans
      (H.apply_symm_apply (0,v y.val)).symm))
  refine ⟨u,s,U,hr,hs,ho,hu,?_,?_,?_⟩
  · intro y hy
    refine ⟨(hU y hy).1,⟨back ⟨y,hy⟩,hback _,uniq ⟨y,hy⟩⟩,fun z => ?_⟩
    rw [← hH]
    exact eq y hy z
  · intro z hz
    constructor
    · intro L hL
      apply (LabelAt.good hL hn h z.property.panel).2
      exact eq_univ_of_forall fun a => by
        by_contra ha
        exact ((hU _ hz).1 a).ne' (hr z L hL a ha)
    · have hc := (eq _ hz z).mp rfl
      have hsize : ‖(H z.val).2‖ < ε := by rw [hc]; exact (hU _ hz).2.2.2
      have hpos : ∀ᶠ p in 𝓝 z.val, ∀ i, 0 < (H p).2 i := by
        refine eventually_all.mpr fun i => ?_
        have ci : Continuous fun p => (H p).2 i := (continuous_apply i).comp H.continuous.snd
        exact continuousAt_const.eventually_lt ci.continuousAt (by rw [hc]; exact hv _ hz i)
      filter_upwards [hpos,H.continuous.snd.norm.continuousAt.eventually
        (gt_mem_nhds hsize)] with p hp hsize'
      refine ⟨fun hq => hq.total,fun hq => ?_⟩
      have hp0 : (H p).1 = 0 := by rw [hH]; exact hq
      have hq' := hbox (H p).2 (le_of_lt hsize') (fun i => (hp i).le)
      have hid : H.symm (0,(H p).2) = p := H.symm_apply_eq.mpr (Prod.ext hp0.symm rfl)
      rwa [hid] at hq'
  · have cb : Continuous back := by
      refine Continuous.subtype_mk (H.symm.continuous.comp (continuous_const.prodMk ?_)) _
      exact continuous_pi fun i => continuous_const.mul
        ((continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_subtype_val))
    let e : ↥(u ⁻¹' U) ≃ₜ ↥U := {
      toFun := fun z => ⟨u z.val,z.property⟩
      invFun := fun y => ⟨back y,show u (back y) ∈ U by rw [hback]; exact y.property⟩
      left_inv := fun z => Subtype.ext (uniq ⟨u z.val,z.property⟩ z.val rfl).symm
      right_inv := fun y => Subtype.ext (hback y)
      continuous_toFun := (u.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := cb.subtype_mk _ }
    refine ⟨e,fun _ => rfl,fun y => ?_⟩
    rw [← hH]
    exact H.apply_symm_apply (0,v y.val)

end Helper6

namespace Helper6
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Filter Topology
noncomputable section
variable {n : ℕ} {δ τ r : ℝ}

/-- A single tile carries a map supported on the required faces with a
prescribed affine inverse over a whole neighbourhood of the centre. -/
structure Plan (n : ℕ) (δ τ r : ℝ) where
  patch : Gluing.Patch n
  map : C(Tile n δ τ, TileTarget n)
  back : C(patch.U, Tile n δ τ)
  inverse : ∀ (y : patch.U) z, map z = y.val ↔ back y = z
  inside : ∀ y : patch.U, ∀ i, 0 < y.val.val i
  free : ∀ y L, ¬TileFaces r (back y) L
  collar : ∀ z L, TileFaces r z L → ∀ᶠ p in 𝓝 z, ∀ a ∉ L, (map p).val a = 0
  scale : Fin n → ℝ
  pos : ∀ i, 0 < scale i
  chart : ∀ y, flagChart (n := n) δ τ (back y).val =
    (0,fun i => scale i * y.val.val i.succ)

theorem plan (hn : 2 ≤ n) (h : CutScale n τ r) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) :
    Nonempty (Plan n δ τ r) := by
  obtain ⟨u,s,U,hr,hs,ho,hu,hU,hf,e,he,he'⟩ := tile_regular hn h hδ hb
  obtain ⟨v,V,hV,hv,hp,hc⟩ := collared_map u hr
  let B : Gluing.Patch n := ⟨U ∩ V,ho.inter hV,hu,hv⟩
  let j : C(B.U,U) := ⟨fun y => ⟨y.val,y.property.1⟩,continuous_subtype_val.subtype_mk _⟩
  let b : C(B.U,Tile n δ τ) :=
    ⟨fun y => (e.symm (j y)).val, continuous_subtype_val.comp (e.symm.continuous.comp j.continuous)⟩
  have eq : ∀ y, u (b y) = y.val := fun y =>
    (he (e.symm (j y))).symm.trans (congrArg Subtype.val (e.apply_symm_apply (j y)))
  refine ⟨B,v,b,?_,fun y => (hU y.val y.property.1).1,?_,hc,s,hs,fun y => he' (j y)⟩
  · intro y z
    rw [hp y.val y.property.2 z]
    exact ⟨fun ht => (hU y.val y.property.1).2.1.unique (eq y) ht,
      fun ht => by rw [← ht]; exact eq y⟩
  · intro y
    exact (hf (b y) (by rw [eq]; exact y.property.1)).1

theorem plan_exists (hn : 2 ≤ n) :
    ∃ δ τ r, CutScale n τ r ∧ 0 < δ ∧
      δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1 ∧ Nonempty (Plan n δ τ r) := by
  obtain ⟨τ,r,h⟩ := scale_exists n
  let D : ℝ := 1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2
  have hD : 0 < D := by unfold D; positivity
  have hb : D⁻¹ * D ≤ 1 := (inv_mul_cancel₀ hD.ne').le
  exact ⟨D⁻¹,τ,r,h,inv_pos.mpr hD,hb,plan hn h (inv_pos.mpr hD) hb⟩

namespace Plan
variable {S I X : Type} [TopologicalSpace X] {ν : Fin (n+1) → Equiv.Perm I}
  {a : S → I} {f : C(X,Gluing ν)} (P : Plan n δ τ r)

/-- Changes in the boundary of the target simplex may be arbitrary. -/
structure Tiles (a : S → I) (f : C(X,Gluing ν)) where
  put : S → C(Tile n δ τ,X)
  cover : ∀ x, ∃ s z, put s z = x
  sep : ∀ z, (∀ L, ¬TileFaces r z L) → Function.Injective (fun s => put s z)
  image : ∀ s z, f (put s z) = Gluing.incl ν (a s) (P.map z) ∨
    (∃ i, (P.map z).val i = 0) ∧ (∃ i, (Gluing.coord ν (f (put s z))).val i = 0)

def branches (D : P.Tiles a f) : Gluing.Branches ν a f P.patch where
  lift s := (D.put s).comp P.back
  eqn s y := by
    have he := (P.inverse y _).mpr rfl
    rcases D.image s (P.back y) with h|⟨⟨i,hi⟩,_⟩
    · rw [he] at h
      exact h
    · rw [he] at hi
      exact ((P.inside y i).ne' hi).elim
  separate := D.sep _ (P.free _)
  full x i hx := by
    obtain ⟨s,z,rfl⟩ := D.cover x
    rcases D.image s z with h | ⟨_,j,hj⟩
    · have hp := ((Gluing.incl_eq_center_iff ν (a s) i _).mp (h.symm.trans hx)).2
      exact ⟨s,congrArg (D.put s) ((P.inverse P.patch.mid z).mp hp)⟩
    · rw [hx] at hj
      exact ((Gluing.bary_pos j).ne' hj).elim

end Plan
end
end Helper6

namespace OMA.S_mo_8724.TopH.Gluing
open Filter Topology
variable {X W I S : Type} [TopologicalSpace X] [TopologicalSpace W]
  {n : ℕ} {ν : Fin (n+1) → Equiv.Perm I} {B : Patch n} {a : S → I} {f : C(X,Gluing ν)}

theorem Branches.relocate (D : Branches ν a f B) {ε : S → ℤ}
    (h : D.Signed ε) (e : W ≃ₜ X) :
    ∃ (g : C(W,Gluing ν)) (E : Branches ν a g B), E.Signed ε := by
  let u : C(W,X) := ⟨e,e.continuous⟩
  let v : C(X,W) := ⟨e.symm,e.symm.continuous⟩
  have vu : ∀ x, v (u x) = x := e.symm_apply_apply
  have uv : ∀ x, u (v x) = x := e.apply_symm_apply
  let E : Branches ν a (f.comp u) B := {
    lift := fun s => v.comp (D.lift s)
    eqn := fun s p => (congrArg f (uv _)).trans (D.eqn s p)
    separate := e.symm.injective.comp D.separate
    full := fun x i hx => by
      obtain ⟨s,hs⟩ := D.full (u x) i hx
      exact ⟨s,(congrArg v hs).trans (vu _)⟩ }
  obtain ⟨o,ho,hs⟩ := h
  refine ⟨f.comp u,E,fun x => push v n (o (u x)),?_,?_⟩
  · intro x
    obtain ⟨U,hU,z,hz,he⟩ := ho (u x)
    have hi : u ⁻¹' U ⊆ v '' U := fun y hy => ⟨u y,hy,vu y⟩
    refine ⟨u ⁻¹' U,u.continuous.continuousAt.preimage_mem_nhds hU,push v n z,
      Zr_anti hi (push_Zr v e.symm.injective hz),fun y hy => ?_⟩
    have h' := exc_push v e.symm.injective (he (u y) hy)
    rwa [map_sub,Set.image_singleton,vu] at h'
  · intro s
    change push v n (o (u (v (D.lift s B.mid)))) - ε s • push (v.comp (D.lift s)) n B.piece ∈
      Br W {v (D.lift s B.mid)} n
    rw [uv,push_comp]
    have h' := exc_push v e.symm.injective (hs s)
    rwa [map_sub,map_zsmul,Set.image_singleton] at h'

end OMA.S_mo_8724.TopH.Gluing

namespace Helper6
open OMA.S_mo_8724 OMA.S_mo_8724.TopH
open scoped Manifold ContDiff
variable {n : ℕ} {δ τ r : ℝ}

def Panels (P : Plan n δ τ r) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1) : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] [Nonempty S]
    (ν : Fin (n+1) → Equiv.Perm I) (a : S → I) (d : Sheets n S (Gluing ν)),
    (∀ s, d.cell s = Gluing.incl ν (a s)) →
    ∃ (F : ManifoldData 2) (h : CutWall n → F.Carrier ≃ₜ F.Carrier)
        (h2 : ∀ c, h c * h c = 1)
        (hc : ∀ c d : CutWall n, c.1 ⊆ d.1 → Commute (h c) (h d)),
      IsSmooth F ∧ CompactSpace F.Carrier ∧ Nonempty F.Carrier ∧
      (∀ c, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (h c)) ∧
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
        (f : C((baseCore hδ hb h h2 hc).TotalSpace,Gluing ν))
        (D : P.Tiles (fun s : J × S => a s.2) f),
        (P.branches D).Signed (fun s => d.sign s.2)

theorem Panels.resolves (hn : 2 ≤ n) {P : Plan n δ τ r} {hδ : 0 < δ}
    {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
    (H : Panels P hδ hb) : Resolves n := by
  intro I S _ _ _ ν a d ha
  obtain ⟨F,h,h2,hc,hF,cF,nF,hs,J,_,_,f,D,ho⟩ := H I S ν a d ha
  obtain ⟨E,Y,e,cp,_,hE,hY,hf⟩ := carried_bundle hn F hF cF nF hδ hb h h2 hc hs
  obtain ⟨g,G,hG⟩ := (P.branches D).relocate ho e
  exact ⟨E,Y,cp,hE,hY,hf,J,inferInstance,inferInstance,P.patch,g,G,hG⟩

theorem main_of_panels (H : ∀ n, 3 ≤ n → ∀ δ τ r, CutScale n τ r →
    ∀ (hδ : 0 < δ) (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1)
      (P : Plan n δ τ r), Panels P hδ hb) : type_of% @OMA.S_mo_8724.main := by
  apply main_of_resolves
  intro n hn
  have hn' : 2 ≤ n := by omega
  obtain ⟨δ,τ,r,h,hδ,hb,⟨P⟩⟩ := plan_exists hn'
  exact Panels.resolves hn' (H n hn δ τ r h hδ hb P)

end Helper6

namespace OMA.S_mo_8724.TopH
open Filter Topology
variable {X J S I : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}

theorem dense_agree (hn : 1 ≤ n) (hX : Chd X n)
    {T : Set X} (hd : Dense T) {U V : Set X} (hu : IsOpen U) (hv : IsOpen V)
    {u v : Cn X n} (h1 : u ∈ Zr X U n) (h2 : v ∈ Zr X V n)
    (he : ∀ x ∈ T, x ∈ U → x ∈ V → u - v ∈ Br X {x} n) :
    ∀ x ∈ U, x ∈ V → u - v ∈ Br X {x} n := by
  intro x hx hy
  have h := inter_mem (hu.mem_nhds hx) (hv.mem_nhds hy)
  have ha := locally_constant hn hX h
    (sub_mem_Zr (Zr_anti Set.inter_subset_left h1) (Zr_anti Set.inter_subset_right h2))
  obtain ⟨y,⟨⟨hyU,hyV⟩,hb⟩,ht⟩ := (mem_closure_iff_nhds.mp (hd x)) _ (inter_mem h ha)
  exact hb.mpr (he y ht hyU hyV)

namespace Gluing
variable {ν : Fin (n+1) → Equiv.Perm I} {B : Patch n} {a : S → I}
  {f : C(X,Gluing ν)}

/-- Compare local cycles only on tile interiors. They then agree at ordinary seams,
and thin exceptional strata need no chosen cycles. -/
theorem Branches.atlas (D : Branches ν a f B) (e : S → ℤ) (hn : 1 ≤ n) (hX : Chd X n)
    {T A : Set X} (hd : Dense T) (hta : T ⊆ A)
    (ht : ∀ x, ∀ U ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPreconnected (V ∩ A))
    (U : J → Set X) (hu : ∀ j, IsOpen (U j)) (hc : ∀ x ∈ A, ∃ j, x ∈ U j)
    (w : J → Cn X n) (hw : ∀ j, w j ∈ Zr X (U j) n)
    (o : X → Cn X n) (ho : ∀ j, ∀ x ∈ T, x ∈ U j → w j - o x ∈ Br X {x} n)
    (hin : ∀ s, D.lift s B.mid ∈ T)
    (he : ∀ s, o (D.lift s B.mid) = e s • push (D.lift s) n B.piece) :
    D.Signed e := by
  classical
  choose j hj using hc
  let p : X → Cn X n := fun x => if h : x ∈ A then w (j x h) else 0
  have hp : ∀ x (h : x ∈ A), p x = w (j x h) := fun x h => dif_pos h
  refine D.signed_on e hn hX (hd.mono hta) ht (fun s => hta (hin s)) (o := p) ?_ ?_
  · intro x hx
    refine ⟨U (j x hx), (hu _).mem_nhds (hj x hx), w _, hw _, fun y hy => ?_⟩
    rw [hp y hy.2]
    refine dense_agree hn hX hd (hu _) (hu _) (hw _) (hw _) ?_ y hy.1 (hj y hy.2)
    intro z hz h1 h2
    have h := Submodule.sub_mem _ (ho _ z hz h1) (ho _ z hz h2)
    rwa [sub_sub_sub_cancel_right] at h
  · intro s
    rw [hp _ (hta (hin s)), ← he s]
    exact ho _ _ (hin s) (hj _ _)

end Gluing
end OMA.S_mo_8724.TopH

/-! New material starts here. -/
namespace Helper6.Big
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Finset
noncomputable section

variable {n : ℕ} {S X : Type} [TopologicalSpace X]

/-- Which of the two involutions of a slot is used: the bit, corrected by the sign. -/
def pick (e : ℤ) (i : Bool) : Bool := i ^^ decide (e = 1)

theorem pick_neg {e : ℤ} (h : e = 1 ∨ e = -1) (i : Bool) : pick (-e) i = !pick e i := by
  rcases h with rfl | rfl <;> cases i <;> rfl

theorem pick_not (e : ℤ) (i : Bool) : pick e (!i) = !pick e i := by
  simp [pick]

/-- The permutations of the sheets which fix the values at vertex a, and keep or reverse all signs. -/
def G (d : Sheets n S X) (a : Fin (n+1)) : Subgroup (Equiv.Perm S) where
  carrier := {g | (∀ s, d.cell (g s) (SmallChains.vx a) = d.cell s (SmallChains.vx a)) ∧
    ((∀ s, d.sign (g s) = d.sign s) ∨ ∀ s, d.sign (g s) = -d.sign s)}
  one_mem' := ⟨fun _ => rfl, Or.inl fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun s => (h1 (h s)).trans (h3 s), ?_⟩
    rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
    · exact Or.inl fun s => (h2 (h s)).trans (h4 s)
    · exact Or.inr fun s => (h2 (h s)).trans (h4 s)
    · exact Or.inr fun s => (h2 (h s)).trans (congrArg Neg.neg (h4 s))
    · exact Or.inl fun s => (h2 (h s)).trans ((congrArg Neg.neg (h4 s)).trans (neg_neg _))
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    have hg : ∀ s, g (g⁻¹ s) = s := fun s => Equiv.apply_symm_apply g s
    refine ⟨fun s => ?_, h2.imp (fun h s => ?_) (fun h s => ?_)⟩
    · have := h1 (g⁻¹ s); rw [hg] at this; exact this.symm
    · have := h (g⁻¹ s); rw [hg] at this; exact this.symm
    · have := h (g⁻¹ s); rw [hg] at this; rw [this, neg_neg]

theorem step_mem (d : Sheets n S X) {a : Fin (n+1)} {L : Face n} (h : a ∈ L.val) :
    d.step L ∈ G d a := by
  refine ⟨fun s => (d.agree L s _ fun i hi => ?_).symm, Or.inr (d.neg L)⟩
  have he : i ≠ a := fun e => hi (e.symm ▸ h)
  rw [SmallChains.vx_val, if_neg he]

theorem conj_neg (d : Sheets n S X) {a : Fin (n+1)} {g x : Equiv.Perm S} (hg : g ∈ G d a)
    (hx : ∀ s, d.sign (x s) = -d.sign s) (s : S) : d.sign ((g * x * g⁻¹) s) = -d.sign s := by
  obtain ⟨t, rfl⟩ := g.surjective s
  have h : (g * x * g⁻¹) (g t) = g (x t) := by simp
  rw [h]
  rcases hg.2 with h2 | h2 <;> rw [h2, h2, hx]

theorem nested_comm (d : Sheets n S X) {v w : Face n} (h : v ≤ w ∨ w ≤ v) :
    d.step v * d.step w = d.step w * d.step v :=
  h.elim (fun h => (d.commute v w h).eq) (fun h => (d.commute w v h).eq.symm)

/-! ### The corrected sheets -/

/-- Words in the walls, remembered with all their restrictions to the walls containing B. -/
abbrev Words (n : ℕ) (S : Type) := Finset (Fin (n+1)) → Equiv.Perm S

/-- The letter of the wall L. -/
def letter (d : Sheets n S X) (L : Face n) : Words n S := fun B => if B ⊆ L.val then d.step L else 1

/-- The group coordinate. -/
def Om (d : Sheets n S X) : Subgroup (Words n S) where
  carrier := {g | ∀ B, ∀ b ∈ B, g B ∈ G d b}
  one_mem' := fun _ b _ => (G d b).one_mem
  mul_mem' := fun h k B b hb => (G d b).mul_mem (h B b hb) (k B b hb)
  inv_mem' := fun h B b hb => (G d b).inv_mem (h B b hb)

/-- The words in the walls through vertex a. -/
def At (d : Sheets n S X) (a : Fin (n+1)) : Subgroup (Words n S) where
  carrier := {g | (∀ B, g (insert a B) = g B) ∧ g ∈ Om d}
  one_mem' := ⟨fun _ => rfl, (Om d).one_mem⟩
  mul_mem' := fun h k => ⟨fun B => congrArg₂ (· * ·) (h.1 B) (k.1 B), (Om d).mul_mem h.2 k.2⟩
  inv_mem' := fun h => ⟨fun B => congrArg (·⁻¹) (h.1 B), (Om d).inv_mem h.2⟩

theorem At.mem {d : Sheets n S X} {a : Fin (n+1)} (y : At d a) : y.1 ∅ ∈ G d a := by
  rw [← y.2.1 ∅]
  exact y.2.2 _ a (mem_insert_self _ _)

theorem letter_om (d : Sheets n S X) (L : Face n) : letter d L ∈ Om d := by
  intro _ b hb
  unfold letter
  split
  · next h => exact step_mem d (h hb)
  · exact (G d b).one_mem

theorem letter_at (d : Sheets n S X) {a : Fin (n+1)} {L : Face n} (h : a ∈ L.val) :
    letter d L ∈ At d a := by
  refine ⟨fun B => ?_, letter_om d L⟩
  simp only [letter, insert_subset_iff, h, true_and]

theorem letter_sq (d : Sheets n S X) (L : Face n) : letter d L * letter d L = 1 := by
  funext B
  change letter d L B * letter d L B = 1
  unfold letter
  split
  · exact d.sq L
  · rfl

theorem letter_comm (d : Sheets n S X) {v w : Face n} (h : v ≤ w ∨ w ≤ v) :
    letter d v * letter d w = letter d w * letter d v := by
  funext B
  change letter d v B * letter d w B = letter d w B * letter d v B
  unfold letter
  split <;> split <;> first | exact nested_comm d h | simp

/-- Delete the letters of the walls which miss a. -/
def ret (d : Sheets n S X) (a : Fin (n+1)) : Om d →* At d a where
  toFun g := ⟨fun B => g.1 (insert a B), fun B => congrArg g.1 (insert_idem a B),
    fun _ b hb => g.2 _ b (mem_insert_of_mem hb)⟩
  map_one' := rfl
  map_mul' := fun _ _ => rfl

def up (d : Sheets n S X) (a : Fin (n+1)) : At d a →* Om d where
  toFun g := ⟨g.1, g.2.2⟩
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem ret_up (d : Sheets n S X) (a : Fin (n+1)) (y : At d a) : ret d a (up d a y) = y :=
  Subtype.ext (funext y.2.1)

abbrev Sh (d : Sheets n S X) := S × Om d × Bool

instance [Finite S] (d : Sheets n S X) : Fintype (Sh d) := Fintype.ofFinite _

def go (d : Sheets n S X) (L : Face n) (p : Sh d) : Sh d :=
  (d.step L p.1, ⟨letter d L, letter_om d L⟩ * p.2.1, p.2.2)

theorem go_go (d : Sheets n S X) (L : Face n) (p : Sh d) : go d L (go d L p) = p := by
  refine Prod.ext (DFunLike.congr_fun (d.sq L) p.1) (Prod.ext ?_ rfl)
  change _ * (_ * p.2.1) = p.2.1
  rw [← mul_assoc]
  exact (congrArg (· * p.2.1) (Subtype.ext (letter_sq d L))).trans (one_mul _)

theorem go_comm (d : Sheets n S X) {v w : Face n} (h : v ≤ w ∨ w ≤ v) (p : Sh d) :
    go d v (go d w p) = go d w (go d v p) := by
  refine Prod.ext (DFunLike.congr_fun (nested_comm d h) p.1) (Prod.ext ?_ rfl)
  change _ * (_ * p.2.1) = _ * (_ * p.2.1)
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * p.2.1) (Subtype.ext (letter_comm d h))

def big (d : Sheets n S X) : Sheets n (Sh d) X where
  sign p := d.sign p.1
  cell p := d.cell p.1
  step L := ⟨go d L, go d L, go_go d L, go_go d L⟩
  unit p := d.unit p.1
  sq L := Equiv.ext (go_go d L)
  neg L p := d.neg L p.1
  agree L p := d.agree L p.1
  commute _ _ h := Equiv.ext (go_comm d (Or.inl h))

/-- The words at a act on the sheets. -/
def act (d : Sheets n S X) (a : Fin (n+1)) (y : At d a) (p : Sh d) : Sh d :=
  (y.1 ∅ p.1, up d a y * p.2.1, p.2.2)

theorem act_mul (d : Sheets n S X) (a : Fin (n+1)) (y z : At d a) (p : Sh d) :
    act d a (y * z) p = act d a y (act d a z p) :=
  Prod.ext rfl (Prod.ext (mul_assoc (up d a y) (up d a z) p.2.1) rfl)

theorem act_one (d : Sheets n S X) (a : Fin (n+1)) (p : Sh d) : act d a 1 p = p :=
  Prod.ext rfl (Prod.ext (one_mul _) rfl)

/-- The equivariant coordinate at a. -/
def co (d : Sheets n S X) (a : Fin (n+1)) (p : Sh d) : At d a := ret d a p.2.1

theorem co_act (d : Sheets n S X) (a : Fin (n+1)) (y : At d a) (p : Sh d) :
    co d a (act d a y p) = y * co d a p := by
  change ret d a (up d a y * p.2.1) = _
  rw [map_mul, ret_up]
  rfl

def let' (d : Sheets n S X) {a : Fin (n+1)} (L : Face n) (h : a ∈ L.val) : At d a :=
  ⟨letter d L, letter_at d h⟩

theorem act_let (d : Sheets n S X) {a : Fin (n+1)} {L : Face n} (h : a ∈ L.val) (p : Sh d) :
    act d a (let' d L h) p = go d L p :=
  Prod.ext (by change letter d L ∅ p.1 = d.step L p.1; simp [letter]) rfl

theorem co_go (d : Sheets n S X) {a : Fin (n+1)} {L : Face n} (h : a ∈ L.val) (p : Sh d) :
    co d a (go d L p) = let' d L h * co d a p := by
  rw [← act_let d h, co_act]

theorem co_go_not (d : Sheets n S X) {a : Fin (n+1)} {L : Face n} (h : a ∉ L.val) (p : Sh d) :
    co d a (go d L p) = co d a p := by
  refine Subtype.ext (funext fun B => ?_)
  change letter d L (insert a B) * p.2.1.1 (insert a B) = p.2.1.1 (insert a B)
  have hh : ¬ insert a B ⊆ L.val := fun k => h (k (mem_insert_self _ _))
  rw [letter, if_neg hh, one_mul]

/-- A slot at a: two sign reversing involutions. -/
abbrev Slot (d : Sheets n S X) (a : Fin (n+1)) :=
  {r : Bool → At d a // ∀ b, r b * r b = 1 ∧ ∀ s, d.sign ((r b).1 ∅ s) = -d.sign s}

def Slot.swap {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) : Slot d a :=
  ⟨fun b => r.1 (!b), fun b => r.2 (!b)⟩

def flip {d : Sheets n S X} (p : Sh d) : Sh d := (p.1, p.2.1, !p.2.2)

theorem flip_flip {d : Sheets n S X} (p : Sh d) : flip (flip p) = p :=
  Prod.ext rfl (Prod.ext rfl (Bool.not_not _))

def which {d : Sheets n S X} (p : Sh d) : Bool := pick (d.sign p.1) p.2.2

/-- The word by which the slot moves the sheet p. -/
def move {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) (p : Sh d) : At d a :=
  co d a p * r.1 (which p) * (co d a p)⁻¹

def fire {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) (p : Sh d) : Sh d :=
  flip (act d a (move r p) p)

theorem fire_sign {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) (p : Sh d) :
    d.sign (fire r p).1 = -d.sign p.1 :=
  conj_neg d (At.mem (co d a p)) (r.2 (which p)).2 p.1

theorem fire_value {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) (p : Sh d) :
    d.cell (fire r p).1 (SmallChains.vx a) = d.cell p.1 (SmallChains.vx a) :=
  (At.mem (move r p)).1 p.1

theorem which_fire {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) (p : Sh d) :
    which (fire r p) = which p := by
  unfold which
  rw [fire_sign, pick_neg (d.unit _)]
  change (!pick _ (!p.2.2)) = _
  rw [pick_not, Bool.not_not]

theorem which_go {d : Sheets n S X} (L : Face n) (p : Sh d) : which (go d L p) = !which p := by
  unfold which
  change pick (d.sign (d.step L p.1)) p.2.2 = _
  rw [d.neg, pick_neg (d.unit _)]

theorem co_fire {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) (p : Sh d) :
    co d a (fire r p) = co d a p * r.1 (which p) := by
  change co d a (act d a (move r p) p) = _
  rw [co_act, move, inv_mul_cancel_right]

theorem move_fire {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) (p : Sh d) :
    move r (fire r p) = move r p := by
  rw [move, which_fire, co_fire, move]
  group

theorem fire_fire {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) (p : Sh d) :
    fire r (fire r p) = p := by
  have h : move r p * move r p = 1 := by
    have h := (r.2 (which p)).1
    rw [move]
    calc _ = co d a p * (r.1 (which p) * r.1 (which p)) * (co d a p)⁻¹ := by group
      _ = 1 := by rw [h]; group
  have h' : fire r (fire r p) = act d a (move r p * move r p) p := by
    rw [act_mul]
    conv_lhs => rw [fire, move_fire]
    exact Prod.ext rfl (Prod.ext rfl (Bool.not_not _))
  rw [h', h, act_one]

/-- The slot permutation. -/
def V (d : Sheets n S X) (a : Fin (n+1)) (r : Slot d a) : Equiv.Perm (Sh d) :=
  ⟨fire r, fire r, fire_fire r, fire_fire r⟩

theorem V_neg (d : Sheets n S X) (a : Fin (n+1)) (r : Slot d a) (p : Sh d) :
    (big d).sign (V d a r p) = -(big d).sign p := fire_sign r p

theorem V_value (d : Sheets n S X) (a : Fin (n+1)) (r : Slot d a) (p : Sh d) :
    (big d).cell (V d a r p) (SmallChains.vx a) = (big d).cell p (SmallChains.vx a) :=
  fire_value r p

theorem step_V (d : Sheets n S X) {a : Fin (n+1)} {L : Face n} (h : a ∈ L.val) (r : Slot d a) :
    (big d).step L * V d a r = V d a r.swap * (big d).step L := by
  refine Equiv.ext fun p => ?_
  change go d L (fire r p) = fire r.swap (go d L p)
  have h1 : move r.swap (go d L p) * let' d L h = let' d L h * move r p := by
    rw [move, which_go, co_go d h, move]
    change _ * r.1 (!!which p) * _ * _ = _
    rw [Bool.not_not]
    group
  have h2 : act d a (move r.swap (go d L p)) (go d L p) = go d L (act d a (move r p) p) := by
    rw [← act_let d h (act d a (move r p) p), ← act_mul, ← h1, act_mul, act_let]
  exact (congrArg flip h2).symm

/-- The slot which looks like the walls Q false, Q true at the sheet p. -/
def sel (d : Sheets n S X) {a : Fin (n+1)} (Q : Bool → Face n) (hQ : ∀ b, a ∈ (Q b).val)
    (p : Sh d) : Slot d a :=
  ⟨fun b => (co d a p)⁻¹ * let' d (Q b) (hQ b) * co d a p, fun b => by
    have h : let' d (Q b) (hQ b) * let' d (Q b) (hQ b) = 1 := Subtype.ext (letter_sq d (Q b))
    refine ⟨?_, fun s => ?_⟩
    · calc _ = (co d a p)⁻¹ * (let' d (Q b) (hQ b) * let' d (Q b) (hQ b)) * co d a p := by group
        _ = 1 := by rw [h]; group
    · have hl : ∀ s, d.sign ((let' d (Q b) (hQ b)).1 ∅ s) = -d.sign s := fun s => by
        change d.sign (letter d (Q b) ∅ s) = _
        rw [letter, if_pos (empty_subset _), d.neg]
      have := conj_neg d ((G d a).inv_mem (At.mem (co d a p))) hl s
      rwa [inv_inv] at this⟩

theorem V_sel (d : Sheets n S X) {a : Fin (n+1)} (Q : Bool → Face n) (hQ : ∀ b, a ∈ (Q b).val)
    (p : Sh d) : V d a (sel d Q hQ p) p = flip ((big d).step (Q (which p)) p) := by
  change flip (act d a _ p) = flip (go d _ p)
  have h : move (sel d Q hQ p) p = let' d (Q (which p)) (hQ _) := by
    change co d a p * ((co d a p)⁻¹ * _ * co d a p) * (co d a p)⁻¹ = _
    group
  rw [h, act_let]

def Nested (v w : Face n) : Prop := v ≤ w ∨ w ≤ v

theorem sel_step (d : Sheets n S X) {a : Fin (n+1)} (Q : Bool → Face n)
    (hQ : ∀ b, a ∈ (Q b).val) {L : Face n} (hL : a ∈ L.val → ∀ b, Nested L (Q b)) (p : Sh d) :
    sel d Q hQ ((big d).step L p) = sel d Q hQ p := by
  refine Subtype.ext (funext fun b => ?_)
  change (co d a (go d L p))⁻¹ * _ * co d a (go d L p) = (co d a p)⁻¹ * _ * co d a p
  by_cases h : a ∈ L.val
  · have h1 : let' d (Q b) (hQ b) * let' d L h = let' d L h * let' d (Q b) (hQ b) :=
      Subtype.ext (letter_comm d (hL h b).symm)
    rw [co_go d h]
    calc _ = (co d a p)⁻¹ * (let' d L h)⁻¹ * (let' d (Q b) (hQ b) * let' d L h) * co d a p := by
          group
      _ = _ := by rw [h1]; group
  · rw [co_go_not d h]

theorem sel_flip (d : Sheets n S X) {a : Fin (n+1)} (Q : Bool → Face n)
    (hQ : ∀ b, a ∈ (Q b).val) (p : Sh d) : sel d Q hQ (flip p) = sel d Q hQ p := rfl

theorem sel_V (d : Sheets n S X) {a : Fin (n+1)} (Q : Bool → Face n)
    (hQ : ∀ b, a ∈ (Q b).val) (h : ∀ b c, Nested (Q b) (Q c)) (p : Sh d) :
    sel d Q hQ (V d a (sel d Q hQ p) p) = sel d Q hQ p := by
  rw [V_sel, sel_flip, sel_step d Q hQ (fun _ => h _)]

/-- Four traversals: the exact identity, on all coordinates, for every wall A nested with the two
walls of the slot, whether or not it contains a. -/
theorem four (d : Sheets n S X) {a : Fin (n+1)} (Q : Bool → Face n)
    (hQ : ∀ b, a ∈ (Q b).val) (h : ∀ b c, Nested (Q b) (Q c)) {A : Face n}
    (hA : ∀ b, Nested A (Q b)) (p : Sh d) :
    let E := (big d).step A
    let W := V d a (sel d Q hQ p)
    E (W (E (W p))) = (big d).step (Q true) ((big d).step (Q false) p) := by
  intro E W
  have h1 : sel d Q hQ (E (W p)) = sel d Q hQ p := by rw [sel_step d Q hQ (fun _ => hA), sel_V d Q hQ h]
  have h2 : W (E (W p)) = flip ((big d).step (Q (which (E (W p)))) (E (W p))) := by
    rw [← V_sel d Q hQ, h1]
  have h3 : which (E (W p)) = !which p := (which_go A _).trans (by rw [show W p = fire _ p from rfl, which_fire])
  have hE : ∀ q, E (E q) = q := go_go d A
  have hc : ∀ b q, E ((big d).step (Q b) q) = (big d).step (Q b) (E q) :=
    fun b q => go_comm d (hA b) q
  have hw : E (W p) = flip ((big d).step (Q (which p)) (E p)) := by
    rw [show W p = _ from V_sel d Q hQ p]
    exact congrArg flip (hc _ p)
  rw [h2, h3, hw]
  change flip (flip (E ((big d).step _ ((big d).step _ (E p))))) = _
  rw [flip_flip, hc, hc, hE]
  cases which p
  · rfl
  · exact go_comm d (h _ _) p

/-! ### Marks: different walls have no collisions -/

/-- Each sheet carries a mark for every wall, toggled by crossing that wall. -/
def mark (d : Sheets n S X) : Sheets n (S × (Face n → Bool)) X where
  sign p := d.sign p.1
  cell p := d.cell p.1
  step L :=
    have h : Function.Involutive fun p : S × (Face n → Bool) =>
        (d.step L p.1, fun w => p.2 w ^^ decide (w = L)) := fun p =>
      Prod.ext (DFunLike.congr_fun (d.sq L) p.1) (funext fun w => by simp)
    h.toPerm
  unit p := d.unit p.1
  sq L := Equiv.ext fun p =>
    Prod.ext (DFunLike.congr_fun (d.sq L) p.1) (funext fun w => by
      change ((p.2 w ^^ decide (w = L)) ^^ decide (w = L)) = p.2 w
      simp)
  neg L p := d.neg L p.1
  agree L p := d.agree L p.1
  commute v w h := Equiv.ext fun p =>
    Prod.ext (DFunLike.congr_fun (d.commute v w h).eq p.1) (funext fun u => by
      change ((p.2 u ^^ decide (u = w)) ^^ decide (u = v)) =
        ((p.2 u ^^ decide (u = v)) ^^ decide (u = w))
      exact Bool.xor_right_comm _ _ _)

theorem mark_ne (d : Sheets n S X) {T K : Face n} (h : T ≠ K) (p : S × (Face n → Bool)) :
    (mark d).step T ((mark d).step K p) ≠ p := by
  intro e
  have h1 : ((p.2 T ^^ decide (T = K)) ^^ decide (T = T)) = p.2 T := congrFun (congrArg Prod.snd e) T
  simp [h] at h1

theorem big_ne (d : Sheets n S X) {T K : Face n} (h : T ≠ K) (p : Sh (mark d)) :
    (big (mark d)).step T ((big (mark d)).step K p) ≠ p :=
  fun e => mark_ne d h p.1 (congrArg Prod.fst e)

theorem period_four {Y : Type} (f : Y → Y) (p : Y) (h : f (f p) ≠ p)
    (h' : f (f (f (f p))) = p) : Function.minimalPeriod f p = 4 :=
  Function.minimalPeriod_eq_prime_pow (p := 2) (k := 1) h h'

/-- With marks the orbit of a selected sheet under the two sides of the ribbon has exactly eight
segments: E W has order exactly four at p, and W reverses signs. -/
theorem eight (d : Sheets n S X) {a : Fin (n+1)} (Q : Bool → Face n)
    (hQ : ∀ b, a ∈ (Q b).val) (h : ∀ b c, Nested (Q b) (Q c)) (hq : Q true ≠ Q false)
    {A : Face n} (hA : ∀ b, Nested A (Q b)) (p : Sh (mark d)) :
    Function.minimalPeriod (fun q =>
      (big (mark d)).step A (V (mark d) a (sel (mark d) Q hQ p) q)) p = 4 := by
  have h4 := four (mark d) Q hQ h hA
  have hs : sel (mark d) Q hQ ((big (mark d)).step (Q true) ((big (mark d)).step (Q false) p)) =
      sel (mark d) Q hQ p := by
    rw [sel_step _ Q hQ (fun _ => h true), sel_step _ Q hQ (fun _ => h false)]
  have h5 := h4 ((big (mark d)).step (Q true) ((big (mark d)).step (Q false) p))
  have h6 : (big (mark d)).step (Q true) ((big (mark d)).step (Q false)
      ((big (mark d)).step (Q true) ((big (mark d)).step (Q false) p))) = p := by
    change go _ _ (go _ _ (go _ _ (go _ _ p))) = p
    rw [go_comm _ (h false true), go_go, go_go]
  rw [hs, h6] at h5
  refine period_four _ p (fun e => big_ne d hq p ((h4 p).symm.trans e)) ?_
  dsimp only at h4 h5 ⊢
  rw [h4 p]
  exact h5

/-! ### The first definition: one permutation for each vertex -/

abbrev Sh1 (d : Sheets n S X) := (S × (∀ a : Fin (n+1), G d a)) × Bool

instance [Finite S] (d : Sheets n S X) : Fintype (Sh1 d) := Fintype.ofFinite _

abbrev Slot1 (d : Sheets n S X) (a : Fin (n+1)) :=
  {r : Bool → G d a // ∀ b, r b * r b = 1 ∧ ∀ s, d.sign ((r b).1 s) = -d.sign s}

def Slot1.swap {d : Sheets n S X} {a : Fin (n+1)} (r : Slot1 d a) : Slot1 d a :=
  ⟨fun b => r.1 (!b), fun b => r.2 (!b)⟩

/-! ### The corrected sheets at a strip T and a cell K, in the form used by the ribbon -/

def pair (T K : Face n) (b : Bool) : Face n := bif b then T else K

theorem pair_mem {T K : Face n} {a : Fin (n+1)} (h : T ≤ K) (ha : a ∈ T.val) (b : Bool) :
    a ∈ (pair T K b).val := by
  cases b
  · exact (show T.val ⊆ K.val from h) ha
  · exact ha

theorem pair_nested {T K : Face n} (h : T ≤ K) (b c : Bool) : Nested (pair T K b) (pair T K c) := by
  cases b <;> cases c
  · exact Or.inl le_rfl
  · exact Or.inr h
  · exact Or.inl h
  · exact Or.inl le_rfl

/-- Any wall B inside the strip label, in particular the edge walls {a} and {b}. -/
theorem ribbon_loop (d : Sheets n S X) {T K B : Face n} (h : T ≤ K) {a : Fin (n+1)}
    (ha : a ∈ T.val) (hB : B ≤ T) (p : Sh d) :
    let E := (big d).step B
    let W := V d a (sel d (pair T K) (pair_mem h ha) p)
    E (W (E (W p))) = (big d).step T ((big d).step K p) :=
  four d (pair T K) (pair_mem h ha) (pair_nested h)
    (fun b => Or.inl (by cases b; exacts [hB.trans h, hB])) p

/-- The slots at the two ends of the chord move the selected sheet in the same way. -/
theorem ends_agree (d : Sheets n S X) {T K : Face n} (h : T ≤ K) {a b : Fin (n+1)}
    (ha : a ∈ T.val) (hb : b ∈ T.val) (p : Sh d) :
    V d a (sel d (pair T K) (pair_mem h ha) p) p = V d b (sel d (pair T K) (pair_mem h hb) p) p := by
  rw [V_sel, V_sel]

theorem sum_big [Fintype S] {M : Type} [AddCommMonoid M] (d : Sheets n S X) (f : S → M) :
    ∑ p : Sh d, f p.1 = Nat.card (Om d × Bool) • ∑ s, f s := by
  classical
  let _ : Fintype (Om d) := Fintype.ofFinite _
  refine Eq.trans (sum_congr (by ext; simp only [mem_univ]) fun _ _ => rfl)
    ((Fintype.sum_prod_type (fun p : S × (Om d × Bool) => f p.1)).trans ?_)
  simp only [sum_const, card_univ, Nat.card_eq_fintype_card, smul_sum]

end
end Helper6.Big

namespace Helper2.Wall
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology

section Reflection
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The reflection in the hyperplane `t = 0` along `q`. -/
noncomputable def mir (t : V →L[ℝ] ℝ) (q : V) : C(V, V) := ⟨fun x => x - (2 * t x) • q, by fun_prop⟩

theorem mir_apply (t : V →L[ℝ] ℝ) (q x : V) : mir t q x = x - (2 * t x) • q := rfl

variable {t : V →L[ℝ] ℝ} {q : V}

theorem mir_t (hq : t q = 1) (x : V) : t (mir t q x) = - t x := by
  rw [mir_apply, map_sub, map_smul, hq, smul_eq_mul]; ring

theorem mir_mir (hq : t q = 1) (x : V) : mir t q (mir t q x) = x := by
  rw [mir_apply, mir_t hq, mir_apply]; module

theorem mir_fix {x : V} (hx : t x = 0) : mir t q x = x := by
  rw [mir_apply, hx]; simp

theorem mir_origin (hq : t q = 1) {k : ℕ} {z : Cn V (k+1)} (hz : z ∈ Zr V {0} (k+1)) :
    push (mir t q) (k+1) z + z ∈ Br V {0} (k+1) := by
  let r := mir t q
  let pr : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - t.smulRight q
  have hpr : ∀ x, pr x = x - t x • q := fun x => by simp [pr]
  have hpq : pr q = 0 := by rw [hpr, hq, one_smul, sub_self]
  have hpm : ∀ x, pr (r x) = pr x := fun x => by
    rw [hpr, hpr, mir_t hq, mir_apply]; module
  let A := Up pr t
  let B := Up pr (-t)
  have hA : ∀ x, x ∈ A ↔ pr x ≠ 0 ∨ 0 < t x := fun _ => Iff.rfl
  have hB : ∀ x, x ∈ B ↔ pr x ≠ 0 ∨ t x < 0 := fun x => by
    change (pr x ≠ 0 ∨ 0 < (-t) x) ↔ _
    rw [_root_.neg_apply, neg_pos]
  have hAB : A ∪ B = {0}ᶜ := by
    ext x
    rw [Set.mem_union, hA, hB, Set.mem_compl_singleton_iff]
    constructor
    · rintro h rfl
      simp at h
    · intro hx
      by_contra h
      push Not at h
      have h0 : t x = 0 := le_antisymm h.1.2 h.2.2
      have h1 := h.1.1
      rw [hpr, h0, zero_smul, sub_zero] at h1
      exact hx h1
  have hI : ∀ x, x ∈ A ∩ B ↔ pr x ≠ 0 := fun x => by
    rw [Set.mem_inter_iff, hA, hB]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact h
      · exact h
      · exact h'
      · exact absurd h' (not_lt.mpr h.le)
    · exact fun h => ⟨Or.inl h, Or.inl h⟩
  have mAB : ∀ x ∈ A, r x ∈ B := fun x hx => by
    rw [hB, hpm, mir_t hq, neg_lt_zero]; exact hx
  have mBA : ∀ x ∈ B, r x ∈ A := fun x hx => by
    rw [hA, hpm, mir_t hq, neg_pos]; exact (hB x).mp hx
  let H : C(unitInterval × V, V) :=
    ⟨fun p => p.2 - ((1 - (p.1 : ℝ)) * (2 * t p.2)) • q, by fun_prop⟩
  have H0 : ∀ x, H (0, x) = r x := fun x => by simp [H, r, mir_apply]
  have H1 : ∀ x, H (1, x) = ContinuousMap.id V x := fun x => by simp [H]
  have hc : bd V k z ∈ Ch (A ∪ B) k := by rw [hAB]; exact hz
  obtain ⟨a, ha, b, hb, w, hw, e⟩ := small1 smallSimplices (isOpen_Up pr t) (isOpen_Up pr (-t))
    hc (bdp_bd k z)
  have key : ∃ u ∈ Ch (A ∩ B) k, (∃ v, a + push r k b + u = bd V k v) ∧
      ∃ v, b + push r k a - u = bd V k v := by
    have hab : a + b = bd V k (z - w) := by rw [map_sub, e, add_sub_cancel_right]
    cases k with
    | zero =>
      refine ⟨0, Submodule.zero_mem _, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := htpy H r (ContinuousMap.id V) H0 H1 (bdp_zero b)
        refine ⟨z - w + x, ?_⟩
        rw [map_add, ← hab, hx, push_id]; abel
      · obtain ⟨x, hx⟩ := htpy H r (ContinuousMap.id V) H0 H1 (bdp_zero a)
        refine ⟨z - w + x, ?_⟩
        rw [map_add, ← hab, hx, push_id]; abel
    | succ i =>
      have hs : bd V i a + bd V i b = 0 := by rw [← map_add, hab, bd_bd]
      have hd : bd V i a ∈ Ch (A ∩ B) i := by
        refine Ch_inter (bd_mem ha) ?_
        rw [eq_neg_of_add_eq_zero_left hs]
        exact Submodule.neg_mem _ (bd_mem hb)
      obtain ⟨u, hu, hu'⟩ := htpy_on H r (ContinuousMap.id V) H0 H1 (S := A ∩ B) (T := A ∩ B)
        (fun s x hx => by
          rw [hI] at hx ⊢
          have : pr (H (s, x)) = pr x := by
            change pr (x - ((1 - (s : ℝ)) * (2 * t x)) • q) = pr x
            rw [map_sub, map_smul, hpq, smul_zero, sub_zero]
          rwa [this]) hd (bdp_bd _ _)
      rw [push_id] at hu'
      have hb' : bd V i b = - bd V i a := eq_neg_of_add_eq_zero_right hs
      refine ⟨u, hu, vacyclic ?_, vacyclic ?_⟩
      · rw [map_add, map_add, ← push_bd, hb', map_neg, hu']; abel
      · rw [map_sub, map_add, ← push_bd, hb', hu']; abel
  obtain ⟨u, hu, ⟨v1, h1⟩, ⟨v2, h2⟩⟩ := key
  obtain ⟨x1, hx1, h1'⟩ := Up_bounds (pr := pr) (t := t) hpq hq
    (Submodule.add_mem _ (Submodule.add_mem _ ha (push_mem r mBA hb))
      (Ch_mono Set.inter_subset_left hu)) h1
  obtain ⟨x2, hx2, h2'⟩ := Up_bounds (pr := pr) (t := -t) (q := -q) (by rw [map_neg, hpq, neg_zero])
    (by simp [hq]) (Submodule.sub_mem _ (Submodule.add_mem _ hb (push_mem r mAB ha))
      (Ch_mono Set.inter_subset_right hu)) h2
  have hw' : w ∈ Ch ({0}ᶜ : Set V) (k+1) := by rw [← hAB]; exact hw
  have hrw : push r (k+1) w ∈ Ch ({0}ᶜ : Set V) (k+1) := by
    refine push_mem r (S := {0}ᶜ) (T := {0}ᶜ) (fun x hx h => hx ?_) hw'
    have h3 := mir_mir hq x
    rw [show mir t q x = 0 from h] at h3
    rw [Set.mem_singleton_iff, ← h3]
    exact mir_fix (map_zero t)
  have hx : x1 + x2 + (push r (k+1) w + w) ∈ Ch ({0}ᶜ : Set V) (k+1) := by
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ hrw hw')
    · exact Ch_mono (by rw [← hAB]; exact Set.subset_union_left) hx1
    · exact Ch_mono (by rw [← hAB]; exact Set.subset_union_right) hx2
  obtain ⟨y, hy⟩ := vacyclic (z := push r (k+1) z + z - (x1 + x2 + (push r (k+1) w + w))) (by
    rw [map_sub, map_add, map_add, map_add, map_add, ← h1', ← h2', ← push_bd, ← push_bd, e,
      map_add, map_add]
    abel)
  exact mem_Br.2 ⟨y, _, hx, by rw [← hy]; abel⟩

/-- A reflection reverses the local class at every point of its hyperplane. -/
theorem mir_point (hq : t q = 1) {y : V} (hy : t y = 0) {k : ℕ} {z : Cn V (k+1)}
    (hz : z ∈ Zr V {y} (k+1)) : push (mir t q) (k+1) z + z ∈ Br V {y} (k+1) := by
  have hc : Convex ℝ (segment ℝ 0 y) := convex_segment 0 y
  have hb : Bornology.IsBounded (segment ℝ 0 y) := by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isBounded
  have hf : ∀ x ∈ segment ℝ 0 y, mir t q x = x := by
    rintro x ⟨a, b, _, _, _, rfl⟩
    apply mir_fix
    simp [hy]
  obtain ⟨w, hw, hzw⟩ := grow hb hz
  have hrw : push (mir t q) (k+1) w ∈ Zr V (segment ℝ 0 y) (k+1) := by
    have h := push_Zr (mir t q) (Function.LeftInverse.injective (mir_mir hq)) hw
    rwa [Set.image_congr hf, Set.image_id'] at h
  have h0 := mir_origin hq (Zr_anti (Set.singleton_subset_iff.2 (left_mem_segment ℝ 0 y)) hw)
  have h1 := Br_anti (Set.singleton_subset_iff.2 (right_mem_segment ℝ 0 y))
    (convex_inj hc hb (left_mem_segment ℝ 0 y) (Submodule.add_mem _ hrw hw) h0)
  have h2 : push (mir t q) (k+1) (z - w) ∈ Br V {y} (k+1) := by
    refine push_relative _ (fun x hx => ?_) hzw
    have h3 := mir_mir hq x
    rw [show mir t q x = y from hx, mir_fix hy] at h3
    exact h3.symm
  have h3 := Submodule.add_mem _ h1 (Submodule.add_mem _ h2 hzw)
  rw [map_sub] at h3
  convert h3 using 1
  abel

/-- The reflection lemma on a symmetric convex bounded set. -/
theorem mir_on (hq : t q = 1) {K : Set V} (hK : Convex ℝ K) (hb : Bornology.IsBounded K)
    (hs : ∀ v ∈ K, mir t q v ∈ K) {k : ℕ} {w : Cn V (k+1)} (hw : w ∈ Zr V K (k+1)) :
    push (mir t q) (k+1) w + w ∈ Br V K (k+1) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Br_empty _
  have hy : (1/2 : ℝ) • x + (1/2 : ℝ) • mir t q x ∈ K :=
    hK hx (hs x hx) (by norm_num) (by norm_num) (by norm_num)
  have h0 : t ((1/2 : ℝ) • x + (1/2 : ℝ) • mir t q x) = 0 := by
    rw [map_add, map_smul, map_smul, mir_t hq, smul_neg, add_neg_cancel]
  have hi : mir t q '' K = K := by
    refine Set.Subset.antisymm (Set.image_subset_iff.2 hs) fun v hv => ⟨_, hs v hv, mir_mir hq v⟩
  have hrw := push_Zr (mir t q) (Function.LeftInverse.injective (mir_mir hq)) hw
  rw [hi] at hrw
  exact convex_inj hK hb hy (Submodule.add_mem _ hrw hw)
    (mir_point hq h0 (Zr_anti (Set.singleton_subset_iff.2 hy) hw))

end Reflection

section Sides
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X] {n : ℕ}

omit [NormedSpace ℝ V] in
theorem inclusion_open {M P : Set V} (hM : IsOpen M) (h : M ⊆ P) :
    IsOpenEmbedding (Set.inclusion h) :=
  ⟨IsEmbedding.inclusion h, by
    rw [Set.range_inclusion]; exact hM.preimage continuous_subtype_val⟩

omit [NormedSpace ℝ V] in
/-- The class of the model at an interior point of a tile, as a chain in the tile. -/
theorem exists_local {P : Set V} {y : V} (hy : y ∈ interior P) {w : Cn V n} (hw : w ∈ Zr V {y} n) :
    ∃ a ∈ Zr P {⟨y, interior_subset hy⟩} n, push (inc P) n a - w ∈ Br V {y} n := by
  let j : C(interior P, P) := ⟨Set.inclusion interior_subset, continuous_inclusion _⟩
  have hi : inc (interior P) '' {⟨y, hy⟩} = {y} := Set.image_singleton
  rw [← hi] at hw
  obtain ⟨b, hb, h⟩ := exc_surj smallSimplices (inc (interior P))
    isOpen_interior.isOpenEmbedding_subtypeVal (by rw [hi]; exact isClosed_singleton) hw
  rw [hi] at h
  refine ⟨push j n b, ?_, ?_⟩
  · have h1 := push_Zr j (Set.inclusion_injective interior_subset) hb
    rwa [Set.image_singleton] at h1
  · rw [← push_comp, ← neg_sub]
    exact Submodule.neg_mem _ h

/-- A chart and a tile map which agree on an open set carry the model class to the same class. -/
theorem side [T1Space X] {N P M : Set V} (hN : IsOpen N) (hM : IsOpen M) (hMN : M ⊆ N) (hMP : M ⊆ P)
    {φ : C(N, X)} (hφ : IsOpenEmbedding φ) {q : C(P, X)}
    (he : ∀ v (h : v ∈ M), φ ⟨v, hMN h⟩ = q ⟨v, hMP h⟩) {y : V} (hy : y ∈ M)
    (hq : ∀ u : P, q u = q ⟨y, hMP hy⟩ → u = ⟨y, hMP hy⟩) {w : Cn V n} {a : Cn P n} {b : Cn N n}
    (ha : a ∈ Zr P {⟨y, hMP hy⟩} n) (haw : push (inc P) n a - w ∈ Br V {y} n)
    (hbw : w - push (inc N) n b ∈ Br V {y} n) :
    push φ n b - push q n a ∈ Br X {q ⟨y, hMP hy⟩} n := by
  let i : C(M, P) := ⟨Set.inclusion hMP, continuous_inclusion _⟩
  let j : C(M, N) := ⟨Set.inclusion hMN, continuous_inclusion _⟩
  have hi : i '' {⟨y, hy⟩} = {⟨y, hMP hy⟩} := Set.image_singleton
  rw [← hi] at ha
  obtain ⟨c, _, h⟩ := exc_surj smallSimplices i (inclusion_open hM hMP)
    (by rw [hi]; exact isClosed_singleton) ha
  rw [hi] at h
  have h1 : push (inc P) n (a - push i n c) ∈ Br V {y} n :=
    push_relative (inc P) (L := {y}) (fun x hx => Subtype.ext (show (x : V) = y from hx)) h
  have hij : push (inc P) n (push i n c) = push (inc N) n (push j n c) := by
    rw [← push_comp, ← push_comp]; rfl
  have hNi : inc N '' {⟨y, hMN hy⟩} = {y} := Set.image_singleton
  have h2 : b - push j n c ∈ Br N {⟨y, hMN hy⟩} n := by
    refine exc_inj smallSimplices (inc N) hN.isOpenEmbedding_subtypeVal
      (by rw [hNi]; exact isClosed_singleton) ?_
    rw [hNi]
    have h3 := Submodule.sub_mem _ h1 (Submodule.add_mem _ haw hbw)
    rw [map_sub, hij] at h3
    rw [map_sub]
    convert h3 using 1
    abel
  have h3 : push φ n (b - push j n c) ∈ Br X {q ⟨y, hMP hy⟩} n :=
    push_relative φ (L := {q ⟨y, hMP hy⟩}) (fun x hx => hφ.injective ((show φ x = q ⟨y, hMP hy⟩ from hx).trans (he y hy).symm)) h2
  have h4 : push q n (a - push i n c) ∈ Br X {q ⟨y, hMP hy⟩} n :=
    push_relative q (L := {q ⟨y, hMP hy⟩}) (fun x hx => hq x (show q x = q ⟨y, hMP hy⟩ from hx)) h
  have hqi : push q n (push i n c) = push φ n (push j n c) := by
    have h5 : q.comp i = φ.comp j := ContinuousMap.ext fun v => (he v v.2).symm
    rw [← push_comp, ← push_comp, h5]
  have h5 := Submodule.sub_mem _ h3 h4
  rw [map_sub, map_sub, hqi, sub_sub_sub_cancel_right] at h5
  exact h5

/-- The wall lemma on a fixed compact convex symmetric set. -/
theorem wall [T2Space X] {t : V →L[ℝ] ℝ} {r : V} (hr : t r = 1) {N P K : Set V} (hN : IsOpen N)
    (hs : ∀ v ∈ N, mir t r v ∈ N) (hP : ∀ v ∈ N, 0 < t v → v ∈ P)
    {φ : C(N, X)} (hφ : IsOpenEmbedding φ) {q q' : C(P, X)}
    (h1 : ∀ v (h : v ∈ N) (h0 : 0 < t v), φ ⟨v, h⟩ = q ⟨v, hP v h h0⟩)
    (h2 : ∀ v (h : v ∈ N) (h0 : 0 < t v), φ ⟨mir t r v, hs v h⟩ = q' ⟨v, hP v h h0⟩)
    (hq : ∀ v (h : v ∈ N) (h0 : 0 < t v), ∀ u : P, q u = q ⟨v, hP v h h0⟩ → u = ⟨v, hP v h h0⟩)
    (hq' : ∀ v (h : v ∈ N) (h0 : 0 < t v), ∀ u : P, q' u = q' ⟨v, hP v h h0⟩ → u = ⟨v, hP v h h0⟩)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKN : K ⊆ N) (hKs : ∀ v ∈ K, mir t r v ∈ K)
    (hn : 1 ≤ n) {w : Cn V n} (hw : w ∈ Zr V K n) {e e' : ℤ} (hee : e' = -e) :
    ∃ z ∈ Zr X (φ '' (inc N ⁻¹' K)) n, ∀ y (h : y ∈ K) (h0 : 0 < t y),
      ∀ a ∈ Zr P {⟨y, hP y (hKN h) h0⟩} n, push (inc P) n a - w ∈ Br V {y} n →
        z - e • push q n a ∈ Br X {q ⟨y, hP y (hKN h) h0⟩} n ∧
        z - e' • push q' n a ∈ Br X {q' ⟨y, hP y (hKN h) h0⟩} n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hi : inc N '' (inc N ⁻¹' K) = K := by
    rw [Set.image_preimage_eq_iff]
    exact fun v hv => ⟨⟨v, hKN hv⟩, rfl⟩
  have hw' := hw
  rw [← hi] at hw'
  obtain ⟨b, hb, hbw⟩ := exc_surj smallSimplices (inc N) hN.isOpenEmbedding_subtypeVal
    (by rw [hi]; exact hK.isClosed) hw'
  rw [hi] at hbw
  let H : N ≃ₜ N :=
    { toFun := fun v => ⟨mir t r v, hs v v.2⟩
      invFun := fun v => ⟨mir t r v, hs v v.2⟩
      left_inv := fun v => Subtype.ext (mir_mir hr _)
      right_inv := fun v => Subtype.ext (mir_mir hr _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let ρ : C(N, N) := ⟨H, H.continuous⟩
  have hφ' : IsOpenEmbedding (φ.comp ρ) := hφ.comp H.isOpenEmbedding
  have hsum : push ρ (m+1) b + b ∈ Br N (inc N ⁻¹' K) (m+1) := by
    refine exc_inj smallSimplices (inc N) hN.isOpenEmbedding_subtypeVal
      (by rw [hi]; exact hK.isClosed) ?_
    rw [hi, map_add]
    have h3 : push (inc N) (m+1) (push ρ (m+1) b) = push (mir t r) (m+1) (push (inc N) (m+1) b) := by
      rw [← push_comp, ← push_comp]; rfl
    have h4 := push_relative (mir t r) (L := K) (fun v hv => by
      have := hKs _ hv
      rwa [mir_mir hr] at this) hbw
    have h5 := Submodule.sub_mem _ (mir_on hr hKc hK.isBounded hKs hw) (Submodule.add_mem _ h4 hbw)
    rw [map_sub] at h5
    rw [h3]
    convert h5 using 1
    abel
  let M : Set V := {v | v ∈ N ∧ 0 < t v}
  have hM : IsOpen M := hN.inter (isOpen_lt continuous_const t.continuous)
  refine ⟨e • push φ (m+1) b, (Zr X _ (m+1)).toAddSubgroup.zsmul_mem (push_Zr φ hφ.injective hb) e, ?_⟩
  intro y hy h0 a ha haw
  have hbw' := Br_anti (Set.singleton_subset_iff.2 hy) hbw
  constructor
  · rw [← zsmul_sub]
    exact (Br X _ (m+1)).toAddSubgroup.zsmul_mem (side hN hM (fun v h => h.1) (fun v h => hP v h.1 h.2) hφ
      (fun v h => h1 v h.1 h.2) (y := y) ⟨hKN hy, h0⟩ (hq y (hKN hy) h0) ha haw hbw') e
  · have h3 := side hN hM (fun v h => h.1) (fun v h => hP v h.1 h.2) hφ'
      (fun v h => h2 v h.1 h.2) (y := y) ⟨hKN hy, h0⟩ (hq' y (hKN hy) h0) ha haw hbw'
    have h4 := exc_push φ hφ.injective hsum
    have h5 : q' ⟨y, hP y (hKN hy) h0⟩ ∈ φ '' (inc N ⁻¹' K) :=
      ⟨⟨mir t r y, hs y (hKN hy)⟩, hKs y hy, h2 y (hKN hy) h0⟩
    have h6 := Submodule.sub_mem _ (Br_anti (Set.singleton_subset_iff.2 h5) h4) h3
    have h9 : ∀ x y c : Cn X (m+1), (y + x) - (y - c) = x + c := fun x y c => by abel
    rw [map_add, ← push_comp, h9] at h6
    have h7 := (Br X _ (m+1)).toAddSubgroup.zsmul_mem h6 e
    rw [zsmul_add] at h7
    rw [hee, neg_zsmul, sub_neg_eq_add]
    exact h7

/-- The wall lemma at a point of the wall, with an open neighbourhood. -/
theorem wall_at [FiniteDimensional ℝ V] [T2Space X] {t : V →L[ℝ] ℝ} {r : V} (hr : t r = 1)
    {N P : Set V} (hN : IsOpen N)
    (hs : ∀ v ∈ N, mir t r v ∈ N) (hP : ∀ v ∈ N, 0 < t v → v ∈ P)
    {φ : C(N, X)} (hφ : IsOpenEmbedding φ) {q q' : C(P, X)}
    (h1 : ∀ v (h : v ∈ N) (h0 : 0 < t v), φ ⟨v, h⟩ = q ⟨v, hP v h h0⟩)
    (h2 : ∀ v (h : v ∈ N) (h0 : 0 < t v), φ ⟨mir t r v, hs v h⟩ = q' ⟨v, hP v h h0⟩)
    (hq : ∀ v (h : v ∈ N) (h0 : 0 < t v), ∀ u : P, q u = q ⟨v, hP v h h0⟩ → u = ⟨v, hP v h h0⟩)
    (hq' : ∀ v (h : v ∈ N) (h0 : 0 < t v), ∀ u : P, q' u = q' ⟨v, hP v h h0⟩ → u = ⟨v, hP v h h0⟩)
    (hn : 1 ≤ n) {w : Cn V n} (hw : w ∈ Zr V N n) {e e' : ℤ} (hee : e' = -e)
    {x : V} (hx : x ∈ N) (hx0 : t x = 0) :
    ∃ U : Set X, IsOpen U ∧ φ ⟨x, hx⟩ ∈ U ∧ ∃ z ∈ Zr X U n, ∀ y (h : y ∈ N) (h0 : 0 < t y),
      ∀ a ∈ Zr P {⟨y, hP y h h0⟩} n, push (inc P) n a - w ∈ Br V {y} n →
        (φ ⟨y, h⟩ ∈ U → z - e • push q n a ∈ Br X {q ⟨y, hP y h h0⟩} n) ∧
        (φ ⟨mir t r y, hs y h⟩ ∈ U → z - e' • push q' n a ∈ Br X {q' ⟨y, hP y h h0⟩} n) := by
  obtain ⟨ε, hε, hεN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds hx)
  have hl : IsLinearMap ℝ (mir t r) :=
    ⟨fun a b => by rw [mir_apply, mir_apply, mir_apply, map_add]; module,
      fun c a => by rw [mir_apply, mir_apply, map_smul, smul_eq_mul]; module⟩
  let K : Set V := Metric.closedBall x ε ∩ mir t r ⁻¹' Metric.closedBall x ε
  let O : Set V := Metric.ball x ε ∩ mir t r ⁻¹' Metric.ball x ε
  have hO : IsOpen O := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (mir t r).continuous)
  have hOK : O ⊆ K := fun v hv => ⟨Metric.ball_subset_closedBall hv.1, Metric.ball_subset_closedBall hv.2⟩
  have hOs : ∀ v, mir t r v ∈ O → v ∈ O := fun v hv => by
    have h3 : mir t r (mir t r v) ∈ Metric.ball x ε := hv.2
    rw [mir_mir hr] at h3
    exact ⟨h3, hv.1⟩
  have hKN : K ⊆ N := fun v hv => hεN hv.1
  obtain ⟨z, hz, h⟩ := wall hr hN hs hP hφ h1 h2 hq hq' (K := K)
    ((isCompact_closedBall x ε).inter_right (Metric.isClosed_closedBall.preimage (mir t r).continuous))
    ((convex_closedBall x ε).inter ((convex_closedBall x ε).is_linear_preimage hl)) hKN
    (fun v hv => ⟨hv.2, by
      change mir t r (mir t r v) ∈ Metric.closedBall x ε
      rw [mir_mir hr]; exact hv.1⟩) hn (Zr_anti hKN hw) hee
  have hU : ∀ v (hv : v ∈ N), φ ⟨v, hv⟩ ∈ φ '' (inc N ⁻¹' O) → v ∈ O := by
    rintro v hv ⟨u, hu, he⟩
    have h3 := hφ.injective he
    subst h3
    exact hu
  refine ⟨φ '' (inc N ⁻¹' O), hφ.isOpenMap _ (hO.preimage (inc N).continuous),
    ⟨⟨x, hx⟩, ⟨Metric.mem_ball_self hε, ?_⟩, rfl⟩, z,
    Zr_anti (Set.image_mono (Set.preimage_mono hOK)) hz, fun y hy h0 a ha haw =>
      ⟨fun hu => (h y (hOK (hU y hy hu)) h0 a ha haw).1,
        fun hu => (h y (hOK (hOs y (hU _ (hs y hy) hu))) h0 a ha haw).2⟩⟩
  change mir t r x ∈ Metric.ball x ε
  rw [mir_fix hx0]
  exact Metric.mem_ball_self hε

/-- One coherent local class around every interior point of a tile. -/
theorem tile_at [FiniteDimensional ℝ V] [T2Space X] {M P : Set V} (hM : IsOpen M) (hMP : M ⊆ P)
    {q : C(P, X)} (ho : IsOpenEmbedding fun v : M => q ⟨v, hMP v.2⟩)
    (hq : ∀ v (h : v ∈ M), ∀ u : P, q u = q ⟨v, hMP h⟩ → u = ⟨v, hMP h⟩)
    {w : Cn V n} (hw : w ∈ Zr V M n) (e : ℤ) {x : V} (hx : x ∈ M) :
    ∃ U : Set X, IsOpen U ∧ q ⟨x, hMP hx⟩ ∈ U ∧ ∃ z ∈ Zr X U n, ∀ y (h : y ∈ M),
      q ⟨y, hMP h⟩ ∈ U → ∀ a ∈ Zr P {⟨y, hMP h⟩} n, push (inc P) n a - w ∈ Br V {y} n →
        z - e • push q n a ∈ Br X {q ⟨y, hMP h⟩} n := by
  let φ : C(M, X) := ⟨fun v => q ⟨v, hMP v.2⟩, ho.continuous⟩
  have hφ : IsOpenEmbedding φ := ho
  obtain ⟨ε, hε, hεM⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hM.mem_nhds hx)
  have hi : inc M '' (inc M ⁻¹' Metric.closedBall x ε) = Metric.closedBall x ε := by
    rw [Set.image_preimage_eq_iff]
    exact fun v hv => ⟨⟨v, hεM hv⟩, rfl⟩
  have hw' := Zr_anti hεM hw
  rw [← hi] at hw'
  obtain ⟨b, hb, hbw⟩ := exc_surj smallSimplices (inc M) hM.isOpenEmbedding_subtypeVal
    (by rw [hi]; exact Metric.isClosed_closedBall) hw'
  rw [hi] at hbw
  refine ⟨φ '' (inc M ⁻¹' Metric.ball x ε), hφ.isOpenMap _ (Metric.isOpen_ball.preimage (inc M).continuous),
    ⟨⟨x, hx⟩, Metric.mem_ball_self hε, rfl⟩, e • push φ n b,
    Zr_anti (Set.image_mono (Set.preimage_mono Metric.ball_subset_closedBall))
      ((Zr X _ n).toAddSubgroup.zsmul_mem (push_Zr φ hφ.injective hb) e), ?_⟩
  rintro y hy ⟨u, hu, he⟩ a ha haw
  have h3 : u = ⟨y, hy⟩ := hφ.injective he
  subst h3
  rw [← zsmul_sub]
  exact (Br X _ n).toAddSubgroup.zsmul_mem (side hM hM (fun v h => h) hMP hφ (fun v h => rfl) hy
    (hq y hy) ha haw (Br_anti (Set.singleton_subset_iff.2 (Metric.ball_subset_closedBall hu)) hbw)) e

end Sides
end Helper2.Wall

namespace Helper2.Wall
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X T : Type} [TopologicalSpace X]
  [TopologicalSpace T] {n : ℕ} {c : C(T, V)}

theorem embed_iso (hc : IsEmbedding c) : ∃ (j : C(T, Set.range c)) (i : C(Set.range c, T)),
    (∀ p, (j p : V) = c p) ∧ (∀ p, i (j p) = p) ∧ ∀ v, j (i v) = v := by
  let E := hc.toHomeomorph
  exact ⟨⟨E, E.continuous⟩, ⟨E.symm, E.symm.continuous⟩, fun _ => rfl, E.symm_apply_apply,
    E.apply_symm_apply⟩

/-- Model classes at interior points, pulled back to an abstract tile with coordinates `c`. -/
theorem tile_local (hc : IsEmbedding c) {p : T} (hp : c p ∈ interior (Set.range c)) {w : Cn V n}
    (hw : w ∈ Zr V {c p} n) : ∃ a ∈ Zr T {p} n, push c n a - w ∈ Br V {c p} n := by
  obtain ⟨j, i, hj, hij, hji⟩ := embed_iso hc
  obtain ⟨a, ha, h⟩ := exists_local hp hw
  have hi : Function.Injective i := Function.LeftInverse.injective hji
  have h0 : i ⟨c p, interior_subset hp⟩ = p := by
    rw [show (⟨c p, interior_subset hp⟩ : Set.range c) = j p from Subtype.ext (hj p).symm, hij]
  have h1 := push_Zr i hi ha
  rw [Set.image_singleton, h0] at h1
  refine ⟨push i n a, h1, ?_⟩
  have h2 : c.comp i = inc (Set.range c) := ContinuousMap.ext fun v => by
    change c (i v) = v
    rw [← hj, hji]
  rwa [← push_comp, h2]

/-- One bounded coherent model class which agrees with a given class of the tile. -/
theorem tile_model (hc : IsEmbedding c) {K : Set V} (hb : Bornology.IsBounded K) {p : T} {m : ℕ}
    {a : Cn T (m+1)} (ha : a ∈ Zr T {p} (m+1)) :
    ∃ w ∈ Zr V K (m+1), push c (m+1) a - w ∈ Br V {c p} (m+1) := by
  have h := push_Zr c hc.injective ha
  rw [Set.image_singleton] at h
  exact grow hb h

/-- The wall lemma for two copies of an abstract tile glued along a wall of its coordinates. -/
theorem wall_tile [FiniteDimensional ℝ V] [T2Space X] (hc : IsEmbedding c)
    {t : V →L[ℝ] ℝ} {r : V} (hr : t r = 1) {N : Set V} (hN : IsOpen N)
    (hs : ∀ v ∈ N, mir t r v ∈ N) (hP : ∀ v ∈ N, 0 < t v → v ∈ Set.range c)
    {φ : C(N, X)} (hφ : IsOpenEmbedding φ) {q q' : C(T, X)}
    (h1 : ∀ p (h : c p ∈ N), 0 < t (c p) → φ ⟨c p, h⟩ = q p)
    (h2 : ∀ p (h : c p ∈ N), 0 < t (c p) → φ ⟨mir t r (c p), hs _ h⟩ = q' p)
    (hq : ∀ p, c p ∈ N → 0 < t (c p) → ∀ u, q u = q p → u = p)
    (hq' : ∀ p, c p ∈ N → 0 < t (c p) → ∀ u, q' u = q' p → u = p)
    (hn : 1 ≤ n) {w : Cn V n} (hw : w ∈ Zr V N n) {e e' : ℤ} (hee : e' = -e)
    {x : V} (hx : x ∈ N) (hx0 : t x = 0) :
    ∃ U : Set X, IsOpen U ∧ φ ⟨x, hx⟩ ∈ U ∧ ∃ z ∈ Zr X U n, ∀ p, c p ∈ N → 0 < t (c p) →
      ∀ a ∈ Zr T {p} n, push c n a - w ∈ Br V {c p} n →
        (q p ∈ U → z - e • push q n a ∈ Br X {q p} n) ∧
        (q' p ∈ U → z - e' • push q' n a ∈ Br X {q' p} n) := by
  obtain ⟨j, i, hj, hij, hji⟩ := embed_iso hc
  have hci : ∀ v, c (i v) = v := fun v => by rw [← hj, hji]
  have hinj : Function.Injective j := Function.LeftInverse.injective hij
  obtain ⟨U, hU, hxU, z, hz, h⟩ := wall_at hr hN hs hP hφ (q := q.comp i) (q' := q'.comp i)
    (fun v hv h0 => by
      have := h1 (i ⟨v, hP v hv h0⟩) (by rw [hci]; exact hv) (by rw [hci]; exact h0)
      simp only [hci] at this
      exact this)
    (fun v hv h0 => by
      have := h2 (i ⟨v, hP v hv h0⟩) (by rw [hci]; exact hv) (by rw [hci]; exact h0)
      simp only [hci] at this
      exact this)
    (fun v hv h0 u hu => by
      have := hq (i ⟨v, hP v hv h0⟩) (by rw [hci]; exact hv) (by rw [hci]; exact h0) (i u) hu
      rw [← hji u, this, hji])
    (fun v hv h0 u hu => by
      have := hq' (i ⟨v, hP v hv h0⟩) (by rw [hci]; exact hv) (by rw [hci]; exact h0) (i u) hu
      rw [← hji u, this, hji]) hn hw hee hx hx0
  refine ⟨U, hU, hxU, z, hz, fun p hp h0 a ha haw => ?_⟩
  have e0 : (⟨c p, hP _ hp h0⟩ : Set.range c) = j p := Subtype.ext (hj p).symm
  have h3 := push_Zr j hinj ha
  rw [Set.image_singleton, ← e0] at h3
  have h4 : (inc (Set.range c)).comp j = c := ContinuousMap.ext hj
  have h5 : (q.comp i).comp j = q := ContinuousMap.ext fun p => congrArg q (hij p)
  have h6 : (q'.comp i).comp j = q' := ContinuousMap.ext fun p => congrArg q' (hij p)
  have h7 := h (c p) hp h0 (push j n a) h3 (by rw [← push_comp, h4]; exact haw)
  rw [← push_comp, ← push_comp, h5, h6, e0, h1 p hp h0, h2 p hp h0] at h7
  have h8 : (q.comp i) (j p) = q p := congrArg q (hij p)
  have h9 : (q'.comp i) (j p) = q' p := congrArg q' (hij p)
  rwa [h8, h9] at h7

/-- The interior chart of an abstract tile. -/
theorem tile_interior [FiniteDimensional ℝ V] [T2Space X] (hc : IsEmbedding c)
    {M : Set V} (hM : IsOpen M) (hMP : M ⊆ Set.range c) {q : C(T, X)}
    (ho : IsOpenEmbedding fun p : c ⁻¹' M => q p) (hq : ∀ p, c p ∈ M → ∀ u, q u = q p → u = p)
    {w : Cn V n} (hw : w ∈ Zr V M n) (e : ℤ) {x : T} (hx : c x ∈ M) :
    ∃ U : Set X, IsOpen U ∧ q x ∈ U ∧ ∃ z ∈ Zr X U n, ∀ p, c p ∈ M → q p ∈ U →
      ∀ a ∈ Zr T {p} n, push c n a - w ∈ Br V {c p} n → z - e • push q n a ∈ Br X {q p} n := by
  obtain ⟨j, i, hj, hij, hji⟩ := embed_iso hc
  have hci : ∀ v, c (i v) = v := fun v => by rw [← hj, hji]
  have hinj : Function.Injective j := Function.LeftInverse.injective hij
  let G : M ≃ₜ c ⁻¹' M :=
    { toFun := fun v => ⟨i ⟨v, hMP v.2⟩, by
        change c (i ⟨v, hMP v.2⟩) ∈ M
        rw [hci]; exact v.2⟩
      invFun := fun p => ⟨c p, p.2⟩
      left_inv := fun v => Subtype.ext (hci _)
      right_inv := fun p => Subtype.ext (hc.injective (hci _))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have e0 : ∀ p (h : c p ∈ M), (⟨c p, hMP h⟩ : Set.range c) = j p := fun p h => Subtype.ext (hj p).symm
  have h8 : ∀ p, (q.comp i) (j p) = q p := fun p => congrArg q (hij p)
  obtain ⟨U, hU, hxU, z, hz, h⟩ := tile_at hM hMP (q := q.comp i) (ho.comp G.isOpenEmbedding)
    (fun v hv u hu => by
      have := hq (i ⟨v, hMP hv⟩) (by rw [hci]; exact hv) (i u) hu
      rw [← hji u, this, hji]) hw e hx
  rw [e0 x hx, h8] at hxU
  refine ⟨U, hU, hxU, z, hz, fun p hp hpU a ha haw => ?_⟩
  have h3 := push_Zr j hinj ha
  rw [Set.image_singleton, ← e0 p hp] at h3
  have h4 : (inc (Set.range c)).comp j = c := ContinuousMap.ext hj
  have h5 : (q.comp i).comp j = q := ContinuousMap.ext h8
  have h7 := h (c p) hp (by rw [e0 p hp, h8]; exact hpU) (push j n a) h3
    (by rw [← push_comp, h4]; exact haw)
  rwa [← push_comp, h5, e0 p hp, h8] at h7

end Helper2.Wall

namespace Helper2.Wall
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X T S : Type} [TopologicalSpace X]
  [TopologicalSpace T] {n : ℕ}

/-- A chart around a point `x` of a wall between the tiles `s` and `s'`, whose signs are opposite. -/
def WallAt (c : C(T, V)) (put : S → C(T, X)) (e : S → ℤ) (M K : Set V) (x : X) : Prop :=
  ∃ (s s' : S) (t : V →L[ℝ] ℝ) (r : V) (N : Set V) (hs : ∀ v ∈ N, mir t r v ∈ N) (φ : C(N, X)) (v : N),
    e s' = - e s ∧ t r = 1 ∧ IsOpen N ∧ N ⊆ K ∧ (∀ v ∈ N, 0 < t v → v ∈ Set.range c) ∧
    IsOpenEmbedding φ ∧ φ v = x ∧ t v = 0 ∧
    (∀ p (h : c p ∈ N), 0 < t (c p) → φ ⟨c p, h⟩ = put s p) ∧
    (∀ p (h : c p ∈ N), 0 < t (c p) → φ ⟨mir t r (c p), hs _ h⟩ = put s' p) ∧
    (∀ p, c p ∈ N → 0 < t (c p) → ∀ u, put s u = put s p → u = p) ∧
    (∀ p, c p ∈ N → 0 < t (c p) → ∀ u, put s' u = put s' p → u = p) ∧
    ∀ u : N, t u = 0 → ∀ i p, c p ∈ M → φ u ≠ put i p

/-- Orientation of a tiled manifold from purely local data: interior charts, wall charts with
opposite signs, and a small exceptional set which does not disconnect. -/
theorem orient_of_walls [FiniteDimensional ℝ V] [T2Space X] (hn : 1 ≤ n) (hX : Chd X n)
    {c : C(T, V)} (hc : IsEmbedding c) (put : S → C(T, X)) (e : S → ℤ)
    {M K : Set V} (hM : IsOpen M) (hMc : M ⊆ Set.range c) (hK : Bornology.IsBounded K) (hMK : M ⊆ K)
    (hinj : ∀ s p s' p', c p ∈ M → put s p = put s' p' → s = s' ∧ p = p')
    (hint : ∀ s, IsOpenEmbedding fun p : c ⁻¹' M => put s p)
    (hd : Dense {x | ∃ s p, c p ∈ M ∧ put s p = x}) {A : Set X}
    (hta : ∀ s p, c p ∈ M → put s p ∈ A)
    (ht : ∀ x, ∀ U ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ _root_.IsPreconnected (V ∩ A))
    (hA : ∀ x ∈ A, (∃ s p, c p ∈ M ∧ put s p = x) ∨ WallAt c put e M K x)
    {p0 : T} (hp0 : c p0 ∈ M) {a0 : Cn T n} (ha0 : a0 ∈ Zr T {p0} n) :
    ∃ o : X → Cn X n, OrientAt X n o ∧
      ∀ s, o (put s p0) - e s • push (put s) n a0 ∈ Br X {put s p0} n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  obtain ⟨w, hw, hw0⟩ := tile_model hc hK ha0
  have loc : ∀ p, ∃ a : Cn T (m+1), c p ∈ M → a ∈ Zr T {p} (m+1) ∧
      push c (m+1) a - w ∈ Br V {c p} (m+1) ∧ (p = p0 → a = a0) := by
    intro p
    by_cases h : p = p0
    · subst h
      exact ⟨a0, fun _ => ⟨ha0, hw0, fun _ => rfl⟩⟩
    by_cases hp : c p ∈ M
    · obtain ⟨a, h1, h2⟩ := tile_local hc (interior_mono hMc (by rwa [hM.interior_eq]))
        (Zr_anti (Set.singleton_subset_iff.2 (hMK hp)) hw)
      exact ⟨a, fun _ => ⟨h1, h2, fun h' => (h h').elim⟩⟩
    · exact ⟨0, fun h' => (hp h').elim⟩
  choose a ha using loc
  let o : X → Cn X (m+1) := fun x =>
    if h : ∃ s p, c p ∈ M ∧ put s p = x then e h.choose • push (put h.choose) (m+1)
      (a h.choose_spec.choose) else 0
  have ho : ∀ s p, c p ∈ M → o (put s p) = e s • push (put s) (m+1) (a p) := by
    intro s p hp
    have h : ∃ s' p', c p' ∈ M ∧ put s' p' = put s p := ⟨s, p, hp, rfl⟩
    have h1 := h.choose_spec.choose_spec
    obtain ⟨h2, h3⟩ := hinj _ _ _ _ h1.1 h1.2
    change (if h : ∃ s' p', c p' ∈ M ∧ put s' p' = put s p then _ else _) = _
    rw [dif_pos h, h3, h2]
  have cyc : ∀ x ∈ A, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ z ∈ Zr X U (m+1),
      ∀ s p, c p ∈ M → put s p ∈ U → z - o (put s p) ∈ Br X {put s p} (m+1) := by
    intro x hx
    rcases hA x hx with ⟨s, p, hp, rfl⟩ | ⟨s, s', t, r, N, hs, φ, v, hee, hr, hN, hNK, hP, hφ, rfl, hv,
      h1, h2, hq1, hq2, hoff⟩
    · obtain ⟨U, hU, hxU, z, hz, h⟩ := tile_interior hc hM hMc (hint s) (fun p hp u hu => (hinj _ _ _ _ hp hu.symm).2.symm)
        (Zr_anti hMK hw) (e s) hp
      refine ⟨U ∩ (put s) '' (c ⁻¹' M), hU.inter ?_, ⟨hxU, p, hp, rfl⟩, z,
        Zr_anti Set.inter_subset_left hz, ?_⟩
      · have := (hint s).isOpen_range
        rwa [show Set.range (fun p : c ⁻¹' M => put s p) = put s '' (c ⁻¹' M) by
          ext y; simp] at this
      · rintro s1 p1 hp1 ⟨hu, p2, hp2, h3⟩
        obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hp2 h3
        rw [ho _ _ hp1]
        exact h _ hp1 hu _ (ha _ hp1).1 (ha _ hp1).2.1
    · obtain ⟨U, hU, hxU, z, hz, h⟩ := wall_tile hc hr hN hs hP hφ h1 h2 hq1 hq2 hn
        (Zr_anti hNK hw) hee v.2 hv
      refine ⟨U ∩ Set.range φ, hU.inter hφ.isOpen_range, ⟨hxU, v, rfl⟩, z,
        Zr_anti Set.inter_subset_left hz, ?_⟩
      rintro s1 p1 hp1 ⟨hu, ⟨y, hy⟩, h3⟩
      rw [ho _ _ hp1]
      rcases lt_trichotomy (t y) 0 with h0 | h0 | h0
      · have h4 : 0 < t (mir t r y) := by rw [mir_t hr]; exact neg_pos.2 h0
        obtain ⟨p2, hp2⟩ := hP _ (hs y hy) h4
        have h5 : c p2 ∈ N := by rw [hp2]; exact hs y hy
        have h6 := h2 p2 h5 (by rw [hp2]; exact h4)
        have h7 : (⟨mir t r (c p2), hs _ h5⟩ : N) = ⟨y, hy⟩ :=
          Subtype.ext (by change mir t r (c p2) = y; rw [hp2, mir_mir hr])
        rw [h7, h3] at h6
        obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hp1 h6
        exact (h p1 h5 (by rw [hp2]; exact h4) _ (ha _ hp1).1 (ha _ hp1).2.1).2 hu
      · exact (hoff ⟨y, hy⟩ h0 s1 p1 hp1 h3).elim
      · obtain ⟨p2, rfl⟩ := hP _ hy h0
        have h6 := h3.symm.trans (h1 p2 hy h0)
        obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hp1 h6
        exact (h p1 hy h0 _ (ha _ hp1).1 (ha _ hp1).2.1).1 hu
  choose! U hU hxU z hz hzo using cyc
  obtain ⟨q, hqo, h⟩ := extend_orient hn hX (hd.mono (by rintro _ ⟨s, p, hp, rfl⟩; exact hta s p hp)) ht
    (o := z) (fun x hx => ⟨U x, (hU x hx).mem_nhds (hxU x hx), z x, hz x hx, fun y hy =>
      dense_agree hn hX hd (hU x hx) (hU y hy.2) (hz x hx) (hz y hy.2) (by
        rintro _ ⟨s, p, hp, rfl⟩ h1 h2
        have h := Submodule.sub_mem _ (hzo x hx s p hp h1) (hzo y hy.2 s p hp h2)
        rwa [sub_sub_sub_cancel_right] at h) y hy.1 (hxU y hy.2)⟩)
  refine ⟨q, hqo, fun s => ?_⟩
  have hs := hta s p0 hp0
  have h1 := Submodule.add_mem _ (h _ hs) (hzo _ hs s p0 hp0 (hxU _ hs))
  rwa [sub_add_sub_cancel, ho s p0 hp0, (ha p0 hp0).2.2 rfl] at h1

end Helper2.Wall

namespace Helper2.Codim
open Topology Set

/-- Points of a product of sets, at most one of whose coordinates lies on its wall. -/
def Thin {ι : Type*} {E : ι → Type*} (G W : ∀ i, Set (E i)) : Set (∀ i, E i) :=
  {y | (∀ i, y i ∈ G i) ∧ ∀ i j, y i ∈ W i → y j ∈ W j → i = j}

theorem thin_preconnected {ι : Type*} [Finite ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    (G W : ∀ i, Set (E i)) (hG : ∀ i, _root_.IsPreconnected (G i)) (hW : ∀ i, (G i \ W i).Nonempty) :
    _root_.IsPreconnected (Thin G W) := by
  classical
  have := Fintype.ofFinite ι
  choose p hp using hW
  have move : ∀ (x : ∀ i, E i) (i : ι), x ∈ Thin G W → (∀ j, j ≠ i → x j ∉ W j) →
      ∃ t ⊆ Thin G W, x ∈ t ∧ Function.update x i (p i) ∈ t ∧ _root_.IsPreconnected t := by
    intro x i hx hj
    refine ⟨(fun v => Function.update x i v) '' G i, ?_, ⟨x i, hx.1 i, Function.update_eq_self i x⟩,
      ⟨p i, (hp i).1, rfl⟩, (hG i).image _ (continuous_const.update i continuous_id).continuousOn⟩
    rintro _ ⟨v, hv, rfl⟩
    have key : ∀ k, Function.update x i v k ∈ W k → k = i := by
      intro k hk
      by_contra h
      rw [Function.update_of_ne h] at hk
      exact hj k h hk
    refine ⟨fun k => ?_, fun k l hk hl => (key k hk).trans (key l hl).symm⟩
    change Function.update x i v k ∈ G k
    by_cases h : k = i
    · subst h; rw [Function.update_self]; exact hv
    · rw [Function.update_of_ne h]; exact hx.1 k
  have clean : ∀ (s : Finset ι) (x : ∀ i, E i), x ∈ Thin G W → (∀ j, x j ∉ W j) →
      ∃ t ⊆ Thin G W, x ∈ t ∧ (fun i => if i ∈ s then p i else x i) ∈ t ∧ _root_.IsPreconnected t := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x hx _ => ⟨{x}, singleton_subset_iff.mpr hx, rfl, by simp, isPreconnected_singleton⟩
    | insert i s hs ih =>
      intro x hx hn
      obtain ⟨t, ht, hxt, hyt, hc⟩ := ih x hx hn
      have hz : ∀ j, (fun i => if i ∈ s then p i else x i) j ∉ W j := by
        intro j
        by_cases h : j ∈ s
        · simpa [h] using (hp j).2
        · simpa [h] using hn j
      obtain ⟨u, hu, hyu, hzu, hd⟩ := move _ i (ht hyt) (fun j _ => hz j)
      refine ⟨t ∪ u, union_subset ht hu, Or.inl hxt, Or.inr ?_, hc.union _ hyt hyu hd⟩
      convert hzu using 1
      funext k
      by_cases h : k = i
      · subst h; simp
      · simp [Finset.mem_insert, h]
  have main : ∀ x ∈ Thin G W, ∃ t ⊆ Thin G W, p ∈ t ∧ x ∈ t ∧ _root_.IsPreconnected t := by
    intro x hx
    obtain ⟨y, hy, hny, t, ht, hxt, hyt, hc⟩ : ∃ y ∈ Thin G W, (∀ j, y j ∉ W j) ∧
        ∃ t ⊆ Thin G W, x ∈ t ∧ y ∈ t ∧ _root_.IsPreconnected t := by
      by_cases h : ∃ i, x i ∈ W i
      · obtain ⟨i, hi⟩ := h
        have hj : ∀ j, j ≠ i → x j ∉ W j := fun j h hh => h (hx.2 j i hh hi)
        obtain ⟨t, ht, h1, h2, h3⟩ := move x i hx hj
        refine ⟨_, ht h2, fun j => ?_, t, ht, h1, h2, h3⟩
        by_cases h : j = i
        · subst h; rw [Function.update_self]; exact (hp j).2
        · rw [Function.update_of_ne h]; exact hj j h
      · push Not at h
        exact ⟨x, hx, h, {x}, singleton_subset_iff.mpr hx, rfl, rfl, isPreconnected_singleton⟩
    obtain ⟨u, hu, h1, h2, h3⟩ := clean Finset.univ y hy hny
    refine ⟨t ∪ u, union_subset ht hu, Or.inr (by simpa using h2), Or.inl hxt, hc.union _ hyt h1 h3⟩
  exact isPreconnected_of_forall p main

/-- A box with the codimension two coordinate planes taken out. -/
theorem box_preconnected {ι : Type*} [Finite ι] (J : Set ι) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    _root_.IsPreconnected {y : ι → ℝ | (∀ i, |y i| < r i) ∧ ∀ i ∈ J, ∀ j ∈ J, y i = 0 → y j = 0 → i = j} := by
  convert thin_preconnected (fun i => Ioo (-r i) (r i)) (fun i => {v : ℝ | i ∈ J ∧ v = 0})
    (fun i => isPreconnected_Ioo) (fun i => ⟨r i / 2, ⟨by linarith [hr i], by linarith [hr i]⟩,
      fun h => by linarith [hr i, h.2]⟩) using 1
  ext y
  simp only [Thin, mem_ofPred_eq, mem_Ioo, abs_lt]
  exact and_congr_right fun _ => ⟨fun h i j hi hj => h i hi.1 j hj.1 hi.2 hj.2,
    fun h i hi j hj a b => h i j ⟨hi, a⟩ ⟨hj, b⟩⟩

theorem punctured_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) (r : ℝ) : _root_.IsPreconnected (Metric.ball (0 : E) r \ {0}) := by
  have h := ((isPreconnected_Ioo (a := (0:ℝ)) (b := r)).prod (isPreconnected_sphere hE (0 : E) 1)).image
    (fun p : ℝ × E => p.1 • p.2) (by fun_prop)
  convert h using 1
  ext y
  simp only [mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, mem_image, mem_prod, mem_Ioo,
    mem_sphere_iff_norm, sub_zero, Prod.exists]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := norm_pos_iff.mpr h2
    exact ⟨‖y‖, ‖y‖⁻¹ • y, ⟨⟨h3, h1⟩, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3.ne']⟩,
      by rw [smul_smul, mul_inv_cancel₀ h3.ne', one_smul]⟩
  · rintro ⟨s, u, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    have h4 : ‖s • u‖ = s := by rw [norm_smul, h3, mul_one, Real.norm_of_nonneg h1.le]
    exact ⟨by rw [h4]; exact h2, fun h => by rw [h, norm_zero] at h4; exact h1.ne h4⟩

/-- Real walls and complex coordinates removed only at the origin. -/
theorem mixed_preconnected {ι κ : Type*} [Finite ι] [Finite κ] (J : Set ι) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (ρ : κ → ℝ) :
    _root_.IsPreconnected {y : (ι → ℝ) × (κ → ℂ) | (∀ i, |y.1 i| < r i) ∧ (∀ k, ‖y.2 k‖ < ρ k) ∧
      (∀ i ∈ J, ∀ j ∈ J, y.1 i = 0 → y.1 j = 0 → i = j) ∧ ∀ k, y.2 k ≠ 0} := by
  have h2 : _root_.IsPreconnected {w : κ → ℂ | ∀ k, w k ∈ Metric.ball (0:ℂ) (ρ k) \ {0}} := by
    convert isPreconnected_univ_pi (fun k => punctured_ball (E := ℂ)
      (by rw [Complex.rank_real_complex]; norm_num) (ρ k)) using 1
    ext w; simp
  convert (box_preconnected J hr).prod h2 using 1
  ext y
  simp only [mem_ofPred_eq, mem_prod, mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, forall_and]
  first | done | tauto

/-- Transfer of small connected neighbourhood complements through a chart. -/
theorem chart_small {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {φ : E → X}
    (hφ : IsOpenEmbedding φ) {A : Set X} {p : E}
    (h : ∀ O ∈ 𝓝 p, ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ _root_.IsPreconnected (V ∩ φ ⁻¹' A)) :
    ∀ U ∈ 𝓝 (φ p), ∃ V : Set X, IsOpen V ∧ φ p ∈ V ∧ V ⊆ U ∧ _root_.IsPreconnected (V ∩ A) := by
  intro U hU
  obtain ⟨V, h1, h2, h3, h4⟩ := h _ (hφ.continuous.continuousAt.preimage_mem_nhds hU)
  refine ⟨φ '' V, hφ.isOpenMap V h1, mem_image_of_mem φ h2, image_subset_iff.mpr h3, ?_⟩
  rw [← image_inter_preimage]
  exact h4.image φ hφ.continuous.continuousOn

/-- The hypothesis `ht` of `extend_orient` at the centre of a coordinate box. -/
theorem box_small {ι : Type*} [Finite ι] (J : Set ι) :
    ∀ O ∈ 𝓝 (0 : ι → ℝ), ∃ V : Set (ι → ℝ), IsOpen V ∧ 0 ∈ V ∧ V ⊆ O ∧
      _root_.IsPreconnected (V ∩ {y | ∀ i ∈ J, ∀ j ∈ J, y i = 0 → y j = 0 → i = j}) := by
  have := Fintype.ofFinite ι
  intro O hO
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hO
  refine ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr, h, ?_⟩
  convert box_preconnected J (r := fun _ => r) (fun _ => hr) using 1
  ext y
  simp [pi_norm_lt_iff hr]

end Helper2.Codim

namespace Helper6.Chart
open Complex Helper6.Polygon Helper6.Ribbon
open scoped Manifold ContDiff Topology
noncomputable section

variable {C S : Type}

/-- Squared radii of the annulus. -/
def span : Set ℝ := Set.Ioo 7 10

def seg (A B : ℝ → Plane) (s u : ℝ) : Plane := (1 - u) • A s + u • B s

/-- A straight ribbon between the walls α (at u = 0) and β (at u = 1). The transverse
coordinate is already rescaled to the interval (7,10). -/
structure Strip (l : C → Plane → ℝ) (α β : C) (A B : ℝ → Plane) (P Q : ℝ → ℝ)
    (τ : Plane → ℝ) : Prop where
  ne : α ≠ β
  smooth_A : ContDiffOn ℝ ∞ A span
  smooth_B : ContDiffOn ℝ ∞ B span
  smooth_P : ContDiffOn ℝ ∞ P span
  smooth_Q : ContDiffOn ℝ ∞ Q span
  smooth_τ : ContDiff ℝ ∞ τ
  pos_P : ∀ s ∈ span, 0 < P s
  pos_Q : ∀ s ∈ span, 0 < Q s
  atA : ∀ s ∈ span, ∀ u ∈ Set.Icc (0:ℝ) 1, l α (seg A B s u) = u * P s
  atB : ∀ s ∈ span, ∀ u ∈ Set.Icc (0:ℝ) 1, l β (seg A B s u) = (1 - u) * Q s
  rest : ∀ s ∈ span, ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ c, c ≠ α → c ≠ β → 0 < l c (seg A B s u)
  height : ∀ s ∈ span, ∀ u ∈ Set.Icc (0:ℝ) 1, τ (seg A B s u) = s
  cover : ∀ x ∈ region l, τ x ∈ span → ∃ u ∈ Set.Icc (0:ℝ) 1, x = seg A B (τ x) u

open Classical in
/-- The annulus in the ambient space of the plane and the signed roots. -/
def ribbon (l : C → Plane → ℝ) (α β : C) (A B : ℝ → Plane) (P Q : ℝ → ℝ) (i : C → Bool)
    (z : ℂ) : Plane × (C → ℝ) :=
  (seg A B (normSq z) (folded z), fun c =>
    if c = α then Real.sqrt (P (normSq z)) * signedHole z
    else if c = β then Real.sqrt (Q (normSq z)) * signed z
    else side (i c) (Real.sqrt (l c (seg A B (normSq z) (folded z)))))

/-- The part of the double in which only the roots of α and β may change sign. -/
def patch (α β : C) (τ : Plane → ℝ) (i : C → Bool) : Set (Plane × (C → ℝ)) :=
  {p | τ p.1 ∈ span ∧ ∀ c, c ≠ α → c ≠ β → 0 < side (i c) (p.2 c)}

/-- The square of the annulus coordinate, read off from the ambient point. -/
def code (α β : C) (P Q : ℝ → ℝ) (τ : Plane → ℝ) (p : Plane × (C → ℝ)) : ℂ :=
  ((τ p.1 * (p.2 β / Real.sqrt (Q (τ p.1))) : ℝ) : ℂ) +
    ((τ p.1 * (p.2 α / Real.sqrt (P (τ p.1))) : ℝ) : ℂ) * I

theorem ne_zero {z : ℂ} (hz : z ∈ annulus) : z ≠ 0 := by
  rintro rfl
  have h := hz.1
  rw [map_zero] at h
  norm_num at h

theorem mix (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a ∧ ((a : ℂ) + (b : ℂ) * I).im = b := by
  constructor <;> simp

theorem side_sq (b : Bool) (x : ℝ) : side b x ^ 2 = x ^ 2 := by
  cases b <;> simp [side]

theorem side_side (b : Bool) (x : ℝ) : side b (side b x) = x := by
  cases b <;> simp [side]

variable {l : C → Plane → ℝ} {α β : C} {A B : ℝ → Plane} {P Q : ℝ → ℝ} {τ : Plane → ℝ}

section Base

theorem ribbon_α (i : C → Bool) (z : ℂ) :
    (ribbon l α β A B P Q i z).2 α = Real.sqrt (P (normSq z)) * signedHole z := by
  simp [ribbon]

theorem ribbon_β (H : Strip l α β A B P Q τ) (i : C → Bool) (z : ℂ) :
    (ribbon l α β A B P Q i z).2 β = Real.sqrt (Q (normSq z)) * signed z := by
  simp [ribbon, H.ne.symm]

theorem ribbon_rest (i : C → Bool) (z : ℂ) {c : C} (h1 : c ≠ α) (h2 : c ≠ β) :
    (ribbon l α β A B P Q i z).2 c =
      side (i c) (Real.sqrt (l c (seg A B (normSq z) (folded z)))) := by
  simp [ribbon, h1, h2]

/-- Step 1, well defined. -/
theorem ribbon_mem (H : Strip l α β A B P Q τ) (i : C → Bool) {z : ℂ} (hz : z ∈ annulus) :
    eqs l (ribbon l α β A B P Q i z) = 0 := by
  funext c
  have hb := boundary_squares (ne_zero hz)
  change (ribbon l α β A B P Q i z).2 c ^ 2 - l c (seg A B (normSq z) (folded z)) = 0
  by_cases h1 : c = α
  · subst h1
    rw [ribbon_α, mul_pow, Real.sq_sqrt (H.pos_P _ hz).le, hb.1, H.atA _ hz _ (folded_mem z)]
    ring
  by_cases h2 : c = β
  · subst h2
    rw [ribbon_β H, mul_pow, Real.sq_sqrt (H.pos_Q _ hz).le, hb.2, H.atB _ hz _ (folded_mem z)]
    ring
  rw [ribbon_rest i z h1 h2, side_sq, Real.sq_sqrt (H.rest _ hz _ (folded_mem z) c h1 h2).le,
    sub_self]

/-- Step 1, smooth. -/
theorem ribbon_smooth [Fintype C] (H : Strip l α β A B P Q τ)
    (hl : ∀ c, ContDiff ℝ ∞ (l c)) (i : C → Bool) :
    ContDiffOn ℝ ∞ (ribbon l α β A B P Q i) annulus := by
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => normSq z) annulus := contDiff_normSq'.contDiffOn
  have hm : Set.MapsTo (fun z : ℂ => normSq z) annulus span := fun _ hz => hz
  have hs : ContDiffOn ℝ ∞ (fun z : ℂ => seg A B (normSq z) (folded z)) annulus :=
    ((contDiffOn_const.sub smooth_folded).smul (H.smooth_A.comp hn hm)).add
      (smooth_folded.smul (H.smooth_B.comp hn hm))
  refine hs.prodMk (contDiffOn_pi.mpr fun c => ?_)
  by_cases h1 : c = α
  · subst h1
    simp only [if_true]
    exact ((H.smooth_P.comp hn hm).sqrt fun z hz => (H.pos_P _ hz).ne').mul smooth_signedHole
  by_cases h2 : c = β
  · subst h2
    simp only [h1, if_false, if_true]
    exact ((H.smooth_Q.comp hn hm).sqrt fun z hz => (H.pos_Q _ hz).ne').mul smooth_signed
  simp only [h1, h2, if_false]
  have hr : ContDiffOn ℝ ∞
      (fun z : ℂ => Real.sqrt (l c (seg A B (normSq z) (folded z)))) annulus :=
    ((hl c).comp_contDiffOn hs).sqrt fun z hz => (H.rest _ hz _ (folded_mem z) c h1 h2).ne'
  cases i c
  · exact hr.neg
  · exact hr

theorem square_eq {z : ℂ} (hz : z ≠ 0) :
    z ^ 2 = ((normSq z * signed z : ℝ) : ℂ) + ((normSq z * signedHole z : ℝ) : ℂ) * I := by
  have h : normSq z ≠ 0 := (normSq_pos.mpr hz).ne'
  rw [signed, signedHole, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h, re_add_im]

theorem code_ribbon (H : Strip l α β A B P Q τ) (i : C → Bool) {z : ℂ} (hz : z ∈ annulus) :
    code α β P Q τ (ribbon l α β A B P Q i z) = z ^ 2 := by
  have ht : τ (ribbon l α β A B P Q i z).1 = normSq z := H.height _ hz _ (folded_mem z)
  unfold code
  rw [ht, ribbon_α, ribbon_β H,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (H.pos_P _ hz)).ne',
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (H.pos_Q _ hz)).ne', ← square_eq (ne_zero hz)]

theorem ribbon_patch (H : Strip l α β A B P Q τ) (i : C → Bool) {z : ℂ} (hz : z ∈ annulus) :
    ribbon l α β A B P Q i z ∈ patch α β τ i := by
  refine ⟨?_, fun c h1 h2 => ?_⟩
  · rw [show τ (ribbon l α β A B P Q i z).1 = normSq z from H.height _ hz _ (folded_mem z)]
    exact hz
  · rw [ribbon_rest i z h1 h2, side_side]
    exact Real.sqrt_pos.mpr (H.rest _ hz _ (folded_mem z) c h1 h2)

/-- The coordinate is recovered from its square: this is the whole of step 2. -/
theorem ribbon_eq (H : Strip l α β A B P Q τ) (i : C → Bool) {p : Plane × (C → ℝ)}
    (hp : eqs l p = 0) (hi : p ∈ patch α β τ i) {z : ℂ} (hz : z ^ 2 = code α β P Q τ p) :
    z ∈ annulus ∧ ribbon l α β A B P Q i z = p := by
  obtain ⟨hs, hr⟩ := hi
  obtain ⟨u, hu, hx⟩ := H.cover p.1 (in_region ⟨p, hp⟩) hs
  have hsq : ∀ c, p.2 c ^ 2 = l c p.1 := square ⟨p, hp⟩
  have hs0 : 0 < τ p.1 := lt_trans (by norm_num) hs.1
  have hP := Real.sqrt_pos.mpr (H.pos_P _ hs)
  have hQ := Real.sqrt_pos.mpr (H.pos_Q _ hs)
  have ha : (p.2 α / Real.sqrt (P (τ p.1))) ^ 2 = u := by
    have h := H.atA _ hs u hu
    rw [← hx] at h
    rw [div_pow, hsq, h, Real.sq_sqrt (H.pos_P _ hs).le,
      mul_div_cancel_right₀ _ (H.pos_P _ hs).ne']
  have hb : (p.2 β / Real.sqrt (Q (τ p.1))) ^ 2 = 1 - u := by
    have h := H.atB _ hs u hu
    rw [← hx] at h
    rw [div_pow, hsq, h, Real.sq_sqrt (H.pos_Q _ hs).le,
      mul_div_cancel_right₀ _ (H.pos_Q _ hs).ne']
  have hre : (z ^ 2).re = τ p.1 * (p.2 β / Real.sqrt (Q (τ p.1))) := by
    rw [hz, code, (mix _ _).1]
  have him : (z ^ 2).im = τ p.1 * (p.2 α / Real.sqrt (P (τ p.1))) := by
    rw [hz, code, (mix _ _).2]
  have hn : normSq z = τ p.1 := by
    have h : normSq z ^ 2 = τ p.1 ^ 2 := by
      rw [← map_pow, normSq_apply, hre, him]
      linear_combination (τ p.1 ^ 2) * ha + (τ p.1 ^ 2) * hb
    exact (sq_eq_sq₀ (normSq_nonneg z) hs0.le).mp h
  have hsg : signed z = p.2 β / Real.sqrt (Q (τ p.1)) := by
    rw [signed, hre, hn, mul_div_cancel_left₀ _ hs0.ne']
  have hsh : signedHole z = p.2 α / Real.sqrt (P (τ p.1)) := by
    rw [signedHole, him, hn, mul_div_cancel_left₀ _ hs0.ne']
  have hf : folded z = u := by rw [folded, hsg, hb, sub_sub_cancel]
  have hseg : seg A B (normSq z) (folded z) = p.1 := by rw [hn, hf]; exact hx.symm
  have hza : z ∈ annulus := by
    change normSq z ∈ span
    rw [hn]; exact hs
  refine ⟨hza, Prod.ext hseg (funext fun c => ?_)⟩
  by_cases h1 : c = α
  · subst h1
    rw [ribbon_α, hsh, hn, mul_div_cancel₀ _ hP.ne']
  by_cases h2 : c = β
  · subst h2
    rw [ribbon_β H, hsg, hn, mul_div_cancel₀ _ hQ.ne']
  rw [ribbon_rest i z h1 h2, hseg, ← hsq c, ← side_sq (i c), Real.sqrt_sq (hr c h1 h2).le,
    side_side]

/-- Step 2, the fibres are pairs of opposite points. -/
theorem ribbon_fibre (H : Strip l α β A B P Q τ) (i : C → Bool) {z w : ℂ}
    (hz : z ∈ annulus) (hw : w ∈ annulus) :
    ribbon l α β A B P Q i z = ribbon l α β A B P Q i w ↔ w = z ∨ w = -z := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← code_ribbon H i hz, ← code_ribbon H i hw]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact (ribbon_eq H i (ribbon_mem H i hw) (ribbon_patch H i hw)
    ((code_ribbon H i hz).symm.trans h.symm)).2

end Base

section Phases

open Classical in
/-- Signs of the roots on the phase segment [k, k+1]. -/
def signs (α β : C) (i : C → Bool) (k : ℤ) (c : C) : Bool :=
  if c = α then decide (k % 4 = 0 ∨ k % 4 = 1)
  else if c = β then decide (k % 4 = 0 ∨ k % 4 = 3) else i c

/-- The wall crossed at phase k + 1. -/
def wall (α β : C) (k : ℤ) : C := if k % 2 = 0 then β else α

/-- The sheet on each of the eight phase segments, for a = action of α, b = action of β. -/
def sheets (a b : S → S) (s : S) (k : ℤ) : S :=
  if k % 8 = 0 then s
  else if k % 8 = 1 then b s
  else if k % 8 = 2 then a (b s)
  else if k % 8 = 3 then b (a (b s))
  else if k % 8 = 4 then a (b (a (b s)))
  else if k % 8 = 5 then b (a (b (a (b s))))
  else if k % 8 = 6 then a (b (a (b (a (b s)))))
  else b (a (b (a (b (a (b s))))))

theorem signs_succ (h : α ≠ β) (i : C → Bool) (k : ℤ) :
    signs α β i (k + 1) = toggle (signs α β i k) (wall α β k) := by
  funext c
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with hk | hk | hk | hk
  · have h1 : (k + 1) % 4 = 1 := by omega
    have h2 : k % 2 = 0 := by omega
    by_cases ha : c = α
    · subst ha; simp [signs, toggle, wall, hk, h1, h2, h]
    by_cases hb : c = β
    · subst hb; simp [signs, toggle, wall, hk, h1, h2, ha]
    simp [signs, toggle, wall, h2, ha, hb]
  · have h1 : (k + 1) % 4 = 2 := by omega
    have h2 : k % 2 = 1 := by omega
    by_cases ha : c = α
    · subst ha; simp [signs, toggle, wall, hk, h1, h2]
    by_cases hb : c = β
    · subst hb; simp [signs, toggle, wall, hk, h1, h2, ha]
    simp [signs, toggle, wall, h2, ha, hb]
  · have h1 : (k + 1) % 4 = 3 := by omega
    have h2 : k % 2 = 0 := by omega
    by_cases ha : c = α
    · subst ha; simp [signs, toggle, wall, hk, h1, h2, h]
    by_cases hb : c = β
    · subst hb; simp [signs, toggle, wall, hk, h1, h2, ha]
    simp [signs, toggle, wall, h2, ha, hb]
  · have h1 : (k + 1) % 4 = 0 := by omega
    have h2 : k % 2 = 1 := by omega
    by_cases ha : c = α
    · subst ha; simp [signs, toggle, wall, hk, h1, h2]
    by_cases hb : c = β
    · subst hb; simp [signs, toggle, wall, hk, h1, h2, ha]
    simp [signs, toggle, wall, h2, ha, hb]

theorem signs_four (i : C → Bool) (k n : ℤ) : signs α β i (k + n * 4) = signs α β i k := by
  funext c
  simp only [signs, show (k + n * 4) % 4 = k % 4 by omega]

theorem sheets_eight (a b : S → S) (s : S) (k n : ℤ) :
    sheets a b s (k + n * 8) = sheets a b s k := by
  simp only [sheets, show (k + n * 8) % 8 = k % 8 by omega]

theorem sheets_succ {t : C → S → S} {s : S}
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s) (k : ℤ) :
    sheets (t α) (t β) s (k + 1) = t (wall α β k) (sheets (t α) (t β) s k) := by
  have hk : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 4 ∨ k % 8 = 5 ∨
    k % 8 = 6 ∨ k % 8 = 7 := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk
  · simp [sheets, wall, hk, show (k + 1) % 8 = 1 by omega, show k % 2 = 0 by omega]
  · simp [sheets, wall, hk, show (k + 1) % 8 = 2 by omega, show k % 2 = 1 by omega]
  · simp [sheets, wall, hk, show (k + 1) % 8 = 3 by omega, show k % 2 = 0 by omega]
  · simp [sheets, wall, hk, show (k + 1) % 8 = 4 by omega, show k % 2 = 1 by omega]
  · simp [sheets, wall, hk, show (k + 1) % 8 = 5 by omega, show k % 2 = 0 by omega]
  · simp [sheets, wall, hk, show (k + 1) % 8 = 6 by omega, show k % 2 = 1 by omega]
  · simp [sheets, wall, hk, show (k + 1) % 8 = 7 by omega, show k % 2 = 0 by omega]
  · simp [sheets, wall, hk, show (k + 1) % 8 = 0 by omega, show k % 2 = 1 by omega, h4]

/-- Opposite segments lie on different sheets. -/
theorem sheets_opposite {a b : S → S} {s : S} (ha : Function.Injective a)
    (hb : Function.Injective b) (h2 : a (b (a (b s))) ≠ s) (k : ℤ) :
    sheets a b s (k + 4) ≠ sheets a b s k := by
  have e1 : b (a (b (a (b s)))) ≠ b s := fun h => h2 (hb h)
  have e2 : a (b (a (b (a (b s))))) ≠ a (b s) := fun h => e1 (ha h)
  have e3 : b (a (b (a (b (a (b s)))))) ≠ b (a (b s)) := fun h => e2 (hb h)
  have hk : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 4 ∨ k % 8 = 5 ∨
    k % 8 = 6 ∨ k % 8 = 7 := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk
  · simpa [sheets, hk, show (k + 4) % 8 = 4 by omega] using h2
  · simpa [sheets, hk, show (k + 4) % 8 = 5 by omega] using e1
  · simpa [sheets, hk, show (k + 4) % 8 = 6 by omega] using e2
  · simpa [sheets, hk, show (k + 4) % 8 = 7 by omega] using e3
  · simpa [sheets, hk, show (k + 4) % 8 = 0 by omega] using h2.symm
  · simpa [sheets, hk, show (k + 4) % 8 = 1 by omega] using e1.symm
  · simpa [sheets, hk, show (k + 4) % 8 = 2 by omega] using e2.symm
  · simpa [sheets, hk, show (k + 4) % 8 = 3 by omega] using e3.symm

theorem quarter (y : ℝ) : holeRoot (y + 1) = vertexRoot y ∧ vertexRoot (y + 1) = -holeRoot y := by
  unfold holeRoot vertexRoot
  rw [show Real.pi / 2 * (y + 1) = Real.pi / 2 * y + Real.pi / 2 by ring]
  exact ⟨Real.sin_add_pi_div_two _, Real.cos_add_pi_div_two _⟩

theorem side_not (b : Bool) (y : ℝ) : side (!b) (-y) = side b y := by
  cases b <;> simp [side]

theorem phase_sign (k : ℤ) : ∀ x ∈ Set.Icc (0:ℝ) 1,
    0 ≤ side (decide (k % 4 = 0 ∨ k % 4 = 1)) (holeRoot (k + x)) ∧
    0 ≤ side (decide (k % 4 = 0 ∨ k % 4 = 3)) (vertexRoot (k + x)) := by
  have step : ∀ m : ℤ, ∀ x : ℝ,
      (0 ≤ side (decide ((m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1)) (holeRoot ((m + 1 : ℤ) + x)) ∧
        0 ≤ side (decide ((m + 1) % 4 = 0 ∨ (m + 1) % 4 = 3)) (vertexRoot ((m + 1 : ℤ) + x))) ↔
      (0 ≤ side (decide (m % 4 = 0 ∨ m % 4 = 1)) (holeRoot (m + x)) ∧
        0 ≤ side (decide (m % 4 = 0 ∨ m % 4 = 3)) (vertexRoot (m + x))) := by
    intro m x
    have h1 : decide ((m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1) = decide (m % 4 = 0 ∨ m % 4 = 3) :=
      decide_eq_decide.mpr (by omega)
    have h2 : decide ((m + 1) % 4 = 0 ∨ (m + 1) % 4 = 3) = !decide (m % 4 = 0 ∨ m % 4 = 1) := by
      rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
    rw [show ((m + 1 : ℤ) : ℝ) + x = m + x + 1 by push_cast; ring, (quarter _).1, (quarter _).2,
      h1, h2, side_not, and_comm]
  intro x hx
  induction k using Int.induction_on with
  | zero =>
    have hp := Real.pi_pos
    have h1 := mul_nonneg (half_pos hp).le hx.1
    have h2 := mul_le_mul_of_nonneg_left hx.2 (half_pos hp).le
    simp only [Int.cast_zero, zero_add, holeRoot, vertexRoot, side]
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith),
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩⟩
  | succ n ih => exact (step n x).mpr ih
  | pred n ih =>
    refine (step (-n - 1) x).mp ?_
    rwa [sub_add_cancel]

end Phases

section Lift

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] {t : C → S → S}

open Classical in
def into (z : ℂ) : annulus :=
  if h : z ∈ annulus then ⟨z, h⟩ else ⟨3, by
    change 7 < normSq 3 ∧ normSq 3 < 10
    rw [normSq_ofNat]; norm_num⟩

/-- The two-sheeted chart in the double of the polygon. -/
def base (H : Strip l α β A B P Q τ) (i : C → Bool) (z : ℂ) : Double l :=
  ⟨ribbon l α β A B P Q i (into z), ribbon_mem H i (into z).2⟩

theorem base_val (H : Strip l α β A B P Q τ) (i : C → Bool) {z : ℂ} (hz : z ∈ annulus) :
    (base H i z).1 = ribbon l α β A B P Q i z := by
  simp only [base, into, dif_pos hz]

theorem base_continuous (D : Regular l) (H : Strip l α β A B P Q τ) (i : C → Bool) :
    ContinuousOn (base H i) annulus := by
  refine (Topology.IsInducing.continuousOn_iff
    (g := (Subtype.val : Double l → Plane × (C → ℝ))) ⟨rfl⟩).mpr ?_
  exact (ribbon_smooth H D.smooth i).continuousOn.congr fun _ hz => base_val H i hz

theorem side_mul (b : Bool) (x y : ℝ) : side b (x * y) = x * side b y := by
  cases b <;> simp [side]

/-- On a closed phase segment the point lies in the tile with the listed signs. -/
theorem phase_sides (H : Strip l α β A B P Q τ) (i : C → Bool) {r x : ℝ} (hr : r ≠ 0)
    (hz : point r x ∈ annulus) {k : ℤ} (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) (c : C) :
    0 ≤ side (signs α β i k c) ((base H i (point r x)).1.2 c) := by
  have h := phase_sign k (x - k) ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
  rw [add_sub_cancel] at h
  have hq := signed_roots hr x
  rw [base_val H i hz]
  by_cases h1 : c = α
  · subst h1
    rw [ribbon_α, side_mul, hq.1]
    simp only [signs, if_true]
    exact mul_nonneg (Real.sqrt_nonneg _) h.1
  by_cases h2 : c = β
  · subst h2
    rw [ribbon_β H, side_mul, hq.2]
    simp only [signs, h1, if_false, if_true]
    exact mul_nonneg (Real.sqrt_nonneg _) h.2
  rw [ribbon_rest i _ h1 h2]
  simp only [signs, h1, h2, if_false, side_side]
  exact Real.sqrt_nonneg _

theorem phase_base (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ) (i : C → Bool)
    {r x : ℝ} (hr : r ≠ 0) (hz : point r x ∈ annulus) {k : ℤ}
    (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) :
    base H i (point r x) ∈ (D.core T).baseSet (signs α β i k) := fun c =>
  (neg_neg_of_pos D.collar.choose_spec.1).trans_le (phase_sides H i hr hz hx c)

/-- The fibre label s in the tile with signs j over the base point p. -/
def leaf (D : Regular l) (T : Laws l t) (j : C → Bool) (s : S) (p : Double l) :
    (D.core T).TotalSpace := (sheet (D.core T) j s).symm p

theorem leaf_inj (D : Regular l) (T : Laws l t) {j : C → Bool} {s u : S} {p : Double l}
    (hp : p ∈ (D.core T).baseSet j) (h : leaf D T j s p = leaf D T j u p) : s = u := by
  have h1 := ((sheet (D.core T) j s).map_target hp).2
  have h2 := ((sheet (D.core T) j u).map_target hp).2
  have h1' : ((D.core T).localTriv j (leaf D T j s p)).2 = s := h1
  have h2' : ((D.core T).localTriv j (leaf D T j u p)).2 = u := h2
  rw [← h1', ← h2', h]

/-- The explicit formula at real phase x. -/
def up (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ) (i : C → Bool) (s : S)
    (x : ℝ) (z : ℂ) : (D.core T).TotalSpace :=
  leaf D T (signs α β i ⌊x⌋) (sheets (t α) (t β) s ⌊x⌋) (base H i z)

def lift (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ) (i : C → Bool) (s : S)
    (z : ℂ) : (D.core T).TotalSpace := up D T H i s (4 * arg z / Real.pi) z

theorem lift_point (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ) (i : C → Bool)
    (s : S) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    lift D T H i s (point r x) = up D T H i s x (point r x) := by
  have hn : ‖point r x‖ = r := by
    have h := radius_point r x
    rw [normSq_eq_norm_sq, ← sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp h
  have he := point_arg (point r x)
  rw [hn] at he
  obtain ⟨n, hn'⟩ := (point_eq hr.ne' _ _).mp he
  have hf : ⌊4 * arg (point r x) / Real.pi⌋ = ⌊x⌋ + n * 8 := by
    rw [hn', show x + (n : ℝ) * 8 = x + ((n * 8 : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast]
  unfold lift up
  rw [hf, sheets_eight, show ⌊x⌋ + n * 8 = ⌊x⌋ + (n * 2) * 4 by ring, signs_four]

/-- Consecutive segments agree near the wall between them. -/
theorem leaf_step (D : Regular l) (T : Laws l t) (h : α ≠ β) (i : C → Bool) {s : S}
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s) (k : ℤ) {p : Double l}
    (h1 : p ∈ (D.core T).baseSet (signs α β i k))
    (h2 : p ∈ (D.core T).baseSet (signs α β i (k + 1))) :
    leaf D T (signs α β i (k + 1)) (sheets (t α) (t β) s (k + 1)) p =
      leaf D T (signs α β i k) (sheets (t α) (t β) s k) p := by
  have he := sheet_change (D.core T) (signs α β i k) (signs α β i (k + 1))
    (sheets (t α) (t β) s k) p ⟨h1, h2⟩
  have hc : (D.core T).coordChange (signs α β i k) (signs α β i (k + 1)) p
      (sheets (t α) (t β) s k) = sheets (t α) (t β) s (k + 1) := by
    change change T.action (signs α β i k) (signs α β i (k + 1)) _ = _
    rw [signs_succ h, change_toggle, sheets_succ h4]
    rfl
  rw [hc] at he
  exact he

theorem lift_local (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ) (i : C → Bool)
    {s : S} (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s) {r x : ℝ} (hr : 0 < r)
    (hz : point r x ∈ annulus) :
    ∀ᶠ z in 𝓝 (point r x), base H i z ∈ (D.core T).baseSet (signs α β i ⌊x⌋) ∧
      lift D T H i s z =
        leaf D T (signs α β i ⌊x⌋) (sheets (t α) (t β) s ⌊x⌋) (base H i z) := by
  have h0 := phase_base D T H i hr.ne' hz (k := ⌊x⌋) ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have hc := (base_continuous D H i).continuousAt (open_annulus.mem_nhds hz)
  have e1 := hc.eventually (((D.core T).isOpen_baseSet _).mem_nhds h0)
  obtain ⟨hp, hs⟩ := readPhase_point (a := x) (t := x) hr ⟨by linarith, by linarith⟩
  have hq : ContinuousAt (fun z => (readPhase x z).2) (point r x) :=
    continuous_snd.continuousAt.comp hs.continuousAt
  have hv : (readPhase x (point r x)).2 = x := by rw [hp]
  have e2 : ∀ᶠ z in 𝓝 (point r x), (readPhase x z).2 < ⌊x⌋ + 1 :=
    hq.eventually_lt_const (by change (readPhase x (point r x)).2 < _; rw [hv]; exact Int.lt_floor_add_one x)
  have e3 : ∀ᶠ z in 𝓝 (point r x), (⌊x⌋ : ℝ) - 1 < (readPhase x z).2 :=
    hq.eventually_const_lt (by change _ < (readPhase x (point r x)).2; rw [hv]; linarith [Int.floor_le x])
  have e4 : ∀ᶠ z in 𝓝 (point r x), (⌊x⌋ : ℝ) < x → (⌊x⌋ : ℝ) < (readPhase x z).2 := by
    by_cases h : (⌊x⌋ : ℝ) < x
    · exact (hq.eventually_const_lt (by change _ < (readPhase x (point r x)).2; rw [hv]; exact h)).mono fun _ h' _ => h'
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [e1, e2, e3, e4, open_annulus.mem_nhds hz] with z h1 h2 h3 h5 hza
  refine ⟨h1, ?_⟩
  have hzq : point (readPhase x z).1 (readPhase x z).2 = z := point_readPhase x z
  generalize (readPhase x z).2 = y at h2 h3 h5 hzq
  have hq0 : 0 < (readPhase x z).1 := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have h' := radius_point (readPhase x z).1 y
    rw [hzq, ← h, mul_zero] at h'
    have h7 := hza.1
    rw [h'] at h7
    norm_num at h7
  generalize (readPhase x z).1 = q at hzq hq0
  have hl := lift_point D T H i s hq0 y
  rw [hzq] at hl
  rw [hl]
  unfold up
  by_cases hy : (⌊x⌋ : ℝ) ≤ y
  · rw [show ⌊y⌋ = ⌊x⌋ from Int.floor_eq_iff.mpr ⟨hy, h2⟩]
  · have hy' := lt_of_not_ge hy
    have hf : ⌊y⌋ = ⌊x⌋ - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hb := phase_base D T H i hq0.ne' (by rw [hzq]; exact hza) (k := ⌊x⌋ - 1) (x := y)
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hzq] at hb
    have he := leaf_step D T H.ne i h4 (⌊x⌋ - 1) hb (by rw [sub_add_cancel]; exact h1)
    rw [sub_add_cancel] at he
    rw [hf, he]

theorem polar {z : ℂ} (hz : z ∈ annulus) : ∃ r x, 0 < r ∧ point r x = z :=
  ⟨‖z‖, _, norm_pos_iff.mpr (ne_zero hz), point_arg z⟩

theorem lift_continuous (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ)
    (i : C → Bool) {s : S} (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s)
    {z : ℂ} (hz : z ∈ annulus) : ContinuousAt (lift D T H i s) z := by
  obtain ⟨r, x, hr, rfl⟩ := polar hz
  have h := lift_local D T H i h4 hr hz
  have hc := (base_continuous D H i).continuousAt (open_annulus.mem_nhds hz)
  exact (((sheet (D.core T) _ _).symm.continuousAt h.self_of_nhds.1).comp hc).congr
    (h.mono fun _ h => h.2.symm)

theorem lift_injective (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ)
    (i : C → Bool) {s : S} (h2 : t α (t β (t α (t β s))) ≠ s) :
    Set.InjOn (lift D T H i s) annulus := by
  intro z hz w hw he
  have hb : base H i z = base H i w := congrArg (D.core T).proj he
  have hb' := congrArg Subtype.val hb
  rw [base_val H i hz, base_val H i hw] at hb'
  rcases (ribbon_fibre H i hz hw).mp hb' with h | h
  · exact h.symm
  exfalso
  subst h
  obtain ⟨r, x, hr, rfl⟩ := polar hz
  have h0 := phase_base D T H i hr.ne' hz (k := ⌊x⌋) ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  rw [lift_point D T H i s hr, ← four, lift_point D T H i s hr, up, up, four, ← hb,
    show x + 4 = x + ((4 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast,
    show ⌊x⌋ + 4 = ⌊x⌋ + 1 * 4 by ring, signs_four, one_mul] at he
  exact sheets_opposite (T.inv α).injective (T.inv β).injective h2 ⌊x⌋ (leaf_inj D T h0 he).symm

end Lift

section Inverse

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] {t : C → S → S}

theorem patch_open (H : Strip l α β A B P Q τ) (i : C → Bool) :
    IsOpen (patch α β τ i) := by
  have h : patch α β τ i = {p : Plane × (C → ℝ) | τ p.1 ∈ span} ∩
      ⋂ c, {p | c ≠ α → c ≠ β → 0 < side (i c) (p.2 c)} := by
    ext p; simp [patch]
  rw [h]
  refine (isOpen_Ioo.preimage (H.smooth_τ.continuous.comp continuous_fst)).inter
    (isOpen_iInter_of_finite fun c => ?_)
  by_cases h1 : c = α
  · simp [h1]
  by_cases h2 : c = β
  · simp [h2]
  simp only [ne_eq, h1, h2, not_false_eq_true, forall_true_left]
  refine isOpen_lt continuous_const ?_
  have hc : Continuous (fun p : Plane × (C → ℝ) => p.2 c) := by fun_prop
  cases i c
  · exact hc.neg
  · exact hc

theorem code_smooth (H : Strip l α β A B P Q τ) {p : Plane × (C → ℝ)} (hp : τ p.1 ∈ span) :
    ContDiffAt ℝ ∞ (code α β P Q τ) p := by
  have ht : ContDiffAt ℝ ∞ (fun p : Plane × (C → ℝ) => τ p.1) p :=
    (H.smooth_τ.comp contDiff_fst).contDiffAt
  have hn : span ∈ 𝓝 (τ p.1) := isOpen_Ioo.mem_nhds hp
  have hP : ContDiffAt ℝ ∞ (fun p : Plane × (C → ℝ) => Real.sqrt (P (τ p.1))) p :=
    (((H.smooth_P.contDiffAt hn).comp p ht).sqrt (H.pos_P _ hp).ne')
  have hQ : ContDiffAt ℝ ∞ (fun p : Plane × (C → ℝ) => Real.sqrt (Q (τ p.1))) p :=
    (((H.smooth_Q.contDiffAt hn).comp p ht).sqrt (H.pos_Q _ hp).ne')
  have ha : ContDiffAt ℝ ∞ (fun p : Plane × (C → ℝ) => p.2 α) p := by fun_prop
  have hb : ContDiffAt ℝ ∞ (fun p : Plane × (C → ℝ) => p.2 β) p := by fun_prop
  have h1 := ht.mul (hb.div hQ (Real.sqrt_pos.mpr (H.pos_Q _ hp)).ne')
  have h2 := ht.mul (ha.div hP (Real.sqrt_pos.mpr (H.pos_P _ hp)).ne')
  exact (ofRealCLM.contDiff.contDiffAt.comp p h1).add
    ((ofRealCLM.contDiff.contDiffAt.comp p h2).mul contDiffAt_const)

/-- The square root near z ^ 2 which takes the value z there. -/
def branch (z w : ℂ) : ℂ := z * exp (log (w / z ^ 2) / 2)

theorem branch_self {z : ℂ} (hz : z ≠ 0) : branch z (z ^ 2) = z := by
  rw [branch, div_self (pow_ne_zero 2 hz), log_one, zero_div, exp_zero, mul_one]

theorem branch_sq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : branch z w ^ 2 = w := by
  have h : exp (log (w / z ^ 2) / 2) ^ 2 = w / z ^ 2 := by
    rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      exp_log (div_ne_zero hw (pow_ne_zero 2 hz))]
  rw [branch, mul_pow, h, mul_div_cancel₀ _ (pow_ne_zero 2 hz)]

theorem branch_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (branch z) (z ^ 2) := by
  have h : z ^ 2 / z ^ 2 ∈ slitPlane := by
    rw [div_self (pow_ne_zero 2 hz)]; exact one_mem_slitPlane
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => w / z ^ 2) (z ^ 2) := contDiffAt_id.div_const _
  have h2 : ContDiffAt ℝ ∞ log (z ^ 2 / z ^ 2) := (contDiffAt_log h).restrict_scalars ℝ
  exact contDiffAt_const.mul ((ContDiffAt.comp (g := log) (f := fun w : ℂ => w / z ^ 2) (z ^ 2) h2 h1).div_const 2).cexp

/-- The local inverse of the lift near the image of z. -/
def back (α β : C) (P Q : ℝ → ℝ) (τ : Plane → ℝ) (D : Regular l) (T : Laws l t) (z : ℂ)
    (y : (D.core T).TotalSpace) : ℂ := branch z (code α β P Q τ ((D.core T).proj y).1)

theorem back_spec (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ)
    (i : C → Bool) {s : S} (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s)
    {z : ℂ} (hz : z ∈ annulus) :
    ContinuousAt (back α β P Q τ D T z) (lift D T H i s z) ∧
    back α β P Q τ D T z (lift D T H i s z) = z ∧
    ∀ᶠ y in 𝓝 (lift D T H i s z), back α β P Q τ D T z y ∈ annulus ∧
      lift D T H i s (back α β P Q τ D T z y) = y := by
  have hz0 := ne_zero hz
  have hv : ((D.core T).proj (lift D T H i s z)).1 = ribbon l α β A B P Q i z :=
    base_val H i hz
  have hpc : Continuous (fun y : (D.core T).TotalSpace => ((D.core T).proj y).1) :=
    continuous_subtype_val.comp (D.core T).continuous_proj
  have hi : ((D.core T).proj (lift D T H i s z)).1 ∈ patch α β τ i := by
    rw [hv]; exact ribbon_patch H i hz
  have hw : code α β P Q τ ((D.core T).proj (lift D T H i s z)).1 = z ^ 2 := by
    rw [hv]; exact code_ribbon H i hz
  have hcode : ContinuousAt (fun y : (D.core T).TotalSpace =>
      code α β P Q τ ((D.core T).proj y).1) (lift D T H i s z) :=
    ContinuousAt.comp (g := code α β P Q τ) (code_smooth H hi.1).continuousAt hpc.continuousAt
  have hself : back α β P Q τ D T z (lift D T H i s z) = z := by
    unfold back; rw [hw, branch_self hz0]
  have hcont : ContinuousAt (back α β P Q τ D T z) (lift D T H i s z) := by
    refine ContinuousAt.comp (g := branch z) ?_ hcode
    rw [hw]; exact (branch_smooth hz0).continuousAt
  refine ⟨hcont, hself, ?_⟩
  obtain ⟨r, x, hr, hrx⟩ := polar hz
  have hloc := lift_local D T H i h4 (x := x) hr (by rw [hrx]; exact hz)
  rw [hrx] at hloc
  have e1 := hpc.continuousAt.eventually ((patch_open H i).mem_nhds hi)
  have e2 : ∀ᶠ y in 𝓝 (lift D T H i s z), code α β P Q τ ((D.core T).proj y).1 ≠ 0 :=
    hcode.eventually_ne (by rw [hw]; exact pow_ne_zero 2 hz0)
  have hloc' := hloc
  rw [← hself] at hloc'
  have e3 := hcont.eventually hloc'
  have hy0 : lift D T H i s z ∈ (sheet (D.core T) (signs α β i ⌊x⌋)
      (sheets (t α) (t β) s ⌊x⌋)).source := by
    rw [hloc.self_of_nhds.2]
    exact (sheet (D.core T) _ _).map_target hloc.self_of_nhds.1
  have e4 := (sheet (D.core T) (signs α β i ⌊x⌋)
      (sheets (t α) (t β) s ⌊x⌋)).open_source.mem_nhds hy0
  filter_upwards [e1, e2, e3, e4] with y h1 h2 h3 h5
  obtain ⟨h6, h7⟩ := ribbon_eq H i ((D.core T).proj y).2 h1 (z := back α β P Q τ D T z y)
    (branch_sq hz0 h2)
  refine ⟨h6, ?_⟩
  have h8 : base H i (back α β P Q τ D T z y) = (D.core T).proj y :=
    Subtype.ext ((base_val H i h6).trans h7)
  rw [h3.2, h8]
  exact (sheet (D.core T) _ _).left_inv h5

theorem inv_eq (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ)
    (i : C → Bool) {s : S} (h2 : t α (t β (t α (t β s))) ≠ s) {z : ℂ} (hz : z ∈ annulus) :
    Function.invFunOn (lift D T H i s) annulus (lift D T H i s z) = z :=
  lift_injective D T H i h2 (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz
    (Function.invFunOn_eq ⟨z, hz, rfl⟩)

theorem inv_local (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ)
    (i : C → Bool) {s : S} (h2 : t α (t β (t α (t β s))) ≠ s)
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s) {z : ℂ} (hz : z ∈ annulus) :
    ∀ᶠ y in 𝓝 (lift D T H i s z), y ∈ lift D T H i s '' annulus ∧
      Function.invFunOn (lift D T H i s) annulus y = back α β P Q τ D T z y := by
  filter_upwards [(back_spec D T H i h4 hz).2.2] with y hy
  refine ⟨⟨_, hy.1, hy.2⟩, ?_⟩
  have h := inv_eq D T H i h2 hy.1
  rwa [hy.2] at h

/-- Step 3. The annulus chart on the covering surface. -/
def chart (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ) (i : C → Bool) (s : S)
    (h2 : t α (t β (t α (t β s))) ≠ s)
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s) :
    OpenPartialHomeomorph (D.core T).TotalSpace ℂ where
  toFun := Function.invFunOn (lift D T H i s) annulus
  invFun := lift D T H i s
  source := lift D T H i s '' annulus
  target := annulus
  map_source' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [inv_eq D T H i h2 hz]; exact hz
  map_target' := fun z hz => ⟨z, hz, rfl⟩
  left_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [inv_eq D T H i h2 hz]
  right_inv' := fun z hz => inv_eq D T H i h2 hz
  open_source := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    exact (inv_local D T H i h2 h4 hz).mono fun _ h => h.1
  open_target := open_annulus
  continuousOn_toFun := by
    rintro _ ⟨z, hz, rfl⟩
    exact ((back_spec D T H i h4 hz).1.congr
      ((inv_local D T H i h2 h4 hz).mono fun _ h => h.2.symm)).continuousWithinAt
  continuousOn_invFun := fun _ hz => (lift_continuous D T H i h4 hz).continuousWithinAt

end Inverse

section Smooth

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] [Finite S] {t : C → S → S}

theorem chart_symm_smooth (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ)
    (i : C → Bool) {s : S} (h2 : t α (t β (t α (t β s))) ≠ s)
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s) :
    ContMDiffOn (M' := (D.surface T).Carrier) 𝓘(ℝ, ℂ) 𝓘(ℝ, Model 2) ∞
      (fun z => ((chart D T H i s h2 h4).symm z : (D.surface T).Carrier)) annulus := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  apply (D.smooth_iff T (E := ℂ) (M := ℂ) (f := lift D T H i s) (x := z)
    (lift_continuous D T H i h4 hz)).mpr
  rw [contMDiffAt_iff_contDiffAt]
  exact ((ribbon_smooth H D.smooth i).contDiffAt (open_annulus.mem_nhds hz)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (open_annulus.mem_nhds hz) fun w hw => base_val H i hw)

theorem chart_smooth (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ)
    (i : C → Bool) {s : S} (h2 : t α (t β (t α (t β s))) ≠ s)
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s) :
    ContMDiffOn (M := (D.surface T).Carrier) 𝓘(ℝ, Model 2) 𝓘(ℝ, ℂ) ∞
      (fun y : (D.surface T).Carrier => chart D T H i s h2 h4 y)
      (chart D T H i s h2 h4).source := by
  rintro _ ⟨z, hz, rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  let y : (D.surface T).Carrier := lift D T H i s z
  have hv : D.ambient T y = ribbon l α β A B P Q i z := base_val H i hz
  have hc : ContDiffAt ℝ ∞ (fun p => branch z (code α β P Q τ p)) (D.ambient T y) := by
    rw [hv]
    refine ContDiffAt.comp (g := branch z) _ ?_ (code_smooth H (ribbon_patch H i hz).1)
    rw [code_ribbon H i hz]
    exact branch_smooth (ne_zero hz)
  have hb : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℂ) ∞
      ((fun p => branch z (code α β P Q τ p)) ∘ D.ambient T) y :=
    ContMDiffAt.comp y hc.contMDiffAt (D.ambient_smooth T y)
  have he : (fun y : (D.surface T).Carrier => chart D T H i s h2 h4 y) =ᶠ[𝓝 y]
      ((fun p => branch z (code α β P Q τ p)) ∘ D.ambient T) :=
    (inv_local D T H i h2 h4 hz).mono fun _ h => h.2
  exact hb.congr_of_eventuallyEq he

end Smooth

section Segments

theorem tile_self (p : Double l) (j : C → Bool) (h : ∀ c, 0 ≤ side (j c) (p.1.2 c)) :
    tile j ⟨p.1.1, in_region p⟩ = p := by
  refine Subtype.ext (Prod.ext rfl (funext fun c => ?_))
  change side (j c) (Real.sqrt (l c p.1.1)) = p.1.2 c
  rw [← square p c, ← side_sq (j c), Real.sqrt_sq (h c), side_side]

theorem seg_region (H : Strip l α β A B P Q τ) {r x : ℝ} (hz : point r x ∈ annulus) :
    seg A B (r * r) (folded (point r x)) ∈ region l := by
  have h := in_region ⟨_, ribbon_mem H (fun _ => true) hz⟩
  rw [← radius_point r x]
  exact h

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] {t : C → S → S}

/-- The explicit sheet on each closed phase segment. -/
theorem lift_segment (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ)
    (i : C → Bool) {s : S} (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s)
    {r x : ℝ} (hr : 0 < r) (hz : point r x ∈ annulus) {k : ℤ}
    (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) :
    lift D T H i s (point r x) = D.place T (signs α β i k) (sheets (t α) (t β) s k)
      ⟨seg A B (r * r) (folded (point r x)), seg_region H hz⟩ := by
  have hb := phase_base D T H i hr.ne' hz hx
  have h1 : lift D T H i s (point r x) =
      leaf D T (signs α β i k) (sheets (t α) (t β) s k) (base H i (point r x)) := by
    rw [lift_point D T H i s hr, up]
    rcases hx.2.lt_or_eq with h | h
    · rw [Int.floor_eq_iff.mpr ⟨hx.1, h⟩]
    · have hf : ⌊x⌋ = k + 1 := by
        rw [h, show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast]
      rw [hf]
      refine leaf_step D T H.ne i h4 k hb (phase_base D T H i hr.ne' hz ?_)
      push_cast
      exact ⟨h.ge, by linarith⟩
  have h2 := tile_self (base H i (point r x)) (signs α β i k) (phase_sides H i hr.ne' hz hx)
  have h3 : (⟨(base H i (point r x)).1.1, in_region (base H i (point r x))⟩ : region l) =
      ⟨seg A B (r * r) (folded (point r x)), seg_region H hz⟩ := by
    apply Subtype.ext
    change (base H i (point r x)).1.1 = seg A B (r * r) (folded (point r x))
    rw [base_val H i hz, ← radius_point r x]
    rfl
  rw [h1, ← h3]
  unfold Regular.place leaf
  rw [h2]

/-- The domain of the chart: the eight tiles, cut to the strip. -/
theorem chart_source (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ)
    (i : C → Bool) {s : S} (h2 : t α (t β (t α (t β s))) ≠ s)
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s) :
    (chart D T H i s h2 h4).source = {y | ∃ (k : ℤ) (x : region l), τ x.1 ∈ span ∧
      y = D.place T (signs α β i k) (sheets (t α) (t β) s k) x} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, x, hr, rfl⟩ := polar hz
    refine ⟨⌊x⌋, _, ?_, lift_segment D T H i h4 hr hz
      ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩⟩
    have hs : r * r ∈ span := by rw [← radius_point r x]; exact hz
    change τ (seg A B (r * r) (folded (point r x))) ∈ span
    rw [H.height _ hs _ (folded_mem _)]
    exact hs
  · rintro ⟨k, x, hx, rfl⟩
    obtain ⟨u, hu, he⟩ := H.cover x.1 x.2 hx
    have h0 : 0 < τ x.1 := lt_trans (by norm_num) hx.1
    have hr : 0 < Real.sqrt (τ x.1) := Real.sqrt_pos.mpr h0
    have hrr : Real.sqrt (τ x.1) * Real.sqrt (τ x.1) = τ x.1 := Real.mul_self_sqrt h0.le
    obtain ⟨v, hv, -⟩ := traversal_unique hr.ne' ⟨u, hu⟩
    have hq : ∃ y ∈ Set.Icc (k : ℝ) (k + 1), folded (point (Real.sqrt (τ x.1)) y) = u := by
      rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
      · refine ⟨2 * (m : ℝ) + v, ?_, ?_⟩
        · rw [hm]; push_cast
          exact ⟨by linarith [v.2.1], by linarith [v.2.2]⟩
        · exact ((folded_eq_iff hr.ne' _ _).mpr ⟨m, Or.inl rfl⟩).symm.trans hv
      · refine ⟨2 * ((m + 1 : ℤ) : ℝ) - v, ?_, ?_⟩
        · rw [hm]; push_cast
          exact ⟨by linarith [v.2.2], by linarith [v.2.1]⟩
        · exact ((folded_eq_iff hr.ne' _ _).mpr ⟨m + 1, Or.inr rfl⟩).symm.trans hv
    obtain ⟨y, hy, hf⟩ := hq
    have hz : point (Real.sqrt (τ x.1)) y ∈ annulus := by
      change normSq _ ∈ span
      rw [radius_point, hrr]; exact hx
    refine ⟨_, hz, (lift_segment D T H i h4 hr hz hy).trans ?_⟩
    congr 1
    apply Subtype.ext
    change seg A B _ _ = x.1
    rw [hrr, hf]
    exact he.symm

end Segments

section Frames

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] [Finite S] {t : C → S → S}

/-- Disjoint ribbon charts form a frame, the input of Ribbon.transplant. -/
def frame {J : Type*} (D : Regular l) (T : Laws l t) {α β : J → C} {A B : J → ℝ → Plane}
    {P Q : J → ℝ → ℝ} {τ : J → Plane → ℝ}
    (H : ∀ j, Strip l (α j) (β j) (A j) (B j) (P j) (Q j) (τ j)) (i : J → C → Bool) (s : J → S)
    (h2 : ∀ j, t (α j) (t (β j) (t (α j) (t (β j) (s j)))) ≠ s j)
    (h4 : ∀ j, t (α j) (t (β j) (t (α j) (t (β j) (t (α j) (t (β j) (t (α j) (t (β j)
      (s j)))))))) = s j)
    (hd : ∀ j k y, y ∈ (chart D T (H j) (i j) (s j) (h2 j) (h4 j)).source →
      y ∈ (chart D T (H k) (i k) (s k) (h2 k) (h4 k)).source → j = k) :
    Frame J (Model 2) (D.surface T).Carrier annulus where
  E j := chart D T (H j) (i j) (s j) (h2 j) (h4 j)
  target_eq _ := rfl
  smooth j := chart_smooth D T (H j) (i j) (h2 j) (h4 j)
  smooth_symm j := chart_symm_smooth D T (H j) (i j) (h2 j) (h4 j)
  disj := hd

end Frames

section Disjoint

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] {t : C → S → S}

theorem sheets_keep {X : Type*} {a b : S → S} {f : S → X} (ha : ∀ s, f (a s) = f s)
    (hb : ∀ s, f (b s) = f s) (s : S) (k : ℤ) : f (sheets a b s k) = f s := by
  unfold sheets
  split_ifs <;> simp only [ha, hb]

theorem change_keep {X : Type*} (T : Laws l t) {f : S → X} {i j : C → Bool}
    (h : ∀ c, i c ≠ j c → ∀ s, f (t c s) = f s) (s : S) : f (change T.action i j s) = f s := by
  have aux : ∀ a : List C, ∀ s, f ((a.map (factor T.action i j)).prod s) = f s := by
    intro a
    induction a with
    | nil => intro s; simp
    | cons c a ih =>
      intro s
      rw [List.map_cons, List.prod_cons]
      change f (factor T.action i j c ((a.map (factor T.action i j)).prod s)) = f s
      unfold factor
      split_ifs with hc
      · exact ih s
      · exact (h c hc _).trans (ih s)
  exact aux _ s

/-- Two charts over the same strip meet only if the fixed signs agree and no invariant of the
two wall actions separates the starting sheets. -/
theorem chart_meet {X : Type*} (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ)
    {i j : C → Bool} {s u : S} (h2 : t α (t β (t α (t β s))) ≠ s)
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s)
    (g2 : t α (t β (t α (t β u))) ≠ u)
    (g4 : t α (t β (t α (t β (t α (t β (t α (t β u))))))) = u)
    {f : S → X} (hα : ∀ s, f (t α s) = f s) (hβ : ∀ s, f (t β s) = f s)
    {y : (D.core T).TotalSpace} (hy : y ∈ (chart D T H i s h2 h4).source)
    (hy' : y ∈ (chart D T H j u g2 g4).source) :
    (∀ c, c ≠ α → c ≠ β → i c = j c) ∧ f s = f u := by
  rw [chart_source] at hy hy'
  obtain ⟨k, x, hx, rfl⟩ := hy
  obtain ⟨m, x', -, he⟩ := hy'
  obtain ⟨-, hc, hs⟩ := (D.place_eq T).mp he
  obtain ⟨v, hv, hxv⟩ := H.cover x.1 x.2 hx
  have hrest : ∀ c, signs α β i k c ≠ signs α β j m c → c = α ∨ c = β := by
    intro c h
    by_contra! hn
    have hp := H.rest _ hx v hv c hn.1 hn.2
    rw [← hxv, hc c h] at hp
    exact lt_irrefl _ hp
  constructor
  · intro c h1 h2
    by_contra hn
    have h := hrest c (by simpa only [signs, h1, h2, if_false] using hn)
    exact h.elim h1 h2
  · have h := change_keep T (f := f) (i := signs α β i k) (j := signs α β j m)
      (fun c hc' => by rcases hrest c hc' with rfl | rfl <;> assumption)
      (sheets (t α) (t β) s k)
    rw [hs, sheets_keep hα hβ, sheets_keep hα hβ] at h
    exact h.symm

end Disjoint

section Affine

theorem affine_mix {f : Plane → ℝ} {p q r : ℝ} (h : ∀ x, f x = p * x.1 + q * x.2 + r)
    (x y : Plane) (u : ℝ) : f ((1 - u) • x + u • y) = (1 - u) * f x + u * f y := by
  rw [h, h, h]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem affine_smooth {f : Plane → ℝ} {p q r : ℝ} (h : ∀ x, f x = p * x.1 + q * x.2 + r) :
    ContDiff ℝ ∞ f := by
  rw [show f = fun x : Plane => p * x.1 + q * x.2 + r from funext h]
  fun_prop

/-- Two points on a level line of an affine function span it. -/
theorem on_line {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {v w : Plane} (hv : a * v.1 + b * v.2 = 0)
    (hw : a * w.1 + b * w.2 = 0) (h0 : v ≠ 0) : ∃ u : ℝ, w = u • v := by
  have hd : w.1 * v.2 - w.2 * v.1 = 0 := by
    rcases hab with h | h
    · exact (mul_eq_zero.mp (show a * (w.1 * v.2 - w.2 * v.1) = 0 by
        linear_combination v.2 * hw - w.2 * hv)).resolve_left h
    · exact (mul_eq_zero.mp (show b * (w.1 * v.2 - w.2 * v.1) = 0 by
        linear_combination w.1 * hv - v.1 * hw)).resolve_left h
  have hn : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
    intro h
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact h0 (Prod.ext h1 h2)
  refine ⟨(w.1 * v.1 + w.2 * v.2) / (v.1 ^ 2 + v.2 ^ 2), Prod.ext ?_ ?_⟩
  · rw [Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination v.2 * hd
  · rw [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination -v.1 * hd

/-- A polygon with affine walls and an affine transverse coordinate gives a strip as soon as the
two end curves meet only their own wall. -/
theorem strip_affine (h : α ≠ β) {p q r : C → ℝ}
    (hl : ∀ c x, l c x = p c * x.1 + q c * x.2 + r c) {a b d : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hτ : ∀ x, τ x = a * x.1 + b * x.2 + d)
    (hA : ContDiffOn ℝ ∞ A span) (hB : ContDiffOn ℝ ∞ B span)
    (tA : ∀ s ∈ span, τ (A s) = s) (tB : ∀ s ∈ span, τ (B s) = s)
    (zA : ∀ s ∈ span, l α (A s) = 0) (zB : ∀ s ∈ span, l β (B s) = 0)
    (pA : ∀ s ∈ span, ∀ c, c ≠ α → 0 < l c (A s))
    (pB : ∀ s ∈ span, ∀ c, c ≠ β → 0 < l c (B s)) :
    Strip l α β A B (fun s => l α (B s)) (fun s => l β (A s)) τ where
  ne := h
  smooth_A := hA
  smooth_B := hB
  smooth_P := (affine_smooth (hl α)).comp_contDiffOn hB
  smooth_Q := (affine_smooth (hl β)).comp_contDiffOn hA
  smooth_τ := affine_smooth hτ
  pos_P s hs := pB s hs α h
  pos_Q s hs := pA s hs β h.symm
  atA s hs u _ := by rw [seg, affine_mix (hl α), zA s hs]; ring
  atB s hs u _ := by rw [seg, affine_mix (hl β), zB s hs]; ring
  rest s hs u hu c h1 h2 := by
    rw [seg, affine_mix (hl c)]
    have h3 := pA s hs c h1
    have h4 := pB s hs c h2
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have h5 := mul_pos h0 h4
      have h6 := mul_nonneg (sub_nonneg.mpr hu.2) h3.le
      linarith
  height s hs u _ := by rw [seg, affine_mix hτ, tA s hs, tB s hs]; ring
  cover x hx hs := by
    have h1 := tA _ hs
    have h2 := tB _ hs
    have h3 := pB _ hs α h
    have h4 := pA _ hs β h.symm
    have hne : B (τ x) - A (τ x) ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he, zA _ hs] at h3
      exact lt_irrefl _ h3
    rw [hτ (A _)] at h1
    rw [hτ (B _)] at h2
    have h0 := hτ x
    obtain ⟨u, hu⟩ := on_line hab (v := B (τ x) - A (τ x)) (w := x - A (τ x))
      (by simp only [Prod.fst_sub, Prod.snd_sub]; linarith)
      (by simp only [Prod.fst_sub, Prod.snd_sub]; linarith) hne
    have he : x = seg A B (τ x) u := by
      calc x = A (τ x) + (x - A (τ x)) := by abel
        _ = A (τ x) + u • (B (τ x) - A (τ x)) := by rw [← hu]
        _ = seg A B (τ x) u := by unfold seg; module
    have hα : 0 ≤ u * l α (B (τ x)) := by
      have h5 := (hx α).trans_eq (congrArg (l α) he)
      rw [seg, affine_mix (hl α), zA _ hs] at h5
      linarith
    have hβ : 0 ≤ (1 - u) * l β (A (τ x)) := by
      have h5 := (hx β).trans_eq (congrArg (l β) he)
      rw [seg, affine_mix (hl β), zB _ hs] at h5
      linarith
    exact ⟨u, ⟨nonneg_of_mul_nonneg_left hα h3,
      sub_nonneg.mp (nonneg_of_mul_nonneg_left hβ h4)⟩, he⟩

end Affine

end
end Helper6.Chart


open scoped Topology
namespace Helper6.Bent

open Helper6.Polygon

noncomputable section

section Quadratic

variable {ε u v p q x : ℝ}

theorem bend_right (h0 : 0 ≤ ε) (h1 : ε < 1) (hw : v - u ≤ 1 / 4) (_hp : u ≤ p) (hpq : p < q)
    (hq : q ≤ v) (hx : v ≤ x) :
    ε * ((x - u) * (x - v) - (x - p) * (x - q)) ≤ (x - v) / 2 ∧
      (0 < ε → x = v → ε * ((x - u) * (x - v) - (x - p) * (x - q)) = 0 → x = q) := by
  constructor
  · have h2 : (x - v) * (x - v) ≤ (x - p) * (x - q) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h3 : (x - v) * (v - u) ≤ (x - v) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hw (by linarith)
    have h4 : (x - u) * (x - v) - (x - p) * (x - q) ≤ (x - v) * (1 / 4) := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 h0
    have h6 : ε * ((x - v) * (1 / 4)) ≤ 1 * ((x - v) * (1 / 4)) :=
      mul_le_mul_of_nonneg_right h1.le (by linarith)
    linarith
  · intro he hxv h
    subst hxv
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · have h' : (x - p) * (x - q) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h | h <;> linarith

theorem bend_left (h0 : 0 ≤ ε) (h1 : ε < 1) (hw : v - u ≤ 1 / 4) (hp : u ≤ p) (hpq : p < q)
    (hq : q ≤ v) (hx : x ≤ u) :
    ε * ((x - u) * (x - v) - (x - p) * (x - q)) ≤ (u - x) / 2 ∧
      (0 < ε → x = u → ε * ((x - u) * (x - v) - (x - p) * (x - q)) = 0 → x = p) := by
  have h := bend_right (ε := ε) (u := -v) (v := -u) (p := -q) (q := -p) (x := -x) h0 h1
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have e : ε * ((-x - -v) * (-x - -u) - (-x - -q) * (-x - -p)) =
      ε * ((x - u) * (x - v) - (x - p) * (x - q)) := by ring
  rw [e] at h
  exact ⟨by linarith [h.1], fun he hx h' => neg_injective (h.2 he (by linarith) h')⟩

theorem bend_inside (h0 : 0 ≤ ε) (h1 : ε < 1) (hw : v - u ≤ 1 / 4) (hp : u ≤ p)
    (hq : q ≤ v) (hx : p ≤ x) (hx' : x ≤ q) :
    0 ≤ ε * ((x - u) * (v - x) - (x - p) * (q - x)) ∧
    ε * ((x - u) * (v - x) - (x - p) * (q - x)) ≤ (v - x) / 2 ∧
    ε * ((x - u) * (v - x) - (x - p) * (q - x)) ≤ (x - u) / 2 ∧
    ε * ((x - u) * (v - x) - (x - p) * (q - x)) ≤ ε := by
  have h2 : (x - p) * (q - x) ≤ (x - u) * (v - x) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h3 : 0 ≤ (x - p) * (q - x) := mul_nonneg (by linarith) (by linarith)
  have h4 : (x - u) * (v - x) ≤ (1 / 4) * (v - x) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : (x - u) * (v - x) ≤ (x - u) * (1 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hv : 0 ≤ v - x := by linarith
  have hu : 0 ≤ x - u := by linarith
  have k : ∀ B : ℝ, 0 ≤ B → (x - u) * (v - x) - (x - p) * (q - x) ≤ B →
      ε * ((x - u) * (v - x) - (x - p) * (q - x)) ≤ B := fun B hB h =>
    (mul_le_mul_of_nonneg_left h h0).trans (mul_le_of_le_one_left hB h1.le)
  refine ⟨mul_nonneg h0 (by linarith), k _ (by linarith) (by linarith),
    k _ (by linarith) (by linarith), ?_⟩
  exact mul_le_of_le_one_right h0 (by linarith)

end Quadratic

section Lines

/-- Line of the border {a,a+1}. -/
def bord (a x : ℝ) : ℝ := (2 * a + 1) * x - a * (a + 1)

theorem bord_right {a b x : ℝ} (h : a + 1 ≤ b) (hx : b < x) : bord a x < bord b x := by
  have := mul_pos (show 0 < b - a by linarith) (show 0 < 2 * x - (a + b + 1) by linarith)
  unfold bord
  nlinarith

theorem bord_left {a b x : ℝ} (h : a + 1 ≤ b) (hx : x < a + 1) : bord b x < bord a x := by
  have := mul_pos (show 0 < b - a by linarith) (show 0 < a + b + 1 - 2 * x by linarith)
  unfold bord
  nlinarith

/-- The two ends of the old vertex edges. -/
def xm (n : ℕ) (τ : ℝ) (a : Fin (n + 1)) : ℝ := if a.val = 0 then τ / n else a.val - τ
def xp (n : ℕ) (τ : ℝ) (a : Fin (n + 1)) : ℝ := if a.val = n then n - τ / n else a.val + τ

/-- Subdivisions of all vertex edges. -/
structure Knots (n m : ℕ) (τ : ℝ) (k : Fin (n + 1) → ℕ → ℝ) : Prop where
  three : 3 ≤ n
  pos : 0 < τ
  small : (2 * (n : ℝ) + 2) * τ < 1
  first : ∀ a, k a 0 = xm n τ a
  last : ∀ a, k a (m + 1) = xp n τ a
  step : ∀ a j, j ≤ m → k a j < k a (j + 1)

abbrev Low (n m : ℕ) := Fin n ⊕ Fin (n + 1) × Fin (m + 1)
abbrev Edge (n m : ℕ) := Unit ⊕ Low n m

variable {n m : ℕ} {τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}

/-- Slope and intercept of the lower edges. -/
def slope (n m : ℕ) (τ ε : ℝ) (k : Fin (n + 1) → ℕ → ℝ) : Low n m → ℝ
  | .inl a => 2 * (a.val : ℝ) + 1
  | .inr (a, j) => 2 * (a.val : ℝ) + ε * (k a j + k a (j + 1) - xm n τ a - xp n τ a)

def icept (n m : ℕ) (τ ε : ℝ) (k : Fin (n + 1) → ℕ → ℝ) : Low n m → ℝ
  | .inl a => -((a.val : ℝ) * (a.val + 1))
  | .inr (a, j) => -(a.val : ℝ) ^ 2 + τ + ε * (xm n τ a * xp n τ a - k a j * k a (j + 1))

def line (n m : ℕ) (τ ε : ℝ) (k : Fin (n + 1) → ℕ → ℝ) (e : Low n m) (x : ℝ) : ℝ :=
  slope n m τ ε k e * x + icept n m τ ε k e

/-- The edges of the bent polygon. -/
def edge (n m : ℕ) (τ ε : ℝ) (k : Fin (n + 1) → ℕ → ℝ) : Edge n m → Plane → ℝ
  | .inl _ => fun p => (n : ℝ) * p.1 - p.2
  | .inr e => fun p => p.2 - line n m τ ε k e p.1

theorem edge_run (a : Fin (n + 1)) (j : Fin (m + 1)) (p : Plane) :
    edge n m τ ε k (.inr (.inr (a, j))) p =
      p.2 - (2 * (a.val : ℝ) * p.1 - (a.val : ℝ) ^ 2 + τ) -
        ε * ((k a j + k a (j + 1) - xm n τ a - xp n τ a) * p.1 - k a j * k a (j + 1) +
          xm n τ a * xp n τ a) := by
  simp only [edge, line, slope, icept]
  ring

theorem edge_bord (a : Fin n) (p : Plane) :
    edge n m τ ε k (.inr (.inl a)) p = p.2 - bord a.val p.1 := by
  simp only [edge, line, slope, icept, bord]
  ring

theorem line_bord (a : Fin n) (x : ℝ) : line n m τ ε k (.inl a) x = bord a.val x := by
  simp only [line, slope, icept, bord]
  ring

theorem line_run (a : Fin (n + 1)) (j : Fin (m + 1)) (x : ℝ) :
    line n m τ ε k (.inr (a, j)) x = 2 * (a.val : ℝ) * x - (a.val : ℝ) ^ 2 + τ +
      ε * ((x - xm n τ a) * (x - xp n τ a) - (x - k a j) * (x - k a (j + 1))) := by
  simp only [line, slope, icept]
  ring

/-- The abscissae of the ends of the lower edges. -/
def left (n m : ℕ) (τ : ℝ) (k : Fin (n + 1) → ℕ → ℝ) : Low n m → ℝ
  | .inl a => a.val + τ
  | .inr (a, j) => k a j

def right (n m : ℕ) (τ : ℝ) (k : Fin (n + 1) → ℕ → ℝ) : Low n m → ℝ
  | .inl a => a.val + 1 - τ
  | .inr (a, j) => k a (j + 1)

/-- The interval of the undivided edge. -/
def Over (n m : ℕ) (τ : ℝ) : Low n m → ℝ → Prop
  | .inl a, x => a.val + τ ≤ x ∧ x ≤ a.val + 1 - τ
  | .inr (a, _), x => xm n τ a ≤ x ∧ x ≤ xp n τ a

def Under (n m : ℕ) (τ : ℝ) (k : Fin (n + 1) → ℕ → ℝ) (e : Low n m) (x : ℝ) : Prop :=
  left n m τ k e ≤ x ∧ x ≤ right n m τ k e

namespace Knots

variable (h : Knots n m τ k)
include h

theorem n3 : (3 : ℝ) ≤ n := by exact_mod_cast h.three

theorem tau : τ < 1 / 8 := by nlinarith [h.n3, h.pos, h.small]

theorem quot : 0 < τ / n ∧ τ / n ≤ τ / 3 ∧ (n : ℝ) * (τ / n) = τ := by
  have hn := h.n3
  have hp := h.pos
  exact ⟨by positivity, div_le_div_of_nonneg_left hp.le (by norm_num) hn,
    mul_div_cancel₀ _ (by positivity)⟩

theorem xm_eq {a : Fin (n + 1)} (ha : 0 < a.val) : xm n τ a = a.val - τ := if_neg ha.ne'
theorem xp_eq {a : Fin (n + 1)} (ha : a.val < n) : xp n τ a = a.val + τ := if_neg ha.ne

theorem xm_ge (a : Fin (n + 1)) : a.val - τ ≤ xm n τ a := by
  unfold xm
  split_ifs with e
  · rw [e]
    have := h.quot
    have := h.pos
    push_cast
    linarith
  · exact le_rfl

theorem xp_le (a : Fin (n + 1)) : xp n τ a ≤ a.val + τ := by
  unfold xp
  split_ifs with e
  · rw [e]
    have := h.quot
    have := h.pos
    linarith
  · exact le_rfl

theorem width (a : Fin (n + 1)) : xp n τ a - xm n τ a ≤ 1 / 4 := by
  linarith [h.xm_ge a, h.xp_le a, h.tau]

theorem mono (a : Fin (n + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m + 1) : k a i ≤ k a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.step a j (by omega)).le

theorem smono (a : Fin (n + 1)) {i j : ℕ} (hij : i < j) (hj : j ≤ m + 1) : k a i < k a j :=
  (h.step a i (by omega)).trans_le (h.mono a hij hj)

theorem ge (a : Fin (n + 1)) {j : ℕ} (hj : j ≤ m + 1) : xm n τ a ≤ k a j :=
  h.first a ▸ h.mono a (Nat.zero_le _) hj

theorem le (a : Fin (n + 1)) {j : ℕ} (hj : j ≤ m + 1) : k a j ≤ xp n τ a :=
  h.last a ▸ h.mono a hj le_rfl

theorem whole {e : Low n m} {x : ℝ} (hx : Under n m τ k e x) : Over n m τ e x := by
  rcases e with a | ⟨a, j⟩
  · exact hx
  · exact ⟨(h.ge a (by omega)).trans hx.1, hx.2.trans (h.le a (by omega))⟩

theorem find (a : Fin (n + 1)) {x : ℝ} (h1 : xm n τ a ≤ x) (h2 : x ≤ xp n τ a) :
    ∃ j : Fin (m + 1), Under n m τ k (.inr (a, j)) x := by
  have key : ∀ i, i ≤ m → x ≤ k a (i + 1) → ∃ j : Fin (m + 1), Under n m τ k (.inr (a, j)) x := by
    intro i
    induction i with
    | zero => exact fun _ hx => ⟨0, by simpa [Under, left, h.first a] using h1, hx⟩
    | succ i ih =>
      intro hi hx
      rcases le_total x (k a (i + 1)) with h' | h'
      · exact ih (by omega) h'
      · exact ⟨⟨i + 1, by omega⟩, h', hx⟩
  exact key m le_rfl (h.last a ▸ h2)

theorem cover {x : ℝ} (h1 : τ / n ≤ x) (h2 : x ≤ n - τ / n) : ∃ e, Under n m τ k e x := by
  have hq := h.quot
  have hf : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hf' : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn : ⌊x⌋₊ < n := by exact_mod_cast (show ((⌊x⌋₊ : ℕ) : ℝ) < n by linarith)
  generalize ⌊x⌋₊ = a at hf hf' hn
  rcases le_total x (a + τ) with h3 | h3
  · obtain ⟨j, hj⟩ := h.find (⟨a, by omega⟩ : Fin (n + 1)) (x := x)
      (by
        unfold xm
        split_ifs
        · exact h1
        · have := h.pos
          dsimp only
          linarith)
      (by rw [h.xp_eq (by exact hn)]; exact h3)
    exact ⟨_, hj⟩
  rcases le_total x (a + 1 - τ) with h4 | h4
  · exact ⟨.inl ⟨a, hn⟩, h3, h4⟩
  · obtain ⟨j, hj⟩ := h.find (⟨a + 1, by omega⟩ : Fin (n + 1)) (x := x)
      (by rw [h.xm_eq (by exact Nat.succ_pos a)]; push_cast; exact h4)
      (by
        unfold xp
        split_ifs
        · exact h2
        · have := h.pos
          push_cast
          linarith)
    exact ⟨_, hj⟩

theorem run_right (h0 : 0 ≤ ε) (h1 : ε < 1) {a : Fin (n + 1)} (j : Fin (m + 1)) {x : ℝ}
    (ha : a.val < n) (hx : a.val + τ ≤ x) :
    line n m τ ε k (.inr (a, j)) x + (x - (a.val + τ)) / 2 ≤ bord a.val x ∧
      (0 < ε → x = a.val + τ → line n m τ ε k (.inr (a, j)) x = bord a.val x →
        x = k a (j + 1)) := by
  have hq := bend_right h0 h1 (h.width a) (h.ge a (j := j) (by omega)) (h.step a j (by omega))
    (h.le a (j := j + 1) (by omega)) (x := x) (by rw [h.xp_eq ha]; exact hx)
  rw [line_run]
  rw [h.xp_eq ha] at hq ⊢
  unfold bord
  refine ⟨by linarith [hq.1], fun he hx' h' => hq.2 he hx' ?_⟩
  linarith

theorem run_left (h0 : 0 ≤ ε) (h1 : ε < 1) {a : Fin (n + 1)} (j : Fin (m + 1)) {x : ℝ}
    (ha : 0 < a.val) (hx : x ≤ a.val - τ) :
    line n m τ ε k (.inr (a, j)) x + (a.val - τ - x) / 2 ≤ bord (a.val - 1) x ∧
      (0 < ε → x = a.val - τ → line n m τ ε k (.inr (a, j)) x = bord (a.val - 1) x →
        x = k a j) := by
  have hq := bend_left h0 h1 (h.width a) (h.ge a (j := j) (by omega)) (h.step a j (by omega))
    (h.le a (j := j + 1) (by omega)) (x := x) (by rw [h.xm_eq ha]; exact hx)
  rw [line_run]
  rw [h.xm_eq ha] at hq ⊢
  unfold bord
  refine ⟨by linarith [hq.1], fun he hx' h' => hq.2 he hx' ?_⟩
  linarith

/-- Bounds for a run edge over its own interval. -/
theorem run_inside (h0 : 0 ≤ ε) (h1 : ε < 1) {a : Fin (n + 1)} {j : Fin (m + 1)} {x : ℝ}
    (hx : Under n m τ k (.inr (a, j)) x) :
    line n m τ ε k (.inr (a, j)) x ≤ 2 * (a.val : ℝ) * x - (a.val : ℝ) ^ 2 + τ ∧
    2 * (a.val : ℝ) * x - (a.val : ℝ) ^ 2 + τ - line n m τ ε k (.inr (a, j)) x ≤
      (xp n τ a - x) / 2 ∧
    2 * (a.val : ℝ) * x - (a.val : ℝ) ^ 2 + τ - line n m τ ε k (.inr (a, j)) x ≤
      (x - xm n τ a) / 2 ∧
    2 * (a.val : ℝ) * x - (a.val : ℝ) ^ 2 + τ - line n m τ ε k (.inr (a, j)) x ≤ ε := by
  have hq := bend_inside h0 h1 (h.width a) (h.ge a (j := j) (by omega))
    (h.le a (j := j + 1) (by omega)) hx.1 hx.2
  have e : 2 * (a.val : ℝ) * x - (a.val : ℝ) ^ 2 + τ - line n m τ ε k (.inr (a, j)) x =
      ε * ((x - xm n τ a) * (xp n τ a - x) - (x - k a j) * (k a (j + 1) - x)) := by
    rw [line_run]
    ring
  exact ⟨sub_nonneg.mp (e ▸ hq.1), e ▸ hq.2.1, e ▸ hq.2.2.1, e ▸ hq.2.2.2⟩

theorem bord_le_run (h0 : 0 ≤ ε) (h1 : ε < 1) {a : Fin (n + 1)} {j : Fin (m + 1)} {x : ℝ}
    (hx : Under n m τ k (.inr (a, j)) x) (ha : a.val < n) :
    bord a.val x + (a.val + τ - x) / 2 ≤ line n m τ ε k (.inr (a, j)) x := by
  have h2 := (h.run_inside h0 h1 hx).2.1
  rw [h.xp_eq ha] at h2
  unfold bord
  linarith

theorem bord_le_run' (h0 : 0 ≤ ε) (h1 : ε < 1) {a : Fin (n + 1)} {j : Fin (m + 1)} {x : ℝ}
    (hx : Under n m τ k (.inr (a, j)) x) (ha : 0 < a.val) :
    bord (a.val - 1) x + (x - (a.val - τ)) / 2 ≤ line n m τ ε k (.inr (a, j)) x := by
  have h2 := (h.run_inside h0 h1 hx).2.2.1
  rw [h.xm_eq ha] at h2
  unfold bord
  linarith

/-- Over the interval of e the line of e is the highest one, and it meets another line only
at an end. -/
theorem dom (h0 : 0 ≤ ε) (h1 : ε < 1) {e : Low n m} {x : ℝ} (hx : Under n m τ k e x)
    (d : Low n m) :
    line n m τ ε k d x ≤ line n m τ ε k e x ∧
      (line n m τ ε k d x = line n m τ ε k e x →
        Over n m τ d x ∧ (0 < ε → Under n m τ k d x)) := by
  have ht := h.tau
  have hp := h.pos
  have strict : ∀ {A : Prop} {u v : ℝ}, u < v → u ≤ v ∧ (u = v → A) :=
    fun h => ⟨h.le, fun e => absurd e h.ne⟩
  have cast : ∀ {i j : ℕ}, i < j → (i : ℝ) + 1 ≤ j := fun h => by exact_mod_cast h
  rcases e with b | ⟨b, i⟩ <;> rcases d with a | ⟨a, j⟩
  · rcases lt_trichotomy a.val b.val with q | q | q
    · refine strict ?_
      rw [line_bord, line_bord]
      exact bord_right (cast q) (by linarith [show (b.val : ℝ) + τ ≤ x from hx.1])
    · obtain rfl := Fin.ext q
      exact ⟨le_rfl, fun _ => ⟨hx, fun _ => hx⟩⟩
    · refine strict ?_
      rw [line_bord, line_bord]
      have hx2 : x ≤ b.val + 1 - τ := hx.2
      exact bord_left (cast q) (by linarith)
  · have hx1 : b.val + τ ≤ x := hx.1
    have hx2 : x ≤ b.val + 1 - τ := hx.2
    have hb := b.isLt
    rw [line_bord]
    rcases lt_trichotomy a.val b.val with q | q | q
    · have c := cast q
      have h2 := (h.run_right h0 h1 (a := a) j (by omega) (x := x) (by linarith)).1
      exact strict (by linarith [bord_right c (x := x) (by linarith)])
    · have q' : (a.val : ℝ) = b.val := by rw [q]
      have h2 := h.run_right h0 h1 (a := a) j (by omega) (x := x) (by linarith)
      rw [← q']
      refine ⟨by linarith [h2.1], fun he => ?_⟩
      have hxa : x = a.val + τ := by linarith [h2.1]
      have hxp : x = xp n τ a := by rw [h.xp_eq (by omega)]; exact hxa
      refine ⟨⟨hxp ▸ (h.ge a le_rfl).trans (h.last a).le, hxp.le⟩, fun hε => ?_⟩
      have h3 := h2.2 hε hxa he
      exact ⟨h3 ▸ (h.step a j (by omega)).le, h3.le⟩
    · have c := cast q
      have h2 := (h.run_left h0 h1 (a := a) j (by omega) (x := x) (by linarith)).1
      rcases (Nat.succ_le_of_lt q).eq_or_lt with r | r
      · have r' : (b.val : ℝ) = a.val - 1 := by rw [← r]; push_cast; ring
        rw [r']
        refine ⟨by linarith, fun he => ?_⟩
        have hxa : x = a.val - τ := by linarith
        have hxm : x = xm n τ a := by rw [h.xm_eq (by omega)]; exact hxa
        refine ⟨⟨hxm.ge, hxm ▸ (h.first a).ge.trans (h.le a (Nat.zero_le _))⟩, fun hε => ?_⟩
        have h3 := (h.run_left h0 h1 (a := a) j (by omega) (x := x) (by linarith)).2 hε hxa
          (by rw [he])
        exact ⟨h3.ge, h3 ▸ (h.step a j (by omega)).le⟩
      · have r' := cast r
        push_cast at r'
        have h9 := bord_left (a := b.val) (b := a.val - 1) (x := x) (by linarith) (by linarith)
        exact strict (by linarith)
  · have hu := h.whole hx
    have hu1 := (h.xm_ge b).trans hu.1
    have hu2 := hu.2.trans (h.xp_le b)
    rw [line_bord]
    rcases lt_or_ge a.val b.val with q | q
    · have h2 := h.bord_le_run' h0 h1 hx (by omega)
      rcases (Nat.succ_le_of_lt q).eq_or_lt with r | r
      · have r' : (a.val : ℝ) = b.val - 1 := by rw [← r]; push_cast; ring
        rw [r']
        refine ⟨by linarith, fun he => ?_⟩
        have hxa : x = b.val - τ := by linarith
        have : Under n m τ k (.inl a) x :=
          ⟨by change (a.val : ℝ) + τ ≤ x; linarith, by change x ≤ (a.val : ℝ) + 1 - τ; linarith⟩
        exact ⟨this, fun _ => this⟩
      · have r' := cast r
        push_cast at r'
        have h9 := bord_right (a := a.val) (b := b.val - 1) (x := x) (by linarith) (by linarith)
        exact strict (by linarith)
    · have h2 := h.bord_le_run h0 h1 hx (by omega)
      rcases q.eq_or_lt with r | r
      · have r' : (b.val : ℝ) = a.val := by rw [r]
        rw [r'] at h2 hu2
        refine ⟨by linarith, fun he => ?_⟩
        have hxa : x = a.val + τ := by linarith
        have : Under n m τ k (.inl a) x :=
          ⟨by change (a.val : ℝ) + τ ≤ x; linarith, by change x ≤ (a.val : ℝ) + 1 - τ; linarith⟩
        exact ⟨this, fun _ => this⟩
      · have r' := cast r
        have h9 := bord_left (a := b.val) (b := a.val) (x := x) (by linarith) (by linarith)
        exact strict (by linarith)
  · have hu := h.whole hx
    have hu1 := (h.xm_ge b).trans hu.1
    have hu2 := hu.2.trans (h.xp_le b)
    have hx1 : k b i ≤ x := hx.1
    have hx2 : x ≤ k b (i + 1) := hx.2
    rcases lt_trichotomy a.val b.val with q | q | q
    · have c := cast q
      have h2 := (h.run_right h0 h1 (a := a) j (by omega) (x := x) (by linarith)).1
      have h3 := h.bord_le_run' h0 h1 hx (by omega)
      refine strict ?_
      rcases (Nat.succ_le_of_lt q).eq_or_lt with r | r
      · have r' : (a.val : ℝ) = b.val - 1 := by rw [← r]; push_cast; ring
        rw [r'] at h2
        linarith
      · have r' := cast r
        push_cast at r'
        linarith [bord_right (a := a.val) (b := b.val - 1) (x := x) (by linarith) (by linarith)]
    · obtain rfl := Fin.ext q
      have e : line n m τ ε k (.inr (a, i)) x - line n m τ ε k (.inr (a, j)) x =
          ε * ((x - k a j) * (x - k a (j + 1)) + (x - k a i) * (k a (i + 1) - x)) := by
        rw [line_run, line_run]
        ring
      have h3 : 0 ≤ (x - k a i) * (k a (i + 1) - x) :=
        mul_nonneg (by linarith) (by linarith)
      have h4 := h.step a j (by omega)
      rcases lt_trichotomy j.val i.val with r | r | r
      · have h5 := h.mono a (i := j + 1) (j := i) r (by omega)
        have h6 : 0 ≤ (x - k a j) * (x - k a (j + 1)) := mul_nonneg (by linarith) (by linarith)
        refine ⟨sub_nonneg.mp (e ▸ mul_nonneg h0 (by linarith)), fun he => ⟨hu, fun hε => ?_⟩⟩
        rw [he, sub_self] at e
        rcases mul_eq_zero.mp e.symm with h7 | h7
        · exact absurd h7 hε.ne'
        rcases mul_eq_zero.mp (show (x - k a j) * (x - k a (j + 1)) = 0 by linarith) with h8 | h8
        · linarith
        · exact ⟨by change k a j ≤ x; linarith, by change x ≤ k a (j + 1); linarith⟩
      · obtain rfl := Fin.ext r
        exact ⟨le_rfl, fun _ => ⟨hu, fun _ => hx⟩⟩
      · have h5 := h.mono a (i := i + 1) (j := j) r (by omega)
        have h6 : 0 ≤ (x - k a j) * (x - k a (j + 1)) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        refine ⟨sub_nonneg.mp (e ▸ mul_nonneg h0 (by linarith)), fun he => ⟨hu, fun hε => ?_⟩⟩
        rw [he, sub_self] at e
        rcases mul_eq_zero.mp e.symm with h7 | h7
        · exact absurd h7 hε.ne'
        rcases mul_eq_zero.mp (show (x - k a j) * (x - k a (j + 1)) = 0 by linarith) with h8 | h8
        · exact ⟨by change k a j ≤ x; linarith, by change x ≤ k a (j + 1); linarith⟩
        · linarith
    · have c := cast q
      have h2 := (h.run_left h0 h1 (a := a) j (by omega) (x := x) (by linarith)).1
      have h3 := h.bord_le_run h0 h1 hx (by omega)
      refine strict ?_
      rcases (Nat.succ_le_of_lt q).eq_or_lt with r | r
      · have r' : (b.val : ℝ) = a.val - 1 := by rw [← r]; push_cast; ring
        rw [← r'] at h2
        linarith
      · have r' := cast r
        push_cast at r'
        linarith [bord_left (a := b.val) (b := a.val - 1) (x := x) (by linarith) (by linarith)]

end Knots

end Lines

end

end Helper6.Bent
namespace Helper6.Bent

open Helper6.Polygon

noncomputable section

variable {n m : ℕ} {τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}

/-- Consecutive edges in the counterclockwise order. -/
def Next : Edge n m → Edge n m → Prop
  | .inl _, .inr (.inr (a, j)) => a.val = 0 ∧ j.val = 0
  | .inr (.inr (a, j)), .inl _ => a.val = n ∧ j.val = m
  | .inr (.inr (a, j)), .inr (.inr (b, i)) => a = b ∧ j.val + 1 = i.val
  | .inr (.inr (a, j)), .inr (.inl b) => a.val = b.val ∧ j.val = m
  | .inr (.inl a), .inr (.inr (b, j)) => a.val + 1 = b.val ∧ j.val = 0
  | _, _ => False

def Adjacent (c d : Edge n m) : Prop := Next c d ∨ Next d c

namespace Knots

variable (h : Knots n m τ k)
include h

theorem first_run (a : Fin (n + 1)) (x : ℝ) :
    line n m τ ε k (.inr (a, ⟨0, Nat.succ_pos m⟩)) x =
      2 * (a.val : ℝ) * x - (a.val : ℝ) ^ 2 + τ +
        ε * ((xm n τ a - x) * (xp n τ a - k a (0 + 1))) := by
  rw [line_run]
  dsimp only
  rw [h.first a]
  ring

theorem last_run (a : Fin (n + 1)) (x : ℝ) :
    line n m τ ε k (.inr (a, ⟨m, Nat.lt_succ_self m⟩)) x =
      2 * (a.val : ℝ) * x - (a.val : ℝ) ^ 2 + τ +
        ε * ((x - xp n τ a) * (k a m - xm n τ a)) := by
  rw [line_run]
  dsimp only
  rw [h.last a]
  ring

theorem xm_zero {a : Fin (n + 1)} (ha : a.val = 0) : xm n τ a = τ / n := if_pos ha
theorem xp_last {a : Fin (n + 1)} (ha : a.val = n) : xp n τ a = n - τ / n := if_pos ha

theorem range (h0 : 0 ≤ ε) {p : Plane} (hp : p ∈ region (edge n m τ ε k)) :
    τ / n ≤ p.1 ∧ p.1 ≤ n - τ / n := by
  have hn := h.n3
  have hq := h.quot
  have ht : 0 ≤ (n : ℝ) * p.1 - p.2 := hp (.inl ())
  constructor
  · by_contra! q
    have h1 : 0 ≤ p.2 - line n m τ ε k (.inr (⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos m⟩)) p.1 :=
      hp (.inr _)
    rw [h.first_run, h.xm_zero (by rfl)] at h1
    have h2 := h.le (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) (j := 0 + 1) (by omega)
    have h3 := mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr q.le) (sub_nonneg.mpr h2))
    have h4 := mul_lt_mul_of_pos_left q (show (0 : ℝ) < n by linarith)
    push_cast at h1
    linarith
  · by_contra! q
    have h1 : 0 ≤ p.2 -
        line n m τ ε k (.inr (⟨n, Nat.lt_succ_self n⟩, ⟨m, Nat.lt_succ_self m⟩)) p.1 := hp (.inr _)
    rw [h.last_run, h.xp_last (by rfl)] at h1
    have h2 := h.ge (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) (j := m) (by omega)
    have h3 := mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr q.le) (sub_nonneg.mpr h2))
    have h4 := mul_lt_mul_of_pos_left q (show (0 : ℝ) < n by linarith)
    dsimp only at h1
    nlinarith

theorem line_zero (a : Fin (n + 1)) (j : Fin (m + 1)) (x : ℝ) :
    line n m τ 0 k (.inr (a, j)) x = 2 * (a.val : ℝ) * x - (a.val : ℝ) ^ 2 + τ := by
  rw [line_run]
  ring

/-- The bent edge is slightly lower than the old one, much less than the distance to the top. -/
theorem gap (h0 : 0 ≤ ε) (h1 : ε < 1) {e : Low n m} {x : ℝ} (hx : Under n m τ k e x) :
    line n m τ ε k e x ≤ line n m τ 0 k e x ∧
    line n m τ 0 k e x - line n m τ ε k e x ≤ (n * x - line n m τ 0 k e x) / 2 ∧
    line n m τ 0 k e x - line n m τ ε k e x ≤ ε ∧
    (line n m τ 0 k e x = n * x → x = τ / n ∨ x = n - τ / n) := by
  have hn := h.n3
  have hq := h.quot
  have ht := h.tau
  have hp := h.pos
  rcases e with a | ⟨a, j⟩
  · have hx1 : a.val + τ ≤ x := hx.1
    have hx2 : x ≤ a.val + 1 - τ := hx.2
    have ha : (a.val : ℝ) + 1 ≤ n := by exact_mod_cast a.isLt
    have hap : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    have key : bord a.val x < n * x := by
      have e : (n : ℝ) * x - bord a.val x = (a.val + 1 - x) * (a.val * (n - a.val)) +
          (x - a.val) * ((a.val + 1) * (n - a.val - 1)) := by
        unfold bord
        ring
      have h3 : 0 ≤ (x - a.val) * ((a.val + 1) * ((n : ℝ) - a.val - 1)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      rcases Nat.eq_zero_or_pos a.val with r | r
      · rw [r] at e hx1 ⊢
        push_cast at e hx1 ⊢
        have : 0 < x * (n - 1) := mul_pos (by linarith) (by linarith)
        nlinarith
      · have h4 : (0 : ℝ) < a.val := by exact_mod_cast r
        have h5 : 0 < (a.val + 1 - x) * (a.val * ((n : ℝ) - a.val)) :=
          mul_pos (by linarith) (mul_pos h4 (by linarith))
        linarith
    rw [line_bord, line_bord]
    exact ⟨le_rfl, by linarith, by linarith, fun e => absurd e key.ne⟩
  · have hi := h.run_inside h0 h1 hx
    have hu := h.whole hx
    have hu1 : xm n τ a ≤ x := hu.1
    have hu2 : x ≤ xp n τ a := hu.2
    have hw := h.width a
    rw [h.line_zero]
    refine ⟨hi.1, ?_, hi.2.2.2, ?_⟩ <;> rcases Nat.eq_zero_or_pos a.val with r | r
    · have h2 := hi.2.2.1
      rw [h.xm_zero r] at h2 hu1
      rw [r] at h2 ⊢
      push_cast at h2 ⊢
      have := mul_nonneg (show (0 : ℝ) ≤ n - 1 by linarith) (sub_nonneg.mpr hu1)
      linarith
    · rcases (Nat.le_of_lt_succ a.isLt).eq_or_lt with r' | r'
      · have h2 := hi.2.1
        rw [h.xp_last r'] at h2 hu2
        rw [r'] at h2 ⊢
        have := mul_nonneg (show (0 : ℝ) ≤ n - 1 by linarith) (sub_nonneg.mpr hu2)
        nlinarith
      · have h2 := hi.2.2.1
        have h3 := h.xm_ge a
        have h4 := h.xp_le a
        have h5 : (1 : ℝ) ≤ a.val := by exact_mod_cast r
        have h6 : (a.val : ℝ) + 1 ≤ n := by exact_mod_cast r'
        have h7 := mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h6)
        have h8 : -((n : ℝ) * τ) ≤ (n - 2 * a.val) * (x - a.val) := by
          have := mul_nonneg (show (0 : ℝ) ≤ a.val by linarith) (show 0 ≤ τ + (a.val - x) by linarith)
          have := mul_nonneg (show (0 : ℝ) ≤ n - a.val by linarith)
            (show 0 ≤ τ + (x - a.val) by linarith)
          nlinarith
        have h9 := h.small
        nlinarith
    · intro he
      rw [r] at he
      push_cast at he
      left
      have : (n : ℝ) * (x - τ / n) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h' <;> linarith
    · intro he
      rcases (Nat.le_of_lt_succ a.isLt).eq_or_lt with r' | r'
      · right
        rw [r'] at he
        have : (n : ℝ) * (n - τ / n - x) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h' | h' <;> linarith
      · exfalso
        have h3 := h.xm_ge a
        have h4 := h.xp_le a
        have h5 : (1 : ℝ) ≤ a.val := by exact_mod_cast r
        have h6 : (a.val : ℝ) + 1 ≤ n := by exact_mod_cast r'
        have h7 := mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h6)
        have h8 : -((n : ℝ) * τ) ≤ (n - 2 * a.val) * (x - a.val) := by
          have := mul_nonneg (show (0 : ℝ) ≤ a.val by linarith) (show 0 ≤ τ + (a.val - x) by linarith)
          have := mul_nonneg (show (0 : ℝ) ≤ n - a.val by linarith)
            (show 0 ≤ τ + (x - a.val) by linarith)
          nlinarith
        have h9 := h.small
        nlinarith

theorem left_lt (e : Low n m) : left n m τ k e < right n m τ k e := by
  have ht := h.tau
  rcases e with a | ⟨a, j⟩
  · change (a.val : ℝ) + τ < a.val + 1 - τ
    linarith
  · exact h.step a j (by omega)

theorem bounds (e : Low n m) : τ / n ≤ left n m τ k e ∧ right n m τ k e ≤ n - τ / n := by
  have hq := h.quot
  have ht := h.tau
  have hp := h.pos
  rcases e with a | ⟨a, j⟩
  · have ha : (a.val : ℝ) + 1 ≤ n := by exact_mod_cast a.isLt
    have hap : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    change τ / n ≤ a.val + τ ∧ (a.val : ℝ) + 1 - τ ≤ n - τ / n
    exact ⟨by linarith, by linarith⟩
  · constructor
    · refine le_trans ?_ (h.ge a (j := j) (by omega))
      rcases Nat.eq_zero_or_pos a.val with r | r
      · rw [h.xm_zero r]
      · have : (1 : ℝ) ≤ a.val := by exact_mod_cast r
        rw [h.xm_eq r]
        linarith
    · refine (h.le a (j := j + 1) (by omega)).trans ?_
      rcases (Nat.le_of_lt_succ a.isLt).eq_or_lt with r | r
      · rw [h.xp_last r]
      · have : (a.val : ℝ) + 1 ≤ n := by exact_mod_cast r
        rw [h.xp_eq r]
        linarith

theorem sep {e d : Low n m} (hne : e ≠ d) :
    right n m τ k e ≤ left n m τ k d ∨ right n m τ k d ≤ left n m τ k e := by
  have ht := h.tau
  have hp := h.pos
  have cast : ∀ {i j : ℕ}, i < j → (i : ℝ) + 1 ≤ j := fun h => by exact_mod_cast h
  have cast' : ∀ {i j : ℕ}, i ≤ j → (i : ℝ) ≤ j := fun h => by exact_mod_cast h
  have mixed : ∀ (a : Fin n) (b : Fin (n + 1)) (j : Fin (m + 1)),
      (a.val : ℝ) + 1 - τ ≤ k b j ∨ k b (j + 1) ≤ a.val + τ := by
    intro a b j
    rcases lt_or_ge a.val b.val with r | r
    · left
      linarith [cast r, h.xm_ge b, h.ge b (j := j) (by omega)]
    · right
      linarith [cast' r, h.xp_le b, h.le b (j := j + 1) (by omega)]
  rcases e with a | ⟨a, j⟩ <;> rcases d with b | ⟨b, i⟩
  · change (a.val : ℝ) + 1 - τ ≤ b.val + τ ∨ (b.val : ℝ) + 1 - τ ≤ a.val + τ
    rcases lt_trichotomy a.val b.val with r | r | r
    · left
      linarith [cast r]
    · exact absurd (congrArg Sum.inl (Fin.ext r)) hne
    · right
      linarith [cast r]
  · exact mixed a b i
  · exact (mixed b a j).symm
  · change k a (j + 1) ≤ k b i ∨ k b (i + 1) ≤ k a j
    rcases lt_trichotomy a.val b.val with r | r | r
    · left
      linarith [cast r, h.xm_ge b, h.ge b (j := i) (by omega), h.xp_le a,
        h.le a (j := j + 1) (by omega)]
    · obtain rfl := Fin.ext r
      rcases lt_trichotomy j.val i.val with q | q | q
      · exact Or.inl (h.mono a q (by omega))
      · obtain rfl := Fin.ext q
        exact absurd rfl hne
      · exact Or.inr (h.mono a q (by omega))
    · right
      linarith [cast r, h.xm_ge a, h.ge a (j := j) (by omega), h.xp_le b,
        h.le b (j := i + 1) (by omega)]

theorem next_of_touch {e d : Low n m} (he : right n m τ k e = left n m τ k d) :
    Next (.inr e : Edge n m) (.inr d) := by
  have ht := h.tau
  have hp := h.pos
  have cast : ∀ {i j : ℕ}, i < j → (i : ℝ) + 1 ≤ j := fun h => by exact_mod_cast h
  have cast' : ∀ {i j : ℕ}, i ≤ j → (i : ℝ) ≤ j := fun h => by exact_mod_cast h
  rcases e with a | ⟨a, j⟩ <;> rcases d with b | ⟨b, i⟩
  · change (a.val : ℝ) + 1 - τ = b.val + τ at he
    rcases lt_or_ge a.val b.val with r | r
    · linarith [cast r]
    · linarith [cast' r]
  · change (a.val : ℝ) + 1 - τ = k b i at he
    have h1 := h.ge b (j := i) (by omega)
    have h2 := h.smono b (i := i) (j := m + 1) (by omega) le_rfl
    rw [h.last] at h2
    have h3 := h.xm_ge b
    have h4 := h.xp_le b
    have r : a.val + 1 = b.val := by
      rcases lt_trichotomy (a.val + 1) b.val with r | r | r
      · have := cast r
        push_cast at this
        linarith
      · exact r
      · have := cast' (Nat.le_of_lt_succ r)
        linarith
    refine ⟨r, ?_⟩
    by_contra hi
    have h5 := h.smono b (i := 0) (j := i) (by omega) (by omega)
    rw [h.first, h.xm_eq (by omega), ← r] at h5
    push_cast at h5
    linarith
  · change k a (j + 1) = b.val + τ at he
    have h1 := h.le a (j := j + 1) (by omega)
    have h2 := h.smono a (i := 0) (j := j + 1) (by omega) (by omega)
    rw [h.first] at h2
    have h3 := h.xm_ge a
    have h4 := h.xp_le a
    have r : a.val = b.val := by
      rcases lt_trichotomy a.val b.val with r | r | r
      · linarith [cast r]
      · exact r
      · linarith [cast r]
    refine ⟨r, ?_⟩
    by_contra hi
    have h5 := h.smono a (i := j + 1) (j := m + 1) (by omega) le_rfl
    rw [h.last, h.xp_eq (by omega), r] at h5
    linarith
  · change k a (j + 1) = k b i at he
    have r : a = b := by
      apply Fin.ext
      rcases lt_trichotomy a.val b.val with r | r | r
      · linarith [cast r, h.xm_ge b, h.ge b (j := i) (by omega), h.xp_le a,
          h.le a (j := j + 1) (by omega)]
      · exact r
      · linarith [cast r, h.xm_ge a, h.ge a (j := j + 1) (by omega), h.xp_le b,
          h.le b (j := i) (by omega)]
    subst r
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy (j.val + 1) i.val with q | q | q
    · exact absurd he (h.smono a q (by omega)).ne
    · exact q
    · exact absurd he (h.smono a q (by omega)).ne'

theorem next_first {e : Low n m} (he : left n m τ k e = τ / n) (u : Unit) :
    Next (.inl u : Edge n m) (.inr e) := by
  have hq := h.quot
  have ht := h.tau
  have hp := h.pos
  rcases e with a | ⟨a, j⟩
  · change (a.val : ℝ) + τ = τ / n at he
    linarith [(Nat.cast_nonneg a.val : (0 : ℝ) ≤ a.val)]
  · change k a j = τ / n at he
    have r : a.val = 0 := by
      by_contra r
      have : (1 : ℝ) ≤ a.val := by exact_mod_cast Nat.pos_of_ne_zero r
      linarith [h.xm_ge a, h.ge a (j := j) (by omega)]
    refine ⟨r, ?_⟩
    by_contra q
    have h5 := h.smono a (i := 0) (j := j) (by omega) (by omega)
    rw [h.first, h.xm_zero r] at h5
    linarith

theorem next_last {e : Low n m} (he : right n m τ k e = n - τ / n) (u : Unit) :
    Next (.inr e : Edge n m) (.inl u) := by
  have hq := h.quot
  have ht := h.tau
  have hp := h.pos
  rcases e with a | ⟨a, j⟩
  · change (a.val : ℝ) + 1 - τ = n - τ / n at he
    have ha : (a.val : ℝ) + 1 ≤ n := by exact_mod_cast a.isLt
    linarith
  · change k a (j + 1) = n - τ / n at he
    have r : a.val = n := by
      by_contra r
      have : (a.val : ℝ) + 1 ≤ n := by exact_mod_cast (show a.val < n by omega)
      linarith [h.xp_le a, h.le a (j := j + 1) (by omega)]
    refine ⟨r, ?_⟩
    by_contra q
    have h5 := h.smono a (i := j + 1) (j := m + 1) (by omega) le_rfl
    rw [h.last, h.xp_last r] at h5
    linarith

/-- An active lower edge is met over its own interval. -/
theorem active (h0 : 0 < ε) (h1 : ε < 1) {p : Plane} (hp : p ∈ region (edge n m τ ε k))
    {e : Low n m} (he : edge n m τ ε k (.inr e) p = 0) :
    p.2 = line n m τ ε k e p.1 ∧ Under n m τ k e p.1 := by
  have h2 : p.2 = line n m τ ε k e p.1 := sub_eq_zero.mp he
  obtain ⟨r1, r2⟩ := h.range h0.le hp
  obtain ⟨d, hd⟩ := h.cover r1 r2
  have h3 := h.dom h0.le h1 hd e
  have h4 : 0 ≤ p.2 - line n m τ ε k d p.1 := hp (.inr d)
  exact ⟨h2, (h3.2 (le_antisymm h3.1 (by linarith))).2 h0⟩

theorem touch {e d : Low n m} (hne : e ≠ d) {x : ℝ} (he : Under n m τ k e x)
    (hd : Under n m τ k d x) :
    (x = right n m τ k e ∧ x = left n m τ k d) ∨ (x = right n m τ k d ∧ x = left n m τ k e) := by
  obtain ⟨e1, e2⟩ := he
  obtain ⟨d1, d2⟩ := hd
  rcases h.sep hne with q | q
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem top_end (h0 : 0 < ε) (h1 : ε < 1) {p : Plane} (hp : p ∈ region (edge n m τ ε k))
    {u : Unit} (hu : edge n m τ ε k (.inl u) p = 0) {e : Low n m}
    (he : edge n m τ ε k (.inr e) p = 0) :
    left n m τ k e = τ / n ∧ p.1 = τ / n ∨ right n m τ k e = n - τ / n ∧ p.1 = n - τ / n := by
  obtain ⟨h2, h3⟩ := h.active h0 h1 hp he
  have h4 : (n : ℝ) * p.1 - p.2 = 0 := hu
  have h5 := h.gap h0.le h1 h3
  have h6 := h.bounds e
  obtain ⟨h7, h8⟩ := h3
  rcases h5.2.2.2 (by linarith) with q | q
  · exact Or.inl ⟨by linarith, q⟩
  · exact Or.inr ⟨by linarith, q⟩

/-- Two edges meet in the bent polygon only if they are consecutive. -/
theorem contact (h0 : 0 < ε) (h1 : ε < 1) {p : Plane} (hp : p ∈ region (edge n m τ ε k))
    {c d : Edge n m} (hc : edge n m τ ε k c p = 0) (hd : edge n m τ ε k d p = 0)
    (hne : c ≠ d) : Adjacent c d := by
  rcases c with u | e <;> rcases d with w | d
  · exact absurd rfl hne
  · rcases h.top_end h0 h1 hp hc hd with q | q
    · exact Or.inl (h.next_first q.1 u)
    · exact Or.inr (h.next_last q.1 u)
  · rcases h.top_end h0 h1 hp hd hc with q | q
    · exact Or.inr (h.next_first q.1 w)
    · exact Or.inl (h.next_last q.1 w)
  · rcases h.touch (fun q => hne (congrArg Sum.inr q)) (h.active h0 h1 hp hc).2
      (h.active h0 h1 hp hd).2 with q | q
    · exact Or.inl (h.next_of_touch (q.1.symm.trans q.2))
    · exact Or.inr (h.next_of_touch (q.1.symm.trans q.2))

theorem laws (h0 : 0 < ε) (h1 : ε < 1) {S : Type} (t : Edge n m → S → S)
    (hi : ∀ c, Function.Involutive (t c))
    (hc : ∀ c d, Next c d → Function.Commute (t c) (t d)) : Laws (edge n m τ ε k) t := by
  refine ⟨hi, fun p hp c d h2 h3 => ?_⟩
  by_cases e : c = d
  · subst e
    exact fun _ => rfl
  rcases h.contact h0 h1 hp h2 h3 e with q | q
  · exact hc c d q
  · exact (hc d c q).symm

/-- At most two edges are active at a point. -/
theorem no_three (h0 : 0 < ε) (h1 : ε < 1) {p : Plane} (hp : p ∈ region (edge n m τ ε k))
    {e d : Low n m} (hne : e ≠ d) (he : edge n m τ ε k (.inr e) p = 0)
    (hd : edge n m τ ε k (.inr d) p = 0) :
    (∀ u, edge n m τ ε k (.inl u) p ≠ 0) ∧
      ∀ f, edge n m τ ε k (.inr f) p = 0 → f = e ∨ f = d := by
  have ae := (h.active h0 h1 hp he).2
  have ad := (h.active h0 h1 hp hd).2
  have le := h.left_lt e
  have ld := h.left_lt d
  have he' := h.touch hne ae ad
  constructor
  · intro u hu
    have be := h.bounds e
    have bd := h.bounds d
    have te := h.top_end h0 h1 hp hu he
    have td := h.top_end h0 h1 hp hu hd
    rcases he' with ⟨q, q'⟩ | ⟨q, q'⟩ <;> rcases te with ⟨r, r'⟩ | ⟨r, r'⟩ <;>
      rcases td with ⟨s, s'⟩ | ⟨s, s'⟩ <;> linarith
  · intro f hf
    by_contra! hn
    have af := (h.active h0 h1 hp hf).2
    have lf := h.left_lt f
    have fe := h.touch hn.1 af ae
    have fd := h.touch hn.2 af ad
    rcases he' with ⟨q, q'⟩ | ⟨q, q'⟩ <;> rcases fe with ⟨r, r'⟩ | ⟨r, r'⟩ <;>
      rcases fd with ⟨s, s'⟩ | ⟨s, s'⟩ <;> linarith

theorem slope_ne (h0 : 0 < ε) (h1 : ε < 1) {e d : Low n m} (hne : e ≠ d) {x : ℝ}
    (hx : line n m τ ε k e x = line n m τ ε k d x) :
    slope n m τ ε k e ≠ slope n m τ ε k d := by
  intro hs
  have hi : icept n m τ ε k e = icept n m τ ε k d := by
    unfold line at hx
    rw [hs] at hx
    linarith
  let z := (left n m τ k e + right n m τ k e) / 2
  have l := h.left_lt e
  have hz : Under n m τ k e z := ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
  have h2 := ((h.dom h0.le h1 hz d).2 (by unfold line; rw [hs, hi])).2 h0
  rcases h.touch hne hz h2 with q | q
  · have := q.1
    dsimp only [z] at this
    linarith
  · have := q.2
    dsimp only [z] at this
    linarith

theorem slope_top (h0 : 0 < ε) (h1 : ε < 1) {e : Low n m} {x : ℝ}
    (hx : line n m τ ε k e x = n * x) : slope n m τ ε k e ≠ n := by
  intro hs
  have hi : icept n m τ ε k e = 0 := by
    unfold line at hx
    rw [hs] at hx
    linarith
  let z := (left n m τ k e + right n m τ k e) / 2
  have l := h.left_lt e
  have hz : Under n m τ k e z := ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
  have h2 := h.gap h0.le h1 hz
  have h3 : line n m τ ε k e z = n * z := by
    unfold line
    rw [hs, hi, add_zero]
  have b := h.bounds e
  rcases h2.2.2.2 (by linarith) with q | q <;> dsimp only [z] at q <;> linarith

theorem smooth (c : Edge n m) : ContDiff ℝ ∞ (edge n m τ ε k c) := by
  rcases c with u | e <;> simp only [edge, line] <;> fun_prop

theorem compact (h0 : 0 ≤ ε) : IsCompact (region (edge n m τ ε k)) := by
  have hc : IsClosed (region (edge n m τ ε k)) := by
    simp only [region, Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_le continuous_const (h.smooth c).continuous
  refine Metric.isCompact_of_isClosed_isBounded hc
    (((Metric.isBounded_Icc (0 : ℝ) n).prod
      (Metric.isBounded_Icc (0 : ℝ) (n * n))).subset ?_)
  intro p hp
  have hn := h.n3
  have hq := h.quot
  obtain ⟨r1, r2⟩ := h.range h0 hp
  have h2 : 0 ≤ (n : ℝ) * p.1 - p.2 := hp (.inl ())
  have h3 := hp (.inr (.inl ⟨0, by have := h.three; omega⟩))
  rw [edge_bord] at h3
  unfold bord at h3
  push_cast at h3
  have h4 := mul_le_mul_of_nonneg_left (show p.1 ≤ n by linarith) (show (0 : ℝ) ≤ n by linarith)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

omit h in
theorem deriv_top (u : Unit) (p v : Plane) :
    fderiv ℝ (edge n m τ ε k (.inl u)) p v = n * v.1 - v.2 := by
  have e : HasFDerivAt (edge n m τ ε k (.inl u))
      ((n : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst.const_mul (n : ℝ)).sub hasFDerivAt_snd
  rw [e.fderiv]
  simp

omit h in
theorem deriv_low (e : Low n m) (p v : Plane) :
    fderiv ℝ (edge n m τ ε k (.inr e)) p v = v.2 - slope n m τ ε k e * v.1 := by
  have e : HasFDerivAt (edge n m τ ε k (.inr e))
      (ContinuousLinearMap.snd ℝ ℝ ℝ - slope n m τ ε k e • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_snd.sub ((hasFDerivAt_fst.const_mul (slope n m τ ε k e)).add_const _)
  rw [e.fderiv]
  simp

theorem regular (h0 : 0 < ε) (h1 : ε < 1) : Regular (edge n m τ ε k) := by
  refine ⟨h.smooth, h.compact h0.le, ?_⟩
  intro p hp b
  by_cases q : ∃ e, edge n m τ ε k (.inr e) p = 0
  · obtain ⟨e, he⟩ := q
    have le := (h.active h0 h1 hp he).1
    by_cases q : ∃ d, e ≠ d ∧ edge n m τ ε k (.inr d) p = 0
    · obtain ⟨d, hne, hd⟩ := q
      have ld := (h.active h0 h1 hp hd).1
      obtain ⟨n1, n2⟩ := h.no_three h0 h1 hp hne he hd
      have hs := sub_ne_zero.mpr (h.slope_ne h0 h1 hne (le.symm.trans ld))
      let w := (b (.inr d) - b (.inr e)) / (slope n m τ ε k e - slope n m τ ε k d)
      have hw : (slope n m τ ε k e - slope n m τ ε k d) * w = b (.inr d) - b (.inr e) :=
        mul_div_cancel₀ _ hs
      refine ⟨(w, b (.inr e) + slope n m τ ε k e * w), ?_⟩
      rintro (u | f) hf
      · exact absurd hf (n1 u)
      · rw [deriv_low]
        dsimp only
        rcases n2 f hf with rfl | rfl <;> linarith
    · have uniq : ∀ f, edge n m τ ε k (.inr f) p = 0 → e = f :=
        fun f hf => Classical.byContradiction fun hne => q ⟨f, hne, hf⟩
      by_cases ht : edge n m τ ε k (.inl ()) p = 0
      · have ht' : (n : ℝ) * p.1 - p.2 = 0 := ht
        have hs := sub_ne_zero.mpr (h.slope_top h0 h1 (e := e) (x := p.1) (by linarith))
        let w := (-b (.inl ()) - b (.inr e)) / (slope n m τ ε k e - n)
        have hw : (slope n m τ ε k e - n) * w = -b (.inl ()) - b (.inr e) :=
          mul_div_cancel₀ _ hs
        refine ⟨(w, b (.inr e) + slope n m τ ε k e * w), ?_⟩
        rintro (u | f) hf
        · rw [deriv_top]
          dsimp only
          linarith
        · rw [← uniq f hf, deriv_low]
          dsimp only
          ring
      · refine ⟨(0, b (.inr e)), ?_⟩
        rintro (u | f) hf
        · exact absurd hf ht
        · rw [← uniq f hf, deriv_low]
          simp
  · refine ⟨(0, -b (.inl ())), ?_⟩
    rintro (u | f) hf
    · rw [deriv_top]
      simp
    · exact absurd ⟨f, hf⟩ q

end Knots

end

end Helper6.Bent
namespace Helper6.Bent

open Helper6.Polygon

noncomputable section

variable {n m : ℕ} {τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}

instance : Nonempty (Low n m) := ⟨.inr (0, 0)⟩

/-- The lower boundary as a graph. -/
def low (n m : ℕ) (τ ε : ℝ) (k : Fin (n + 1) → ℕ → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun e : Low n m => line n m τ ε k e x

theorem line_le_low (e : Low n m) (x : ℝ) : line n m τ ε k e x ≤ low n m τ ε k x :=
  Finset.le_sup' (fun e : Low n m => line n m τ ε k e x) (Finset.mem_univ e)

theorem low_continuous : Continuous (low n m τ ε k) := by
  unfold low
  refine Continuous.finset_sup'_apply _ fun e _ => ?_
  unfold line
  fun_prop

/-- Push the points near the lower boundary down to the bent boundary. -/
def push (n m : ℕ) (τ ε : ℝ) (k : Fin (n + 1) → ℕ → ℝ) (p : Plane) : Plane :=
  (p.1, p.2 - max 0 (low n m τ 0 k p.1 - low n m τ ε k p.1 - (p.2 - low n m τ 0 k p.1) / 2))

def pull (n m : ℕ) (τ ε : ℝ) (k : Fin (n + 1) → ℕ → ℝ) (p : Plane) : Plane :=
  (p.1, low n m τ 0 k p.1 +
    max (p.2 - low n m τ 0 k p.1) (2 / 3 * (p.2 - low n m τ ε k p.1)))

theorem push_continuous : Continuous (push n m τ ε k) := by
  have h1 := low_continuous (n := n) (m := m) (τ := τ) (ε := ε) (k := k)
  have h2 := low_continuous (n := n) (m := m) (τ := τ) (ε := 0) (k := k)
  unfold push
  fun_prop

theorem pull_continuous : Continuous (pull n m τ ε k) := by
  have h1 := low_continuous (n := n) (m := m) (τ := τ) (ε := ε) (k := k)
  have h2 := low_continuous (n := n) (m := m) (τ := τ) (ε := 0) (k := k)
  unfold pull
  fun_prop

namespace Knots

variable (h : Knots n m τ k)
include h

theorem low_eq (h0 : 0 ≤ ε) (h1 : ε < 1) {e : Low n m} {x : ℝ} (hx : Under n m τ k e x) :
    low n m τ ε k x = line n m τ ε k e x :=
  le_antisymm (Finset.sup'_le _ _ fun d _ => (h.dom h0 h1 hx d).1) (line_le_low e x)

theorem mem_iff (h0 : 0 ≤ ε) {p : Plane} : p ∈ region (edge n m τ ε k) ↔
    (τ / n ≤ p.1 ∧ p.1 ≤ n - τ / n) ∧ low n m τ ε k p.1 ≤ p.2 ∧ p.2 ≤ n * p.1 := by
  constructor
  · intro hp
    have h2 : 0 ≤ (n : ℝ) * p.1 - p.2 := hp (.inl ())
    exact ⟨h.range h0 hp, Finset.sup'_le _ _ fun e _ => sub_nonneg.mp (hp (.inr e)),
      sub_nonneg.mp h2⟩
  · rintro ⟨-, h2, h3⟩ (u | e)
    · exact sub_nonneg.mpr h3
    · exact sub_nonneg.mpr ((line_le_low e p.1).trans h2)

theorem drop (h0 : 0 ≤ ε) (h1 : ε < 1) {x : ℝ} (hx : τ / n ≤ x ∧ x ≤ n - τ / n) :
    0 ≤ low n m τ 0 k x - low n m τ ε k x ∧
    low n m τ 0 k x - low n m τ ε k x ≤ (n * x - low n m τ 0 k x) / 2 ∧
    low n m τ 0 k x - low n m τ ε k x ≤ ε := by
  obtain ⟨e, he⟩ := h.cover hx.1 hx.2
  rw [h.low_eq h0 h1 he, h.low_eq le_rfl one_pos he]
  have h2 := h.gap h0 h1 he
  exact ⟨sub_nonneg.mpr h2.1, h2.2.1, h2.2.2.1⟩

theorem on_iff (h0 : 0 < ε) (h1 : ε < 1) {p : Plane} (hp : p ∈ region (edge n m τ ε k))
    (e : Low n m) : edge n m τ ε k (.inr e) p = 0 ↔
      p.2 = low n m τ ε k p.1 ∧ Under n m τ k e p.1 := by
  constructor
  · intro he
    obtain ⟨h2, h3⟩ := h.active h0 h1 hp he
    exact ⟨h2.trans (h.low_eq h0.le h1 h3).symm, h3⟩
  · rintro ⟨h2, h3⟩
    exact sub_eq_zero.mpr (h2.trans (h.low_eq h0.le h1 h3))

theorem on_iff_old {p : Plane} (hp : p ∈ region (edge n m τ 0 k)) (e : Low n m) :
    edge n m τ 0 k (.inr e) p = 0 ↔ p.2 = low n m τ 0 k p.1 ∧ Over n m τ e p.1 := by
  constructor
  · intro he
    have h2 : p.2 = line n m τ 0 k e p.1 := sub_eq_zero.mp he
    obtain ⟨⟨r1, r2⟩, h3, -⟩ := (h.mem_iff le_rfl).mp hp
    have h4 : p.2 = low n m τ 0 k p.1 := le_antisymm (h2.trans_le (line_le_low e p.1)) h3
    obtain ⟨d, hd⟩ := h.cover r1 r2
    exact ⟨h4, ((h.dom le_rfl one_pos hd e).2
      (h2.symm.trans (h4.trans (h.low_eq le_rfl one_pos hd)))).1⟩
  · rintro ⟨h2, h3⟩
    refine sub_eq_zero.mpr (h2.trans ?_)
    rcases e with a | ⟨a, j⟩
    · exact h.low_eq le_rfl one_pos h3
    · obtain ⟨i, hi⟩ := h.find a h3.1 h3.2
      rw [h.low_eq le_rfl one_pos hi, h.line_zero, h.line_zero]

/-- The old panel is the undeformed polygon. -/
theorem panel_iff {p : Plane} : InPanel n τ p ↔ p ∈ region (edge n m τ 0 k) := by
  have hn := h.n3
  have hq := h.quot
  have ht := h.pos
  constructor
  · rintro ⟨h1, h2, h3⟩ (u | a | ⟨a, j⟩)
    · exact sub_nonneg.mpr h1
    · rw [edge_bord]
      have h4 := (le_abs_self _).trans (h3 a.castSucc)
      simp only [parSign, Fin.val_castSucc] at h4
      unfold bord
      linarith
    · have h4 := h2 a
      simp only [parSign] at h4
      rw [edge_run]
      linarith
  · intro hp
    have r := h.range le_rfl hp
    have h2 : 0 ≤ (n : ℝ) * p.1 - p.2 := hp (.inl ())
    have h3 : ∀ a : Fin (n + 1), τ ≤ parSign p (a, a) := fun a => by
      have h4 := hp (.inr (.inr (a, 0)))
      rw [edge_run] at h4
      simp only [parSign]
      linarith
    have h5 : ∀ a : Fin n, bord a.val p.1 ≤ p.2 := fun a => by
      have h4 := hp (.inr (.inl a))
      rw [edge_bord] at h4
      exact sub_nonneg.mp h4
    refine ⟨sub_nonneg.mp h2, h3, fun a => abs_le.mpr ⟨?_, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos a.val with q | q
      · have h6 := h3 a
        simp only [parSign, q] at h6 ⊢
        push_cast at h6 ⊢
        linarith
      · have h6 := h5 ⟨a.val - 1, by omega⟩
        dsimp only at h6
        rw [Nat.cast_sub (Nat.succ_le_of_lt q)] at h6
        unfold bord at h6
        simp only [parSign]
        push_cast at h6
        linarith
    · rcases (Nat.le_of_lt_succ a.isLt).eq_or_lt with q | q
      · have h6 := h3 a
        have h7 : (a.val : ℝ) = n := by rw [q]
        linarith
      · have h6 := h5 ⟨a.val, q⟩
        unfold bord at h6
        simp only [parSign]
        linarith

theorem push_mem (h0 : 0 ≤ ε) (h1 : ε < 1) {p : Plane} (hp : p ∈ region (edge n m τ 0 k)) :
    push n m τ ε k p ∈ region (edge n m τ ε k) := by
  obtain ⟨r, h2, h3⟩ := (h.mem_iff le_rfl).mp hp
  obtain ⟨d1, d2, -⟩ := h.drop h0 h1 r
  refine (h.mem_iff h0).mpr ⟨r, ?_, ?_⟩ <;> dsimp only [push] <;>
    rcases max_cases 0 (low n m τ 0 k p.1 - low n m τ ε k p.1 - (p.2 - low n m τ 0 k p.1) / 2)
      with ⟨e, q⟩ | ⟨e, q⟩ <;> rw [e] <;> linarith

theorem pull_mem (h0 : 0 ≤ ε) (h1 : ε < 1) {p : Plane} (hp : p ∈ region (edge n m τ ε k)) :
    pull n m τ ε k p ∈ region (edge n m τ 0 k) := by
  obtain ⟨r, h2, h3⟩ := (h.mem_iff h0).mp hp
  obtain ⟨d1, d2, -⟩ := h.drop h0 h1 r
  refine (h.mem_iff le_rfl).mpr ⟨r, ?_, ?_⟩ <;> dsimp only [pull] <;>
    rcases max_cases (p.2 - low n m τ 0 k p.1) (2 / 3 * (p.2 - low n m τ ε k p.1))
      with ⟨e, q⟩ | ⟨e, q⟩ <;> rw [e] <;> linarith

theorem pull_push {p : Plane} (hp : p ∈ region (edge n m τ 0 k)) :
    pull n m τ ε k (push n m τ ε k p) = p := by
  obtain ⟨r, h2, h3⟩ := (h.mem_iff le_rfl).mp hp
  refine Prod.ext rfl ?_
  dsimp only [pull, push]
  rcases max_cases 0 (low n m τ 0 k p.1 - low n m τ ε k p.1 - (p.2 - low n m τ 0 k p.1) / 2)
    with ⟨e, q⟩ | ⟨e, q⟩ <;> rw [e]
  · rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    ring

theorem push_pull (h0 : 0 ≤ ε) {p : Plane} (hp : p ∈ region (edge n m τ ε k)) :
    push n m τ ε k (pull n m τ ε k p) = p := by
  obtain ⟨r, h2, h3⟩ := (h.mem_iff h0).mp hp
  refine Prod.ext rfl ?_
  dsimp only [pull, push]
  rcases max_cases (p.2 - low n m τ 0 k p.1) (2 / 3 * (p.2 - low n m τ ε k p.1))
    with ⟨e, q⟩ | ⟨e, q⟩ <;> rw [e]
  · rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    ring

/-- The old panel is homeomorphic to the bent polygon. -/
def bend (h0 : 0 < ε) (h1 : ε < 1) : {p : Plane // InPanel n τ p} ≃ₜ region (edge n m τ ε k) where
  toFun p := ⟨push n m τ ε k p.1, h.push_mem h0.le h1 (h.panel_iff.mp p.2)⟩
  invFun p := ⟨pull n m τ ε k p.1, h.panel_iff.mpr (h.pull_mem h0.le h1 p.2)⟩
  left_inv p := Subtype.ext (h.pull_push (h.panel_iff.mp p.2))
  right_inv p := Subtype.ext (h.push_pull h0.le p.2)
  continuous_toFun := (push_continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (pull_continuous.comp continuous_subtype_val).subtype_mk _

theorem bend_fst (h0 : 0 < ε) (h1 : ε < 1) (p : {p : Plane // InPanel n τ p}) :
    (h.bend h0 h1 p).1.1 = p.1.1 := rfl

theorem bend_dist (h0 : 0 < ε) (h1 : ε < 1) (p : {p : Plane // InPanel n τ p}) :
    dist (h.bend h0 h1 p).1 p.1 ≤ ε := by
  obtain ⟨r, h2, h3⟩ := (h.mem_iff le_rfl).mp (h.panel_iff (m := m).mp p.2)
  obtain ⟨d1, -, d3⟩ := h.drop h0.le h1 r
  change dist (push n m τ ε k p.1) p.1 ≤ ε
  rw [Prod.dist_eq]
  refine max_le (by simp [push, h0.le]) ?_
  rw [Real.dist_eq]
  dsimp only [push]
  rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (le_max_left _ _)]
  exact max_le h0.le (by linarith)

theorem bend_top (h0 : 0 < ε) (h1 : ε < 1) (p : {p : Plane // InPanel n τ p}) (u : Unit) :
    edge n m τ ε k (.inl u) (h.bend h0 h1 p).1 = 0 ↔ p.1.2 = n * p.1.1 := by
  obtain ⟨r, h2, h3⟩ := (h.mem_iff le_rfl).mp (h.panel_iff (m := m).mp p.2)
  obtain ⟨d1, d2, d3⟩ := h.drop h0.le h1 r
  change (n : ℝ) * p.1.1 - (push n m τ ε k p.1).2 = 0 ↔ _
  dsimp only [push]
  rcases max_cases 0 (low n m τ 0 k p.1.1 - low n m τ ε k p.1.1 -
    (p.1.2 - low n m τ 0 k p.1.1) / 2) with ⟨e, q⟩ | ⟨e, q⟩ <;> rw [e] <;>
    constructor <;> intro <;> linarith

theorem bend_low (h0 : 0 < ε) (h1 : ε < 1) (p : {p : Plane // InPanel n τ p}) :
    (h.bend h0 h1 p).1.2 = low n m τ ε k p.1.1 ↔ p.1.2 = low n m τ 0 k p.1.1 := by
  obtain ⟨r, h2, h3⟩ := (h.mem_iff le_rfl).mp (h.panel_iff (m := m).mp p.2)
  obtain ⟨d1, d2, d3⟩ := h.drop h0.le h1 r
  change (push n m τ ε k p.1).2 = _ ↔ _
  dsimp only [push]
  rcases max_cases 0 (low n m τ 0 k p.1.1 - low n m τ ε k p.1.1 -
    (p.1.2 - low n m τ 0 k p.1.1) / 2) with ⟨e, q⟩ | ⟨e, q⟩ <;> rw [e] <;>
    constructor <;> intro <;> linarith

theorem bend_bord (h0 : 0 < ε) (h1 : ε < 1) (p : {p : Plane // InPanel n τ p}) (a : Fin n) :
    edge n m τ ε k (.inr (.inl a)) (h.bend h0 h1 p).1 = 0 ↔
      parSign p.1 (a.castSucc, a.succ) = 0 := by
  have h2 : parSign p.1 (a.castSucc, a.succ) = edge n m τ 0 k (.inr (.inl a)) p.1 := by
    rw [edge_bord]
    simp only [parSign, bord, Fin.val_castSucc, Fin.val_succ]
    push_cast
    ring
  rw [h.on_iff h0 h1 (h.bend h0 h1 p).2, h2, h.on_iff_old (h.panel_iff.mp p.2)]
  exact and_congr_left' (h.bend_low h0 h1 p)

theorem bend_run (h0 : 0 < ε) (h1 : ε < 1) (p : {p : Plane // InPanel n τ p})
    (a : Fin (n + 1)) :
    (∃ j, edge n m τ ε k (.inr (.inr (a, j))) (h.bend h0 h1 p).1 = 0) ↔
      parSign p.1 (a, a) = τ := by
  have h2 : parSign p.1 (a, a) = τ ↔ edge n m τ 0 k (.inr (.inr (a, 0))) p.1 = 0 := by
    rw [edge_run]
    simp only [parSign]
    constructor <;> intro <;> linarith
  rw [h2, h.on_iff_old (h.panel_iff.mp p.2), ← h.bend_low h0 h1 p]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨h3, h4⟩ := (h.on_iff h0 h1 (h.bend h0 h1 p).2 _).mp hj
    have h5 : Over n m τ (.inr (a, j)) p.1.1 := h.whole h4
    exact ⟨h3, h5⟩
  · rintro ⟨h3, h4⟩
    obtain ⟨j, hj⟩ := h.find a h4.1 h4.2
    exact ⟨j, (h.on_iff h0 h1 (h.bend h0 h1 p).2 _).mpr ⟨h3, hj⟩⟩

end Knots

end

end Helper6.Bent
namespace Helper6.Bent

open Helper6.Polygon Helper6.Chart

noncomputable section

section Near

variable {C : Type}

/-- Motion along a wall with direction u, reparametrized to the interval (7,10). -/
def slide (X u : Plane) (L δ s : ℝ) : Plane := X + (δ * (s - 17 / 2) / L) • u

/-- The transverse coordinate of the segment from X to Y; it is 17/2 on the segment. -/
def across (X Y : Plane) (δ : ℝ) (x : Plane) : ℝ :=
  -(Y.2 - X.2) / δ * x.1 + (Y.1 - X.1) / δ * x.2 +
    (17 / 2 + ((Y.2 - X.2) * X.1 - (Y.1 - X.1) * X.2) / δ)

theorem slide_smooth (X u : Plane) (L δ : ℝ) : ContDiff ℝ ∞ (slide X u L δ) := by
  unfold slide
  fun_prop

theorem across_slide {X Y Z u : Plane} {L δ s : ℝ} (hδ : δ ≠ 0) (hL : L ≠ 0)
    (hu : -(Y.2 - X.2) * u.1 + (Y.1 - X.1) * u.2 = L)
    (hZ : -(Y.2 - X.2) * (Z.1 - X.1) + (Y.1 - X.1) * (Z.2 - X.2) = 0) :
    across X Y δ (slide Z u L δ s) = s := by
  have e : across X Y δ (slide Z u L δ s) = 17 / 2 +
      ((-(Y.2 - X.2) * (Z.1 - X.1) + (Y.1 - X.1) * (Z.2 - X.2)) / δ +
        δ * (s - 17 / 2) / L * (-(Y.2 - X.2) * u.1 + (Y.1 - X.1) * u.2) / δ) := by
    simp only [across, slide, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [e, hu, hZ, div_mul_cancel₀ _ hL, mul_div_cancel_left₀ _ hδ]
  ring

theorem slide_near [Finite C] {l : C → Plane → ℝ} (hl : ∀ c, Continuous (l c)) {α : C}
    {X : Plane} (hX : ∀ c, c ≠ α → 0 < l c X) (u : Plane) (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ δ, 0 < δ → δ < r → ∀ s ∈ span,
      (∀ c, c ≠ α → 0 < l c (slide X u L δ s)) ∧ dist (slide X u L δ s) X < η := by
  let g : ℝ → Plane := fun t => X + (t / L) • u
  have hg : Continuous g := by
    dsimp only [g]
    fun_prop
  have g0 : g 0 = X := by simp [g]
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ c, c ≠ α → 0 < l c (g t)) ∧ dist (g t) X < η := by
    refine (Filter.eventually_all.mpr fun c => ?_).and ?_
    · by_cases hc : c = α
      · exact Filter.Eventually.of_forall fun _ h => absurd hc h
      · have h2 : Filter.Tendsto (fun t => l c (g t)) (𝓝 0) (𝓝 (l c X)) := by
          have := ((hl c).comp hg).tendsto 0
          simpa only [Function.comp_def, g0] using this
        filter_upwards [h2.eventually (lt_mem_nhds (hX c hc))] with t ht _ using ht
    · have h2 : Filter.Tendsto g (𝓝 0) (𝓝 X) := by simpa only [g0] using hg.tendsto 0
      exact h2.eventually (Metric.ball_mem_nhds X hη)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp e
  refine ⟨r / 2, by linarith, fun δ h0 h1 s hs => ?_⟩
  refine h (y := δ * (s - 17 / 2)) ?_
  have h3 : |s - 17 / 2| < 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos h0]
  have := mul_lt_mul_of_pos_left h3 h0
  linarith

/-- Strips around the segment XY of all small widths, as close to the segment as desired. -/
theorem strip_near [Finite C] {l : C → Plane → ℝ} {α β : C} (hne : α ≠ β) {p q r : C → ℝ}
    (hl : ∀ c x, l c x = p c * x.1 + q c * x.2 + r c) {X Y : Plane}
    (zX : l α X = 0) (zY : l β Y = 0) (pX : ∀ c, c ≠ α → 0 < l c X)
    (pY : ∀ c, c ≠ β → 0 < l c Y) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      Strip l α β (slide X (-q α, p α) (l α Y) δ) (slide Y (-q β, p β) (-l β X) δ)
        (fun s => l α (slide Y (-q β, p β) (-l β X) δ s))
        (fun s => l β (slide X (-q α, p α) (l α Y) δ s)) (across X Y δ) ∧
      ∀ s ∈ span, dist (slide X (-q α, p α) (l α Y) δ s) X < η ∧
        dist (slide Y (-q β, p β) (-l β X) δ s) Y < η := by
  have hc : ∀ c, Continuous (l c) := fun c => (affine_smooth (hl c)).continuous
  obtain ⟨a, ha, h2⟩ := slide_near hc pX (-q α, p α) (l α Y) hη
  obtain ⟨b, hb, h3⟩ := slide_near hc pY (-q β, p β) (-l β X) hη
  have hαY := pY α hne
  have hβX := pX β hne.symm
  refine ⟨min a b, lt_min ha hb, fun δ h0 h1 => ?_⟩
  have ka := h2 δ h0 (h1.trans_le (min_le_left _ _))
  have kb := h3 δ h0 (h1.trans_le (min_le_right _ _))
  refine ⟨strip_affine hne hl (a := -(Y.2 - X.2) / δ) (b := (Y.1 - X.1) / δ)
    (d := 17 / 2 + ((Y.2 - X.2) * X.1 - (Y.1 - X.1) * X.2) / δ) ?_ (fun x => rfl)
    (slide_smooth _ _ _ _).contDiffOn (slide_smooth _ _ _ _).contDiffOn ?_ ?_ ?_ ?_
    (fun s hs => (ka s hs).1) (fun s hs => (kb s hs).1), fun s hs => ⟨(ka s hs).2, (kb s hs).2⟩⟩
  · by_contra! hn
    have h4 : Y.2 - X.2 = 0 := by
      have := (div_eq_zero_iff.mp hn.1).resolve_right h0.ne'
      linarith
    have h5 : Y.1 - X.1 = 0 := (div_eq_zero_iff.mp hn.2).resolve_right h0.ne'
    have h6 : Y = X := Prod.ext (by linarith) (by linarith)
    rw [h6, zX] at hαY
    exact lt_irrefl _ hαY
  · intro s _
    refine across_slide h0.ne' hαY.ne' ?_ (by ring)
    rw [hl] at zX ⊢
    dsimp only
    linarith
  · intro s _
    refine across_slide h0.ne' (neg_ne_zero.mpr hβX.ne') ?_ (by ring)
    rw [hl] at zY ⊢
    dsimp only
    linarith
  · intro s _
    have e : l α (slide X (-q α, p α) (l α Y) δ s) = l α X := by
      rw [hl α (slide _ _ _ _ _), hl α X]
      simp only [slide, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact e.trans zX
  · intro s _
    have e : l β (slide Y (-q β, p β) (-l β X) δ s) = l β Y := by
      rw [hl β (slide _ _ _ _ _), hl β Y]
      simp only [slide, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact e.trans zY

end Near

variable {n m : ℕ} {τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}

/-- The coefficients of the edges. -/
def cx (n m : ℕ) (τ ε : ℝ) (k : Fin (n + 1) → ℕ → ℝ) : Edge n m → ℝ
  | .inl _ => n
  | .inr e => -slope n m τ ε k e

def cy : Edge n m → ℝ
  | .inl _ => -1
  | .inr _ => 1

def cz (n m : ℕ) (τ ε : ℝ) (k : Fin (n + 1) → ℕ → ℝ) : Edge n m → ℝ
  | .inl _ => 0
  | .inr e => -icept n m τ ε k e

theorem edge_affine (c : Edge n m) (x : Plane) :
    edge n m τ ε k c x = cx n m τ ε k c * x.1 + cy c * x.2 + cz n m τ ε k c := by
  rcases c with u | e <;> simp only [edge, line, cx, cy, cz] <;> ring

namespace Knots

variable (h : Knots n m τ k)
include h

/-- Interior points of the lower edges. -/
theorem inner_low (h0 : 0 < ε) (h1 : ε < 1) (e : Low n m) {x : ℝ} (hx : left n m τ k e < x)
    (hx' : x < right n m τ k e) :
    edge n m τ ε k (.inr e) (x, line n m τ ε k e x) = 0 ∧
      ∀ c, c ≠ .inr e → 0 < edge n m τ ε k c (x, line n m τ ε k e x) := by
  have hu : Under n m τ k e x := ⟨hx.le, hx'.le⟩
  have b := h.bounds e
  have z : edge n m τ ε k (.inr e) (x, line n m τ ε k e x) = 0 := sub_self _
  have g := h.gap h0.le h1 hu
  have hq := h.drop h0.le h1 (x := x) ⟨by linarith, by linarith⟩
  have hp : ((x, line n m τ ε k e x) : Plane) ∈ region (edge n m τ ε k) :=
    (h.mem_iff h0.le).mpr ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩,
      (h.low_eq h0.le h1 hu).le, by dsimp only; linarith⟩
  refine ⟨z, fun c hc => (hp c).lt_of_ne fun hz => ?_⟩
  rcases c with u | d
  · rcases h.top_end h0 h1 hp hz.symm z with ⟨r, r'⟩ | ⟨r, r'⟩ <;> dsimp only at r' <;> linarith
  · have hd := (h.active h0 h1 hp hz.symm).2
    rcases h.touch (fun q => hc (congrArg Sum.inr q.symm)) hu hd with ⟨r, r'⟩ | ⟨r, r'⟩ <;>
      linarith

/-- Interior points of the top. -/
theorem inner_top (h0 : 0 < ε) (h1 : ε < 1) (u : Unit) {x : ℝ} (hx : τ / n < x)
    (hx' : x < n - τ / n) :
    edge n m τ ε k (.inl u) (x, n * x) = 0 ∧
      ∀ c, c ≠ .inl u → 0 < edge n m τ ε k c (x, n * x) := by
  have z : edge n m τ ε k (.inl u) (x, n * x) = 0 := sub_self _
  have hq := h.drop h0.le h1 (x := x) ⟨hx.le, hx'.le⟩
  have hp : ((x, n * x) : Plane) ∈ region (edge n m τ ε k) :=
    (h.mem_iff h0.le).mpr ⟨⟨hx.le, hx'.le⟩, by dsimp only; linarith, le_rfl⟩
  refine ⟨z, fun c hc => (hp c).lt_of_ne fun hz => ?_⟩
  rcases c with w | d
  · exact hc rfl
  · rcases h.top_end h0 h1 hp z hz.symm with ⟨r, r'⟩ | ⟨r, r'⟩ <;> dsimp only at r' <;> linarith

/-- Strips between interior points of two different lower edges, in particular of two runs. -/
theorem strip (h0 : 0 < ε) (h1 : ε < 1) {e d : Low n m} (hne : e ≠ d) {x y : ℝ}
    (hx : left n m τ k e < x) (hx' : x < right n m τ k e)
    (hy : left n m τ k d < y) (hy' : y < right n m τ k d) {η : ℝ} (hη : 0 < η) :
    let X : Plane := (x, line n m τ ε k e x)
    let Y : Plane := (y, line n m τ ε k d y)
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∃ A B P Q,
      Strip (edge n m τ ε k) (.inr e) (.inr d) A B P Q (across X Y δ) ∧
        ∀ s ∈ span, dist (A s) X < η ∧ dist (B s) Y < η := by
  intro X Y
  obtain ⟨zX, pX⟩ := h.inner_low h0 h1 e hx hx'
  obtain ⟨zY, pY⟩ := h.inner_low h0 h1 d hy hy'
  obtain ⟨δ₀, hδ, H⟩ := strip_near (fun q => hne (Sum.inr_injective q))
    (edge_affine (τ := τ) (ε := ε) (k := k)) zX zY pX pY hη
  exact ⟨δ₀, hδ, fun δ d0 d1 => ⟨_, _, _, _, H δ d0 d1⟩⟩

end Knots

end

end Helper6.Bent
namespace Helper6.Bent

open Helper6.Polygon Helper6.Chart

noncomputable section

variable {n m : ℕ} {τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}

theorem xm_lt_xp (hn : 3 ≤ n) (ht : 0 < τ) (hs : (2 * (n : ℝ) + 2) * τ < 1) (a : Fin (n + 1)) :
    xm n τ a < xp n τ a := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : τ / n < τ := div_lt_self ht (by linarith)
  have hq' : 0 < τ / n := by positivity
  have h8 : τ < 1 / 8 := by nlinarith
  unfold xm xp
  split_ifs with h1 h2 h2
  · omega
  · rw [h1]
    push_cast
    linarith
  · rw [h2]
    linarith
  · linarith

/-- Equally spaced knots. -/
theorem knots_exist (hn : 3 ≤ n) (ht : 0 < τ) (hs : (2 * (n : ℝ) + 2) * τ < 1) (m : ℕ) :
    ∃ k, Knots n m τ k := by
  refine ⟨fun a j => xm n τ a + j * ((xp n τ a - xm n τ a) / (m + 1)), hn, ht, hs, ?_, ?_, ?_⟩
  · intro a
    simp
  · intro a
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [mul_div_cancel₀ _ this]
    ring
  · intro a j _
    have h1 : 0 < (xp n τ a - xm n τ a) / ((m : ℝ) + 1) :=
      div_pos (sub_pos.mpr (xm_lt_xp hn ht hs a)) (by positivity)
    push_cast
    linarith

/-- The part of the region over (7,10) is as close to the segment as the end curves are. -/
theorem strip_close {C : Type} {l : C → Plane → ℝ} {α β : C} {A B : ℝ → Plane} {P Q : ℝ → ℝ}
    {T : Plane → ℝ} (H : Strip l α β A B P Q T) {X Y : Plane} {η : ℝ}
    (hη : ∀ s ∈ span, dist (A s) X < η ∧ dist (B s) Y < η) {x : Plane} (hx : x ∈ region l)
    (hs : T x ∈ span) : x ∈ Metric.thickening η (segment ℝ X Y) := by
  obtain ⟨u, hu, e⟩ := H.cover x hx hs
  obtain ⟨h1, h2⟩ := hη _ hs
  have hu' := sub_nonneg.mpr hu.2
  refine Metric.mem_thickening_iff.mpr
    ⟨(1 - u) • X + u • Y, ⟨1 - u, u, hu', hu.1, by ring, rfl⟩, ?_⟩
  have e2 : x - ((1 - u) • X + u • Y) = (1 - u) • (A (T x) - X) + u • (B (T x) - Y) := by
    conv_lhs => rw [e]
    unfold seg
    module
  rw [dist_eq_norm] at h1 h2 ⊢
  rw [e2]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hu', Real.norm_of_nonneg hu.1]
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0]
    linarith
  · have h3 := mul_lt_mul_of_pos_left h2 h0
    have h4 := mul_le_mul_of_nonneg_left h1.le hu'
    linarith

/-- Thin strips around disjoint segments are disjoint. -/
theorem strips_apart {X Y X' Y' : Plane} (hd : Disjoint (segment ℝ X Y) (segment ℝ X' Y')) :
    ∃ η > 0, ∀ {C : Type} {l : C → Plane → ℝ} {α β α' β' : C} {A B A' B' : ℝ → Plane}
      {P Q P' Q' : ℝ → ℝ} {T T' : Plane → ℝ},
      Strip l α β A B P Q T → Strip l α' β' A' B' P' Q' T' →
      (∀ s ∈ span, dist (A s) X < η ∧ dist (B s) Y < η) →
      (∀ s ∈ span, dist (A' s) X' < η ∧ dist (B' s) Y' < η) →
      ∀ x ∈ region l, T x ∈ span → T' x ∉ span := by
  have hc : ∀ U V : Plane, IsCompact (segment ℝ U V) := fun U V => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨η, h0, h⟩ := hd.exists_thickenings (hc X Y) (hc X' Y').isClosed
  refine ⟨η, h0, fun H H' h1 h2 x hx hs hs' => ?_⟩
  exact Set.disjoint_left.mp h (strip_close H h1 hx hs) (strip_close H' h2 hx hs')

end

end Helper6.Bent


namespace Helper6.Walls
open Complex Helper6.Ribbon
open scoped Manifold ContDiff
noncomputable section

section Signs

variable {J K E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace F] [ChartedSpace E F]

/-- The data of a wall: ribbon j is exchanged with ribbon e j, with opposite signs, and k is
the sheet permutation away from the bands. -/
structure Wall (P : Frame J E F annulus) (e : J → J) (σ : J → ℝ) (k : F → F) : Prop where
  back : ∀ j, e (e j) = j
  sign : ∀ j, σ j = 1 ∨ σ j = -1
  anti : ∀ j, σ (e j) = -σ j
  smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ k (locus P)ᶜ
  keep : ∀ x ∉ locus P, k x ∉ locus P ∧ k (k x) = x
  outer : ∀ j, ∀ z ∈ annulus, 9 < normSq z → k ((P.E j).symm z) = (P.E (e j)).symm z
  inner : ∀ j, ∀ z ∈ annulus, normSq z < 8 → k ((P.E j).symm z) = (P.E (e j)).symm (-z)

open Classical in
/-- Half twists with their own signs on the ribbons, the sheet permutation elsewhere. -/
def half (P : Frame J E F annulus) (e : J → J) (σ : J → ℝ) (k : F → F) (x : F) : F :=
  if h : ∃ j, x ∈ (P.E j).source then
    (P.E (e h.choose)).symm (rot (σ h.choose) (P.E h.choose x)) else k x

variable {P : Frame J E F annulus} {e : J → J} {σ : J → ℝ} {k : F → F}

theorem half_in {j : J} {x : F} (hx : x ∈ (P.E j).source) :
    half P e σ k x = (P.E (e j)).symm (rot (σ j) (P.E j x)) := by
  have h : ∃ j, x ∈ (P.E j).source := ⟨j, hx⟩
  unfold half
  rw [dif_pos h, P.disj _ _ x h.choose_spec hx]

theorem half_symm (j : J) {z : ℂ} (hz : z ∈ annulus) :
    half P e σ k ((P.E j).symm z) = (P.E (e j)).symm (rot (σ j) z) := by
  obtain ⟨h1, h2⟩ := P.symm_source j hz
  rw [half_in h1, h2]

theorem half_out (W : Wall P e σ k) {x : F} (hx : x ∉ locus P) : half P e σ k x = k x := by
  by_cases h : ∃ j, x ∈ (P.E j).source
  · obtain ⟨j, hj⟩ := h
    have he := P.mem_N hj
    rw [half_in hj]
    rcases exterior_cases (mt (locus_iff P hj).mpr hx) with h1 | h1
    · rw [cell (W.sign j) h1.le, ← W.inner j _ he h1, (P.E j).left_inv hj]
    · rw [strip (σ j) h1.le, ← W.outer j _ he h1, (P.E j).left_inv hj]
  · unfold half; rw [dif_neg h]

theorem half_smooth [Finite J] [T2Space F] (W : Wall P e σ k) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (half P e σ k) := by
  intro x
  by_cases h : ∃ j, x ∈ (P.E j).source
  · obtain ⟨j, hj⟩ := h
    have hi : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y => (P.E (e j)).symm (rot (σ j) (P.E j y)))
        (P.E j).source :=
      (P.smooth_symm (e j)).comp ((contDiff_rot (σ j)).contMDiff.comp_contMDiffOn (P.smooth j))
        fun _ hy => (mem_rot (σ j) _).mpr (P.mem_N hy)
    exact (hi.congr fun _ hy => half_in hy).contMDiffAt ((P.E j).open_source.mem_nhds hj)
  · have hx : x ∈ (locus P)ᶜ := by
      intro hm
      obtain ⟨j, z, hz, rfl⟩ := Set.mem_iUnion.mp hm
      exact h ⟨j, (P.symm_source j (band_sub hz)).1⟩
    exact (W.smooth.congr fun _ hy => half_out W hy).contMDiffAt
      ((closed_locus P).isOpen_compl.mem_nhds hx)

theorem half_half (W : Wall P e σ k) (x : F) : half P e σ k (half P e σ k x) = x := by
  by_cases hx : x ∈ locus P
  · obtain ⟨j, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
    rw [half_symm j (band_sub hz), half_symm (e j) ((mem_rot _ z).mpr (band_sub hz)), W.back,
      W.anti, rot_rot]
  · rw [half_out W hx, half_out W (W.keep x hx).1, (W.keep x hx).2]

/-- Item 1. The smooth involution of a wall. -/
theorem involution [Finite J] [T2Space F] (W : Wall P e σ k) :
    ∃ h : F ≃ₜ F, h * h = 1 ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h.symm ∧
      (∀ j, ∀ z ∈ annulus, h ((P.E j).symm z) = (P.E (e j)).symm (rot (σ j) z)) ∧
      ∀ x ∉ locus P, h x = k x := by
  have h1 := half_smooth W
  exact ⟨{ toFun := half P e σ k
           invFun := half P e σ k
           left_inv := half_half W
           right_inv := half_half W
           continuous_toFun := h1.continuous
           continuous_invFun := h1.continuous }, Homeomorph.ext (half_half W), h1, h1,
    fun j _ hz => half_symm j hz, fun _ hx => half_out W hx⟩

/-- The map d permutes the ribbons, compatibly with the exchange e, and keeps the signs. -/
def Carried (P : Frame J E F annulus) (e : J → J) (σ : J → ℝ) (d : F → F) : Prop :=
  ∀ j, ∃ i a, normSq a = 1 ∧ σ i = σ j ∧ ∀ z ∈ Ribbon.band,
    d ((P.E j).symm z) = (P.E i).symm (a * z) ∧
    d ((P.E (e j)).symm z) = (P.E (e i)).symm (a * z)

theorem in_locus (j : J) {z : ℂ} (hz : z ∈ Ribbon.band) : (P.E j).symm z ∈ locus P :=
  Set.mem_iUnion.mpr ⟨j, z, hz, rfl⟩

theorem band_mul {a z : ℂ} (ha : normSq a = 1) (hz : z ∈ Ribbon.band) : a * z ∈ Ribbon.band := by
  simp only [Ribbon.band, Set.mem_ofPred_eq, normSq_mul, ha, one_mul]
  exact hz

theorem commute_in {U : Set F} {d h b : F → F}
    (hi : ∀ j, ∀ z ∈ annulus, h ((P.E j).symm z) = (P.E (e j)).symm (rot (σ j) z))
    (ho : ∀ x ∉ U, b x = d x) (hU : Disjoint (locus P) U) (hc : Carried P e σ d) {x : F}
    (hx : x ∈ locus P) : b (h x) = h (b x) := by
  obtain ⟨j, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨i, a, ha, hs, hj⟩ := hc j
  have hw := (band_rot (σ j) z).mpr hz
  rw [hi j z (band_sub hz), ho _ (hU.notMem_of_mem_left (in_locus _ hw)), (hj _ hw).2,
    ho _ (hU.notMem_of_mem_left (in_locus _ hz)), (hj _ hz).1,
    hi i _ (band_sub (band_mul ha hz)), rot_unit _ ha, hs]

/-- Item 2. Involutions of two walls with disjoint bands commute. -/
theorem commute {Q : Frame K E F annulus} {e' : K → K} {σ' : K → ℝ} {k' : F → F}
    (W : Wall P e σ k) (W' : Wall Q e' σ' k') {h h' : F ≃ₜ F}
    (hi : ∀ j, ∀ z ∈ annulus, h ((P.E j).symm z) = (P.E (e j)).symm (rot (σ j) z))
    (ho : ∀ x ∉ locus P, h x = k x)
    (hi' : ∀ j, ∀ z ∈ annulus, h' ((Q.E j).symm z) = (Q.E (e' j)).symm (rot (σ' j) z))
    (ho' : ∀ x ∉ locus Q, h' x = k' x)
    (hU : Disjoint (locus P) (locus Q)) (hc : Carried P e σ k') (hc' : Carried Q e' σ' k)
    (hout : ∀ x ∉ locus P, x ∉ locus Q → k (k' x) = k' (k x)) : Commute h h' := by
  refine Homeomorph.ext fun x => ?_
  change h (h' x) = h' (h x)
  by_cases h1 : x ∈ locus P
  · exact (commute_in hi ho' hU hc h1).symm
  by_cases h2 : x ∈ locus Q
  · exact commute_in hi' ho hU.symm hc' h2
  have h3 : k x ∉ locus Q := by
    intro hm
    obtain ⟨j, z, hz, he⟩ := Set.mem_iUnion.mp hm
    obtain ⟨i, a, ha, -, hj⟩ := hc' j
    apply h2
    rw [← (W.keep x h1).2, ← he, (hj z hz).1]
    exact in_locus i (band_mul ha hz)
  have h4 : k' x ∉ locus P := by
    intro hm
    obtain ⟨j, z, hz, he⟩ := Set.mem_iUnion.mp hm
    obtain ⟨i, a, ha, -, hj⟩ := hc j
    apply h1
    rw [← (W'.keep x h2).2, ← he, (hj z hz).1]
    exact in_locus i (band_mul ha hz)
  rw [ho' x h2, ho _ h4, ho x h1, ho' _ h3, hout x h1 h2]

end Signs

section Family

variable {W E F : Type*} {J : W → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace F] [ChartedSpace E F]

/-- Items 1 and 2 for a family of walls: commuting smooth involutions. -/
theorem family [∀ c, Finite (J c)] [T2Space F] {P : ∀ c, Frame (J c) E F annulus}
    {e : ∀ c, J c → J c} {σ : ∀ c, J c → ℝ} {k : W → F → F}
    (rel : W → W → Prop) (hsym : ∀ c d, rel c d → rel d c)
    (hW : ∀ c, Wall (P c) (e c) (σ c) (k c))
    (hU : ∀ c d, rel c d → Disjoint (locus (P c)) (locus (P d)))
    (hc : ∀ c d, rel c d → Carried (P c) (e c) (σ c) (k d))
    (hk : ∀ c d, rel c d → ∀ x, k c (k d x) = k d (k c x)) :
    ∃ h : W → F ≃ₜ F, (∀ c, h c * h c = 1) ∧ (∀ c d, rel c d → Commute (h c) (h d)) ∧
      (∀ c, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (h c)) ∧
      (∀ c, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (h c).symm) ∧
      (∀ c j, ∀ z ∈ annulus,
        h c (((P c).E j).symm z) = ((P c).E (e c j)).symm (rot (σ c j) z)) ∧
      ∀ c, ∀ x ∉ locus (P c), h c x = k c x := by
  choose h h1 h2 h3 h4 h5 using fun c => involution (hW c)
  refine ⟨h, h1, fun c d hcd => ?_, h2, h3, h4, h5⟩
  exact commute (hW c) (hW d) (h4 c) (h5 c) (h4 d) (h5 d) (hU c d hcd) (hc c d hcd)
      (hc d c (hsym c d hcd)) fun x _ _ => hk c d hcd x

end Family

section Cross

open Helper6.Polygon Helper6.Chart
open scoped Topology

variable {C S : Type} [Fintype C] [TopologicalSpace S] [DiscreteTopology S]
  {l : C → Plane → ℝ} {t : C → S → S} {ρ : S → Plane → S}

/-- At an edge the sheet permutation commutes with the action of this edge. -/
def Edge (l : C → Plane → ℝ) (t : C → S → S) (ρ : S → Plane → S) : Prop :=
  ∀ x ∈ region l, ∀ c s, l c x = 0 → ρ (t c s) x = t c (ρ s x)

/-- Crossing one wall. This is Regular.place_wall of round 1, which run/t2.lean dropped. -/
theorem wall_place (D : Regular l) (T : Laws l t) (i : C → Bool) (s : S) {x : region l} {c : C}
    (hc : l c x.1 = 0) : D.place T i s x = D.place T (toggle i c) (t c s) x := by
  refine (D.place_eq T).mpr ⟨rfl, fun d hd => ?_, ?_⟩
  · by_cases h : d = c
    · rwa [h]
    · exact (hd (by simp [toggle, h])).elim
  · rw [change_toggle]
    rfl

theorem place_cross (D : Regular l) (T : Laws l t) (hρ : Edge l t ρ) {i j : C → Bool} {s u : S}
    {x y : region l} (h : D.place T i s x = D.place T j u y) :
    D.place T i (ρ s x.1) x = D.place T j (ρ u y.1) y := by
  obtain ⟨rfl, hx, rfl⟩ := (D.place_eq T).mp h
  refine T.transport (x := x) hx (fun a v => D.place T a (ρ v x.1) x) (fun a v c hc => ?_) s
  change D.place T a (ρ v x.1) x = D.place T (toggle a c) (ρ (t c v) x.1) x
  rw [hρ x.1 x.2 c v hc]
  exact wall_place D T a _ hc

/-- The sheet permutation of the sheets on the surface. -/
def cross (D : Regular l) (T : Laws l t) (ρ : S → Plane → S) (y : (D.core T).TotalSpace) :
    (D.core T).TotalSpace :=
  let h := D.place_surj T y
  D.place T h.choose (ρ h.choose_spec.choose h.choose_spec.choose_spec.choose.1)
    h.choose_spec.choose_spec.choose

theorem cross_place (D : Regular l) (T : Laws l t) (hρ : Edge l t ρ) (i : C → Bool) (s : S)
    (x : region l) : cross D T ρ (D.place T i s x) = D.place T i (ρ s x.1) x :=
  place_cross D T hρ (D.place_surj T (D.place T i s x)).choose_spec.choose_spec.choose_spec

theorem cross_cross (D : Regular l) (T : Laws l t) (hρ : Edge l t ρ)
    (hi : ∀ x ∈ region l, ∀ s, ρ (ρ s x) x = s) (y : (D.core T).TotalSpace) :
    cross D T ρ (cross D T ρ y) = y := by
  obtain ⟨i, s, x, rfl⟩ := D.place_surj T y
  rw [cross_place D T hρ, cross_place D T hρ, hi x.1 x.2]

theorem cross_continuous [Finite S] (D : Regular l) (T : Laws l t) (hρ : Edge l t ρ)
    {U : Set (D.core T).TotalSpace} (hU : IsOpen U)
    (loc : ∀ i s (x : region l), D.place T i s x ∈ U → ∀ᶠ y in 𝓝 x, ρ s y.1 = ρ s x.1) :
    ContinuousOn (cross D T ρ) U := by
  refine ((D.tiles_quotient T).continuousOn_isOpen_iff hU).mpr ?_
  rintro ⟨⟨i, s⟩, x⟩ hx
  apply ContinuousAt.continuousWithinAt
  have e1 : ∀ᶠ z : ((C → Bool) × S) × region l in 𝓝 ((i, s), x), z.1 = (i, s) :=
    ((isOpen_discrete {(i, s)}).preimage continuous_fst).mem_nhds rfl
  have e2 : ∀ᶠ z : ((C → Bool) × S) × region l in 𝓝 ((i, s), x), ρ s z.2.1 = ρ s x.1 := by
    have h := loc i s x hx
    exact (continuous_snd.tendsto (((i, s), x) : ((C → Bool) × S) × region l)).eventually h
  have hc : ContinuousAt (fun z : ((C → Bool) × S) × region l => D.place T i (ρ s x.1) z.2)
      ((i, s), x) := ((D.place_continuous T i _).comp continuous_snd).continuousAt
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [e1, e2] with z h1 h2
  obtain ⟨⟨a, b⟩, z⟩ := z
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  change cross D T ρ (D.place T a b z) = _
  rw [cross_place D T hρ, h2]

theorem cross_smooth [Finite S] (D : Regular l) (T : Laws l t) (hρ : Edge l t ρ)
    {U : Set (D.core T).TotalSpace} (hU : IsOpen U)
    (loc : ∀ i s (x : region l), D.place T i s x ∈ U → ∀ᶠ y in 𝓝 x, ρ s y.1 = ρ s x.1) :
    ContMDiffOn (M := (D.surface T).Carrier) (M' := (D.surface T).Carrier)
      𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (cross D T ρ) U := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  let f : (D.surface T).Carrier → (D.surface T).Carrier := cross D T ρ
  have hf : ContinuousAt f y :=
    (cross_continuous D T hρ hU loc).continuousAt (hU.mem_nhds hy)
  refine (D.smooth_iff T hf).mpr ?_
  have h : D.ambient T ∘ f = D.ambient T := by
    funext w
    obtain ⟨i, s, x, rfl⟩ := D.place_surj T w
    change D.ambient T (cross D T ρ (D.place T i s x)) = _
    rw [cross_place D T hρ]
    rfl
  rw [h]
  exact D.ambient_smooth T y

section Tile

variable {α β : C} {A B : ℝ → Plane} {P Q : ℝ → ℝ} {τ : Plane → ℝ}

/-- Every point z of the annulus lies in one tile, the same for all starting sheets, and -z lies
over the same point four phases later. -/
theorem lift_tile (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ) {z : ℂ}
    (hz : z ∈ annulus) : ∃ (n : ℤ) (x : region l), τ x.1 = normSq z ∧ ∀ (i : C → Bool) (s : S),
      t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s →
      lift D T H i s z = D.place T (signs α β i n) (sheets (t α) (t β) s n) x ∧
      lift D T H i s (-z) = D.place T (signs α β i n) (sheets (t α) (t β) s (n + 4)) x := by
  obtain ⟨r, x, hr, rfl⟩ := polar hz
  have h1 := Int.floor_le x
  have h2 := (Int.lt_floor_add_one x).le
  refine ⟨⌊x⌋, ⟨_, seg_region H hz⟩, ?_, fun i s h4 =>
    ⟨lift_segment D T H i h4 hr hz ⟨h1, h2⟩, ?_⟩⟩
  · have hs : r * r ∈ span := by rw [← radius_point r x]; exact hz
    change τ (seg A B (r * r) (folded (point r x))) = _
    rw [H.height _ hs _ (folded_mem _), radius_point]
  · have hz' : point r (x + 4) ∈ annulus := by
      change 7 < normSq _ ∧ normSq _ < 10
      rw [radius_point, ← radius_point r x]
      exact hz
    have h5 := signs_four (α := α) (β := β) i ⌊x⌋ 1
    rw [one_mul] at h5
    rw [← four, lift_segment D T H i h4 hr hz' (k := ⌊x⌋ + 4)
      ⟨by push_cast; linarith, by push_cast; linarith⟩, h5]
    congr 1
    apply Subtype.ext
    change seg A B _ (folded (point r (x + 4))) = seg A B _ (folded (point r x))
    rw [four]
    unfold folded
    rw [signed_neg]

theorem tile_lift (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ) (i : C → Bool)
    {s : S} (h2 : t α (t β (t α (t β s))) ≠ s)
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s) (n : ℤ) (x : region l)
    (hx : τ x.1 ∈ span) : ∃ z, normSq z = τ x.1 ∧
      lift D T H i s z = D.place T (signs α β i n) (sheets (t α) (t β) s n) x := by
  have h : D.place T (signs α β i n) (sheets (t α) (t β) s n) x ∈ (chart D T H i s h2 h4).source := by
    rw [chart_source]
    exact ⟨n, x, hx, rfl⟩
  obtain ⟨z, hz, he⟩ := h
  obtain ⟨m, y, hy, hm⟩ := lift_tile D T H hz
  refine ⟨z, ?_, he⟩
  have h5 := (hm i s h4).1.symm.trans he
  rw [← hy, ((D.place_eq T).mp h5).1]

end Tile

section Family

variable {J R : Type*} {α β : R → C} {A B : R → ℝ → Plane} {p q : R → ℝ → ℝ} {τ : R → Plane → ℝ}

/-- The hypotheses on the sheet permutation ρ of a wall. The strips are indexed by R; ribbon j lies over
the strip r j, starts at the sheet s j with signs i j, and is exchanged with ribbon e j. -/
structure Crossing (l : C → Plane → ℝ) (t : C → S → S) (α β : R → C) (τ : R → Plane → ℝ)
    (r : J → R) (i : J → C → Bool) (s : J → S) (e : J → J) (ρ : S → Plane → S) : Prop where
  back : ∀ j, e (e j) = j
  same : ∀ j, r (e j) = r j
  bits : ∀ j, i (e j) = i j
  edge : Edge l t ρ
  inv : ∀ x ∈ region l, ∀ s, ρ (ρ s x) x = s
  outer : ∀ j n, ∀ x ∈ region l, 9 < τ (r j) x → τ (r j) x < 10 →
    ρ (sheets (t (α (r j))) (t (β (r j))) (s j) n) x =
      sheets (t (α (r j))) (t (β (r j))) (s (e j)) n
  inner : ∀ j n, ∀ x ∈ region l, 7 < τ (r j) x → τ (r j) x < 8 →
    ρ (sheets (t (α (r j))) (t (β (r j))) (s j) n) x =
      sheets (t (α (r j))) (t (β (r j))) (s (e j)) (n + 4)
  core : ∀ j n, ∀ x ∈ region l, τ (r j) x ∈ Set.Icc 8 9 →
    ρ (sheets (t (α (r j))) (t (β (r j))) (s j) n) x =
      sheets (t (α (r j))) (t (β (r j))) (s (e j)) n ∨
    ρ (sheets (t (α (r j))) (t (β (r j))) (s j) n) x =
      sheets (t (α (r j))) (t (β (r j))) (s (e j)) (n + 4)
  loc : ∀ u, ∀ x ∈ region l,
    (∀ j n, sheets (t (α (r j))) (t (β (r j))) (s j) n = u → τ (r j) x ∉ Set.Icc 8 9) →
      ∀ᶠ y in 𝓝[region l] x, ρ u y = ρ u x
  full : ∀ j n a, ∃ j' m, r j' = r j ∧ signs (α (r j')) (β (r j')) (i j') m = a ∧
    sheets (t (α (r j'))) (t (β (r j'))) (s j') m = sheets (t (α (r j))) (t (β (r j))) (s j) n

variable {r : J → R} {i : J → C → Bool} {s : J → S} {e : J → J}

/-- One tile for the points z and -z of the ribbon j and of its partner. -/
theorem pair_tile (D : Regular l) (T : Laws l t)
    (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a))
    (h4 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j))
      (t (α (r j)) (t (β (r j)) (s j)))))))) = s j)
    (X : Crossing l t α β τ r i s e ρ) (j : J) {z : ℂ} (hz : z ∈ annulus) :
    ∃ (n : ℤ) (x : region l), τ (r j) x.1 = normSq z ∧
      lift D T (H (r j)) (i j) (s j) z = D.place T (signs (α (r j)) (β (r j)) (i j) n)
        (sheets (t (α (r j))) (t (β (r j))) (s j) n) x ∧
      lift D T (H (r (e j))) (i (e j)) (s (e j)) z =
        D.place T (signs (α (r j)) (β (r j)) (i j) n)
          (sheets (t (α (r j))) (t (β (r j))) (s (e j)) n) x ∧
      lift D T (H (r (e j))) (i (e j)) (s (e j)) (-z) =
        D.place T (signs (α (r j)) (β (r j)) (i j) n)
          (sheets (t (α (r j))) (t (β (r j))) (s (e j)) (n + 4)) x := by
  obtain ⟨n, x, hx, h⟩ := lift_tile D T (H (r j)) hz
  have h5 := h4 (e j)
  rw [X.same] at h5
  rw [X.same, X.bits]
  exact ⟨n, x, hx, (h _ _ (h4 j)).1, (h _ _ h5).1, (h _ _ h5).2⟩

/-- Item 3. The sheet permutation satisfies all conditions of a wall. -/
theorem exterior [Finite S] [Finite J] (D : Regular l) (T : Laws l t)
    (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a))
    (h2 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (s j)))) ≠ s j)
    (h4 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j))
      (t (α (r j)) (t (β (r j)) (s j)))))))) = s j)
    (hd : ∀ j k y, y ∈ (chart D T (H (r j)) (i j) (s j) (h2 j) (h4 j)).source →
      y ∈ (chart D T (H (r k)) (i k) (s k) (h2 k) (h4 k)).source → j = k)
    (X : Crossing l t α β τ r i s e ρ) {σ : J → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hσ' : ∀ j, σ (e j) = -σ j) :
    Wall (frame D T (fun j => H (r j)) i s h2 h4 hd) e σ (cross D T ρ) := by
  have hin : ∀ j n (x : region l), τ (r j) x.1 ∈ Set.Icc 8 9 →
      D.place T (signs (α (r j)) (β (r j)) (i j) n)
        (sheets (t (α (r j))) (t (β (r j))) (s j) n) x ∈
        locus (frame D T (fun j => H (r j)) i s h2 h4 hd) := by
    intro j n x hx
    obtain ⟨z, hz, he⟩ := tile_lift D T (H (r j)) (i j) (h2 j) (h4 j) n x
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine Set.mem_iUnion.mpr ⟨j, z, ?_, he⟩
    change 8 ≤ normSq z ∧ normSq z ≤ 9
    rw [hz]
    exact hx
  refine ⟨X.back, hσ, hσ', ?_, fun y hy => ⟨fun hm => hy ?_, cross_cross D T X.edge X.inv y⟩,
    fun j z hz h9 => ?_, fun j z hz h8 => ?_⟩
  · have := (D.surface T).hausdorff
    have hU := (closed_locus (frame D T (fun j => H (r j)) i s h2 h4 hd)).isOpen_compl
    refine cross_smooth D T X.edge hU fun a u x hx => ?_
    have h := X.loc u x.1 x.2 fun j n hs hτ => by
      obtain ⟨j', m, hr, ha, hu⟩ := X.full j n a
      apply hx
      rw [← hs, ← hu, ← ha]
      exact hin j' m x (by rw [hr]; exact hτ)
    exact (tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Filter.Eventually.of_forall fun y => y.2⟩).eventually h
  · obtain ⟨j, z, hz, he⟩ := Set.mem_iUnion.mp hm
    obtain ⟨n, x, hx, h1, h3, h5⟩ := pair_tile D T H h4 X j (band_sub hz)
    have he' : cross D T ρ y = lift D T (H (r j)) (i j) (s j) z := he.symm
    rw [← cross_cross D T X.edge X.inv y, he', h1, cross_place D T X.edge]
    have hτ : τ (r j) x.1 ∈ Set.Icc 8 9 := by rw [hx]; exact hz
    rcases X.core j n x.1 x.2 hτ with h | h
    · rw [h, ← h3]
      exact Set.mem_iUnion.mpr ⟨e j, z, hz, rfl⟩
    · rw [h, ← h5]
      refine Set.mem_iUnion.mpr ⟨e j, -z, ?_, rfl⟩
      change 8 ≤ normSq (-z) ∧ normSq (-z) ≤ 9
      rw [normSq_neg]
      exact hz
  · obtain ⟨n, x, hx, h1, h3, -⟩ := pair_tile D T H h4 X j hz
    change cross D T ρ (lift D T (H (r j)) (i j) (s j) z) =
      lift D T (H (r (e j))) (i (e j)) (s (e j)) z
    rw [h1, cross_place D T X.edge, h3,
      X.outer j n x.1 x.2 (by rw [hx]; exact h9) (by rw [hx]; exact hz.2)]
  · obtain ⟨n, x, hx, h1, -, h5⟩ := pair_tile D T H h4 X j hz
    change cross D T ρ (lift D T (H (r j)) (i j) (s j) z) =
      lift D T (H (r (e j))) (i (e j)) (s (e j)) (-z)
    rw [h1, cross_place D T X.edge, h5,
      X.inner j n x.1 x.2 (by rw [hx]; exact hz.1) (by rw [hx]; exact h8)]

end Family

end Cross

section Nested

open Helper6.Polygon Helper6.Chart
open scoped Topology

variable {C S : Type} [Fintype C] [TopologicalSpace S] [DiscreteTopology S]
  {l : C → Plane → ℝ} {t : C → S → S} {ρ ρ' : S → Plane → S}

theorem cross_comm (D : Regular l) (T : Laws l t) (hρ : Edge l t ρ) (hρ' : Edge l t ρ')
    (h : ∀ x ∈ region l, ∀ s, ρ (ρ' s x) x = ρ' (ρ s x) x) (y : (D.core T).TotalSpace) :
    cross D T ρ (cross D T ρ' y) = cross D T ρ' (cross D T ρ y) := by
  obtain ⟨i, s, x, rfl⟩ := D.place_surj T y
  rw [cross_place D T hρ', cross_place D T hρ, cross_place D T hρ, cross_place D T hρ',
    h x.1 x.2]

section Spread

variable {α β : C} {A B : ℝ → Plane} {P Q : ℝ → ℝ} {τ : Plane → ℝ}

omit [Fintype C] [TopologicalSpace S] [DiscreteTopology S] in
/-- A sheet permutation constant along a chord of the ribbon is known on all eight sheets of the ribbon
as soon as it is known on the starting sheet. -/
theorem spread (H : Strip l α β A B P Q τ) (hρ : Edge l t ρ) {s u : S}
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s)
    (g4 : t α (t β (t α (t β (t α (t β (t α (t β u))))))) = u) {m : ℤ} (hm : m % 2 = 0)
    {v : ℝ} (hv : v ∈ span)
    (flat : ∀ n, ∀ x ∈ region l, ∀ y ∈ region l, τ x = v → τ y = v →
      ρ (sheets (t α) (t β) s n) x = ρ (sheets (t α) (t β) s n) y)
    (h0 : ∀ x ∈ region l, τ x = v → ρ s x = sheets (t α) (t β) u m) (n : ℤ) :
    ∀ x ∈ region l, τ x = v → ρ (sheets (t α) (t β) s n) x = sheets (t α) (t β) u (n + m) := by
  have key : ∀ n : ℕ, ∀ x ∈ region l, τ x = v →
      ρ (sheets (t α) (t β) s n) x = sheets (t α) (t β) u (n + m) := by
    intro n
    induction n with
    | zero =>
      intro x hx hτ
      have h : sheets (t α) (t β) s ((0 : ℕ) : ℤ) = s := by simp [sheets]
      rw [h, h0 x hx hτ]
      simp
    | succ n ih =>
      intro x hx hτ
      have hy : ∃ y ∈ region l, τ y = v ∧ l (wall α β n) y = 0 := by
        have hr : ∀ w ∈ Set.Icc (0:ℝ) 1, seg A B v w ∈ region l := by
          intro w hw c
          by_cases h1 : c = α
          · rw [h1, H.atA v hv w hw]
            exact mul_nonneg hw.1 (H.pos_P v hv).le
          by_cases h2 : c = β
          · rw [h2, H.atB v hv w hw]
            exact mul_nonneg (by linarith [hw.2]) (H.pos_Q v hv).le
          exact (H.rest v hv w hw c h1 h2).le
        unfold wall
        split_ifs
        · have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
          exact ⟨_, hr 1 h1, H.height v hv 1 h1, by rw [H.atB v hv 1 h1]; ring⟩
        · have h1 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
          exact ⟨_, hr 0 h1, H.height v hv 0 h1, by rw [H.atA v hv 0 h1]; ring⟩
      obtain ⟨y, hy, hyτ, hl⟩ := hy
      have hw : wall α β ((n : ℤ) + m) = wall α β n := by
        unfold wall
        rw [show ((n : ℤ) + m) % 2 = (n : ℤ) % 2 by omega]
      rw [flat _ x hx y hy hτ hyτ, Nat.cast_succ, sheets_succ h4, hρ y hy _ _ hl, ih y hy hyτ,
        show (n : ℤ) + 1 + m = n + m + 1 by ring, sheets_succ g4, hw]
  intro x hx hτ
  have h := key (n % 8).toNat x hx hτ
  rw [Int.toNat_of_nonneg (by omega)] at h
  have h1 := sheets_eight (t α) (t β) s (n % 8) (n / 8)
  have h2 := sheets_eight (t α) (t β) u (n % 8 + m) (n / 8)
  rw [show n % 8 + n / 8 * 8 = n by omega] at h1
  rw [show n % 8 + m + n / 8 * 8 = n + m by omega] at h2
  rw [h1, h2, h]

end Spread

section Families

variable {J R : Type*} {α β : R → C} {A B : R → ℝ → Plane} {p q : R → ℝ → ℝ} {τ : R → Plane → ℝ}
  {r : J → R} {i : J → C → Bool} {s : J → S} {e : J → J}

omit [Fintype C] [TopologicalSpace S] [DiscreteTopology S] in
/-- The hypotheses of a crossing from the values on the starting sheets only: T outside, K inside,
one of the two on each chord of the core. -/
theorem crossing_of_start (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a))
    (h4 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j))
      (t (α (r j)) (t (β (r j)) (s j)))))))) = s j)
    (back : ∀ j, e (e j) = j) (same : ∀ j, r (e j) = r j) (bits : ∀ j, i (e j) = i j)
    (edge : Edge l t ρ) (inv : ∀ x ∈ region l, ∀ s, ρ (ρ s x) x = s)
    (flat : ∀ j n, ∀ x ∈ region l, ∀ y ∈ region l, τ (r j) x ∈ span → τ (r j) y = τ (r j) x →
      ρ (sheets (t (α (r j))) (t (β (r j))) (s j) n) x =
        ρ (sheets (t (α (r j))) (t (β (r j))) (s j) n) y)
    (outer : ∀ j, ∀ x ∈ region l, 9 < τ (r j) x → τ (r j) x < 10 → ρ (s j) x = s (e j))
    (inner : ∀ j, ∀ x ∈ region l, 7 < τ (r j) x → τ (r j) x < 8 →
      ρ (s j) x = t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (s (e j))))))
    (core : ∀ j, ∀ x ∈ region l, τ (r j) x ∈ Set.Icc 8 9 → ρ (s j) x = s (e j) ∨
      ρ (s j) x = t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (s (e j))))))
    (loc : ∀ u, ∀ x ∈ region l,
      (∀ j n, sheets (t (α (r j))) (t (β (r j))) (s j) n = u → τ (r j) x ∉ Set.Icc 8 9) →
        ∀ᶠ y in 𝓝[region l] x, ρ u y = ρ u x)
    (full : ∀ j n a, ∃ j' m, r j' = r j ∧ signs (α (r j')) (β (r j')) (i j') m = a ∧
      sheets (t (α (r j'))) (t (β (r j'))) (s j') m =
        sheets (t (α (r j))) (t (β (r j))) (s j) n) :
    Crossing l t α β τ r i s e ρ := by
  have g4 := fun j => h4 (e j)
  simp only [same] at g4
  have z0 : ∀ (a b : S → S) (u : S), sheets a b u 0 = u := fun a b u => by simp [sheets]
  have z4 : ∀ (a b : S → S) (u : S), sheets a b u 4 = a (b (a (b u))) := fun a b u => by
    simp [sheets]
  have go : ∀ j n, ∀ x ∈ region l, τ (r j) x ∈ span → ∀ m : ℤ, m % 2 = 0 →
      ρ (s j) x = sheets (t (α (r j))) (t (β (r j))) (s (e j)) m →
      ρ (sheets (t (α (r j))) (t (β (r j))) (s j) n) x =
        sheets (t (α (r j))) (t (β (r j))) (s (e j)) (n + m) := by
    intro j n x hx hs m hm h
    refine spread (H (r j)) edge (h4 j) (g4 j) hm hs (fun n y hy w hw h1 h2 => ?_)
      (fun y hy h1 => ?_) n x hx rfl
    · exact flat j n y hy w hw (by rw [h1]; exact hs) (h2.trans h1.symm)
    · have h3 := flat j 0 y hy x hx (by rw [h1]; exact hs) h1.symm
      rw [z0] at h3
      exact h3.trans h
  have go0 : ∀ j n, ∀ x ∈ region l, τ (r j) x ∈ span → ρ (s j) x = s (e j) →
      ρ (sheets (t (α (r j))) (t (β (r j))) (s j) n) x =
        sheets (t (α (r j))) (t (β (r j))) (s (e j)) n := by
    intro j n x hx hs h
    have h1 := go j n x hx hs 0 (by norm_num) (h.trans (z0 _ _ _).symm)
    rwa [add_zero] at h1
  refine ⟨back, same, bits, edge, inv, fun j n x hx h1 h2 => ?_, fun j n x hx h1 h2 => ?_,
    fun j n x hx h => ?_, loc, full⟩
  · exact go0 j n x hx ⟨by linarith, h2⟩ (outer j x hx h1 h2)
  · exact go j n x hx ⟨h1, by linarith⟩ 4 (by norm_num) ((inner j x hx h1 h2).trans (z4 _ _ _).symm)
  · have hs : τ (r j) x ∈ span := ⟨by linarith [h.1], by linarith [h.2]⟩
    exact (core j x hx h).imp (go0 j n x hx hs)
      fun h3 => go j n x hx hs 4 (by norm_num) (h3.trans (z4 _ _ _).symm)

/-- Item 4. A sheet permutation ρ' constant on each ribbon of ρ carries these ribbons, with a phase
shift by 0 or 4. The permutation f of the ribbons must preserve the signs σ. -/
theorem carried [Finite S] (D : Regular l) (T : Laws l t)
    (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a))
    (h2 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (s j)))) ≠ s j)
    (h4 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j))
      (t (α (r j)) (t (β (r j)) (s j)))))))) = s j)
    (hd : ∀ j k y, y ∈ (chart D T (H (r j)) (i j) (s j) (h2 j) (h4 j)).source →
      y ∈ (chart D T (H (r k)) (i k) (s k) (h2 k) (h4 k)).source → j = k)
    {σ : J → ℝ} (hρ : Edge l t ρ') (f : J → J) (b : J → Bool)
    (hr : ∀ j, r (f j) = r j) (hi : ∀ j, i (f j) = i j) (hf : ∀ j, f (e j) = e (f j))
    (hb : ∀ j, b (e j) = b j) (hσ : ∀ j, σ (f j) = σ j)
    (hv : ∀ j n, ∀ x ∈ region l, τ (r j) x ∈ Set.Icc 8 9 →
      ρ' (sheets (t (α (r j))) (t (β (r j))) (s j) n) x =
        sheets (t (α (r j))) (t (β (r j))) (s (f j)) (n + if b j then 4 else 0)) :
    Carried (frame D T (fun j => H (r j)) i s h2 h4 hd) e σ (cross D T ρ') := by
  have main : ∀ j, ∀ z ∈ Ribbon.band, cross D T ρ' (lift D T (H (r j)) (i j) (s j) z) =
      lift D T (H (r (f j))) (i (f j)) (s (f j)) ((if b j then -1 else 1) * z) := by
    intro j z hz
    obtain ⟨n, x, hx, h⟩ := lift_tile D T (H (r j)) (band_sub hz)
    have g4 := h4 (f j)
    rw [hr] at g4
    rw [(h _ _ (h4 j)).1, cross_place D T hρ, hv j n x.1 x.2 (by rw [hx]; exact hz), hr, hi]
    cases b j
    · simpa using (h (i j) (s (f j)) g4).1.symm
    · simpa using (h (i j) (s (f j)) g4).2.symm
  intro j
  refine ⟨f j, if b j then -1 else 1, ?_, hσ j, fun z hz => ⟨main j z hz, ?_⟩⟩
  · cases b j <;> simp
  · have h := main (e j) z hz
    rw [hb, hf] at h
    exact h

/-- Bands over disjoint cores of the polygon are disjoint. -/
theorem apart [Finite S] {J' R' : Type*} {α' β' : R' → C} {A' B' : R' → ℝ → Plane}
    {p' q' : R' → ℝ → ℝ} {τ' : R' → Plane → ℝ} {r' : J' → R'} {i' : J' → C → Bool} {s' : J' → S}
    (D : Regular l) (T : Laws l t)
    (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a))
    (H' : ∀ a, Strip l (α' a) (β' a) (A' a) (B' a) (p' a) (q' a) (τ' a))
    (h2 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (s j)))) ≠ s j)
    (h4 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j))
      (t (α (r j)) (t (β (r j)) (s j)))))))) = s j)
    (hd : ∀ j k y, y ∈ (chart D T (H (r j)) (i j) (s j) (h2 j) (h4 j)).source →
      y ∈ (chart D T (H (r k)) (i k) (s k) (h2 k) (h4 k)).source → j = k)
    (h2' : ∀ j, t (α' (r' j)) (t (β' (r' j)) (t (α' (r' j)) (t (β' (r' j)) (s' j)))) ≠ s' j)
    (h4' : ∀ j, t (α' (r' j)) (t (β' (r' j)) (t (α' (r' j)) (t (β' (r' j)) (t (α' (r' j))
      (t (β' (r' j)) (t (α' (r' j)) (t (β' (r' j)) (s' j)))))))) = s' j)
    (hd' : ∀ j k y, y ∈ (chart D T (H' (r' j)) (i' j) (s' j) (h2' j) (h4' j)).source →
      y ∈ (chart D T (H' (r' k)) (i' k) (s' k) (h2' k) (h4' k)).source → j = k)
    (h : ∀ a a', ∀ x ∈ region l, τ a x ∈ Set.Icc 8 9 → τ' a' x ∉ Set.Icc 8 9) :
    Disjoint (locus (frame D T (fun j => H (r j)) i s h2 h4 hd))
      (locus (frame D T (fun j => H' (r' j)) i' s' h2' h4' hd')) := by
  rw [Set.disjoint_left]
  intro y hy hy'
  obtain ⟨j, z, hz, he⟩ := Set.mem_iUnion.mp hy
  obtain ⟨j', z', hz', he'⟩ := Set.mem_iUnion.mp hy'
  obtain ⟨n, x, hx, h5⟩ := lift_tile D T (H (r j)) (band_sub hz)
  obtain ⟨n', x', hx', h5'⟩ := lift_tile D T (H' (r' j')) (band_sub hz')
  have h6 := (h5 _ _ (h4 j)).1.symm.trans ((he.trans he'.symm).trans (h5' _ _ (h4' j')).1)
  obtain ⟨rfl, -, -⟩ := (D.place_eq T).mp h6
  exact h _ _ x.1 x.2 (by rw [hx]; exact hz) (by rw [hx']; exact hz')

end Families

end Nested

section Obstruction

variable {J K E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace F] [ChartedSpace E F]

theorem rot_differ : ∃ z ∈ Ribbon.band, rot 1 z ≠ rot (-1) z := by
  have hr : (0:ℝ) ≤ 17 / 2 := by norm_num
  have hz : normSq ((Real.sqrt (17 / 2) : ℝ) : ℂ) = 17 / 2 := by
    rw [normSq_ofReal, Real.mul_self_sqrt hr]
  refine ⟨((Real.sqrt (17 / 2) : ℝ) : ℂ), ?_, fun h => ?_⟩
  · change 8 ≤ normSq _ ∧ normSq _ ≤ 9
    rw [hz]
    norm_num
  have h0 : ((Real.sqrt (17 / 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : 0 < lm ((Real.sqrt (17 / 2) : ℝ) : ℂ) := by
    unfold lm
    rw [hz]
    exact Real.smoothTransition.pos_of_pos (by norm_num)
  have h2 : lm ((Real.sqrt (17 / 2) : ℝ) : ℂ) < 1 := by
    unfold lm
    rw [hz]
    exact Real.smoothTransition.lt_one_of_lt_one (by norm_num)
  generalize ((Real.sqrt (17 / 2) : ℝ) : ℂ) = z at *
  have h3 : ro (1 * (Real.pi * lm z)) = ro (-1 * (Real.pi * lm z)) := by
    unfold rot at h
    exact mul_right_cancel₀ h0 h
  unfold ro at h3
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h3
  have h4 := congrArg Complex.im hn
  simp at h4
  have h5 : lm z = n := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  rw [h5] at h1 h2
  have h6 : (0:ℤ) < n := by exact_mod_cast h1
  have h7 : n < (1:ℤ) := by exact_mod_cast h2
  omega

/-- The sign condition in Carried is necessary: if the involutions commute and the other wall
carries ribbon j to ribbon i (and e j to e i), then the signs of i and j agree. -/
theorem sign_needed {P : Frame J E F annulus} {e : J → J} {σ : J → ℝ} {h b : F → F}
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hi : ∀ j, ∀ z ∈ annulus, h ((P.E j).symm z) = (P.E (e j)).symm (rot (σ j) z))
    {i j : J} {a : ℂ} (ha : normSq a = 1)
    (hb : ∀ z ∈ Ribbon.band, b ((P.E j).symm z) = (P.E i).symm (a * z) ∧
      b ((P.E (e j)).symm z) = (P.E (e i)).symm (a * z))
    (hc : Function.Commute b h) : σ i = σ j := by
  obtain ⟨z, hz, hne⟩ := rot_differ
  have h1 := hc ((P.E j).symm z)
  have hw := (band_rot (σ j) z).mpr hz
  rw [hi j z (band_sub hz), (hb _ hw).2, (hb _ hz).1, hi i _ (band_sub (band_mul ha hz)),
    rot_unit _ ha] at h1
  have h2 := congrArg (P.E (e i)) h1
  rw [(P.symm_source _ (band_sub (band_mul ha hw))).2,
    (P.symm_source _ (band_sub (band_mul ha ((band_rot (σ i) z).mpr hz)))).2] at h2
  have h3 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have h4 := mul_left_cancel₀ h3 h2
  rcases hσ i with h5 | h5 <;> rcases hσ j with h6 | h6 <;> rw [h5, h6] at h4
  · rw [h5, h6]
  · exact (hne h4.symm).elim
  · exact (hne h4).elim
  · rw [h5, h6]

end Obstruction

section Bits

open Helper6.Polygon Helper6.Chart
open scoped Topology

variable {C S W : Type} {l : C → Plane → ℝ} {t : C → S → S}

/-- One sign bit for every wall, untouched by the edges. -/
def bitAct (W : Type) (t : C → S → S) (c : C) (v : S × (W → Bool)) : S × (W → Bool) :=
  (t c v.1, v.2)

open Classical in
def flip (c : W) (b : W → Bool) : W → Bool := Function.update b c (!b c)

def bitMap (ρ : S → Plane → S) (c : W) (v : S × (W → Bool)) (x : Plane) : S × (W → Bool) :=
  (ρ v.1 x, flip c v.2)

def bitSign (c : W) (b : W → Bool) : ℝ := if b c then 1 else -1

theorem bitSign_one (c : W) (b : W → Bool) : bitSign c b = 1 ∨ bitSign c b = -1 := by
  unfold bitSign
  cases b c <;> simp

theorem flip_flip (c : W) (b : W → Bool) : flip c (flip c b) = b := by
  classical
  simp [flip]

theorem flip_comm {c d : W} (h : c ≠ d) (b : W → Bool) : flip c (flip d b) = flip d (flip c b) := by
  classical
  simp only [flip, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h.symm _ _ _

theorem bitSign_flip (c : W) (b : W → Bool) : bitSign c (flip c b) = -bitSign c b := by
  classical
  unfold bitSign flip
  rw [Function.update_self]
  cases b c <;> simp

theorem bitSign_other {c d : W} (h : c ≠ d) (b : W → Bool) : bitSign c (flip d b) = bitSign c b := by
  have h1 : flip d b c = b c := by
    classical
    unfold flip
    exact Function.update_of_ne h _ _
  unfold bitSign
  rw [h1]

theorem bit_laws (T : Laws l t) : Laws l (bitAct W t) :=
  ⟨fun c v => Prod.ext (T.inv c v.1) rfl,
    fun x hx c d hc hd v => Prod.ext (T.comm x hx c d hc hd v.1) rfl⟩

theorem bit_sheets (α β : C) (u : S) (b : W → Bool) (n : ℤ) :
    sheets (bitAct W t α) (bitAct W t β) (u, b) n = (sheets (t α) (t β) u n, b) := by
  unfold sheets
  split_ifs <;> rfl

theorem bit_edge {ρ : S → Plane → S} (hρ : Edge l t ρ) (c : W) :
    Edge l (bitAct W t) (bitMap ρ c) :=
  fun x hx a v ha => Prod.ext (hρ x hx a v.1 ha) rfl

theorem bit_comm {ρ ρ' : S → Plane → S} {c d : W} (hcd : c ≠ d)
    (h : ∀ x ∈ region l, ∀ s, ρ (ρ' s x) x = ρ' (ρ s x) x) :
    ∀ x ∈ region l, ∀ v, bitMap ρ c (bitMap ρ' d v x) x = bitMap ρ' d (bitMap ρ c v x) x :=
  fun x hx v => Prod.ext (h x hx v.1) (flip_comm hcd v.2)

variable {J R : Type*} {α β : R → C} {τ : R → Plane → ℝ}
  {r : J → R} {i : J → C → Bool} {s : J → S} {e : J → J}

/-- A crossing remains one after adding a sign bit for every wall. The ribbon signs bitSign c then
satisfy both sign conditions: changed by the wall c, kept by all other walls. -/
theorem bit_crossing {ρ : S → Plane → S} (X : Crossing l t α β τ r i s e ρ) (c : W) :
    Crossing l (bitAct W t) α β τ (fun v : J × (W → Bool) => r v.1) (fun v => i v.1)
      (fun v => (s v.1, v.2)) (fun v => (e v.1, flip c v.2)) (bitMap ρ c) := by
  refine ⟨fun v => Prod.ext (X.back v.1) (flip_flip c v.2), fun v => X.same v.1,
    fun v => X.bits v.1, bit_edge X.edge c,
    fun x hx v => Prod.ext (X.inv x hx v.1) (flip_flip c v.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro v n x hx h1 h2
    simp only [bit_sheets]
    exact Prod.ext (X.outer v.1 n x hx h1 h2) rfl
  · intro v n x hx h1 h2
    simp only [bit_sheets]
    exact Prod.ext (X.inner v.1 n x hx h1 h2) rfl
  · intro v n x hx h
    simp only [bit_sheets]
    exact (X.core v.1 n x hx h).imp (fun h => Prod.ext h rfl) fun h => Prod.ext h rfl
  · intro u x hx h
    refine (X.loc u.1 x hx fun j n hj => ?_).mono fun y hy => Prod.ext hy rfl
    refine h (j, u.2) n ?_
    simp only [bit_sheets]
    exact Prod.ext hj rfl
  · intro v n a
    obtain ⟨j', m, h1, h2, h3⟩ := X.full v.1 n a
    refine ⟨(j', v.2), m, h1, h2, ?_⟩
    simp only [bit_sheets]
    exact Prod.ext h3 rfl

theorem bit_two {a b : C} {u : S} (h : t a (t b (t a (t b u))) ≠ u) (v : W → Bool) :
    bitAct W t a (bitAct W t b (bitAct W t a (bitAct W t b (u, v)))) ≠ (u, v) :=
  fun h' => h (congrArg Prod.fst h')

theorem bit_four {a b : C} {u : S}
    (h : t a (t b (t a (t b (t a (t b (t a (t b u))))))) = u) (v : W → Bool) :
    bitAct W t a (bitAct W t b (bitAct W t a (bitAct W t b (bitAct W t a (bitAct W t b
      (bitAct W t a (bitAct W t b (u, v)))))))) = (u, v) := Prod.ext h rfl

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] [Finite W]

theorem bit_change (T : Laws l t) (a b : C → Bool) (v : S × (W → Bool)) :
    change (bit_laws (W := W) T).action a b v = (change T.action a b v.1, v.2) := by
  have aux : ∀ L : List C, ∀ v : S × (W → Bool),
      (L.map (factor (bit_laws (W := W) T).action a b)).prod v =
        ((L.map (factor T.action a b)).prod v.1, v.2) := by
    intro L
    induction L with
    | nil => intro v; simp
    | cons c L ih =>
      intro v
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Homeomorph.mul_apply,
        Homeomorph.mul_apply, ih]
      unfold factor
      split_ifs <;> rfl
  exact aux _ v

/-- The ribbon charts stay disjoint after adding the sign bits. -/
theorem bit_disjoint {A B : R → ℝ → Plane} {p q : R → ℝ → ℝ} (D : Regular l) (T : Laws l t)
    (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a))
    (h2 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (s j)))) ≠ s j)
    (h4 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j))
      (t (α (r j)) (t (β (r j)) (s j)))))))) = s j)
    (hd : ∀ j k y, y ∈ (chart D T (H (r j)) (i j) (s j) (h2 j) (h4 j)).source →
      y ∈ (chart D T (H (r k)) (i k) (s k) (h2 k) (h4 k)).source → j = k)
    (v w : J × (W → Bool)) (y : (D.core (bit_laws (W := W) T)).TotalSpace)
    (hv : y ∈ (chart D (bit_laws T) (H (r v.1)) (i v.1) (s v.1, v.2) (bit_two (h2 v.1) v.2)
      (bit_four (h4 v.1) v.2)).source)
    (hw : y ∈ (chart D (bit_laws T) (H (r w.1)) (i w.1) (s w.1, w.2) (bit_two (h2 w.1) w.2)
      (bit_four (h4 w.1) w.2)).source) : v = w := by
  rw [chart_source] at hv hw
  obtain ⟨n, x, hx, rfl⟩ := hv
  obtain ⟨m, x', hx', he⟩ := hw
  rw [bit_sheets, bit_sheets] at he
  obtain ⟨rfl, h5, h6⟩ := (D.place_eq _).mp he
  rw [bit_change T] at h6
  obtain ⟨h7, h8⟩ := Prod.mk.inj h6
  have h9 := (D.place_eq T).mpr ⟨rfl, h5, h7⟩
  refine Prod.ext (hd v.1 w.1 (D.place T (signs (α (r v.1)) (β (r v.1)) (i v.1) n)
    (sheets (t (α (r v.1))) (t (β (r v.1))) (s v.1) n) x) ?_ ?_) h8
  · rw [chart_source]
    exact ⟨n, x, hx, rfl⟩
  · rw [chart_source]
    exact ⟨m, x, hx', h9⟩

end Bits

section Assembly

open Helper6.Polygon Helper6.Chart
open scoped Topology

variable {C S W : Type} [Fintype C] [TopologicalSpace S] [DiscreteTopology S] [Finite S]
  {l : C → Plane → ℝ} {t : C → S → S}

/-- The ribbons of one wall: strips indexed by R, ribbon j over the strip r j. -/
structure Ribbons (D : Regular l) (T : Laws l t) where
  J : Type
  R : Type
  finite : Finite J
  α : R → C
  β : R → C
  A : R → ℝ → Plane
  B : R → ℝ → Plane
  p : R → ℝ → ℝ
  q : R → ℝ → ℝ
  τ : R → Plane → ℝ
  H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a)
  r : J → R
  i : J → C → Bool
  s : J → S
  h2 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (s j)))) ≠ s j
  h4 : ∀ j, t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j)) (t (α (r j)) (t (β (r j))
    (t (α (r j)) (t (β (r j)) (s j)))))))) = s j
  hd : ∀ j k y, y ∈ (chart D T (H (r j)) (i j) (s j) (h2 j) (h4 j)).source →
    y ∈ (chart D T (H (r k)) (i k) (s k) (h2 k) (h4 k)).source → j = k

def Ribbons.frame {D : Regular l} {T : Laws l t} (K : Ribbons D T) :
    Frame K.J (Model 2) (D.surface T).Carrier annulus :=
  Chart.frame D T (fun j => K.H (K.r j)) K.i K.s K.h2 K.h4 K.hd

/-- The same ribbons with one sign bit for every wall. -/
def Ribbons.bits (W : Type) [Finite W] {D : Regular l} {T : Laws l t} (K : Ribbons D T) :
    Ribbons D (bit_laws (W := W) T) where
  J := K.J × (W → Bool)
  R := K.R
  finite := have := K.finite; inferInstance
  α := K.α
  β := K.β
  A := K.A
  B := K.B
  p := K.p
  q := K.q
  τ := K.τ
  H := K.H
  r v := K.r v.1
  i v := K.i v.1
  s v := (K.s v.1, v.2)
  h2 v := bit_two (K.h2 v.1) v.2
  h4 v := bit_four (K.h4 v.1) v.2
  hd := bit_disjoint D T K.H K.h2 K.h4 K.hd

/-- All wall involutions at once, from hypotheses on the sheet permutations ρ c only. For c ≠ d the
sheet permutation ρ d is constant on every ribbon j of c, which it carries to the ribbon f c d j, up to
a phase shift by four if b c d j is true. -/
theorem walls [Finite W] {D : Regular l} {T : Laws l t} (K : W → Ribbons D T)
    (rel : W → W → Prop) (hsym : ∀ c d, rel c d → rel d c) (hne : ∀ c d, rel c d → c ≠ d)
    (e : ∀ c, (K c).J → (K c).J) (ρ : W → S → Plane → S)
    (X : ∀ c, Crossing l t (K c).α (K c).β (K c).τ (K c).r (K c).i (K c).s (e c) (ρ c))
    (comm : ∀ c d, rel c d → ∀ x ∈ region l, ∀ s, ρ c (ρ d s x) x = ρ d (ρ c s x) x)
    (cores : ∀ c d, rel c d → ∀ a a', ∀ x ∈ region l,
      (K c).τ a x ∈ Set.Icc 8 9 → (K d).τ a' x ∉ Set.Icc 8 9)
    (f : ∀ c, W → (K c).J → (K c).J) (b : ∀ c, W → (K c).J → Bool)
    (hr : ∀ c d, rel c d → ∀ j, (K c).r (f c d j) = (K c).r j)
    (hi : ∀ c d, rel c d → ∀ j, (K c).i (f c d j) = (K c).i j)
    (hf : ∀ c d, rel c d → ∀ j, f c d (e c j) = e c (f c d j))
    (hb : ∀ c d, rel c d → ∀ j, b c d (e c j) = b c d j)
    (hv : ∀ c d, rel c d → ∀ j n, ∀ x ∈ region l, (K c).τ ((K c).r j) x ∈ Set.Icc 8 9 →
      ρ d (sheets (t ((K c).α ((K c).r j))) (t ((K c).β ((K c).r j))) ((K c).s j) n) x =
        sheets (t ((K c).α ((K c).r j))) (t ((K c).β ((K c).r j))) ((K c).s (f c d j))
          (n + if b c d j then 4 else 0)) :
    ∃ h : W → (D.surface (bit_laws (W := W) T)).Carrier ≃ₜ
        (D.surface (bit_laws (W := W) T)).Carrier,
      (∀ c, h c * h c = 1) ∧ (∀ c d, rel c d → Commute (h c) (h d)) ∧
      (∀ c, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (h c)) ∧
      (∀ c, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (h c).symm) ∧
      (∀ c j v, ∀ z ∈ annulus, h c ((((K c).bits W).frame.E (j, v)).symm z) =
        (((K c).bits W).frame.E (e c j, flip c v)).symm (rot (bitSign c v) z)) ∧
      ∀ c i s v x, D.place (bit_laws (W := W) T) i (s, v) x ∉ locus ((K c).bits W).frame →
        h c (D.place (bit_laws (W := W) T) i (s, v) x) =
          D.place (bit_laws (W := W) T) i (ρ c s x.1, flip c v) x := by
  have := (D.surface (bit_laws (W := W) T)).hausdorff
  have hJ : ∀ c, Finite ((K c).bits W).J := fun c => ((K c).bits W).finite
  have hE : ∀ c, Edge l (bitAct W t) (bitMap (ρ c) c) := fun c => bit_edge (X c).edge c
  obtain ⟨h, h1, h2, h3, h4, h5, h6⟩ := family
    (P := fun c => ((K c).bits W).frame)
    (e := fun c (v : (K c).J × (W → Bool)) => (e c v.1, flip c v.2))
    (σ := fun c (v : (K c).J × (W → Bool)) => bitSign c v.2)
    (k := fun c => cross D (bit_laws (W := W) T) (bitMap (ρ c) c))
    rel hsym
    (fun c => exterior D (bit_laws (W := W) T) ((K c).bits W).H ((K c).bits W).h2
      ((K c).bits W).h4 ((K c).bits W).hd (bit_crossing (X c) c)
      (fun v => bitSign_one c v.2) fun v => bitSign_flip c v.2)
    (fun c d hcd => apart D (bit_laws (W := W) T) ((K c).bits W).H ((K d).bits W).H _ _ _ _ _ _
      (cores c d hcd))
    (fun c d hcd => carried D (bit_laws (W := W) T) ((K c).bits W).H ((K c).bits W).h2
      ((K c).bits W).h4 ((K c).bits W).hd (hE d) (fun v => (f c d v.1, flip d v.2))
      (fun v => b c d v.1) (fun v => hr c d hcd v.1) (fun v => hi c d hcd v.1)
      (fun v => Prod.ext (hf c d hcd v.1) (flip_comm (hne c d hcd).symm v.2)) (fun v => hb c d hcd v.1)
      (fun v => bitSign_other (hne c d hcd) v.2) fun v n x hx hτ => by
        change bitMap (ρ d) d (sheets (bitAct W t _) (bitAct W t _) ((K c).s v.1, v.2) n) x =
          sheets (bitAct W t _) (bitAct W t _) ((K c).s (f c d v.1), flip d v.2) _
        rw [bit_sheets, bit_sheets]
        exact Prod.ext (hv c d hcd v.1 n x hx hτ) rfl)
    (fun c d hcd y => cross_comm D (bit_laws (W := W) T) (hE c) (hE d)
      (bit_comm (hne c d hcd) (comm c d hcd)) y)
  exact ⟨h, h1, h2, h3, h4, fun c j v z hz => h5 c (j, v) z hz, fun c i s v x hx =>
    (h6 c _ hx).trans (cross_place D (bit_laws (W := W) T) (hE c) i (s, v) x)⟩

end Assembly

section Starts

open Helper6.Polygon Helper6.Chart
open scoped Topology

variable {C S : Type} [Fintype C] [TopologicalSpace S] [DiscreteTopology S]
  {l : C → Plane → ℝ} {t : C → S → S}

section One

variable {α β : C} {A B : ℝ → Plane} {P Q : ℝ → ℝ} {τ : Plane → ℝ}

/-- If two sign patterns of a ribbon meet at x, the tile can be read with the second pattern. -/
theorem reread (D : Regular l) (T : Laws l t) (H : Strip l α β A B P Q τ) (i : C → Bool) {s : S}
    (h4 : t α (t β (t α (t β (t α (t β (t α (t β s))))))) = s) {n m : ℤ} {x : region l}
    (hx : τ x.1 ∈ span)
    (hα : signs α β i n α ≠ signs α β i m α → l α x.1 = 0)
    (hβ : signs α β i n β ≠ signs α β i m β → l β x.1 = 0) :
    ∃ n' : ℤ, n' % 4 = m % 4 ∧ D.place T (signs α β i n) (sheets (t α) (t β) s n) x =
      D.place T (signs α β i n') (sheets (t α) (t β) s n') x := by
  have up : ∀ k : ℤ, l (wall α β k) x.1 = 0 →
      D.place T (signs α β i k) (sheets (t α) (t β) s k) x =
        D.place T (signs α β i (k + 1)) (sheets (t α) (t β) s (k + 1)) x := fun k hk => by
    rw [signs_succ H.ne, sheets_succ h4]
    exact wall_place D T _ _ hk
  have down : ∀ k : ℤ, l (wall α β (k - 1)) x.1 = 0 →
      D.place T (signs α β i k) (sheets (t α) (t β) s k) x =
        D.place T (signs α β i (k - 1)) (sheets (t α) (t β) s (k - 1)) x := fun k hk => by
    have h := up (k - 1) hk
    rw [sub_add_cancel] at h
    exact h.symm
  have hno : ¬ (l α x.1 = 0 ∧ l β x.1 = 0) := by
    rintro ⟨h1, h2⟩
    obtain ⟨u, hu, he⟩ := H.cover x.1 x.2 hx
    rw [he, H.atA _ hx u hu] at h1
    rw [he, H.atB _ hx u hu] at h2
    have h3 := (mul_eq_zero.mp h1).resolve_right (H.pos_P _ hx).ne'
    have h5 := (mul_eq_zero.mp h2).resolve_right (H.pos_Q _ hx).ne'
    linarith
  have hw0 : ∀ k : ℤ, k % 2 = 0 → wall α β k = β := fun k hk => if_pos hk
  have hw1 : ∀ k : ℤ, k % 2 = 1 → wall α β k = α := fun k hk => if_neg (by omega)
  have hsα : ∀ k : ℤ, signs α β i k α = decide (k % 4 = 0 ∨ k % 4 = 1) := fun k => by simp [signs]
  have hsβ : ∀ k : ℤ, signs α β i k β = decide (k % 4 = 0 ∨ k % 4 = 3) := fun k => by
    simp [signs, H.ne.symm]
  rw [hsα, hsα] at hα
  rw [hsβ, hsβ] at hβ
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  by_cases hnm : n % 4 = m % 4
  · exact ⟨n, hnm, rfl⟩
  by_cases h1 : m % 4 = (n + 1) % 4
  · refine ⟨n + 1, h1.symm, up n ?_⟩
    rcases hn with hn | hn | hn | hn
    · rw [hw0 n (by omega)]; exact hβ (by simp [hn, show m % 4 = 1 by omega])
    · rw [hw1 n (by omega)]; exact hα (by simp [hn, show m % 4 = 2 by omega])
    · rw [hw0 n (by omega)]; exact hβ (by simp [hn, show m % 4 = 3 by omega])
    · rw [hw1 n (by omega)]; exact hα (by simp [hn, show m % 4 = 0 by omega])
  by_cases h2 : m % 4 = (n - 1) % 4
  · refine ⟨n - 1, h2.symm, down n ?_⟩
    rcases hn with hn | hn | hn | hn
    · rw [hw1 (n - 1) (by omega)]; exact hα (by simp [hn, show m % 4 = 3 by omega])
    · rw [hw0 (n - 1) (by omega)]; exact hβ (by simp [hn, show m % 4 = 0 by omega])
    · rw [hw1 (n - 1) (by omega)]; exact hα (by simp [hn, show m % 4 = 1 by omega])
    · rw [hw0 (n - 1) (by omega)]; exact hβ (by simp [hn, show m % 4 = 2 by omega])
  · refine (hno ?_).elim
    rcases hn with hn | hn | hn | hn
    · exact ⟨hα (by simp [hn, show m % 4 = 2 by omega]), hβ (by simp [hn, show m % 4 = 2 by omega])⟩
    · exact ⟨hα (by simp [hn, show m % 4 = 3 by omega]), hβ (by simp [hn, show m % 4 = 3 by omega])⟩
    · exact ⟨hα (by simp [hn, show m % 4 = 0 by omega]), hβ (by simp [hn, show m % 4 = 0 by omega])⟩
    · exact ⟨hα (by simp [hn, show m % 4 = 1 by omega]), hβ (by simp [hn, show m % 4 = 1 by omega])⟩

end One

section All

variable {R : Type} {α β : R → C} {A B : R → ℝ → Plane} {p q : R → ℝ → ℝ} {τ : R → Plane → ℝ}

/-- The ribbons with starting sheets in the sets Z a. The irrelevant signs at α and β are true. -/
def Start (α β : R → C) (Z : R → Set S) : Type :=
  {v : R × (C → Bool) × S // v.2.1 (α v.1) = true ∧ v.2.1 (β v.1) = true ∧ v.2.2 ∈ Z v.1}

/-- The hypothesis hd: the strips are disjoint in the polygon and each tile (sign, sheet) occurs
for one starting sheet only. -/
theorem start_disjoint (D : Regular l) (T : Laws l t)
    (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a)) {Z : R → Set S}
    (h2 : ∀ a, ∀ s ∈ Z a, t (α a) (t (β a) (t (α a) (t (β a) s))) ≠ s)
    (h4 : ∀ a, ∀ s ∈ Z a, t (α a) (t (β a) (t (α a) (t (β a) (t (α a) (t (β a)
      (t (α a) (t (β a) s))))))) = s)
    (sep : ∀ a b, ∀ x ∈ region l, τ a x ∈ span → τ b x ∈ span →
      ∀ s ∈ Z a, ∀ u ∈ Z b, ∀ (n m : ℤ) (i j : C → Bool),
        (∀ o, i o ≠ j o → l o x = 0) →
        change T.action i j (sheets (t (α a)) (t (β a)) s n) = sheets (t (α b)) (t (β b)) u m →
        a = b)
    (uniq : ∀ a, ∀ s ∈ Z a, ∀ u ∈ Z a, ∀ n m : ℤ, n % 4 = m % 4 →
      sheets (t (α a)) (t (β a)) s n = sheets (t (α a)) (t (β a)) u m → s = u)
    (v w : Start α β Z) (y : (D.core T).TotalSpace)
    (hv : y ∈ (chart D T (H v.1.1) v.1.2.1 v.1.2.2 (h2 _ _ v.2.2.2) (h4 _ _ v.2.2.2)).source)
    (hw : y ∈ (chart D T (H w.1.1) w.1.2.1 w.1.2.2 (h2 _ _ w.2.2.2) (h4 _ _ w.2.2.2)).source) :
    v = w := by
  obtain ⟨⟨a, i, s⟩, hiα, hiβ, hs⟩ := v
  obtain ⟨⟨b, j, u⟩, hjα, hjβ, hu⟩ := w
  dsimp only at *
  rw [chart_source] at hv hw
  obtain ⟨n, x, hx, rfl⟩ := hv
  obtain ⟨m, x', hx', he⟩ := hw
  obtain ⟨hxx, h5, hvu⟩ := (D.place_eq T).mp he
  subst hxx
  obtain rfl := sep a b x.1 x.2 hx hx' s hs u hu n m _ _ h5 hvu
  have hij : i = j := by
    funext c
    by_cases h1 : c = α a
    · rw [h1]; exact hiα.trans hjα.symm
    by_cases h3 : c = β a
    · rw [h3]; exact hiβ.trans hjβ.symm
    by_contra hn
    have h6 := h5 c (by simpa only [signs, h1, h3, if_false] using hn)
    obtain ⟨u', hu', he'⟩ := (H a).cover x.1 x.2 hx
    have h7 := (H a).rest _ hx u' hu' c h1 h3
    rw [← he', h6] at h7
    exact lt_irrefl _ h7
  subst hij
  obtain ⟨n', hn', h6⟩ := reread D T (H a) i (h4 a s hs) (n := n) (m := m) hx (h5 _) (h5 _)
  have h7 : signs (α a) (β a) i n' = signs (α a) (β a) i m := by
    funext c
    simp only [signs, hn']
  rw [h6, h7] at he
  have h8 := (D.place_eq T).mp he
  have h9 : change T.action (signs (α a) (β a) i m) (signs (α a) (β a) i m) = 1 := by
    apply List.prod_eq_one
    intro g hg
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hg
    simp [factor]
  have h10 := h8.2.2
  rw [h9] at h10
  obtain rfl := uniq a s hs u hu n' m hn' h10
  rfl

omit [Fintype C] [TopologicalSpace S] [DiscreteTopology S] in
/-- The hypothesis full: every sheet of a ribbon is met at every phase mod 4. -/
theorem start_full (ne : ∀ a, α a ≠ β a) {Z : R → Set S}
    (all : ∀ a, ∀ s ∈ Z a, ∀ n m : ℤ, ∃ u ∈ Z a, ∃ k : ℤ, k % 4 = m % 4 ∧
      sheets (t (α a)) (t (β a)) u k = sheets (t (α a)) (t (β a)) s n)
    (v : Start α β Z) (n : ℤ) (g : C → Bool) : ∃ (w : Start α β Z) (m : ℤ), w.1.1 = v.1.1 ∧
      signs (α w.1.1) (β w.1.1) w.1.2.1 m = g ∧
      sheets (t (α w.1.1)) (t (β w.1.1)) w.1.2.2 m =
        sheets (t (α v.1.1)) (t (β v.1.1)) v.1.2.2 n := by
  classical
  obtain ⟨⟨a, i, s⟩, hiα, hiβ, hs⟩ := v
  dsimp only at *
  have hm : ∃ m : ℤ, g (α a) = decide (m % 4 = 0 ∨ m % 4 = 1) ∧
      g (β a) = decide (m % 4 = 0 ∨ m % 4 = 3) := by
    cases g (α a) <;> cases g (β a)
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  obtain ⟨m, h1, h3⟩ := hm
  obtain ⟨u, hu, k, hk, he⟩ := all a s hs n m
  refine ⟨⟨(a, fun c => if c = α a ∨ c = β a then true else g c, u), by simp, by simp, hu⟩,
    k, rfl, ?_, he⟩
  funext c
  by_cases h5 : c = α a
  · subst h5; simp [signs, hk, h1]
  by_cases h6 : c = β a
  · subst h6; simp [signs, h5, hk, h3]
  simp [signs, h5, h6]

end All

section Reps

omit [Fintype C] [TopologicalSpace S] [DiscreteTopology S]

variable {a b : S → S}

theorem sheets_shift {s : S} (h4 : a (b (a (b (a (b (a (b s))))))) = s) (n : ℤ) :
    sheets a b (a (b (a (b s)))) n = sheets a b s (n + 4) := by
  have hn : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨
    n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn
  · simp [sheets, hn, show (n + 4) % 8 = 4 by omega]
  · simp [sheets, hn, show (n + 4) % 8 = 5 by omega]
  · simp [sheets, hn, show (n + 4) % 8 = 6 by omega]
  · simp [sheets, hn, show (n + 4) % 8 = 7 by omega]
  · simp [sheets, hn, show (n + 4) % 8 = 0 by omega, h4]
  · simp [sheets, hn, show (n + 4) % 8 = 1 by omega, h4]
  · simp [sheets, hn, show (n + 4) % 8 = 2 by omega, h4]
  · simp [sheets, hn, show (n + 4) % 8 = 3 by omega, h4]

theorem sheets_injective (ha : Function.Injective a) (hb : Function.Injective b) (n : ℤ) :
    Function.Injective fun s => sheets a b s n := by
  intro s u h
  dsimp only [sheets] at h
  split_ifs at h <;> simpa only [ha.eq_iff, hb.eq_iff] using h

/-- The hypothesis uniq, if Z contains at most one of s and αβαβ s. -/
theorem reps_uniq (ha : Function.Injective a) (hb : Function.Injective b) {Z : Set S}
    (h4 : ∀ s ∈ Z, a (b (a (b (a (b (a (b s))))))) = s)
    (one : ∀ s ∈ Z, a (b (a (b s))) ∉ Z) : ∀ s ∈ Z, ∀ u ∈ Z, ∀ n m : ℤ, n % 4 = m % 4 →
      sheets a b s n = sheets a b u m → s = u := by
  intro s hs u hu n m hnm h
  have hc : m % 8 = n % 8 ∨ m % 8 = (n + 4) % 8 := by omega
  rcases hc with hc | hc
  · have h1 : sheets a b u m = sheets a b u n := by simp only [sheets, hc]
    exact sheets_injective ha hb n (h.trans h1)
  · have h1 : sheets a b u m = sheets a b (a (b (a (b u)))) n := by
      rw [sheets_shift (h4 u hu)]
      simp only [sheets, hc]
    have h2 : s = a (b (a (b u))) := sheets_injective ha hb n (h.trans h1)
    exact (one u hu (h2 ▸ hs)).elim

/-- The hypothesis all, if Z contains at least one of s and αβαβ s in an invariant set G. -/
theorem reps_all (ha : Function.Involutive a) (hb : Function.Involutive b) {G Z : Set S}
    (hZ : Z ⊆ G) (ga : ∀ s ∈ G, a s ∈ G) (gb : ∀ s ∈ G, b s ∈ G)
    (h4 : ∀ s ∈ G, a (b (a (b (a (b (a (b s))))))) = s)
    (some : ∀ s ∈ G, s ∈ Z ∨ a (b (a (b s))) ∈ Z) : ∀ s ∈ Z, ∀ n m : ℤ, ∃ u ∈ Z, ∃ k : ℤ,
      k % 4 = m % 4 ∧ sheets a b u k = sheets a b s n := by
  intro s hs n m
  have hv : sheets a b s n ∈ G := by
    have h := hZ hs
    unfold sheets
    split_ifs <;> repeat first | exact h | apply ga | apply gb
  generalize sheets a b s n = v at hv
  have hw : ∃ w ∈ G, sheets a b w (m % 4) = v := by
    have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm <;> rw [hm]
    · exact ⟨v, hv, by simp [sheets]⟩
    · exact ⟨b v, gb _ hv, by simp [sheets, hb v]⟩
    · exact ⟨b (a v), gb _ (ga _ hv), by simp [sheets, hb (a v), ha v]⟩
    · exact ⟨b (a (b v)), gb _ (ga _ (gb _ hv)), by simp [sheets, hb (a (b v)), ha (b v), hb v]⟩
  obtain ⟨w, hw, he⟩ := hw
  rcases some w hw with h | h
  · exact ⟨w, h, m % 4, by omega, he⟩
  · refine ⟨_, h, m % 4 + 4, by omega, ?_⟩
    rw [sheets_shift (h4 w hw), show m % 4 + 4 + 4 = m % 4 + 1 * 8 by ring, sheets_eight, he]

end Reps

end Starts

section Choice

open Helper6.Polygon Helper6.Chart
open scoped Topology

/-- One starting sheet from each pair s, c s, chosen invariantly under an involution T which
changes the parity χ. -/
theorem reps_exist {S : Type} {G : Set S} {c T : S → S} {χ : S → Bool}
    (gc : ∀ s ∈ G, c s ∈ G) (gT : ∀ s ∈ G, T s ∈ G) (hc : ∀ s ∈ G, c (c s) = s)
    (hne : ∀ s ∈ G, c s ≠ s) (hT : ∀ s, T (T s) = s) (hcT : ∀ s ∈ G, T (c s) = c (T s))
    (hχT : ∀ s, χ (T s) = !χ s) (hχc : ∀ s ∈ G, χ (c s) = χ s) :
    ∃ Z ⊆ G, (∀ s ∈ Z, c s ∉ Z) ∧ (∀ s ∈ G, s ∈ Z ∨ c s ∈ Z) ∧ ∀ s, T s ∈ Z ↔ s ∈ Z := by
  let g : S → S := fun s => if χ s = true then s else T s
  have g1 : ∀ s, g (T s) = g s := by
    intro s
    simp only [g, hχT]
    cases χ s <;> simp [hT]
  have g2 : ∀ s ∈ G, g (c s) = c (g s) := by
    intro s hs
    simp only [g, hχc s hs]
    cases χ s
    · simpa using hcT s hs
    · simp
  have g3 : ∀ s ∈ G, g s ∈ G := by
    intro s hs
    simp only [g]
    split_ifs
    · exact hs
    · exact gT s hs
  refine ⟨{s | s ∈ G ∧ WellOrderingRel (g s) (c (g s))}, fun s hs => hs.1, ?_, ?_, ?_⟩
  · rintro s ⟨hs, h⟩ ⟨-, h'⟩
    rw [g2 s hs, hc _ (g3 s hs)] at h'
    exact asymm_of WellOrderingRel h h'
  · intro s hs
    rcases trichotomous_of WellOrderingRel (g s) (c (g s)) with h | h | h
    · exact Or.inl ⟨hs, h⟩
    · exact (hne _ (g3 s hs) h.symm).elim
    · refine Or.inr ⟨gc s hs, ?_⟩
      rw [g2 s hs, hc _ (g3 s hs)]
      exact h
  · intro s
    constructor
    · rintro ⟨h1, h2⟩
      rw [g1] at h2
      have h3 := gT _ h1
      rw [hT] at h3
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨gT s h1, ?_⟩
      rw [g1]
      exact h2

variable {C S : Type} [Fintype C] [TopologicalSpace S] [DiscreteTopology S] [Finite S]
  {l : C → Plane → ℝ} {t : C → S → S}
variable {R : Type} {α β : R → C} {A B : R → ℝ → Plane} {p q : R → ℝ → ℝ} {τ : R → Plane → ℝ}

/-- All ribbons over the given strips with starting sheets in Z. -/
def startRibbons [Finite R] (D : Regular l) (T : Laws l t)
    (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a)) (Z : R → Set S)
    (h2 : ∀ a, ∀ s ∈ Z a, t (α a) (t (β a) (t (α a) (t (β a) s))) ≠ s)
    (h4 : ∀ a, ∀ s ∈ Z a, t (α a) (t (β a) (t (α a) (t (β a) (t (α a) (t (β a)
      (t (α a) (t (β a) s))))))) = s)
    (sep : ∀ a b, ∀ x ∈ region l, τ a x ∈ span → τ b x ∈ span →
      ∀ s ∈ Z a, ∀ u ∈ Z b, ∀ (n m : ℤ) (i j : C → Bool),
        (∀ o, i o ≠ j o → l o x = 0) →
        change T.action i j (sheets (t (α a)) (t (β a)) s n) = sheets (t (α b)) (t (β b)) u m →
        a = b)
    (one : ∀ a, ∀ s ∈ Z a, t (α a) (t (β a) (t (α a) (t (β a) s))) ∉ Z a) : Ribbons D T where
  J := Start α β Z
  R := R
  finite := by unfold Start; infer_instance
  α := α
  β := β
  A := A
  B := B
  p := p
  q := q
  τ := τ
  H := H
  r v := v.1.1
  i v := v.1.2.1
  s v := v.1.2.2
  h2 v := h2 _ _ v.2.2.2
  h4 v := h4 _ _ v.2.2.2
  hd := start_disjoint D T H h2 h4 sep fun a =>
    reps_uniq (T.inv (α a)).injective (T.inv (β a)).injective (h4 a) (one a)

end Choice

section StartCrossing

open Helper6.Polygon Helper6.Chart
open scoped Topology

variable {C S : Type} {l : C → Plane → ℝ} {t : C → S → S}
variable {R : Type} {α β : R → C} {A B : R → ℝ → Plane} {p q : R → ℝ → ℝ} {τ : R → Plane → ℝ}

/-- The partner of a ribbon: the starting sheet s goes to u a s. -/
def partner {Z : R → Set S} (u : R → S → S) (hZ : ∀ a, ∀ s ∈ Z a, u a s ∈ Z a)
    (v : Start α β Z) : Start α β Z :=
  ⟨(v.1.1, v.1.2.1, u v.1.1 v.1.2.2), v.2.1, v.2.2.1, hZ _ _ v.2.2.2⟩

/-- The hypothesis Crossing for the ribbons of startRibbons. Only the values on the starting
sheets, the constancy along chords and the local constancy off the cores are left. -/
theorem start_crossing {ρ : S → Plane → S}
    (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a)) {Z : R → Set S}
    (h4 : ∀ a, ∀ s ∈ Z a, t (α a) (t (β a) (t (α a) (t (β a) (t (α a) (t (β a)
      (t (α a) (t (β a) s))))))) = s)
    (all : ∀ a, ∀ s ∈ Z a, ∀ n m : ℤ, ∃ w ∈ Z a, ∃ k : ℤ, k % 4 = m % 4 ∧
      sheets (t (α a)) (t (β a)) w k = sheets (t (α a)) (t (β a)) s n)
    (u : R → S → S) (hu : ∀ a s, u a (u a s) = s) (hZ : ∀ a, ∀ s ∈ Z a, u a s ∈ Z a)
    (edge : Edge l t ρ) (inv : ∀ x ∈ region l, ∀ s, ρ (ρ s x) x = s)
    (flat : ∀ a, ∀ s ∈ Z a, ∀ n, ∀ x ∈ region l, ∀ y ∈ region l, τ a x ∈ span → τ a y = τ a x →
      ρ (sheets (t (α a)) (t (β a)) s n) x = ρ (sheets (t (α a)) (t (β a)) s n) y)
    (outer : ∀ a, ∀ s ∈ Z a, ∀ x ∈ region l, 9 < τ a x → τ a x < 10 → ρ s x = u a s)
    (inner : ∀ a, ∀ s ∈ Z a, ∀ x ∈ region l, 7 < τ a x → τ a x < 8 →
      ρ s x = t (α a) (t (β a) (t (α a) (t (β a) (u a s)))))
    (core : ∀ a, ∀ s ∈ Z a, ∀ x ∈ region l, τ a x ∈ Set.Icc 8 9 → ρ s x = u a s ∨
      ρ s x = t (α a) (t (β a) (t (α a) (t (β a) (u a s)))))
    (loc : ∀ w, ∀ x ∈ region l, (∀ a, ∀ s ∈ Z a, ∀ n,
      sheets (t (α a)) (t (β a)) s n = w → τ a x ∉ Set.Icc 8 9) →
        ∀ᶠ y in 𝓝[region l] x, ρ w y = ρ w x) :
    Crossing l t α β τ (fun v : Start α β Z => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2)
      (partner u hZ) ρ :=
  crossing_of_start H (fun v => h4 _ _ v.2.2.2)
    (fun v => Subtype.ext (Prod.ext rfl (Prod.ext rfl (hu _ _)))) (fun _ => rfl) (fun _ => rfl)
    edge inv (fun v => flat _ _ v.2.2.2) (fun v => outer _ _ v.2.2.2)
    (fun v => inner _ _ v.2.2.2) (fun v => core _ _ v.2.2.2)
    (fun w x hx h => loc w x hx fun a s hs n =>
      h ⟨(a, fun _ => true, s), rfl, rfl, hs⟩ n)
    (start_full (fun a => (H a).ne) all)

end StartCrossing

section StartCarried

open Helper6.Polygon Helper6.Chart

variable {C S : Type} {l : C → Plane → ℝ} {t : C → S → S}
variable {R : Type} {α β : R → C} {A B : R → ℝ → Plane} {p q : R → ℝ → ℝ} {τ : R → Plane → ℝ}

/-- The data f, b of walls for the ribbons of startRibbons: another sheet permutation ρ' has the
constant value w a s on the core of the ribbon (a, s). -/
theorem start_carried {ρ' : S → Plane → S}
    (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (q a) (τ a)) {G Z : R → Set S}
    (hG : ∀ a, Z a ⊆ G a)
    (h4 : ∀ a, ∀ s ∈ G a, t (α a) (t (β a) (t (α a) (t (β a) (t (α a) (t (β a)
      (t (α a) (t (β a) s))))))) = s)
    (some : ∀ a, ∀ s ∈ G a, s ∈ Z a ∨ t (α a) (t (β a) (t (α a) (t (β a) s))) ∈ Z a)
    (u : R → S → S) (hZ : ∀ a, ∀ s ∈ Z a, u a s ∈ Z a) (hZ' : ∀ a s, u a s ∈ Z a ↔ s ∈ Z a)
    (hu : ∀ a, ∀ s ∈ G a, u a (t (α a) (t (β a) (t (α a) (t (β a) s)))) =
      t (α a) (t (β a) (t (α a) (t (β a) (u a s)))))
    (w : R → S → S) (hw : ∀ a, ∀ s ∈ Z a, w a s ∈ G a)
    (huw : ∀ a, ∀ s ∈ Z a, w a (u a s) = u a (w a s))
    (edge : Edge l t ρ')
    (flat : ∀ a, ∀ s ∈ Z a, ∀ n, ∀ x ∈ region l, ∀ y ∈ region l, τ a x ∈ Set.Icc 8 9 →
      τ a y = τ a x →
      ρ' (sheets (t (α a)) (t (β a)) s n) x = ρ' (sheets (t (α a)) (t (β a)) s n) y)
    (val : ∀ a, ∀ s ∈ Z a, ∀ x ∈ region l, τ a x ∈ Set.Icc 8 9 → ρ' s x = w a s) :
    ∃ (f : Start α β Z → Start α β Z) (b : Start α β Z → Bool),
      (∀ v, (f v).1.1 = v.1.1) ∧ (∀ v, (f v).1.2.1 = v.1.2.1) ∧
      (∀ v, f (partner u hZ v) = partner u hZ (f v)) ∧ (∀ v, b (partner u hZ v) = b v) ∧
      ∀ v n, ∀ x ∈ region l, τ v.1.1 x ∈ Set.Icc 8 9 →
        ρ' (sheets (t (α v.1.1)) (t (β v.1.1)) v.1.2.2 n) x =
          sheets (t (α v.1.1)) (t (β v.1.1)) (f v).1.2.2 (n + if b v then 4 else 0) := by
  classical
  let g : R → S → S := fun a s =>
    if w a s ∈ Z a then w a s else t (α a) (t (β a) (t (α a) (t (β a) (w a s))))
  have hg : ∀ a, ∀ s ∈ Z a, g a s ∈ Z a := by
    intro a s hs
    dsimp only [g]
    split_ifs with h
    · exact h
    · exact (some a _ (hw a s hs)).resolve_left h
  have hiff : ∀ a, ∀ s ∈ Z a, w a (u a s) ∈ Z a ↔ w a s ∈ Z a := fun a s hs => by
    rw [huw a s hs, hZ']
  refine ⟨fun v => ⟨(v.1.1, v.1.2.1, g v.1.1 v.1.2.2), v.2.1, v.2.2.1, hg _ _ v.2.2.2⟩,
    fun v => decide (w v.1.1 v.1.2.2 ∉ Z v.1.1), fun _ => rfl, fun _ => rfl, fun v => ?_,
    fun v => ?_, fun v n x hx hτ => ?_⟩
  · refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
    change g v.1.1 (u v.1.1 v.1.2.2) = u v.1.1 (g v.1.1 v.1.2.2)
    have h1 := hiff _ _ v.2.2.2
    dsimp only [g]
    by_cases h : w v.1.1 v.1.2.2 ∈ Z v.1.1
    · rw [if_pos (h1.mpr h), if_pos h, huw _ _ v.2.2.2]
    · rw [if_neg (mt h1.mp h), if_neg h, huw _ _ v.2.2.2, hu _ _ (hw _ _ v.2.2.2)]
  · exact decide_eq_decide.mpr (not_congr (hiff _ _ v.2.2.2))
  · obtain ⟨⟨a, i, s⟩, hiα, hiβ, hs⟩ := v
    change s ∈ Z a at hs
    change τ a x ∈ Set.Icc 8 9 at hτ
    change ρ' (sheets (t (α a)) (t (β a)) s n) x = sheets (t (α a)) (t (β a)) (g a s)
      (n + if decide (w a s ∉ Z a) = true then 4 else 0)
    refine spread (H a) edge (h4 a s (hG a hs)) (h4 a _ (hG a (hg a s hs))) ?_
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (fun n y hy y' hy' h1 h2 => ?_)
      (fun y hy h1 => ?_) n x hx rfl
    · split_ifs <;> rfl
    · exact flat a s hs n y hy y' hy' (by rw [h1]; exact hτ) (h2.trans h1.symm)
    · rw [val a s hs y hy (by rw [h1]; exact hτ)]
      have h5 := h4 a _ (hw a s hs)
      dsimp only [g]
      by_cases h : w a s ∈ Z a
      · simp [h, sheets]
      · simp [h, sheets, h5]

end StartCarried

end
end Helper6.Walls


namespace Helper2.Large
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology
variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Two families of local orientations which agree at one point agree on a connected set. -/
theorem agree_two [T2Space X] (hn : 1 ≤ n) (hX : Chd X n) {A O : Set X} {o u : X → Cn X n}
    (ho : OrientOn A n o) (hu : OrientOn O n u) (hc : _root_.IsPreconnected (O ∩ A))
    {x : X} (hx : x ∈ O ∩ A) (he : u x - o x ∈ Br X {x} n) :
    ∀ y ∈ O ∩ A, u y - o y ∈ Br X {y} n := by
  let P := fun t => u t - o t ∈ Br X {t} n
  intro y hy
  refine (hc.induction₂' (fun a b => P a → P b) ?_ (fun _ _ _ _ _ _ u v => v ∘ u) hx hy) he
  intro b hb
  obtain ⟨V, hV, w, hw, hw'⟩ := ho b hb.2
  obtain ⟨V', hV', z, hz, hz'⟩ := hu b hb.1
  have eq : ∀ t ∈ V ∩ V', t ∈ O ∩ A → (P t ↔ z - w ∈ Br X {t} n) := by
    intro t ht hA
    have h1 := hw' t ⟨ht.1, hA.2⟩
    have h2 := hz' t ⟨ht.2, hA.1⟩
    constructor
    · intro h
      have := Submodule.sub_mem _ (Submodule.add_mem _ h2 h) h1
      rwa [sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
    · intro h
      have := Submodule.sub_mem _ (Submodule.add_mem _ h h1) h2
      rwa [sub_add_sub_cancel, sub_sub_sub_cancel_left] at this
  have hVV := Filter.inter_mem hV hV'
  have h1 := locally_constant hn hX hVV
    (sub_mem_Zr (Zr_anti Set.inter_subset_right hz) (Zr_anti Set.inter_subset_left hw))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, mem_nhdsWithin_of_mem_nhds hVV,
    self_mem_nhdsWithin] with t ht htV htA
  have h2 := (eq b (mem_of_mem_nhds hVV) hb).trans (ht.trans (eq t htV htA).symm)
  exact ⟨h2.mp, h2.mpr⟩

/-- The image of a bounded open part of a normed space carries a coherent orientation with any
given value at one point. -/
theorem chart_orient [T1Space X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    {N : Set V} (hN : IsOpen N) (hb : Bornology.IsBounded N) {φ : C(N, X)}
    (hφ : IsOpenEmbedding φ) (p : N) {a : Cn X (m+1)} (ha : a ∈ Zr X {φ p} (m+1)) :
    ∃ u : X → Cn X (m+1), OrientOn (Set.range φ) (m+1) u ∧ u (φ p) - a ∈ Br X {φ p} (m+1) := by
  have hi : ∀ v : N, inc N '' {v} = {(v : V)} := fun v => Set.image_singleton
  have hj : ∀ v : N, φ '' {v} = {φ v} := fun v => Set.image_singleton
  have hiN : IsOpenEmbedding (inc N) := hN.isOpenEmbedding_subtypeVal
  rw [← hj] at ha
  obtain ⟨b, hb', hab⟩ := exc_surj smallSimplices φ hφ (by rw [hj]; exact isClosed_singleton) ha
  rw [hj] at hab
  have h1 := push_Zr (inc N) hiN.injective hb'
  rw [hi] at h1
  obtain ⟨w, hw, hbw⟩ := grow hb h1
  have cyc : ∀ v : N, ∃ K : Set V, K ∈ 𝓝 (v : V) ∧ ∃ c ∈ Zr N (inc N ⁻¹' K) (m+1),
      w - push (inc N) (m+1) c ∈ Br V K (m+1) := by
    intro v
    obtain ⟨ε, hε, hεN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds v.2)
    have hK : inc N '' (inc N ⁻¹' Metric.closedBall (v : V) ε) = Metric.closedBall (v : V) ε := by
      rw [Set.image_preimage_eq_iff]
      exact fun y hy => ⟨⟨y, hεN hy⟩, rfl⟩
    have hw' := Zr_anti hεN hw
    rw [← hK] at hw'
    obtain ⟨c, hc, h⟩ := exc_surj smallSimplices (inc N) hiN
      (by rw [hK]; exact Metric.isClosed_closedBall) hw'
    rw [hK] at h
    exact ⟨_, Metric.closedBall_mem_nhds _ hε, c, hc, h⟩
  choose K hK c hc hcw using cyc
  have cmp : ∀ (v y : N) (d : Cn N (m+1)), (y : V) ∈ K v →
      w - push (inc N) (m+1) d ∈ Br V {(y : V)} (m+1) →
      push φ (m+1) (c v) - push φ (m+1) d ∈ Br X {φ y} (m+1) := by
    intro v y d hy hd
    have h := Submodule.sub_mem _ hd (Br_anti (Set.singleton_subset_iff.2 hy) (hcw v))
    rw [sub_sub_sub_cancel_left, ← map_sub, ← hi] at h
    have h2 := exc_push φ hφ.injective
      (exc_inj smallSimplices (inc N) hiN (by rw [hi]; exact isClosed_singleton) h)
    rwa [hj, map_sub] at h2
  let u : X → Cn X (m+1) := Function.extend φ (fun v => push φ (m+1) (c v)) 0
  have hu : ∀ v, u (φ v) = push φ (m+1) (c v) := fun v => hφ.injective.extend_apply _ _ v
  refine ⟨u, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨φ '' (inc N ⁻¹' K v), hφ.isOpenMap.image_mem_nhds
      ((inc N).continuous.continuousAt.preimage_mem_nhds (hK v)), push φ (m+1) (c v),
      push_Zr φ hφ.injective (hc v), ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, _⟩
    rw [hu]
    exact cmp v y (c y) hy (Br_anti (Set.singleton_subset_iff.2 (mem_of_mem_nhds (hK y))) (hcw y))
  · rw [hu]
    have h := Submodule.sub_mem _ (cmp p p b (mem_of_mem_nhds (hK p))
      (by rw [← neg_sub]; exact Submodule.neg_mem _ hbw)) hab
    rwa [sub_sub_sub_cancel_right] at h

/-- `x` has arbitrarily small open neighbourhoods whose trace on `A` is connected. -/
def SmallAt (A : Set X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ _root_.IsPreconnected (V ∩ A)

/-- `x` lies in one bounded chart whose trace on `A` is connected. The model space may depend on
the point. Density of the trace is automatic for dense `A`. -/
def LargeAt (A : Set X) (x : X) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (N : Set V) (φ : C(N, X)),
    IsOpen N ∧ Bornology.IsBounded N ∧ IsOpenEmbedding φ ∧ x ∈ Set.range φ ∧
    _root_.IsPreconnected (φ ⁻¹' A)

/-- A large chart may be checked on pieces: each piece meets one connected joint inside `A`, and
together they are dense in the chart. Points of `A` outside the pieces do no harm. -/
theorem LargeAt.of_pieces {A : Set X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : Set V} {φ : C(N, X)} (hN : IsOpen N) (hb : Bornology.IsBounded N) (hφ : IsOpenEmbedding φ)
    {ι : Type*} [Nonempty ι] {J : Set N} {C : ι → Set N} (hJ : _root_.IsPreconnected J)
    (hC : ∀ i, _root_.IsPreconnected (C i)) (hm : ∀ i, (J ∩ C i).Nonempty)
    (hA : ∀ i, ∀ v ∈ J ∪ C i, φ v ∈ A) (hd : Dense (⋃ i, C i)) (v : N) : LargeAt A (φ v) := by
  obtain ⟨j, hj, -⟩ := hm (Classical.arbitrary ι)
  have h : _root_.IsPreconnected (⋃ i, J ∪ C i) :=
    isPreconnected_iUnion ⟨j, Set.mem_iInter.2 fun _ => Or.inl hj⟩ fun i => hJ.union' (hm i) (hC i)
  refine ⟨V, inferInstance, inferInstance, N, φ, hN, hb, hφ, ⟨v, rfl⟩, h.subset_closure (Set.iUnion_subset hA) ?_⟩
  rw [(hd.mono (Set.iUnion_mono fun i => Set.subset_union_right)).closure_eq]
  exact Set.subset_univ _

/-- Local orientations extend through a closed set, given small or large connected charts. -/
theorem extend_large [T2Space X] (hn : 1 ≤ n) (hX : Chd X n) {A : Set X} (hd : Dense A)
    (ht : ∀ x, SmallAt A x ∨ LargeAt A x) {o : X → Cn X n} (ho : OrientOn A n o) :
    ∃ q, OrientAt X n q ∧ ∀ x ∈ A, q x - o x ∈ Br X {x} n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have mid : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ z ∈ Zr X U (m+1),
      ∀ y ∈ U ∩ A, z - o y ∈ Br X {y} (m+1) := by
    intro x
    rcases ht x with ht | ⟨V, _, _, N, φ, hN, hb, hφ, hx, hc⟩
    · obtain ⟨W, _, f, g, hf, hg, hx⟩ := hX x
      obtain ⟨B, hB, hBx, _⟩ := Gd.exists hf hg hx isOpen_univ trivial
      obtain ⟨U, hU, hxU, hUB, hc⟩ := ht B hBx
      obtain ⟨a, haU, ha⟩ := hd.inter_open_nonempty U hU ⟨x, hxU⟩
      obtain ⟨V, hV, w, hw, hw'⟩ := ho a ha
      have hav := mem_of_mem_nhds hV
      obtain ⟨z, hz, hz'⟩ := hB.extend hn hf hg (hUB haU)
        (Zr_anti (Set.singleton_subset_iff.mpr hav) hw)
      refine ⟨U, hU, hxU, z, Zr_anti hUB hz, agree_on hn hX ho hU hc (Zr_anti hUB hz) ⟨haU, ha⟩ ?_⟩
      have h := Submodule.sub_mem _ (hw' a ⟨hav, ha⟩) hz'
      rwa [sub_sub_sub_cancel_left] at h
    · obtain ⟨_, ⟨p, rfl⟩, ha⟩ := hd.inter_open_nonempty _ hφ.isOpen_range ⟨x, hx⟩
      obtain ⟨V, hV, w, hw, hw'⟩ := ho _ ha
      have hav := mem_of_mem_nhds hV
      obtain ⟨u, hu, hup⟩ := chart_orient hN hb hφ p (Zr_anti (Set.singleton_subset_iff.mpr hav) hw)
      have hc' : _root_.IsPreconnected (Set.range φ ∩ A) := by
        rw [← Set.image_preimage_eq_range_inter]
        exact hc.image _ φ.continuous.continuousOn
      have h1 := Submodule.add_mem _ hup (hw' _ ⟨hav, ha⟩)
      rw [sub_add_sub_cancel] at h1
      have hall := agree_two hn hX ho hu hc' ⟨⟨p, rfl⟩, ha⟩ h1
      obtain ⟨U, hU, z, hz, hz'⟩ := hu x hx
      refine ⟨interior U ∩ Set.range φ, isOpen_interior.inter hφ.isOpen_range,
        ⟨mem_interior_iff_mem_nhds.2 hU, hx⟩, z,
        Zr_anti (Set.inter_subset_left.trans interior_subset) hz, ?_⟩
      rintro y ⟨⟨hy, hyr⟩, hyA⟩
      have h2 := Submodule.add_mem _ (hz' y ⟨interior_subset hy, hyr⟩) (hall y ⟨hyr, hyA⟩)
      rwa [sub_add_sub_cancel] at h2
  choose U hU hx z hz he using mid
  refine ⟨z, fun x => ⟨U x, (hU x).mem_nhds (hx x), z x, hz x, fun y hy => ?_⟩,
    fun x h => he x x ⟨hx x, h⟩⟩
  refine dense_agree hn hX hd (hU x) (hU y) (hz x) (hz y) (fun a ha h1 h2 => ?_) y hy (hx y)
  have h := Submodule.sub_mem _ (he x a ⟨h1, ha⟩) (he y a ⟨h2, ha⟩)
  rwa [sub_sub_sub_cancel_right] at h

end Helper2.Large


namespace Helper2.Large
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology Helper2.Wall
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X T S : Type} [TopologicalSpace X]
  [TopologicalSpace T] {n : ℕ}

/-- Translation by `-b`. -/
noncomputable def tr (b : V) : C(V, V) := ⟨fun x => x - b, by fun_prop⟩

omit [NormedSpace ℝ V] in
theorem tr_embedding (b : V) : IsEmbedding (tr b) := (Homeomorph.subRight b).isEmbedding

/-- A wall chart after moving some point `b` of the wall to the origin, so that walls may be affine.
`WallAt` itself only covers walls whose hyperplane contains the origin of the coordinates. -/
def WallNear (c : C(T, V)) (put : S → C(T, X)) (e : S → ℤ) (M K : Set V) (x : X) : Prop :=
  ∃ b : V, WallAt ((tr b).comp c) put e (tr b '' M) (tr b '' K) x

/-- The orientation on the good part `A` given by the tiles, before any extension. -/
theorem orient_on_walls [FiniteDimensional ℝ V] [T2Space X] (hn : 1 ≤ n) (hX : Chd X n)
    {c : C(T, V)} (hc : IsEmbedding c) (put : S → C(T, X)) (e : S → ℤ)
    {M K : Set V} (hM : IsOpen M) (hMc : M ⊆ Set.range c) (hK : Bornology.IsBounded K) (hMK : M ⊆ K)
    (hinj : ∀ s p s' p', c p ∈ M → put s p = put s' p' → s = s' ∧ p = p')
    (hint : ∀ s, IsOpenEmbedding fun p : c ⁻¹' M => put s p)
    (hd : Dense {x | ∃ s p, c p ∈ M ∧ put s p = x}) {A : Set X}
    (hta : ∀ s p, c p ∈ M → put s p ∈ A)
    (hA : ∀ x ∈ A, (∃ s p, c p ∈ M ∧ put s p = x) ∨ WallNear c put e M K x)
    {p0 : T} (hp0 : c p0 ∈ M) {a0 : Cn T n} (ha0 : a0 ∈ Zr T {p0} n) :
    ∃ o : X → Cn X n, OrientOn A n o ∧
      ∀ s, o (put s p0) - e s • push (put s) n a0 ∈ Br X {put s p0} n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  obtain ⟨w, hw, hw0⟩ := tile_model hc hK ha0
  have loc : ∀ p, ∃ a : Cn T (m+1), c p ∈ M → a ∈ Zr T {p} (m+1) ∧
      push c (m+1) a - w ∈ Br V {c p} (m+1) ∧ (p = p0 → a = a0) := by
    intro p
    by_cases h : p = p0
    · subst h
      exact ⟨a0, fun _ => ⟨ha0, hw0, fun _ => rfl⟩⟩
    by_cases hp : c p ∈ M
    · obtain ⟨a, h1, h2⟩ := tile_local hc (interior_mono hMc (by rwa [hM.interior_eq]))
        (Zr_anti (Set.singleton_subset_iff.2 (hMK hp)) hw)
      exact ⟨a, fun _ => ⟨h1, h2, fun h' => (h h').elim⟩⟩
    · exact ⟨0, fun h' => (hp h').elim⟩
  choose a ha using loc
  let o : X → Cn X (m+1) := fun x =>
    if h : ∃ s p, c p ∈ M ∧ put s p = x then e h.choose • push (put h.choose) (m+1)
      (a h.choose_spec.choose) else 0
  have ho : ∀ s p, c p ∈ M → o (put s p) = e s • push (put s) (m+1) (a p) := by
    intro s p hp
    have h : ∃ s' p', c p' ∈ M ∧ put s' p' = put s p := ⟨s, p, hp, rfl⟩
    have h1 := h.choose_spec.choose_spec
    obtain ⟨h2, h3⟩ := hinj _ _ _ _ h1.1 h1.2
    change (if h : ∃ s' p', c p' ∈ M ∧ put s' p' = put s p then _ else _) = _
    rw [dif_pos h, h3, h2]
  have cyc : ∀ x ∈ A, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ z ∈ Zr X U (m+1),
      ∀ s p, c p ∈ M → put s p ∈ U → z - o (put s p) ∈ Br X {put s p} (m+1) := by
    intro x hx
    rcases hA x hx with ⟨s, p, hp, rfl⟩ | ⟨b, s, s', t, r, N, hs, φ, v, hee, hr, hN, hNK, hP, hφ, rfl, hv,
      h1, h2, hq1, hq2, hoff⟩
    · obtain ⟨U, hU, hxU, z, hz, h⟩ := tile_interior hc hM hMc (hint s) (fun p hp u hu => (hinj _ _ _ _ hp hu.symm).2.symm)
        (Zr_anti hMK hw) (e s) hp
      refine ⟨U ∩ (put s) '' (c ⁻¹' M), hU.inter ?_, ⟨hxU, p, hp, rfl⟩, z,
        Zr_anti Set.inter_subset_left hz, ?_⟩
      · have := (hint s).isOpen_range
        rwa [show Set.range (fun p : c ⁻¹' M => put s p) = put s '' (c ⁻¹' M) by
          ext y; simp] at this
      · rintro s1 p1 hp1 ⟨hu, p2, hp2, h3⟩
        obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hp2 h3
        rw [ho _ _ hp1]
        exact h _ hp1 hu _ (ha _ hp1).1 (ha _ hp1).2.1
    · have hcb : IsEmbedding ((tr b).comp c) := (tr_embedding b).comp hc
      have hwb := push_Zr (tr b) (tr_embedding b).injective hw
      have hab : ∀ p, c p ∈ M → push ((tr b).comp c) (m+1) (a p) - push (tr b) (m+1) w ∈
          Br V {(tr b).comp c p} (m+1) := fun p hp => by
        have h := exc_push (tr b) (tr_embedding b).injective (ha p hp).2.1
        rw [map_sub, Set.image_singleton, ← push_comp] at h
        exact h
      obtain ⟨U, hU, hxU, z, hz, h⟩ := wall_tile hcb hr hN hs hP hφ h1 h2 hq1 hq2 hn
        (Zr_anti hNK hwb) hee v.2 hv
      refine ⟨U ∩ Set.range φ, hU.inter hφ.isOpen_range, ⟨hxU, v, rfl⟩, z,
        Zr_anti Set.inter_subset_left hz, ?_⟩
      rintro s1 p1 hp1 ⟨hu, ⟨y, hy⟩, h3⟩
      rw [ho _ _ hp1]
      rcases lt_trichotomy (t y) 0 with h0 | h0 | h0
      · have h4 : 0 < t (mir t r y) := by rw [mir_t hr]; exact neg_pos.2 h0
        obtain ⟨p2, hp2⟩ := hP _ (hs y hy) h4
        have h5 : (tr b).comp c p2 ∈ N := by rw [hp2]; exact hs y hy
        have h6 := h2 p2 h5 (by rw [hp2]; exact h4)
        have h7 : (⟨mir t r ((tr b).comp c p2), hs _ h5⟩ : N) = ⟨y, hy⟩ :=
          Subtype.ext (by change mir t r ((tr b).comp c p2) = y; rw [hp2, mir_mir hr])
        rw [h7, h3] at h6
        obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hp1 h6
        exact (h p1 h5 (by rw [hp2]; exact h4) _ (ha _ hp1).1 (hab _ hp1)).2 hu
      · exact (hoff ⟨y, hy⟩ h0 s1 p1 ⟨_, hp1, rfl⟩ h3).elim
      · obtain ⟨p2, rfl⟩ := hP _ hy h0
        have h6 := h3.symm.trans (h1 p2 hy h0)
        obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hp1 h6
        exact (h p1 hy h0 _ (ha _ hp1).1 (hab _ hp1)).1 hu
  choose! U hU hxU z hz hzo using cyc
  refine ⟨z, fun x hx => ⟨U x, (hU x hx).mem_nhds (hxU x hx), z x, hz x hx, fun y hy =>
    dense_agree hn hX hd (hU x hx) (hU y hy.2) (hz x hx) (hz y hy.2) (by
      rintro _ ⟨s, p, hp, rfl⟩ h1 h2
      have h := Submodule.sub_mem _ (hzo x hx s p hp h1) (hzo y hy.2 s p hp h2)
      rwa [sub_sub_sub_cancel_right] at h) y hy.1 (hxU y hy.2)⟩, fun s => ?_⟩
  have hs := hta s p0 hp0
  have h1 := hzo _ hs s p0 hp0 (hxU _ hs)
  rwa [ho s p0 hp0, (ha p0 hp0).2.2 rfl] at h1

/-- Orientation of a tiled manifold from interior charts, wall charts with opposite signs, and small
or large connected charts at the remaining points. -/
theorem orient_of_walls_large [FiniteDimensional ℝ V] [T2Space X] (hn : 1 ≤ n) (hX : Chd X n)
    {c : C(T, V)} (hc : IsEmbedding c) (put : S → C(T, X)) (e : S → ℤ)
    {M K : Set V} (hM : IsOpen M) (hMc : M ⊆ Set.range c) (hK : Bornology.IsBounded K) (hMK : M ⊆ K)
    (hinj : ∀ s p s' p', c p ∈ M → put s p = put s' p' → s = s' ∧ p = p')
    (hint : ∀ s, IsOpenEmbedding fun p : c ⁻¹' M => put s p)
    (hd : Dense {x | ∃ s p, c p ∈ M ∧ put s p = x}) {A : Set X}
    (hta : ∀ s p, c p ∈ M → put s p ∈ A) (ht : ∀ x, SmallAt A x ∨ LargeAt A x)
    (hA : ∀ x ∈ A, (∃ s p, c p ∈ M ∧ put s p = x) ∨ WallNear c put e M K x)
    {p0 : T} (hp0 : c p0 ∈ M) {a0 : Cn T n} (ha0 : a0 ∈ Zr T {p0} n) :
    ∃ o : X → Cn X n, OrientAt X n o ∧
      ∀ s, o (put s p0) - e s • push (put s) n a0 ∈ Br X {put s p0} n := by
  obtain ⟨o, ho, h⟩ := orient_on_walls hn hX hc put e hM hMc hK hMK hinj hint hd hta hA hp0 ha0
  obtain ⟨q, hq, hqo⟩ := extend_large hn hX
    (hd.mono (by rintro _ ⟨s, p, hp, rfl⟩; exact hta s p hp)) ht ho
  refine ⟨q, hq, fun s => ?_⟩
  have h1 := Submodule.add_mem _ (hqo _ (hta s p0 hp0)) (h s)
  rwa [sub_add_sub_cancel] at h1

end Helper2.Large


namespace Helper2.Large
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology Helper2.Wall Helper6
variable {n : ℕ} {δ τ r : ℝ}

theorem continuous_flag (δ τ : ℝ) : Continuous (flagChart (n := n) δ τ) := by
  have h : flagChart (n := n) δ τ = fun w => flagChart (n := n) δ τ 0 + flagLinear n w :=
    funext fun w => by simpa only [zero_add] using flagChart_add (n := n) δ τ 0 w
  rw [h]
  exact continuous_const.add (LinearMap.continuous_of_finiteDimensional _)

/-- The coordinates of a tile in its affine hull. -/
noncomputable def coords (δ τ : ℝ) : C(Tile n δ τ, Fin n → ℝ) :=
  ⟨fun z => (flagChart (n := n) δ τ z.val).2,
    continuous_snd.comp ((continuous_flag δ τ).comp continuous_subtype_val)⟩

theorem coords_embedding (hn : 2 ≤ n) : IsEmbedding (coords (n := n) δ τ) := by
  obtain ⟨H, hH⟩ := flag_homeomorph hn δ τ
  refine IsEmbedding.of_comp (coords (n := n) δ τ).continuous
    (g := fun v => ((0 : ℝ), v)) (by fun_prop) ?_
  have h : (fun v => ((0 : ℝ), v)) ∘ (coords (n := n) δ τ) = H ∘ Subtype.val :=
    funext fun z => by
      change ((0 : ℝ), (flagChart (n := n) δ τ z.val).2) = H z.val
      rw [hH]
      exact Prod.ext z.property.total.symm rfl
  rw [h]
  exact H.isEmbedding.comp IsEmbedding.subtypeVal

section Plan
variable (P : Plan n δ τ r)

theorem back_injective : Function.Injective P.back := fun y y' h =>
  Subtype.ext (((P.inverse y _).mpr rfl).symm.trans ((P.inverse y' _).mpr h.symm))

/-- The regular part of a tile lies in the interior of its coordinate image. -/
theorem back_interior (y : P.patch.U) :
    coords δ τ (P.back y) ∈ interior (Set.range (coords (n := n) δ τ)) := by
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 P.patch.op
  let g : (Fin n → ℝ) → (Fin (n+1) → ℝ) := fun v =>
    Fin.cons (1 - ∑ i, v i / P.scale i) (fun i => v i / P.scale i)
  have hg : Continuous g := by
    refine continuous_pi (Fin.cases ?_ fun i => ?_)
    · change Continuous fun v : Fin n → ℝ => 1 - ∑ i, v i / P.scale i
      fun_prop
    · change Continuous fun v : Fin n → ℝ => v i / P.scale i
      fun_prop
  have hs : ∀ v, ∑ i, g v i = 1 := fun v => by
    rw [Fin.sum_univ_succ]
    change (1 - ∑ i, v i / P.scale i) + ∑ i, v i / P.scale i = 1
    ring
  have hc : ∀ y i, coords δ τ (P.back y) i = P.scale i * y.val.val i.succ := fun y i =>
    congrFun (congrArg Prod.snd (P.chart y)) i
  have hy : g (coords δ τ (P.back y)) = y.val.val := by
    have h : ∀ i, coords δ τ (P.back y) i / P.scale i = y.val.val i.succ := fun i => by
      rw [hc, mul_div_cancel_left₀ _ (P.pos i).ne']
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · change 1 - ∑ i, coords δ τ (P.back y) i / P.scale i = _
      have h1 : ∑ i, y.val.val i = 1 := y.val.property.2
      rw [Fin.sum_univ_succ] at h1
      rw [Finset.sum_congr rfl fun i _ => h i, ← h1, add_sub_cancel_right]
    · exact h i
  have hO : IsOpen {x : Fin (n+1) → ℝ | ∀ i, 0 < x i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  refine mem_interior.2 ⟨g ⁻¹' (W ∩ {x | ∀ i, 0 < x i}), ?_, (hW.inter hO).preimage hg, ?_⟩
  · rintro v ⟨hv, hpos⟩
    let z : Dl n := ⟨g v, fun i => (hpos i).le, hs v⟩
    have hz : z ∈ P.patch.U := by rw [← hWU]; exact hv
    refine ⟨P.back ⟨z, hz⟩, funext fun i => ?_⟩
    rw [hc]
    change P.scale i * (v i / P.scale i) = v i
    exact mul_div_cancel₀ _ (P.pos i).ne'
  · change g (coords δ τ (P.back y)) ∈ W ∩ {x | ∀ i, 0 < x i}
    rw [hy]
    exact ⟨hWU.ge y.property, P.inside y⟩

variable {X S I : Type} [TopologicalSpace X] {ν : Fin (n+1) → Equiv.Perm I} {a : S → I}
  {f : C(X, Gluing ν)} {P}

/-- An orientation with the prescribed values on the tiles signs the inverse branches. -/
theorem signed_of_orient (D : P.Tiles a f) {e : S → ℤ}
    (h : ∃ o : X → Cn X n, OrientAt X n o ∧ ∀ s, o (D.put s (P.back P.patch.mid)) -
      e s • push (D.put s) n (push P.back n P.patch.piece) ∈
        Br X {D.put s (P.back P.patch.mid)} n) : (P.branches D).Signed e := by
  obtain ⟨o, ho, h⟩ := h
  refine ⟨o, ho, fun s => ?_⟩
  have h1 := h s
  rw [← push_comp] at h1
  exact h1

/-- Signs of the inverse branches from local data of the tile maps alone. `back_interior` gives
`hp0` for the full interior of the coordinate image. -/
theorem signed_of_walls [T2Space X] (hn : 2 ≤ n) (hX : Chd X n) (D : P.Tiles a f) (e : S → ℤ)
    {M K : Set (Fin n → ℝ)} (hM : IsOpen M) (hMc : M ⊆ Set.range (coords (n := n) δ τ))
    (hK : Bornology.IsBounded K) (hMK : M ⊆ K)
    (hinj : ∀ s p s' p', coords δ τ p ∈ M → D.put s p = D.put s' p' → s = s' ∧ p = p')
    (hint : ∀ s, IsOpenEmbedding fun p : coords (n := n) δ τ ⁻¹' M => D.put s p)
    (hd : Dense {x | ∃ s p, coords δ τ p ∈ M ∧ D.put s p = x}) {A : Set X}
    (hta : ∀ s p, coords δ τ p ∈ M → D.put s p ∈ A) (ht : ∀ x, SmallAt A x ∨ LargeAt A x)
    (hA : ∀ x ∈ A, (∃ s p, coords δ τ p ∈ M ∧ D.put s p = x) ∨
      WallNear (coords δ τ) D.put e M K x)
    (hp0 : coords δ τ (P.back P.patch.mid) ∈ M) : (P.branches D).Signed e := by
  have ha := push_Zr P.back (back_injective P) P.patch.restrict.choose_spec.1
  rw [Set.image_singleton] at ha
  exact signed_of_orient D (orient_of_walls_large (by omega) hX (coords_embedding hn) D.put e
    hM hMc hK hMK hinj hint hd hta ht hA hp0 ha)

end Plan
end Helper2.Large


namespace Helper2.Large
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology Helper2.Wall Helper6
open scoped Manifold ContDiff
variable {n : ℕ} {δ τ r : ℝ} {P : Plan n δ τ r}

/-- Everything local which a tiling must satisfy for `signed_of_walls`. -/
structure Local {X S I : Type} [TopologicalSpace X] {ν : Fin (n+1) → Equiv.Perm I} {a : S → I}
    {f : C(X, Gluing ν)} (D : P.Tiles a f) (e : S → ℤ) (M K : Set (Fin n → ℝ)) (A : Set X) :
    Prop where
  op : IsOpen M
  sub : M ⊆ Set.range (coords (n := n) δ τ)
  bdd : Bornology.IsBounded K
  le : M ⊆ K
  inj : ∀ s p s' p', coords δ τ p ∈ M → D.put s p = D.put s' p' → s = s' ∧ p = p'
  emb : ∀ s, IsOpenEmbedding fun p : coords (n := n) δ τ ⁻¹' M => D.put s p
  dense : Dense {x | ∃ s p, coords δ τ p ∈ M ∧ D.put s p = x}
  tiles : ∀ s p, coords δ τ p ∈ M → D.put s p ∈ A
  charts : ∀ x, SmallAt A x ∨ LargeAt A x
  walls : ∀ x ∈ A, (∃ s p, coords δ τ p ∈ M ∧ D.put s p = x) ∨ WallNear (coords δ τ) D.put e M K x
  mid : coords δ τ (P.back P.patch.mid) ∈ M

theorem chd_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : Chd X n) : Chd Y n := fun y => by
  obtain ⟨W, i, f, g, hf, hg, v, hv⟩ := h (e.symm y)
  refine ⟨W, i, (⟨e, e.continuous⟩ : C(X, Y)).comp f, g, e.isOpenEmbedding.comp hf, hg, v, ?_⟩
  change e (f v) = y
  rw [hv, e.apply_symm_apply]

/-- The signs in `Panels` may be replaced by the local data of the tiling. -/
theorem panels_of_local (hn : 2 ≤ n) {hδ : 0 < δ}
    {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
    (H : ∀ (I S : Type) [Fintype I] [Fintype S] [Nonempty S]
      (ν : Fin (n+1) → Equiv.Perm I) (a : S → I) (d : Sheets n S (Gluing ν)),
      (∀ s, d.cell s = Gluing.incl ν (a s)) →
      ∃ (F : ManifoldData 2) (h : CutWall n → F.Carrier ≃ₜ F.Carrier)
        (h2 : ∀ c, h c * h c = 1)
        (hc : ∀ c d : CutWall n, c.1 ⊆ d.1 → Commute (h c) (h d)),
      IsSmooth F ∧ CompactSpace F.Carrier ∧ Nonempty F.Carrier ∧
      (∀ c, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (h c)) ∧
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
        (f : C((baseCore hδ hb h h2 hc).TotalSpace,Gluing ν))
        (D : P.Tiles (fun s : J × S => a s.2) f) (M K : Set (Fin n → ℝ))
        (A : Set (baseCore hδ hb h h2 hc).TotalSpace),
        Local D (fun s => d.sign s.2) M K A) : Panels P hδ hb := by
  intro I S _ _ _ ν a d ha
  obtain ⟨F, h, h2, hc, hF, cF, nF, hs, J, hJ, hJ', f, D, M, K, A, L⟩ := H I S ν a d ha
  obtain ⟨E, _, e, _⟩ := carried_bundle hn F hF cF nF hδ hb h h2 hc hs
  have := E.hausdorff
  have := e.symm.isEmbedding.t2Space
  exact ⟨F, h, h2, hc, hF, cF, nF, hs, J, hJ, hJ', f, D,
    signed_of_walls hn (chd_of_homeomorph e chd_of_charts) D _ L.op L.sub L.bdd L.le L.inj L.emb
      L.dense L.tiles L.charts L.walls L.mid⟩

end Helper2.Large

namespace Helper6.Slots
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Finset Helper6.Big Helper6.Bent
noncomputable section

variable {n N : ℕ} {S X : Type} [TopologicalSpace X]

/-! ### The walls -/

theorem small {w : Finset (Fin (n+1))} (hn : 3 ≤ n) (h : w.card ≤ 2) : w ≠ univ := by
  rintro rfl
  rw [card_univ, Fintype.card_fin] at h
  omega

/-- The wall {a}. -/
def pt (hn : 3 ≤ n) (a : Fin (n+1)) : Face n := ⟨{a}, small hn (by simp)⟩

/-- The wall {a, a+1}. -/
def bord (hn : 3 ≤ n) (a : Fin n) : Face n := ⟨{a.castSucc, a.succ}, small hn card_le_two⟩

/-- The wall {0, n}. -/
def dia (hn : 3 ≤ n) : Face n := ⟨{0, Fin.last n}, small hn card_le_two⟩

theorem mem_pt (hn : 3 ≤ n) (a : Fin (n+1)) : a ∈ (pt hn a).val := mem_singleton_self a

theorem pt_le (hn : 3 ≤ n) {a : Fin (n+1)} {L : Face n} (h : a ∈ L.val) : pt hn a ≤ L :=
  show ({a} : Finset _) ⊆ L.val from singleton_subset_iff.mpr h

theorem bord_le (hn : 3 ≤ n) {a : Fin n} {L : Face n} (h : a.castSucc ∈ L.val)
    (h' : a.succ ∈ L.val) : bord hn a ≤ L :=
  show ({a.castSucc, a.succ} : Finset _) ⊆ L.val from
    insert_subset_iff.mpr ⟨h, singleton_subset_iff.mpr h'⟩

theorem left_mem (hn : 3 ≤ n) (a : Fin n) : a.castSucc ∈ (bord hn a).val := mem_insert_self _ _
theorem right_mem (hn : 3 ≤ n) (a : Fin n) : a.succ ∈ (bord hn a).val :=
  mem_insert_of_mem (mem_singleton_self _)
theorem zero_mem (hn : 3 ≤ n) : (0 : Fin (n+1)) ∈ (dia hn).val := mem_insert_self _ _
theorem last_mem (hn : 3 ≤ n) : Fin.last n ∈ (dia hn).val :=
  mem_insert_of_mem (mem_singleton_self _)

/-! ### The bridge and the slot -/

theorem swap_swap {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) : r.swap.swap = r :=
  Subtype.ext (funext fun b => congrArg r.1 (Bool.not_not b))

/-- The bit flip exchanges the two involutions of a slot. -/
theorem fire_flip {d : Sheets n S X} {a : Fin (n+1)} (r : Slot d a) (p : Sh d) :
    fire r (Big.flip p) = Big.flip (fire r.swap p) := by
  have h : which (Big.flip p) = !which p := pick_not _ _
  have h1 : move r (Big.flip p) = move r.swap p := by
    rw [move, h]
    rfl
  change Big.flip (act d a (move r (Big.flip p)) (Big.flip p)) = _
  rw [h1]
  rfl

/-- A wall through a exchanges the two involutions of a slot at a. -/
theorem go_fire (d : Sheets n S X) {a : Fin (n+1)} {L : Face n} (h : a ∈ L.val) (r : Slot d a)
    (p : Sh d) : go d L (fire r p) = fire r.swap (go d L p) :=
  DFunLike.congr_fun (step_V d h r) p

/-- The bridge K'. -/
def bridge (d : Sheets n S X) (L : Face n) (p : Sh d) : Sh d := Big.flip (go d L p)

theorem bridge_bridge (d : Sheets n S X) (L : Face n) (p : Sh d) :
    bridge d L (bridge d L p) = p := by
  change Big.flip (Big.flip (go d L (go d L p))) = p
  rw [Big.flip_flip, go_go]

theorem bridge_fire (d : Sheets n S X) {a : Fin (n+1)} {L : Face n} (h : a ∈ L.val)
    (r : Slot d a) (p : Sh d) : bridge d L (fire r p) = fire r (bridge d L p) := by
  change Big.flip (go d L (fire r p)) = fire r (Big.flip (go d L p))
  rw [go_fire d h, fire_flip]

theorem bridge_go (d : Sheets n S X) {L M : Face n} (h : L ≤ M ∨ M ≤ L) (p : Sh d) :
    bridge d L (go d M p) = go d M (bridge d L p) := congrArg Big.flip (go_comm d h p)

/-- The slot seen from the chamber. -/
def side {d : Sheets n S X} {a : Fin (n+1)} (χ : Bool) (r : Slot d a) : Slot d a :=
  bif χ then r else r.swap

theorem side_not {d : Sheets n S X} {a : Fin (n+1)} (χ : Bool) (r : Slot d a) :
    side (!χ) r = (side χ r).swap := by
  cases χ
  · exact (swap_swap r).symm
  · rfl

/-! ### The runs over a vertex edge -/

/-- The action of the run j over e_a : wall, bridge, slot, bridge, ..., slot, bridge, wall. -/
def run (hn : 3 ≤ n) (d : Sheets n S X) (a : Fin (n+1)) (r : Fin N → Slot d a) (χ : Bool)
    (j : Fin (2*N+2+1)) (p : Sh d) : Sh d :=
  if h : j.val = 0 ∨ j.val = 2*N+2 then go d (pt hn a) p
  else if h' : j.val % 2 = 1 then bridge d (pt hn a) p
  else fire (side χ (r ⟨j.val/2 - 1, by have := j.2; omega⟩)) p

variable (hn : 3 ≤ n) (d : Sheets n S X)

theorem run_end (a : Fin (n+1)) (r : Fin N → Slot d a) (χ : Bool) {j : Fin (2*N+2+1)}
    (h : j.val = 0 ∨ j.val = 2*N+2) : run hn d a r χ j = go d (pt hn a) :=
  funext fun _ => dif_pos h

theorem run_odd (a : Fin (n+1)) (r : Fin N → Slot d a) (χ : Bool) {j : Fin (2*N+2+1)}
    (h : j.val % 2 = 1) : run hn d a r χ j = bridge d (pt hn a) :=
  funext fun _ => (dif_neg (by omega)).trans (dif_pos h)

/-- The slot q (counted from 0) sits on the run 2 q + 2. -/
theorem run_slot (a : Fin (n+1)) (r : Fin N → Slot d a) (χ : Bool) {j : Fin (2*N+2+1)}
    (q : Fin N) (h : j.val = 2*q.val+2) : run hn d a r χ j = fire (side χ (r q)) := by
  have hq := q.2
  refine funext fun p => (dif_neg (by omega)).trans ((dif_neg (by omega)).trans ?_)
  have e : (⟨j.val/2 - 1, by omega⟩ : Fin N) = q := Fin.ext (by change j.val/2 - 1 = q.val; omega)
  rw [e]

theorem kinds (j : Fin (2*N+2+1)) : (j.val = 0 ∨ j.val = 2*N+2) ∨ j.val % 2 = 1 ∨
    ∃ q : Fin N, j.val = 2*q.val+2 := by
  have hj := j.2
  by_cases h : j.val = 0 ∨ j.val = 2*N+2
  · exact Or.inl h
  by_cases h' : j.val % 2 = 1
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr ⟨⟨j.val/2 - 1, by omega⟩, by change j.val = 2*(j.val/2-1)+2; omega⟩)

theorem run_run (a : Fin (n+1)) (r : Fin N → Slot d a) (χ : Bool) (j : Fin (2*N+2+1)) (p : Sh d) :
    run hn d a r χ j (run hn d a r χ j p) = p := by
  rcases kinds j with h | h | ⟨q, h⟩
  · rw [run_end hn d a r χ h, go_go]
  · rw [run_odd hn d a r χ h, bridge_bridge]
  · rw [run_slot hn d a r χ q h, fire_fire]

theorem run_sign (a : Fin (n+1)) (r : Fin N → Slot d a) (χ : Bool) (j : Fin (2*N+2+1)) (p : Sh d) :
    d.sign (run hn d a r χ j p).1 = -d.sign p.1 := by
  rcases kinds j with h | h | ⟨q, h⟩
  · rw [run_end hn d a r χ h]; exact d.neg _ _
  · rw [run_odd hn d a r χ h]; exact d.neg _ _
  · rw [run_slot hn d a r χ q h, fire_sign]

theorem go_value {a : Fin (n+1)} {L : Face n} (h : a ∈ L.val) (p : Sh d) :
    d.cell (go d L p).1 (SmallChains.vx a) = d.cell p.1 (SmallChains.vx a) :=
  (step_mem d h).1 p.1

theorem run_value (a : Fin (n+1)) (r : Fin N → Slot d a) (χ : Bool) (j : Fin (2*N+2+1))
    (p : Sh d) :
    d.cell (run hn d a r χ j p).1 (SmallChains.vx a) = d.cell p.1 (SmallChains.vx a) := by
  rcases kinds j with h | h | ⟨q, h⟩
  · rw [run_end hn d a r χ h]; exact go_value d (mem_pt hn a) p
  · rw [run_odd hn d a r χ h]; exact go_value d (mem_pt hn a) p
  · rw [run_slot hn d a r χ q h, fire_value]

/-- The bridge commutes with every run. -/
theorem bridge_run (a : Fin (n+1)) (r : Fin N → Slot d a) (χ : Bool) (j : Fin (2*N+2+1))
    (p : Sh d) : bridge d (pt hn a) (run hn d a r χ j p) =
      run hn d a r χ j (bridge d (pt hn a) p) := by
  rcases kinds j with h | h | ⟨q, h⟩
  · rw [run_end hn d a r χ h, bridge_go d (Or.inl le_rfl)]
  · rw [run_odd hn d a r χ h]
  · rw [run_slot hn d a r χ q h, bridge_fire d (mem_pt hn a)]

/-- A wall through a commutes with every run over e_a, when the chamber is changed. -/
theorem go_run {a : Fin (n+1)} (r : Fin N → Slot d a) (χ : Bool) (j : Fin (2*N+2+1))
    {L : Face n} (hL : a ∈ L.val) (p : Sh d) :
    go d L (run hn d a r χ j p) = run hn d a r (!χ) j (go d L p) := by
  rcases kinds j with h | h | ⟨q, h⟩
  · rw [run_end hn d a r χ h, run_end hn d a r _ h, go_comm d (Or.inr (pt_le hn hL))]
  · rw [run_odd hn d a r χ h, run_odd hn d a r _ h, bridge_go d (Or.inl (pt_le hn hL))]
  · rw [run_slot hn d a r χ q h, run_slot hn d a r _ q h, side_not, go_fire d hL]

/-! ### All edges -/

/-- The edge actions for a fixed chamber. -/
def base (r : ∀ a, Fin N → Slot d a) (χ : Bool) : Edge n (2*N+2) → Sh d → Sh d
  | .inl _ => go d (dia hn)
  | .inr (.inl a) => go d (bord hn a)
  | .inr (.inr (a, j)) => run hn d a (r a) χ j

theorem base_inv (r : ∀ a, Fin N → Slot d a) (χ : Bool) (c : Edge n (2*N+2)) :
    Function.Involutive (base hn d r χ c) := by
  rcases c with u | a | ⟨a, j⟩
  · exact go_go d _
  · exact go_go d _
  · exact run_run hn d a (r a) χ j

theorem base_comm (r : ∀ a, Fin N → Slot d a) (χ : Bool) (c e : Edge n (2*N+2)) (h : Next c e) :
    Function.Commute (base hn d r χ c) (base hn d r χ e) := by
  rcases c with u | a | ⟨a, j⟩ <;> rcases e with v | b | ⟨b, i⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨h1, h2⟩ := h
    have hb : b = 0 := Fin.ext h1
    intro p
    change go d _ (run hn d b (r b) χ i p) = run hn d b (r b) χ i (go d _ p)
    rw [run_end hn d b (r b) χ (Or.inl h2)]
    exact go_comm d (Or.inr (pt_le hn (hb ▸ zero_mem hn))) p
  · exact h.elim
  · exact h.elim
  · obtain ⟨h1, h2⟩ := h
    have hb : a.succ = b := Fin.ext h1
    intro p
    change go d _ (run hn d b (r b) χ i p) = run hn d b (r b) χ i (go d _ p)
    rw [run_end hn d b (r b) χ (Or.inl h2)]
    exact go_comm d (Or.inr (pt_le hn (hb ▸ right_mem hn a))) p
  · obtain ⟨h1, h2⟩ := h
    have ha : a = Fin.last n := Fin.ext h1
    intro p
    change run hn d a (r a) χ j (go d _ p) = go d _ (run hn d a (r a) χ j p)
    rw [run_end hn d a (r a) χ (Or.inr h2)]
    exact go_comm d (Or.inl (pt_le hn (ha ▸ last_mem hn))) p
  · obtain ⟨h1, h2⟩ := h
    have ha : a = b.castSucc := Fin.ext h1
    intro p
    change run hn d a (r a) χ j (go d _ p) = go d _ (run hn d a (r a) χ j p)
    rw [run_end hn d a (r a) χ (Or.inr h2)]
    exact go_comm d (Or.inl (pt_le hn (ha ▸ left_mem hn b))) p
  · obtain ⟨h1, h2⟩ := h
    subst h1
    intro p
    change run hn d a (r a) χ j (run hn d a (r a) χ i p) =
      run hn d a (r a) χ i (run hn d a (r a) χ j p)
    rcases Nat.mod_two_eq_zero_or_one j.val with h3 | h3
    · rw [run_odd hn d a (r a) χ (j := i) (by omega)]
      exact (bridge_run hn d a (r a) χ j p).symm
    · rw [run_odd hn d a (r a) χ (j := j) h3]
      exact bridge_run hn d a (r a) χ i p

theorem base_sign (r : ∀ a, Fin N → Slot d a) (χ : Bool) (c : Edge n (2*N+2)) (p : Sh d) :
    (big d).sign (base hn d r χ c p) = -(big d).sign p := by
  rcases c with u | a | ⟨a, j⟩
  · exact d.neg _ _
  · exact d.neg _ _
  · exact run_sign hn d a (r a) χ j p

/-- The vertices of the simplex to which an edge of the polygon belongs. -/
def At : Edge n (2*N+2) → Fin (n+1) → Prop
  | .inl _, b => b = 0 ∨ b = Fin.last n
  | .inr (.inl a), b => b = a.castSucc ∨ b = a.succ
  | .inr (.inr (a, _)), b => b = a

theorem base_value (r : ∀ a, Fin N → Slot d a) (χ : Bool) (c : Edge n (2*N+2)) {b : Fin (n+1)}
    (h : At c b) (p : Sh d) :
    (big d).cell (base hn d r χ c p) (SmallChains.vx b) = (big d).cell p (SmallChains.vx b) := by
  rcases c with u | a | ⟨a, j⟩
  · rcases h with rfl | rfl
    · exact go_value d (zero_mem hn) p
    · exact go_value d (last_mem hn) p
  · rcases h with rfl | rfl
    · exact go_value d (left_mem hn a) p
    · exact go_value d (right_mem hn a) p
  · obtain rfl : b = a := h
    exact run_value hn d b (r b) χ j p

/-! ### With the chamber bit -/

/-- The edge actions on the sheets with a chamber. -/
def edgeAct (r : ∀ a, Fin N → Slot d a) (c : Edge n (2*N+2)) (p : Sh d × Bool) : Sh d × Bool :=
  (base hn d r p.2 c p.1, p.2)

theorem edgeAct_inv (r : ∀ a, Fin N → Slot d a) (c : Edge n (2*N+2)) :
    Function.Involutive (edgeAct hn d r c) :=
  fun p => Prod.ext (base_inv hn d r p.2 c p.1) rfl

theorem edgeAct_comm (r : ∀ a, Fin N → Slot d a) (c e : Edge n (2*N+2)) (h : Next c e) :
    Function.Commute (edgeAct hn d r c) (edgeAct hn d r e) :=
  fun p => Prod.ext (base_comm hn d r p.2 c e h p.1) rfl

theorem edgeAct_sign (r : ∀ a, Fin N → Slot d a) (c : Edge n (2*N+2)) (p : Sh d × Bool) :
    (big d).sign (edgeAct hn d r c p).1 = -(big d).sign p.1 := base_sign hn d r p.2 c p.1

theorem edgeAct_value (r : ∀ a, Fin N → Slot d a) (c : Edge n (2*N+2)) {b : Fin (n+1)}
    (h : At c b) (p : Sh d × Bool) :
    (big d).cell (edgeAct hn d r c p).1 (SmallChains.vx b) =
      (big d).cell p.1 (SmallChains.vx b) := base_value hn d r p.2 c h p.1

/-- Crossing the wall L changes the chamber. -/
def rho (L : Face n) (p : Sh d × Bool) : Sh d × Bool := (go d L p.1, !p.2)

theorem rho_inv (L : Face n) : Function.Involutive (rho d L) :=
  fun p => Prod.ext (go_go d L p.1) (Bool.not_not _)

theorem rho_sign (L : Face n) (p : Sh d × Bool) :
    (big d).sign (rho d L p).1 = -(big d).sign p.1 := d.neg _ _

theorem rho_value {L : Face n} {a : Fin (n+1)} (h : a ∈ L.val) (p : Sh d × Bool) :
    (big d).cell (rho d L p).1 (SmallChains.vx a) = (big d).cell p.1 (SmallChains.vx a) :=
  go_value d h p.1

/-- The wall L commutes with every edge all of whose vertices are in L. -/
theorem rho_edge (r : ∀ a, Fin N → Slot d a) {L : Face n} (c : Edge n (2*N+2))
    (h : ∀ b, At c b → b ∈ L.val) :
    Function.Commute (rho d L) (edgeAct hn d r c) := by
  intro p
  refine Prod.ext ?_ rfl
  rcases c with u | a | ⟨a, j⟩
  · exact go_comm d (Or.inr (show ({0, Fin.last n} : Finset _) ⊆ L.val from
      insert_subset_iff.mpr ⟨h _ (Or.inl rfl), singleton_subset_iff.mpr (h _ (Or.inr rfl))⟩)) p.1
  · exact go_comm d (Or.inr (bord_le hn (h _ (Or.inl rfl)) (h _ (Or.inr rfl)))) p.1
  · exact go_run hn d (r a) p.2 j (h _ rfl) p.1

theorem rho_run (r : ∀ a, Fin N → Slot d a) {L : Face n} {a : Fin (n+1)} (h : a ∈ L.val)
    (j : Fin (2*N+2+1)) :
    Function.Commute (rho d L) (edgeAct hn d r (.inr (.inr (a, j)))) :=
  rho_edge hn d r _ fun _ e => (show _ = a from e) ▸ h

theorem rho_bord (r : ∀ a, Fin N → Slot d a) {L : Face n} {a : Fin n} (h : a.castSucc ∈ L.val)
    (h' : a.succ ∈ L.val) :
    Function.Commute (rho d L) (edgeAct hn d r (.inr (.inl a))) :=
  rho_edge hn d r _ fun _ e => e.elim (fun e => e ▸ h) (fun e => e ▸ h')

/-- Everything about the edge actions in one statement; the first two parts are the hypotheses of
Helper6.Bent.Knots.laws with m = 2 N + 2. -/
theorem summary (r : ∀ a, Fin N → Slot d a) :
    (∀ c, Function.Involutive (edgeAct hn d r c)) ∧
    (∀ c e, Next c e → Function.Commute (edgeAct hn d r c) (edgeAct hn d r e)) ∧
    (∀ c p, (big d).sign (edgeAct hn d r c p).1 = -(big d).sign p.1) ∧
    (∀ c b, At c b → ∀ p, (big d).cell (edgeAct hn d r c p).1 (SmallChains.vx b) =
      (big d).cell p.1 (SmallChains.vx b)) ∧
    ∀ (L : Face n) c, (∀ b, At c b → b ∈ L.val) →
      Function.Commute (rho d L) (edgeAct hn d r c) :=
  ⟨edgeAct_inv hn d r, edgeAct_comm hn d r, edgeAct_sign hn d r,
    fun c _ h => edgeAct_value hn d r c h, fun _ c h => rho_edge hn d r c h⟩

/-- The pattern of the task, for the chamber true and the chamber false. -/
theorem slot_true (r : ∀ a, Fin N → Slot d a) (a : Fin (n+1)) {j : Fin (2*N+2+1)} (q : Fin N)
    (h : j.val = 2*q.val+2) (p : Sh d) :
    edgeAct hn d r (.inr (.inr (a, j))) (p, true) = (V d a (r a q) p, true) :=
  Prod.ext (congrFun (run_slot hn d a (r a) true q h) p) rfl

theorem slot_false (r : ∀ a, Fin N → Slot d a) (a : Fin (n+1)) {j : Fin (2*N+2+1)} (q : Fin N)
    (h : j.val = 2*q.val+2) (p : Sh d) :
    edgeAct hn d r (.inr (.inr (a, j))) (p, false) = (V d a (r a q).swap p, false) :=
  Prod.ext (congrFun (run_slot hn d a (r a) false q h) p) rfl

theorem edge_end (r : ∀ a, Fin N → Slot d a) (a : Fin (n+1)) {j : Fin (2*N+2+1)}
    (h : j.val = 0 ∨ j.val = 2*N+2) (p : Sh d × Bool) :
    edgeAct hn d r (.inr (.inr (a, j))) p = ((big d).step (pt hn a) p.1, p.2) :=
  Prod.ext (congrFun (run_end hn d a (r a) p.2 h) p.1) rfl

theorem edge_odd (r : ∀ a, Fin N → Slot d a) (a : Fin (n+1)) {j : Fin (2*N+2+1)}
    (h : j.val % 2 = 1) (p : Sh d × Bool) :
    edgeAct hn d r (.inr (.inr (a, j))) p = (Big.flip ((big d).step (pt hn a) p.1), p.2) :=
  Prod.ext (congrFun (run_odd hn d a (r a) p.2 h) p.1) rfl

end
end Helper6.Slots

namespace Helper6.Regions

open Helper6.Polygon Helper6.Walls Helper6.Chart
open scoped Topology

section ChangeSheet

variable {C Sh : Type} {Sel Λ : Type*} {l : C → Plane → ℝ} {t : C → Sh → Sh}

/-- The sheet permutation of a wall: the sheet s moves by the label of the region of x, for the chords
selected by s. -/
def changeSheet (q : Sh → Sel) (label : Sel → Plane → Λ) (move : Λ → Sh → Sh) (s : Sh) (x : Plane) :
    Sh := move (label (q s) x) s

variable {q : Sh → Sel} {label : Sel → Plane → Λ} {move : Λ → Sh → Sh}

theorem inv {x : Plane} (keep : ∀ s, q (move (label (q s) x) s) = q s)
    (two : ∀ s, move (label (q s) x) (move (label (q s) x) s) = s) (s : Sh) :
    changeSheet q label move (changeSheet q label move s x) x = s := by
  unfold changeSheet
  rw [keep, two]

theorem edge
    (comm : ∀ x ∈ region l, ∀ c s, l c x = 0 →
      move (label (q s) x) (t c s) = t c (move (label (q s) x) s))
    (same : ∀ x ∈ region l, ∀ c s, l c x = 0 → q (t c s) = q s ∨
      move (label (q (t c s)) x) (t c s) = move (label (q s) x) (t c s)) :
    Edge l t (changeSheet q label move) := by
  intro x hx c s h
  have h1 : move (label (q (t c s)) x) (t c s) = move (label (q s) x) (t c s) := by
    rcases same x hx c s h with h2 | h2
    · rw [h2]
    · exact h2
  exact h1.trans (comm x hx c s h)

theorem flat {s : Sh} {x y : Plane} (h : label (q s) x = label (q s) y) :
    changeSheet q label move s x = changeSheet q label move s y := by
  unfold changeSheet
  rw [h]

theorem loc {u : Sh} {x : Plane} {N : Set Plane}
    (h : ∀ᶠ y in 𝓝[N] x, label (q u) y = label (q u) x) :
    ∀ᶠ y in 𝓝[N] x, changeSheet q label move u y = changeSheet q label move u x :=
  h.mono fun _ hy => flat hy

theorem comm {Sel' Λ' : Type*} {q' : Sh → Sel'} {label' : Sel' → Plane → Λ'}
    {move' : Λ' → Sh → Sh} {x : Plane} {s : Sh}
    (h : move (label (q s) x) (move' (label' (q' s) x) s) =
      move' (label' (q' s) x) (move (label (q s) x) s))
    (hq : q (move' (label' (q' s) x) s) = q s) (hq' : q' (move (label (q s) x) s) = q' s) :
    changeSheet q label move (changeSheet q' label' move' s x) x =
      changeSheet q' label' move' (changeSheet q label move s x) x := by
  unfold changeSheet
  rw [hq, hq', h]

end ChangeSheet

section Single

variable {Λ : Type*} {τ : Plane → ℝ} {K T : Λ} {x y : Plane}

/-- The label for one chord: K inside, T outside. -/
noncomputable def single (τ : Plane → ℝ) (K T : Λ) (x : Plane) : Λ := if τ x ≤ 17 / 2 then K else T

theorem single_inner (h : τ x < 8) : single τ K T x = K := if_pos (by linarith)

theorem single_outer (h : 9 < τ x) : single τ K T x = T := if_neg (by linarith)

theorem single_core : single τ K T x = T ∨ single τ K T x = K := by
  unfold single
  split_ifs <;> simp

theorem single_flat (h : τ x = τ y) : single τ K T x = single τ K T y := by
  unfold single
  rw [h]

end Single

section Family

variable {R Λ : Type*} {τ : R → Plane → ℝ} {A : Set R} {N : Set Plane}

open Classical in
/-- The sign vector of the chords in A: on which side of the middle of each chord x lies. -/
noncomputable def bits (A : Set R) (τ : R → Plane → ℝ) (x : Plane) (a : R) : Bool :=
  decide (a ∈ A ∧ 17 / 2 < τ a x)

theorem bits_congr {x y : Plane} (h : ∀ a ∈ A, (17 / 2 < τ a x ↔ 17 / 2 < τ a y)) :
    bits A τ x = bits A τ y := by
  funext a
  unfold bits
  exact decide_eq_decide.2 (and_congr_right (h a))

/-- The sign of a chord does not change near a point off its core. -/
theorem side_near {f : Plane → ℝ} (hf : Continuous f) {x : Plane} (hx : f x ∉ Set.Icc 8 9) :
    ∀ᶠ y in 𝓝 x, (17 / 2 < f y ↔ 17 / 2 < f x) := by
  rcases lt_or_ge (f x) 8 with h | h
  · filter_upwards [hf.continuousAt.eventually_lt continuousAt_const h] with y hy
    constructor <;> intro h1 <;> linarith
  · have h9 : 9 < f x := lt_of_not_ge fun h1 => hx ⟨h, h1⟩
    filter_upwards [continuousAt_const.eventually_lt hf.continuousAt h9] with y hy
    constructor <;> intro h1 <;> linarith

/-- The label is locally constant off the cores of the chords in A. -/
theorem family_loc [Finite R] (hτ : ∀ a ∈ A, Continuous (τ a)) (tree : (R → Bool) → Λ) {x : Plane}
    (hx : ∀ a ∈ A, τ a x ∉ Set.Icc 8 9) :
    ∀ᶠ y in 𝓝[N] x, tree (bits A τ y) = tree (bits A τ x) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ a, a ∈ A → (17 / 2 < τ a y ↔ 17 / 2 < τ a x) :=
    Filter.eventually_all.2 fun a => by
      by_cases ha : a ∈ A
      · exact (side_near (hτ a ha) (hx a ha)).mono fun y hy _ => hy
      · exact Filter.Eventually.of_forall fun y h1 => absurd h1 ha
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun y hy => congrArg tree (bits_congr hy)

/-- A chord does not change sides on a connected set off its core. -/
theorem side_const {f : Plane → ℝ} (hf : Continuous f) {M : Set Plane} (hM : _root_.IsPreconnected M)
    (off : ∀ z ∈ M, f z ∉ Set.Icc 8 9) {x y : Plane} (hx : x ∈ M) (hy : y ∈ M) :
    17 / 2 < f x ↔ 17 / 2 < f y := by
  have go : ∀ x ∈ M, ∀ y ∈ M, 17 / 2 < f x → 17 / 2 < f y := by
    intro x hx y hy h
    by_contra h1
    obtain ⟨z, hz, h2⟩ := hM.intermediate_value hy hx hf.continuousOn ⟨not_lt.1 h1, h.le⟩
    exact off z hz (by rw [h2]; constructor <;> norm_num)
  exact ⟨go x hx y hy, go y hy x hx⟩

/-- The label is constant on the slices of the ribbon of a, if the other chords stay off their
cores there. -/
theorem family_flat (hτ : ∀ b ∈ A, Continuous (τ b)) (tree : (R → Bool) → Λ) {a : R}
    {M : Set Plane} (hM : _root_.IsPreconnected M)
    (off : ∀ b ∈ A, b ≠ a → ∀ z ∈ M, τ b z ∉ Set.Icc 8 9) {x y : Plane} (hx : x ∈ M) (hy : y ∈ M)
    (h : τ a x = τ a y) : tree (bits A τ x) = tree (bits A τ y) := by
  refine congrArg tree (bits_congr fun b hb => ?_)
  by_cases hba : b = a
  · rw [hba, h]
  · exact side_const (hτ b hb) hM (off b hb hba) hx hy

open Classical in
/-- On the ribbon of a the label takes two values: the signs v of the other chords are fixed, and
the sign of a is false inside and true outside. -/
theorem family_values (hτ : ∀ b ∈ A, Continuous (τ b)) (tree : (R → Bool) → Λ) {a : R} (ha : a ∈ A)
    {M : Set Plane} (hM : _root_.IsPreconnected M)
    (off : ∀ b ∈ A, b ≠ a → ∀ z ∈ M, τ b z ∉ Set.Icc 8 9) {o x : Plane} (ho : o ∈ M) (hx : x ∈ M) :
    tree (bits A τ x) = single (τ a) (tree (Function.update (bits A τ o) a false))
      (tree (Function.update (bits A τ o) a true)) x := by
  have h : bits A τ x = Function.update (bits A τ o) a (decide (17 / 2 < τ a x)) := by
    funext b
    by_cases hba : b = a
    · subst hba
      simp [bits, ha]
    · rw [Function.update_of_ne hba]
      unfold bits
      exact decide_eq_decide.2 (and_congr_right fun hb => side_const (hτ b hb) hM (off b hb hba) hx ho)
  rw [h]
  unfold single
  by_cases h1 : τ a x ≤ 17 / 2
  · rw [if_pos h1, decide_eq_false (not_lt.2 h1)]
  · rw [if_neg h1, decide_eq_true (not_le.1 h1)]

/-- A ribbon in a convex polygon is connected. -/
theorem ribbon_connected (hN : Convex ℝ N) (f : Plane →ᵃ[ℝ] ℝ) :
    _root_.IsPreconnected (N ∩ f ⁻¹' Set.Ioo 7 10) :=
  (hN.inter ((convex_Ioo 7 10).affine_preimage f)).isPreconnected

end Family

section Data

variable {C Sh R : Type} {Sel Λ : Type*} {l : C → Plane → ℝ} {t : C → Sh → Sh} {α β : R → C}
  {τ : R → Plane → ℝ} {q : Sh → Sel} {move : Λ → Sh → Sh} {A : Sel → Set R}
  {tree : Sel → (R → Bool) → Λ}

/-- The label of x for the chords A Q: a function tree Q of the sign vector. -/
noncomputable def regionLabel (A : Sel → Set R) (τ : R → Plane → ℝ) (tree : Sel → (R → Bool) → Λ)
    (Q : Sel) (x : Plane) : Λ := tree Q (bits (A Q) τ x)

theorem select_sheets {a b : Sh → Sh} {s : Sh} {Q : Sel} (hs : q s = Q)
    (ha : ∀ w, q w = Q → q (a w) = Q) (hb : ∀ w, q w = Q → q (b w) = Q) (n : ℤ) :
    q (sheets a b s n) = Q := by
  unfold sheets
  split_ifs <;> repeat' first | exact hs | apply ha | apply hb

/-- The ribbon of the chord a. -/
def ribbon (l : C → Plane → ℝ) (τ : R → Plane → ℝ) (a : R) : Set Plane :=
  region l ∩ τ a ⁻¹' span

/-- What the family of chords of one wall has to satisfy. -/
structure Chords (l : C → Plane → ℝ) (t : C → Sh → Sh) (α β : R → C) (τ : R → Plane → ℝ)
    (q : Sh → Sel) (A : Sel → Set R) (Z : R → Set Sh) : Prop where
  cont : ∀ a, Continuous (τ a)
  conn : ∀ a, _root_.IsPreconnected (ribbon l τ a)
  off : ∀ Q, ∀ a ∈ A Q, ∀ b ∈ A Q, b ≠ a → ∀ z ∈ ribbon l τ a, τ b z ∉ Set.Icc 8 9
  met : ∀ a s, a ∈ A (q s) → q (t (α a) s) = q s ∧ q (t (β a) s) = q s
  mem : ∀ a, ∀ s ∈ Z a, a ∈ A (q s)
  all : ∀ w, ∀ a ∈ A (q w), ∃ s ∈ Z a, ∃ n, sheets (t (α a)) (t (β a)) s n = w

variable {Z : R → Set Sh}

theorem Chords.select (X : Chords l t α β τ q A Z) {a : R} {s : Sh} (hs : s ∈ Z a) (n : ℤ) :
    q (sheets (t (α a)) (t (β a)) s n) = q s :=
  select_sheets rfl
    (fun w hw => ((X.met a w (by rw [hw]; exact X.mem a s hs)).1).trans hw)
    (fun w hw => ((X.met a w (by rw [hw]; exact X.mem a s hs)).2).trans hw) n

theorem Chords.flat (X : Chords l t α β τ q A Z) : ∀ a, ∀ s ∈ Z a, ∀ n, ∀ x ∈ region l,
    ∀ y ∈ region l, τ a x ∈ span → τ a y = τ a x →
      changeSheet q (regionLabel A τ tree) move (sheets (t (α a)) (t (β a)) s n) x =
        changeSheet q (regionLabel A τ tree) move (sheets (t (α a)) (t (β a)) s n) y := by
  intro a s hs n x hx y hy h1 h2
  refine Regions.flat ?_
  rw [X.select hs n]
  exact family_flat (fun b _ => X.cont b) (tree (q s)) (X.conn a)
    (fun b hb hba => X.off (q s) a (X.mem a s hs) b hb hba) ⟨hx, h1⟩
    ⟨hy, show τ a y ∈ span by rw [h2]; exact h1⟩ h2.symm

theorem Chords.loc [Finite R] (X : Chords l t α β τ q A Z) : ∀ w, ∀ x ∈ region l,
    (∀ a, ∀ s ∈ Z a, ∀ n, sheets (t (α a)) (t (β a)) s n = w → τ a x ∉ Set.Icc 8 9) →
      ∀ᶠ y in 𝓝[region l] x, changeSheet q (regionLabel A τ tree) move w y =
        changeSheet q (regionLabel A τ tree) move w x := by
  intro w x _ h
  refine Regions.loc (family_loc (fun b _ => X.cont b) (tree (q w)) fun a ha => ?_)
  obtain ⟨s, hs, n, hn⟩ := X.all w a ha
  exact h a s hs n hn

open Classical in
/-- On the ribbon of a the sheet s goes to T outside and to K inside. -/
theorem Chords.values (X : Chords l t α β τ q A Z) {T K : R → Sh → Sh}
    (out : ∀ a, ∀ s ∈ Z a, ∀ o ∈ ribbon l τ a,
      move (tree (q s) (Function.update (bits (A (q s)) τ o) a true)) s = T a s)
    (ins : ∀ a, ∀ s ∈ Z a, ∀ o ∈ ribbon l τ a,
      move (tree (q s) (Function.update (bits (A (q s)) τ o) a false)) s = K a s)
    {a : R} {s : Sh} (hs : s ∈ Z a) {x : Plane} (hx : x ∈ ribbon l τ a) :
    changeSheet q (regionLabel A τ tree) move s x = single (τ a) (K a s) (T a s) x := by
  have h := family_values (fun b _ => X.cont b) (tree (q s)) (X.mem a s hs) (X.conn a)
    (fun b hb hba => X.off (q s) a (X.mem a s hs) b hb hba) hx hx
  have h1 := out a s hs x hx
  have h2 := ins a s hs x hx
  unfold changeSheet regionLabel
  rw [h]
  unfold single
  split_ifs
  · exact h2
  · exact h1

end Data

end Helper6.Regions
namespace Helper6.Regions

open Helper6.Polygon Helper6.Walls Helper6.Chart
open scoped Topology

section StartCrossing

variable {C S R : Type} [Fintype C] [TopologicalSpace S] [DiscreteTopology S] [Finite R]
  {Sel Λ : Type*} {l : C → Plane → ℝ} {t : C → S → S}
  {α β : R → C} {A B : R → ℝ → Plane} {p r : R → ℝ → ℝ} {τ : R → Plane → ℝ}
  {q : S → Sel} {move : Λ → S → S} {E : Sel → Set R} {tree : Sel → (R → Bool) → Λ}

open Classical in
/-- The sheet permutation by regions crosses the wall. -/
theorem region_crossing (H : ∀ a, Strip l (α a) (β a) (A a) (B a) (p a) (r a) (τ a))
    {Z : R → Set S} (X : Chords l t α β τ q E Z)
    (h4 : ∀ a, ∀ s ∈ Z a, t (α a) (t (β a) (t (α a) (t (β a) (t (α a) (t (β a)
      (t (α a) (t (β a) s))))))) = s)
    (all : ∀ a, ∀ s ∈ Z a, ∀ n m : ℤ, ∃ w ∈ Z a, ∃ k : ℤ, k % 4 = m % 4 ∧
      sheets (t (α a)) (t (β a)) w k = sheets (t (α a)) (t (β a)) s n)
    (u : R → S → S) (hu : ∀ a s, u a (u a s) = s) (hZ : ∀ a, ∀ s ∈ Z a, u a s ∈ Z a)
    (keep : ∀ x ∈ region l, ∀ s, q (move (regionLabel E τ tree (q s) x) s) = q s)
    (two : ∀ x ∈ region l, ∀ s, move (regionLabel E τ tree (q s) x)
      (move (regionLabel E τ tree (q s) x) s) = s)
    (comm : ∀ x ∈ region l, ∀ c s, l c x = 0 → move (regionLabel E τ tree (q s) x) (t c s) =
      t c (move (regionLabel E τ tree (q s) x) s))
    (same : ∀ x ∈ region l, ∀ c s, l c x = 0 → q (t c s) = q s ∨
      move (regionLabel E τ tree (q (t c s)) x) (t c s) =
        move (regionLabel E τ tree (q s) x) (t c s))
    (out : ∀ a, ∀ s ∈ Z a, ∀ o ∈ ribbon l τ a,
      move (tree (q s) (Function.update (bits (E (q s)) τ o) a true)) s = u a s)
    (ins : ∀ a, ∀ s ∈ Z a, ∀ o ∈ ribbon l τ a,
      move (tree (q s) (Function.update (bits (E (q s)) τ o) a false)) s =
        t (α a) (t (β a) (t (α a) (t (β a) (u a s))))) :
    Crossing l t α β τ (fun v : Start α β Z => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2)
      (partner u hZ) (changeSheet q (regionLabel E τ tree) move) := by
  refine start_crossing H h4 all u hu hZ (Regions.edge comm same)
    (fun x hx s => Regions.inv (keep x hx) (two x hx) s) X.flat ?_ ?_ ?_ X.loc
  · intro a s hs x hx h1 h2
    rw [X.values (T := u) out ins hs ⟨hx, by constructor <;> linarith⟩, single_outer h1]
  · intro a s hs x hx h1 h2
    rw [X.values (T := u) out ins hs ⟨hx, by constructor <;> linarith⟩, single_inner h2]
  · intro a s hs x hx h
    rw [X.values (T := u) out ins hs ⟨hx, by constructor <;> linarith [h.1, h.2]⟩]
    exact single_core

end StartCrossing

end Helper6.Regions

namespace Helper6.Big
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Finset
variable {n : ℕ} {S X : Type} [TopologicalSpace X]
/-- One finite family of slots, with the same index set at every vertex, in which
every selected slot occurs. The indices are the pairs of a sheet and a pair of
walls; indices whose walls miss the vertex are padded by the singleton wall. -/
theorem slot_family [Finite S] (d : Sheets n S X) (hn : 3 ≤ n) :
    ∃ (N : ℕ) (r : ∀ a : Fin (n + 1), Fin N → Slot d a),
      ∀ (a : Fin (n + 1)) (p : Sh d) (Q : Bool → Face n)
        (hQ : ∀ b, a ∈ (Q b).val), ∃ q : Fin N, r a q = sel d Q hQ p := by
  classical
  let pt : Fin (n + 1) → Face n := fun a => ⟨{a}, by
    intro he
    have hc := congrArg Finset.card he
    simp only [card_singleton, card_univ, Fintype.card_fin] at hc
    omega⟩
  let pad : ∀ a : Fin (n + 1), Sh d → Slot d a :=
    fun a p => sel d (fun _ => pt a) (fun _ => mem_singleton_self a) p
  let e : Fin (Fintype.card (Sh d × (Bool → Face n))) ≃ (Sh d × (Bool → Face n)) :=
    (Fintype.equivFin _).symm
  refine ⟨Fintype.card (Sh d × (Bool → Face n)),
    fun a q => if h : ∀ b, a ∈ ((e q).2 b).val then sel d (e q).2 h (e q).1
      else pad a (e q).1, fun a p Q hQ => ?_⟩
  refine ⟨e.symm (p, Q), ?_⟩
  show (if h : ∀ b, a ∈ ((e (e.symm (p, Q))).2 b).val
      then sel d (e (e.symm (p, Q))).2 h (e (e.symm (p, Q))).1
      else pad a (e (e.symm (p, Q))).1) = sel d Q hQ p
  rw [e.apply_symm_apply]
  exact dif_pos hQ

end Helper6.Big

namespace Helper6
variable {n : ℕ} {τ r t : ℝ} {d : Chord n}
noncomputable def inset (τ t : ℝ) (d : Chord n) : ℝ := (τ - t) / (d.2.val - (d.1.val : ℝ))

noncomputable def chordPoint (d : Chord n) (t x : ℝ) : ℝ × ℝ :=
  (x, (d.1.val + d.2.val : ℝ) * x - d.1.val * (d.2.val : ℝ) + t)

theorem par_chordPoint (d : Chord n) (t x : ℝ) : parSign (chordPoint d t x) d = t := by
  simp only [chordPoint, parSign]
  ring

theorem inset_bounds (h : CutScale n τ r) (hd : d.1 < d.2) (ht : |t| ≤ r) :
    0 < inset τ t d ∧ d.1.val + inset τ t d < d.2.val - inset τ t d := by
  have hlen : (d.1.val : ℝ) + 1 ≤ d.2.val := by
    exact_mod_cast (show d.1.val + 1 ≤ d.2.val from hd)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hb := mul_le_mul_of_nonneg_right hn (h.pos.trans h.lt).le
  have hs : 4 * τ < 1 := by linarith only [hb, h.small]
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  have hp := sub_pos.mpr (ht₂.trans_lt h.lt)
  have hx : inset τ t d ≤ τ - t := div_le_self hp.le (by linarith only [hlen])
  exact ⟨div_pos hp (by linarith only [hlen]), by linarith only [hx, hs, ht₁, h.lt, hlen]⟩

theorem panel_segment (h : CutScale n τ r) (hd : d.1 < d.2) (ht : |t| ≤ r)
    (hdiag : t = 0 ∨ (d.1.val + 1 < d.2.val ∧ (0 < d.1.val ∨ d.2.val < n))) (x : ℝ) :
    InPanel n τ (chordPoint d t x) ↔
      x ∈ Set.Icc (d.1.val + inset τ t d) (d.2.val - inset τ t d) := by
  have hl : (0 : ℝ) < d.2.val - (d.1.val : ℝ) := sub_pos.mpr
    (by exact_mod_cast (show d.1.val < d.2.val from hd))
  rw [par_clip (p := chordPoint d t x) h hd (by rwa [par_chordPoint]) (by rwa [par_chordPoint]),
    par_left _ d, par_right _ d, par_chordPoint, Set.mem_Icc]
  have hi : (d.1.val + inset τ t d ≤ x ∧ x ≤ d.2.val - inset τ t d) ↔
      inset τ t d ≤ x - d.1.val ∧ inset τ t d ≤ d.2.val - x :=
    and_congr le_sub_iff_add_le'.symm le_sub_comm
  rw [hi]
  simp only [chordPoint, inset, div_le_iff₀ hl]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith only [h1, h2]
  · rintro ⟨h1, h2⟩
    constructor <;> linarith only [h1, h2]

theorem chord_ends (hd : d.1 < d.2) (τ t : ℝ) :
    parSign (chordPoint d t (d.1.val + inset τ t d)) (d.1,d.1) = τ ∧
    parSign (chordPoint d t (d.2.val - inset τ t d)) (d.2,d.2) = τ := by
  have hl : (0 : ℝ) < d.2.val - (d.1.val : ℝ) := sub_pos.mpr
    (by exact_mod_cast (show d.1.val < d.2.val from hd))
  rw [par_left _ d, par_right _ d, par_chordPoint, par_chordPoint]
  simp only [chordPoint, add_sub_cancel_left, sub_sub_cancel, inset, mul_div_cancel₀ _ hl.ne']
  constructor <;> ring

end Helper6

/-! New material starts here. -/
namespace Helper6.Assemble
open OMA.S_mo_8724 OMA.S_mo_8724.TopH
noncomputable section

variable {n N : ℕ} {S X : Type} [TopologicalSpace X]

/-- The sheet type of the assembled surface: the corrected sheets over the marked
datum, with the chamber bit. -/
abbrev ShM (d : Sheets n S X) : Type := Helper6.Big.Sh (Helper6.Big.mark d) × Bool

/-- The sign of an assembled sheet. -/
def sheetSign (d : Sheets n S X) (p : ShM d) : ℤ :=
  (Helper6.Big.big (Helper6.Big.mark d)).sign p.1

theorem sheetSign_apply (d : Sheets n S X) (p : ShM d) :
    sheetSign d p = d.sign p.1.1.1 := rfl

/-- The Bent polygon with these knots is regular. -/
theorem regular {τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}
    (hk : Helper6.Bent.Knots n (2 * N + 2) τ k) (h0 : 0 < ε) (h1 : ε < 1) :
    Helper6.Polygon.Regular (Helper6.Bent.edge n (2 * N + 2) τ ε k) :=
  hk.regular h0 h1

/-- The slot edge actions satisfy the polygon laws for the Bent edge functions. -/
theorem laws (hn : 3 ≤ n) (d : Sheets n S X)
    (r : ∀ a : Fin (n + 1), Fin N → Helper6.Big.Slot (Helper6.Big.mark d) a)
    {τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}
    (hk : Helper6.Bent.Knots n (2 * N + 2) τ k) (h0 : 0 < ε) (h1 : ε < 1) :
    Helper6.Polygon.Laws (Helper6.Bent.edge n (2 * N + 2) τ ε k)
      (Helper6.Slots.edgeAct hn (Helper6.Big.mark d) r) :=
  hk.laws h0 h1 _ (Helper6.Slots.edgeAct_inv hn _ r) (Helper6.Slots.edgeAct_comm hn _ r)

/-- The Bent region contains its top left corner. -/
theorem region_nonempty {τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}
    (hk : Helper6.Bent.Knots n (2 * N + 2) τ k) (h0 : 0 < ε) (h1 : ε < 1) :
    (Helper6.Polygon.region (Helper6.Bent.edge n (2 * N + 2) τ ε k)).Nonempty := by
  have hle : τ / (n : ℝ) ≤ (n : ℝ) - τ / (n : ℝ) := by
    linarith [hk.quot.1, hk.quot.2.1, hk.tau, hk.n3, hk.pos]
  obtain ⟨e, he⟩ := hk.cover (x := τ / (n : ℝ)) le_rfl hle
  have hg := hk.gap h0.le h1 he
  have hlow : Helper6.Bent.low n (2 * N + 2) τ ε k (τ / (n : ℝ)) ≤
      (n : ℝ) * (τ / (n : ℝ)) := by
    rw [hk.low_eq h0.le h1 he]
    linarith [hg.1, hg.2.1]
  exact ⟨(τ / (n : ℝ), (n : ℝ) * (τ / (n : ℝ))),
    (hk.mem_iff h0.le).mpr ⟨⟨le_rfl, hle⟩, hlow, le_rfl⟩⟩

/-- The value of an assembled sheet is the value of its underlying sheet. -/
theorem cell_apply (d : Sheets n S X) (q : Helper6.Big.Sh (Helper6.Big.mark d)) :
    (Helper6.Big.big (Helper6.Big.mark d)).cell q = d.cell q.1.1 := rfl

/-- Sign, value and wall conclusions of the slot actions on the assembled sheets. -/
theorem summary (hn : 3 ≤ n) (d : Sheets n S X)
    (r : ∀ a : Fin (n + 1), Fin N → Helper6.Big.Slot (Helper6.Big.mark d) a) :
    (∀ c, Function.Involutive (Helper6.Slots.edgeAct hn (Helper6.Big.mark d) r c)) ∧
    (∀ c e, Helper6.Bent.Next c e →
      Function.Commute (Helper6.Slots.edgeAct hn (Helper6.Big.mark d) r c)
        (Helper6.Slots.edgeAct hn (Helper6.Big.mark d) r e)) ∧
    (∀ c p, sheetSign d (Helper6.Slots.edgeAct hn (Helper6.Big.mark d) r c p) =
      -sheetSign d p) ∧
    (∀ c b, Helper6.Slots.At c b → ∀ p,
      (Helper6.Big.big (Helper6.Big.mark d)).cell
          (Helper6.Slots.edgeAct hn (Helper6.Big.mark d) r c p).1
          (OMA.S_mo_8724.SmallChains.vx b) =
        (Helper6.Big.big (Helper6.Big.mark d)).cell p.1
          (OMA.S_mo_8724.SmallChains.vx b)) ∧
    (∀ c p, (Helper6.Slots.edgeAct hn (Helper6.Big.mark d) r c p).2 = p.2) ∧
    (∀ (L : Face n) c, (∀ b, Helper6.Slots.At c b → b ∈ L.val) →
      Function.Commute (Helper6.Slots.rho (Helper6.Big.mark d) L)
        (Helper6.Slots.edgeAct hn (Helper6.Big.mark d) r c)) ∧
    (∀ L, Function.Involutive (Helper6.Slots.rho (Helper6.Big.mark d) L)) ∧
    (∀ L p, sheetSign d (Helper6.Slots.rho (Helper6.Big.mark d) L p) =
      -sheetSign d p) ∧
    (∀ (L : Face n) (a : Fin (n + 1)), a ∈ L.val → ∀ p,
      (Helper6.Big.big (Helper6.Big.mark d)).cell
          (Helper6.Slots.rho (Helper6.Big.mark d) L p).1
          (OMA.S_mo_8724.SmallChains.vx a) =
        (Helper6.Big.big (Helper6.Big.mark d)).cell p.1
          (OMA.S_mo_8724.SmallChains.vx a)) ∧
    (∀ L p, (Helper6.Slots.rho (Helper6.Big.mark d) L p).2 = !p.2) :=
  ⟨Helper6.Slots.edgeAct_inv _ _ r, Helper6.Slots.edgeAct_comm _ _ r,
    Helper6.Slots.edgeAct_sign _ _ r,
    fun c b h p => Helper6.Slots.edgeAct_value _ _ r c h p,
    fun _ _ => rfl,
    fun L c h => Helper6.Slots.rho_edge _ _ r c h,
    fun L => Helper6.Slots.rho_inv _ L,
    fun L p => Helper6.Slots.rho_sign _ L p,
    fun L a h p => Helper6.Slots.rho_value _ h p,
    fun _ _ => rfl⟩

/-- The assembled surface is smooth, compact and nonempty. -/
theorem surface_bundle [Finite S] [Nonempty S] (hn : 3 ≤ n) (d : Sheets n S X)
    (r : ∀ a : Fin (n + 1), Fin N → Helper6.Big.Slot (Helper6.Big.mark d) a)
    {τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}
    (hk : Helper6.Bent.Knots n (2 * N + 2) τ k) (h0 : 0 < ε) (h1 : ε < 1)
    [TopologicalSpace (ShM d)] [DiscreteTopology (ShM d)] :
    IsSmooth ((hk.regular h0 h1).surface (laws hn d r hk h0 h1)) ∧
      CompactSpace ((hk.regular h0 h1).surface (laws hn d r hk h0 h1)).Carrier ∧
      Nonempty ((hk.regular h0 h1).surface (laws hn d r hk h0 h1)).Carrier := by
  haveI : Nonempty (ShM d) :=
    ⟨(((Classical.arbitrary S, fun _ => false), 1, false), false)⟩
  exact ⟨Helper6.Polygon.Regular.surface_smooth _ _,
    Helper6.Polygon.Regular.surface_compact _ _,
    Helper6.Polygon.Regular.surface_nonempty _ _ (region_nonempty hk h0 h1)⟩

/-- With the equally spaced knots, the assembled surface exists with all three
properties. -/
theorem exists_surface [Finite S] [Nonempty S] (hn : 3 ≤ n) (d : Sheets n S X)
    (r : ∀ a : Fin (n + 1), Fin N → Helper6.Big.Slot (Helper6.Big.mark d) a)
    {τ ε : ℝ} (ht : 0 < τ) (hs : (2 * (n : ℝ) + 2) * τ < 1) (h0 : 0 < ε)
    (h1 : ε < 1) [TopologicalSpace (ShM d)] [DiscreteTopology (ShM d)] :
    ∃ k, ∃ hk : Helper6.Bent.Knots n (2 * N + 2) τ k,
      IsSmooth ((hk.regular h0 h1).surface (laws hn d r hk h0 h1)) ∧
        CompactSpace ((hk.regular h0 h1).surface (laws hn d r hk h0 h1)).Carrier ∧
        Nonempty ((hk.regular h0 h1).surface (laws hn d r hk h0 h1)).Carrier := by
  obtain ⟨k, hk⟩ := Helper6.Bent.knots_exist hn ht hs (2 * N + 2)
  exact ⟨k, hk, surface_bundle hn d r hk h0 h1⟩

/-- The assembled surface as two-dimensional manifold data. -/
theorem exists_manifold [Finite S] [Nonempty S] (hn : 3 ≤ n) (d : Sheets n S X)
    (r : ∀ a : Fin (n + 1), Fin N → Helper6.Big.Slot (Helper6.Big.mark d) a)
    {τ ε : ℝ} (ht : 0 < τ) (hs : (2 * (n : ℝ) + 2) * τ < 1) (h0 : 0 < ε)
    (h1 : ε < 1) [TopologicalSpace (ShM d)] [DiscreteTopology (ShM d)] :
    ∃ F : ManifoldData 2, IsSmooth F ∧ CompactSpace F.Carrier ∧
      Nonempty F.Carrier ∧
      ∃ k, ∃ hk : Helper6.Bent.Knots n (2 * N + 2) τ k,
        F = (hk.regular h0 h1).surface (laws hn d r hk h0 h1) := by
  obtain ⟨k, hk, h⟩ := exists_surface hn d r ht hs h0 h1
  exact ⟨_, h.1, h.2.1, h.2.2, k, hk, rfl⟩

/-- With the discrete topology on the assembled sheets, no topology hypothesis
is left in the statement. -/
theorem exists_manifold_discrete [Finite S] [Nonempty S] (hn : 3 ≤ n)
    (d : Sheets n S X)
    (r : ∀ a : Fin (n + 1), Fin N → Helper6.Big.Slot (Helper6.Big.mark d) a)
    {τ ε : ℝ} (ht : 0 < τ) (hs : (2 * (n : ℝ) + 2) * τ < 1) (h0 : 0 < ε)
    (h1 : ε < 1) :
    ∃ F : ManifoldData 2, IsSmooth F ∧ CompactSpace F.Carrier ∧
      Nonempty F.Carrier := by
  letI : TopologicalSpace (ShM d) := ⊥
  letI : DiscreteTopology (ShM d) := ⟨rfl⟩
  obtain ⟨F, hsm, hcp, hne, -⟩ := exists_manifold hn d r ht hs h0 h1
  exact ⟨F, hsm, hcp, hne⟩

end
end Helper6.Assemble

namespace Helper6.Bent
open Helper6.Polygon Helper6.Chart
/-- A finite family of strips around pairwise disjoint segments, with pairwise
disjoint ribbons. One width scale works for the whole family. -/
theorem strips_family {C R : Type} [Finite C] [Finite R] {l : C → Plane → ℝ}
    {pc qc rc : C → ℝ} (hl : ∀ c x, l c x = pc c * x.1 + qc c * x.2 + rc c)
    {α β : R → C} {X Y : R → Plane}
    (hne : ∀ a, α a ≠ β a)
    (zX : ∀ a, l (α a) (X a) = 0) (zY : ∀ a, l (β a) (Y a) = 0)
    (pX : ∀ a, ∀ c, c ≠ α a → 0 < l c (X a))
    (pY : ∀ a, ∀ c, c ≠ β a → 0 < l c (Y a))
    (hseg : ∀ a b, a ≠ b → Disjoint (segment ℝ (X a) (Y a)) (segment ℝ (X b) (Y b))) :
    ∃ (A B : R → ℝ → Plane) (P Q : R → ℝ → ℝ) (T : R → Plane → ℝ),
      (∀ a, Strip l (α a) (β a) (A a) (B a) (P a) (Q a) (T a)) ∧
        ∀ a b, a ≠ b → ∀ x ∈ region l, T a x ∈ span → T b x ∉ span := by
  classical
  rcases isEmpty_or_nonempty R with hR | hR
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
      fun a => (hR.false a).elim, fun a => (hR.false a).elim⟩
  · letI : Fintype R := Fintype.ofFinite R
    have hcomp : ∀ a, IsCompact (segment ℝ (X a) (Y a)) := fun a => by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have pick : ∀ a b, ∃ η : ℝ, 0 < η ∧ (a ≠ b → Disjoint
        (Metric.thickening η (segment ℝ (X a) (Y a)))
        (Metric.thickening η (segment ℝ (X b) (Y b)))) := by
      intro a b
      by_cases hab : a = b
      · exact ⟨1, one_pos, fun h => absurd hab h⟩
      · obtain ⟨η, hη, hd⟩ :=
          (hseg a b hab).exists_thickenings (hcomp a) (hcomp b).isClosed
        exact ⟨η, hη, fun _ => hd⟩
    choose η0 hη0 hdisj using pick
    obtain ⟨⟨a0, b0⟩, -, hmin⟩ := Finset.exists_min_image (s := Finset.univ)
      (fun q : R × R => η0 q.1 q.2) ⟨(hR.some, hR.some), Finset.mem_univ _⟩
    set η : ℝ := η0 a0 b0 with hηdef
    have hη : 0 < η := hη0 a0 b0
    have hle : ∀ a b, η ≤ η0 a b := fun a b => hmin (a, b) (Finset.mem_univ _)
    have hchoice : ∀ a, ∃ δ : ℝ, 0 < δ ∧
        Strip l (α a) (β a) (slide (X a) (-qc (α a), pc (α a)) (l (α a) (Y a)) δ)
          (slide (Y a) (-qc (β a), pc (β a)) (-l (β a) (X a)) δ)
          (fun s => l (α a) (slide (Y a) (-qc (β a), pc (β a)) (-l (β a) (X a)) δ s))
          (fun s => l (β a) (slide (X a) (-qc (α a), pc (α a)) (l (α a) (Y a)) δ s))
          (across (X a) (Y a) δ) ∧
        (∀ s ∈ span, dist (slide (X a) (-qc (α a), pc (α a)) (l (α a) (Y a)) δ s) (X a) < η ∧
          dist (slide (Y a) (-qc (β a), pc (β a)) (-l (β a) (X a)) δ s) (Y a) < η) := by
      intro a
      obtain ⟨δ₀, hδ₀, H⟩ := strip_near (hne a) hl (zX a) (zY a) (pX a) (pY a) hη
      exact ⟨δ₀ / 2, by linarith, H (δ₀ / 2) (by linarith) (by linarith)⟩
    choose! δ hδ Hstrip Hclose using hchoice
    refine ⟨fun a => slide (X a) (-qc (α a), pc (α a)) (l (α a) (Y a)) (δ a),
      fun a => slide (Y a) (-qc (β a), pc (β a)) (-l (β a) (X a)) (δ a),
      fun a s => l (α a) (slide (Y a) (-qc (β a), pc (β a)) (-l (β a) (X a)) (δ a) s),
      fun a s => l (β a) (slide (X a) (-qc (α a), pc (α a)) (l (α a) (Y a)) (δ a) s),
      fun a => across (X a) (Y a) (δ a), Hstrip, ?_⟩
    intro a b hab x hx ha hb
    have hxa : x ∈ Metric.thickening η (segment ℝ (X a) (Y a)) :=
      strip_close (Hstrip a) (Hclose a) hx ha
    have hxb : x ∈ Metric.thickening η (segment ℝ (X b) (Y b)) :=
      strip_close (Hstrip b) (Hclose b) hx hb
    have hd : Disjoint (Metric.thickening η (segment ℝ (X a) (Y a)))
        (Metric.thickening η (segment ℝ (X b) (Y b))) :=
      ((hdisj a b hab).mono (Metric.thickening_mono (hle a b) _)
        (Metric.thickening_mono (hle a b) _))
    exact Set.disjoint_left.mp hd hxa hxb

end Helper6.Bent

namespace Helper6
theorem baseCore_baseSet {α : Type} [DecidableEq α] [Fintype α] {F : Type} [TopologicalSpace F]
    {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ * (1 + (Fintype.card α : ℝ) ^ 2) ≤ 1) (h : Wall α → F ≃ₜ F)
    (h2 : ∀ c, h c * h c = 1) (hc : ∀ c d : Wall α, c.1 ⊆ d.1 → Commute (h c) (h d))
    (i : Wall α → Bool) :
    (baseCore hδ hδ' h h2 hc).baseSet i = {b | ∀ c, -Real.sqrt δ < side (i c) (b.1.2 c)} := rfl
end Helper6
/-! Round 5: helper-3 of round 4 (Helper2.Large bundle tiles), then round 5 lemmas. -/

namespace Helper2.Large
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology Helper2.Wall Helper6
open scoped Manifold ContDiff
open Finset
variable {n : ℕ} {δ τ r : ℝ} {P : Plan n δ τ r}

/-- The base point over a tile point for one choice of signs: signed square roots of the wall functions. -/
noncomputable def basePtOf (i : Wall (Fin (n - 1)) → Bool) (z : Tile n δ τ) :
    {p // baseEq (α := Fin (n - 1)) δ p = 0} :=
  ⟨(z.val.1, fun c => Helper6.side (i c) (Real.sqrt (ell δ z.val.1 c.1))), by
    refine Prod.ext z.property.total (funext fun c => ?_)
    change Helper6.side (i c) (Real.sqrt (ell δ z.val.1 c.1)) ^ 2 - ell δ z.val.1 c.1 = 0
    cases i c <;> simp [Helper6.side, Real.sq_sqrt (z.property.base c.1 c.2)]⟩

theorem continuous_basePtOf (i : Wall (Fin (n - 1)) → Bool) : Continuous (basePtOf (n := n) (δ := δ) (τ := τ) i) := by
  have hf : Continuous (fun z : Tile n δ τ => z.val.1) :=
    continuous_fst.comp continuous_subtype_val
  refine Continuous.subtype_mk (hf.prodMk (continuous_pi fun c => ?_)) _
  have h1 : Continuous (fun w : TileAmbient n => ell δ w.1 c.1) := by
    unfold ell lam
    fun_prop
  have h : Continuous (fun z : Tile n δ τ => ell δ z.val.1 c.1) :=
    h1.comp continuous_subtype_val
  change Continuous (fun z : Tile n δ τ => Helper6.side (i c) (Real.sqrt (ell δ z.val.1 c.1)))
  cases i c
  · exact h.sqrt.neg
  · exact h.sqrt

noncomputable def basePtMap (i : Wall (Fin (n - 1)) → Bool) :
    C(Tile n δ τ, {p // baseEq (α := Fin (n - 1)) δ p = 0}) :=
  ⟨basePtOf i, continuous_basePtOf i⟩

variable {F : Type} [TopologicalSpace F] {hδ : 0 < δ}
  {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
  {h : Wall (Fin (n - 1)) → F ≃ₜ F} {h2 : ∀ c, h c * h c = 1}
  {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}

theorem basePtOf_mem (i : Wall (Fin (n - 1)) → Bool) (z : Tile n δ τ) :
    basePtOf i z ∈ (baseCore hδ hb h h2 hc).baseSet i := by
  rw [baseCore_baseSet]
  intro c
  change -Real.sqrt δ < Helper6.side (i c) (Helper6.side (i c) (Real.sqrt (ell δ z.val.1 c.1)))
  have h1 := Real.sqrt_pos.mpr hδ
  have h2 := Real.sqrt_nonneg (ell δ z.val.1 c.1)
  cases i c <;> simp only [Helper6.side, Bool.false_eq_true, if_false, if_true, neg_neg] <;>
    exact lt_of_lt_of_le (neg_lt_zero.mpr h1) h2

theorem basePtOf_eq {i j : Wall (Fin (n - 1)) → Bool} {z z' : Tile n δ τ}
    (hz : ∀ c : Wall (Fin (n - 1)), 0 < ell δ z.val.1 c.1)
    (he : basePtOf i z = basePtOf j z') : i = j ∧ z.val.1 = z'.val.1 := by
  have hx : z.val.1 = z'.val.1 := congrArg (fun b => b.1.1) he
  refine ⟨funext fun c => ?_, hx⟩
  have h1 : Helper6.side (i c) (Real.sqrt (ell δ z.val.1 c.1)) =
      Helper6.side (j c) (Real.sqrt (ell δ z'.val.1 c.1)) :=
    congrFun (congrArg (fun b => b.1.2) he) c
  rw [← hx] at h1
  have hpos : 0 < Real.sqrt (ell δ z.val.1 c.1) := Real.sqrt_pos.mpr (hz c)
  have key : ∀ a b : Bool, Helper6.side a (Real.sqrt (ell δ z.val.1 c.1)) =
      Helper6.side b (Real.sqrt (ell δ z.val.1 c.1)) → a = b := by
    intro a b hab
    cases a <;> cases b <;>
      simp only [Helper6.side, Bool.false_eq_true, if_false, if_true] at hab
    all_goals first | rfl | (exfalso; linarith)
  exact key _ _ h1

/-- The candidate tile map: base point and fiber point read in the trivialization of one sign vector. -/
noncomputable def bundlePut {S : Type} (ι : S → (Wall (Fin (n - 1)) → Bool))
    (basePt : S → C(Tile n δ τ, {p // baseEq (α := Fin (n - 1)) δ p = 0}))
    (fibPt : S → C(Tile n δ τ, F)) (s : S) (z : Tile n δ τ) :
    (baseCore hδ hb h h2 hc).TotalSpace :=
  ((baseCore hδ hb h h2 hc).localTriv (ι s)).toOpenPartialHomeomorph.symm (basePt s z, fibPt s z)

theorem triv_symm_embedding (i : Wall (Fin (n - 1)) → Bool) :
    IsOpenEmbedding (fun y : ((baseCore hδ hb h h2 hc).localTriv i).target =>
      ((baseCore hδ hb h h2 hc).localTriv i).toOpenPartialHomeomorph.symm y.val) :=
  (((baseCore hδ hb h h2 hc).localTriv i).toOpenPartialHomeomorph.symm).isOpenEmbedding_restrict

theorem bundlePut_continuous {S : Type} (ι : S → (Wall (Fin (n - 1)) → Bool))
    (basePt : S → C(Tile n δ τ, {p // baseEq (α := Fin (n - 1)) δ p = 0}))
    (fibPt : S → C(Tile n δ τ, F))
    (Hmem : ∀ s z, basePt s z ∈ (baseCore hδ hb h h2 hc).baseSet (ι s)) (s : S) :
    Continuous (bundlePut (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc) ι basePt fibPt s) := by
  have hpair : Continuous (fun z : Tile n δ τ =>
      (⟨(basePt s z, fibPt s z), ⟨Hmem s z, trivial⟩⟩ :
        ((baseCore hδ hb h h2 hc).localTriv (ι s)).target)) :=
    Continuous.subtype_mk ((basePt s).continuous.prodMk (fibPt s).continuous) _
  exact (triv_symm_embedding (ι s)).continuous.comp hpair

noncomputable def bundlePutMap {S : Type} (ι : S → (Wall (Fin (n - 1)) → Bool))
    (basePt : S → C(Tile n δ τ, {p // baseEq (α := Fin (n - 1)) δ p = 0}))
    (fibPt : S → C(Tile n δ τ, F))
    (Hmem : ∀ s z, basePt s z ∈ (baseCore hδ hb h h2 hc).baseSet (ι s)) (s : S) :
    C(Tile n δ τ, (baseCore hδ hb h h2 hc).TotalSpace) :=
  ⟨bundlePut ι basePt fibPt s, bundlePut_continuous ι basePt fibPt Hmem s⟩

theorem proj_bundlePut {S : Type} (ι : S → (Wall (Fin (n - 1)) → Bool))
    (basePt : S → C(Tile n δ τ, {p // baseEq (α := Fin (n - 1)) δ p = 0}))
    (fibPt : S → C(Tile n δ τ, F)) (s : S) (z : Tile n δ τ) :
    (baseCore hδ hb h h2 hc).proj (bundlePut ι basePt fibPt s z) = basePt s z := rfl

theorem triv_bundlePut {S : Type} (ι : S → (Wall (Fin (n - 1)) → Bool))
    (basePt : S → C(Tile n δ τ, {p // baseEq (α := Fin (n - 1)) δ p = 0}))
    (fibPt : S → C(Tile n δ τ, F))
    (Hmem : ∀ s z, basePt s z ∈ (baseCore hδ hb h h2 hc).baseSet (ι s)) (s : S) (z : Tile n δ τ) :
    ((baseCore hδ hb h h2 hc).localTriv (ι s)).toOpenPartialHomeomorph
      (bundlePut ι basePt fibPt s z) = (basePt s z, fibPt s z) :=
  ((baseCore hδ hb h h2 hc).localTriv (ι s)).toOpenPartialHomeomorph.right_inv ⟨Hmem s z, trivial⟩

theorem mem_candidate {S : Type} (ι : S → (Wall (Fin (n - 1)) → Bool)) (s : S) (z : Tile n δ τ) :
    basePtMap (ι s) z ∈ (baseCore hδ hb h h2 hc).baseSet (ι s) :=
  basePtOf_mem (ι s) z

theorem sign_candidate {S : Type} (ι : S → (Wall (Fin (n - 1)) → Bool))
    (Hell : ∀ p : Tile n δ τ, coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) →
      ∀ c : Wall (Fin (n - 1)), 0 < ell δ p.val.1 c.1)
    (s : S) (p : Tile n δ τ) (s' : S) (p' : Tile n δ τ)
    (hp : coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)))
    (he : basePtMap (ι s) p = basePtMap (ι s') p') : ι s = ι s' :=
  (basePtOf_eq (Hell p hp) he).1

theorem tile_x_bounds (hδ : 0 < δ) (z : Tile n δ τ) (i : Fin (n - 1)) :
    0 ≤ z.val.1 i ∧ z.val.1 i ≤ (Fintype.card (Fin (n - 1)) : ℝ) ^ 2 := by
  have h0 : lam z.val.1 univ = 0 := z.property.total
  have hx : ∀ c, IsWall c → 0 ≤ ell δ z.val.1 c := z.property.base
  have h1 : ∀ i, 0 ≤ z.val.1 i := fun i => by
    by_cases hu : ({i} : Finset (Fin (n - 1))) = univ
    · rw [← hu] at h0
      simp only [lam, sum_singleton, card_singleton, Nat.cast_one, one_pow] at h0
      linarith
    · have h9 := hx {{i}} ⟨singleton_nonempty _, by simp, by simpa using hu⟩
      simp only [ell, lam, sum_singleton, card_singleton, Nat.cast_one, one_pow, mul_one] at h9
      linarith
  have h2 : ∑ i, z.val.1 i = (Fintype.card (Fin (n - 1)) : ℝ) ^ 2 := by
    have h9 := z.property.total
    simp only [lam, card_univ] at h9
    exact sub_eq_zero.mp h9
  exact ⟨h1 i, h2 ▸ single_le_sum (fun j _ => h1 j) (mem_univ i)⟩

theorem tile_panel_bounds (hn : 2 ≤ n) (z : Tile n δ τ) :
    0 ≤ z.val.2.1 ∧ z.val.2.1 ≤ (n : ℝ) ^ 2 + |τ| ∧
      -((n : ℝ) ^ 2 + |τ|) ≤ z.val.2.2 ∧ z.val.2.2 ≤ (n : ℝ) ^ 2 + |τ| := by
  have hp := z.property.panel
  have t0 : τ ≤ z.val.2.2 := by
    have h9 := hp.tangent ⟨0, by omega⟩
    simpa [parSign] using h9
  have adj0 : |z.val.2.1| ≤ z.val.2.2 := by
    have h9 := hp.adjacent ⟨0, by omega⟩
    simpa [parSign] using h9
  have tn : τ ≤ z.val.2.2 - 2 * (n : ℝ) * z.val.2.1 + (n : ℝ) ^ 2 := by
    have h9 := hp.tangent ⟨n, by omega⟩
    simp only [parSign] at h9
    have hn1 : ((⟨n, by omega⟩ : Fin (n + 1)).val : ℝ) = (n : ℝ) := by simp
    rw [hn1] at h9
    linarith [h9]
  have hp1 : 0 ≤ z.val.2.1 := by
    by_contra hneg
    push_neg at hneg
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hnp : (n : ℝ) * z.val.2.1 < z.val.2.1 := by
      have h9 := mul_neg_of_pos_of_neg (show (0 : ℝ) < (n : ℝ) - 1 by linarith) hneg
      linarith [h9]
    have hna := neg_le_abs z.val.2.1
    linarith [hp.top, adj0, hna, hnp, hneg]
  have hnp1 : (n : ℝ) * z.val.2.1 ≤ (n : ℝ) ^ 2 - τ := by linarith [tn, hp.top]
  have hp1n : z.val.2.1 ≤ (n : ℝ) * z.val.2.1 :=
    le_mul_of_one_le_left hp1 (by exact_mod_cast (show 1 ≤ n by omega))
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  refine ⟨hp1, by linarith [hnp1, hp1n, neg_le_abs τ], by linarith [t0, neg_le_abs τ, hn2, abs_nonneg τ],
    by linarith [hp.top, hnp1, neg_le_abs τ]⟩

theorem tile_compact (hn : 2 ≤ n) (hδ : 0 < δ) : CompactSpace (Tile n δ τ) := by
  have e1 : Continuous (fun w : TileAmbient n => lam w.1 univ) := by
    unfold lam
    fun_prop
  have e2 : ∀ c : Finset (Finset (Fin (n - 1))),
      Continuous (fun w : TileAmbient n => ell δ w.1 c) := fun c => by
    unfold ell lam
    fun_prop
  have e3 : ∀ d : Chord n, Continuous (fun w : TileAmbient n => parSign w.2 d) := fun d => by
    unfold parSign
    fun_prop
  have hpanel : IsClosed {w : TileAmbient n | InPanel n τ w.2} := by
    have hset : {w : TileAmbient n | InPanel n τ w.2} =
        {w : TileAmbient n | w.2.2 ≤ (n : ℝ) * w.2.1} ∩
          (⋂ a : Fin (n + 1), {w : TileAmbient n | τ ≤ parSign w.2 (a, a)}) ∩
          (⋂ a : Fin (n + 1), {w : TileAmbient n | |w.2.1 - (a.val : ℝ)| ≤ parSign w.2 (a, a)}) := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h9 => ⟨⟨h9.top, h9.tangent⟩, h9.adjacent⟩, fun h9 => ⟨h9.1.1, h9.1.2, h9.2⟩⟩
    rw [hset]
    refine ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun a => isClosed_le continuous_const (e3 (a, a)))).inter
      (isClosed_iInter fun a => isClosed_le (by fun_prop) (e3 (a, a)))
  have hcl : IsClosed {w : TileAmbient n | OnTile (n := n) δ τ w.1 w.2} := by
    have hset : {w : TileAmbient n | OnTile (n := n) δ τ w.1 w.2} =
        {w : TileAmbient n | lam w.1 univ = 0} ∩
          (⋂ c : Finset (Finset (Fin (n - 1))), ⋂ _ : IsWall c,
            {w : TileAmbient n | 0 ≤ ell δ w.1 c}) ∩
          {w : TileAmbient n | InPanel n τ w.2} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h9 => ⟨⟨h9.total, fun c hc => h9.base c hc⟩, h9.panel⟩,
        fun h9 => ⟨h9.1.1, fun c hc => h9.1.2 c hc, h9.2⟩⟩
    rw [hset]
    refine ((isClosed_singleton.preimage e1).inter
      (isClosed_iInter fun c => isClosed_iInter fun _ =>
        isClosed_le continuous_const (e2 c))).inter hpanel
  let M : ℝ := (Fintype.card (Fin (n - 1)) : ℝ) ^ 2
  let R : ℝ := (n : ℝ) ^ 2 + |τ|
  have hR : 0 ≤ R := add_nonneg (sq_nonneg _) (abs_nonneg _)
  refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hcl
    (((Metric.isBounded_Icc (fun _ : Fin (n - 1) => (0 : ℝ)) (fun _ => M)).prod
      ((Metric.isBounded_Icc (-R) R).prod (Metric.isBounded_Icc (-R) R))).subset ?_))
  intro w hw
  have hx := fun i => tile_x_bounds hδ ⟨w, hw⟩ i
  obtain ⟨hp1, hp1R, hp2lo, hp2hi⟩ := tile_panel_bounds hn ⟨w, hw⟩
  exact ⟨⟨fun i => (hx i).1, fun i => (hx i).2⟩, ⟨by linarith, hp1R⟩, hp2lo, hp2hi⟩

theorem coords_range_bounded (hn : 2 ≤ n) (hδ : 0 < δ) :
    Bornology.IsBounded (Set.range (coords (n := n) δ τ)) := by
  letI : CompactSpace (Tile n δ τ) := tile_compact hn hδ
  have h1 : IsCompact (Set.range (coords (n := n) δ τ)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image (coords (n := n) δ τ).continuous
  exact h1.isBounded

/-- A large chart on the total space checked on pieces, as in the annulus times box charts. -/
theorem largeAt_bundle_of_pieces {A : Set (baseCore hδ hb h h2 hc).TotalSpace}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : Set V}
    {φ : C(N, (baseCore hδ hb h h2 hc).TotalSpace)} (hN : IsOpen N) (hbd : Bornology.IsBounded N)
    (hφ : IsOpenEmbedding φ) {ιc : Type} [Nonempty ιc] {J : Set N} {C : ιc → Set N}
    (hJ : _root_.IsPreconnected J) (hC : ∀ i, _root_.IsPreconnected (C i))
    (hm : ∀ i, (J ∩ C i).Nonempty) (hA : ∀ i, ∀ v ∈ J ∪ C i, φ v ∈ A)
    (hd : Dense (⋃ i, C i)) (v : N) : LargeAt A (φ v) :=
  LargeAt.of_pieces hN hbd hφ hJ hC hm hA hd v

/-- The local tiling data on the total space from a formula for the tile maps in bundle
trivializations. The interior of the coordinate range and the coordinate range itself serve as
the two coordinate sets. -/
theorem local_of_bundle (hn : 2 ≤ n) {S I : Type} {ν : Fin (n + 1) → Equiv.Perm I} {a : S → I}
    {f : C((baseCore hδ hb h h2 hc).TotalSpace, Gluing ν)} (D : P.Tiles a f) (e : S → ℤ)
    (ι : S → (Wall (Fin (n - 1)) → Bool))
    (basePt : S → C(Tile n δ τ, {p // baseEq (α := Fin (n - 1)) δ p = 0}))
    (fibPt : S → C(Tile n δ τ, F))
    (Hput : ∀ s z, D.put s z = bundlePut ι basePt fibPt s z)
    (Hmem : ∀ s z, basePt s z ∈ (baseCore hδ hb h h2 hc).baseSet (ι s))
    (Hsign : ∀ s p s' p', coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) →
      basePt s p = basePt s' p' → ι s = ι s')
    (Hsep : ∀ s p s' p', coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) →
      ι s = ι s' → basePt s p = basePt s' p' → fibPt s p = fibPt s' p' → s = s' ∧ p = p')
    (Hpair : ∀ s, IsOpenEmbedding
      (fun p : coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ)) =>
        (⟨(basePt s p.1, fibPt s p.1), ⟨Hmem s p.1, trivial⟩⟩ :
          ((baseCore hδ hb h h2 hc).localTriv (ι s)).target)))
    (Hpre : Dense (coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ))))
    {K : Set (Fin n → ℝ)} (hK : Bornology.IsBounded K)
    (hMK : interior (Set.range (coords (n := n) δ τ)) ⊆ K)
    {A : Set (baseCore hδ hb h h2 hc).TotalSpace}
    (Htiles : ∀ s p, coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) → D.put s p ∈ A)
    (Hcharts : ∀ x, SmallAt A x ∨ LargeAt A x)
    (Hwalls : ∀ x ∈ A, (∃ s p, coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) ∧
        D.put s p = x) ∨
      WallNear (coords δ τ) D.put e (interior (Set.range (coords (n := n) δ τ)))
        K x) :
    Local D e (interior (Set.range (coords (n := n) δ τ))) K A := by
  refine ⟨isOpen_interior, interior_subset, hK, hMK, ?_, ?_, ?_, Htiles, Hcharts,
    Hwalls, back_interior P P.patch.mid⟩
  · intro s p s' p' hp hEq
    have hbase : basePt s p = basePt s' p' := by
      have h1 := congrArg (baseCore hδ hb h h2 hc).proj hEq
      rw [Hput s p, Hput s' p', proj_bundlePut, proj_bundlePut] at h1
      exact h1
    have hι := Hsign s p s' p' hp hbase
    have hfib : fibPt s p = fibPt s' p' := by
      have h1 := congrArg (((baseCore hδ hb h h2 hc).localTriv (ι s)).toOpenPartialHomeomorph) hEq
      have h2 := triv_bundlePut ι basePt fibPt Hmem s p
      have h3 := triv_bundlePut ι basePt fibPt Hmem s' p'
      rw [← hι] at h3
      rw [Hput s p, Hput s' p', h2, h3] at h1
      exact congrArg Prod.snd h1
    exact Hsep s p s' p' hp hι hbase hfib
  · intro s
    have heq : (fun p : coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ)) =>
        D.put s p) =
        (fun y : ((baseCore hδ hb h h2 hc).localTriv (ι s)).target =>
          ((baseCore hδ hb h h2 hc).localTriv (ι s)).toOpenPartialHomeomorph.symm y.val) ∘
          (fun p : coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ)) =>
            (⟨(basePt s p.1, fibPt s p.1), ⟨Hmem s p.1, trivial⟩⟩ :
              ((baseCore hδ hb h h2 hc).localTriv (ι s)).target)) :=
      funext fun p => Hput s p.1
    rw [heq]
    exact (triv_symm_embedding (ι s)).comp (Hpair s)
  · intro x
    obtain ⟨s, z, rfl⟩ := D.cover x
    have hsub : D.put s '' (coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ))) ⊆
        {x | ∃ s p, coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) ∧ D.put s p = x} := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨s, p, hp, rfl⟩
    have h1 : D.put s z ∈ closure
        (D.put s '' (coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ)))) := by
      have h2 := image_closure_subset_closure_image (D.put s).continuous
        (s := coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ)))
      refine h2 ?_
      rw [Hpre.closure_eq]
      exact ⟨z, trivial, rfl⟩
    exact closure_mono hsub h1

/-- The candidate tile maps assemble into a tiling once covering, separation at generic tile
points and the image formula are known. -/
noncomputable def tilesOfBundle {S I : Type} {ν : Fin (n + 1) → Equiv.Perm I} {a : S → I}
    {f : C((baseCore hδ hb h h2 hc).TotalSpace, Gluing ν)}
    (ι : S → (Wall (Fin (n - 1)) → Bool))
    (basePt : S → C(Tile n δ τ, {p // baseEq (α := Fin (n - 1)) δ p = 0}))
    (fibPt : S → C(Tile n δ τ, F))
    (Hmem : ∀ s z, basePt s z ∈ (baseCore hδ hb h h2 hc).baseSet (ι s))
    (hcover : ∀ x : (baseCore hδ hb h h2 hc).TotalSpace, ∃ s z, bundlePut ι basePt fibPt s z = x)
    (hsep : ∀ z, (∀ L, ¬TileFaces r z L) →
      Function.Injective (fun s => bundlePut (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc) ι basePt fibPt s z))
    (himage : ∀ s z, f (bundlePut ι basePt fibPt s z) = Gluing.incl ν (a s) (P.map z) ∨
      (∃ i, (P.map z).val i = 0) ∧
        (∃ i, (Gluing.coord ν (f (bundlePut ι basePt fibPt s z))).val i = 0)) :
    P.Tiles a f where
  put s := bundlePutMap ι basePt fibPt Hmem s
  cover := hcover
  sep := hsep
  image := himage

end Helper2.Large



namespace Helper2.Large
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology Helper6
open Finset
variable {n : ℕ} {δ τ r : ℝ}

theorem lam_comb (x y : Fin (n - 1) → ℝ) {a b : ℝ} (hab : a + b = 1)
    (B : Finset (Fin (n - 1))) :
    lam (a • x + b • y) B = a * lam x B + b * lam y B := by
  unfold lam
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination (B.card : ℝ) ^ 2 * hab

theorem ell_comb (x y : Fin (n - 1) → ℝ) {a b : ℝ} (hab : a + b = 1)
    (c : Finset (Finset (Fin (n - 1)))) :
    ell δ (a • x + b • y) c = a * ell δ x c + b * ell δ y c := by
  unfold ell
  rw [Finset.sum_congr rfl fun B _ => lam_comb x y hab B, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination δ * (c.card : ℝ) ^ 2 * hab

theorem parSign_comb (p q : ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) (d : Chord n) :
    parSign (a • p + b • q) d = a * parSign p d + b * parSign q d := by
  unfold parSign
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (-((d.1.val : ℝ) * d.2.val)) * hab

theorem tile_convex : Convex ℝ {z : TileAmbient n | OnTile (n := n) δ τ z.1 z.2} := by
  intro z hz w hw a b ha hb hab
  obtain ⟨hz1, hz2, ⟨hz3, hz4, hz5⟩⟩ := hz
  obtain ⟨hw1, hw2, ⟨hw3, hw4, hw5⟩⟩ := hw
  refine ⟨?_, fun c hc => ?_, ⟨?_, fun i => ?_, fun i => ?_⟩⟩
  · change lam (a • z.1 + b • w.1) univ = 0
    rw [lam_comb _ _ hab, hz1, hw1]
    ring
  · change 0 ≤ ell δ (a • z.1 + b • w.1) c
    rw [ell_comb _ _ hab]
    have h1 := hz2 c hc
    have h2 := hw2 c hc
    nlinarith [mul_nonneg ha h1, mul_nonneg hb h2]
  · change a * z.2.2 + b * w.2.2 ≤ (n : ℝ) * (a * z.2.1 + b * w.2.1)
    nlinarith [mul_le_mul_of_nonneg_left hz3 ha, mul_le_mul_of_nonneg_left hw3 hb]
  · change τ ≤ parSign (a • z.2 + b • w.2) (i, i)
    rw [parSign_comb _ _ hab]
    have h1 := hz4 i
    have h2 := hw4 i
    have ht : τ = a * τ + b * τ := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · change |(a • z.2 + b • w.2).1 - i.val| ≤ parSign (a • z.2 + b • w.2) (i, i)
    rw [parSign_comb _ _ hab]
    have h1 := hz5 i
    have h2 := hw5 i
    have he : (a • z.2 + b • w.2).1 - i.val = a * (z.2.1 - i.val) + b * (w.2.1 - i.val) := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination (i.val : ℝ) * hab
    rw [he]
    calc |a * (z.2.1 - i.val) + b * (w.2.1 - i.val)|
        ≤ |a * (z.2.1 - i.val)| + |b * (w.2.1 - i.val)| := abs_add_le _ _
      _ = a * |z.2.1 - i.val| + b * |w.2.1 - i.val| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * parSign z.2 (i, i) + b * parSign w.2 (i, i) := by
          nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem coords_range_convex : Convex ℝ (Set.range (coords (n := n) δ τ)) := by
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ a b ha hb hab
  refine ⟨⟨a • z.val + b • w.val, tile_convex z.property w.property ha hb hab⟩, ?_⟩
  change (flagChart (n := n) δ τ (a • z.val + b • w.val)).2 =
    a • (flagChart (n := n) δ τ z.val).2 + b • (flagChart (n := n) δ τ w.val).2
  have h : ∀ u, flagChart (n := n) δ τ u = flagChart (n := n) δ τ 0 + flagLinear n u :=
    fun u => by simpa only [zero_add] using flagChart_add (n := n) δ τ 0 u
  rw [h, h z.val, h w.val, map_add, map_smul, map_smul]
  funext k
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(flagChart (n := n) δ τ 0).2 k) * hab

/-- Generic tile points are dense: the hypothesis `Hpre` of `local_of_bundle`. -/
theorem coords_dense (hn : 2 ≤ n) (P : Plan n δ τ r) :
    Dense (coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ))) := by
  have hcl := (coords_range_convex (n := n) (δ := δ) (τ := τ)).closure_interior_eq_closure_of_nonempty_interior
    ⟨_, back_interior P P.patch.mid⟩
  rw [dense_iff_closure_eq, (coords_embedding (δ := δ) (τ := τ) hn).closure_eq_preimage_closure_image,
    Set.image_preimage_eq_of_subset interior_subset, hcl, Set.eq_univ_iff_forall]
  intro z
  exact subset_closure (Set.mem_range_self z)

end Helper2.Large

namespace Helper2.Large
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology Helper6
open Finset
variable {n : ℕ} {δ τ r : ℝ}

theorem ell_shift (x v : Fin (n - 1) → ℝ) (t : ℝ) (c : Finset (Finset (Fin (n - 1)))) :
    ell δ (x + t • v) c = ell δ x c + t * ∑ B ∈ c, ∑ k ∈ B, v k := by
  unfold ell
  have hl : ∀ B : Finset (Fin (n - 1)), lam (x + t • v) B = lam x B + t * ∑ k ∈ B, v k := by
    intro B
    unfold lam
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun B _ => hl B, Finset.sum_add_distrib, Finset.mul_sum]
  ring

theorem single_sum (B : Finset (Fin (n - 1))) (i j : Fin (n - 1)) :
    ∑ k ∈ B, ((Pi.single j (1 : ℝ) - Pi.single i 1 : Fin (n - 1) → ℝ) k) =
      (if j ∈ B then 1 else 0) - (if i ∈ B then 1 else 0) := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
    Finset.sum_boole]

theorem chain_sum {c : Finset (Finset (Fin (n - 1)))} (hc : IsWall c)
    {B0 : Finset (Fin (n - 1))} (hB0 : B0 ∈ c) {i j : Fin (n - 1)} (hi : i ∈ B0) (hj : j ∉ B0) :
    ∑ B ∈ c, ∑ k ∈ B, ((Pi.single j (1 : ℝ) - Pi.single i 1 : Fin (n - 1) → ℝ) k) ≤ -1 := by
  rw [Finset.sum_congr rfl fun B _ => single_sum B i j, ← Finset.add_sum_erase _ _ hB0]
  have h0 : ((if j ∈ B0 then (1 : ℝ) else 0) - (if i ∈ B0 then 1 else 0)) = -1 := by
    simp [hi, hj]
  have hle : ∑ B ∈ c.erase B0, ((if j ∈ B then (1 : ℝ) else 0) - (if i ∈ B then 1 else 0)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro B hB
    rcases hc.chain B (Finset.mem_of_mem_erase hB) B0 hB0 with h | h
    · have hjB : j ∉ B := fun hj' => hj (h hj')
      rw [if_neg hjB]
      split_ifs <;> norm_num
    · have hiB : i ∈ B := h hi
      rw [if_pos hiB]
      split_ifs <;> norm_num
  linarith

/-- At generic tile points every wall function is positive: the hypothesis `Hell` of `sign_candidate`. -/
theorem ell_pos_of_interior (hn : 2 ≤ n) {p : Tile n δ τ}
    (hp : coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ))) (c : Wall (Fin (n - 1))) :
    0 < ell δ p.val.1 c.1 := by
  by_contra hneg
  have hle : ell δ p.val.1 c.1 ≤ 0 := not_lt.mp hneg
  obtain ⟨B0, hB0⟩ := c.2.ne
  obtain ⟨⟨i, hi⟩, hne⟩ := c.2.proper B0 hB0
  obtain ⟨j, hj⟩ : ∃ j, j ∉ B0 := by
    by_contra! h
    exact hne (Finset.eq_univ_of_forall h)
  let v1 : Fin (n - 1) → ℝ := Pi.single j 1 - Pi.single i 1
  let v : TileAmbient n := (v1, 0, 0)
  let w : Fin n → ℝ := (flagLinear n v).2
  have hcont : Continuous fun t : ℝ => coords δ τ p + t • w := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), coords δ τ p + t • w ∈ Set.range (coords (n := n) δ τ) := by
    have h1 := hcont.tendsto 0
    simp only [zero_smul, add_zero] at h1
    exact h1 (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨t, ht, htpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))).exists
  obtain ⟨z, hz⟩ := ht
  obtain ⟨H, hH⟩ := flag_homeomorph hn δ τ
  have hsum : ∑ k, v1 k = 0 := by
    simp only [v1, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sub_self]
  have hzv : z.val = p.val + t • v := by
    apply H.injective
    rw [hH, hH, flagChart_add, map_smul]
    apply Prod.ext
    · change lam z.val.1 univ = lam p.val.1 univ + t * ∑ k, v1 k
      rw [z.property.total, p.property.total, hsum]
      ring
    · change coords δ τ z = coords δ τ p + t • w
      exact hz
  have hb := z.property.base c.1 c.2
  rw [hzv] at hb
  change 0 ≤ ell δ (p.val.1 + t • v1) c.1 at hb
  rw [ell_shift] at hb
  have hs := chain_sum c.2 hB0 hi hj
  have htp : (0 : ℝ) < t := htpos
  nlinarith

end Helper2.Large

namespace Helper2.Large
open Topology Helper6
open Finset
variable {n : ℕ} {δ τ r : ℝ}

/-- One chamber of the base: the hyperplane points where every wall function is nonnegative. -/
def Chamber (n : ℕ) (δ : ℝ) : Set (Fin (n - 1) → ℝ) :=
  {x | lam x univ = 0 ∧ ∀ c : Wall (Fin (n - 1)), 0 ≤ ell δ x c.1}

/-- The copy of a chamber point in the base for one choice of signs. -/
noncomputable def baseOf (i : Wall (Fin (n - 1)) → Bool) (x : Chamber n δ) :
    {p // baseEq (α := Fin (n - 1)) δ p = 0} :=
  ⟨(x.1, fun c => Helper6.side (i c) (Real.sqrt (ell δ x.1 c.1))), by
    refine Prod.ext x.2.1 (funext fun c => ?_)
    change Helper6.side (i c) (Real.sqrt (ell δ x.1 c.1)) ^ 2 - ell δ x.1 c.1 = 0
    cases i c <;> simp [Helper6.side, Real.sq_sqrt (x.2.2 c)]⟩

theorem continuous_baseOf (i : Wall (Fin (n - 1)) → Bool) :
    Continuous (baseOf (n := n) (δ := δ) i) := by
  refine Continuous.subtype_mk (continuous_subtype_val.prodMk (continuous_pi fun c => ?_)) _
  have h1 : Continuous (fun x : Fin (n - 1) → ℝ => ell δ x c.1) := by
    unfold ell lam
    fun_prop
  have h : Continuous (fun x : Chamber n δ => ell δ x.1 c.1) := h1.comp continuous_subtype_val
  change Continuous (fun x : Chamber n δ => Helper6.side (i c) (Real.sqrt (ell δ x.1 c.1)))
  cases i c
  · exact h.sqrt.neg
  · exact h.sqrt

theorem baseOf_eq {i j : Wall (Fin (n - 1)) → Bool} {x y : Chamber n δ}
    (he : baseOf i x = baseOf j y) : x = y ∧ ∀ c, i c ≠ j c → ell δ x.1 c.1 = 0 := by
  have hx : x = y := Subtype.ext (congrArg (fun b => b.1.1) he)
  subst hx
  refine ⟨rfl, fun c hc => ?_⟩
  have h1 : Helper6.side (i c) (Real.sqrt (ell δ x.1 c.1)) =
      Helper6.side (j c) (Real.sqrt (ell δ x.1 c.1)) :=
    congrFun (congrArg (fun b => b.1.2) he) c
  have hz : Real.sqrt (ell δ x.1 c.1) = 0 := by
    cases hi : i c <;> cases hj : j c <;> simp [hi, hj, Helper6.side] at h1 hc <;> linarith
  exact (Real.sq_sqrt (x.2.2 c)).symm.trans (by rw [hz]; norm_num)

variable {F : Type} [TopologicalSpace F] {hδ : 0 < δ}
  {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
  {h : Wall (Fin (n - 1)) → F ≃ₜ F} {h2 : ∀ c, h c * h c = 1}
  {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}

theorem baseOf_mem (i : Wall (Fin (n - 1)) → Bool) (x : Chamber n δ) :
    baseOf i x ∈ (baseCore hδ hb h h2 hc).baseSet i := by
  intro c
  change -Real.sqrt δ < Helper6.side (i c) (Helper6.side (i c) (Real.sqrt (ell δ x.1 c.1)))
  have h1 := Real.sqrt_pos.mpr hδ
  have h2 := Real.sqrt_nonneg (ell δ x.1 c.1)
  cases i c <;> simp only [Helper6.side, Bool.false_eq_true, if_false, if_true, neg_neg] <;>
    exact lt_of_lt_of_le (neg_lt_zero.mpr h1) h2

/-- A point of the total space from a chamber point, a sign vector and a fibre point. -/
noncomputable def bundlePt (i : Wall (Fin (n - 1)) → Bool) (x : Chamber n δ) (v : F) :
    (baseCore hδ hb h h2 hc).TotalSpace :=
  ((baseCore hδ hb h h2 hc).localTriv i).toOpenPartialHomeomorph.symm (baseOf i x, v)

theorem continuous_bundlePt (i : Wall (Fin (n - 1)) → Bool) :
    Continuous (fun p : Chamber n δ × F =>
      bundlePt (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc) i p.1 p.2) := by
  have hpair : Continuous (fun p : Chamber n δ × F =>
      (⟨(baseOf i p.1, p.2), ⟨baseOf_mem i p.1, trivial⟩⟩ :
        ((baseCore hδ hb h h2 hc).localTriv i).target)) :=
    Continuous.subtype_mk (((continuous_baseOf i).comp continuous_fst).prodMk continuous_snd) _
  exact (triv_symm_embedding i).continuous.comp hpair

/-- Maps out of the total space from maps on chamber copies, which agree across the walls
after the change of fibre coordinates. -/
theorem bundle_descend [CompactSpace F] [T2Space F] {K X : Type} [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] (q : C(K, Chamber n δ)) (hq : Function.Surjective q)
    (φ : (Wall (Fin (n - 1)) → Bool) → C(K × F, X))
    (hφ : ∀ i j k k' v, q k = q k' → (∀ c, i c ≠ j c → ell δ (q k).1 c.1 = 0) →
      φ i (k, v) = φ j (k', change h i j v)) :
    ∃ f : C((baseCore hδ hb h h2 hc).TotalSpace, X),
      ∀ i k v, f (bundlePt i (q k) v) = φ i (k, v) := by
  let g : C((Wall (Fin (n - 1)) → Bool) × (K × F), (baseCore hδ hb h h2 hc).TotalSpace) :=
    ⟨fun p => bundlePt p.1 (q p.2.1) p.2.2,
      continuous_prod_of_discrete_left.mpr fun i =>
        (continuous_bundlePt i).comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let G : C((Wall (Fin (n - 1)) → Bool) × (K × F), X) :=
    ⟨fun p => φ p.1 p.2, continuous_prod_of_discrete_left.mpr fun i => (φ i).continuous⟩
  have hsurj : Function.Surjective g := by
    intro e
    obtain ⟨b, w⟩ := e
    obtain ⟨h0, hsq, _⟩ := baseEq_nonneg b.2
    have hx : b.1.1 ∈ Chamber n δ := ⟨h0, fun c => by rw [← hsq c]; exact sq_nonneg _⟩
    obtain ⟨k, hk⟩ := hq ⟨b.1.1, hx⟩
    have hbase : baseOf ((baseCore hδ hb h h2 hc).indexAt b) ⟨b.1.1, hx⟩ = b := by
      refine Subtype.ext (Prod.ext rfl (funext fun c => ?_))
      change Helper6.side (decide (0 ≤ b.1.2 c)) (Real.sqrt (ell δ b.1.1 c.1)) = b.1.2 c
      rw [← hsq c, Real.sqrt_sq_eq_abs]
      by_cases hpos : 0 ≤ b.1.2 c
      · simp [Helper6.side, hpos, abs_of_nonneg hpos]
      · simp [Helper6.side, hpos, abs_of_neg (lt_of_not_ge hpos)]
    refine ⟨((baseCore hδ hb h h2 hc).indexAt b, k, w), ?_⟩
    change bundlePt ((baseCore hδ hb h h2 hc).indexAt b) (q k) w = ⟨b, w⟩
    rw [hk]
    unfold bundlePt
    rw [FiberBundleCore.localTriv_symm_apply]
    change (⟨baseOf ((baseCore hδ hb h h2 hc).indexAt b) ⟨b.1.1, hx⟩,
      (baseCore hδ hb h h2 hc).coordChange ((baseCore hδ hb h h2 hc).indexAt b)
        ((baseCore hδ hb h h2 hc).indexAt (baseOf ((baseCore hδ hb h h2 hc).indexAt b) ⟨b.1.1, hx⟩))
        (baseOf ((baseCore hδ hb h h2 hc).indexAt b) ⟨b.1.1, hx⟩) w⟩ :
          (baseCore hδ hb h h2 hc).TotalSpace) = ⟨b, w⟩
    rw [hbase]
    exact congrArg (fun v : F => (⟨b, v⟩ : (baseCore hδ hb h h2 hc).TotalSpace))
      ((baseCore hδ hb h h2 hc).coordChange_self _ b ((baseCore hδ hb h h2 hc).mem_baseSet_at b) w)
  have : T2Space (baseCore hδ hb h h2 hc).TotalSpace := flat_t2 _
  have hqm := Topology.IsQuotientMap.of_surjective_continuous hsurj g.continuous
  have hg : Function.FactorsThrough G g := by
    rintro ⟨i, k, v⟩ ⟨j, k', v'⟩ he
    change bundlePt i (q k) v = bundlePt j (q k') v' at he
    change φ i (k, v) = φ j (k', v')
    have hbq : baseOf i (q k) = baseOf j (q k') := congrArg Bundle.TotalSpace.proj he
    obtain ⟨hkk, hsg⟩ := baseOf_eq hbq
    have hf : (baseCore hδ hb h h2 hc).coordChange ((baseCore hδ hb h h2 hc).indexAt (baseOf i (q k))) j
          (baseOf i (q k)) ((baseCore hδ hb h h2 hc).coordChange i
            ((baseCore hδ hb h h2 hc).indexAt (baseOf i (q k))) (baseOf i (q k)) v) =
        (baseCore hδ hb h h2 hc).coordChange ((baseCore hδ hb h h2 hc).indexAt (baseOf j (q k'))) j
          (baseOf j (q k')) ((baseCore hδ hb h h2 hc).coordChange j
            ((baseCore hδ hb h h2 hc).indexAt (baseOf j (q k'))) (baseOf j (q k')) v') :=
      congrArg (fun e => (((baseCore hδ hb h h2 hc).localTriv j) e).2) he
    have hi := baseOf_mem (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc) i (q k)
    have hj' := baseOf_mem (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc) j (q k')
    have hj : baseOf i (q k) ∈ (baseCore hδ hb h h2 hc).baseSet j := by rw [hbq]; exact hj'
    rw [(baseCore hδ hb h h2 hc).coordChange_comp _ _ _ _
        ⟨⟨hi, (baseCore hδ hb h h2 hc).mem_baseSet_at _⟩, hj⟩,
      (baseCore hδ hb h h2 hc).coordChange_comp _ _ _ _
        ⟨⟨hj', (baseCore hδ hb h h2 hc).mem_baseSet_at _⟩, hj'⟩,
      (baseCore hδ hb h h2 hc).coordChange_self _ _ hj'] at hf
    have hv : change h i j v = v' := hf
    rw [← hv]
    exact hφ i j k k' v hkk hsg
  exact ⟨hqm.lift G hg, fun i k v => DFunLike.congr_fun (hqm.lift_comp G hg) (i, k, v)⟩

end Helper2.Large

namespace Helper2.Large
open Helper6

/-- Toggle only the sign of the wall c (same body as Polygon's toggle). -/
def flipAt {C : Type*} [DecidableEq C] (i : C → Bool) (c : C) (d : C) : Bool :=
  if d = c then !(i d) else i d

/-- Agreement across single walls gives agreement across several walls at once, with the
composite change of fibre coordinates. -/
theorem transport_gen {C F X : Type*} [Fintype C] [DecidableEq C] [TopologicalSpace F]
    (h : C → F ≃ₜ F) {i j : C → Bool} (P : C → Prop) (hx : ∀ c, i c ≠ j c → P c)
    (f : (C → Bool) → F → X) (hf : ∀ a s c, P c → f a s = f (flipAt a c) (h c s)) (s : F) :
    f i s = f j (change h i j s) := by
  let upd (a : List C) (c : C) := if c ∈ a then j c else i c
  have aux : ∀ a : List C, a.Nodup →
      f i s = f (upd a) ((a.map (factor h i j)).prod s) := by
    intro a
    induction a with
    | nil =>
      intro _
      have he : upd [] = i := by funext c; simp [upd]
      rw [he]
      rfl
    | cons c a ih =>
      intro hnd
      obtain ⟨hc, ha⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.prod_cons, Homeomorph.mul_apply, ih ha]
      by_cases hic : i c = j c
      · have he : upd (c :: a) = upd a := by
          funext d
          by_cases hd : d = c
          · subst d
            simp [upd, hic]
          · simp [upd, hd]
        rw [he, factor, if_pos hic]
        rfl
      · have he : upd (c :: a) = flipAt (upd a) c := by
          funext d
          by_cases hd : d = c
          · subst d
            cases hi : i c <;> cases hj : j c <;> simp_all [upd, flipAt]
          · simp [upd, flipAt, hd]
        rw [he, factor, if_neg hic]
        exact hf _ _ _ (hx _ hic)
  have he : upd Finset.univ.toList = j := by funext c; simp [upd]
  have hs := aux Finset.univ.toList (Finset.nodup_toList _)
  rw [he] at hs
  exact hs

end Helper2.Large

namespace Helper6.Polygon
open scoped Manifold ContDiff Topology
open OMA.S_mo_8724 Bundle
noncomputable section
open Classical
variable {C S : Type} {l : C → Plane → ℝ} {t : C → S → S}
variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] [Finite S] {X : Type*}
  [TopologicalSpace X]

/-- `Regular.descend` with a compact parameter space: maps out of K times the surface from
maps on K times the closed tiles which agree on the edges. -/
theorem Regular.descend_param (D : Regular l) (T : Laws l t) {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (φ : (C → Bool) → S → C(K × region l, X))
    (hφ : ∀ i s k (x : region l) c, l c x.1 = 0 →
      φ i s (k, x) = φ (toggle i c) (t c s) (k, x)) :
    ∃ f : C(K × (D.core T).TotalSpace, X), ∀ i s k x, f (k, D.place T i s x) = φ i s (k, x) := by
  have := isCompact_iff_compactSpace.mp D.compact
  have := flat_t2 (D.core T)
  let g : C(((C → Bool) × S) × (K × region l), K × (D.core T).TotalSpace) :=
    ⟨fun z => (z.2.1, D.place T z.1.1 z.1.2 z.2.2),
      continuous_prod_of_discrete_left.mpr fun z =>
        continuous_fst.prodMk ((D.place_continuous T z.1 z.2).comp continuous_snd)⟩
  let G : C(((C → Bool) × S) × (K × region l), X) :=
    ⟨fun z => φ z.1.1 z.1.2 z.2, continuous_prod_of_discrete_left.mpr fun z => (φ z.1 z.2).continuous⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨k, y⟩
    obtain ⟨i, s, x, hx⟩ := D.place_surj T y
    exact ⟨((i, s), (k, x)), Prod.ext rfl hx⟩
  have hq := Topology.IsQuotientMap.of_surjective_continuous hsurj g.continuous
  have hg : Function.FactorsThrough G g := by
    rintro ⟨⟨i, s⟩, k, x⟩ ⟨⟨j, u⟩, k', y⟩ he
    have hk : k = k' := congrArg Prod.fst he
    have hp : D.place T i s x = D.place T j u y := congrArg Prod.snd he
    subst hk
    obtain ⟨rfl, hx, rfl⟩ := (D.place_eq T).mp hp
    exact T.transport (x := x) hx (fun a v => φ a v (k, x)) (fun a v c hc => hφ a v k x c hc) s
  exact ⟨hq.lift G hg, fun i s k x => DFunLike.congr_fun (hq.lift_comp G hg) ((i, s), (k, x))⟩

end
end Helper6.Polygon

namespace Helper2.Large
open Topology Helper6
open Finset
variable {n : ℕ} {δ : ℝ}

/-- The chamber is compact, so `bundle_descend` applies with `q` the identity. -/
theorem chamber_compact (hδ : 0 < δ) : CompactSpace (Chamber n δ) := by
  have e1 : Continuous (fun x : Fin (n - 1) → ℝ => lam x univ) := by
    unfold lam
    fun_prop
  have e2 : ∀ c : Finset (Finset (Fin (n - 1))),
      Continuous (fun x : Fin (n - 1) → ℝ => ell δ x c) := fun c => by
    unfold ell lam
    fun_prop
  have hcl : IsClosed (Chamber n δ) := by
    have hset : Chamber n δ =
        {x | lam x univ = 0} ∩ ⋂ c : Wall (Fin (n - 1)), {x | 0 ≤ ell δ x c.1} := by
      ext x
      simp only [Chamber, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hset]
    exact (isClosed_singleton.preimage e1).inter
      (isClosed_iInter fun c => isClosed_le continuous_const (e2 c.1))
  let M : ℝ := (Fintype.card (Fin (n - 1)) : ℝ) ^ 2
  refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hcl
    ((Metric.isBounded_Icc (fun _ : Fin (n - 1) => (0 : ℝ)) (fun _ => M)).subset ?_))
  intro x hx
  have h0 : lam x univ = 0 := hx.1
  have h1 : ∀ i, 0 ≤ x i := fun i => by
    by_cases hu : ({i} : Finset (Fin (n - 1))) = univ
    · rw [← hu] at h0
      simp only [lam, sum_singleton, card_singleton, Nat.cast_one, one_pow] at h0
      linarith
    · have h9 := hx.2 ⟨{{i}}, ⟨singleton_nonempty _, by simp, by simpa using hu⟩⟩
      simp only [ell, lam, sum_singleton, card_singleton, Nat.cast_one, one_pow, mul_one] at h9
      linarith
  have h2 : ∑ i, x i = M := by
    simp only [lam, card_univ] at h0
    exact sub_eq_zero.mp h0
  exact ⟨fun i => h1 i, fun i => h2 ▸ single_le_sum (fun j _ => h1 j) (mem_univ i)⟩

end Helper2.Large

namespace Helper2.Large
open Topology Helper6 Helper6.Polygon
variable {n : ℕ} {δ : ℝ}

/-- A map out of the total space of the surface bundle from maps on chamber x polygon tiles:
the tile maps must agree on polygon edges, and their descents must agree across base walls
after the wall maps. -/
theorem bundle_map_of_tiles {C S : Type} {l : C → Plane → ℝ} {t : C → S → S} [Fintype C]
    [TopologicalSpace S] [DiscreteTopology S] [Finite S] {X : Type} [TopologicalSpace X]
    (D : Regular l) (T : Laws l t) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1)
    (h : Wall (Fin (n - 1)) → (D.core T).TotalSpace ≃ₜ (D.core T).TotalSpace)
    (h2 : ∀ c, h c * h c = 1)
    (hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d))
    (φ : (Wall (Fin (n - 1)) → Bool) → (C → Bool) → S → C(Chamber n δ × region l, X))
    (hφ : ∀ ι i s k (x : region l) c, l c x.1 = 0 →
      φ ι i s (k, x) = φ ι (toggle i c) (t c s) (k, x))
    (hwall : ∀ ψ : (Wall (Fin (n - 1)) → Bool) → C(Chamber n δ × (D.core T).TotalSpace, X),
      (∀ ι i s k x, ψ ι (k, D.place T i s x) = φ ι i s (k, x)) →
      ∀ ι ι' k v, (∀ c, ι c ≠ ι' c → ell δ k.1 c.1 = 0) → ψ ι (k, v) = ψ ι' (k, change h ι ι' v)) :
    ∃ f : C((baseCore hδ hb h h2 hc).TotalSpace, X),
      ∀ ι i s k x, f (bundlePt ι k (D.place T i s x)) = φ ι i s (k, x) := by
  have := chamber_compact (n := n) hδ
  have := D.double_compact
  have := flat_compact (D.core T)
  have := flat_t2 (D.core T)
  choose ψ hψ using fun ι => D.descend_param T (φ ι) (hφ ι)
  obtain ⟨f, hf⟩ := bundle_descend (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc)
    (ContinuousMap.id (Chamber n δ)) (fun x => ⟨x, rfl⟩) ψ (fun i j k k' v hkk hs => by
      have hk : k = k' := hkk
      subst hk
      exact hwall ψ hψ i j k v hs)
  exact ⟨f, fun ι i s k x => (hf ι k _).trans (hψ ι i s k x)⟩

end Helper2.Large

namespace Helper2.Large
open Topology Helper6
variable {n : ℕ} {δ τ : ℝ}

/-- The chamber point under a tile point. -/
noncomputable def tileChamber : C(Tile n δ τ, Chamber n δ) :=
  ⟨fun z => ⟨z.val.1, z.property.total, fun c => z.property.base c.1 c.2⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

theorem basePtOf_eq_baseOf (i : Wall (Fin (n - 1)) → Bool) (z : Tile n δ τ) :
    basePtOf i z = baseOf i (tileChamber z) := rfl

variable {F : Type} [TopologicalSpace F] {hδ : 0 < δ}
  {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
  {h : Wall (Fin (n - 1)) → F ≃ₜ F} {h2 : ∀ c, h c * h c = 1}
  {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}

/-- The tile maps of `local_of_bundle` with the standard base points are `bundlePt`. -/
theorem bundlePut_eq_bundlePt {S : Type} (ι : S → (Wall (Fin (n - 1)) → Bool))
    (fibPt : S → C(Tile n δ τ, F)) (s : S) (z : Tile n δ τ) :
    bundlePut (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc) ι
        (fun s => basePtMap (ι s)) fibPt s z =
      bundlePt (ι s) (tileChamber z) (fibPt s z) := rfl

end Helper2.Large

namespace Helper2.Large
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Topology Helper2.Wall Helper6
variable {n : ℕ} {δ τ r : ℝ} {P : Plan n δ τ r}
variable {F : Type} [TopologicalSpace F] {hδ : 0 < δ}
  {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
  {h : Wall (Fin (n - 1)) → F ≃ₜ F} {h2 : ∀ c, h c * h c = 1}
  {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}

/-- `local_of_bundle` for the standard base points: membership, signs and density are
discharged, leaving only the hypotheses on the fibre points and the global charts. -/
theorem local_of_standard (hn : 2 ≤ n) {S I : Type} {ν : Fin (n + 1) → Equiv.Perm I} {a : S → I}
    {f : C((baseCore hδ hb h h2 hc).TotalSpace, Gluing ν)} (D : P.Tiles a f) (e : S → ℤ)
    (ι : S → (Wall (Fin (n - 1)) → Bool)) (fibPt : S → C(Tile n δ τ, F))
    (Hput : ∀ s z, D.put s z = bundlePt (ι s) (tileChamber z) (fibPt s z))
    (Hsep : ∀ s p s' p', coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) →
      ι s = ι s' → p.val.1 = p'.val.1 → fibPt s p = fibPt s' p' → s = s' ∧ p = p')
    (Hpair : ∀ s, IsOpenEmbedding
      (fun p : coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ)) =>
        (⟨(basePtMap (ι s) p.1, fibPt s p.1), ⟨basePtOf_mem (ι s) p.1, trivial⟩⟩ :
          ((baseCore hδ hb h h2 hc).localTriv (ι s)).target)))
    {K : Set (Fin n → ℝ)} (hK : Bornology.IsBounded K)
    (hMK : interior (Set.range (coords (n := n) δ τ)) ⊆ K)
    {A : Set (baseCore hδ hb h h2 hc).TotalSpace}
    (Htiles : ∀ s p, coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) → D.put s p ∈ A)
    (Hcharts : ∀ x, SmallAt A x ∨ LargeAt A x)
    (Hwalls : ∀ x ∈ A, (∃ s p, coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) ∧
        D.put s p = x) ∨
      WallNear (coords δ τ) D.put e (interior (Set.range (coords (n := n) δ τ)))
        K x) :
    Local D e (interior (Set.range (coords (n := n) δ τ))) K A :=
  local_of_bundle hn D e ι (fun s => basePtMap (ι s)) fibPt
    (fun s z => (Hput s z).trans (bundlePut_eq_bundlePt ι fibPt s z).symm)
    (fun s z => basePtOf_mem (ι s) z)
    (fun s p s' p' hp he => (basePtOf_eq (fun c => ell_pos_of_interior hn hp c) he).1)
    (fun s p s' p' hp hι hbase hf =>
      Hsep s p s' p' hp hι (basePtOf_eq (fun c => ell_pos_of_interior hn hp c) hbase).2 hf)
    Hpair (coords_dense hn P) hK hMK Htiles Hcharts Hwalls

end Helper2.Large

namespace Helper2.Large
open Topology Helper6
open Finset
variable {n : ℕ} {δ : ℝ}

/-- Strict chamber points, where every wall function is positive. -/
def StrictChamber (n : ℕ) (δ : ℝ) : Type :=
  {x : Chamber n δ // ∀ c : Wall (Fin (n - 1)), 0 < ell δ x.1 c.1}

instance : TopologicalSpace (StrictChamber n δ) := instTopologicalSpaceSubtype

theorem side_sqrt_of_pos {b : Bool} {y : ℝ} (hy : 0 < Helper6.side b y) :
    Helper6.side b (Real.sqrt (y ^ 2)) = y := by
  rw [Real.sqrt_sq_eq_abs]
  cases b
  · simp only [Helper6.side, Bool.false_eq_true, if_false] at hy ⊢
    rw [abs_of_neg (by linarith)]
    ring
  · simp only [Helper6.side, if_true] at hy ⊢
    exact abs_of_pos hy

/-- Over a strict chamber the signed square roots are an open embedding into the base. -/
theorem baseOf_openEmbedding (i : Wall (Fin (n - 1)) → Bool) :
    IsOpenEmbedding (fun x : StrictChamber n δ => baseOf i x.1) := by
  let U : Set {p // baseEq (α := Fin (n - 1)) δ p = 0} :=
    {b | ∀ c, 0 < Helper6.side (i c) (b.1.2 c)}
  have hU : IsOpen U := by
    have hset : U = ⋂ c, {b : {p // baseEq (α := Fin (n - 1)) δ p = 0} |
        0 < Helper6.side (i c) (b.1.2 c)} := by
      ext b
      simp only [U, Set.mem_setOf_eq, Set.mem_iInter]
    rw [hset]
    refine isOpen_iInter_of_finite fun c => isOpen_lt continuous_const ?_
    by_cases hic : i c = true
    · simp only [Helper6.side, hic, if_true]
      fun_prop
    · simp only [Helper6.side, hic, Bool.false_eq_true, if_false]
      fun_prop
  have hmem : ∀ x : StrictChamber n δ, baseOf i x.1 ∈ U := by
    intro x c
    change 0 < Helper6.side (i c) (Helper6.side (i c) (Real.sqrt (ell δ x.1.1 c.1)))
    have hp := Real.sqrt_pos.mpr (x.2 c)
    cases i c <;> simp only [Helper6.side, Bool.false_eq_true, if_false, if_true, neg_neg] <;>
      exact hp
  have hback : ∀ b ∈ U, ∃ x : StrictChamber n δ, baseOf i x.1 = b := by
    intro b hb
    obtain ⟨h0, hsq, _⟩ := baseEq_nonneg b.2
    have hpos : ∀ c : Wall (Fin (n - 1)), 0 < ell δ b.1.1 c.1 := by
      intro c
      rw [← hsq c]
      have hne : b.1.2 c ≠ 0 := by
        intro hz
        have := hb c
        rw [hz] at this
        cases i c <;> simp [Helper6.side] at this
      positivity
    refine ⟨⟨⟨b.1.1, h0, fun c => (hpos c).le⟩, hpos⟩, ?_⟩
    refine Subtype.ext (Prod.ext rfl (funext fun c => ?_))
    change Helper6.side (i c) (Real.sqrt (ell δ b.1.1 c.1)) = b.1.2 c
    rw [← hsq c]
    exact side_sqrt_of_pos (hb c)
  have hcont : Continuous (fun x : StrictChamber n δ => baseOf i x.1) :=
    (continuous_baseOf i).comp continuous_subtype_val
  have hg : Continuous (fun b : {p // baseEq (α := Fin (n - 1)) δ p = 0} => b.1.1) :=
    continuous_fst.comp continuous_subtype_val
  refine ⟨IsEmbedding.of_comp hcont hg ?_, ?_⟩
  · exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  · have hrange : Set.range (fun x : StrictChamber n δ => baseOf i x.1) = U := by
      ext b
      constructor
      · rintro ⟨x, rfl⟩
        exact hmem x
      · intro hb
        obtain ⟨x, hx⟩ := hback b hb
        exact ⟨x, hx⟩
    rw [hrange]
    exact hU

end Helper2.Large

namespace Helper6.Polygon
open scoped Topology
noncomputable section
variable {C S : Type} {l : C → Plane → ℝ} {t : C → S → S} [Fintype C]

/-- On the strict interior of the tile the signed square roots are an open embedding into the
double. -/
theorem tile_openEmbedding (hl : ∀ c, Continuous (l c)) (i : C → Bool) :
    Topology.IsOpenEmbedding (fun x : {x : region l // x.1 ∈ strict l} => tile i x.1) := by
  let U : Set (Double l) := {p | ∀ c, 0 < side (i c) (p.1.2 c)}
  have hU : IsOpen U := by
    have hset : U = ⋂ c, {p : Double l | 0 < side (i c) (p.1.2 c)} := by
      ext p
      simp only [U, Set.mem_setOf_eq, Set.mem_iInter]
    rw [hset]
    refine isOpen_iInter_of_finite fun c => isOpen_lt continuous_const ?_
    by_cases hic : i c = true
    · simp only [side, hic, if_true]
      fun_prop
    · simp only [side, hic, Bool.false_eq_true, if_false]
      fun_prop
  have hmem : ∀ x : {x : region l // x.1 ∈ strict l}, tile i x.1 ∈ U := by
    intro x c
    change 0 < side (i c) (side (i c) (Real.sqrt (l c x.1.1)))
    have hp := Real.sqrt_pos.mpr (x.2 c)
    cases i c <;> simp only [side, Bool.false_eq_true, if_false, if_true, neg_neg] <;> exact hp
  have hback : ∀ p ∈ U, ∃ x : {x : region l // x.1 ∈ strict l}, tile i x.1 = p := by
    intro p hp
    have hpos : ∀ c, 0 < l c p.1.1 := by
      intro c
      rw [← square p c]
      have hne : p.1.2 c ≠ 0 := by
        intro hz
        have := hp c
        rw [hz] at this
        cases i c <;> simp [side] at this
      positivity
    refine ⟨⟨⟨p.1.1, in_region p⟩, hpos⟩, ?_⟩
    refine Subtype.ext (Prod.ext rfl (funext fun c => ?_))
    change side (i c) (Real.sqrt (l c p.1.1)) = p.1.2 c
    rw [← square p c, Real.sqrt_sq_eq_abs]
    have h := hp c
    cases hic : i c
    · simp only [side, hic, Bool.false_eq_true, if_false] at h ⊢
      rw [abs_of_neg (by linarith)]
      ring
    · simp only [side, hic, if_true] at h ⊢
      exact abs_of_pos h
  have hcont : Continuous (fun x : {x : region l // x.1 ∈ strict l} => tile i x.1) :=
    (continuous_tile i hl).comp continuous_subtype_val
  have hg : Continuous (fun p : Double l => p.1.1) := continuous_fst.comp continuous_subtype_val
  refine ⟨Topology.IsEmbedding.of_comp hcont hg ?_, ?_⟩
  · exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  · have hrange : Set.range (fun x : {x : region l // x.1 ∈ strict l} => tile i x.1) = U := by
      ext p
      constructor
      · rintro ⟨x, rfl⟩
        exact hmem x
      · intro hp
        obtain ⟨x, hx⟩ := hback p hp
        exact ⟨x, hx⟩
    rw [hrange]
    exact hU

variable [TopologicalSpace S] [DiscreteTopology S] [Finite S]

/-- Each sheet of the surface restricted to the strict interior of the tile is an open
embedding: the fibre half of the open embedding of tile interiors. -/
theorem Regular.place_openEmbedding (D : Regular l) (T : Laws l t) (i : C → Bool) (s : S) :
    Topology.IsOpenEmbedding (fun x : {x : region l // x.1 ∈ strict l} => D.place T i s x.1) := by
  let e := (sheet (D.core T) i s).symm
  let k : {x : region l // x.1 ∈ strict l} → e.source := fun x => ⟨tile i x.1, D.tile_mem T i x.1⟩
  have ht := tile_openEmbedding (fun c => (D.smooth c).continuous) i
  have hk : Topology.IsOpenEmbedding k := by
    have hkc : Continuous k := ht.continuous.subtype_mk _
    refine ⟨Topology.IsEmbedding.of_comp hkc continuous_subtype_val ht.toIsEmbedding, ?_⟩
    have hr : Set.range k = Subtype.val ⁻¹' Set.range
        (fun x : {x : region l // x.1 ∈ strict l} => tile i x.1) := by
      ext p
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, Subtype.ext hx⟩
    rw [hr]
    exact ht.isOpen_range.preimage continuous_subtype_val
  exact e.isOpenEmbedding_restrict.comp hk

end
end Helper6.Polygon

namespace Helper2.Large
open Topology

/-- An open embedding into a product of two open embeddings, corestricted to an open set of
the target containing its image. This assembles `Hpair` from a base half and a fibre half. -/
theorem pair_openEmbedding {U P Q X Y : Type*} [TopologicalSpace U] [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace X] [TopologicalSpace Y]
    {j : U → P × Q} (hj : IsOpenEmbedding j) {b : P → X} (hb : IsOpenEmbedding b)
    {g : Q → Y} (hg : IsOpenEmbedding g) {W : Set (X × Y)} (hmem : ∀ u, (b (j u).1, g (j u).2) ∈ W) :
    IsOpenEmbedding (fun u => (⟨(b (j u).1, g (j u).2), hmem u⟩ : W)) := by
  have hF : IsOpenEmbedding (fun u => (b (j u).1, g (j u).2)) := (hb.prodMap hg).comp hj
  have hc : Continuous (fun u => (⟨(b (j u).1, g (j u).2), hmem u⟩ : W)) :=
    hF.continuous.subtype_mk _
  refine ⟨IsEmbedding.of_comp hc continuous_subtype_val hF.toIsEmbedding, ?_⟩
  have hr : Set.range (fun u => (⟨(b (j u).1, g (j u).2), hmem u⟩ : W)) =
      Subtype.val ⁻¹' Set.range (fun u => (b (j u).1, g (j u).2)) := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, Subtype.ext hu⟩
  rw [hr]
  exact hF.isOpen_range.preimage continuous_subtype_val

end Helper2.Large

namespace Helper2.Large
open Topology Helper6 Helper6.Polygon Helper6.Bent
variable {n m : ℕ} {δ τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}

/-- Interior tile points can be moved a little along every direction of the affine hull. -/
theorem interior_move (hn : 2 ≤ n) {p : Tile n δ τ}
    (hp : coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)))
    (v : TileAmbient n) (hv : ∑ i, v.1 i = 0) :
    ∃ t : ℝ, 0 < t ∧ OnTile (n := n) δ τ (p.val + t • v).1 (p.val + t • v).2 := by
  let w : Fin n → ℝ := (flagLinear n v).2
  have hcont : Continuous fun t : ℝ => coords δ τ p + t • w := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), coords δ τ p + t • w ∈ Set.range (coords (n := n) δ τ) := by
    have h1 := hcont.tendsto 0
    simp only [zero_smul, add_zero] at h1
    exact h1 (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨t, ht, htpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))).exists
  obtain ⟨z, hz⟩ := ht
  obtain ⟨H, hH⟩ := flag_homeomorph hn δ τ
  have hzv : z.val = p.val + t • v := by
    apply H.injective
    rw [hH, hH, flagChart_add, map_smul]
    apply Prod.ext
    · change lam z.val.1 Finset.univ = lam p.val.1 Finset.univ + t * ∑ i, v.1 i
      rw [z.property.total, p.property.total, hv]
      ring
    · change coords δ τ z = coords δ τ p + t • w
      exact hz
  refine ⟨t, htpos, ?_⟩
  rw [← hzv]
  exact z.property

/-- The polygon coordinates of an interior tile point lie strictly inside the old panel. -/
theorem panel_strict (hk : Knots n m τ k) (hn : 2 ≤ n) {p : Tile n δ τ}
    (hp : coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ))) :
    p.val.2.2 < n * p.val.2.1 ∧ low n m τ 0 k p.val.2.1 < p.val.2.2 := by
  constructor
  · by_contra hc
    obtain ⟨t, ht, hT⟩ := interior_move hn hp ((0 : Fin (n - 1) → ℝ), (0 : ℝ), (1 : ℝ))
      (by simp)
    have h3 := hT.panel.top
    have h4 := p.property.panel.top
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one,
      mul_zero, add_zero] at h3
    linarith
  · by_contra hc
    obtain ⟨t, ht, hT⟩ := interior_move hn hp ((0 : Fin (n - 1) → ℝ), (0 : ℝ), (-1 : ℝ))
      (by simp)
    have h3 := ((hk.mem_iff le_rfl).mp (hk.panel_iff.mp hT.panel)).2.1
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one,
      mul_zero, add_zero, mul_neg] at h3
    linarith

/-- Points strictly inside the old panel bend to points strictly inside the bent polygon. -/
theorem bend_strict (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1)
    (q : {p : Plane // InPanel n τ p}) (htop : q.1.2 < n * q.1.1)
    (hlow : low n m τ 0 k q.1.1 < q.1.2) :
    (hk.bend h0 h1 q).1 ∈ strict (edge n m τ ε k) := by
  intro c
  have hreg := (hk.bend h0 h1 q).2
  rcases c with u | e
  · refine lt_of_le_of_ne (hreg (.inl u)) fun he => ?_
    have := (hk.bend_top h0 h1 q u).mp he.symm
    linarith
  · have hm := (hk.mem_iff h0.le).mp (hk.bend h0 h1 q).2
    have hne : (hk.bend h0 h1 q).1.2 ≠ low n m τ ε k (hk.bend h0 h1 q).1.1 := fun he => by
      have := (hk.bend_low h0 h1 q).mp he
      linarith
    have hlt := lt_of_le_of_ne hm.2.1 (Ne.symm hne)
    have hl := line_le_low (n := n) (m := m) (τ := τ) (ε := ε) (k := k) e (hk.bend h0 h1 q).1.1
    change 0 < (hk.bend h0 h1 q).1.2 - line n m τ ε k e (hk.bend h0 h1 q).1.1
    linarith

variable {Sh : Type} [TopologicalSpace Sh] [DiscreteTopology Sh] [Finite Sh]
  {t : Edge n m → Sh → Sh}

/-- `Hpair` of `local_of_standard` for fibre points given by one sheet of the bent polygon
surface: the open embedding of tile interiors into a bundle trivialization. -/
theorem hpair_of_bend (hn : 2 ≤ n) (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1)
    (D : Regular (edge n m τ ε k)) (T : Laws (edge n m τ ε k) t) {hδ : 0 < δ}
    {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
    {h : Wall (Fin (n - 1)) → (D.core T).TotalSpace ≃ₜ (D.core T).TotalSpace}
    {h2 : ∀ c, h c * h c = 1}
    {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}
    (ι : Wall (Fin (n - 1)) → Bool) (i : Edge n m → Bool) (σ : Sh) :
    IsOpenEmbedding
      (fun p : coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ)) =>
        (⟨(basePtMap ι p.1, D.place T i σ (hk.bend h0 h1 ⟨p.1.val.2, p.1.property.panel⟩)),
          ⟨basePtOf_mem ι p.1, trivial⟩⟩ :
          ((baseCore hδ hb h h2 hc).localTriv ι).target)) := by
  let U := coords (n := n) δ τ ⁻¹' interior (Set.range (coords (n := n) δ τ))
  let Q := {x : region (edge n m τ ε k) // x.1 ∈ strict (edge n m τ ε k)}
  let j : U → StrictChamber n δ × Q := fun p =>
    (⟨tileChamber p.1, fun c => ell_pos_of_interior hn p.2 c⟩,
     ⟨hk.bend h0 h1 ⟨p.1.val.2, p.1.property.panel⟩,
      bend_strict hk h0 h1 _ (panel_strict hk hn p.2).1 (panel_strict hk hn p.2).2⟩)
  let ψ : StrictChamber n δ × Q → Tile n δ τ := fun a =>
    ⟨(a.1.1.1, ((hk.bend h0 h1).symm a.2.1).1),
     ⟨a.1.1.2.1, fun c hc => a.1.1.2.2 ⟨c, hc⟩, ((hk.bend h0 h1).symm a.2.1).2⟩⟩
  have hψ : Continuous ψ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    · exact continuous_subtype_val.comp ((hk.bend h0 h1).symm.continuous.comp
        (continuous_subtype_val.comp continuous_snd))
  have hψj : ∀ p, ψ (j p) = p.1 := fun p =>
    Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((hk.bend h0 h1).symm_apply_apply _)))
  have hjc : Continuous j := by
    refine Continuous.prodMk ?_ ?_
    · exact (tileChamber.continuous.comp continuous_subtype_val).subtype_mk _
    · refine Continuous.subtype_mk ((hk.bend h0 h1).continuous.comp ?_) _
      exact ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
  have hj : IsOpenEmbedding j := by
    have he : ψ ∘ j = Subtype.val := funext hψj
    refine ⟨IsEmbedding.of_comp hjc hψ (by rw [he]; exact IsEmbedding.subtypeVal), ?_⟩
    have hr : Set.range j = ψ ⁻¹' U := by
      ext a
      constructor
      · rintro ⟨p, rfl⟩
        change ψ (j p) ∈ U
        rw [hψj]
        exact p.2
      · intro ha
        refine ⟨⟨ψ a, ha⟩, Prod.ext (Subtype.ext (Subtype.ext rfl)) (Subtype.ext ?_)⟩
        exact (hk.bend h0 h1).apply_symm_apply a.2.1
    rw [hr]
    exact (isOpen_interior.preimage (coords (n := n) δ τ).continuous).preimage hψ
  exact pair_openEmbedding hj (baseOf_openEmbedding ι) (D.place_openEmbedding T i σ)
    (W := ((baseCore hδ hb h h2 hc).localTriv ι).target)
    (fun p => ⟨basePtOf_mem ι p.1, trivial⟩)

end Helper2.Large

namespace Helper2.Large
open Topology Helper6 Helper6.Polygon Helper6.Bent OMA.S_mo_8724 OMA.S_mo_8724.TopH
variable {n m : ℕ} {δ τ ε r : ℝ} {k : Fin (n + 1) → ℕ → ℝ}

/-- The face of the simplex that an edge of the bent polygon is sent to. -/
def edgeLabel : Edge n m → Finset (Fin (n + 1))
  | .inl _ => {0, Fin.last n}
  | .inr (.inl a) => {a.castSucc, a.succ}
  | .inr (.inr (a, _)) => {a}

theorem edgeLabel_ne (hk : Knots n m τ k) (c : Edge n m) : edgeLabel c ≠ Finset.univ := by
  have h3 := hk.three
  intro he
  have hc := congrArg Finset.card he
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rcases c with u | a | ⟨a, j⟩
  · have := Finset.card_le_two (a := (0 : Fin (n + 1))) (b := Fin.last n)
    change ({0, Fin.last n} : Finset (Fin (n + 1))).card = n + 1 at hc
    omega
  · have := Finset.card_le_two (a := a.castSucc) (b := a.succ)
    change ({a.castSucc, a.succ} : Finset (Fin (n + 1))).card = n + 1 at hc
    omega
  · change ({a} : Finset (Fin (n + 1))).card = n + 1 at hc
    rw [Finset.card_singleton] at hc
    omega

/-- A tile point whose bent polygon coordinate lies on an edge carries that edge's label. -/
theorem edge_faces (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1) (z : Tile n δ τ)
    (c : Edge n m) (hz : edge n m τ ε k c (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩).1 = 0) :
    TileFaces r z (edgeLabel c) := by
  have h3 := hk.three
  rcases c with u | a | ⟨a, j⟩
  · have ht := (hk.bend_top h0 h1 _ u).mp hz
    refine Or.inr (Or.inl ⟨(0, Fin.last n), ⟨?_, Or.inr ⟨rfl, rfl⟩⟩, ?_, rfl⟩)
    · change (0 : ℕ) < n
      omega
    · change z.val.2.2 = n * z.val.2.1 at ht
      simp only [parSign, Fin.val_zero, Fin.val_last, CharP.cast_eq_zero, zero_add, zero_mul,
        add_zero]
      linarith
  · have hb := (hk.bend_bord h0 h1 _ a).mp hz
    exact Or.inr (Or.inl ⟨(a.castSucc, a.succ), ⟨Fin.castSucc_lt_succ, Or.inl (by simp)⟩,
      hb, rfl⟩)
  · have hreg := (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩).2
    obtain ⟨hlow, hund⟩ := (hk.on_iff h0 h1 hreg (.inr (a, j))).mp hz
    have hp : z.val.2.2 = low n m τ 0 k z.val.2.1 := (hk.bend_low h0 h1 _).mp hlow
    have hl := hk.low_eq le_rfl one_pos hund
    have hb1 : (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩).1.1 = z.val.2.1 := hk.bend_fst h0 h1 _
    rw [hb1, line_run] at hl
    refine Or.inl ⟨a, ?_, rfl⟩
    change z.val.2.2 = low n m τ 0 k z.val.2.1 at hp
    simp only [parSign]
    rw [hp, hl]
    ring

/-- Condition (a) of `bundle_map_of_tiles` for tile maps into the glued simplices: on an edge
of the bent polygon the sheet may be changed by the step of the edge's label. -/
theorem tile_edge_agree (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1) (P : Plan n δ τ r)
    {S I : Type} {ν : Fin (n + 1) → Equiv.Perm I} {a : S → I} (d : Sheets n S (Gluing ν))
    (ha : ∀ s, d.cell s = Gluing.incl ν (a s)) (z : Tile n δ τ) (c : Edge n m)
    (hz : edge n m τ ε k c (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩).1 = 0) (s : S) :
    Gluing.incl ν (a s) (P.map z) =
      Gluing.incl ν (a (d.step ⟨edgeLabel c, edgeLabel_ne hk c⟩ s)) (P.map z) := by
  rw [← ha, ← ha]
  exact d.agree _ s _ fun b hb => (P.collar z _ (edge_faces hk h0 h1 z c hz)).self_of_nhds b hb

end Helper2.Large

namespace Helper2.Large
open Topology Helper6 Helper6.Polygon Helper6.Bent
variable {n m : ℕ} {δ τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}

theorem change_same {C F : Type*} [Fintype C] [TopologicalSpace F] (h : C → F ≃ₜ F)
    (i : C → Bool) : change h i i = 1 := by
  unfold change
  apply List.prod_eq_one
  intro f hf
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
  simp [factor]

variable {Sh : Type} [TopologicalSpace Sh] [DiscreteTopology Sh] [Finite Sh]
  {t : Edge n m → Sh → Sh}

/-- `Hsep` of `local_of_standard` for fibre points given by sheets of the bent polygon surface,
when the tile sheets are determined by their base signs, polygon signs and surface sheet. -/
theorem hsep_of_bend (hn : 2 ≤ n) (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1)
    (D : Regular (edge n m τ ε k)) (T : Laws (edge n m τ ε k) t) {S : Type}
    (ι : S → (Wall (Fin (n - 1)) → Bool)) (i : S → Edge n m → Bool) (σ : S → Sh)
    (hinj : ∀ s s', ι s = ι s' → i s = i s' → σ s = σ s' → s = s') :
    ∀ (s : S) (p : Tile n δ τ) (s' : S) (p' : Tile n δ τ),
      coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) → ι s = ι s' →
      p.val.1 = p'.val.1 →
      D.place T (i s) (σ s) (hk.bend h0 h1 ⟨p.val.2, p.property.panel⟩) =
        D.place T (i s') (σ s') (hk.bend h0 h1 ⟨p'.val.2, p'.property.panel⟩) →
      s = s' ∧ p = p' := by
  intro s p s' p' hp hι hx1 he
  obtain ⟨hx, hc, hs⟩ := (D.place_eq T).mp he
  have hstr := bend_strict hk h0 h1 ⟨p.val.2, p.property.panel⟩ (panel_strict hk hn hp).1
    (panel_strict hk hn hp).2
  have hi : i s = i s' := funext fun c => by
    by_contra hne
    exact (hstr c).ne' (hc c hne)
  have hs' : σ s = σ s' := by
    rw [hi, change_same] at hs
    exact hs
  have hpp : p.val.2 = p'.val.2 := congrArg Subtype.val ((hk.bend h0 h1).injective hx)
  exact ⟨hinj s s' hι hi hs', Subtype.ext (Prod.ext hx1 hpp)⟩

end Helper2.Large

namespace Helper2.Large
open Topology Helper6 Helper6.Polygon Helper6.Bent
variable {n m : ℕ} {δ τ ε : ℝ} {k : Fin (n + 1) → ℕ → ℝ}

section BundleSurj
variable {F : Type} [TopologicalSpace F] {hδ : 0 < δ}
  {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
  {h : Wall (Fin (n - 1)) → F ≃ₜ F} {h2 : ∀ c, h c * h c = 1}
  {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}

/-- Every point of the total space is a chamber point with signs and a fibre point. -/
theorem bundlePt_surj (e : (baseCore hδ hb h h2 hc).TotalSpace) :
    ∃ ι x v, bundlePt (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc) ι x v = e := by
  obtain ⟨b, w⟩ := e
  obtain ⟨h0, hsq, _⟩ := baseEq_nonneg b.2
  have hx : b.1.1 ∈ Chamber n δ := ⟨h0, fun c => by rw [← hsq c]; exact sq_nonneg _⟩
  have hbase : baseOf ((baseCore hδ hb h h2 hc).indexAt b) ⟨b.1.1, hx⟩ = b := by
    refine Subtype.ext (Prod.ext rfl (funext fun c => ?_))
    change Helper6.side (decide (0 ≤ b.1.2 c)) (Real.sqrt (ell δ b.1.1 c.1)) = b.1.2 c
    rw [← hsq c, Real.sqrt_sq_eq_abs]
    by_cases hpos : 0 ≤ b.1.2 c
    · simp [Helper6.side, hpos, abs_of_nonneg hpos]
    · simp [Helper6.side, hpos, abs_of_neg (lt_of_not_ge hpos)]
  refine ⟨(baseCore hδ hb h h2 hc).indexAt b, ⟨b.1.1, hx⟩, w, ?_⟩
  unfold bundlePt
  rw [FiberBundleCore.localTriv_symm_apply]
  change (⟨baseOf ((baseCore hδ hb h h2 hc).indexAt b) ⟨b.1.1, hx⟩,
    (baseCore hδ hb h h2 hc).coordChange ((baseCore hδ hb h h2 hc).indexAt b)
      ((baseCore hδ hb h h2 hc).indexAt (baseOf ((baseCore hδ hb h h2 hc).indexAt b) ⟨b.1.1, hx⟩))
      (baseOf ((baseCore hδ hb h h2 hc).indexAt b) ⟨b.1.1, hx⟩) w⟩ :
        (baseCore hδ hb h h2 hc).TotalSpace) = ⟨b, w⟩
  rw [hbase]
  exact congrArg (fun v : F => (⟨b, v⟩ : (baseCore hδ hb h h2 hc).TotalSpace))
    ((baseCore hδ hb h h2 hc).coordChange_self _ b ((baseCore hδ hb h h2 hc).mem_baseSet_at b) w)

end BundleSurj

variable {Sh : Type} [TopologicalSpace Sh] [DiscreteTopology Sh] [Finite Sh]
  {t : Edge n m → Sh → Sh}

/-- The tiles indexed by base signs, polygon signs and surface sheets cover the total space. -/
theorem cover_of_bend (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1)
    (D : Regular (edge n m τ ε k)) (T : Laws (edge n m τ ε k) t) {hδ : 0 < δ}
    {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
    {h : Wall (Fin (n - 1)) → (D.core T).TotalSpace ≃ₜ (D.core T).TotalSpace}
    {h2 : ∀ c, h c * h c = 1}
    {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}
    (x : (baseCore hδ hb h h2 hc).TotalSpace) :
    ∃ (s : (Wall (Fin (n - 1)) → Bool) × (Edge n m → Bool) × Sh) (z : Tile n δ τ),
      bundlePt s.1 (tileChamber z)
        (D.place T s.2.1 s.2.2 (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩)) = x := by
  obtain ⟨ι, y, v, rfl⟩ := bundlePt_surj x
  obtain ⟨i, σ, w, rfl⟩ := D.place_surj T v
  let q := (hk.bend h0 h1).symm w
  let z : Tile n δ τ := ⟨(y.1, q.1), ⟨y.2.1, fun c hc => y.2.2 ⟨c, hc⟩, q.2⟩⟩
  refine ⟨(ι, i, σ), z, ?_⟩
  have e1 : tileChamber z = y := Subtype.ext rfl
  have e2 : hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩ = w := (hk.bend h0 h1).apply_symm_apply w
  change bundlePt ι (tileChamber z)
    (D.place T i σ (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩)) = bundlePt ι y (D.place T i σ w)
  rw [e1, e2]

end Helper2.Large

namespace Helper2.Large
open Topology Helper6 Helper6.Polygon Helper6.Bent
variable {n m : ℕ} {δ τ ε r : ℝ} {k : Fin (n + 1) → ℕ → ℝ}
variable {Sh : Type} [TopologicalSpace Sh] [DiscreteTopology Sh] [Finite Sh]
  {t : Edge n m → Sh → Sh}

/-- A tile point carrying no facet label lies over the strict chamber. -/
theorem ell_pos_of_free {z : Tile n δ τ} (hz : ∀ L, ¬TileFaces r z L)
    (c : Wall (Fin (n - 1))) : 0 < ell δ z.val.1 c.1 := by
  classical
  rcases (z.property.base c.1 c.2).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    by_cases hall : ∀ d, IsCut c d → band r c ≤ |parSign z.val.2 d|
    · exact hz _ (Or.inr (Or.inr ⟨c, heq.symm, Or.inl ⟨hall, rfl⟩⟩))
    · push_neg at hall
      obtain ⟨d, hd, hlt⟩ := hall
      exact hz _ (Or.inr (Or.inr ⟨c, heq.symm, Or.inr ⟨d, hd, hlt.le, rfl⟩⟩))

/-- The `sep` field of `Plan.Tiles` for tiles indexed by base signs, polygon signs and surface
sheets. -/
theorem sep_of_bend (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1)
    (D : Regular (edge n m τ ε k)) (T : Laws (edge n m τ ε k) t) {hδ : 0 < δ}
    {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
    {h : Wall (Fin (n - 1)) → (D.core T).TotalSpace ≃ₜ (D.core T).TotalSpace}
    {h2 : ∀ c, h c * h c = 1}
    {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}
    (z : Tile n δ τ) (hz : ∀ L, ¬TileFaces r z L) :
    Function.Injective (fun s : (Wall (Fin (n - 1)) → Bool) × (Edge n m → Bool) × Sh =>
      bundlePt (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc) s.1 (tileChamber z)
        (D.place T s.2.1 s.2.2 (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩))) := by
  have hstr : (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩).1 ∈ strict (edge n m τ ε k) := by
    intro c
    exact lt_of_le_of_ne ((hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩).2 c)
      fun he => hz _ (edge_faces hk h0 h1 z c he.symm)
  rintro ⟨ι, i, σ⟩ ⟨ι', i', σ'⟩ he
  dsimp only at he
  have hbq := congrArg Bundle.TotalSpace.proj he
  obtain ⟨-, hsg⟩ := baseOf_eq hbq
  have hι : ι = ι' := funext fun c => by
    by_contra hne
    exact (ell_pos_of_free hz c).ne' (hsg c hne)
  subst hι
  have hv := ((baseCore hδ hb h h2 hc).localTriv ι).toOpenPartialHomeomorph.symm.injOn
    ⟨baseOf_mem ι (tileChamber z), trivial⟩ ⟨baseOf_mem ι (tileChamber z), trivial⟩ he
  obtain ⟨-, hcc, hs⟩ := (D.place_eq T).mp (congrArg Prod.snd hv)
  have hi : i = i' := funext fun c => by
    by_contra hne
    exact (hstr c).ne' (hcc c hne)
  subst hi
  rw [change_same] at hs
  change σ = σ' at hs
  rw [hs]

end Helper2.Large

namespace Helper2.Large
open Topology Helper6 Helper6.Polygon Helper6.Bent OMA.S_mo_8724 OMA.S_mo_8724.TopH
variable {n m : ℕ} {δ τ ε r : ℝ} {k : Fin (n + 1) → ℕ → ℝ}
variable {Sh : Type} [TopologicalSpace Sh] [DiscreteTopology Sh] [Finite Sh]
  {t : Edge n m → Sh → Sh}

/-- The tile maps of the surface bundle: chamber point, polygon sheet and bent polygon point. -/
noncomputable def putOfBend (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1)
    (D : Regular (edge n m τ ε k)) (T : Laws (edge n m τ ε k) t) {hδ : 0 < δ}
    {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
    {h : Wall (Fin (n - 1)) → (D.core T).TotalSpace ≃ₜ (D.core T).TotalSpace}
    {h2 : ∀ c, h c * h c = 1}
    {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}
    (s : (Wall (Fin (n - 1)) → Bool) × (Edge n m → Bool) × Sh) :
    C(Tile n δ τ, (baseCore hδ hb h h2 hc).TotalSpace) :=
  ⟨fun z => bundlePt s.1 (tileChamber z)
      (D.place T s.2.1 s.2.2 (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩)),
    (continuous_bundlePt s.1).comp (tileChamber.continuous.prodMk
      ((D.place_continuous T s.2.1 s.2.2).comp ((hk.bend h0 h1).continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))⟩

/-- `Plan.Tiles` for the surface bundle, from the formula for the map on tiles. -/
noncomputable def tilesOfBend (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1) (P : Plan n δ τ r)
    (D : Regular (edge n m τ ε k)) (T : Laws (edge n m τ ε k) t) {hδ : 0 < δ}
    {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
    {h : Wall (Fin (n - 1)) → (D.core T).TotalSpace ≃ₜ (D.core T).TotalSpace}
    {h2 : ∀ c, h c * h c = 1}
    {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}
    {I : Type} {ν : Fin (n + 1) → Equiv.Perm I} (a : Sh → I)
    (f : C((baseCore hδ hb h h2 hc).TotalSpace, Gluing ν))
    (hf : ∀ s z, f (putOfBend hk h0 h1 D T s z) = Gluing.incl ν (a s.2.2) (P.map z)) :
    P.Tiles (fun s : (Wall (Fin (n - 1)) → Bool) × (Edge n m → Bool) × Sh => a s.2.2) f where
  put := putOfBend hk h0 h1 D T
  cover := cover_of_bend hk h0 h1 D T
  sep z hz := sep_of_bend hk h0 h1 D T z hz
  image s z := Or.inl (hf s z)

end Helper2.Large

namespace Helper2.Large
open Topology Helper6 Helper6.Polygon Helper6.Bent OMA.S_mo_8724 OMA.S_mo_8724.TopH
variable {n m : ℕ} {δ τ ε r : ℝ} {k : Fin (n + 1) → ℕ → ℝ}
variable {Sh : Type} {t : Edge n m → Sh → Sh}

/-- The tile point over a chamber point and an old panel point. -/
def tileOf (y : Chamber n δ) (q : {p : Plane // InPanel n τ p}) : Tile n δ τ :=
  ⟨(y.1, q.1), ⟨y.2.1, fun c hc => y.2.2 ⟨c, hc⟩, q.2⟩⟩

/-- The tile maps on chamber times bent polygon, sent to the glued simplices. -/
noncomputable def phiOfBend (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1) (P : Plan n δ τ r)
    {I : Type} {ν : Fin (n + 1) → Equiv.Perm I} (a : Sh → I) (σ : Sh) :
    C(Chamber n δ × region (edge n m τ ε k), Gluing ν) :=
  ⟨fun p => Gluing.incl ν (a σ) (P.map (tileOf p.1 ((hk.bend h0 h1).symm p.2))),
    (Gluing.incl ν (a σ)).continuous.comp (P.map.continuous.comp
      (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp ((hk.bend h0 h1).symm.continuous.comp continuous_snd))) _))⟩

theorem phiOfBend_tile (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1) (P : Plan n δ τ r)
    {I : Type} {ν : Fin (n + 1) → Equiv.Perm I} (a : Sh → I) (σ : Sh) (z : Tile n δ τ) :
    phiOfBend hk h0 h1 P (ν := ν) a σ
        (tileChamber z, hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩) =
      Gluing.incl ν (a σ) (P.map z) := by
  change Gluing.incl ν (a σ) (P.map (tileOf (tileChamber z)
    ((hk.bend h0 h1).symm (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Condition (a) of `bundle_map_of_tiles` for `phiOfBend`, when every polygon edge changes the
sheet of the given family by the step of its label. -/
theorem phiOfBend_edge (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1) (P : Plan n δ τ r)
    {S I : Type} {ν : Fin (n + 1) → Equiv.Perm I} {a0 : S → I} (d : Sheets n S (Gluing ν))
    (ha : ∀ s, d.cell s = Gluing.incl ν (a0 s)) (π : Sh → S)
    (ht : ∀ c σ (p : Dl n), OnFace ⟨edgeLabel c, edgeLabel_ne hk c⟩ p →
      d.cell (π (t c σ)) p = d.cell (π σ) p)
    (σ : Sh) (y : Chamber n δ) (x : region (edge n m τ ε k)) (c : Edge n m)
    (hx : edge n m τ ε k c x.1 = 0) :
    phiOfBend hk h0 h1 P (ν := ν) (a0 ∘ π) σ (y, x) =
      phiOfBend hk h0 h1 P (ν := ν) (a0 ∘ π) (t c σ) (y, x) := by
  let z := tileOf y ((hk.bend h0 h1).symm x)
  have hb : hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩ = x := (hk.bend h0 h1).apply_symm_apply x
  have hz : edge n m τ ε k c (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩).1 = 0 := by
    rw [hb]
    exact hx
  change Gluing.incl ν (a0 (π σ)) (P.map z) = Gluing.incl ν (a0 (π (t c σ))) (P.map z)
  rw [← ha, ← ha]
  exact (ht c σ _ fun b hb => (P.collar z _ (edge_faces hk h0 h1 z c hz)).self_of_nhds b hb).symm

end Helper2.Large


namespace Helper2.Large
open Topology Helper6 Helper6.Polygon Helper6.Bent OMA.S_mo_8724 OMA.S_mo_8724.TopH
open scoped Manifold ContDiff
variable {n m : ℕ} {δ τ ε r : ℝ} {k : Fin (n + 1) → ℕ → ℝ}

/-- Tile indices: base signs, polygon signs and the extra surface sheet coordinate. -/
abbrev BendIx (n m : ℕ) (Sh0 : Type) := (Wall (Fin (n - 1)) → Bool) × (Edge n m → Bool) × Sh0

def ixOf {Sh Sh0 S : Type} (e : Sh ≃ Sh0 × S) (x : BendIx n m Sh0 × S) :
    (Wall (Fin (n - 1)) → Bool) × (Edge n m → Bool) × Sh :=
  (x.1.1, x.1.2.1, e.symm (x.1.2.2, x.2))

theorem ixOf_injective {Sh Sh0 S : Type} (e : Sh ≃ Sh0 × S) :
    Function.Injective (ixOf (n := n) (m := m) e) := by
  rintro ⟨⟨a, b, c⟩, f⟩ ⟨⟨a', b', c'⟩, f'⟩ he
  simp only [ixOf, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, he3⟩ := he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.symm.injective he3)
  rfl

variable {Sh Sh0 S : Type} [TopologicalSpace Sh] [DiscreteTopology Sh] [Finite Sh]
  {t : Edge n m → Sh → Sh}

/-- `Plan.Tiles` with tile index `J × S` as `Panels` requires. -/
noncomputable def tilesIx (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1) (P : Plan n δ τ r)
    (D : Regular (edge n m τ ε k)) (T : Laws (edge n m τ ε k) t) {hδ : 0 < δ}
    {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
    {h : Wall (Fin (n - 1)) → (D.core T).TotalSpace ≃ₜ (D.core T).TotalSpace}
    {h2 : ∀ c, h c * h c = 1}
    {hc : ∀ c d : Wall (Fin (n - 1)), c.1 ⊆ d.1 → Commute (h c) (h d)}
    (e : Sh ≃ Sh0 × S) {I : Type} {ν : Fin (n + 1) → Equiv.Perm I} (a : S → I)
    (f : C((baseCore hδ hb h h2 hc).TotalSpace, Gluing ν))
    (hf : ∀ s z, f (putOfBend hk h0 h1 D T s z) = Gluing.incl ν (a (e s.2.2).2) (P.map z)) :
    P.Tiles (fun x : BendIx n m Sh0 × S => a x.2) f where
  put x := putOfBend hk h0 h1 D T (ixOf e x)
  cover x := by
    obtain ⟨s, z, hs⟩ := cover_of_bend hk h0 h1 D T x
    refine ⟨((s.1, s.2.1, (e s.2.2).1), (e s.2.2).2), z, ?_⟩
    simp only [ixOf, Prod.mk.eta, Equiv.symm_apply_apply]
    exact hs
  sep z hz := (sep_of_bend hk h0 h1 D T z hz).comp (ixOf_injective e)
  image x z := by
    have hx := hf (ixOf e x) z
    simp only [ixOf, Equiv.apply_symm_apply] at hx
    exact Or.inl hx

end Helper2.Large

namespace Helper2.Large
open Topology Helper6 Helper6.Polygon Helper6.Bent OMA.S_mo_8724 OMA.S_mo_8724.TopH
open scoped Manifold ContDiff
variable {n : ℕ} {δ τ r : ℝ}

/-- `Panels` from a bent polygon surface whose sheets Sh ≃ Sh0 × S keep the simplex cells on the
edge labels, wall involutions which preserve the tile maps over their walls, and the chart
conditions of `local_of_standard` on the tiles. -/
theorem panels_of_bend (hn : 3 ≤ n) {P : Plan n δ τ r} {hδ : 0 < δ}
    {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
    (H : ∀ (I S : Type) [Fintype I] [Fintype S] [Nonempty S]
      (ν : Fin (n+1) → Equiv.Perm I) (a : S → I) (d : Sheets n S (Gluing ν)),
      (∀ s, d.cell s = Gluing.incl ν (a s)) →
      ∃ (m : ℕ) (k : Fin (n + 1) → ℕ → ℝ) (ε : ℝ) (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1)
        (Sh : Type) (_ : Fintype Sh) (_ : TopologicalSpace Sh) (_ : DiscreteTopology Sh)
        (Sh0 : Type) (_ : Fintype Sh0) (_ : Nonempty Sh0) (e : Sh ≃ Sh0 × S)
        (t : Edge n m → Sh → Sh) (T : Laws (edge n m τ ε k) t),
        (∀ c σ (p : Dl n), OnFace ⟨edgeLabel c, edgeLabel_ne hk c⟩ p →
          d.cell (e (t c σ)).2 p = d.cell (e σ).2 p) ∧
        ∃ (h : CutWall n → ((hk.regular h0 h1).surface T).Carrier ≃ₜ
            ((hk.regular h0 h1).surface T).Carrier)
          (h2 : ∀ c, h c * h c = 1)
          (hc : ∀ c d : CutWall n, c.1 ⊆ d.1 → Commute (h c) (h d)),
          (∀ c, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (h c)) ∧
          (∀ (c : CutWall n) (y : Chamber n δ), ell δ y.1 c.1 = 0 →
            ∀ i σ x i' σ' x', h c ((hk.regular h0 h1).place T i σ x) =
                (hk.regular h0 h1).place T i' σ' x' →
              phiOfBend hk h0 h1 P (ν := ν) (a ∘ fun σ => (e σ).2) σ (y, x) =
                phiOfBend hk h0 h1 P (ν := ν) (a ∘ fun σ => (e σ).2) σ' (y, x')) ∧
          ∃ (K : Set (Fin n → ℝ)) (A : Set (baseCore hδ hb h h2 hc).TotalSpace),
            Bornology.IsBounded K ∧ interior (Set.range (coords (n := n) δ τ)) ⊆ K ∧
            (∀ (s : BendIx n m Sh0 × S) (p : Tile n δ τ),
              coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) →
              putOfBend hk h0 h1 (hk.regular h0 h1) T (ixOf e s) p ∈ A) ∧
            (∀ x, SmallAt A x ∨ LargeAt A x) ∧
            ∀ x ∈ A, (∃ (s : BendIx n m Sh0 × S) (p : Tile n δ τ),
                coords δ τ p ∈ interior (Set.range (coords (n := n) δ τ)) ∧
                putOfBend hk h0 h1 (hk.regular h0 h1) T (ixOf e s) p = x) ∨
              WallNear (coords δ τ)
                (fun s : BendIx n m Sh0 × S => putOfBend hk h0 h1 (hk.regular h0 h1) T (ixOf e s))
                (fun s => d.sign s.2) (interior (Set.range (coords (n := n) δ τ))) K x) :
    Panels P hδ hb := by
  have hn2 : 2 ≤ n := by omega
  apply panels_of_local hn2
  intro I S _ _ _ ν a d ha
  obtain ⟨m, k, ε, hk, h0, h1, Sh, _, _, _, Sh0, _, _, e, t, T, ht, h, h2, hc, hsm, Hsym, K, A,
    hK, hMK, Htiles, Hcharts, Hwalls⟩ := H I S ν a d ha
  have : Nonempty Sh := ⟨e.symm (Classical.arbitrary Sh0, Classical.arbitrary S)⟩
  let D := hk.regular h0 h1
  let π : Sh → S := fun σ => (e σ).2
  obtain ⟨f, hf⟩ := bundle_map_of_tiles (n := n) D T hδ hb h h2 hc
    (fun _ _ σ => phiOfBend hk h0 h1 P (ν := ν) (a ∘ π) σ)
    (fun ι i s y x c hx => phiOfBend_edge hk h0 h1 P d ha π ht s y x c hx)
    (fun ψ hψ ι ι' y v hy => by
      refine transport_gen h (P := fun c => ell δ y.1 c.1 = 0) hy (fun b w => ψ b (y, w))
        (fun b w c hcy => ?_) v
      obtain ⟨i, σ, x, rfl⟩ := D.place_surj T w
      obtain ⟨i', σ', x', hx'⟩ := D.place_surj T (h c (D.place T i σ x))
      change ψ b (y, D.place T i σ x) = ψ (flipAt b c) (y, h c (D.place T i σ x))
      rw [hψ, ← hx', hψ]
      exact Hsym c y hcy i σ x i' σ' x' hx'.symm)
  have hft : ∀ s z, f (putOfBend hk h0 h1 D T s z) = Gluing.incl ν (a (e s.2.2).2) (P.map z) :=
    fun s z => (hf s.1 s.2.1 s.2.2 (tileChamber z) _).trans
      (phiOfBend_tile hk h0 h1 P (a ∘ π) s.2.2 z)
  let Dt := tilesIx hk h0 h1 P D T e a f hft
  have hreg : (region (edge n m τ ε k)).Nonempty :=
    ⟨_, (hk.bend h0 h1 ⟨(P.back P.patch.mid).val.2, (P.back P.patch.mid).property.panel⟩).2⟩
  let fib : BendIx n m Sh0 × S → C(Tile n δ τ, (D.core T).TotalSpace) := fun s =>
    ⟨fun z => D.place T s.1.2.1 (e.symm (s.1.2.2, s.2))
        (hk.bend h0 h1 ⟨z.val.2, z.property.panel⟩),
      (D.place_continuous T _ _).comp ((hk.bend h0 h1).continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))⟩
  refine ⟨D.surface T, h, h2, hc, D.surface_smooth T, D.surface_compact T,
    D.surface_nonempty T hreg, hsm, BendIx n m Sh0, inferInstance, inferInstance, f, Dt,
    interior (Set.range (coords (n := n) δ τ)), K, A, ?_⟩
  exact local_of_standard hn2 Dt (fun s => d.sign s.2) (fun s => s.1.1) fib
    (fun s z => rfl)
    (fun s p s' p' hp hι hx he => hsep_of_bend hn2 hk h0 h1 D T (fun s => s.1.1)
      (fun s => s.1.2.1) (fun s => e.symm (s.1.2.2, s.2))
      (fun (s s' : BendIx n m Sh0 × S) e1 e2
        (e3 : e.symm (s.1.2.2, s.2) = e.symm (s'.1.2.2, s'.2)) =>
          ixOf_injective e (Prod.ext e1 (Prod.ext e2 e3)))
      s p s' p' hp hι hx he)
    (fun s => hpair_of_bend hn2 hk h0 h1 D T s.1.1 s.1.2.1 (e.symm (s.1.2.2, s.2)))
    hK hMK Htiles Hcharts Hwalls

end Helper2.Large

namespace Helper2.Large
open Topology Helper6 Helper6.Polygon Helper6.Bent OMA.S_mo_8724 OMA.S_mo_8724.TopH
variable {n m : ℕ} {δ τ ε r : ℝ} {k : Fin (n + 1) → ℕ → ℝ}
variable {Sh : Type} [TopologicalSpace Sh] [DiscreteTopology Sh] {t : Edge n m → Sh → Sh}

/-- The symmetry condition of `panels_of_bend` for a wall map which keeps the polygon point and
changes the sheet by the step of a face carried by the tile point over the wall. -/
theorem sym_of_fixed (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1) (P : Plan n δ τ r)
    {S I : Type} {ν : Fin (n + 1) → Equiv.Perm I} {a0 : S → I} (d : Sheets n S (Gluing ν))
    (ha : ∀ s, d.cell s = Gluing.incl ν (a0 s)) (π : Sh → S)
    (ht : ∀ c σ (p : Dl n), OnFace ⟨edgeLabel c, edgeLabel_ne hk c⟩ p →
      d.cell (π (t c σ)) p = d.cell (π σ) p)
    (D : Regular (edge n m τ ε k)) (T : Laws (edge n m τ ε k) t)
    (g : (D.core T).TotalSpace → (D.core T).TotalSpace) (y : Chamber n δ)
    (hg : ∀ i σ x, ∃ (i' : Edge n m → Bool) (σ' : Sh) (w : Face n), g (D.place T i σ x) = D.place T i' σ' x ∧
      (∀ p : Dl n, OnFace w p → d.cell (π σ') p = d.cell (π σ) p) ∧ TileFaces r (tileOf y ((hk.bend h0 h1).symm x)) w.val) :
    ∀ i σ x i' σ' x', g (D.place T i σ x) = D.place T i' σ' x' →
      phiOfBend hk h0 h1 P (ν := ν) (a0 ∘ π) σ (y, x) =
        phiOfBend hk h0 h1 P (ν := ν) (a0 ∘ π) σ' (y, x') := by
  intro i σ x i' σ' x' he
  obtain ⟨j, ρ, w, hj, hs, hw⟩ := hg i σ x
  rw [hj] at he
  obtain ⟨rfl, hcx, hch⟩ := (D.place_eq T).mp he
  have step1 : phiOfBend hk h0 h1 P (ν := ν) (a0 ∘ π) σ (y, x) =
      phiOfBend hk h0 h1 P (ν := ν) (a0 ∘ π) ρ (y, x) := by
    change Gluing.incl ν (a0 (π σ)) (P.map (tileOf y ((hk.bend h0 h1).symm x))) =
      Gluing.incl ν (a0 (π ρ)) (P.map (tileOf y ((hk.bend h0 h1).symm x)))
    rw [← ha, ← ha]
    exact (hs _ fun b hb => (P.collar _ _ hw).self_of_nhds b hb).symm
  have step2 := T.transport hcx (fun _ v => phiOfBend hk h0 h1 P (ν := ν) (a0 ∘ π) v (y, x))
    (fun _ v c hc => phiOfBend_edge hk h0 h1 P d ha π ht v y x c hc) ρ
  rw [hch] at step2
  exact step1.trans step2

end Helper2.Large

namespace Helper6.Assemble
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Helper2.Large
variable {n N : ℕ} {S X : Type} [TopologicalSpace X]

/-- A point of the simplex on the face of one vertex is that vertex. -/
theorem eq_vx_of_onFace {a : Fin (n + 1)} {q : Dl n}
    (h : ∀ i, i ∉ ({a} : Finset (Fin (n + 1))) → q.1 i = 0) : q = SmallChains.vx a := by
  have h1 : q.1 a = 1 := by
    have hs := q.2.2
    rw [Finset.sum_eq_single a (fun b _ hb => h b (by simpa using hb)) (by simp)] at hs
    exact hs
  apply Subtype.ext
  funext j
  change q.1 j = (Pi.single a (1 : ℝ) : Fin (n + 1) → ℝ) j
  by_cases hj : j = a
  · subst hj
    simp [h1]
  · rw [Pi.single_apply, if_neg hj]
    exact h j (by simpa using hj)

end Helper6.Assemble

namespace Helper6.Twin
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Big
noncomputable section
variable {n : ℕ} {S X : Type} [TopologicalSpace X] {d : Sheets n S X}
  {a b : Fin (n+1)} {L T K : Face n}

/-- The two sides of the chord consult different coordinates of the sheet. -/
structure State (d : Sheets n S X) where
  p : S
  g : Om d
  h : Om d
  i : Bool
  j : Bool

def unpack (d : Sheets n S X) : State d ≃ (Om d × Om d × Bool × Bool) × S where
  toFun s := ((s.g,s.h,s.i,s.j),s.p)
  invFun q := ⟨q.2,q.1.1,q.1.2.1,q.1.2.2.1,q.1.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite S] : Finite (State d) := Finite.of_equiv _ (unpack d).symm
instance [Nonempty S] : Nonempty (State d) := ⟨⟨Classical.arbitrary S,1,1,false,false⟩⟩
instance : TopologicalSpace (State d) := ⊥
instance : DiscreteTopology (State d) := ⟨rfl⟩

def wr (d : Sheets n S X) (L : Face n) : Om d := ⟨letter d L, letter_om d L⟩

def ev (g : Om d) : Equiv.Perm S := g.val ∅

theorem ev_wr (d : Sheets n S X) (L : Face n) : ev (wr d L) = d.step L := by
  simp [ev,wr,letter]

theorem ev_mul (x y : Om d) : ev (x*y) = ev x * ev y := rfl

theorem wr_sq (d : Sheets n S X) (L : Face n) : wr d L * wr d L = 1 :=
  Subtype.ext (letter_sq d L)

theorem wr_comm (d : Sheets n S X) (h : Nested T K) : wr d T * wr d K = wr d K * wr d T :=
  Subtype.ext (letter_comm d h)

theorem wr_act (d : Sheets n S X) (h : Nested T K) (x : Om d) :
    wr d T * (wr d K * x) = wr d K * (wr d T * x) := by
  rw [← mul_assoc, wr_comm d h, mul_assoc]

theorem step_act (d : Sheets n S X) (h : Nested T K) (x : S) :
    d.step T (d.step K x) = d.step K (d.step T x) :=
  DFunLike.congr_fun (nested_comm d h) x

def shift (L : Face n) (s : State d) : State d :=
  ⟨d.step L s.p, wr d L * s.g, wr d L * s.h,s.i,s.j⟩

theorem shift_inv (L : Face n) : Function.Involutive (shift (d := d) L) := by
  intro s
  have he : d.step L (d.step L s.p) = s.p := DFunLike.congr_fun (d.sq L) _
  simp only [shift, he, ← mul_assoc,wr_sq,one_mul]

theorem shift_comm (u : Nested T K) :
    Function.Commute (shift (d := d) T) (shift K) := by
  intro s
  simp only [shift,wr_act d u,step_act d u]

def read (r : Slot d a) (g : Om d) (i : Bool) : Om d :=
  up d a (ret d a g * r.1 i * (ret d a g)⁻¹)

theorem read_sq (r : Slot d a) (g : Om d) (i : Bool) : read r g i * read r g i = 1 := by
  unfold read
  rw [← map_mul]
  have he (v : At d a) : v * r.1 i * v⁻¹ * (v * r.1 i * v⁻¹) = 1 := by
    calc _ = v * (r.1 i * r.1 i) * v⁻¹ := by group
         _ = 1 := by rw [(r.2 i).1]; group
  rw [he, map_one]

theorem read_twice (r : Slot d a) (g : Om d) (i : Bool) (s : S) :
    ev (read r g i) (ev (read r g i) s) = s :=
  DFunLike.congr_fun (congrArg ev (read_sq r g i)) s

theorem read_neg (r : Slot d a) (g : Om d) (i : Bool) (s : S) :
    d.sign (ev (read r g i) s) = -d.sign s :=
  conj_neg d (At.mem (ret d a g)) (r.2 i).2 s

theorem read_cell (r : Slot d a) (g : Om d) (i : Bool) (s : S) :
    d.cell (ev (read r g i) s) (SmallChains.vx a) = d.cell s (SmallChains.vx a) :=
  (At.mem (ret d a g * r.1 i * (ret d a g)⁻¹)).1 s

theorem read_mul (r : Slot d a) (h : a ∈ L.val) (g : Om d) (i : Bool) :
    read r (wr d L * g) i * wr d L = wr d L * read r g i := by
  have hr : ret d a (wr d L) = let' d L h := ret_up d a (let' d L h)
  have hm : up d a (let' d L h) = wr d L := rfl
  simp only [read, map_mul, mul_inv_rev, map_inv, hr, hm]
  group

theorem read_step (r : Slot d a) (h : a ∈ L.val) (g : Om d) (i : Bool) (s : S) :
    ev (read r (wr d L * g) i) (d.step L s) = d.step L (ev (read r g i) s) := by
  have hm := congrArg ev (read_mul r h g i)
  rw [ev_mul, ev_mul, ev_wr] at hm
  exact DFunLike.congr_fun hm s

def west (r : Slot d a) (s : State d) : State d :=
  ⟨ev (read r s.h s.j) s.p, read r s.h s.j * s.g, s.h, !s.i, s.j⟩

def east (r : Slot d a) (s : State d) : State d :=
  ⟨ev (read r s.g false) s.p, s.g, read r s.g s.i * s.h, s.i, !s.j⟩

theorem west_inv (r : Slot d a) : Function.Involutive (west r) := by
  intro s
  simp only [west,read_twice,← mul_assoc,read_sq,one_mul,Bool.not_not]

theorem east_inv (r : Slot d a) : Function.Involutive (east r) := by
  intro s
  simp only [east,read_twice,← mul_assoc,read_sq,one_mul,Bool.not_not]

theorem west_comm (r : Slot d a) (h : a ∈ L.val) : Function.Commute (shift L) (west r) := by
  intro s
  simp only [west, shift, read_step r h, ← mul_assoc, read_mul r h]

theorem east_comm (r : Slot d a) (h : a ∈ L.val) : Function.Commute (shift L) (east r) := by
  intro s
  simp only [east, shift, read_step r h, ← mul_assoc, read_mul r h]

/-- Both branches of an active slot are literal face actions. -/
def Active (r : Slot d a) (g : Om d) (T K : Face n) : Prop :=
  ∀ i, read r g i = wr d (pair T K i)

theorem active_exists (d : Sheets n S X) [Nonempty S] (h : T ≤ K) (ha : a ∈ T.val)
    (g : Om d) : ∃ r : Slot d a, Active r g T K := by
  let s : Sh d := (Classical.arbitrary S,g,false)
  refine ⟨sel d (pair T K) (pair_mem h ha) s, fun i => ?_⟩
  change up d a (ret d a g * ((ret d a g)⁻¹ * let' d _ _ * ret d a g) * (ret d a g)⁻¹) = _
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel,one_mul,mul_assoc,mul_inv_cancel,mul_one]
  rfl

theorem read_inj {r u : Slot d a} (g : Om d) (e : ∀ i, read r g i = read u g i) : r = u := by
  apply Subtype.ext
  funext i
  have h : ret d a g * r.1 i * (ret d a g)⁻¹ = ret d a g * u.1 i * (ret d a g)⁻¹ :=
    Subtype.ext (congrArg (fun q : Om d => q.val) (e i))
  exact mul_left_cancel (mul_right_cancel h)

theorem active_unique {r u : Slot d a} {g : Om d} (h : Active r g T K) (h' : Active u g T K) :
    r = u := read_inj g fun i => (h i).trans (h' i).symm

theorem active_mul {r : Slot d a} {g : Om d} (h : Active r g T K)
    (ha : a ∈ L.val) (hl : ∀ i, Nested L (pair T K i)) :
    Active r (wr d L * g) T K := by
  intro i
  apply mul_right_cancel (b := wr d L)
  rw [read_mul r ha, h i, wr_comm d (hl i)]

def Both (r : Slot d a) (u : Slot d b) (T K : Face n) (s : State d) : Prop :=
  Active r s.h T K ∧ Active u s.g T K

variable {r : Slot d a} {u : Slot d b} {s : State d}

theorem both_shift (hs : Both r u T K s) (ha : a ∈ L.val) (hb : b ∈ L.val)
    (hl : ∀ i, Nested L (pair T K i)) : Both r u T K (shift L s) :=
  ⟨active_mul hs.1 ha hl, active_mul hs.2 hb hl⟩

def goW (T K : Face n) (s : State d) : State d :=
  ⟨d.step (pair T K s.j) s.p, wr d (pair T K s.j)*s.g, s.h, !s.i, s.j⟩

def goE (T K : Face n) (s : State d) : State d :=
  ⟨d.step K s.p, s.g, wr d (pair T K s.i)*s.h, s.i, !s.j⟩

theorem west_active (hs : Active r s.h T K) : west r s = goW T K s := by
  unfold west
  rw [hs,ev_wr]
  rfl

theorem east_active (hs : Active u s.g T K) : east u s = goE T K s := by
  unfold east
  rw [hs, hs, ev_wr]
  rfl

theorem both_west (hs : Both r u T K s) (h : T ≤ K) (hb : b ∈ T.val) :
    Both r u T K (west r s) := by
  rw [west_active hs.1]
  exact ⟨hs.1, active_mul hs.2 (pair_mem h hb _) (pair_nested h _)⟩

theorem both_east (hs : Both r u T K s) (h : T ≤ K) (ha : a ∈ T.val) :
    Both r u T K (east u s) := by
  rw [east_active hs.2]
  exact ⟨active_mul hs.1 (pair_mem h ha _) (pair_nested h _), hs.2⟩

theorem go_four (h : T ≤ K) (s : State d) :
    goW T K (goE T K (goW T K (goE T K s))) = shift T (shift K s) := by
  have h1 (v : S) : d.step K (d.step K v) = v := DFunLike.congr_fun (d.sq K) _
  have h2 (i : Bool) (v : Om d) :
      wr d (pair T K (!i)) * (wr d (pair T K i) * v) = wr d T * (wr d K * v) := by
    cases i
    · rfl
    · exact wr_act d (Or.inr h) _
  have h3 (i : Bool) (v : S) : d.step (pair T K i) (d.step K (d.step (pair T K (!i)) (d.step K v))) =
      d.step T (d.step K v) := by
    cases i
    · change d.step K (d.step K (d.step T (d.step K v))) = _
      rw [h1]
    · change d.step T (d.step K (d.step K (d.step K v))) = _
      rw [h1]
  simp only [goW,goE,shift,Bool.not_not,h3]
  rw [h2, ← Bool.not_not s.j]
  simp only [Bool.not_not]
  exact congrArg (fun g => State.mk _ g _ _ _) (by simpa using h2 (!s.j) s.g)

theorem four (hs : Both r u T K s) (h : T ≤ K) (ha : a ∈ T.val) (hb : b ∈ T.val) :
    west r (east u (west r (east u s))) = shift T (shift K s) := by
  have h1 := both_east hs h ha
  have h2 := both_west h1 h hb
  have h3 := both_east h2 h ha
  rw [west_active h3.1, east_active h2.2, west_active h1.1, east_active hs.2, go_four h]

theorem eight (hs : Both r u T K s) (h : T ≤ K) (ha : a ∈ T.val) (hb : b ∈ T.val) :
    west r (east u (west r (east u (west r (east u (west r (east u s))))))) = s := by
  have h1 := both_east hs h ha
  have h2 := both_west h1 h hb
  have h3 := both_east h2 h ha
  have h4 := both_west h3 h hb
  rw [four h4 h ha hb, four hs h ha hb, shift_comm (Or.inr h) (shift K s), shift_inv, shift_inv]

end
end Helper6.Twin

namespace Helper6.Twin
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Big Bent Slots Helper2.Large
noncomputable section
variable {n m : ℕ} {S X : Type} [TopologicalSpace X] {d : Sheets n S X}
  {a b : Fin (n+1)} {j : Fin (m+1)} {L T K : Face n}
  {k : Fin (n+1) → ℕ → ℝ}

structure Gates (d : Sheets n S X) (m : ℕ) (k : Fin (n+1) → ℕ → ℝ) where
  hn : 3 ≤ n
  slot : ∀ a : Fin (n+1), Fin (m+1) → Option (Bool × Slot d a)
  sep : ∀ a j, j.val % 2 = 0 ∨ j.val = m → slot a j = none
  w : ∀ a j r, slot a j = some (true,r) → (a.val : ℝ) < k a j
  e : ∀ a j r, slot a j = some (false,r) → k a (j.val+1) < (a.val : ℝ)

namespace Gates
variable (G : Gates d m k)

def act (a : Fin (n+1)) (j : Fin (m+1)) : State d → State d :=
  match G.slot a j with
  | none => shift (pt G.hn a)
  | some (true,r) => west r
  | some (false,r) => east r

def step : Edge n m → State d → State d
  | .inl _ => shift (dia G.hn)
  | .inr (.inl c) => shift (bord G.hn c)
  | .inr (.inr (a,j)) => G.act a j

theorem act_none (h : j.val % 2 = 0 ∨ j.val = m) :
    G.act a j = shift (pt G.hn a) := by simp only [act,G.sep _ _ h]

theorem step_w {r : Slot d a} (h : G.slot a j = some (true,r)) :
    G.step (.inr (.inr (a,j))) = west r := by simp only [step,act,h]

theorem step_e {r : Slot d a} (h : G.slot a j = some (false,r)) :
    G.step (.inr (.inr (a,j))) = east r := by simp only [step,act,h]

theorem inv (c : Edge n m) : Function.Involutive (G.step c) := by
  rcases c with u | i | ⟨a,j⟩
  · exact shift_inv _
  · exact shift_inv _
  · simp only [step,act]
    split
    · exact shift_inv _
    · exact west_inv _
    · exact east_inv _

theorem act_comm (ha : a ∈ L.val) (j : Fin (m+1)) : Function.Commute (shift L) (G.act a j) := by
  unfold act
  split
  · exact shift_comm (Or.inr (pt_le G.hn ha))
  · exact west_comm _ ha
  · exact east_comm _ ha

theorem comm (c : Edge n m) (h : edgeLabel c ⊆ L.val) :
    Function.Commute (shift L) (G.step c) := by
  rcases c with u | i | ⟨a,j⟩
  · exact shift_comm (Or.inr (show dia G.hn ≤ L from h))
  · exact shift_comm (Or.inr (show bord G.hn i ≤ L from h))
  · exact G.act_comm (h (Finset.mem_singleton_self _)) j

theorem next (c e : Edge n m) (h : Next c e) : Function.Commute (G.step c) (G.step e) := by
  rcases c with u | o | ⟨a,j⟩ <;> rcases e with v | q | ⟨b,i⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨h1,h2⟩ := h
    have hb : b = 0 := Fin.ext h1
    exact G.act_comm (hb.symm ▸ zero_mem G.hn) i
  · exact h.elim
  · exact h.elim
  · obtain ⟨h1,h2⟩ := h
    have hb : o.succ = b := Fin.ext h1
    exact G.act_comm (hb ▸ right_mem G.hn o) i
  · obtain ⟨h1,h2⟩ := h
    have ha : a = Fin.last n := Fin.ext h1
    exact (G.act_comm (ha.symm ▸ last_mem G.hn) j).symm
  · obtain ⟨h1,h2⟩ := h
    have ha : a = q.castSucc := Fin.ext h1
    exact (G.act_comm (ha.symm ▸ left_mem G.hn q) j).symm
  · obtain ⟨rfl,h2⟩ := h
    change Function.Commute (G.act a j) (G.act a i)
    rcases Nat.mod_two_eq_zero_or_one j.val with hj|hj
    · rw [G.act_none (Or.inl hj)]
      exact G.act_comm (mem_pt G.hn a) i
    · rw [G.act_none (a := a) (j := i) (by omega)]
      exact (G.act_comm (mem_pt G.hn a) j).symm

theorem neg (c : Edge n m) (s : State d) : d.sign (G.step c s).p = -d.sign s.p := by
  rcases c with u | i | ⟨a,j⟩
  · exact d.neg _ _
  · exact d.neg _ _
  · cases he : G.slot a j with
    | none =>
      simp only [step,act,he]
      exact d.neg _ _
    | some z =>
      rcases z with ⟨_|_,r⟩ <;> simp only [step,act,he] <;> exact read_neg r _ _ _

theorem cell (c : Edge n m) (s : State d) (v : Dl n) (hv : ∀ i ∉ edgeLabel c, v.val i = 0) :
    d.cell (G.step c s).p v = d.cell s.p v := by
  rcases c with u | i | ⟨a,j⟩
  · exact (d.agree (dia G.hn) _ _ hv).symm
  · exact (d.agree (bord G.hn i) _ _ hv).symm
  · have eq : v = SmallChains.vx a := Assemble.eq_vx_of_onFace hv
    subst v
    cases he : G.slot a j with
    | none =>
      simp only [step,act,he]
      exact (d.agree (pt G.hn a) _ _ hv).symm
    | some z =>
      rcases z with ⟨_|_,r⟩ <;> simp only [step,act,he] <;> exact read_cell r _ _ _

theorem west_side (h : (a.val : ℝ) ≤ k a (j.val+1)) (s : State d) :
    (G.act a j s).h = s.h ∨ G.act a j = shift (pt G.hn a) := by
  cases he : G.slot a j with
  | none => right; simp [act,he]
  | some z =>
    rcases z with ⟨_|_,r⟩
    · exact ((G.e a j r he).not_ge h).elim
    · left; simp [act,he,west]

theorem east_side (h : k b j ≤ (b.val : ℝ)) (s : State d) :
    (G.act b j s).g = s.g ∨ G.act b j = shift (pt G.hn b) := by
  cases he : G.slot b j with
  | none => right; simp [act,he]
  | some z =>
    rcases z with ⟨_|_,r⟩
    · left; simp [act,he,east]
    · exact ((G.w b j r he).not_ge h).elim

end Gates
end
end Helper6.Twin

namespace Helper6.Twin
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Big Bent Slots Filter Topology
noncomputable section
variable {n m : ℕ} {S X : Type} [TopologicalSpace X] {d : Sheets n S X}
    {a : Fin (n+1)} {τ : ℝ}

def mesh (n : ℕ) (τ : ℝ) (m : ℕ) (a : Fin (n+1)) (j : ℕ) : ℝ :=
  xm n τ a + j * ((xp n τ a - xm n τ a) / (m + 1))

theorem mesh_knots (hn : 3 ≤ n) (ht : 0 < τ) (hs : (2 * (n : ℝ) + 2) * τ < 1) (m : ℕ) :
    Knots n m τ (mesh n τ m) := by
  refine ⟨hn,ht,hs,fun _ => by simp [mesh], ?_, ?_⟩
  · intro a
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    unfold mesh
    push_cast
    rw [mul_div_cancel₀ _ this]
    ring
  · intro a j _
    have h1 : 0 < (xp n τ a - xm n τ a) / ((m : ℝ) + 1) :=
      div_pos (sub_pos.mpr (xm_lt_xp hn ht hs a)) (by positivity)
    unfold mesh
    push_cast
    linarith

/-- A prescribed residue of the odd runs eventually occurs inside each subinterval. -/
theorem mesh_residue {x y : ℝ} (hx : xm n τ a < x) (hxy : x < y) (hy : y < xp n τ a)
    {N : ℕ} (q : Fin N) :
    ∀ᶠ m : ℕ in atTop, ∃ j : Fin (m+1), j.val % 2 = 1 ∧ j.val ≠ m ∧
      (j.val / 2) % N = q.val ∧ x < mesh n τ m a j ∧ mesh n τ m a (j.val+1) < y := by
  let v := xm n τ a
  let w := xp n τ a
  have hv : v < x := hx
  have hw : y < w := hy
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from Nat.zero_lt_of_lt q.isLt)
  have hq : (q.val : ℝ) + 1 ≤ N := by exact_mod_cast (show q.val+1 ≤ N from q.isLt)
  let D (m : ℕ) := (w-v)/((m:ℝ)+1)
  have hz : Tendsto D atTop (𝓝 0) := by
    simpa [D, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (w-v)).comp (tendsto_add_atTop_nat 1)
  have hz' : Tendsto (fun m => 4*(N:ℝ)*D m) atTop (𝓝 0) := by
    simpa using hz.const_mul (4*(N:ℝ))
  filter_upwards [hz'.eventually (gt_mem_nhds (sub_pos.mpr hxy))] with m hm
  change 4*(N:ℝ)*D m < y-x at hm
  have hd : 0 < D m := div_pos (by linarith) (by positivity)
  let b := ⌊(x-v)/(2*N*D m)⌋₊
  have hpos : 0 < 2*(N:ℝ)*D m := by positivity
  have hb : (b:ℝ)*(2*N*D m) ≤ x-v :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hv.le) hpos.le))
  have hb' : x-v < (b+1:ℝ)*(2*N*D m) :=
    (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  let j := 2*((b+1)*N+q.val)+1
  have hj : x < v + (j:ℝ)*D m := by
    dsimp only [j]
    push_cast
    linarith only [hb', hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) q.val) hd.le]
  have hj' : v + ((j+1:ℕ):ℝ)*D m < y := by
    dsimp only [j]
    push_cast
    linarith only [hb,hm,mul_le_mul_of_nonneg_right hq hd.le]
  have hmax : v + ((m+1:ℕ):ℝ)*D m = w := by
    unfold D
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  have hlt : j + 1 < m+1 := by
    have h : ((j+1:ℕ):ℝ) < ((m+1:ℕ):ℝ) := lt_of_mul_lt_mul_right (by linarith) hd.le
    exact_mod_cast h
  refine ⟨⟨j,by omega⟩,by dsimp only [j]; omega,by dsimp; omega,?_,hj,hj'⟩
  change j / 2 % N = q.val
  rw [show j / 2 = (b+1)*N+q.val from by dsimp only [j]; omega, Nat.add_mod]
  simp [Nat.mod_eq_of_lt q.isLt]

structure Table (d : Sheets n S X) where
  hn : 3 ≤ n
  count : Fin (n+1) → ℕ
  pos : ∀ a, 0 < count a
  entry : ∀ a, Fin (count a) ≃ Slot d a

theorem table_exists (d : Sheets n S X) [Finite S] [Nonempty S] (hn : 3 ≤ n) :
    Nonempty (Table d) := by
  classical
  have hf : ∀ a, Finite (Slot d a) := fun _ => by unfold Slot; infer_instance
  letI ft : ∀ a, Fintype (Slot d a) := fun _ => Fintype.ofFinite _
  refine ⟨hn, fun a => Fintype.card (Slot d a), fun a => ?_, fun a => (Fintype.equivFin _).symm⟩
  obtain ⟨r,_⟩ := active_exists d (le_refl _) (mem_pt hn a) 1
  exact Fintype.card_pos_iff.mpr ⟨r⟩

namespace Table
variable (D : Table d)

def entryAt (a : Fin (n+1)) (j : ℕ) := D.entry a ⟨j/2 % D.count a, Nat.mod_lt _ (D.pos a)⟩

def gates (τ : ℝ) (m : ℕ) : Gates d m (mesh n τ m) where
  hn := D.hn
  slot a j :=
    if j.val % 2 = 0 ∨ j.val = m then none
    else if (a.val : ℝ) < mesh n τ m a j.val then some (true,D.entryAt a j)
    else if mesh n τ m a (j.val+1) < (a.val : ℝ) then some (false,D.entryAt a j)
    else none
  sep _ _ h := if_pos h
  w a j r h := by split_ifs at h <;> first | assumption | simp at h
  e a j r h := by split_ifs at h <;> first | assumption | simp at h

theorem mesh_slot {x y : ℝ} (hx : xm n τ a < x) (hxy : x < y) (hy : y < xp n τ a)
    {side : Bool} (hb : (side = true ∧ (a.val:ℝ) < x) ∨ (side = false ∧ y < (a.val:ℝ)))
    (r : Slot d a) (ht : 0 < τ) (hs : (2 * (n : ℝ) + 2) * τ < 1) :
    ∀ᶠ m : ℕ in atTop, ∃ j : Fin (m+1), (D.gates τ m).slot a j = some (side,r) ∧
      x < mesh n τ m a j ∧ mesh n τ m a (j.val+1) < y := by
  filter_upwards [mesh_residue hx hxy hy ((D.entry a).symm r)] with m hm
  obtain ⟨j,hj,hj',he,h1,h2⟩ := hm
  have he' : D.entryAt a j = r := (congrArg (D.entry a) (Fin.ext he)).trans ((D.entry a).apply_symm_apply r)
  refine ⟨j,?_,h1,h2⟩
  have h3 : mesh n τ m a j < mesh n τ m a (j.val+1) :=
    (mesh_knots D.hn ht hs m).step _ _ (by omega)
  rcases hb with ⟨rfl,hb⟩|⟨rfl,hb⟩
  · simp [gates,hj,hj',hb.trans h1,he']
  · simp [gates,hj,hj',(h3.trans (h2.trans hb)).not_gt,h2.trans hb,he']

end Table
end
end Helper6.Twin

namespace Helper6.Twin
open OMA.S_mo_8724.TopH Bent Filter Topology
noncomputable section
variable {n : ℕ} {c e : CutWall n} {τ r η : ℝ} {p q : ℝ × ℝ}

abbrev Comparable (c e : CutWall n) := c.1 ⊆ e.1 ∨ e.1 ⊆ c.1
abbrev Related (c e : CutWall n) := c ≠ e ∧ Comparable c e

theorem nested_cuts (h : Comparable c e) {d f : Chord n} (hd : IsCut c d) (hf : IsCut e f) :
    Uncrossed d f := by
  rcases h with h|h
  · exact cuts_uncrossed (hd.mono h) hf
  · exact cuts_uncrossed hd (hf.mono h)

structure Scale (n : ℕ) (τ r : ℝ) : Prop extends CutScale n τ r where
  hn : 3 ≤ n

structure Fine (n : ℕ) (τ r η : ℝ) : Prop where
  base : Scale n τ r
  ht : 0 < η
  small : ∀ c : CutWall n, η < band r c
  lt : ∀ c : CutWall n, band r c + η < r
  sep : ∀ c e : CutWall n, c.1 ⊂ e.1 → band r e + η < band r c - η

theorem fine_small (h : Scale n τ r) : ∀ᶠ η in 𝓝[>] (0 : ℝ), Fine n τ r η := by
  have h₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c : CutWall n, η < band r c :=
    eventually_all.mpr fun c => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (band_pos h.pos c))
  have h₂ : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c : CutWall n, band r c + η < r := by
    refine eventually_all.mpr fun c => ?_
    have hc : 0 < (c.1.card : ℝ) := by exact_mod_cast c.2.ne.card_pos
    have hlt : band r c < r := div_lt_self h.pos (by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hlt))] with η hη
    change η < r - band r c at hη
    linarith
  have h₃ : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c e : CutWall n, c.1 ⊂ e.1 → band r e + η < band r c - η := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun e => ?_
    by_cases hc : c.1 ⊂ e.1
    · have hlt := half_pos (sub_pos.mpr (band_strict h.pos hc))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with η hη _
      change η < (band r c - band r e)/2 at hη
      linarith
    · exact Eventually.of_forall fun _ he => (hc he).elim
  filter_upwards [self_mem_nhdsWithin, h₁, h₂, h₃] with η hη h₁ h₂ h₃
  exact ⟨h,hη,h₁,h₂,h₃⟩

abbrev Route (c : CutWall n) := {d : Chord n // IsCut c d} × Bool

namespace Route
variable (A : Route c)
abbrev d : Chord n := A.1.1
abbrev a := A.d.1
abbrev b := A.d.2
theorem cut : IsCut c A.d := A.1.2
theorem lt : A.a < A.b := A.cut.lt
def level (r : ℝ) := if A.2 then band r c else -band r c
def gap (r : ℝ) (p : ℝ × ℝ) := parSign p A.d - A.level r
def Near (r η : ℝ) (p : ℝ × ℝ) := |A.gap r p| < η
def x₀ (τ r : ℝ) := A.a.val + inset τ (A.level r) A.d
def y₀ (τ r : ℝ) := A.b.val - inset τ (A.level r) A.d
def X₀ (τ r : ℝ) := chordPoint A.d (A.level r) (A.x₀ τ r)
def Y₀ (τ r : ℝ) := chordPoint A.d (A.level r) (A.y₀ τ r)

theorem cont (r : ℝ) : Continuous (A.gap r) := (par_cont continuous_id _).sub continuous_const

theorem abs_level (hr : 0 < r) : |A.level r| = band r c := by
  unfold level
  split <;> simp [abs_of_pos (band_pos hr c)]

theorem bound (h : Scale n τ r) : |A.level r| ≤ r := by
  rw [A.abs_level h.pos]
  exact band_le h.pos c

theorem gap_X₀ (τ r : ℝ) : A.gap r (A.X₀ τ r) = 0 := by simp [gap,X₀,par_chordPoint]
theorem gap_Y₀ (τ r : ℝ) : A.gap r (A.Y₀ τ r) = 0 := by simp [gap,Y₀,par_chordPoint]
theorem xy₀ (h : Scale n τ r) : A.x₀ τ r < A.y₀ τ r :=
  (inset_bounds h.toCutScale A.lt (A.bound h)).2

theorem panel_X₀ (h : Scale n τ r) : InPanel n τ (A.X₀ τ r) :=
  (panel_segment h.toCutScale A.lt (A.bound h) (Or.inr ⟨A.cut.1,A.cut.outer⟩) _).mpr
    ⟨le_rfl,(A.xy₀ h).le⟩

theorem panel_Y₀ (h : Scale n τ r) : InPanel n τ (A.Y₀ τ r) :=
  (panel_segment h.toCutScale A.lt (A.bound h) (Or.inr ⟨A.cut.1,A.cut.outer⟩) _).mpr
    ⟨(A.xy₀ h).le,le_rfl⟩

theorem ins (h : Scale n τ r) : τ / n < inset τ (A.level r) A.d ∧
    inset τ (A.level r) A.d < τ := by
  have h1 := A.cut.1
  have h2 := A.cut.outer
  have h3 : (A.a.val:ℝ)+2 ≤ A.b.val := by exact_mod_cast (show A.a.val+2 ≤ A.b.val by
    unfold a b; omega)
  have h4 : (A.b.val:ℝ)+1 ≤ n + (A.a.val:ℝ) := by exact_mod_cast
    (show A.b.val+1 ≤ n + A.a.val by unfold a b; omega)
  have hlen : (0:ℝ) < A.b.val - (A.a.val:ℝ) := by linarith
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h.hn)
  have ht := h.pos.trans h.lt
  obtain ⟨h5,h6⟩ := abs_le.mp (A.bound h)
  change τ / n < (τ-A.level r) / (A.b.val-(A.a.val:ℝ)) ∧
    (τ-A.level r) / (A.b.val-(A.a.val:ℝ)) < τ
  rw [div_lt_div_iff₀ hn hlen, div_lt_iff₀ hlen]
  constructor
  · linarith only [h.wide,h.pos,mul_pos hn h.pos,
      mul_le_mul_of_nonneg_left h4 ht.le, mul_le_mul_of_nonneg_right h6 hn.le]
  · linarith only [h.lt,h5,mul_le_mul_of_nonneg_left h3 ht.le]

theorem start (h : Scale n τ r) : xm n τ A.a < A.x₀ τ r ∧
    (A.a.val:ℝ) < A.x₀ τ r ∧ A.x₀ τ r < xp n τ A.a := by
  have h1 : A.a.val < A.b.val := A.lt
  have h2 : A.a.val ≠ n := by omega
  obtain ⟨h3,h4⟩ := A.ins h
  have h5 := (inset_bounds h.toCutScale A.lt (A.bound h)).1
  change 0 < inset τ (A.level r) A.d at h5
  simp only [xm,xp,x₀,if_neg h2]
  split <;> constructor <;> first | linarith [h.pos] | constructor <;> linarith

theorem finish (h : Scale n τ r) : xm n τ A.b < A.y₀ τ r ∧
    A.y₀ τ r < (A.b.val:ℝ) ∧ A.y₀ τ r < xp n τ A.b := by
  have h1 : A.a.val < A.b.val := A.lt
  have h2 : A.b.val ≠ 0 := by omega
  obtain ⟨h3,h4⟩ := A.ins h
  have h5 := (inset_bounds h.toCutScale A.lt (A.bound h)).1
  simp only [xm,xp,y₀,if_neg h2]
  split
  · rename_i h6
    rw [h6]
    exact ⟨by linarith, by linarith,by linarith⟩
  · exact ⟨by linarith, by linarith,by linarith⟩

end Route
end
end Helper6.Twin

namespace Helper6.Twin
open OMA.S_mo_8724.TopH Bent Filter Topology
noncomputable section
variable {n : ℕ} {c e : CutWall n} {τ r η : ℝ} {p q : ℝ × ℝ}

theorem hits_ex (r : ℝ) (c : CutWall n) (p : ℝ × ℝ) :
    ∃ L, Hits r c (parSign p) L := by
  by_cases h : ∀ d, IsCut c d → band r c ≤ |parSign p d|
  · exact ⟨_, Or.inl ⟨h,rfl⟩⟩
  push Not at h
  obtain ⟨d,hd,h⟩ := h
  exact ⟨_,Or.inr ⟨d,hd,h.le,rfl⟩⟩

theorem away_unique (h : Scale n τ r) (hp : InPanel n τ p)
    (ha : ∀ A : Route c, A.gap r p ≠ 0) {L M : Finset (Fin (n+1))}
    (hl : Hits r c (parSign p) L) (hm : Hits r c (parSign p) M) : L = M := by
  have hh : ∀ d, IsCut c d → |parSign p d| ≠ band r c := by
    intro d hd he
    rcases le_total 0 (parSign p d) with h1|h1
    · rw [abs_of_nonneg h1] at he
      apply ha (⟨d,hd⟩,true)
      exact sub_eq_zero.mpr he
    · rw [abs_of_nonpos h1, neg_eq_iff_eq_neg] at he
      apply ha (⟨d,hd⟩,false)
      exact sub_eq_zero.mpr he
  rcases hl with ⟨hl,rfl⟩|⟨d,hd,hd',rfl⟩ <;> rcases hm with ⟨hm,rfl⟩|⟨f,hf,hf',rfl⟩
  · rfl
  · exact (hh f hf (hf'.antisymm (hl f hf))).elim
  · exact (hh d hd (hd'.antisymm (hm d hd))).elim
  · rw [(hp.position h.toCutScale).separate hd.lt hf.lt (cuts_uncrossed hd hf)
      (hd'.trans (band_le h.pos _)) (hf'.trans (band_le h.pos _))]

namespace Route
variable {A : Route c} {B : Route e}

theorem center_near (A : Route c) (h : Fine n τ r η) : A.Near r η (A.X₀ τ r) := by
  rw [Near, gap_X₀, abs_zero]; exact h.ht

theorem close (h : Fine n τ r η) (ha : A.Near r η p) :
    band r c - η < |parSign p A.d| ∧ |parSign p A.d| < band r c + η := by
  have h1 := lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub (parSign p A.d) (A.level r)) ha
  rw [A.abs_level h.base.pos, abs_lt] at h1
  constructor <;> linarith

theorem thin (h : Fine n τ r η) (ha : A.Near r η p) : |parSign p A.d| ≤ r :=
  ((close h ha).2.trans (h.lt c)).le

theorem side (h : Fine n τ r η) (ha : A.Near r η p) :
    if A.2 then 0 < parSign p A.d else parSign p A.d < 0 := by
  unfold Near gap level at ha
  split <;> rename_i h1 <;> simp [h1] at ha <;> linarith [(abs_lt.mp ha).1,(abs_lt.mp ha).2,h.small c]

theorem disj (h : Fine n τ r η) (hp : InPanel n τ p) (hc : Related c e)
    (ha : A.Near r η p) (hb : B.Near r η p) : False := by
  have h1 := (hp.position h.base.toCutScale).separate A.lt B.lt (nested_cuts hc.2 A.cut B.cut)
    (thin h ha) (thin h hb)
  have h2 := close h ha
  rw [h1] at h2
  have h3 := close h hb
  rcases hc.2 with h4|h4
  · exact ((h.sep c e ⟨h4, fun h5 => hc.1 (Subtype.ext (Finset.Subset.antisymm h4 h5))⟩).trans
      h2.1).not_ge h3.2.le
  · exact ((h.sep e c ⟨h4, fun h5 => hc.1 (Subtype.ext (Finset.Subset.antisymm h5 h4))⟩).trans
      h3.1).not_ge h2.2.le

theorem uniq (h : Fine n τ r η) (hp : InPanel n τ p) {B : Route c}
    (ha : A.Near r η p) (hb : B.Near r η p) : A = B := by
  have h1 := (hp.position h.base.toCutScale).separate A.lt B.lt (cuts_uncrossed A.cut B.cut)
    (thin h ha) (thin h hb)
  have h2 := side h ha
  have h3 := side h hb
  rw [h1] at h2
  refine Prod.ext (Subtype.ext h1) ?_
  cases e1 : A.2 <;> cases e2 : B.2 <;> simp only [e1,e2,Bool.false_eq_true,if_false,if_true] at * <;>
    first | rfl | linarith

theorem sign_other (h : Scale n τ r) (hp : InPanel n τ p) (ha : |parSign p A.d| ≤ r)
    {f : Chord n} (hf : f.1 < f.2) (hu : Uncrossed A.d f) (hn : A.d ≠ f) :
    if f.1 ≤ A.d.1 ∧ A.d.2 ≤ f.2 then parSign p f < -r else r < parSign p f := by
  have H := hp.position h.toCutScale
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  split
  · rename_i h3
    exact H.nested A.lt h3.1 h3.2 hn h2
  · rename_i h3
    by_contra! h4
    rcases hu with h5|h5|⟨h5,h6⟩|h5
    · exact H.apart A.lt hf h5 h2 h4
    · exact H.apart hf A.lt h5 h4 h2
    · exact (H.nested hf h5 h6 hn.symm h4).not_ge h1
    · exact h3 h5

theorem region (h : Fine n τ r η) (hp : InPanel n τ p) (hq : InPanel n τ q)
    (ha : A.Near r η p) (hb : A.Near r η q) (hc : Comparable c e) :
    regionLabel e (parSign p) = regionLabel e (parSign q) := by
  have hh : ∀ f, IsCut e f → (0 < parSign p f ∧ 0 < parSign q f) ∨
      (parSign p f < 0 ∧ parSign q f < 0) := by
    intro f hf
    by_cases hn : A.d = f
    · subst f
      have h1 := side h ha
      have h2 := side h hb
      split at h1 <;> rename_i he <;> simp [he] at h2
      · exact .inl ⟨h1,h2⟩
      · exact .inr ⟨h1,h2⟩
    have hu := nested_cuts hc A.cut hf
    have h1 := sign_other h.base hp (thin h ha) hf.lt hu hn
    have h2 := sign_other h.base hq (thin h hb) hf.lt hu hn
    have hr := h.base.pos
    split at h1 <;> rename_i he <;> simp [he] at h2
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  ext i
  rw [mem_regionLabel,mem_regionLabel]
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  rcases hh f hf with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [keeps,h1,h2,h1.not_gt,h2.not_gt]

end Route
end
end Helper6.Twin

namespace Helper6.Twin
open OMA.S_mo_8724.TopH Filter Topology
noncomputable section
variable {n : ℕ} {c e : CutWall n} {τ r η : ℝ} {p q : ℝ × ℝ} {L M : Face n}
abbrev Fits (r : ℝ) (c : CutWall n) (p : ℝ × ℝ) (L : Face n) :=
  Hits r c (parSign p) L.val

def label (h : Scale n τ r) (c : CutWall n) (p : ℝ × ℝ) (hp : InPanel n τ p) : Face n :=
  ⟨(hits_ex r c p).choose, ((hits_ex r c p).choose_spec.good (by have := h.hn; omega)
    (hp.position h.toCutScale)).2⟩

theorem fits_label (h : Scale n τ r) (c : CutWall n) (hp : InPanel n τ p) :
    Fits r c p (label h c p hp) := (hits_ex r c p).choose_spec

theorem fits_comp (h : Scale n τ r) (hp : InPanel n τ p) (hc : Comparable c e)
    (hl : Fits r c p L) (hm : Fits r e p M) : L ≤ M ∨ M ≤ L := by
  rcases hc with h1|h1
  · exact hl.compare hm (hp.position h.toCutScale) h1
  · exact (hm.compare hl (hp.position h.toCutScale) h1).symm

theorem fits_local (h : Scale n τ r) (hp : InPanel n τ p)
    (ha : ∀ A : Route c, A.gap r p ≠ 0) (hl : Fits r c p L) :
    ∀ᶠ q in 𝓝 p, ∀ M, Fits r c q M → M = L := by
  refine eventually_all.mpr fun M => ?_
  by_cases hm : Fits r c p M
  · exact Eventually.of_forall fun _ _ => Subtype.ext (away_unique h hp ha hm hl)
  filter_upwards [(closed_hits h.pos continuous_id c M.val).isOpen_compl.mem_nhds
    (x := p) hm] with q hq hh
  exact (hq hh).elim

namespace Route

theorem middle {A : Route c} (h : Scale n τ r) (hp : InPanel n τ p) (ha : A.gap r p = 0) :
    Hits r c (parSign p) (ends A.d) ∧ Hits r c (parSign p) (regionLabel c (parSign p)) := by
  have he : |parSign p A.d| = band r c := by rw [sub_eq_zero.mp ha,A.abs_level h.pos]
  refine ⟨Or.inr ⟨_,A.cut,he.le,rfl⟩,Or.inl ⟨fun f hf => ?_,rfl⟩⟩
  by_contra! h1
  have h2 := (hp.position h.toCutScale).separate A.lt hf.lt (cuts_uncrossed A.cut hf)
    (he.le.trans (band_le h.pos _)) (h1.le.trans (band_le h.pos _))
  rw [← h2,he] at h1
  exact lt_irrefl _ h1

variable (A : Route c)

def T (h : Scale n τ r) : Face n :=
  ⟨ends A.d, (ends_good (by have := h.hn; omega) A.d).2⟩
def K (h : Scale n τ r) : Face n :=
  ⟨regionLabel c (parSign (A.X₀ τ r)),
    ((middle h (A.panel_X₀ h) (A.gap_X₀ τ r)).2.good (by have := h.hn; omega)
      ((A.panel_X₀ h).position h.toCutScale)).2⟩
def turn (h : Scale n τ r) (b : Bool) : Face n := if b = A.2 then A.K h else A.T h

theorem first (h : Scale n τ r) : A.a ∈ (A.T h).val := by
  change A.d.1 ∈ ends A.d
  simp [ends]

theorem last (h : Scale n τ r) : A.b ∈ (A.T h).val := by
  change A.d.2 ∈ ends A.d
  simp [ends]

theorem tk (h : Scale n τ r) : A.T h ≤ A.K h :=
  regionLabel_ends ((A.panel_X₀ h).position h.toCutScale) A.lt
    (fun _ hf => cuts_uncrossed A.cut hf) (by rw [X₀,par_chordPoint]; exact A.bound h)

theorem le_turn (h : Scale n τ r) (b : Bool) : A.T h ≤ A.turn h b := by
  unfold turn; split; exact A.tk h; exact le_rfl

theorem turn_le (h : Scale n τ r) (b : Bool) : A.turn h b ≤ A.K h := by
  unfold turn; split; exact le_rfl; exact A.tk h

theorem turn_cases (h : Scale n τ r) (b : Bool) :
    A.turn h b = A.T h ∨ A.turn h b = A.K h := by unfold turn; split <;> simp

theorem turn_comp (h : Scale n τ r) (b u : Bool) : A.turn h b ≤ A.turn h u ∨
    A.turn h u ≤ A.turn h b := by
  rcases A.turn_cases h b with he|he
  · exact Or.inl (he.symm ▸ A.le_turn h u)
  · exact Or.inr (he.symm ▸ A.turn_le h u)

theorem turn_diff (h : Scale n τ r) (ht : A.T h ≠ A.K h) : A.turn h false ≠ A.turn h true := by
  unfold turn
  cases A.2 <;> simp [ht,ht.symm]

variable {A}

theorem fits_T (h : Fine n τ r η) (ha : A.Near r η p) (hp : InPanel n τ p)
    (hc : Comparable c e) (hl : Fits r e p L) : A.T h.base ≤ L :=
  hl.ends_subset (hp.position h.base.toCutScale) A.lt
    (fun _ hf => nested_cuts hc A.cut hf) (thin h ha)

theorem near_K (h : Fine n τ r η) (ha : A.Near r η p) (hp : InPanel n τ p) :
    regionLabel c (parSign p) = (A.K h.base).val :=
  region h hp (A.panel_X₀ h.base) ha (A.center_near h) (.inl (Finset.Subset.refl _))

theorem turn_fits (h : Fine n τ r η) (ha : A.Near r η p) (hp : InPanel n τ p)
    (b : Bool) (hb : if b then 0 ≤ A.gap r p else A.gap r p ≤ 0) :
    Fits r c p (A.turn h.base b) := by
  have h1 := side h ha
  have h2 : if b = A.2 then band r c ≤ |parSign p A.d| else |parSign p A.d| ≤ band r c := by
    unfold gap level at hb
    cases e : A.2 <;> cases b <;> simp [e] at hb h1 ⊢ <;>
      first | rw [abs_of_pos h1]; linarith | rw [abs_of_neg h1]; linarith
  unfold turn
  split
  · rename_i he
    rw [if_pos he] at h2
    refine Or.inl ⟨fun f hf => ?_, (near_K h ha hp).symm⟩
    by_contra! h3
    have h4 := (hp.position h.base.toCutScale).separate A.lt hf.lt (cuts_uncrossed A.cut hf)
      (thin h ha) (h3.le.trans (band_le h.base.pos _))
    rw [← h4] at h3
    exact h3.not_ge h2
  · rename_i he
    rw [if_neg he] at h2
    exact Or.inr ⟨_,A.cut,h2,rfl⟩

theorem near_cases (h : Fine n τ r η) (ha : A.Near r η p) (hp : InPanel n τ p)
    (hl : Fits r c p L) : L = A.T h.base ∨ L = A.K h.base := by
  rcases hl with ⟨_,hl⟩|⟨f,hf,hf',hl⟩
  · exact Or.inr (Subtype.ext (hl.trans (near_K h ha hp)))
  · have h1 := (hp.position h.base.toCutScale).separate A.lt hf.lt (cuts_uncrossed A.cut hf)
      (thin h ha) (hf'.trans (band_le h.base.pos _))
    rw [← h1] at hl
    exact Or.inl (Subtype.ext hl)

theorem band_same (h : Fine n τ r η) (hp : InPanel n τ p) (hq : InPanel n τ q)
    (ha : A.Near r η p) (hb : A.Near r η q) (hc : Related c e) {f : Chord n}
    (hf : IsCut e f) (h1 : |parSign p f| ≤ band r e) : |parSign q f| < band r e := by
  have h2 := (hp.position h.base.toCutScale).separate A.lt hf.lt (nested_cuts hc.2 A.cut hf)
    (thin h ha) (h1.trans (band_le h.base.pos _))
  subst f
  rcases hc.2 with h3|h3
  · have h4 := h.sep c e ⟨h3,fun h5 => hc.1 (Subtype.ext (Finset.Subset.antisymm h3 h5))⟩
    linarith [(close h ha).1,h.ht]
  · have h4 := h.sep e c ⟨h3,fun h5 => hc.1 (Subtype.ext (Finset.Subset.antisymm h5 h3))⟩
    linarith [(close h hb).2,h.ht]

theorem transfer (h : Fine n τ r η) (hp : InPanel n τ p) (hq : InPanel n τ q)
    (ha : A.Near r η p) (hb : A.Near r η q) (hc : Related c e)
    (hl : Fits r e p L) : Fits r e q L := by
  rcases hl with ⟨h1,h2⟩|⟨f,hf,h1,h2⟩
  · refine Or.inl ⟨fun f hf => ?_, h2.trans (region h hp hq ha hb hc.2)⟩
    by_contra! h3
    exact (band_same h hq hp hb ha hc hf h3.le).not_ge (h1 f hf)
  · exact Or.inr ⟨f,hf,(band_same h hp hq ha hb hc hf h1).le,h2⟩

def other (A : Route c) (h : Scale n τ r) (e : CutWall n) : Face n :=
  label h e _ (A.panel_X₀ h)

theorem neighbor (h : Fine n τ r η) (hp : InPanel n τ p)
    (ha : A.Near r η p) (hc : Related c e) (hl : Fits r e p L) : L = A.other h.base e := by
  refine Subtype.ext (away_unique h.base (A.panel_X₀ h.base) (fun B hB => ?_)
    (transfer h hp (A.panel_X₀ h.base) ha (A.center_near h) hc hl)
    (fits_label h.base _ _))
  exact disj h (A.panel_X₀ h.base) hc (A.center_near h)
    (show B.Near r η _ by rw [Near,hB,abs_zero]; exact h.ht)

theorem other_comp (A : Route c) (h : Fine n τ r η) (hc : Related c e) :
    A.T h.base ≤ A.other h.base e ∧
      (A.other h.base e ≤ A.K h.base ∨ A.K h.base ≤ A.other h.base e) :=
  ⟨fits_T h (A.center_near h) (A.panel_X₀ h.base) hc.2 (fits_label h.base _ _),
    (fits_comp h.base (A.panel_X₀ h.base) hc.2
      (L := A.K h.base) (M := A.other h.base e)
      (middle h.base (A.panel_X₀ h.base) (A.gap_X₀ τ r)).2 (fits_label h.base _ _)).symm⟩

end Route
end
end Helper6.Twin

namespace Helper6.Twin
open Helper6.Polygon Helper6.Bent Filter Topology
noncomputable section

def area (X Y x : Plane) : ℝ :=
  (Y.1-X.1)*(x.2-X.2) - (Y.2-X.2)*(x.1-X.1)

theorem across_area (X Y x : Plane) (δ : ℝ) :
    across X Y δ x = 17/2 + area X Y x / δ := by
  unfold across area
  simp only [div_eq_mul_inv]
  ring

theorem across_side (X Y x : Plane) {δ : ℝ} (hδ : 0 < δ) :
    17/2 < across X Y δ x ↔ 0 < area X Y x := by
  rw [across_area,lt_add_iff_pos_right,lt_div_iff₀ hδ,zero_mul]

variable {n : ℕ} {c : CutWall n} {τ r η : ℝ} {p : Plane}
namespace Route

theorem area_eq (A : Route c) (τ r : ℝ) (p : Plane) :
    area (A.X₀ τ r) (A.Y₀ τ r) p = (A.y₀ τ r - A.x₀ τ r) * A.gap r p := by
  simp only [area,gap,parSign,X₀,Y₀,chordPoint]
  ring

theorem approx (A : Route c) (h : Scale n τ r) (ht : 0 < η)
    (hK : IsCompact {p | InPanel n τ p}) :
    ∃ θ > 0, ∀ X Y x p : Plane, ∀ δ : ℝ, dist X (A.X₀ τ r) < θ →
      dist Y (A.Y₀ τ r) < θ → dist x p < θ → 0 < δ → δ < θ → InPanel n τ p →
      (η ≤ A.gap r p → 10 < across X Y δ x) ∧ (A.gap r p ≤ -η → across X Y δ x < 7) := by
  let V := Plane × Plane × Plane × ℝ
  let z : V := (A.X₀ τ r, A.Y₀ τ r, 0, 0)
  let f : V × Plane → ℝ := fun u => area u.1.1 u.1.2.1 (u.1.2.2.1 + u.2)
  let g : V × Plane → ℝ := fun u => 2 * u.1.2.2.2
  have hf : Continuous f := by unfold f V area; fun_prop
  have hg : Continuous g := by unfold g V; fun_prop
  have hg' : Continuous (fun u : V × Plane => A.gap r u.2) := (A.cont r).comp continuous_snd
  let P : V → Plane → Prop := fun u p =>
    (A.gap r p < η ∨ g (u,p) < f (u,p)) ∧ (-η < A.gap r p ∨ f (u,p) < -g (u,p))
  have H : ∀ᶠ u in 𝓝 z, ∀ p ∈ {p | InPanel n τ p}, P u p := by
    apply hK.eventually_forall_of_forall_eventually
    intro p _
    have h1 : f (z,p) = (A.y₀ τ r - A.x₀ τ r) * A.gap r p := by
      simp only [z,f,zero_add,A.area_eq]
    have h2 : g (z,p) = 0 := by simp [g,z]
    have h3 := sub_pos.mpr (A.xy₀ h)
    refine Eventually.and ?_ ?_
    · by_cases hp : A.gap r p < η
      · exact ((hg'.continuousAt (x := (z,p))).eventually (gt_mem_nhds hp)).mono fun _ hu => .inl hu
      have h4 : g (z,p) < f (z,p) := by rw [h1,h2]; exact mul_pos h3 (ht.trans_le (not_lt.mp hp))
      exact (isOpen_lt hg hf |>.eventually_mem h4).mono fun _ hu => .inr hu
    · by_cases hp : -η < A.gap r p
      · exact ((hg'.continuousAt (x := (z,p))).eventually (lt_mem_nhds hp)).mono fun _ hu => .inl hu
      have h4 : f (z,p) < -g (z,p) := by
        rw [h1,h2,neg_zero]; exact mul_neg_of_pos_of_neg h3 (by linarith)
      exact (isOpen_lt hf hg.neg |>.eventually_mem h4).mono fun _ hu => .inr hu
  obtain ⟨θ,hθ,hball⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨θ,hθ,fun X Y x p δ hX hY hx hδ hd hp => ?_⟩
  have h1 : dist (X,Y,x-p,δ) z < θ := by
    dsimp only [z]
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨hX,?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨hY,?_⟩
    rw [Prod.dist_eq,max_lt_iff,dist_zero_right,← dist_eq_norm,Real.dist_eq,sub_zero,abs_of_pos hδ]
    exact ⟨hx,hd⟩
  have h2 := hball h1 p hp
  simp only [P,f,g,sub_add_cancel] at h2
  rw [across_area]
  constructor
  · intro h3
    have h4 := (lt_div_iff₀ hδ).mpr (h2.1.resolve_left h3.not_gt)
    linarith
  · intro h3
    have h4 : area X Y x / δ < -2 := (div_lt_iff₀ hδ).mpr (by
      linarith only [h2.2.resolve_left h3.not_gt])
    linarith

end Route
end
end Helper6.Twin

namespace Helper6.Twin
open OMA.S_mo_8724.TopH Big Helper6.Polygon Helper6.Bent Helper6.Chart Filter Topology
noncomputable section

variable {n m : ℕ} {S X : Type} [TopologicalSpace X] {d : Sheets n S X}
  {τ r η ε : ℝ} {a b : Fin (n+1)} {c e : CutWall n}

structure Board (d : Sheets n S X) (m : ℕ) (τ r η : ℝ) where
  fine : Fine n τ r η
  ε : ℝ
  pos : 0 < ε
  lt : ε < 1
  k : Fin (n+1) → ℕ → ℝ
  hk : Knots n m τ k
  gate : Gates d m k

namespace Board
variable (D : Board d m τ r η)
abbrev h : Scale n τ r := D.fine.base
abbrev l := edge n m τ D.ε D.k
abbrev t := D.gate.step
abbrev reg : Regular D.l := D.hk.regular D.pos D.lt
abbrev laws : Laws D.l D.t := D.hk.laws D.pos D.lt D.t D.gate.inv D.gate.next
abbrev bend := D.hk.bend D.pos D.lt
def back (x : Plane) := pull n m τ D.ε D.k x
theorem back_cont : Continuous D.back := pull_continuous
theorem panel {x : Plane} (hx : x ∈ region D.l) : InPanel n τ (D.back x) :=
  (D.bend.symm ⟨x,hx⟩).2

theorem back_bend (p : {p : Plane // InPanel n τ p}) : D.back (D.bend p).1 = p.1 :=
  congrArg Subtype.val (D.bend.symm_apply_apply p)
theorem bend_back {x : Plane} (hx : x ∈ region D.l) : (D.bend ⟨D.back x,D.panel hx⟩).1 = x :=
  congrArg Subtype.val (D.bend.apply_symm_apply ⟨x,hx⟩)
theorem back_dist {x : Plane} (hx : x ∈ region D.l) : dist x (D.back x) ≤ D.ε := by
  have h := D.hk.bend_dist D.pos D.lt ⟨D.back x,D.panel hx⟩
  rw [D.bend_back hx] at h
  exact h
theorem back_fst (x : Plane) : (D.back x).1 = x.1 := rfl

def mid (a : Fin (n+1)) (j : Fin (m+1)) := (D.k a j + D.k a (j.val+1))/2
def point (a : Fin (n+1)) (j : Fin (m+1)) : Plane :=
  (D.mid a j, line n m τ D.ε D.k (.inr (a,j)) (D.mid a j))
abbrev runEdge (a : Fin (n+1)) (j : Fin (m+1)) : Bent.Edge n m := .inr (.inr (a,j))

theorem mid_left (a : Fin (n+1)) (j : Fin (m+1)) : D.k a j < D.mid a j := by
  unfold mid
  linarith only [D.hk.step a j (by omega)]
theorem mid_right (a : Fin (n+1)) (j : Fin (m+1)) : D.mid a j < D.k a (j.val+1) := by
  unfold mid
  linarith only [D.hk.step a j (by omega)]
theorem point_on (a : Fin (n+1)) (j : Fin (m+1)) :
    D.l (runEdge a j) (D.point a j) = 0 ∧
    ∀ b, b ≠ runEdge a j → 0 < D.l b (D.point a j) :=
  D.hk.inner_low D.pos D.lt (.inr (a,j)) (D.mid_left a j) (D.mid_right a j)
theorem point_mem (a : Fin (n+1)) (j : Fin (m+1)) : D.point a j ∈ region D.l := by
  intro b
  by_cases hb : b = runEdge a j
  · rw [hb,(D.point_on a j).1]
  exact ((D.point_on a j).2 b hb).le
theorem point_dist (a : Fin (n+1)) (j : Fin (m+1)) :
    dist (D.point a j) (D.mid a j,2 * (a.val:ℝ) * D.mid a j - (a.val:ℝ)^2 + τ) ≤ D.ε := by
  obtain ⟨h1,_,h2,_⟩ := D.hk.gap D.pos.le D.lt (e := .inr (a,j)) (x := D.mid a j)
    ⟨(D.mid_left a j).le,(D.mid_right a j).le⟩
  rw [D.hk.line_zero] at h1 h2
  rw [Prod.dist_eq]
  refine max_le (by simp [point,D.pos.le]) ?_
  rw [Real.dist_eq, abs_sub_comm]
  dsimp only [point]
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  exact h2

structure Track (A : Route c) (j i : Fin (m+1)) where
  α : ℝ → Plane
  β : ℝ → Plane
  P : ℝ → ℝ
  Q : ℝ → ℝ
  δ : ℝ
  pos : 0 < δ
  strip : Strip D.l (runEdge A.a j) (runEdge A.b i) α β P Q
    (across (D.point A.a j) (D.point A.b i) δ)
  far : ∀ x ∈ region D.l,
    (η ≤ A.gap r (D.back x) → 10 < across (D.point A.a j) (D.point A.b i) δ x) ∧
    (A.gap r (D.back x) ≤ -η → across (D.point A.a j) (D.point A.b i) δ x < 7)

structure Layout (A : Route c) where
  west : Slot d A.a → Fin (m+1)
  east : Slot d A.b → Fin (m+1)
  hw : ∀ u, D.gate.slot A.a (west u) = some (true,u)
  he : ∀ v, D.gate.slot A.b (east v) = some (false,v)
  track : ∀ u v, Track D A (west u) (east v)

abbrev All := ∀ (c : CutWall n) (A : Route c), D.Layout A

theorem track_exists {A : Route c} {θ : ℝ} (hθ : 0 < θ) (he : D.ε < θ)
    (hf : ∀ X Y x p : Plane, ∀ δ : ℝ, dist X (A.X₀ τ r) < θ →
      dist Y (A.Y₀ τ r) < θ → dist x p < θ → 0 < δ → δ < θ → InPanel n τ p →
      (η ≤ A.gap r p → 10 < across X Y δ x) ∧ (A.gap r p ≤ -η → across X Y δ x < 7))
    {j i : Fin (m+1)} (hj : dist (D.point A.a j) (A.X₀ τ r) < θ)
    (hi : dist (D.point A.b i) (A.Y₀ τ r) < θ) : Nonempty (Track D A j i) := by
  have hn : (Sum.inr (A.a,j) : Low n m) ≠ .inr (A.b,i) :=
    fun e => A.lt.ne (congrArg Prod.fst (Sum.inr_injective e))
  obtain ⟨δ₀,h₀,H⟩ := D.hk.strip D.pos D.lt hn (D.mid_left A.a j) (D.mid_right A.a j)
    (D.mid_left A.b i) (D.mid_right A.b i) hθ
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min h₀ hθ)
  obtain ⟨α,β,P,Q,hs,_⟩ := H δ hδ (lt_min_iff.mp hδ').1
  exact ⟨α,β,P,Q,δ,hδ,hs,fun x hx => hf _ _ _ _ _ hj hi ((D.back_dist hx).trans_lt he)
    hδ (lt_min_iff.mp hδ').2 (D.panel hx)⟩

end Board

namespace Table

variable (E : Table d)

def board (h : Fine n τ r η) (h0 : 0 < ε) (h1 : ε < 1) (m : ℕ) : Board d m τ r η :=
  ⟨h,ε,h0,h1,mesh n τ m,mesh_knots E.hn (h.base.pos.trans h.base.toCutScale.lt)
    h.base.small m,E.gates τ m⟩

theorem point_event (h : Fine n τ r η) (h0 : 0 < ε) (h1 : ε < 1)
    {θ : ℝ} (he : ε < θ) {p : Plane} (hp : parSign p (a,a) = τ)
    (hx : xm n τ a < p.1) (hy : p.1 < xp n τ a)
    {b : Bool} (hb : (b = true ∧ (a.val:ℝ) < p.1) ∨ (b = false ∧ p.1 < (a.val:ℝ)))
    (u : Slot d a) :
    ∀ᶠ m : ℕ in atTop, ∃ j, (E.gates τ m).slot a j = some (b,u) ∧
      dist ((E.board h h0 h1 m).point a j) p < θ := by
  let f : ℝ → Plane := fun x => (x,2 * (a.val:ℝ) * x - (a.val:ℝ)^2 + τ)
  have hc : Continuous f := by unfold f; fun_prop
  have hfp : f p.1 = p := by
    refine Prod.ext rfl ?_
    change 2 * (a.val:ℝ) * p.1 - (a.val:ℝ)^2 + τ = p.2
    unfold parSign at hp
    dsimp only at hp
    linarith
  have hh : ∀ᶠ x in 𝓝 p.1, dist (f x) p < θ-ε :=
    (hc.dist continuous_const).continuousAt.eventually (gt_mem_nhds (by
      dsimp only; rw [hfp,dist_self]; exact sub_pos.mpr he))
  have hi : ∀ᶠ x in 𝓝 p.1, xm n τ a < x ∧ x < xp n τ a ∧
      ((b = true ∧ (a.val:ℝ) < x) ∨ (b = false ∧ x < (a.val:ℝ))) := by
    refine (lt_mem_nhds hx).and ((gt_mem_nhds hy).and ?_)
    rcases hb with ⟨h2,h3⟩|⟨h2,h3⟩
    · exact (lt_mem_nhds h3).mono fun _ h4 => .inl ⟨h2,h4⟩
    · exact (gt_mem_nhds h3).mono fun _ h4 => .inr ⟨h2,h4⟩
  obtain ⟨x,y,⟨hx',hy'⟩,hxy⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hh.and hi)
  obtain ⟨z,hxz,hzp⟩ := exists_between hx'
  obtain ⟨w,hpw,hwy⟩ := exists_between hy'
  have hz := hxy (show z ∈ Set.Ioo x y from ⟨hxz,hzp.trans hy'⟩)
  have hw := hxy (show w ∈ Set.Ioo x y from ⟨hx'.trans hpw,hwy⟩)
  have hbw : (b = true ∧ (a.val:ℝ) < z) ∨ (b = false ∧ w < (a.val:ℝ)) := by
    rcases hz.2.2.2 with h2|⟨h2,_⟩
    · exact .inl h2
    exact .inr (hw.2.2.2.resolve_left (by simp [h2]))
  filter_upwards [E.mesh_slot hz.2.1 (hzp.trans hpw) hw.2.2.1 hbw u
    (h.base.pos.trans h.base.toCutScale.lt) h.base.small] with m hm
  obtain ⟨j,hj,hj1,hj2⟩ := hm
  let D := E.board h h0 h1 m
  have hz1 : x < D.mid a j := (hxz.trans hj1).trans (D.mid_left a j)
  have hz2 : D.mid a j < y := (D.mid_right a j).trans (hj2.trans hwy)
  have hq : dist (f (D.mid a j)) p < θ-ε :=
    (hxy (show D.mid a j ∈ Set.Ioo x y from ⟨hz1,hz2⟩)).1
  have h3 : dist (D.point a j) (f (D.mid a j)) ≤ ε := D.point_dist a j
  exact ⟨j,hj,lt_of_le_of_lt (dist_triangle _ (f (D.mid a j)) _) (by linarith)⟩

end Table
end
end Helper6.Twin

namespace Helper6.Twin
open OMA.S_mo_8724.TopH Big Helper6.Polygon Helper6.Bent Helper6.Chart Filter Topology
noncomputable section

variable {n m : ℕ} {S X : Type} [TopologicalSpace X] {d : Sheets n S X}
  {τ r η ε : ℝ} {a b : Fin (n+1)} {c e : CutWall n}

theorem panel_compact (h : Scale n τ r) : IsCompact {p | InPanel n τ p} := by
  have hk := mesh_knots h.hn (h.pos.trans h.toCutScale.lt) h.small 0
  have he : {p | InPanel n τ p} = region (edge n 0 τ 0 (mesh n τ 0)) :=
    Set.ext fun _ => hk.panel_iff
  rw [he]
  exact hk.compact le_rfl

theorem layout_exists (h : Fine n τ r η) (d : Sheets n S X) [Finite S] [Nonempty S] :
    ∃ (m : ℕ) (D : Board d m τ r η), Nonempty D.All := by
  classical
  obtain ⟨E⟩ := table_exists d h.base.hn
  have hA := fun (c : CutWall n) (A : Route c) => A.approx h.base h.ht (panel_compact h.base)
  choose θ hθ hθ' using hA
  have ht : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ (c : CutWall n) (A : Route c), ε < θ c A :=
    eventually_all.mpr fun c => eventually_all.mpr fun A => gt_mem_nhds (hθ c A)
  obtain ⟨ε,h0,h1,he⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
    (((gt_mem_nhds zero_lt_one).and ht).filter_mono nhdsWithin_le_nhds)).exists
  have hm : ∀ᶠ m : ℕ in atTop, ∀ (c : CutWall n) (A : Route c),
      Nonempty ((E.board h h0 h1 m).Layout A) := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun A => ?_
    obtain ⟨hx,ha,hx'⟩ := A.start h.base
    obtain ⟨hy,hb,hy'⟩ := A.finish h.base
    obtain ⟨hX,hY⟩ := chord_ends A.lt τ (A.level r)
    haveI : Finite (Slot d A.a) := by unfold Slot; infer_instance
    haveI : Finite (Slot d A.b) := by unfold Slot; infer_instance
    have f := fun u => E.point_event h h0 h1 (he c A) (a := A.a) (p := A.X₀ τ r) hX
      hx hx' (b := true) (.inl ⟨rfl,ha⟩) u
    have g := fun v => E.point_event h h0 h1 (he c A) (a := A.b) (p := A.Y₀ τ r) hY
      hy hy' (b := false) (.inr ⟨rfl,hb⟩) v
    filter_upwards [eventually_all.mpr f,eventually_all.mpr g] with m hf hg
    choose j hj hj' using hf
    choose i hi hi' using hg
    let D := E.board h h0 h1 m
    exact ⟨j,i,hj,hi,fun u v => Classical.choice
      (D.track_exists (hθ c A) (he c A) (hθ' c A) (hj' u) (hi' v))⟩
  obtain ⟨m,hm⟩ := hm.exists
  exact ⟨m,E.board h h0 h1 m,⟨fun c A => Classical.choice (hm c A)⟩⟩

end
end Helper6.Twin

namespace Helper6.Twin.Board
open OMA.S_mo_8724.TopH Big Helper6.Polygon Helper6.Bent Helper6.Chart Filter Topology
noncomputable section
variable {n m : ℕ} {S X : Type} [TopologicalSpace X] {d : Sheets n S X}
  {τ r η : ℝ} {a b : Fin (n+1)} {c e : CutWall n} {j i v : Fin (m+1)}
  {x y : Plane} {A : Route c} {L : Face n}
variable (D : Board d m τ r η)

theorem corner (hx : x ∈ region D.l) (hj : D.l (runEdge a j) x = 0) :
    parSign (D.back x) (a,a) = τ := by
  apply (D.hk.bend_run D.pos D.lt ⟨D.back x,D.panel hx⟩ a).mp
  exact ⟨j,by rw [D.bend_back hx]; exact hj⟩

theorem run_lt (hab : a < b) (hx : x ∈ region D.l) (hy : y ∈ region D.l)
    (hj : D.l (runEdge a j) x = 0) (hi : D.l (runEdge b i) y = 0) : x.1 < y.1 := by
  have hx' := (D.panel hx).adjacent a
  have hy' := (D.panel hy).adjacent b
  rw [D.corner hx hj,D.back_fst] at hx'
  rw [D.corner hy hi,D.back_fst] at hy'
  have h1 : (a.val:ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from hab)
  linarith only [h1,(abs_le.mp hx').2,(abs_le.mp hy').1,D.h.toCutScale.tiny]

theorem run_area (a : Fin (n+1)) (j : Fin (m+1)) (U V x : Plane) :
    area U V x = (V.1-U.1) * D.l (runEdge a j) x +
      (x.1-V.1) * D.l (runEdge a j) U + (U.1-x.1) * D.l (runEdge a j) V := by
  simp only [area,l,runEdge,edge,line]
  ring

theorem on_west (hab : a < b) (hx : x ∈ region D.l) (hv : D.l (runEdge a v) x = 0)
    (j i : Fin (m+1)) :
    0 < area (D.point a j) (D.point b i) x ↔ x.1 < (D.point a j).1 := by
  have h1 := D.point_mem a j
  have h2 := D.point_mem b i
  have h3 := D.run_lt hab h1 h2 (D.point_on a j).1 (D.point_on b i).1
  have h4 := D.run_lt hab hx h2 hv (D.point_on b i).1
  constructor
  · intro h5
    by_contra! h6
    rw [D.run_area a v,hv,mul_zero,zero_add] at h5
    exact h5.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h4.le) (h1 _)) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h6) (h2 _)))
  · intro h5
    rw [D.run_area a j,(D.point_on a j).1,mul_zero,add_zero]
    have hn : runEdge a j ≠ runEdge b i := by simp [runEdge,hab.ne]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h3.le) (hx _))
      (mul_pos (sub_pos.mpr h5) ((D.point_on b i).2 _ hn))

theorem on_east (hab : a < b) (hx : x ∈ region D.l) (hv : D.l (runEdge b v) x = 0)
    (j i : Fin (m+1)) :
    0 < area (D.point a j) (D.point b i) x ↔ (D.point b i).1 < x.1 := by
  have h1 := D.point_mem a j
  have h2 := D.point_mem b i
  have h3 := D.run_lt hab h1 h2 (D.point_on a j).1 (D.point_on b i).1
  have h4 := D.run_lt hab h1 hx (D.point_on a j).1 hv
  constructor
  · intro h5
    by_contra! h6
    rw [D.run_area b v,hv,mul_zero,zero_add] at h5
    exact h5.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h6) (h1 _)) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h4.le) (h2 _)))
  · intro h5
    rw [D.run_area b i,(D.point_on b i).1,mul_zero,add_zero]
    have hn : runEdge b i ≠ runEdge a j := by simp [runEdge,hab.ne']
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h3.le) (hx _))
      (mul_pos (sub_pos.mpr h5) ((D.point_on a j).2 _ hn))

theorem orig_edge {o : Bent.Edge n m} (hx : x ∈ region D.l) (ho : D.l o x = 0) :
    (∃ a j, o = runEdge a j ∧ parSign (D.back x) (a,a) = τ) ∨
    ∃ f : Chord n, IsBorder f ∧ parSign (D.back x) f = 0 ∧ Helper2.Large.edgeLabel o = ends f := by
  have h3 := D.h.hn
  rcases o with u|i|⟨a,j⟩
  · have ht : (D.back x).2 = n * (D.back x).1 := by
      apply (D.hk.bend_top D.pos D.lt ⟨D.back x,D.panel hx⟩ u).mp
      rw [D.bend_back hx]; exact ho
    refine Or.inr ⟨(0,Fin.last n),⟨?_,Or.inr ⟨rfl,rfl⟩⟩,?_,rfl⟩
    · change 0 < n; omega
    · simp [parSign,ht]
  · have hi : parSign (D.back x) (i.castSucc,i.succ) = 0 := by
      apply (D.hk.bend_bord D.pos D.lt ⟨D.back x,D.panel hx⟩ i).mp
      rw [D.bend_back hx]; exact ho
    exact Or.inr ⟨_,⟨Fin.castSucc_lt_succ,.inl (by simp)⟩,hi,rfl⟩
  · exact .inl ⟨a,j,rfl,D.corner hx ho⟩

theorem edge_sub {o : Bent.Edge n m} (hx : x ∈ region D.l) (ho : D.l o x = 0)
    (hl : Fits r c (D.back x) L) : Helper2.Large.edgeLabel o ⊆ L.val := by
  rcases D.orig_edge hx ho with ⟨a,j,rfl,ha⟩|⟨f,hf,hf',he⟩
  · exact Finset.singleton_subset_iff.mpr (hl.at_corner (D.panel hx) D.h.toCutScale ha)
  rw [he]
  exact hl.border_subset ((D.panel hx).position D.h.toCutScale) hf hf'

theorem active_run {o : Bent.Edge n m} (hx : x ∈ region D.l) (ho : D.l o x = 0)
    (ha : A.Near r η (D.back x)) :
    (∃ j, o = runEdge A.a j ∧ (A.a.val:ℝ) ≤ D.k A.a (j.val+1)) ∨
    (∃ j, o = runEdge A.b j ∧ D.k A.b j ≤ (A.b.val:ℝ)) := by
  have h1 := Route.thin D.fine ha
  rcases D.orig_edge hx ho with ⟨a,j,rfl,hj⟩|⟨f,hf,hf',_⟩
  · have h2 : a ∈ ends A.d := ((D.panel hx).corner D.h.toCutScale hj A.lt).2 h1
    have h3 := (D.hk.active D.pos D.lt hx ho).2
    have h4 := (abs_le.mp h1).2.trans_lt D.h.toCutScale.lt
    have h5 : (0:ℝ) < (A.d.2.val:ℝ) - A.d.1.val :=
      sub_pos.mpr (by exact_mod_cast (show A.d.1.val < A.d.2.val from A.lt))
    simp only [ends,Finset.mem_insert,Finset.mem_singleton] at h2
    rcases h2 with rfl|rfl
    · refine Or.inl ⟨j,rfl,le_trans ?_ h3.2⟩
      rw [par_left _ A.d] at hj
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith only [hj,h4] :
        0 ≤ ((A.d.2.val:ℝ) - A.d.1.val)*((D.back x).1 - A.d.1.val)) h5)
    · refine Or.inr ⟨j,rfl,le_trans h3.1 ?_⟩
      rw [par_right _ A.d] at hj
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith only [hj,h4] :
        0 ≤ ((A.d.2.val:ℝ) - A.d.1.val)*(A.d.2.val - (D.back x).1)) h5)
  · have he := ((D.panel hx).position D.h.toCutScale).separate hf.1 A.lt
      (hf.uncrossed A.lt) (by rw [hf',abs_zero];exact D.h.pos.le) h1
    subst f
    have := A.cut.1
    have := A.cut.outer
    rcases hf.2 with h|⟨h,h'⟩ <;> omega

end
end Helper6.Twin.Board

namespace Helper6.Twin.Board
open OMA.S_mo_8724.TopH Big Slots Helper6.Polygon Helper6.Bent Helper6.Chart Filter Topology
noncomputable section
variable {n m : ℕ} {S X : Type} [TopologicalSpace X] [Nonempty S] {d : Sheets n S X}
  {τ r η : ℝ} {a b : Fin (n+1)} {c e : CutWall n} {j i : Fin (m+1)}
  {x y : Plane} {A : Route c} {L : Face n}
variable (D : Board d m τ r η) (H : D.All)

def w (A : Route c) (s : State d) : Slot d A.a :=
  (active_exists d (A.tk D.h) (A.first D.h) s.h).choose
def u (A : Route c) (s : State d) : Slot d A.b :=
  (active_exists d (A.tk D.h) (A.last D.h) s.g).choose
theorem wu (A : Route c) (s : State d) : Both (D.w A s) (D.u A s) (A.T D.h) (A.K D.h) s :=
  ⟨(active_exists d (A.tk D.h) (A.first D.h) s.h).choose_spec,
    (active_exists d (A.tk D.h) (A.last D.h) s.g).choose_spec⟩

theorem pair_of_le (A : Route c) (ht : A.T D.h ≤ L) (hk : Nested L (A.K D.h)) (i : Bool) :
    Nested L (pair (A.T D.h) (A.K D.h) i) := by
  cases i
  · exact hk
  · exact Or.inr ht

theorem wu_shift (A : Route c) (ht : A.T D.h ≤ L) (hk : Nested L (A.K D.h)) (s : State d) :
    D.w A (shift L s) = D.w A s ∧ D.u A (shift L s) = D.u A s := by
  have hs := both_shift (D.wu A s) (ht (A.first D.h)) (ht (A.last D.h)) (D.pair_of_le A ht hk)
  exact ⟨active_unique (D.wu A _).1 hs.1,active_unique (D.wu A _).2 hs.2⟩

theorem w_step (hx : x ∈ region D.l) (ho : D.l (runEdge A.a j) x = 0)
    (hj : (A.a.val:ℝ) ≤ D.k A.a (j.val+1)) (s : State d) :
    D.w A (D.t (runEdge A.a j) s) = D.w A s := by
  have ha := (D.wu A s).1
  apply active_unique (D.wu A _).1
  change Active _ (D.gate.act A.a j s).h _ _
  rcases D.gate.west_side hj s with hs|hs
  · rw [hs]; exact ha
  rw [hs]
  exact active_mul ha (mem_pt _ _) fun i => .inl
    (pt_le _ (pair_mem (A.tk D.h) (A.first D.h) i))

theorem u_step (hx : x ∈ region D.l) (ho : D.l (runEdge A.b j) x = 0)
    (hj : D.k A.b j ≤ (A.b.val:ℝ)) (s : State d) :
    D.u A (D.t (runEdge A.b j) s) = D.u A s := by
  have ha := (D.wu A s).2
  apply active_unique (D.wu A _).2
  change Active _ (D.gate.act A.b j s).g _ _
  rcases D.gate.east_side hj s with hs|hs
  · rw [hs]; exact ha
  rw [hs]
  exact active_mul ha (mem_pt _ _) fun i => .inl
    (pt_le _ (pair_mem (A.tk D.h) (A.last D.h) i))

namespace Layout
variable {D : Board d m τ r η} (B : D.Layout A)

def height (v : Slot d A.a) (w : Slot d A.b) : Plane → ℝ :=
  across (D.point A.a (B.west v)) (D.point A.b (B.east w)) (B.track v w).δ

theorem cont (v : Slot d A.a) (w : Slot d A.b) : Continuous (B.height v w) :=
  (B.track v w).strip.smooth_τ.continuous

theorem near (v : Slot d A.a) (w : Slot d A.b) (hx : x ∈ region D.l)
    (hs : B.height v w x ∈ span) : A.Near r η (D.back x) := by
  obtain ⟨h1,h2⟩ := (B.track v w).far x hx
  exact abs_lt.mpr ⟨lt_of_not_ge (fun e => (h2 e).not_ge hs.1.le),
    lt_of_not_ge (fun e => (h1 e).not_ge hs.2.le)⟩

theorem cmp (v : Slot d A.a) (w : Slot d A.b) (x : Plane) : 17/2 < B.height v w x ↔
    0 < area (D.point A.a (B.west v)) (D.point A.b (B.east w)) x := across_side _ _ _ (B.track v w).pos
end Layout

def height (A : Route c) (s : State d) := (H c A).height (D.w A s) (D.u A s)
def high (A : Route c) (s : State d) (x : Plane) := decide (17/2 < D.height H A s x)
def atRoute (A : Route c) (s : State d) (x : Plane) : Face n :=
  A.turn D.h (D.high H A s x)

def pick (c : CutWall n) (s : State d) (x : Plane) : Face n := by
  classical
  exact if hn : ∃ A : Route c, A.Near r η (D.back x) then D.atRoute H hn.choose s x
    else if hx : x ∈ region D.l then label D.h c _ (D.panel hx) else pt D.h.hn 0

def rho (c : CutWall n) (s : State d) (x : Plane) := shift (D.pick H c s x) s

theorem pick_near (hx : x ∈ region D.l) (ha : A.Near r η (D.back x)) (s : State d) :
    D.pick H c s x = D.atRoute H A s x := by
  classical
  have hn : ∃ A : Route c, A.Near r η (D.back x) := ⟨A,ha⟩
  rw [pick,dif_pos hn,Route.uniq D.fine (D.panel hx) hn.choose_spec ha]

theorem pick_away (hx : x ∈ region D.l) (ha : ¬∃ A : Route c, A.Near r η (D.back x))
    (s : State d) : D.pick H c s x = label D.h c _ (D.panel hx) := by
  classical
  rw [pick,dif_neg ha,dif_pos hx]

theorem pick_cases (hx : x ∈ region D.l) (c : CutWall n) (s : State d) :
    Fits r c (D.back x) (D.pick H c s x) ∨ ∃ A : Route c, A.Near r η (D.back x) ∧
      (D.pick H c s x = A.T D.h ∨ D.pick H c s x = A.K D.h) := by
  by_cases hn : ∃ A : Route c, A.Near r η (D.back x)
  · obtain ⟨A,ha⟩ := hn
    rw [D.pick_near H hx ha]
    exact .inr ⟨A,ha,A.turn_cases D.h _⟩
  · rw [D.pick_away H hx hn]
    exact .inl (fits_label D.h _ _)

theorem pick_other (hx : x ∈ region D.l) (ha : A.Near r η (D.back x))
    (hc : Related c e) (s : State d) : D.pick H e s x = A.other D.h e := by
  rw [D.pick_away H hx (fun ⟨_,hb⟩ => Route.disj D.fine (D.panel hx) hc ha hb)]
  exact Route.neighbor D.fine (D.panel hx) ha hc (fits_label D.h _ _)

theorem pick_shift (hx : x ∈ region D.l) (ha : A.Near r η (D.back x)) (ht : A.T D.h ≤ L)
    (hk : Nested L (A.K D.h)) (s : State d) : D.pick H c (shift L s) x = D.pick H c s x := by
  rw [D.pick_near H hx ha,D.pick_near H hx ha]
  obtain ⟨h1,h2⟩ := D.wu_shift A ht hk s
  unfold atRoute high height
  rw [h1,h2]

theorem rho_inv (c : CutWall n) (hx : x ∈ region D.l) (s : State d) :
    D.rho H c (D.rho H c s x) x = s := by
  have he : D.pick H c (D.rho H c s x) x = D.pick H c s x := by
    by_cases hn : ∃ A : Route c, A.Near r η (D.back x)
    · obtain ⟨A,ha⟩ := hn
      apply D.pick_shift H hx ha
      · rw [D.pick_near H hx ha]; exact A.le_turn _ _
      · rw [D.pick_near H hx ha]; exact .inl (A.turn_le _ _)
    rw [D.pick_away H hx hn,D.pick_away H hx hn]
  rw [rho,he,rho,shift_inv]

theorem pick_rho (hx : x ∈ region D.l) (hc : Related c e) (s : State d) :
    D.pick H c (D.rho H e s x) x = D.pick H c s x := by
  by_cases hn : ∃ A : Route c, A.Near r η (D.back x)
  · obtain ⟨A,ha⟩ := hn
    rw [rho,D.pick_other H hx ha hc]
    exact D.pick_shift H hx ha (A.other_comp D.fine hc).1 (A.other_comp D.fine hc).2 s
  rw [D.pick_away H hx hn,D.pick_away H hx hn]

theorem pick_comp_near (hx : x ∈ region D.l) (hc : Related c e) (s : State d)
    (ha : A.Near r η (D.back x)) : Nested (D.pick H c s x) (D.pick H e s x) := by
  rw [D.pick_other H hx ha hc,D.pick_near H hx ha]
  obtain ⟨h1,h2⟩ := A.other_comp D.fine hc
  rcases A.turn_cases D.h (D.high H A s x) with h3|h3 <;> unfold atRoute <;> rw [h3]
  · exact .inl h1
  · exact h2.symm

theorem rho_comm (hc : Related c e) (hx : x ∈ region D.l) (s : State d) :
    D.rho H c (D.rho H e s x) x = D.rho H e (D.rho H c s x) x := by
  have hc' : Related e c := ⟨hc.1.symm,hc.2.symm⟩
  have he : Nested (D.pick H c s x) (D.pick H e s x) := by
    rcases D.pick_cases H hx c s with h1|⟨A,ha,_⟩
    · rcases D.pick_cases H hx e s with h2|⟨B,hb,_⟩
      · exact fits_comp D.h (D.panel hx) hc.2 h1 h2
      · exact Or.symm (D.pick_comp_near H hx hc' s hb)
    · exact D.pick_comp_near H hx hc s ha
  change shift (D.pick H c (D.rho H e s x) x) _ = shift (D.pick H e (D.rho H c s x) x) _
  rw [D.pick_rho H hx hc,D.pick_rho H hx hc']
  exact shift_comm he s

end
end Helper6.Twin.Board

namespace Helper6.Twin.Board
open OMA.S_mo_8724.TopH Big Slots Helper6.Polygon Helper6.Bent Helper6.Chart Filter Topology
noncomputable section
variable {n m : ℕ} {S X : Type} [TopologicalSpace X] [Nonempty S] {d : Sheets n S X}
  {τ r η : ℝ} {c e : CutWall n} {o : Bent.Edge n m} {x y : Plane} {A : Route c}
variable (D : Board d m τ r η) (H : D.All)

theorem high_eq (A : Route c) (s : State d) (x : Plane) :
    D.high H A s x = true ↔ 17/2 < D.height H A s x := decide_eq_true_iff

theorem high_edge (hx : x ∈ region D.l) (ho : D.l o x = 0)
    (ha : A.Near r η (D.back x)) (s : State d) : D.high H A (D.t o s) x = D.high H A s x := by
  apply Bool.eq_iff_iff.mpr
  rw [D.high_eq,D.high_eq,height,height,Layout.cmp,Layout.cmp]
  rcases D.active_run hx ho ha with ⟨j,rfl,hj⟩|⟨j,rfl,hj⟩
  · rw [D.on_west A.lt hx ho,D.on_west A.lt hx ho,D.w_step hx ho hj]
  · rw [D.on_east A.lt hx ho,D.on_east A.lt hx ho,D.u_step hx ho hj]

theorem pick_edge (hx : x ∈ region D.l) (ho : D.l o x = 0)
    (c : CutWall n) (s : State d) : D.pick H c (D.t o s) x = D.pick H c s x := by
  by_cases hn : ∃ A : Route c, A.Near r η (D.back x)
  · obtain ⟨A,ha⟩ := hn
    rw [D.pick_near H hx ha,D.pick_near H hx ha,atRoute,atRoute,D.high_edge H hx ho ha]
  rw [D.pick_away H hx hn,D.pick_away H hx hn]

theorem rho_edge (c : CutWall n) (x : Plane) (hx : x ∈ region D.l)
    (o : Bent.Edge n m) (s : State d) (ho : D.l o x = 0) :
    D.rho H c (D.t o s) x = D.t o (D.rho H c s x) := by
  rw [rho,D.pick_edge H hx ho]
  refine D.gate.comm o ?_ s
  rcases D.pick_cases H hx c s with h|⟨A,ha,h⟩
  · exact D.edge_sub hx ho h
  have ht : A.T D.h ≤ D.pick H c s x := by
    rcases h with h|h <;> rw [h] <;> exact A.tk D.h
  rcases D.active_run hx ho ha with ⟨j,rfl,_⟩|⟨j,rfl,_⟩
  · exact Finset.singleton_subset_iff.mpr (ht (A.first D.h))
  · exact Finset.singleton_subset_iff.mpr (ht (A.last D.h))

theorem high_local (A : Route c) (s : State d) (x : Plane)
    (hne : D.height H A s x ≠ 17/2) :
    ∀ᶠ y in 𝓝 x, D.high H A s y = D.high H A s x := by
  have hc : Continuous (D.height H A s) := (H c A).cont _ _
  rcases lt_or_gt_of_ne hne with h|h
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact Bool.eq_iff_iff.mpr (by rw [D.high_eq,D.high_eq]; exact iff_of_false hy.not_gt h.not_gt)
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact Bool.eq_iff_iff.mpr (by rw [D.high_eq,D.high_eq]; exact iff_of_true hy h)

theorem local_far (A : Route c) (s : State d) (hx : x ∈ region D.l)
    (hn : ¬A.Near r η (D.back x)) :
    ∀ᶠ y in 𝓝 x, y ∈ region D.l → A.Near r η (D.back y) →
      Fits r c (D.back y) (D.atRoute H A s y) := by
  have hc := (A.cont r).comp D.back_cont
  have hh : Continuous (D.height H A s) := (H c A).cont _ _
  have h1 := ((H c A).track (D.w A s) (D.u A s)).far x hx
  have h2 : (η ≤ A.gap r (D.back x) → 10 < D.height H A s x) ∧
      (A.gap r (D.back x) ≤ -η → D.height H A s x < 7) := h1
  rw [Route.Near,not_lt,le_abs] at hn
  rcases hn with h|h
  · have hp : 17/2 < D.height H A s x := by linarith [h2.1 h]
    have hg : 0 < (A.gap r ∘ D.back) x := D.fine.ht.trans_le h
    filter_upwards [hh.continuousAt.eventually (lt_mem_nhds hp),
      hc.continuousAt.eventually (lt_mem_nhds hg)] with y hy hy' hm ha
    apply Route.turn_fits D.fine ha (D.panel hm)
    rw [(D.high_eq _ _ _ _).mpr hy,if_pos rfl]
    exact hy'.le
  · have hp : D.height H A s x < 17/2 := by linarith [h2.2 (by linarith)]
    have hg : (A.gap r ∘ D.back) x < 0 := by simp only [Function.comp_apply]; linarith [D.fine.ht]
    filter_upwards [hh.continuousAt.eventually (gt_mem_nhds hp),
      hc.continuousAt.eventually (gt_mem_nhds hg)] with y hy hy' hm ha
    apply Route.turn_fits D.fine ha (D.panel hm)
    rw [if_neg (fun he => hy.not_gt ((D.high_eq H _ _ _).mp he))]
    exact hy'.le

theorem rho_local (c : CutWall n) (s : State d) (hx : x ∈ region D.l)
    (ho : ∀ A : Route c, A.Near r η (D.back x) → A.T D.h ≠ A.K D.h → D.height H A s x ≠ 17/2) :
    ∀ᶠ y in 𝓝[region D.l] x, D.rho H c s y = D.rho H c s x := by
  by_cases hn : ∃ A : Route c, A.Near r η (D.back x)
  · obtain ⟨A,ha⟩ := hn
    have hA : ∀ᶠ y in 𝓝 x, D.atRoute H A s y = D.atRoute H A s x := by
      by_cases he : A.T D.h = A.K D.h
      · exact Eventually.of_forall fun y => by simp [atRoute,Route.turn,he]
      filter_upwards [D.high_local H A s x (ho A ha he)] with y hy
      rw [atRoute,atRoute,hy]
    have hN : ∀ᶠ y in 𝓝 x, A.Near r η (D.back y) :=
      ((A.cont r).comp D.back_cont).abs.continuousAt.eventually (gt_mem_nhds ha)
    filter_upwards [self_mem_nhdsWithin,hA.filter_mono nhdsWithin_le_nhds,
      hN.filter_mono nhdsWithin_le_nhds] with y hy hy' hN'
    rw [rho,rho,D.pick_near H hy hN',D.pick_near H hx ha,hy']
  have hF := fits_local D.h (D.panel hx) (c := c) (fun A hA => hn ⟨A,by
    rw [Route.Near,hA,abs_zero]; exact D.fine.ht⟩) (fits_label D.h c (D.panel hx))
  have hE := (D.back_cont.continuousAt (x := x)).eventually hF
  have hL := eventually_all.mpr (fun A : Route c => D.local_far H A s hx (fun ha => hn ⟨A,ha⟩))
  filter_upwards [self_mem_nhdsWithin,hE.filter_mono nhdsWithin_le_nhds,
    hL.filter_mono nhdsWithin_le_nhds] with y hy hE' hL'
  rw [rho,rho,D.pick_away H hx hn]
  refine congrArg (fun L => shift L s) (hE' _ ?_)
  by_cases hn' : ∃ A : Route c, A.Near r η (D.back y)
  · obtain ⟨A,ha⟩ := hn'
    rw [D.pick_near H hy ha]
    exact hL' A hy ha
  · rw [D.pick_away H hy hn']
    exact fits_label _ _ _

end
end Helper6.Twin.Board

namespace Helper6.Twin
open OMA.S_mo_8724.TopH Big Helper6.Polygon Helper6.Bent Helper6.Chart Filter Topology
noncomputable section
variable {n m : ℕ} {S X : Type} [TopologicalSpace X] {d : Sheets n S X}
  {τ r η : ℝ} {c e : CutWall n} {s : State d} {x : Plane}

structure Tags (d : Sheets n S X) where
  χ : Face n → S → Bool
  self : ∀ L s, χ L (d.step L s) = !(χ L s)
  other : ∀ L K, L ≠ K → ∀ s, χ L (d.step K s) = χ L s

def markedTags (d : Sheets n S X) : Tags (Big.mark d) where
  χ L s := s.2 L
  self L s := by
    change (s.2 L ^^ decide (L = L)) = !(s.2 L)
    simp
  other L K h s := by
    change (s.2 L ^^ decide (L = K)) = s.2 L
    simp [h]

theorem sheets_mem {a b : S → S} {G : Set S} (ha : ∀ s ∈ G, a s ∈ G)
    (hb : ∀ s ∈ G, b s ∈ G) {u : S} (hu : u ∈ G) (k : ℤ) : sheets a b u k ∈ G := by
  unfold sheets
  split_ifs <;> repeat first | exact hu | apply ha | apply hb

variable [Nonempty S]
namespace Board
variable {D : Board d m τ r η}

abbrev Bar (D : Board d m τ r η) (c : CutWall n) :=
  Σ A : {A : Route c // A.T D.h ≠ A.K D.h}, Slot d A.val.a × Slot d A.val.b

namespace Bar
variable (z : D.Bar c) (H : D.All) (M : Tags d)
abbrev path : Route c := z.1.1
abbrev T := z.path.T D.h
abbrev K := z.path.K D.h
abbrev left := z.2.1
abbrev right := z.2.2
abbrev outside := z.path.turn D.h true
abbrev inside := z.path.turn D.h false
abbrev G : Set (State d) := {s | Both z.left z.right z.T z.K s}
abbrev Z : Set (State d) := {s | s ∈ z.G ∧ M.χ z.inside s.p = false}
abbrev α := runEdge z.path.a ((H c z.path).west z.left)
abbrev β := runEdge z.path.b ((H c z.path).east z.right)
abbrev track := (H c z.path).track z.left z.right
abbrev ht := (H c z.path).height z.left z.right
abbrev out := shift (d := d) z.outside
abbrev inn := shift (d := d) z.inside
abbrev carry (e : CutWall n) := shift (d := d) (z.path.other D.h e)
abbrev twice (s : State d) := D.t (z.α H) (D.t (z.β H) (D.t (z.α H) (D.t (z.β H) s)))

theorem strip : Strip D.l (z.α H) (z.β H) (z.track H).α (z.track H).β
    (z.track H).P (z.track H).Q (z.ht H) := (z.track H).strip
theorem near (hx : x ∈ region D.l) (hs : z.ht H x ∈ span) :
    z.path.Near r η (D.back x) := (H c z.path).near _ _ hx hs
theorem near_core (hx : x ∈ region D.l) (hs : z.ht H x ∈ Set.Icc 8 9) :
    z.path.Near r η (D.back x) :=
  z.near H hx ⟨lt_of_lt_of_le (by norm_num) hs.1,lt_of_le_of_lt hs.2 (by norm_num)⟩

theorem actA : D.t (z.α H) = west z.left :=
  D.gate.step_w ((H c z.path).hw _)
theorem actB : D.t (z.β H) = east z.right :=
  D.gate.step_e ((H c z.path).he _)
theorem ga (s : State d) (hs : s ∈ z.G) : D.t (z.α H) s ∈ z.G := by
  rw [z.actA H]
  exact both_west hs (z.path.tk D.h) (z.path.last D.h)
theorem gb (s : State d) (hs : s ∈ z.G) : D.t (z.β H) s ∈ z.G := by
  rw [z.actB H]
  exact both_east hs (z.path.tk D.h) (z.path.first D.h)
theorem stable {o : Bent.Edge n m} (hx : x ∈ region D.l) (hs : z.ht H x ∈ span)
    (ho : D.l o x = 0) (s : State d) (hg : s ∈ z.G) : D.t o s ∈ z.G := by
  by_cases h1 : o = z.α H
  · rw [h1]; exact z.ga H s hg
  by_cases h2 : o = z.β H
  · rw [h2]; exact z.gb H s hg
  obtain ⟨v,hv,he⟩ := (z.strip H).cover x hx hs
  have h3 := (z.strip H).rest _ hs v hv o h1 h2
  rw [← he,ho] at h3
  exact (lt_irrefl _ h3).elim

theorem gs (s : State d) (hs : s ∈ z.G) (k : ℤ) :
    sheets (D.t (z.α H)) (D.t (z.β H)) s k ∈ z.G :=
  sheets_mem (z.ga H) (z.gb H) hs k

theorem twice_eq (hs : s ∈ z.G) : z.twice H s = z.inn (z.out s) := by
  unfold twice
  rw [z.actA H,z.actB H,four hs (z.path.tk D.h) (z.path.first D.h) (z.path.last D.h)]
  change shift z.T (shift z.K s) = shift (z.path.turn D.h false) (shift (z.path.turn D.h true) s)
  simp only [Route.turn]
  cases z.path.2
  · exact shift_comm (.inl (z.path.tk D.h)) s
  · rfl

theorem period (s : State d) (hs : s ∈ z.G) : z.twice H (z.twice H s) = s := by
  unfold twice
  rw [z.actA H,z.actB H]
  exact eight hs (z.path.tk D.h) (z.path.first D.h) (z.path.last D.h)

theorem g_shift {L : Face n} (h1 : z.T ≤ L) (h2 : Nested L z.K) (hs : s ∈ z.G) :
    shift L s ∈ z.G :=
  both_shift hs (h1 (z.path.first D.h)) (h1 (z.path.last D.h)) (D.pair_of_le z.path h1 h2)
theorem g_turn (b : Bool) (hs : s ∈ z.G) : shift (z.path.turn D.h b) s ∈ z.G :=
  z.g_shift (z.path.le_turn _ _) (.inl (z.path.turn_le _ _)) hs
theorem g_out (hs : s ∈ z.G) : z.out s ∈ z.G := z.g_turn true hs
theorem g_in (hs : s ∈ z.G) : z.inn s ∈ z.G := z.g_turn false hs
theorem g_carry (hc : Related c e) (hs : s ∈ z.G) : z.carry e s ∈ z.G :=
  z.g_shift (z.path.other_comp D.fine hc).1 (z.path.other_comp D.fine hc).2 hs

theorem inner (hs : s ∈ z.G) : z.twice H (z.out s) = z.inn s := by
  rw [z.twice_eq H (z.g_out hs)]
  exact congrArg z.inn (shift_inv _ s)
theorem out_twice (s : State d) (hs : s ∈ z.G) : z.out (z.twice H s) = z.twice H (z.out s) := by
  rw [z.twice_eq H hs,z.twice_eq H (z.g_out hs)]
  exact shift_comm (z.path.turn_comp D.h true false) _
theorem out_inv (s : State d) : z.out (z.out s) = s := shift_inv _ _
theorem out_tag (s : State d) : M.χ z.inside (z.out s).p = M.χ z.inside s.p :=
  M.other _ _ (z.path.turn_diff D.h z.1.2) _
theorem twice_tag (hs : s ∈ z.G) :
    M.χ z.inside (z.twice H s).p = !(M.χ z.inside s.p) := by
  rw [z.twice_eq H hs]
  exact (M.self _ _).trans (congrArg Bool.not (z.out_tag M s))
theorem in_Z (s : State d) (hs : s ∈ z.Z M) : z.out s ∈ z.Z M :=
  ⟨z.g_out hs.1,(z.out_tag M s).trans hs.2⟩
theorem iff_Z (s : State d) : z.out s ∈ z.Z M ↔ s ∈ z.Z M :=
  ⟨fun h => z.out_inv s ▸ z.in_Z M _ h,z.in_Z M s⟩
theorem one (s : State d) (hs : s ∈ z.Z M) : z.twice H s ∉ z.Z M := by
  intro he
  have h := z.twice_tag H M hs.1
  rw [he.2,hs.2] at h
  contradiction
theorem two (s : State d) (hs : s ∈ z.Z M) : z.twice H s ≠ s := fun e => z.one H M s hs (by rw [e];exact hs)
theorem someZ (s : State d) (hs : s ∈ z.G) : s ∈ z.Z M ∨ z.twice H s ∈ z.Z M := by
  by_cases ht : M.χ z.inside s.p = false
  · exact .inl ⟨hs,ht⟩
  refine .inr ⟨?_,?_⟩
  · rw [z.twice_eq H hs]; exact z.g_in (z.g_out hs)
  · rw [z.twice_tag H M hs]; simp [ht]
theorem allZ (s : State d) (hs : s ∈ z.Z M) (i j : ℤ) :
    ∃ u ∈ z.Z M, ∃ k : ℤ, k % 4 = j % 4 ∧
      sheets (D.t (z.α H)) (D.t (z.β H)) u k = sheets (D.t (z.α H)) (D.t (z.β H)) s i :=
  Walls.reps_all (D.laws.inv _) (D.laws.inv _) (fun _ h => h.1)
    (z.ga H) (z.gb H) (z.period H) (z.someZ H M) s hs i j

end Bar
end Board
end
end Helper6.Twin

namespace Helper6.Twin.Board
open OMA.S_mo_8724.TopH Big Helper6.Polygon Helper6.Bent Helper6.Chart Filter Topology
noncomputable section
variable {n m : ℕ} {S X : Type} [TopologicalSpace X] [Nonempty S] {d : Sheets n S X}
  {τ r η : ℝ} {c e : CutWall n} {s : State d} {x y : Plane}
  {D : Board d m τ r η}

namespace Bar
variable (z : D.Bar c) (H : D.All) (M : Tags d)

theorem wu_eq (hs : s ∈ z.G) : D.w z.path s = z.left ∧ D.u z.path s = z.right :=
  ⟨active_unique (D.wu z.path s).1 hs.1,active_unique (D.wu z.path s).2 hs.2⟩

theorem height_eq (hs : s ∈ z.G) : D.height H z.path s = z.ht H := by
  rw [height,(z.wu_eq hs).1,(z.wu_eq hs).2]

theorem unique (w : D.Bar c) (hx : x ∈ region D.l) (hz : z.ht H x ∈ span)
    (hw : w.ht H x ∈ span) (hs : s ∈ z.G) (hu : s ∈ w.G) : z = w := by
  have he : z.1 = w.1 :=
    Subtype.ext (Route.uniq D.fine (D.panel hx) (z.near H hx hz) (w.near H hx hw))
  obtain ⟨A,u,v⟩ := z
  obtain ⟨B,u',v'⟩ := w
  dsimp only at he
  subst B
  have h1 : u = u' := active_unique hs.1 hu.1
  have h2 : v = v' := active_unique hs.2 hu.2
  rw [h1,h2]

theorem val (hs : s ∈ z.G) (hx : x ∈ region D.l) (hz : z.ht H x ∈ span) :
    D.rho H c s x = shift (z.path.turn D.h (decide (17/2 < z.ht H x))) s := by
  rw [rho,D.pick_near H hx (z.near H hx hz),atRoute,high,z.height_eq H hs]

theorem flat (s : State d) (hs : s ∈ z.G) (x : Plane) (hx : x ∈ region D.l)
    (y : Plane) (hy : y ∈ region D.l) (hz : z.ht H x ∈ span) (he : z.ht H y = z.ht H x) :
    D.rho H c s x = D.rho H c s y := by
  rw [z.val H hs hx hz,z.val H hs hy (by rwa [he]),he]

theorem outer (s : State d) (hs : s ∈ z.G) (x : Plane) (hx : x ∈ region D.l)
    (h1 : 9 < z.ht H x) (h2 : z.ht H x < 10) : D.rho H c s x = z.out s := by
  rw [z.val H hs hx ⟨by linarith,h2⟩,decide_eq_true (by linarith : 17/2 < z.ht H x)]

theorem inner_val (s : State d) (hs : s ∈ z.G) (x : Plane) (hx : x ∈ region D.l)
    (h1 : 7 < z.ht H x) (h2 : z.ht H x < 8) : D.rho H c s x = z.twice H (z.out s) := by
  rw [z.inner H hs,z.val H hs hx ⟨h1,by linarith⟩,decide_eq_false (by linarith : ¬17/2 < z.ht H x)]

theorem core_val (s : State d) (hs : s ∈ z.G) (x : Plane) (hx : x ∈ region D.l)
    (h1 : z.ht H x ∈ Set.Icc 8 9) :
    D.rho H c s x = z.out s ∨ D.rho H c s x = z.twice H (z.out s) := by
  rw [z.inner H hs,z.val H hs hx ⟨by linarith [h1.1],by linarith [h1.2]⟩]
  cases decide (17/2 < z.ht H x)
  · exact .inr rfl
  · exact .inl rfl

theorem carry_val (hc : Related c e) (s : State d) (hx : x ∈ region D.l)
    (hz : z.ht H x ∈ Set.Icc 8 9) : D.rho H e s x = z.carry e s := by
  rw [rho,D.pick_other H hx (z.near_core H hx hz) hc]

theorem commute (hc : Related c e) (s : State d) : z.carry e (z.out s) = z.out (z.carry e s) := by
  have h1 := z.path.other_comp D.fine hc
  have h2 : Nested (z.path.other D.h e) z.outside := by
    rcases z.path.turn_cases D.h true with h|h <;> unfold outside <;> rw [h]
    · exact .inr h1.1
    · exact h1.2
  exact shift_comm h2 s

theorem all_cover (s : State d) (hs : s ∈ z.G) :
    ∃ u ∈ z.Z M, ∃ k, sheets (D.t (z.α H)) (D.t (z.β H)) u k = s := by
  rcases z.someZ H M s hs with h|h
  · exact ⟨s,h,0,by simp [sheets]⟩
  · exact ⟨_,h,4,by simpa only [sheets,show (4:ℤ)%8 = 4 by decide,if_false,if_true,
      show (4:ℤ) ≠ 0 by decide,show (4:ℤ) ≠ 1 by decide,show (4:ℤ) ≠ 2 by decide,
      show (4:ℤ) ≠ 3 by decide] using z.period H s hs⟩

end Bar
variable (D) (H : D.All) (M : Tags d)

theorem rho_loc (c : CutWall n) (s : State d) (x : Plane) (hx : x ∈ region D.l)
    (hoff : ∀ z : D.Bar c, ∀ u ∈ z.Z M, ∀ k,
      sheets (D.t (z.α H)) (D.t (z.β H)) u k = s → z.ht H x ∉ Set.Icc 8 9) :
    ∀ᶠ y in 𝓝[region D.l] x, D.rho H c s y = D.rho H c s x := by
  refine D.rho_local H c s hx fun A ha hn he => ?_
  let z : D.Bar c := ⟨⟨A,hn⟩,D.w A s,D.u A s⟩
  have hs : s ∈ z.G := D.wu A s
  obtain ⟨u,hu,k,hk⟩ := z.all_cover H M s hs
  apply hoff z u hu k hk
  change D.height H A s x ∈ Set.Icc 8 9
  rw [he]
  constructor <;> norm_num

theorem cores (hc : Related c e) (z : D.Bar c) (w : D.Bar e)
    (hx : x ∈ region D.l) (hz : z.ht H x ∈ Set.Icc 8 9) (hw : w.ht H x ∈ Set.Icc 8 9) : False :=
  Route.disj D.fine (D.panel hx) hc (z.near_core H hx hz) (w.near_core H hx hw)

end
end Helper6.Twin.Board

namespace Helper6.Walls
open Helper6.Polygon Helper6.Chart Filter Topology
noncomputable section

variable {W C S : Type}

/-- Data on the polygon before taking the smooth surface quotient. -/
structure Pattern (l : C → Plane → ℝ) (t : C → S → S) (rel : W → W → Prop)
    (R : W → Type) where
  symm : ∀ c d, rel c d → rel d c
  ne : ∀ c d, rel c d → c ≠ d
  α : ∀ c, R c → C
  β : ∀ c, R c → C
  A : ∀ c, R c → ℝ → Plane
  B : ∀ c, R c → ℝ → Plane
  p : ∀ c, R c → ℝ → ℝ
  q : ∀ c, R c → ℝ → ℝ
  ht : ∀ c, R c → Plane → ℝ
  strip : ∀ c a, Strip l (α c a) (β c a) (A c a) (B c a) (p c a) (q c a) (ht c a)
  G : ∀ c, R c → Set S
  Z : ∀ c, R c → Set S
  u : ∀ c, R c → S → S
  w : ∀ c, W → R c → S → S
  ρ : W → S → Plane → S
  ga : ∀ c a, ∀ s ∈ G c a, t (α c a) s ∈ G c a
  gb : ∀ c a, ∀ s ∈ G c a, t (β c a) s ∈ G c a
  sub : ∀ c a, Z c a ⊆ G c a
  h4 : ∀ c a, ∀ s ∈ G c a, t (α c a) (t (β c a) (t (α c a) (t (β c a)
    (t (α c a) (t (β c a) (t (α c a) (t (β c a) s))))))) = s
  one : ∀ c a, ∀ s ∈ Z c a, t (α c a) (t (β c a) (t (α c a) (t (β c a) s))) ∉ Z c a
  someZ : ∀ c a, ∀ s ∈ G c a, s ∈ Z c a ∨ t (α c a) (t (β c a) (t (α c a) (t (β c a) s))) ∈ Z c a
  sep : ∀ c a b, ∀ x ∈ region l, ht c a x ∈ span → ht c b x ∈ span →
    ∀ s ∈ G c a, s ∈ G c b → a = b
  ui : ∀ c a s, u c a (u c a s) = s
  uz : ∀ c a s, u c a s ∈ Z c a ↔ s ∈ Z c a
  uc : ∀ c a, ∀ s ∈ G c a,
    u c a (t (α c a) (t (β c a) (t (α c a) (t (β c a) s)))) =
    t (α c a) (t (β c a) (t (α c a) (t (β c a) (u c a s))))
  edge : ∀ c, ∀ x ∈ region l, ∀ o s, l o x = 0 → ρ c (t o s) x = t o (ρ c s x)
  inv : ∀ c, ∀ x ∈ region l, ∀ s, ρ c (ρ c s x) x = s
  flat : ∀ c a, ∀ s ∈ G c a, ∀ x ∈ region l, ∀ y ∈ region l, ht c a x ∈ span → ht c a y = ht c a x →
    ρ c s x = ρ c s y
  outer : ∀ c a, ∀ s ∈ G c a, ∀ x ∈ region l, 9 < ht c a x → ht c a x < 10 → ρ c s x = u c a s
  inner : ∀ c a, ∀ s ∈ G c a, ∀ x ∈ region l, 7 < ht c a x → ht c a x < 8 →
    ρ c s x = t (α c a) (t (β c a) (t (α c a) (t (β c a) (u c a s))))
  core : ∀ c a, ∀ s ∈ G c a, ∀ x ∈ region l, ht c a x ∈ Set.Icc 8 9 → ρ c s x = u c a s ∨
    ρ c s x = t (α c a) (t (β c a) (t (α c a) (t (β c a) (u c a s))))
  loc : ∀ c s, ∀ x ∈ region l, (∀ a, ∀ v ∈ Z c a, ∀ k, sheets (t (α c a)) (t (β c a)) v k = s →
    ht c a x ∉ Set.Icc 8 9) → ∀ᶠ y in 𝓝[region l] x, ρ c s y = ρ c s x
  commute : ∀ c d, rel c d → ∀ x ∈ region l, ∀ s, ρ c (ρ d s x) x = ρ d (ρ c s x) x
  apart : ∀ c d, rel c d → ∀ a b, ∀ x ∈ region l, ht c a x ∈ Set.Icc 8 9 → ht d b x ∉ Set.Icc 8 9
  wg : ∀ c d, rel c d → ∀ a, ∀ s ∈ G c a, w c d a s ∈ G c a
  uw : ∀ c d, rel c d → ∀ a s, w c d a (u c a s) = u c a (w c d a s)
  val : ∀ c d, rel c d → ∀ a s, ∀ x ∈ region l, ht c a x ∈ Set.Icc 8 9 → ρ d s x = w c d a s

end
end Helper6.Walls

namespace Helper6.Twin.Board
open OMA.S_mo_8724.TopH Big Helper6.Polygon Helper6.Bent Helper6.Chart Filter Topology
noncomputable section
variable {n m : ℕ} {S X : Type} [TopologicalSpace X] [Nonempty S] {d : Sheets n S X}
  {τ r η : ℝ} (D : Board d m τ r η) (H : D.All) (M : Tags d)

theorem finite_bar [Finite S] (c : CutWall n) : Finite (D.Bar c) := by
  unfold Bar Slot
  infer_instance

def pattern : Walls.Pattern D.l D.t Related D.Bar where
  symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  ne _ _ h := h.1
  α _ z := z.α H
  β _ z := z.β H
  A _ z := (z.track H).α
  B _ z := (z.track H).β
  p _ z := (z.track H).P
  q _ z := (z.track H).Q
  ht _ z := z.ht H
  strip _ z := z.strip H
  G _ z := z.G
  Z _ z := z.Z M
  u _ z := z.out
  w _ e z := z.carry e
  ρ := D.rho H
  ga _ z := z.ga H
  gb _ z := z.gb H
  sub _ _ _ h := h.1
  h4 _ z := z.period H
  one _ z := z.one H M
  someZ _ z := z.someZ H M
  sep _ z w _ hx hz hw _ hs hu := z.unique H w hx hz hw hs hu
  ui _ z := z.out_inv
  uz _ z := z.iff_Z M
  uc _ z := z.out_twice H
  edge := D.rho_edge H
  inv c _ := D.rho_inv H c
  flat _ z := z.flat H
  outer _ z := z.outer H
  inner _ z := z.inner_val H
  core _ z := z.core_val H
  loc := D.rho_loc H M
  commute _ _ hc _ := D.rho_comm H hc
  apart _ _ hc z w _ := D.cores H hc z w
  wg _ _ hc z _ := z.g_carry hc
  uw _ _ hc z := z.commute hc
  val _ _ hc z s _ := z.carry_val H hc s

end
end Helper6.Twin.Board

namespace Helper6.Walls.Pattern
open OMA.S_mo_8724 Helper6.Polygon Helper6.Chart Helper6.Ribbon Filter Topology
open scoped Manifold ContDiff
noncomputable section
variable {W C S : Type} {l : C → Plane → ℝ} {t : C → S → S}
  {rel : W → W → Prop} {R : W → Type} (P : Pattern l t rel R)

abbrev J (c : W) := Start (P.α c) (P.β c) (P.Z c)
abbrev a (c : W) (z : R c) := t (P.α c z)
abbrev b (c : W) (z : R c) := t (P.β c z)
abbrev four (c : W) (z : R c) (u : S) := P.a c z (P.b c z (P.a c z (P.b c z u)))

theorem mem_u (c : W) (z : R c) (s : S) (hs : s ∈ P.Z c z) : P.u c z s ∈ P.Z c z :=
  (P.uz c z s).mpr hs

abbrev e (c : W) : P.J c → P.J c :=
  partner (P.u c) (P.mem_u c)

theorem h₂ (c : W) (z : R c) (s : S) (hs : s ∈ P.Z c z) : P.four c z s ≠ s :=
  fun h => P.one c z s hs (by change P.four c z s ∈ P.Z c z; rw [h]; exact hs)
theorem h₄ (c : W) (z : R c) (s : S) (hs : s ∈ P.Z c z) : P.four c z (P.four c z s) = s :=
  P.h4 c z s (P.sub c z hs)

theorem phase_mem (c : W) (z : R c) (s : S) (hs : s ∈ P.G c z) (k : ℤ) :
    sheets (P.a c z) (P.b c z) s k ∈ P.G c z := by
  have ha := P.ga c z
  have hb := P.gb c z
  unfold sheets
  split_ifs <;> repeat first | exact hs | apply ha | apply hb

theorem only (c : W) (z : R c) {x : Plane} (hx : x ∈ region l) (hz : P.ht c z x ∈ span)
    (o : C) (ho : l o x = 0) : o = P.α c z ∨ o = P.β c z := by
  by_contra! h
  obtain ⟨u,hu,he⟩ := (P.strip c z).cover x hx hz
  have h1 := (P.strip c z).rest _ hz u hu o h.1 h.2
  rw [← he,ho] at h1
  exact lt_irrefl _ h1

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] (D : Regular l) (T : Laws l t)

theorem test_change (c : W) (z : R c) {x : Plane} (hx : x ∈ region l)
    (hz : P.ht c z x ∈ span) {i j : C → Bool} (hd : ∀ o, i o ≠ j o → l o x = 0)
    (U : S → Prop) (ha : ∀ s, U (P.a c z s) = U s) (hb : ∀ s, U (P.b c z s) = U s)
    (s : S) : U (change T.action i j s) = U s := by
  apply change_keep T
  intro o ho
  rcases P.only c z hx hz o (hd o ho) with rfl|rfl
  · exact ha
  · exact hb

include T in
theorem same_a (c : W) (z : R c) (s : S) : (P.a c z s ∈ P.G c z) = (s ∈ P.G c z) := by
  apply propext
  refine ⟨fun hs => ?_,P.ga c z s⟩
  have h := P.ga c z _ hs
  rwa [show t (P.α c z) (P.a c z s) = s from T.inv _ s] at h

include T in
theorem same_b (c : W) (z : R c) (s : S) : (P.b c z s ∈ P.G c z) = (s ∈ P.G c z) := by
  apply propext
  refine ⟨fun hs => ?_,P.gb c z s⟩
  have h := P.gb c z _ hs
  rwa [show t (P.β c z) (P.b c z s) = s from T.inv _ s] at h

theorem separate (c : W) (z w : R c) (x : Plane) (hx : x ∈ region l)
    (hz : P.ht c z x ∈ span) (hw : P.ht c w x ∈ span)
    (s : S) (hs : s ∈ P.Z c z) (u : S) (hu : u ∈ P.Z c w)
    (n m : ℤ) (i j : C → Bool) (hd : ∀ o, i o ≠ j o → l o x = 0)
    (he : change T.action i j (sheets (P.a c z) (P.b c z) s n) =
      sheets (P.a c w) (P.b c w) u m) : z = w := by
  apply P.sep c z w x hx hz hw _ _ (P.phase_mem c w _ (P.sub c w hu) m)
  rw [← he]
  have hj := P.test_change T c z hx hz hd (fun s => s ∈ P.G c z) (P.same_a T c z) (P.same_b T c z)
    (sheets (P.a c z) (P.b c z) s n)
  exact Eq.mpr hj (P.phase_mem c z _ (P.sub c z hs) n)

variable [Finite S] [∀ c, Finite (R c)]

def ribbons (c : W) : Ribbons D T :=
  startRibbons D T (P.strip c) (P.Z c) (P.h₂ c) (P.h₄ c) (P.separate T c) (P.one c)

include T in
theorem crossing (c : W) : Crossing l t (P.α c) (P.β c) (P.ht c)
    (fun j : P.J c => j.1.1) (fun j => j.1.2.1) (fun j => j.1.2.2) (P.e c) (P.ρ c) :=
  start_crossing (P.strip c) (P.h₄ c)
    (fun a => reps_all (T.inv _) (T.inv _) (P.sub c a) (P.ga c a) (P.gb c a)
      (P.h4 c a) (P.someZ c a))
    (P.u c) (P.ui c) (P.mem_u c) (P.edge c) (P.inv c)
    (fun a s hs n => P.flat c a _ (P.phase_mem c a s (P.sub c a hs) n))
    (fun a s hs => P.outer c a s (P.sub c a hs))
    (fun a s hs => P.inner c a s (P.sub c a hs))
    (fun a s hs => P.core c a s (P.sub c a hs)) (P.loc c)

theorem carrier (c d : W) :
    ∃ (f : P.J c → P.J c) (b : P.J c → Bool), rel c d →
      (∀ v, (f v).1.1 = v.1.1) ∧ (∀ v, (f v).1.2.1 = v.1.2.1) ∧
      (∀ v, f (P.e c v) = P.e c (f v)) ∧ (∀ v, b (P.e c v) = b v) ∧
      ∀ v n, ∀ x ∈ region l, P.ht c v.1.1 x ∈ Set.Icc 8 9 →
        P.ρ d (sheets (P.a c v.1.1) (P.b c v.1.1) v.1.2.2 n) x =
          sheets (P.a c v.1.1) (P.b c v.1.1) (f v).1.2.2 (n + if b v then 4 else 0) := by
  by_cases h : rel c d
  · obtain ⟨f,b,h1⟩ := start_carried (P.strip c) (P.sub c) (P.h4 c) (P.someZ c) (P.u c)
      (P.mem_u c) (P.uz c) (P.uc c) (P.w c d)
      (fun a s hs => P.wg c d h a s (P.sub c a hs)) (fun a s _ => P.uw c d h a s)
      (P.edge d) (fun a s hs n x hx y hy hz he =>
        (P.val c d h a _ x hx hz).trans (P.val c d h a _ y hy (by rwa [he])).symm)
      (fun a s _ => P.val c d h a s)
    exact ⟨f,b,fun _ => h1⟩
  exact ⟨id,fun _ => false,fun he => (h he).elim⟩

end
end Helper6.Walls.Pattern

namespace Helper6.Walls.Pattern
open OMA.S_mo_8724 Helper6.Polygon Helper6.Chart Helper6.Ribbon Filter Topology Complex
open scoped Manifold ContDiff
noncomputable section
variable {W C S : Type} {l : C → Plane → ℝ} {t : C → S → S}
  {rel : W → W → Prop} {R : W → Type} (P : Pattern l t rel R)

/-- The initial sheet and a phase on the strip have the same invariants. -/
def Reached (c : W) (z : R c) (u s : S) : Prop :=
  ∀ U : S → Prop, (∀ v, U (P.a c z v) = U v) → (∀ v, U (P.b c z v) = U v) → U s = U u

variable [Fintype C] [TopologicalSpace S] [DiscreteTopology S] [Finite S] [Finite W]
  [∀ c, Finite (R c)] (D : Regular l) (T : Laws l t)

abbrev L (W : Type) [Finite W] (T : Laws l t) := bit_laws (W := W) T

include T in
theorem reached_mem {c : W} {z : R c} {u s : S} (hu : u ∈ P.G c z)
    (hs : P.Reached c z u s) : s ∈ P.G c z :=
  Eq.mpr (hs (fun v => v ∈ P.G c z) (P.same_a T c z) (P.same_b T c z)) hu

def Moves (c : W) (h : (D.surface (L W T)).Carrier ≃ₜ (D.surface (L W T)).Carrier) : Prop :=
  ∀ (i : C → Bool) (s : S) (v : W → Bool) (x : region l),
    h (D.place (L W T) i (s,v) x) = D.place (L W T) i (P.ρ c s x.1,flip c v) x ∨
    ∃ (z : R c) (u : S) (j : C → Bool) (s' : S) (x' : region l),
      u ∈ P.Z c z ∧ P.ht c z x.val ∈ Set.Icc 8 9 ∧ P.ht c z x'.val ∈ Set.Icc 8 9 ∧
      P.Reached c z u s ∧ P.Reached c z (P.u c z u) s' ∧
      h (D.place (L W T) i (s,v) x) = D.place (L W T) j (s',flip c v) x'

theorem phase_reach (c : W) (z : R c) (s : S) (n : ℤ) :
    P.Reached c z s (sheets (P.a c z) (P.b c z) s n) :=
  fun _ ha hb => sheets_keep ha hb s n

theorem reading (c : W) (j : P.J c) (v : W → Bool) {y : ℂ} (hy : y ∈ Ribbon.band) :
    ∃ (i : C → Bool) (s : S) (x : region l),
      P.ht c j.1.1 x.val ∈ Set.Icc 8 9 ∧ P.Reached c j.1.1 j.1.2.2 s ∧
      ((((P.ribbons D T c).bits W).frame.E (j,v)).symm y) = D.place (L W T) i (s,v) x := by
  obtain ⟨k,x,hx,hr⟩ := lift_tile D (L W T) (P.strip c j.1.1) (band_sub hy)
  have he := (hr j.1.2.1 (j.1.2.2,v) (bit_four (P.h₄ c _ _ j.2.2.2) v)).1
  refine ⟨signs (P.α c j.1.1) (P.β c j.1.1) j.1.2.1 k,_,x,?_,P.phase_reach c j.1.1 j.1.2.2 k,?_⟩
  · rw [hx]; exact hy
  · unfold L at he
    rw [bit_sheets] at he
    exact he

theorem moves_of (c : W)
    (h : (D.surface (L W T)).Carrier ≃ₜ (D.surface (L W T)).Carrier)
    (hi : ∀ (j : P.J c) v, ∀ y ∈ annulus, h ((((P.ribbons D T c).bits W).frame.E (j,v)).symm y) =
      (((P.ribbons D T c).bits W).frame.E (P.e c j,flip c v)).symm (rot (bitSign c v) y))
    (ho : ∀ i s v x, D.place (L W T) i (s,v) x ∉ locus ((P.ribbons D T c).bits W).frame →
      h (D.place (L W T) i (s,v) x) = D.place (L W T) i (P.ρ c s x.1,flip c v) x) :
    P.Moves D T c h := by
  intro i s v x
  by_cases hx : D.place (L W T) i (s,v) x ∈ locus ((P.ribbons D T c).bits W).frame
  · right
    obtain ⟨⟨j,w⟩,y,hy,he⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i₀,s₀,x₀,hx₀,hreach,he₀⟩ := P.reading D T c j w hy
    obtain ⟨i₁,s₁,x₁,hx₁,hreach',he₁⟩ := P.reading D T c (P.e c j) (flip c w)
      ((band_rot (bitSign c w) y).mpr hy)
    have hplace := he₀.symm.trans he
    obtain ⟨heq,hed,hch⟩ := (D.place_eq (L W T)).mp hplace
    subst x₀
    unfold L at hch
    rw [bit_change] at hch
    obtain ⟨h1,h2⟩ := Prod.mk.inj hch
    change w = v at h2
    subst w
    refine ⟨j.1.1,j.1.2.2,i₁,s₁,x₁,j.2.2.2,hx₀,hx₁,?_,hreach',?_⟩
    · intro U ha hb
      change change T.action i₀ i s₀ = s at h1
      rw [← h1]
      exact (P.test_change T c _ x.property
        ⟨lt_of_lt_of_le (by norm_num) hx₀.1,lt_of_le_of_lt hx₀.2 (by norm_num)⟩
        hed U ha hb s₀).trans (hreach U ha hb)
    · exact (congrArg h he.symm).trans ((hi j v y (band_sub hy)).trans he₁)
  exact .inl (ho i s v x hx)

theorem realize :
    ∃ h : W → (D.surface (L W T)).Carrier ≃ₜ (D.surface (L W T)).Carrier,
      (∀ c, h c * h c = 1) ∧ (∀ c d, rel c d → Commute (h c) (h d)) ∧
      (∀ c, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (h c)) ∧
      ∀ c, P.Moves D T c (h c) := by
  classical
  choose f b hb using P.carrier
  obtain ⟨h,hi,hc,hs,_,hin,hout⟩ :=
    walls (P.ribbons D T) rel P.symm P.ne P.e P.ρ (P.crossing T)
      P.commute P.apart f b (fun c d e => (hb c d e).1) (fun c d e => (hb c d e).2.1)
      (fun c d e => (hb c d e).2.2.1) (fun c d e => (hb c d e).2.2.2.1)
      (fun c d e => (hb c d e).2.2.2.2)
  exact ⟨h,hi,hc,hs,fun c => P.moves_of D T c (h c) (hin c) (hout c)⟩

end
end Helper6.Walls.Pattern

namespace Helper6.Twin
open OMA.S_mo_8724.TopH Finset
noncomputable section
variable {n : ℕ} {W Y F : Type} [Fintype W] [TopologicalSpace Y] [TopologicalSpace F]
  {V : C(Y × F, Dl n)} {h : W → F ≃ₜ F}

/-- Only one active involution at a time changes the displayed simplex coordinates. -/
structure Blend (V : C(Y × F, Dl n)) (h : W → F ≃ₜ F) where
  w : W → C(Y,ℝ)
  pos : ∀ c y, 0 ≤ w c y
  le : ∀ c y, w c y ≤ 1
  sq : ∀ c x, h c (h c x) = x
  comm : ∀ y c e, w c y ≠ 0 → w e y ≠ 0 → ∀ x, h c (h e x) = h e (h c x)
  only : ∀ y x c e, w c y ≠ 0 → w e y ≠ 0 →
    V (y,h c x) ≠ V (y,x) → V (y,h e x) ≠ V (y,x) → c = e

namespace Blend
variable (B : Blend V h) {x : F} {y : Y} {c : W}

def Changes (c : W) (y : Y) (x : F) := B.w c y ≠ 0 ∧ V (y,h c x) ≠ V (y,x)

def val (p : Y × F) : Fin (n+1) → ℝ :=
  (V p).val + ∑ c, B.w c p.1 • ((V (p.1,h c p.2)).val - (V p).val)

theorem cont : Continuous B.val := by
  have hv : Continuous (fun p => (V p).val) := continuous_subtype_val.comp V.continuous
  unfold val
  refine hv.add (continuous_finsetSum _ fun c _ => ?_)
  exact ((B.w c).continuous.comp continuous_fst).smul
    ((hv.comp (continuous_fst.prodMk ((h c).continuous.comp continuous_snd))).sub hv)

theorem same (he : ∀ c, ¬B.Changes c y x) : B.val (y,x) = (V (y,x)).val := by
  unfold val
  rw [Finset.sum_eq_zero, add_zero]
  intro c _
  by_cases hw : B.w c y = 0
  · simp [hw]
  have hv := not_ne_iff.mp (fun hv => he c ⟨hw,hv⟩)
  simp [hv]

theorem one (hc : B.Changes c y x) :
    B.val (y,x) = (1-B.w c y) • (V (y,x)).val + B.w c y • (V (y,h c x)).val := by
  classical
  unfold val
  rw [sum_eq_single c]
  · dsimp only; module
  · intro e _ he
    by_cases hw : B.w e y = 0
    · simp [hw]
    have hv := not_ne_iff.mp (fun hv => he (B.only y x e c hw hc.1 hv hc.2))
    simp [hv]
  · simp

theorem mem (p : Y × F) : B.val p ∈ stdSimplex ℝ (Fin (n+1)) := by
  obtain ⟨y,x⟩ := p
  by_cases he : ∃ c, B.Changes c y x
  · obtain ⟨c,hc⟩ := he
    rw [B.one hc]
    exact convex_stdSimplex ℝ _ (V (y,x)).2 (V (y,h c x)).2
      (sub_nonneg.mpr (B.le c y)) (B.pos c y) (by ring)
  · rw [B.same (not_exists.mp he)]
    exact (V (y,x)).2

def map : C(Y × F, Dl n) := ⟨fun p => ⟨B.val p,B.mem p⟩,B.cont.subtype_mk _⟩

theorem unchanged (he : ∀ c, ¬B.Changes c y x) : B.map (y,x) = V (y,x) :=
  Subtype.ext (B.same he)

theorem face (hc : B.Changes c y x) {L : Face n} (h1 : OnFace L (V (y,x)))
    (h2 : OnFace L (V (y,h c x))) : OnFace L (B.map (y,x)) := by
  intro i hi
  change B.val (y,x) i = 0
  rw [B.one hc]
  simp [h1 i hi,h2 i hi]

theorem across_eq {e : W} (hw : B.w c y ≠ 0) (hw' : B.w e y ≠ 0)
    (he : V (y,h c x) = V (y,x)) (hx : V (y,h e x) ≠ V (y,x)) :
    V (y,h e (h c x)) = V (y,h e x) := by
  have h1 : V (y,h e (h e x)) ≠ V (y,h e x) := by rw [B.sq]; exact Ne.symm hx
  rw [← B.comm _ _ _ hw hw']
  by_contra hh
  have ec := B.only _ _ c e hw hw' hh h1
  subst e
  exact hx he

theorem invariant (hw : B.w c y = 1/2) (x : F) : B.map (y,h c x) = B.map (y,x) := by
  have hw' : B.w c y ≠ 0 := by rw [hw]; norm_num
  by_cases he : V (y,h c x) = V (y,x)
  · apply Subtype.ext
    change B.val (y,h c x) = B.val (y,x)
    unfold val
    dsimp only
    rw [he]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hw₁ : B.w e y = 0
    · simp [hw₁]
    have hv : V (y,h e (h c x)) = V (y,h e x) := by
      by_cases hx : V (y,h e x) = V (y,x)
      · by_cases hx' : V (y,h e (h c x)) = V (y,h c x)
        · rw [hx',he,hx]
        have h1 := B.across_eq hw' hw₁ (x := h c x) (by rw [B.sq,he]) hx'
        rw [B.sq] at h1
        exact h1.symm
      · exact B.across_eq hw' hw₁ he hx
    rw [hv]
  · have he' : V (y,h c (h c x)) ≠ V (y,h c x) := by rw [B.sq]; exact Ne.symm he
    apply Subtype.ext
    change B.val (y,h c x) = B.val (y,x)
    rw [B.one (c := c) ⟨hw',he'⟩,B.one (c := c) ⟨hw',he⟩,B.sq,hw]
    module

end Blend
end
end Helper6.Twin

namespace Helper6.Twin
open OMA.S_mo_8724.TopH Helper2.Large Filter Topology
noncomputable section
variable {n : ℕ} {τ r η δ : ℝ} {P : Plan n δ τ r} {c e : CutWall n}

structure Narrow (P : Plan n δ τ r) (η : ℝ) : Prop where
  fine : Fine n τ r η
  small : η < δ
  bound : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ)^2) ≤ 1
  collar : ∀ (c : CutWall n) (A : Route c) (z : Tile n δ τ),
    ell δ z.val.1 c.1 < η → A.Near r η z.val.2 → OnFace (A.T fine.base) (P.map z)

theorem narrow_exists [CompactSpace (Tile n δ τ)] (P : Plan n δ τ r)
    (h : Scale n τ r) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ)^2) ≤ 1) : ∃ η, Narrow P η := by
  have HH : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ (c : CutWall n) (A : Route c) (z : Tile n δ τ),
      ell δ z.val.1 c.1 < η → A.Near r η z.val.2 → OnFace (A.T h) (P.map z) := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun A => ?_
    have he : Continuous (fun z : ℝ × Tile n δ τ => ell δ z.2.val.1 c.1) := by
      unfold ell lam
      fun_prop
    have hg : Continuous (fun z : ℝ × Tile n δ τ => |A.gap r z.2.val.2|) :=
      (A.cont r).abs.comp (by fun_prop)
    have H : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ z ∈ (Set.univ : Set (Tile n δ τ)),
        ell δ z.val.1 c.1 < η → A.Near r η z.val.2 → OnFace (A.T h) (P.map z) := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro z _
      by_cases h1 : ell δ z.val.1 c.1 = 0
      · by_cases h2 : A.gap r z.val.2 = 0
        · have hl : TileFaces r z (A.T h).val :=
            .inr (.inr ⟨c,h1,(Route.middle h z.2.panel h2).1⟩)
          filter_upwards [(continuousAt_snd (p := ((0:ℝ),z))).eventually (P.collar z _ hl)]
            with u hu _ _
          exact hu
        have h3 := abs_pos.mpr h2
        filter_upwards [(isOpen_lt continuous_fst hg).eventually_mem (x := ((0:ℝ),z)) h3]
          with u hu _ hu'
        exact (lt_asymm hu hu').elim
      · have h3 := lt_of_le_of_ne (z.2.base _ c.property) (Ne.symm h1)
        filter_upwards [(isOpen_lt continuous_fst he).eventually_mem (x := ((0:ℝ),z)) h3]
          with u hu hu' _
        exact (lt_asymm hu hu').elim
    exact H.mono fun _ h' z => h' z (Set.mem_univ z)
  obtain ⟨η,hf,hlt,hc⟩ := ((fine_small h).and
    (((gt_mem_nhds hδ).and HH).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η,hf,hlt,hb,hc⟩

namespace Narrow
variable (N : Narrow P η)

def w {η : ℝ} (c : CutWall n) : C(Chamber n δ,ℝ) :=
  ⟨fun y => max 0 ((η - ell δ y.val c.1) / (2*η)),by unfold ell lam; fun_prop⟩

include N
theorem compar (y : Chamber n δ) (hc : ell δ y.val c.1 < η) (he : ell δ y.val e.1 < η) :
    Comparable c e :=
  near_nested (N.fine.ht.trans N.small) N.bound y.2.1 (fun d hd => y.2.2 ⟨d,hd⟩)
    c.2 e.2 (by linarith [N.small])

theorem w_pos (c : CutWall n) (y : Chamber n δ) : 0 ≤ w (η := η) c y := le_max_left _ _
theorem w_le (c : CutWall n) (y : Chamber n δ) : w (η := η) c y ≤ 1 := by
  have hη := N.fine.ht
  exact max_le zero_le_one ((div_le_iff₀ (by positivity : 0 < 2*η)).mpr
    (by linarith [y.2.2 c]))
theorem w_lt (y : Chamber n δ) (h : w (η := η) c y ≠ 0) : ell δ y.val c.1 < η := by
  have hη := N.fine.ht
  by_contra! he
  exact h (max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by positivity)))
theorem wall (y : Chamber n δ) (h : ell δ y.val c.1 = 0) : w (η := η) c y = 1/2 := by
  have hη := N.fine.ht
  change max 0 ((η - ell δ y.val c.1)/(2*η)) = 1/2
  rw [h,sub_zero,max_eq_right (by positivity)]
  field_simp

end Narrow
end
end Helper6.Twin

namespace Helper6.Twin.Board
open OMA.S_mo_8724.TopH Big Helper6.Polygon Helper6.Bent Helper6.Chart Helper2.Large Filter Topology
noncomputable section
variable {n m : ℕ} {S X F : Type} [TopologicalSpace X] [Nonempty S] {d : Sheets n S X}
  {δ τ r η : ℝ} {c e : CutWall n} {s : State d} {x : Plane}
  {D : Board d m τ r η} {H : D.All} [TopologicalSpace F]

theorem on_mono {L K : Face n} {p : Dl n} (h : L ≤ K) (hp : OnFace L p) : OnFace K p :=
  fun i hi => hp i (fun he => hi (h he))

theorem step_cell {L K : Face n} (h : L ≤ K) {p : Dl n} (hp : OnFace L p) (s : State d) :
    d.cell (shift K s).p p = d.cell s.p p := (d.agree K s.p p (on_mono h hp)).symm

namespace Bar
variable (z : D.Bar c) (H : D.All)
def phase (u s : State d) : Prop :=
  ∀ U : State d → Prop, (∀ v, U (D.t (z.α H) v) = U v) →
    (∀ v, U (D.t (z.β H) v) = U v) → U s = U u

theorem a_cell {p : Dl n} (hp : OnFace z.T p) (s : State d) (hs : s ∈ z.G) :
    d.cell (D.t (z.α H) s).p p = d.cell s.p p := by
  rw [z.actA H,west_active hs.1]
  have h1 : z.T ≤ pair z.T z.K s.j := by cases s.j; exact z.path.tk D.h; exact le_rfl
  exact (d.agree _ s.p p (on_mono h1 hp)).symm

theorem b_cell {p : Dl n} (hp : OnFace z.T p) (s : State d) (hs : s ∈ z.G) :
    d.cell (D.t (z.β H) s).p p = d.cell s.p p := by
  rw [z.actB H,east_active hs.2]
  exact (d.agree _ s.p p (on_mono (z.path.tk D.h) hp)).symm

theorem on_edge {p : Dl n} (hp : OnFace z.T p) {x : Plane} (hx : x ∈ region D.l)
    (hz : z.ht H x ∈ Set.Icc 8 9) {o : Bent.Edge n m} (ho : D.l o x = 0)
    (s : State d) (hs : s ∈ z.G) : d.cell (D.t o s).p p = d.cell s.p p := by
  by_cases h1 : o = z.α H
  · rw [h1]; exact z.a_cell H hp s hs
  by_cases h2 : o = z.β H
  · rw [h2]; exact z.b_cell H hp s hs
  have h3 : z.ht H x ∈ span := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  obtain ⟨u,hu,he⟩ := (z.strip H).cover _ hx h3
  have h4 := (z.strip H).rest _ h3 _ hu o h1 h2
  rw [← he,ho] at h4
  exact (lt_irrefl _ h4).elim

theorem phase_cell {u s : State d} (hu : u ∈ z.G) (hs : z.phase H u s) :
    s ∈ z.G ∧ ∀ p, OnFace z.T p → d.cell s.p p = d.cell u.p p := by
  let U (v : State d) := v ∈ z.G ∧ ∀ p, OnFace z.T p → d.cell v.p p = d.cell u.p p
  have stable (o : Bent.Edge n m) (hg : ∀ v ∈ z.G, D.t o v ∈ z.G)
      (hc : ∀ p, OnFace z.T p → ∀ v ∈ z.G, d.cell (D.t o v).p p = d.cell v.p p) :
      ∀ v, U (D.t o v) = U v := by
    have hh : ∀ v, U v → U (D.t o v) :=
      fun v hv => ⟨hg _ hv.1,fun p hp => (hc _ hp _ hv.1).trans (hv.2 p hp)⟩
    exact fun v => propext ⟨fun hv => by simpa only [D.laws.inv o v] using hh _ hv,hh v⟩
  have he := hs U (stable _ (z.ga H) (fun p hp => z.a_cell H hp))
    (stable _ (z.gb H) (fun p hp => z.b_cell H hp))
  exact Eq.mpr he ⟨hu,fun _ _ => rfl⟩

theorem parallel {u s s' : State d} (hu : u ∈ z.G)
    (hs : z.phase H u s) (hs' : z.phase H (z.out u) s') :
    s ∈ z.G ∧ s' ∈ z.G ∧ ∀ p, OnFace z.T p → d.cell s.p p = d.cell s'.p p := by
  obtain ⟨hg,hc⟩ := z.phase_cell H hu hs
  obtain ⟨hg',hc'⟩ := z.phase_cell H (z.g_out hu) hs'
  exact ⟨hg,hg',fun p hp => (hc _ hp).trans
    ((hc' _ hp).trans (step_cell (z.path.le_turn D.h true) hp u)).symm⟩
end Bar

abbrev Index (n m : ℕ) := Bent.Edge n m → Bool
abbrev Count (n : ℕ) := CutWall n → Bool

structure Stage (D : Board d m τ r η) (H : D.All) (F : Type) [TopologicalSpace F] where
  put : Index n m → State d → Count n → C(region D.l,F)
  surj : ∀ q, ∃ i s v x, put i s v x = q
  proj : C(F,region D.l)
  read : ∀ i s v x, proj (put i s v x) = x
  toggle : ∀ i s v x o, D.l o x.1 = 0 → put i s v x = put (Polygon.toggle i o) (D.t o s) v x
  h : CutWall n → F ≃ₜ F
  sq : ∀ c q, h c (h c q) = q
  comm : ∀ c e, Related c e → ∀ q, h c (h e q) = h e (h c q)
  move : ∀ c i s v x,
    h c (put i s v x) = put i (D.rho H c s x.1) (Walls.flip c v) x ∨
    ∃ (z : D.Bar c) (u : State d) (j : Index n m) (s' : State d) (x' : region D.l),
      u ∈ z.G ∧ z.ht H x.val ∈ Set.Icc 8 9 ∧ z.ht H x'.val ∈ Set.Icc 8 9 ∧
      z.phase H u s ∧ z.phase H (z.out u) s' ∧
      h c (put i s v x) = put j s' (Walls.flip c v) x'

namespace Stage
variable (B : D.Stage H F) {P : Plan n δ τ r} (N : Narrow P η)

def old (P : Plan n δ τ r) : C(Chamber n δ × F,Dl n) :=
  ⟨fun u => P.map (tileOf u.1 (D.bend.symm (B.proj u.2))),
    P.map.continuous.comp (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (D.bend.symm.continuous.comp
        (B.proj.continuous.comp continuous_snd)))) _)⟩

theorem old_put (P : Plan n δ τ r) (y : Chamber n δ) (i s v x) :
    B.old P (y,B.put i s v x) = P.map (tileOf y (D.bend.symm x)) := by
  change P.map (tileOf y (D.bend.symm (B.proj (B.put i s v x)))) = _
  rw [B.read]

theorem changed {P : Plan n δ τ r} (y : Chamber n δ) (i s v x)
    (he : B.old P (y,B.h c (B.put i s v x)) ≠ B.old P (y,B.put i s v x)) :
    ∃ z : D.Bar c, s ∈ z.G ∧ z.ht H x.val ∈ Set.Icc 8 9 ∧
      z.ht H (B.proj (B.h c (B.put i s v x))).val ∈ Set.Icc 8 9 := by
  rcases B.move c i s v x with h|⟨z,u,j,s',x',hu,hz,hz',hs,hs',hh⟩
  · exact (he (by rw [h,B.old_put,B.old_put])).elim
  rw [hh,B.read]
  exact ⟨z,(z.phase_cell H hu hs).1,hz,hz'⟩

def average (N : Narrow P η) : Blend (B.old P) B.h where
  w := Narrow.w (η := η)
  pos := N.w_pos
  le := N.w_le
  sq := B.sq
  comm y c e hw hw' q := by
    by_cases h : c = e
    · rw [h]
    exact B.comm c e ⟨h,N.compar y (N.w_lt y hw) (N.w_lt y hw')⟩ q
  only y q c e hw hw' hc he := by
    obtain ⟨i,s,v,x,rfl⟩ := B.surj q
    obtain ⟨z,_,hz,_⟩ := B.changed y i s v x hc
    obtain ⟨z',_,hz',_⟩ := B.changed y i s v x he
    by_contra h
    exact D.cores H ⟨h,N.compar y (N.w_lt y hw) (N.w_lt y hw')⟩ z z' x.property hz hz'

abbrev V (N : Narrow P η) := (B.average N).map

theorem on_core (N : Narrow P η) (y : Chamber n δ) (q : F)
    (z : D.Bar c) (hw : ell δ y.val c.1 < η)
    (hz : z.ht H (B.proj q).val ∈ Set.Icc 8 9) : OnFace z.T (B.old P (y,q)) :=
  N.collar c z.path (tileOf y (D.bend.symm (B.proj q))) hw
    (z.near_core H (B.proj q).property hz)

theorem change_face (N : Narrow P η) (y : Chamber n δ) (i s v x)
    (hc : (B.average N).Changes c y (B.put i s v x)) :
    ∃ z : D.Bar c, s ∈ z.G ∧ z.ht H x.val ∈ Set.Icc 8 9 ∧
      OnFace z.T (B.old P (y,B.put i s v x)) ∧ OnFace z.T (B.V N (y,B.put i s v x)) := by
  obtain ⟨z,hg,hz,hz'⟩ := B.changed _ _ _ _ _ hc.2
  have hw := N.w_lt y (c := c) hc.1
  have h1 := B.on_core N y (B.put i s v x) z hw (by rwa [B.read])
  exact ⟨z,hg,hz,h1,(B.average N).face hc h1 (B.on_core N y _ z hw hz')⟩

end Stage
end
end Helper6.Twin.Board

namespace Helper6.Twin.Board.Stage
open OMA.S_mo_8724.TopH Big Helper6.Polygon Helper6.Bent Helper6.Chart Helper2.Large Filter Topology
noncomputable section

variable {n m : ℕ} {S X F : Type} [TopologicalSpace X] [Nonempty S] {d : Sheets n S X}
  {δ τ r η : ℝ} {c e : CutWall n} {D : Board d m τ r η} {H : D.All} [TopologicalSpace F]
  (B : D.Stage H F) {P : Plan n δ τ r} (N : Narrow P η)

def paint (i : Index n m) (s : State d) (v : Count n) : C(Chamber n δ × region D.l,X) :=
  ⟨fun p => d.cell s.p (B.V N (p.1,B.put i s v p.2)),
    (d.cell s.p).continuous.comp ((B.V N).continuous.comp
      (continuous_fst.prodMk ((B.put i s v).continuous.comp continuous_snd)))⟩

theorem edge_eq (i : Index n m) (s : State d) (v : Count n)
    (y : Chamber n δ) (x : region D.l) (o : Bent.Edge n m) (ho : D.l o x.val = 0) :
    B.paint N i s v (y,x) = B.paint N (Polygon.toggle i o) (D.t o s) v (y,x) := by
  change d.cell _ (B.V N (y,B.put i s v x)) =
    d.cell _ (B.V N (y,B.put (Polygon.toggle i o) (D.t o s) v x))
  rw [← B.toggle i s v x o ho]
  by_cases hc : ∃ c, (B.average N).Changes c y (B.put i s v x)
  · obtain ⟨c,hc⟩ := hc
    obtain ⟨z,hg,hz,_,hf⟩ := B.change_face N y i s v x hc
    exact (z.on_edge H hf x.property hz ho s hg).symm
  · unfold V
    rw [(B.average N).unchanged (not_exists.mp hc),B.old_put]
    refine (D.gate.cell o s _ ?_).symm
    apply (P.collar _ _ ?_).self_of_nhds
    rcases D.orig_edge x.property ho with ⟨a,j,rfl,ha⟩|⟨f,hf,hf',he⟩
    · exact .inl ⟨a,ha,rfl⟩
    · exact .inr (.inl ⟨f,hf,hf',he⟩)

theorem wall_face (i : Index n m) (s : State d) (v : Count n)
    (y : Chamber n δ) (x : region D.l) (hy : ell δ y.val c.1 = 0) :
    OnFace (D.pick H c s x.val) (B.V N (y,B.put i s v x)) := by
  have hw : ell δ y.val c.1 < η := hy.symm ▸ N.fine.ht
  by_cases hc : ∃ e, (B.average N).Changes e y (B.put i s v x)
  · obtain ⟨e,hc⟩ := hc
    obtain ⟨z,hg,hz,_,hf⟩ := B.change_face N y i s v x hc
    have hn := z.near_core H x.property hz
    by_cases he : e = c
    · subst e
      rw [D.pick_near H x.property hn]
      exact on_mono (z.path.le_turn D.h _) hf
    have hrel : Related e c := ⟨he,N.compar y (N.w_lt y hc.1) hw⟩
    rw [D.pick_other H x.property hn hrel]
    exact on_mono (z.path.other_comp D.fine hrel).1 hf
  · unfold V
    rw [(B.average N).unchanged (not_exists.mp hc),B.old_put]
    by_cases hn : ∃ A : Route c, A.Near r η (D.back x.val)
    · obtain ⟨A,ha⟩ := hn
      rw [D.pick_near H x.property ha]
      exact on_mono (A.le_turn _ _) (N.collar c A _ hw ha)
    rw [D.pick_away H x.property hn]
    have ht : TileFaces r (tileOf y (D.bend.symm x))
        (label D.h c (D.back x.val) (D.panel x.property)).val :=
      .inr (.inr ⟨c,hy,fits_label D.h c (D.panel x.property)⟩)
    exact (P.collar _ _ ht).self_of_nhds

theorem wall_core (i : Index n m) (s : State d) (v : Count n)
    (y : Chamber n δ) (x : region D.l) (hy : ell δ y.val c.1 = 0) (z : D.Bar c)
    (hz : z.ht H x.val ∈ Set.Icc 8 9)
    (hz' : z.ht H (B.proj (B.h c (B.put i s v x))).val ∈ Set.Icc 8 9) :
    OnFace z.T (B.V N (y,B.put i s v x)) := by
  have hw : ell δ y.val c.1 < η := hy.symm ▸ N.fine.ht
  have h1 := B.on_core N y (B.put i s v x) z hw (by rwa [B.read])
  by_cases hc : ∃ e, (B.average N).Changes e y (B.put i s v x)
  · obtain ⟨e,hc⟩ := hc
    have he : e = c := by
      by_contra he
      obtain ⟨z',_,h',_⟩ := B.changed _ _ _ _ _ hc.2
      exact D.cores H ⟨he,N.compar y (N.w_lt y hc.1) hw⟩ z' z x.property h' hz
    subst e
    exact (B.average N).face hc h1 (B.on_core N y _ z hw hz')
  · unfold V
    rw [(B.average N).unchanged (not_exists.mp hc)]
    exact h1

theorem wall_eq (i : Index n m) (s : State d) (v : Count n)
    (y : Chamber n δ) (x : region D.l) (hy : ell δ y.val c.1 = 0) :
    ∃ j u x', B.h c (B.put i s v x) = B.put j u (Walls.flip c v) x' ∧
      B.paint N i s v (y,x) = B.paint N j u (Walls.flip c v) (y,x') := by
  have hV : B.V N (y,B.h c (B.put i s v x)) = B.V N (y,B.put i s v x) :=
    (B.average N).invariant (N.wall y hy) _
  rcases B.move c i s v x with h|⟨z,u,j,s',x',hu,hz,hz',hs,hs',hh⟩
  · refine ⟨_,_,_,h,?_⟩
    rw [h] at hV
    change d.cell _ (B.V N (y,B.put i s v x)) =
      d.cell _ (B.V N (y,B.put i (D.rho H c s x.val) (Walls.flip c v) x))
    rw [hV]
    exact d.agree _ _ _ (B.wall_face N i s v y x hy)
  · refine ⟨j,s',x',hh,?_⟩
    rw [hh] at hV
    change d.cell _ (B.V N (y,B.put i s v x)) =
      d.cell _ (B.V N (y,B.put j s' (Walls.flip c v) x'))
    rw [hV]
    exact (z.parallel H hu hs hs').2.2 _ (B.wall_core N i s v y x hy z hz (by rwa [hh,B.read]))

theorem boundary (i : Index n m) (s : State d) (v : Count n)
    (y : Chamber n δ) (x : region D.l) :
    B.V N (y,B.put i s v x) = P.map (tileOf y (D.bend.symm x)) ∨
      (∃ j, (P.map (tileOf y (D.bend.symm x))).val j = 0) ∧
      (∃ j, (B.V N (y,B.put i s v x)).val j = 0) := by
  by_cases hc : ∃ c, (B.average N).Changes c y (B.put i s v x)
  · obtain ⟨c,hc⟩ := hc
    obtain ⟨z,_,_,h1,h2⟩ := B.change_face N y i s v x hc
    have hi : ∃ j, j ∉ z.T.val := by
      by_contra! he
      exact z.T.2 (Finset.eq_univ_of_forall he)
    obtain ⟨j,hj⟩ := hi
    rw [B.old_put] at h1
    exact .inr ⟨⟨j,h1 j hj⟩,⟨j,h2 j hj⟩⟩
  · left; unfold V
    rw [(B.average N).unchanged (not_exists.mp hc),B.old_put]

end
end Helper6.Twin.Board.Stage

namespace Helper2.Along
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Filter Topology
noncomputable section
variable {n : ℕ} {X T Y S : Type} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace Y]

abbrev Value (X : Type) [TopologicalSpace X] (n : ℕ) := Set (Cn X n)

def germ (x : X) (a : Cn X n) : Value X n := {v | v-a ∈ Br X {x} n}

theorem germ_iff {x : X} {a b : Cn X n} : germ x a = germ x b ↔ a - b ∈ Br X {x} n := by
  constructor
  · intro h
    have ha : a ∈ germ x a := by simp [germ]
    exact (show a ∈ germ x b from h ▸ ha)
  · intro h
    ext v
    change v - a ∈ Br X {x} n ↔ v - b ∈ Br X {x} n
    constructor
    · intro hv
      have := Submodule.add_mem _ hv h
      rwa [sub_add_sub_cancel] at this
    · intro hv
      have := Submodule.sub_mem _ hv h
      rwa [sub_sub_sub_cancel_right] at this

/-- A locally constant choice of local homology class along a parametrized space. -/
def Field (f : T → X) (u : T → Value X n) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 (f x), ∃ z ∈ Zr X U n, ∀ᶠ y in 𝓝 x, u y = germ (f y) z

theorem Field.comp {f : T → X} {u : T → Value X n} (hu : Field f u)
    {p : Y → T} (hp : Continuous p) : Field (f ∘ p) (u ∘ p) := by
  intro x
  obtain ⟨U,hU,z,hz,he⟩ := hu (p x)
  exact ⟨U,hU,z,hz,hp.continuousAt.eventually he⟩

theorem Field.eq {f g : T → X} {u : T → Value X n} (hu : Field f u)
    (h : ∀ x, f x = g x) : Field g u := (funext h : f = g) ▸ hu

theorem Field.parts [TopologicalSpace S] [DiscreteTopology S] {f : S × T → X}
    {u : S × T → Value X n} (h : ∀ s, Field (fun t => f (s,t)) (fun t => u (s,t))) :
    Field f u := by
  rintro ⟨s,x⟩
  obtain ⟨U,hU,z,hz,he⟩ := h s x
  refine ⟨U,hU,z,hz,?_⟩
  have h1 : ∀ᶠ p in 𝓝 (s,x), p.1 = s :=
    (continuous_fst.continuousAt (x := (s,x))).preimage_mem_nhds
      (show ({s} : Set S) ∈ 𝓝 s by simp [nhds_discrete])
  filter_upwards [h1,continuousAt_snd.eventually he] with p hp he'
  obtain ⟨s',y⟩ := p
  change s' = s at hp
  subst s'
  exact he'

variable [T2Space X] (hn : 1 ≤ n) (hX : Chd X n)
include hn hX

theorem germ_local {x : X} {U V : Set X} (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 x)
    {a b : Cn X n} (ha : a ∈ Zr X U n) (hb : b ∈ Zr X V n) :
    ∀ᶠ y in 𝓝 x, germ x a = germ x b ↔ germ y a = germ y b := by
  filter_upwards [locally_constant hn hX (inter_mem hU hV)
    (sub_mem_Zr (Zr_anti Set.inter_subset_left ha) (Zr_anti Set.inter_subset_right hb))] with y hy
  exact germ_iff.trans (hy.trans germ_iff.symm)

theorem Field.agree {f g : T → X} (hf : Continuous f) {u v : T → Value X n}
    (hu : Field f u) (hv : Field g v) {A : Set T} (hA : IsPreconnected A)
    (hfg : ∀ x ∈ A, f x = g x) {p : T} (hp : p ∈ A) (he : u p = v p) :
    ∀ q ∈ A, u q = v q := by
  intro q hq
  let E := fun x => u x = v x
  refine (hA.induction₂' (fun a b => E a → E b) ?_ (fun _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁) hp hq) he
  intro x hx
  obtain ⟨U,hU,z,hz,hz'⟩ := hu x
  obtain ⟨V,hV,w,hw,hw'⟩ := hv x
  rw [← hfg x hx] at hV
  have h0 := (hf.continuousAt (x := x)).eventually (germ_local hn hX hU hV hz hw)
  filter_upwards [(h0.and (hz'.and hw')).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with y hy hy'
  have H : E x ↔ E y := by
    dsimp only [E]
    rw [hz'.self_of_nhds,hw'.self_of_nhds,hy.2.1,hy.2.2,← hfg x hx,← hfg y hy']
    exact hy.1
  exact ⟨H.mp,H.mpr⟩

theorem Field.descend [CompactSpace T] [T2Space Y] {f : Y → X} (hf : Continuous f)
    {p : T → Y} (hp : Continuous p) (hs : Function.Surjective p)
    {u : T → Value X n} (hu : Field (f ∘ p) u)
    (he : ∀ a b, p a = p b → u a = u b) :
    ∃ v : Y → Value X n, Field f v ∧ ∀ a, v (p a) = u a := by
  choose q hq using hs
  let v := u ∘ q
  have hv (a : T) : v (p a) = u a := he _ a (hq (p a))
  refine ⟨v,?_,hv⟩
  intro y
  obtain ⟨U,hU,z,hz,hz'⟩ := hu (q y)
  simp only [Function.comp_apply,hq] at hU
  refine ⟨U,hU,z,hz,?_⟩
  let G : Set T := {a | v (p a) = germ (f (p a)) z}
  have h1 : ∀ a, p a = y → a ∈ interior G := by
    intro a ha
    obtain ⟨V,hV,w,hw,hw'⟩ := hu a
    change V ∈ 𝓝 (f (p a)) at hV
    have h2 : germ (f (p a)) w = germ (f (p a)) z := by
      refine hw'.self_of_nhds.symm.trans ((he _ _ (ha.trans (hq y).symm)).trans ?_)
      simpa only [Function.comp_apply,hq,ha] using hz'.self_of_nhds
    have h3 := ((hf.comp hp).continuousAt (x := a)).eventually
      (germ_local hn hX hV (by rwa [ha] : U ∈ 𝓝 (f (p a))) hw hz)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h3,hw'] with b hb hb'
    exact (hv b).trans (hb'.trans (hb.mp h2))
  have h2 : y ∈ (p '' (interior G)ᶜ)ᶜ := by
    rintro ⟨a,ha,he⟩
    exact ha (h1 a he)
  filter_upwards [(hp.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds h2]
    with y' hy'
  obtain ⟨a,rfl⟩ := (show ∃ a, p a = y' from ⟨_,hq y'⟩)
  have ha : a ∈ interior G := by by_contra he; exact hy' ⟨a,he,rfl⟩
  exact (show a ∈ G from interior_subset ha)

omit hn hX in
theorem Field.orient {u : X → Value X n} (hu : Field id u) :
    ∃ o, OrientAt X n o ∧ ∀ x, u x = germ x (o x) := by
  choose U hU z hz he using hu
  refine ⟨z,fun x => ?_,fun x => (he x).self_of_nhds⟩
  let V := U x ∩ {y | u y = germ y (z x)}
  have hV : V ∈ 𝓝 x := inter_mem (hU x) (he x)
  refine ⟨V,hV,z x,Zr_anti Set.inter_subset_left (hz x),?_⟩
  intro y hy
  exact germ_iff.mp (hy.2.symm.trans (he y).self_of_nhds)

end
end Helper2.Along

namespace Helper2.Along
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Filter Topology
noncomputable section
variable {n : ℕ} {X T V : Type} [TopologicalSpace X] [TopologicalSpace T] [T2Space X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem tile_basis {c : T → V} (hc : IsEmbedding c) {M : Set V} (hM : Convex ℝ M)
    (hm : M ⊆ Set.range c) (p : T) (U : Set T) (hU : U ∈ 𝓝 p) :
    ∃ A : Set T, IsOpen A ∧ p ∈ A ∧ A ⊆ U ∧ IsPreconnected (A ∩ c ⁻¹' M) := by
  obtain ⟨r,hr,h⟩ := (hc.toIsInducing.basis_nhds Metric.nhds_basis_ball).mem_iff.mp hU
  refine ⟨c ⁻¹' Metric.ball (c p) r,Metric.isOpen_ball.preimage hc.continuous,
    Metric.mem_ball_self hr,h,?_⟩
  apply hc.toIsInducing.isPreconnected_image.mp
  rw [← Set.preimage_inter, Set.image_preimage_eq_of_subset (Set.inter_subset_right.trans hm)]
  exact ((convex_ball _ _).inter hM).isPreconnected

variable (hn : 1 ≤ n) (hX : Chd X n)
include hn hX

theorem extend_tile {f : T → X} (hf : Continuous f) {B : Set T} (hd : Dense B)
    (ht : ∀ p : T, ∀ U ∈ 𝓝 p, ∃ A : Set T, IsOpen A ∧ p ∈ A ∧ A ⊆ U ∧ IsPreconnected (A ∩ B))
    {A : Set X} {o : X → Cn X n} (ho : OrientOn A n o) (hm : ∀ q ∈ B, f q ∈ A) :
    ∃ u : T → Value X n, Field f u ∧ ∀ p, f p ∈ A → u p = germ (f p) (o (f p)) := by
  have step : ∀ p, ∃ (U : Set T), IsOpen U ∧ p ∈ U ∧
      ∃ (V : Set X), IsOpen V ∧ U ⊆ f ⁻¹' V ∧ ∃ z ∈ Zr X V n,
      ∀ q ∈ U ∩ B, germ (f q) z = germ (f q) (o (f q)) := by
    intro p
    obtain ⟨W,_,i,j,hi,hj,hp⟩ := hX (f p)
    obtain ⟨K,hK,hKp,_⟩ := Gd.exists hi hj hp isOpen_univ trivial
    obtain ⟨U,hU,hpU,hUK,hu⟩ := ht p (f ⁻¹' interior K)
      (hf.continuousAt.preimage_mem_nhds (interior_mem_nhds.mpr hKp))
    obtain ⟨q,hqU,hqB⟩ := hd.inter_open_nonempty U hU ⟨p,hpU⟩
    obtain ⟨V,hV,w,hw,hw'⟩ := ho _ (hm q hqB)
    have hv := mem_of_mem_nhds hV
    obtain ⟨z,hz,hez⟩ := hK.extend hn hi hj (interior_subset (hUK hqU))
      (Zr_anti (Set.singleton_subset_iff.mpr hv) hw)
    have hs : f '' (U ∩ B) ⊆ A := by rintro _ ⟨q,hq,rfl⟩; exact hm q hq.2
    have hsub : f '' (U ∩ B) ⊆ interior K := by rintro _ ⟨q,hq,rfl⟩; exact hUK hq.1
    have hO : OrientOn (f '' (U ∩ B)) n o := by
      intro x hx
      obtain ⟨L,hL,a,ha,ha'⟩ := ho x (hs hx)
      exact ⟨L,hL,a,ha,fun y hy => ha' _ ⟨hy.1,hs hy.2⟩⟩
    have hconn : IsPreconnected (interior K ∩ f '' (U ∩ B)) := by
      rw [Set.inter_eq_self_of_subset_right hsub]
      exact hu.image f hf.continuousOn
    have hq : f q ∈ interior K ∩ f '' (U ∩ B) := ⟨hUK hqU,_,⟨hqU,hqB⟩,rfl⟩
    have h1 := Zr_anti interior_subset hz
    have h2 : z - o (f q) ∈ Br X {f q} n := by
      have e := Submodule.sub_mem _ (hw' _ ⟨hv,hm q hqB⟩) hez
      rwa [sub_sub_sub_cancel_left] at e
    have h3 := agree_on hn hX hO isOpen_interior hconn h1 hq h2
    exact ⟨U,hU,hpU,interior K,isOpen_interior,hUK,z,h1,fun q hq =>
      germ_iff.mpr (h3 _ ⟨hUK hq.1,q,hq,rfl⟩)⟩
  choose U hU hp V hV hUV z hz he using step
  have hne (p : T) : V p ∈ 𝓝 (f p) := (hV p).mem_nhds (hUV p (hp p))
  refine ⟨fun p => germ (f p) (z p),fun p => ?_,fun p ha => ?_⟩
  · refine ⟨V p,hne p,z p,hz p,?_⟩
    filter_upwards [(hU p).mem_nhds (hp p)] with q hq
    have h1 := (hf.continuousAt (x := q)).eventually
      (germ_local hn hX (hne q) ((hV p).mem_nhds (hUV p hq)) (hz q) (hz p))
    have h2 := h1.and (show ∀ᶠ t in 𝓝 q, t ∈ U p ∧ t ∈ U q from
      inter_mem ((hU p).mem_nhds hq) ((hU q).mem_nhds (hp q)))
    obtain ⟨t,ht1,ht2,ht3⟩ := (mem_closure_iff_frequently.mp (hd q) |>.and_eventually h2).exists
    exact ht2.mpr ((he q t ⟨ht3.2,ht1⟩).trans (he p t ⟨ht3.1,ht1⟩).symm)
  · obtain ⟨L,hL,w,hw,hw'⟩ := ho _ ha
    have h1 := (hf.continuousAt (x := p)).eventually (germ_local hn hX (hne p) hL (hz p) hw)
    have h2 := h1.and (show ∀ᶠ t in 𝓝 p, t ∈ U p ∧ f t ∈ L from
      inter_mem ((hU p).mem_nhds (hp p)) (hf.continuousAt.preimage_mem_nhds hL))
    obtain ⟨q,hq,h3,h4,h5⟩ := (mem_closure_iff_frequently.mp (hd p) |>.and_eventually h2).exists
    exact (h3.mpr ((he p q ⟨h4,hq⟩).trans (germ_iff.mpr (hw' _ ⟨h5,hm q hq⟩)).symm)).trans
      (germ_iff.mpr (hw' _ ⟨mem_of_mem_nhds hL,ha⟩))

end
end Helper2.Along

namespace Helper2.Along
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Filter Topology
noncomputable section
variable {n : ℕ} {X Y T I : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
  {A : Set X} {o : X → Cn X n}

def Carries (A : Set X) (o : X → Cn X n) (f : Y → X) : Prop :=
  ∃ u : Y → Value X n, Field f u ∧ ∀ p, f p ∈ A → u p = germ (f p) (o (f p))

/-- For a connected family of coincident pairs it suffices to check agreement at one point. -/
def Across {V : Type} (A : Set X) (f : Y → X) (p : I → C(T,Y)) (u : I → T → V) : Prop :=
  ∀ (i j : I) (R : Type) (_ : TopologicalSpace R) (U : Set R), IsPreconnected U →
    ∀ a b : R → T, Continuous a → Continuous b → (∀ x ∈ U, p i (a x) = p j (b x)) →
    (∃ x ∈ U, f (p i (a x)) ∈ A) → ∀ x ∈ U, u i (a x) = u j (b x)

variable [T2Space X] [T2Space Y] (hn : 1 ≤ n) (hX : Chd X n)
include hn hX

theorem glue [Finite I] [CompactSpace T] {f : Y → X} (hf : Continuous f)
    (p : I → C(T,Y)) (hs : ∀ y, ∃ i x, p i x = y)
    (h : ∀ i, Carries A o (f ∘ p i))
    (hq : ∀ u : I → T → Value X n, Across A f p u → ∀ i x j y, p i x = p j y → u i x = u j y) :
    Carries A o f := by
  choose u hu he using h
  have hA : Across A f p u := by
    intro i j R _ U hU a b ha hb hfg hhit
    obtain ⟨x,hx,hx'⟩ := hhit
    refine Field.agree hn hX ((hf.comp (p i).continuous).comp ha)
      ((hu i).comp ha) ((hu j).comp hb) hU (fun z hz => congrArg f (hfg z hz)) hx ?_
    change u i (a x) = u j (b x)
    rw [he i (a x) hx',he j (b x) (by simp only [Function.comp_apply,← hfg x hx];exact hx')]
    simp only [Function.comp_apply,hfg x hx]
  letI : TopologicalSpace I := ⊥
  haveI : DiscreteTopology I := ⟨rfl⟩
  let q : I × T → Y := fun v => p v.1 v.2
  have hc : Continuous q := continuous_prod_of_discrete_left.mpr fun i => (p i).continuous
  have hs' : Function.Surjective q := fun y => by
    obtain ⟨i,x,rfl⟩ := hs y
    exact ⟨(i,x),rfl⟩
  have hh : Field (f ∘ q) (fun v : I × T => u v.1 v.2) := Field.parts hu
  obtain ⟨v,hv,hv'⟩ := Field.descend hn hX hf hc hs' hh (fun a b => hq u hA _ _ _ _)
  refine ⟨v,hv,fun y hy => ?_⟩
  obtain ⟨i,x,rfl⟩ := hs y
  exact (hv' (i,x)).trans (he i x hy)

omit hn hX in
theorem finish {p : I → X} {a : I → Cn X n} (hp : ∀ i, p i ∈ A)
    (he : ∀ i, o (p i) - a i ∈ Br X {p i} n) (h : Carries A o id) :
    ∃ z, OrientAt X n z ∧ ∀ i, z (p i) - a i ∈ Br X {p i} n := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨z,hz,hz'⟩ := hu.orient
  exact ⟨z,hz,fun i => germ_iff.mp ((hz' _).symm.trans
    ((hu' (p i) (hp i)).trans (germ_iff.mpr (he i))))⟩

end
end Helper2.Along

namespace Helper2.Along
open Helper2.Wall Helper2.Large Topology Filter
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X T I : Type}
  [TopologicalSpace X] [TopologicalSpace T] [T2Space X] [CompactSpace T] [Finite I]

theorem local_embedding {V : Type} [TopologicalSpace V] {N : Set V} (hN : IsOpen N) (φ : C(N,X)) (f : I → C(T,X))
    (hs : ∀ x, ∃ i p, f i p = x) (a : I → C(T,V)) (good : I → Prop)
    (h : ∀ v i p, φ v = f i p ↔ good i ∧ v.val = a i p) : IsOpenEmbedding φ := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap φ.continuous ?_ ?_
  · intro v w he
    obtain ⟨i,p,hp⟩ := hs (φ w)
    exact Subtype.ext (((h _ _ _).mp (he.trans hp.symm)).2.trans
      ((h _ _ _).mp hp.symm).2.symm)
  intro U hU
  let A : I → Set T := fun i => {p | good i ∧ a i p ∈ Subtype.val '' U}
  have ha (i : I) : IsOpen (A i) := by
    by_cases hg : good i
    · have he : A i = (a i) ⁻¹' (Subtype.val '' U) := by ext p; simp [A,hg]
      rw [he]
      exact (hN.isOpenEmbedding_subtypeVal.isOpenMap _ hU).preimage (a i).continuous
    · simp [A,hg]
  have hc : IsClosed (⋃ i, f i '' (A i)ᶜ) := isClosed_iUnion_of_finite fun i =>
    ((ha i).isClosed_compl.isCompact.image (f i).continuous).isClosed
  have he : (φ '' U)ᶜ = ⋃ i, f i '' (A i)ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,p,rfl⟩ := hs x
      refine Set.mem_iUnion.mpr ⟨i,p,?_,rfl⟩
      rintro ⟨hg,v,hv,hp⟩
      exact hx ⟨v,hv,(h v i p).mpr ⟨hg,hp⟩⟩
    · intro hx
      obtain ⟨i,p,hp,rfl⟩ := Set.mem_iUnion.mp hx
      rintro ⟨v,hv,he⟩
      obtain ⟨hg,he'⟩ := (h v i p).mp he
      exact hp ⟨hg,v,hv,he'⟩
  exact isClosed_compl_iff.mp (he.symm ▸ hc)

/-- On the open seam the two displayed tiles are all preimages. -/
def PairAt (f : I → C(T,X)) (i j : I) (p : T) : Prop :=
  f i p = f j p ∧ ∀ k u, f i p = f k u → u = p ∧ (k = i ∨ k = j)

variable {f : I → C(T,X)} {i j : I} {p : T} {c : C(T,V)}
  {t : V →L[ℝ] ℝ} {r : V} {M K N : Set V} {e : I → ℤ}

theorem half_chart (hc : IsEmbedding c) (hs : ∀ x, ∃ i p, f i p = x)
    (hinj : ∀ i p j q, c p ∈ M → f i p = f j q → i = j ∧ p = q)
    (hij : i ≠ j) (hsign : e j = -e i) (hr : t r = 1) (hN : IsOpen N) (hK : N ⊆ K)
    (hm : ∀ v ∈ N, mir t r v ∈ N) (hp : c p ∈ N) (hz : t (c p) = 0)
    (hplus : ∀ v ∈ N, 0 ≤ t v → v ∈ Set.range c)
    (ht : ∀ q, c q ∈ N → 0 ≤ t (c q) ∧ (c q ∈ M ↔ 0 < t (c q)) ∧
      (t (c q) = 0 → PairAt f i j q)) :
    WallAt c f e M K (f i p) := by
  classical
  let g : N → V := fun v => if 0 ≤ t v.val then v.val else mir t r v.val
  have hcg : Continuous g := continuous_subtype_val.if_le
    ((mir t r).continuous.comp continuous_subtype_val) continuous_const
    (t.continuous.comp continuous_subtype_val) (fun _ h => (mir_fix h.symm).symm)
  have hg (v : N) : g v ∈ N ∧ 0 ≤ t (g v) := by
    unfold g
    split
    · exact ⟨v.2,by assumption⟩
    · rename_i h
      exact ⟨hm _ v.2,by rw [mir_t hr]; linarith⟩
  choose q hq using fun v => hplus (g v) (hg v).1 (hg v).2
  have hq' : Continuous q := hc.toIsInducing.continuous_iff.mpr
    (by rw [show c ∘ q = g from funext hq];exact hcg)
  have hqn (v : N) : c (q v) ∈ N := by rw [hq]; exact (hg v).1
  let φ : C(N,X) := ⟨fun v => if 0 ≤ t v.val then f i (q v) else f j (q v),
    ((f i).continuous.comp hq').if_le ((f j).continuous.comp hq') continuous_const
      (t.continuous.comp continuous_subtype_val) (fun v hv =>
        ((ht _ (hqn v)).2.2 (by rw [hq];simp only [g,if_pos hv.le,hv.symm])).1)⟩
  have left (u : T) (hu : c u ∈ N) : φ ⟨c u,hu⟩ = f i u := by
    have h := (ht u hu).1
    have eq : q ⟨c u,hu⟩ = u := hc.injective (by rw [hq];simp [g,h])
    simp [φ,h,eq]
  have right (u : T) (hu : c u ∈ N) : φ ⟨mir t r (c u),hm _ hu⟩ = f j u := by
    have h := ht u hu
    rcases h.1.eq_or_lt with h0|h0
    · have hx : (⟨mir t r (c u),hm _ hu⟩ : N) = ⟨c u,hu⟩ := Subtype.ext (mir_fix h0.symm)
      rw [hx,left]
      exact (h.2.2 h0.symm).1
    have neg : ¬0 ≤ t (mir t r (c u)) := by rw [mir_t hr];linarith
    have eq : q ⟨mir t r (c u),hm _ hu⟩ = u :=
      hc.injective (by rw [hq];simp only [g,if_neg neg,mir_mir hr])
    simp only [φ,ContinuousMap.coe_mk,if_neg neg,eq]
  let a (k : I) : C(T,V) := if k = i then c else (mir t r).comp c
  have ai (u : T) : a i u = c u := by simp [a]
  have aj (u : T) : a j u = mir t r (c u) := by simp [a,hij.symm]
  have char (v : N) (k : I) (u : T) : φ v = f k u ↔ (k = i ∨ k = j) ∧ v.val = a k u := by
    constructor
    · intro heq
      have hv := ht _ (hqn v)
      by_cases h : 0 ≤ t v.val
      · have he : c (q v) = v.val := by rw [hq];exact if_pos h
        change (if 0 ≤ t v.val then f i (q v) else f j (q v)) = f k u at heq
        rw [if_pos h] at heq
        rcases hv.1.eq_or_lt with h0|h0
        · obtain ⟨huq,hk⟩ := (hv.2.2 h0.symm).2 _ _ heq
          rw [huq]
          refine ⟨hk,?_⟩
          rcases hk with rfl|rfl
          · rw [ai,he]
          · rw [aj,mir_fix h0.symm,he]
        · obtain ⟨rfl,rfl⟩ := hinj _ _ _ _ (hv.2.1.mpr h0) heq
          exact ⟨.inl rfl,by rw [ai,he]⟩
      · have he : c (q v) = mir t r v.val := by rw [hq];exact if_neg h
        have h0 : 0 < t (c (q v)) := by rw [he,mir_t hr]; linarith
        change (if 0 ≤ t v.val then f i (q v) else f j (q v)) = f k u at heq
        rw [if_neg h] at heq
        obtain ⟨rfl,rfl⟩ := hinj _ _ _ _ (hv.2.1.mpr h0) heq
        exact ⟨.inr rfl,by rw [aj,he,mir_mir hr]⟩
    · rintro ⟨rfl|rfl,ha⟩
      · rw [ai] at ha
        have hu : c u ∈ N := ha ▸ v.property
        exact (congrArg φ (Subtype.ext ha)).trans (left u hu)
      · rw [aj] at ha
        have hu : c u ∈ N := by
          have := hm _ v.property
          rwa [ha,mir_mir hr] at this
        exact (congrArg φ (Subtype.ext ha)).trans (right u hu)
  refine ⟨i,j,t,r,N,hm,φ,⟨c p,hp⟩,hsign,hr,hN,hK,fun v hv h => hplus _ hv h.le,
    local_embedding hN φ f hs a (fun k => k=i ∨ k=j) char,left _ hp,hz,
    fun u hu _ => left u hu,fun u hu _ => right u hu,?_,?_,?_⟩
  · exact fun u hu h u' he => (hinj _ _ _ _ ((ht _ hu).2.1.mpr h) he.symm).2.symm
  · exact fun u hu h u' he => (hinj _ _ _ _ ((ht _ hu).2.1.mpr h) he.symm).2.symm
  · intro v hv k u hu heq
    obtain ⟨hk,ha⟩ := (char v k u).mp heq
    have hn : c u ∈ N ∧ t (c u) = 0 := by
      rcases hk with rfl|rfl
      · rw [ai] at ha; rw [← ha]; exact ⟨v.2,hv⟩
      · rw [aj] at ha
        have h : c u = v.val := by
          have h0 : t (c u) = 0 := by rw [ha,mir_t hr] at hv; linarith
          rw [ha,mir_fix h0]
        rw [h]; exact ⟨v.2,hv⟩
    exact ((ht _ hn.1).2.1.mp hu).ne' hn.2

end
end Helper2.Along

namespace Helper2.Along
open Helper2.Wall Helper2.Large Topology Filter
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X T I : Type}
  [TopologicalSpace X] [TopologicalSpace T] [T2Space X] [CompactSpace T] [Finite I]
  {f : I → C(T,X)} {i j : I} {p : T} {c : C(T,V)}
  {t : V →L[ℝ] ℝ} {r : V} {M K : Set V} {e : I → ℤ}

def Facet (c : C(T,V)) (p : T) (L : T → ℝ) : Prop :=
  L p = 0 ∧ (∀ u, 0 ≤ L u) ∧ ∃ (t : V →L[ℝ] ℝ) (r : V), t r = 1 ∧
    (∀ u, t (c u - c p) = L u) ∧
    ∀ᶠ v in 𝓝 (0 : V), 0 ≤ t v → v + c p ∈ Set.range c

theorem half_near (hc : IsEmbedding c) (hs : ∀ x, ∃ i p, f i p = x)
    (hinj : ∀ i p j q, c p ∈ M → f i p = f j q → i = j ∧ p = q)
    (hij : i ≠ j) (he : e j = -e i) (hr : t r = 1)
    (hp : c p ∈ interior K) (hz : t (c p) = 0)
    (hplus : ∀ᶠ v in 𝓝 (c p), 0 ≤ t v → v ∈ Set.range c)
    (ht : ∀ᶠ q in 𝓝 p, 0 ≤ t (c q) ∧ (c q ∈ M ↔ 0 < t (c q)) ∧
      (t (c q) = 0 → PairAt f i j q)) :
    WallAt c f e M K (f i p) := by
  rw [Filter.Eventually, hc.toIsInducing.nhds_eq_comap] at ht
  obtain ⟨W,hW,hw⟩ := Filter.mem_comap.mp ht
  obtain ⟨U,hU,hUo,hpU⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hW (mem_interior_iff_mem_nhds.mp hp)) hplus)
  let N := U ∩ mir t r ⁻¹' U
  have hN : IsOpen N := hUo.inter (hUo.preimage (mir t r).continuous)
  have hmir (v : V) (hv : v ∈ N) : mir t r v ∈ N := ⟨hv.2,by
    change mir t r (mir t r v) ∈ U
    rw [mir_mir hr];exact hv.1⟩
  exact half_chart hc hs hinj hij he hr hN (fun _ hv => (hU hv.1).1.2) hmir
    ⟨hpU,by show mir t r (c p) ∈ U;rw [mir_fix hz];exact hpU⟩ hz
    (fun v hv => (hU hv.1).2) (fun q hq => hw (a := q) (hU hq.1).1.1)

theorem facet_wall (hc : IsEmbedding c) (hs : ∀ x, ∃ i p, f i p = x)
    (hinj : ∀ i p j q, c p ∈ interior (Set.range c) → f i p = f j q → i = j ∧ p = q)
    (hij : i ≠ j) (he : e j = -e i) (hp : c p ∈ interior K)
    {L : T → ℝ} (hL : Facet c p L)
    (hpair : ∀ᶠ q in 𝓝 p, L q = 0 → PairAt f i j q) :
    WallNear c f e (interior (Set.range c)) K (f i p) := by
  obtain ⟨hl,hpos,t,r,hr,ht,hrange⟩ := hL
  let a : C(T,V) := (tr (c p)).comp c
  have ha : IsEmbedding a := (tr_embedding _).comp hc
  have heq (q : T) : a q = c q - c p := rfl
  have h0 : a p = 0 := by rw [heq,sub_self]
  have hi (q : T) : a q ∈ tr (c p) '' interior (Set.range c) ↔ c q ∈ interior (Set.range c) :=
    (tr_embedding (c p)).injective.mem_set_image
  have hp' : a p ∈ interior (tr (c p) '' K) := by
    exact interior_maximal (Set.image_mono interior_subset)
      ((Homeomorph.subRight (c p)).isOpenMap _ isOpen_interior)
      (Set.mem_image_of_mem _ hp)
  refine ⟨c p,half_near (c := a) ha hs (fun i q j u h => hinj _ _ _ _ ((hi q).mp h))
    hij he hr hp' (by rw [h0,map_zero]) ?_ ?_⟩
  · rw [h0]
    filter_upwards [hrange] with v hv h
    obtain ⟨q,hq⟩ := hv h
    exact ⟨q,by rw [heq,hq,add_sub_cancel_right]⟩
  have hpv : ∀ᶠ q in 𝓝 p, ∀ᶠ v in 𝓝 (a q), 0 ≤ t v → v + c p ∈ Set.range c :=
    ha.continuous.continuousAt.eventually (eventually_eventually_nhds.mpr (by rwa [h0]))
  filter_upwards [hpair,hpv] with q hq hv
  rw [hi,heq,ht]
  refine ⟨hpos q,⟨fun h => ?_,fun h => ?_⟩,hq⟩
  · have hneg : ∀ᶠ s in 𝓝 (0:ℝ), c q + s • r ∈ Set.range c :=
      (show Continuous (fun s : ℝ => c q + s • r) by fun_prop).continuousAt.eventually
        (show ∀ᶠ v in 𝓝 (c q + (0:ℝ) • r), v ∈ Set.range c by simp; exact mem_interior_iff_mem_nhds.mp h)
    obtain ⟨s,hs',u,hu⟩ := ((show ∀ᶠ s in 𝓝[<] (0:ℝ), s < 0 from self_mem_nhdsWithin).and
      (hneg.filter_mono nhdsWithin_le_nhds)).exists
    have h1 := ht u
    rw [hu,add_sub_right_comm,map_add,ht,map_smul,hr,smul_eq_mul] at h1
    linarith [hpos u]
  · have hf : Continuous (fun v : V => v - c p) := by fun_prop
    have h1 : 0 < t (c q - c p) := by rwa [ht]
    have h2 := (hf.continuousAt (x := c q)).eventually hv
    have h3 := ((t.continuous.comp hf).continuousAt (x := c q)).eventually (lt_mem_nhds h1)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h2,h3] with v hv' ht'
    simpa only [sub_add_cancel] using hv' ht'.le

end
end Helper2.Along

namespace Helper2.Along
open Helper6 Helper2.Large Filter Topology Finset
noncomputable section
variable {n : ℕ} {δ τ : ℝ}

theorem facet_coords (hn : 2 ≤ n) (p : Tile n δ τ)
    (L : TileAmbient n → ℝ) (l : TileAmbient n →ₗ[ℝ] ℝ)
    (hl : ∀ v, L (p.val + v) = l v)
    (hp : ∀ q : Tile n δ τ, 0 ≤ L q.val)
    (hq : ∃ q : Tile n δ τ, 0 < L q.val)
    (hs : ∀ᶠ u in 𝓝 p.val, lam u.1 univ = 0 → 0 ≤ L u → OnTile (n := n) δ τ u.1 u.2) :
    Facet (coords δ τ) p (fun q => L q.val) := by
  obtain ⟨H,hH⟩ := flag_homeomorph hn δ τ
  have hbi : Function.Bijective (flagLinear n) := by
    have ha : ∀ w, H w = H 0 + flagLinear n w := fun w => by
      simpa only [hH,zero_add] using flagChart_add (n := n) δ τ 0 w
    constructor
    · intro u v huv
      apply H.injective
      rw [ha u,ha v,huv]
    · intro w
      obtain ⟨v,hv⟩ := H.surjective (H 0 + w)
      exact ⟨v,add_left_cancel ((ha v).symm.trans hv)⟩
  let E := LinearEquiv.ofBijective (flagLinear n) hbi
  let j : (Fin n → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ) := LinearMap.inr ℝ _ _
  let t := (l.comp (E.symm.toLinearMap.comp j)).toContinuousLinearMap
  have Ht (q : Tile n δ τ) : t (coords δ τ q - coords δ τ p) = L q.val := by
    have he : j (coords δ τ q - coords δ τ p) = E (q.val - p.val) := by
      apply add_left_cancel (a := flagChart (n := n) δ τ p.val)
      change _ = _ + flagLinear n (q.val - p.val)
      rw [← flagChart_add,add_sub_cancel]
      refine Prod.ext ?_ ?_
      · change lam p.val.1 univ + 0 = lam q.val.1 univ
        rw [p.2.total,q.2.total,add_zero]
      · exact add_sub_cancel _ _
    change l (E.symm (j _)) = _
    rw [he,E.symm_apply_apply,← hl,add_sub_cancel]
  obtain ⟨q,hq⟩ := hq
  refine ⟨by simpa only [add_zero,map_zero] using hl 0,hp,t,
    (L q.val)⁻¹ • (coords δ τ q - coords δ τ p),?_,Ht,?_⟩
  · rw [map_smul,Ht,smul_eq_mul,inv_mul_cancel₀ hq.ne']
  have hE : Continuous fun v => p.val + E.symm (j v) :=
    continuous_const.add (E.symm.toLinearMap.continuous_of_finiteDimensional.comp
      j.continuous_of_finiteDimensional)
  have h0 := hE.tendsto 0
  simp only [map_zero,add_zero] at h0
  filter_upwards [h0.eventually hs] with v hv h
  let z := p.val + E.symm (j v)
  have hz : flagChart (n := n) δ τ z = flagChart (n := n) δ τ p.val + j v := by
    unfold z
    rw [flagChart_add]
    exact congrArg (_ + ·) (E.apply_symm_apply _)
  have hz0 : lam z.1 univ = 0 := by
    have hh := congrArg Prod.fst hz
    change lam z.1 univ = lam p.val.1 univ + 0 at hh
    rwa [p.2.total,add_zero] at hh
  refine ⟨⟨z,hv hz0 (by rw [hl];exact h)⟩,?_⟩
  change (flagChart (n := n) δ τ z).2 = v + coords δ τ p
  rw [hz,add_comm v];rfl

def Clear (c : CutWall n) (x : Fin (n-1) → ℝ) (δ : ℝ) :=
  ∀ e : CutWall n, e ≠ c → 0 < ell δ x e.1

theorem clear_point (hn : 2 ≤ n) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ)^2) ≤ 1)
    {c : CutWall n} {y : Chamber n δ} (hc : ell δ y.1 c.1 = 0) :
    ∃ y' : Chamber n δ, ell δ y'.1 c.1 = 0 ∧ Clear c y'.1 δ := by
  classical
  letI : Nonempty (Fin (n-1)) := ⟨⟨0,by omega⟩⟩
  let b := baseOf (fun _ => true) y
  obtain ⟨v,hv⟩ := baseEq_regular hδ hb _ b.2 (0,fun e => if e = c then 0 else -1)
  rw [baseEq_fderiv] at hv
  have ht : ∑ i, v.1 i = 0 := congrArg Prod.fst hv
  have hd (e : CutWall n) (he : ell δ y.1 e.1 = 0) :
      ∑ B ∈ e.1, ∑ i ∈ B, v.1 i = if e = c then 0 else 1 := by
    have h := congrFun (congrArg Prod.snd hv) e
    change 2 * b.val.2 e * v.2 e - _ = if e = c then 0 else -1 at h
    have hz : b.val.2 e = 0 := by simp [b,baseOf,Helper6.side,he]
    rw [hz] at h
    split_ifs at * <;> linarith
  have ht' (t : ℝ) : lam (y.1 + t • v.1) univ = 0 := by
    rw [lam_line,ht,y.2.1,mul_zero,add_zero]
  have hc' (t : ℝ) : ell δ (y.1 + t • v.1) c.1 = 0 := by
    rw [ell_shift,hc,hd c hc,if_pos rfl,mul_zero,add_zero]
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Clear c (y.1 + t • v.1) δ := by
    unfold Clear
    refine eventually_all.mpr fun e => ?_
    by_cases h : e = c
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    rcases (y.2.2 e).eq_or_lt with he|he
    · filter_upwards [self_mem_nhdsWithin] with t ht _
      rw [ell_shift,← he,hd e he.symm,if_neg h,mul_one,zero_add]
      exact ht
    have hE : Continuous (fun t : ℝ => ell δ (y.1+t • v.1) e.1) := by unfold ell lam;fun_prop
    have hh := hE.tendsto 0
    simp only [zero_smul,add_zero] at hh
    exact ((hh.eventually (lt_mem_nhds he)).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
  obtain ⟨t,hw⟩ := hs.exists
  refine ⟨⟨_,ht' t,fun e => ?_⟩,hc' t,hw⟩
  by_cases he : e = c
  · rw [he,hc']
  exact (hw e he).le

theorem clear_near {c : CutWall n} {x : Fin (n-1) → ℝ} (hx : Clear c x δ) :
    ∀ᶠ u in 𝓝 x, Clear c u δ := by
  unfold Clear
  refine eventually_all.mpr fun e => ?_
  by_cases h : e = c
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  have he : Continuous (fun u : Fin (n-1) → ℝ => ell δ u e.1) := by unfold ell lam;fun_prop
  exact ((he.tendsto x).eventually (lt_mem_nhds (hx e h))).mono fun _ h _ => h

theorem full_near {x : Fin (n-1) → ℝ} (hx : ∀ e : CutWall n, 0 < ell δ x e.1) :
    ∀ᶠ u in 𝓝 x, ∀ e : CutWall n, 0 < ell δ u e.1 := by
  refine eventually_all.mpr fun e => ?_
  have he : Continuous (fun u : Fin (n-1) → ℝ => ell δ u e.1) := by unfold ell lam;fun_prop
  exact (he.tendsto x).eventually (lt_mem_nhds (hx e))

theorem base_facet (hn : 2 ≤ n) {p q : Tile n δ τ}
    (hq : coords δ τ q ∈ interior (Set.range (coords (n := n) δ τ)))
    {c : CutWall n} (hc : ell δ p.val.1 c.1 = 0) (h : Clear c p.val.1 δ)
    (hx : ∀ᶠ u in 𝓝 p.val.2, InPanel n τ u) :
    Facet (coords δ τ) p (fun z => ell δ z.val.1 c.1) := by
  let l : TileAmbient n →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ B ∈ c.1, ∑ i ∈ B, v.1 i
      map_add' := by intros;simp [sum_add_distrib]
      map_smul' := by intros;simp [mul_sum] }
  refine facet_coords hn p (fun z => ell δ z.1 c.1) l (fun v => ?_)
    (fun q => q.2.base _ c.2) ⟨q,ell_pos_of_interior hn hq c⟩ ?_
  · simpa only [hc,one_smul,one_mul,zero_add] using! ell_shift (δ := δ) p.val.1 v.1 1 c.1
  · filter_upwards [(continuousAt_fst (p := p.val)).eventually (clear_near h),
      (continuousAt_snd (p := p.val)).eventually hx] with u hu hu' h0 h1
    refine ⟨h0,fun e he => ?_,hu'⟩
    by_cases heq : (⟨e,he⟩ : CutWall n) = c
    · have : e = c.1 := congrArg Subtype.val heq
      rw [this];exact h1
    exact (hu _ heq).le

end
end Helper2.Along

namespace Helper2.Along
open Helper6 Helper6.Bent Helper6.Polygon Helper2.Large Filter Topology
noncomputable section
variable {n m : ℕ} {δ τ ε : ℝ} {k : Fin (n+1) → ℕ → ℝ}
  (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1)

theorem edge_open (o : Edge n m) : Continuous (edge n m τ ε k o) := by
  cases o <;> simp only [edge,line] <;> fun_prop

theorem edge_comb (x y : Plane) {a b : ℝ} (h : a + b = 1) (o : Edge n m) :
    edge n m τ ε k o (a • x + b • y) =
    a * edge n m τ ε k o x + b * edge n m τ ε k o y := by
  rcases o with _|e
  · simp only [edge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  · simp only [edge,line,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (icept n m τ ε k e) * h

include hk h0 h1

theorem simple_edge (o : Edge n m) :
    ∃ x : region (edge n m τ ε k), edge n m τ ε k o x.1 = 0 ∧
      ∀ a, a ≠ o → 0 < edge n m τ ε k a x.1 := by
  suffices ∃ x, edge n m τ ε k o x = 0 ∧ ∀ a, a ≠ o → 0 < edge n m τ ε k a x by
    obtain ⟨x,hx,ha⟩ := this
    refine ⟨⟨x,fun a => ?_⟩,hx,ha⟩
    by_cases h : a = o
    · rw [h,hx]
    exact (ha _ h).le
  rcases o with u|e
  · have he := hk.bounds (.inl ⟨0,by have := hk.three; omega⟩)
    have hl := hk.left_lt (.inl ⟨0,by have := hk.three; omega⟩)
    exact ⟨_,hk.inner_top h0 h1 u (x := (n:ℝ)/2) (by linarith) (by linarith)⟩
  · obtain ⟨x,hx,hx'⟩ := exists_between (hk.left_lt e)
    exact ⟨_,hk.inner_low h0 h1 e hx hx'⟩

theorem from_bent (q : {p : Plane // InPanel n τ p}) (o : Edge n m)
    (ho : edge n m τ ε k o (hk.bend h0 h1 q).val = 0) : edge n m τ 0 k o q.1 = 0 := by
  rcases o with u|a|⟨a,j⟩
  · exact sub_eq_zero.mpr ((hk.bend_top h0 h1 q u).mp ho).symm
  · rw [edge_bord]
    have hh := (hk.bend_bord h0 h1 q a).mp ho
    simp only [parSign,bord,Fin.val_castSucc,Fin.val_succ] at hh ⊢
    push_cast at hh
    linarith
  · have hh := (hk.bend_run h0 h1 q a).mp ⟨j,ho⟩
    rw [edge_run]
    simp only [parSign] at hh
    linarith

theorem to_bent (q : {p : Plane // InPanel n τ p}) (o : Edge n m)
    (ho : edge n m τ 0 k o q.1 = 0) :
    ∃ a, edge n m τ 0 k o = edge n m τ 0 k a ∧ edge n m τ ε k a (hk.bend h0 h1 q).val = 0 := by
  rcases o with u|a|⟨a,j⟩
  · exact ⟨_,rfl,(hk.bend_top h0 h1 q u).mpr (sub_eq_zero.mp ho).symm⟩
  · refine ⟨_,rfl,(hk.bend_bord h0 h1 q a).mpr ?_⟩
    rw [edge_bord] at ho
    simp only [parSign,bord,Fin.val_castSucc,Fin.val_succ] at ho ⊢
    push_cast
    linarith
  · have hh : parSign q.1 (a,a) = τ := by
      rw [edge_run] at ho
      simp only [parSign];linarith
    obtain ⟨i,hi⟩ := (hk.bend_run h0 h1 q a).mpr hh
    refine ⟨_,?_,hi⟩
    funext x
    simp only [edge_run,zero_mul]

theorem old_strict {q : {p : Plane // InPanel n τ p}}
    (hq : (hk.bend h0 h1 q).1 ∈ strict (edge n m τ ε k)) (o : Edge n m) :
    0 < edge n m τ 0 k o q.1 := by
  refine (hk.panel_iff.mp q.2 o).lt_of_ne fun he => ?_
  obtain ⟨a,_,ha⟩ := to_bent hk h0 h1 q o he.symm
  exact (hq a).ne' ha

theorem inside_panel {q : {p : Plane // InPanel n τ p}}
    (hq : (hk.bend h0 h1 q).1 ∈ strict (edge n m τ ε k)) :
    ∀ᶠ u in 𝓝 q.1, InPanel n τ u := by
  have hs : ∀ᶠ u in 𝓝 q.1, ∀ o, 0 < edge n m τ 0 k o u :=
    eventually_all.mpr fun o => ((edge_open o).tendsto q.1).eventually
      (lt_mem_nhds (old_strict hk h0 h1 hq o))
  exact hs.mono fun _ h => hk.panel_iff.mpr fun o => (h o).le

theorem edge_facet (hn : 2 ≤ n) {p : Tile n δ τ} {o : Edge n m}
    (hq : ∃ q : Tile n δ τ,
      (hk.bend h0 h1 ⟨q.val.2,q.2.panel⟩).1 ∈ strict (edge n m τ ε k))
    (hy : ∀ e : CutWall n, 0 < ell δ p.val.1 e.1)
    (ho : edge n m τ ε k o (hk.bend h0 h1 ⟨p.val.2,p.2.panel⟩).val = 0)
    (hx : ∀ a, a ≠ o → 0 < edge n m τ ε k a (hk.bend h0 h1 ⟨p.val.2,p.2.panel⟩).val) :
    Facet (coords δ τ) p (fun z => edge n m τ 0 k o z.val.2) := by
  classical
  obtain ⟨q,hq⟩ := hq
  have hp := from_bent hk h0 h1 _ o ho
  let l : TileAmbient n →ₗ[ℝ] ℝ := {
    toFun := fun v => edge n m τ 0 k o (p.val.2 + v.2)
    map_add' := by
      intro x y
      cases o <;> simp only [edge,line,Prod.fst_add,Prod.snd_add] at hp ⊢ <;> linarith
    map_smul' := by
      intro t x
      cases o <;> simp only [edge,line,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        RingHom.id_apply,smul_eq_mul] at hp ⊢ <;> linear_combination (1-t)*hp }
  refine facet_coords hn p (fun z => edge n m τ 0 k o z.2) l (fun _ => rfl)
    (fun q => hk.panel_iff.mp q.2.panel o) ⟨q,old_strict hk h0 h1 hq o⟩ ?_
  have ha : ∀ᶠ u in 𝓝 p.val.2, ∀ a, edge n m τ 0 k a ≠ edge n m τ 0 k o →
      0 < edge n m τ 0 k a u := by
    refine eventually_all.mpr fun a => ?_
    by_cases he : edge n m τ 0 k a = edge n m τ 0 k o
    · exact Eventually.of_forall fun _ h => (h he).elim
    have h0a : 0 < edge n m τ 0 k a p.val.2 := by
      refine (hk.panel_iff.mp p.2.panel a).lt_of_ne fun h => ?_
      obtain ⟨b,hb,hb'⟩ := to_bent hk h0 h1 ⟨p.val.2,p.2.panel⟩ a h.symm
      by_cases hbo : b = o
      · exact he (hbo ▸ hb)
      exact (hx b hbo).ne' hb'
    exact (((edge_open a).tendsto p.val.2).eventually (lt_mem_nhds h0a)).mono fun _ h _ => h
  filter_upwards [(continuousAt_fst (p := p.val)).eventually (full_near hy),
    (continuousAt_snd (p := p.val)).eventually ha] with u hu hu' h h'
  refine ⟨h,fun a ha => (hu ⟨a,ha⟩).le,hk.panel_iff.mpr fun a => ?_⟩
  by_cases he : edge n m τ 0 k a = edge n m τ 0 k o
  · rw [he];exact h'
  exact (hu' a he).le

end
end Helper2.Along

namespace Helper2.Along
open Helper6 Helper2.Large
theorem change_one {C F : Type*} [Fintype C] [DecidableEq C] [TopologicalSpace F]
    (g : C → F ≃ₜ F) (i : C → Bool) (c : C) :
    change g i (flipAt i c) = g c := by
  have aux : ∀ a : List C, a.Nodup → c ∈ a →
      (a.map (factor g i (flipAt i c))).prod = g c := by
    intro a
    induction a with
    | nil => simp
    | cons d a ih =>
      intro ha hc
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp ha
      rw [List.map_cons, List.prod_cons]
      by_cases h : d = c
      · subst d
        have he : (a.map (factor g i (flipAt i c))).prod = 1 := by
          apply List.prod_eq_one
          intro f hf
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
          have hne : e ≠ c := fun h => hd (h ▸ he)
          simp [factor, flipAt, hne]
        rw [he, mul_one]
        unfold factor flipAt
        cases h' : i c <;> simp [h']
      · rw [ih hnd ((List.mem_cons.mp hc).resolve_left (Ne.symm h))]
        simp [factor, flipAt, h]
  exact aux _ (Finset.nodup_toList _) (by simp)

end Helper2.Along

namespace Helper2.Along
open Helper6 Helper6.Bent Helper6.Polygon Helper2.Large Filter Topology
noncomputable section
variable {n m : ℕ} {δ τ ε : ℝ} {k : Fin (n+1) → ℕ → ℝ}
  {F X S : Type} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace S]

abbrev BIndex (n : ℕ) := CutWall n → Bool
abbrev EIndex (n m : ℕ) := Edge n m → Bool
abbrev Pieces (n m : ℕ) (S : Type) := EIndex n m × S
abbrev Raw (n m : ℕ) (S : Type) := BIndex n × Pieces n m S

def foot (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1) :
    C(Tile n δ τ,region (edge n m τ ε k)) :=
  ⟨fun z => hk.bend h0 h1 ⟨z.val.2,z.2.panel⟩,(hk.bend h0 h1).continuous.comp
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩

structure Tiling (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1)
    (δ : ℝ) (F X S : Type) [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace S] where
  t : Edge n m → S ≃ₜ S
  h : CutWall n → F ≃ₜ F
  surf : EIndex n m → S → C(region (edge n m τ ε k),F)
  base : BIndex n → C(Chamber n δ × F,X)
  surf_surj : ∀ v, ∃ i s x, surf i s x = v
  base_surj : ∀ v, ∃ i x, base i x = v
  surf_eq : ∀ {i s x j u y}, surf i s x = surf j u y ↔
    x = y ∧ (∀ a, i a ≠ j a → edge n m τ ε k a x.val = 0) ∧ change t i j s = u
  base_eq : ∀ {i y v j w u}, base i (y,v) = base j (w,u) ↔
    y = w ∧ (∀ c, i c ≠ j c → ell δ y.val c.1 = 0) ∧ change h i j v = u
  e : S → ℤ
  esign : ∀ a s, e (t a s) = - e s
  bsign : ∀ c i s, ∃ (u : S) (x : region (edge n m τ ε k)),
    e u = - e s ∧ x.val ∈ strict (edge n m τ ε k) ∧
    ∀ᶠ z in 𝓝 x, h c (surf i s z) = surf i u z

namespace Tiling
variable {hk : Knots n m τ k} {h0 : 0 < ε} {h1 : ε < 1}
  (D : Tiling hk h0 h1 δ F X S)

abbrev polygon (D : Tiling hk h0 h1 δ F X S) := region (edge n m τ ε k)
abbrev trc (_D : Tiling hk h0 h1 δ F X S) := foot (δ := δ) hk h0 h1

def join (_D : Tiling hk h0 h1 δ F X S) : C(Chamber n δ × region (edge n m τ ε k), Tile n δ τ) :=
  ⟨fun p => tileOf p.1 ((hk.bend h0 h1).symm p.2),Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
      ((hk.bend h0 h1).symm.continuous.comp continuous_snd))) _⟩

theorem join_trc (z : Tile n δ τ) : D.join (tileChamber z,D.trc z) = z :=
  Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((hk.bend h0 h1).symm_apply_apply _)))

theorem trc_join (y : Chamber n δ) (x : region (edge n m τ ε k)) :
    D.trc (D.join (y,x)) = x := (hk.bend h0 h1).apply_symm_apply _

theorem chamber_join (y : Chamber n δ) (x : region (edge n m τ ε k)) :
    tileChamber (D.join (y,x)) = y := rfl

def piece (i : Pieces n m S) : C(Tile n δ τ, Chamber n δ × F) :=
  tileChamber.prodMk ((D.surf i.1 i.2).comp D.trc)

def put (i : Raw n m S) : C(Tile n δ τ,X) := (D.base i.1).comp (D.piece i.2)
def sign (i : Raw n m S) := D.e i.2.2

theorem piece_surj (u : Chamber n δ × F) : ∃ i z, D.piece i z = u := by
  obtain ⟨y,v⟩ := u
  obtain ⟨i,s,x,rfl⟩ := D.surf_surj v
  refine ⟨(i,s),D.join (y,x),Prod.ext rfl ?_⟩
  change D.surf i s (D.trc _) = _
  rw [D.trc_join]

theorem cover (v : X) : ∃ i z, D.put i z = v := by
  obtain ⟨i,q,rfl⟩ := D.base_surj v
  obtain ⟨a,z,rfl⟩ := D.piece_surj q
  exact ⟨(i,a),z,rfl⟩

theorem piece_eq {i j : EIndex n m} {s u : S} {p q : Tile n δ τ} :
    D.piece (i,s) p = D.piece (j,u) q ↔
      p = q ∧ (∀ a, i a ≠ j a → edge n m τ ε k a (D.trc p).1 = 0) ∧ change D.t i j s = u := by
  change (tileChamber p,D.surf i s (D.trc p)) = (tileChamber q,D.surf j u (D.trc q)) ↔ _
  rw [Prod.mk.injEq,D.surf_eq]
  refine ⟨fun ⟨hy,hx,hh⟩ => ⟨?_,hh⟩,fun ⟨e,h⟩ => by subst q;exact ⟨rfl,rfl,h⟩⟩
  exact (D.join_trc p).symm.trans (by rw [hy,hx,D.join_trc])

theorem base_single {i j : BIndex n} {p q : Chamber n δ} {v w : F}
    (h : ∀ c : CutWall n, 0 < ell δ p.1 c.1) (he : D.base i (p,v) = D.base j (q,w)) :
    i = j ∧ (p,v) = (q,w) := by
  obtain ⟨rfl,hc,he⟩ := D.base_eq.mp he
  obtain rfl : i = j := funext fun c => by
    by_contra hne
    exact (h c).ne' (hc c hne)
  rw [change_same] at he
  exact ⟨rfl,Prod.ext rfl he⟩

theorem surf_single {i j : EIndex n m} {s u : S} {p q : Tile n δ τ}
    (h : (D.trc p).val ∈ strict (edge n m τ ε k)) (he : D.piece (i,s) p = D.piece (j,u) q) :
    (i,s) = (j,u) ∧ p = q := by
  obtain ⟨rfl,hc,he⟩ := D.piece_eq.mp he
  obtain rfl : i = j := funext fun a => by
    by_contra hne
    exact (h a).ne' (hc a hne)
  rw [change_same] at he
  exact ⟨Prod.ext rfl he,rfl⟩

abbrev M (n : ℕ) (δ τ : ℝ) := interior (Set.range (coords (n := n) δ τ))

theorem inside {p : Tile n δ τ} (hp : coords δ τ p ∈ M n δ τ) :
    (D.trc p).val ∈ strict (edge n m τ ε k) :=
  bend_strict hk h0 h1 _ (panel_strict hk (by have := hk.three; omega) hp).1
    (panel_strict hk (by have := hk.three; omega) hp).2

theorem inj (i : Raw n m S) (p : Tile n δ τ) (j : Raw n m S) (q : Tile n δ τ)
    (hp : coords δ τ p ∈ M n δ τ) (he : D.put i p = D.put j q) : i = j ∧ p = q := by
  obtain ⟨i,a,s⟩ := i
  obtain ⟨j,b,u⟩ := j
  have hs : ∀ c : CutWall n, 0 < ell δ (tileChamber p).val c.1 :=
    ell_pos_of_interior (by have := hk.three;omega) hp
  obtain ⟨h,he'⟩ := D.base_single (i := i) (j := j) (q := tileChamber q) hs
    (v := D.surf a s (D.trc p)) (w := D.surf b u (D.trc q)) he
  obtain ⟨hab,hpq⟩ := D.surf_single (i := a) (j := b) (s := s) (u := u) (q := q)
    (D.inside hp) he'
  exact ⟨Prod.ext h hab,hpq⟩

theorem open_put [Finite S] [T2Space X] [CompactSpace (Tile n δ τ)] (i : Raw n m S) :
    IsOpenEmbedding fun z : (coords (n := n) δ τ ⁻¹' M n δ τ) => D.put i z := by
  let N := (coords (n := n) δ τ ⁻¹' M n δ τ)
  let φ : C(N,X) := ⟨fun z => D.put i z, (D.put i).continuous.comp continuous_subtype_val⟩
  refine local_embedding (N := N) (isOpen_interior.preimage (coords δ τ).continuous)
    φ D.put D.cover (fun _ => ContinuousMap.id _) (fun j => i = j) ?_
  intro z j q
  exact ⟨fun h => D.inj _ _ _ _ z.2 h,fun ⟨rfl,h⟩ => congrArg (D.put i) h⟩

theorem two_bits {C : Type} [DecidableEq C] {i j : C → Bool} {c : C}
    (h : ∀ e, i e ≠ j e → e = c) : j = i ∨ j = flipAt i c := by
  by_cases hi : i c = j c
  · left
    exact funext fun e => by
      by_contra hne
      exact hne ((h e (Ne.symm hne)).symm ▸ hi.symm)
  right
  funext e
  by_cases he : e = c
  · subst e
    cases hx : i c <;> cases hy : j c <;> simp_all [flipAt]
  rw [flipAt,if_neg he]
  exact (Classical.byContradiction fun h' => he (h e (Ne.symm h')))

theorem flip_ne {C : Type} [DecidableEq C] (i : C → Bool) (c : C) : i ≠ flipAt i c := by
  intro h
  have he := congrFun h c
  cases hi : i c <;> simp [flipAt,hi] at he

theorem diff_flip {C : Type} [DecidableEq C] (i : C → Bool) (c e : C)
    (h : i e ≠ flipAt i c e) : e = c := by
  by_contra h'
  exact h (by rw [flipAt,if_neg h'])

theorem edge_pair (i : BIndex n) (a : EIndex n m) (s : S) (o : Edge n m)
    {p : Tile n δ τ} (hy : ∀ c : CutWall n, 0 < ell δ p.val.1 c.1)
    (ho : edge n m τ ε k o (D.trc p).1 = 0)
    (hx : ∀ b, b ≠ o → 0 < edge n m τ ε k b (D.trc p).1) :
    PairAt D.put (i,a,s) (i,flipAt a o,D.t o s) p := by
  constructor
  · exact congrArg (D.base i) (D.piece_eq.mpr ⟨rfl,fun b hb => by
      rw [diff_flip _ _ _ hb];exact ho, by rw [change_one]⟩)
  rintro ⟨j,b,u⟩ q he
  obtain ⟨rfl,he'⟩ := D.base_single (i := i) (j := j) (p := tileChamber p)
    (q := tileChamber q) (v := D.surf a s (D.trc p)) (w := D.surf b u (D.trc q)) hy he
  obtain ⟨rfl,hd,hs⟩ := (D.piece_eq (i := a) (j := b) (s := s) (u := u)
    (p := p) (q := q)).mp he'
  refine ⟨rfl,?_⟩
  rcases two_bits (c := o) (i := a) (j := b)
    (fun e hh => by by_contra h';exact (hx e h').ne' (hd e hh)) with hb|hb <;> subst b
  · rw [change_same] at hs
    exact Or.inl (Prod.ext rfl (Prod.ext rfl hs.symm))
  · rw [change_one] at hs
    exact Or.inr (Prod.ext rfl (Prod.ext rfl hs.symm))

theorem base_pair (i : BIndex n) (a : EIndex n m) (s u : S) (c : CutWall n)
    {p : Tile n δ τ} (hy : Clear c p.val.1 δ) (hc : ell δ p.val.1 c.1 = 0)
    (hx : (D.trc p).val ∈ strict (edge n m τ ε k))
    (hh : D.h c (D.surf a s (D.trc p)) = D.surf a u (D.trc p)) :
    PairAt D.put (i,a,s) (flipAt i c,a,u) p := by
  have base_same : D.base i (tileChamber p,D.surf a s (D.trc p)) =
      D.base (flipAt i c) (tileChamber p,D.surf a u (D.trc p)) := by
    refine D.base_eq.mpr ⟨rfl,fun e he => ?_,by rw [change_one,hh]⟩
    rw [diff_flip _ _ _ he];exact hc
  refine ⟨base_same,?_⟩
  rintro ⟨j,b,v⟩ q he
  obtain ⟨hy',hd,hv⟩ := (D.base_eq (i := i) (j := j) (y := tileChamber p)
    (w := tileChamber q) (v := D.surf a s (D.trc p)) (u := D.surf b v (D.trc q))).mp he
  rcases two_bits (c := c) (i := i) (j := j)
    (fun e h => by by_contra h';exact (hy e h').ne' (hd e h)) with hj|hj <;> subst j
  · rw [change_same] at hv
    obtain ⟨he',hq⟩ := D.surf_single (i := a) (j := b) (s := s) (u := v) (q := q)
      hx (Prod.ext hy' hv)
    exact ⟨hq.symm,Or.inl (Prod.ext rfl he'.symm)⟩
  · rw [change_one,hh] at hv
    obtain ⟨he',hq⟩ := D.surf_single (i := a) (j := b) (s := u) (u := v) (q := q)
      hx (Prod.ext hy' hv)
    exact ⟨hq.symm,Or.inr (Prod.ext rfl he'.symm)⟩

end Tiling
end
end Helper2.Along

namespace Helper2.Along.Tiling
open Helper6 Helper6.Bent Helper6.Polygon Helper2.Large Filter Topology
noncomputable section
variable {n m : ℕ} {δ τ ε : ℝ} {k : Fin (n+1) → ℕ → ℝ}
  {F X S : Type} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace S]
  {hk : Knots n m τ k} {h0 : 0 < ε} {h1 : ε < 1}
  (D : Tiling hk h0 h1 δ F X S)

def Zone (K : Set (Fin n → ℝ)) : Set X :=
  {v | (∃ i p, coords δ τ p ∈ M n δ τ ∧ D.put i p = v) ∨
    WallNear (coords δ τ) D.put D.sign (M n δ τ) K v}

variable [Finite S] [T2Space X] [CompactSpace (Tile n δ τ)]
  {K : Set (Fin n → ℝ)} (hK : ∀ p : Tile n δ τ, coords δ τ p ∈ interior K)
  {q : Tile n δ τ} (hq : coords δ τ q ∈ M n δ τ)
include hK hq

theorem hit_edge (i : BIndex n) (a : EIndex n m) (s : S) (o : Edge n m) :
    ∃ p : Tile n δ τ, edge n m τ ε k o (D.trc p).1 = 0 ∧ D.put (i,a,s) p ∈ D.Zone K := by
  have hn : 2 ≤ n := by have := hk.three;omega
  obtain ⟨x,hx,hx'⟩ := simple_edge hk h0 h1 o
  let p := D.join (tileChamber q,x)
  have he : D.trc p = x := D.trc_join _ _
  have ho : edge n m τ ε k o (D.trc p).1 = 0 := by rwa [he]
  have hs : ∀ b, b ≠ o → 0 < edge n m τ ε k b (D.trc p).1 := by rwa [he]
  have hy : ∀ c : CutWall n, 0 < ell δ p.val.1 c.1 := ell_pos_of_interior (p := q) hn hq
  have hf := edge_facet hk h0 h1 hn (p := p) (o := o) ⟨q,D.inside hq⟩ hy ho hs
  refine ⟨p,ho,Or.inr (facet_wall (coords_embedding hn) D.cover D.inj
    (j := (i,flipAt a o,D.t o s)) (fun h => flip_ne a o (congrArg (fun v => v.2.1) h))
    (D.esign o s) (hK p) hf ?_)⟩
  have hu : ∀ᶠ z in 𝓝 p, ∀ b, b ≠ o → 0 < edge n m τ ε k b (D.trc z).1 := by
    refine eventually_all.mpr fun b => ?_
    by_cases he : b = o
    · exact Eventually.of_forall fun _ h => (h he).elim
    have h := (edge_open (k := k) (ε := ε) (τ := τ) b).comp
      (continuous_subtype_val.comp D.trc.continuous)
    exact ((h.tendsto p).eventually (lt_mem_nhds (hs b he))).mono fun _ h _ => h
  have h2 : Continuous fun z : Tile n δ τ => z.val.1 := continuous_fst.comp continuous_subtype_val
  filter_upwards [hu,(h2.tendsto p).eventually (full_near hy)] with z hz hz' he'
  refine D.edge_pair i a s o hz' ?_ hz
  obtain ⟨b,_,hb⟩ := to_bent hk h0 h1 ⟨z.val.2,z.2.panel⟩ o he'
  by_cases h : b = o
  · subst b; exact hb
  exact ((hz b h).ne' hb).elim

theorem hit_base (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ)^2) ≤ 1)
    (i : BIndex n) (a : EIndex n m) (s : S) (c : CutWall n)
    (y : Chamber n δ) (hy : ell δ y.1 c.1 = 0) :
    ∃ y' : Chamber n δ, ∃ x : region (edge n m τ ε k),
      ell δ y'.1 c.1 = 0 ∧ D.base i (y',D.surf a s x) ∈ D.Zone K := by
  have hn : 2 ≤ n := by have := hk.three;omega
  obtain ⟨y',hc,hc'⟩ := clear_point hn hδ hb hy
  obtain ⟨u,x,hu,hx,hh⟩ := D.bsign c a s
  let p := D.join (y',x)
  have he : D.trc p = x := D.trc_join _ _
  have hpx : (D.trc p).val ∈ strict (edge n m τ ε k) := he.symm ▸ hx
  have hp := inside_panel hk h0 h1 (q := ⟨p.val.2,p.2.panel⟩) hpx
  have hf := base_facet hn (p := p) (c := c) hq hc hc' hp
  have hput : D.put (i,a,s) p = D.base i (y',D.surf a s x) := by
    change D.base i (tileChamber p,D.surf a s (D.trc p)) = _
    rw [he];rfl
  refine ⟨y',x,hc,hput ▸ (Or.inr (facet_wall (coords_embedding hn) D.cover D.inj
    (i := (i,a,s)) (j := (flipAt i c,a,u)) (fun h => flip_ne i c (congrArg Prod.fst h))
    hu (hK p) hf ?_) : D.put (i,a,s) p ∈ D.Zone K)⟩
  have hs : ∀ᶠ z in 𝓝 p, (D.trc z).val ∈ strict (edge n m τ ε k) := by
    change ∀ᶠ z in 𝓝 p, ∀ b, 0 < edge n m τ ε k b (D.trc z).val
    refine eventually_all.mpr fun b => ?_
    exact (((edge_open b).comp (continuous_subtype_val.comp D.trc.continuous)).tendsto p).eventually
      (lt_mem_nhds (hpx b))
  have h2 : Continuous fun z : Tile n δ τ => z.val.1 := continuous_fst.comp continuous_subtype_val
  have h3 := D.trc.continuous.tendsto p
  rw [he] at h3
  filter_upwards [hs,(h2.tendsto p).eventually (clear_near hc'),h3.eventually hh]
    with z hz hz' hz'' he'
  exact D.base_pair i a s u c hz' he' hz hz''

end
end Helper2.Along.Tiling

namespace Helper2.Along.Tiling
open Helper6 Helper6.Bent Helper6.Polygon Helper2.Large Filter Topology Finset
noncomputable section
variable {n m : ℕ} {δ τ ε : ℝ} {k : Fin (n+1) → ℕ → ℝ}

theorem chamber_joined (C : Set (CutWall n)) :
    _root_.IsPreconnected {y : Chamber n δ | ∀ c ∈ C, ell δ y.val c.1 = 0} := by
  apply IsEmbedding.subtypeVal.toIsInducing.isPreconnected_image.mp
  apply Convex.isPreconnected
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb hab
  have hm : a • y.val + b • z.val ∈ Chamber n δ := by
    constructor
    · rw [lam_comb _ _ hab,y.2.1,z.2.1];ring
    intro c
    rw [ell_comb _ _ hab]
    exact add_nonneg (mul_nonneg ha (y.2.2 c)) (mul_nonneg hb (z.2.2 c))
  refine ⟨⟨_,hm⟩,fun c hc => ?_,rfl⟩
  change ell δ (a • y.val + b • z.val) c.1 = 0
  rw [ell_comb _ _ hab,hy c hc,hz c hc];ring

theorem polygon_joined (C : Set (Edge n m)) :
    _root_.IsPreconnected {x : region (edge n m τ ε k) | ∀ o ∈ C, edge n m τ ε k o x.val = 0} := by
  apply IsEmbedding.subtypeVal.toIsInducing.isPreconnected_image.mp
  apply Convex.isPreconnected
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  have hm : a • x.val + b • y.val ∈ region (edge n m τ ε k) := by
    intro o
    rw [edge_comb _ _ hab]
    exact add_nonneg (mul_nonneg ha (x.2 o)) (mul_nonneg hb (y.2 o))
  refine ⟨⟨_,hm⟩,fun o ho => ?_,rfl⟩
  change edge n m τ ε k o (a • x.val + b • y.val) = 0
  rw [edge_comb _ _ hab,hx o ho,hy o ho];ring

variable {F X S V : Type} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace S]
  {hk : Knots n m τ k} {h0 : 0 < ε} {h1 : ε < 1}
  (D : Tiling hk h0 h1 δ F X S)
  [Finite S] [T2Space X] [CompactSpace (Tile n δ τ)]
  {K : Set (Fin n → ℝ)} (hK : ∀ p : Tile n δ τ, coords δ τ p ∈ interior K)
  {q : Tile n δ τ} (hq : coords δ τ q ∈ M n δ τ)
include hK hq

theorem along_edge (i : BIndex n)
    {u : Pieces n m S → Tile n δ τ → V} (hu : Across (D.Zone K) (D.base i) D.piece u)
    (a : EIndex n m) (s : S) (o : Edge n m) (p : Tile n δ τ)
    (hp : edge n m τ ε k o (D.trc p).1 = 0) :
    u (a,s) p = u (flipAt a o,D.t o s) p := by
  let R := Chamber n δ × region (edge n m τ ε k)
  let U := {p : R | edge n m τ ε k o p.2.val = 0}
  have hc : _root_.IsPreconnected U := by
    convert (chamber_joined (n := n) (δ := δ) ∅).prod
      (polygon_joined (τ := τ) (ε := ε) (k := k) {o}) using 1
    ext ⟨y,x⟩;simp [U];exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  have hh := hu (a,s) (flipAt a o,D.t o s) R _ U hc D.join D.join
    D.join.continuous D.join.continuous
  have he (v : R) (hv : v ∈ U) : D.piece (a,s) (D.join v) =
      D.piece (flipAt a o,D.t o s) (D.join v) := by
    refine D.piece_eq.mpr ⟨rfl,fun b hb => ?_,by rw [change_one]⟩
    rw [diff_flip _ _ _ hb,D.trc_join]
    exact hv
  obtain ⟨p',hp',hz⟩ := D.hit_edge hK hq i a s o
  have hhit : ∃ v ∈ U, D.base i (D.piece (a,s) (D.join v)) ∈ D.Zone K :=
    ⟨(tileChamber p',D.trc p'),hp',by rw [D.join_trc];exact hz⟩
  simpa only [D.join_trc] using hh he hhit (tileChamber p,D.trc p) hp

theorem edges_glue (i : BIndex n) (u : Pieces n m S → Tile n δ τ → V)
    (hu : Across (D.Zone K) (D.base i) D.piece u) :
    ∀ a p b q, D.piece a p = D.piece b q → u a p = u b q := by
  rintro ⟨a,s⟩ p ⟨b,s'⟩ q he
  obtain ⟨rfl,hd,rfl⟩ := D.piece_eq.mp he
  exact transport_gen D.t (i := a) (j := b) (fun o => edge n m τ ε k o (D.trc p).1 = 0)
    hd (fun a s => u (a,s) p) (fun a s o => D.along_edge hK hq i hu a s o p) s

variable (hδ : 0 < δ) (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ)^2) ≤ 1)
include hδ hb

theorem along_base {u : BIndex n → Chamber n δ × F → V}
    (hu : Across (D.Zone K) id D.base u) (i : BIndex n)
    (c : CutWall n) (y : Chamber n δ) (v : F) (hc : ell δ y.1 c.1 = 0) :
    u i (y,v) = u (flipAt i c) (y,D.h c v) := by
  obtain ⟨a,s,x,rfl⟩ := D.surf_surj v
  let R := Chamber n δ × region (edge n m τ ε k)
  let U := {p : R | ell δ p.1.val c.1 = 0}
  have hU : _root_.IsPreconnected U := by
    convert (chamber_joined (n := n) (δ := δ) {c}).prod
      (polygon_joined (τ := τ) (ε := ε) (k := k) (m := m) ∅) using 1
    ext ⟨y,x⟩;simp [U];exact ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
  let f : R → Chamber n δ × F := fun p => (p.1,D.surf a s p.2)
  let g : R → Chamber n δ × F := fun p => (p.1,D.h c (D.surf a s p.2))
  have hf : Continuous f := continuous_fst.prodMk ((D.surf a s).continuous.comp continuous_snd)
  have hg : Continuous g := continuous_fst.prodMk ((D.h c).continuous.comp
    ((D.surf a s).continuous.comp continuous_snd))
  have he (p : R) (hp : p ∈ U) : D.base i (f p) = D.base (flipAt i c) (g p) := by
    refine D.base_eq.mpr ⟨rfl,fun d hd => ?_,by rw [change_one]⟩
    rw [diff_flip _ _ _ hd]; exact hp
  obtain ⟨y',x',hc',hz⟩ := D.hit_base hK hq hδ hb i a s c y hc
  exact hu i (flipAt i c) R _ U hU f g hf hg he ⟨(y',x'),hc',hz⟩ (y,x) hc

theorem base_glue (u : BIndex n → Chamber n δ × F → V) (hu : Across (D.Zone K) id D.base u) :
    ∀ i x j y, D.base i x = D.base j y → u i x = u j y := by
  rintro i ⟨y,v⟩ j ⟨w,v'⟩ he
  obtain ⟨rfl,hd,rfl⟩ := D.base_eq.mp he
  exact transport_gen D.h (i := i) (j := j) (fun c => ell δ y.1 c.1 = 0) hd
    (fun i v => u i (y,v)) (fun i v c => D.along_base hK hq hδ hb hu i c y v) v

end
end Helper2.Along.Tiling

namespace Helper2.Along.Tiling
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Helper6 Helper6.Bent Helper6.Polygon Helper2.Large Filter Topology
noncomputable section
variable {n m : ℕ} {δ τ ε r : ℝ} {k : Fin (n+1) → ℕ → ℝ}
  {F X S : Type} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace S]
  {hk : Knots n m τ k} {h0 : 0 < ε} {h1 : ε < 1}
  (D : Tiling hk h0 h1 δ F X S)
  [Finite S] [T2Space X] [CompactSpace (Tile n δ τ)]
  [CompactSpace (Chamber n δ)] [CompactSpace F] [T2Space F]

theorem orient (hδ : 0 < δ) (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ)^2) ≤ 1)
    (P : Plan n δ τ r) (hX : Chd X n)
    {q : Tile n δ τ} (hq : coords δ τ q ∈ M n δ τ) {a : Cn (Tile n δ τ) n}
    (ha : a ∈ Zr (Tile n δ τ) {q} n) :
    ∃ o, OrientAt X n o ∧ ∀ s, o (D.put s q) - D.sign s • push (D.put s) n a ∈
      Br X {D.put s q} n := by
  have hn : 2 ≤ n := by have := hk.three;omega
  have hn' : 1 ≤ n := by omega
  have hc := coords_embedding (δ := δ) (τ := τ) hn
  have hd := coords_dense hn P
  have hD : Dense {x | ∃ i p, coords δ τ p ∈ M n δ τ ∧ D.put i p = x} := by
    intro x
    obtain ⟨i,p,rfl⟩ := D.cover x
    have hsub : D.put i '' (coords (n := n) δ τ ⁻¹' M n δ τ) ⊆
        {x | ∃ j z, coords δ τ z ∈ M n δ τ ∧ D.put j z = x} := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨i,z,hz,rfl⟩
    exact closure_mono hsub (image_closure_subset_closure_image (D.put i).continuous ⟨p,hd p,rfl⟩)
  obtain ⟨R,hR⟩ := (isCompact_range (coords (n := n) δ τ).continuous).isBounded.subset_ball 0
  let K := Metric.ball (0 : Fin n → ℝ) R
  have hK : ∀ p : Tile n δ τ, coords δ τ p ∈ interior K := fun p => by
    unfold K; rw [Metric.isOpen_ball.interior_eq]; exact hR (Set.mem_range_self p)
  have hta : ∀ i p, coords δ τ p ∈ M n δ τ → D.put i p ∈ D.Zone K :=
    fun i p hp => Or.inl ⟨i,p,hp,rfl⟩
  obtain ⟨o,ho,he⟩ := orient_on_walls hn' hX hc D.put D.sign isOpen_interior interior_subset
    (K := K) Metric.isBounded_ball (interior_subset.trans hR) D.inj D.open_put hD hta
    (fun _ h => h) hq ha
  have hpiece (i : BIndex n) (j : Pieces n m S) : Carries (D.Zone K) o (D.base i ∘ D.piece j) :=
    extend_tile hn' hX (D.put (i,j)).continuous hd
      (tile_basis hc coords_range_convex.interior interior_subset) ho
      (fun z hz => hta (i,j) z hz)
  have hbase (i : BIndex n) : Carries (D.Zone K) o (D.base i) :=
    glue hn' hX (D.base i).continuous D.piece D.piece_surj (hpiece i) (D.edges_glue hK hq i)
  exact finish (p := fun s => D.put s q) (a := fun s => D.sign s • push (D.put s) n a)
    (fun s => hta s q hq) he
    (glue hn' hX continuous_id D.base D.base_surj hbase (D.base_glue hK hq hδ hb))

end
end Helper2.Along.Tiling

namespace Helper2.Along
open Helper6 Helper6.Bent Helper6.Polygon Filter Topology
noncomputable section
variable {n m : ℕ} {τ ε : ℝ} {k : Fin (n+1) → ℕ → ℝ}

theorem inward_top {x : region (edge n m τ ε k)}
    (he : edge n m τ ε k (.inl ()) x.1 = 0)
    (hx : ∀ a, a ≠ .inl () → 0 < edge n m τ ε k a x.1)
    {U : Set (region (edge n m τ ε k))} (h : U ∈ 𝓝 x) :
    ∃ y ∈ U, y.val ∈ strict (edge n m τ ε k) := by
  obtain ⟨V,hV,hsub⟩ := Filter.mem_comap.mp
    (show U ∈ comap Subtype.val (𝓝 x.val) by
      rwa [← IsEmbedding.subtypeVal.toIsInducing.nhds_eq_comap])
  let f := fun t : ℝ => (x.1.1,x.1.2-t)
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x.val) := by
    have hh : Continuous f := by unfold f;fun_prop
    simpa [f] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a, 0 < edge n m τ ε k a (f t) := by
    refine eventually_all.mpr fun a => ?_
    by_cases ha : a = .inl ()
    · subst a
      filter_upwards [self_mem_nhdsWithin] with t ht
      change (0:ℝ) < t at ht
      change (n:ℝ)*x.val.1 - x.val.2 = 0 at he
      change 0 < (n:ℝ)*x.val.1 - (x.val.2-t)
      linarith
    exact ((edge_open a).continuousAt.tendsto.comp hf).eventually (lt_mem_nhds (hx a ha))
  obtain ⟨t,ht,ht'⟩ := (hi.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ V from hf hV)).exists
  exact ⟨⟨f t,fun a => (ht a).le⟩,hsub ht',ht⟩

end
end Helper2.Along

namespace Helper6.Twin.Board.Stage
open OMA.S_mo_8724.TopH Helper6.Polygon Helper6.Bent Helper2.Along Filter Topology
noncomputable section
variable {n m : ℕ} {S X F : Type} [TopologicalSpace X] [Nonempty S] [Finite S] {d : Sheets n S X}
  {τ r η : ℝ} {D : Board d m τ r η} {H : D.All} [TopologicalSpace F]
  (B : D.Stage H F)

theorem quiet (c : CutWall n) (i : Index n m) (s : State d) (v : Count n) :
    ∃ (s' : State d) (x : region D.l), d.sign s'.p = -d.sign s.p ∧ x.val ∈ strict D.l ∧
      ∀ᶠ z in 𝓝 x, B.h c (B.put i s v z) = B.put i s' (Walls.flip c v) z := by
  obtain ⟨x,hx,hx'⟩ := simple_edge D.hk D.pos D.lt (.inl ())
  have hfar (A : Route c) (ha : A.Near r η (D.back x.val)) : False := by
    rcases D.active_run x.property hx ha with ⟨j,h,_⟩|⟨j,h,_⟩ <;> cases h
  let s' := D.rho H c s x.val
  have hρ : ∀ᶠ z in 𝓝 x, D.rho H c s z.val = s' := by
    have ht : Tendsto Subtype.val (𝓝 x) (𝓝[region D.l] x.val) := tendsto_nhdsWithin_iff.mpr
      ⟨continuous_subtype_val.tendsto x,Eventually.of_forall fun z => z.2⟩
    exact ht.eventually (D.rho_local H c s x.property fun A ha => (hfar A ha).elim)
  letI : Finite (D.Bar c) := D.finite_bar c
  have hz : ∀ᶠ y in 𝓝 x, ∀ z : D.Bar c, z.ht H y.val ∉ Set.Icc 8 9 := by
    refine eventually_all.mpr fun z => ?_
    have hh : Continuous (z.ht H) := (H c z.path).cont _ _
    exact (hh.comp continuous_subtype_val).continuousAt.eventually
      (isClosed_Icc.isOpen_compl.eventually_mem
        (show z.ht H x.val ∉ Set.Icc 8 9 from fun hh => hfar _ (z.near_core H x.property hh)))
  have ha : ∀ᶠ z in 𝓝 x, B.h c (B.put i s v z) = B.put i s' (Walls.flip c v) z := by
    filter_upwards [hρ,hz] with z hz h
    rcases B.move c i s v z with he|⟨w,u,j,s'',x',_,hw,_⟩
    · rw [he,hz]
    exact (h w hw).elim
  obtain ⟨y,hy,hy'⟩ := inward_top hx hx' (eventually_eventually_nhds.mpr ha)
  exact ⟨s',y,d.neg _ _,hy',hy⟩

end
end Helper6.Twin.Board.Stage

namespace Helper2.Large
open Helper6 Topology
variable {n : ℕ} {δ : ℝ} {F : Type} [TopologicalSpace F] {hδ : 0 < δ}
  {hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ) ^ 2) ≤ 1}
  {h : CutWall n → F ≃ₜ F} {h2 : ∀ c, h c * h c = 1}
  {hc : ∀ c d : CutWall n, c.1 ⊆ d.1 → Commute (h c) (h d)}

theorem bundlePt_eq {i j : CutWall n → Bool} {y w : Chamber n δ} {v u : F} :
    bundlePt (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc) i y v = bundlePt j w u ↔
      y = w ∧ (∀ c, i c ≠ j c → ell δ y.val c.1 = 0) ∧ change h i j v = u := by
  let Z := baseCore hδ hb h h2 hc
  have htr (hbq : baseOf i y = baseOf j w) :
      bundlePt (hδ := hδ) (hb := hb) (h := h) (h2 := h2) (hc := hc) j w (change h i j v) =
      bundlePt i y v := by
    have hi : baseOf i y ∈ Z.baseSet i := baseOf_mem i y
    have hj : baseOf i y ∈ Z.baseSet j := by rw [hbq];exact baseOf_mem j w
    unfold bundlePt
    rw [← hbq]
    exact congrArg (fun b => (⟨baseOf i y,b⟩ : Z.TotalSpace))
      (Z.coordChange_comp i j (Z.indexAt _) _ ⟨⟨hi,hj⟩,Z.mem_baseSet_at _⟩ v)
  constructor
  · intro he
    have hbq : baseOf i y = baseOf j w := congrArg Bundle.TotalSpace.proj he
    obtain ⟨hw,hd⟩ := baseOf_eq hbq
    have hj : baseOf j w ∈ Z.baseSet j := baseOf_mem j w
    have he' : (baseOf j w,change h i j v) = (baseOf j w,u) :=
      (Z.localTriv j).toOpenPartialHomeomorph.symm.injOn ⟨hj,trivial⟩ ⟨hj,trivial⟩
        ((htr hbq).trans he)
    exact ⟨hw,hd,congrArg Prod.snd he'⟩
  · rintro ⟨rfl,hd,rfl⟩
    refine (htr ?_).symm
    refine Subtype.ext (Prod.ext rfl (funext fun c => ?_))
    change Helper6.side (i c) (Real.sqrt (ell δ y.1 c.1)) = Helper6.side (j c) (Real.sqrt (ell δ y.1 c.1))
    by_cases he : i c = j c
    · rw [he]
    simp [hd c he,Helper6.side]

end Helper2.Large

namespace Helper2.Along
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Helper6 Helper6.Bent Helper6.Polygon Helper2.Large Filter Topology
open scoped Manifold ContDiff
noncomputable section
variable {n m : ℕ} {δ τ r ε : ℝ} {k : Fin (n+1) → ℕ → ℝ}
  {Sh Sh0 S X : Type} [TopologicalSpace X] [TopologicalSpace Sh] [DiscreteTopology Sh] [Finite Sh]
  {t : Edge n m → Sh → Sh}

/-- Smooth wall transformations, their effect at a regular point, and a compatible map on tiles. -/
structure ModelData (P : Plan n δ τ r) (d : Sheets n S X) (hk : Knots n m τ k)
    (h0 : 0 < ε) (h1 : ε < 1) (T : Laws (edge n m τ ε k) t) (e : Sh ≃ Sh0 × S) where
  h : CutWall n → ((hk.regular h0 h1).surface T).Carrier ≃ₜ ((hk.regular h0 h1).surface T).Carrier
  h2 : ∀ c, h c * h c = 1
  hc : ∀ c b : CutWall n, c.1 ⊆ b.1 → Commute (h c) (h b)
  smooth : ∀ c, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (h c)
  esign : ∀ a s, d.sign (e (t a s)).2 = -d.sign (e s).2
  bsign : ∀ c i s, ∃ (u : Sh) (x : region (edge n m τ ε k)),
    d.sign (e u).2 = -d.sign (e s).2 ∧ x.val ∈ strict (edge n m τ ε k) ∧
      ∀ᶠ z in 𝓝 x, h c ((hk.regular h0 h1).place T i s z) = (hk.regular h0 h1).place T i u z
  φ : EIndex n m → Sh → C(Chamber n δ × region (edge n m τ ε k),X)
  edge_eq : ∀ i s y (x : region (edge n m τ ε k)) a, edge n m τ ε k a x.val = 0 → φ i s (y,x) = φ (toggle i a) (t a s) (y,x)
  wall_eq : ∀ (c : CutWall n) i s (y : Chamber n δ) x, ell δ y.val c.1 = 0 →
    ∃ j u x', h c ((hk.regular h0 h1).place T i s x) = (hk.regular h0 h1).place T j u x' ∧
      φ i s (y,x) = φ j u (y,x')
  image : ∀ i s y x, ∃ w : Dl n, φ i s (y,x) = d.cell (e s).2 w ∧
    (w = P.map (tileOf y ((hk.bend h0 h1).symm x)) ∨
      (∃ j, (P.map (tileOf y ((hk.bend h0 h1).symm x))).val j = 0) ∧ ∃ j, w.val j = 0)

namespace ModelData
variable {P : Plan n δ τ r} {d : Sheets n S X}
  {hk : Knots n m τ k} {h0 : 0 < ε} {h1 : ε < 1}
  {T : Laws (edge n m τ ε k) t} {e : Sh ≃ Sh0 × S} (B : ModelData P d hk h0 h1 T e)
  (hδ : 0 < δ) (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ)^2) ≤ 1)

def tiles : Tiling hk h0 h1 δ ((hk.regular h0 h1).surface T).Carrier
    (baseCore hδ hb B.h B.h2 B.hc).TotalSpace Sh where
  t := T.action
  h := B.h
  surf i s := ⟨(hk.regular h0 h1).place T i s,(hk.regular h0 h1).place_continuous T i s⟩
  base i := ⟨fun p => bundlePt i p.1 p.2, continuous_bundlePt i⟩
  surf_surj := (hk.regular h0 h1).place_surj T
  base_surj v := by
    obtain ⟨i,y,w,rfl⟩ := bundlePt_surj v
    exact ⟨i,(y,w),rfl⟩
  surf_eq := (hk.regular h0 h1).place_eq T
  base_eq := bundlePt_eq
  e s := d.sign (e s).2
  esign := B.esign
  bsign := B.bsign

theorem descend : ∃ f : C((baseCore hδ hb B.h B.h2 B.hc).TotalSpace,X),
    ∀ (s : Raw n m Sh) z, ∃ w : Dl n, f ((B.tiles hδ hb).put s z) = d.cell (e s.2.2).2 w ∧
      (w = P.map z ∨ (∃ j, (P.map z).val j = 0) ∧ ∃ j, w.val j = 0) := by
  let D := hk.regular h0 h1
  obtain ⟨f,hf⟩ := bundle_map_of_tiles (n := n) D T hδ hb B.h B.h2 B.hc
    (fun _ => B.φ) (fun _ => B.edge_eq)
    (fun ψ hψ i j y v hy => by
      refine transport_gen B.h (P := fun c => ell δ y.1 c.1 = 0) hy (fun b w => ψ b (y,w))
        (fun b w c hcy => ?_) v
      obtain ⟨a,s,x,rfl⟩ := D.place_surj T w
      obtain ⟨a',s',x',hx',he⟩ := B.wall_eq c a s y x hcy
      change ψ b (y,D.place T a s x) = ψ (flipAt b c) (y,B.h c (D.place T a s x))
      rw [hψ,hx',hψ]
      exact he)
  refine ⟨f,fun s z => ?_⟩
  let x := foot hk h0 h1 z
  obtain ⟨w,hw,he⟩ := B.image s.2.1 s.2.2 (tileChamber z) x
  have hx : tileOf (tileChamber z) ((hk.bend h0 h1).symm x) = z := (B.tiles hδ hb).join_trc z
  rw [hx] at he
  exact ⟨w,(hf s.1 s.2.1 s.2.2 (tileChamber z) x).trans hw,he⟩

end ModelData
end
end Helper2.Along

namespace Helper2.Along
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Helper6 Helper6.Bent Helper6.Polygon Helper2.Large Topology
open scoped Manifold ContDiff
noncomputable section
variable {n : ℕ} {δ τ r : ℝ}

def Prepared (P : Plan n δ τ r) : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] [Nonempty S]
    (ν : Fin (n+1) → Equiv.Perm I) (d : Sheets n S (Gluing ν)),
    ∃ (m : ℕ) (k : Fin (n+1) → ℕ → ℝ) (ε : ℝ) (hk : Knots n m τ k) (h0 : 0 < ε) (h1 : ε < 1)
      (Sh : Type) (_ : TopologicalSpace Sh) (_ : DiscreteTopology Sh) (_ : Finite Sh)
      (Sh0 : Type) (_ : Finite Sh0) (_ : Nonempty Sh0)
      (t : Edge n m → Sh → Sh) (T : Laws (edge n m τ ε k) t) (e : Sh ≃ Sh0 × S),
      Nonempty (ModelData P d hk h0 h1 T e)

theorem panels_of_prepared (hn : 2 ≤ n) {P : Plan n δ τ r} (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ)^2) ≤ 1)
    (H : Prepared P) : Panels P hδ hb := by
  classical
  intro I S _ _ _ ν a d ha
  obtain ⟨m,k,ε,hk,h0,h1,Sh,_,_,_,Sh0,_,_,t,T,e,⟨B⟩⟩ := H I S ν d
  let D := hk.regular h0 h1
  let U := B.tiles hδ hb
  letI : Fintype Sh0 := Fintype.ofFinite _
  have : Nonempty Sh := ⟨e.symm (Classical.arbitrary Sh0,Classical.arbitrary S)⟩
  have hreg : (region (edge n m τ ε k)).Nonempty :=
    ⟨_,(foot hk h0 h1 (P.back P.patch.mid)).2⟩
  have hF : IsSmooth (D.surface T) := D.surface_smooth T
  have cF : CompactSpace (D.surface T).Carrier := D.surface_compact T
  have nF : Nonempty (D.surface T).Carrier := D.surface_nonempty T hreg
  obtain ⟨E,_,g,_⟩ := carried_bundle hn (D.surface T) hF cF nF hδ hb B.h B.h2 B.hc B.smooth
  have := E.hausdorff
  have := g.symm.isEmbedding.t2Space
  have := (D.surface T).hausdorff
  have := tile_compact (τ := τ) hn hδ
  have := chamber_compact (n := n) hδ
  obtain ⟨f,hf⟩ := B.descend hδ hb
  let R : P.Tiles (fun s : BendIx n m Sh0 × S => a s.2) f := {
    put := fun s => U.put (ixOf e s)
    cover := by
      intro x
      obtain ⟨s,z,hs⟩ := U.cover x
      refine ⟨((s.1,s.2.1,(e s.2.2).1),(e s.2.2).2),z,?_⟩
      simp only [ixOf,Prod.mk.eta,Equiv.symm_apply_apply]
      exact hs
    sep := by
      intro z hz
      have hu : Function.Injective (fun j : Raw n m Sh => U.put j z) :=
        sep_of_bend hk h0 h1 D T (hδ := hδ) (hb := hb)
          (h := B.h) (h2 := B.h2) (hc := B.hc) z hz
      exact hu.comp (ixOf_injective e)
    image := by
      intro s z
      obtain ⟨w,hw,he⟩ := hf (ixOf e s) z
      have hi : (e (ixOf e s).2.2).2 = s.2 := by simp only [ixOf,Equiv.apply_symm_apply]
      rw [hi,ha] at hw
      rcases he with he|he
      · exact Or.inl (hw.trans (congrArg _ he))
      · change _ ∨ _ ∧ ∃ i, (Gluing.coord ν (f ((B.tiles hδ hb).put (ixOf e s) z))).val i = 0
        rw [hw,Gluing.coord_incl]
        exact Or.inr he }
  refine ⟨D.surface T,B.h,B.h2,B.hc,hF,cF,nF,B.smooth,BendIx n m Sh0,inferInstance,
    inferInstance,f,R,signed_of_orient R ?_⟩
  have hpiece := push_Zr P.back (back_injective P) P.patch.restrict.choose_spec.1
  rw [Set.image_singleton] at hpiece
  obtain ⟨o,ho,he⟩ := U.orient hδ hb P (chd_of_homeomorph g chd_of_charts)
    (back_interior P P.patch.mid) hpiece
  refine ⟨o,ho,fun s => ?_⟩
  have hsign : U.sign (ixOf e s) = d.sign s.2 := by
    change d.sign (e (ixOf e s).2.2).2 = _
    simp only [ixOf,Equiv.apply_symm_apply]
  have hh := he (ixOf e s)
  rw [hsign] at hh
  exact hh

end
end Helper2.Along

namespace Helper6.Polygon
open OMA.S_mo_8724 Topology
noncomputable section
variable {C S : Type} {l : C → Plane → ℝ} {t : C → S → S}
  [Fintype C] [TopologicalSpace S] [DiscreteTopology S] [Finite S]

def Regular.readPlane (D : Regular l) (T : Laws l t) : C((D.surface T).Carrier,region l) :=
  ⟨fun q => ⟨((D.core T).proj q).val.1,in_region _⟩,
    (continuous_fst.comp (continuous_subtype_val.comp (D.core T).continuous_proj)).subtype_mk _⟩

theorem Regular.read_place (D : Regular l) (T : Laws l t) (i s x) :
    D.readPlane T (D.place T i s x) = x := rfl

end
end Helper6.Polygon

namespace Helper6.Twin.Board
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Helper6.Polygon Helper6.Bent Helper2.Along Helper2.Large
open scoped Manifold ContDiff
noncomputable section
variable {n m : ℕ} {S X : Type} [TopologicalSpace X] [Nonempty S] [Finite S]
  {d : Sheets n S X} {δ τ r η : ℝ}
  (D : Board d m τ r η) (H : D.All) (M : Tags d)

abbrev Sh (d : Sheets n S X) := State d × Count n

abbrev acts : Laws D.l (Walls.bitAct (CutWall n) D.t) := Walls.bit_laws D.laws
abbrev fiber := D.reg.surface D.acts

include M in
theorem actual :
    ∃ B : D.Stage H D.fiber.Carrier,
      (∀ i s v x, B.put i s v x = D.reg.place D.acts i (s,v) x) ∧
      (∀ c, ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (B.h c)) := by
  haveI : ∀ c, Finite (D.Bar c) := D.finite_bar
  obtain ⟨h,h2,hc,hs,hm⟩ := (D.pattern H M).realize D.reg D.laws
  let B : D.Stage H D.fiber.Carrier := {
    put := fun i s v => ⟨D.reg.place D.acts i (s,v),D.reg.place_continuous D.acts i (s,v)⟩
    surj := by
      intro q
      obtain ⟨i,⟨s,v⟩,x,hx⟩ := D.reg.place_surj D.acts q
      exact ⟨i,s,v,x,hx⟩
    proj := D.reg.readPlane D.acts
    read := fun i s v x => D.reg.read_place D.acts i (s,v) x
    toggle := fun i s v x o ho => Walls.wall_place D.reg D.acts i (s,v) ho
    h := h
    sq := fun c q => DFunLike.congr_fun (h2 c) q
    comm := fun c b hcb q => DFunLike.congr_fun (hc c b hcb) q
    move := by
      intro c i s v x
      rcases hm c i s v x with he|⟨z,u,j,s',x',hu,hx,hx',hu',hu'',he⟩
      · exact Or.inl he
      · exact Or.inr ⟨z,u,j,s',x',hu.1,hx,hx',hu',hu'',he⟩ }
  exact ⟨B,fun _ _ _ _ => rfl,hs⟩

end
end Helper6.Twin.Board

namespace Helper6.Twin.Board
open OMA.S_mo_8724 OMA.S_mo_8724.TopH Helper6.Polygon Helper6.Bent Helper2.Along Helper2.Large
open scoped Manifold ContDiff
noncomputable section
variable {n m : ℕ} {S X : Type} [TopologicalSpace X] [Nonempty S] [Finite S]
  {δ τ r η : ℝ} {P : Plan n δ τ r}

abbrev Extra (d : Sheets n S X) :=
  ((Face n → Bool) × Big.Om (Big.mark d) × Big.Om (Big.mark d) × Bool × Bool) × Count n

def splitSheets (d : Sheets n S X) : Sh (Big.mark d) ≃ Extra d × S where
  toFun p := (((p.1.p.2,p.1.g,p.1.h,p.1.i,p.1.j),p.2),p.1.p.1)
  invFun q := (⟨(q.2,q.1.1.1),q.1.1.2.1,q.1.1.2.2.1,q.1.1.2.2.2.1,q.1.1.2.2.2.2⟩,q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem model (N : Narrow P η) (d : Sheets n S X) (D : Board (Big.mark d) m τ r η) (H : D.All) :
    Nonempty (ModelData P d D.hk D.pos D.lt D.acts (splitSheets d)) := by
  obtain ⟨B,hB,hs⟩ := D.actual H (markedTags d)
  refine ⟨{ h := B.h
            h2 := fun c => Homeomorph.ext (B.sq c)
            hc := ?_
            smooth := hs
            esign := fun a s => D.gate.neg a s.1
            bsign := ?_
            φ := fun i p => B.paint N i p.1 p.2
            edge_eq := fun i p y x a he => B.edge_eq N i p.1 p.2 y x a he
            wall_eq := ?_
            image := ?_ }⟩
  · intro c b hcb
    by_cases he : c = b
    · rw [he]
    exact Homeomorph.ext (B.comm c b ⟨he,Or.inl hcb⟩)
  · rintro c i ⟨s,v⟩
    obtain ⟨u,x,hu,hx,he⟩ := B.quiet c i s v
    refine ⟨(u,Walls.flip c v),x,hu,hx,?_⟩
    filter_upwards [he] with z hz
    rw [hB,hB] at hz
    exact hz
  · rintro c i ⟨s,v⟩ y x hy
    obtain ⟨j,u,x',he,hφ⟩ := B.wall_eq N i s v y x hy
    rw [hB,hB] at he
    exact ⟨j,(u,Walls.flip c v),x',he,hφ⟩
  · rintro i ⟨s,v⟩ y x
    exact ⟨_,rfl,B.boundary N i s v y x⟩

theorem prepared (P : Plan n δ τ r) (h : Scale n τ r) (hδ : 0 < δ)
    (hb : δ * (1 + (Fintype.card (Fin (n - 1)) : ℝ)^2) ≤ 1) : Prepared P := by
  have := tile_compact (τ := τ) (by have := h.hn;omega : 2 ≤ n) hδ
  obtain ⟨η,N⟩ := narrow_exists P h hδ hb
  intro I S _ _ _ ν d
  obtain ⟨m,D,⟨H⟩⟩ := layout_exists N.fine (Big.mark d)
  exact ⟨m,D.k,D.ε,D.hk,D.pos,D.lt,Sh (Big.mark d),inferInstance,inferInstance,inferInstance,
    Extra d,inferInstance,inferInstance,Walls.bitAct (CutWall n) D.t,D.acts,splitSheets d,
    model N d D H⟩

end
end Helper6.Twin.Board

open OMA.S_mo_8724
theorem OMA.solution : type_of% @OMA.S_mo_8724.main := by
  apply Helper6.main_of_panels
  intro n hn δ τ r h hδ hb P
  have ready := Helper6.Twin.Board.prepared P ⟨h,hn⟩ hδ hb
  exact Helper2.Along.panels_of_prepared (by omega) hδ hb ready
