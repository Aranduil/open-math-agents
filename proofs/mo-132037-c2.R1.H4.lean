import OMAReductions.R_mo_132037_c2_R1

-- Credit: @Qwert-ly
-- Credit: @MonMothma1ABY
-- Credit: @max-otc
-- Source: https://mathoverflow.net/questions/132037
-- Group actions with finite stabilizers and compact quotients

noncomputable section
open Classical CategoryTheory Finsupp

instance (priority := 5000) repModule {G : Type} [Monoid G] (B : Rep.{0} ℤ G) :
    Module ℤ B := B.hV2

namespace HNNThird

variable {G H X Y M : Type} [Group G] [Group H]
  [AddCommGroup M] [Module ℤ M]

abbrev Z (G : Type) [Group G] := Rep.trivial ℤ G ℤ

lemma basis {u v : (X →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ x, u (single x 1) = v (single x 1)) : u = v :=
  (Finsupp.lift M ℤ X).symm.injective (funext h)

lemma basis₂ {u v : (X →₀ Y →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ x y, u (single x (single y 1)) = v (single x (single y 1))) : u = v :=
  Finsupp.lhom_ext' fun x => basis (h x)

abbrev P (G X : Type) [Group G] [MulAction G X] : Rep.{0} ℤ G :=
  Rep.of (X := X →₀ ℤ) {
    toFun := fun g => Finsupp.lmapDomain ℤ ℤ (g • ·)
    map_one' := by apply basis; intro x; simp
    map_mul' := by intro g h; apply basis; intro x; simp [mul_smul] }

lemma act [MulAction G X] (g : G) (x : X) :
    (P G X).ρ g (single x 1) = single (g • x) 1 := by
  change Finsupp.lmapDomain ℤ ℤ (fun y : X => g • y) (single x 1) = _
  simp

abbrev Cos (i : H →* G) := G ⧸ i.range
abbrev Ind (i : H →* G) := P G (Cos i)
abbrev pt (i : H →* G) (w : G) : Cos i := QuotientGroup.mk w
abbrev gen (i : H →* G) (w : G) : Ind i := single (pt i w) 1

lemma act_gen (i : H →* G) (g w : G) :
    (Ind i).ρ g (gen i w) = gen i (g * w) := act g (pt i w)

lemma pt_mul (i : H →* G) (w : G) (h : H) : pt i (w * i h) = pt i w :=
  QuotientGroup.mk_mul_of_mem w ⟨h, rfl⟩

lemma pt_fix (i : H →* G) (h : H) : i h • pt i 1 = pt i 1 := by
  change pt i (i h * 1) = _
  simpa only [mul_one, one_mul] using pt_mul i 1 h

lemma gen_fix (i : H →* G) (h : H) : (Ind i).ρ (i h) (gen i 1) = gen i 1 := by
  rw [gen, act, pt_fix]

lemma ind_ext (i : H →* G) {u v : (Cos i →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ w, u (gen i w) = v (gen i w)) : u = v :=
  basis fun x => QuotientGroup.induction_on x h

def descend (i : H →* G) (f : G → M) : (Cos i →₀ ℤ) →ₗ[ℤ] M :=
  Finsupp.lift M ℤ _ fun x : Cos i => f x.out

lemma descend_gen (i : H →* G) (f : G → M)
    (hf : ∀ w h, f (w * i h) = f w) (w : G) : descend i f (gen i w) = f w := by
  obtain ⟨⟨_, h, rfl⟩, hw⟩ := QuotientGroup.mk_out_eq_mul i.range w
  change (Finsupp.lift M ℤ (Cos i) (fun x => f x.out)) (single (pt i w) 1) = _
  have h' : f ((pt i w).out) = f w := (congrArg f hw).trans (hf w h)
  rw [← Finsupp.lift_symm_apply]
  rw [AddEquiv.symm_apply_apply]
  exact h'

def orbit (i : H →* G) (B : Rep.{0} ℤ G) (v : B) (hv : ∀ h, B.ρ (i h) v = v) :
    Ind i ⟶ B := by
  let f := fun w => B.ρ w v
  have hf : ∀ w h, f (w * i h) = f w := by
    intro w h
    simp [f, hv]
  refine Rep.ofHom ⟨descend i f, fun g => ind_ext i ?_⟩
  intro w
  change descend i f ((Ind i).ρ g (gen i w)) = B.ρ g (descend i f (gen i w))
  rw [act_gen, descend_gen i f hf, descend_gen i f hf]
  simp [f]

lemma orbit_gen (i : H →* G) (B : Rep.{0} ℤ G) (v : B) (hv : ∀ h, B.ρ (i h) v = v)
    (w : G) : (orbit i B v hv).hom (gen i w) = B.ρ w v :=
  descend_gen i (fun g => B.ρ g v) (by intro g h; simp [hv]) w

def aug (i : H →* G) : Ind i ⟶ Z G := orbit i (Z G) 1 (by intro; rfl)

lemma aug_gen (i : H →* G) (w : G) : (aug i).hom (gen i w) = 1 :=
  orbit_gen i (Z G) 1 (by intro; rfl) w

def unit (i : H →* G) : Z H ⟶ Rep.res i (Ind i) :=
  Rep.ofHom ⟨(LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (gen i 1), fun h => by
    apply LinearMap.ext
    intro z
    change z • gen i 1 = (Ind i).ρ (i h) (z • gen i 1)
    rw [map_smul, gen_fix]⟩

lemma unit_one (i : H →* G) : (unit i).hom 1 = gen i 1 := one_smul ℤ _

-- The affine action on edge chains gives the path from the root to each vertex.
structure Span (C A : Type) [Group C] [Group A] where
  a : C →* A
  b : C →* A
  ha : Function.Injective a
  hb : Function.Injective b

namespace Span

variable {A C : Type} [Group A] [Group C] (s : Span C A)

abbrev isoAB := (MonoidHom.ofInjective s.ha).symm.trans (MonoidHom.ofInjective s.hb)
abbrev W := HNNExtension A s.a.range s.b.range (isoAB s)
abbrev inc : A →* W s := HNNExtension.of
abbrev edge : C →* W s := (inc s).comp s.a
abbrev stable : W s := HNNExtension.t

abbrev Vert := Ind (inc s)
abbrev Edges := Ind (edge s)

lemma relation (c : C) : s.stable * s.edge c = s.inc (s.b c) * s.stable := by
  have hh := HNNExtension.t_mul_of (φ := isoAB s) (MonoidHom.ofInjective s.ha c)
  unfold isoAB at hh
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at hh
  exact hh

lemma slide (c : C) : s.edge c * s.stable⁻¹ = s.stable⁻¹ * s.inc (s.b c) := by
  rw [← mul_right_inj s.stable, ← mul_assoc, relation, mul_assoc, mul_inv_cancel,
    mul_one, ← mul_assoc, mul_inv_cancel, one_mul]

def boundary : s.Edges ⟶ s.Vert :=
  orbit s.edge s.Vert (gen s.inc 1 - gen s.inc s.stable⁻¹) (by
    intro c
    rw [map_sub, show s.edge c = s.inc (s.a c) from rfl, gen_fix]
    change gen s.inc 1 - s.Vert.ρ (s.edge c) (gen s.inc s.stable⁻¹) = _
    rw [act_gen, slide s]
    simp only [gen, pt_mul])

lemma boundary_gen (w : W s) :
    (boundary s).hom (gen s.edge w) = gen s.inc w - gen s.inc (w * s.stable⁻¹) := by
  unfold boundary
  rw [orbit_gen, map_sub, act_gen, act_gen, mul_one]

def linPerm {L : Type} [Group L] (B : Rep.{0} ℤ L) : L →* Equiv.Perm B where
  toFun g := {
    toFun := B.ρ g
    invFun := B.ρ g⁻¹
    left_inv := fun x => by change B.ρ g⁻¹ (B.ρ g x) = x; rw [← Module.End.mul_apply, ← map_mul]; simp
    right_inv := fun x => by change B.ρ g (B.ρ g⁻¹ x) = x; rw [← Module.End.mul_apply, ← map_mul]; simp }
  map_one' := by apply Equiv.ext; intro x; change B.ρ 1 x = x; simp
  map_mul' := by intro g h; apply Equiv.ext; intro x; change B.ρ (g * h) x = B.ρ g (B.ρ h x); simp

def affineT : Equiv.Perm s.Edges :=
  (Equiv.addRight (gen s.edge 1)).trans (linPerm s.Edges s.stable)

lemma affine_rel (x : s.a.range) :
    affineT s * (linPerm s.Edges).comp s.inc x.val =
      (linPerm s.Edges).comp s.inc (isoAB s x).val * affineT s := by
  obtain ⟨c, rfl⟩ := (MonoidHom.ofInjective s.ha).surjective x
  unfold isoAB
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  apply Equiv.ext
  intro z
  change s.Edges.ρ s.stable (s.Edges.ρ (s.edge c) z + gen s.edge 1) =
    s.Edges.ρ (s.inc (s.b c)) (s.Edges.ρ s.stable (z + gen s.edge 1))
  have h : s.Edges.ρ (s.edge c) z + gen s.edge 1 = s.Edges.ρ (s.edge c) (z + gen s.edge 1) := by
    rw [map_add, gen_fix]
  rw [h, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, relation]

def affine : W s →* Equiv.Perm s.Edges :=
  HNNExtension.lift (φ := s.isoAB) ((linPerm s.Edges).comp s.inc) (affineT s) (affine_rel s)

lemma aff_of (x : A) (z : s.Edges) : affine s (s.inc x) z = s.Edges.ρ (s.inc x) z := by
  unfold affine
  rw [HNNExtension.lift_of] <;> rfl

lemma aff_t (z : s.Edges) : affine s s.stable z = s.Edges.ρ s.stable (z + gen s.edge 1) := by
  unfold affine
  rw [HNNExtension.lift_t] <;> rfl

lemma aff_add (w : W s) (x y : s.Edges) :
    affine s w (x + y) = affine s w x + s.Edges.ρ w y := by
  induction w using HNNExtension.induction_on generalizing x y with
  | of g => rw [aff_of, aff_of, map_add]
  | t => rw [aff_t, aff_t, add_right_comm, map_add _ (_ + _)]
  | mul g h hg hh =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh, hg] <;> rfl
  | inv g hg =>
    apply (affine s g).injective
    rw [hg, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul,
      ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, map_one] <;> rfl

lemma aff_boundary (w : W s) (x : s.Edges) :
    (boundary s).hom (affine s w x) + gen s.inc 1 =
      s.Vert.ρ w ((boundary s).hom x + gen s.inc 1) := by
  induction w using HNNExtension.induction_on generalizing x with
  | of g => rw [aff_of, Rep.hom_comm_apply, map_add, gen_fix]
  | t =>
    rw [aff_t, Rep.hom_comm_apply, map_add, boundary_gen, one_mul]
    have h1 : s.Vert.ρ s.stable (gen s.inc 1) = gen s.inc s.stable := by
      simpa using act_gen s.inc s.stable 1
    have h2 : s.Vert.ρ s.stable (gen s.inc s.stable⁻¹) = gen s.inc 1 := by
      simpa using act_gen s.inc s.stable s.stable⁻¹
    simp only [map_add, map_sub, h1, h2]
    abel
  | mul g h hg hh =>
    rw [map_mul, Equiv.Perm.mul_apply, hg, hh, map_mul] <;> rfl
  | inv g hg =>
    have h := hg (affine s g⁻¹ x)
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h
    rw [h, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] <;> rfl

def pathMap : (Cos s.inc →₀ ℤ) →ₗ[ℤ] s.Edges := descend s.inc (fun w => affine s w 0)

lemma path_gen (w : W s) : pathMap s (gen s.inc w) = affine s w 0 := by
  apply descend_gen s.inc (fun w => affine s w 0)
  intro g h
  change affine s (g * s.inc h) 0 = affine s g 0
  rw [map_mul, Equiv.Perm.mul_apply, aff_of, map_zero]

lemma left_split (z : s.Edges) :
    pathMap s ((boundary s).hom z) = z := by
  have hinv : affine s s.stable⁻¹ 0 = -gen s.edge 1 := by
    apply (affine s s.stable).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
      aff_t, neg_add_cancel, map_zero]
  suffices (pathMap s).comp (boundary s).hom.toLinearMap = LinearMap.id from
    LinearMap.congr_fun this z
  apply ind_ext s.edge
  intro w
  change pathMap s ((boundary s).hom (gen s.edge w)) = gen s.edge w
  rw [boundary_gen, map_sub, path_gen, path_gen, map_mul, Equiv.Perm.mul_apply, hinv]
  have h := aff_add s w 0 (-gen s.edge 1)
  have hneg : s.Edges.ρ w (-gen s.edge 1) = - s.Edges.ρ w (gen s.edge 1) :=
    map_neg (s.Edges.ρ w : s.Edges →ₗ[ℤ] s.Edges) _
  rw [zero_add, hneg, act_gen, mul_one] at h
  rw [h]
  abel

lemma right_split (z : s.Vert) :
    (boundary s).hom (pathMap s z) + (aug s.inc).hom z • gen s.inc 1 = z := by
  suffices (boundary s).hom.toLinearMap.comp (pathMap s) +
      (aug s.inc).hom.toLinearMap.smulRight (gen s.inc 1) = LinearMap.id from LinearMap.congr_fun this z
  apply ind_ext s.inc
  intro w
  change (boundary s).hom (pathMap s (gen s.inc w)) +
    (aug s.inc).hom (gen s.inc w) • gen s.inc 1 = gen s.inc w
  rw [path_gen, aug_gen, one_smul, aff_boundary, map_zero, zero_add, act_gen, mul_one]

def tree : ShortComplex (Rep.{0} ℤ (W s)) :=
  ShortComplex.mk (boundary s) (aug s.inc) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply ind_ext s.edge
    intro w
    change (aug s.inc).hom ((boundary s).hom (gen s.edge w)) = 0
    rw [boundary_gen, map_sub, aug_gen, aug_gen, sub_self])

lemma tree_exact : (tree s).ShortExact where
  exact := by
    apply ((tree s).exact_map_iff_of_faithful
      (forget₂ (Rep.{0} ℤ (W s)) (ModuleCat ℤ))).mp
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro z hz
    change (aug s.inc).hom z = 0 at hz
    refine ⟨pathMap s z, ?_⟩
    have h := right_split s z
    rw [hz, zero_smul, add_zero] at h
    exact h
  mono_f := (Rep.mono_iff_injective (boundary s)).mpr
    (by
      intro x y h
      exact (left_split s x).symm.trans
        ((congrArg (pathMap s) h).trans (left_split s y)))
  epi_g := (Rep.epi_iff_surjective (aug s.inc)).mpr (by
    intro z
    refine ⟨(z : ℤ) • gen s.inc 1, ?_⟩
    rw [map_smul, aug_gen]
    exact mul_one (z : ℤ))

end Span

section Chains

open groupHomology

variable {B : Rep.{0} ℤ G} {D : Rep.{0} ℤ H}

abbrev Ch (B : Rep.{0} ℤ G) (n : ℕ) := (Fin n → G) →₀ B

abbrev d (B : Rep.{0} ℤ G) (n : ℕ) : Ch B (n+1) →ₗ[ℤ] Ch B n :=
  (inhomogeneousChains.d B n).hom

abbrev cm (f : G →* H) (u : B ⟶ Rep.res f D) (n : ℕ) : Ch B n →ₗ[ℤ] Ch D n :=
  ((chainsMap f u).f n).hom

abbrev hm (f : G →* H) (u : B ⟶ Rep.res f D) :=
  (groupHomology.map f u 3).hom

abbrev raw (B : Rep.{0} ℤ G) := (iCycles B 3).hom
abbrev cls (B : Rep.{0} ℤ G) := (π B 3).hom

lemma closed (z : cycles B 3) : d B 2 (raw B z) = 0 := by
  have h := (inhomogeneousChains B).iCycles_d 3 2
  rw [inhomogeneousChains.d_def B 2] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z

lemma realize (x : Ch B 3) (h : d B 2 x = 0) :
    ∃ z : cycles B 3, raw B z = x := by
  have hx : (inhomogeneousChains B).d 3 2 x = 0 := by
    rw [inhomogeneousChains.d_def B 2]
    exact h
  exact ⟨cyclesMk (A := B) 3 2 (by simp) x hx,
    iCycles_mk (A := B) (m := 3) (n := 2) (by simp) x hx⟩

lemma represent (x : groupHomology B 3) : ∃ z : cycles B 3, cls B z = x := by
  exact (ModuleCat.epi_iff_surjective ((inhomogeneousChains B).sc 3).homologyπ).mp inferInstance x

lemma class_eq (x y : cycles B 3) :
    cls B x = cls B y ↔ ∃ v : Ch B 4, d B 3 v = raw B x - raw B y := by
  let L := inhomogeneousChains B
  have h : ∀ z : cycles B 3, L.homologyι 3 (cls B z) = L.pOpcycles 3 (raw B z) :=
    fun z => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.homology_π_ι (K := L) 3)) z
  refine ((ModuleCat.mono_iff_injective (L.homologyι 3)).mp inferInstance).eq_iff.symm.trans ?_
  rw [h, h]
  refine ((L.sc 3).moduleCat_pOpcycles_eq_iff (raw B x) (raw B y)).trans ?_
  have hj : (ComplexShape.down ℕ).prev 3 = 4 := by simp
  letI : Module ℤ ↥(L.X ((ComplexShape.down ℕ).prev 3)) :=
    (L.X ((ComplexShape.down ℕ).prev 3)).isModule
  letI : Module ℤ ↥(L.X 3) := (L.X 3).isModule
  change raw B x - raw B y ∈ LinearMap.range (L.d ((ComplexShape.down ℕ).prev 3) 3).hom ↔ _
  rw [LinearMap.mem_range]
  generalize (ComplexShape.down ℕ).prev 3 = j at hj ⊢
  subst hj
  change (∃ v, (inhomogeneousChains B).d (3 + 1) 3 v = raw B x - raw B y) ↔ _
  rw [inhomogeneousChains.d_def B 3]
  rfl

lemma raw_map (f : G →* H) (u : B ⟶ Rep.res f D) (z : cycles B 3) :
    raw D (cyclesMap f u 3 z) = cm f u 3 (raw B z) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.cyclesMap_i (chainsMap f u) 3)) z

lemma cls_map (f : G →* H) (u : B ⟶ Rep.res f D) (z : cycles B 3) :
    hm f u (cls B z) = cls D (cyclesMap f u 3 z) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (π_map f u 3)) z

lemma cm_single (f : G →* H) (u : B ⟶ Rep.res f D) {n : ℕ} (g : Fin n → G) (x : B) :
    cm f u n (single g x) = single (f ∘ g) (u.hom x) :=
  chainsMap_f_single f u n g x

abbrev vec₂ (x : M) (a b : G) := single ![a,b] x
abbrev vec₃ (x : M) (a b c : G) := single ![a,b,c] x
abbrev vec₄ (x : M) (a b c e : G) := single ![a,b,c,e] x

lemma tup₃ (g : Fin 3 → G) : g = ![g 0,g 1,g 2] := by funext i; fin_cases i <;> rfl
lemma tup₄ (g : Fin 4 → G) : g = ![g 0,g 1,g 2,g 3] := by funext i; fin_cases i <;> rfl


lemma d₃ (B : Rep.{0} ℤ G) (x : B) (a b c : G) :
    d B 2 (vec₃ x a b c) =
      vec₂ (B.ρ a⁻¹ x) b c - vec₂ x (a*b) c + vec₂ x a (b*c) - vec₂ x a b := by
  have e₀ : (fun i : Fin 2 => ![a,b,c] i.succ) = ![b,c] := by
    funext i; fin_cases i <;> rfl
  have e₁ : Fin.contractNth (0 : Fin 3) (· * ·) ![a,b,c] = ![a*b,c] := by
    funext i; fin_cases i <;> rfl
  have e₂ : Fin.contractNth (1 : Fin 3) (· * ·) ![a,b,c] = ![a,b*c] := by
    funext i; fin_cases i <;> rfl
  have e₃ : Fin.contractNth (2 : Fin 3) (· * ·) ![a,b,c] = ![a,b] := by
    funext i; fin_cases i <;> rfl
  change inhomogeneousChains.d B 2 (single ![a,b,c] x) = _
  rw [inhomogeneousChains.d_single, Fin.sum_univ_three, e₀, e₁, e₂, e₃]
  simp only [vec₂, Finsupp.smul_single]
  norm_num
  simp only [sub_eq_add_neg, add_assoc]
  have h1 (inst : DistribMulAction ℤ (↑B)) :
      @HSMul.hSMul ℤ (↑B) (↑B) (@instHSMul ℤ (↑B) inst.toDistribSMul.toSMul) 1 x = x :=
    inst.one_smul x
  congr! 5 <;> first | rfl | exact one_zsmul x | exact h1 _

lemma d₄ (B : Rep.{0} ℤ G) (x : B) (a b c e : G) :
    d B 3 (vec₄ x a b c e) =
      vec₃ (B.ρ a⁻¹ x) b c e - vec₃ x (a*b) c e + vec₃ x a (b*c) e -
        vec₃ x a b (c*e) + vec₃ x a b c := by
  have e₀ : (fun i : Fin 3 => ![a,b,c,e] i.succ) = ![b,c,e] := by
    funext i; fin_cases i <;> rfl
  have e₁ : Fin.contractNth (0 : Fin 4) (· * ·) ![a,b,c,e] = ![a*b,c,e] := by
    funext i; fin_cases i <;> rfl
  have e₂ : Fin.contractNth (1 : Fin 4) (· * ·) ![a,b,c,e] = ![a,b*c,e] := by
    funext i; fin_cases i <;> rfl
  have e₃ : Fin.contractNth (2 : Fin 4) (· * ·) ![a,b,c,e] = ![a,b,c*e] := by
    funext i; fin_cases i <;> rfl
  have e₄ : Fin.contractNth (3 : Fin 4) (· * ·) ![a,b,c,e] = ![a,b,c] := by
    funext i; fin_cases i <;> rfl
  change inhomogeneousChains.d B 3 (single ![a,b,c,e] x) = _
  rw [inhomogeneousChains.d_single, Fin.sum_univ_four, e₀, e₁, e₂, e₃, e₄]
  simp only [vec₃, Finsupp.smul_single]
  norm_num
  simp only [sub_eq_add_neg, add_assoc]
  have h1 (inst : DistribMulAction ℤ (↑B)) :
      @HSMul.hSMul ℤ (↑B) (↑B) (@instHSMul ℤ (↑B) inst.toDistribSMul.toSMul) 1 x = x :=
    inst.one_smul x
  congr! 6 <;> first | rfl | exact one_zsmul x | exact h1 _

-- Prism between two strings of arrows and a commuting family of vertical arrows.
def pr₂ (x : M) (a b p q s t u : G) :=
  vec₃ x s p q - vec₃ x a t q + vec₃ x a b u

def pr₃ (x : M) (a b c p q r s t u v : G) :=
  vec₄ x s p q r - vec₄ x a t q r + vec₄ x a b u r - vec₄ x a b c v

lemma prism (B : Rep.{0} ℤ G) (x : B) (a b c p q r s t u v : G)
    (h₁ : s*p = a*t) (h₂ : t*q = b*u) (h₃ : u*r = c*v) :
    d B 3 (pr₃ x a b c p q r s t u v) +
      (pr₂ (B.ρ a⁻¹ x) b c q r t u v - pr₂ x (a*b) c (p*q) r s u v +
        pr₂ x a (b*c) p (q*r) s t v - pr₂ x a b p q s t u) =
      vec₃ (B.ρ s⁻¹ x) p q r - vec₃ x a b c := by
  simp only [pr₃, pr₂, map_add, map_sub, d₄, h₁, h₂, h₃]
  abel

lemma cm₃ (f : G →* H) (u : B ⟶ Rep.res f D) (x : B) (a b c : G) :
    cm f u 3 (vec₃ x a b c) = vec₃ (u.hom x) (f a) (f b) (f c) := by
  rw [vec₃, cm_single]
  have h : f ∘ ![a,b,c] = ![f a,f b,f c] := by funext i; fin_cases i <;> rfl
  rw [h] <;> rfl

def extend {n : ℕ} (f : X → (Fin n → G) → M) :
    ((Fin n → G) →₀ X →₀ ℤ) →ₗ[ℤ] M where
  toFun z := (Finsupp.lift M ℤ ((Fin n → G) × X) fun p => f p.2 p.1) (Finsupp.uncurry z)
  map_add' z w := by
    have h : Finsupp.uncurry (z + w) = Finsupp.uncurry z + Finsupp.uncurry w := by
      ext p; simp [Finsupp.uncurry_apply]
    rw [h, map_add]
  map_smul' c z := by
    have h : Finsupp.uncurry (c • z) = c • Finsupp.uncurry z := by
      ext p; simp [Finsupp.uncurry_apply]
    rw [h]
    exact LinearMap.map_smul (Finsupp.lift M ℤ ((Fin n → G) × X) fun p => f p.2 p.1) c (Finsupp.uncurry z)

lemma extend_one {n : ℕ} (f : X → (Fin n → G) → M) (x : X) (a : Fin n → G) :
    extend f (single a (single x 1)) = f x a := by
  dsimp only [extend]
  change (Finsupp.lift M ℤ ((Fin n → G) × X) fun p => f p.2 p.1)
    ((single a (single x 1)).uncurry) = f x a
  rw [Finsupp.uncurry_single, ← Finsupp.lift_symm_apply, AddEquiv.symm_apply_apply]

lemma ext₃ {u v : Ch (Z G) 3 →ₗ[ℤ] M}
    (h : ∀ a b c, u (vec₃ (1 : ℤ) a b c) = v (vec₃ (1 : ℤ) a b c)) : u = v := by
  apply basis
  intro g
  rw [tup₃ g]
  exact h _ _ _

lemma extP₃ (i : H →* G) {u v : Ch (Ind i) 3 →ₗ[ℤ] M}
    (h : ∀ x : Cos i, ∀ a b c, u (vec₃ (single x 1) a b c) =
      v (vec₃ (single x 1) a b c)) : u = v := by
  apply basis₂
  intro g x
  rw [tup₃ g]
  exact h x _ _ _

end Chains

-- Shapiro for the permutation module, with the map specified on the nose.
section Shapiro

open groupHomology

variable (i : H →* G) (hi : Function.Injective i)

abbrev incl := cm (B := Z H) (D := Ind i) i (unit i) 3
abbrev sh := hm (B := Z H) (D := Ind i) i (unit i)

def rep (x : Cos i) : G := if x = pt i 1 then 1 else x.out

lemma rep_eq (x : Cos i) : pt i (rep i x) = x := by
  unfold rep
  split
  · symm; assumption
  · exact QuotientGroup.out_eq' x

lemma rep_one : rep i (pt i 1) = 1 := if_pos rfl

abbrev step [MulAction G X] (x : X) (a : G) := a⁻¹ • x

lemma step_mul [MulAction G X] (x : X) (a b : G) :
    step x (a*b) = step (step x a) b := by simp only [step, mul_inv_rev, mul_smul]

lemma step_fix (a : H) : step (pt i 1) (i a) = pt i 1 := by
  rw [step, ← map_inv i, pt_fix]

lemma arrow_exists (x : Cos i) (a : G) :
    ∃ p : H, rep i x * i p = a * rep i (step x a) := by
  have h : pt i (rep i x) = pt i (a * rep i (step x a)) := by
    change pt i (rep i x) = a • pt i (rep i (step x a))
    rw [rep_eq, rep_eq, step, smul_inv_smul]
  obtain ⟨p, hp⟩ := QuotientGroup.eq.mp h
  exact ⟨p, by rw [hp, mul_inv_cancel_left]⟩

def arrow (x : Cos i) (a : G) : H := (arrow_exists i x a).choose

lemma square (x : Cos i) (a : G) :
    rep i x * i (arrow i x a) = a * rep i (step x a) :=
  (arrow_exists i x a).choose_spec

include hi in
lemma arrow_mul (x : Cos i) (a b : G) :
    arrow i x (a*b) = arrow i x a * arrow i (step x a) b := by
  apply hi
  apply mul_left_cancel (a := rep i x)
  rw [square, step_mul, map_mul, ← mul_assoc (rep i x), square,
    mul_assoc a (rep i (step x a)), square, mul_assoc]

include hi in
lemma arrow_fix (a : H) : arrow i (pt i 1) (i a) = a := by
  apply hi
  simpa only [step_fix, rep_one, mul_one, one_mul] using square i (pt i 1) (i a)

def ret₂ : Ch (Ind i) 2 →ₗ[ℤ] Ch (Z H) 2 :=
  extend fun x g => vec₂ (1 : ℤ) (arrow i x (g 0)) (arrow i (step x (g 0)) (g 1))

def ret₃ : Ch (Ind i) 3 →ₗ[ℤ] Ch (Z H) 3 :=
  extend fun x g => vec₃ (1 : ℤ) (arrow i x (g 0)) (arrow i (step x (g 0)) (g 1))
    (arrow i (step (step x (g 0)) (g 1)) (g 2))

def ret₄ : Ch (Ind i) 4 →ₗ[ℤ] Ch (Z H) 4 :=
  extend fun x g => vec₄ (1 : ℤ) (arrow i x (g 0)) (arrow i (step x (g 0)) (g 1))
    (arrow i (step (step x (g 0)) (g 1)) (g 2))
    (arrow i (step (step (step x (g 0)) (g 1)) (g 2)) (g 3))

lemma ret₂_on (x : Cos i) (a b : G) :
    ret₂ i (vec₂ (single x 1) a b) =
      vec₂ (1 : ℤ) (arrow i x a) (arrow i (step x a) b) := by
  unfold ret₂ vec₂
  rw [extend_one] <;> rfl

lemma ret₃_on (x : Cos i) (a b c : G) :
    ret₃ i (vec₃ (single x 1) a b c) =
      vec₃ (1 : ℤ) (arrow i x a) (arrow i (step x a) b)
        (arrow i (step (step x a) b) c) := by
  unfold ret₃ vec₃
  rw [extend_one] <;> rfl

lemma ret₄_on (x : Cos i) (a b c e : G) :
    ret₄ i (vec₄ (single x 1) a b c e) =
      vec₄ (1 : ℤ) (arrow i x a) (arrow i (step x a) b)
        (arrow i (step (step x a) b) c) (arrow i (step (step (step x a) b) c) e) := by
  unfold ret₄ vec₄
  rw [extend_one] <;> rfl

lemma dP₃ (x : Cos i) (a b c : G) :
    d (Ind i) 2 (vec₃ (single x 1) a b c) =
      vec₂ (single (step x a) 1) b c - vec₂ (single x 1) (a*b) c +
      vec₂ (single x 1) a (b*c) - vec₂ (single x 1) a b := by
  rw [d₃, act] <;> rfl

lemma dP₄ (x : Cos i) (a b c e : G) :
    d (Ind i) 3 (vec₄ (single x 1) a b c e) =
      vec₃ (single (step x a) 1) b c e - vec₃ (single x 1) (a*b) c e +
      vec₃ (single x 1) a (b*c) e - vec₃ (single x 1) a b (c*e) +
      vec₃ (single x 1) a b c := by
  rw [d₄, act] <;> rfl

include hi in
lemma ret_closed (z : Ch (Ind i) 3) :
    d (Z H) 2 (ret₃ i z) = ret₂ i (d (Ind i) 2 z) := by
  suffices (d (Z H) 2).comp (ret₃ i) = (ret₂ i).comp (d (Ind i) 2) from
    LinearMap.congr_fun this z
  apply extP₃ i
  intro x a b c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ret₃_on, dP₃, d₃]
  rw [map_sub, map_add, map_sub]
  rw [ret₂_on, ret₂_on, ret₂_on, ret₂_on]
  rw [arrow_mul i hi x a b, arrow_mul i hi (step x a) b c,
    step_mul x a b]
  simp [Z]

include hi in
lemma ret_boundary (z : Ch (Ind i) 4) :
    d (Z H) 3 (ret₄ i z) = ret₃ i (d (Ind i) 3 z) := by
  suffices (d (Z H) 3).comp (ret₄ i) = (ret₃ i).comp (d (Ind i) 3) from
    LinearMap.congr_fun this z
  apply basis₂
  intro g x
  rw [tup₄ g]
  change d (Z H) 3 (ret₄ i (vec₄ (single x 1) (g 0) (g 1) (g 2) (g 3))) =
    ret₃ i (d (Ind i) 3 (vec₄ (single x 1) (g 0) (g 1) (g 2) (g 3)))
  rw [ret₄_on, dP₄, d₄]
  rw [map_add, map_sub, map_add, map_sub]
  rw [ret₃_on, ret₃_on, ret₃_on, ret₃_on, ret₃_on]
  rw [arrow_mul i hi x (g 0) (g 1),
    step_mul x (g 0) (g 1),
    arrow_mul i hi (step x (g 0)) (g 1) (g 2),
    step_mul (step x (g 0)) (g 1) (g 2),
    arrow_mul i hi (step (step x (g 0)) (g 1)) (g 2) (g 3)]
  rfl

lemma incl_on (a b c : H) :
    incl i (vec₃ (1 : ℤ) a b c) = vec₃ (gen i 1) (i a) (i b) (i c) := by
  unfold incl
  rw [cm₃, unit_one]

include hi in
lemma retract (z : Ch (Z H) 3) : ret₃ i (incl i z) = z := by
  suffices (ret₃ i).comp (incl i) = LinearMap.id from LinearMap.congr_fun this z
  apply ext₃
  intro a b c
  rw [LinearMap.comp_apply, LinearMap.id_apply, incl_on]
  change ret₃ i (vec₃ (single (pt i 1) 1) (i a) (i b) (i c)) = vec₃ (1 : ℤ) a b c
  rw [ret₃_on]
  simp only [step_fix]
  rw [arrow_fix i hi a, arrow_fix i hi b, arrow_fix i hi c]

def hom₂ : Ch (Ind i) 2 →ₗ[ℤ] Ch (Ind i) 3 :=
  extend fun x g =>
    let y := step x (g 0)
    pr₂ (single x 1) (g 0) (g 1) (i (arrow i x (g 0))) (i (arrow i y (g 1)))
      (rep i x) (rep i y) (rep i (step y (g 1)))

def hom₃ : Ch (Ind i) 3 →ₗ[ℤ] Ch (Ind i) 4 :=
  extend fun x g =>
    let y := step x (g 0)
    let z := step y (g 1)
    pr₃ (single x 1) (g 0) (g 1) (g 2) (i (arrow i x (g 0))) (i (arrow i y (g 1)))
      (i (arrow i z (g 2))) (rep i x) (rep i y) (rep i z) (rep i (step z (g 2)))

lemma hom₂_on (x : Cos i) (a b : G) :
    hom₂ i (vec₂ (single x 1) a b) =
      pr₂ (single x 1) a b (i (arrow i x a)) (i (arrow i (step x a) b))
        (rep i x) (rep i (step x a)) (rep i (step (step x a) b)) := by
  unfold hom₂ vec₂
  rw [extend_one] <;> rfl

lemma hom₃_on (x : Cos i) (a b c : G) :
    hom₃ i (vec₃ (single x 1) a b c) =
      pr₃ (single x 1) a b c (i (arrow i x a)) (i (arrow i (step x a) b))
        (i (arrow i (step (step x a) b) c)) (rep i x) (rep i (step x a))
        (rep i (step (step x a) b)) (rep i (step (step (step x a) b) c)) := by
  unfold hom₃ vec₃
  rw [extend_one] <;> rfl

lemma root_act (x : Cos i) :
    (Ind i).ρ (rep i x)⁻¹ (single x 1) = gen i 1 := by
  have h : (rep i x)⁻¹ • x = pt i 1 := by
    calc
      _ = (rep i x)⁻¹ • pt i (rep i x) := congrArg ((rep i x)⁻¹ • ·) (rep_eq i x).symm
      _ = pt i 1 := by
        change pt i ((rep i x)⁻¹ * rep i x) = _
        rw [inv_mul_cancel]
  rw [act, h] <;> rfl

include hi in
lemma contraction (z : Ch (Ind i) 3) :
    d (Ind i) 3 (hom₃ i z) + hom₂ i (d (Ind i) 2 z) = incl i (ret₃ i z) - z := by
  suffices (d (Ind i) 3).comp (hom₃ i) + (hom₂ i).comp (d (Ind i) 2) =
      (incl i).comp (ret₃ i) - LinearMap.id from LinearMap.congr_fun this z
  apply extP₃ i
  intro x a b c
  have h := prism (Ind i) (single x 1) a b c
    (i (arrow i x a)) (i (arrow i (step x a) b)) (i (arrow i (step (step x a) b) c))
    (rep i x) (rep i (step x a)) (rep i (step (step x a) b)) (rep i (step (step (step x a) b) c))
    (square i x a) (square i (step x a) b) (square i (step (step x a) b) c)
  have hact : (Ind i).ρ a⁻¹ (single x 1) = single (step x a) 1 := by
    rw [act]
  rw [root_act, hact] at h
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply, hom₃_on, dP₃]
  rw [map_sub, map_add, map_sub]
  rw [hom₂_on, hom₂_on, hom₂_on, hom₂_on]
  rw [LinearMap.comp_apply, ret₃_on, incl_on]
  rw [arrow_mul i hi x a b, arrow_mul i hi (step x a) b c]
  simp only [step_mul, map_mul]
  exact h

include hi in
lemma sh_inj : Function.Injective (sh i) := by
  intro x y h
  obtain ⟨z, rfl⟩ := represent x
  obtain ⟨w, rfl⟩ := represent y
  unfold sh at h
  rw [cls_map, cls_map, class_eq, raw_map, raw_map] at h
  obtain ⟨v, hv⟩ := h
  apply (class_eq z w).mpr
  refine ⟨ret₄ i v, ?_⟩
  rw [ret_boundary i hi, hv, map_sub]
  exact congrArg₂ (· - ·) (retract i hi _) (retract i hi _)

include hi in
lemma sh_surj : Function.Surjective (sh i) := by
  intro x
  obtain ⟨z, rfl⟩ := represent x
  obtain ⟨w, hw⟩ := realize (B := Z H) (ret₃ i (raw (Ind i) z))
    (by rw [ret_closed i hi, closed, map_zero])
  refine ⟨cls (Z H) w, ?_⟩
  unfold sh
  rw [cls_map, class_eq, raw_map, hw]
  refine ⟨hom₃ i (raw (Ind i) z), ?_⟩
  have h := contraction i hi (raw (Ind i) z)
  rw [closed, map_zero, add_zero] at h
  exact h

end Shapiro

section Comparison

open groupHomology

abbrev zres (i : H →* G) : Z H ⟶ Rep.res i (Z G) :=
  Rep.ofHom ⟨(LinearMap.id : ℤ →ₗ[ℤ] ℤ), fun h => by
    apply LinearMap.ext
    intro z
    rfl⟩

abbrev tc (i : H →* G) := cm (B := Z H) (D := Z G) i (zres i) 3
abbrev th (i : H →* G) := hm (B := Z H) (D := Z G) i (zres i)
abbrev cc {B D : Rep.{0} ℤ G} (f : B ⟶ D) := cm (B := B) (D := D) (MonoidHom.id G) f 3
abbrev chm {B D : Rep.{0} ℤ G} (f : B ⟶ D) := hm (B := B) (D := D) (MonoidHom.id G) f

lemma tc_on (i : H →* G) (a b c : H) :
    tc i (vec₃ (1 : ℤ) a b c) = vec₃ (1 : ℤ) (i a) (i b) (i c) := by
  rw [tc, cm₃]
  rfl

lemma cc_on {B D : Rep.{0} ℤ G} (f : B ⟶ D) (x : B) (a b c : G) :
    cc f (vec₃ x a b c) = vec₃ (f.hom x) a b c :=
  cm₃ (B := B) (D := D) (MonoidHom.id G) f x a b c

lemma aug_chain (i : H →* G) (z : Ch (Z H) 3) :
    cc (aug i) (incl i z) = tc i z := by
  suffices (cc (aug i)).comp (incl i) = tc i from LinearMap.congr_fun this z
  apply ext₃
  intro a b c
  rw [LinearMap.comp_apply, incl_on, cc_on, aug_gen, tc_on]

lemma aug_sh (i : H →* G) (x : groupHomology (Z H) 3) :
    chm (aug i) (sh i x) = th i x := by
  obtain ⟨z, rfl⟩ := represent x
  unfold chm sh th
  rw [cls_map, cls_map, cls_map, class_eq, raw_map, raw_map, raw_map]
  refine ⟨0, ?_⟩
  rw [map_zero]
  exact (sub_eq_zero.mpr (aug_chain i (raw (Z H) z))).symm

namespace Span

variable {A C : Type} [Group A] [Group C] (s : Span C A)

-- The two endpoint maps differ by a prism with vertical edge the inverse stable letter.
def twist₂ : Ch (Z C) 2 →ₗ[ℤ] Ch s.Vert 3 :=
  Finsupp.lift _ ℤ _ fun g =>
    pr₂ (gen s.inc s.stable⁻¹) (s.edge (g 0)) (s.edge (g 1))
      (s.inc (s.b (g 0))) (s.inc (s.b (g 1))) s.stable⁻¹ s.stable⁻¹ s.stable⁻¹

def twist₃ : Ch (Z C) 3 →ₗ[ℤ] Ch s.Vert 4 :=
  Finsupp.lift _ ℤ _ fun g =>
    pr₃ (gen s.inc s.stable⁻¹) (s.edge (g 0)) (s.edge (g 1)) (s.edge (g 2))
      (s.inc (s.b (g 0))) (s.inc (s.b (g 1))) (s.inc (s.b (g 2)))
      s.stable⁻¹ s.stable⁻¹ s.stable⁻¹ s.stable⁻¹

lemma twist₂_on (p q : C) :
    twist₂ s (vec₂ (1 : ℤ) p q) =
      pr₂ (gen s.inc s.stable⁻¹) (s.edge p) (s.edge q)
        (s.inc (s.b p)) (s.inc (s.b q)) s.stable⁻¹ s.stable⁻¹ s.stable⁻¹ := by
  simp [twist₂, vec₂]

lemma twist₃_on (p q r : C) :
    twist₃ s (vec₃ (1 : ℤ) p q r) =
      pr₃ (gen s.inc s.stable⁻¹) (s.edge p) (s.edge q) (s.edge r)
        (s.inc (s.b p)) (s.inc (s.b q)) (s.inc (s.b r))
        s.stable⁻¹ s.stable⁻¹ s.stable⁻¹ s.stable⁻¹ := by
  simp [twist₃, vec₃]

lemma fixed_end (p : C) : s.Vert.ρ (s.edge p)⁻¹ (gen s.inc s.stable⁻¹) = gen s.inc s.stable⁻¹ := by
  rw [← map_inv s.edge, act_gen, slide s]
  exact congrArg (fun x : Cos s.inc => single x (1 : ℤ)) (pt_mul s.inc s.stable⁻¹ (s.b p⁻¹))

lemma twist_on (p q r : C) :
    d s.Vert 3 (twist₃ s (vec₃ (1 : ℤ) p q r)) +
      twist₂ s (d (Z C) 2 (vec₃ (1 : ℤ) p q r)) =
      vec₃ (gen s.inc 1) (s.inc (s.b p)) (s.inc (s.b q)) (s.inc (s.b r)) -
      vec₃ (gen s.inc s.stable⁻¹) (s.edge p) (s.edge q) (s.edge r) := by
  have h := prism s.Vert (gen s.inc s.stable⁻¹) (s.edge p) (s.edge q) (s.edge r)
    (s.inc (s.b p)) (s.inc (s.b q)) (s.inc (s.b r))
    s.stable⁻¹ s.stable⁻¹ s.stable⁻¹ s.stable⁻¹ (slide s p).symm (slide s q).symm
    (slide s r).symm
  rw [fixed_end, inv_inv, act_gen, mul_inv_cancel] at h
  rw [twist₃_on, d₃]
  rw [map_sub, map_add, map_sub]
  have hc : (Z C).ρ p⁻¹ (1 : ℤ) = 1 := rfl
  rw [hc, twist₂_on, twist₂_on, twist₂_on, twist₂_on]
  rw [map_mul s.edge p q, map_mul s.b p q, map_mul s.inc (s.b p) (s.b q),
    map_mul s.edge q r, map_mul s.b q r, map_mul s.inc (s.b q) (s.b r)]
  exact h

lemma compare_chains (z : Ch (Z C) 3) :
    d s.Vert 3 (twist₃ s z) + twist₂ s (d (Z C) 2 z) =
      cc (boundary s) (incl s.edge z) - (incl s.inc (tc s.a z) - incl s.inc (tc s.b z)) := by
  suffices (d s.Vert 3).comp (twist₃ s) + (twist₂ s).comp (d (Z C) 2) =
      (cc (boundary s)).comp (incl s.edge) -
        ((incl s.inc).comp (tc s.a) - (incl s.inc).comp (tc s.b)) from LinearMap.congr_fun this z
  apply ext₃
  intro p q r
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [twist_on, tc_on, tc_on, incl_on, incl_on, incl_on, cc_on, boundary_gen, one_mul]
  change vec₃ (gen s.inc 1) (s.inc (s.b p)) (s.inc (s.b q)) (s.inc (s.b r)) -
      vec₃ (gen s.inc s.stable⁻¹) (s.edge p) (s.edge q) (s.edge r) =
    vec₃ (gen s.inc 1 - gen s.inc s.stable⁻¹) (s.edge p) (s.edge q) (s.edge r) -
    (vec₃ (gen s.inc 1) (s.edge p) (s.edge q) (s.edge r) -
      vec₃ (gen s.inc 1) (s.inc (s.b p)) (s.inc (s.b q)) (s.inc (s.b r)))
  unfold vec₃
  rw [Finsupp.single_sub]
  abel

lemma boundary_sh (y : groupHomology (Z C) 3) :
    chm (boundary s) (sh s.edge y) = sh s.inc (th s.a y - th s.b y) := by
  obtain ⟨z, rfl⟩ := represent y
  rw [map_sub]
  unfold chm sh th
  simp only [cls_map, ← map_sub (cls s.Vert)]
  rw [class_eq, map_sub (raw s.Vert)]
  repeat rw [raw_map]
  refine ⟨twist₃ s (raw (Z C) z), ?_⟩
  have h := compare_chains s (raw (Z C) z)
  rw [closed, map_zero, add_zero] at h
  exact h

lemma exact_ind (x : groupHomology s.Vert 3) :
    chm (aug s.inc) x = 0 ↔ ∃ y : groupHomology s.Edges 3, chm (boundary s) y = x := by
  have h := groupHomology.mapShortComplex₂_exact (tree_exact s) 3
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).mp h x
  · rintro ⟨y, rfl⟩
    exact (groupHomology.mapShortComplex₂ (tree s) 3).moduleCat_zero_apply y

lemma hnn_exact (x : groupHomology (Z A) 3) :
    th s.inc x = 0 ↔ ∃ y : groupHomology (Z C) 3, th s.a y - th s.b y = x := by
  have hi : Function.Injective s.inc := HNNExtension.of_injective (φ := s.isoAB)
  have hj : Function.Injective s.edge := hi.comp s.ha
  rw [← aug_sh, exact_ind s]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨y, rfl⟩ := sh_surj s.edge hj v
    rw [boundary_sh s] at hv
    exact ⟨y, sh_inj s.inc hi hv⟩
  · rintro ⟨y, rfl⟩
    exact ⟨sh s.edge y, boundary_sh s y⟩

end Span

end Comparison
end HNNThird
end

theorem OMA.solution : OMA.R_mo_132037_c2_R1.H4 := by
  intro A _ a b ha hb
  exact HNNThird.Span.hnn_exact (A := A) (C := Fin 3 → Multiplicative ℤ) ⟨a, b, ha, hb⟩
