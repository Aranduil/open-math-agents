import OMAStatements.S_mo_422913_c2
import Mathlib

namespace P422913

open OMA.S_mo_422913_c2
open scoped TensorProduct

universe u v

section general

variable {K : Type u} {g : Type v} [Field K] [LieRing g] [LieAlgebra K g]

lemma sw {a b : g} (h : ⁅a, b⁆ = 0) : ⁅b, a⁆ = 0 := by rw [← lie_skew, h, neg_zero]

lemma abel_iff (t : LieSubalgebra K g) :
    IsLieAbelian t ↔ ∀ a ∈ t, ∀ b ∈ t, ⁅a, b⁆ = 0 := by
  conv_lhs => rw [← t.lieSpan_eq]
  exact LieSubalgebra.isLieAbelian_lieSpan_iff

/-- Every pairwise commuting set lies in a maximal abelian subalgebra. -/
lemma exists_max (s : Set g) (hs : ∀ a ∈ s, ∀ b ∈ s, ⁅a, b⁆ = 0) :
    ∃ t : LieSubalgebra K g, IsMaxAbelian K t ∧ s ⊆ t := by
  obtain ⟨m, hsm, hm⟩ := zorn_subset_nonempty {m : Set g | ∀ a ∈ m, ∀ b ∈ m, ⁅a, b⁆ = 0}
    (fun c hc hchain _ => ⟨⋃₀ c, fun a ⟨p, hp, ha⟩ b ⟨q, hq, hb⟩ =>
      (hchain.total hp hq).elim (fun h => hc hq a (h ha) b hb) (fun h => hc hp a ha b (h hb)),
      fun _ => Set.subset_sUnion_of_mem⟩) s hs
  have hm' : m ⊆ LieSubalgebra.lieSpan K g m := LieSubalgebra.subset_lieSpan
  exact ⟨_, ⟨LieSubalgebra.isLieAbelian_lieSpan_iff.2 hm.prop,
    fun u hu h => (hm.2 ((abel_iff u).1 hu) (hm'.trans h)).trans hm'⟩, hsm.trans hm'⟩

lemma mem_inter (x y : g) :
    y ∈ maxAbelianInter K x ↔ ∀ t : LieSubalgebra K g, IsMaxAbelian K t → x ∈ t → y ∈ t := by
  rw [maxAbelianInter, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

lemma exists_max_mem (x : g) : ∃ t : LieSubalgebra K g, IsMaxAbelian K t ∧ x ∈ t := by
  obtain ⟨t, ht, h⟩ := exists_max (K := K) {x} (by simp)
  exact ⟨t, ht, h rfl⟩

lemma key (x y : g) :
    y ∈ maxAbelianInter K x ↔ ∀ z : g, ⁅x, z⁆ = 0 → ⁅y, z⁆ = 0 := by
  rw [mem_inter]
  refine ⟨fun h z hz => ?_, fun h t ht hx => ?_⟩
  · obtain ⟨t, ht, hs⟩ := exists_max (K := K) {x, z} (by simp [hz, sw hz])
    exact (abel_iff t).1 ht.prop y (h t ht (hs (by simp))) z (hs (by simp))
  · have hyt : ∀ z ∈ t, ⁅y, z⁆ = 0 := fun z hz => h z ((abel_iff t).1 ht.prop x hx z hz)
    obtain ⟨t', ht', hs⟩ := exists_max (K := K) (insert y (t : Set g)) (by
      rintro a (rfl | ha) b (rfl | hb)
      exacts [lie_self _, hyt b hb, sw (hyt a ha), (abel_iff t).1 ht.prop a ha b hb])
    exact ht.2 ht'.prop (fun a ha => hs (.inr ha)) (hs (.inl rfl))

lemma inter_eq (x : g) : (maxAbelianInter K x : Set g) = centerOfCentralizer K x := by
  ext y
  rw [SetLike.mem_coe, key]
  refine ⟨fun h => ⟨⟨y, sw (h x (lie_self x))⟩, fun z => Subtype.ext (sw (h z z.2)), rfl⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩ z hz
  exact sw (congrArg Subtype.val (hy ⟨z, hz⟩))

end general

section linalg

variable {V : Type v} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The inner product space structure of a positive definite form. -/
noncomputable abbrev core (B : LinearMap.BilinForm ℝ V) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) : InnerProductSpace.Core ℝ V where
  inner u v := B u v
  conj_inner_symm u v := hs v u
  re_inner_nonneg u := (eq_or_ne u 0).elim (fun h => by simp [h]) fun h => (hp u h).le
  add_left u v w := by simp
  smul_left u v r := by simp
  definite u h := by_contra fun hu => (hp u hu).ne' h

lemma joint (B : LinearMap.BilinForm ℝ V) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) {ι : Type*} (T : ι → V →ₗ[ℝ] V)
    (hT : ∀ i u v, B (T i u) v = B u (T i v)) (hc : ∀ i j, Commute (T i) (T j)) :
    ⨆ χ : ι → ℝ, ⨅ i, Module.End.eigenspace (T i) (χ i) = ⊤ := by
  let c := core B hs hp
  letI := c.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore c.toCore
  exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (T := T) hT fun i j _ => hc i j

lemma trace_neg (B : LinearMap.BilinForm ℝ V) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) (T : V →ₗ[ℝ] V)
    (hT : ∀ u v, B (T u) v = -B u (T v)) (h0 : T ≠ 0) :
    LinearMap.trace ℝ V (T ∘ₗ T) < 0 := by
  let c := core B hs hp
  letI := c.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℝ V
  have h1 : ∀ i, inner ℝ (b i) ((T ∘ₗ T) (b i)) = -inner ℝ (T (b i)) (T (b i)) := fun i =>
    show B (b i) (T (T (b i))) = -B (T (b i)) (T (b i)) by rw [hT, neg_neg]
  simp only [LinearMap.trace_eq_sum_inner (T ∘ₗ T) b, h1, Finset.sum_neg_distrib, neg_lt_zero]
  refine Finset.sum_pos' (fun i _ => real_inner_self_nonneg) ?_
  by_contra! hne
  refine h0 (b.toBasis.ext fun i => ?_)
  simpa using real_inner_self_nonpos.1 (hne i (Finset.mem_univ i))

end linalg

section real

variable {g : Type v} [LieRing g] [LieAlgebra ℝ g]

lemma root_forward (t : LieSubalgebra ℝ g) (x y : g) (hx : x ∈ t) (hy : y ∈ t)
    (h : ∀ z : g, ⁅x, z⁆ = 0 → ⁅y, z⁆ = 0) (β : t →ₗ[ℝ] ℂ) (hβ : IsRoot t β)
    (h0 : β ⟨x, hx⟩ = 0) : β ⟨y, hy⟩ = 0 := by
  obtain ⟨-, w, hw, hw'⟩ := hβ
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := g) Complex.basisOneI
  have he : ∀ (z : g) p i, e ⁅(1 : ℂ) ⊗ₜ[ℝ] z, p⁆ i = ⁅z, e p i⁆ := fun z p i => by
    induction p using TensorProduct.induction_on with
    | zero => rw [show ⁅(1 : ℂ) ⊗ₜ[ℝ] z, (0 : ℂ ⊗[ℝ] g)⁆ = 0 from lie_zero (L := ℂ ⊗[ℝ] g) _]; simp
    | tmul => simp [e, LieAlgebra.ExtendScalars.bracket_tmul]
    | add p q _ _ => rw [show ⁅(1 : ℂ) ⊗ₜ[ℝ] z, p + q⁆ = _ from LieRing.lie_add _ _ _]; simp [*]
  have h1 : ⁅(1 : ℂ) ⊗ₜ[ℝ] y, w⁆ = 0 := e.injective <| Finsupp.ext fun i => by
    rw [he, h, map_zero]
    · rfl
    rw [← he, hw' ⟨x, hx⟩, h0, zero_smul, map_zero]
    rfl
  exact (smul_eq_zero.1 ((hw' ⟨y, hy⟩).symm.trans h1)).resolve_right hw

variable (B : LinearMap.BilinForm ℝ g) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) (hi : ∀ z u v : g, B ⁅z, u⁆ v = -B u ⁅z, v⁆)

include hs hp hi in
lemma root_backward [FiniteDimensional ℝ g] (t : LieSubalgebra ℝ g)
    (hab : ∀ a ∈ t, ∀ b ∈ t, ⁅a, b⁆ = 0)
    (x y : g) (hx : x ∈ t) (hy : y ∈ t)
    (hroot : ∀ β : t →ₗ[ℝ] ℂ, IsRoot t β → β ⟨x, hx⟩ = 0 → β ⟨y, hy⟩ = 0)
    (z : g) (hz : ⁅x, z⁆ = 0) : ⁅y, z⁆ = 0 := by
  have hcomm : ∀ h ∈ t, ∀ k ∈ t, ∀ v : g, ⁅h, ⁅k, v⁆⁆ = ⁅k, ⁅h, v⁆⁆ := fun h hh k hk v => by
    rw [leibniz_lie, hab h hh k hk, zero_lie, zero_add]
  -- diagonalise `ad h ∘ ad y` on the centralizer of `x`
  let C := LinearMap.ker (LieAlgebra.ad ℝ g x)
  let T : t → C →ₗ[ℝ] C := fun h =>
    (LieAlgebra.ad ℝ g h ∘ₗ LieAlgebra.ad ℝ g y).restrict (p := C) (q := C) fun v (hv : ⁅x, v⁆ = 0) =>
      show ⁅x, ⁅(h : g), ⁅y, v⁆⁆⁆ = 0 by rw [hcomm x hx h h.2, hcomm x hx y hy, hv, lie_zero, lie_zero]
  have hj := joint (B.restrict C) (fun u v => hs u v) (fun u hu => hp u (by simpa using hu)) T
    (fun h a b => show B ⁅(h : g), ⁅y, (a : g)⁆⁆ b = B a ⁅(h : g), ⁅y, (b : g)⁆⁆ by
      rw [hi, hi, neg_neg, hcomm y hy h h.2])
    (fun p q => LinearMap.ext fun v => Subtype.ext <|
      show ⁅(p : g), ⁅y, ⁅(q : g), ⁅y, (v : g)⁆⁆⁆⁆ = ⁅(q : g), ⁅y, ⁅(p : g), ⁅y, (v : g)⁆⁆⁆⁆ by
        rw [hcomm y hy q q.2, hcomm y hy p p.2, hcomm _ p.2 _ q.2])
  have hle : (⊤ : Submodule ℝ C) ≤ LinearMap.ker (LieAlgebra.ad ℝ g y ∘ₗ C.subtype) := by
    rw [← hj]
    refine iSup_le fun χ ⟨u, hxu⟩ hv => ?_
    have hc : ∀ h : t, ⁅(h : g), ⁅y, u⁆⁆ = χ h • u := fun h =>
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv h))
    change ⁅y, u⁆ = 0
    by_contra hyu
    have hu : u ≠ 0 := by rintro rfl; simp at hyu
    have hBu := hp u hu
    have hcy : ⁅y, ⁅y, u⁆⁆ = χ ⟨y, hy⟩ • u := hc ⟨y, hy⟩
    have hneg : χ ⟨y, hy⟩ < 0 := by
      have h1 := hp _ hyu
      rw [hi, hcy, map_smul, smul_eq_mul] at h1
      nlinarith
    have hcx : χ ⟨x, hx⟩ = 0 := by
      have h1 : ⁅x, ⁅y, u⁆⁆ = χ ⟨x, hx⟩ • u := hc ⟨x, hx⟩
      rw [hcomm x hx y hy, show ⁅x, u⁆ = 0 from hxu, lie_zero] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_right hu
    obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ χ ⟨y, hy⟩ = -(r * r) :=
      ⟨√(-χ ⟨y, hy⟩), Real.sqrt_pos.2 (by linarith), by rw [Real.mul_self_sqrt (by linarith), neg_neg]⟩
    let β : t →ₗ[ℝ] ℂ := ((r * B u u)⁻¹ • B.flip u ∘ₗ
      (LieAlgebra.ad ℝ g : g →ₗ[ℝ] g →ₗ[ℝ] g).flip ⁅y, u⁆ ∘ₗ t.toSubmodule.subtype).smulRight Complex.I
    have hβ : ∀ h : t, β h = (χ h / r) • Complex.I := fun h => by
      change ((r * B u u)⁻¹ * B ⁅(h : g), ⁅y, u⁆⁆ u) • Complex.I = _
      rw [hc, map_smul, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      field_simp
    have hβy : β ⟨y, hy⟩ ≠ 0 := by
      rw [hβ]
      exact smul_ne_zero (div_ne_zero hneg.ne hr.ne') Complex.I_ne_zero
    refine hβy (hroot β ⟨fun h => hβy (by rw [h]; rfl),
      (r : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] ⁅y, u⁆, fun h0 => ?_, fun h => ?_⟩ (by rw [hβ, hcx]; simp))
    · have := congrArg (fun p => TensorProduct.equivFinsuppOfBasisLeft Complex.basisOneI p 0) h0
      simp [hr.ne', hu] at this
    · have e1 : ⁅(h : g), u⁆ = (χ h / χ ⟨y, hy⟩) • ⁅y, u⁆ := by
        rw [div_eq_inv_mul, mul_smul, ← lie_smul (χ h) y, ← hc h, ← hcomm _ h.2 _ hy, hcy, lie_smul,
          inv_smul_smul₀ hneg.ne]
      refine (LieRing.lie_add _ _ _).trans ?_
      rw [hβ, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
        one_mul, one_mul, e1, hc, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, smul_add,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', add_comm]
      have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      congr 2 <;> simp [Complex.real_smul, hr2, mul_assoc] <;> field_simp
  exact hle (Submodule.mem_top (x := ⟨z, hz⟩))

lemma compact_iff [FiniteDimensional ℝ g] [LieAlgebra.IsSimple ℝ g] :
    CompactType g ↔ ∀ z : g, z ≠ 0 → killingForm ℝ g z z < 0 := by
  constructor
  · rintro ⟨B, hs, hp, hi⟩ z hz
    rw [killingForm_apply_apply]
    refine trace_neg B hs hp _ (hi z) fun h0 => hz ?_
    have : z ∈ LieAlgebra.center ℝ g := fun v => sw (LinearMap.congr_fun h0 v)
    simpa using this
  · exact fun h => ⟨-killingForm ℝ g,
      fun u v => congrArg Neg.neg (LieModule.traceForm_comm ℝ g g u v), fun u hu => neg_pos.2 (h u hu),
      fun z u v => congrArg Neg.neg (LieModule.traceForm_lieInvariant ℝ g g z u v)⟩

end real

section so3

local instance matLieRing' : LieRing (Matrix (Fin 3) (Fin 3) ℝ) := LieRing.ofAssociativeRing

/-- The skew-symmetric matrix of `v ↦ (a, b, c) × v`. -/
def mk (a b c : ℝ) : so3 :=
  ⟨!![0, -c, b; c, 0, -a; -b, a, 0], by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

lemma mk_surj (x : so3) : ∃ a b c, x = mk a b c := by
  have h := (LieAlgebra.Orthogonal.mem_so _ _ _).1 x.2
  have h' : ∀ i j, x.1 j i = -x.1 i j := fun i j => congrFun (congrFun h i) j
  refine ⟨x.1 2 1, x.1 0 2, x.1 1 0, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk] <;>
    linarith [h' 0 0, h' 1 1, h' 2 2, h' 1 0, h' 2 1, h' 0 2]

/-- The vector triple product formula. -/
lemma so3_dec (x y : so3) :
    (x.1 * x.1).trace • y = (x.1 * y.1).trace • x + (2 : ℝ) • ⁅x, ⁅x, y⁆⁆ := by
  obtain ⟨a, b, c, rfl⟩ := mk_surj x
  obtain ⟨d, e, f, rfl⟩ := mk_surj y
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [mk, Matrix.trace_fin_three, Ring.lie_def] <;> ring

lemma so3_pos (x : so3) (hx : x ≠ 0) : 0 < -(x.1 * x.1).trace := by
  have h : x.1.conjTranspose = -x.1 := by simpa using (LieAlgebra.Orthogonal.mem_so _ _ _).1 x.2
  rw [← Matrix.trace_neg, ← neg_mul, ← h]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg.lt_of_ne' fun h0 =>
    hx (Subtype.ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h0))

lemma so3_compact : CompactType so3 := by
  refine ⟨-((LinearMap.mul ℝ (Matrix (Fin 3) (Fin 3) ℝ)).compr₂ (Matrix.traceLinearMap _ ℝ ℝ)).compl₁₂
    so3.toSubmodule.subtype so3.toSubmodule.subtype,
    fun u v => congrArg Neg.neg (Matrix.trace_mul_comm u.1 v.1), so3_pos, fun z u v => ?_⟩
  change -(⁅z.1, u.1⁆ * v.1).trace = - -(u.1 * ⁅z.1, v.1⁆).trace
  simp only [Ring.lie_def, sub_mul, mul_sub, Matrix.trace_sub]
  rw [Matrix.trace_mul_cycle z.1 u.1 v.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle v.1 z.1 u.1]
  ring

lemma so3_simple : LieAlgebra.IsSimple ℝ so3 := by
  constructor
  · intro I
    refine or_iff_not_imp_left.2 fun hI => eq_top_iff.2 fun y _ => ?_
    rw [LieSubmodule.eq_bot_iff] at hI
    push Not at hI
    obtain ⟨x, hxI, hx⟩ := hI
    refine (I.toSubmodule.smul_mem_iff (neg_pos.1 (so3_pos x hx)).ne).1 ?_
    rw [so3_dec]
    exact I.add_mem (I.smul_mem _ hxI) (I.smul_mem _ (lie_mem_left ℝ so3 I _ _ hxI))
  · intro h
    have := congrArg (fun z : so3 => z.1 1 0) (h.trivial (mk 1 0 0) (mk 0 1 0))
    simp [mk, Ring.lie_def] at this

lemma so3_cent (x y : so3) (hx : x ≠ 0) (h : ⁅x, y⁆ = 0) : y ∈ Submodule.span ℝ {x} := by
  refine (Submodule.smul_mem_iff _ (neg_pos.1 (so3_pos x hx)).ne).1
    (Submodule.mem_span_singleton.2 ⟨(x.1 * y.1).trace, ?_⟩)
  rw [so3_dec, h, lie_zero, smul_zero, add_zero]

lemma so3_max (x : so3) (hx : x ≠ 0) (t : LieSubalgebra ℝ so3) (ht : IsMaxAbelian ℝ t)
    (hxt : x ∈ t) : t.toSubmodule = Submodule.span ℝ {x} :=
  le_antisymm (fun y hy => so3_cent x y hx ((abel_iff t).1 ht.prop x hxt y hy))
    ((Submodule.span_singleton_le_iff_mem _ _).2 hxt)

lemma so3_line (x : so3) (hx : x ≠ 0) :
    (∀ t : LieSubalgebra ℝ so3,
      (IsMaxAbelian ℝ t ∧ x ∈ t) ↔ t.toSubmodule = Submodule.span ℝ {x}) ∧
    (maxAbelianInter ℝ x).toSubmodule = Submodule.span ℝ {x} := by
  refine ⟨fun t => ⟨fun h => so3_max x hx t h.1 h.2, fun h => ?_⟩,
    le_antisymm (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)⟩
  · obtain ⟨t', h1, h2⟩ := exists_max_mem (K := ℝ) x
    rw [LieSubalgebra.toSubmodule_injective (h.trans (so3_max x hx t' h1 h2).symm)]
    exact ⟨h1, h2⟩
  · exact so3_cent x y hx (sw ((key (K := ℝ) x y).1 hy x (lie_self x)))
  · exact (key (K := ℝ) x x).2 fun z hz => hz

end so3

end P422913

open P422913 OMA.S_mo_422913_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_422913_c2.main := by
  refine ⟨fun g _ _ _ _ hc => ⟨fun x => ⟨exists_max_mem x, inter_eq x, key x, fun t hx ht y => ?_⟩, ?_⟩,
    fun g _ _ _ _ => compact_iff, fun K g _ _ _ x => ⟨exists_max_mem x, inter_eq x, key x⟩,
    so3_simple, so3_compact, so3_line⟩
  · obtain ⟨B, hs, hp, hi⟩ := hc
    constructor
    · intro h
      have hy := (mem_inter x y).1 h t ht hx
      exact ⟨hy, root_forward t x y hx hy ((key x y).1 h)⟩
    · rintro ⟨hy, h⟩
      exact (key x y).2 (root_backward B hs hp hi t ((abel_iff t).1 ht.prop) x y hx hy h)
  · refine eq_bot_iff.2 fun y hy => ?_
    have : y ∈ LieAlgebra.center ℝ g := fun v => sw ((key (K := ℝ) (0 : g) y).1 hy v (zero_lie v))
    simpa using this
