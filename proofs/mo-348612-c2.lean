import OMAStatements.S_mo_348612_c2

namespace OMA.S_mo_348612_c2

noncomputable section

open Module

/-! Schur's bound, using an orbit of largest dimension. -/

section Schur

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (A : Subalgebra ℂ (Module.End ℂ V))

def atVec (v : V) : A →ₗ[ℂ] V where
  toFun a := (a : Module.End ℂ V) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atKer (v w : V) : LinearMap.ker (atVec A v) →ₗ[ℂ] V :=
  (atVec A w).comp (LinearMap.ker (atVec A v)).subtype

lemma exists_max_vec :
    ∃ v : V, ∀ w : V, finrank ℂ (LinearMap.range (atVec A w)) ≤
      finrank ℂ (LinearMap.range (atVec A v)) := by
  let f := fun w => finrank ℂ (LinearMap.range (atVec A w))
  have hf : (Set.range f).Finite := (Set.finite_le_nat (finrank ℂ V)).subset (by
    rintro _ ⟨w, rfl⟩
    exact Submodule.finrank_le (LinearMap.range (atVec A w)))
  obtain ⟨_, ⟨v, rfl⟩, h⟩ := Set.exists_max_image _ id hf ⟨f 0, 0, rfl⟩
  exact ⟨v, fun w => h (f w) ⟨w, rfl⟩⟩

lemma kills_orbit [IsMulCommutative A] {v w : V}
    (a : LinearMap.ker (atVec A v)) (hw : w ∈ LinearMap.range (atVec A v)) :
    atKer A v w a = 0 := by
  obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hw
  have ha : atVec A v a.val = 0 := a.property
  change atVec A v (a.val * b) = 0
  rw [mul_comm' a.val b]
  change (b : Module.End ℂ V) (atVec A v a.val) = 0
  rw [ha, map_zero]

lemma ker_rank_lt [IsMulCommutative A] {v : V}
    (hm : ∀ w : V, finrank ℂ (LinearMap.range (atVec A w)) ≤
      finrank ℂ (LinearMap.range (atVec A v))) {w : V} (hw : w ≠ 0) :
    finrank ℂ (LinearMap.range (atKer A v w)) <
      finrank ℂ (LinearMap.range (atVec A v)) := by
  by_contra! h
  have hle : LinearMap.range (atKer A v w) ≤ LinearMap.range (atVec A w) := by
    rintro _ ⟨b, rfl⟩
    exact ⟨b.val, rfl⟩
  have he := Submodule.eq_of_le_of_finrank_le hle ((hm w).trans h)
  have hmem : w ∈ LinearMap.range (atKer A v w) := by
    rw [he]
    exact ⟨1, rfl⟩
  obtain ⟨b, hb⟩ := LinearMap.mem_range.mp hmem
  have bv : (b.val : Module.End ℂ V) v = 0 := b.property
  change (b.val : Module.End ℂ V) w = w at hb
  have step : LinearMap.range (atVec A v) ≤ LinearMap.range (atVec A (v + w)) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a * (1 - b.val), ?_⟩
    change (a : Module.End ℂ V) (v + w - (b.val : Module.End ℂ V) (v + w)) =
      (a : Module.End ℂ V) v
    rw [map_add, bv, hb, zero_add, add_sub_cancel_right]
  have eq := Submodule.eq_of_le_of_finrank_le step (hm (v + w))
  have hw' : w ∈ LinearMap.range (atVec A v) := by
    rw [eq]
    refine ⟨b.val, ?_⟩
    change (b.val : Module.End ℂ V) (v + w) = w
    rw [map_add, bv, hb, zero_add]
  exact hw (hb.symm.trans (kills_orbit A b hw'))

set_option maxHeartbeats 400000 in
lemma ker_rank_bound [IsMulCommutative A] {v : V}
    (hm : ∀ w : V, finrank ℂ (LinearMap.range (atVec A w)) ≤
      finrank ℂ (LinearMap.range (atVec A v))) (W : Submodule ℂ V)
    (hc : IsCompl (LinearMap.range (atVec A v)) W) :
    finrank ℂ (LinearMap.ker (atVec A v)) ≤
      finrank ℂ W * (finrank ℂ (LinearMap.range (atVec A v)) - 1) := by
  let b := Module.finBasis ℂ W
  let f := fun i => atKer A v (b i : V)
  let L : LinearMap.ker (atVec A v) →ₗ[ℂ] (∀ i, LinearMap.range (f i)) :=
    LinearMap.pi fun i => (f i).rangeRestrict
  have hi : Function.Injective L := by
    intro x y h
    have he : (x.val : Module.End ℂ V).comp W.subtype =
        (y.val : Module.End ℂ V).comp W.subtype := by
      apply b.ext
      intro i
      exact congrArg Subtype.val (congrFun h i)
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    have hz : z ∈ LinearMap.range (atVec A v) ⊔ W := by
      rw [hc.codisjoint.eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, map_add]
    have hx : (x.val : Module.End ℂ V) u = 0 := kills_orbit A x hu
    have hy : (y.val : Module.End ℂ V) u = 0 := kills_orbit A y hu
    rw [hx, hy, zero_add, zero_add]
    exact DFunLike.congr_fun he ⟨t, ht⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at hd
  refine hd.trans ?_
  calc
    _ ≤ ∑ _ : Fin (finrank ℂ W), (finrank ℂ (LinearMap.range (atVec A v)) - 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hne : (b i : V) ≠ 0 := fun e => b.ne_zero i (Subtype.ext e)
      have hi' := ker_rank_lt A hm hne
      change finrank ℂ (LinearMap.range (atKer A v (b i : V))) ≤ _
      omega
    _ = _ := by simp

lemma schur_arith (r s k n : ℕ) (h : k ≤ s * (r - 1)) (he : r + s = n) :
    r + k ≤ n ^ 2 / 4 + 1 := by
  subst n
  cases r with
  | zero =>
    simp at h
    omega
  | succ t =>
    rw [Nat.add_sub_cancel] at h
    have ht : t + s * t ≤ (t + 1 + s) ^ 2 / 4 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 4)]
      zify
      nlinarith [sq_nonneg ((t : ℤ) - (s : ℤ) - 1)]
    omega

lemma schur_bound [IsMulCommutative A] :
    finrank ℂ A ≤ if finrank ℂ V = 0 then 0 else finrank ℂ V ^ 2 / 4 + 1 := by
  split
  next h =>
    haveI : Subsingleton V := (Module.finrank_eq_zero_iff_of_free ℂ V).mp h
    haveI : Subsingleton A := ⟨fun x y => Subtype.ext (LinearMap.ext fun _ =>
      Subsingleton.elim _ _)⟩
    exact (Module.finrank_eq_zero_of_subsingleton ℂ A).le
  next =>
    obtain ⟨v, hm⟩ := exists_max_vec A
    obtain ⟨W, hc⟩ := (LinearMap.range (atVec A v)).exists_isCompl
    rw [← (atVec A v).finrank_range_add_finrank_ker]
    exact schur_arith _ _ _ _ (ker_rank_bound A hm W hc)
      (Submodule.finrank_add_eq_of_isCompl hc)

end Schur

/-! The decomposition and the finite order operator in each component. -/

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev PermN (N : ℕ) := Equiv.Perm (Fin N)
abbrev unitG {N : ℕ} (g : PermN N) : CS N := MonoidAlgebra.single g 1
abbrev shift (N : ℕ) : CS N := unitG (finRotate N)

set_option maxHeartbeats 400000 in
lemma wedderburn (N : ℕ) :
    ∃ (r : ℕ) (d : Fin r → ℕ), Nonempty (CS N ≃ₐ[ℂ] MatProd d) := by
  haveI : FiniteDimensional ℂ (CS N) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (PermN N) ℂ)
  haveI : NeZero (Nat.card (PermN N) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos.ne')⟩
  obtain ⟨r, d, _, e⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (CS N)
  exact ⟨r, d, e⟩

variable {N r : ℕ} {d : Fin r → ℕ}

lemma unit_mul (g h : PermN N) : unitG g * unitG h = unitG (g * h) := by
  simp only [unitG, MonoidAlgebra.single_mul_single, one_mul]

lemma shift_pow (N j : ℕ) : shift N ^ j = unitG (finRotate N ^ j) := by
  simp only [shift, unitG, MonoidAlgebra.single_pow, one_pow]

open scoped Fin.NatCast in
lemma shift_order (N : ℕ) [NeZero N] : shift N ^ N = 1 := by
  have hp (i : Fin N) (j : ℕ) : (finRotate N ^ j) i = i + (j : Fin N) := by
    induction j with
    | zero => rw [pow_zero, Equiv.Perm.one_apply, Fin.natCast_zero, add_zero]
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, ih, Nat.cast_add_one, add_assoc]
  have he : finRotate N ^ N = 1 := by
    apply Equiv.ext
    intro i
    change (finRotate N ^ N) i = i
    rw [hp, Fin.natCast_self, add_zero]
  rw [shift_pow, he] <;> rfl

lemma cent_iff (x : CS N) : x ∈ Cent N ↔ Commute (shift N) x := by
  rw [Subalgebra.mem_centralizer_iff ℂ]
  constructor
  · exact fun h => h _ ⟨finRotate N, Subgroup.mem_zpowers _, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hg)
    simpa only [shift_pow] using (h.pow_left j).eq

def rep (φ : CS N ≃ₐ[ℂ] MatProd d) (i : Fin r) : CS N →ₐ[ℂ] Module.End ℂ (Vec (d i)) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp
    ((Pi.evalAlgHom ℂ (fun j => Sq (d j)) i).comp φ.toAlgHom)

lemma rep_ext (φ : CS N ≃ₐ[ℂ] MatProd d) {x y : CS N}
    (h : ∀ i, rep φ i x = rep φ i y) : x = y := by
  apply φ.injective
  funext i
  exact (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (d i))).injective (h i)

lemma rep_surj (φ : CS N ≃ₐ[ℂ] MatProd d)
    (T : ∀ i, Module.End ℂ (Vec (d i))) : ∃ x, ∀ i, rep φ i x = T i := by
  obtain ⟨x, hx⟩ := φ.surjective (fun i => LinearMap.toMatrixAlgEquiv' (T i))
  refine ⟨x, fun i => ?_⟩
  change Matrix.toLinAlgEquiv' (φ x i) = T i
  rw [hx]
  exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _

lemma root_pow (N k : ℕ) :
    root N k = Complex.exp (2 * Real.pi * Complex.I / N) ^ k := by
  rw [← Complex.exp_nat_mul]
  unfold root
  congr 1
  ring

lemma root_mul (N j k : ℕ) : root N (j * k) = root N k ^ j := by
  rw [root_pow, root_pow, pow_mul']

lemma root_order (N k : ℕ) [NeZero N] : root N k ^ N = 1 := by
  rw [root_pow, ← pow_mul, pow_mul', (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one,
    one_pow]

lemma root_inj (N : ℕ) [NeZero N] : Function.Injective (fun k : Fin N => root N k) := by
  intro i j h
  simp only [root_pow] at h
  exact Fin.ext ((Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_inj i.isLt j.isLt h)

section Periodic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [NeZero N] {T : Module.End ℂ V}

set_option maxHeartbeats 400000 in
lemma periodic_internal (hT : T ^ N = 1) :
    DirectSum.IsInternal (fun k : Fin N => T.eigenspace (root N k)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hs : T.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℂ) hN one_ne_zero).squarefree
    rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_one, hT, sub_self]
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact T.eigenspaces_iSupIndep.comp (root_inj N)
  apply top_unique
  rw [← hs.iSup_eigenspace_eq_top]
  apply iSup_le
  intro z
  by_cases hz : T.eigenspace z = ⊥
  · rw [hz]
    exact bot_le
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff.mpr hz).exists_hasEigenvector
  have he : z ^ N = 1 := by
    apply smul_left_injective ℂ hv.2
    change z ^ N • v = (1 : ℂ) • v
    rw [← hv.pow_apply N, hT, Module.End.one_apply, one_smul]
  obtain ⟨j, hj, rfl⟩ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).eq_pow_of_pow_eq_one he
  have h := le_iSup (fun k : Fin N => T.eigenspace (root N k)) (⟨j, hj⟩ : Fin N)
  simpa only [root_pow] using h

set_option maxHeartbeats 400000 in
lemma average_proj (hT : T ^ N = 1) {z : ℂ} (hz : z ^ N = 1) (hne : z ≠ 0) :
    LinearMap.IsProj (T.eigenspace z)
      ((1 / (N : ℂ)) • ∑ j ∈ Finset.range N, (z⁻¹ • T) ^ j) := by
  let S := z⁻¹ • T
  have hs : S ^ N = 1 := by
    unfold S
    rw [smul_pow, inv_pow, hz, inv_one, one_smul, hT]
  let P := ∑ j ∈ Finset.range N, S ^ j
  have he : S * P = P := by
    have h : (S - 1) * P = 0 := by
      unfold P
      rw [mul_geom_sum, hs, sub_self]
    rwa [sub_mul, one_mul, sub_eq_zero] at h
  constructor
  · intro x
    apply Module.End.mem_eigenspace_iff.mpr
    change T ((1 / (N : ℂ)) • P x) = z • ((1 / (N : ℂ)) • P x)
    have h : z⁻¹ • T (P x) = P x := DFunLike.congr_fun he x
    have h' : T (P x) = z • P x :=
      (smul_inv_smul₀ hne (T (P x))).symm.trans (congrArg (z • ·) h)
    rw [map_smul, h', smul_comm z]
  · intro x hx
    have hx' : S x = x := by
      change z⁻¹ • T x = x
      rw [Module.End.mem_eigenspace_iff.mp hx, inv_smul_smul₀ hne]
    have hp (j : ℕ) : (S ^ j) x = x := by
      induction j with
      | zero => rw [pow_zero, Module.End.one_apply]
      | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hx']
    change ((1 / (N : ℂ)) • P) x = x
    rw [LinearMap.smul_apply]
    simp only [P, LinearMap.sum_apply, hp, Finset.sum_const, Finset.card_range, one_div]
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hN]

lemma periodic_trace (hT : T ^ N = 1) (k : ℕ) :
    (finrank ℂ (T.eigenspace (root N k)) : ℂ) =
      (1 / N : ℂ) * ∑ j ∈ Finset.range N, (root N (j * k))⁻¹ * LinearMap.trace ℂ V (T ^ j) := by
  have hn : root N k ≠ 0 := Complex.exp_ne_zero _
  rw [← (average_proj hT (root_order N k) hn).trace, map_smul, map_sum]
  simp only [smul_pow, map_smul, smul_eq_mul, root_mul, inv_pow]

end Periodic

abbrev Bases (φ : CS N ≃ₐ[ℂ] MatProd d) :=
  ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p)

section Blocks

variable (φ : CS N ≃ₐ[ℂ] MatProd d)

lemma multiplicity [NeZero N] (p : Fin r × Fin N) :
    (mult φ p : ℂ) = (1 / N : ℂ) * ∑ j ∈ Finset.range N,
      (root N (j * p.2))⁻¹ * (φ (MonoidAlgebra.single (finRotate N ^ j) 1) p.1).trace := by
  have hp : rep φ p.1 (shift N) ^ N = 1 := by rw [← map_pow, shift_order, map_one]
  refine (periodic_trace hp p.2.val).trans ?_
  apply congrArg ((1 / (N : ℂ)) * ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_pow, shift_pow]
  exact congrArg ((root N (j * p.2))⁻¹ * ·)
    (Matrix.trace_toLin'_eq (φ (unitG (finRotate N ^ j)) p.1))

lemma eig_internal [NeZero N] (i : Fin r) :
    DirectSum.IsInternal (M := Vec (d i)) (S := Submodule ℂ (Vec (d i)))
      (fun k : Fin N => eig φ (i, k)) := by
  have hp : rep φ i (shift N) ^ N = 1 := by rw [← map_pow, shift_order, map_one]
  exact periodic_internal (N := N) (T := rep φ i (shift N)) hp

def allBasis (b : Bases φ) [NeZero N] (i : Fin r) :
    Module.Basis (Σ k : Fin N, Fin (mult φ (i, k))) ℂ (Vec (d i)) :=
  (eig_internal φ i).collectedBasis (α := fun k => Fin (mult φ (i, k))) (fun k => b (i, k))

variable (b : Bases φ)

lemma allBasis_apply [NeZero N] (i : Fin r) (k : Fin N) (j : Fin (mult φ (i, k))) :
    allBasis φ b i ⟨k, j⟩ = (b (i, k) j : Vec (d i)) := by
  exact congrFun ((eig_internal φ i).collectedBasis_coe
    (α := fun k => Fin (mult φ (i, k))) (fun k => b (i, k))) ⟨k, j⟩

lemma sum_mult [NeZero N] : ∑ p, mult φ p = ∑ i, d i := by
  let c : Bases φ := fun p => Module.finBasis ℂ (eig φ p)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have h := Module.finrank_eq_card_basis (allBasis φ c i)
  simp only [Vec, Module.finrank_pi, Fintype.card_fin, Fintype.card_sigma] at h
  exact h.symm

lemma on_eig (p : Fin r × Fin N) (v : eig φ p) :
    rep φ p.1 (shift N) v = root N p.2 • (v : Vec (d p.1)) := by
  apply Module.End.mem_eigenspace_iff.mp
  exact v.property

lemma preserves (p : Fin r × Fin N) (x : Cent N) :
    ∀ u ∈ eig φ p, rep φ p.1 x u ∈ eig φ p := by
  have h := (cent_iff _).mp x.property
  have hc : Commute (rep φ p.1 (shift N)) (rep φ p.1 x) := h.map (rep φ p.1)
  exact Module.End.mapsTo_genEigenspace_of_comm hc (root N p.2) 1

set_option maxHeartbeats 400000 in
def restricted (p : Fin r × Fin N) : Cent N →ₐ[ℂ] Module.End ℂ (eig φ p) where
  toFun x := (rep φ p.1 x).restrict (preserves φ p x)
  map_zero' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change rep φ p.1 0 v = 0
    rw [map_zero, LinearMap.zero_apply]
  map_add' x y := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change rep φ p.1 (x.val + y.val) v = rep φ p.1 x v + rep φ p.1 y v
    rw [map_add, LinearMap.add_apply]
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change rep φ p.1 1 v = v.val
    rw [map_one, Module.End.one_apply]
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change rep φ p.1 (x.val * y.val) v = rep φ p.1 x (rep φ p.1 y v)
    rw [map_mul, Module.End.mul_apply]
  commutes' z := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change rep φ p.1 (algebraMap ℂ (CS N) z) v = z • v.val
    rw [AlgHom.commutes, Module.algebraMap_end_apply]

def blockMap : Cent N →ₐ[ℂ] MatProd (mult φ) :=
  AlgHom.pi fun p => (LinearMap.toMatrixAlgEquiv (b p)).toAlgHom.comp (restricted φ p)

lemma blockMap_inj [NeZero N] : Function.Injective (blockMap φ b) := by
  intro x y h
  apply Subtype.ext
  apply rep_ext φ
  intro i
  apply (allBasis φ b i).ext
  rintro ⟨k, j⟩
  rw [allBasis_apply φ b i k j]
  have he : restricted φ (i, k) x = restricted φ (i, k) y :=
    (LinearMap.toMatrixAlgEquiv (b (i, k))).injective (congrFun h (i, k))
  have hv := congrArg Subtype.val (DFunLike.congr_fun he (b (i, k) j))
  exact hv

lemma assemble [NeZero N] (T : ∀ p, Module.End ℂ (eig φ p)) :
    ∃ x : CS N, ∀ (p : Fin r × Fin N) (j : Fin (mult φ p)),
      rep φ p.1 x (b p j) = (T p (b p j) : Vec (d p.1)) := by
  let f (i : Fin r) (a : Σ k : Fin N, Fin (mult φ (i, k))) : Vec (d i) :=
    (T (i, a.1) (b (i, a.1) a.2) : Vec (d i))
  let F (i : Fin r) : Module.End ℂ (Vec (d i)) := (allBasis φ b i).constr ℂ (f i)
  obtain ⟨x, hx⟩ := rep_surj φ F
  refine ⟨x, ?_⟩
  rintro ⟨i, k⟩ j
  change rep φ i x (b (i, k) j) = (T (i, k) (b (i, k) j) : Vec (d i))
  rw [hx i, ← allBasis_apply φ b i k j]
  exact (allBasis φ b i).constr_basis ℂ (f i) ⟨k, j⟩

lemma assembled_mem [NeZero N] (T : ∀ p, Module.End ℂ (eig φ p)) (x : CS N)
    (hx : ∀ (p : Fin r × Fin N) (j : Fin (mult φ p)),
      rep φ p.1 x (b p j) = (T p (b p j) : Vec (d p.1))) : x ∈ Cent N := by
  apply (cent_iff _).mpr
  show shift N * x = x * shift N
  apply rep_ext φ
  intro i
  rw [map_mul, map_mul]
  apply (allBasis φ b i).ext
  rintro ⟨k, j⟩
  rw [allBasis_apply φ b i k j, Module.End.mul_apply, Module.End.mul_apply, hx (i, k) j,
    on_eig φ (i, k) (T (i, k) (b (i, k) j)), on_eig φ (i, k) (b (i, k) j),
    map_smul, hx (i, k) j]

lemma blockMap_surj [NeZero N] : Function.Surjective (blockMap φ b) := by
  intro M
  let T := fun p => (LinearMap.toMatrixAlgEquiv (b p)).symm (M p)
  obtain ⟨x, hx⟩ := assemble φ b T
  let y : Cent N := ⟨x, assembled_mem φ b T x hx⟩
  refine ⟨y, ?_⟩
  funext p
  have he : restricted φ p y = T p := by
    apply (b p).ext
    exact fun j => Subtype.ext (hx p j)
  change LinearMap.toMatrixAlgEquiv (b p) (restricted φ p y) = M p
  rw [he]
  exact (LinearMap.toMatrixAlgEquiv (b p)).apply_symm_apply _

set_option maxHeartbeats 400000 in
lemma action_exists [NeZero N] :
    ∃ Ψ : Cent N ≃ₐ[ℂ] MatProd (mult φ), IsAction φ b Ψ := by
  refine ⟨AlgEquiv.ofBijective (blockMap φ b) ⟨blockMap_inj φ b, blockMap_surj φ b⟩, ?_⟩
  intro x p j
  let T := restricted φ p x
  change (T (b p j) : Vec (d p.1)) =
    ∑ i, LinearMap.toMatrixAlgEquiv (b p) T i j • (b p i : Vec (d p.1))
  have h := congrArg (eig φ p).subtype ((b p).sum_repr (T (b p j)))
  rw [map_sum] at h
  simp only [map_smul] at h
  simp only [LinearMap.toMatrixAlgEquiv_apply]
  exact h.symm

end Blocks

/-! Averaging and the adjoint. -/

section Averaging

open scoped ComplexOrder

variable (φ : CS N ≃ₐ[ℂ] MatProd d) (i : Fin r)

lemma form_eq (u v : Vec (d i)) :
    form φ i u v = ∑ g : PermN N, star (rep φ i (unitG g) u) ⬝ᵥ rep φ i (unitG g) v := rfl

lemma form_star (u v : Vec (d i)) : star (form φ i u v) = form φ i v u := by
  rw [form_eq, form_eq, star_sum]
  apply Finset.sum_congr rfl
  intro g _
  exact (Matrix.star_dotProduct _ _).symm

def pairWith (u : Vec (d i)) : Vec (d i) →ₗ[ℂ] ℂ where
  toFun := form φ i u
  map_add' v w := by simp only [form_eq, map_add, dotProduct_add, Finset.sum_add_distrib]
  map_smul' z v := by
    simp only [form_eq, map_smul, dotProduct_smul, Finset.smul_sum, RingHom.id_apply]

lemma form_smul (u v : Vec (d i)) (z : ℂ) :
    form φ i u (z • v) = z * form φ i u v := (pairWith φ i u).map_smul z v

lemma form_smul_left (u v : Vec (d i)) (z : ℂ) :
    form φ i (z • u) v = star z * form φ i u v := by
  rw [← form_star, form_smul, star_mul, form_star, mul_comm]

lemma form_sum {α : Type} [Fintype α] (u : Vec (d i)) (v : α → Vec (d i)) :
    form φ i u (∑ a, v a) = ∑ a, form φ i u (v a) :=
  map_sum (pairWith φ i u) v Finset.univ

lemma form_sum_left {α : Type} [Fintype α] (u : α → Vec (d i)) (v : Vec (d i)) :
    form φ i (∑ a, u a) v = ∑ a, form φ i (u a) v := by
  rw [← form_star, form_sum, star_sum]
  simp only [form_star]

lemma form_definite (u : Vec (d i)) (h : form φ i u u = 0) : u = 0 := by
  rw [form_eq] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (g : PermN N) _ => dotProduct_star_self_nonneg (rep φ i (unitG g) u))).mp h
  have he := dotProduct_star_self_eq_zero.mp (h' 1 (Finset.mem_univ _))
  change rep φ i 1 u = 0 at he
  rwa [map_one, Module.End.one_apply] at he

def avgCore : InnerProductSpace.Core ℂ (Vec (d i)) where
  inner := form φ i
  conj_inner_symm u v := form_star φ i v u
  re_inner_nonneg u := by
    change 0 ≤ (form φ i u u).re
    refine (Complex.nonneg_iff.mp ?_).1
    rw [form_eq]
    exact Finset.sum_nonneg (fun _ _ => dotProduct_star_self_nonneg _)
  add_left u v w := by simp only [form_eq, map_add, star_add, add_dotProduct, Finset.sum_add_distrib]
  smul_left u v z := form_smul_left φ i u v z
  definite := form_definite φ i

lemma form_invariant (g : PermN N) (u v : Vec (d i)) :
    form φ i (rep φ i (unitG g) u) (rep φ i (unitG g) v) = form φ i u v := by
  rw [form_eq, form_eq]
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro h
  simp only [← Module.End.mul_apply, ← map_mul, unit_mul, Equiv.coe_mulRight]

lemma group_adj (g : PermN N) (u v : Vec (d i)) :
    form φ i (rep φ i (unitG g) u) v = form φ i u (rep φ i (unitG g⁻¹) v) := by
  have h := form_invariant φ i g u (rep φ i (unitG g⁻¹) v)
  have he : rep φ i (unitG g) (rep φ i (unitG g⁻¹) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, unit_mul, mul_inv_cancel]
    change rep φ i 1 v = v
    rw [map_one, Module.End.one_apply]
  rwa [he] at h

lemma expand_cs (x : CS N) : (∑ g : PermN N, x.coeff g • unitG g) = x :=
  (MonoidAlgebra.basis (PermN N) ℂ).sum_repr x

lemma expand_adj (x : CS N) : adj x = ∑ g : PermN N, star (x.coeff g) • unitG g⁻¹ := by
  simp only [adj, unitG, MonoidAlgebra.smul_single', mul_one, starRingEnd_apply]

set_option maxHeartbeats 400000 in
lemma form_adj (x : CS N) (u v : Vec (d i)) :
    form φ i (rep φ i x u) v = form φ i u (rep φ i (adj x) v) := by
  rw [expand_adj]
  conv_lhs => rw [← expand_cs x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, form_sum_left,
    form_sum, form_smul_left, form_smul, group_adj]

end Averaging

section Inner

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma ortho_subspace (c : InnerProductSpace.Core ℂ V) (W : Submodule ℂ V) :
    ∃ b : Module.Basis (Fin (finrank ℂ W)) ℂ W, ∀ j k, j ≠ k →
      c.inner (b j) (b k) = 0 := by
  letI : InnerProductSpace.Core ℂ V := c
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  let b := stdOrthonormalBasis ℂ W
  exact ⟨b.toBasis, fun _ _ h => b.orthonormal.2 h⟩

set_option maxHeartbeats 400000 in
lemma joint_basis {α : Type} (c : InnerProductSpace.Core ℂ V) (T : α → Module.End ℂ V)
    (hs : ∀ a u v, c.inner (T a u) v = c.inner u (T a v))
    (hc : ∀ a b, Commute (T a) (T b)) :
    ∃ (b : Module.Basis (Fin (finrank ℂ V)) ℂ V) (z : α → Fin (finrank ℂ V) → ℂ),
      ∀ a j, T a (b j) = z a j • b j := by
  classical
  letI : InnerProductSpace.Core ℂ V := c
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  let W (χ : α → ℂ) := ⨅ a, (T a).eigenspace (χ a)
  have ht : ∀ a, (T a).IsSymmetric := hs
  have h : DirectSum.IsInternal W :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute ht (fun a b _ => hc a b)
  let B := h.collectedBasis (α := fun χ => Fin (finrank ℂ (W χ)))
    (fun χ => Module.finBasis ℂ (W χ))
  let e := B.indexEquiv (Module.finBasis ℂ V)
  refine ⟨B.reindex e, fun a j => (e.symm j).1 a, ?_⟩
  intro a j
  apply Module.End.mem_eigenspace_iff.mp
  rw [Module.Basis.reindex_apply]
  have hm : B (e.symm j) ∈ W (e.symm j).1 :=
    h.collectedBasis_mem (α := fun χ => Fin (finrank ℂ (W χ)))
      (fun χ => Module.finBasis ℂ (W χ)) (e.symm j)
  exact (Submodule.mem_iInf (fun a => (T a).eigenspace ((e.symm j).1 a))).mp hm a

end Inner

lemma ortho_exists (φ : CS N ≃ₐ[ℂ] MatProd d) :
    ∃ b : Bases φ, IsOrtho φ b := by
  choose b hb using fun p : Fin r × Fin N => ortho_subspace (avgCore φ p.1) (eig φ p)
  exact ⟨b, hb⟩

/-! Explicit families of matrix units. -/

abbrev Rect (n : ℕ) := Fin (n / 2) × Fin (n - n / 2)
abbrev Tags (n : ℕ) := Fin (if n = 0 then 0 else 1) ⊕ Rect n

def row {n : ℕ} (a : Rect n) : Fin n := ⟨a.1.val, by omega⟩
def col {n : ℕ} (a : Rect n) : Fin n := ⟨n / 2 + a.2.val, by omega⟩

lemma row_ne_col {n : ℕ} (a b : Rect n) : row a ≠ col b := by
  intro h
  have he := congrArg Fin.val h
  change a.1.val = n / 2 + b.2.val at he
  omega

lemma rect_inj {n : ℕ} {a b : Rect n} (hr : row a = row b) (hc : col a = col b) : a = b := by
  have hr' := congrArg Fin.val hr
  have hc' := congrArg Fin.val hc
  change a.1.val = b.1.val at hr'
  change n / 2 + a.2.val = n / 2 + b.2.val at hc'
  apply Prod.ext
  · exact Fin.ext hr'
  · exact Fin.ext (Nat.add_left_cancel hc')

def schurGen (n : ℕ) : Tags n → Sq n
  | .inl _ => 1
  | .inr a => Matrix.single (row a) (col a) 1

def diagGen (n : ℕ) (a : Fin n) : Sq n := Matrix.single a a 1

lemma tag_pos {n : ℕ} (i : Fin (if n = 0 then 0 else 1)) : n ≠ 0 := by
  rintro rfl
  exact Fin.elim0 i

lemma tag_unique {n : ℕ} (i j : Fin (if n = 0 then 0 else 1)) : i = j := by
  have h : (if n = 0 then 0 else 1) ≤ 1 := by split <;> omega
  have hi := lt_of_lt_of_le i.isLt h
  have hj := lt_of_lt_of_le j.isLt h
  exact Fin.ext (by omega)

lemma rect_card (n : ℕ) : n / 2 * (n - n / 2) = n ^ 2 / 4 := by
  have hs : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hs with h | h
  · have he : n ^ 2 = 4 * ((n / 2) * (n / 2)) := by
      calc
        _ = (2 * (n / 2)) ^ 2 := congrArg (· ^ 2) h
        _ = _ := by ring
    rw [he, show n - n / 2 = n / 2 by omega]
    omega
  · have he : n ^ 2 = 4 * ((n / 2) * (n / 2 + 1)) + 1 := by
      calc
        _ = (2 * (n / 2) + 1) ^ 2 := congrArg (· ^ 2) h
        _ = _ := by ring
    rw [he, show n - n / 2 = n / 2 + 1 by omega]
    omega

lemma tags_card (n : ℕ) :
    Fintype.card (Tags n) = if n = 0 then 0 else n ^ 2 / 4 + 1 := by
  simp only [Tags, Rect, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, rect_card]
  by_cases h : n = 0
  · subst n
    rfl
  · rw [if_neg h, if_neg h, Nat.add_comm]

lemma entry_indep {n : ℕ} {α : Type} [Fintype α] (f : α → Sq n)
    (h : ∀ a, ∃ i j, f a i j = 1 ∧ ∀ b, b ≠ a → f b i j = 0) :
    LinearIndependent ℂ f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  obtain ⟨i, j, ha, hb⟩ := h a
  have he := congrArg (fun M : Sq n => M i j) hg
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at he
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at he
  · rwa [ha, mul_one] at he
  · intro b _ hn
    rw [hb b hn, mul_zero]

lemma schur_indep (n : ℕ) : LinearIndependent ℂ (schurGen n) := by
  apply entry_indep
  rintro (i | a)
  · let j : Fin n := ⟨0, Nat.pos_of_ne_zero (tag_pos i)⟩
    refine ⟨j, j, Matrix.one_apply_eq _, ?_⟩
    rintro (k | b) h
    · exact (h (congrArg Sum.inl (tag_unique k i))).elim
    · simp only [schurGen]
      apply Matrix.single_apply_of_ne
      exact fun e => row_ne_col b b (e.1.trans e.2.symm)
  · refine ⟨row a, col a, Matrix.single_apply_same _ _ _, ?_⟩
    rintro (k | b) h
    · exact Matrix.one_apply_ne (row_ne_col a a)
    · simp only [schurGen]
      apply Matrix.single_apply_of_ne
      exact fun e => h (congrArg Sum.inr (rect_inj e.1 e.2))

lemma diag_indep (n : ℕ) : LinearIndependent ℂ (diagGen n) := by
  apply entry_indep
  intro a
  refine ⟨a, a, Matrix.single_apply_same _ _ _, ?_⟩
  intro b hn
  unfold diagGen
  apply Matrix.single_apply_of_ne
  exact fun e => hn e.1

lemma schur_comm (n : ℕ) (a b : Tags n) : schurGen n a * schurGen n b =
    schurGen n b * schurGen n a := by
  rcases a with i | a
  · simp only [schurGen, one_mul, mul_one]
  rcases b with j | b
  · simp only [schurGen, one_mul, mul_one]
  simp only [schurGen, Matrix.single_mul_single_of_ne _ _ _ _ (row_ne_col b a).symm,
    Matrix.single_mul_single_of_ne _ _ _ _ (row_ne_col a b).symm]

lemma diag_comm (n : ℕ) (a b : Fin n) : diagGen n a * diagGen n b =
    diagGen n b * diagGen n a := by
  by_cases h : a = b
  · rw [h]
  simp only [diagGen, Matrix.single_mul_single_of_ne _ _ _ _ h,
    Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h)]

section Families

variable {ι : Type} [DecidableEq ι] {m : ι → ℕ} {β : ι → Type}

def placed (f : ∀ p, β p → Sq (m p)) (a : Σ p, β p) : MatProd m :=
  Pi.single a.1 (f a.1 a.2)

lemma placed_comm (f : ∀ p, β p → Sq (m p))
    (hc : ∀ p a b, f p a * f p b = f p b * f p a) (a b : Σ p, β p) :
    placed f a * placed f b = placed f b * placed f a := by
  obtain ⟨p, j⟩ := a
  obtain ⟨q, k⟩ := b
  funext t
  simp only [Pi.mul_apply, placed]
  by_cases h : t = p
  · subst t
    rw [Pi.single_eq_same]
    by_cases he : p = q
    · subst q
      rw [Pi.single_eq_same, hc]
    · rw [Pi.single_eq_of_ne he, mul_zero, zero_mul]
  · rw [Pi.single_eq_of_ne h, zero_mul, mul_zero]

lemma placed_indep [Fintype ι] [∀ p, Fintype (β p)] (f : ∀ p, β p → Sq (m p))
    (hl : ∀ p, LinearIndependent ℂ (f p)) : LinearIndependent ℂ (placed f) := by
  rw [Fintype.linearIndependent_iff]
  rintro g hg ⟨p, j⟩
  refine Fintype.linearIndependent_iff.mp (hl p) (fun k => g ⟨p, k⟩) ?_ j
  have he := congrFun hg p
  rw [Fintype.sum_sigma, Finset.sum_apply, Pi.zero_apply,
    Finset.sum_eq_single_of_mem p (Finset.mem_univ _)] at he
  · simpa only [Finset.sum_apply, Pi.smul_apply, placed, Pi.single_eq_same] using he
  · intro q _ h
    simp only [Finset.sum_apply, Pi.smul_apply, placed, Pi.single_eq_of_ne h.symm,
      smul_zero, Finset.sum_const_zero]

def schurFamily (m : ι → ℕ) : (Σ p, Tags (m p)) → MatProd m :=
  placed (m := m) (β := fun p => Tags (m p)) fun p => schurGen (m p)

def diagFamily (m : ι → ℕ) : (Σ p, Fin (m p)) → MatProd m :=
  placed (m := m) (β := fun p => Fin (m p)) fun p => diagGen (m p)

lemma schur_range (m : ι → ℕ) : Set.range (schurFamily m) = schurSet m := by
  ext x
  constructor
  · rintro ⟨⟨p, i | a⟩, rfl⟩
    · exact Or.inl ⟨p, tag_pos i, rfl⟩
    · exact Or.inr ⟨p, row a, col a, a.1.isLt, Nat.le_add_right _ _, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, a, b, ha, hb, rfl⟩)
    · let j : Fin (if m p = 0 then 0 else 1) := ⟨0, by rw [if_neg hp]; omega⟩
      exact ⟨⟨p, .inl j⟩, rfl⟩
    · let t : Rect (m p) := (⟨a.val, ha⟩, ⟨b.val - m p / 2, by omega⟩)
      have hr : row t = a := Fin.ext rfl
      have hc : col t = b := Fin.ext (Nat.add_sub_of_le hb)
      refine ⟨⟨p, .inr t⟩, ?_⟩
      simp only [schurFamily, placed, schurGen, hr, hc]

def back (Ψ : Cent N ≃ₐ[ℂ] MatProd m) : MatProd m →ₗ[ℂ] CS N :=
  (Cent N).val.toLinearMap.comp Ψ.symm.toLinearMap

lemma back_inj (Ψ : Cent N ≃ₐ[ℂ] MatProd m) : Function.Injective (back Ψ) :=
  fun _ _ h => Ψ.symm.injective (Subtype.ext h)

lemma back_comm (Ψ : Cent N ≃ₐ[ℂ] MatProd m) {x y : MatProd m} (h : x * y = y * x) :
    back Ψ x * back Ψ y = back Ψ y * back Ψ x := by
  have he : Ψ.symm x * Ψ.symm y = Ψ.symm y * Ψ.symm x := by rw [← map_mul, h, map_mul]
  exact congrArg Subtype.val he

lemma back_cent (Ψ : Cent N ≃ₐ[ℂ] MatProd m) (x : MatProd m) :
    ∀ h ∈ H N, h * back Ψ x = back Ψ x * h :=
  (Subalgebra.mem_centralizer_iff ℂ).mp (Ψ.symm x).property

lemma max_range (Ψ : Cent N ≃ₐ[ℂ] MatProd m) :
    maxSet Ψ = Set.range (back Ψ ∘ schurFamily m) := by
  rw [maxSet, ← schur_range, Set.range_comp] <;> rfl

lemma diag_range (Ψ : Cent N ≃ₐ[ℂ] MatProd m) :
    diagSet Ψ = Set.range (back Ψ ∘ diagFamily m) := by
  ext x
  constructor
  · rintro ⟨p, a, rfl⟩
    exact ⟨⟨p, a⟩, rfl⟩
  · rintro ⟨⟨p, a⟩, rfl⟩
    exact ⟨p, a, rfl⟩

variable [Fintype ι]

lemma max_properties (Ψ : Cent N ≃ₐ[ℂ] MatProd m) :
    LinearIndepOn ℂ id (maxSet Ψ) ∧
    (∀ x ∈ maxSet Ψ, ∀ y ∈ maxSet Ψ, x * y = y * x) ∧
    (∀ x ∈ maxSet Ψ, ∀ h ∈ H N, h * x = x * h) ∧
    (maxSet Ψ).ncard = schurSum m := by
  have hi : LinearIndependent ℂ (schurFamily m) :=
    placed_indep (m := m) (β := fun p => Tags (m p)) (fun p => schurGen (m p))
      (fun p => schur_indep (m p))
  have hl := hi.map' (back Ψ) (LinearMap.ker_eq_bot.mpr (back_inj Ψ))
  rw [max_range]
  refine ⟨hl.linearIndepOn_id, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact back_comm Ψ (placed_comm (m := m) (β := fun p => Tags (m p))
      (fun p => schurGen (m p)) (fun p => schur_comm (m p)) a b)
  · rintro _ ⟨a, rfl⟩
    exact back_cent Ψ _
  · rw [Set.ncard_range_of_injective hl.injective, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [tags_card, schurSum]

lemma diag_properties (Ψ : Cent N ≃ₐ[ℂ] MatProd m) :
    LinearIndepOn ℂ id (diagSet Ψ) ∧
    (∀ x ∈ diagSet Ψ, ∀ y ∈ diagSet Ψ, x * y = y * x) ∧
    (∀ x ∈ diagSet Ψ, ∀ h ∈ H N, h * x = x * h) ∧
    (diagSet Ψ).ncard = ∑ p, m p := by
  have hi : LinearIndependent ℂ (diagFamily m) :=
    placed_indep (m := m) (β := fun p => Fin (m p)) (fun p => diagGen (m p))
      (fun p => diag_indep (m p))
  have hl := hi.map' (back Ψ) (LinearMap.ker_eq_bot.mpr (back_inj Ψ))
  rw [diag_range]
  refine ⟨hl.linearIndepOn_id, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact back_comm Ψ (placed_comm (m := m) (β := fun p => Fin (m p))
      (fun p => diagGen (m p)) (fun p => diag_comm (m p)) a b)
  · rintro _ ⟨a, rfl⟩
    exact back_cent Ψ _
  · rw [Set.ncard_range_of_injective hl.injective, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]

end Families

/-! A diagonal unit in an orthogonal basis is self-adjoint. -/

section Diagonal

variable (φ : CS N ≃ₐ[ℂ] MatProd d) (i : Fin r)

lemma eig_pair {k l : Fin N} (u : eig φ (i, k)) (v : eig φ (i, l))
    (h : form φ i u v ≠ 0) : star (root N k) * root N l = 1 := by
  have he := form_invariant φ i (finRotate N) u v
  change form φ i (rep φ i (shift N) u) (rep φ i (shift N) v) = form φ i u v at he
  rw [on_eig φ (i, k) u, on_eig φ (i, l) v, form_smul_left, form_smul, ← mul_assoc] at he
  apply mul_right_cancel₀ h
  rw [one_mul]
  exact he

lemma diff_eig_ortho [NeZero N] {k l : Fin N} (hk : k ≠ l)
    (u : eig φ (i, k)) (v : eig φ (i, l)) : form φ i u v = 0 := by
  by_contra h
  have hu : form φ i u u ≠ 0 := by
    intro he
    have hz := form_definite φ i u he
    apply h
    rw [hz, form_eq]
    simp only [map_zero, star_zero, zero_dotProduct, Finset.sum_const_zero]
  have h1 := eig_pair φ i u u hu
  have h2 := eig_pair φ i u v h
  have hn : star (root N k) ≠ 0 := by
    intro e
    rw [e, zero_mul] at h1
    exact zero_ne_one h1
  exact hk (root_inj N (mul_left_cancel₀ hn (h1.trans h2.symm)))

variable (b : Bases φ)

lemma whole_ortho [NeZero N] (hb : IsOrtho φ b) (a c : Σ k, Fin (mult φ (i, k)))
    (hne : a ≠ c) : form φ i (allBasis φ b i a) (allBasis φ b i c) = 0 := by
  obtain ⟨k, j⟩ := a
  obtain ⟨l, t⟩ := c
  rw [allBasis_apply φ b i k j, allBasis_apply φ b i l t]
  by_cases he : k = l
  · subst l
    exact hb (i, k) j t (fun e => hne (by rw [e]))
  exact diff_eig_ortho φ i he (b (i, k) j) (b (i, l) t)

set_option maxHeartbeats 400000 in
lemma diag_action (Ψ : Cent N ≃ₐ[ℂ] MatProd (mult φ)) (hΨ : IsAction φ b Ψ)
    (p : Fin r × Fin N) (a : Fin (mult φ p)) (q : Fin r × Fin N) (j : Fin (mult φ q)) :
    let x := Ψ.symm (Pi.single p (Matrix.single a a 1))
    rep φ q.1 x (b q j) = 0 ∨ rep φ q.1 x (b q j) = (b q j : Vec (d q.1)) := by
  let x := Ψ.symm (Pi.single p (Matrix.single a a 1))
  have he : rep φ q.1 x (b q j) = ∑ t, Ψ x q t j • (b q t : Vec (d q.1)) := hΨ x q j
  have hx : Ψ x = Pi.single p (Matrix.single a a 1) := Ψ.apply_symm_apply _
  rw [hx] at he
  by_cases h : q = p
  · subst q
    rw [Pi.single_eq_same] at he
    by_cases hj : a = j
    · subst j
      right
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at he
      · rw [Matrix.single_apply_same, one_smul] at he
        exact he
      · intro t _ ht
        rw [Matrix.single_apply_of_row_ne ht.symm, zero_smul]
    · left
      simpa only [Matrix.single_apply_of_col_ne _ _ hj, zero_smul, Finset.sum_const_zero] using he
  · left
    rw [Pi.single_eq_of_ne h] at he
    simpa only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero] using he

lemma pair_ext {α : Type} (B : Module.Basis α ℂ (Vec (d i))) {x y : Vec (d i)}
    (h : ∀ a, form φ i x (B a) = form φ i y (B a)) : x = y := by
  have he : pairWith φ i x = pairWith φ i y := by
    apply B.ext
    exact h
  apply sub_eq_zero.mp
  apply form_definite φ i
  rw [← form_star]
  change star (pairWith φ i (x - y) (x - y)) = 0
  rw [map_sub]
  have h' : form φ i x (x - y) = form φ i y (x - y) := DFunLike.congr_fun he _
  have he' : pairWith φ i (x - y) x = pairWith φ i (x - y) y := by
    change form φ i (x - y) x = form φ i (x - y) y
    rw [← form_star φ i x, ← form_star φ i y, h']
  rw [he', sub_self, star_zero]

lemma adj_of_basis {α : Type} (B : Module.Basis α ℂ (Vec (d i))) (x : CS N)
    (ho : ∀ a c, a ≠ c → form φ i (B a) (B c) = 0)
    (hx : ∀ a, rep φ i x (B a) = 0 ∨ rep φ i x (B a) = B a) :
    rep φ i (adj x) = rep φ i x := by
  apply B.ext
  intro a
  apply pair_ext φ i B
  intro c
  have ha : form φ i (rep φ i (adj x) (B a)) (B c) =
      form φ i (B a) (rep φ i x (B c)) := by
    rw [← form_star, ← form_adj, form_star]
  rw [ha]
  have hz (u : Vec (d i)) : form φ i u 0 = 0 := map_zero (pairWith φ i u)
  have hz' (u : Vec (d i)) : form φ i 0 u = 0 := by rw [← form_star, hz, star_zero]
  by_cases e : a = c
  · subst c
    rcases hx a with h | h <;> simp only [h, hz, hz']
  · rcases hx a with h | h <;> rcases hx c with g | g <;>
      simp only [h, g, hz, hz', ho a c e]

lemma diagonal_adj [NeZero N] (hb : IsOrtho φ b)
    (Ψ : Cent N ≃ₐ[ℂ] MatProd (mult φ)) (hΨ : IsAction φ b Ψ) :
    ∀ x ∈ diagSet Ψ, adj x = x := by
  rintro _ ⟨p, a, rfl⟩
  apply rep_ext φ
  intro t
  apply adj_of_basis φ t (allBasis φ b t) _ (whole_ortho φ t b hb)
  rintro ⟨k, j⟩
  rw [allBasis_apply φ b t k j]
  exact diag_action φ b Ψ hΨ p a (t, k) j

end Diagonal

/-! Upper bounds for arbitrary families. -/

section Upper

variable {c : ℕ}

set_option maxHeartbeats 400000 in
lemma product_bound {ι : Type} [Fintype ι] {m : ι → ℕ} (v : Fin c → MatProd m)
    (hl : LinearIndependent ℂ v) (hc : ∀ a b, v a * v b = v b * v a) : c ≤ schurSum m := by
  let T (p : ι) (a : Fin c) : Module.End ℂ (Vec (m p)) := Matrix.toLinAlgEquiv' (v a p)
  let A (p : ι) := Algebra.adjoin ℂ (Set.range (T p))
  have hA (p : ι) : IsMulCommutative (A p) := by
    apply Algebra.isMulCommutative_adjoin ℂ
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have he : v a p * v b p = v b p * v a p := congrFun (hc a b) p
    unfold T
    rw [← map_mul, he, map_mul]
  let W (p : ι) : Submodule ℂ (Module.End ℂ (Vec (m p))) := (A p).toSubmodule
  let w : Fin c → ∀ p, W p := fun a p =>
    ⟨T p a, show T p a ∈ A p from Algebra.subset_adjoin ⟨a, rfl⟩⟩
  let L : (∀ p, W p) →ₗ[ℂ] MatProd m :=
    LinearMap.piMap (R := ℂ) (φ := fun p => ↥(W p)) (ψ := fun p => Sq (m p)) fun p =>
      (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := Fin (m p))).toLinearMap.comp (W p).subtype
  have hL : L ∘ w = v := by
    funext a p
    change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' (v a p)) = v a p
    exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' (v a p)
  have hw : LinearIndependent ℂ w := by
    refine LinearIndependent.of_comp (v := w) L ?_
    rw [hL]
    exact hl
  have hh : c ≤ ∑ p, finrank ℂ (W p) := by
    calc
      c = Fintype.card (Fin c) := (Fintype.card_fin c).symm
      _ ≤ finrank ℂ (∀ p, W p) := hw.fintype_card_le_finrank
      _ = _ := by
        haveI hfr : ∀ p, Module.Free ℂ (W p) := fun p => Module.Free.of_divisionRing ℂ (W p)
        exact Module.finrank_pi_fintype ℂ (M := fun p => ↥(W p))
  unfold schurSum
  refine hh.trans (Finset.sum_le_sum ?_)
  intro p _
  haveI := hA p
  refine (Subalgebra.finrank_toSubmodule (A p)).le.trans ?_
  simpa only [Vec, Module.finrank_pi, Fintype.card_fin] using schur_bound (A p)

lemma unrestricted_upper {ι : Type} [Fintype ι] {m : ι → ℕ} (Ψ : Cent N ≃ₐ[ℂ] MatProd m)
    (v : Fin c → CS N) (hl : LinearIndependent ℂ v) (hc : ∀ i j, v i * v j = v j * v i)
    (hh : ∀ i, ∀ h ∈ H N, h * v i = v i * h) : c ≤ schurSum m := by
  let w : Fin c → Cent N := fun a => ⟨v a, (Subalgebra.mem_centralizer_iff ℂ).mpr (hh a)⟩
  have hw : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp (Cent N).val.toLinearMap
    exact hl
  refine product_bound (Ψ ∘ w) (hw.map' Ψ.toLinearMap
    (LinearMap.ker_eq_bot.mpr Ψ.injective)) ?_
  intro a b
  have he : w a * w b = w b * w a := Subtype.ext (hc a b)
  simp only [Function.comp_apply, ← map_mul, he]

lemma diagonalize_family (φ : CS N ≃ₐ[ℂ] MatProd d)
    (v : Fin c → CS N) (ha : ∀ a, adj (v a) = v a)
    (hc : ∀ a b, v a * v b = v b * v a) (i : Fin r) :
    ∃ (B : Module.Basis (Fin (finrank ℂ (Vec (d i)))) ℂ (Vec (d i)))
      (z : Fin c → Fin (finrank ℂ (Vec (d i))) → ℂ),
      ∀ a j, rep φ i (v a) (B j) = z a j • B j := by
  apply joint_basis (avgCore φ i) (fun a => rep φ i (v a))
  · intro a u w
    have h := form_adj φ i (v a) u w
    rw [ha] at h
    exact h
  · intro a b
    exact Commute.map (show Commute (v a) (v b) from hc a b) (rep φ i)

set_option maxHeartbeats 400000 in
lemma hermitian_upper (φ : CS N ≃ₐ[ℂ] MatProd d)
    (v : Fin c → CS N) (hl : LinearIndependent ℂ v)
    (ha : ∀ a, adj (v a) = v a) (hc : ∀ a b, v a * v b = v b * v a) :
    c ≤ ∑ i, d i := by
  choose B z hz using diagonalize_family φ v ha hc
  let f : Fin c → (Σ i, Fin (finrank ℂ (Vec (d i)))) → ℂ :=
    fun a p => z p.1 a p.2
  have hf : LinearIndependent ℂ f := by
    refine (Fintype.linearIndependent_iff (R := ℂ) (v := f)).mpr ?_
    intro g hg
    refine Fintype.linearIndependent_iff.mp hl g ?_
    apply rep_ext φ
    intro i
    apply (B i).ext
    intro j
    have he : (∑ a, g a * z i a j) = 0 := by
      have h := congrFun hg ⟨i, j⟩
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, f] using h
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hz,
      smul_smul, ← Finset.sum_smul, he, zero_smul, map_zero, LinearMap.zero_apply]
  simpa only [Module.finrank_pi, Fintype.card_sigma, Fintype.card_fin, Vec] using
    hf.fintype_card_le_finrank

end Upper

/-! Turn the explicit finite sets into families indexed by an initial interval. -/

lemma enumerate {s : Set (CS N)} (hs : s.Finite) (hl : LinearIndepOn ℂ id s)
    {n : ℕ} (hn : s.ncard = n) :
    ∃ v : Fin n → CS N, LinearIndependent ℂ v ∧ ∀ i, v i ∈ s := by
  letI : Fintype s := hs.fintype
  let e : s ≃ Fin n := Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard s).trans hn)
  have h : LinearIndependent ℂ (fun x : s => x.val) := hl
  exact ⟨fun i => (e.symm i).val, h.comp e.symm e.symm.injective, fun i => (e.symm i).property⟩

lemma greatest_general {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (Ψ : Cent N ≃ₐ[ℂ] MatProd m) :
    IsGreatest {c : ℕ | ∃ v : Fin c → CS N, LinearIndependent ℂ v ∧
      (∀ i j, v i * v j = v j * v i) ∧ ∀ i, ∀ h ∈ H N, h * v i = v i * h}
      (schurSum m) := by
  constructor
  · obtain ⟨hl, hc, hh, hn⟩ := max_properties Ψ
    have hs : (maxSet Ψ).Finite := by rw [max_range]; exact Set.finite_range _
    obtain ⟨v, hv, hm⟩ := enumerate hs hl hn
    exact ⟨v, hv, fun i j => hc _ (hm i) _ (hm j), fun i => hh _ (hm i)⟩
  · rintro c ⟨v, hl, hc, hh⟩
    exact unrestricted_upper Ψ v hl hc hh

lemma greatest_hermitian [NeZero N] (φ : CS N ≃ₐ[ℂ] MatProd d) (b : Bases φ)
    (hb : IsOrtho φ b) (Ψ : Cent N ≃ₐ[ℂ] MatProd (mult φ)) (hΨ : IsAction φ b Ψ) :
    IsGreatest {c : ℕ | ∃ v : Fin c → CS N, LinearIndependent ℂ v ∧
      (∀ i, adj (v i) = v i) ∧ (∀ i j, v i * v j = v j * v i) ∧
      ∀ i, ∀ h ∈ H N, h * v i = v i * h} (∑ p, mult φ p) := by
  constructor
  · obtain ⟨hl, hc, hh, hn⟩ := diag_properties Ψ
    have hs : (diagSet Ψ).Finite := by rw [diag_range]; exact Set.finite_range _
    obtain ⟨v, hv, hm⟩ := enumerate hs hl hn
    exact ⟨v, hv, fun i => diagonal_adj φ b hb Ψ hΨ _ (hm i),
      fun i j => hc _ (hm i) _ (hm j), fun i => hh _ (hm i)⟩
  · rintro c ⟨v, hl, ha, hc, _⟩
    rw [sum_mult φ]
    exact hermitian_upper φ v hl ha hc

end

theorem main_proof : ∀ N : ℕ, 1 ≤ N →
    (∃ (r : ℕ) (d : Fin r → ℕ), Nonempty (CS N ≃ₐ[ℂ] MatProd d)) ∧
    ∀ (r : ℕ) (d : Fin r → ℕ) (φ : CS N ≃ₐ[ℂ] MatProd d),
      (∀ p : Fin r × Fin N, (mult φ p : ℂ) = (1 / N : ℂ) * ∑ j ∈ Finset.range N,
        (root N (j * p.2))⁻¹ * (φ (MonoidAlgebra.single (finRotate N ^ j) 1) p.1).trace) ∧
      Nonempty (Cent N ≃ₐ[ℂ] MatProd (mult φ)) ∧
      IsGreatest {c : ℕ | ∃ v : Fin c → CS N, LinearIndependent ℂ v ∧
        (∀ i j, v i * v j = v j * v i) ∧ ∀ i, ∀ h ∈ H N, h * v i = v i * h}
        (schurSum (mult φ)) ∧
      (∀ b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p),
        ∃ Ψ : Cent N ≃ₐ[ℂ] MatProd (mult φ), IsAction φ b Ψ ∧
          LinearIndepOn ℂ id (maxSet Ψ) ∧
          (∀ x ∈ maxSet Ψ, ∀ y ∈ maxSet Ψ, x * y = y * x) ∧
          (∀ x ∈ maxSet Ψ, ∀ h ∈ H N, h * x = x * h) ∧
          (maxSet Ψ).ncard = schurSum (mult φ)) ∧
      (IsGreatest {c : ℕ | ∃ v : Fin c → CS N, LinearIndependent ℂ v ∧ (∀ i, adj (v i) = v i) ∧
        (∀ i j, v i * v j = v j * v i) ∧ ∀ i, ∀ h ∈ H N, h * v i = v i * h}
        (∑ p, mult φ p) ∧ ∑ p, mult φ p = ∑ i, d i) ∧
      (∃ b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p), IsOrtho φ b) ∧
      ∀ b : ∀ p : Fin r × Fin N, Module.Basis (Fin (mult φ p)) ℂ (eig φ p), IsOrtho φ b →
        ∀ Ψ : Cent N ≃ₐ[ℂ] MatProd (mult φ), IsAction φ b Ψ →
          LinearIndepOn ℂ id (diagSet Ψ) ∧
          (∀ x ∈ diagSet Ψ, adj x = x) ∧
          (∀ x ∈ diagSet Ψ, ∀ y ∈ diagSet Ψ, x * y = y * x) ∧
          (∀ x ∈ diagSet Ψ, ∀ h ∈ H N, h * x = x * h) ∧
          (diagSet Ψ).ncard = ∑ p, mult φ p := by
  intro N hN
  haveI : NeZero N := ⟨by omega⟩
  refine ⟨wedderburn N, ?_⟩
  intro r d φ
  obtain ⟨b, hb⟩ := ortho_exists φ
  obtain ⟨Ψ, hΨ⟩ := action_exists φ b
  refine ⟨multiplicity φ, ⟨Ψ⟩, greatest_general Ψ, ?_,
    ⟨greatest_hermitian φ b hb Ψ hΨ, sum_mult φ⟩, ⟨b, hb⟩, ?_⟩
  · intro c
    obtain ⟨Φ, hΦ⟩ := action_exists φ c
    exact ⟨Φ, hΦ, max_properties Φ⟩
  · intro c hc Φ hΦ
    obtain ⟨hl, hcomm, hh, hn⟩ := diag_properties Φ
    exact ⟨hl, diagonal_adj φ c hc Φ hΦ, hcomm, hh, hn⟩

end OMA.S_mo_348612_c2

theorem OMA.solution : type_of% @OMA.S_mo_348612_c2.main := OMA.S_mo_348612_c2.main_proof
