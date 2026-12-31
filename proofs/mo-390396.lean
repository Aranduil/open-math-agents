import OMAStatements.S_mo_390396
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace OMA.S_mo_390396.Proof

private abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

private lemma conj_ker (G : Type*) [Group G] :
    (MulAut.conj (G := G)).ker = Subgroup.center G := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff, MulEquiv.ext_iff]
  exact forall_congr' fun _ => mul_inv_eq_iff_eq_mul.trans eq_comm

private noncomputable def equivOfKer {A B C : Type*} [Group A] [Group B] [Group C] {f : A →* B}
    {g : A →* C} (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) :
    B ≃* C :=
  (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientKerEquivOfSurjective g hg))

private noncomputable def quotientCenter (G : Type*) [Group G] :
    G ⧸ Subgroup.center G ≃* InnGroup G :=
  (QuotientGroup.quotientMulEquivOfEq (conj_ker G).symm).trans
    (QuotientGroup.quotientKerEquivRange MulAut.conj)

private def scalar (N : ℕ) : Circle →* UGroup N where
  toFun z := ⟨(z : ℂ) • 1, Unitary.smul_mem_of_mem
    (Unitary.mem_iff.mpr (by simp [Complex.conj_mul', Complex.mul_conj', Circle.norm_coe]))
    (one_mem _)⟩
  map_one' := Subtype.ext (one_smul ℂ _)
  map_mul' z w := Subtype.ext (by simp [smul_smul, mul_comm])

private lemma scalar_inj (N : ℕ) [NeZero N] : Function.Injective (scalar N) := fun z w h =>
  Circle.ext (by simpa [scalar] using congrArg (fun U : UGroup N => U.1 0 0) h)

private lemma center_of (N : ℕ) (U : UGroup N) {z : ℂ} (h : U.1 = z • 1) :
    U ∈ Subgroup.center (UGroup N) :=
  Subgroup.mem_center_iff.mpr fun V => Subtype.ext (by simp [h])

private lemma exists_scalar (N : ℕ) [NeZero N] (U : UGroup N) {z : ℂ}
    (h : (U : Mat N) = z • 1) : ∃ w : Circle, scalar N w = U := by
  have hu := congrArg norm (congrFun₂ (Matrix.mem_unitaryGroup_iff.mp U.2) 0 0)
  simp [h] at hu
  exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr ((mul_self_eq_one_iff.mp hu).resolve_right
    (by linarith [norm_nonneg z]))⟩,
    Subtype.ext h.symm⟩

private noncomputable def projUnitary (N : ℕ) (P : Mat N) (h1 : star P = P) (h2 : P * P = P) :
    UGroup N :=
  ⟨1 + (Complex.I - 1) • P, by
    rw [Matrix.mem_unitaryGroup_iff]
    simp [h1, h2, add_mul, mul_add, smul_smul]
    match_scalars <;> ring_nf; simp⟩

private lemma scalar_of_center (N k : ℕ) [NeZero N] (U : UGroup N)
    (h : (QuotientGroup.mk U : UModZk N k) ∈ Subgroup.center (UModZk N k)) :
    ∃ w : Circle, scalar N w = U := by
  have hc : ∀ P : Mat N, star P = P → P * P = P → P.trace = 1 → (U : Mat N) * P = P * U := by
    intro P h1 h2 h3
    let V := projUnitary N P h1 h2
    have hV : V.1.trace ≠ 0 := fun e => by
      simpa [V, projUnitary, h3] using congrArg Complex.im e
    have e : (QuotientGroup.mk (U * V * U⁻¹) : UModZk N k) = QuotientGroup.mk V := by
      simp [← Subgroup.mem_center_iff.mp h (QuotientGroup.mk V)]
    obtain ⟨z, _, hz⟩ := QuotientGroup.eq_iff_div_mem.mp e
    have hm : (U * V * U⁻¹).1 = z • V.1 := by
      have := congrArg (· * V.1) hz
      change (U * V * U⁻¹ / V * V).1 = z • 1 * V.1 at this
      simpa using this
    have ht : (U * V * U⁻¹).1.trace = V.1.trace := Matrix.trace_units_conj (Unitary.toUnits U) V.1
    rw [hm, Matrix.trace_smul, smul_eq_mul] at ht
    obtain rfl : z = 1 := mul_right_cancel₀ hV (ht.trans (one_mul _).symm)
    have e' : U * V * U⁻¹ = V := Subtype.ext (by rw [hm, one_smul])
    have := congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp e')
    change (U : Mat N) * (1 + (Complex.I - 1) • P) = (1 + (Complex.I - 1) • P) * U at this
    simpa [mul_add, add_mul, sub_eq_zero, Complex.ext_iff] using this
  have hd : Matrix.diagonal (Matrix.diag U.1) = U.1 := by
    ext r s
    obtain rfl | hrs := eq_or_ne r s
    · simp
    have e := congrFun₂ (hc (Matrix.single r r 1) (by simp [Matrix.star_eq_conjTranspose])
      (by simp) (by simp)) r s
    rw [Matrix.diagonal_apply_ne _ hrs]
    simpa [hrs, hrs.symm] using e
  refine exists_scalar N U (z := U.1 0 0) ?_
  rw [Matrix.smul_one_eq_diagonal, ← hd]
  congr 1
  funext i
  have e := congrFun₂ (hc (Matrix.of fun _ _ => (N : ℂ)⁻¹) (by ext; simp)
    (by ext; simp [Matrix.mul_apply, NeZero.ne N]) (by simp [Matrix.trace, NeZero.ne N])) i 0
  rw [← hd] at e
  simpa [NeZero.ne N, mul_comm] using e

private noncomputable def circleU1 : Circle ≃* UGroup 1 :=
  MulEquiv.ofBijective (scalar 1) ⟨scalar_inj 1, fun U =>
    exists_scalar 1 U (z := U.1 0 0) (by ext i j; fin_cases i, j; simp)⟩

private lemma mk_center (N k : ℕ) [NeZero N] (U : UGroup N) :
    (QuotientGroup.mk U : UModZk N k) ∈ Subgroup.center (UModZk N k) ↔
      U ∈ Subgroup.center (UGroup N) := by
  refine ⟨fun h => ?_, fun h => Subgroup.mem_center_iff.mpr fun V => ?_⟩
  · obtain ⟨z, rfl⟩ := scalar_of_center N k U h
    exact center_of N _ rfl
  · obtain ⟨W, rfl⟩ := QuotientGroup.mk'_surjective (zkSubgroup N k) V
    exact congrArg (QuotientGroup.mk' _) (Subgroup.mem_center_iff.mp h W)

private noncomputable def circleCenter (N : ℕ) [NeZero N] :
    Circle ≃* Subgroup.center (UGroup N) :=
  MulEquiv.ofBijective ((scalar N).codRestrict _ fun _ => center_of N _ rfl)
    ⟨fun _ _ h => scalar_inj N (congrArg Subtype.val h), fun ⟨U, hU⟩ => by
      obtain ⟨z, rfl⟩ := scalar_of_center N 1 U ((mk_center N 1 U).mpr hU)
      exact ⟨z, rfl⟩⟩

private lemma scalar_mem_zk (N k : ℕ) [NeZero N] (z : Circle) :
    scalar N z ∈ zkSubgroup N k ↔ z ^ k = 1 := by
  refine ⟨fun ⟨w, hw, he⟩ => Circle.ext ?_,
    fun h => ⟨z, by simpa using congrArg Subtype.val h, rfl⟩⟩
  have e : (z : ℂ) = w := by simpa [scalar] using congrFun₂ he 0 0
  simpa [e] using hw

private lemma circle_pow_surj (k : ℕ) (hk : k ≠ 0) :
    Function.Surjective (powMonoidHom (α := Circle) k) := fun b =>
  ⟨Circle.exp (Complex.arg b / k), by
    rw [powMonoidHom_apply, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]
    exact Circle.ext (by
      simpa only [Circle.coe_exp, Circle.norm_coe, Complex.ofReal_one, one_mul] using
        Complex.norm_mul_exp_arg_mul_I b)⟩

private noncomputable def quotCenterEquivCircle (N k : ℕ) [NeZero N] (hk : k ≠ 0) :
    Subgroup.center (UModZk N k) ≃* Circle :=
  equivOfKer
    (f := ((QuotientGroup.mk' (zkSubgroup N k)).comp (scalar N)).codRestrict (Subgroup.center _)
      fun _ => (mk_center N k _).mpr (center_of N _ rfl))
    (g := powMonoidHom k)
    (fun ⟨q, hq⟩ => by
      obtain ⟨U, rfl⟩ := QuotientGroup.mk'_surjective (zkSubgroup N k) q
      obtain ⟨z, rfl⟩ := scalar_of_center N k U hq
      exact ⟨z, rfl⟩)
    (circle_pow_surj k hk) (by
      ext z
      exact Subtype.ext_iff.trans ((QuotientGroup.eq_one_iff _).trans (scalar_mem_zk N k z)))

private noncomputable def quotInnEquiv (N k : ℕ) [NeZero N] :
    InnGroup (UModZk N k) ≃* InnGroup (UGroup N) :=
  equivOfKer
    (f := MulAut.conj.rangeRestrict.comp (QuotientGroup.mk' (zkSubgroup N k)))
    (g := MulAut.conj.rangeRestrict)
    (MulAut.conj.rangeRestrict_surjective.comp (QuotientGroup.mk'_surjective _))
    MulAut.conj.rangeRestrict_surjective (by
      ext U
      have h := fun (G : Type) [Group G] =>
        SetLike.ext_iff.mp ((MonoidHom.ker_rangeRestrict MulAut.conj).trans (conj_ker G))
      exact (h _ _).trans ((mk_center N k U).trans (h _ U).symm))

private lemma zk_card (N k : ℕ) [NeZero N] [NeZero k] :
    Nat.card (zkSubgroup N k) = k := by
  let f : rootsOfUnity k ℂ → zkSubgroup N k := fun w =>
    ⟨scalar N ⟨(w.1 : ℂ), mem_sphere_zero_iff_norm.mpr (Complex.norm_eq_one_of_pow_eq_one
      ((mem_rootsOfUnity' k w.1).mp w.2) (NeZero.ne k))⟩,
      w.1, (mem_rootsOfUnity' k w.1).mp w.2, rfl⟩
  refine (Nat.card_congr (Equiv.ofBijective f
    ⟨fun w v h => ?_, fun ⟨U, z, hz, hU⟩ => ?_⟩)).symm.trans (Complex.card_rootsOfUnity k)
  · exact Subtype.ext (Units.ext (congrArg (fun z : Circle => (z : ℂ))
      (scalar_inj N (congrArg Subtype.val h))))
  · exact ⟨rootsOfUnity.mkOfPowEq z hz, Subtype.ext (Subtype.ext hU.symm)⟩

private lemma zk_det (N k : ℕ) (h : k ∣ N) (U : UGroup N) (hU : U ∈ zkSubgroup N k) :
    (U : Mat N).det = 1 := by
  obtain ⟨z, hz, hU⟩ := hU
  obtain ⟨m, hm⟩ := h
  rw [hU, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hm, pow_mul, hz, one_pow]

private lemma conj_scalar (N : ℕ) (z : Circle) : uConj N (scalar N z) = scalar N z⁻¹ :=
  Subtype.ext (by
    ext i j
    by_cases h : i = j <;> simp [uConj, scalar, h, Circle.coe_inv_eq_conj, -Circle.coe_inv])

private def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma circleI_inv : circleI⁻¹ ≠ circleI := fun h => by
  have e : (circleI : ℂ) = Complex.I := rfl
  have := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num [e, Complex.ext_iff] at this

private lemma outer_props {G : Type*} [Group G] (f : MulAut G)
    (hf : Function.Involutive f) (z : G) (hz : z ∈ Subgroup.center G) (hm : f z ≠ z) :
    f ≠ 1 ∧ f ^ 2 = 1 ∧ f ∉ InnGroup G ∧
      (QuotientGroup.mk f : OutGroup G) ≠ 1 ∧ (QuotientGroup.mk f : OutGroup G) ^ 2 = 1 := by
  have hout : f ∉ InnGroup G := by
    rintro ⟨g, rfl⟩
    exact hm (mul_inv_eq_of_eq_mul (Subgroup.mem_center_iff.mp hz g))
  have hsq : f ^ 2 = 1 := MulEquiv.ext hf
  exact ⟨fun h => hm (h ▸ rfl), hsq, hout, mt (QuotientGroup.eq_one_iff f).mp hout,
    congrArg QuotientGroup.mk hsq⟩

private lemma inn_one : InnGroup (UGroup 1) = ⊥ :=
  MonoidHom.range_eq_bot_iff.mpr <| MonoidHom.ext fun U => by
    obtain ⟨z, rfl⟩ := circleU1.surjective U
    exact (SetLike.ext_iff.mp (conj_ker _) _).mpr (center_of 1 _ rfl)

end OMA.S_mo_390396.Proof

open OMA.S_mo_390396 OMA.S_mo_390396.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_390396.main := by
  refine ⟨?_, ?_, inn_one, ?_, ?_⟩
  · intro G _
    exact ⟨Subtype.coe_injective, fun _ => SetLike.ext_iff.mp (conj_ker G) _, ⟨quotientCenter G⟩,
      QuotientGroup.mk'_surjective (InnGroup G), QuotientGroup.ker_mk' (InnGroup G),
      (QuotientGroup.ker_mk' (InnGroup G)).symm⟩
  · intro N hN
    have : NeZero N := ⟨by omega⟩
    exact ⟨⟨(circleCenter N).symm.trans circleU1⟩, ⟨(quotientCenter (UGroup N)).symm⟩⟩
  · intro N hN
    have : NeZero N := ⟨by omega⟩
    refine outer_props (uConj N) (uConj N).left_inv (scalar N circleI) (center_of N _ rfl) ?_
    rw [conj_scalar]
    exact fun h => circleI_inv (scalar_inj N h)
  · intro N k hN hk
    have : NeZero N := ⟨by omega⟩
    have : NeZero k := ⟨by omega⟩
    obtain ⟨z, hz : z ^ k = circleI⟩ := circle_pow_surj k (NeZero.ne k) circleI
    refine ⟨fun U ⟨_, _, h⟩ => center_of N U h, zk_card N k, zk_det N k,
      ⟨(quotCenterEquivCircle N k (NeZero.ne k)).trans circleU1⟩, ⟨quotInnEquiv N k⟩,
      outer_props (uModZkConj N k) (uModZkConj N k).left_inv (QuotientGroup.mk (scalar N z))
        ((mk_center N k _).mpr (center_of N _ rfl)) fun e => ?_⟩
    change (QuotientGroup.mk (uConj N (scalar N z)) : UModZk N k) =
      QuotientGroup.mk (scalar N z) at e
    rw [conj_scalar, QuotientGroup.eq_iff_div_mem, ← map_div, scalar_mem_zk, div_pow, inv_pow, hz,
      div_eq_one] at e
    exact circleI_inv e
