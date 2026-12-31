import OMAReductions.R_mo_328089_R1

namespace OMA.P_mo_328089_R1_H1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open OMA.S_mo_328089 (Space projection chartZero HasRegularSection)

section AlgebraPart

private lemma isTorsionFree_int_of_domain_charZero (B : Type) [CommRing B] [IsDomain B]
    [CharZero B] : Module.IsTorsionFree ℤ B := by
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun z b h => ?_
  rw [zsmul_eq_mul, mul_eq_zero] at h
  exact h.imp Int.cast_eq_zero.mp id

private lemma exists_good_prime (B : Type) [CommRing B] [IsDomain B] [CharZero B]
    [Module.Finite ℤ B] :
    ∃ ℓ : ℕ, ℓ.Prime ∧
      Nontrivial (B ⧸ Ideal.span {(ℓ : B)}) ∧
      Finite (B ⧸ Ideal.span {(ℓ : B)}) ∧
      IsReduced (B ⧸ Ideal.span {(ℓ : B)}) := by
  classical
  have htf : Module.IsTorsionFree ℤ B := isTorsionFree_int_of_domain_charZero B
  have hfree : Module.Free ℤ B := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex ℤ B
  let b : Module.Basis ι ℤ B := Module.Free.chooseBasis ℤ B
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : Subsingleton B := b.equivFun.subsingleton
    exact false_of_nontrivial_of_subsingleton B
  let L := FractionRing B
  have hBtoL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have hli : LinearIndependent ℚ (fun i : ι => algebraMap B L (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let D : ℕ := ∏ i : ι, (g i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ => (g i).den_pos
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    let z : ι → ℤ := fun i => (g i).num * (∏ j ∈ Finset.univ.erase i, ((g j).den : ℤ))
    have hz (i : ι) : (z i : ℚ) = (D : ℚ) * g i := by
      have hprod : (D : ℚ) = ((g i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((g j).den : ℚ) := by
        dsimp [D]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (g j).den) (Finset.mem_univ i)]
        push_cast
        rfl
      dsimp [z]
      push_cast
      rw [hprod, mul_right_comm, mul_comm ((g i).den : ℚ), Rat.mul_den_eq_num]
    have hsumL : algebraMap B L (∑ i : ι, z i • b i) = 0 := by
      rw [map_sum]
      have heq : ∀ i : ι, algebraMap B L (z i • b i) = (D : ℚ) • (g i • algebraMap B L (b i)) := by
        intro i
        rw [smul_smul, ← hz i, zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def, map_intCast]
      simp_rw [heq, ← Finset.smul_sum, hg, smul_zero]
    have hsumB : ∑ i : ι, z i • b i = 0 := hBtoL (by rwa [map_zero])
    have hz0 : ∀ i, z i = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent z hsumB
    intro i
    have hq : (D : ℚ) * g i = 0 := by rw [← hz i, hz0 i, Int.cast_zero]
    exact (mul_eq_zero.mp hq).resolve_left hDne
  have hsp : Submodule.span ℚ (Set.range fun i : ι => algebraMap B L (b i)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hBmem (y : B) :
        algebraMap B L y ∈ Submodule.span ℚ (Set.range fun i : ι => algebraMap B L (b i)) := by
      have hy := b.sum_repr y
      rw [← hy, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [zsmul_eq_mul, map_mul, map_intCast]
      have : ((b.repr y i : ℤ) : L) = ((b.repr y i : ℤ) : ℚ) • (1 : L) := by
        rw [Algebra.smul_def, mul_one, map_intCast]
      rw [this, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨a, c, hc_mem, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc_mem
    have hint : IsIntegral ℤ c := IsIntegral.of_finite ℤ c
    obtain ⟨P, hPmon, hPeval⟩ := hint
    have hPne : P ≠ 0 := hPmon.ne_zero
    have hsplit : ∀ F : Polynomial ℤ, F ≠ 0 →
        ∃ (k : ℕ) (Q : Polynomial ℤ), Q.coeff 0 ≠ 0 ∧ F = Polynomial.X ^ k * Q := by
      intro F hFne
      induction hdeg : F.natDegree using Nat.strong_induction_on generalizing F with
      | _ d ih =>
        by_cases h0 : F.coeff 0 = 0
        · obtain ⟨R, hFR⟩ := Polynomial.X_dvd_iff.mpr h0
          have hRne : R ≠ 0 := by intro hR; rw [hR, mul_zero] at hFR; exact hFne hFR
          have hRdeg : R.natDegree < d := by
            rw [← hdeg, hFR, Polynomial.natDegree_X_mul hRne]
            omega
          obtain ⟨k, Q, hQ0, hRQ⟩ := ih R.natDegree hRdeg R hRne rfl
          refine ⟨k + 1, Q, hQ0, ?_⟩
          rw [hFR, hRQ, pow_succ', mul_assoc]
        · exact ⟨0, F, h0, by simp⟩
    obtain ⟨k, Q, hQ0, hPQ⟩ := hsplit P hPne
    have hPeval' : Polynomial.aeval c P = 0 := hPeval
    have hQeval : Polynomial.aeval c Q = 0 := by
      have h1 : c ^ k * Polynomial.aeval c Q = 0 := by
        simpa [hPQ, map_mul, map_pow] using hPeval'
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero k hc0)
    let Q₁ : Polynomial ℤ := Q.divX
    have hQsplit : Q = Polynomial.C (Q.coeff 0) + Polynomial.X * Q₁ := by
      simpa [Q₁, add_comm] using (Polynomial.X_mul_divX_add Q).symm
    have hce : c * Polynomial.aeval c Q₁ = -(Q.coeff 0 : B) := by
      have h2 := congrArg (Polynomial.aeval c) hQsplit
      rw [hQeval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h2
      have h3 : ((Q.coeff 0 : ℤ) : B) + c * Polynomial.aeval c Q₁ = 0 := by
        simpa using h2.symm
      exact eq_neg_of_add_eq_zero_right h3
    have hinv : (algebraMap B L c)⁻¹ =
        (-(Q.coeff 0 : ℚ))⁻¹ • algebraMap B L (Polynomial.aeval c Q₁) := by
      have hLne : algebraMap B L c ≠ 0 := (map_ne_zero_iff _ hBtoL).mpr hc0
      apply mul_left_cancel₀ hLne
      rw [mul_inv_cancel₀ hLne, mul_smul_comm, ← map_mul, hce, map_neg, map_intCast,
        Algebra.smul_def, map_inv₀, map_neg, map_intCast, inv_mul_cancel₀]
      exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr hQ0)
    rw [div_eq_mul_inv, hinv, mul_smul_comm, ← map_mul]
    exact Submodule.smul_mem _ _ (hBmem _)
  let bL : Module.Basis ι ℚ L := Module.Basis.mk hli (by rw [hsp])
  have hbL_apply (i : ι) : bL i = algebraMap B L (b i) := Module.Basis.mk_apply hli _ i
  have : FiniteDimensional ℚ L := Module.Finite.of_basis bL
  let M : Matrix ι ι ℤ := Matrix.of fun i j => LinearMap.trace ℤ B (Algebra.lmul ℤ B (b i * b j))
  have htrace_eq (y : B) :
      ((LinearMap.trace ℤ B (Algebra.lmul ℤ B y) : ℤ) : ℚ) =
        Algebra.trace ℚ L (algebraMap B L y) := by
    rw [LinearMap.trace_eq_matrix_trace ℤ b, Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℚ bL]
    simp only [Matrix.trace, Matrix.diag]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (LinearMap.toMatrix b b (Algebra.lmul ℤ B y)) i i = b.repr (y * b i) i := by
      simp [LinearMap.toMatrix_apply]
    have h2 : (LinearMap.toMatrix bL bL (Algebra.lmul ℚ L (algebraMap B L y))) i i =
        bL.repr (algebraMap B L y * bL i) i := by
      simp [LinearMap.toMatrix_apply]
    rw [h1, h2, hbL_apply, ← map_mul]
    have hrepr : ∀ u : B, ∀ j : ι, (b.repr u j : ℚ) = bL.repr (algebraMap B L u) j := by
      intro u j
      have hu := b.sum_repr u
      have huL : algebraMap B L u = ∑ k : ι, (b.repr u k : ℚ) • bL k := by
        conv_lhs => rw [← hu, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [zsmul_eq_mul, map_mul, map_intCast, hbL_apply, Algebra.smul_def, map_intCast]
      rw [huL, map_sum]
      simp [bL.repr_self, Finsupp.single_apply]
    exact hrepr (y * b i) i
  have hMdet_ne : M.det ≠ 0 := by
    intro hdet0
    have hMQdet : (M.map (Int.castRingHom ℚ)).det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix M).det = 0
      rw [← RingHom.map_det, hdet0, map_zero]
    obtain ⟨v, hv0, hvM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMQdet
    let u : L := ∑ j : ι, v j • bL j
    have hu0 : u ≠ 0 := by
      intro hu
      apply hv0
      ext j
      have hru : bL.repr u = 0 := bL.repr.map_eq_zero_iff.mpr hu
      have hj := congrFun (congrArg DFunLike.coe hru) j
      simp [u, bL.repr_self, Finsupp.single_apply] at hj
      exact hj
    have htr0 : ∀ i : ι, Algebra.traceForm ℚ L (bL i) u = 0 := by
      intro i
      change Algebra.trace ℚ L (bL i * u) = 0
      dsimp [u]
      rw [Finset.mul_sum, map_sum]
      have hterm : ∀ j : ι, Algebra.trace ℚ L (bL i * (v j • bL j)) =
          (M.map (Int.castRingHom ℚ)) i j * v j := by
        intro j
        rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
        congr 1
        simp only [hbL_apply, ← map_mul, Matrix.map_apply,
          Int.coe_castRingHom, M, Matrix.of_apply]
        exact (htrace_eq (b i * b j)).symm
      simp_rw [hterm]
      exact congrFun hvM i
    have hrad : ∀ w : L, Algebra.traceForm ℚ L w u = 0 := by
      intro w
      rw [← bL.sum_repr w]
      change Algebra.trace ℚ L ((∑ i : ι, bL.repr w i • bL i) * u) = 0
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_mul_assoc, map_smul]
      have hi : Algebra.trace ℚ L (bL i * u) = 0 := htr0 i
      rw [hi, smul_zero]
    have hnd := traceForm_nondegenerate ℚ L
    exact hu0 (hnd.2 u hrad)
  obtain ⟨ℓ, hℓge, hℓp⟩ := Nat.exists_infinite_primes (M.det.natAbs + 1)
  have hℓndvd : ¬ ((ℓ : ℤ) ∣ M.det) := by
    intro hd
    have h1 : ℓ ∣ M.det.natAbs := Int.natCast_dvd.mp hd
    have h2 : M.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hMdet_ne
    have h3 : ℓ ≤ M.det.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1
    omega
  have : Fact ℓ.Prime := ⟨hℓp⟩
  let I : Ideal B := Ideal.span {(ℓ : B)}
  let R := B ⧸ I
  have hI_mem (x : B) : x ∈ I ↔ ∀ i : ι, (ℓ : ℤ) ∣ b.repr x i := by
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩ i
      have hmul : (ℓ : B) * y = (ℓ : ℤ) • y := by rw [zsmul_eq_mul, Int.cast_natCast]
      rw [hmul, map_zsmul]
      exact ⟨b.repr y i, rfl⟩
    · intro h
      choose q hq using h
      let y : B := ∑ i : ι, q i • b i
      refine ⟨y, ?_⟩
      apply b.repr.injective
      ext i
      have hmul : (ℓ : B) * y = (ℓ : ℤ) • y := by rw [zsmul_eq_mul, Int.cast_natCast]
      rw [hmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
      have hyi : b.repr y i = q i := by
        dsimp [y]
        rw [map_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_zsmul, Finsupp.smul_apply,
          b.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hyi, hq i]
  have hℓzeroR : (Int.castRingHom R) (ℓ : ℤ) = 0 := by
    change ((ℓ : ℤ) : R) = 0
    rw [Int.cast_natCast]
    change Ideal.Quotient.mk I (ℓ : B) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let zmodAdd : ZMod ℓ →+ R := ZMod.lift ℓ ⟨Int.castRingHom R, hℓzeroR⟩
  have hzmodAdd_int (z : ℤ) : zmodAdd (z : ZMod ℓ) = (z : R) := ZMod.lift_coe ℓ _ z
  let zmodToR : ZMod ℓ →+* R :=
    { toFun := zmodAdd
      map_zero' := zmodAdd.map_zero
      map_add' := zmodAdd.map_add
      map_one' := by
        have h1 : (1 : ZMod ℓ) = ((1 : ℤ) : ZMod ℓ) := by simp
        rw [h1, hzmodAdd_int, Int.cast_one]
      map_mul' := fun a b => by
        have ha : a = ((a.val : ℤ) : ZMod ℓ) := by simp
        have hb : b = ((b.val : ℤ) : ZMod ℓ) := by simp
        rw [ha, hb, ← Int.cast_mul, hzmodAdd_int, hzmodAdd_int, hzmodAdd_int, Int.cast_mul] }
  let : Algebra (ZMod ℓ) R := zmodToR.toAlgebra
  have hsmul_int (z : ℤ) (r : R) : (z : ZMod ℓ) • r = z • r := by
    rw [Algebra.smul_def, zsmul_eq_mul]
    congr 1
    change zmodAdd (z : ZMod ℓ) = (z : R)
    exact hzmodAdd_int z
  let toFunR : R → (ι → ZMod ℓ) := fun r =>
    Quotient.liftOn' r (fun x i => (b.repr x i : ZMod ℓ)) fun x y hxy => by
      ext i
      have hmk : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := Quotient.sound' hxy
      have hdiff : x - y ∈ I := Ideal.Quotient.eq.mp hmk
      have hdvd : (ℓ : ℤ) ∣ b.repr (x - y) i := (hI_mem _).mp hdiff i
      rw [map_sub, Finsupp.sub_apply] at hdvd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      push_cast at hz
      exact sub_eq_zero.mp hz
  let invFunR : (ι → ZMod ℓ) → R := fun f => ∑ i : ι, f i • Ideal.Quotient.mk I (b i)
  have hleft : Function.LeftInverse invFunR toFunR := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    dsimp [invFunR, toFunR]
    have hx := b.sum_repr x
    conv_rhs => rw [← hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((b.repr x i : ℤ) : ZMod ℓ) • Ideal.Quotient.mk I (b i) =
      Ideal.Quotient.mk I (b.repr x i • b i)
    rw [hsmul_int, map_zsmul]
  have hright : Function.RightInverse invFunR toFunR := by
    intro f
    ext i
    have hmk : invFunR f = Ideal.Quotient.mk I (∑ j : ι, ((f j).val : ℤ) • b j) := by
      dsimp [invFunR]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hf : (((f j).val : ℤ) : ZMod ℓ) = f j := by simp
      conv_lhs => rw [← hf]
      rw [hsmul_int, ← map_zsmul]
    rw [hmk]
    change (b.repr (∑ j : ι, ((f j).val : ℤ) • b j) i : ZMod ℓ) = f i
    rw [map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_zsmul, Finsupp.smul_apply,
      b.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val]
  let eR : R ≃ₗ[ZMod ℓ] (ι → ZMod ℓ) :=
    { toFun := toFunR
      invFun := invFunR
      left_inv := hleft
      right_inv := hright
      map_add' := fun r₁ r₂ => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r₁
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r₂
        ext i
        change (b.repr (x + y) i : ZMod ℓ) = (b.repr x i : ZMod ℓ) + (b.repr y i : ZMod ℓ)
        simp
      map_smul' := fun c r => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
        ext i
        have hc : ((c.val : ℤ) : ZMod ℓ) = c := by simp
        rw [← hc, hsmul_int, ← map_zsmul]
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hc]
        change (b.repr ((c.val : ℤ) • x) i : ZMod ℓ) = c * (b.repr x i : ZMod ℓ)
        rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val] }
  let bR : Module.Basis ι (ZMod ℓ) R := Module.Basis.ofEquivFun eR
  have hbR_apply (i : ι) : bR i = Ideal.Quotient.mk I (b i) := by
    apply eR.injective
    ext j
    change eR (bR i) j = (b.repr (b i) j : ZMod ℓ)
    have h1 : eR (bR i) j = if i = j then (1 : ZMod ℓ) else 0 := by
      rw [show eR (bR i) = bR.repr (bR i) from rfl, bR.repr_self, Finsupp.single_apply]
    rw [h1]
    simp [b.repr_self, Finsupp.single_apply]
  have hRnt : Nontrivial R := by
    obtain ⟨i₀⟩ := hne
    have : Nontrivial (ι → ZMod ℓ) := Function.nontrivial
    exact eR.symm.injective.nontrivial
  have hRfin : Finite R := Finite.of_equiv (ι → ZMod ℓ) eR.symm.toEquiv
  have htrace_mod (y : B) :
      Algebra.trace (ZMod ℓ) R (Ideal.Quotient.mk I y) =
        ((LinearMap.trace ℤ B (Algebra.lmul ℤ B y) : ℤ) : ZMod ℓ) := by
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace (ZMod ℓ) bR,
      LinearMap.trace_eq_matrix_trace ℤ b]
    simp only [Matrix.trace, Matrix.diag]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.toMatrix_apply]
    change bR.repr ((Ideal.Quotient.mk I y) * bR i) i = (b.repr (y * b i) i : ZMod ℓ)
    rw [hbR_apply, ← map_mul]
    rfl
  have hMmod_det : (M.map (Int.castRingHom (ZMod ℓ))).det ≠ 0 := by
    change ((Int.castRingHom (ZMod ℓ)).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    change (M.det : ZMod ℓ) ≠ 0
    intro h0
    exact hℓndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have hRred : IsReduced R := by
    refine ⟨fun r hr => ?_⟩
    have htr0 : ∀ j : ι, Algebra.trace (ZMod ℓ) R (r * bR j) = 0 := by
      intro j
      have hnil : IsNilpotent (r * bR j) := by
        obtain ⟨k, hk⟩ := hr
        exact ⟨k, by rw [mul_pow, hk, zero_mul]⟩
      have htrnil : IsNilpotent (Algebra.trace (ZMod ℓ) R (r * bR j)) :=
        Algebra.isNilpotent_trace_of_isNilpotent hnil
      exact IsReduced.eq_zero _ htrnil
    let v : ι → ZMod ℓ := fun i => bR.repr r i
    have hvM : (M.map (Int.castRingHom (ZMod ℓ))).transpose.mulVec v = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Int.coe_castRingHom, M, Matrix.of_apply, Pi.zero_apply]
      have hrsum : r = ∑ i : ι, v i • bR i := (bR.sum_repr r).symm
      have h0 := htr0 j
      rw [hrsum, Finset.sum_mul, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (v i), hbR_apply, hbR_apply,
        ← map_mul (Ideal.Quotient.mk I), htrace_mod]
    have hdetT : (M.map (Int.castRingHom (ZMod ℓ))).transpose.det ≠ 0 := by
      rwa [Matrix.det_transpose]
    have hv0 : v = 0 := by
      have hunit : IsUnit (M.map (Int.castRingHom (ZMod ℓ))).transpose :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetT)
      obtain ⟨U, hU⟩ := hunit
      calc
        v = (U.inv * U.val).mulVec v := by rw [U.inv_val, Matrix.one_mulVec]
        _ = U.inv.mulVec (U.val.mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = U.inv.mulVec 0 := by rw [hU, hvM]
        _ = 0 := Matrix.mulVec_zero _
    rw [← bR.sum_repr r]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : bR.repr r i = 0 := congrFun hv0 i
    rw [this, zero_smul]
  exact ⟨ℓ, hℓp, hRnt, hRfin, hRred⟩

private lemma isRegularLocalRing_localization_of_finite_reduced
    (R : Type) [CommRing R] [Finite R] [IsReduced R] (p : Ideal R) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  classical
  let L := Localization.AtPrime p
  have hmax_all : ∀ q : Ideal R, q.IsPrime → q.IsMaximal := by
    intro q hq
    have : q.IsPrime := hq
    have : Finite (R ⧸ q) := Quotient.finite _
    have : IsDomain (R ⧸ q) := Ideal.Quotient.isDomain q
    have hfield : IsField (R ⧸ q) := Finite.isField_of_domain (R ⧸ q)
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient q).mpr hfield
  have hredL : IsReduced L := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    have hpow : IsLocalization.mk' L (a ^ n) (s ^ n) = (0 : L) := by
      simpa [IsLocalization.mk'_pow] using hn
    rw [IsLocalization.mk'_eq_zero_iff] at hpow
    obtain ⟨t, ht⟩ := hpow
    have hta0 : t.1 * a = 0 := by
      cases n with
      | zero =>
        simp only [pow_zero, mul_one] at ht
        rw [ht, zero_mul]
      | succ m =>
        have hta : (t.1 * a) ^ (m + 1) = 0 := by
          calc
            (t.1 * a) ^ (m + 1) = t.1 ^ m * (t.1 * a ^ (m + 1)) := by ring
            _ = t.1 ^ m * 0 := by rw [ht]
            _ = 0 := mul_zero _
        exact IsReduced.eq_zero _ ⟨m + 1, hta⟩
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨t, hta0⟩
  have hmax_eq_bot : IsLocalRing.maximalIdeal L = ⊥ := by
    rw [← nilradical_eq_bot_iff.mpr hredL]
    rw [nilradical_eq_sInf]
    apply le_antisymm
    · refine le_sInf fun q hq => ?_
      have : q.IsPrime := hq
      have hcomap_prime : (q.comap (algebraMap R L)).IsPrime := Ideal.IsPrime.comap _
      have hcomap_le : q.comap (algebraMap R L) ≤ p := by
        intro r hr
        by_contra hrp
        have hunit : IsUnit (algebraMap R L r) := IsLocalization.map_units L (⟨r, hrp⟩ : p.primeCompl)
        exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hr hunit)
      have hcomap_eq : q.comap (algebraMap R L) = p :=
        (hmax_all _ hcomap_prime).eq_of_le (Ideal.IsPrime.ne_top ‹_›) hcomap_le
      have hmapq : Ideal.map (algebraMap R L) (q.comap (algebraMap R L)) = q :=
        IsLocalization.map_under p.primeCompl L q
      have hmapm : Ideal.map (algebraMap R L) ((IsLocalRing.maximalIdeal L).comap (algebraMap R L)) =
          IsLocalRing.maximalIdeal L :=
        IsLocalization.map_under p.primeCompl L _
      have hmcomap : (IsLocalRing.maximalIdeal L).comap (algebraMap R L) = p := by
        have hm_le : (IsLocalRing.maximalIdeal L).comap (algebraMap R L) ≤ p := by
          intro r hr
          by_contra hrp
          exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top
            (Ideal.eq_top_of_isUnit_mem _ hr (IsLocalization.map_units L (⟨r, hrp⟩ : p.primeCompl)))
        exact (hmax_all _ (Ideal.IsPrime.comap _)).eq_of_le (Ideal.IsPrime.ne_top ‹_›) hm_le
      exact le_of_eq <| calc
        IsLocalRing.maximalIdeal L
            = Ideal.map (algebraMap R L) ((IsLocalRing.maximalIdeal L).comap (algebraMap R L)) :=
              hmapm.symm
        _ = Ideal.map (algebraMap R L) p := congrArg (Ideal.map (algebraMap R L)) hmcomap
        _ = Ideal.map (algebraMap R L) (q.comap (algebraMap R L)) :=
              congrArg (Ideal.map (algebraMap R L)) hcomap_eq.symm
        _ = q := hmapq
    · exact sInf_le (IsLocalRing.maximalIdeal.isMaximal L).isPrime
  have hfieldL : IsField L := by
    refine ⟨exists_pair_ne L, mul_comm, fun {x} hx => ?_⟩
    have hx' : x ∉ IsLocalRing.maximalIdeal L := by
      rw [hmax_eq_bot, Ideal.mem_bot]
      exact hx
    obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hx'
    exact ⟨u.inv, u.mul_inv⟩
  let : Field L := hfieldL.toField
  infer_instance

private lemma charZero_of_flat_domain {S B : Type} [CommRing S] [IsDomain S] [CharZero S]
    [CommRing B] [IsDomain B] [Algebra S B] [Module.Flat S B] : CharZero B := by
  refine ⟨fun a b hab => ?_⟩
  have h0 : ((a : S) - (b : S)) • (1 : B) = 0 := by
    rw [Algebra.smul_def, mul_one, map_sub, map_natCast, map_natCast, hab, sub_self]
  by_contra hne
  have hsne : (a : S) - (b : S) ≠ 0 := by
    intro h
    exact hne (Nat.cast_injective (sub_eq_zero.mp h))
  let f : S →ₗ[S] S := LinearMap.mulLeft S ((a : S) - (b : S))
  have hfinj : Function.Injective f := by
    intro x y hxy
    exact mul_left_cancel₀ hsne hxy
  have ht := Module.Flat.rTensor_preserves_injective_linearMap f hfinj (M := B)
  have h1 : (f.rTensor B) (1 ⊗ₜ[S] (1 : B)) = (f.rTensor B) 0 := by
    rw [map_zero, LinearMap.rTensor_tmul]
    change (((a : S) - (b : S)) * 1) ⊗ₜ[S] (1 : B) = 0
    rw [← smul_eq_mul, TensorProduct.smul_tmul, h0, TensorProduct.tmul_zero]
  have h2 : (1 : S) ⊗ₜ[S] (1 : B) = 0 := ht h1
  have h3 : (1 : B) = 0 := by
    have := congrArg (TensorProduct.lid S B) h2
    simp at this
  exact one_ne_zero h3

end AlgebraPart

section ProjIdealPart

private lemma isPrime_span_x0_over_x1 {S : Type} [CommRing S] [IsDomain S] (r : ℕ) :
    let n := r + 1
    let A := homogeneousSubmodule (Fin (n + 1)) S
    let : GradedAlgebra A := MvPolynomial.gradedAlgebra
    let i0 : Fin (n + 1) := ⟨0, by omega⟩
    let i1 : Fin (n + 1) := ⟨1, by omega⟩
    have hX0 : (MvPolynomial.X i0 : MvPolynomial (Fin (n + 1)) S) ∈ A 1 :=
      MvPolynomial.isHomogeneous_X S i0
    have hX1 : (MvPolynomial.X i1 : MvPolynomial (Fin (n + 1)) S) ∈ A 1 :=
      MvPolynomial.isHomogeneous_X S i1
    (Ideal.span {HomogeneousLocalization.Away.isLocalizationElem (𝒜 := A) hX1 hX0}).IsPrime := by
  classical
  dsimp only
  let n := r + 1
  let A := homogeneousSubmodule (Fin (n + 1)) S
  let : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hX0 : (MvPolynomial.X i0 : MvPolynomial (Fin (n + 1)) S) ∈ A 1 :=
    MvPolynomial.isHomogeneous_X S i0
  have hX1 : (MvPolynomial.X i1 : MvPolynomial (Fin (n + 1)) S) ∈ A 1 :=
    MvPolynomial.isHomogeneous_X S i1
  have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  let x01 : HomogeneousLocalization.Away A (X i1) :=
    HomogeneousLocalization.Away.isLocalizationElem (𝒜 := A) hX1 hX0
  let ev0 : MvPolynomial (Fin (n + 1)) S →+* MvPolynomial (Fin (n + 1)) S :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun j => if j = i0 then 0 else if j = i1 then 1 else MvPolynomial.X j)
  have hev0_X1 : ev0 (X i1) = 1 := by
    simp [ev0, hi01.symm]
  have hev0_X0 : ev0 (X i0) = 0 := by
    simp [ev0]
  have hev0_units : ∀ y : Submonoid.powers (X i1 : MvPolynomial (Fin (n + 1)) S),
      IsUnit (ev0 y.1) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, hev0_X1, one_pow]
    exact isUnit_one
  let ev0Loc : Localization.Away (X i1 : MvPolynomial (Fin (n + 1)) S) →+*
      MvPolynomial (Fin (n + 1)) S :=
    IsLocalization.lift hev0_units
  let φ0 : HomogeneousLocalization.Away A (X i1) →+* MvPolynomial (Fin (n + 1)) S :=
    ev0Loc.comp (algebraMap (HomogeneousLocalization.Away A (X i1))
      (Localization.Away (X i1 : MvPolynomial (Fin (n + 1)) S)))
  have hφ0_mk (d : ℕ) (P : MvPolynomial (Fin (n + 1)) S) (hP : P ∈ A (d • 1)) :
      φ0 (HomogeneousLocalization.Away.mk A hX1 d P hP) = ev0 P := by
    change ev0Loc ((HomogeneousLocalization.Away.mk A hX1 d P hP).val) = ev0 P
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    change ev0 P = ev0 ((X i1) ^ d) * ev0 P
    rw [map_pow, hev0_X1, one_pow, one_mul]
  have hweight_eq (w : Fin (n + 1) →₀ ℕ) :
      Finsupp.weight (1 : Fin (n + 1) → ℕ) w = ∑ j : Fin (n + 1), w j := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  have hspan_eq : Ideal.span {x01} = RingHom.ker φ0 := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change φ0 (HomogeneousLocalization.Away.mk A hX1 1 (X i0 ^ 1) _) = 0
      rw [hφ0_mk, pow_one, hev0_X0]
    · intro z hz
      rw [RingHom.mem_ker] at hz
      obtain ⟨d, P, hP, rfl⟩ := HomogeneousLocalization.Away.mk_surjective A hX1 z
      rw [hφ0_mk] at hz
      have hPdeg : P.IsHomogeneous d :=
        (MvPolynomial.mem_homogeneousSubmodule d P).mp (by simpa [A] using hP)
      -- Every monomial in P.support must have positive exponent on i0
      have hsupp_pos : ∀ m ∈ P.support, 1 ≤ m i0 := by
        intro m hm
        by_contra hm0
        have hm0' : m i0 = 0 := by omega
        -- Compute coefficient of (m.erase i1) in ev0 P
        have hev_mon (u : Fin (n + 1) →₀ ℕ) (c : S) :
            ev0 (monomial u c) =
              if u i0 = 0 then monomial (u.erase i1) c else 0 := by
          rw [MvPolynomial.eval₂Hom_monomial]
          by_cases hu0 : u i0 = 0
          · rw [if_pos hu0]
            rw [Finsupp.prod]
            have hprod :
                (∏ j ∈ u.support, (if j = i0 then (0 : MvPolynomial (Fin (n + 1)) S)
                    else if j = i1 then 1 else X j) ^ u j) =
                ∏ j ∈ (u.erase i1).support, (X j : MvPolynomial (Fin (n + 1)) S) ^ (u.erase i1) j := by
              have hsub : (u.erase i1).support = u.support.erase i1 := Finsupp.support_erase
              rw [hsub]
              by_cases hi1u : i1 ∈ u.support
              · rw [← Finset.mul_prod_erase u.support _ hi1u]
                rw [if_neg hi01.symm, if_pos rfl, one_pow, one_mul]
                refine Finset.prod_congr rfl fun j hj => ?_
                have hji1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
                have hji0 : j ≠ i0 := by
                  intro h; rw [h] at hj
                  exact (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hj).2) hu0
                rw [if_neg hji0, if_neg hji1, Finsupp.erase_ne hji1]
              · have hner : u.support.erase i1 = u.support := Finset.erase_eq_of_notMem hi1u
                rw [hner]
                refine Finset.prod_congr rfl fun j hj => ?_
                have hji1 : j ≠ i1 := fun h => hi1u (h ▸ hj)
                have hji0 : j ≠ i0 := fun h => (Finsupp.mem_support_iff.mp hj) (h ▸ hu0)
                rw [if_neg hji0, if_neg hji1, Finsupp.erase_ne hji1]
            rw [hprod, MvPolynomial.monomial_eq, Finsupp.prod]
          · rw [if_neg hu0]
            have hi0u : i0 ∈ u.support := Finsupp.mem_support_iff.mpr hu0
            rw [Finsupp.prod, ← Finset.mul_prod_erase u.support _ hi0u, if_pos rfl,
              zero_pow hu0, zero_mul, mul_zero]
        have hcoeff : MvPolynomial.coeff (m.erase i1) (ev0 P) = MvPolynomial.coeff m P := by
          conv_lhs => rw [P.as_sum, map_sum]
          rw [MvPolynomial.coeff_sum]
          have hterm : ∀ u ∈ P.support,
              MvPolynomial.coeff (m.erase i1) (ev0 (monomial u (coeff u P))) =
                if u = m then coeff m P else 0 := by
            intro u hu
            rw [hev_mon]
            by_cases hu0 : u i0 = 0
            · rw [if_pos hu0, MvPolynomial.coeff_monomial]
              have heq_iff : u.erase i1 = m.erase i1 ↔ u = m := by
                constructor
                · intro her
                  have hdu : ∑ j : Fin (n + 1), u j = d := by
                    rw [← hweight_eq u]
                    exact hPdeg (Finsupp.mem_support_iff.mp hu)
                  have hdm : ∑ j : Fin (n + 1), m j = d := by
                    rw [← hweight_eq m]
                    exact hPdeg (Finsupp.mem_support_iff.mp hm)
                  have hsum_er (w : Fin (n + 1) →₀ ℕ) :
                      ∑ j : Fin (n + 1), w j = w i1 + ∑ j : Fin (n + 1), (w.erase i1) j := by
                    rw [← Finset.add_sum_erase Finset.univ (fun j => w j) (Finset.mem_univ i1),
                      ← Finset.add_sum_erase Finset.univ (fun j => (w.erase i1) j) (Finset.mem_univ i1),
                      Finsupp.erase_same, zero_add]
                    congr 1
                    refine Finset.sum_congr rfl fun j hj => ?_
                    exact (Finsupp.erase_ne (Finset.mem_erase.mp hj).1).symm
                  have hui1 : u i1 = m i1 := by
                    have h1 := hsum_er u
                    have h2 := hsum_er m
                    rw [her] at h1
                    omega
                  ext j
                  by_cases hj : j = i1
                  · rw [hj, hui1]
                  · have := congrArg (fun f : Fin (n + 1) →₀ ℕ => f j) her
                    rwa [Finsupp.erase_ne hj, Finsupp.erase_ne hj] at this
                · intro h; rw [h]
              by_cases hum : u = m
              · rw [if_pos (heq_iff.mpr hum), if_pos hum, hum]
              · rw [if_neg (fun h => hum (heq_iff.mp h)), if_neg hum]
            · rw [if_neg hu0, MvPolynomial.coeff_zero]
              have hum : u ≠ m := fun h => hu0 (h ▸ hm0')
              rw [if_neg hum]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P.support m, if_pos hm]
        rw [hz, MvPolynomial.coeff_zero] at hcoeff
        exact (Finsupp.mem_support_iff.mp hm) hcoeff.symm
      cases d with
      | zero =>
        have hP0 : P = 0 := by
          ext m
          rw [MvPolynomial.coeff_zero]
          by_contra hm
          have h1 := hsupp_pos m (Finsupp.mem_support_iff.mpr hm)
          have hdeg0 : ∑ j : Fin (n + 1), m j = 0 := by
            rw [← hweight_eq m]
            exact hPdeg hm
          have hle : m i0 ≤ ∑ j : Fin (n + 1), m j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
          omega
        have hz0 : HomogeneousLocalization.Away.mk A hX1 0 P hP = 0 := by
          ext
          simp [hP0, Localization.mk_zero]
        rw [hz0]
        exact zero_mem _
      | succ d' =>
        let Q : MvPolynomial (Fin (n + 1)) S :=
          ∑ m ∈ P.support, monomial (m - Finsupp.single i0 1) (coeff m P)
        have hPQ : P = X i0 * Q := by
          conv_lhs => rw [P.as_sum]
          dsimp [Q]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          refine congrArg (fun e => monomial e (coeff m P)) ?_
          ext j
          change m j = Finsupp.single i0 1 j + (m j - Finsupp.single i0 1 j)
          simp only [Finsupp.single_apply]
          by_cases hj : i0 = j
          · subst hj; have := hsupp_pos m hm; simp; omega
          · rw [if_neg hj]; omega
        have hQhom : Q ∈ A (d' • 1) := by
          rw [smul_eq_mul, mul_one]
          refine (MvPolynomial.mem_homogeneousSubmodule d' Q).mpr ?_
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
          refine MvPolynomial.isHomogeneous_monomial (coeff m P) ?_
          rw [Finsupp.degree_eq_weight_one]
          change Finsupp.weight (1 : Fin (n + 1) → ℕ) (m - Finsupp.single i0 1) = d'
          rw [hweight_eq]
          have hdm : ∑ j : Fin (n + 1), m j = d' + 1 := by
            rw [← hweight_eq m]
            exact hPdeg (Finsupp.mem_support_iff.mp hm)
          let m' : Fin (n + 1) →₀ ℕ := m - Finsupp.single i0 1
          change ∑ j : Fin (n + 1), m' j = d'
          rw [← Finset.add_sum_erase Finset.univ (fun j => m j) (Finset.mem_univ i0)] at hdm
          rw [← Finset.add_sum_erase Finset.univ (fun j => m' j) (Finset.mem_univ i0)]
          have hrest : ∑ j ∈ Finset.univ.erase i0, m' j =
              ∑ j ∈ Finset.univ.erase i0, m j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [m', (Finset.mem_erase.mp hj).1.symm]
          have h0 : m' i0 = m i0 - 1 := by simp [m']
          have hpos := hsupp_pos m hm
          omega
        rw [Ideal.mem_span_singleton]
        refine ⟨HomogeneousLocalization.Away.mk A hX1 d' Q hQhom, ?_⟩
        ext
        simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk, x01,
          HomogeneousLocalization.Away.isLocalizationElem, Localization.mk_mul,
          Submonoid.mk_mul_mk, pow_succ', pow_zero, mul_one, ← hPQ]
  rw [hspan_eq]
  exact RingHom.ker_isPrime φ0

end ProjIdealPart

section SchemePart

private lemma regular_of_iso {X Y : Scheme.{0}} (e : X ≅ Y)
    (hY : OMA.S_mo_328089.Regular Y) : OMA.S_mo_328089.Regular X := by
  intro x
  have : IsRegularLocalRing (Y.presheaf.stalk (e.hom x)) := hY (e.hom x)
  have : IsIso (e.hom.stalkMap x) := inferInstance
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv

private lemma regular_Spec_of_finite_reduced (R : Type) [CommRing R] [Finite R] [IsReduced R] :
    OMA.S_mo_328089.Regular (Spec (.of R)) := by
  intro x
  let p : PrimeSpectrum R := x
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    isRegularLocalRing_localization_of_finite_reduced R p.asIdeal
  let : Algebra R ((Spec (.of R)).presheaf.stalk x) := StructureSheaf.stalkAlgebra R p
  have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk x) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  let e : Localization.AtPrime p.asIdeal ≃ₐ[R] (Spec (.of R)).presheaf.stalk x :=
    IsLocalization.algEquiv p.asIdeal.primeCompl _ _
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv

private lemma vanishingIdeal_comap_of_isOpenImmersion {X Y : Scheme.{0}} (g : X ⟶ Y)
    [IsOpenImmersion g] (Z : TopologicalSpace.Closeds Y) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap g =
      Scheme.IdealSheafData.vanishingIdeal (Z.preimage g.continuous) := by
  let I := (Scheme.IdealSheafData.vanishingIdeal Z).comap g
  have hrad : I.radical = I := by
    apply Scheme.IdealSheafData.ext
    ext U : 1
    change (I.ideal U).radical = I.ideal U
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    have hVrad : ((Scheme.IdealSheafData.vanishingIdeal Z).ideal
        ⟨g ''ᵁ U.1, U.2.image_of_isOpenImmersion g⟩).IsRadical := by
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    exact (hVrad.comap _).radical
  change I = _
  rw [← hrad, ← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1
  apply TopologicalSpace.Closeds.ext
  rw [Scheme.IdealSheafData.support_comap]
  rfl

private lemma ideal_comap_top_of_isAffine {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (J : Y.IdealSheafData) :
    (J.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (J.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom := by
  apply le_antisymm
  · have hle : J.comap f ≤ Scheme.IdealSheafData.ofIdealTop
        ((J.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom) := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
      rw [← Scheme.IdealSheafData.equivOfIsAffine.toOrderIso.le_iff_le]
      change J.ideal ⟨⊤, isAffineOpen_top Y⟩ ≤
        ((Scheme.IdealSheafData.ofIdealTop _).map f).ideal ⟨⊤, isAffineOpen_top Y⟩
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      change J.ideal ⟨⊤, isAffineOpen_top Y⟩ ≤
        ((Scheme.IdealSheafData.ofIdealTop _).ideal ⟨⊤, isAffineOpen_top X⟩).comap f.appTop.hom
      simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id, CategoryTheory.Functor.map_id]
      change J.ideal ⟨⊤, isAffineOpen_top Y⟩ ≤
        (((J.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom).map (RingHom.id _)).comap f.appTop.hom
      rw [Ideal.map_id]
      exact Ideal.le_comap_map
    have h2 := Scheme.IdealSheafData.equivOfIsAffine.toOrderIso.monotone hle
    simpa [Scheme.IdealSheafData.equivOfIsAffine] using h2
  · rw [Ideal.map_le_iff_le_comap]
    have hle : J ≤ (J.comap f).map f := Scheme.IdealSheafData.le_map_comap J f
    have h2 := Scheme.IdealSheafData.equivOfIsAffine.toOrderIso.monotone hle
    change J.ideal ⟨⊤, isAffineOpen_top Y⟩ ≤ ((J.comap f).map f).ideal ⟨⊤, isAffineOpen_top Y⟩ at h2
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at h2
    exact h2

private theorem prove_H1 : OMA.R_mo_328089_R1.H1 := by
  classical
  intro K _ _ S X p hInt hFlat hFin
  have : IsAffine X := isAffine_of_isAffineHom p
  let B : Type := Γ(X, ⊤)
  have hBdom : IsDomain B := inferInstance
  -- Structure map φ : S →+* B
  let φ : S →+* B := ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ p.appTop).hom
  let : Algebra S B := φ.toAlgebra
  have hp_eq : X.isoSpec.inv ≫ p = Spec.map (CommRingCat.ofHom φ) := by
    have hφ_eq : CommRingCat.ofHom φ = (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ p.appTop := rfl
    rw [hφ_eq, Spec.map_comp]
    calc
      X.isoSpec.inv ≫ p
          = X.isoSpec.inv ≫ p ≫ (Spec (CommRingCat.of S)).toSpecΓ ≫
              Spec.map (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
            rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
      _ = X.isoSpec.inv ≫ (X.toSpecΓ ≫ Spec.map p.appTop) ≫
            Spec.map (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
            rw [Scheme.toSpecΓ_naturality_assoc]
            simp only [Category.assoc]
      _ = (X.isoSpec.inv ≫ X.toSpecΓ) ≫ Spec.map p.appTop ≫
            Spec.map (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
            simp only [Category.assoc]
      _ = Spec.map p.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
            rw [Scheme.isoSpec_inv_toSpecΓ, Category.id_comp]
  have hFin_phi : φ.Finite := by
    have h1 : IsFinite (Spec.map (CommRingCat.ofHom φ)) := by
      rw [← hp_eq]; infer_instance
    exact (IsFinite.SpecMap_iff _).mp h1
  have hFlat_phi : φ.Flat := by
    have h1 : Flat (Spec.map (CommRingCat.ofHom φ)) := by
      rw [← hp_eq]; infer_instance
    exact Flat.SpecMap_iff.mp h1
  have : Module.Finite S B := hFin_phi
  have : Module.Flat S B := hFlat_phi
  have : Module.Finite ℤ S := inferInstance
  have : Module.Finite ℤ B := Module.Finite.trans S B
  have : CharZero B := charZero_of_flat_domain (S := S) (B := B)
  -- Get good rational prime ℓ
  obtain ⟨ℓ, hℓp, hRnt, hRfin, hRred⟩ := exists_good_prime B
  -- Generators b : Fin r → B of B as an S-module
  obtain ⟨s, hs⟩ := (Module.finite_def (R := S) (M := B)).mp inferInstance
  let r := s.card
  let eFin : Fin r ≃ s := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let bgen : Fin r → B := fun k => (eFin k).1
  let n : ℕ := r + 1
  let A := homogeneousSubmodule (Fin (n + 1)) S
  let : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hX0 : (MvPolynomial.X i0 : MvPolynomial (Fin (n + 1)) S) ∈ A 1 :=
    MvPolynomial.isHomogeneous_X S i0
  have hX1 : (MvPolynomial.X i1 : MvPolynomial (Fin (n + 1)) S) ∈ A 1 :=
    MvPolynomial.isHomogeneous_X S i1
  have hpos1 : (0 : ℕ) < 1 := Nat.zero_lt_one
  -- Define S-algebra map ev : S[X_0,...,X_n] →ₐ[S] B sending X_0 ↦ ℓ, X_1 ↦ 1, X_{k+2} ↦ bgen k
  let valCoord : Fin (n + 1) → B := fun j =>
    if h0 : j.1 = 0 then (ℓ : B)
    else if h1 : j.1 = 1 then 1
    else bgen ⟨j.1 - 2, by have hj := j.isLt; dsimp [n] at hj; omega⟩
  let ev : MvPolynomial (Fin (n + 1)) S →ₐ[S] B := MvPolynomial.aeval valCoord
  have hev_X0 : ev (MvPolynomial.X i0) = (ℓ : B) := by simp [ev, valCoord, i0]
  have hev_X1 : ev (MvPolynomial.X i1) = 1 := by simp [ev, valCoord, i1]
  have hev_units : ∀ y : Submonoid.powers (MvPolynomial.X i1 : MvPolynomial (Fin (n + 1)) S),
      IsUnit (ev.toRingHom y.1) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]
    change IsUnit ((ev (MvPolynomial.X i1)) ^ k)
    rw [hev_X1, one_pow]
    exact isUnit_one
  let evLoc : Localization.Away (MvPolynomial.X i1 : MvPolynomial (Fin (n + 1)) S) →+* B :=
    IsLocalization.lift hev_units
  let ψ : HomogeneousLocalization.Away A (MvPolynomial.X i1) →+* B :=
    evLoc.comp (algebraMap (HomogeneousLocalization.Away A (MvPolynomial.X i1))
      (Localization.Away (MvPolynomial.X i1 : MvPolynomial (Fin (n + 1)) S)))
  have hψ_mk (d : ℕ) (P : MvPolynomial (Fin (n + 1)) S) (hP : P ∈ A (d • 1)) :
      ψ (HomogeneousLocalization.Away.mk A hX1 d P hP) = ev P := by
    change evLoc ((HomogeneousLocalization.Away.mk A hX1 d P hP).val) = ev P
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    change ev P = ev ((MvPolynomial.X i1) ^ d) * ev P
    rw [map_pow, hev_X1, one_pow, one_mul]
  have hψ_comp :
      ψ.comp ((HomogeneousLocalization.fromZeroRingHom A _).comp (algebraMap S ↥(A 0))) = φ := by
    ext s'
    have h0 : (MvPolynomial.C s' : MvPolynomial (Fin (n + 1)) S) ∈ A (0 • 1) := by
      rw [zero_smul]
      exact MvPolynomial.isHomogeneous_C (Fin (n + 1)) s'
    have hmk : HomogeneousLocalization.fromZeroRingHom A _ (algebraMap S ↥(A 0) s') =
        HomogeneousLocalization.Away.mk A hX1 0 (MvPolynomial.C s') h0 := by
      ext
      simp [HomogeneousLocalization.fromZeroRingHom, HomogeneousLocalization.Away.val_mk]
      rfl
    change ψ (HomogeneousLocalization.fromZeroRingHom A _ (algebraMap S ↥(A 0) s')) = φ s'
    rw [hmk, hψ_mk]
    simp only [ev, MvPolynomial.aeval_C]
    rfl
  have hψ_surj : Function.Surjective ψ := by
    intro y
    have hy : y ∈ Submodule.span S (s : Set B) := by rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      let k : Fin r := eFin.symm ⟨x, hx⟩
      have hkx : bgen k = x := by simp [bgen, k]
      let ik : Fin (n + 1) := ⟨k.1 + 2, by have hk := k.isLt; dsimp [n]; omega⟩
      have hXk : (MvPolynomial.X ik : MvPolynomial (Fin (n + 1)) S) ∈ A (1 • 1) := by
        rw [one_smul]
        exact MvPolynomial.isHomogeneous_X S ik
      refine ⟨HomogeneousLocalization.Away.mk A hX1 1 (MvPolynomial.X ik) hXk, ?_⟩
      rw [hψ_mk]
      simp [ev, valCoord, ik, hkx]
    | zero => exact ⟨0, map_zero ψ⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨u₁, rfl⟩ := ih₁
      obtain ⟨u₂, rfl⟩ := ih₂
      exact ⟨u₁ + u₂, map_add ψ u₁ u₂⟩
    | smul c x _ ih =>
      obtain ⟨u, rfl⟩ := ih
      have hc : ∃ v, ψ v = φ c :=
        ⟨(HomogeneousLocalization.fromZeroRingHom A _) (algebraMap S ↥(A 0) c), by
          simpa using congrFun (congrArg DFunLike.coe hψ_comp) c⟩
      obtain ⟨v, hv⟩ := hc
      exact ⟨v * u, by rw [map_mul, hv]; rfl⟩
  let x01 : HomogeneousLocalization.Away A (MvPolynomial.X i1) :=
    HomogeneousLocalization.Away.isLocalizationElem (𝒜 := A) hX1 hX0
  have hψ_x01 : ψ x01 = (ℓ : B) := by
    change ψ (HomogeneousLocalization.Away.mk A hX1 1 (MvPolynomial.X i0 ^ 1) _) = (ℓ : B)
    rw [hψ_mk, pow_one, hev_X0]
  -- Define j : X ⟶ Space S n
  let R1 := HomogeneousLocalization.Away A (MvPolynomial.X i1)
  let f : X ⟶ Spec (.of R1) :=
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ)
  let g : Spec (.of R1) ⟶ Space S n :=
    Proj.awayι A (MvPolynomial.X i1) hX1 hpos1
  let j : X ⟶ Space S n := f ≫ g
  have hj_proj : j ≫ projection S n = p := by
    dsimp [j, f, g, projection]
    rw [Category.assoc, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp, Category.assoc]
    have hcomp :
        (CommRingCat.ofHom (algebraMap S ↥(A 0)) ≫
          CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom A _) ≫
          CommRingCat.ofHom ψ) = CommRingCat.ofHom φ := by
      rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg CommRingCat.ofHom hψ_comp
    rw [hcomp, ← hp_eq, Iso.hom_inv_id_assoc]
  have hf_closed : IsClosedImmersion f := by
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom ψ)) :=
      IsClosedImmersion.spec_of_surjective _ hψ_surj
    exact IsClosedImmersion.comp _ _
  have hg_open : IsOpenImmersion g := inferInstance
  have hj_pre : IsPreimmersion j := IsPreimmersion.comp f g
  have hproj_sep : IsSeparated (projection S n) := by
    dsimp [projection]
    have : IsSeparated (Proj.toSpecZero A) := inferInstance
    have : IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap S ↥(A 0)))) := inferInstance
    infer_instance
  have hj_proper : IsProper j := by
    have : IsProper (j ≫ projection S n) := by rw [hj_proj]; infer_instance
    exact IsProper.of_comp (f := j) (g := projection S n)
  have hj_closed : IsClosedImmersion j := by
    refine IsClosedImmersion.of_isPreimmersion j ?_
    rw [← Set.image_univ]
    exact j.isClosedMap Set.univ isClosed_univ
  -- Generic point of X maps into chartZero S n
  have hchart_pre : g ⁻¹ᵁ chartZero S n = PrimeSpectrum.basicOpen x01 := by
    exact Proj.awayι_preimage_basicOpen A hX1 hpos1 hX0 hpos1
  have hj_hits_chart : ∃ x : X, j x ∈ chartZero S n := by
    let p0 : Spec (CommRingCat.of B) := ⟨⊥, Ideal.isPrime_bot⟩
    let x0 : X := X.isoSpec.inv p0
    refine ⟨x0, ?_⟩
    have hfx0 : f x0 = Spec.map (CommRingCat.ofHom ψ) p0 := by
      change (X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ)) (X.isoSpec.inv p0) = _
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    change g (f x0) ∈ chartZero S n
    have : f x0 ∈ g ⁻¹ᵁ chartZero S n ↔ g (f x0) ∈ chartZero S n := Iff.rfl
    rw [← this, hchart_pre, hfx0]
    change x01 ∉ (Spec.map (CommRingCat.ofHom ψ) p0).asIdeal
    change x01 ∉ (⊥ : Ideal B).comap ψ
    rw [Ideal.mem_comap, Ideal.mem_bot, hψ_x01]
    exact Nat.cast_ne_zero.mpr hℓp.ne_zero
  -- Identify pullback D = pullback j H.subschemeι with Spec (B ⧸ Ideal.span {(ℓ : B)})
  let H := Scheme.IdealSheafData.vanishingIdeal (X := Space S n) (chartZero S n).compl
  let D := pullback j H.subschemeι
  have hHg : H.comap g =
      Scheme.IdealSheafData.vanishingIdeal ((chartZero S n).compl.preimage g.continuous) :=
    vanishingIdeal_comap_of_isOpenImmersion g (chartZero S n).compl
  have hHg_top :
      (H.comap g).ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.map (Scheme.ΓSpecIso (.of R1)).inv.hom (Ideal.span {x01}) := by
    have hpre_eq :
        ((chartZero S n).compl.preimage g.continuous : Set (Spec (.of R1))) =
          PrimeSpectrum.zeroLocus ({x01} : Set R1) := by
      ext y
      let y' : PrimeSpectrum R1 := y
      change g y ∉ chartZero S n ↔ y' ∈ PrimeSpectrum.zeroLocus {x01}
      have hgy : g y ∈ chartZero S n ↔ y' ∈ PrimeSpectrum.basicOpen x01 := by
        change y ∈ g ⁻¹ᵁ chartZero S n ↔ y ∈ PrimeSpectrum.basicOpen x01
        rw [hchart_pre]
        rfl
      rw [hgy, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_zeroLocus,
        Set.singleton_subset_iff, not_not]
      rfl
    have hprime : (Ideal.span {x01}).IsPrime := isPrime_span_x0_over_x1 r
    have hiso_inv : (Spec (.of R1)).isoSpec.inv = Spec.map (Scheme.ΓSpecIso (.of R1)).inv := by
      rw [← cancel_epi (Spec (.of R1)).isoSpec.hom, Iso.hom_inv_id, Scheme.isoSpec_hom,
        toSpecΓ_SpecMap_ΓSpecIso_inv]
    rw [hHg, Scheme.IdealSheafData.vanishingIdeal_ideal]
    change PrimeSpectrum.vanishingIdeal
        ((isAffineOpen_top (Spec (.of R1))).fromSpec ⁻¹'
          ((chartZero S n).compl.preimage g.continuous : Set (Spec (.of R1)))) = _
    rw [hpre_eq, IsAffineOpen.fromSpec_top, hiso_inv]
    change PrimeSpectrum.vanishingIdeal
        (PrimeSpectrum.comap (Scheme.ΓSpecIso (.of R1)).inv.hom ⁻¹'
          PrimeSpectrum.zeroLocus ({x01} : Set R1)) = _
    rw [PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, ← Ideal.map_span]
    let eR1 : R1 ≃+* Γ(Spec (.of R1), ⊤) := (Scheme.ΓSpecIso (.of R1)).symm.commRingCatIsoToRingEquiv
    have heR1_eq : eR1.toRingHom = (Scheme.ΓSpecIso (.of R1)).inv.hom := rfl
    rw [← heR1_eq]
    have hrad_map : (Ideal.map eR1.toRingHom (Ideal.span {x01})).IsRadical := by
      have hmem : ∀ z, z ∈ Ideal.map eR1.toRingHom (Ideal.span {x01}) ↔
          eR1.symm z ∈ Ideal.span {x01} := by
        intro z
        constructor
        · intro hz
          rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hz
          obtain ⟨c, hc⟩ := hz
          have h1 := congrArg eR1.symm hc
          rw [map_mul] at h1
          change eR1.symm z = eR1.symm (eR1 x01) * eR1.symm c at h1
          rw [eR1.symm_apply_apply] at h1
          exact Ideal.mem_span_singleton.mpr ⟨eR1.symm c, h1⟩
        · intro hz
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hz
          rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
          refine ⟨eR1 c, ?_⟩
          have h1 := congrArg eR1 hc
          rw [eR1.apply_symm_apply, map_mul] at h1
          exact h1
      intro z ⟨k, hk⟩
      rw [hmem] at hk ⊢
      rw [map_pow] at hk
      exact hprime.isRadical ⟨k, hk⟩
    exact hrad_map.radical
  have hHj_top : (H.comap j).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {(ℓ : B)} := by
    have h1 : H.comap j = (H.comap g).comap f := Scheme.IdealSheafData.comap_comp H f g
    rw [h1, ideal_comap_top_of_isAffine f (H.comap g), hHg_top, Ideal.map_map]
    have hf_app : f.appTop.hom.comp (Scheme.ΓSpecIso (.of R1)).inv.hom = ψ := by
      have hcat : (Scheme.ΓSpecIso (.of R1)).inv ≫ f.appTop = CommRingCat.ofHom ψ := by
        change (Scheme.ΓSpecIso (.of R1)).inv ≫
          (X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ)).appTop = CommRingCat.ofHom ψ
        rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
          Category.assoc, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id,
          Category.comp_id]
      exact congrArg CommRingCat.Hom.hom hcat
    rw [hf_app, Ideal.map_span, Set.image_singleton, hψ_x01]
  have hD_iso : Nonempty (D ≅ Spec (CommRingCat.of (B ⧸ Ideal.span {(ℓ : B)}))) := by
    have : IsAffine (H.comap j).subscheme :=
      isAffine_of_isAffineHom (H.comap j).subschemeι
    let e1 : D ≅ (H.comap j).subscheme := (H.comapIso j).symm
    let e2 : (H.comap j).subscheme ≅ Spec (Γ((H.comap j).subscheme, ⊤)) :=
      (H.comap j).subscheme.isoSpec
    let e3 : Γ((H.comap j).subscheme, ⊤) ≅ CommRingCat.of (B ⧸ Ideal.span {(ℓ : B)}) :=
      (H.comap j).subscheme.presheaf.mapIso (eqToIso (by rfl)).op ≪≫
      (H.comap j).subschemeObjIso ⟨⊤, isAffineOpen_top X⟩ ≪≫
      (Ideal.quotientEquivAlgOfEq B hHj_top).toRingEquiv.toCommRingCatIso
    exact ⟨e1 ≪≫ e2 ≪≫ Scheme.Spec.mapIso e3.symm.op⟩
  obtain ⟨eD⟩ := hD_iso
  have hD_ne : Nonempty D := by
    have : Nonempty (Spec (CommRingCat.of (B ⧸ Ideal.span {(ℓ : B)}))) :=
      PrimeSpectrum.nonempty_iff_nontrivial.mpr hRnt
    exact this.map eD.inv
  have hD_reg : OMA.S_mo_328089.Regular D :=
    regular_of_iso eD (regular_Spec_of_finite_reduced (B ⧸ Ideal.span {(ℓ : B)}))
  exact ⟨n, j, hj_closed, hj_proj, hj_hits_chart, hD_ne, hD_reg⟩

end SchemePart

end OMA.P_mo_328089_R1_H1

theorem OMA.solution : OMA.R_mo_328089_R1.H1 :=
  OMA.P_mo_328089_R1_H1.prove_H1
