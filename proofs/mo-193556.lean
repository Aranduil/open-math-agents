import OMAStatements.S_mo_193556

-- Problem: mo-193556 (statement written in this run, statements/mo-193556.lean)
-- Credit: @julianibarz

section

open PowerSeries Matrix
open scoped ENat

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma mo_entry_dvd (a b : PowerSeries K) (ha : a ≠ 0) (n : ℕ) :
    a ∣ X ^ n * b ↔ (a.order.toNat : ℕ∞) ≤ n + b.order := by
  have hu : IsUnit a.divXPowOrder :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (constantCoeff_divXPowOrder_eq_zero_iff.not.mpr ha))
  conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := a), (associated_mul_unit_left _ _ hu).dvd_iff_dvd_left]
  rw [pow_dvd_iff_le_emultiplicity, ← order_eq_emultiplicity_X, order_mul, order_X_pow]

private lemma mo_cramer (M : Matrix ι ι (PowerSeries K)) (hd : M.det ≠ 0) (n : ℕ) :
    (∃ N : Matrix ι ι (PowerSeries K), M * N = (X : PowerSeries K) ^ n • (1 : Matrix ι ι (PowerSeries K))) ↔
      M.det.order.toNat - (Finset.univ.inf fun p : ι × ι =>
        (M.adjugate p.1 p.2).order).toNat ≤ n := by
  classical
  suffices h :
      (∃ N : Matrix ι ι (PowerSeries K), M * N = (X : PowerSeries K) ^ n • (1 : Matrix ι ι (PowerSeries K))) ↔
        ∀ i j, M.det ∣ X ^ n * M.adjugate i j by
    let m : ℕ∞ := Finset.univ.inf fun p : ι × ι => (M.adjugate p.1 p.2).order
    let d := M.det.order.toNat
    change _ ↔ d - m.toNat ≤ n
    rw [h]
    simp only [mo_entry_dvd _ _ hd]
    by_cases ht : m = ⊤
    · have hz (i j : ι) : M.adjugate i j = 0 := by
        apply order_eq_top.mp
        exact top_unique (ht ▸ Finset.inf_le (f := fun p : ι × ι =>
          (M.adjugate p.1 p.2).order) (Finset.mem_univ (i,j)))
      have hEmpty : IsEmpty ι := ⟨fun i => by
        have hz' : M.adjugate = 0 := Matrix.ext hz
        have hh := congrArg (fun A : Matrix ι ι (PowerSeries K) => A i i) M.mul_adjugate
        simp [hz'] at hh
        exact hd hh.symm⟩
      simp [d, hz, Matrix.det_isEmpty]
    · have hc : (m.toNat : ℕ∞) = m := ENat.natCast_toNat ht
      have hmin : ∃ p : ι × ι, (M.adjugate p.1 p.2).order = m := by
        obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf Finset.univ (by
            by_contra! hn
            exact ht (by simp [m, hn]))
          (fun p : ι × ι => (M.adjugate p.1 p.2).order)
        exact ⟨p, hp.symm⟩
      constructor
      · intro h'
        obtain ⟨p, hp⟩ := hmin
        have hh := h' p.1 p.2
        rw [hp, ← hc, ← Nat.cast_add, ENat.natCast_le_natCast] at hh
        omega
      · intro h' i j
        have hle : (n : ℕ∞) + m ≤ n + (M.adjugate i j).order :=
          add_le_add_right (Finset.inf_le (Finset.mem_univ (i,j))) _
        apply le_trans _ hle
        rw [← hc, ← Nat.cast_add, ENat.natCast_le_natCast]
        omega
  constructor
  · rintro ⟨N, hN⟩ i j
    have h := congrArg (fun B : Matrix ι ι (PowerSeries K) => M.adjugate * B) hN
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at h
    exact ⟨N i j, (congrArg (fun B : Matrix ι ι (PowerSeries K) => B i j) h).symm⟩
  · intro h
    choose c hc using h
    let N : Matrix ι ι (PowerSeries K) := Matrix.of c
    have hn : M.det • N = (X : PowerSeries K) ^ n • M.adjugate :=
      Matrix.ext fun i j => by
        simpa only [Matrix.smul_apply, smul_eq_mul, N, Matrix.of_apply] using (hc i j).symm
    refine ⟨N, Matrix.ext fun i j => ?_⟩
    have he := congrArg (fun B : Matrix ι ι (PowerSeries K) => M * B) hn
    rw [Matrix.mul_smul, Matrix.mul_smul, mul_adjugate, smul_smul, mul_comm ((X : PowerSeries K) ^ n),
      ← smul_smul] at he
    exact mul_left_cancel₀ hd (congrArg (fun B : Matrix ι ι (PowerSeries K) => B i j) he)

end

section

open Polynomial Matrix
open scoped Polynomial

variable {R : Type} [CommRing R] [IsDomain R]

private noncomputable def smallQuot {p : R[X]} (hp : p.Monic) :
    R[X]_(p.natDegree) ≃ₗ[R] AdjoinRoot p := by
  let L := (AdjoinRoot.mkₐ p).toLinearMap.comp (degreeLT R p.natDegree).subtype
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    apply Subtype.ext
    change (AdjoinRoot.mk p) a.val = 0 at ha
    have hmod := congrArg (AdjoinRoot.modByMonicHom hp) ha
    rw [AdjoinRoot.modByMonicHom_mk, map_zero,
      (modByMonic_eq_self_iff hp).2] at hmod
    · exact hmod
    · simpa [degree_eq_natDegree hp.ne_zero] using mem_degreeLT.mp a.property
  · intro z
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
    refine ⟨⟨a %ₘ p, mem_degreeLT.mpr ?_⟩, ?_⟩
    · simpa [degree_eq_natDegree hp.ne_zero] using degree_modByMonic_lt a hp
    · exact AdjoinRoot.mk_leftInverse hp (AdjoinRoot.mk p a)

private lemma smallQuot_apply {p : R[X]} (hp : p.Monic) (a : R[X]_(p.natDegree)) :
    smallQuot hp a = AdjoinRoot.mk p a.val := rfl

private noncomputable def splitQuot {p : R[X]} (hp : p.Monic) (n : ℕ) :
    (AdjoinRoot p × R[X]_n) ≃ₗ[R] R[X]_(p.natDegree + n) := by
  let L : AdjoinRoot p × R[X]_n →ₗ[R] R[X]_(p.natDegree + n) :=
    (((AdjoinRoot.modByMonicHom hp).comp (LinearMap.fst R _ _)) +
      (LinearMap.mulLeft R p).comp ((degreeLT R n).subtype.comp (LinearMap.snd R _ _))).codRestrict _ (by
      intro x
      apply mem_degreeLT.mpr
      apply (degree_add_le _ _).trans_lt
      rw [max_lt_iff]
      constructor
      · obtain ⟨a, ha⟩ := AdjoinRoot.mk_surjective x.1
        change (AdjoinRoot.modByMonicHom hp x.1).degree < _
        rw [← ha, AdjoinRoot.modByMonicHom_mk]
        exact (degree_modByMonic_lt a hp).trans_le
          (by rw [degree_eq_natDegree hp.ne_zero]; exact_mod_cast Nat.le_add_right p.natDegree n)
      · change (p * x.2.val).degree < _
        rw [mul_comm, hp.degree_mul, degree_eq_natDegree hp.ne_zero, Nat.cast_add, add_comm]
        exact WithBot.add_lt_add_of_le_of_lt (by simp) le_rfl (mem_degreeLT.mp x.2.property))
  have apply_L (x : AdjoinRoot p × R[X]_n) :
      (L x).val = AdjoinRoot.modByMonicHom hp x.1 + p * x.2.val := rfl
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have he : AdjoinRoot.modByMonicHom hp x.1 + p * x.2.val = 0 :=
      congrArg Subtype.val hx
    have he' := congrArg (AdjoinRoot.mk p) he
    have hx1 : x.1 = 0 := by
      simpa [AdjoinRoot.mk_self, AdjoinRoot.mk_leftInverse hp x.1] using he'
    have hx2 : x.2.val = 0 := by simpa [hx1, hp.ne_zero] using he
    exact Prod.ext hx1 (Subtype.ext hx2)
  · intro a
    refine ⟨(AdjoinRoot.mk p a.val, ⟨a.val /ₘ p, ?_⟩), ?_⟩
    · apply mem_degreeLT.mpr
      by_cases h : a.val.degree < p.degree
      · rw [(divByMonic_eq_zero_iff hp).mpr h, degree_zero]
        exact WithBot.bot_lt_coe _
      · have hdeg := degree_add_divByMonic hp (le_of_not_gt h)
        have hlt := mem_degreeLT.mp a.property
        rw [← hdeg, degree_eq_natDegree hp.ne_zero, Nat.cast_add] at hlt
        by_contra! hn
        exact (not_le_of_gt hlt) (add_le_add_right hn _)
    · apply Subtype.ext
      rw [apply_L, AdjoinRoot.modByMonicHom_mk, modByMonic_add_div]

private lemma splitQuot_apply {p : R[X]} (hp : p.Monic) (n : ℕ)
    (x : AdjoinRoot p × R[X]_n) :
    (splitQuot hp n x).val = AdjoinRoot.modByMonicHom hp x.1 + p * x.2.val := rfl

private lemma mo_resultant_mul {p : R[X]} (hp : p.Monic) (q : R[X]) :
    Associated
      ((LinearMap.toMatrix (AdjoinRoot.powerBasis' hp).basis (AdjoinRoot.powerBasis' hp).basis
        (Algebra.lmul R _ (AdjoinRoot.mk p q))).det) (p.resultant q) := by
  classical
  let m := p.natDegree
  let n := q.natDegree
  let F := Polynomial.sylvesterMap p q (m := m) (n := n) le_rfl le_rfl
  let B := (AdjoinRoot.powerBasis' hp).basis
  let C := degreeLT.basis R n
  let d := B.prod C
  let a := (degreeLT.basis R m).prod C
  let c := degreeLT.basis R (m + n)
  let e := finSumFinEquiv (m := m) (n := n)
  let d' := d.reindex e
  let a' := a.reindex e
  let L := (smallQuot hp).prodCongr (LinearEquiv.refl R (R[X]_n))
  let H := splitQuot hp n
  let T := H.symm.toLinearMap.comp (F.comp L.symm.toLinearMap)
  let A := Algebra.lmul R _ (AdjoinRoot.mk p q)
  have hfirst (z : AdjoinRoot p × R[X]_n) : (T z).1 = A z.1 := by
    let v := L.symm z
    have h := congrArg (fun u : R[X]_(m+n) => AdjoinRoot.mk p u.val) (H.apply_symm_apply (F v))
    change AdjoinRoot.mk p (H (T z)).val =
      AdjoinRoot.mk p (p * v.2.val + q * v.1.val) at h
    rw [splitQuot_apply] at h
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, zero_add,
] at h
    have hleft := AdjoinRoot.mk_leftInverse hp (T z).1
    change AdjoinRoot.mk p (AdjoinRoot.modByMonicHom hp (T z).1) = (T z).1 at hleft
    rw [hleft] at h
    have hv : AdjoinRoot.mk p v.1.val = z.1 := congrArg Prod.fst (L.apply_symm_apply z)
    rw [hv] at h
    exact h
  have hsecond (v : R[X]_n) : T (0,v) = (0,v) := by
    apply H.injective
    change H (H.symm (F (L.symm (0,v)))) = H (0,v)
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [splitQuot_apply]
    have hL : L.symm (0,v) = (0,v) := by simp [L]
    rw [hL]
    change p * v.val + q * 0 = AdjoinRoot.modByMonicHom hp 0 + p * v.val
    simp
  have hblock : LinearMap.toMatrix d d T =
      Matrix.fromBlocks (LinearMap.toMatrix B B A) 0
        (Matrix.of fun i j => C.repr (T (B j, 0)).2 i) 1 := by
    ext (i | i) (j | j) <;>
      simp [d, LinearMap.toMatrix_apply, hfirst, hsecond]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hdet : (LinearMap.toMatrix d' d' T).det = (LinearMap.toMatrix B B A).det := by
    rw [LinearMap.det_toMatrix, ← LinearMap.det_toMatrix d, hblock,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hF : F = H.toLinearMap.comp (T.comp L.toLinearMap) := by
    apply LinearMap.ext
    intro x
    change F x = H (H.symm (F (L.symm (L x))))
    simp
  have hres : p.resultant q =
      (LinearMap.toMatrix d' c H.toLinearMap).det *
      ((LinearMap.toMatrix B B A).det * (LinearMap.toMatrix a' d' L.toLinearMap).det) := by
    rw [Polynomial.resultant, ← Polynomial.toMatrix_sylvesterMap' p q (m := m) (n := n)
      le_rfl le_rfl]
    change (LinearMap.toMatrix a' c F).det = _
    rw [hF, LinearMap.toMatrix_comp a' d' c, LinearMap.toMatrix_comp a' d' d',
      Matrix.det_mul, Matrix.det_mul, hdet]
  have hU := H.isUnit_det d' c
  have hV := L.isUnit_det a' d'
  have huv := hU.mul hV
  rw [hres, ← mul_assoc, mul_comm ((LinearMap.toMatrix d' c H.toLinearMap).det), mul_assoc]
  exact associated_mul_unit_right _ _ huv


end

namespace OMA.S_mo_193556

open PowerSeries
open scoped ENat

variable {K : Type} [Field K]

private abbrev A (K : Type) [Field K] := PowerSeries K
private abbrev S (K : Type) [Field K] := PowerSeries (A K)

private lemma regular_or (f g : S K) (h : IsRelPrime f g) :
    f.map (IsLocalRing.residue (A K)) ≠ 0 ∨ g.map (IsLocalRing.residue (A K)) ≠ 0 := by
  by_contra! hn
  have dvd_x (t : S K) (ht : t.map (IsLocalRing.residue (A K)) = 0) :
      PowerSeries.C (PowerSeries.X : A K) ∣ t := by
    have hc (i : ℕ) : (PowerSeries.X : A K) ∣ PowerSeries.coeff i t := by
      rw [← Ideal.mem_span_singleton, ← PowerSeries.maximalIdeal_eq_span_X]
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using
        congrArg (PowerSeries.coeff i) ht
    choose q hq using hc
    refine ⟨PowerSeries.mk q, ?_⟩
    apply PowerSeries.ext
    intro i
    simpa [PowerSeries.coeff_C_mul] using hq i
  have hu := h (dvd_x _ hn.1) (dvd_x _ hn.2)
  simp [PowerSeries.isUnit_iff_constantCoeff] at hu

variable (f g : S K) (hf : f.map (IsLocalRing.residue (A K)) ≠ 0)

private noncomputable abbrev P := f.weierstrassDistinguished hf

private noncomputable abbrev fb : Module.Basis (Fin (P f hf).natDegree) (A K)
    (AdjoinRoot (P f hf)) :=
  (AdjoinRoot.powerBasis' (f.isDistinguishedAt_weierstrassDistinguished hf).monic).basis

private noncomputable def rootQuot :
    AdjoinRoot (P f hf) ≃+* S K ⧸ Ideal.span {f} := by
  letI : Algebra (A K) (S K) := MvPowerSeries.instAlgebra
  exact (f.algEquivQuotientWeierstrassDistinguished hf).toRingEquiv

private lemma rootQuot_mk (p : Polynomial (A K)) :
    rootQuot f hf (AdjoinRoot.mk (P f hf) p) = Ideal.Quotient.mk _ (p : S K) := by
  let : Algebra (A K) (S K) := MvPowerSeries.instAlgebra
  change (f.algEquivQuotientWeierstrassDistinguished hf)
    (Ideal.Quotient.mk (Ideal.span {P f hf}) p) = _
  simp [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient,
    Polynomial.IsDistinguishedAt.algEquivQuotient_apply, Polynomial.coeToPowerSeries.algHom_apply]

private lemma rootQuot_mod :
    rootQuot f hf (AdjoinRoot.mk (P f hf) (g %ʷ f)) = Ideal.Quotient.mk _ g := by
  rw [rootQuot_mk]
  have he := congrArg (Ideal.Quotient.mk (Ideal.span {f}))
    (g.eq_mul_weierstrassDiv_add_weierstrassMod hf)
  simpa using he.symm

private lemma mul_injective (h : IsRelPrime f g) :
    Function.Injective (fun t => AdjoinRoot.mk (P f hf) (g %ʷ f) * t) := by
  have key (t : AdjoinRoot (P f hf)) :
      AdjoinRoot.mk (P f hf) (g %ʷ f) * t = 0 → t = 0 := by
    intro ht
    apply (rootQuot f hf).injective
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (rootQuot f hf t)
    have hz := congrArg (rootQuot f hf) ht
    rw [map_mul, rootQuot_mod, ← hs, ← map_mul, map_zero, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hz
    have hs' := h.dvd_of_dvd_mul_left hz
    rw [← hs, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hs'
  intro a b hab
  apply sub_eq_zero.mp
  apply key
  rw [mul_sub, sub_eq_zero]
  exact hab

private lemma matrix_det_ne_zero (h : IsRelPrime f g) :
    (weierstrassMulMatrix f g hf).det ≠ 0 := by
  let T := Algebra.lmul (A K) _ (AdjoinRoot.mk (P f hf) (g %ʷ f))
  change (LinearMap.toMatrix (fb f hf) (fb f hf) T).det ≠ 0
  rw [LinearMap.det_toMatrix]
  let := Module.Free.of_basis (fb f hf)
  let := Module.Finite.of_basis (fb f hf)
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  exact mul_injective f g hf h

private lemma rootQuot_scalar (a : A K) :
    rootQuot f hf (algebraMap (A K) (AdjoinRoot (P f hf)) a) =
      Ideal.Quotient.mk (Ideal.span {f}) (PowerSeries.C a) := by
  rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.of, RingHom.comp_apply, rootQuot_mk, Polynomial.coe_C]

private lemma ideal_iff_matrix (n : ℕ) :
    (PowerSeries.C (PowerSeries.X : A K)) ^ n ∈ Ideal.span {f, g} ↔
      ∃ N : Matrix (Fin (P f hf).natDegree) (Fin (P f hf).natDegree) (A K),
        weierstrassMulMatrix f g hf * N = (PowerSeries.X : A K) ^ n • 1 := by
  let x : S K := PowerSeries.C (PowerSeries.X : A K)
  let a : A K := PowerSeries.X ^ n
  let T := AdjoinRoot.mk (P f hf) (g %ʷ f)
  let E : AdjoinRoot (P f hf) →ₐ[A K]
      Matrix (Fin (P f hf).natDegree) (Fin (P f hf).natDegree) (A K) :=
    Algebra.leftMulMatrix (fb f hf)
  let e := rootQuot f hf
  have hs : e (algebraMap (A K) (AdjoinRoot (P f hf)) a) =
      Ideal.Quotient.mk (Ideal.span {f}) (x ^ n) := by
    rw [rootQuot_scalar, map_pow]
  have ht : e T = Ideal.Quotient.mk (Ideal.span {f}) g := rootQuot_mod f g hf
  change x ^ n ∈ Ideal.span {f, g} ↔ ∃ N, E T * N = a • 1
  constructor
  · intro h
    obtain ⟨u,v, huv⟩ := Ideal.mem_span_pair.mp h
    let z := e.symm (Ideal.Quotient.mk (Ideal.span {f}) v)
    have hh : T * z = algebraMap (A K) (AdjoinRoot (P f hf)) a := by
      apply e.injective
      have hq : Ideal.Quotient.mk (Ideal.span {f}) f = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
      rw [map_mul, hs, ht, RingEquiv.apply_symm_apply, ← map_mul, ← huv]
      simp [hq, mul_comm]
    refine ⟨E z, ?_⟩
    rw [← map_mul, hh, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨N, hN⟩
    let L := N.toLin (fb f hf) (fb f hf)
    have hlin : (Algebra.lmul (A K) _ T).comp L =
        a • LinearMap.id := by
      apply (LinearMap.toMatrix (fb f hf) (fb f hf)).injective
      rw [LinearMap.toMatrix_comp _ (fb f hf), map_smul, LinearMap.toMatrix_id]
      change E T * LinearMap.toMatrix (fb f hf) (fb f hf)
        (N.toLin (fb f hf) (fb f hf)) = a • 1
      rw [LinearMap.toMatrix_toLin]
      exact hN
    have he : T * L 1 = algebraMap (A K) (AdjoinRoot (P f hf)) a := by
      have hh := LinearMap.congr_fun hlin 1
      simpa [Algebra.smul_def] using hh
    obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (e (L 1))
    have hh := congrArg e he
    rw [map_mul, ht, hs, ← hv, ← map_mul, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem] at hh
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp hh
    exact Ideal.mem_span_pair.mpr ⟨-u,v,by linear_combination -hu⟩

private lemma associated_order {a b : A K} (h : Associated a b) :
    a.order = b.order := by
  obtain ⟨u, rfl⟩ := h
  rw [PowerSeries.order_mul, PowerSeries.order_zero_of_unit u.isUnit, add_zero]

private lemma matrix_resultant_order (hg : g.map (IsLocalRing.residue (A K)) ≠ 0) :
    (weierstrassMulMatrix f g hf).det.order =
      ((P f hf).resultant (P g hg)).order := by
  let E := Algebra.leftMulMatrix (fb f hf)
  let Q := AdjoinRoot.mk (P f hf)
  let z := (rootQuot f hf).symm (Ideal.Quotient.mk (Ideal.span {f}) (g.weierstrassUnit hg))
  have hz : IsUnit z :=
    ((g.isUnit_weierstrassUnit hg).map (Ideal.Quotient.mk (Ideal.span {f}))).map
      (rootQuot f hf).symm.toRingHom
  have hmul : Q (g %ʷ f) = Q (P g hg) * z := by
    apply (rootQuot f hf).injective
    rw [rootQuot_mod, map_mul, rootQuot_mk, RingEquiv.apply_symm_apply, ← map_mul,
      ← g.eq_weierstrassDistinguished_mul_weierstrassUnit hg]
  have hdet : (weierstrassMulMatrix f g hf).det = (E (Q (P g hg))).det * (E z).det := by
    change (E (Q (g %ʷ f))).det = _
    rw [hmul, map_mul, Matrix.det_mul]
  have hu : IsUnit (E z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hz.map E.toMonoidHom)
  rw [hdet, PowerSeries.order_mul, PowerSeries.order_zero_of_unit hu, add_zero]
  exact associated_order (mo_resultant_mul
    (f.isDistinguishedAt_weierstrassDistinguished hf).monic (P g hg))

private lemma WDquad (a : A K) (ha : a ∈ IsLocalRing.maximalIdeal (A K))
    (h : ((PowerSeries.X : S K) ^ 2 + PowerSeries.C a).map
      (IsLocalRing.residue (A K)) ≠ 0) :
    ((PowerSeries.X : S K) ^ 2 + PowerSeries.C a).weierstrassDistinguished h =
      (Polynomial.X ^ 2 + Polynomial.C a : Polynomial (A K)) := by
  let p : Polynomial (A K) := Polynomial.X ^ 2 + Polynomial.C a
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,
      Polynomial.natDegree_pow, Polynomial.natDegree_X]
    simp
  have hd : p.IsDistinguishedAt (IsLocalRing.maximalIdeal (A K)) := by
    constructor
    · constructor
      intro i hi
      rw [hdeg] at hi
      interval_cases i <;>
        simp [p, Polynomial.coeff_X_pow, ha]
    · rw [Polynomial.Monic, ← Polynomial.coeff_natDegree, hdeg]
      simp [p, Polynomial.coeff_X_pow]
  have H : ((PowerSeries.X : S K) ^ 2 + PowerSeries.C a).IsWeierstrassFactorization p 1 :=
    ⟨hd, isUnit_one, by simp [p]⟩
  exact (H.unique h).1.symm

private lemma strict_example (K : Type) [Field K] :
    ∃ (f g : S K) (hf : f.map (IsLocalRing.residue (A K)) ≠ 0)
      (hg : g.map (IsLocalRing.residue (A K)) ≠ 0), IsRelPrime f g ∧
      idealXOrder f g hf < ((P f hf).resultant (P g hg)).order.toNat := by
  let y : S K := PowerSeries.X
  let x : A K := PowerSeries.X
  let f := y ^ 2
  let g := f + PowerSeries.C x
  have hx : x ∈ IsLocalRing.maximalIdeal (A K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  have hz : IsLocalRing.residue (A K) x = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr hx
  have hf : f.map (IsLocalRing.residue (A K)) ≠ 0 := by
    simp [f, y, PowerSeries.X_ne_zero]
  have hg : g.map (IsLocalRing.residue (A K)) ≠ 0 := by
    simp [g, f, y, hz, PowerSeries.X_ne_zero]
  have hr : IsRelPrime f g := by
    have hy : IsRelPrime y g := by
      apply (PowerSeries.X_prime (R := A K)).irreducible.isRelPrime_iff_not_dvd.mpr
      rintro ⟨b,hb⟩
      have h0 := congrArg PowerSeries.constantCoeff hb
      simp [g, f, y, x, PowerSeries.X_ne_zero] at h0
    exact hy.pow_left
  have hpf : P f hf = Polynomial.X ^ 2 := by
    have h := WDquad (0 : A K) (Ideal.zero_mem _) (by simp [PowerSeries.X_ne_zero])
    simpa [f, y, P] using h
  have hpg : P g hg = Polynomial.X ^ 2 + Polynomial.C x := WDquad x hx hg
  refine ⟨f, g, hf, hg, hr, ?_⟩
  have hm : (PowerSeries.C x) ^ 1 ∈ Ideal.span {f, g} := by
    apply Ideal.mem_span_pair.mpr
    exact ⟨-1, 1, by simp [g]⟩
  have hb := (ideal_iff_matrix f g hf 1).mp hm
  have hc := (mo_cramer (weierstrassMulMatrix f g hf) (matrix_det_ne_zero f g hf hr) 1).mp hb
  change idealXOrder f g hf ≤ 1 at hc
  have hres : ((P f hf).resultant (P g hg)).order.toNat = 2 := by
    rw [hpf, hpg]
    have he : (Polynomial.X ^ 2 : Polynomial (A K)).natDegree = 2 := by simp
    rw [he, Polynomial.resultant_X_pow_left _ _ _ le_rfl]
    simp [x, Polynomial.coeff_X_pow, PowerSeries.order_X_pow]
  omega

end OMA.S_mo_193556

open OMA.S_mo_193556

theorem OMA.solution : type_of% @OMA.S_mo_193556.main := by
  refine ⟨fun K _ f g h => regular_or f g h, ?_, strict_example⟩
  intro K _ f g hf h
  have hd := matrix_det_ne_zero f g hf h
  refine ⟨hd, Nat.sub_le _ _, ?_, matrix_resultant_order f g hf⟩
  intro n
  exact (ideal_iff_matrix f g hf n).trans (mo_cramer _ hd n)

