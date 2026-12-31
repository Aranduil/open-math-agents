import OMAStatements.S_mo_43230

noncomputable section
namespace CurveDescent
universe u
section AlgebraSide
open Polynomial Module
open scoped WithZero TensorProduct
variable {K L E : Type u} [Field K] [Field L] [Field E]

private lemma contract (v : Valuation E ℤᵐ⁰) (D : Derivation ℤ E E)
    (t : E) (ht : v t < 1) (ht₀ : t ≠ 0) (dt : D t = 0)
    (hc : ∀ n : ℕ, n ≠ 0 → v (n : E) = 1)
    (hr : ∀ y, v y = 1 → ∃ a, v (y - a) < 1 ∧ v (D a) ≤ 1)
    (hb : ∃ c, ∀ y, v y ≤ 1 → v (D y) ≤ c) :
    ∀ x, v (D x) ≤ v x := by
  have vt := (Valuation.ne_zero_iff v).mpr ht₀
  obtain ⟨n, hn⟩ : ∃ n : ℕ, WithZero.log (v t) = -↑(n+1 : ℕ) := by
    have h := (WithZero.log_lt_log vt one_ne_zero).mpr ht
    rw [WithZero.log_one] at h
    exact ⟨(-WithZero.log (v t) - 1).toNat, by omega⟩
  have normalize (x : E) (hx : x ≠ 0) :
      ∃ y, v y = 1 ∧ v (D y) * v x = v (D x) := by
    let m := WithZero.log (v x)
    have vx := (Valuation.ne_zero_iff v).mpr hx
    have eq : v (x ^ (n+1) * t ^ m) = 1 := by
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff v).mpr (by simp [hx, zpow_ne_zero _ ht₀])),
        map_mul, map_pow, map_zpow₀, WithZero.log_mul (pow_ne_zero _ vx) (zpow_ne_zero _ vt),
        WithZero.log_pow, WithZero.log_zpow, hn, nsmul_eq_mul, zsmul_eq_mul]
      unfold m
      ring_nf
      simp
    refine ⟨_, eq, ?_⟩
    rw [D.leibniz, D.leibniz_zpow, dt, smul_zero, smul_zero, smul_zero, zero_add,
      D.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, hc _ (Nat.succ_ne_zero _), one_mul, map_mul]
    rw [map_mul, pow_succ, map_mul] at eq
    calc
      _ = (v (x ^ n) * v x * v (t ^ m)) * v (D x) := by ac_rfl
      _ = _ := by rw [eq, one_mul]
  obtain ⟨c, hc'⟩ := hb
  intro x
  by_contra! h
  have hx : x ≠ 0 := by rintro rfl; simp at h
  obtain ⟨y, hy, dy⟩ := normalize x hx
  rw [← dy] at h
  have h1 : 1 < v (D y) := lt_of_mul_lt_mul_right ((one_mul _).trans_lt h) zero_le
  have grow (k : ℕ) : ∃ z, v z = 1 ∧ 1 < v (D z) ∧ (k : ℤ) < WithZero.log (v (D z)) := by
    induction k with
    | zero =>
      exact ⟨y, hy, h1, by simpa using (WithZero.log_lt_log one_ne_zero
        (ne_of_gt (zero_lt_one.trans h1))).mpr h1⟩
    | succ k ih =>
      obtain ⟨u, hu, du, hku⟩ := ih
      obtain ⟨a, ha, da⟩ := hr u hu
      have hne : u - a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact du.not_ge da)
      obtain ⟨z, hz, dz⟩ := normalize (u - a) hne
      rw [map_sub D, v.map_sub_eq_of_lt_left (da.trans_lt du)] at dz
      have lt : v (D u) < v (D z) := by
        have hzpos := pos_of_mul_pos_left (dz.symm ▸ zero_lt_one.trans du : 0 < v (D z) * v (u-a)) zero_le
        exact dz.symm.trans_lt (mul_lt_of_lt_one_right hzpos ha)
      exact ⟨z, hz, du.trans lt, by
        have := (WithZero.log_lt_log (ne_of_gt (zero_lt_one.trans du))
          (ne_of_gt (zero_lt_one.trans (du.trans lt)))).mpr lt
        omega⟩
  obtain ⟨z, hz, dz, hlog⟩ := grow (WithZero.log c).toNat
  have le := hc' z hz.le
  have := (WithZero.log_le_log (ne_of_gt (zero_lt_one.trans dz))
    (ne_of_gt ((zero_lt_one.trans dz).trans_le le))).mpr le
  omega

section Pole
open IsDedekindDomain
variable {S : Type u} [CommRing S] [IsDedekindDomain S] [Algebra S E] [IsFractionRing S E]
    [Algebra L S] [Algebra L E] [IsScalarTower L S E]
    [Algebra.FiniteType L S] [IsAlgClosed L] [CharZero L]

private lemma const_val (v : Valuation E ℤᵐ⁰)
    (hv : ∀ a : L, v (algebraMap L E a) ≤ 1) (a : L) (ha : a ≠ 0) :
    v (algebraMap L E a) = 1 := by
  have h := hv a⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by exact (Valuation.pos_iff _).mpr (by simp [ha]))] at h
  exact le_antisymm (hv a) h

include L in
private lemma pole (p : HeightOneSpectrum S) (D : Derivation ℤ E E)
    (dc : ∀ a : L, ∃ b : L, D (algebraMap L E a) = algebraMap L E b)
    (t : E) (ht : p.valuation E t < 1) (ht₀ : t ≠ 0) (dt : D t = 0) :
    ∀ x, p.valuation E (D x) ≤ p.valuation E x := by
  let v := p.valuation E
  let f := algebraMap S E
  have hv (a : L) : v (algebraMap L E a) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply L S E]
    exact p.valuation_le_one _
  have hd (a : L) : v (D (algebraMap L E a)) ≤ 1 := by
    obtain ⟨b, h⟩ := dc a
    rw [h]
    exact hv b
  apply contract v D t ht ht₀ dt
  · intro n hn
    simpa using const_val v hv (n : L) (by exact_mod_cast hn)
  · intro y hy
    obtain ⟨a, d, had⟩ := p.exists_primeCompl_mul_eq_of_integer y hy.le
    have hq : v (f d) = 1 := p.valuation_eq_one_iff_notMem.mpr d.property
    letI := Ideal.Quotient.field p.asIdeal
    have := finite_of_finite_type_of_isJacobsonRing L (S ⧸ p.asIdeal)
    have sur : Function.Surjective (algebraMap L (S ⧸ p.asIdeal)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral.2
    obtain ⟨c, hc⟩ := sur (Ideal.Quotient.mk p.asIdeal a / Ideal.Quotient.mk p.asIdeal d.val)
    rw [IsScalarTower.algebraMap_apply L S (S ⧸ p.asIdeal), eq_div_iff
      (mt Ideal.Quotient.eq_zero_iff_mem.mp d.property)] at hc
    have hmem : a - algebraMap L S c * d.val ∈ p.asIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, sub_eq_zero]; exact hc.symm)
    refine ⟨_, ?_, hd c⟩
    rw [← mul_one (v _), ← hq, ← map_mul, sub_mul, had,
      IsScalarTower.algebraMap_apply L S E]
    rw [hq]
    simpa [map_sub, map_mul, f, v] using (p.valuation_lt_one_iff_mem (K := E) _).mpr hmem
  · obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := L) (A := S)
    obtain ⟨c, hc⟩ := (s.finite_toSet.image (fun x ↦ v (D (f x)))).bddAbove
    have h (a : S) : v (D (f a)) ≤ max c 1 := by
      induction (show a ∈ Algebra.adjoin L (s : Set S) by rw [hs]; trivial) using Algebra.adjoin_induction with
      | mem x hx => exact (hc ⟨x, hx, rfl⟩).trans (le_max_left ..)
      | algebraMap x => exact (IsScalarTower.algebraMap_apply L S E x ▸ hd x : v (D (f (algebraMap L S x))) ≤ 1).trans (le_max_right ..)
      | add x y _ _ hx hy => rw [map_add, map_add]; exact v.map_add_le hx hy
      | mul x y _ _ hx hy =>
        rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
        apply v.map_add_le <;> rw [map_mul]
        · exact (mul_le_of_le_one_left zero_le (p.valuation_le_one x)).trans hy
        · exact (mul_le_of_le_one_left zero_le (p.valuation_le_one y)).trans hx
    refine ⟨max c 1, fun y hy ↦ ?_⟩
    obtain ⟨a, d, had⟩ := p.exists_primeCompl_mul_eq_of_integer y hy
    have hq : v (f d) = 1 := p.valuation_eq_one_iff_notMem.mpr d.property
    have e := congrArg D had
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_comm, ← eq_sub_iff_add_eq] at e
    rw [← one_mul (v (D y)), ← hq, ← map_mul, e, hq]
    exact v.map_sub_le (h a) (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le hy).trans (h d))
end Pole

private lemma infinity (L F E : Type u) [Field L] [IsAlgClosed L] [CharZero L]
    [Field F] [Field E] [Algebra L[X] F] [IsFractionRing L[X] F]
    [Algebra L E] [Algebra L[X] E] [IsScalarTower L L[X] E]
    [Algebra F E] [IsScalarTower L[X] F E] [FiniteDimensional F E] :
    ∃ v : Valuation E ℤᵐ⁰, (∀ a : L, v (algebraMap L E a) ≤ 1) ∧
      v (algebraMap L[X] E X) < 1 ∧
      ∀ D : Derivation ℤ E E, (∀ a : L, ∃ b : L, D (algebraMap L E a) = algebraMap L E b) →
        D (algebraMap L[X] E X) = 0 → ∀ x, v (D x) ≤ v x := by
  haveI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective L[X] F)
  let S := integralClosure L[X] E
  haveI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain L[X] F E S
  haveI : IsFractionRing S E := IsIntegralClosure.isFractionRing_of_finite_extension L[X] F E S
  haveI : Module.Finite L[X] S := IsIntegralClosure.finite L[X] F E S
  letI : Algebra L S := ((algebraMap L[X] S).comp (algebraMap L L[X])).toAlgebra
  haveI : IsScalarTower L L[X] S := .of_algebraMap_eq' rfl
  haveI : IsScalarTower L S E := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply L L[X] E, IsScalarTower.algebraMap_apply L L[X] S,
      IsScalarTower.algebraMap_apply L[X] S E]
  haveI : Algebra.FiniteType L S := Algebra.FiniteType.trans (S := L[X]) inferInstance inferInstance
  have inj : Function.Injective (algebraMap L[X] E) := by
    rw [IsScalarTower.algebraMap_eq L[X] F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective L[X] F)
  have h0 := (map_ne_zero_iff _ inj).mpr (X_ne_zero (R := L))
  haveI : (Ideal.span {(X : L[X])}).IsMaximal := (Ideal.irreducible_iff_isMaximal_span_singleton X_ne_zero).mp irreducible_X
  obtain ⟨P, hP, hm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S) (Ideal.span {(X : L[X])})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (show Function.Injective (algebraMap L[X] S) from fun a b h ↦ inj (by rw [IsScalarTower.algebraMap_apply L[X] S E, IsScalarTower.algebraMap_apply L[X] S E b,h]))]; exact bot_le)
  have hp : algebraMap L[X] S X ∈ P := (Ideal.mem_comap).mp (hm.symm ▸ Ideal.mem_span_singleton_self X)
  have hn : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hp
    exact h0 (by rw [IsScalarTower.algebraMap_apply L[X] S E, hp, map_zero])
  let p : IsDedekindDomain.HeightOneSpectrum S := ⟨P, hP.isPrime, hn⟩
  have ht : p.valuation E (algebraMap L[X] E X) < 1 := by
    rw [IsScalarTower.algebraMap_apply L[X] S E]
    exact (p.valuation_lt_one_iff_mem _).mpr hp
  refine ⟨p.valuation E, ?_, ht, fun D dc dt ↦ pole p D dc _ ht h0 dt⟩
  intro a
  rw [IsScalarTower.algebraMap_apply L S E]
  exact p.valuation_le_one _
section Jets
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
open TrivSqZeroExt

private def jet (f : A →+* B) (d : A → B)
    (ha : ∀ x y, d (x + y) = d x + d y)
    (hm : ∀ x y, d (x * y) = f x * d y + f y * d x) :
    A →+* TrivSqZeroExt B B where
  toFun x := (f x, d x)
  map_zero' := by
    have h := ha 0 0
    rw [add_zero, left_eq_add] at h
    exact Prod.ext (map_zero f) h
  map_one' := by
    have h := hm 1 1
    rw [one_mul, map_one, one_mul, left_eq_add] at h
    exact Prod.ext (map_one f) h
  map_add' x y := Prod.ext (map_add f x y) (ha x y)
  map_mul' x y := Prod.ext (map_mul f x y) ((hm x y).trans (by
    change _ = f x * d y + d x * f y
    rw [mul_comm (d x)]))

private def tangent (f : A →+* TrivSqZeroExt A A) (h : ∀ x, (f x).fst = x) :
    Derivation ℤ A A :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ (f x).snd
      map_zero' := by simp
      map_add' := by simp }) (by
        intro x y
        change (f (x*y)).snd = x * (f y).snd + y * (f x).snd
        rw [map_mul, snd_mul, h, h]
        change _ + (f x).snd * y = _
        rw [mul_comm _ y, smul_eq_mul])

private lemma extendD [Algebra R A] [Algebra.FormallySmooth R A] (d : Derivation ℤ R R) :
    ∃ D : Derivation ℤ A A, ∀ x, D (algebraMap R A x) = algebraMap R A (d x) := by
  let j := jet (algebraMap R A) (fun x ↦ algebraMap R A (d x))
    (by simp) (by simp [Derivation.leibniz])
  letI := j.toAlgebra
  let g : TrivSqZeroExt A A →ₐ[R] A :=
    { (fstHom A A A).toRingHom with commutes' := fun _ ↦ rfl }
  have sur : Function.Surjective g := fun a ↦ ⟨(a,0),rfl⟩
  have nil : IsNilpotent (RingHom.ker g.toRingHom) := ⟨2, kerIdeal_sq A A⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R A) g sur nil
  exact ⟨tangent f.toRingHom (Algebra.FormallySmooth.liftOfSurjective_apply _ g sur nil),
    fun x ↦ congrArg TrivSqZeroExt.snd (f.commutes x)⟩

private lemma agreeD [Algebra R A] [Algebra.FormallyUnramified R A]
    (f : A →+* B) (d : Derivation ℤ A A) (D : Derivation ℤ B B)
    (h : ∀ r, f (d (algebraMap R A r)) = D (f (algebraMap R A r))) :
    ∀ a, f (d a) = D (f a) := by
  let j := jet f (fun a ↦ f (d a)) (by simp) (by simp [Derivation.leibniz])
  let k := jet f (fun a ↦ D (f a)) (by simp) (by simp [Derivation.leibniz])
  letI := (j.comp (algebraMap R A)).toAlgebra
  let j' : A →ₐ[R] TrivSqZeroExt B B := ⟨j, fun _ ↦ rfl⟩
  let k' : A →ₐ[R] TrivSqZeroExt B B := ⟨k, fun r ↦ Prod.ext rfl (h r).symm⟩
  have he : j' = k' := Algebra.FormallyUnramified.ext' (fstHom B B B).toRingHom
    ⟨2, kerIdeal_sq B B⟩ j' k' (fun _ ↦ rfl)
  exact fun a ↦ congrArg TrivSqZeroExt.snd (DFunLike.congr_fun he a)

private lemma smooth_field (K L : Type u) [Field K] [Field L] [CharZero K] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

private lemma detect [Algebra K L] [CharZero K] [IsAlgClosed K] (x : L)
    (h : ∀ d : Derivation ℤ L L, (∀ a : K, d (algebraMap K L a) = 0) → d x = 0) :
    x ∈ Set.range (algebraMap K L) := by
  by_cases ha : IsAlgebraic K x
  · let y : integralClosure K L := ⟨x,ha.isIntegral⟩
    obtain ⟨a, he⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2 y
    exact ⟨a, congrArg Subtype.val he⟩
  have hinj : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom := transcendental_iff_injective.mp ha
  letI := (aeval x : K[X] →ₐ[K] L).toRingHom.toAlgebra
  let F := FractionRing K[X]
  letI : Algebra F L := (IsFractionRing.lift (K := F) hinj).toAlgebra
  haveI : IsScalarTower K[X] F L := .of_algebraMap_eq fun a ↦
    (IsFractionRing.lift_algebraMap hinj a).symm
  haveI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective K[X] F)
  haveI : Algebra.FormallySmooth K[X] F := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors K[X])
  haveI := smooth_field F L
  haveI := Algebra.FormallySmooth.comp K[X] F L
  obtain ⟨D, hd⟩ := extendD (A := L) (derivative'.restrictScalars ℤ : Derivation ℤ K[X] K[X])
  change ∀ p : K[X], D (aeval x p) = aeval x (derivative p) at hd
  have hx := h D (fun a ↦ by simpa using hd (C a))
  have hh := hd X
  simp [hx] at hh

end Jets


section Points
variable {A T B : Type u} [CommRing A] [CommRing T] [CommRing B]
    [Algebra K L] [Algebra K A] [Algebra K T] [Algebra L T] [Algebra A T]
    [IsScalarTower K L T] [IsScalarTower K A T] [Algebra.IsPushout K L A T]
    [Algebra L B] [Algebra T B] [IsScalarTower L T B]

private lemma kpoints (K : Type u) [Field K] [IsAlgClosed K] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] (a : A)
    (h : ∀ f : A →ₐ[K] K, f a = 0) : a = 0 := by
  have hj := isJacobsonRing_of_finiteType (A := K) (B := A)
  rw [← Ideal.mem_bot, ← isJacobsonRing_iff_prime_eq.mp hj _ (Ideal.isPrime_bot (α := A)),
    Ideal.jacobson, Ideal.mem_sInf]
  intro m hm
  have : m.IsMaximal := hm.2
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact Ideal.Quotient.eq_zero_iff_mem.mp <| e.symm.injective <| by
    rw [map_zero]; exact h (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m))

private lemma separate_tensor {V W : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module L W] (g : V → W)
    {ι : Type u} (p : ι → W →ₗ[L] L)
    (hc : ∀ i x, p i (g x) ∈ Set.range (algebraMap K L))
    (hs : ∀ x, (∀ i, p i (g x) = 0) → x = 0)
    (f : L ⊗[K] V →ₗ[L] W) (hf : ∀ l x, f (l ⊗ₜ x) = l • g x)
    (y : L ⊗[K] V) (hy : ∀ i, p i (f y) = 0) : y = 0 := by
  classical
  let b := Module.Free.chooseBasis K L
  obtain ⟨r, rfl⟩ := TensorProduct.eq_repr_basis_left b y
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i hi
  suffices r i = 0 by rw [this, TensorProduct.tmul_zero]
  apply hs
  intro j
  choose c hc' using hc j
  have he := hy j
  rw [Finsupp.sum, map_sum, map_sum] at he
  have he' : ∑ a ∈ r.support, c (r a) • b a = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) he
    rw [hf, map_smul, ← hc', Algebra.smul_def, smul_eq_mul, mul_comm]
  rw [← hc', (linearIndependent_iff'.mp b.linearIndependent _ _ he' i hi), map_zero]

private lemma flatpoints [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]
    (y : T) (h : ∀ p : T →ₐ[L] L, (∀ a : A, p (algebraMap A T a) ∈
      Set.range (algebraMap K L)) → p y = 0) : y = 0 := by
  let q (i : A →ₐ[K] K) : T →ₐ[K] L :=
    Algebra.pushoutDesc T (AlgHom.id K L) ((Algebra.ofId K L).comp i) (fun _ _ ↦ mul_comm ..)
  let p (i : A →ₐ[K] K) : T →ₐ[L] L :=
    ⟨(q i).toRingHom, fun l ↦ by
        change q i (algebraMap L T l) = l
        simp [q]⟩
  have hp (i) (a : A) : p i (algebraMap A T a) = algebraMap K L (i a) :=
    Algebra.pushoutDesc_right T (AlgHom.id K L) ((Algebra.ofId K L).comp i) (fun _ _ ↦ mul_comm ..) a
  let e := Algebra.IsPushout.equiv K L A T
  obtain ⟨z, rfl⟩ := e.surjective y
  have hc (i a) : (p i).toLinearMap (algebraMap A T a) ∈ Set.range (algebraMap K L) :=
    ⟨_, (hp i a).symm⟩
  have hz := separate_tensor (algebraMap A T) (fun i ↦ (p i).toLinearMap) hc
    (fun a ha ↦ kpoints K a (fun i ↦ (algebraMap K L).injective (by
      rw [← hp, map_zero]; exact ha i))) e.toLinearMap
    (fun l a ↦ by simp [e, Algebra.IsPushout.equiv_tmul, Algebra.smul_def]) z
    (fun i ↦ h (p i) (hc i))
  exact hz ▸ map_zero e

private lemma etpoints [IsAlgClosed L] [Module.Finite T B] [Module.Projective T B]
    [Algebra.FormallyEtale T B] (p : T →ₐ[L] L) (x : B)
    (h : ∀ q : B →ₐ[L] L, (∀ t, q (algebraMap T B t) = p t) → q x = 0)
    (f : B →ₗ[T] T) : p (f x) = 0 := by
  letI := p.toRingHom.toAlgebra
  let U := L ⊗[T] B
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed L U
  have hx : (1 : L) ⊗ₜ[T] x = 0 := by
    apply e.injective
    rw [map_zero]
    ext i
    let r := ((Pi.evalRingHom _ i).comp e.toRingHom).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[T] U).toRingHom
    have hr (t : T) : r (algebraMap T B t) = p t := by
      change e ((1 : L) ⊗ₜ[T] algebraMap T B t) i = p t
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      exact congrFun (e.commutes (p t)) i
    let q : B →ₐ[L] L := ⟨r, fun l ↦ by
      change r (algebraMap L B l) = l
      rw [IsScalarTower.algebraMap_apply L T B, hr, p.commutes]; rfl⟩
    exact h q hr
  have hm := congrArg (((Algebra.linearMap T L).comp f).liftBaseChange L) hx
  rw [LinearMap.liftBaseChange_one_tmul, map_zero] at hm
  exact hm

end Points
section Forms
variable {B : Type u} [CommRing B] [Algebra K L] [Algebra L B] [Algebra K B]
    [IsScalarTower K L B] {ι : Type u}

private lemma basis_of_separating {V : Type u} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (f : ι → V →ₗ[L] L)
    (sep : ∀ x, (∀ i, f i x = 0) → x = 0) :
    ∃ (J : Type u) (_ : Fintype J) (b : Basis J L V) (a : J → ι),
      ∀ x j, b.repr x j = f (a j) x := by
  classical
  have sp : Submodule.span L (Set.range f) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    obtain ⟨i, hi⟩ := not_forall.mp (mt (sep x) hx)
    exact ⟨_, ⟨i,rfl⟩,hi⟩
  obtain ⟨J,a,_,hs,hi⟩ := exists_linearIndependent' L f
  let b : Basis J L (Dual L V) := Basis.mk hi (by rw [hs, sp])
  letI : Fintype J := by have := Module.Finite.finite_basis b; exact Fintype.ofFinite J
  exact ⟨J, inferInstance, b.dualBasis.map (Module.evalEquiv L V).symm, a,
    fun x j ↦ by simp [b]⟩

private def locallyFiniteD (L B : Type u) [Field L] [CommRing B] [Algebra L B]
    (t : B) : Prop :=
  ∀ x : B, ∃ W : Submodule L B, FiniteDimensional L W ∧ x ∈ W ∧
    ∀ (d : Derivation ℤ L L) (D : Derivation ℤ B B), (∀ l, D (algebraMap L B l) = algebraMap L B (d l)) →
      D t = 0 → ∀ y ∈ W, D y ∈ W

private lemma form_of_locallyFiniteD [IsAlgClosed K] [CharZero K]
    (p : ι → B →ₐ[L] L) (sep : ∀ x, (∀ i, p i x = 0) → x = 0)
    (M : Subalgebra K B) (hm : ∀ x, x ∈ M ↔ ∀ i, p i x ∈ Set.range (algebraMap K L))
    (t : B) (hl : locallyFiniteD L B t)
    (hd : ∀ d : Derivation ℤ L L, (∀ k : K, d (algebraMap K L k) = 0) →
      ∃ D : Derivation ℤ B B, (∀ a, D (algebraMap L B a) = algebraMap L B (d a)) ∧
        D t = 0 ∧ ∀ i x, p i (D x) = d (p i x)) :
    Algebra.IsPushout K L M B := by
  classical
  let f : M →ₗ[K] B := M.val.toLinearMap
  have inj : Function.Injective (f.liftBaseChange L) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact separate_tensor f (fun i ↦ (p i).toLinearMap)
      (fun i y ↦ (hm y.val).mp y.property i)
      (fun y h ↦ Subtype.ext (sep y h)) _ (f.liftBaseChange_tmul L)
      x (fun i ↦ by rw [hx, map_zero])
  have sur : Function.Surjective (f.liftBaseChange L) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange]
    apply top_unique
    intro x _
    obtain ⟨W,hW,hx,stable⟩ := hl x
    obtain ⟨J,hJ,b,a,repr⟩ := basis_of_separating (fun i ↦ (p i).toLinearMap.comp W.subtype)
      (fun y h ↦ Subtype.ext (sep y h))
    have hb (j) : (b j).val ∈ M := by
      apply (hm _).mpr
      intro i
      apply detect
      intro d dc
      obtain ⟨D, hD, ht, hc⟩ := hd d dc
      have z : D (b j).val = 0 := by
        let y : W := ⟨_, stable d D hD ht _ (b j).property⟩
        suffices y = 0 from congrArg Subtype.val this
        apply b.repr.injective
        rw [map_zero]
        ext k
        rw [repr]
        change p (a k) (D (b j).val) = 0
        rw [hc, show p (a k) (b j).val = b.repr (b j) k from (repr _ _).symm,
          Basis.repr_self, Finsupp.single_apply]
        split <;> simp
      rw [← hc, z, map_zero]
    have eq := congrArg W.subtype (b.sum_repr (⟨x,hx⟩ : W))
    simp only [map_sum,map_smul,Submodule.subtype_apply] at eq
    rw [← eq]
    exact Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨_,hb j⟩,rfl⟩))
  exact ⟨IsBaseChange.of_equiv (LinearEquiv.ofBijective _ ⟨inj,sur⟩)
    (fun y ↦ show (f.liftBaseChange L) (1 ⊗ₜ y) = f y by simp)⟩
end Forms


section Generic
open scoped nonZeroDivisors
variable {R B : Type u} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing B] [Algebra R B] [Module.Finite R B] [IsReduced B]

private lemma generic_etale (R B : Type u) [CommRing R] [IsDomain R] [CharZero R]
    [CommRing B] [Algebra R B] [Module.Finite R B] [IsReduced B] :
    Algebra.FormallyEtale (FractionRing R) (FractionRing R ⊗[R] B) := by
  let F := FractionRing R
  let C := F ⊗[R] B
  letI : Algebra B C := Algebra.TensorProduct.rightAlgebra
  have : IsReduced C := isReduced_localizationPreserves (Algebra.algebraMapSubmonoid B R⁰) C inferInstance
  have : IsArtinianRing C := .of_finite F C
  letI (i : MaximalSpectrum C) : Field (C ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal
  apply (Algebra.FormallyEtale.iff_exists_algEquiv_prod F C).mpr
  exact ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi C).restrictScalars F, fun i ↦ by infer_instance⟩

private lemma generic_agree [Algebra R E] (inj : Function.Injective (algebraMap R E))
    (p : B →ₐ[R] E) (D : Derivation ℤ B B) (d : Derivation ℤ E E)
    (hd : ∀ a : R, p (D (algebraMap R B a)) = d (p (algebraMap R B a))) :
    ∀ b, p (D b) = d (p b) := by
  let F := FractionRing R
  let C := F ⊗[R] B
  letI : Algebra B C := Algebra.TensorProduct.rightAlgebra
  have := generic_etale R B
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) R⁰
  have := Algebra.FormallyEtale.comp R F C
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := C) (Algebra.algebraMapSubmonoid B R⁰)
  obtain ⟨D', hD'⟩ := extendD (A := C) D
  have hu : ∀ x : Algebra.algebraMapSubmonoid B R⁰, IsUnit (p.toRingHom x) := by
    rintro ⟨_,r,h,rfl⟩
    change IsUnit (p (algebraMap R B r))
    rw [p.commutes]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero h))
  let q : C →+* E := IsLocalization.lift hu
  have hq (b) : q (algebraMap B C b) = p b := IsLocalization.lift_eq hu b
  have ha : ∀ r : R, q (D' (algebraMap R C r)) = d (q (algebraMap R C r)) := by
    intro r
    rw [IsScalarTower.algebraMap_apply R B C, hD', hq, hq, hd]
  intro b
  have he := agreeD q D' d ha (algebraMap B C b)
  rwa [hD', hq, hq] at he

private lemma split_generic (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E]
    (inj : Function.Injective (algebraMap R E)) {I : Type u} (b : Basis I R B) :
    ∃ (J : Type u) (_ : Fintype J) (p : J → B →ₐ[R] E) (c : I → J → E),
      ∀ i y, algebraMap R E (b.repr y i) = ∑ j, c i j * p j y := by
  classical
  let F := FractionRing R
  letI : Algebra F E := (IsFractionRing.lift (K := F) inj).toAlgebra
  haveI : IsScalarTower R F E :=
    .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap (K := F) inj x).symm
  have := generic_etale R B
  let U := E ⊗[R] B
  letI : Algebra B U := Algebra.TensorProduct.rightAlgebra
  have : Algebra.FormallyEtale E U :=
    .of_equiv (Algebra.TensorProduct.cancelBaseChange R F E E B)
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed E U
  have : IsArtinianRing U := .of_finite E U
  let J := PrimeSpectrum U
  letI : Fintype J := Fintype.ofFinite J
  let p (i : J) : B →ₐ[R] E := ((Pi.evalAlgHom E (fun _ : J ↦ E) i).comp
    e.toAlgHom).restrictScalars R |>.comp Algebra.TensorProduct.includeRight
  let h := Algebra.IsPushout.out (R := R) (S := E) (R' := B) (S' := U)
  let f (i : I) := ((h.basis b).coord i).comp e.symm.toLinearMap
  refine ⟨J, inferInstance, p, fun i j ↦ f i (Pi.single j 1), fun i y ↦ ?_⟩
  have he := congrArg (f i) ((Pi.basisFun E J).sum_repr (e (algebraMap B U y)))
  rw [map_sum] at he
  calc
    _ = f i (e (algebraMap B U y)) := by
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply,
        AlgEquiv.symm_apply_apply, Basis.coord_apply]
      exact (h.basis_repr_comp_apply b y i).symm
    _ = _ := by
      rw [← he]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul, mul_comm]
      rfl

end Generic

section Bound
variable {B : Type u} [CommRing B] [Algebra L B] [Algebra L[X] B] [IsScalarTower L L[X] B]
    [IsReduced B] [Module.Finite L[X] B] [CharZero L] [IsAlgClosed L]
    {I J : Type u} [Fintype I] [Fintype J] [Algebra L E]

private lemma bounded_degree (v : Valuation E ℤᵐ⁰) [v.IsTrivialOn L] (x : E) (hx : 1 < v x)
    (c : ℤᵐ⁰) : ∃ n : ℕ, ∀ p : L[X], v (aeval x p) ≤ c → p ∈ degreeLT L n := by
  refine ⟨(WithZero.log c).toNat + 1, fun p hp ↦ ?_⟩
  by_cases hz : p = 0
  · rw [hz]; exact zero_mem _
  rw [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx hz] at hp
  have hx0 := zero_lt_one.trans hx
  have hl := (WithZero.log_lt_log one_ne_zero hx0.ne').mpr hx
  rw [WithZero.log_one] at hl
  have hh := (WithZero.log_le_log (pow_pos hx0 p.natDegree).ne'
    ((pow_pos hx0 _).trans_le hp).ne').mpr hp
  rw [WithZero.log_pow,nsmul_eq_mul] at hh
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hz]
  have := le_trans (le_mul_of_one_le_right (Int.natCast_nonneg p.natDegree)
    (show 1 ≤ WithZero.log (v x) by omega)) hh
  omega

private lemma locally_of_matrix (b : Basis I L[X] B)
    (v : Valuation E ℤᵐ⁰) (hv : ∀ a : L, v (algebraMap L E a) ≤ 1)
    (w : E) (hw : 1 < v w) (p : J → B →+* E) (c : I → J → E)
    (hp : ∀ j l, p j (algebraMap L B l) = algebraMap L E l)
    (eq : ∀ i y, aeval w (b.repr y i) = ∑ j, c i j * p j y)
    (hc : ∀ (d : Derivation ℤ L L) (D : Derivation ℤ B B),
      (∀ l, D (algebraMap L B l) = algebraMap L B (d l)) →
      D (algebraMap L[X] B X) = 0 → ∀ j y, v (p j (D y)) ≤ v (p j y)) :
    locallyFiniteD L B (algebraMap L[X] B X) := by
  classical
  haveI : v.IsTrivialOn L := ⟨const_val v hv⟩
  intro x
  obtain ⟨r, hr⟩ := (Set.finite_range (fun j ↦ v (p j x))).bddAbove
  obtain ⟨s, hs⟩ := (Set.finite_range (fun ij : I × J ↦ v (c ij.1 ij.2) * r)).bddAbove
  obtain ⟨n, hn⟩ := bounded_degree (L := L) v w hw s
  let W : Submodule L B :=
    { carrier := {y | ∀ j, v (p j y) ≤ r}
      zero_mem' := fun j ↦ by simp
      add_mem' := fun {y z} hy hz j ↦ by rw [map_add]; exact v.map_add_le (hy j) (hz j)
      smul_mem' := fun a y hy j ↦ by
        rw [Algebra.smul_def, map_mul, hp, map_mul]
        exact (mul_le_of_le_one_left zero_le (hv a)).trans (hy j) }
  refine ⟨W, ?_, fun j ↦ hr ⟨j,rfl⟩, fun d D hD ht y hy j ↦ (hc d D hD ht j y).trans (hy j)⟩
  have hd (i : I) (y : W) : b.repr y.val i ∈ degreeLT L n := by
    apply hn
    rw [eq]
    apply v.map_sum_le
    intro j _
    rw [map_mul]
    exact (mul_le_mul_right (y.property j) _).trans (hs ⟨(i,j),rfl⟩)
  let g : W →ₗ[L] I → degreeLT L n := LinearMap.pi fun i ↦
    (((b.coord i).restrictScalars L).comp W.subtype).codRestrict _ (hd i)
  apply Module.Finite.of_injective g
  intro x y h
  exact Subtype.ext (b.repr.injective (Finsupp.ext fun i ↦ congrArg Subtype.val (congrFun h i)))

omit [Module.Finite L[X] B] [IsReduced B] [CharZero L] [IsAlgClosed L] in
private lemma polynomialD (d : Derivation ℤ L L) (D : Derivation ℤ B B)
    (dc : ∀ l, D (algebraMap L B l) = algebraMap L B (d l))
    (dt : D (algebraMap L[X] B X) = 0) :
    letI : Differential L := ⟨d⟩
    ∀ a : L[X], D (algebraMap L[X] B a) = algebraMap L[X] B (Differential.mapCoeffs a) := by
  letI : Differential L := ⟨d⟩
  intro a
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial n a =>
    rw [Differential.mapCoeffs_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      map_mul, map_pow, D.leibniz, D.leibniz_pow, dt, smul_zero, smul_zero, smul_zero,
      zero_add, smul_eq_mul, map_mul, map_pow, mul_comm]
    have e (z : L) : algebraMap L[X] B (C z) = algebraMap L B z :=
      (IsScalarTower.algebraMap_apply L L[X] B z).symm
    rw [e, e, dc]
    rfl

end Bound

section Splitting
variable {B F : Type u} [CommRing B] [Algebra L B] [Algebra L[X] B] [IsScalarTower L L[X] B]
    [IsReduced B] [Module.Finite L[X] B] [CharZero L] [IsAlgClosed L]
    {I J : Type u} [Fintype I] [Fintype J] [Field F] [Algebra L E]

private lemma matrix_bound (b : Basis I L[X] B)
    (v : Valuation E ℤᵐ⁰) (hv : ∀ a : L, v (algebraMap L E a) ≤ 1)
    (w : E) (hw : 1 < v w) (p : J → B →+* E) (c : I → J → E)
    (hp : ∀ j a, p j (algebraMap L[X] B a) = aeval w a)
    (eq : ∀ i y, aeval w (b.repr y i) = ∑ j, c i j * p j y)
    (hd : ∀ d : Derivation ℤ L L, ∃ δ : Derivation ℤ E E,
      (∀ a, δ (algebraMap L E a) = algebraMap L E (d a)) ∧
      δ w = 0 ∧ ∀ z, v (δ z) ≤ v z) :
    locallyFiniteD L B (algebraMap L[X] B X) := by
  refine locally_of_matrix b v hv w hw p c ?_ eq ?_
  · intro j l
    rw [IsScalarTower.algebraMap_apply L L[X] B, hp]
    exact aeval_C _ _
  intro d D hD ht j y
  obtain ⟨δ, hδ, hw0, hcon⟩ := hd d
  letI : Algebra L[X] E := (aeval w : L[X] →ₐ[L] E).toRingHom.toAlgebra
  haveI : IsScalarTower L L[X] E := .of_algebraMap_eq (fun a ↦ (aeval_C w a).symm)
  haveI : v.IsTrivialOn L := ⟨const_val v hv⟩
  have inj : Function.Injective (algebraMap L[X] E) :=
    transcendental_iff_injective.mp (v.transcendental_of_ne_one L w
      (show w ≠ 0 by intro h; simp [h] at hw) hw.ne')
  let q : B →ₐ[L[X]] E := ⟨p j, hp j⟩
  have he (a : L[X]) : q (D (algebraMap L[X] B a)) = δ (q (algebraMap L[X] B a)) := by
    letI : Differential L := ⟨d⟩
    rw [polynomialD d D hD ht, q.commutes, q.commutes, polynomialD d δ hδ
      (by change δ (aeval w (X : L[X])) = 0; rw [aeval_X,hw0])]
  change v (q (D y)) ≤ v (q y)
  rw [generic_agree inj q D δ he]
  exact hcon _

private lemma at_infinity [Algebra L[X] F] [IsFractionRing L[X] F]
    [Algebra L[X] E] [IsScalarTower L L[X] E]
    [Algebra F E] [IsScalarTower L[X] F E] [FiniteDimensional F E]
    (b : Basis I L[X] B) (p : J → B →+* E) (c : I → J → E)
    (hp : ∀ j a, p j (algebraMap L[X] B a) = aeval (algebraMap L[X] E X)⁻¹ a)
    (eq : ∀ i y, aeval (algebraMap L[X] E X)⁻¹ (b.repr y i) = ∑ j, c i j * p j y) :
    locallyFiniteD L B (algebraMap L[X] B X) := by
  obtain ⟨v,hv,ht,hc⟩ := infinity L F E
  have hn : algebraMap L[X] E X ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply L[X] F E]
    exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr ((map_ne_zero_iff _ (IsFractionRing.injective L[X] F)).mpr X_ne_zero)
  refine matrix_bound b v hv _ ((v.val_lt_one_iff hn).mp ht) p c hp eq ?_
  intro d
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective L[X] F)
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors L[X])
  have := Algebra.FormallyEtale.of_isSeparable F E
  have := Algebra.FormallyEtale.comp L[X] F E
  letI : Differential L := ⟨d⟩
  obtain ⟨δ,hδ⟩ := extendD (A := E) (Differential.mapCoeffs (A := L))
  have hx : δ (algebraMap L[X] E X) = 0 := by
    rw [hδ]
    exact (congrArg (algebraMap L[X] E) (Differential.mapCoeffs_X (A := L))).trans (map_zero _)
  have hd (a : L) : δ (algebraMap L E a) = algebraMap L E (d a) := by
    rw [IsScalarTower.algebraMap_apply L L[X] E, hδ, IsScalarTower.algebraMap_apply L L[X] E]
    change algebraMap L[X] E (Differential.mapCoeffs (C a)) = _
    rw [Differential.mapCoeffs_C]
    rfl
  exact ⟨δ, hd, by rw [δ.leibniz_inv, hx, smul_zero], hc δ (fun a ↦ ⟨_,hd a⟩) hx⟩
end Splitting
section Lift
variable {B F : Type u} [CommRing B] [Algebra L B] [Algebra L[X] B] [IsScalarTower L L[X] B]
    [IsReduced B] [Module.Finite L[X] B] [CharZero L] [IsAlgClosed L]
    [Field F] [Algebra L F] [Algebra L[X] F] [IsScalarTower L L[X] F] [IsFractionRing L[X] F]

include F E in
private lemma finite_split [Algebra F E] [Algebra.IsAlgebraic F E] [Algebra L E]
    [IsScalarTower L F E] [IsAlgClosed E] {I : Type u} [Fintype I] (b : Basis I L[X] B) :
    locallyFiniteD L B (algebraMap L[X] B X) := by
  classical
  let t := algebraMap L[X] F X
  have ht : Transcendental L t := by
    apply transcendental_iff_injective.mpr
    have he (p : L[X]) : aeval t p = algebraMap L[X] F p := by
      simp only [t, aeval_algebraMap_apply, aeval_X_left_eq_map, Algebra.algebraMap_self,
        Polynomial.map_id]
    exact fun x y h ↦ IsFractionRing.injective L[X] F (by rwa [he,he] at h)
  let w := algebraMap F E t⁻¹
  have hw : Transcendental L w := by
    apply transcendental_iff_injective.mpr
    intro a a' h
    simp only [w, aeval_algebraMap_apply] at h
    exact (transcendental_iff_injective.mp (show Transcendental L t⁻¹ from fun h ↦
      ht (IsAlgebraic.inv_iff.mp h))) ((algebraMap F E).injective h)
  letI : Algebra L[X] E := (aeval w : L[X] →ₐ[L] E).toRingHom.toAlgebra
  obtain ⟨J,hJ,p,c,he⟩ := split_generic E
    (show Function.Injective (algebraMap L[X] E) from transcendental_iff_injective.mp hw) b
  let S := Set.range (fun ij : I × J ↦ p ij.2 (b ij.1)) ∪ Set.range (fun ij : I × J ↦ c ij.1 ij.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let H := IntermediateField.adjoin F S
  haveI : Finite S := hS.to_subtype
  haveI : FiniteDimensional F H := IntermediateField.finiteDimensional_adjoin fun _ _ ↦
    (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have hm (a : L[X]) : aeval w a ∈ H := by
    rw [show w = algebraMap F E t⁻¹ from rfl, aeval_algebraMap_apply]
    exact H.algebraMap_mem _
  have hp (j : J) (y : B) : p j y ∈ H := by
    rw [← b.sum_repr y, map_sum]
    apply H.sum_mem
    intro i _
    rw [Algebra.smul_def, map_mul, (p j).commutes]
    exact H.mul_mem (hm _) (IntermediateField.subset_adjoin F S (Or.inl ⟨(i,j),rfl⟩))
  let q (j : J) : B →+* H := (p j).toRingHom.codRestrict H.toSubring (hp j)
  let d (i : I) (j : J) : H := ⟨c i j, IntermediateField.subset_adjoin F S (Or.inr ⟨(i,j),rfl⟩)⟩
  letI : Algebra L[X] H := ((algebraMap F H).comp (algebraMap L[X] F)).toAlgebra
  haveI : IsScalarTower L[X] F H := .of_algebraMap_eq' rfl
  haveI : IsScalarTower L L[X] H := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply L F H, IsScalarTower.algebraMap_apply L L[X] F]
    rfl
  have hw' (a : L[X]) :
      H.val.toRingHom (aeval (algebraMap L[X] H X)⁻¹ a) = aeval w a := by
    change algebraMap H E (aeval (algebraMap F H t)⁻¹ a) = _
    rw [← map_inv₀, aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply F H E,
      show w = algebraMap F E t⁻¹ from rfl, aeval_algebraMap_apply]
  refine at_infinity (F := F) b q d ?_ ?_
  · intro j a
    apply H.val.injective
    rw [hw']
    exact (p j).commutes a
  · intro i y
    apply H.val.injective
    rw [hw',map_sum]
    simp only [map_mul]
    exact he i y

private lemma locally_finite [Module.Free L[X] B] :
    locallyFiniteD L B (algebraMap L[X] B X) := by
  let F := FractionRing L[X]
  let E := AlgebraicClosure F
  haveI : IsScalarTower L L[X] F := inferInstance
  haveI : IsScalarTower L F E := inferInstance
  let b := Module.Free.chooseBasis L[X] B
  exact finite_split (F := F) (E := E) b
end Lift

section Normalization
private lemma dim_sub {R A : Type u} [CommRing R] [CommRing A] [IsDomain R] [IsDomain A]
    [Ring.KrullDimLE 1 A] (f : R →+* A) (hi : Function.Injective f) (hf : f.Finite) :
    Ring.KrullDimLE 1 R := by
  letI := f.toAlgebra
  have : Module.Finite R A := hf
  have he : RingHom.ker (algebraMap R A) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hi
  apply Ring.KrullDimLE.mk₁'
  intro P hn hp
  obtain ⟨Q,hQ,rfl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := A) P
    (by rw [he]; exact bot_le)
  have : Q.IsMaximal := hQ.isMaximal_of_ne_bot (by rintro rfl; exact hn he)
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q

private lemma normalize (K A : Type u) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] [Ring.KrullDimLE 1 A] :
    Module.Finite K A ∨ ∃ g : K[X] →ₐ[K] A, Function.Injective g ∧ g.Finite := by
  obtain ⟨n,g,hi,hf⟩ := exists_finite_inj_algHom_of_fg K A
  have hd := Ring.krullDimLE_iff.mp (dim_sub g.toRingHom hi hf)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_fin] at hd
  have hn : n ≤ 1 := by exact_mod_cast hd
  interval_cases n
  · left
    let e := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm
    have h : algebraMap K A = g.toRingHom.comp e.toAlgHom.toRingHom :=
      RingHom.ext fun k ↦ by
        change algebraMap K A k = g (e k)
        rw [show e k = algebraMap K _ k from e.commutes k, g.commutes]
    rw [← RingHom.finite_algebraMap, h]
    exact (show g.toRingHom.Finite from hf).comp (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  · right
    let e := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm
    exact ⟨g.comp e.toAlgHom, hi.comp e.injective, (show g.toRingHom.Finite from hf).comp (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)⟩
end Normalization

section Aff
variable {A T B : Type u} [CommRing A] [CommRing T] [CommRing B]
    [Algebra K L] [Algebra K A] [Algebra K T] [Algebra L T] [Algebra A T]
    [IsScalarTower K L T] [IsScalarTower K A T] [Algebra.IsPushout K L A T]
    [Algebra L B] [Algebra T B] [IsScalarTower L T B]
    [Algebra K B] [IsScalarTower K L B] [IsScalarTower K T B]
    [Algebra A B] [IsScalarTower A T B] [IsScalarTower K A B]

private lemma extend_pushout (d : Derivation ℤ L L)
    (hd : ∀ a : K, d (algebraMap K L a) = 0) :
    ∃ D : Derivation ℤ T T, (∀ a, D (algebraMap L T a) = algebraMap L T (d a)) ∧
      ∀ a : A, D (algebraMap A T a) = 0 := by
  let j : L →ₐ[K] TrivSqZeroExt T T :=
    ⟨jet (algebraMap L T) (fun x ↦ algebraMap L T (d x))
      (by simp) (by simp [Derivation.leibniz]), fun k ↦
      Prod.ext (IsScalarTower.algebraMap_apply K L T k).symm
        (show algebraMap L T (d (algebraMap K L k)) = 0 by rw [hd,map_zero])⟩
  let a := IsScalarTower.toAlgHom K A T
  let k := (IsScalarTower.toAlgHom K T (TrivSqZeroExt T T)).comp a
  let f := Algebra.pushoutDesc T j k (fun _ _ ↦ mul_comm ..)
  have hf : (TrivSqZeroExt.fstHom K T T).comp f = AlgHom.id K T := by
    apply Algebra.IsPushout.algHom_ext (S := L) (R' := A)
    · ext x
      rw [AlgHom.comp_apply,AlgHom.comp_apply,IsScalarTower.toAlgHom_apply]
      simp only [f, Algebra.pushoutDesc_right]
      rfl
    · ext x
      rw [AlgHom.comp_apply,AlgHom.comp_apply,IsScalarTower.toAlgHom_apply]
      simp only [f, Algebra.pushoutDesc_left]
      rfl
  refine ⟨tangent f.toRingHom (DFunLike.congr_fun hf), ?_, ?_⟩
  · intro x
    exact congrArg TrivSqZeroExt.snd (Algebra.pushoutDesc_left T j k (fun _ _ ↦ mul_comm ..) x)
  · intro x
    exact congrArg TrivSqZeroExt.snd (Algebra.pushoutDesc_right T j k (fun _ _ ↦ mul_comm ..) x)

include K T in
private lemma choose_parameter [IsDomain A] [Ring.KrullDimLE 1 A] [Algebra.FiniteType K A]
    [CharZero L] [IsAlgClosed L] [IsReduced B] [Module.Flat T B] [Module.Finite T B] :
    ∃ x : A, locallyFiniteD L B (algebraMap A B x) := by
  rcases normalize K A with ha | ⟨g,hi,hf⟩
  · have : Module.Finite L T := Module.Finite.of_surjective
      (Algebra.IsPushout.equiv K L A T).toLinearMap (Algebra.IsPushout.equiv K L A T).surjective
    have : Module.Finite L B := Module.Finite.trans T B
    exact ⟨0, fun x ↦ ⟨⊤, inferInstance, Submodule.mem_top, fun _ _ _ _ _ _ ↦ Submodule.mem_top⟩⟩
  letI := g.toRingHom.toAlgebra
  have : IsScalarTower K K[X] A := .of_algebraMap_eq fun a ↦ (g.commutes a).symm
  have : Module.Finite K[X] A := hf
  have : Module.IsTorsionFree K[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  letI : Algebra K[X] T := ((algebraMap A T).comp g.toRingHom).toAlgebra
  have : IsScalarTower K[X] A T := .of_algebraMap_eq' rfl
  have : IsScalarTower K K[X] T := IsScalarTower.to₁₂₄ K K[X] A T
  letI := Polynomial.algebra K L
  let f := Algebra.pushoutDesc L[X] (IsScalarTower.toAlgHom K L T)
    (IsScalarTower.toAlgHom K K[X] T) (fun _ _ ↦ mul_comm ..)
  letI : Algebra L[X] T := f.toRingHom.toAlgebra
  have : IsScalarTower L L[X] T := .of_algebraMap_eq fun a ↦
    (Algebra.pushoutDesc_left L[X] (IsScalarTower.toAlgHom K L T)
      (IsScalarTower.toAlgHom K K[X] T) (fun _ _ ↦ mul_comm ..) a).symm
  have : IsScalarTower K[X] L[X] T := .of_algebraMap_eq fun a ↦
    (Algebra.pushoutDesc_right L[X] (IsScalarTower.toAlgHom K L T)
      (IsScalarTower.toAlgHom K K[X] T) (fun _ _ ↦ mul_comm ..) a).symm
  have : IsScalarTower K L[X] T := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  have : Algebra.IsPushout K A L T := Algebra.IsPushout.symm inferInstance
  have : Algebra.IsPushout K[X] A L[X] T :=
    (Algebra.IsPushout.comp_iff K K[X] L L[X]).mp inferInstance
  have : Algebra.IsPushout K[X] L[X] A T := Algebra.IsPushout.symm inferInstance
  have : Module.Finite L[X] T := Module.Finite.of_surjective
    (Algebra.IsPushout.equiv K[X] L[X] A T).toLinearMap (Algebra.IsPushout.equiv K[X] L[X] A T).surjective
  have : Module.Free L[X] T :=
    (Algebra.IsPushout.out (R := K[X]) (R' := A) (S := L[X]) (S' := T)).free
  letI : Algebra L[X] B := ((algebraMap T B).comp (algebraMap L[X] T)).toAlgebra
  have : IsScalarTower L[X] T B := .of_algebraMap_eq' rfl
  have : IsScalarTower L L[X] B := IsScalarTower.to₁₂₄ L L[X] T B
  have : Module.Finite L[X] B := Module.Finite.trans T B
  have : Module.Flat L[X] B := Module.Flat.trans L[X] T B
  have eq : algebraMap A B (g X) = algebraMap L[X] B X := by
    rw [IsScalarTower.algebraMap_apply A T B, IsScalarTower.algebraMap_apply L[X] T B]
    congr 1
    change algebraMap K[X] T X = _
    rw [IsScalarTower.algebraMap_apply K[X] L[X] T, Polynomial.algebraMap_def]
    exact congrArg (algebraMap L[X] T) (Polynomial.map_X _)
  exact ⟨g X, eq.symm ▸ locally_finite⟩
end Aff

section Model
variable {A T B : Type u} [CommRing A] [CommRing T] [CommRing B]
    [Algebra K L] [Algebra K A] [Algebra K T] [Algebra L T] [Algebra A T]
    [IsScalarTower K L T] [IsScalarTower K A T] [Algebra.IsPushout K L A T]
    [Algebra L B] [Algebra T B] [IsScalarTower L T B]
    [Algebra K B] [IsScalarTower K L B] [IsScalarTower K T B]
    [Algebra A B] [IsScalarTower A T B] [IsScalarTower K A B]

private def points (K L A B : Type u) [Field K] [Field L] [CommRing A] [CommRing B]
    [Algebra K L] [Algebra A B] [Algebra L B] :=
  {q : B →ₐ[L] L // ∀ a : A, q (algebraMap A B a) ∈ Set.range (algebraMap K L)}

private def model (K L A B : Type u) [Field K] [Field L] [CommRing A] [CommRing B]
    [Algebra K L] [Algebra A B] [Algebra L B] [Algebra K B] [IsScalarTower K L B] :
    Subalgebra K B where
  carrier := {x | ∀ p : points K L A B, p.val x ∈ Set.range (algebraMap K L)}
  zero_mem' p := ⟨0, by simp⟩
  one_mem' p := ⟨1, by simp⟩
  add_mem' {x y} hx hy p := by
    obtain ⟨a,ha⟩ := hx p
    obtain ⟨b,hb⟩ := hy p
    exact ⟨a+b, by rw [map_add,map_add,ha,hb]⟩
  mul_mem' {x y} hx hy p := by
    obtain ⟨a,ha⟩ := hx p
    obtain ⟨b,hb⟩ := hy p
    exact ⟨a*b, by rw [map_mul,map_mul,ha,hb]⟩
  algebraMap_mem' k p := ⟨k, by rw [IsScalarTower.algebraMap_apply K L B, p.val.commutes]; rfl⟩

include T in
private lemma model_pushout [IsAlgClosed K] [IsAlgClosed L] [CharZero K] [CharZero L]
    [IsDomain A] [Ring.KrullDimLE 1 A] [Algebra.FiniteType K A]
    [Module.Finite T B] [Algebra.Etale T B] [Module.Flat T B] :
    Algebra.IsPushout K L (model K L A B) B := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation T B
  have : Module.Projective T B := Module.Flat.projective_of_finitePresentation
  have sep (x : B) (h : ∀ p : points K L A B, p.val x = 0) : x = 0 := by
    by_contra hx
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero T hx
    apply hf
    refine flatpoints (K := K) (A := A) (L := L) (f x) ?_
    intro p hp
    refine etpoints p x ?_ f
    intro q hq
    apply h ⟨q,fun a ↦ ?_⟩
    rw [IsScalarTower.algebraMap_apply A T B,hq]
    exact hp a
  have : IsReduced B := ⟨fun x hx ↦ sep x (fun p ↦ (hx.map p.val).eq_zero)⟩
  obtain ⟨x,hx⟩ := choose_parameter (K := K) (L := L) (A := A) (T := T) (B := B)
  refine form_of_locallyFiniteD (fun i : points K L A B ↦ i.val) sep _ (fun _ ↦ Iff.rfl) _ hx ?_
  intro d hd
  obtain ⟨D,hD,hA⟩ := extend_pushout (T := T) (A := A) d hd
  obtain ⟨δ,hδ⟩ := extendD (A := B) D
  refine ⟨δ, fun a ↦ ?_, ?_, fun p ↦ ?_⟩
  · rw [IsScalarTower.algebraMap_apply L T B,hδ,hD,IsScalarTower.algebraMap_apply L T B]
  · rw [IsScalarTower.algebraMap_apply A T B,hδ,hA,map_zero]
  · apply agreeD (R := T) p.val.toRingHom δ d
    intro t
    rw [hδ]
    let g := p.val.toRingHom.comp (algebraMap T B)
    have hc (a : L) : g (algebraMap L T a) = a := by
      change p.val (algebraMap T B _) = _
      rw [← IsScalarTower.algebraMap_apply, p.val.commutes]
      rfl
    change g (D t) = d (g t)
    refine (Algebra.IsPushout.out (R := K) (S := L) (R' := A) (S' := T)).inductionOn t
      (fun t ↦ g (D t) = d (g t)) (by simp) ?_ ?_ ?_
    · intro a
      obtain ⟨k,hk⟩ := p.property a
      change g (D (algebraMap A T a)) = d (p.val (algebraMap T B (algebraMap A T a)))
      rw [hA,map_zero,← IsScalarTower.algebraMap_apply,← hk,hd]
    · intro l t ht
      rw [Algebra.smul_def,D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
        hc,ht,hD,hc,map_mul,hc,d.leibniz,smul_eq_mul,smul_eq_mul]
    · intro a b ha hb
      rw [map_add,map_add,ha,hb,map_add,map_add]

end Model
end AlgebraSide
open CategoryTheory CategoryTheory.Limits
section Bridge

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]
    {A B : CommRingCat.{u}}
private def rational (a : A ⟶ B) (l : CommRingCat.of L ⟶ B) : Subring B where
  carrier := {x | ∀ p : B →+* L, (∀ t, p (l.hom t) = t) →
    (∀ t, p (a.hom t) ∈ Set.range (algebraMap K L)) → p x ∈ Set.range (algebraMap K L)}
  zero_mem' p _ _ := ⟨0, by simp⟩
  one_mem' p _ _ := ⟨1, by simp⟩
  add_mem' {x y} hx hy p hp h := by
    obtain ⟨x',ex⟩ := hx p hp h
    obtain ⟨y',ey⟩ := hy p hp h
    exact ⟨x'+y', by rw [map_add,map_add,ex,ey]⟩
  mul_mem' {x y} hx hy p hp h := by
    obtain ⟨x',ex⟩ := hx p hp h
    obtain ⟨y',ey⟩ := hy p hp h
    exact ⟨x'*y', by rw [map_mul,map_mul,ex,ey]⟩
  neg_mem' {x} hx p hp h := by
    obtain ⟨x',ex⟩ := hx p hp h
    exact ⟨-x', by rw [map_neg,map_neg,ex]⟩

private def inc (a : A ⟶ B) (l : CommRingCat.of L ⟶ B) :
    CommRingCat.of (rational K a l) ⟶ B := CommRingCat.ofHom (rational K a l).subtype
private def core (a : A ⟶ B) (l : CommRingCat.of L ⟶ B) :
    A ⟶ CommRingCat.of (rational K a l) :=
  CommRingCat.ofHom (a.hom.codRestrict (rational K a l) fun x _ _ h ↦ h x)

private lemma core_inc (a : A ⟶ B) (l : CommRingCat.of L ⟶ B) :
    core K a l ≫ inc K a l = a := rfl

private lemma rational_square [IsAlgClosed K] [IsAlgClosed L] [CharZero K] [CharZero L]
    {T : CommRingCat.{u}} (k : CommRingCat.of K ⟶ A) (l : CommRingCat.of L ⟶ T)
    (a : A ⟶ T) (b : T ⟶ B)
    (sq : IsPushout (CommRingCat.ofHom (algebraMap K L)) k l a)
    (ha : IsDomain A ∨ Subsingleton A) (dim : Ring.KrullDimLE 1 A)
    (hft : k.hom.FiniteType) (hfin : b.hom.Finite) (het : b.hom.Etale) (hflat : b.hom.Flat) :
    IsPushout (CommRingCat.ofHom (algebraMap K L)) (k ≫ core K (a ≫ b) (l ≫ b))
      (l ≫ b) (inc K (a ≫ b) (l ≫ b)) := by
  letI : Algebra K A := k.hom.toAlgebra
  letI : Algebra A T := a.hom.toAlgebra
  letI : Algebra L T := l.hom.toAlgebra
  letI : Algebra K T := (k ≫ a).hom.toAlgebra
  letI : Algebra T B := b.hom.toAlgebra
  letI : Algebra L B := (l ≫ b).hom.toAlgebra
  letI : Algebra A B := (a ≫ b).hom.toAlgebra
  letI : Algebra K B := ((k ≫ a) ≫ b).hom.toAlgebra
  have : IsScalarTower K A T := .of_algebraMap_eq' rfl
  have : IsScalarTower K L T := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w.symm)
  have : IsScalarTower K T B := .of_algebraMap_eq' rfl
  have : IsScalarTower L T B := .of_algebraMap_eq' rfl
  have : IsScalarTower A T B := .of_algebraMap_eq' rfl
  have : IsScalarTower K A B := .of_algebraMap_eq' rfl
  have : IsScalarTower K L B := IsScalarTower.to₁₂₄ K L T B
  have : Algebra.IsPushout K L A T := CommRingCat.isPushout_iff_isPushout.mp sq
  have : Algebra.FiniteType K A := hft
  have : Module.Finite T B := hfin
  have : Algebra.Etale T B := het
  have : Module.Flat T B := hflat
  have eq : rational K (a ≫ b) (l ≫ b) = (model K L A B).toSubring := by
    ext x
    constructor
    · intro h p
      exact h p.val.toRingHom (fun t ↦ p.val.commutes t) p.property
    · intro h p hp ha
      exact h ⟨⟨p,hp⟩,ha⟩
  have hs : Algebra.IsPushout K L (model K L A B) B := by
    rcases ha with h|h
    · exact model_pushout (T := T)
    · have : Subsingleton B := (algebraMap A B).codomain_trivial
      have : Subsingleton (model K L A B) := inferInstanceAs (Subsingleton (↥(model K L A B)))
      constructor
      exact show Function.Bijective _ from ⟨Function.injective_of_subsingleton _,
        fun y ↦ ⟨0,Subsingleton.elim ..⟩⟩
  have transport (S : Subring B) (h : ∀ x, (a ≫ b).hom x ∈ S)
      (hs' : S = (model K L A B).toSubring) :
      IsPushout (CommRingCat.ofHom (algebraMap K L))
        (k ≫ CommRingCat.ofHom ((a ≫ b).hom.codRestrict S h)) (l ≫ b)
        (CommRingCat.ofHom S.subtype) := by
    subst S
    exact CommRingCat.isPushout_of_isPushout K L (model K L A B) B
  exact transport (rational K (a ≫ b) (l ≫ b)) (fun x _ _ h ↦ h x) eq
end Bridge

open AlgebraicGeometry
section Spec
variable {A B U W : Scheme.{u}} {R : CommRingCat.{u}}
private def coord (f : A ⟶ Spec R) : R ⟶ Γ(A,⊤) := (Scheme.ΓSpecIso R).inv ≫ f.appTop

private lemma coord_comp (g : B ⟶ A) (f : A ⟶ Spec R) :
    coord (g ≫ f) = coord f ≫ g.appTop := by
  simp [coord, Scheme.Hom.comp_appTop]
private lemma coord_spec (f : A ⟶ Spec R) : A.toSpecΓ ≫ Spec.map (coord f) = f := by
  rw [coord, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
  simp
private lemma coord_ft (f : A ⟶ Spec R) [IsAffine A] [LocallyOfFiniteType f] :
    (coord f).hom.FiniteType := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
  have e : Spec.map (coord f) = A.isoSpec.inv ≫ f := by
    rw [Iso.eq_inv_comp]
    exact coord_spec f
  rw [e]
  infer_instance

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]

private abbrev space (a : W ⟶ U) (l : W ⟶ Spec (CommRingCat.of L)) :=
  Spec (CommRingCat.of (rational K a.appTop (coord l)))

private def proj (a : W ⟶ U) (l : W ⟶ Spec (CommRingCat.of L)) [IsAffine U] :
    space K a l ⟶ U :=
  Spec.map (core K a.appTop (coord l)) ≫ U.isoSpec.inv

private def fromL (a : W ⟶ U) (l : W ⟶ Spec (CommRingCat.of L)) :
    W ⟶ space K a l :=
  W.toSpecΓ ≫ Spec.map (inc K a.appTop (coord l))

private lemma fromL_proj (a : W ⟶ U) (l : W ⟶ Spec (CommRingCat.of L)) [IsAffine U] :
    fromL K a l ≫ proj K a l = a := by
  rw [fromL,proj,Category.assoc,← Category.assoc (Spec.map _),← Spec.map_comp,core_inc,
    ← Category.assoc,← Scheme.toSpecΓ_naturality]
  exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) U.isoSpec.hom_inv_id).trans (Category.comp_id _))

private lemma restrict_fromL (a : W ⟶ U) (l : W ⟶ Spec (CommRingCat.of L))
    (a' : B ⟶ A) (l' : B ⟶ Spec (CommRingCat.of L)) (w : W ⟶ B) (u : U ⟶ A)
    (ha : w ≫ a' = a ≫ u) (hl : w ≫ l' = l) :
    ∃ r : space K a l ⟶ space K a' l', fromL K a l ≫ r = w ≫ fromL K a' l' := by
  have ha' : a'.appTop ≫ w.appTop = u.appTop ≫ a.appTop := by
    rw [← Scheme.Hom.comp_appTop,ha,Scheme.Hom.comp_appTop]
  have hl' : coord l' ≫ w.appTop = coord l := by rw [← coord_comp,hl]
  have mem (x : rational K a'.appTop (coord l')) :
      w.appTop.hom x.val ∈ rational K a.appTop (coord l) := by
    intro p hp hx
    apply x.property (p.comp w.appTop.hom)
    · intro t
      rw [← hl'] at hp
      exact hp t
    · intro t
      change p ((a'.appTop ≫ w.appTop).hom t) ∈ _
      rw [ha']
      exact hx _
  let r := CommRingCat.ofHom (((inc K a'.appTop (coord l') ≫ w.appTop).hom).codRestrict
    (rational K a.appTop (coord l)) mem)
  have e : r ≫ inc K a.appTop (coord l) = inc K a'.appTop (coord l') ≫ w.appTop := rfl
  exact ⟨Spec.map r, by rw [fromL,fromL,Category.assoc,← Spec.map_comp,e,
    Spec.map_comp,← Category.assoc,← Scheme.toSpecΓ_naturality,Category.assoc]⟩

end Spec


section Squares
variable {W W' Y Y' U U' C X V : Scheme.{u}}
private lemma descend_square {w : W ⟶ W'} {q : W ⟶ Y} {q' : W' ⟶ Y'} {r : Y ⟶ Y'}
    {g : Y ⟶ U} {g' : Y' ⟶ U'} {u : U ⟶ U'}
    (h : IsPullback w q q' r) (ht : IsPullback w (q ≫ g) (q' ≫ g') u)
    (e : r ≫ g' = g ≫ u) [Surjective q'] [Flat q'] [QuasiCompact q'] :
    IsPullback r g g' u := by
  let z := pullback.lift r g e
  have zf : z ≫ pullback.fst g' u = r := pullback.lift_fst r g e
  have zs : z ≫ pullback.snd g' u = g := pullback.lift_snd r g e
  have hp : IsPullback w (q ≫ z) q' (pullback.fst g' u) := by
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback g' u)
    · erw [Category.assoc,zs]
      exact ht
    · erw [Category.assoc,zf,h.w]
  have hi : IsPullback (𝟙 W) q (q ≫ z) z := by
    apply IsPullback.of_right _ _ hp
    · erw [Category.id_comp,zf]
      exact h
    · simp
  have hs : Surjective (q ≫ z) := MorphismProperty.of_isPullback hp inferInstance
  have hf : Flat (q ≫ z) := MorphismProperty.of_isPullback hp inferInstance
  have hc : QuasiCompact (q ≫ z) := MorphismProperty.of_isPullback hp inferInstance
  have hz : IsIso z := MorphismProperty.of_isPullback_of_descendsAlong
    (P := .isomorphisms _) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hi
    ⟨⟨hs,hf⟩,hc⟩ (inferInstanceAs (IsIso (𝟙 W)))
  exact .of_iso_pullback ⟨e⟩ (asIso z) zf zs

private lemma cover_pullback {g : Y ⟶ C} {π : X ⟶ C} {q : V ⟶ Y} {h : V ⟶ X}
    (𝒰 : Y.OpenCover)
    (localSq : ∀ i, ∃ (W : Scheme.{u}) (w : W ⟶ V) (a : W ⟶ 𝒰.X i),
      IsPullback w a q (𝒰.f i) ∧ IsPullback a (w ≫ h) (𝒰.f i ≫ g) π) :
    IsPullback q h g π := by
  apply Scheme.isPullback_of_openCover _ _ _ _ 𝒰
  intro i
  obtain ⟨W,w,a,hs,ht⟩ := localSq i
  refine ht.of_iso hs.isoPullback (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · change _ = _ ≫ pullback.snd _ _
    simp
  · change _ = _ ≫ pullback.fst _ _ ≫ h
    simp
  · simp
  · simp

private lemma glue (π : X ⟶ C) [Surjective π] [Flat π] [QuasiCompact π] (h : V ⟶ X)
    (𝒰 : C.OpenCover) [Category 𝒰.I₀] [𝒰.LocallyDirected] [Quiver.IsThin 𝒰.I₀]
    [Small.{u} 𝒰.I₀]
    (Y : 𝒰.I₀ → Scheme.{u}) (g : ∀ i, Y i ⟶ 𝒰.X i)
    (q : ∀ i, (𝒰.pullback₁ (h ≫ π)).X i ⟶ Y i)
    (eq : ∀ i, q i ≫ g i = 𝒰.pullbackHom (h ≫ π) i)
    (sq : ∀ i, IsPullback ((𝒰.pullback₁ (h ≫ π)).f i ≫ h) (q i) π (g i ≫ 𝒰.f i))
    (res : ∀ {i j : 𝒰.I₀} (e : i ⟶ j), ∃ r : Y i ⟶ Y j,
      q i ≫ r = Scheme.Cover.trans (𝒰.pullback₁ (h ≫ π)) e ≫ q j) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ C) (p : V ⟶ Z), IsPullback h p π f := by
  classical
  let 𝒲 : V.OpenCover := 𝒰.pullback₁ (h ≫ π)
  have hs (i) : Surjective (q i) := MorphismProperty.of_isPullback (sq i) inferInstance
  have hf (i) : Flat (q i) := MorphismProperty.of_isPullback (sq i) inferInstance
  have hc (i) : QuasiCompact (q i) := MorphismProperty.of_isPullback (sq i) inferInstance
  have hq (i) : Epi (q i) := Flat.epi_of_flat_of_surjective _
  let r {i j : 𝒰.I₀} (e : i ⟶ j) := (res e).choose
  have hr {i j : 𝒰.I₀} (e : i ⟶ j) : q i ≫ r e = 𝒲.trans e ≫ q j := (res e).choose_spec
  have wr {i j : 𝒰.I₀} (e : i ⟶ j) : r e ≫ g j = g i ≫ 𝒰.trans e := by
    have : Epi (q i) := hq i
    erw [← cancel_epi (q i), ← Category.assoc, hr, Category.assoc, eq, ← Category.assoc, eq]
    erw [← cancel_mono (𝒰.f j), Category.assoc, Category.assoc, 𝒰.trans_map,
      𝒰.pullbackHom_map,𝒰.pullbackHom_map,← Category.assoc,𝒲.trans_map]
  let F : 𝒰.I₀ ⥤ Scheme.{u} :=
    { obj := Y
      map := fun e ↦ r e
      map_id := by
        intro i
        have : Epi (q i) := hq i
        erw [← cancel_epi (q i),hr,𝒲.trans_id i,Category.id_comp]
      map_comp := by
        intro i j k e e'
        have : Epi (q i) := hq i
        erw [← cancel_epi (q i),hr,← Category.assoc,hr,Category.assoc,hr,𝒲.trans_comp,Category.assoc] }
  let s : F ⟶ 𝒰.functorOfLocallyDirected := { app := g, naturality := fun _ _ e ↦ wr e }
  have cart : s.Equifibered := by
    intro i j e
    have up : IsPullback (𝒲.trans e) (q i) (q j) (r e) := by
      refine IsPullback.of_right ?_ (hr e).symm (sq j)
      erw [← Category.assoc, 𝒲.trans_map, ← Category.assoc, wr, Category.assoc, 𝒰.trans_map]
      exact sq i
    have vh : IsPullback (𝒲.trans e) (q i ≫ g i) (q j ≫ g j) (𝒰.trans e) := by
      erw [eq,eq]
      have hpj : IsPullback (𝒲.f j) (𝒰.pullbackHom (h ≫ π) j) (h ≫ π) (𝒰.f j) := .of_hasPullback _ _
      refine IsPullback.of_right ?_ ?_ hpj
      · erw [𝒰.trans_map, 𝒲.trans_map]
        exact IsPullback.of_hasPullback _ _
      · erw [← eq, ← eq, ← Category.assoc, ← hr,Category.assoc,wr,Category.assoc]
    have : Surjective (q j) := hs j
    have : Flat (q j) := hf j
    have : QuasiCompact (q j) := hc j
    exact descend_square up vh (wr e)
  let d : 𝒰.RelativeGluingData := ⟨F,s,cart⟩
  have existsColim (D : 𝒰.RelativeGluingData) : HasColimit D.functor := by infer_instance
  have : HasColimit d.functor := existsColim d
  let a (i) : 𝒲.X i ⟶ d.glued := q i ≫ colimit.ι d.functor i
  have ha {i j : 𝒰.I₀} (e : i ⟶ j) : 𝒲.trans e ≫ a j = a i := by
    dsimp only [a]
    erw [← Category.assoc,← hr,Category.assoc]
    exact congrArg (q i ≫ ·) (colimit.w d.functor e)
  let p := 𝒲.glueMorphismsOfLocallyDirected a ha
  have hp (i) : 𝒲.f i ≫ p = q i ≫ colimit.ι d.functor i :=
    𝒲.map_glueMorphismsOfLocallyDirected a ha i
  have hpg : p ≫ d.toBase = h ≫ π := by
    apply 𝒲.hom_ext
    intro i
    erw [← Category.assoc,hp,Category.assoc]
    change q i ≫ colimit.ι d.functor i ≫ d.toBase = _
    erw [d.ι_toBase]
    change q i ≫ g i ≫ 𝒰.f i = 𝒲.f i ≫ _
    erw [← Category.assoc,eq,𝒰.pullbackHom_map]
  refine ⟨_, d.toBase,p, (cover_pullback d.cover ?_).flip⟩
  intro (i : 𝒰.I₀)
  refine ⟨𝒲.X i,𝒲.f i,q i, ?_, ?_⟩
  · refine IsPullback.of_bot ?_ (hp i) (d.isPullback_natTrans_ι_toBase i).flip
    change IsPullback (𝒲.f i) (q i ≫ g i) (p ≫ d.toBase) (𝒰.f i)
    erw [eq,hpg]
    exact .of_hasPullback _ _
  · change IsPullback _ _ (colimit.ι d.functor i ≫ d.toBase) _
    erw [d.ι_toBase]
    exact (sq i).flip
end Squares

section Local
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [CharZero K] [CharZero L] [IsAlgClosed K] [IsAlgClosed L]
  {X V W T C U : Scheme.{u}}

private abbrev base (K L : Type u) [Field K] [Field L] [Algebra K L] :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

private lemma affine_square {f : U ⟶ Spec (CommRingCat.of K)} {a : T ⟶ U}
    {l : T ⟶ Spec (CommRingCat.of L)} (hs : IsPullback l a (base K L) f)
    [IsAffine U] [LocallyOfFiniteType f] (t : W ⟶ T) [IsFinite t] [Etale t]
    (hdom : IsDomain Γ(U,⊤) ∨ Subsingleton Γ(U,⊤)) (hd : Ring.KrullDimLE 1 Γ(U,⊤)) :
    IsPullback (t ≫ l) (fromL K (t ≫ a) (t ≫ l)) (base K L)
      (proj K (t ≫ a) (t ≫ l) ≫ f) := by
  have : IsAffine T := .of_isPullback hs
  have : IsAffine W := isAffine_of_isAffineHom t
  have hp : IsPushout (CommRingCat.ofHom (algebraMap K L)) (coord f) (coord l) a.appTop := by
    refine (isPushout_appTop_of_isPullback hs).of_iso'
      (Scheme.ΓSpecIso _).symm (Scheme.ΓSpecIso _).symm (.refl _) (.refl _) ?_ ?_ ?_ ?_
    · exact (Scheme.ΓSpecIso_inv_naturality _).symm
    · simp [coord]
    · simp [coord]
    · simp
  have he : t.appTop.hom.Etale := HasRingHomProperty.appTop (P := @Etale) _ inferInstance
  have h := rational_square K (coord f) (coord l) a.appTop t.appTop hp hdom hd (coord_ft f)
    t.finite_appTop he t.flat_appTop
  rw [← Scheme.Hom.comp_appTop,← coord_comp] at h
  have h' := isPullback_SpecMap_of_isPushout _ _ _ _ h
  refine h'.of_iso' W.isoSpec (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom,Category.comp_id]
    exact coord_spec _
  · rw [Iso.refl_hom,Category.comp_id]
    rfl
  · simp [base]
  · have hf : Spec.map (coord f) = U.isoSpec.inv ≫ f := by
      rw [Iso.eq_inv_comp]
      exact coord_spec _
    simp only [Iso.refl_hom,Category.id_comp,Category.comp_id,Spec.map_comp,proj,Category.assoc,hf]

private lemma local_square {f : C ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType f]
    [AlgebraicGeometry.IsIntegral C] (hd : topologicalKrullDim C = 1)
    {π : X ⟶ C} {s : X ⟶ Spec (CommRingCat.of L)}
    (hs : IsPullback π s f (base K L))
    (h : V ⟶ X) [IsFinite h] [Etale h] (i : U ⟶ C) [IsOpenImmersion i] [IsAffine U]
    {w : W ⟶ V} {a : W ⟶ U} (hw : IsPullback w a (h ≫ π) i) :
    IsPullback (w ≫ h) (fromL K a (w ≫ h ≫ s)) π (proj K a (w ≫ h ≫ s) ≫ i) := by
  have hd' : Ring.KrullDimLE 1 Γ(U,⊤) := by
    rw [Ring.krullDimLE_iff, Nat.cast_one, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change topologicalKrullDim (Spec Γ(U,⊤)) ≤ 1
    rw [← IsHomeomorph.topologicalKrullDim_eq _ U.isoSpec.hom.homeomorph.isHomeomorph, ← hd]
    exact i.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have dom : IsDomain Γ(U,⊤) ∨ Subsingleton Γ(U,⊤) := by
    rcases subsingleton_or_nontrivial Γ(U,⊤) with h|h
    · exact Or.inr h
    have : Nonempty U := Nonempty.map U.isoSpec.inv (inferInstanceAs (Nonempty (PrimeSpectrum Γ(U,⊤))))
    have := isIntegral_of_isOpenImmersion i
    exact Or.inl ((affine_isIntegral_iff _).mp (AlgebraicGeometry.IsIntegral.of_isIso U.isoSpec.hom))
  let t := pullback.lift (w ≫ h) a (show (w ≫ h) ≫ π = a ≫ i by rw [Category.assoc,hw.w])
  have e₀ : t ≫ pullback.fst π i = w ≫ h := pullback.lift_fst _ _ _
  have e₂ : t ≫ pullback.snd π i = a := pullback.lift_snd _ _ _
  have ht : IsPullback w t h (pullback.fst π i) := by
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback π i)
    · erw [e₂]
      exact hw
    · exact e₀.symm
  have : IsFinite t := MorphismProperty.of_isPullback ht inferInstance
  have : Etale t := MorphismProperty.of_isPullback ht inferInstance
  have hq := affine_square ((IsPullback.of_hasPullback π i).paste_horiz hs.flip) t dom hd'
  have e₁ : t ≫ pullback.fst π i ≫ s = w ≫ h ≫ s := by erw [← Category.assoc,e₀,Category.assoc]
  rw [e₁,e₂] at hq
  refine IsPullback.of_right ?_ ?_ hs.flip
  · rw [Category.assoc,Category.assoc]
    exact hq
  · rw [Category.assoc, ← Category.assoc (fromL _ _ _),fromL_proj,hw.w]

end Local

section Properties
variable {C X Y V : Scheme.{u}}

private theorem diagonal_descent {D : Type*} [Category* D] [HasPullbacks D]
    (P Q : MorphismProperty D) [P.DescendsAlong Q] [P.RespectsIso]
    [Q.IsStableUnderBaseChange] : P.diagonal.DescendsAlong Q := by infer_instance

private lemma descend_properties {π : X ⟶ C} [Surjective π] [Flat π] [QuasiCompact π]
    {g : Y ⟶ C} {h : V ⟶ X} {q : V ⟶ Y} (sq : IsPullback h q π g)
    [IsFinite h] [Etale h] : IsFinite g ∧ Etale g := by
  have hπ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) π :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hg : Etale g :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale) sq hπ inferInstance
  have hc : UniversallyClosed g :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed) sq hπ inferInstance
  have : MorphismProperty.RespectsIso (@UniversallyClosed.{u}) := universallyClosed_respectsIso
  have hstable : MorphismProperty.IsStableUnderBaseChange
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) := by
    constructor
    intro A B D E f g f' g' h hg
    exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hg.1.1,
      MorphismProperty.of_isPullback (P := @Flat) h hg.1.2⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) h hg.2⟩
  have hdesc := diagonal_descent (@UniversallyClosed.{u})
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
  have hd : UniversallyClosed (pullback.diagonal g) :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.diagonal @UniversallyClosed) sq hπ
      (inferInstanceAs (UniversallyClosed (pullback.diagonal h)))
  have hs : IsSeparated g := by
    constructor
    apply IsClosedImmersion.of_isPreimmersion
    exact (pullback.diagonal g).isClosedMap.isClosed_range
  have hp : IsProper g := (isProper_iff g).mpr ⟨hs, hc, inferInstance⟩
  have hq : LocallyQuasiFinite g := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro c
    obtain ⟨x, rfl⟩ := π.surjective c
    have e := Scheme.image_preimage_eq_of_isPullback sq {x}
    rw [Set.image_singleton] at e
    exact e ▸ (h.finite_preimage_singleton x).image q
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite g, hg⟩

private lemma descend_of_square {π : X ⟶ C} [Surjective π] [Flat π] [QuasiCompact π]
    {h : V ⟶ X} [IsFinite h] [Etale h]
    (model : ∃ (Y : Scheme.{u}) (g : Y ⟶ C) (q : V ⟶ Y), IsPullback h q π g) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ C),
      IsFinite g ∧ Etale g ∧ ∃ e : V ≅ pullback g π, e.hom ≫ pullback.snd g π = h := by
  obtain ⟨Y, g, q, sq⟩ := model
  obtain ⟨hf, he⟩ := descend_properties sq
  exact ⟨Y, g, hf, he, sq.flip.isoPullback, by simp⟩

end Properties

end CurveDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CurveDescent

theorem OMA.solution : type_of% @OMA.S_mo_43230.main := by
  intro K L _ _ _ _ _ _ _ C f hC hs hqc hft hd b π V h hf he
  have hb : Flat b ∧ Surjective b :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  obtain ⟨hfl, hsur⟩ := hb
  have : QuasiCompact b := by dsimp [b]; infer_instance
  have : Flat π := by dsimp [π]; infer_instance
  have : Surjective π := by dsimp [π]; infer_instance
  have : QuasiCompact π := by dsimp [π]; infer_instance
  apply descend_of_square
  let 𝒰 := C.directedAffineCover
  let 𝒲 : V.OpenCover := 𝒰.pullback₁ (h ≫ π)
  let a (i : 𝒰.I₀) : 𝒲.X i ⟶ 𝒰.X i := 𝒰.pullbackHom (h ≫ π) i
  let l (i : 𝒰.I₀) : 𝒲.X i ⟶ Spec (CommRingCat.of L) := 𝒲.f i ≫ h ≫ pullback.snd f b
  have ha (i : 𝒰.I₀) : IsAffine (𝒰.X i) := i.property
  refine glue π h 𝒰 (fun i ↦ space K (a i) (l i)) (fun i ↦ by have := ha i; exact proj K (a i) (l i))
    (fun i ↦ fromL K (a i) (l i)) (fun i ↦ by have := ha i; exact fromL_proj K (a i) (l i)) ?_ ?_
  · intro i
    have : IsAffine (𝒰.X i) := ha i
    have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    exact local_square hd (IsPullback.of_hasPullback f b) h (𝒰.f i)
      (IsPullback.of_hasPullback (h ≫ π) (𝒰.f i))
  · intro i j e
    apply restrict_fromL K (a i) (l i) (a j) (l j) (𝒲.trans e) (𝒰.trans e)
    · have hcomp (k) : a k ≫ 𝒰.f k = 𝒲.f k ≫ h ≫ π := pullback.condition.symm
      erw [← cancel_mono (𝒰.f j),Category.assoc,Category.assoc,𝒰.trans_map,hcomp,hcomp,
        ← Category.assoc,𝒲.trans_map]
    · unfold l
      erw [← Category.assoc,𝒲.trans_map]
