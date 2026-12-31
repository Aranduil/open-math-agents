import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2
import Mathlib
/-
本文件改编自 dgaz52/manin72 的 Mathproof，按 Apache License 2.0 发布。
原始源码见 https://github.com/dgaz52/manin72 。已调整依赖、定理接口和 Lean 版本。
-/
section
namespace ManinKP

open Polynomial

theorem exists_int_dvd_guard (c : ℤ) (hc : c ≠ 0) :
    ∃ x : ℤ, c ∣ (2 * x - 1) * (3 * x - 1) := by
  let n := c.natAbs
  have hn : n ≠ 0 := by simpa [n] using hc
  let k := n.factorization 2
  let a : ℕ := 2 ^ k
  let b : ℕ := n / a
  have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have h2b : Nat.Coprime 2 b := Nat.coprime_ordCompl Nat.prime_two hn
  have habC : IsCoprime (a : ℤ) (b : ℤ) := by
    exact (h2b.pow_left k).isCoprime
  have h3a : IsCoprime (3 : ℤ) (a : ℤ) := by
    exact ((by decide : Nat.Coprime 3 2).pow_right k).isCoprime
  obtain ⟨r, s, hrs⟩ := habC
  obtain ⟨u, v, huv⟩ := h3a
  obtain ⟨w, z, hwz⟩ := h2b.isCoprime
  let x := u * (s * (b : ℤ)) + w * (r * (a : ℤ))
  have hA : (a : ℤ) ∣ 3 * x - 1 := by
    refine ⟨-v + 3 * r * (w - u), ?_⟩
    rw [show x = u + r * (a : ℤ) * (w - u) by
      dsimp [x]
      rw [show s * (b : ℤ) = 1 - r * (a : ℤ) by linarith]
      ring]
    linear_combination huv
  have hB : (b : ℤ) ∣ 2 * x - 1 := by
    refine ⟨-z + 2 * s * (u - w), ?_⟩
    rw [show x = w + s * (b : ℤ) * (u - w) by
      dsimp [x]
      rw [show r * (a : ℤ) = 1 - s * (b : ℤ) by linarith]
      ring]
    linear_combination hwz
  refine ⟨x, Int.dvd_natAbs_self.trans ?_⟩
  have hProd : ((a : ℤ) * (b : ℤ)) ∣ (2 * x - 1) * (3 * x - 1) := by
    rw [mul_comm (a : ℤ) (b : ℤ)]
    exact mul_dvd_mul hB hA
  exact (by exact_mod_cast hab : (a : ℤ) * (b : ℤ) = (n : ℤ)) ▸ hProd

variable {R : Type*} [CommRing R] [IsDomain R]

theorem exists_ne_zero_int_dvd_of_isIntegral {a : R} (hi : IsIntegral ℤ a) (ha : a ≠ 0) :
    ∃ c : ℤ, c ≠ 0 ∧ a ∣ (c : R) := by
  let p := minpoly ℤ a
  have hp0 : p.coeff 0 ≠ 0 := by
    intro hz
    have heq : p.divX * X = p := by simpa [hz] using divX_mul_X_add p
    have hzero : aeval a p.divX = 0 := by
      have he := congrArg (aeval a) heq
      change aeval a (p.divX * X) = aeval a p at he
      rw [map_mul, aeval_X, show aeval a p = 0 from minpoly.aeval ℤ a] at he
      exact (mul_eq_zero.mp he).resolve_right ha
    have hmon : p.divX.Monic := by
      have hm : p.leadingCoeff = 1 := (minpoly.monic hi).leadingCoeff
      rwa [← heq, leadingCoeff_mul_X] at hm
    exact (not_le_of_gt (degree_divX_lt (minpoly.ne_zero hi))) (minpoly.min ℤ a hmon hzero)
  refine ⟨p.coeff 0, hp0, -aeval a p.divX, ?_⟩
  have h := congrArg (aeval a) (X_mul_divX_add p)
  change aeval a (X * p.divX + C (p.coeff 0)) = aeval a p at h
  rw [map_add, map_mul, aeval_X, aeval_C, show aeval a p = 0 from minpoly.aeval ℤ a] at h
  rw [algebraMap_int_eq] at h
  rw [mul_neg, eq_neg_iff_add_eq_zero]
  simpa [add_comm] using h

variable [CharZero R]

theorem ne_zero_iff_guard [Algebra.IsIntegral ℤ R] (a : R) :
    a ≠ 0 ↔ ∃ x y : R, (2 * x - 1) * (3 * x - 1) = y * a := by
  constructor
  · intro ha
    obtain ⟨c, hc, hd⟩ := exists_ne_zero_int_dvd_of_isIntegral
      (Algebra.IsIntegral.isIntegral a) ha
    obtain ⟨x, hx⟩ := exists_int_dvd_guard c hc
    have hxR := (algebraMap ℤ R).map_dvd hx
    obtain ⟨y, hy⟩ := hd.trans hxR
    exact ⟨x, y, by simpa [mul_comm] using hy⟩
  · rintro ⟨x, y, h⟩ rfl
    have hh : (2 * x - 1) * (3 * x - 1) = 0 := by simpa using h
    have hnon (k : ℤ) (hk : ¬ IsUnit k) : (k : R) * x - 1 ≠ 0 := by
      intro hz
      have hu : IsUnit (algebraMap ℤ R k) := by
        rw [algebraMap_int_eq]
        exact IsUnit.of_mul_eq_one x (sub_eq_zero.mp hz)
      exact hk ((isUnit_map_iff (algebraMap ℤ R) k).mp hu)
    rcases mul_eq_zero.mp hh with h2 | h3
    · exact hnon 2 (by decide) (by simpa using h2)
    · exact hnon 3 (by decide) (by simpa using h3)

open scoped NumberField in
theorem numberRing_ne_zero_iff_guard (K : Type*) [Field K] [NumberField K]
    (a : 𝓞 K) :
    a ≠ 0 ↔ ∃ x y : 𝓞 K, (2 * x - 1) * (3 * x - 1) = y * a :=
  ne_zero_iff_guard a

section FullRank

variable {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]

theorem finite_quotient_of_equal_rank (N : Submodule ℤ M)
    (h : Module.finrank ℤ N = Module.finrank ℤ M) : Finite (M ⧸ N) := by
  apply Module.finite_of_fg_torsion
  apply Module.finrank_eq_zero_iff_isTorsion.mp
  have hN := N.finrank_quotient_add_finrank
  rwa [h, Nat.add_eq_right] at hN

theorem exists_pos_nsmul_mem_of_equal_rank (N : Submodule ℤ M)
    (h : Module.finrank ℤ N = Module.finrank ℤ M) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : M, d • x ∈ N := by
  let : Finite (M ⧸ N) := finite_quotient_of_equal_rank N h
  let : Fintype (M ⧸ N) := Fintype.ofFinite _
  refine ⟨Fintype.card (M ⧸ N), Fintype.card_pos, fun x => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  change N.mkQ (Fintype.card (M ⧸ N) • x) = 0
  rw [map_nsmul]
  exact card_nsmul_eq_zero

theorem exists_finite_nsmul_cosets_of_equal_rank (N : Submodule ℤ M)
    (h : Module.finrank ℤ N = Module.finrank ℤ M) :
    ∃ (d : ℕ) (C : Finset M), 0 < d ∧
      ∀ x : M, x ∈ N ↔ ∃ c ∈ C, ∃ y : M, x = c + d • y := by
  classical
  obtain ⟨d, hd, hmul⟩ := exists_pos_nsmul_mem_of_equal_rank N h
  let H : AddSubgroup M := (nsmulAddMonoidHom (α := M) d).range
  let : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp inferInstance
  let : H.FiniteIndex := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg M hd.ne'
  let q : M →+ M ⧸ H := QuotientAddGroup.mk' H
  let Cq := Set.range fun c : N => q c
  let : Fintype Cq := Fintype.ofFinite _
  let rep (z : Cq) : N := z.property.choose
  have hrep (z : Cq) : q (rep z) = z := z.property.choose_spec
  refine ⟨d, Finset.univ.image fun z : Cq => (rep z : M), hd, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let z : Cq := ⟨q x, ⟨⟨x, hx⟩, rfl⟩⟩
    have he : q x = q (rep z) := (hrep z).symm
    have hzero : q (x - rep z) = 0 := by rw [map_sub, he, sub_self]
    have hH : x - rep z ∈ H := by
      exact (QuotientAddGroup.eq_zero_iff (x - (rep z : M))).mp hzero
    obtain ⟨y, hy⟩ := hH
    refine ⟨rep z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, y, ?_⟩
    rw [show d • y = x - rep z from hy, add_sub_cancel]
  · rintro ⟨c, hc, y, rfl⟩
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
    exact N.add_mem (rep z).property (hmul y)

end FullRank

section GaloisIntersection

universe u

open NumberField
open scoped NumberField

theorem exists_finite_quadratic_intersection (K : Type u) [Field K] [NumberField K]
    [IsGalois ℚ K] :
    ∃ (ι : Type u) (_ : Finite ι) (L : ι → IntermediateField ℚ K),
      (∀ i, Module.finrank (L i) K = 2) ∧
      ∀ x : K, x ∈ maximalRealSubfield K ↔ ∀ i, x ∈ L i := by
  let I := {σ : K ≃ₐ[ℚ] K // ∃ φ : K →+* ℂ, ComplexEmbedding.IsConj φ σ ∧ σ ≠ 1}
  let L (i : I) : IntermediateField ℚ K := IntermediateField.fixedField (Subgroup.zpowers i.val)
  refine ⟨I, inferInstance, L, ?_, fun x => ?_⟩
  · intro i
    obtain ⟨φ, hφ, hne⟩ := i.property
    change Module.finrank (IntermediateField.fixedField (Subgroup.zpowers i.val)) K = 2
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
    exact ComplexEmbedding.orderOf_isConj_two_of_ne_one hφ hne
  · rw [mem_maximalRealSubfield_iff]
    constructor
    · intro hx i
      obtain ⟨φ, hφ, _⟩ := i.property
      have heq : i.val x = x := φ.injective ((hφ.eq x).trans (hx φ))
      exact (IntermediateField.mem_fixedField_iff _ x).mpr fun σ hσ =>
        smul_eq_self_of_mem_zpowers hσ heq
    · intro hx φ
      obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
        (k := ℚ) φ (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
      have hconj : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
      by_cases he : σ.symm = 1
      · have hr := (ComplexEmbedding.isConj_one_iff).mp (he ▸ hconj)
        exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hr) x
      · let i : I := ⟨σ.symm, φ, hconj, he⟩
        have hfix := (IntermediateField.mem_fixedField_iff _ x).mp (hx i)
          i.val (Subgroup.mem_zpowers _)
        exact (hconj.eq x).symm.trans (congrArg φ hfix)

theorem ringOfIntegers_mem_range_iff {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (x : 𝓞 L) :
    x ∈ Set.range (RingOfIntegers.mapRingHom f) ↔ (x : L) ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y : K), rfl⟩
  · rintro ⟨y, hy⟩
    have hi : IsIntegral ℤ y :=
      (isIntegral_algHom_iff f.toIntAlgHom f.injective).mp (hy ▸ x.property)
    exact ⟨⟨y, hi⟩, RingOfIntegers.ext hy⟩

theorem ringOfIntegers_finite_quadratic_intersection (K : Type u) [Field K]
    [NumberField K] [IsGalois ℚ K] :
    ∃ (ι : Type u) (_ : Finite ι) (L : ι → IntermediateField ℚ K),
      (∀ i, Module.finrank (L i) K = 2) ∧
      ∀ x : 𝓞 K,
        x ∈ Set.range (RingOfIntegers.mapRingHom (maximalRealSubfield K).subtype) ↔
          ∀ i, x ∈ Set.range (RingOfIntegers.mapRingHom (L i).val.toRingHom) := by
  obtain ⟨ι, hf, L, hd, hL⟩ := exists_finite_quadratic_intersection K
  refine ⟨ι, hf, L, hd, fun x => ?_⟩
  simp only [ringOfIntegers_mem_range_iff]
  have hc (E : Subfield K) :
      (x : K) ∈ Set.range E.subtype ↔ (x : K) ∈ E := by
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun h => ⟨⟨(x : K), h⟩, rfl⟩⟩
  exact (hc _).trans ((hL (x : K)).trans (forall_congr' fun i => (hc (L i).toSubfield).symm))

end GaloisIntersection

section SystemDiophantine

universe u v
variable {R : Type u} [CommRing R]

def SystemDiophantine (S : Set R) : Prop :=
  ∃ (m n : Type v) (_ : Finite m) (_ : Finite n) (p : m → MvPolynomial (Unit ⊕ n) R),
    ∀ x : R, x ∈ S ↔ ∃ w : n → R, ∀ j : m, MvPolynomial.eval (Sum.elim (fun _ => x) w) (p j) = 0

theorem systemDiophantine_iInter {ι : Type v} [Finite ι] (S : ι → Set R)
    (h : ∀ i, SystemDiophantine.{u,v} (S i)) :
    SystemDiophantine.{u,v} (⋂ i, S i) := by
  classical
  choose m n hm hn p hp using h
  let : ∀ i, Finite (m i) := hm
  let : ∀ i, Finite (n i) := hn
  let f (i : ι) : Unit ⊕ n i → Unit ⊕ (Σ i, n i) := Sum.map id (Sigma.mk i)
  refine ⟨Σ i, m i, Σ i, n i, inferInstance, inferInstance,
    fun j => MvPolynomial.rename (f j.1) (p j.1 j.2), fun x => ?_⟩
  have he (w : (Σ i, n i) → R) (i : ι) :
      Sum.elim (fun _ : Unit => x) w ∘ f i =
      Sum.elim (fun _ : Unit => x) (fun k => w ⟨i, k⟩) := by
    funext a
    cases a <;> rfl
  constructor
  · intro hx
    have hs (i : ι) := (hp i x).mp (Set.mem_iInter.mp hx i)
    choose w hw using hs
    refine ⟨fun j => w j.1 j.2, fun j => ?_⟩
    rw [MvPolynomial.eval_rename, he]
    exact hw j.1 j.2
  · rintro ⟨w, hw⟩
    apply Set.mem_iInter.mpr
    intro i
    refine (hp i x).mpr ⟨fun k => w ⟨i, k⟩, fun j => ?_⟩
    simpa only [MvPolynomial.eval_rename, he] using hw ⟨i, j⟩

open NumberField
open scoped NumberField

theorem systemDiophantine_realRing_of_quadratic (K : Type u) [Field K] [NumberField K]
    [IsGalois ℚ K]
    (h : ∀ L : IntermediateField ℚ K, Module.finrank L K = 2 →
      SystemDiophantine.{u,u} (Set.range (RingOfIntegers.mapRingHom L.val.toRingHom))) :
    SystemDiophantine.{u,u}
      (Set.range (RingOfIntegers.mapRingHom (maximalRealSubfield K).subtype)) := by
  obtain ⟨ι, hf, L, hd, he⟩ := ringOfIntegers_finite_quadratic_intersection K
  let : Finite ι := hf
  let S (i : ι) : Set (𝓞 K) := Set.range (RingOfIntegers.mapRingHom (L i).val.toRingHom)
  have hE : Set.range (RingOfIntegers.mapRingHom (maximalRealSubfield K).subtype) =
      ⋂ i, S i := Set.ext fun x => (he x).trans Set.mem_iInter.symm
  rw [hE]
  exact systemDiophantine_iInter S fun i => h (L i) (hd i)

end SystemDiophantine

end ManinKP
end

section
namespace ManinKP

universe u v w
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

theorem systemDiophantine_image (f : A →+* B) (hf : Function.Injective f)
    (hR : SystemDiophantine.{v,w} (Set.range f)) {S : Set A}
    (hS : SystemDiophantine.{u,w} S) : SystemDiophantine.{v,w} (f '' S) := by
  classical
  obtain ⟨m, n, hm, hn, p, hp⟩ := hS
  obtain ⟨r, s, hr, hs, q, hq⟩ := hR
  let := hm
  let := hn
  let := hr
  let := hs
  let W := n ⊕ ((Unit ⊕ n) × s)
  let j : Unit ⊕ n → Unit ⊕ W := Sum.map id Sum.inl
  let k (a : Unit ⊕ n) : Unit ⊕ s → Unit ⊕ W :=
    Sum.elim (fun _ => j a) (fun i => Sum.inr (Sum.inr (a, i)))
  let pol : m ⊕ ((Unit ⊕ n) × r) → MvPolynomial (Unit ⊕ W) B :=
    Sum.elim (fun i => MvPolynomial.rename j (MvPolynomial.map f (p i)))
      (fun z => MvPolynomial.rename (k z.1) (q z.2))
  refine ⟨m ⊕ ((Unit ⊕ n) × r), W, inferInstance, inferInstance, pol, fun b => ?_⟩
  let atB (b : B) (z : W → B) : Unit ⊕ W → B := Sum.elim (fun _ => b) z
  have hj (z : W → B) : atB b z ∘ j =
      Sum.elim (fun _ => b) (fun i => z (Sum.inl i)) := by
    funext a
    cases a <;> rfl
  have hk (z : W → B) (a : Unit ⊕ n) : atB b z ∘ k a =
      Sum.elim (fun _ => (atB b z ∘ j) a) (fun i => z (Sum.inr (a, i))) := by
    funext i
    cases i <;> rfl
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨y, hy⟩ := (hp a).mp ha
    let x : Unit ⊕ n → A := Sum.elim (fun _ => a) y
    have hs (i : Unit ⊕ n) := (hq (f (x i))).mp ⟨x i, rfl⟩
    choose w hw using hs
    let z : W → B := Sum.elim (f ∘ y) (fun i => w i.1 i.2)
    have he : atB (f a) z ∘ j = f ∘ x := by
      funext i
      cases i <;> rfl
    refine ⟨z, fun i => ?_⟩
    change MvPolynomial.eval (atB (f a) z) (pol i) = 0
    cases i with
    | inl i =>
      change MvPolynomial.eval (atB (f a) z)
        (MvPolynomial.rename j (MvPolynomial.map f (p i))) = 0
      rw [MvPolynomial.eval_rename, he, ← MvPolynomial.map_eval, hy i, map_zero]
    | inr i =>
      change MvPolynomial.eval (atB (f a) z) (MvPolynomial.rename (k i.1) (q i.2)) = 0
      rw [MvPolynomial.eval_rename]
      have hk' : atB (f a) z ∘ k i.1 =
          Sum.elim (fun _ => f (x i.1)) (w i.1) := by
        funext t
        cases t with
        | inl t => exact congrFun he i.1
        | inr t => rfl
      rw [hk']
      exact hw i.1 i.2
  · rintro ⟨z, hz⟩
    have hmem (i : Unit ⊕ n) : (atB b z ∘ j) i ∈ Set.range f := by
      apply (hq _).mpr
      refine ⟨fun t => z (Sum.inr (i, t)), fun l => ?_⟩
      have h := hz (Sum.inr (i, l))
      change MvPolynomial.eval (atB b z) (MvPolynomial.rename (k i) (q l)) = 0 at h
      rwa [MvPolynomial.eval_rename, hk] at h
    choose x hx using hmem
    let a : A := x (Sum.inl ())
    let y : n → A := x ∘ Sum.inr
    have he : atB b z ∘ j = f ∘ (Sum.elim (fun _ => a) y) := by
      funext i
      cases i with
      | inl i => cases i; exact (hx _).symm
      | inr i => exact (hx _).symm
    refine ⟨a, (hp a).mpr ⟨y, fun i => ?_⟩, hx (Sum.inl ())⟩
    have h := hz (Sum.inl i)
    change MvPolynomial.eval (atB b z)
      (MvPolynomial.rename j (MvPolynomial.map f (p i))) = 0 at h
    rw [MvPolynomial.eval_rename, he, ← MvPolynomial.map_eval, ← map_zero f] at h
    exact hf h

def integerImage (R : Type*) [CommRing R] : Set R := Set.range fun z : ℤ => (z : R)

theorem systemDiophantine_integerImage_of_range (f : A →+* B)
    (hf : Function.Injective f)
    (hR : SystemDiophantine.{v,w} (Set.range f))
    (hZ : SystemDiophantine.{u,w} (integerImage A)) :
    SystemDiophantine.{v,w} (integerImage B) := by
  have h := systemDiophantine_image f hf hR hZ
  have he : f '' integerImage A = integerImage B := by
    ext b
    constructor
    · rintro ⟨a, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, (map_intCast f z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z : A), ⟨z, rfl⟩, map_intCast f z⟩
  rwa [he] at h

end ManinKP
end

section
open scoped BigOperators NumberField
open NumberField

namespace ManinKP

section Descent

universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

theorem eval_linear_coefficients {σ : Type u} (t : A →ₗ[R] R)
    (q : MvPolynomial σ A) (w : σ → R) :
    MvPolynomial.eval w
      (∑ s ∈ q.support, MvPolynomial.monomial s (t (q.coeff s))) =
    t (MvPolynomial.eval (algebraMap R A ∘ w) q) := by
  classical
  calc
    _ = ∑ s ∈ q.support, t (q.coeff s) * s.prod (fun i e => w i ^ e) := by
      simp [MvPolynomial.eval_monomial]
    _ = t (∑ s ∈ q.support, q.coeff s *
        s.prod (fun i e => (algebraMap R A ∘ w) i ^ e)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro s _
      have he : s.prod (fun i e => (algebraMap R A ∘ w) i ^ e) =
          algebraMap R A (s.prod fun i e => w i ^ e) := by
        simp [Finsupp.prod]
      rw [he, mul_comm (q.coeff s), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    _ = _ := by congr 1

theorem systemDiophantine_preimage_of_linear_tests
    {I J : Type u} [Fintype I] [Finite J]
    (b : I → A) (t : J → A →ₗ[R] R)
    (hb : Function.Surjective (fun c : I → R => ∑ i, c i • b i))
    (ht : ∀ z : A, (∀ j, t j z = 0) → z = 0)
    {S : Set A} (h : SystemDiophantine.{u,u} S) :
    SystemDiophantine.{u,u} ((algebraMap R A) ⁻¹' S) := by
  classical
  obtain ⟨m, n, hm, hn, p, hp⟩ := h
  let : Finite m := hm
  let : Finite n := hn
  let σ := Unit ⊕ (n × I)
  let g : Unit ⊕ n → MvPolynomial σ A :=
    Sum.elim (fun _ => MvPolynomial.X (Sum.inl ())) fun k =>
      ∑ i, MvPolynomial.C (b i) * MvPolynomial.X (Sum.inr (k, i))
  let q (l : m) := MvPolynomial.eval₂ MvPolynomial.C g (p l)
  let Q (j : m × J) : MvPolynomial σ R :=
    ∑ s ∈ (q j.1).support, MvPolynomial.monomial s (t j.2 ((q j.1).coeff s))
  let lift (w : n × I → R) (k : n) : A := ∑ i, w (k, i) • b i
  let ev (x : R) (w : n × I → R) : σ → R := Sum.elim (fun _ => x) w
  have he (x : R) (w : n × I → R) (j : m × J) :
      MvPolynomial.eval (ev x w) (Q j) =
      t j.2 (MvPolynomial.eval (Sum.elim (fun _ => algebraMap R A x) (lift w)) (p j.1)) := by
    rw [show Q j = _ from rfl, eval_linear_coefficients]
    congr 1
    change MvPolynomial.eval (algebraMap R A ∘ ev x w)
      (MvPolynomial.eval₂ MvPolynomial.C g (p j.1)) = _
    rw [← MvPolynomial.eval_assoc]
    congr 2
    funext v
    cases v with
    | inl e => cases e; simp [g, ev, Function.comp_apply]
    | inr k =>
      simp [g, ev, lift, Function.comp_apply, Algebra.smul_def, mul_comm]
  refine ⟨m × J, n × I, inferInstance, inferInstance, Q, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (hp (algebraMap R A x)).mp hx
    choose c hc using fun k => hb (w k)
    let w' : n × I → R := fun k => c k.1 k.2
    have hw' : lift w' = w := funext hc
    exact ⟨w', fun j => by
      change MvPolynomial.eval (ev x w') (Q j) = 0
      rw [he, hw', hw, map_zero]⟩
  · rintro ⟨w, hw⟩
    apply (hp (algebraMap R A x)).mpr
    refine ⟨lift w, fun l => ht _ fun j => ?_⟩
    exact (he x w (l,j)).symm.trans (hw (l,j))

end Descent

section NumberRings

universe u
variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

noncomputable def integerTrace (v : 𝓞 L) : 𝓞 L →ₗ[𝓞 K] 𝓞 K where
  toFun x := ⟨Algebra.trace K L ((x : L) * (v : L)), by
    let : IsScalarTower ℤ K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    exact Algebra.isIntegral_trace ((x : 𝓞 L).property.mul v.property)⟩
  map_add' x y := Subtype.ext (by
    change Algebra.trace K L (((x : L) + (y : L)) * (v : L)) =
      Algebra.trace K L ((x : L) * (v : L)) + Algebra.trace K L ((y : L) * (v : L))
    rw [add_mul, map_add])
  map_smul' c x := Subtype.ext (by
    change Algebra.trace K L
      (algebraMap K L (c : K) * (x : L) * (v : L)) =
        (c : K) * Algebra.trace K L ((x : L) * (v : L))
    rw [mul_assoc]
    simpa only [Algebra.smul_def, smul_eq_mul, Algebra.algebraMap_self_apply] using (Algebra.trace K L).map_smul (c : K) ((x : L) * (v : L)))

theorem integerTrace_separates (x : 𝓞 L)
    (hx : ∀ i, integerTrace K L (RingOfIntegers.basis L i) x = 0) : x = 0 := by
  let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let t := (Algebra.traceForm K L (x : L)).restrictScalars ℚ
  have ht : t = 0 := by
    apply (NumberField.integralBasis L).ext
    intro i
    change Algebra.traceForm K L (x : L) (NumberField.integralBasis L i) = 0
    rw [NumberField.integralBasis_apply, Algebra.traceForm_apply]
    exact congrArg Subtype.val (hx i)
  exact Subtype.ext ((traceForm_nondegenerate K L).1 _ fun y =>
    LinearMap.congr_fun ht y)

theorem systemDiophantine_ringOfIntegers_algebraMap_preimage {S : Set (𝓞 L)}
    (h : SystemDiophantine.{u,u} S) :
    SystemDiophantine.{u,u} ((algebraMap (𝓞 K) (𝓞 L)) ⁻¹' S) := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 L)
  let : Fintype I := Fintype.ofFinite I
  let b := RingOfIntegers.basis L
  apply systemDiophantine_preimage_of_linear_tests b (fun i => integerTrace K L (b i))
  · intro x
    refine ⟨fun i => (b.repr x i : 𝓞 K), ?_⟩
    simp only [Int.cast_smul_eq_zsmul]
    exact b.sum_repr x
  · exact integerTrace_separates K L
  · exact h

omit [Algebra K L] in

theorem systemDiophantine_ringOfIntegers_preimage (f : K →+* L) {S : Set (𝓞 L)}
    (h : SystemDiophantine.{u,u} S) :
    SystemDiophantine.{u,u} (RingOfIntegers.mapRingHom f ⁻¹' S) := by
  let : Algebra K L := f.toAlgebra
  exact systemDiophantine_ringOfIntegers_algebraMap_preimage K L h

end NumberRings
end ManinKP
end

section
namespace ManinKP

open NumberField IntermediateField
open scoped NumberField

def TotallyRealIntegerSystems : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
    SystemDiophantine.{0,0} (integerImage (𝓞 K))

def QuadraticIntegerRingSystems : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (L : IntermediateField ℚ K), Module.finrank L K = 2 →
    SystemDiophantine.{0,0} (Set.range (RingOfIntegers.mapRingHom L.val.toRingHom))

theorem integerSystems_of_galois (hreal : TotallyRealIntegerSystems)
    (hquad : QuadraticIntegerRingSystems)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    SystemDiophantine.{0,0} (integerImage (𝓞 K)) := by
  let E := maximalRealSubfield K
  let f : 𝓞 E →+* 𝓞 K := RingOfIntegers.mapRingHom E.subtype
  have hf : Function.Injective f := by
    intro x y h
    apply RingOfIntegers.ext
    apply E.subtype.injective
    exact congrArg (fun a : 𝓞 K => (a : K)) h
  exact systemDiophantine_integerImage_of_range f hf
    (systemDiophantine_realRing_of_quadratic K (hquad K)) (hreal E)

theorem integerSystems_of_real_and_quadratic (hreal : TotallyRealIntegerSystems)
    (hquad : QuadraticIntegerRingSystems)
    (K : Type) [Field K] [NumberField K] :
    SystemDiophantine.{0,0} (integerImage (𝓞 K)) := by
  let : Algebra.IsAlgebraic ℚ K := NumberField.isAlgebraic K
  let : IsAlgClosure ℚ (AlgebraicClosure K) :=
    ⟨AlgebraicClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)⟩
  let : IsGalois ℚ (AlgebraicClosure K) := IsAlgClosure.isGalois ℚ (AlgebraicClosure K)
  let L := ↥(normalClosure ℚ K (AlgebraicClosure K))
  let : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ K (AlgebraicClosure K)
  let : NumberField L := {}
  let : IsGalois ℚ L := IsGalois.normalClosure ℚ K (AlgebraicClosure K)
  let f : K →+* L := algebraMap K L
  let g : 𝓞 K →+* 𝓞 L := RingOfIntegers.mapRingHom f
  have hg : Function.Injective g := by
    intro x y h
    apply RingOfIntegers.ext
    apply f.injective
    exact congrArg (fun a : 𝓞 L => (a : L)) h
  have h := systemDiophantine_ringOfIntegers_preimage K L f
    (integerSystems_of_galois hreal hquad L)
  have he : g ⁻¹' integerImage (𝓞 L) = integerImage (𝓞 K) := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, hg ?_⟩
      exact (map_intCast g z).trans hz
    · rintro ⟨z, rfl⟩
      exact ⟨z, (map_intCast g z).symm⟩
  exact he ▸ h


end ManinKP
end

section
namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine
open scoped NumberField

def MordellWeilNumberField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic], Module.Finite ℤ W.toAffine.Point

def KoymansPaganoRankStability : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L], Module.finrank K L = 2 →
    ∃ W : WeierstrassCurve K, W.IsElliptic ∧
      Module.finrank ℤ (W.baseChange L).toAffine.Point = Module.finrank ℤ W.toAffine.Point ∧
      0 < Module.finrank ℤ W.toAffine.Point


end ManinKP
end

section
/-
本文件改编自 dgaz52/manin72 的 Mathproof，按 Apache License 2.0 发布。
原始源码见 https://github.com/dgaz52/manin72 。已调整依赖、定理接口和 Lean 版本。
-/
-- Pell 部分改编自 PaperLib，Copyright (c) 2026 The PaperLib contributors.

section
open scoped BigOperators ENNReal NNReal NumberField

namespace ManinKP.Denef

open NumberField InfinitePlace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

theorem exists_ringOfIntegers_large_at_place (w₀ : InfinitePlace K)
    (B ε : ℝ) (hε : 0 < ε) :
    ∃ a : 𝓞 K, B < w₀ a ∧ ∀ w : InfinitePlace K, w ≠ w₀ → w a < ε := by
  classical
  obtain ⟨q, hq⟩ := exists_nat_gt (max B 1)
  have hq₁ : (1 : ℝ) < q := (le_max_right B 1).trans_lt hq
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans hq₁
  let η : ℝ≥0 := ⟨min (1 / 2) (ε / q), le_of_lt (lt_min (by norm_num) (div_pos hε hqpos))⟩
  have hη : 0 < η := by
    apply NNReal.coe_pos.mp
    exact lt_min (by norm_num) (div_pos hε hqpos)
  obtain ⟨A, hA⟩ : ∃ A : ℕ,
      minkowskiBound K 1 < (convexBodyLTFactor K) * A := by
    conv => congr; ext; rw [mul_comm]
    exact ENNReal.exists_nat_mul_gt
      (ENNReal.coe_ne_zero.mpr (convexBodyLTFactor_ne_zero K))
      (ne_of_lt (minkowskiBound_lt_top K 1))
  obtain ⟨g, hg, hprod⟩ := adjust_f (K := K) (f := fun _ => η) (w₁ := w₀)
    (A : ℝ≥0) (fun _ _ => hη.ne')
  have hvol : minkowskiBound K 1 < MeasureTheory.volume (convexBodyLT K g) := by
    rw [convexBodyLT_volume]
    convert! hA
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hprod
  obtain ⟨x, hx, hbounds⟩ := exists_ne_zero_mem_ringOfIntegers_lt K hvol
  have hηone : (η : ℝ) < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlarge : 1 ≤ w₀ x := InfinitePlace.one_le_of_lt_one hx fun w hw =>
    (hbounds w).trans_le (by rw [hg w hw]; exact hηone.le)
  refine ⟨(q : 𝓞 K) * x, ?_, fun w hw => ?_⟩
  · change B < w₀ ((q : K) * (x : K))
    rw [map_mul]
    have he : w₀ (q : K) = q := w₀.map_natCast q
    rw [he]
    calc
      B < (q : ℝ) := (le_max_left B 1).trans_lt hq
      _ = q * 1 := by rw [mul_one]
      _ ≤ q * w₀ x := mul_le_mul_of_nonneg_left hlarge hqpos.le
  · change w ((q : K) * (x : K)) < ε
    rw [map_mul]
    have he : w (q : K) = q := w.map_natCast q
    rw [he]
    have hsmall : w x < ε / q := (hbounds w).trans_le (by rw [hg w hw]; exact min_le_right _ _)
    simpa [mul_comm] using (lt_div_iff₀ hqpos).mp hsmall

theorem exists_ringOfIntegers_large_at_real_embedding (w₀ : InfinitePlace K)
    (hw₀ : IsReal w₀) (B ε : ℝ) (hε : 0 < ε) :
    ∃ a : 𝓞 K, B < w₀.embedding_of_isReal hw₀ a ∧
      ∀ w : InfinitePlace K, w ≠ w₀ → w a < ε := by
  obtain ⟨a, hlarge, hsmall⟩ := exists_ringOfIntegers_large_at_place w₀ B ε hε
  let f := w₀.embedding_of_isReal hw₀
  have hlarge' : B < |f a| := by
    rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal hw₀]
    exact hlarge
  by_cases hs : 0 ≤ f a
  · exact ⟨a, (abs_of_nonneg hs) ▸ hlarge', hsmall⟩
  · refine ⟨-a, ?_, fun w hw => ?_⟩
    · change B < f ((-a : 𝓞 K) : K)
      change B < f (-(a : K))
      rw [map_neg, ← abs_of_neg (lt_of_not_ge hs)]
      exact hlarge'
    · change w.1 (-(a : K)) < ε
      rw [w.1.map_neg]
      exact hsmall w hw


end ManinKP.Denef
end

section
namespace Manin72Full.Shlapentokh

open NumberField

section Algebraic

variable {R : Type*} [CommRing R]

def pellPair (a : R) : ℕ → R × R
  | 0 => (1, 0)
  | k + 1 =>
      let p := pellPair a k
      (a * p.1 + (a ^ 2 - 1) * p.2, p.1 + a * p.2)

def pellX (a : R) (k : ℕ) : R := (pellPair a k).1

def pellY (a : R) (k : ℕ) : R := (pellPair a k).2

@[simp] theorem pellX_zero (a : R) : pellX a 0 = 1 := by simp [pellX, pellPair]

@[simp] theorem pellY_zero (a : R) : pellY a 0 = 0 := by simp [pellY, pellPair]

@[simp] theorem pellX_succ (a : R) (k : ℕ) :
    pellX a (k + 1) = a * pellX a k + (a ^ 2 - 1) * pellY a k := by
  simp [pellX, pellY, pellPair]

@[simp] theorem pellY_succ (a : R) (k : ℕ) :
    pellY a (k + 1) = pellX a k + a * pellY a k := by
  simp [pellX, pellY, pellPair]

theorem pellX_one (a : R) : pellX a 1 = a := by simp

theorem pellY_one (a : R) : pellY a 1 = 1 := by simp

theorem pellX_succ_succ (a : R) (k : ℕ) :
    pellX a (k + 2) = 2 * a * pellX a (k + 1) - pellX a k := by
  simp only [pellX_succ, pellY_succ]; ring

theorem pellY_succ_succ (a : R) (k : ℕ) :
    pellY a (k + 2) = 2 * a * pellY a (k + 1) - pellY a k := by
  simp only [pellX_succ, pellY_succ]; ring

theorem pellX_succ_eq (a : R) (k : ℕ) :
    pellX a (k + 1) = a * pellY a (k + 1) - pellY a k := by
  simp only [pellX_succ, pellY_succ]; ring

theorem pell_eq (a : R) (k : ℕ) :
    pellX a k ^ 2 - (a ^ 2 - 1) * pellY a k ^ 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pellX_succ, pellY_succ]
    linear_combination ih

lemma pell_add_aux (a : R) (m n : ℕ) :
    pellX a (m + n) = pellX a m * pellX a n + (a ^ 2 - 1) * pellY a m * pellY a n ∧
    pellY a (m + n) = pellX a m * pellY a n + pellY a m * pellX a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ihX, ihY⟩
    constructor
    · simp only [Nat.add_succ, pellX_succ, pellY_succ, ihX, ihY]; ring
    · simp only [Nat.add_succ, pellX_succ, pellY_succ, ihX, ihY]; ring

theorem pellX_add (a : R) (m n : ℕ) :
    pellX a (m + n) = pellX a m * pellX a n + (a ^ 2 - 1) * pellY a m * pellY a n :=
  (pell_add_aux a m n).1

theorem pellY_add (a : R) (m n : ℕ) :
    pellY a (m + n) = pellX a m * pellY a n + pellY a m * pellX a n :=
  (pell_add_aux a m n).2

theorem pellX_sub (a : R) (m n : ℕ) :
    pellX a m = pellX a (m + n) * pellX a n - (a ^ 2 - 1) * pellY a (m + n) * pellY a n := by
  rw [pellX_add, pellY_add]
  linear_combination -pellX a m * pell_eq a n

theorem pellY_sub (a : R) (m n : ℕ) :
    pellY a m = pellY a (m + n) * pellX a n - pellX a (m + n) * pellY a n := by
  rw [pellX_add, pellY_add]
  linear_combination -pellY a m * pell_eq a n

theorem pellX_two_mul (a : R) (m : ℕ) :
    pellX a (2 * m) = 2 * pellX a m ^ 2 - 1 := by
  rw [two_mul, pellX_add]
  linear_combination -pell_eq a m

theorem pellY_two_mul (a : R) (m : ℕ) :
    pellY a (2 * m) = 2 * pellX a m * pellY a m := by
  rw [two_mul, pellY_add]; ring

theorem pellY_dvd_pellY_mul (a : R) (m q : ℕ) : pellY a m ∣ pellY a (m * q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pellY_add]
    obtain ⟨c, hc⟩ := ih
    exact ⟨pellX a (m * q) + c * pellX a m, by rw [hc]; ring⟩

lemma pell_mul_mod_aux (a : R) (m q : ℕ) :
    (∃ B : R, pellX a (m * q) = pellX a m ^ q + B * pellY a m ^ 2) ∧
    (∃ C : R, pellY a (m * q) = (q : R) * pellX a m ^ (q - 1) * pellY a m + C * pellY a m ^ 3) := by
  induction q with
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | succ q ih =>
    rcases ih with ⟨⟨B, hB⟩, ⟨C, hC⟩⟩
    obtain ⟨d, hd⟩ := pellY_dvd_pellY_mul a m q
    constructor
    · refine ⟨B * pellX a m + (a ^ 2 - 1) * d, ?_⟩
      rw [Nat.mul_succ, pellX_add, hB, hd]
      ring
    · refine ⟨B + C * pellX a m, ?_⟩
      rw [Nat.mul_succ, pellY_add, hB, hC]
      cases q with
      | zero => simp; ring
      | succ k =>
        have hpow : pellX a m ^ k * pellX a m = pellX a m ^ (k + 1) := (pow_succ _ _).symm
        simp only [Nat.succ_sub_one]
        push_cast
        linear_combination ((k : R) + 1) * pellY a m * hpow

theorem pellY_mul_mod_cube (a : R) (m q : ℕ) :
    ∃ C : R, pellY a (m * q) = (q : R) * pellX a m ^ (q - 1) * pellY a m + C * pellY a m ^ 3 :=
  (pell_mul_mod_aux a m q).2

theorem pellY_mul_odd_mod_cube (a : R) (m r : ℕ) :
    ∃ C : R,
      pellY a (m * (2 * r + 1)) = ((2 * r + 1 : ℕ) : R) * pellY a m + C * pellY a m ^ 3 := by
  have hsq : ∃ D : R, pellX a m ^ (2 * r) = 1 + D * pellY a m ^ 2 := by
    have h1 : pellX a m ^ 2 = 1 + (a ^ 2 - 1) * pellY a m ^ 2 := by
      linear_combination pell_eq a m
    rw [pow_mul, h1]
    induction r with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨D + (a ^ 2 - 1) + D * (a ^ 2 - 1) * pellY a m ^ 2, ?_⟩
      rw [pow_succ, hD]; ring
  obtain ⟨C, hC⟩ := pellY_mul_mod_cube a m (2 * r + 1)
  obtain ⟨D, hD⟩ := hsq
  refine ⟨C + ((2 * r + 1 : ℕ) : R) * D, ?_⟩
  rw [hC, Nat.add_sub_cancel, hD]
  ring

theorem map_pellX {S : Type*} [CommRing S] (f : R →+* S) (a : R) (k : ℕ) :
    f (pellX a k) = pellX (f a) k := by
  have h : f (pellX a k) = pellX (f a) k ∧ f (pellY a k) = pellY (f a) k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨ihX, ihY⟩
      constructor <;> simp [map_add, map_mul, map_sub, map_pow, ihX, ihY]
  exact h.1

theorem map_pellY {S : Type*} [CommRing S] (f : R →+* S) (a : R) (k : ℕ) :
    f (pellY a k) = pellY (f a) k := by
  have h : f (pellX a k) = pellX (f a) k ∧ f (pellY a k) = pellY (f a) k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨ihX, ihY⟩
      constructor <;> simp [map_add, map_mul, map_sub, map_pow, ihX, ihY]
  exact h.2

@[simp] theorem pellX_one_arg (k : ℕ) : pellX (1 : R) k = 1 := by
  have h : pellX (1 : R) k = 1 ∧ pellY (1 : R) k = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨ihX, ihY⟩
      constructor
      · simp [ihX, ihY]
      · simp [ihX, ihY]; ring
  exact h.1

@[simp] theorem pellY_one_arg (k : ℕ) : pellY (1 : R) k = k := by
  have h : pellX (1 : R) k = 1 ∧ pellY (1 : R) k = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨ihX, ihY⟩
      constructor
      · simp [ihX, ihY]
      · simp [ihX, ihY]; ring
  exact h.2

theorem pellY_zero_four_mul_add_one (t : ℕ) : pellY (0 : R) (4 * t + 1) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : pellY (0 : R) (4 * (t + 1) + 1) = pellY (0 : R) (4 * t + 1) := by
      have h1 : 4 * (t + 1) + 1 = (4 * t + 1) + 4 := by omega
      rw [h1, pellY_add]
      have hX4 : pellX (0 : R) 4 = 1 := by
        simp [pellX_succ, pellY_succ]
      have hY4 : pellY (0 : R) 4 = 0 := by
        simp [pellX_succ, pellY_succ]
      rw [hX4, hY4]; ring
    rw [hstep, ih]

lemma pell_congr_aux {M a b : R} (h : M ∣ a - b) (k : ℕ) :
    M ∣ pellX a k - pellX b k ∧ M ∣ pellY a k - pellY b k := by
  obtain ⟨d, hd⟩ := h
  induction k with
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | succ k ih =>
    rcases ih with ⟨⟨cX, hcX⟩, ⟨cY, hcY⟩⟩
    constructor
    · refine ⟨d * pellX a k + b * cX + d * (a + b) * pellY a k + (b ^ 2 - 1) * cY, ?_⟩
      simp only [pellX_succ]
      linear_combination pellX a k * hd + b * hcX + (a + b) * pellY a k * hd + (b ^ 2 - 1) * hcY
    · refine ⟨cX + d * pellY a k + b * cY, ?_⟩
      simp only [pellY_succ]
      linear_combination hcX + pellY a k * hd + b * hcY

theorem pellX_sub_dvd_of_dvd {M a b : R} (h : M ∣ a - b) (k : ℕ) :
    M ∣ pellX a k - pellX b k :=
  (pell_congr_aux h k).1

theorem pellY_sub_dvd_of_dvd {M a b : R} (h : M ∣ a - b) (k : ℕ) :
    M ∣ pellY a k - pellY b k :=
  (pell_congr_aux h k).2

theorem pellY_stepDown_mod_pellX (a : R) {L : ℕ} (hL : 0 < L) (k : ℕ) :
    ∃ (r : ℕ) (s : ℤ), r ≤ L ∧ s ^ 2 = 1 ∧
      ((L : ℤ) ∣ (k : ℤ) - r ∨ (L : ℤ) ∣ (k : ℤ) + r) ∧
      pellX a L ∣ pellY a k - (s : R) * pellY a r := by
  have hshift : ∀ t r' : ℕ,
      pellX a L ∣ pellY a (2 * L * t + r') - ((-1 : ℤ) ^ t : R) * pellY a r' := by
    intro t r'
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨c, hc⟩ := ih
      have hidx : 2 * L * (t + 1) + r' = (2 * L * t + r') + 2 * L := by ring
      rw [hidx, pellY_add, pellX_two_mul, pellY_two_mul]
      refine ⟨2 * pellX a L * pellY a (2 * L * t + r') +
        2 * pellY a L * pellX a (2 * L * t + r') - c, ?_⟩
      push_cast [pow_succ]
      linear_combination -hc
  have hreflect : ∀ r : ℕ, r ≤ 2 * L →
      pellX a L ∣ pellY a (2 * L - r) - pellY a r := by
    intro r hr
    have hadd : (2 * L - r) + r = 2 * L := Nat.sub_add_cancel hr
    have hsub := pellY_sub a (2 * L - r) r
    rw [hadd, pellX_two_mul, pellY_two_mul] at hsub
    refine ⟨2 * pellY a L * pellX a r - 2 * pellX a L * pellY a r, ?_⟩
    linear_combination hsub
  have h2L : 0 < 2 * L := by omega
  let t : ℕ := k / (2 * L)
  let r' : ℕ := k % (2 * L)
  have hk_eq : 2 * L * t + r' = k := Nat.div_add_mod k (2 * L)
  have hk_int : (2 : ℤ) * (L : ℤ) * (t : ℤ) + (r' : ℤ) = (k : ℤ) := by
    exact_mod_cast hk_eq
  have hr'_lt : r' < 2 * L := Nat.mod_lt k h2L
  by_cases hr'le : r' ≤ L
  · refine ⟨r', (-1 : ℤ) ^ t, hr'le, ?_, Or.inl ⟨2 * (t : ℤ), by linarith⟩, ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul]; simp
    · simpa [hk_eq] using hshift t r'
  · let r : ℕ := 2 * L - r'
    have hr_le : r ≤ L := by omega
    have hr'_eq : 2 * L - r = r' := by omega
    have hr_int : (r : ℤ) + (r' : ℤ) = 2 * (L : ℤ) := by omega
    refine ⟨r, (-1 : ℤ) ^ t, hr_le, ?_, Or.inr ⟨2 * ((t : ℤ) + 1), by linarith⟩, ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul]; simp
    · have h1 := hshift t r'
      rw [hk_eq] at h1
      have h2 := hreflect r (by omega)
      rw [hr'_eq] at h2
      obtain ⟨c₁, hc₁⟩ := h1
      obtain ⟨c₂, hc₂⟩ := h2
      refine ⟨c₁ + ((-1 : ℤ) ^ t : R) * c₂, ?_⟩
      push_cast at hc₁ ⊢
      linear_combination hc₁ + (-1 : R) ^ t * hc₂

end Algebraic

section Analytic

lemma pell_cos_aux (θ : ℝ) (k : ℕ) :
    pellX (Real.cos θ) k = Real.cos (k * θ) ∧
    Real.sin θ * pellY (Real.cos θ) k = Real.sin (k * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ihX, ihY⟩
    constructor
    · rw [pellX_succ, ihX, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add]
      have hsq : Real.cos θ ^ 2 - 1 = -(Real.sin θ ^ 2) := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [hsq]
      linear_combination -Real.sin θ * ihY
    · rw [pellY_succ, ihX, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
      linear_combination Real.cos θ * ihY

theorem pellX_cos (θ : ℝ) (k : ℕ) : pellX (Real.cos θ) k = Real.cos (k * θ) :=
  (pell_cos_aux θ k).1

theorem sin_mul_pellY_cos (θ : ℝ) (k : ℕ) :
    Real.sin θ * pellY (Real.cos θ) k = Real.sin (k * θ) :=
  (pell_cos_aux θ k).2

theorem abs_pellX_le_one_of_abs_le_half {a : ℝ} (ha : |a| ≤ 1 / 2) (k : ℕ) :
    |pellX a k| ≤ 1 := by
  have ha1 : -1 ≤ a ∧ a ≤ 1 := by
    have := abs_le.mp ha
    exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos (Real.arccos a) = a := Real.cos_arccos ha1.1 ha1.2
  rw [← hcos, pellX_cos]
  exact Real.abs_cos_le_one _

theorem abs_pellY_le_two_of_abs_le_half {a : ℝ} (ha : |a| ≤ 1 / 2) (k : ℕ) :
    |pellY a k| ≤ 2 := by
  have ha1 : -1 ≤ a ∧ a ≤ 1 := by
    have := abs_le.mp ha
    exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos (Real.arccos a) = a := Real.cos_arccos ha1.1 ha1.2
  have hsin : Real.sin (Real.arccos a) = Real.sqrt (1 - a ^ 2) := Real.sin_arccos a
  have h1a : (1 : ℝ) / 4 ≤ 1 - a ^ 2 := by
    have hsq : a ^ 2 ≤ (1 / 2) ^ 2 := by
      nlinarith [abs_le.mp ha]
    linarith
  have hsin_ge : (1 : ℝ) / 2 ≤ Real.sin (Real.arccos a) := by
    rw [hsin]
    calc (1 : ℝ) / 2 = Real.sqrt ((1 / 2) ^ 2) := by
            rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (1 - a ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hmul := sin_mul_pellY_cos (Real.arccos a) k
  rw [hcos] at hmul
  have habs : |Real.sin (Real.arccos a)| * |pellY a k| ≤ 1 := by
    rw [← abs_mul, hmul]
    exact Real.abs_sin_le_one _
  have hsin_pos : 0 < Real.sin (Real.arccos a) := by linarith
  rw [abs_of_pos hsin_pos] at habs
  nlinarith [abs_nonneg (pellY a k)]

theorem norm_pellY_succ_ge {a : ℂ} (ha : 2 ≤ ‖a‖) :
    ∀ k : ℕ, (2 * ‖a‖ - 1) * ‖pellY a k‖ ≤ ‖pellY a (k + 1)‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hge1 : 1 ≤ 2 * ‖a‖ - 1 := by linarith
    have hmono : ‖pellY a k‖ ≤ ‖pellY a (k + 1)‖ := by
      calc ‖pellY a k‖ = 1 * ‖pellY a k‖ := (one_mul _).symm
        _ ≤ (2 * ‖a‖ - 1) * ‖pellY a k‖ :=
            mul_le_mul_of_nonneg_right hge1 (norm_nonneg _)
        _ ≤ ‖pellY a (k + 1)‖ := ih
    have htri : ‖2 * a * pellY a (k + 1)‖ - ‖pellY a k‖ ≤ ‖pellY a (k + 2)‖ := by
      rw [pellY_succ_succ]
      exact norm_sub_norm_le _ _
    have hnorm2a : ‖2 * a * pellY a (k + 1)‖ = 2 * ‖a‖ * ‖pellY a (k + 1)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
    rw [hnorm2a] at htri
    linarith

theorem norm_pellY_pos {a : ℂ} (ha : 2 ≤ ‖a‖) :
    ∀ {k : ℕ}, 1 ≤ k → 0 < ‖pellY a k‖ := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hj : 0 < ‖pellY a (j + 1)‖ := ih (Nat.succ_le_succ (Nat.zero_le j))
      have hge := norm_pellY_succ_ge ha (j + 1)
      nlinarith

theorem norm_pellY_strictMono {a : ℂ} (ha : 2 ≤ ‖a‖) :
    StrictMono (fun k : ℕ => ‖pellY a k‖) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  cases k with
  | zero => simp
  | succ k =>
    have hpos := norm_pellY_pos ha (Nat.succ_le_succ (Nat.zero_le k))
    have hge := norm_pellY_succ_ge ha (k + 1)
    nlinarith

theorem norm_pellY_ge_pow {a : ℂ} (ha : 2 ≤ ‖a‖) :
    ∀ {k : ℕ}, 1 ≤ k → (2 * ‖a‖ - 1) ^ (k - 1) ≤ ‖pellY a k‖ := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hj : (2 * ‖a‖ - 1) ^ j ≤ ‖pellY a (j + 1)‖ := by
        simpa using ih (Nat.succ_le_succ (Nat.zero_le j))
      have hstep := norm_pellY_succ_ge ha (j + 1)
      have hpos : 0 ≤ 2 * ‖a‖ - 1 := by linarith
      calc (2 * ‖a‖ - 1) ^ (j + 1)
          = (2 * ‖a‖ - 1) * (2 * ‖a‖ - 1) ^ j := by rw [pow_succ']
        _ ≤ (2 * ‖a‖ - 1) * ‖pellY a (j + 1)‖ := mul_le_mul_of_nonneg_left hj hpos
        _ ≤ ‖pellY a (j + 2)‖ := hstep

theorem norm_pellX_ge_mul_norm_pellY {a : ℂ} (ha : 2 ≤ ‖a‖) {k : ℕ} (hk : 1 ≤ k) :
    (‖a‖ - 1) * ‖pellY a k‖ ≤ ‖pellX a k‖ := by
  cases k with
  | zero => omega
  | succ j =>
    have hmono : ‖pellY a j‖ ≤ ‖pellY a (j + 1)‖ :=
      (norm_pellY_strictMono ha).monotone (Nat.le_succ j)
    have htri : ‖a * pellY a (j + 1)‖ - ‖pellY a j‖ ≤ ‖pellX a (j + 1)‖ := by
      rw [pellX_succ_eq]
      exact norm_sub_norm_le _ _
    rw [norm_mul] at htri
    linarith

end Analytic

section DenefFundamentalUnit

variable {K : Type*} [Field K] [NumberField K]

theorem one_le_prod_infinitePlace_of_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    (1 : ℝ) ≤ ∏ w : InfinitePlace K, w (x : K) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm]
  rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

lemma real_pell_bounds {a u v : ℝ} (ha : |a| ≤ 1 / 2)
    (heq : u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1) :
    |u| ≤ 1 ∧ |v| ≤ 2 := by
  have h1a : (3 : ℝ) / 4 ≤ 1 - a ^ 2 := by
    have hsq : a ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [abs_le.mp ha]
    linarith
  have hsum : u ^ 2 + (1 - a ^ 2) * v ^ 2 = 1 := by linarith
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
  have hv2 : v ^ 2 ≤ 4 := by nlinarith [sq_nonneg u, sq_nonneg v]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

theorem card_infinitePlace_erase_le [DecidableEq (InfinitePlace K)]
    (w₀ : InfinitePlace K) :
    (Finset.univ.erase w₀).card ≤ Module.finrank ℚ K := by
  have hcard : Fintype.card (InfinitePlace K) ≤ Module.finrank ℚ K := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  calc (Finset.univ.erase w₀).card
      ≤ (Finset.univ : Finset (InfinitePlace K)).card :=
        Finset.card_le_card (Finset.erase_subset _ _)
    _ = Fintype.card (InfinitePlace K) := Finset.card_univ
    _ ≤ Module.finrank ℚ K := hcard

omit [NumberField K] in

theorem mult_pos_and_le_two (w : InfinitePlace K) : 1 ≤ w.mult ∧ w.mult ≤ 2 := by
  unfold InfinitePlace.mult
  split_ifs <;> omega

lemma pell_step_preserves {R : Type*} [CommRing R] {a u v u' v' : R} {s : ℤ}
    (hs : s ^ 2 = 1)
    (hu' : u' = a * u + (s : R) * (a ^ 2 - 1) * v)
    (hv' : v' = (s : R) * u + a * v)
    (hsol : ∃ (m : ℕ) (ε₁ ε₂ : ℤ), ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
      u' = (ε₁ : R) * pellX a m ∧ v' = (ε₂ : R) * pellY a m) :
    ∃ (m : ℕ) (ε₁ ε₂ : ℤ), ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
      u = (ε₁ : R) * pellX a m ∧ v = (ε₂ : R) * pellY a m := by
  have hsR : (s : R) ^ 2 = 1 := by rw [← Int.cast_pow, hs, Int.cast_one]
  have hu_inv : u = a * u' - (s : R) * (a ^ 2 - 1) * v' := by
    rw [hu', hv']
    linear_combination (a ^ 2 - 1) * u * hsR
  have hv_inv : v = -(s : R) * u' + a * v' := by
    rw [hu', hv']
    linear_combination (a ^ 2 - 1) * v * hsR
  obtain ⟨m, ε₁, ε₂, hε₁, hε₂, hu'eq, hv'eq⟩ := hsol
  have hε₁_cases : ε₁ = 1 ∨ ε₁ = -1 := sq_eq_one_iff.mp hε₁
  have hε₂_cases : ε₂ = 1 ∨ ε₂ = -1 := sq_eq_one_iff.mp hε₂
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  by_cases hsign : -s * ε₁ = ε₂
  · refine ⟨m + 1, ε₁, ε₂, hε₁, hε₂, ?_, ?_⟩
    · rw [hu_inv, hu'eq, hv'eq, pellX_succ]
      have h1 : -(s : R) * (ε₂ : R) = (ε₁ : R) := by
        have hZ : -s * ε₂ = ε₁ := by
          rcases hε₁_cases with rfl | rfl <;> rcases hε₂_cases with rfl | rfl <;>
            rcases hs_cases with rfl | rfl <;> omega
        rw [← Int.cast_neg, ← Int.cast_mul, hZ]
      linear_combination (a ^ 2 - 1) * pellY a m * h1
    · rw [hv_inv, hu'eq, hv'eq, pellY_succ]
      have h2 : -(s : R) * (ε₁ : R) = (ε₂ : R) := by
        rw [← Int.cast_neg, ← Int.cast_mul, hsign]
      linear_combination pellX a m * h2
  · have hsign' : s * ε₁ = ε₂ := by
      rcases hε₁_cases with rfl | rfl <;> rcases hε₂_cases with rfl | rfl <;>
        rcases hs_cases with rfl | rfl <;> omega
    cases m with
    | zero =>
      refine ⟨1, ε₁, -ε₂, hε₁, by simpa using hε₂, ?_, ?_⟩
      · rw [hu_inv, hu'eq, hv'eq]; simp; ring
      · rw [hv_inv, hu'eq, hv'eq]
        have h2 : -(s : R) * (ε₁ : R) = -(ε₂ : R) := by
          have hZ : -s * ε₁ = -ε₂ := by linarith
          rw [← Int.cast_neg, ← Int.cast_mul, hZ, Int.cast_neg]
        simp only [pellX_zero, pellY_zero, pellY_one, mul_one, mul_zero, add_zero, Int.cast_neg]
        exact h2
    | succ k =>
      refine ⟨k, ε₁, ε₂, hε₁, hε₂, ?_, ?_⟩
      · rw [hu_inv, hu'eq, hv'eq, pellX_succ, pellY_succ]
        have h1 : (s : R) * (ε₂ : R) = (ε₁ : R) := by
          have hZ : s * ε₂ = ε₁ := by
            rcases hε₁_cases with rfl | rfl <;> rcases hε₂_cases with rfl | rfl <;>
              rcases hs_cases with rfl | rfl <;> omega
          rw [← Int.cast_mul, hZ]
        linear_combination -(a ^ 2 - 1) * (pellX a k + a * pellY a k) * h1
      · rw [hv_inv, hu'eq, hv'eq, pellX_succ, pellY_succ]
        have h2 : (s : R) * (ε₁ : R) = (ε₂ : R) := by rw [← Int.cast_mul, hsign']
        linear_combination -(a * pellX a k + (a ^ 2 - 1) * pellY a k) * h2

theorem denef_fundamental_unit {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {a : 𝓞 K} (ha_small : ∀ w : InfinitePlace K, w ≠ w₀ → w (a : K) ≤ 1 / 2)
    (ha_big : (2 : ℝ) ^ (2 * Module.finrank ℚ K + 2) < w₀ (a : K))
    {x y : 𝓞 K} (hxy : x ^ 2 - (a ^ 2 - 1) * y ^ 2 = 1) :
    ∃ (m : ℕ) (ε₁ ε₂ : ℤ), ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
      x = (ε₁ : 𝓞 K) * pellX a m ∧ y = (ε₂ : 𝓞 K) * pellY a m := by
  classical
  set n := Module.finrank ℚ K
  have hreal_bound : ∀ {u v : 𝓞 K}, u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 →
      ∀ w : InfinitePlace K, w ≠ w₀ → w (v : K) ≤ 2 := by
    intro u v huv w hw
    have hr := hreal w hw
    let σ := InfinitePlace.embedding_of_isReal hr
    have hσ_abs : ∀ z : K, |σ z| = w z := fun z => by
      rw [← Real.norm_eq_abs]
      exact InfinitePlace.norm_embedding_of_isReal hr z
    have ha' : |σ (a : K)| ≤ 1 / 2 := by
      rw [hσ_abs]; exact ha_small w hw
    have heq : (σ (u : K)) ^ 2 - ((σ (a : K)) ^ 2 - 1) * (σ (v : K)) ^ 2 = 1 := by
      have hK : ((u : K)) ^ 2 - ((a : K) ^ 2 - 1) * ((v : K)) ^ 2 = 1 := by
        exact_mod_cast huv
      have := congrArg σ hK
      simpa [map_sub, map_mul, map_pow, map_one] using this
    have hv' := (real_pell_bounds ha' heq).2
    rw [← hσ_abs]
    exact hv'
  have hv_lower : ∀ {u v : 𝓞 K}, u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 → v ≠ 0 →
      ((2 : ℝ) ^ n)⁻¹ ≤ w₀ (v : K) := by
    intro u v huv hv0
    have hprod := one_le_prod_infinitePlace_of_ne_zero hv0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (v : K) ^ w.mult ≤ (2 : ℝ) ^ n := by
      calc ∏ w ∈ Finset.univ.erase w₀, w (v : K) ^ w.mult
          ≤ ∏ _w ∈ Finset.univ.erase w₀, (2 : ℝ) := by
            refine Finset.prod_le_prod
              (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
            have hne : w ≠ w₀ := Finset.ne_of_mem_erase hw
            have hmw : w.mult = 1 := by simp [InfinitePlace.mult, hreal w hne]
            rw [hmw, pow_one]
            exact hreal_bound huv w hne
        _ = (2 : ℝ) ^ (Finset.univ.erase w₀).card := Finset.prod_const _
        _ ≤ (2 : ℝ) ^ n :=
            pow_le_pow_right₀ (by norm_num) (card_infinitePlace_erase_le w₀)
    have hw₀_pow : ((2 : ℝ) ^ n)⁻¹ ≤ w₀ (v : K) ^ w₀.mult := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [inv_le_iff_one_le_mul₀' hpos]
      calc (1 : ℝ) ≤ w₀ (v : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (v : K) ^ w.mult := hprod
        _ ≤ w₀ (v : K) ^ w₀.mult * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _)
        _ = (2 : ℝ) ^ n * w₀ (v : K) ^ w₀.mult := mul_comm _ _
    by_contra hlt
    push Not at hlt
    have hlt1 : w₀ (v : K) < 1 :=
      lt_of_lt_of_le hlt (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have hpow_le : w₀ (v : K) ^ w₀.mult ≤ w₀ (v : K) :=
      pow_le_of_le_one (apply_nonneg _ _) hlt1.le
        (Nat.one_le_iff_ne_zero.mp (mult_pos_and_le_two w₀).1)
    linarith
  have hzero_sol : ∀ {u v : 𝓞 K}, u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 → v = 0 →
      ∃ (m : ℕ) (ε₁ ε₂ : ℤ), ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
        u = (ε₁ : 𝓞 K) * pellX a m ∧ v = (ε₂ : 𝓞 K) * pellY a m := by
    intro u v huv hv0
    rw [hv0] at huv
    have hu2 : u ^ 2 = 1 := by linear_combination huv
    rcases sq_eq_one_iff.mp hu2 with rfl | rfl
    · exact ⟨0, 1, 1, by norm_num, by norm_num, by simp, by simp [hv0]⟩
    · exact ⟨0, -1, 1, by norm_num, by norm_num, by simp, by simp [hv0]⟩
  have hstep_min : ∀ {u v : 𝓞 K}, u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 → v ≠ 0 →
      ∃ (s : ℤ), s ^ 2 = 1 ∧
        w₀ (((s : 𝓞 K) * u + a * v : 𝓞 K) : K) ≤
          (w₀ (v : K) ^ 2 + 1) / (w₀ (a : K) * w₀ (v : K)) := by
    intro u v huv hv0
    let vpos : 𝓞 K := u + a * v
    let vneg : 𝓞 K := -u + a * v
    have hsum : (vpos : K) + (vneg : K) = 2 * (a : K) * (v : K) := by
      simp only [vpos, vneg, map_add, map_neg, map_mul]; ring
    have hprod_eq : (vpos : K) * (vneg : K) = (v : K) ^ 2 - 1 := by
      have hK : ((u : K)) ^ 2 - ((a : K) ^ 2 - 1) * ((v : K)) ^ 2 = 1 := by exact_mod_cast huv
      simp only [vpos, vneg, map_add, map_neg, map_mul]
      linear_combination -hK
    have hw₀_add : ∀ z₁ z₂ : K, w₀ (z₁ + z₂) ≤ w₀ z₁ + w₀ z₂ := fun z₁ z₂ => by
      simp only [← InfinitePlace.norm_embedding_eq, map_add]
      exact norm_add_le _ _
    have h2av : 2 * w₀ (a : K) * w₀ (v : K) ≤ w₀ (vpos : K) + w₀ (vneg : K) := by
      have h1 : w₀ ((vpos : K) + (vneg : K)) ≤ w₀ (vpos : K) + w₀ (vneg : K) :=
        hw₀_add _ _
      rw [hsum, map_mul, map_mul, show w₀ (2 : K) = 2 by
        rw [← InfinitePlace.norm_embedding_eq, map_ofNat, Complex.norm_ofNat]] at h1
      exact h1
    have hprod_le : w₀ (vpos : K) * w₀ (vneg : K) ≤ w₀ (v : K) ^ 2 + 1 := by
      rw [← map_mul, hprod_eq, sub_eq_add_neg]
      calc w₀ ((v : K) ^ 2 + (-1 : K))
          ≤ w₀ ((v : K) ^ 2) + w₀ (-1 : K) := hw₀_add _ _
        _ = w₀ (v : K) ^ 2 + 1 := by
          simp only [← InfinitePlace.norm_embedding_eq, map_pow, map_neg, map_one,
            norm_neg, norm_one]
    have hv_pos : 0 < w₀ (v : K) :=
      InfinitePlace.pos_iff.mpr (by exact_mod_cast hv0)
    have ha_pos : 0 < w₀ (a : K) := lt_trans (by positivity) ha_big
    by_cases hle : w₀ (vpos : K) ≤ w₀ (vneg : K)
    · have hbig : w₀ (a : K) * w₀ (v : K) ≤ w₀ (vneg : K) := by linarith
      refine ⟨1, by norm_num, ?_⟩
      have hvpos_eq : (((1 : ℤ) : 𝓞 K) * u + a * v : 𝓞 K) = vpos := by simp [vpos]
      rw [hvpos_eq, le_div_iff₀ (mul_pos ha_pos hv_pos)]
      calc w₀ (vpos : K) * (w₀ (a : K) * w₀ (v : K))
          ≤ w₀ (vpos : K) * w₀ (vneg : K) :=
            mul_le_mul_of_nonneg_left hbig (apply_nonneg _ _)
        _ ≤ w₀ (v : K) ^ 2 + 1 := hprod_le
    · have hbig : w₀ (a : K) * w₀ (v : K) ≤ w₀ (vpos : K) := by linarith
      refine ⟨-1, by norm_num, ?_⟩
      have hvneg_eq : (((-1 : ℤ) : 𝓞 K) * u + a * v : 𝓞 K) = vneg := by simp [vneg]
      rw [hvneg_eq, le_div_iff₀ (mul_pos ha_pos hv_pos)]
      calc w₀ (vneg : K) * (w₀ (a : K) * w₀ (v : K))
          ≤ w₀ (vneg : K) * w₀ (vpos : K) :=
            mul_le_mul_of_nonneg_left hbig (apply_nonneg _ _)
        _ = w₀ (vpos : K) * w₀ (vneg : K) := mul_comm _ _
        _ ≤ w₀ (v : K) ^ 2 + 1 := hprod_le
  have hmain : ∀ (N : ℕ) (u v : 𝓞 K), u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 →
      w₀ (v : K) < (2 : ℝ) ^ N →
      ∃ (m : ℕ) (ε₁ ε₂ : ℤ), ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
        u = (ε₁ : 𝓞 K) * pellX a m ∧ v = (ε₂ : 𝓞 K) * pellY a m := by
    intro N
    induction N with
    | zero =>
      intro u v huv hlt
      by_cases hv0 : v = 0
      · exact hzero_sol huv hv0
      · obtain ⟨s, hs, hbound⟩ := hstep_min huv hv0
        let u' : 𝓞 K := a * u + (s : 𝓞 K) * (a ^ 2 - 1) * v
        let v' : 𝓞 K := (s : 𝓞 K) * u + a * v
        have hsO : (s : 𝓞 K) ^ 2 = 1 := by rw [← Int.cast_pow, hs, Int.cast_one]
        have huv' : u' ^ 2 - (a ^ 2 - 1) * v' ^ 2 = 1 := by
          simp only [u', v']
          linear_combination huv - (a ^ 2 - 1) * u ^ 2 * hsO + (a ^ 2 - 1) ^ 2 * v ^ 2 * hsO
        have hv_ge := hv_lower huv hv0
        have hlt1 : w₀ (v : K) < 1 := by simpa using hlt
        have hv'_lt : w₀ (v' : K) < ((2 : ℝ) ^ n)⁻¹ := by
          have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have ha_pos : (0 : ℝ) < w₀ (a : K) := lt_trans (by positivity) ha_big
          have hv_pos : (0 : ℝ) < w₀ (v : K) := lt_of_lt_of_le (inv_pos.mpr h2n_pos) hv_ge
          have hnum : w₀ (v : K) ^ 2 + 1 < 2 := by nlinarith [apply_nonneg w₀ (v : K)]
          have hden : (2 : ℝ) ^ (n + 2) < w₀ (a : K) * w₀ (v : K) := by
            have hpow_eq : (2 : ℝ) ^ (2 * n + 2) * ((2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (n + 2) := by
              rw [show 2 * n + 2 = (n + 2) + n by omega, pow_add]
              field_simp [h2n_pos.ne']
            calc (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (2 * n + 2) * ((2 : ℝ) ^ n)⁻¹ := hpow_eq.symm
              _ < w₀ (a : K) * ((2 : ℝ) ^ n)⁻¹ :=
                  mul_lt_mul_of_pos_right ha_big (inv_pos.mpr h2n_pos)
              _ ≤ w₀ (a : K) * w₀ (v : K) := mul_le_mul_of_nonneg_left hv_ge ha_pos.le
          have hfrac : (w₀ (v : K) ^ 2 + 1) / (w₀ (a : K) * w₀ (v : K)) < ((2 : ℝ) ^ n)⁻¹ := by
            rw [div_lt_iff₀ (mul_pos ha_pos hv_pos)]
            calc w₀ (v : K) ^ 2 + 1 < 2 := hnum
              _ < ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n + 2) := by
                  rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
                  field_simp [h2n_pos.ne']
                  norm_num
              _ < ((2 : ℝ) ^ n)⁻¹ * (w₀ (a : K) * w₀ (v : K)) :=
                  mul_lt_mul_of_pos_left hden (inv_pos.mpr h2n_pos)
          exact lt_of_le_of_lt hbound hfrac
        have hv'0 : v' = 0 := by
          by_contra hne
          exact not_le_of_gt hv'_lt (hv_lower huv' hne)
        exact pell_step_preserves hs rfl rfl (hzero_sol huv' hv'0)
    | succ N ih =>
      intro u v huv hlt
      by_cases hsmall : w₀ (v : K) < 1
      · exact ih u v huv (lt_of_lt_of_le hsmall (one_le_pow₀ (by norm_num)))
      · push Not at hsmall
        have hv0 : v ≠ 0 := by
          intro h0
          simp [h0] at hsmall
          linarith
        obtain ⟨s, hs, hbound⟩ := hstep_min huv hv0
        let u' : 𝓞 K := a * u + (s : 𝓞 K) * (a ^ 2 - 1) * v
        let v' : 𝓞 K := (s : 𝓞 K) * u + a * v
        have hsO : (s : 𝓞 K) ^ 2 = 1 := by rw [← Int.cast_pow, hs, Int.cast_one]
        have huv' : u' ^ 2 - (a ^ 2 - 1) * v' ^ 2 = 1 := by
          simp only [u', v']
          linear_combination huv - (a ^ 2 - 1) * u ^ 2 * hsO + (a ^ 2 - 1) ^ 2 * v ^ 2 * hsO
        have ha4 : (4 : ℝ) < w₀ (a : K) := by
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ (2 * n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ < w₀ (a : K) := ha_big
        have hv'_lt : w₀ (v' : K) < (2 : ℝ) ^ N := by
          have hv_pos : 0 < w₀ (v : K) := lt_of_lt_of_le zero_lt_one hsmall
          have ha_pos : 0 < w₀ (a : K) := by linarith
          have hfrac : (w₀ (v : K) ^ 2 + 1) / (w₀ (a : K) * w₀ (v : K)) < w₀ (v : K) / 2 := by
            rw [div_lt_div_iff₀ (mul_pos ha_pos hv_pos) (by norm_num)]
            have h1 : (w₀ (v : K) ^ 2 + 1) * 2 ≤ 4 * w₀ (v : K) ^ 2 := by nlinarith
            have h2 : 4 * w₀ (v : K) ^ 2 < w₀ (a : K) * w₀ (v : K) ^ 2 :=
              mul_lt_mul_of_pos_right ha4 (sq_pos_of_pos hv_pos)
            nlinarith
          have hhalf : w₀ (v : K) / 2 < (2 : ℝ) ^ N := by
            rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), ← pow_succ]
            exact hlt
          exact lt_trans (lt_of_le_of_lt hbound hfrac) hhalf
        exact pell_step_preserves hs rfl rfl (ih u' v' huv' hv'_lt)
  obtain ⟨N, hN⟩ := exists_nat_gt (w₀ (y : K))
  have hlt : w₀ (y : K) < (2 : ℝ) ^ N :=
    lt_trans hN (by exact_mod_cast Nat.lt_two_pow_self)
  exact hmain N x y hxy hlt

end DenefFundamentalUnit

section Approximation

variable {K : Type*} [Field K] [NumberField K]

theorem exists_mul_approx_at_realPlaces {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {D : 𝓞 K} (hD : D ≠ 0)
    (t : {w : InfinitePlace K // w ≠ w₀} → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : 𝓞 K, ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      |InfinitePlace.embedding_of_isReal (hreal w hw) ((D * c : 𝓞 K) : K) - t ⟨w, hw⟩| < ε := by
  classical
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K w₀
  let b := mixedEmbedding.latticeBasis K
  let A : ℝ := ∑ i, ‖b i‖ + 1
  have hA_pos : 0 < A := by
    have : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  have hu_lt : ∀ w : InfinitePlace K, w ≠ w₀ → w ((u : 𝓞 K) : K) < 1 := by
    intro w hw
    have hlog := hu w hw
    have hpos : 0 < w ((u : 𝓞 K) : K) :=
      InfinitePlace.pos_iff.mpr (by exact_mod_cast u.ne_zero)
    exact (Real.log_neg_iff hpos).mp hlog
  have hex_k : ∀ w : {w : InfinitePlace K // w ≠ w₀},
      ∃ k : ℕ, w.1 (D : K) * w.1 ((u : 𝓞 K) : K) ^ k * A < ε := by
    intro ⟨w, hw⟩
    have h1 := hu_lt w hw
    have h0 : 0 ≤ w ((u : 𝓞 K) : K) := apply_nonneg _ _
    have htend : Filter.Tendsto (fun k : ℕ => w (D : K) * w ((u : 𝓞 K) : K) ^ k * A)
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun k : ℕ => w ((u : 𝓞 K) : K) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
      simpa using (hpow.const_mul (w (D : K))).mul_const A
    have hev := (tendsto_order.mp htend).2 ε hε
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev
    exact ⟨k, hk k le_rfl⟩
  choose kf hkf using hex_k
  let k : ℕ := Finset.univ.sup kf
  have hk_all : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      w (D : K) * w ((u : 𝓞 K) : K) ^ k * A < ε := by
    intro w hw
    have hle : kf ⟨w, hw⟩ ≤ k :=
      Finset.le_sup (f := kf) (Finset.mem_univ (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀}))
    have hpow : w ((u : 𝓞 K) : K) ^ k ≤ w ((u : 𝓞 K) : K) ^ kf ⟨w, hw⟩ :=
      pow_le_pow_of_le_one (apply_nonneg _ _) (hu_lt w hw).le hle
    have hD_nn : 0 ≤ w (D : K) := apply_nonneg _ _
    calc w (D : K) * w ((u : 𝓞 K) : K) ^ k * A
        ≤ w (D : K) * w ((u : 𝓞 K) : K) ^ kf ⟨w, hw⟩ * A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD_nn) hA_pos.le
      _ < ε := hkf ⟨w, hw⟩
  let z : mixedEmbedding.mixedSpace K :=
    (fun w => if hw : w.1 = w₀ then 0 else
        t ⟨w.1, hw⟩ / (InfinitePlace.embedding_of_isReal w.2 (D : K) *
          InfinitePlace.embedding_of_isReal w.2 ((u : 𝓞 K) : K) ^ k),
      fun _ => 0)
  have hfloor : ((ZSpan.floor b z : Submodule.span ℤ (Set.range b)) :
      mixedEmbedding.mixedSpace K) ∈ mixedEmbedding.integerLattice K := by
    rw [← mixedEmbedding.span_latticeBasis K]
    exact (ZSpan.floor b z).property
  obtain ⟨y, hy⟩ := hfloor
  replace hy : mixedEmbedding K (y : K) = ZSpan.floor b z := by simpa using hy
  refine ⟨(u : 𝓞 K) ^ k * y, fun w hw => ?_⟩
  let hr := hreal w hw
  let σ := InfinitePlace.embedding_of_isReal hr
  have hD_ne : σ (D : K) ≠ 0 := by
    rw [map_ne_zero_iff σ σ.injective]
    exact_mod_cast hD
  have hu_ne : σ ((u : 𝓞 K) : K) ≠ 0 := by
    rw [map_ne_zero_iff σ σ.injective]
    exact_mod_cast u.ne_zero
  have hden_ne : σ (D : K) * σ ((u : 𝓞 K) : K) ^ k ≠ 0 :=
    mul_ne_zero hD_ne (pow_ne_zero k hu_ne)
  have hdiff : σ (((D * ((u : 𝓞 K) ^ k * y) : 𝓞 K) : K)) - t ⟨w, hw⟩ =
      (σ (D : K) * σ ((u : 𝓞 K) : K) ^ k) * (σ (y : K) - z.1 ⟨w, hr⟩) := by
    have hz_eq : z.1 ⟨w, hr⟩ = t ⟨w, hw⟩ / (σ (D : K) * σ ((u : 𝓞 K) : K) ^ k) := by
      simp [z, hw, σ]
    rw [hz_eq, mul_sub, mul_div_cancel₀ _ hden_ne]
    simp only [map_mul, map_pow]
    ring
  have hfract_le : |σ (y : K) - z.1 ⟨w, hr⟩| ≤ A := by
    have hcomp : |(ZSpan.fract b z).1 ⟨w, hr⟩| = |σ (y : K) - z.1 ⟨w, hr⟩| := by
      rw [ZSpan.fract_apply, ← hy, abs_sub_comm]
      rfl
    rw [← hcomp]
    calc |(ZSpan.fract b z).1 ⟨w, hr⟩|
        = mixedEmbedding.normAtPlace w (ZSpan.fract b z) := by
          rw [mixedEmbedding.normAtPlace_apply_of_isReal hr, Real.norm_eq_abs]
      _ ≤ ‖ZSpan.fract b z‖ := by
          rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
          exact Finset.le_sup' (fun v => mixedEmbedding.normAtPlace v (ZSpan.fract b z))
            (Finset.mem_univ w)
      _ ≤ ∑ i, ‖b i‖ := ZSpan.norm_fract_le b z
      _ ≤ A := by linarith
  rw [hdiff, abs_mul, abs_mul, abs_pow]
  have hnormD : |σ (D : K)| = w (D : K) := by
    simpa [Real.norm_eq_abs] using InfinitePlace.norm_embedding_of_isReal hr (D : K)
  have hnormu : |σ ((u : 𝓞 K) : K)| = w ((u : 𝓞 K) : K) := by
    simpa [Real.norm_eq_abs] using InfinitePlace.norm_embedding_of_isReal hr ((u : 𝓞 K) : K)
  rw [hnormD, hnormu]
  calc w (D : K) * w ((u : 𝓞 K) : K) ^ k * |σ (y : K) - z.1 ⟨w, hr⟩|
      ≤ w (D : K) * w ((u : 𝓞 K) : K) ^ k * A :=
        mul_le_mul_of_nonneg_left hfract_le (mul_nonneg (apply_nonneg _ _)
          (pow_nonneg (apply_nonneg _ _) _))
    _ < ε := hk_all w hw

theorem exists_pos_nat_cos_gt_half {ι : Type*} [Finite ι] (φ : ι → ℝ) :
    ∃ s : ℕ, 0 < s ∧ ∀ i : ι, (1 : ℝ) / 2 < Real.cos ((s : ℝ) * φ i) := by
  classical
  let _ := Fintype.ofFinite ι
  let M : ℕ := 7
  let box : Fin (M ^ Fintype.card ι + 1) → (ι → Fin M) := fun j i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((j : ℝ) * φ i / (2 * Real.pi))), by
      have h0 : 0 ≤ Int.fract ((j : ℝ) * φ i / (2 * Real.pi)) := Int.fract_nonneg _
      have h1 : Int.fract ((j : ℝ) * φ i / (2 * Real.pi)) < 1 := Int.fract_lt_one _
      have hlt : (M : ℝ) * Int.fract ((j : ℝ) * φ i / (2 * Real.pi)) < (M : ℝ) := by
        nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hlt⟩
  have hcard : Fintype.card (ι → Fin M) < Fintype.card (Fin (M ^ Fintype.card ι + 1)) := by
    simp [Fintype.card_pi]
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have horder : ∃ a b : Fin (M ^ Fintype.card ι + 1), a.1 < b.1 ∧ box a = box b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j₁, j₂, hlt, heq⟩
    · exact ⟨j₂, j₁, hgt, heq.symm⟩
  obtain ⟨a, b, hab, hbox⟩ := horder
  let s : ℕ := b.1 - a.1
  have hs_pos : 0 < s := Nat.sub_pos_of_lt hab
  refine ⟨s, hs_pos, fun i => ?_⟩
  have hbi := congrArg (fun f => (f i).1) hbox
  dsimp only [box] at hbi
  let fa := Int.fract ((a.1 : ℝ) * φ i / (2 * Real.pi))
  let fb := Int.fract ((b.1 : ℝ) * φ i / (2 * Real.pi))
  have hfa_ge : ((Nat.floor ((7 : ℝ) * fa) : ℕ) : ℝ) ≤ (7 : ℝ) * fa :=
    Nat.floor_le (by positivity)
  have hfa_lt : (7 : ℝ) * fa < ((Nat.floor ((7 : ℝ) * fa) : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hfb_ge : ((Nat.floor ((7 : ℝ) * fb) : ℕ) : ℝ) ≤ (7 : ℝ) * fb :=
    Nat.floor_le (by positivity)
  have hfb_lt : (7 : ℝ) * fb < ((Nat.floor ((7 : ℝ) * fb) : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hfl_eq : ((Nat.floor ((7 : ℝ) * fa) : ℕ) : ℝ) = ((Nat.floor ((7 : ℝ) * fb) : ℕ) : ℝ) := by
    have hbi' : Nat.floor ((7 : ℝ) * fa) = Nat.floor ((7 : ℝ) * fb) := by
      simpa [M, fa, fb] using hbi
    exact_mod_cast hbi'
  have hdiff_abs : |fb - fa| < 1 / 7 := by
    rw [abs_lt]
    constructor <;> linarith
  let k : ℤ := ⌊(b.1 : ℝ) * φ i / (2 * Real.pi)⌋ - ⌊(a.1 : ℝ) * φ i / (2 * Real.pi)⌋
  have hs_real : (s : ℝ) = (b.1 : ℝ) - (a.1 : ℝ) := Nat.cast_sub hab.le
  have hangle : (s : ℝ) * φ i - (k : ℝ) * (2 * Real.pi) = (fb - fa) * (2 * Real.pi) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [fb, fa, Int.fract, k, Int.cast_sub, hs_real]
    field_simp [h2pi]
    ring
  have hper : Real.cos ((s : ℝ) * φ i) = Real.cos ((fb - fa) * (2 * Real.pi)) := by
    have h1 : (s : ℝ) * φ i = (fb - fa) * (2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by
      linarith [hangle]
    rw [h1, Real.cos_add_int_mul_two_pi]
  rw [hper, ← Real.cos_abs]
  have habs_lt : |(fb - fa) * (2 * Real.pi)| < Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  rw [← hpi3]
  exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩)
    (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) habs_lt

end Approximation

end Manin72Full.Shlapentokh
end

section
namespace Manin72Full.Shlapentokh

open NumberField

noncomputable def shlapentokhBound (K : Type*) [Field K] [NumberField K] : ℕ :=
  2 ^ (10 * Module.finrank ℚ K + 10)

section UnifiedPredicate

variable {K : Type*} [Field K] [NumberField K]

def ShlapentokhIntPred (w₀ : InfinitePlace K)
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal) (z : 𝓞 K) : Prop :=
  let B : ℕ := shlapentokhBound K
  ∃ b c x₁ y₁ X_L Y_L t₁ a t₂ t₃ u v t₄ t₅ : 𝓞 K,
    z ≠ 0 ∧
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((z - 1 : 𝓞 K) : K)) ∧
    b ≠ 0 ∧
    b = z * c ∧
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((1 - (B : 𝓞 K) * z ^ 2 * b : 𝓞 K) : K) ∧
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((1 + (B : 𝓞 K) * z ^ 2 * b : 𝓞 K) : K)) ∧
    x₁ ^ 2 - (b ^ 2 - 1) * y₁ ^ 2 = 1 ∧
    y₁ ≠ 0 ∧ y₁ - 1 ≠ 0 ∧ y₁ + 1 ≠ 0 ∧
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * y₁ - 1 : 𝓞 K) : K)) ∧
    X_L ^ 2 - (b ^ 2 - 1) * Y_L ^ 2 = 1 ∧
    Y_L ≠ 0 ∧
    Y_L = y₁ ^ 2 * t₁ ∧
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * X_L - 1 : 𝓞 K) : K)) ∧
    a ≠ 0 ∧
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((1 - (B : 𝓞 K) * a : 𝓞 K) : K) ∧
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((1 + (B : 𝓞 K) * a : 𝓞 K) : K)) ∧
    a - b = X_L * t₂ ∧
    a - 1 = y₁ * t₃ ∧
    u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 ∧
    v - y₁ = X_L * t₄ ∧
    v - z = y₁ * t₅

theorem shlapentokhIntPred_iff (w₀ : InfinitePlace K)
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal) (z : 𝓞 K) :
    ShlapentokhIntPred w₀ hreal z ↔
      ∃ b c x₁ y₁ X_L Y_L t₁ a t₂ t₃ u v t₄ t₅ : 𝓞 K,
        z ≠ 0 ∧
        (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
          0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((z - 1 : 𝓞 K) : K)) ∧
        b ≠ 0 ∧
        b = z * c ∧
        (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
          0 < InfinitePlace.embedding_of_isReal (hreal w hw)
            ((1 - (shlapentokhBound K : 𝓞 K) * z ^ 2 * b : 𝓞 K) : K) ∧
          0 < InfinitePlace.embedding_of_isReal (hreal w hw)
            ((1 + (shlapentokhBound K : 𝓞 K) * z ^ 2 * b : 𝓞 K) : K)) ∧
        x₁ ^ 2 - (b ^ 2 - 1) * y₁ ^ 2 = 1 ∧
        y₁ ≠ 0 ∧ y₁ - 1 ≠ 0 ∧ y₁ + 1 ≠ 0 ∧
        (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
          0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * y₁ - 1 : 𝓞 K) : K)) ∧
        X_L ^ 2 - (b ^ 2 - 1) * Y_L ^ 2 = 1 ∧
        Y_L ≠ 0 ∧
        Y_L = y₁ ^ 2 * t₁ ∧
        (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
          0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * X_L - 1 : 𝓞 K) : K)) ∧
        a ≠ 0 ∧
        (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
          0 < InfinitePlace.embedding_of_isReal (hreal w hw)
            ((1 - (shlapentokhBound K : 𝓞 K) * a : 𝓞 K) : K) ∧
          0 < InfinitePlace.embedding_of_isReal (hreal w hw)
            ((1 + (shlapentokhBound K : 𝓞 K) * a : 𝓞 K) : K)) ∧
        a - b = X_L * t₂ ∧
        a - 1 = y₁ * t₃ ∧
        u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 ∧
        v - y₁ = X_L * t₄ ∧
        v - z = y₁ * t₅ := by rfl

lemma sixteen_pow_ge_sq {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) + 1) ^ 2 ≤ (16 : ℝ) ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero => norm_num
      | succ l =>
        have hih := ih (by omega)
        have h1 : ((l + 2 : ℕ) : ℝ) + 1 = (l : ℝ) + 3 := by push_cast; ring
        have h2 : ((l + 3 : ℕ) : ℝ) + 1 = (l : ℝ) + 4 := by push_cast; ring
        have hpow : (16 : ℝ) ^ (l + 2) = 16 * (16 : ℝ) ^ (l + 1) := by rw [pow_succ']
        simp only [Nat.add_sub_cancel] at hih ⊢
        rw [h1] at hih
        rw [h2, hpow]
        nlinarith [sq_nonneg ((l : ℝ))]

lemma erase_nonempty_of_nrRealPlaces_pos [DecidableEq (InfinitePlace K)]
    {w₀ : InfinitePlace K}
    (hdeg : 2 ≤ Module.finrank ℚ K) (hr1 : 1 ≤ InfinitePlace.nrRealPlaces K) :
    (Finset.univ.erase w₀).Nonempty := by
  have hcard : 2 ≤ Fintype.card (InfinitePlace K) := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    have hrank := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have herase : 1 ≤ (Finset.univ.erase w₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ]
    omega
  exact Finset.card_pos.mp herase

omit [NumberField K] in
lemma infPlace_sub_le (w : InfinitePlace K) (x y : K) :
    w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

omit [NumberField K] in
lemma infPlace_mul_sign (w : InfinitePlace K) (r : 𝓞 K) {e : ℤ} (he : e ^ 2 = 1) :
    w (((e : 𝓞 K) * r : 𝓞 K) : K) = w (r : K) := by
  rcases sq_eq_one_iff.mp he with rfl | rfl
  · simp
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, map_neg,
      ← InfinitePlace.norm_embedding_eq, norm_neg]

omit [NumberField K] in
lemma infPlace_pellY_le_two_of_isReal {w : InfinitePlace K} (hr : w.IsReal)
    {b : 𝓞 K} (hb : w (b : K) ≤ 1 / 2) (k : ℕ) :
    w ((pellY b k : 𝓞 K) : K) ≤ 2 := by
  let σ := InfinitePlace.embedding_of_isReal hr
  have hσ_abs : ∀ x : K, |σ x| = w x := fun x => by
    rw [← Real.norm_eq_abs]
    exact InfinitePlace.norm_embedding_of_isReal hr x
  have ha_le : |σ (b : K)| ≤ 1 / 2 := by rw [hσ_abs]; exact hb
  have hmap : σ ((pellY b k : 𝓞 K) : K) = pellY (σ (b : K)) k :=
    map_pellY (σ.comp (algebraMap (𝓞 K) K)) b k
  rw [← hσ_abs, hmap]
  exact abs_pellY_le_two_of_abs_le_half ha_le k

lemma sq_cast_eq_one {R : Type*} [CommRing R] {e : ℤ} (he : e ^ 2 = 1) :
    (e : R) ^ 2 = 1 := by
  rw [← Int.cast_pow, he, Int.cast_one]

lemma two_le_norm_emb_of_pow_le {w₀ : InfinitePlace K} {b : 𝓞 K}
    (hw₀b_ge : (2 : ℝ) ^ (5 * Module.finrank ℚ K + 5) ≤ w₀ (b : K)) :
    2 ≤ ‖w₀.embedding (b : K)‖ := by
  rw [InfinitePlace.norm_embedding_eq]
  calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ (5 * Module.finrank ℚ K + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ w₀ (b : K) := hw₀b_ge

lemma shlapentokh_m_dvd_L {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {b y₁ Y_L t₁ : 𝓞 K} {m L : ℕ} {ε₂ δ₂ : ℤ}
    (hm_ge2 : 2 ≤ m)
    (hε₂ : ε₂ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1)
    (hy₁_eq : y₁ = (ε₂ : 𝓞 K) * pellY b m)
    (hYL_eq : Y_L = (δ₂ : 𝓞 K) * pellY b L)
    (hYL_dvd : Y_L = y₁ ^ 2 * t₁)
    (hb_le_half : ∀ w : InfinitePlace K, w ≠ w₀ → w (b : K) ≤ 1 / 2)
    (hw₀b_ge : (2 : ℝ) ^ (5 * Module.finrank ℚ K + 5) ≤ w₀ (b : K))
    (hy₁_real_gt : ∀ (w : InfinitePlace K), w ≠ w₀ → 1 / 2 < w (y₁ : K)) :
    m ∣ L := by
  classical
  set n := Module.finrank ℚ K
  let φ₀ : 𝓞 K →+* ℂ := w₀.embedding.comp (algebraMap (𝓞 K) K)
  have hφ₀_norm : ∀ r : 𝓞 K, ‖φ₀ r‖ = w₀ (r : K) := fun r =>
    InfinitePlace.norm_embedding_eq w₀ (r : K)
  have hφ₀b_ge2 : 2 ≤ ‖φ₀ b‖ := two_le_norm_emb_of_pow_le hw₀b_ge
  let q := L / m
  let r := L % m
  have hL_eq : m * q + r = L := Nat.div_add_mod L m
  have hr_lt : r < m := Nat.mod_lt L (by omega)
  have hpell_dvd : pellY b m ∣ pellY b L := by
    refine ⟨(ε₂ : 𝓞 K) * (δ₂ : 𝓞 K) * y₁ * t₁, ?_⟩
    have h1 : (δ₂ : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hδ₂
    have h3 : (δ₂ : 𝓞 K) * pellY b L = (ε₂ : 𝓞 K) * pellY b m * y₁ * t₁ := by
      rw [← hYL_eq, ← hy₁_eq, hYL_dvd]; ring
    linear_combination (δ₂ : 𝓞 K) * h3 - pellY b L * h1
  have hpell_r : pellY b m ∣ pellY b r := by
    have hadd := pellY_add b (m * q) r
    rw [hL_eq] at hadd
    have hmq := pellY_dvd_pellY_mul b m q
    have hdiv_prod : pellY b m ∣ pellX b (m * q) * pellY b r := by
      obtain ⟨d₁, hd₁⟩ := hpell_dvd
      obtain ⟨d₂, hd₂⟩ := hmq
      refine ⟨d₁ - d₂ * pellX b r, ?_⟩
      linear_combination hd₁ - hadd - pellX b r * hd₂
    obtain ⟨d₃, hd₃⟩ := hdiv_prod
    obtain ⟨d₂, hd₂⟩ := hmq
    refine ⟨pellX b (m * q) * d₃ - (b ^ 2 - 1) * d₂ * pellY b (m * q) * pellY b r, ?_⟩
    linear_combination pellX b (m * q) * hd₃ - pellY b r * pell_eq b (m * q) -
      (b ^ 2 - 1) * pellY b (m * q) * pellY b r * hd₂
  by_contra hnot
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => hnot (Nat.dvd_of_mod_eq_zero hr0)
  obtain ⟨w_quot, hw_quot⟩ := hpell_r
  have hwq0 : w_quot ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hw_quot
    have hpos := norm_pellY_pos hφ₀b_ge2 hr_pos
    have hmap0 : pellY (φ₀ b) r = 0 := by rw [← map_pellY φ₀, hw_quot, map_zero]
    rw [hmap0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hprod := one_le_prod_infinitePlace_of_ne_zero hwq0
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
  have hrest : ∏ w ∈ Finset.univ.erase w₀, w (w_quot : K) ^ w.mult ≤ (4 : ℝ) ^ n := by
    calc ∏ w ∈ Finset.univ.erase w₀, w (w_quot : K) ^ w.mult
        ≤ ∏ _w ∈ Finset.univ.erase w₀, (4 : ℝ) := by
          refine Finset.prod_le_prod (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
          have hne := Finset.ne_of_mem_erase hw
          rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne], pow_one]
          have hmul : w ((pellY b r : 𝓞 K) : K) = w ((pellY b m : 𝓞 K) : K) * w (w_quot : K) := by
            have hK : ((pellY b r : 𝓞 K) : K) = ((pellY b m : 𝓞 K) : K) * (w_quot : K) := by
              rw [hw_quot]; push_cast; rfl
            rw [hK, map_mul]
          have hnum_le : w ((pellY b r : 𝓞 K) : K) ≤ 2 :=
            infPlace_pellY_le_two_of_isReal (hreal w hne) (hb_le_half w hne) r
          have hden_gt : (1 : ℝ) / 2 < w ((pellY b m : 𝓞 K) : K) := by
            have h1 := hy₁_real_gt w hne
            rw [hy₁_eq, infPlace_mul_sign w _ hε₂] at h1
            exact h1
          nlinarith [apply_nonneg w (w_quot : K)]
      _ = (4 : ℝ) ^ (Finset.univ.erase w₀).card := Finset.prod_const _
      _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (card_infinitePlace_erase_le w₀)
  have hw₀_lt : w₀ (w_quot : K) < ((2 : ℝ) ^ (5 * n + 5))⁻¹ := by
    have hmul : w₀ ((pellY b r : 𝓞 K) : K) = w₀ ((pellY b m : 𝓞 K) : K) * w₀ (w_quot : K) := by
      have hK : ((pellY b r : 𝓞 K) : K) = ((pellY b m : 𝓞 K) : K) * (w_quot : K) := by
        rw [hw_quot]; push_cast; rfl
      rw [hK, map_mul]
    have hYm_ge :
        (2 * w₀ (b : K) - 1) * w₀ ((pellY b r : 𝓞 K) : K) ≤ w₀ ((pellY b m : 𝓞 K) : K) := by
      have hstep := norm_pellY_succ_ge hφ₀b_ge2 r
      have hmono : ‖pellY (φ₀ b) (r + 1)‖ ≤ ‖pellY (φ₀ b) m‖ :=
        (norm_pellY_strictMono hφ₀b_ge2).monotone hr_lt
      have h1 : (2 * ‖φ₀ b‖ - 1) * ‖pellY (φ₀ b) r‖ ≤ ‖pellY (φ₀ b) m‖ := hstep.trans hmono
      rw [← map_pellY φ₀, ← map_pellY φ₀, hφ₀_norm, hφ₀_norm, hφ₀_norm] at h1
      exact h1
    have hYm_pos : 0 < w₀ ((pellY b m : 𝓞 K) : K) := by
      have h1 := norm_pellY_pos hφ₀b_ge2 (by omega : 1 ≤ m)
      rw [← map_pellY φ₀, hφ₀_norm] at h1
      exact h1
    have hYr_pos : 0 < w₀ ((pellY b r : 𝓞 K) : K) := by
      have h1 := norm_pellY_pos hφ₀b_ge2 hr_pos
      rw [← map_pellY φ₀, hφ₀_norm] at h1
      exact h1
    have h2b : (2 : ℝ) ^ (5 * n + 5) < 2 * w₀ (b : K) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (5 * n + 5) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hlt1 : (2 : ℝ) ^ (5 * n + 5) * w₀ ((pellY b r : 𝓞 K) : K) < w₀ ((pellY b m : 𝓞 K) : K) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right h2b hYr_pos) hYm_ge
    rw [hmul] at hlt1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (5 * n + 5) := by positivity
    have hmul_pos : (2 : ℝ) ^ (5 * n + 5) * w₀ (w_quot : K) < 1 := by nlinarith [hYm_pos]
    rw [inv_eq_one_div, lt_div_iff₀' hpos]
    exact hmul_pos
  have hw₀_pow_lt : w₀ (w_quot : K) ^ w₀.mult < ((2 : ℝ) ^ (5 * n + 5))⁻¹ := by
    have hlt1 : w₀ (w_quot : K) < 1 :=
      lt_of_lt_of_le hw₀_lt (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have hle := pow_le_of_le_one (apply_nonneg _ _) hlt1.le
      (Nat.one_le_iff_ne_zero.mp (mult_pos_and_le_two w₀).1)
    exact lt_of_le_of_lt hle hw₀_lt
  have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hlt_one :
      w₀ (w_quot : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (w_quot : K) ^ w.mult < 1 := by
    calc w₀ (w_quot : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (w_quot : K) ^ w.mult
        ≤ w₀ (w_quot : K) ^ w₀.mult * (4 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _)
      _ < ((2 : ℝ) ^ (5 * n + 5))⁻¹ * (4 : ℝ) ^ n :=
          mul_lt_mul_of_pos_right hw₀_pow_lt (by positivity)
      _ < 1 := by
          rw [h4n, inv_mul_lt_iff₀ (by positivity), mul_one]
          exact pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

omit [NumberField K] in

lemma shlapentokh_y₁_dvd_L {b y₁ Y_L t₁ : 𝓞 K} {m L q : ℕ} {ε₂ δ₂ : ℤ}
    (hLq : L = m * q) (hy₁0 : y₁ ≠ 0)
    (hε₂ : ε₂ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1)
    (hy₁_eq : y₁ = (ε₂ : 𝓞 K) * pellY b m)
    (hYL_eq : Y_L = (δ₂ : 𝓞 K) * pellY b L)
    (hYL_dvd : Y_L = y₁ ^ 2 * t₁) :
    y₁ ∣ (L : 𝓞 K) := by
  obtain ⟨C, hC⟩ := pellY_mul_mod_cube b m q
  have hdiv : pellY b m ∣ (q : 𝓞 K) * pellX b m ^ (q - 1) := by
    have h1 : pellY b m * ((q : 𝓞 K) * pellX b m ^ (q - 1)) =
        pellY b m * ((δ₂ : 𝓞 K) * pellY b m * t₁ - C * pellY b m ^ 2) := by
      have hY : pellY b (m * q) = (δ₂ : 𝓞 K) * pellY b m ^ 2 * t₁ := by
        have hδ2 : (δ₂ : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hδ₂
        have hε2 : (ε₂ : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hε₂
        have hYL' : (δ₂ : 𝓞 K) * pellY b (m * q) = (ε₂ : 𝓞 K) ^ 2 * pellY b m ^ 2 * t₁ := by
          rw [← hLq, ← hYL_eq, hYL_dvd, hy₁_eq]; ring
        linear_combination (δ₂ : 𝓞 K) * hYL' - pellY b (m * q) * hδ2 +
          (δ₂ : 𝓞 K) * pellY b m ^ 2 * t₁ * hε2
      linear_combination hY - hC
    have hpell_ne : pellY b m ≠ 0 := by
      intro h0; apply hy₁0; rw [hy₁_eq, h0, mul_zero]
    have h2 := mul_left_cancel₀ hpell_ne h1
    exact ⟨(δ₂ : 𝓞 K) * t₁ - C * pellY b m, by linear_combination h2⟩
  have hcop : ∀ j : ℕ, pellY b m ∣ (q : 𝓞 K) * pellX b m ^ j → pellY b m ∣ (q : 𝓞 K) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      apply ih
      obtain ⟨d, hd⟩ := hj
      refine ⟨pellX b m * d - (b ^ 2 - 1) * pellY b m * (q : 𝓞 K) * pellX b m ^ j, ?_⟩
      have hpow : pellX b m ^ (j + 1) = pellX b m * pellX b m ^ j := pow_succ' _ _
      rw [hpow] at hd
      linear_combination pellX b m * hd - (q : 𝓞 K) * pellX b m ^ j * pell_eq b m
  have hy_dvd_q : y₁ ∣ (q : 𝓞 K) := by
    obtain ⟨d, hd⟩ := hcop (q - 1) hdiv
    refine ⟨(ε₂ : 𝓞 K) * d, ?_⟩
    have hε2 : (ε₂ : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hε₂
    rw [hy₁_eq]
    linear_combination hd - pellY b m * d * hε2
  obtain ⟨d, hd⟩ := hy_dvd_q
  refine ⟨(m : 𝓞 K) * d, ?_⟩
  rw [hLq, Nat.cast_mul, hd]; ring

lemma shlapentokh_r_eq_m {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {b X_L : 𝓞 K} {m L r : ℕ} {δ₁ e : ℤ}
    (hL_pos : 1 ≤ L) (hr_le : r ≤ L) (hm_le_L : m ≤ L)
    (hδ₁ : δ₁ ^ 2 = 1) (he : e ^ 2 = 1)
    (hXL_eq : X_L = (δ₁ : 𝓞 K) * pellX b L)
    (hb_le_half : ∀ w : InfinitePlace K, w ≠ w₀ → w (b : K) ≤ 1 / 2)
    (hw₀b_ge : (2 : ℝ) ^ (5 * Module.finrank ℚ K + 5) ≤ w₀ (b : K))
    (hXL_real_gt : ∀ (w : InfinitePlace K), w ≠ w₀ → 1 / 2 < w (X_L : K))
    (hXL_dvd_diff : pellX b L ∣ pellY b r - (e : 𝓞 K) * pellY b m) :
    r = m := by
  classical
  set n := Module.finrank ℚ K
  let φ₀ : 𝓞 K →+* ℂ := w₀.embedding.comp (algebraMap (𝓞 K) K)
  have hφ₀_norm : ∀ x : 𝓞 K, ‖φ₀ x‖ = w₀ (x : K) := fun x =>
    InfinitePlace.norm_embedding_eq w₀ (x : K)
  have hφ₀b_ge2 : 2 ≤ ‖φ₀ b‖ := two_le_norm_emb_of_pow_le hw₀b_ge
  obtain ⟨w_diff, hw_diff⟩ := hXL_dvd_diff
  have hw_zero : w_diff = 0 := by
    by_contra hne
    have hprod := one_le_prod_infinitePlace_of_ne_zero hne
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (w_diff : K) ^ w.mult ≤ (8 : ℝ) ^ n := by
      calc ∏ w ∈ Finset.univ.erase w₀, w (w_diff : K) ^ w.mult
          ≤ ∏ _w ∈ Finset.univ.erase w₀, (8 : ℝ) := by
            refine Finset.prod_le_prod
              (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
            have hne_w := Finset.ne_of_mem_erase hw
            rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne_w], pow_one]
            have hmul : w ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
                w ((pellX b L : 𝓞 K) : K) * w (w_diff : K) := by
              have hK : ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
                  ((pellX b L : 𝓞 K) : K) * (w_diff : K) := by rw [hw_diff]; push_cast; rfl
              rw [hK, map_mul]
            have hnum_le : w ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) ≤ 4 := by
              have hr2 : w ((pellY b r : 𝓞 K) : K) ≤ 2 :=
                infPlace_pellY_le_two_of_isReal (hreal w hne_w) (hb_le_half w hne_w) r
              have hm2 : w ((pellY b m : 𝓞 K) : K) ≤ 2 :=
                infPlace_pellY_le_two_of_isReal (hreal w hne_w) (hb_le_half w hne_w) m
              have htri :=
                infPlace_sub_le w ((pellY b r : 𝓞 K) : K) (((e : 𝓞 K) * pellY b m : 𝓞 K) : K)
              rw [infPlace_mul_sign w _ he] at htri
              have hcast : ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
                  ((pellY b r : 𝓞 K) : K) - (((e : 𝓞 K) * pellY b m : 𝓞 K) : K) := by
                push_cast; rfl
              rw [hcast]
              linarith
            have hden_gt : (1 : ℝ) / 2 < w ((pellX b L : 𝓞 K) : K) := by
              have h1 := hXL_real_gt w hne_w
              rw [hXL_eq, infPlace_mul_sign w _ hδ₁] at h1
              exact h1
            nlinarith [apply_nonneg w (w_diff : K)]
        _ = (8 : ℝ) ^ (Finset.univ.erase w₀).card := Finset.prod_const _
        _ ≤ (8 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (card_infinitePlace_erase_le w₀)
    have hw₀_lt : w₀ (w_diff : K) < ((2 : ℝ) ^ (5 * n + 3))⁻¹ := by
      have hmul : w₀ ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
          w₀ ((pellX b L : 𝓞 K) : K) * w₀ (w_diff : K) := by
        have hK : ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
            ((pellX b L : 𝓞 K) : K) * (w_diff : K) := by rw [hw_diff]; push_cast; rfl
        rw [hK, map_mul]
      have hnum_le : w₀ ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) ≤
          2 * w₀ ((pellY b L : 𝓞 K) : K) := by
        have hrL : w₀ ((pellY b r : 𝓞 K) : K) ≤ w₀ ((pellY b L : 𝓞 K) : K) := by
          have h1 := (norm_pellY_strictMono hφ₀b_ge2).monotone hr_le
          rw [← map_pellY φ₀, ← map_pellY φ₀, hφ₀_norm, hφ₀_norm] at h1
          exact h1
        have hmL : w₀ ((pellY b m : 𝓞 K) : K) ≤ w₀ ((pellY b L : 𝓞 K) : K) := by
          have h1 := (norm_pellY_strictMono hφ₀b_ge2).monotone hm_le_L
          rw [← map_pellY φ₀, ← map_pellY φ₀, hφ₀_norm, hφ₀_norm] at h1
          exact h1
        have htri := infPlace_sub_le w₀ ((pellY b r : 𝓞 K) : K) (((e : 𝓞 K) * pellY b m : 𝓞 K) : K)
        rw [infPlace_mul_sign w₀ _ he] at htri
        have hcast : ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
            ((pellY b r : 𝓞 K) : K) - (((e : 𝓞 K) * pellY b m : 𝓞 K) : K) := by
          push_cast; rfl
        rw [hcast]; linarith
      have hXL_ge : (w₀ (b : K) - 1) * w₀ ((pellY b L : 𝓞 K) : K) ≤ w₀ ((pellX b L : 𝓞 K) : K) := by
        have h1 := norm_pellX_ge_mul_norm_pellY hφ₀b_ge2 hL_pos
        rw [← map_pellX φ₀, ← map_pellY φ₀, hφ₀_norm, hφ₀_norm, hφ₀_norm] at h1
        exact h1
      have hYL_pos : 0 < w₀ ((pellY b L : 𝓞 K) : K) := by
        have h1 := norm_pellY_pos hφ₀b_ge2 hL_pos
        rw [← map_pellY φ₀, hφ₀_norm] at h1
        exact h1
      have h2b : 2 * (2 : ℝ) ^ (5 * n + 3) < w₀ (b : K) - 1 := by
        have h1 : 2 * (2 : ℝ) ^ (5 * n + 3) = (2 : ℝ) ^ (5 * n + 4) := by rw [← pow_succ']
        have h2 : (2 : ℝ) ^ (5 * n + 4) + 1 < (2 : ℝ) ^ (5 * n + 5) := by
          have hpow5 : (2 : ℝ) ^ (5 * n + 5) = 2 * (2 : ℝ) ^ (5 * n + 4) := by
            rw [show 5 * n + 5 = (5 * n + 4) + 1 by omega, pow_succ']
          have : (1 : ℝ) < (2 : ℝ) ^ (5 * n + 4) := one_lt_pow₀ (by norm_num) (by omega)
          linarith
        linarith
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (5 * n + 3) := by positivity
      have hw₀_pos : 0 < w₀ (w_diff : K) := InfinitePlace.pos_iff.mpr (by exact_mod_cast hne)
      have hmul_lt : (2 : ℝ) ^ (5 * n + 3) * w₀ (w_diff : K) < 1 := by
        have h1 : (w₀ (b : K) - 1) * w₀ ((pellY b L : 𝓞 K) : K) * w₀ (w_diff : K) ≤
            2 * w₀ ((pellY b L : 𝓞 K) : K) := by
          calc (w₀ (b : K) - 1) * w₀ ((pellY b L : 𝓞 K) : K) * w₀ (w_diff : K)
              ≤ w₀ ((pellX b L : 𝓞 K) : K) * w₀ (w_diff : K) :=
                mul_le_mul_of_nonneg_right hXL_ge hw₀_pos.le
            _ = w₀ ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) := hmul.symm
            _ ≤ 2 * w₀ ((pellY b L : 𝓞 K) : K) := hnum_le
        have h2 : 2 * (2 : ℝ) ^ (5 * n + 3) * (w₀ ((pellY b L : 𝓞 K) : K) * w₀ (w_diff : K)) <
            (w₀ (b : K) - 1) * (w₀ ((pellY b L : 𝓞 K) : K) * w₀ (w_diff : K)) :=
          mul_lt_mul_of_pos_right h2b (mul_pos hYL_pos hw₀_pos)
        have h3 : 2 * ((2 : ℝ) ^ (5 * n + 3) * w₀ (w_diff : K)) * w₀ ((pellY b L : 𝓞 K) : K) <
            2 * 1 * w₀ ((pellY b L : 𝓞 K) : K) := by linarith
        nlinarith [hYL_pos]
      rw [inv_eq_one_div, lt_div_iff₀' hpos]
      exact hmul_lt
    have hw₀_pow_lt : w₀ (w_diff : K) ^ w₀.mult < ((2 : ℝ) ^ (5 * n + 3))⁻¹ := by
      have hlt1 : w₀ (w_diff : K) < 1 :=
        lt_of_lt_of_le hw₀_lt (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      have hle := pow_le_of_le_one (apply_nonneg _ _) hlt1.le
        (Nat.one_le_iff_ne_zero.mp (mult_pos_and_le_two w₀).1)
      exact lt_of_le_of_lt hle hw₀_lt
    have h8n : (8 : ℝ) ^ n = (2 : ℝ) ^ (3 * n) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
    have hlt_one : w₀ (w_diff : K) ^ w₀.mult *
        ∏ w ∈ Finset.univ.erase w₀, w (w_diff : K) ^ w.mult < 1 := by
      calc w₀ (w_diff : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (w_diff : K) ^ w.mult
          ≤ w₀ (w_diff : K) ^ w₀.mult * (8 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _)
        _ < ((2 : ℝ) ^ (5 * n + 3))⁻¹ * (8 : ℝ) ^ n :=
            mul_lt_mul_of_pos_right hw₀_pow_lt (by positivity)
        _ < 1 := by
            rw [h8n, inv_mul_lt_iff₀ (by positivity), mul_one]
            exact pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [hw_zero, mul_zero] at hw_diff
  have heq : pellY b r = (e : 𝓞 K) * pellY b m := sub_eq_zero.mp hw_diff
  have hnorm_eq : ‖pellY (φ₀ b) r‖ = ‖pellY (φ₀ b) m‖ := by
    have h1 := congrArg (fun t : 𝓞 K => w₀ (t : K)) heq
    rw [infPlace_mul_sign w₀ _ he] at h1
    rw [← map_pellY φ₀, ← map_pellY φ₀, hφ₀_norm, hφ₀_norm]
    exact h1
  exact (norm_pellY_strictMono hφ₀b_ge2).injective hnorm_eq

lemma shlapentokh_norm_forces_eq [DecidableEq (InfinitePlace K)]
    (hdeg : 2 ≤ Module.finrank ℚ K)
    {w₀ : InfinitePlace K} (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {z b y₁ : 𝓞 K} {m : ℕ} {ε₂ s₀ : ℤ}
    (hm_ge2 : 2 ≤ m) (hε₂ : ε₂ ^ 2 = 1) (hs₀ : s₀ ^ 2 = 1)
    (hy₁_eq : y₁ = (ε₂ : 𝓞 K) * pellY b m)
    (hz_w_gt1 : ∀ (w : InfinitePlace K), w ≠ w₀ → 1 < w (z : K))
    (hy₁_real_gt : ∀ (w : InfinitePlace K), w ≠ w₀ → 1 / 2 < w (y₁ : K))
    (hw₀b_ge : (2 : ℝ) ^ (5 * Module.finrank ℚ K + 5) ≤ w₀ (b : K))
    (hw₀b_pow_ge1 : (shlapentokhBound K : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 ≤
      w₀ (b : K) ^ w₀.mult)
    (hw₀b_pow_ge2 : (shlapentokhBound K : ℝ) * w₀ (z : K) ^ w₀.mult *
      ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 ≤ w₀ (b : K) ^ w₀.mult)
    (hy₁_dvd_zm : y₁ ∣ z - (s₀ : 𝓞 K) * (m : 𝓞 K)) :
    z = (s₀ : 𝓞 K) * (m : 𝓞 K) := by
  set n := Module.finrank ℚ K
  set B : ℕ := shlapentokhBound K
  have hB_def : (B : ℝ) = (2 : ℝ) ^ (10 * n + 10) := by
    simp only [B, shlapentokhBound, Nat.cast_pow, Nat.cast_ofNat, n]
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by rw [hB_def]; exact one_le_pow₀ (by norm_num)
  let φ₀ : 𝓞 K →+* ℂ := w₀.embedding.comp (algebraMap (𝓞 K) K)
  have hφ₀_norm : ∀ r : 𝓞 K, ‖φ₀ r‖ = w₀ (r : K) := fun r =>
    InfinitePlace.norm_embedding_eq w₀ (r : K)
  have hφ₀b_ge2 : 2 ≤ ‖φ₀ b‖ := two_le_norm_emb_of_pow_le hw₀b_ge
  obtain ⟨w_final, hw_final⟩ := hy₁_dvd_zm
  have hw_final0 : w_final = 0 := by
    by_contra hne
    have hprod_ge := one_le_prod_infinitePlace_of_ne_zero hne
    have hprod_mul : ∏ w : InfinitePlace K, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult =
        (∏ w : InfinitePlace K, w (y₁ : K) ^ w.mult) *
          (∏ w : InfinitePlace K, w (w_final : K) ^ w.mult) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hK : ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) = (y₁ : K) * (w_final : K) := by
        rw [hw_final]; push_cast; rfl
      rw [hK, map_mul, mul_pow]
    have hnorm_le : ∏ w : InfinitePlace K, w (y₁ : K) ^ w.mult ≤
        ∏ w : InfinitePlace K, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult := by
      rw [hprod_mul]
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg _ _) _) hprod_ge
    have h16n_le : (16 : ℝ) ^ n ≤ w₀ (b : K) := by
      have h16 : (16 : ℝ) ^ n = (2 : ℝ) ^ (4 * n) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
      rw [h16]
      exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans hw₀b_ge
    have hw₀y₁_ge : (w₀ (b : K) / (16 : ℝ) ^ n) * ((m : ℝ) + 1) ^ (2 * n) ≤ w₀ (y₁ : K) := by
      have h1 : (2 * w₀ (b : K) - 1) ^ (m - 1) ≤ w₀ (y₁ : K) := by
        have hpow := norm_pellY_ge_pow hφ₀b_ge2 (by omega : 1 ≤ m)
        rw [← map_pellY φ₀, hφ₀_norm, hφ₀_norm] at hpow
        rw [hy₁_eq, infPlace_mul_sign w₀ _ hε₂]
        exact hpow
      have h2 : w₀ (b : K) ^ (m - 1) ≤ (2 * w₀ (b : K) - 1) ^ (m - 1) := by
        refine pow_le_pow_left₀ (apply_nonneg _ _) ?_ _
        have : (1 : ℝ) ≤ w₀ (b : K) := (one_le_pow₀ (by norm_num)).trans hw₀b_ge
        linarith
      have h3 : (w₀ (b : K) / (16 : ℝ) ^ n) * ((16 : ℝ) ^ n) ^ (m - 1) ≤ w₀ (b : K) ^ (m - 1) := by
        have hm1 : m - 1 = 1 + (m - 2) := by omega
        have hpos16 : (0 : ℝ) < (16 : ℝ) ^ n := by positivity
        rw [hm1, pow_add, pow_add, pow_one, pow_one]
        have heq : (w₀ (b : K) / (16 : ℝ) ^ n) * ((16 : ℝ) ^ n * ((16 : ℝ) ^ n) ^ (m - 2)) =
            w₀ (b : K) * ((16 : ℝ) ^ n) ^ (m - 2) := by field_simp [hpos16.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hpos16.le h16n_le _) (apply_nonneg _ _)
      have h4 : ((m : ℝ) + 1) ^ (2 * n) ≤ ((16 : ℝ) ^ n) ^ (m - 1) := by
        have hpow_eq : ((16 : ℝ) ^ n) ^ (m - 1) = ((16 : ℝ) ^ (m - 1)) ^ n := by
          rw [← pow_mul, mul_comm n (m - 1), pow_mul]
        rw [pow_mul, hpow_eq]
        exact pow_le_pow_left₀ (by positivity) (sixteen_pow_ge_sq hm_ge2) n
      calc (w₀ (b : K) / (16 : ℝ) ^ n) * ((m : ℝ) + 1) ^ (2 * n)
          ≤ (w₀ (b : K) / (16 : ℝ) ^ n) * ((16 : ℝ) ^ n) ^ (m - 1) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ w₀ (b : K) ^ (m - 1) := h3
        _ ≤ (2 * w₀ (b : K) - 1) ^ (m - 1) := h2
        _ ≤ w₀ (y₁ : K) := h1
    have hnorm_y₁_ge : ((2 : ℝ) ^ (9 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n) ≤
        ∏ w : InfinitePlace K, w (y₁ : K) ^ w.mult := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
      have hrest : ((2 : ℝ) ^ n)⁻¹ ≤ ∏ w ∈ Finset.univ.erase w₀, w (y₁ : K) ^ w.mult := by
        calc ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ :=
              inv_anti₀ (by positivity)
                (pow_le_pow_right₀ (by norm_num) (card_infinitePlace_erase_le w₀))
          _ = ∏ _w ∈ Finset.univ.erase w₀, ((1 : ℝ) / 2) := by
              simp [one_div, Finset.prod_const]
          _ ≤ ∏ w ∈ Finset.univ.erase w₀, w (y₁ : K) ^ w.mult := by
              refine Finset.prod_le_prod (fun _ _ => by norm_num) fun w hw => ?_
              have hne_w := Finset.ne_of_mem_erase hw
              rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne_w], pow_one]
              exact (hy₁_real_gt w hne_w).le
      have hw₀_pow : ((2 : ℝ) ^ (8 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n) ≤
          w₀ (y₁ : K) ^ w₀.mult := by
        have h1 : (w₀ (b : K) / (16 : ℝ) ^ n) ^ w₀.mult * (((m : ℝ) + 1) ^ (2 * n)) ^ w₀.mult ≤
            w₀ (y₁ : K) ^ w₀.mult := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hw₀y₁_ge _
        have h2 : ((2 : ℝ) ^ (8 * n))⁻¹ * w₀ (b : K) ^ w₀.mult ≤
            (w₀ (b : K) / (16 : ℝ) ^ n) ^ w₀.mult := by
          rw [div_pow, div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (apply_nonneg _ _) _)
          have h16 : ((16 : ℝ) ^ n) ^ w₀.mult ≤ (2 : ℝ) ^ (8 * n) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, ← pow_mul]
            exact pow_le_pow_right₀ (by norm_num) (by
              have := (mult_pos_and_le_two w₀).2; nlinarith)
          exact inv_anti₀ (by positivity) h16
        have h3 : ((m : ℝ) + 1) ^ (2 * n) ≤ (((m : ℝ) + 1) ^ (2 * n)) ^ w₀.mult :=
          le_self_pow₀ (one_le_pow₀ (by linarith))
            (Nat.one_le_iff_ne_zero.mp (mult_pos_and_le_two w₀).1)
        calc ((2 : ℝ) ^ (8 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n)
            ≤ (w₀ (b : K) / (16 : ℝ) ^ n) ^ w₀.mult * (((m : ℝ) + 1) ^ (2 * n)) ^ w₀.mult :=
              mul_le_mul h2 h3 (by positivity) (by positivity)
          _ ≤ w₀ (y₁ : K) ^ w₀.mult := h1
      have h9n : ((2 : ℝ) ^ (9 * n))⁻¹ = ((2 : ℝ) ^ (8 * n))⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
        rw [← mul_inv, ← pow_add, show 8 * n + n = 9 * n by omega]
      calc ((2 : ℝ) ^ (9 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n)
          = (((2 : ℝ) ^ (8 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n)) *
              ((2 : ℝ) ^ n)⁻¹ := by rw [h9n]; ring
        _ ≤ w₀ (y₁ : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (y₁ : K) ^ w.mult :=
            mul_le_mul hw₀_pow hrest (by positivity) (pow_nonneg (apply_nonneg _ _) _)
    have hnorm_zm_le :
        ∏ w : InfinitePlace K, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult ≤
          4 * ((m : ℝ) + 1) ^ (n + 2) * (max (w₀ (z : K)) 1) ^ w₀.mult *
            ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
      have hw₀_le : w₀ ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w₀.mult ≤
          4 * ((m : ℝ) + 1) ^ 2 * (max (w₀ (z : K)) 1) ^ w₀.mult := by
        have htri : w₀ ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ≤ w₀ (z : K) + (m : ℝ) := by
          have h1 := infPlace_sub_le w₀ (z : K) (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K)
          have hm_w : w₀ (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) = (m : ℝ) := by
            rw [infPlace_mul_sign w₀ _ hs₀, ← InfinitePlace.norm_embedding_eq]; simp
          have hcast : ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) =
              (z : K) - (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) := by push_cast; rfl
          rw [hcast]; linarith
        have hstep : w₀ (z : K) + (m : ℝ) ≤ 2 * ((m : ℝ) + 1) * max (w₀ (z : K)) 1 := by
          have h1 : w₀ (z : K) ≤ max (w₀ (z : K)) 1 := le_max_left _ _
          have h2 : (1 : ℝ) ≤ max (w₀ (z : K)) 1 := le_max_right _ _
          nlinarith
        have hpow_le : (2 * ((m : ℝ) + 1)) ^ w₀.mult ≤ 4 * ((m : ℝ) + 1) ^ 2 := by
          have hm2 := (mult_pos_and_le_two w₀).2
          calc (2 * ((m : ℝ) + 1)) ^ w₀.mult
              ≤ (2 * ((m : ℝ) + 1)) ^ 2 := pow_le_pow_right₀ (by linarith) hm2
            _ = 4 * ((m : ℝ) + 1) ^ 2 := by ring
        calc w₀ ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w₀.mult
            ≤ (2 * ((m : ℝ) + 1) * max (w₀ (z : K)) 1) ^ w₀.mult :=
              pow_le_pow_left₀ (apply_nonneg _ _) (htri.trans hstep) _
          _ = (2 * ((m : ℝ) + 1)) ^ w₀.mult * (max (w₀ (z : K)) 1) ^ w₀.mult := mul_pow _ _ _
          _ ≤ 4 * ((m : ℝ) + 1) ^ 2 * (max (w₀ (z : K)) 1) ^ w₀.mult :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
      have hrest_le :
          ∏ w ∈ Finset.univ.erase w₀, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult ≤
            ((m : ℝ) + 1) ^ n * ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
        calc ∏ w ∈ Finset.univ.erase w₀, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult
            ≤ ∏ w ∈ Finset.univ.erase w₀, (((m : ℝ) + 1) * w (z : K)) := by
              refine Finset.prod_le_prod
                (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
              have hne_w := Finset.ne_of_mem_erase hw
              rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne_w], pow_one]
              have htri : w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ≤ w (z : K) + (m : ℝ) := by
                have h1 := infPlace_sub_le w (z : K) (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K)
                have hm_w : w (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) = (m : ℝ) := by
                  rw [infPlace_mul_sign w _ hs₀, ← InfinitePlace.norm_embedding_eq]; simp
                have hcast : ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) =
                    (z : K) - (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) := by push_cast; rfl
                rw [hcast]; linarith
              have hz1 := hz_w_gt1 w hne_w
              nlinarith
          _ = ((m : ℝ) + 1) ^ (Finset.univ.erase w₀).card *
                ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ ≤ ((m : ℝ) + 1) ^ n * ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
              refine mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by linarith) (card_infinitePlace_erase_le w₀))
                (Finset.prod_nonneg fun w _ => apply_nonneg _ _)
      calc w₀ ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w₀.mult *
              ∏ w ∈ Finset.univ.erase w₀, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult
          ≤ (4 * ((m : ℝ) + 1) ^ 2 * (max (w₀ (z : K)) 1) ^ w₀.mult) *
              (((m : ℝ) + 1) ^ n * ∏ w ∈ Finset.univ.erase w₀, w (z : K)) :=
            mul_le_mul hw₀_le hrest_le
              (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg _ _) _) (by positivity)
        _ = 4 * ((m : ℝ) + 1) ^ (n + 2) * (max (w₀ (z : K)) 1) ^ w₀.mult *
              ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
            rw [pow_add]; ring
    have hw₀b_max : (B : ℝ) * (max (w₀ (z : K)) 1) ^ w₀.mult *
        ∏ w ∈ Finset.univ.erase w₀, w (z : K) ≤ w₀ (b : K) ^ w₀.mult := by
      have hprod_le : ∏ w ∈ Finset.univ.erase w₀, w (z : K) ≤
          ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 := by
        refine Finset.prod_le_prod (fun w _ => apply_nonneg _ _) fun w hw => ?_
        have := hz_w_gt1 w (Finset.ne_of_mem_erase hw)
        nlinarith
      by_cases hzm : w₀ (z : K) ≤ 1
      · rw [max_eq_right hzm, one_pow, mul_one]
        exact (mul_le_mul_of_nonneg_left hprod_le (by linarith)).trans hw₀b_pow_ge1
      · push Not at hzm
        rw [max_eq_left hzm.le]
        exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans hw₀b_pow_ge2
    have hcoeff_gt : (4 : ℝ) < ((2 : ℝ) ^ (9 * n))⁻¹ * (B : ℝ) := by
      rw [hB_def, lt_inv_mul_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (9 * n) * 4 = (2 : ℝ) ^ (9 * n + 2) := by
            rw [pow_add]; norm_num
        _ < (2 : ℝ) ^ (10 * n + 10) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have hmpow : ((m : ℝ) + 1) ^ (n + 2) ≤ ((m : ℝ) + 1) ^ (2 * n) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hpos_rhs : 0 < (max (w₀ (z : K)) 1) ^ w₀.mult *
        ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
      refine mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
        (Finset.prod_pos fun w hw => lt_trans zero_lt_one (hz_w_gt1 w (Finset.ne_of_mem_erase hw)))
    have hstrict :
        4 * ((m : ℝ) + 1) ^ (n + 2) * (max (w₀ (z : K)) 1) ^ w₀.mult *
          ∏ w ∈ Finset.univ.erase w₀, w (z : K) <
        ((2 : ℝ) ^ (9 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n) := by
      calc 4 * ((m : ℝ) + 1) ^ (n + 2) * (max (w₀ (z : K)) 1) ^ w₀.mult *
              ∏ w ∈ Finset.univ.erase w₀, w (z : K)
          ≤ 4 * ((m : ℝ) + 1) ^ (2 * n) * ((max (w₀ (z : K)) 1) ^ w₀.mult *
              ∏ w ∈ Finset.univ.erase w₀, w (z : K)) := by
            rw [mul_assoc (4 * _)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmpow (by norm_num)) hpos_rhs.le
        _ < (((2 : ℝ) ^ (9 * n))⁻¹ * (B : ℝ)) * ((m : ℝ) + 1) ^ (2 * n) *
              ((max (w₀ (z : K)) 1) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (z : K)) := by
            exact mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_right hcoeff_gt (by positivity)) hpos_rhs
        _ = ((2 : ℝ) ^ (9 * n))⁻¹ * ((B : ℝ) * (max (w₀ (z : K)) 1) ^ w₀.mult *
              ∏ w ∈ Finset.univ.erase w₀, w (z : K)) * ((m : ℝ) + 1) ^ (2 * n) := by ring
        _ ≤ ((2 : ℝ) ^ (9 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw₀b_max (by positivity)) (by positivity)
    linarith
  rw [hw_final0, mul_zero] at hw_final
  exact sub_eq_zero.mp hw_final

set_option maxHeartbeats 1400000 in
theorem ShlapentokhIntPred.mem_range_intCast
    (hdeg : 2 ≤ Module.finrank ℚ K) (hr1 : 1 ≤ InfinitePlace.nrRealPlaces K)
    {w₀ : InfinitePlace K} (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {z : 𝓞 K} (hz : ShlapentokhIntPred w₀ hreal z) :
    z ∈ Set.range (Int.cast : ℤ → 𝓞 K) := by
  classical
  set n := Module.finrank ℚ K
  set B : ℕ := shlapentokhBound K
  have hB_def : (B : ℝ) = (2 : ℝ) ^ (10 * n + 10) := by
    simp only [B, shlapentokhBound, Nat.cast_pow, Nat.cast_ofNat, n]
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by rw [hB_def]; exact one_le_pow₀ (by norm_num)
  have herase_ne : (Finset.univ.erase w₀).Nonempty :=
    erase_nonempty_of_nrRealPlaces_pos hdeg hr1
  rcases hz with ⟨b, c, x₁, y₁, X_L, Y_L, t₁, a, t₂, t₃, u, v, t₄, t₅,
    _hz0, hz_gt1, hb0, hbc, hb_small, hxy₁, hy₁0, hy₁_ne1, hy₁_nem1, hy₁_gt,
    hXLYL, hYL0, hYL_dvd, hXL_gt, ha0, ha_small, hab_dvd, ha1_dvd, huv, hvy₁_dvd, hvz_dvd⟩

  have hz_real : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      1 < InfinitePlace.embedding_of_isReal (hreal w hw) (z : K) := by
    intro w hw
    have h := hz_gt1 w hw
    simpa [map_sub, map_one] using h
  have hz_w_gt1 : ∀ (w : InfinitePlace K) (hw : w ≠ w₀), 1 < w (z : K) := by
    intro w hw
    have h := hz_real w hw
    rw [← InfinitePlace.norm_embedding_of_isReal (hreal w hw), Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact h
  have hb_w_lt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      w (b : K) < 1 / ((B : ℝ) * w (z : K) ^ 2) := by
    intro w hw
    have ⟨h1, h2⟩ := hb_small w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have h1' : (B : ℝ) * (σ (z : K)) ^ 2 * σ (b : K) < 1 := by
      have : 0 < 1 - (B : ℝ) * (σ (z : K)) ^ 2 * σ (b : K) := by
        simpa [σ, map_sub, map_mul, map_pow, map_one, map_natCast] using h1
      linarith
    have h2' : -1 < (B : ℝ) * (σ (z : K)) ^ 2 * σ (b : K) := by
      have : 0 < 1 + (B : ℝ) * (σ (z : K)) ^ 2 * σ (b : K) := by
        simpa [σ, map_add, map_mul, map_pow, map_one, map_natCast] using h2
      linarith
    have hzw : σ (z : K) = w (z : K) := by
      rw [← InfinitePlace.norm_embedding_of_isReal (hreal w hw), Real.norm_eq_abs,
        abs_of_pos (by linarith [hz_real w hw])]
    have hbw : |σ (b : K)| = w (b : K) := by
      rw [← Real.norm_eq_abs]; exact InfinitePlace.norm_embedding_of_isReal (hreal w hw) (b : K)
    rw [hzw] at h1' h2'
    have hpos : 0 < (B : ℝ) * w (z : K) ^ 2 := by
      have := hz_w_gt1 w hw; positivity
    rw [lt_div_iff₀' hpos, ← hbw]
    have habs : |(B : ℝ) * w (z : K) ^ 2 * σ (b : K)| < 1 := abs_lt.mpr ⟨h2', h1'⟩
    rwa [abs_mul, abs_of_pos hpos] at habs
  have hb_le_half : ∀ w : InfinitePlace K, w ≠ w₀ → w (b : K) ≤ 1 / 2 := by
    intro w hw
    have hlt := hb_w_lt w hw
    have h1 : (2 : ℝ) ≤ (B : ℝ) * w (z : K) ^ 2 := by
      have hz1 := hz_w_gt1 w hw
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by
        rw [hB_def]
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (10 * n + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    calc w (b : K) ≤ 1 / ((B : ℝ) * w (z : K) ^ 2) := hlt.le
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
  have ha_w_lt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀), w (a : K) < 1 / (B : ℝ) := by
    intro w hw
    have ⟨h1, h2⟩ := ha_small w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have h1' : (B : ℝ) * σ (a : K) < 1 := by
      have : 0 < 1 - (B : ℝ) * σ (a : K) := by
        simpa [σ, map_sub, map_mul, map_one, map_natCast] using h1
      linarith
    have h2' : -1 < (B : ℝ) * σ (a : K) := by
      have : 0 < 1 + (B : ℝ) * σ (a : K) := by
        simpa [σ, map_add, map_mul, map_one, map_natCast] using h2
      linarith
    have haw : |σ (a : K)| = w (a : K) := by
      rw [← Real.norm_eq_abs]; exact InfinitePlace.norm_embedding_of_isReal (hreal w hw) (a : K)
    have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
    rw [lt_div_iff₀' hBpos, ← haw]
    have habs : |(B : ℝ) * σ (a : K)| < 1 := abs_lt.mpr ⟨h2', h1'⟩
    rwa [abs_mul, abs_of_pos hBpos] at habs
  have ha_le_half : ∀ w : InfinitePlace K, w ≠ w₀ → w (a : K) ≤ 1 / 2 := by
    intro w hw
    have hB2 : (2 : ℝ) ≤ (B : ℝ) := by
      rw [hB_def]
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (10 * n + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (ha_w_lt w hw).le.trans (one_div_le_one_div_of_le (by norm_num) hB2)
  have hc0 : c ≠ 0 := by
    intro h0; apply hb0; rw [hbc, h0, mul_zero]
  have hw₀b_pow_ge1 : (B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 ≤
      w₀ (b : K) ^ w₀.mult := by
    have hprod := one_le_prod_infinitePlace_of_ne_zero hb0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (b : K) ^ w.mult ≤
        (B : ℝ)⁻¹ * (∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
      have h1 : ∏ w ∈ Finset.univ.erase w₀, w (b : K) ^ w.mult ≤
          ∏ w ∈ Finset.univ.erase w₀, (1 / ((B : ℝ) * w (z : K) ^ 2)) := by
        refine Finset.prod_le_prod (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
        have hne := Finset.ne_of_mem_erase hw
        rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne], pow_one]
        exact (hb_w_lt w hne).le
      have h2 : ∏ w ∈ Finset.univ.erase w₀, (1 / ((B : ℝ) * w (z : K) ^ 2)) =
          ((B : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ *
            (∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
        simp only [one_div, mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_inv_distrib, inv_pow]
      have hBpow : ((B : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ ≤ (B : ℝ)⁻¹ := by
        have hcard1 : 1 ≤ (Finset.univ.erase w₀).card := Finset.Nonempty.card_pos herase_ne
        exact inv_anti₀ (by linarith) (le_self_pow₀ hB_ge1 (by omega))
      rw [h2] at h1
      have hzp : 0 ≤ (∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ :=
        inv_nonneg.mpr (Finset.prod_nonneg fun w _ => sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right hBpow hzp)
    have hpos : 0 < (B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 := by
      refine mul_pos (by linarith) (Finset.prod_pos fun w hw => ?_)
      have := hz_w_gt1 w (Finset.ne_of_mem_erase hw)
      positivity
    have hle1 : 1 ≤ w₀ (b : K) ^ w₀.mult *
        ((B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
      rw [mul_inv]
      exact hprod.trans (mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _))
    have hmul := mul_le_mul_of_nonneg_left hle1 hpos.le
    rw [mul_one, mul_comm (w₀ (b : K) ^ w₀.mult), ← mul_assoc, mul_inv_cancel₀ hpos.ne',
      one_mul] at hmul
    exact hmul
  have hw₀b_pow_ge2 : (B : ℝ) * w₀ (z : K) ^ w₀.mult *
      ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 ≤ w₀ (b : K) ^ w₀.mult := by
    have hprod := one_le_prod_infinitePlace_of_ne_zero hc0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hc_lt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        w (c : K) ≤ 1 / ((B : ℝ) * w (z : K) ^ 2) := by
      intro w hw
      have hmul : w (b : K) = w (z : K) * w (c : K) := by
        have hK : (b : K) = (z : K) * (c : K) := by rw [hbc]; push_cast; rfl
        rw [hK, map_mul]
      have hz1 := hz_w_gt1 w hw
      have hbw := hb_w_lt w hw
      have hcw_le : w (c : K) ≤ w (b : K) := by
        rw [hmul]; exact le_mul_of_one_le_left (apply_nonneg _ _) hz1.le
      exact hcw_le.trans hbw.le
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (c : K) ^ w.mult ≤
        (B : ℝ)⁻¹ * (∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
      have h1 : ∏ w ∈ Finset.univ.erase w₀, w (c : K) ^ w.mult ≤
          ∏ w ∈ Finset.univ.erase w₀, (1 / ((B : ℝ) * w (z : K) ^ 2)) := by
        refine Finset.prod_le_prod (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
        have hne := Finset.ne_of_mem_erase hw
        rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne], pow_one]
        exact hc_lt w hne
      have h2 : ∏ w ∈ Finset.univ.erase w₀, (1 / ((B : ℝ) * w (z : K) ^ 2)) =
          ((B : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ *
            (∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
        simp only [one_div, mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_inv_distrib, inv_pow]
      have hBpow : ((B : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ ≤ (B : ℝ)⁻¹ := by
        have hcard1 : 1 ≤ (Finset.univ.erase w₀).card := Finset.Nonempty.card_pos herase_ne
        exact inv_anti₀ (by linarith) (le_self_pow₀ hB_ge1 (by omega))
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hBpow
        (inv_nonneg.mpr (Finset.prod_nonneg fun w _ => sq_nonneg _)))
    have hw₀c : (B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 ≤ w₀ (c : K) ^ w₀.mult := by
      have hpos : 0 < (B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 := by
        refine mul_pos (by linarith) (Finset.prod_pos fun w hw => ?_)
        have := hz_w_gt1 w (Finset.ne_of_mem_erase hw); positivity
      have hle1 : 1 ≤ w₀ (c : K) ^ w₀.mult *
          ((B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
        rw [mul_inv]
        exact hprod.trans (mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _))
      have hmul := mul_le_mul_of_nonneg_left hle1 hpos.le
      rw [mul_one, mul_comm (w₀ (c : K) ^ w₀.mult), ← mul_assoc, mul_inv_cancel₀ hpos.ne',
        one_mul] at hmul
      exact hmul
    have hbmul : w₀ (b : K) ^ w₀.mult = w₀ (z : K) ^ w₀.mult * w₀ (c : K) ^ w₀.mult := by
      have hK : (b : K) = (z : K) * (c : K) := by rw [hbc]; push_cast; rfl
      rw [hK, map_mul, mul_pow]
    rw [hbmul]
    calc (B : ℝ) * w₀ (z : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2
        = w₀ (z : K) ^ w₀.mult * ((B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2) := by ring
      _ ≤ w₀ (z : K) ^ w₀.mult * w₀ (c : K) ^ w₀.mult :=
          mul_le_mul_of_nonneg_left hw₀c (pow_nonneg (apply_nonneg _ _) _)
  have hprod_z_ge1 : (1 : ℝ) ≤ ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 := by
    calc (1 : ℝ) = ∏ _w ∈ Finset.univ.erase w₀, (1 : ℝ) := (Finset.prod_const_one).symm
      _ ≤ ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 :=
          Finset.prod_le_prod (fun _ _ => zero_le_one) fun w hw =>
            one_le_pow₀ (hz_w_gt1 w (Finset.ne_of_mem_erase hw)).le
  have hw₀b_ge : (2 : ℝ) ^ (5 * n + 5) ≤ w₀ (b : K) := by
    have hpow : (2 : ℝ) ^ (10 * n + 10) ≤ w₀ (b : K) ^ w₀.mult := by
      calc (2 : ℝ) ^ (10 * n + 10) = (B : ℝ) * 1 := by rw [hB_def, mul_one]
        _ ≤ (B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 :=
            mul_le_mul_of_nonneg_left hprod_z_ge1 (by linarith)
        _ ≤ w₀ (b : K) ^ w₀.mult := hw₀b_pow_ge1
    have hsq : ((2 : ℝ) ^ (5 * n + 5)) ^ 2 = (2 : ℝ) ^ (10 * n + 10) := by
      rw [← pow_mul]; ring_nf
    by_contra hlt
    push Not at hlt
    have h1 : w₀ (b : K) ^ w₀.mult ≤ (max (w₀ (b : K)) 1) ^ 2 := by
      have hm := mult_pos_and_le_two w₀
      calc w₀ (b : K) ^ w₀.mult ≤ (max (w₀ (b : K)) 1) ^ w₀.mult :=
            pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
        _ ≤ (max (w₀ (b : K)) 1) ^ 2 := pow_le_pow_right₀ (le_max_right _ _) hm.2
    have h2 : max (w₀ (b : K)) 1 < (2 : ℝ) ^ (5 * n + 5) :=
      max_lt hlt (one_lt_pow₀ (by norm_num) (by omega))
    have h3 : (max (w₀ (b : K)) 1) ^ 2 < ((2 : ℝ) ^ (5 * n + 5)) ^ 2 :=
      sq_lt_sq' (by linarith [le_max_right (w₀ (b : K)) 1]) h2
    linarith
  have hw₀b_big : (2 : ℝ) ^ (2 * n + 2) < w₀ (b : K) := by
    calc (2 : ℝ) ^ (2 * n + 2) < (2 : ℝ) ^ (5 * n + 5) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
      _ ≤ w₀ (b : K) := hw₀b_ge
  have hw₀a_ge : (2 : ℝ) ^ (5 * n + 5) ≤ w₀ (a : K) := by
    have hprod := one_le_prod_infinitePlace_of_ne_zero ha0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (a : K) ^ w.mult ≤ (B : ℝ)⁻¹ := by
      calc ∏ w ∈ Finset.univ.erase w₀, w (a : K) ^ w.mult
          ≤ ∏ _w ∈ Finset.univ.erase w₀, (1 / (B : ℝ)) := by
            refine Finset.prod_le_prod (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
            have hne := Finset.ne_of_mem_erase hw
            rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne], pow_one]
            exact (ha_w_lt w hne).le
        _ = ((B : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ := by
            simp [one_div, Finset.prod_const]
        _ ≤ (B : ℝ)⁻¹ := inv_anti₀ (by linarith)
            (le_self_pow₀ hB_ge1 (Finset.Nonempty.card_pos herase_ne).ne')
    have hpow : (2 : ℝ) ^ (10 * n + 10) ≤ w₀ (a : K) ^ w₀.mult := by
      rw [← hB_def]
      have hle1 : 1 ≤ w₀ (a : K) ^ w₀.mult * (B : ℝ)⁻¹ :=
        hprod.trans (mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _))
      have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle1 hBpos.le
      rw [mul_one, mul_comm (w₀ (a : K) ^ w₀.mult), ← mul_assoc, mul_inv_cancel₀ hBpos.ne',
        one_mul] at hmul
      exact hmul
    have hsq : ((2 : ℝ) ^ (5 * n + 5)) ^ 2 = (2 : ℝ) ^ (10 * n + 10) := by
      rw [← pow_mul]; ring_nf
    by_contra hlt
    push Not at hlt
    have h1 : w₀ (a : K) ^ w₀.mult ≤ (max (w₀ (a : K)) 1) ^ 2 := by
      have hm := mult_pos_and_le_two w₀
      calc w₀ (a : K) ^ w₀.mult ≤ (max (w₀ (a : K)) 1) ^ w₀.mult :=
            pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
        _ ≤ (max (w₀ (a : K)) 1) ^ 2 := pow_le_pow_right₀ (le_max_right _ _) hm.2
    have h2 : max (w₀ (a : K)) 1 < (2 : ℝ) ^ (5 * n + 5) :=
      max_lt hlt (one_lt_pow₀ (by norm_num) (by omega))
    have h3 : (max (w₀ (a : K)) 1) ^ 2 < ((2 : ℝ) ^ (5 * n + 5)) ^ 2 :=
      sq_lt_sq' (by linarith [le_max_right (w₀ (a : K)) 1]) h2
    linarith
  have hw₀a_big : (2 : ℝ) ^ (2 * n + 2) < w₀ (a : K) := by
    calc (2 : ℝ) ^ (2 * n + 2) < (2 : ℝ) ^ (5 * n + 5) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
      _ ≤ w₀ (a : K) := hw₀a_ge

  obtain ⟨m, _ε₁, ε₂, _hε₁, hε₂, _hx₁_eq, hy₁_eq⟩ :=
    denef_fundamental_unit hreal hb_le_half hw₀b_big hxy₁
  obtain ⟨L, δ₁, δ₂, hδ₁, hδ₂, hXL_eq, hYL_eq⟩ :=
    denef_fundamental_unit hreal hb_le_half hw₀b_big hXLYL
  obtain ⟨k, _η₁, η₂, _hη₁, hη₂, _hu_eq, hv_eq⟩ :=
    denef_fundamental_unit hreal ha_le_half hw₀a_big huv
  have hm_ge2 : 2 ≤ m := by
    by_contra hm
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · apply hy₁0; simp [hy₁_eq]
    · rcases sq_eq_one_iff.mp hε₂ with rfl | rfl
      · apply hy₁_ne1; simp [hy₁_eq]
      · apply hy₁_nem1; simp [hy₁_eq]
  have hL_pos : 1 ≤ L := by
    by_contra hL0
    have hL : L = 0 := by omega
    apply hYL0; simp [hYL_eq, hL]
  have hy₁_real_gt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀), 1 / 2 < w (y₁ : K) := by
    intro w hw
    have h := hy₁_gt w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have h1 : (1 : ℝ) / 2 < σ (y₁ : K) := by
      have : 0 < 2 * σ (y₁ : K) - 1 := by
        simpa [σ, map_sub, map_mul, map_ofNat, map_one] using h
      linarith
    rw [← InfinitePlace.norm_embedding_of_isReal (hreal w hw), Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact h1
  have hXL_real_gt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀), 1 / 2 < w (X_L : K) := by
    intro w hw
    have h := hXL_gt w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have h1 : (1 : ℝ) / 2 < σ (X_L : K) := by
      have : 0 < 2 * σ (X_L : K) - 1 := by
        simpa [σ, map_sub, map_mul, map_ofNat, map_one] using h
      linarith
    rw [← InfinitePlace.norm_embedding_of_isReal (hreal w hw), Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact h1

  have hm_dvd_L : m ∣ L :=
    shlapentokh_m_dvd_L hreal hm_ge2 hε₂ hδ₂ hy₁_eq hYL_eq hYL_dvd hb_le_half hw₀b_ge hy₁_real_gt
  obtain ⟨q, hLq⟩ := hm_dvd_L
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hLq; omega
  have hy₁_dvd_L : y₁ ∣ (L : 𝓞 K) :=
    shlapentokh_y₁_dvd_L hLq hy₁0 hε₂ hδ₂ hy₁_eq hYL_eq hYL_dvd

  obtain ⟨r, s, hr_le, hs_sq, hL_dvd_kr, hXL_step⟩ := pellY_stepDown_mod_pellX b hL_pos k
  have hXL_dvd_diff : pellX b L ∣ pellY b r - ((s * η₂ * ε₂ : ℤ) : 𝓞 K) * pellY b m := by
    have h1 : X_L ∣ pellY a k - pellY b k := pellY_sub_dvd_of_dvd ⟨t₂, hab_dvd⟩ k
    have h2 : X_L ∣ (η₂ : 𝓞 K) * pellY a k - (ε₂ : 𝓞 K) * pellY b m := by
      rw [← hv_eq, ← hy₁_eq]; exact ⟨t₄, hvy₁_dvd⟩
    have h3 : pellX b L ∣ pellY b k - ((η₂ * ε₂ : ℤ) : 𝓞 K) * pellY b m := by
      obtain ⟨d₁, hd₁⟩ := h1
      obtain ⟨d₂, hd₂⟩ := h2
      have hη2 : (η₂ : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hη₂
      refine ⟨(δ₁ : 𝓞 K) * ((η₂ : 𝓞 K) * d₂ - d₁), ?_⟩
      rw [hXL_eq] at hd₁ hd₂
      push_cast
      linear_combination (η₂ : 𝓞 K) * hd₂ - hd₁ - pellY a k * hη2
    obtain ⟨d₃, hd₃⟩ := h3
    obtain ⟨d₄, hd₄⟩ := hXL_step
    have hsO : (s : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hs_sq
    refine ⟨(s : 𝓞 K) * (d₃ - d₄), ?_⟩
    push_cast at hd₃ ⊢
    linear_combination (s : 𝓞 K) * (hd₃ - hd₄) - pellY b r * hsO
  have hsign_sq : (s * η₂ * ε₂) ^ 2 = 1 := by
    calc (s * η₂ * ε₂) ^ 2 = s ^ 2 * η₂ ^ 2 * ε₂ ^ 2 := by ring
      _ = 1 := by rw [hs_sq, hη₂, hε₂]; ring
  have hm_le_L : m ≤ L := by rw [hLq]; exact Nat.le_mul_of_pos_right m hq_pos
  have hr_eq_m : r = m :=
    shlapentokh_r_eq_m hreal hL_pos hr_le hm_le_L hδ₁ hsign_sq hXL_eq hb_le_half hw₀b_ge
      hXL_real_gt hXL_dvd_diff
  rw [hr_eq_m] at hL_dvd_kr
  have hy₁_dvd_zm : ∃ s₀ : ℤ, s₀ ^ 2 = 1 ∧ y₁ ∣ z - (s₀ : 𝓞 K) * (m : 𝓞 K) := by
    have h1 : y₁ ∣ pellY a k - (k : 𝓞 K) := by
      simpa [pellY_one_arg] using pellY_sub_dvd_of_dvd ⟨t₃, ha1_dvd⟩ k
    have h2 : y₁ ∣ (η₂ : 𝓞 K) * (k : 𝓞 K) - z := by
      obtain ⟨d₁, hd₁⟩ := h1
      refine ⟨t₅ - (η₂ : 𝓞 K) * d₁, ?_⟩
      rw [hv_eq] at hvz_dvd
      linear_combination hvz_dvd - (η₂ : 𝓞 K) * hd₁
    rcases hL_dvd_kr with ⟨d, hd⟩ | ⟨d, hd⟩
    · refine ⟨η₂, hη₂, ?_⟩
      obtain ⟨e, he⟩ := hy₁_dvd_L
      obtain ⟨f, hf⟩ := h2
      have hdO : (k : 𝓞 K) - (m : 𝓞 K) = (L : 𝓞 K) * (d : 𝓞 K) := by exact_mod_cast hd
      refine ⟨(η₂ : 𝓞 K) * e * (d : 𝓞 K) - f, ?_⟩
      linear_combination (η₂ : 𝓞 K) * hdO - hf + (η₂ : 𝓞 K) * (d : 𝓞 K) * he
    · refine ⟨-η₂, by simpa using hη₂, ?_⟩
      obtain ⟨e, he⟩ := hy₁_dvd_L
      obtain ⟨f, hf⟩ := h2
      have hdO : (k : 𝓞 K) + (m : 𝓞 K) = (L : 𝓞 K) * (d : 𝓞 K) := by exact_mod_cast hd
      refine ⟨(η₂ : 𝓞 K) * e * (d : 𝓞 K) - f, ?_⟩
      push_cast
      linear_combination (η₂ : 𝓞 K) * hdO - hf + (η₂ : 𝓞 K) * (d : 𝓞 K) * he

  obtain ⟨s₀, hs₀, hdvd_zm⟩ := hy₁_dvd_zm
  have hzeq : z = (s₀ : 𝓞 K) * (m : 𝓞 K) :=
    shlapentokh_norm_forces_eq hdeg hreal hm_ge2 hε₂ hs₀ hy₁_eq hz_w_gt1 hy₁_real_gt hw₀b_ge
      hw₀b_pow_ge1 hw₀b_pow_ge2 hdvd_zm
  refine ⟨s₀ * (m : ℤ), ?_⟩
  push_cast
  exact hzeq.symm

set_option maxHeartbeats 1000000 in

theorem shlapentokhIntPred_four_mul_add_one
    (hdeg : 2 ≤ Module.finrank ℚ K) (hr1 : 1 ≤ InfinitePlace.nrRealPlaces K)
    {w₀ : InfinitePlace K} (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {t : ℕ} (ht : 1 ≤ t) :
    ShlapentokhIntPred w₀ hreal (((4 * t + 1 : ℕ) : ℤ) : 𝓞 K) := by
  classical
  set n := Module.finrank ℚ K
  set B : ℕ := shlapentokhBound K
  let m : ℕ := 4 * t + 1
  have hm_ge5 : 5 ≤ m := by omega
  let z : 𝓞 K := (m : 𝓞 K)
  have hz_cast : (((4 * t + 1 : ℕ) : ℤ) : 𝓞 K) = z := by simp [z, m]
  rw [hz_cast]
  have hz0 : z ≠ 0 := by
    intro h0
    have hm0 : m = 0 := Nat.cast_eq_zero.mp h0
    omega
  have herase_ne : (Finset.univ.erase w₀).Nonempty :=
    erase_nonempty_of_nrRealPlaces_pos hdeg hr1
  have ⟨w₁, hw₁_mem⟩ := herase_ne
  have hw₁_ne : w₁ ≠ w₀ := Finset.ne_of_mem_erase hw₁_mem
  have hcont : Continuous (fun x : ℝ => pellY x m) := by
    have hpair : ∀ k : ℕ, Continuous (fun x : ℝ => pellX x k) ∧
        Continuous (fun x : ℝ => pellY x k) := by
      intro k
      induction k with
      | zero =>
        simp only [pellX_zero, pellY_zero]
        exact ⟨continuous_const, continuous_const⟩
      | succ k ih =>
        constructor
        · simp only [pellX_succ]
          exact (continuous_id.mul ih.1).add
            (((continuous_id.pow 2).sub continuous_const).mul ih.2)
        · simp only [pellY_succ]
          exact ih.1.add (continuous_id.mul ih.2)
    exact (hpair m).2
  have hval0 : pellY (0 : ℝ) m = 1 := pellY_zero_four_mul_add_one t
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt ((1 : ℝ) / 2) (by norm_num)
  let δ : ℝ := min δ₀ (1 / ((B : ℝ) * (m : ℝ) ^ 2))
  have hB_pos : (0 : ℝ) < (B : ℝ) := by
    simp only [B, shlapentokhBound, Nat.cast_pow, Nat.cast_ofNat]; positivity
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  obtain ⟨c, hc⟩ := exists_mul_approx_at_realPlaces hreal hz0 (fun _ => δ / 2)
    (by linarith : (0 : ℝ) < δ / 2)
  let b : 𝓞 K := z * c
  have hb_real_bounds : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) (b : K) ∧
      InfinitePlace.embedding_of_isReal (hreal w hw) (b : K) < δ := by
    intro w hw
    have h := hc w hw
    rw [abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  have hb0 : b ≠ 0 := by
    intro h0
    have h := (hb_real_bounds w₁ hw₁_ne).1
    simp [h0] at h
  have hb_small_w : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      w (b : K) < 1 / ((B : ℝ) * (m : ℝ) ^ 2) := by
    intro w hw
    have ⟨hpos, hlt⟩ := hb_real_bounds w hw
    rw [← InfinitePlace.norm_embedding_of_isReal (hreal w hw), Real.norm_eq_abs, abs_of_pos hpos]
    exact lt_of_lt_of_le hlt (min_le_right _ _)
  have hb_le_half : ∀ (w : InfinitePlace K) (hw : w ≠ w₀), w (b : K) ≤ 1 / 2 := by
    intro w hw
    have hB2 : (2 : ℝ) ≤ (B : ℝ) * (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (B : ℝ) := by
        simp only [B, shlapentokhBound, Nat.cast_pow, Nat.cast_ofNat]
        exact one_le_pow₀ (by norm_num)
      have hm2 : (2 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge5
        nlinarith
      nlinarith
    exact (hb_small_w w hw).le.trans (one_div_le_one_div_of_le (by norm_num) hB2)
  have hw₀b_ge2 : (2 : ℝ) ≤ w₀ (b : K) := by
    have hprod := one_le_prod_infinitePlace_of_ne_zero hb0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (b : K) ^ w.mult ≤ (4 : ℝ)⁻¹ := by
      have hB4 : (4 : ℝ) ≤ (B : ℝ) * (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (B : ℝ) := by
          simp only [B, shlapentokhBound, Nat.cast_pow, Nat.cast_ofNat]
          exact one_le_pow₀ (by norm_num)
        have hm4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge5
          nlinarith
        nlinarith
      calc ∏ w ∈ Finset.univ.erase w₀, w (b : K) ^ w.mult
          ≤ ∏ _w ∈ Finset.univ.erase w₀, ((4 : ℝ)⁻¹) := by
            refine Finset.prod_le_prod (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
            have hne_w := Finset.ne_of_mem_erase hw
            rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne_w], pow_one]
            exact (hb_small_w w hne_w).le.trans
              (by simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hB4)
        _ = ((4 : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ := by simp [Finset.prod_const]
        _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num)
            (le_self_pow₀ (by norm_num) (Finset.Nonempty.card_pos herase_ne).ne')
    have h4 : (4 : ℝ) ≤ w₀ (b : K) ^ w₀.mult := by
      have h1 : 1 ≤ w₀ (b : K) ^ w₀.mult * (4 : ℝ)⁻¹ :=
        hprod.trans (mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _))
      linarith
    by_contra hlt
    push Not at hlt
    have h1 : w₀ (b : K) ^ w₀.mult ≤ (max (w₀ (b : K)) 1) ^ 2 := by
      calc w₀ (b : K) ^ w₀.mult ≤ (max (w₀ (b : K)) 1) ^ w₀.mult :=
            pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
        _ ≤ (max (w₀ (b : K)) 1) ^ 2 :=
            pow_le_pow_right₀ (le_max_right _ _) (mult_pos_and_le_two w₀).2
    have h2 : max (w₀ (b : K)) 1 < 2 := max_lt hlt (by norm_num)
    have h3 : (max (w₀ (b : K)) 1) ^ 2 < 4 := by
      have : (0 : ℝ) ≤ max (w₀ (b : K)) 1 := le_trans zero_le_one (le_max_right _ _)
      nlinarith
    linarith
  let x₁ : 𝓞 K := pellX b m
  let y₁ : 𝓞 K := pellY b m
  let φ₀ : 𝓞 K →+* ℂ := w₀.embedding.comp (algebraMap (𝓞 K) K)
  have hφ₀_norm : ∀ r : 𝓞 K, ‖φ₀ r‖ = w₀ (r : K) := fun r =>
    InfinitePlace.norm_embedding_eq w₀ (r : K)
  have hφ₀b_ge2 : 2 ≤ ‖φ₀ b‖ := by rw [hφ₀_norm]; exact hw₀b_ge2
  have hw₀y₁_gt1 : 1 < w₀ (y₁ : K) := by
    have h1 : (2 * ‖φ₀ b‖ - 1) ^ (m - 1) ≤ ‖pellY (φ₀ b) m‖ :=
      norm_pellY_ge_pow hφ₀b_ge2 (by omega)
    have h2 : (3 : ℝ) ≤ (2 * ‖φ₀ b‖ - 1) ^ (m - 1) := by
      calc (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (2 * ‖φ₀ b‖ - 1) ^ (m - 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : ‖pellY (φ₀ b) m‖ = w₀ (y₁ : K) := by
      rw [← map_pellY φ₀, hφ₀_norm]
    linarith
  have hy₁0 : y₁ ≠ 0 := by
    intro h0; simp [h0] at hw₀y₁_gt1; linarith
  have hy₁_ne1 : y₁ - 1 ≠ 0 := by
    intro h0
    have h1 : y₁ = 1 := sub_eq_zero.mp h0
    simp [h1] at hw₀y₁_gt1
  have hy₁_nem1 : y₁ + 1 ≠ 0 := by
    intro h0
    have h1 : y₁ = -1 := eq_neg_of_add_eq_zero_left h0
    have h2 : w₀ (y₁ : K) = 1 := by
      rw [h1, ← InfinitePlace.norm_embedding_eq]
      simp
    linarith
  have hy₁_gt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * y₁ - 1 : 𝓞 K) : K) := by
    intro w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have ⟨hpos, hlt⟩ := hb_real_bounds w hw
    have hdist : dist (σ (b : K)) 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    have hnear := hδ₀ hdist
    rw [hval0, Real.dist_eq] at hnear
    have hmap : σ (y₁ : K) = pellY (σ (b : K)) m :=
      map_pellY (σ.comp (algebraMap (𝓞 K) K)) b m
    have hygt : (1 : ℝ) / 2 < σ (y₁ : K) := by
      rw [hmap]; linarith [(abs_lt.mp hnear).1]
    have : (0 : ℝ) < 2 * σ (y₁ : K) - 1 := by linarith
    simpa [σ, map_sub, map_mul, map_ofNat, map_one] using this
  have hN₁_ex : ∃ N₁ : ℕ, 0 < N₁ ∧ y₁ ∣ (N₁ : 𝓞 K) := by
    let p := minpoly ℤ y₁
    have hp_irred : Irreducible p :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℤ) y₁)
    have hcoeff_ne : p.coeff 0 ≠ 0 := by
      intro hc0
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
      rcases hp_irred.isUnit_or_isUnit hq with hXu | hqu
      · exact Polynomial.not_isUnit_X hXu
      · have hev : Polynomial.aeval y₁ p = 0 := minpoly.aeval ℤ y₁
        rw [hq, map_mul, Polynomial.aeval_X] at hev
        rcases mul_eq_zero.mp hev with hy | hqy
        · exact hy₁0 hy
        · exact (hqu.map (Polynomial.aeval y₁)).ne_zero hqy
    refine ⟨(p.coeff 0).natAbs, Int.natAbs_pos.mpr hcoeff_ne, ?_⟩
    have hdivX : p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
      simpa [add_comm] using (Polynomial.X_mul_divX_add p).symm
    have hev : Polynomial.aeval y₁ p = 0 := minpoly.aeval ℤ y₁
    rw [hdivX, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at hev
    have hy_dvd_c0 : y₁ ∣ (p.coeff 0 : 𝓞 K) :=
      ⟨-Polynomial.aeval y₁ p.divX, by linear_combination hev⟩
    obtain ⟨d, hd⟩ := hy_dvd_c0
    rcases Int.natAbs_eq (p.coeff 0) with hpos | hneg
    · refine ⟨d, ?_⟩
      have h1 : ((p.coeff 0).natAbs : 𝓞 K) = (p.coeff 0 : 𝓞 K) := by
        rw [← Int.cast_natCast, hpos.symm]
      rw [h1, hd]
    · refine ⟨-d, ?_⟩
      have h1 : ((p.coeff 0).natAbs : 𝓞 K) = -(p.coeff 0 : 𝓞 K) := by
        have hZ : ((p.coeff 0).natAbs : ℤ) = -p.coeff 0 := by omega
        rw [← Int.cast_natCast, hZ, Int.cast_neg]
      rw [h1, hd]; ring
  obtain ⟨N₁, hN₁_pos, hN₁_dvd⟩ := hN₁_ex
  let φ : {w : InfinitePlace K // w ≠ w₀} → ℝ := fun w =>
    (m : ℝ) * (N₁ : ℝ) * Real.arccos (InfinitePlace.embedding_of_isReal (hreal w.1 w.2) (b : K))
  obtain ⟨s, hs_pos, hs_cos⟩ := exists_pos_nat_cos_gt_half φ
  let L : ℕ := m * (N₁ * s)
  let X_L : 𝓞 K := pellX b L
  let Y_L : 𝓞 K := pellY b L
  have hL_pos : 1 ≤ L := Nat.mul_pos (by omega) (Nat.mul_pos hN₁_pos hs_pos)
  have hYL0 : Y_L ≠ 0 := by
    intro h0
    have hpos := norm_pellY_pos hφ₀b_ge2 hL_pos
    have hmap0 : pellY (φ₀ b) L = 0 := by rw [← map_pellY φ₀]; change φ₀ Y_L = 0; rw [h0, map_zero]
    rw [hmap0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hYL_dvd : ∃ t₁ : 𝓞 K, Y_L = y₁ ^ 2 * t₁ := by
    obtain ⟨C, hC⟩ := pellY_mul_mod_cube b m (N₁ * s)
    obtain ⟨d, hd⟩ := hN₁_dvd
    refine ⟨d * (s : 𝓞 K) * pellX b m ^ (N₁ * s - 1) + C * y₁, ?_⟩
    change pellY b (m * (N₁ * s)) = _
    rw [hC, Nat.cast_mul, hd]
    simp only [y₁]; ring
  obtain ⟨t₁, ht₁⟩ := hYL_dvd
  have hXL_gt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * X_L - 1 : 𝓞 K) : K) := by
    intro w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have hbw : |σ (b : K)| ≤ 1 / 2 := by
      rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal (hreal w hw)]
      exact hb_le_half w hw
    have hb1 : -1 ≤ σ (b : K) ∧ σ (b : K) ≤ 1 := by
      have := abs_le.mp hbw; exact ⟨by linarith, by linarith⟩
    have hmap : σ (X_L : K) = pellX (σ (b : K)) L :=
      map_pellX (σ.comp (algebraMap (𝓞 K) K)) b L
    have hcos : pellX (σ (b : K)) L = Real.cos ((s : ℝ) * φ ⟨w, hw⟩) := by
      rw [← Real.cos_arccos hb1.1 hb1.2, pellX_cos]
      congr 1
      simp only [L, φ, Nat.cast_mul]
      ring
    have hgt : (1 : ℝ) / 2 < σ (X_L : K) := by
      rw [hmap, hcos]; exact hs_cos ⟨w, hw⟩
    have : (0 : ℝ) < 2 * σ (X_L : K) - 1 := by linarith
    simpa [σ, map_sub, map_mul, map_ofNat, map_one] using this
  have hXL0 : X_L ≠ 0 := by
    intro h0
    have h := hXL_gt w₁ hw₁_ne
    simp [h0] at h
    linarith
  let β : 𝓞 K := (b ^ 2 - 1) * y₁ * t₁ * Y_L
  have hbez : X_L ^ 2 - y₁ * β = 1 := by
    have hpe := pell_eq b L
    change X_L ^ 2 - (b ^ 2 - 1) * Y_L ^ 2 = 1 at hpe
    rw [show y₁ * β = (b ^ 2 - 1) * (y₁ ^ 2 * t₁) * Y_L by simp [β]; ring, ← ht₁]
    linear_combination hpe
  let a₀ : 𝓞 K := X_L ^ 2 - b * y₁ * β
  have hD0 : X_L * y₁ ≠ 0 := mul_ne_zero hXL0 hy₁0
  obtain ⟨c₂, hc₂⟩ := exists_mul_approx_at_realPlaces hreal hD0
    (fun w => 1 / (2 * (B : ℝ)) - InfinitePlace.embedding_of_isReal (hreal w.1 w.2) (a₀ : K))
    (by positivity : (0 : ℝ) < 1 / (2 * (B : ℝ)))
  let a : 𝓞 K := a₀ + (X_L * y₁) * c₂
  have ha_real_bounds : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) (a : K) ∧
      InfinitePlace.embedding_of_isReal (hreal w hw) (a : K) < 1 / (B : ℝ) := by
    intro w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have h := hc₂ w hw
    have ha_eq : σ (a : K) = σ (a₀ : K) + σ (((X_L * y₁) * c₂ : 𝓞 K) : K) := by
      simp [a, σ, map_add]
    rw [abs_lt] at h
    have hB2 : 1 / (2 * (B : ℝ)) + 1 / (2 * (B : ℝ)) = 1 / (B : ℝ) := by field_simp; ring
    exact ⟨by rw [ha_eq]; linarith, by rw [ha_eq]; linarith⟩
  have ha0 : a ≠ 0 := by
    intro h0
    have h := (ha_real_bounds w₁ hw₁_ne).1
    simp [h0] at h
  let t₂ : 𝓞 K := X_L - b * X_L + y₁ * c₂
  have hab_dvd : a - b = X_L * t₂ := by
    simp only [a, a₀, t₂]
    linear_combination b * hbez
  let t₃ : 𝓞 K := β * (1 - b) + X_L * c₂
  have ha1_dvd : a - 1 = y₁ * t₃ := by
    simp only [a, a₀, t₃]
    linear_combination hbez
  let u : 𝓞 K := pellX a m
  let v : 𝓞 K := pellY a m
  obtain ⟨t₄, ht₄⟩ := pellY_sub_dvd_of_dvd ⟨t₂, hab_dvd⟩ m
  obtain ⟨t₅, ht₅⟩ := pellY_sub_dvd_of_dvd ⟨t₃, ha1_dvd⟩ m
  rw [pellY_one_arg] at ht₅
  rw [shlapentokhIntPred_iff]
  refine ⟨b, c, x₁, y₁, X_L, Y_L, t₁, a, t₂, t₃, u, v, t₄, t₅,
    hz0, ?_, hb0, rfl, ?_, pell_eq b m, hy₁0, hy₁_ne1, hy₁_nem1, hy₁_gt,
    pell_eq b L, hYL0, ht₁, hXL_gt, ha0, ?_, hab_dvd, ha1_dvd, pell_eq a m, ht₄, ht₅⟩
  · intro w hw
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    simpa [z, map_sub, map_natCast, map_one] using this
  · intro w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have ⟨hpos, hlt⟩ := hb_real_bounds w hw
    have hbm : σ (b : K) < 1 / ((B : ℝ) * (m : ℝ) ^ 2) := lt_of_lt_of_le hlt (min_le_right _ _)
    have hprod_lt : (B : ℝ) * (m : ℝ) ^ 2 * σ (b : K) < 1 := by
      rwa [lt_div_iff₀' (by positivity : (0 : ℝ) < (B : ℝ) * (m : ℝ) ^ 2)] at hbm
    have hprod_pos : 0 < (B : ℝ) * (m : ℝ) ^ 2 * σ (b : K) := by positivity
    constructor
    · have : (0 : ℝ) < 1 - (B : ℝ) * (m : ℝ) ^ 2 * σ (b : K) := by linarith
      simpa [σ, z, map_sub, map_mul, map_pow, map_natCast, map_one] using this
    · have : (0 : ℝ) < 1 + (B : ℝ) * (m : ℝ) ^ 2 * σ (b : K) := by linarith
      simpa [σ, z, map_add, map_mul, map_pow, map_natCast, map_one] using this
  · intro w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have ⟨hpos, hlt⟩ := ha_real_bounds w hw
    have hBa_lt : (B : ℝ) * σ (a : K) < 1 := by
      rwa [lt_div_iff₀' hB_pos] at hlt
    have hBa_pos : 0 < (B : ℝ) * σ (a : K) := mul_pos hB_pos hpos
    constructor
    · have : (0 : ℝ) < 1 - (B : ℝ) * σ (a : K) := by linarith
      simpa [σ, map_sub, map_mul, map_natCast, map_one] using this
    · have : (0 : ℝ) < 1 + (B : ℝ) * σ (a : K) := by linarith
      simpa [σ, map_add, map_mul, map_natCast, map_one] using this

end UnifiedPredicate

end Manin72Full.Shlapentokh
end

section
namespace Manin72Full.Dioph

open MvPolynomial

variable {R : Type} [CommRing R]

def IsPolyFun {α : Type} (f : (α → R) → R) : Prop :=
  ∃ p : MvPolynomial α R, ∀ v, f v = eval v p

def DiophPred {α : Type} (P : (α → R) → Prop) : Prop :=
  ∃ (m n : Type) (_ : Finite m) (_ : Finite n) (p : m → MvPolynomial (α ⊕ n) R),
    ∀ v, P v ↔ ∃ w : n → R, ∀ j, eval (Sum.elim v w) (p j) = 0

namespace IsPolyFun

variable {α : Type} {f g : (α → R) → R}

theorem const (c : R) : IsPolyFun (fun _ : α → R => c) := ⟨C c, fun v => by simp⟩

theorem var (i : α) : IsPolyFun (fun v : α → R => v i) := ⟨X i, fun v => by simp⟩

theorem add (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun (fun v => f v + g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun v => by simp [hp, hq]⟩

theorem sub (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun (fun v => f v - g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun v => by simp [hp, hq]⟩

theorem mul (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun (fun v => f v * g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun v => by simp [hp, hq]⟩

theorem neg (hf : IsPolyFun f) : IsPolyFun (fun v => -f v) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun v => by simp [hp]⟩

theorem pow (hf : IsPolyFun f) (k : ℕ) : IsPolyFun (fun v => f v ^ k) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ k, fun v => by simp [hp]⟩

theorem comp_inl {β : Type} (hf : IsPolyFun f) :
    IsPolyFun (fun v : (α ⊕ β) → R => f (v ∘ Sum.inl)) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨rename Sum.inl p, fun v => by rw [eval_rename]; exact hp _⟩

end IsPolyFun

namespace DiophPred

variable {α : Type} {P Q : (α → R) → Prop}

theorem congr (h : ∀ v, P v ↔ Q v) (hP : DiophPred P) : DiophPred Q := by
  obtain ⟨m, n, hm, hn, p, hp⟩ := hP
  exact ⟨m, n, hm, hn, p, fun v => (h v).symm.trans (hp v)⟩

theorem eq_zero {f : (α → R) → R} (hf : IsPolyFun f) : DiophPred (fun v => f v = 0) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨Unit, Empty, inferInstance, inferInstance, fun _ => rename Sum.inl p, fun v => ?_⟩
  constructor
  · intro h
    refine ⟨fun e => e.elim, fun _ => ?_⟩
    rw [eval_rename, Sum.elim_comp_inl, ← hp, h]
  · rintro ⟨w, hw⟩
    have := hw ()
    rwa [eval_rename, Sum.elim_comp_inl, ← hp] at this

theorem eq {f g : (α → R) → R} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    DiophPred (fun v => f v = g v) :=
  congr (fun v => sub_eq_zero) (eq_zero (hf.sub hg))

theorem and (hP : DiophPred P) (hQ : DiophPred Q) : DiophPred (fun v => P v ∧ Q v) := by
  classical
  obtain ⟨m₁, n₁, hm₁, hn₁, p₁, hp₁⟩ := hP
  obtain ⟨m₂, n₂, hm₂, hn₂, p₂, hp₂⟩ := hQ
  refine ⟨m₁ ⊕ m₂, n₁ ⊕ n₂, inferInstance, inferInstance,
    Sum.elim (fun j => rename (Sum.map id Sum.inl) (p₁ j))
      (fun j => rename (Sum.map id Sum.inr) (p₂ j)), fun v => ?_⟩
  have e₁ (w : n₁ ⊕ n₂ → R) :
      Sum.elim v w ∘ Sum.map id Sum.inl = Sum.elim v (w ∘ Sum.inl) := by
    funext a; cases a <;> rfl
  have e₂ (w : n₁ ⊕ n₂ → R) :
      Sum.elim v w ∘ Sum.map id Sum.inr = Sum.elim v (w ∘ Sum.inr) := by
    funext a; cases a <;> rfl
  show (P v ∧ Q v) ↔ _
  rw [hp₁, hp₂]
  constructor
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    refine ⟨Sum.elim w₁ w₂, ?_⟩
    rintro (j | j)
    · simp only [Sum.elim_inl, eval_rename, e₁, Sum.elim_comp_inl]
      exact hw₁ j
    · simp only [Sum.elim_inr, eval_rename, e₂, Sum.elim_comp_inr]
      exact hw₂ j
  · rintro ⟨w, hw⟩
    refine ⟨⟨w ∘ Sum.inl, fun j => ?_⟩, ⟨w ∘ Sum.inr, fun j => ?_⟩⟩
    · have := hw (Sum.inl j)
      simpa only [Sum.elim_inl, eval_rename, e₁] using this
    · have := hw (Sum.inr j)
      simpa only [Sum.elim_inr, eval_rename, e₂] using this

theorem exists_ {β : Type} [Finite β] {P : ((α ⊕ β) → R) → Prop} (hP : DiophPred P) :
    DiophPred (fun v : α → R => ∃ u : β → R, P (Sum.elim v u)) := by
  obtain ⟨m, n, hm, hn, p, hp⟩ := hP
  refine ⟨m, β ⊕ n, hm, inferInstance,
    fun j => rename (Equiv.sumAssoc α β n) (p j), fun v => ?_⟩
  have e (w : β ⊕ n → R) :
      Sum.elim v w ∘ (Equiv.sumAssoc α β n) =
        Sum.elim (Sum.elim v (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
    funext a
    rcases a with (a | b) | c <;> rfl
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨w, hw⟩ := (hp _).mp hu
    refine ⟨Sum.elim u w, fun j => ?_⟩
    rw [eval_rename, e]
    exact hw j
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ Sum.inl, (hp _).mpr ⟨w ∘ Sum.inr, fun j => ?_⟩⟩
    have := hw j
    rwa [eval_rename, e] at this

theorem of_unary {Ψ : R → Prop} (hΨ : DiophPred (fun v : Unit → R => Ψ (v ())))
    {g : (α → R) → R} (hg : IsPolyFun g) : DiophPred (fun v => Ψ (g v)) := by
  obtain ⟨m, n, hm, hn, p, hp⟩ := hΨ
  obtain ⟨G, hG⟩ := hg
  let s : Unit ⊕ n → MvPolynomial (α ⊕ n) R :=
    Sum.elim (fun _ => rename Sum.inl G) (fun k => X (Sum.inr k))
  refine ⟨m, n, hm, hn, fun j => bind₁ s (p j), fun v => ?_⟩
  have e (w : n → R) (j : m) : eval (Sum.elim v w) (bind₁ s (p j)) =
      eval (Sum.elim (fun _ => g v) w) (p j) := by
    rw [show eval (Sum.elim v w) (bind₁ s (p j)) =
        eval (fun i => eval (Sum.elim v w) (s i)) (p j) from eval₂Hom_bind₁ _ _ _ _]
    have hfun : (fun i => eval (Sum.elim v w) (s i)) = Sum.elim (fun _ => g v) w := by
      funext i
      rcases i with _ | k
      · simp only [s, Sum.elim_inl, eval_rename, Sum.elim_comp_inl, ← hG]
      · simp [s]
    rw [hfun]
  simp only [e]
  exact hp (fun _ => g v)

theorem true_ : DiophPred (fun _ : α → R => True) :=
  congr (fun _ => iff_of_true rfl trivial) (eq_zero (IsPolyFun.const (0 : R)))

theorem toSystem {P : (Unit → R) → Prop} (hP : DiophPred P) :
    ManinKP.SystemDiophantine.{0,0} {x : R | P (fun _ => x)} := by
  obtain ⟨m, n, hm, hn, p, hp⟩ := hP
  exact ⟨m, n, hm, hn, p, fun x => hp _⟩

end DiophPred

end Manin72Full.Dioph
end

section
open NumberField InfinitePlace
open scoped NumberField
namespace Manin72Full
variable {K : Type} [Field K] [NumberField K]

private lemma rat_four (q : ℚ) (hq : 0 < q) :
    ∃ f : Fin 4 → K, (q : K) = ∑ j, f j ^ 2 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (q.num.natAbs * q.den)
  have hd : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hq' : 0 ≤ q.num := (Rat.num_nonneg.mpr hq.le)
  have he : (a : K)^2 + (b : K)^2 + (c : K)^2 + (d : K)^2 = (q.num : K) * q.den := by
    have hh := congrArg (Nat.cast : ℕ → K) h
    rw [Nat.cast_mul, ← Int.cast_natCast (R := K) q.num.natAbs, Int.natCast_natAbs, abs_of_nonneg hq'] at hh
    push_cast at hh
    exact hh
  refine ⟨![(a : K)/q.den,(b : K)/q.den,(c : K)/q.den,(d : K)/q.den], ?_⟩
  simp [Fin.sum_univ_four]
  rw [Rat.cast_def]
  field_simp
  linear_combination -he

-- 以加权迹型取正交基，将所需的平方和项数限制在扩张次数的四倍。
private lemma trace_squares [IsTotallyReal K] (x : K)
    (hx : ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < embedding_of_isReal hw x) :
    ∃ f : Fin (Module.finrank ℚ K) × Fin 4 → K, x = ∑ j, f j ^ 2 := by
  classical
  letI : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let B : LinearMap.BilinForm ℚ K :=
    (Algebra.traceForm ℚ K).comp (Algebra.lmul ℚ K x⁻¹) LinearMap.id
  have hb (a b : K) : B a b = Algebra.trace ℚ K (x⁻¹ * a * b) := rfl
  have hsym : B.IsSymm := by
    rw [LinearMap.BilinForm.isSymm_def]
    intro a b
    rw [hb,hb,mul_right_comm]
  obtain ⟨b,ho⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hsym)
  let q := fun i => B (b i) (b i)
  have hp (i) : 0 < q i := by
    have he : ((q i : ℚ) : ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ (x⁻¹ * b i * b i) := by
      rw [← trace_eq_sum_embeddings]; rfl
    have hr := congrArg Complex.re he
    rw [Complex.ratCast_re, Complex.re_sum] at hr
    suffices (0 : ℝ) < q i by exact_mod_cast this
    rw [hr]
    haveI : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    refine Finset.sum_pos (fun σ _ => ?_) Finset.univ_nonempty
    let w := InfinitePlace.mk σ.toRingHom
    have hw := IsTotallyReal.isReal w
    let e := embedding_of_isReal hw
    have he' (z : K) : (σ z).re = e z := by
      have hh : (e z : ℂ) = σ z := by
        rw [embedding_of_isReal_apply, embedding_mk_eq_of_isReal (isReal_mk_iff.mp hw)]
        rfl
      rw [← hh, Complex.ofReal_re]
    rw [he', map_mul, map_mul, map_inv₀, mul_assoc]
    exact mul_pos (inv_pos.mpr (hx w hw)) (mul_self_pos.mpr ((map_ne_zero_iff e e.injective).mpr (b.ne_zero i)))
  have coeff (z : K) (i) : B z (b i) = b.repr z i * q i := by
    conv_lhs => rw [← b.sum_repr z]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    · intro j _ hj
      have hj' : B (b j) (b i) = 0 := ho hj
      rw [map_smul, LinearMap.smul_apply, hj', smul_zero]
    · simp
  have idtr : ∑ i, (q i)⁻¹ • (b i * b i) = x := by
    have h (y : K) : Algebra.trace ℚ K ((∑ i, (q i)⁻¹ • (b i * b i)) * y) =
        Algebra.trace ℚ K (x*y) := by
      rw [Finset.sum_mul, map_sum, Algebra.trace_eq_matrix_trace b (x*y), Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
      have hx0 : x ≠ 0 := by
        intro h0
        have hh := hx (Classical.arbitrary _) (IsTotallyReal.isReal _)
        simp [h0] at hh
      have hi := coeff (x*y*b i) i
      rw [hb, show x⁻¹ * (x * y * b i) * b i = b i * b i * y by field_simp] at hi
      rw [hi, mul_comm _ (q i), inv_mul_cancel_left₀ (hp i).ne']
    apply sub_eq_zero.mp
    apply (traceForm_nondegenerate ℚ K).1
    intro y
    rw [Algebra.traceForm_apply, sub_mul, map_sub, h, sub_self]
  choose g hg using fun i => rat_four (K := K) (q i)⁻¹ (inv_pos.mpr (hp i))
  refine ⟨fun j => g j.1 j.2 * b j.1, ?_⟩
  rw [← idtr, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Algebra.smul_def, eq_ratCast, hg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

end Manin72Full

end

section
open scoped NumberField
open NumberField InfinitePlace

namespace Manin72Full

section Positivity

variable {K : Type} [Field K] [NumberField K]

theorem exists_sign_element (w₀ : InfinitePlace K) :
    ∃ h : 𝓞 K, (∀ w : InfinitePlace K, w ≠ w₀ → ∀ hw : w.IsReal,
        0 < embedding_of_isReal hw (h : K)) ∧
      ∀ hw₀ : w₀.IsReal, embedding_of_isReal hw₀ (h : K) ≤ -1 := by
  by_cases hr : w₀.IsReal
  · obtain ⟨δ, hlarge, hsmall⟩ :=
      ManinKP.Denef.exists_ringOfIntegers_large_at_real_embedding w₀ hr 2 1 one_pos
    refine ⟨1 - δ, fun w hw hwr => ?_, fun hw₀ => ?_⟩
    · have hb := hsmall w hw
      have habs : |embedding_of_isReal hwr (δ : K)| < 1 := by
        rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
        exact hb
      have : embedding_of_isReal hwr ((1 - δ : 𝓞 K) : K) =
          1 - embedding_of_isReal hwr (δ : K) := by
        push_cast
        simp
      rw [this]
      linarith [le_abs_self (embedding_of_isReal hwr (δ : K))]
    · have : embedding_of_isReal hw₀ ((1 - δ : 𝓞 K) : K) =
          1 - embedding_of_isReal hw₀ (δ : K) := by
        push_cast
        simp
      rw [this]
      linarith
  · obtain ⟨δ, -, hsmall⟩ := ManinKP.Denef.exists_ringOfIntegers_large_at_place w₀ 2 1 one_pos
    refine ⟨1 - δ, fun w hw hwr => ?_, fun hw₀ => absurd hw₀ hr⟩
    have hb := hsmall w hw
    have habs : |embedding_of_isReal hwr (δ : K)| < 1 := by
      rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
      exact hb
    have : embedding_of_isReal hwr ((1 - δ : 𝓞 K) : K) =
        1 - embedding_of_isReal hwr (δ : K) := by
      push_cast
      simp
    rw [this]
    linarith [le_abs_self (embedding_of_isReal hwr (δ : K))]

variable [IsTotallyReal K]

private abbrev SqIdx (K : Type) [Field K] [NumberField K] := Fin (Module.finrank ℚ K) × Fin 4

theorem pos_away_iff {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal) (hne : ∃ w : InfinitePlace K, w ≠ w₀)
    {h : 𝓞 K} (hpos : ∀ w : InfinitePlace K, w ≠ w₀ → ∀ hw : w.IsReal,
        0 < embedding_of_isReal hw (h : K))
    (hneg : ∀ hw₀ : w₀.IsReal, embedding_of_isReal hw₀ (h : K) ≤ -1) (x : 𝓞 K) :
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀), 0 < embedding_of_isReal (hreal w hw) (x : K)) ↔
      x ≠ 0 ∧ ∃ (t y₅ : 𝓞 K) (u : SqIdx K → 𝓞 K), t ≠ 0 ∧
        x * t ^ 2 = (∑ i, u i ^ 2) + h * y₅ ^ 2 := by
  classical
  constructor
  · intro hx
    obtain ⟨w₁, hw₁⟩ := hne
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := hx w₁ hw₁
      simp at this
    refine ⟨hx0, ?_⟩

    let r : InfinitePlace K → ℝ := fun w =>
      if hw : w ≠ w₀ then embedding_of_isReal (hreal w hw) (x : K) /
        embedding_of_isReal (hreal w hw) (h : K) else 1
    have hr : ∀ w, 0 < r w := by
      intro w
      by_cases hw : w ≠ w₀
      · simp only [r, dif_pos hw]
        exact div_pos (hx w hw) (hpos w hw (hreal w hw))
      · simp only [r, dif_neg hw]
        exact one_pos
    let δ : ℝ := Finset.univ.inf' ⟨w₀, Finset.mem_univ _⟩ r
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun w _ => hr w
    have hδr : ∀ w, δ ≤ r w := fun w => Finset.inf'_le _ (Finset.mem_univ w)
    let ε : ℝ := Real.sqrt (δ / 2)
    have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    have hε2 : ε ^ 2 = δ / 2 := Real.sq_sqrt (by positivity)
    let B : ℝ := (if hw₀ : w₀.IsReal then |embedding_of_isReal hw₀ (x : K)| else 0) + 1
    obtain ⟨y, hyB, hysmall⟩ := ManinKP.Denef.exists_ringOfIntegers_large_at_place w₀ B ε hε
    let z : K := (x : K) - (h : K) * (y : K) ^ 2
    have hz : ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < embedding_of_isReal hw z := by
      intro w hwr
      have hez : embedding_of_isReal hwr z = embedding_of_isReal hwr (x : K) -
          embedding_of_isReal hwr (h : K) * embedding_of_isReal hwr (y : K) ^ 2 := by
        simp [z]
      rw [hez]
      have hnorm : |embedding_of_isReal hwr (y : K)| = w (y : K) := by
        rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
      by_cases hw : w = w₀
      · subst hw
        have hhneg := hneg hwr
        have hB : B = |embedding_of_isReal hwr (x : K)| + 1 := by
          simp only [B, dif_pos hwr]
        have hy1 : B < |embedding_of_isReal hwr (y : K)| := by rw [hnorm]; exact hyB
        have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg (embedding_of_isReal hwr (x : K))]
        have hysq : B < embedding_of_isReal hwr (y : K) ^ 2 := by
          rw [← sq_abs]
          nlinarith
        have hx' := neg_abs_le (embedding_of_isReal hwr (x : K))
        nlinarith [sq_nonneg (embedding_of_isReal hwr (y : K))]
      · have hxw := hx w hw
        have hhw := hpos w hw hwr
        have hysm : |embedding_of_isReal hwr (y : K)| < ε := by rw [hnorm]; exact hysmall w hw
        have hysq : embedding_of_isReal hwr (y : K) ^ 2 < δ / 2 := by
          rw [← hε2, ← sq_abs]
          exact pow_lt_pow_left₀ hysm (abs_nonneg _) (by norm_num)
        have hrw : r w = embedding_of_isReal (hreal w hw) (x : K) /
            embedding_of_isReal (hreal w hw) (h : K) := by
          simp only [r, dif_pos hw]
        have hle := hδr w
        rw [hrw, le_div_iff₀ hhw] at hle
        have hhy : embedding_of_isReal hwr (h : K) * embedding_of_isReal hwr (y : K) ^ 2 ≤
            embedding_of_isReal hwr (h : K) * (δ / 2) :=
          mul_le_mul_of_nonneg_left hysq.le hhw.le
        have : δ * embedding_of_isReal hwr (h : K) ≤ embedding_of_isReal hwr (x : K) := hle
        nlinarith
    obtain ⟨f, hf⟩ := trace_squares z hz
    obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) f
    choose u hu using ht
    let a : 𝓞 K := t.val
    have hu' (i) : (u i : K) = (a : K) * f i := by
      simpa only [Algebra.smul_def] using hu i
    refine ⟨a, a * y, u, nonZeroDivisors.ne_zero t.property, ?_⟩
    apply RingOfIntegers.coe_injective
    simp only [map_add, map_mul, map_pow, map_sum, hu', mul_pow, ← Finset.mul_sum, ← hf]
    dsimp [z]
    ring
  · rintro ⟨hx0, t, y₅, u, ht, heq⟩ w hw
    let f := embedding_of_isReal (hreal w hw)
    have hm := congrArg (f.comp (algebraMap (𝓞 K) K)) heq
    simp only [RingHom.comp_apply, map_add, map_mul, map_pow, map_sum] at hm
    have hft : f (t : K) ≠ 0 := by
      intro h0
      apply ht
      apply RingOfIntegers.coe_injective
      simpa using f.injective (h0.trans (map_zero f).symm)
    have hfx : f (x : K) ≠ 0 := by
      intro h0
      apply hx0
      apply RingOfIntegers.coe_injective
      simpa using f.injective (h0.trans (map_zero f).symm)
    have hh := hpos w hw (hreal w hw)
    have ht2 : 0 < f (t : K) ^ 2 := by positivity
    have hnn : 0 ≤ f (x : K) * f (t : K) ^ 2 := by
      rw [hm]
      have : 0 ≤ f (h : K) * f (y₅ : K) ^ 2 := mul_nonneg hh.le (sq_nonneg _)
      exact add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) this
    have h0 : 0 ≤ f (x : K) := nonneg_of_mul_nonneg_left hnn ht2
    exact lt_of_le_of_ne h0 (Ne.symm hfx)

end Positivity

namespace Dioph.DiophPred

open Dioph

variable {K : Type} [Field K] [NumberField K] {α : Type}

theorem ne_zero {f : (α → 𝓞 K) → 𝓞 K} (hf : IsPolyFun f) : DiophPred (fun v => f v ≠ 0) := by
  have h : DiophPred (fun v : (α ⊕ Fin 2) → 𝓞 K =>
      (2 * v (Sum.inr 0) - 1) * (3 * v (Sum.inr 0) - 1) = v (Sum.inr 1) * f (v ∘ Sum.inl)) := by
    apply eq
    · exact ((IsPolyFun.const 2).mul (IsPolyFun.var _) |>.sub (IsPolyFun.const 1)).mul
        ((IsPolyFun.const 3).mul (IsPolyFun.var _) |>.sub (IsPolyFun.const 1))
    · exact (IsPolyFun.var _).mul hf.comp_inl
  refine congr (fun v => ?_) (exists_ h)
  rw [ManinKP.numberRing_ne_zero_iff_guard K (f v)]
  simp only [Sum.elim_inr, Sum.elim_comp_inl]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u 0, u 1, hu⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨![a, b], by simpa using hab⟩

theorem pos_away [IsTotallyReal K]
    {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal) (hne : ∃ w : InfinitePlace K, w ≠ w₀)
    {f : (α → 𝓞 K) → 𝓞 K} (hf : IsPolyFun f) :
    DiophPred (fun v => ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < embedding_of_isReal (hreal w hw) ((f v : 𝓞 K) : K)) := by
  obtain ⟨h, hpos, hneg⟩ := exists_sign_element w₀
  let ι := SqIdx K
  let β := Fin 2 ⊕ ι
  let j (i : Fin 2) : α ⊕ β := Sum.inr (Sum.inl i)
  let k (i : ι) : α ⊕ β := Sum.inr (Sum.inr i)
  have hsys : DiophPred (fun v : (α ⊕ β) → 𝓞 K =>
      v (j 0) ≠ 0 ∧
      f (v ∘ Sum.inl) * v (j 0) ^ 2 = (∑ i, v (k i) ^ 2) + h * v (j 1) ^ 2) := by
    refine and (ne_zero (IsPolyFun.var _)) (eq ?_ ?_)
    · exact hf.comp_inl.mul ((IsPolyFun.var _).pow 2)
    · refine IsPolyFun.add ?_ ((IsPolyFun.const h).mul ((IsPolyFun.var _).pow 2))
      exact ⟨∑ i, MvPolynomial.X (k i) ^ 2, fun v => by simp⟩
  refine congr (fun v => ?_) (and (ne_zero hf) (exists_ hsys))
  rw [pos_away_iff hreal hne hpos hneg (f v)]
  simp only [j, k, Sum.elim_inr, Sum.elim_comp_inl]
  constructor
  · rintro ⟨h0, u, hu0, hu⟩
    exact ⟨h0, u (Sum.inl 0), u (Sum.inl 1), u ∘ Sum.inr, hu0, hu⟩
  · rintro ⟨h0, t, y, u, ht, he⟩
    exact ⟨h0, Sum.elim ![t, y] u, ht, he⟩

end Dioph.DiophPred
end Manin72Full
end

section
open scoped NumberField
open NumberField InfinitePlace

namespace Manin72Full

open Dioph

section

variable {K : Type} [Field K] [NumberField K]

theorem mem_range_intCast_of_eq_rat {x : 𝓞 K} {q : ℚ} (hq : (x : K) = algebraMap ℚ K q) :
    x ∈ Set.range (Int.cast : ℤ → 𝓞 K) := by
  have hq_int : IsIntegral ℤ q := by
    have hK_int : IsIntegral ℤ (algebraMap ℚ K q) := hq ▸ x.2
    exact (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hK_int
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨n, ?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  change ((n : 𝓞 K) : K) = (x : K)
  rw [hq, ← hn]
  simp

theorem integerImage_eq_univ_of_finrank_eq_one (hdim : Module.finrank ℚ K = 1) :
    ManinKP.integerImage (𝓞 K) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  have hsurj : Function.Surjective (Algebra.linearMap ℚ K) := by
    have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
    have hrank : Module.finrank ℚ ℚ = Module.finrank ℚ K := by
      rw [Module.finrank_self, hdim]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  obtain ⟨q, hq⟩ := hsurj (x : K)
  exact mem_range_intCast_of_eq_rat hq.symm

theorem exists_infPlace_compl_isReal (hK : nrComplexPlaces K ≤ 1) :
    ∃ w₀ : InfinitePlace K, ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal := by
  classical
  by_cases h0 : nrComplexPlaces K = 0
  · obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    refine ⟨w₀, fun w _ => ?_⟩
    by_contra hnr
    have hc : w.IsComplex := not_isReal_iff_isComplex.mp hnr
    have hpos : 0 < nrComplexPlaces K := by
      rw [nrComplexPlaces]
      exact Fintype.card_pos_iff.mpr ⟨⟨w, hc⟩⟩
    omega
  · have hpos : 0 < Fintype.card {w : InfinitePlace K // w.IsComplex} := by
      have h1 : 0 < nrComplexPlaces K := by omega
      rwa [nrComplexPlaces] at h1
    obtain ⟨⟨w₀, hw₀⟩⟩ := Fintype.card_pos_iff.mp hpos
    refine ⟨w₀, fun w hne => ?_⟩
    by_contra hnr
    have hc : w.IsComplex := not_isReal_iff_isComplex.mp hnr
    have hcard : Fintype.card {v : InfinitePlace K // v.IsComplex} ≤ 1 := by
      rwa [nrComplexPlaces] at hK
    have hsub : Subsingleton {v : InfinitePlace K // v.IsComplex} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard
    have heq : (⟨w, hc⟩ : {v : InfinitePlace K // v.IsComplex}) = ⟨w₀, hw₀⟩ :=
      Subsingleton.elim _ _
    exact hne (congrArg Subtype.val heq)

theorem exists_ne_place (hK : nrComplexPlaces K ≤ 1) (hr1 : 1 ≤ nrRealPlaces K)
    (hdeg : 2 ≤ Module.finrank ℚ K)
    (w₀ : InfinitePlace K) : ∃ w : InfinitePlace K, w ≠ w₀ := by
  classical
  by_contra h
  push_neg at h
  have hcard : Fintype.card (InfinitePlace K) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun a b => (h a).trans (h b).symm
  have h1 := card_add_two_mul_card_eq_rank K
  have h2 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
  omega

variable [IsTotallyReal K]

theorem diophPred_shlapentokh {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal) (hne : ∃ w : InfinitePlace K, w ≠ w₀) :
    DiophPred (fun v : Unit → 𝓞 K => Shlapentokh.ShlapentokhIntPred w₀ hreal (v ())) := by
  let B : 𝓞 K := (Shlapentokh.shlapentokhBound K : 𝓞 K)

  have hQ : DiophPred (fun v : (Unit ⊕ Fin 14) → 𝓞 K =>
      v (.inl ()) ≠ 0 ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw) ((v (.inl ()) - 1 : 𝓞 K) : K)) ∧
      v (.inr 0) ≠ 0 ∧
      v (.inr 0) = v (.inl ()) * v (.inr 1) ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw)
          ((1 - B * v (.inl ()) ^ 2 * v (.inr 0) : 𝓞 K) : K)) ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw)
          ((1 + B * v (.inl ()) ^ 2 * v (.inr 0) : 𝓞 K) : K)) ∧
      v (.inr 2) ^ 2 - (v (.inr 0) ^ 2 - 1) * v (.inr 3) ^ 2 = 1 ∧
      v (.inr 3) ≠ 0 ∧ v (.inr 3) - 1 ≠ 0 ∧ v (.inr 3) + 1 ≠ 0 ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw) ((2 * v (.inr 3) - 1 : 𝓞 K) : K)) ∧
      v (.inr 4) ^ 2 - (v (.inr 0) ^ 2 - 1) * v (.inr 5) ^ 2 = 1 ∧
      v (.inr 5) ≠ 0 ∧
      v (.inr 5) = v (.inr 3) ^ 2 * v (.inr 6) ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw) ((2 * v (.inr 4) - 1 : 𝓞 K) : K)) ∧
      v (.inr 7) ≠ 0 ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw) ((1 - B * v (.inr 7) : 𝓞 K) : K)) ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw) ((1 + B * v (.inr 7) : 𝓞 K) : K)) ∧
      v (.inr 7) - v (.inr 0) = v (.inr 4) * v (.inr 8) ∧
      v (.inr 7) - 1 = v (.inr 3) * v (.inr 9) ∧
      v (.inr 10) ^ 2 - (v (.inr 7) ^ 2 - 1) * v (.inr 11) ^ 2 = 1 ∧
      v (.inr 11) - v (.inr 3) = v (.inr 4) * v (.inr 12) ∧
      v (.inr 11) - v (.inl ()) = v (.inr 3) * v (.inr 13)) := by
    refine (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ ?_))))))))))))))))))))))
    all_goals first
      | (refine DiophPred.ne_zero (K := K) ?_; (repeat' first | exact IsPolyFun.var _ | exact IsPolyFun.const _ | apply IsPolyFun.add | apply IsPolyFun.sub | apply IsPolyFun.mul | apply IsPolyFun.pow | apply IsPolyFun.neg))
      | (refine DiophPred.pos_away hreal hne ?_; (repeat' first | exact IsPolyFun.var _ | exact IsPolyFun.const _ | apply IsPolyFun.add | apply IsPolyFun.sub | apply IsPolyFun.mul | apply IsPolyFun.pow | apply IsPolyFun.neg))
      | (refine DiophPred.eq ?_ ?_ <;> (repeat' first | exact IsPolyFun.var _ | exact IsPolyFun.const _ | apply IsPolyFun.add | apply IsPolyFun.sub | apply IsPolyFun.mul | apply IsPolyFun.pow | apply IsPolyFun.neg))
  refine DiophPred.congr (fun v => ?_) (DiophPred.exists_ hQ)
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Shlapentokh.shlapentokhIntPred_iff]
  constructor
  · rintro ⟨u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23⟩
    exact ⟨u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8, u 9, u 10, u 11, u 12, u 13,
      h1, h2, h3, h4, fun w hw => ⟨h5 w hw, h6 w hw⟩, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, fun w hw => ⟨h17 w hw, h18 w hw⟩, h19, h20, h21, h22, h23⟩
  · rintro ⟨b, c, x₁, y₁, X_L, Y_L, t₁, a, t₂, t₃, u, v', t₄, t₅,
      h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h19, h20, h21, h22, h23⟩
    refine ⟨![b, c, x₁, y₁, X_L, Y_L, t₁, a, t₂, t₃, u, v', t₄, t₅], ?_⟩
    simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h1, h2, h3, h4, fun w hw => (h5 w hw).1, fun w hw => (h5 w hw).2, h7, h8, h9, h10,
      h11, h12, h13, h14, h15, h16, fun w hw => (h17 w hw).1, fun w hw => (h17 w hw).2, h19,
      h20, h21, h22, h23⟩



theorem systemDiophantine_integers_by_trace (hK : nrComplexPlaces K ≤ 1)
    (hr1 : 1 ≤ nrRealPlaces K) :
    ManinKP.SystemDiophantine.{0,0} (ManinKP.integerImage (𝓞 K)) := by
  classical
  by_cases hdim : Module.finrank ℚ K = 1
  · rw [integerImage_eq_univ_of_finrank_eq_one hdim]
    have := (DiophPred.true_ (R := 𝓞 K) (α := Unit)).toSystem
    simpa using this
  have hdeg : 2 ≤ Module.finrank ℚ K := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    omega
  obtain ⟨w₀, hreal⟩ := exists_infPlace_compl_isReal hK
  have hne := exists_ne_place hK hr1 hdeg w₀
  have hΨ := diophPred_shlapentokh hreal hne
  let Ψ : 𝓞 K → Prop := Shlapentokh.ShlapentokhIntPred w₀ hreal
  have h1 : DiophPred (fun v : (Unit ⊕ Fin 1) → 𝓞 K => Ψ (v (.inr 0))) :=
    DiophPred.of_unary hΨ (IsPolyFun.var _)
  have h2 : DiophPred (fun v : (Unit ⊕ Fin 1) → 𝓞 K => Ψ (v (.inr 0) + 4 * v (.inl ()))) :=
    by refine DiophPred.of_unary hΨ ?_; (repeat' first | exact IsPolyFun.var _ | exact IsPolyFun.const _ | apply IsPolyFun.add | apply IsPolyFun.sub | apply IsPolyFun.mul | apply IsPolyFun.pow | apply IsPolyFun.neg)
  have h := (DiophPred.exists_ (h1.and h2)).toSystem
  convert h using 1
  ext z
  simp only [Set.mem_setOf_eq, Sum.elim_inl, Sum.elim_inr]
  change z ∈ Set.range (Int.cast : ℤ → 𝓞 K) ↔ _
  constructor
  · rintro ⟨n, rfl⟩
    let t : ℕ := n.natAbs + 1
    have ht : 1 ≤ t := by omega
    have htn_nonneg : 0 ≤ (t : ℤ) + n := by
      have : -(n.natAbs : ℤ) ≤ n := by simpa using neg_abs_le n
      omega
    let t' : ℕ := ((t : ℤ) + n).toNat
    have ht'_eq : (t' : ℤ) = (t : ℤ) + n := Int.toNat_of_nonneg htn_nonneg
    have ht' : 1 ≤ t' := by
      have : (1 : ℤ) ≤ (t' : ℤ) := by
        rw [ht'_eq]
        have : -(n.natAbs : ℤ) ≤ n := by simpa using neg_abs_le n
        omega
      exact_mod_cast this
    refine ⟨![(((4 * t + 1 : ℕ) : ℤ) : 𝓞 K)], ?_, ?_⟩
    · exact Shlapentokh.shlapentokhIntPred_four_mul_add_one hdeg hr1 hreal ht
    · have hZ : ((4 * t' + 1 : ℕ) : ℤ) = ((4 * t + 1 : ℕ) : ℤ) + 4 * n := by
        push_cast
        linarith [ht'_eq]
      have hc : (((4 * t' + 1 : ℕ) : ℤ) : 𝓞 K) = (((4 * t + 1 : ℕ) : ℤ) : 𝓞 K) + 4 * (n : 𝓞 K) := by
        rw [hZ]
        push_cast
        ring
      simp only [Matrix.cons_val_fin_one]
      rw [← hc]
      exact Shlapentokh.shlapentokhIntPred_four_mul_add_one hdeg hr1 hreal ht'
  · rintro ⟨u, hu0, hu1⟩
    obtain ⟨m₁, hm₁⟩ := Shlapentokh.ShlapentokhIntPred.mem_range_intCast hdeg hr1 hreal hu0
    obtain ⟨m₂, hm₂⟩ := Shlapentokh.ShlapentokhIntPred.mem_range_intCast hdeg hr1 hreal hu1
    have h4z : (4 : 𝓞 K) * z = ((m₂ - m₁ : ℤ) : 𝓞 K) := by
      push_cast
      rw [hm₁, hm₂]
      ring
    have hz_rat : (z : K) = algebraMap ℚ K ((m₂ - m₁ : ℚ) / 4) := by
      have hK' := congrArg (algebraMap (𝓞 K) K) h4z
      have hK'' : (4 : K) * (z : K) = (m₂ : K) - (m₁ : K) := by
        simpa [map_mul, map_ofNat, map_intCast] using hK'
      have h4_ne : (4 : K) ≠ 0 := by norm_num
      rw [map_div₀, map_sub, map_intCast, map_intCast, map_ofNat]
      field_simp [h4_ne]
      linear_combination hK''
    exact mem_range_intCast_of_eq_rat hz_rat

end

end Manin72Full

namespace ManinKP

theorem totallyRealIntegerSystems_by_trace :
    TotallyRealIntegerSystems := by
  intro K _ _ _
  have hc : NumberField.InfinitePlace.nrComplexPlaces K = 0 :=
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K
  have hr : 1 ≤ NumberField.InfinitePlace.nrRealPlaces K := by
    have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have h2 := Module.finrank_pos (R := ℚ) (M := K)
    omega
  exact Manin72Full.systemDiophantine_integers_by_trace (by omega) hr

end ManinKP
end

end

section
/-
本文件改编自 dgaz52/manin72 的 Mathproof，按 Apache License 2.0 发布。
原始源码见 https://github.com/dgaz52/manin72 。已调整依赖、定理接口和 Lean 版本。
-/
/-
Copyright (c) 2026 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Claude
-/

-- ManinKPSpan

section
namespace ManinKP

open scoped BigOperators NumberField
open NumberField

universe u v

section LinearCombination

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι]

theorem systemDiophantine_linearCombination (b : ι → R) {S : Set R}
    (hS : SystemDiophantine.{u, v} S) :
    SystemDiophantine.{u, v}
      {x | ∃ c : ι → R, (∀ i, c i ∈ S) ∧ ∑ i, c i * b i = x} := by
  classical
  obtain ⟨m, n, hm, hn, p, hp⟩ := hS
  let : Finite m := hm
  let : Finite n := hn
  let W := ι ⊕ (ι × n)
  let r (i : ι) : Unit ⊕ n → Unit ⊕ W :=
    Sum.elim (fun _ => Sum.inr (Sum.inl i)) (fun j => Sum.inr (Sum.inr (i, j)))
  let q : Unit ⊕ (ι × m) → MvPolynomial (Unit ⊕ W) R :=
    Sum.elim
      (fun _ => (∑ i, MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.C (b i)) -
        MvPolynomial.X (Sum.inl ()))
      (fun j => MvPolynomial.rename (r j.1) (p j.2))
  refine ⟨Unit ⊕ (ι × m), W, inferInstance, inferInstance, q, fun x => ?_⟩
  let val (w : W → R) : Unit ⊕ W → R := Sum.elim (fun _ => x) w
  have hsum (w : W → R) :
      MvPolynomial.eval (val w) (q (.inl ())) = (∑ i, w (.inl i) * b i) - x := by
    simp [q, val]
  have hcoeff (w : W → R) (i : ι) (j : m) :
      MvPolynomial.eval (val w) (q (.inr (i, j))) =
        MvPolynomial.eval (Sum.elim (fun _ : Unit => w (.inl i)) (fun k => w (.inr (i, k))))
          (p j) := by
    change MvPolynomial.eval (val w) (MvPolynomial.rename (r i) (p j)) = _
    rw [MvPolynomial.eval_rename]
    have he : val w ∘ r i =
        Sum.elim (fun _ : Unit => w (.inl i)) (fun k => w (.inr (i, k))) := by
      funext a
      cases a <;> rfl
    rw [he]
  change (∃ c : ι → R, (∀ i, c i ∈ S) ∧ ∑ i, c i * b i = x) ↔
    ∃ w : W → R, ∀ j, MvPolynomial.eval (val w) (q j) = 0
  constructor
  · rintro ⟨c, hc, hx⟩
    have hWitness (i : ι) := (hp (c i)).mp (hc i)
    choose w hw using hWitness
    refine ⟨Sum.elim c (fun j => w j.1 j.2), ?_⟩
    rintro (_ | ⟨i, j⟩)
    · rw [hsum]
      exact sub_eq_zero.mpr hx
    · rw [hcoeff]
      exact hw i j
  · rintro ⟨w, hw⟩
    refine ⟨fun i => w (.inl i), fun i => (hp _).mpr ?_, ?_⟩
    · refine ⟨fun k => w (.inr (i, k)), fun j => ?_⟩
      rw [← hcoeff]
      exact hw (.inr (i, j))
    · apply sub_eq_zero.mp
      rw [← hsum]
      exact hw (.inl ())

end LinearCombination

theorem systemDiophantine_ringOfIntegers_of_integer_subset
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) {S : Set (𝓞 L)} (hS : SystemDiophantine.{u, v} S)
    (hInt : Set.range (Int.cast : ℤ → 𝓞 L) ⊆ S)
    (hSub : S ⊆ Set.range (RingOfIntegers.mapRingHom f)) :
    SystemDiophantine.{u, v} (Set.range (RingOfIntegers.mapRingHom f)) := by
  classical
  let g := RingOfIntegers.mapRingHom f
  let I := ULift.{v} (Fin (Module.finrank ℤ (𝓞 K)))
  let b : Module.Basis I ℤ (𝓞 K) :=
    (Module.finBasis ℤ (𝓞 K)).reindex Equiv.ulift.symm
  let v := fun i => g (b i)
  have hspan :
      {x | ∃ c : I → 𝓞 L, (∀ i, c i ∈ S) ∧ ∑ i, c i * v i = x} = Set.range g := by
    ext x
    change (∃ c : I → 𝓞 L, (∀ i, c i ∈ S) ∧ ∑ i, c i * v i = x) ↔ x ∈ Set.range g
    constructor
    · rintro ⟨c, hc, hx⟩
      have hpre i := hSub (hc i)
      choose w hw using hpre
      refine ⟨∑ i, w i * b i, ?_⟩
      rw [map_sum, ← hx]
      change ∀ i : I, g (w i) = c i at hw
      simp only [map_mul, hw, v]
    · rintro ⟨y, rfl⟩
      refine ⟨fun i => ((b.repr y i : ℤ) : 𝓞 L),
        fun i => hInt ⟨b.repr y i, rfl⟩, ?_⟩
      have hsum := congrArg g (b.sum_repr y)
      simpa [map_sum, map_zsmul, zsmul_eq_mul, v] using hsum
  exact hspan ▸ systemDiophantine_linearCombination v hS

end ManinKP
end

-- ManinKPRelative

section
namespace ManinKP

open NumberField
open scoped BigOperators NumberField
open Finset

variable {L : Type*} [Field L] [NumberField L]

noncomputable def relativeAbsNorm (a : 𝓞 L) : ℝ :=
  ‖Algebra.norm ℚ (a : L)‖

theorem relativeAbsNorm_mul (a b : 𝓞 L) :
    relativeAbsNorm (a * b) = relativeAbsNorm a * relativeAbsNorm b := by
  simp [relativeAbsNorm, norm_mul]

theorem relativeAbsNorm_pow (a : 𝓞 L) (d : ℕ) :
    relativeAbsNorm (a ^ d) = relativeAbsNorm a ^ d := by
  simp [relativeAbsNorm, norm_pow]

theorem one_le_relativeAbsNorm {a : 𝓞 L} (ha : a ≠ 0) :
    1 ≤ relativeAbsNorm a := by
  rw [relativeAbsNorm, ← Algebra.coe_norm_int, Int.norm_cast_rat, Int.norm_eq_abs,
    ← Int.cast_one, ← Int.cast_abs, Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)

theorem relativeAbsNorm_eq_prod (a : 𝓞 L) :
    relativeAbsNorm a = ∏ φ : L →+* ℂ, ‖φ (a : L)‖ := by
  classical
  calc
    relativeAbsNorm a = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (a : L))‖ := by
      rw [relativeAbsNorm, eq_ratCast, Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]
    _ = ∏ φ : L →ₐ[ℚ] ℂ, ‖φ (a : L)‖ := by
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod]
    _ = _ := (Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) (fun φ => ‖φ (a : L)‖)
      (fun φ => ‖φ (a : L)‖) (by intro φ; rfl)).symm

theorem exists_relative_good_shift (a : 𝓞 L) :
    ∃ j : Fin (Module.finrank ℚ L + 1), ∀ φ : L →+* ℂ,
      1 ≤ ‖φ (a : L) - (2 * j.val : ℕ)‖ := by
  classical
  by_contra! h
  choose φ hφ using h
  have hinj : Function.Injective φ := by
    intro i j he
    by_contra hne
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have hi := hφ i
    have hj := hφ j
    rw [← he] at hj
    have ht := norm_sub_le ((φ i) (a : L) - ((2 * j.val : ℕ) : ℂ))
      ((φ i) (a : L) - ((2 * i.val : ℕ) : ℂ))
    have hre : (φ i) (a : L) - ((2 * j.val : ℕ) : ℂ) -
        ((φ i) (a : L) - ((2 * i.val : ℕ) : ℂ)) =
        ((2 * i.val : ℕ) : ℂ) - ((2 * j.val : ℕ) : ℂ) := by ring
    rw [hre, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at ht
    simp only [Complex.ofReal_natCast] at ht
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hz : ((2 * i.val : ℕ) : ℝ) + 2 ≤ ((2 * j.val : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * i.val + 2 ≤ 2 * j.val by omega)
      rw [abs_of_nonpos (by linarith)] at ht
      linarith
    · have hz : ((2 * j.val : ℕ) : ℝ) + 2 ≤ ((2 * i.val : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * j.val + 2 ≤ 2 * i.val by omega)
      rw [abs_of_nonneg (by linarith)] at ht
      linarith
  have hc := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_fin, NumberField.Embeddings.card] at hc
  omega

noncomputable def relativeForcingValue (a : 𝓞 L) : 𝓞 L :=
  let d := Module.finrank ℚ L
  (((8 * d + 2 : ℕ) : 𝓞 L) * ∏ j : Fin (d + 1), (a - (2 * j.val : ℕ))) ^ d

noncomputable def relativeForcingPolynomial : MvPolynomial Unit (𝓞 L) :=
  let d := Module.finrank ℚ L
  (MvPolynomial.C ((8 * d + 2 : ℕ) : 𝓞 L) *
    ∏ j : Fin (d + 1), (MvPolynomial.X () - MvPolynomial.C ((2 * j.val : ℕ) : 𝓞 L))) ^ d

theorem eval_relativeForcingPolynomial (a : 𝓞 L) :
    MvPolynomial.eval (fun _ : Unit => a) relativeForcingPolynomial =
      relativeForcingValue a := by
  simp only [relativeForcingPolynomial, relativeForcingValue, map_pow, map_mul, map_prod,
    map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem relativeForcingValue_ne_zero_iff (a : 𝓞 L) :
    relativeForcingValue a ≠ 0 ↔
      ∀ j : Fin (Module.finrank ℚ L + 1), a ≠ (2 * j.val : ℕ) := by
  classical
  have hd : Module.finrank ℚ L ≠ 0 := Module.finrank_pos.ne'
  simp only [relativeForcingValue, pow_ne_zero_iff hd, mul_ne_zero_iff, Nat.cast_ne_zero,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, sub_ne_zero]
  simp

theorem relativeAbsNorm_natCast (c : ℕ) :
    relativeAbsNorm (c : 𝓞 L) = (c : ℝ) ^ Module.finrank ℚ L := by
  simp only [relativeAbsNorm, map_natCast, Algebra.norm_natCast, norm_pow]
  rw [← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast]

theorem relativeForcingValue_norm_gt (a : 𝓞 L)
    (ha : ∀ j : Fin (Module.finrank ℚ L + 1), a ≠ (2 * j.val : ℕ)) :
    (2 * NumberField.house (a : L)) ^ Module.finrank ℚ L <
      relativeAbsNorm (relativeForcingValue a) := by
  classical
  let d := Module.finrank ℚ L
  let c : ℕ := 8 * d + 2
  let F : Fin (d + 1) → 𝓞 L := fun j => a - (2 * j.val : ℕ)
  let M : ℝ := NumberField.house (a : L)
  have hd : 0 < d := Module.finrank_pos
  have hM : 0 ≤ M := NumberField.house_nonneg _
  have hc₁ : (1 : ℝ) ≤ c := by
    exact_mod_cast (show 1 ≤ c by dsimp [c]; omega)
  have hc₂ : (c : ℝ) ≤ (c : ℝ) ^ d := by
    calc
      (c : ℝ) = (c : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (c : ℝ) ^ d := pow_le_pow_right₀ hc₁ hd
  have hF (j : Fin (d + 1)) : 1 ≤ relativeAbsNorm (F j) :=
    one_le_relativeAbsNorm (sub_ne_zero.mpr (ha j))
  have hProd (S : Finset (Fin (d + 1))) :
      relativeAbsNorm (∏ j ∈ S, F j) = ∏ j ∈ S, relativeAbsNorm (F j) := by
    induction S using Finset.induction_on with
    | empty => simp [relativeAbsNorm]
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, relativeAbsNorm_mul, ih]
  have hbig : 2 * M < (c : ℝ) ^ d * ∏ j, relativeAbsNorm (F j) := by
    by_cases hcut : M ≤ 4 * d
    · have hc_gt : 2 * M < (c : ℝ) := by
        dsimp [c]
        push_cast
        linarith
      exact hc_gt.trans_le (hc₂.trans (le_mul_of_one_le_right (by positivity)
        (Finset.one_le_prod (fun j _ => hF j))))
    · obtain ⟨j, hj⟩ := exists_relative_good_shift a
      obtain ⟨φ, _, hφ⟩ := Finset.exists_mem_eq_sup' (s := (univ : Finset (L →+* ℂ)))
        univ_nonempty (fun φ : L →+* ℂ => ‖φ (a : L)‖₊)
      have hφM : M = ‖φ (a : L)‖ := by
        simpa only [M, NumberField.house_eq_sup', coe_nnnorm] using congrArg ((↑) : NNReal → ℝ) hφ
      have hshift : ((2 * j.val : ℕ) : ℝ) ≤ 2 * d := by
        exact_mod_cast (show 2 * j.val ≤ 2 * d by omega)
      have hφlo : M / 2 ≤ ‖φ (F j : L)‖ := by
        have ht := norm_add_le (φ (a : L) - ((2 * j.val : ℕ) : ℂ)) ((2 * j.val : ℕ) : ℂ)
        rw [sub_add_cancel, ← hφM, Complex.norm_natCast] at ht
        have hh : φ (F j : L) = φ (a : L) - ((2 * j.val : ℕ) : ℂ) := by
          change φ (algebraMap (𝓞 L) L (a - (2 * j.val : ℕ))) = _
          simp only [map_sub, map_natCast]
        rw [hh]
        linarith [lt_of_not_ge hcut]
      have hnorm_lo : M / 2 ≤ relativeAbsNorm (F j) := by
        rw [relativeAbsNorm_eq_prod]
        refine hφlo.trans ?_
        rw [← Finset.prod_singleton (f := fun τ : L →+* ℂ => ‖τ (F j : L)‖) φ]
        refine Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
          (fun _ _ => norm_nonneg _) (fun τ _ _ => ?_)
        change 1 ≤ ‖τ (algebraMap (𝓞 L) L (a - (2 * j.val : ℕ)))‖
        simpa only [map_sub, map_natCast] using hj τ
      have hjProd : relativeAbsNorm (F j) ≤ ∏ i, relativeAbsNorm (F i) := by
        rw [← Finset.prod_singleton (f := fun i => relativeAbsNorm (F i)) j]
        exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
          (fun _ _ => norm_nonneg _) (fun i _ _ => hF i)
      have hpos : 0 < M := by linarith [lt_of_not_ge hcut, show (0 : ℝ) ≤ d by positivity]
      have hc_gt : (4 : ℝ) < c := by
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        dsimp [c]
        push_cast
        linarith
      calc
        2 * M = 4 * (M / 2) := by ring
        _ < (c : ℝ) * (M / 2) := mul_lt_mul_of_pos_right hc_gt (by positivity)
        _ ≤ (c : ℝ) ^ d * ∏ j, relativeAbsNorm (F j) :=
          mul_le_mul hc₂ (hnorm_lo.trans hjProd) (by positivity) (by positivity)
  change (2 * M) ^ d < relativeAbsNorm (((c : 𝓞 L) * ∏ j, F j) ^ d)
  rw [relativeAbsNorm_pow, relativeAbsNorm_mul, relativeAbsNorm_natCast, hProd univ]
  exact pow_lt_pow_left₀ hbig (by positivity) hd.ne'

theorem norm_conjugate_difference_le {K : Type*} [Field K] [Algebra K L]
    (σ : L ≃ₐ[K] L) (a : 𝓞 L) :
    relativeAbsNorm (RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom a - a) ≤
      (2 * NumberField.house (a : L)) ^ Module.finrank ℚ L := by
  classical
  rw [relativeAbsNorm_eq_prod]
  have h (φ : L →+* ℂ) :
      ‖φ ((RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom a - a : 𝓞 L) : L)‖
        ≤ 2 * NumberField.house (a : L) := by
    simp only [map_sub, RingOfIntegers.mapRingHom_apply]
    have hφσ := NumberField.norm_embedding_le_house (a : L)
      (φ.comp σ.toRingEquiv.toRingHom)
    have hφ := NumberField.norm_embedding_le_house (a : L) φ
    have hsum := add_le_add hφσ hφ
    simp only [RingHom.comp_apply] at hsum
    rw [two_mul]
    exact (norm_sub_le _ _).trans hsum
  calc
    _ ≤ (∏ _φ : L →+* ℂ, 2 * NumberField.house (a : L)) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun φ _ => h φ)
    _ = _ := by simp [NumberField.Embeddings.card]

theorem ringOfIntegers_mem_range_of_forcing_dvd {K : Type*} [Field K] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (a : 𝓞 L)
    (h : ∀ σ : L ≃ₐ[K] L, relativeForcingValue a ∣
      RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom a - a) :
    a ∈ Set.range (RingOfIntegers.mapRingHom (algebraMap K L)) := by
  classical
  by_cases ha : ∃ j : Fin (Module.finrank ℚ L + 1), a = (2 * j.val : ℕ)
  · obtain ⟨j, rfl⟩ := ha
    exact ⟨(2 * j.val : ℕ), map_natCast _ _⟩
  · push Not at ha
    rw [ringOfIntegers_mem_range_iff, IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    by_contra hn
    let b := RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom a - a
    have hb : b ≠ 0 := by
      intro he
      exact hn (congrArg ((↑) : 𝓞 L → L) (sub_eq_zero.mp he))
    obtain ⟨r, hr⟩ := h σ
    change b = relativeForcingValue a * r at hr
    have hr₀ : r ≠ 0 := fun he => hb (by simp [hr, he])
    have hlo : relativeAbsNorm (relativeForcingValue a) ≤ relativeAbsNorm b := by
      rw [hr, relativeAbsNorm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_relativeAbsNorm hr₀)
    exact (not_lt_of_ge (norm_conjugate_difference_le σ a)) (lt_of_lt_of_le
      (relativeForcingValue_norm_gt a ha) hlo)

theorem ringOfIntegers_mem_range_of_forcing_congruence {K : Type*} [Field K]
    [NumberField K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (a n d : 𝓞 L) (hd : d ≠ 0)
    (hk : ∃ k : K, (n : L) / (d : L) = algebraMap K L k)
    (I : Ideal (𝓞 K))
    (hI : I.map (RingOfIntegers.mapRingHom (algebraMap K L)) ≤
      Ideal.span {relativeForcingValue a})
    (hcong : a * d - n ∈ I.map (RingOfIntegers.mapRingHom (algebraMap K L)))
    (hunit : ∃ v : 𝓞 L, 1 - d * v ∈ I.map (RingOfIntegers.mapRingHom (algebraMap K L))) :
    a ∈ Set.range (RingOfIntegers.mapRingHom (algebraMap K L)) := by
  classical
  let g := RingOfIntegers.mapRingHom (algebraMap K L)
  let J := I.map g
  refine ringOfIntegers_mem_range_of_forcing_dvd a fun σ => ?_
  let S := RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom
  have hSg : S.comp g = g := by
    ext x
    exact σ.commutes (x : K)
  have hmap {x : 𝓞 L} (hx : x ∈ J) : S x ∈ J := by
    have he := Ideal.mem_map_of_mem S hx
    rwa [show Ideal.map S J = J by simp only [J, Ideal.map_map, hSg]] at he
  obtain ⟨k, hk⟩ := hk
  have hdL : (d : L) ≠ 0 := fun he => hd (RingOfIntegers.ext (by simpa using he))
  have hn : (n : L) = algebraMap K L k * (d : L) := (div_eq_iff hdL).mp hk
  have hSn : σ (n : L) = algebraMap K L k * σ (d : L) := by
    rw [hn, map_mul, σ.commutes]
  have hcross : S n * d = n * S d := by
    apply RingOfIntegers.ext
    change σ (n : L) * (d : L) = (n : L) * σ (d : L)
    rw [hSn, hn]
    ring
  have hdiff : (S a - a) * (S d * d) ∈ J := by
    have hσ := hmap hcong
    have he := J.sub_mem (J.mul_mem_left d hσ) (J.mul_mem_left (S d) hcong)
    have heq : (S a - a) * (S d * d) = d * S (a * d - n) - S d * (a * d - n) := by
      simp only [map_sub, map_mul]
      linear_combination hcross
    rwa [heq]
  obtain ⟨v, hv⟩ := hunit
  have hSv : 1 - S d * S v ∈ J := by
    simpa only [map_sub, map_one, map_mul] using hmap hv
  have cancel {u w x : 𝓞 L} (hu : 1 - u * w ∈ J) (hx : x * u ∈ J) : x ∈ J := by
    have he := J.add_mem (J.mul_mem_left x hu) (J.mul_mem_left w hx)
    convert he using 1; ring
  have he := cancel hv (show ((S a - a) * S d) * d ∈ J by
    simpa only [mul_assoc] using hdiff)
  exact Ideal.mem_span_singleton.mp (hI (cancel hSv he))

theorem ringOfIntegers_mem_range_of_forcing_two_generators {K : Type*} [Field K]
    [NumberField K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (a n d : 𝓞 L) (hd : d ≠ 0)
    (hk : ∃ k : K, (n : L) / (d : L) = algebraMap K L k)
    (u v : 𝓞 K)
    (hu : relativeForcingValue a ∣ RingOfIntegers.mapRingHom (algebraMap K L) u)
    (hv : relativeForcingValue a ∣ RingOfIntegers.mapRingHom (algebraMap K L) v)
    (hcong : ∃ x y : 𝓞 L, x * RingOfIntegers.mapRingHom (algebraMap K L) u +
      y * RingOfIntegers.mapRingHom (algebraMap K L) v = a * d - n)
    (hunit : ∃ z x y : 𝓞 L, x * RingOfIntegers.mapRingHom (algebraMap K L) u +
      y * RingOfIntegers.mapRingHom (algebraMap K L) v = 1 - d * z) :
    a ∈ Set.range (RingOfIntegers.mapRingHom (algebraMap K L)) := by
  let g := RingOfIntegers.mapRingHom (algebraMap K L)
  have hmap : (Ideal.span {u, v}).map g = Ideal.span {g u, g v} := by
    rw [Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton]
  refine ringOfIntegers_mem_range_of_forcing_congruence a n d hd hk
    (Ideal.span {u, v}) ?_ ?_ ?_
  · change (Ideal.span {u, v}).map g ≤ _
    rw [hmap]
    apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact Ideal.mem_span_singleton.mpr hu
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact Ideal.mem_span_singleton.mpr hv
  · change a * d - n ∈ (Ideal.span {u, v}).map g
    rw [hmap]
    exact Ideal.mem_span_pair.mpr hcong
  · obtain ⟨z, x, y, hz⟩ := hunit
    refine ⟨z, ?_⟩
    change 1 - d * z ∈ (Ideal.span {u, v}).map g
    rw [hmap]
    exact Ideal.mem_span_pair.mpr ⟨x, y, hz⟩

end ManinKP
end

-- Manin72Arithmetic

section
namespace ManinKP

open NumberField MvPolynomial
open scoped NumberField

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem ringOfIntegers_mem_range_of_fraction_identities (a x y z w : 𝓞 L) (s r : K)
    (hs : algebraMap K L s = (relativeForcingValue a : L) *
      (algebraMap K L s * x + y))
    (hr : (a : L) - algebraMap K L r =
      algebraMap K L s * (((a : L) - algebraMap K L r) * z + w)) :
    a ∈ Set.range (RingOfIntegers.mapRingHom (algebraMap K L)) := by
  refine ringOfIntegers_mem_range_of_forcing_dvd a fun σ => ?_
  let S := RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom
  let f := relativeForcingValue a
  let p := x + y * z
  let q := x + y * S z
  let c := 1 - f * p
  let e := 1 - f * q
  let δ := S a - a
  have hS (a : 𝓞 L) : (S a : L) = σ (a : L) := rfl
  have hs' : (1 - (f : L) * x) * algebraMap K L s = f * y := by
    dsimp only [f]
    linear_combination hs
  have hmake (t u v : L) (h : t = algebraMap K L s * (t * u + v)) :
      (1 - (f : L) * ((x : L) + y * u)) * t = f * y * v := by
    linear_combination (1 - (f : L) * x) * h + (t * u + v) * hs'
  have hc : (c : L) * ((a : L) - algebraMap K L r) = f * y * w :=
    hmake _ _ _ hr
  have hσ := congrArg σ hr
  simp only [map_sub, map_mul, map_add, AlgEquiv.commutes] at hσ
  have he : (e : L) * ((S a : L) - algebraMap K L r) = f * y * S w := by
    dsimp only [e, q]
    push_cast
    simpa only [hS] using hmake _ _ _ hσ
  have hce : c * e * δ = f * (y * (c * S w - e * w)) := by
    apply RingOfIntegers.ext
    push_cast
    change (c : L) * (e : L) * ((S a : L) - a) =
      (f : L) * ((y : L) * ((c : L) * S w - (e : L) * w))
    linear_combination (c : L) * he - (e : L) * hc
  refine ⟨y * (c * S w - e * w) + (p + q - f * p * q) * δ, ?_⟩
  change δ = f * (y * (c * S w - e * w) + (p + q - f * p * q) * δ)
  linear_combination (norm := (dsimp only [c, e]; ring)) hce

end

section

variable {L : Type*} [Field L] [NumberField L]

def FractionSystem (S : Set L) : Prop :=
  ∃ (m n : Type) (_ : Finite m) (_ : Finite n)
    (p : m → MvPolynomial (Fin 2 ⊕ n) (𝓞 L)),
    ∀ b d : 𝓞 L, (d ≠ 0 ∧ (b : L) / (d : L) ∈ S) ↔
      ∃ w : n → 𝓞 L, ∀ j, eval (Sum.elim ![b,d] w) (p j) = 0

end

section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

noncomputable def fractionEquations (a : 𝓞 L) (b d c e x y z w : 𝓞 L) : Prop :=
  b = relativeForcingValue a * (b*x + d*y) ∧
    (a*e-c)*d = b*((a*e-c)*z + e*w)

def FractionApproximation (S : Set L) : Prop :=
  ∀ j : ℤ, relativeForcingValue (j : 𝓞 L) ≠ 0 →
    ∃ b d c e x y z w : 𝓞 L,
      (d ≠ 0 ∧ (b : L) / (d : L) ∈ S) ∧
      (e ≠ 0 ∧ (c : L) / (e : L) ∈ S) ∧
      fractionEquations (j : 𝓞 L) b d c e x y z w

theorem systemDiophantine_ringOfIntegers_of_fractionApproximation
    (S : Set L) (hS : FractionSystem S)
    (hsub : S ⊆ Set.range (algebraMap K L)) (happrox : FractionApproximation S) :
    SystemDiophantine.{0,0} (Set.range (RingOfIntegers.mapRingHom (algebraMap K L))) := by
  classical
  obtain ⟨m, n, hm, hn, P, hP⟩ := hS
  let : Finite m := hm
  let : Finite n := hn
  let W := Fin 8 ⊕ (Bool × n)
  let U := Unit ⊕ W
  let A : MvPolynomial U (𝓞 L) := X (.inl ())
  let V (i : Fin 8) : MvPolynomial U (𝓞 L) := X (.inr (.inl i))
  let F : MvPolynomial U (𝓞 L) := rename (fun _ : Unit => Sum.inl ()) (relativeForcingPolynomial (L := L))
  let f (i : Bool) : Fin 2 ⊕ n → U :=
    Sum.elim
      (fun j => Sum.inr (Sum.inl (if i then ![2,3] j else ![0,1] j)))
      (fun k => Sum.inr (Sum.inr (i,k)))
  let Q : Fin 2 ⊕ (Bool × m) → MvPolynomial U (𝓞 L) :=
    Sum.elim
      ![V 0 - F * (V 0 * V 4 + V 1 * V 5),
        (A * V 3 - V 2) * V 1 - V 0 * ((A * V 3 - V 2) * V 6 + V 3 * V 7)]
      (fun j => rename (f j.1) (P j.2))
  let T : Set (𝓞 L) := {a | ∃ h : W → 𝓞 L,
    ∀ i, eval (Sum.elim (fun _ => a) h) (F * Q i) = 0}
  have hT : SystemDiophantine.{0,0} T :=
    ⟨_, W, inferInstance, inferInstance, fun i => F * Q i, fun _ => Iff.rfl⟩
  have hF (a : 𝓞 L) (h : W → 𝓞 L) :
      eval (Sum.elim (fun _ => a) h) F = relativeForcingValue a := by
    rw [show F = rename (fun _ : Unit => Sum.inl ()) relativeForcingPolynomial by rfl]
    rw [eval_rename]
    exact eval_relativeForcingPolynomial a
  have hbridge (a : 𝓞 L) (ha : relativeForcingValue a ≠ 0) :
      a ∈ T ↔ ∃ b d c e x y z w : 𝓞 L, (d ≠ 0 ∧ (b : L)/(d : L) ∈ S) ∧
        (e ≠ 0 ∧ (c : L)/(e : L) ∈ S) ∧ fractionEquations a b d c e x y z w := by
    let v (h : W → 𝓞 L) (i : Fin 8) := h (.inl i)
    have heval (h : W → 𝓞 L) (i : Bool) (j : m) :
        eval (Sum.elim (fun _ => a) h) (Q (.inr (i,j))) =
          eval (Sum.elim (if i then ![v h 2, v h 3] else ![v h 0, v h 1])
            (fun k => h (.inr (i,k)))) (P j) := by
      change eval (Sum.elim (fun _ => a) h) (rename (f i) (P j)) = _
      rw [eval_rename]
      apply congrArg (fun g => eval g (P j))
      funext t
      rcases t with t | k
      · cases i <;> refine Fin.cases ?_ (fun j => ?_) t
        all_goals first | rfl | exact Fin.cases rfl (fun j => Fin.elim0 j) j
      · rfl
    have hc0 (h : W → 𝓞 L) :
        eval (Sum.elim (fun _ => a) h) (Q (.inl 0)) = 0 ↔
          v h 0 = relativeForcingValue a * (v h 0 * v h 4 + v h 1 * v h 5) := by
      change eval (Sum.elim (fun _ => a) h) (V 0 - F * (V 0 * V 4 + V 1 * V 5)) = 0 ↔ _
      simp [V, v, hF, sub_eq_zero]
    have hc1 (h : W → 𝓞 L) :
        eval (Sum.elim (fun _ => a) h) (Q (.inl 1)) = 0 ↔
          (a * v h 3 - v h 2) * v h 1 = v h 0 * ((a * v h 3 - v h 2) * v h 6 +
            v h 3 * v h 7) := by
      change eval (Sum.elim (fun _ => a) h)
        ((A * V 3 - V 2) * V 1 - V 0 * ((A * V 3 - V 2) * V 6 + V 3 * V 7)) = 0 ↔ _
      simp [A, V, v, sub_eq_zero]
    have hT' : a ∈ T ↔ ∃ h : W → 𝓞 L, ∀ i, eval (Sum.elim (fun _ => a) h) (Q i) = 0 := by
      change (∃ h : W → 𝓞 L, ∀ i, eval (Sum.elim (fun _ => a) h) (F * Q i) = 0) ↔ _
      simp [hF, ha]
    rw [hT']
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨v h 0, v h 1, v h 2, v h 3, v h 4, v h 5, v h 6, v h 7, ?_, ?_,
        (hc0 h).mp (hh (.inl 0)), (hc1 h).mp (hh (.inl 1))⟩
      · exact (hP _ _).mpr ⟨fun k => h (.inr (false,k)), fun j => by
          simpa only [heval, Bool.false_eq_true, if_false] using hh (.inr (false,j))⟩
      · exact (hP _ _).mpr ⟨fun k => h (.inr (true,k)), fun j => by
          simpa only [heval, if_true] using hh (.inr (true,j))⟩
    · rintro ⟨b,d,c,e,x,y,z,w,hbd,hce,hx,hy⟩
      obtain ⟨u,hu⟩ := (hP b d).mp hbd
      obtain ⟨t,ht⟩ := (hP c e).mp hce
      let h : W → 𝓞 L := Sum.elim ![b,d,c,e,x,y,z,w] (fun p => if p.1 then t p.2 else u p.2)
      refine ⟨h, ?_⟩
      rintro (i | ⟨i,j⟩)
      · refine Fin.cases ((hc0 h).mpr hx) (fun i => ?_) i
        exact Fin.cases ((hc1 h).mpr hy) (fun k => Fin.elim0 k) i
      · cases i
        · simpa [heval, h, v] using hu j
        · simpa [heval, h, v] using ht j
  apply systemDiophantine_ringOfIntegers_of_integer_subset (algebraMap K L) hT
  · rintro a ⟨j,rfl⟩
    by_cases h : relativeForcingValue (j : 𝓞 L) = 0
    · exact ⟨0, fun i => by simp only [map_mul, hF, h, zero_mul]⟩
    · exact (hbridge _ h).mpr (happrox j h)
  · intro a ha
    by_cases h : relativeForcingValue a = 0
    · have hh := mt (relativeForcingValue_ne_zero_iff a).mpr (not_not_intro h)
      push Not at hh
      obtain ⟨j, rfl⟩ := hh
      exact ⟨(2 * j.val : ℕ), map_natCast _ _⟩
    · obtain ⟨b,d,c,e,x,y,z,w,⟨hd,hs⟩,⟨he,hr⟩,hx,hy⟩ := (hbridge a h).mp ha
      obtain ⟨s,hs⟩ := hsub hs
      obtain ⟨r,hr⟩ := hsub hr
      have hdL : (d : L) ≠ 0 := by exact_mod_cast hd
      have heL : (e : L) ≠ 0 := by exact_mod_cast he
      have hxL := congrArg (fun t : 𝓞 L => (t : L)) hx
      have hyL := congrArg (fun t : 𝓞 L => (t : L)) hy
      push_cast at hxL hyL
      refine ringOfIntegers_mem_range_of_fraction_identities a x y z w s r ?_ ?_
      · rw [hs]
        field_simp
        linear_combination hxL
      · rw [hs, hr]
        field_simp
        linear_combination hyL

end

section

variable {L : Type} [Field L] [NumberField L]

def CoprimeFractionApproximation (S : Set L) : Prop :=
  ∀ j m : ℤ, m ≠ 0 →
    ∃ b d : 𝓞 L, b ≠ 0 ∧ d ≠ 0 ∧ (b : L) / (d : L) ∈ S ∧
      IsCoprime (m : 𝓞 L) d ∧ (m : 𝓞 L) ∣ b - (j : 𝓞 L) * d

theorem fractionApproximation_of_coprimeFractionApproximation
    {S : Set L} (hS : CoprimeFractionApproximation S) :
    FractionApproximation S := by
  intro j hf
  let f := relativeForcingValue (j : 𝓞 L)
  obtain ⟨m, hm, hfm⟩ := exists_ne_zero_int_dvd_of_isIntegral
    (Algebra.IsIntegral.isIntegral f) hf
  obtain ⟨b,d,hb,hd,hs,hmd,hmb⟩ := hS 0 m hm
  have hfb : f ∣ b := hfm.trans (by simpa using hmb)
  obtain ⟨t, ht⟩ := hfb
  obtain ⟨x,y,hxy⟩ := hmd.of_isCoprime_of_dvd_left hfm
  obtain ⟨n,hn,hbn⟩ := exists_ne_zero_int_dvd_of_isIntegral
    (Algebra.IsIntegral.isIntegral b) hb
  obtain ⟨c,e,_,he,hr,hne,hnc⟩ := hS j n hn
  obtain ⟨u,v,huv⟩ := hne.of_isCoprime_of_dvd_left hbn
  have hbc : b ∣ (j : 𝓞 L) * e - c := hbn.trans (by
    simpa only [neg_sub] using dvd_neg.mpr hnc)
  obtain ⟨r, hr'⟩ := hbc
  refine ⟨b,d,c,e,x,y*t,u*d,v*r*d,⟨hd,hs⟩,⟨he,hr⟩,?_,?_⟩
  · change b = f * (b*x+d*(y*t))
    rw [ht]
    linear_combination -(f*t)*hxy
  · rw [hr']
    linear_combination -(b*r*d)*huv

end

def QuadraticCoprimeFractionSystems : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L), Module.finrank K L = 2 →
    ∃ S : Set L, FractionSystem S ∧
      S ⊆ Set.range (algebraMap K L) ∧ CoprimeFractionApproximation S

theorem quadraticIntegerRingSystems_of_coprimeFractionSystems
    (hq : QuadraticCoprimeFractionSystems) : QuadraticIntegerRingSystems := by
  intro L _ _ _ K hK
  let : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨S, hS, hsub, happ⟩ := hq L K hK
  exact systemDiophantine_ringOfIntegers_of_fractionApproximation S hS hsub
    (fractionApproximation_of_coprimeFractionApproximation happ)


end ManinKP
end

-- ManinKPInvolutionRank

section
namespace ManinKP

section QuadraticRank

variable {M : Type*} [AddCommGroup M]

def involutionFixed (s : M →ₗ[ℤ] M) : Submodule ℤ M :=
  LinearMap.ker (s - LinearMap.id)

def involutionAnti (s : M →ₗ[ℤ] M) : Submodule ℤ M :=
  LinearMap.ker (s + LinearMap.id)

theorem range_sub_id_le_involutionAnti (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    LinearMap.range (s - LinearMap.id) ≤ involutionAnti s := by
  rintro _ ⟨x, rfl⟩
  change s (s x - x) + (s x - x) = 0
  rw [map_sub, hs x]
  abel

theorem neg_double_mem_involutionRange (s : M →ₗ[ℤ] M)
    (x : involutionAnti s) :
    (-2 : ℤ) • (x : M) ∈ LinearMap.range (s - LinearMap.id) := by
  refine ⟨x, ?_⟩
  have hx : s (x : M) + (x : M) = 0 := x.property
  have he : s (x : M) = -(x : M) := eq_neg_of_add_eq_zero_left hx
  change s (x : M) - (x : M) = (-2 : ℤ) • (x : M)
  rw [he]
  abel

theorem finrank_range_sub_id_eq_involutionAnti [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    Module.finrank ℤ (LinearMap.range (s - LinearMap.id)) =
      Module.finrank ℤ (involutionAnti s) := by
  let A := involutionAnti s
  let R := LinearMap.range (s - LinearMap.id)
  have hle : R ≤ A := range_sub_id_le_involutionAnti s hs
  let T : Submodule ℤ A := R.comap A.subtype
  have ht : Module.IsTorsion ℤ (A ⧸ T) := by
    intro y
    refine ⟨⟨-2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective T y
    change (-2 : ℤ) • T.mkQ x = 0
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero T).2
    change (-2 : ℤ) • (x : M) ∈ R
    exact neg_double_mem_involutionRange s x
  have he := T.finrank_quotient_add_finrank
  rw [ht.finrank_eq_zero, zero_add] at he
  exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.symm.trans he

theorem finrank_involution_fixed_add_anti [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    Module.finrank ℤ (involutionFixed s) + Module.finrank ℤ (involutionAnti s) =
      Module.finrank ℤ M := by
  let f : M →ₗ[ℤ] M := s - LinearMap.id
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq] at h
  rw [← finrank_range_sub_id_eq_involutionAnti s hs]
  change Module.finrank ℤ (LinearMap.ker f) + Module.finrank ℤ (LinearMap.range f) = _
  exact (add_comm _ _).trans h

theorem finrank_involution_fixed_eq_iff_anti_torsion [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    Module.finrank ℤ (involutionFixed s) = Module.finrank ℤ M ↔
      Module.IsTorsion ℤ (involutionAnti s) := by
  have h := finrank_involution_fixed_add_anti s hs
  rw [← Module.finrank_eq_zero_iff_isTorsion]
  omega

theorem finrank_eq_add_of_involution_ranges
    {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s)
    (f : P →ₗ[ℤ] M) (g : Q →ₗ[ℤ] M)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hF : LinearMap.range f = involutionFixed s)
    (hA : LinearMap.range g = involutionAnti s) :
    Module.finrank ℤ P + Module.finrank ℤ Q = Module.finrank ℤ M := by
  have h := finrank_involution_fixed_add_anti s hs
  rw [← hF, ← hA, ← (LinearEquiv.ofInjective f hf).finrank_eq,
    ← (LinearEquiv.ofInjective g hg).finrank_eq] at h
  exact h

end QuadraticRank

end ManinKP
end

-- ManinKPEllipticFixed

section
namespace ManinKP

open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

section QuadraticPoints

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
variable (W : WeierstrassCurve.Affine K)

noncomputable def ellipticGaloisAction (s : L ≃ₐ[K] L) :
    (W⁄L).Point →ₗ[ℤ] (W⁄L).Point :=
  (Point.map (W' := W) s.toAlgHom).toIntLinearMap

noncomputable def ellipticBasePoints :
    (W⁄K).Point →ₗ[ℤ] (W⁄L).Point :=
  (Point.baseChange (W' := W) K L).toIntLinearMap

theorem ellipticBasePoints_injective : Function.Injective (ellipticBasePoints W (L := L)) :=
  Point.map_injective (W' := W) (Algebra.ofId K L)

omit [DecidableEq K] in
theorem ellipticGaloisAction_involutive (s : L ≃ₐ[K] L) (hs : Function.Involutive s) :
    Function.Involutive (ellipticGaloisAction W s) := by
  intro P
  change Point.map s.toAlgHom (Point.map s.toAlgHom P) = P
  rw [Point.map_map]
  have h : s.toAlgHom.comp s.toAlgHom = AlgHom.id K L := by
    ext x
    exact hs x
  rw [h]
  cases P <;> rfl

omit [DecidableEq K] [DecidableEq L] in

theorem mem_range_of_quadraticAut_fixed [FiniteDimensional K L] [IsGalois K L]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1)
    (x : L) (hx : s x = x) : x ∈ Set.range (algebraMap K L) := by
  have hc := (IsGalois.card_aut_eq_finrank K L).trans hd
  have hu := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).mp hc
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro t
  by_cases ht : t = 1
  · simp [ht]
  · rwa [ExistsUnique.unique hu ht hs]

theorem ellipticBasePoints_range_eq_fixed [FiniteDimensional K L] [IsGalois K L]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) :
    LinearMap.range (ellipticBasePoints W (L := L)) =
      involutionFixed (ellipticGaloisAction W s) := by
  have hcoord := mem_range_of_quadraticAut_fixed hd s hs
  ext P
  change (∃ Q, ellipticBasePoints W (L := L) Q = P) ↔ ellipticGaloisAction W s P - P = 0
  rw [sub_eq_zero]
  constructor
  · rintro ⟨Q, rfl⟩
    exact Point.map_baseChange s.toAlgHom Q
  · intro hP
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y hxy =>
      change Point.map s.toAlgHom (Point.some x y hxy) = Point.some x y hxy at hP
      have hxy' : s.toAlgHom x = x ∧ s.toAlgHom y = y := by
        simpa only [Point.map_some, Point.some.injEq] using hP
      obtain ⟨a, rfl⟩ := hcoord x hxy'.1
      obtain ⟨b, rfl⟩ := hcoord y hxy'.2
      have hab := (W.baseChange_nonsingular (Algebra.ofId K L).injective a b).mp hxy
      exact ⟨Point.some a b hab, rfl⟩

theorem elliptic_finrank_quadratic [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite ℤ (W⁄L).Point]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) :
    Module.finrank ℤ (W⁄K).Point +
        Module.finrank ℤ (involutionAnti (ellipticGaloisAction W s)) =
      Module.finrank ℤ (W⁄L).Point := by
  have hc := (IsGalois.card_aut_eq_finrank K L).trans hd
  have hs2 : s ^ 2 = 1 := hc ▸ (pow_card_eq_one' (x := s))
  have hi : Function.Involutive s := by
    intro x
    simpa only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] using
      congrArg (fun e : L ≃ₐ[K] L => e x) hs2
  have h := finrank_involution_fixed_add_anti _ (ellipticGaloisAction_involutive W s hi)
  rw [← ellipticBasePoints_range_eq_fixed W hd s hs,
    ← (LinearEquiv.ofInjective _ (ellipticBasePoints_injective W (L := L))).finrank_eq] at h
  exact h

theorem elliptic_finrank_quadratic_eq_iff [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite ℤ (W⁄L).Point]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) :
    Module.finrank ℤ (W⁄K).Point = Module.finrank ℤ (W⁄L).Point ↔
      Module.IsTorsion ℤ (involutionAnti (ellipticGaloisAction W s)) := by
  have h := elliptic_finrank_quadratic W hd s hs
  rw [← Module.finrank_eq_zero_iff_isTorsion]
  omega

end QuadraticPoints

end ManinKP
end

-- GlueStollVariableChange

section
namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field

lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field

lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

namespace Point

variable [W.IsElliptic]

def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]

def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl

def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]

def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }

lemma equivVariableChange_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

end Point

end WeierstrassCurve.Affine

end

-- GlueKPStatement

section
namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine
open scoped NumberField

def RankStableCurve (K L : Type) [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] : Prop :=
  ∃ W : WeierstrassCurve K, W.IsElliptic ∧
    Module.finrank ℤ (W.baseChange L).toAffine.Point = Module.finrank ℤ W.toAffine.Point ∧
    0 < Module.finrank ℤ W.toAffine.Point

structure RankStableData (K L : Type) [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] where
  W : WeierstrassCurve K
  elliptic : W.IsElliptic
  a₁ : W.a₁ = 0
  a₂ : W.a₂ = 0
  a₃ : W.a₃ = 0
  a₄_int : IsIntegral ℤ W.a₄
  a₆_int : IsIntegral ℤ W.a₆
  N : ℕ
  N_pos : 0 < N
  nsmul_mem : ∀ R : (W.baseChange L).toAffine.Point,
    ∃ P : W.toAffine.Point, N • R = ellipticBasePoints W.toAffine (L := L) P
  P : W.toAffine.Point
  P_nontorsion : ∀ n : ℕ, 0 < n → n • P ≠ 0

section Transport

variable {F : Type*} [Field F] [DecidableEq F]

theorem finrank_point_variableChange (V : WeierstrassCurve F) [V.IsElliptic]
    (C : VariableChange F) :
    Module.finrank ℤ (C • V).toAffine.Point = Module.finrank ℤ V.toAffine.Point :=
  (Point.equivVariableChange V C).toIntLinearEquiv.finrank_eq

theorem finrank_point_eq_of_eq {V V' : WeierstrassCurve F} (h : V = V') :
    Module.finrank ℤ V.toAffine.Point = Module.finrank ℤ V'.toAffine.Point := by
  subst h; rfl

end Transport

def scaleChange {F : Type*} [Field F] (d : F) (hd : d ≠ 0) : VariableChange F :=
  ⟨(Units.mk0 d hd)⁻¹, 0, 0, 0⟩

theorem scaleChange_smul {F : Type*} [Field F] (d : F) (hd : d ≠ 0) (V : WeierstrassCurve F) :
    (scaleChange d hd • V).a₁ = d * V.a₁ ∧ (scaleChange d hd • V).a₂ = d ^ 2 * V.a₂ ∧
      (scaleChange d hd • V).a₃ = d ^ 3 * V.a₃ ∧ (scaleChange d hd • V).a₄ = d ^ 4 * V.a₄ ∧
      (scaleChange d hd • V).a₆ = d ^ 6 * V.a₆ := by
  simp [scaleChange, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

theorem exists_int_mul_isIntegral {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ m : ℤ, m ≠ 0 ∧ IsIntegral ℤ ((m : K) * x) := by
  obtain ⟨y, hy, hi⟩ := exists_integral_multiples ℤ ℚ ({x} : Finset K)
  exact ⟨y, hy, by simpa [zsmul_eq_mul] using hi x (Finset.mem_singleton_self x)⟩

theorem isIntegral_intCast' {K : Type*} [Field K] (c : ℤ) : IsIntegral ℤ (c : K) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := c))

theorem exists_short_integral_model {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    ∃ C : VariableChange K, (C • W).a₁ = 0 ∧ (C • W).a₂ = 0 ∧ (C • W).a₃ = 0 ∧
      IsIntegral ℤ (C • W).a₄ ∧ IsIntegral ℤ (C • W).a₆ := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  obtain ⟨W₁, hs, hW₁⟩ : ∃ W₁ : WeierstrassCurve K, W₁.IsShortNF ∧ W₁ = W.toShortNF • W :=
    ⟨_, W.toShortNF_spec, rfl⟩
  obtain ⟨m₁, hm₁, hi₁⟩ := exists_int_mul_isIntegral W₁.a₄
  obtain ⟨m₂, hm₂, hi₂⟩ := exists_int_mul_isIntegral W₁.a₆
  let d : K := (m₁ : K) * m₂
  have hd : d ≠ 0 := mul_ne_zero (by exact_mod_cast hm₁) (by exact_mod_cast hm₂)
  obtain ⟨e1, e2, e3, e4, e6⟩ := scaleChange_smul d hd W₁
  refine ⟨scaleChange d hd * W.toShortNF, ?_⟩
  rw [mul_smul, ← hW₁, e1, e2, e3, e4, e6, hs.a₁, hs.a₂, hs.a₃]
  refine ⟨mul_zero _, mul_zero _, mul_zero _, ?_, ?_⟩
  · have : d ^ 4 * W₁.a₄ = ((m₁ ^ 3 * m₂ ^ 4 : ℤ) : K) * ((m₁ : K) * W₁.a₄) := by
      simp only [d]; push_cast; ring
    rw [this]
    exact (isIntegral_intCast' _).mul hi₁
  · have : d ^ 6 * W₁.a₆ = ((m₁ ^ 6 * m₂ ^ 5 : ℤ) : K) * ((m₂ : K) * W₁.a₆) := by
      simp only [d]; push_cast; ring
    rw [this]
    exact (isIntegral_intCast' _).mul hi₂

theorem exists_rankStableData_of_curve (hMW : MordellWeilNumberField)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (hcurve : RankStableCurve K L) :
    Nonempty (RankStableData K L) := by
  obtain ⟨W, hW, hrank, hpos⟩ := hcurve
  obtain ⟨C, h1, h2, h3, h4, h6⟩ := exists_short_integral_model W
  let W' := C • W
  have hW' : W'.IsElliptic := inferInstance
  have : (W.baseChange L).IsElliptic := inferInstanceAs (W.map (algebraMap K L)).IsElliptic
  have : (W'.baseChange L).IsElliptic := inferInstanceAs (W'.map (algebraMap K L)).IsElliptic
  have hL : W'.baseChange L = C.map (algebraMap K L) • W.baseChange L :=
    (map_variableChange W C (algebraMap K L)).symm
  have rK : Module.finrank ℤ W'.toAffine.Point = Module.finrank ℤ W.toAffine.Point :=
    finrank_point_variableChange W C
  have rL : Module.finrank ℤ (W'.baseChange L).toAffine.Point =
      Module.finrank ℤ (W.baseChange L).toAffine.Point :=
    (finrank_point_eq_of_eq hL).trans (finrank_point_variableChange _ _)
  have : Module.Finite ℤ W'.toAffine.Point := hMW K W'
  have : Module.Finite ℤ (W'.baseChange L).toAffine.Point := hMW L (W'.baseChange L)

  let B := ellipticBasePoints W'.toAffine (L := L)
  have hB : Module.finrank ℤ (LinearMap.range B) =
      Module.finrank ℤ (W'.baseChange L).toAffine.Point := by
    rw [← (LinearEquiv.ofInjective _ (ellipticBasePoints_injective W'.toAffine (L := L))).finrank_eq]
    change Module.finrank ℤ W'.toAffine.Point = _
    rw [rK, rL, hrank]
  obtain ⟨N, hN, hmul⟩ := exists_pos_nsmul_mem_of_equal_rank (LinearMap.range B) hB

  have hnt : ¬ Module.IsTorsion ℤ W'.toAffine.Point := by
    rw [← Module.finrank_eq_zero_iff_isTorsion, rK]
    omega
  simp only [Module.IsTorsion, not_forall] at hnt
  obtain ⟨P, hP⟩ := hnt
  refine ⟨⟨W', hW', h1, h2, h3, h4, h6, N, hN, fun R => ?_, P, fun n hn h => hP ?_⟩⟩
  · obtain ⟨P', hP'⟩ := LinearMap.mem_range.mp (hmul R)
    exact ⟨P', hP'.symm⟩
  · refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
    change (n : ℤ) • P = 0
    rw [natCast_zsmul]; exact h

theorem exists_rankStableData (hMW : MordellWeilNumberField) (hKP : KoymansPaganoRankStability)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (hd : Module.finrank K L = 2) :
    Nonempty (RankStableData K L) :=
  exists_rankStableData_of_curve hMW K L (hKP K L hd)

end ManinKP
end

-- GlueStollBasic

section
section Group

variable {G H : Type*} [Group G] [Group H]

def MonoidHom.ofMapMulMulEqOne {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    G →* H :=
  .ofMapMulInv f fun x y ↦ by
    have (x : G) : f x⁻¹ = (f x)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv', ← mul_one (_ * _)]
      nth_rewrite 1 [← hf₁]
      exact hf _ _ _ <| by group
    rw [eq_mul_inv_iff_mul_eq, eq_comm, ← inv_mul_eq_one, ← mul_assoc, ← this]
    exact hf _ _ _ <| by group

lemma MonoidHom.coe_ofMapMulMulEqOne {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    ⇑(ofMapMulMulEqOne hf₁ hf) = f :=
  rfl

lemma Subgroup.finite_comap_of_injective {f : G →* H} (hf : Function.Injective f)
    (S : Subgroup H) [Finite S] : Finite (S.comap f) :=
  .of_injective (fun x ↦ (⟨f x, x.2⟩ : S)) fun _ _ h ↦
    Subtype.ext <| hf <| congrArg Subtype.val h

instance Subgroup.instFinitePi {ι : Type*} [Finite ι] {G : ι → Type*} [(i : ι) → Group (G i)]
    {S : (i : ι) → Subgroup (G i)} [(i : ι) → Finite (S i)] :
    Finite (Subgroup.pi Set.univ S) :=
  .of_injective (fun x i ↦ (⟨x.1 i, x.2 i (Set.mem_univ i)⟩ : S i)) fun _ _ h ↦
    Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)

end Group

section Units

variable {α : Type*} [Monoid α]

lemma IsUnit.exists_pow_eq_unit_iff {a : α} (h : IsUnit a) (n : ℕ) :
    (∃ x, x ^ n = h.unit) ↔ ∃ x, x ^ n = a := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · simpa using congrArg Units.val hx
  · cases n with
    | zero => exact ⟨1, Units.ext (by simpa using hx)⟩
    | succ _ => exact ⟨(isUnit_pow_succ_iff.mp (hx ▸ h)).unit, Units.ext hx⟩

theorem Squarefree.map {β : Type*} [Monoid β] (e : α ≃* β) {r : α} (h : Squarefree r) :
    Squarefree (e r) := by
  intro x ⟨c, hc⟩
  have hd : e.symm x * e.symm x ∣ r :=
    ⟨e.symm c, by simpa [mul_assoc] using congrArg e.symm hc⟩
  simpa using (h _ hd).map e

end Units

section modPow

lemma IsAlgClosed.of_ringEquiv' {k K : Type*} [Field k] [Field K] [IsAlgClosed k]
    (e : k ≃+* K) : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root _ fun p _ hpi ↦ ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (e.symm : K →+* k))
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hpi).ne')
  refine ⟨e z, (map_eq_zero_iff (e.symm : K →+* k) e.symm.injective).mp ?_⟩
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    show (e.symm : K →+* k) (e z) = z from e.symm_apply_apply z]
  exact hz

abbrev Units.modPow (α : Type*) [CommMonoid α] (n : ℕ) : Type _ :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range

def QuotientGroup.congrRangePowMonoidHom {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr _ _ e <| by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨e u, by simp⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e.symm u ^ n, ⟨_, rfl⟩, by simp⟩

namespace Units.modPow

variable {α β : Type*} [CommMonoid α] [CommMonoid β] {a b c : α}

open QuotientGroup

lemma unit_eq_one_iff (ha : IsUnit a) (n : ℕ) :
    (ha.unit : Units.modPow α n) = 1 ↔ ∃ z, z ^ n = a := by
  simp [IsUnit.exists_pow_eq_unit_iff]

lemma unit_mul_unit_mul_unit_eq_one_iff (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (n : ℕ) :
    (ha.unit : Units.modPow α n) * hb.unit * hc.unit = 1 ↔ ∃ z, z ^ n = a * b * c := by
  simp only [← mk_mul, ← IsUnit.unit_mul]
  exact unit_eq_one_iff ((ha.mul hb).mul hc) n

lemma mk_eq_one_iff {u : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = 1 ↔ ∃ w : αˣ, w ^ n = u := by
  simp

lemma mk_eq_mk_iff {u v : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = QuotientGroup.mk v ↔ ∃ w : αˣ, v = u * w ^ n := by
  simp only [QuotientGroup.eq, MonoidHom.mem_range, powMonoidHom_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩, fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩⟩

lemma mk_eq_one_iff_isSquare {u : αˣ} :
    (QuotientGroup.mk u : Units.modPow α 2) = 1 ↔ IsSquare (u : α) := by
  rw [mk_eq_one_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rw [← hw]; push_cast [sq]; rfl⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  have hsu : IsUnit s := isUnit_of_mul_isUnit_left (hs ▸ u.isUnit)
  exact ⟨hsu.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, sq, ← hs])⟩

@[simp]
lemma pow_eq_one {n : ℕ} (m : Units.modPow α n) : m ^ n = 1 := by
  obtain ⟨u, rfl⟩ := mk'_surjective _ m
  rw [mk'_apply, ← mk_pow]
  exact (mk_eq_one_iff n).mpr ⟨u, rfl⟩

lemma subsingleton_of_forall_exists_pow {n : ℕ} (h : ∀ u : αˣ, ∃ w : αˣ, w ^ n = u) :
    Subsingleton (Units.modPow α n) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on with
  | H u =>
    induction b using QuotientGroup.induction_on with
    | H w => rw [(mk_eq_one_iff n).mpr (h u), (mk_eq_one_iff n).mpr (h w)]

lemma subsingleton_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (Units.modPow K n) := by
  refine subsingleton_of_forall_exists_pow fun u ↦ ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hz, h0, zero_pow hn])
  exact ⟨Units.mk0 z hz0, Units.ext (by simp [hz])⟩

def map (φ : α →* β) (n : ℕ) : Units.modPow α n →* Units.modPow β n :=
  QuotientGroup.map _ _ (Units.map φ) <| by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map φ u, by simp [powMonoidHom]⟩

@[simp]
lemma map_mk (φ : α →* β) (n : ℕ) (u : αˣ) :
    map φ n (QuotientGroup.mk u) = QuotientGroup.mk (Units.map φ u) :=
  rfl

@[simp]
lemma map_id (n : ℕ) : map (MonoidHom.id α) n = MonoidHom.id (Units.modPow α n) := by
  ext
  simp

lemma map_comp {γ : Type*} [CommMonoid γ] (ψ : β →* γ) (φ : α →* β) (n : ℕ) :
    (map ψ n).comp (map φ n) = map (ψ.comp φ) n := by
  ext
  simp

@[simp]
lemma map_unit (φ : α →* β) (n : ℕ) (ha : IsUnit a) :
    map φ n (ha.unit : Units.modPow α n) = ((ha.map φ).unit : Units.modPow β n) := by
  rw [map, ← mk'_apply, map_mk']
  exact congrArg _ (Units.ext rfl)

def congr (e : α ≃* β) (n : ℕ) : Units.modPow α n ≃* Units.modPow β n :=
  congrRangePowMonoidHom (Units.mapEquiv e) n

lemma subsingleton_of_isAlgClosed_of_isIntegral (k K : Type*) [Field k] [IsAlgClosed k]
    [CommRing K] [IsDomain K] [Algebra k K] [Algebra.IsIntegral k K] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (Units.modPow K n) :=
  have : Subsingleton (Units.modPow k n) := subsingleton_of_isAlgClosed k hn
  (congr (RingEquiv.ofBijective (algebraMap k K)
    IsAlgClosed.algebraMap_bijective_of_isIntegral).toMulEquiv n).symm.toEquiv.subsingleton

lemma bijective_map {φ : α →* β} (hφ : Function.Bijective φ) (n : ℕ) :
    Function.Bijective (map φ n) := by
  have h : ⇑(map φ n) = ⇑(congr (MulEquiv.ofBijective φ hφ) n) := by
    ext m
    induction m using QuotientGroup.induction_on with
    | H u => rfl
  rw [h]
  exact (congr (MulEquiv.ofBijective φ hφ) n).bijective

noncomputable def piEquiv {ι : Type*} (α : ι → Type*) [(i : ι) → CommMonoid (α i)] (n : ℕ) :
    Units.modPow ((i : ι) → α i) n ≃* ((i : ι) → Units.modPow (α i) n) :=
  (congrRangePowMonoidHom MulEquiv.piUnits n).trans <|
    mulEquivPiModRangePowMonoidHom (fun i ↦ (α i)ˣ) n

@[simp]
lemma piEquiv_mk {ι : Type*} (α : ι → Type*) [(i : ι) → CommMonoid (α i)] (n : ℕ)
    (u : ((i : ι) → α i)ˣ) (i : ι) :
    piEquiv α n (QuotientGroup.mk u) i = QuotientGroup.mk (MulEquiv.piUnits u i) := by
  simp [piEquiv, congrRangePowMonoidHom, mulEquivPiModRangePowMonoidHom_apply]

end Units.modPow

end modPow

section Ideal

lemma Ideal.comap_ne_bot_of_comap_comap_ne_bot {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] {ρ : R →+* S} {φ : S →+* T} (hρ : Function.Injective ρ) {I : Ideal T}
    (h : (I.comap φ).comap ρ ≠ ⊥) : I.comap φ ≠ ⊥ := fun h0 ↦
  h (by rw [h0, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot ρ).mp hρ])

end Ideal

section LinearAlgebra

lemma linearIndependent_of_diagonal {ι A : Type*} [CommRing A] [NoZeroDivisors A]
    {u : ι → ι → A} (hd : ∀ i, u i i ≠ 0) (ho : ∀ i j, j ≠ i → u i j = 0) :
    LinearIndependent A u := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrFun hg i
  rw [Finset.sum_apply, Pi.zero_apply,
    Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [Pi.smul_apply, ho j i (fun hc ↦ hji (hc ▸ rfl)), smul_zero])
      (fun hni ↦ absurd hi hni),
    Pi.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (hd i)

theorem Matrix.det_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {η : ι → Type*}
    [(i : ι) → Fintype (η i)] [(i : ι) → DecidableEq (η i)] {R : Type*} [CommRing R]
    (M : (i : ι) → Matrix (η i) (η i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have hbt : (blockDiagonal' M).BlockTriangular Sigma.fst := by
    intro x y h
    obtain ⟨k, i⟩ := x
    obtain ⟨k', j⟩ := y
    exact blockDiagonal'_apply_ne _ _ _ h.ne'
  rw [hbt.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e : {x : Σ i, η i // x.fst = k} ≃ η k :=
    { toFun := fun x ↦ x.2 ▸ x.1.2
      invFun := fun j ↦ ⟨⟨k, j⟩, rfl⟩
      left_inv := fun ⟨⟨k', j⟩, h⟩ ↦ by subst h; rfl
      right_inv := fun j ↦ rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext j j'
  simp [e, Matrix.toSquareBlock_def]

theorem LinearMap.det_pi' {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {S : ι → Type*}
    [(i : ι) → AddCommGroup (S i)] [(i : ι) → Module R (S i)]
    [(i : ι) → Module.Free R (S i)] [(i : ι) → Module.Finite R (S i)]
    (f : (i : ι) → S i →ₗ[R] S i) :
    (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)).det = ∏ i, (f i).det := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (S i)
  rw [← LinearMap.det_toMatrix (Pi.basis b)]
  have h : LinearMap.toMatrix (Pi.basis b) (Pi.basis b)
        (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i))
      = Matrix.blockDiagonal' fun i ↦ LinearMap.toMatrix (b i) (b i) (f i) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rcases eq_or_ne i₁ j₁ with rfl | hne
    · simp [LinearMap.toMatrix_apply']
    · simp [LinearMap.toMatrix_apply', Matrix.blockDiagonal'_apply_ne _ _ _ hne,
        Pi.single_eq_of_ne hne]
  rw [h, Matrix.det_blockDiagonal']
  simp [LinearMap.det_toMatrix]

end LinearAlgebra

section Valuation

open Polynomial

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (ν : Valuation L Γ)
  {t a b : L}

lemma Valuation.map_natCast_le_one {R : Type*} [Ring R] (ν : Valuation R Γ) (n : ℕ) :
    ν (n : R) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (ν.map_add _ _).trans (max_le ih ν.map_one.le)

lemma Valuation.eq_one_of_mul_eq_one (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hab : ν (a * b) = 1) :
    ν a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : Γ) = ν a * ν b := by rw [← map_mul, hab]
    _ ≤ ν a * 1 := by gcongr
    _ = ν a := mul_one _

lemma Valuation.map_eval_eq_of_one_lt {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, ν (p.coeff i) ≤ 1) (ht : 1 < ν t) :
    ν (p.eval t) = ν t ^ p.natDegree := by
  set n := p.natDegree with hn
  have h0 : ν t ≠ 0 := (zero_lt_one.trans ht).ne'
  have heval : p.eval t = (∑ i ∈ Finset.range n, p.coeff i * t ^ i) + t ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
  have hlt : ν (∑ i ∈ Finset.range n, p.coeff i * t ^ i) < ν (t ^ n) := by
    rw [map_pow]
    refine ν.map_sum_lt (pow_ne_zero n h0) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    calc ν (p.coeff i * t ^ i) ≤ 1 * ν t ^ i := by
          rw [map_mul, map_pow]; gcongr; exact hcoeff i hi
      _ = ν t ^ i := one_mul _
      _ < ν t ^ n := pow_lt_pow_right₀ ht hi
  rw [heval, ν.map_add_eq_of_lt_right hlt, map_pow]

lemma Valuation.le_one_of_root_monic {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, ν (p.coeff i) ≤ 1) (hdeg : p.natDegree ≠ 0)
    (heq : p.eval t = 0) :
    ν t ≤ 1 := by
  by_contra! hlt
  have h := ν.map_eval_eq_of_one_lt hp hcoeff hlt
  rw [heq, map_zero] at h
  exact (zero_lt_one.trans hlt).ne' (pow_eq_zero_iff hdeg |>.mp h.symm)

end Valuation

section DedekindDomain

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h

lemma Set.integer_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) :
    S.integer K ≤ T.integer K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)

lemma Set.unit_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)

lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]

lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {x : A} (hx : x ≠ 0) (k : ℕ) :
    k ≤ Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {x})).factors ↔
      x ∈ v.asIdeal ^ k := by
  rw [v.le_count_iff_le (fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h)) k,
    Ideal.span_singleton_le_iff_mem]

lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v : HeightOneSpectrum R)
    (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]

lemma IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero (v : HeightOneSpectrum R)
    {n : ℕ} {u z : Kˣ} (h : v.valuation K (u : K) = v.valuation K (z : K) ^ n) :
    (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  have hu : v.valuationOfNeZero u = v.valuationOfNeZero z ^ n := by
    rw [valuationOfNeZero_eq_iff]
    push_cast
    rw [valuationOfNeZero_eq, h]
  exact ⟨Multiplicative.toAdd (v.valuationOfNeZero z), by rw [hu]; simp [toAdd_pow]⟩

lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk (v : HeightOneSpectrum R)
    (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl

lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
    (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma IsDedekindDomain.HeightOneSpectrum.valuation_algebraMap_eq_one_of_pow_eq_span
    {v w : HeightOneSpectrum R} (hne : w ≠ v) {n : ℕ} {π : R}
    (h : v.asIdeal ^ n = Ideal.span {π}) :
    w.valuation K (algebraMap R K π) = 1 := by
  refine w.valuation_eq_one_iff_notMem.mpr fun hmem ↦ hne (HeightOneSpectrum.ext ?_).symm
  refine v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le (n := n) ?_)
  rwa [h, Ideal.span_le, Set.singleton_subset_iff]

open WithZero in

lemma IsDedekindDomain.HeightOneSpectrum.exp_neg_one_le_valuation_algebraMap
    {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) {r : R} (hr : r ∉ v.asIdeal ^ 2) :
    exp (-1 : ℤ) ≤ v.valuation K (algebraMap R K r) := by
  rw [valuation_of_algebraMap]
  have h2 : ¬ v.intValuation r ≤ exp (-((2 : ℕ) : ℤ)) := fun hc ↦
    hr ((intValuation_le_pow_iff_mem v r 2).mp hc)
  rw [intValuation_le_exp_iff_le_emultiplicity, not_le] at h2
  rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num,
    exp_le_intValuation_iff_emultiplicity_le]
  exact Order.le_of_lt_succ (by exact_mod_cast h2)

lemma IsDedekindDomain.HeightOneSpectrum.notMem_pow_two_of_squarefree
    {R : Type*} [CommRing R] [IsPrincipalIdealRing R] (v : HeightOneSpectrum R) {r : R}
    (hr : Squarefree r) : r ∉ v.asIdeal ^ 2 := by
  obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal v.asIdeal
  intro hmem
  rw [hp, Ideal.submodule_span_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  have hunit : IsUnit p := hr p (by rwa [← sq])
  exact v.isPrime.ne_top <| by
    rw [hp, Ideal.submodule_span_eq, Ideal.span_singleton_eq_top]
    exact hunit

variable (R) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]

def IsDedekindDomain.HeightOneSpectrum.primesAbove (S : Set (HeightOneSpectrum R)) :
    Set (HeightOneSpectrum B) :=
  {w | ∃ v ∈ S, v.asIdeal = w.asIdeal.under R}

lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_mono {S T : Set (HeightOneSpectrum R)}
    (hST : S ⊆ T) : primesAbove R B S ⊆ primesAbove R B T :=
  fun _ ⟨v, hv, hva⟩ ↦ ⟨v, hST hv, hva⟩

@[simp]
lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_empty :
    primesAbove R B (∅ : Set (HeightOneSpectrum R)) = ∅ := by
  ext w
  simp [primesAbove]

def IsDedekindDomain.HeightOneSpectrum.below [Algebra.IsIntegral R B] (w : HeightOneSpectrum B) :
    HeightOneSpectrum R where
  asIdeal := w.asIdeal.under R
  isPrime := Ideal.IsPrime.under R w.asIdeal
  ne_bot := Ideal.IsIntegral.comap_ne_bot R w.ne_bot

@[simp]
lemma IsDedekindDomain.HeightOneSpectrum.below_asIdeal [Algebra.IsIntegral R B]
    (w : HeightOneSpectrum B) :
    (w.below R).asIdeal = w.asIdeal.under R :=
  rfl

instance IsDedekindDomain.HeightOneSpectrum.instLiesOverBelow [Algebra.IsIntegral R B]
    (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (w.below R).asIdeal :=
  Ideal.over_under ..

lemma IsDedekindDomain.HeightOneSpectrum.mem_primesAbove_iff [Algebra.IsIntegral R B]
    (S : Set (HeightOneSpectrum R)) (w : HeightOneSpectrum B) :
    w ∈ primesAbove R B S ↔ w.below R ∈ S := by
  refine ⟨fun ⟨v, hv, hva⟩ ↦ ?_, fun hw ↦ ⟨w.below R, hw, rfl⟩⟩
  rwa [show w.below R = v from HeightOneSpectrum.ext hva.symm]

lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_finite [Algebra.IsIntegral R B]
    [Module.IsTorsionFree R B] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    (primesAbove R B S).Finite := by
  have hsub : primesAbove R B S ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum B | w.asIdeal ∈ v.asIdeal.primesOver B} :=
    fun w ⟨v, hv, hva⟩ ↦ Set.mem_biUnion hv ⟨w.isPrime, ⟨hva⟩⟩
  refine (hS.biUnion fun v _ ↦ ?_).subset hsub
  have := v.isMaximal
  exact (IsDedekindDomain.primesOver_finite v.asIdeal B).preimage
    (fun a _ b _ hab ↦ HeightOneSpectrum.ext hab)

def IsDedekindDomain.selmerGroupAbove (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L]
    (S : Set (HeightOneSpectrum R)) (n : ℕ) : Subgroup (Units.modPow L n) :=
  selmerGroup (R := B) (K := L) (S := HeightOneSpectrum.primesAbove R B S) (n := n)

lemma IsDedekindDomain.mem_selmerGroupAbove_iff (L : Type*) [Field L] [Algebra B L]
    [IsFractionRing B L] (S : Set (HeightOneSpectrum R)) (n : ℕ) (x : Units.modPow L n) :
    x ∈ selmerGroupAbove R B L S n ↔
      ∀ w ∉ HeightOneSpectrum.primesAbove R B S, w.valuationOfNeZeroMod n x = 1 :=
  Iff.rfl

lemma IsDedekindDomain.selmerGroupAbove_empty (L : Type*) [Field L] [Algebra B L]
    [IsFractionRing B L] (n : ℕ) :
    selmerGroupAbove R B L (∅ : Set (HeightOneSpectrum R)) n =
      selmerGroup (R := B) (K := L) (S := (∅ : Set (HeightOneSpectrum B))) (n := n) := by
  rw [selmerGroupAbove, HeightOneSpectrum.primesAbove_empty]

namespace IsDiscreteValuationRing

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

@[simp]
lemma asIdeal_maximalIdeal : (maximalIdeal A).asIdeal = IsLocalRing.maximalIdeal A := rfl

variable {A}

lemma _root_.IsDedekindDomain.HeightOneSpectrum.eq_maximalIdeal (P : HeightOneSpectrum A) :
    P = maximalIdeal A :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal P.isMaximal)

end IsDiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]

def comapOfNeBot (ψ : B →+* C) (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    HeightOneSpectrum B where
  asIdeal := w.asIdeal.comap ψ
  isPrime := w.isPrime.comap ψ
  ne_bot := hne

@[simp]
lemma comapOfNeBot_asIdeal (ψ : B →+* C) (w : HeightOneSpectrum C)
    (hne : w.asIdeal.comap ψ ≠ ⊥) :
    (comapOfNeBot ψ w hne).asIdeal = w.asIdeal.comap ψ :=
  rfl

variable {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]

theorem exists_valuationOfNeZero_map_eq (φ : L →+* N) (ψ : B →+* C)
    (hcomp : (algebraMap C N).comp ψ = φ.comp (algebraMap B L))
    (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    ∃ e : ℕ, ∀ u : Lˣ, w.valuationOfNeZero (Units.map (φ : L →* N) u) =
      (comapOfNeBot ψ w hne).valuationOfNeZero u ^ e := by
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra L N := φ.toAlgebra
  let _ : Algebra B N := (φ.comp (algebraMap B L)).toAlgebra
  have hψ : Function.Injective ψ := by
    have h : Function.Injective ((algebraMap C N).comp ψ) := by
      rw [hcomp]
      exact φ.injective.comp (IsFractionRing.injective B L)
    exact fun x y hxy ↦ h (by simp only [RingHom.comp_apply, hxy])
  have ht1 : IsScalarTower B L N := .of_algebraMap_eq' rfl
  have ht2 : IsScalarTower B C N := .of_algebraMap_eq fun x ↦ (RingHom.congr_fun hcomp x).symm
  have htf : Module.IsTorsionFree B C := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  have hlie : w.asIdeal.LiesOver (comapOfNeBot ψ w hne).asIdeal := ⟨rfl⟩
  refine ⟨(comapOfNeBot ψ w hne).asIdeal.ramificationIdx' w.asIdeal, fun u ↦ ?_⟩
  rw [valuationOfNeZero_eq_iff, WithZero.coe_pow, valuationOfNeZero_eq, Units.coe_map,
    MonoidHom.coe_coe]
  exact (valuation_liesOver N (comapOfNeBot ψ w hne) w (u : L)).symm

theorem dvd_toAdd_valuationOfNeZero_map (φ : L →+* N) (ψ : B →+* C)
    (hcomp : (algebraMap C N).comp ψ = φ.comp (algebraMap B L))
    (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) {n : ℕ} (u : Lˣ)
    (h : (n : ℤ) ∣ Multiplicative.toAdd ((comapOfNeBot ψ w hne).valuationOfNeZero u)) :
    (n : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero (Units.map (φ : L →* N) u)) := by
  obtain ⟨e, he⟩ := exists_valuationOfNeZero_map_eq φ ψ hcomp w hne
  rw [he u, toAdd_pow, nsmul_eq_mul]
  exact h.mul_left _

theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

end IsDedekindDomain.HeightOneSpectrum

end DedekindDomain

namespace Polynomial

variable {R : Type*} [CommRing R] {g : R[X]}

lemma resultant_C_sub_X (f : R[X]) (x : R) (m : ℕ) (hm : f.natDegree ≤ m) :
    f.resultant (C x - X) m 1 = f.eval x := by
  have h : f.resultant (X - C x) m 1 = (-1) ^ m * f.eval x := by
    have := resultant_X_sub_C_pow_right f x m 1 hm
    rwa [pow_one, mul_one, pow_one] at this
  rw [show C x - X = C (-1 : R) * (X - C x) by simp, resultant_C_mul_right, h,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

lemma Monic.resultant_one_right (hg : g.Monic) (n : ℕ) :
    g.resultant 1 g.natDegree n = 1 := by
  convert resultant_add_right_deg g 1 g.natDegree 0 n (by simp)
  · simp
  rw [← C_1, resultant_C_zero_right, one_pow, mul_one, hg.coeff_natDegree, one_pow]

lemma Monic.resultant_congr_right (hg : g.Monic) {p : R[X]} {n₁ n₂ : ℕ}
    (h₁ : p.natDegree ≤ n₁) (h₂ : n₁ ≤ n₂) :
    g.resultant p g.natDegree n₂ = g.resultant p g.natDegree n₁ := by
  rw [← Nat.add_sub_cancel' h₂, resultant_add_right_deg _ _ _ _ _ h₁, hg.coeff_natDegree,
    one_pow, one_mul]

private lemma succ_mul_div_two {n : ℕ} (hn : 0 < n) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
  rw [mul_comm m] at hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring, hk]
  lia

private lemma resultant_X_sub_C_add_mul_derivative (hdeg : 0 < g.natDegree) (x : R) :
    (X - C x).resultant (g + (X - C x) * derivative g) 1 g.natDegree = g.eval x := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [resultant_add_mul_right _ _ _ _ _ hd' (natDegree_X_sub_C_le x),
    resultant_X_sub_C_left _ _ _ le_rfl]

private lemma resultant_add_mul_derivative [Nontrivial R] (hg : g.Monic)
    (hdeg : 0 < g.natDegree) (x : R) :
    g.resultant (g + (X - C x) * derivative g) g.natDegree g.natDegree =
      (-1) ^ g.natDegree * g.eval x *
        g.resultant (derivative g) g.natDegree (g.natDegree - 1) := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [show g + (X - C x) * derivative g = (X - C x) * derivative g + g * 1 by ring,
    resultant_add_mul_right _ _ _ _ _ (by simp) le_rfl,
    hg.resultant_congr_right natDegree_mul_le (by rw [natDegree_X_sub_C]; lia),
    resultant_mul_right g (X - C x) (derivative g) g.natDegree le_rfl, natDegree_X_sub_C,
    resultant_X_sub_C_right _ _ _ le_rfl,
    ← hg.resultant_congr_right (n₂ := g.natDegree - 1) le_rfl (natDegree_derivative_le g)]

theorem discr_X_sub_C_mul (hg : g.Monic) (hdeg : 0 < g.natDegree) (x : R) :
    ((X - C x) * g).discr = g.discr * g.eval x ^ 2 := by
  nontriviality R
  have hmon : ((X - C x) * g).Monic := (monic_X_sub_C x).mul hg
  have hN : ((X - C x) * g).natDegree = g.natDegree + 1 := by
    rw [(monic_X_sub_C x).natDegree_mul hg, natDegree_X_sub_C, add_comm]
  have hder : derivative ((X - C x) * g) = g + (X - C x) * derivative g := by
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hDle : (g + (X - C x) * derivative g).natDegree ≤ g.natDegree :=
    (natDegree_add_le _ _).trans (max_le le_rfl (natDegree_mul_le.trans
      (by rw [natDegree_X_sub_C]; have := natDegree_derivative_le g; lia)))

  have hsplit := resultant_mul_left (X - C x) g (g + (X - C x) * derivative g) g.natDegree hDle
  rw [natDegree_X_sub_C, add_comm 1 g.natDegree] at hsplit
  have hres := resultant_deriv (f := (X - C x) * g)
    (by rw [← natDegree_pos_iff_degree_pos, hN]; lia)
  rw [hN, hder, hmon.leadingCoeff, mul_one, Nat.add_sub_cancel, succ_mul_div_two hdeg,
    pow_add] at hres
  have hres2 := resultant_deriv (f := g) (natDegree_pos_iff_degree_pos.mp hdeg)
  rw [hg.leadingCoeff, mul_one] at hres2
  have hmain := hres.symm.trans hsplit
  rw [resultant_X_sub_C_add_mul_derivative hdeg x, resultant_add_mul_derivative hg hdeg x,
    hres2] at hmain

  have hpow (k : ℕ) : ((-1 : R) ^ k) * ((-1) ^ k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  set s : R := (-1) ^ (g.natDegree * (g.natDegree - 1) / 2)
  set t : R := (-1) ^ g.natDegree
  have hs : s * s = 1 := hpow _
  have ht : t * t = 1 := hpow _
  calc ((X - C x) * g).discr
      = s * t * (s * t * ((X - C x) * g).discr) := by
        rw [← mul_assoc, mul_mul_mul_comm, hs, ht, one_mul, one_mul]
    _ = s * t * (g.eval x * (t * g.eval x * (s * g.discr))) := by rw [hmain]
    _ = s * s * (t * t) * (g.discr * g.eval x ^ 2) := by ring
    _ = g.discr * g.eval x ^ 2 := by rw [hs, ht, one_mul, one_mul]

lemma mem_degreeLT_natDegree_iff {q : R[X]} (hg : g ≠ 0) :
    q ∈ degreeLT R g.natDegree ↔ q.degree < g.degree := by
  rw [mem_degreeLT, degree_eq_natDegree hg]

theorem eval_pos_of_monic_of_irreducible_of_natDegree_eq_two {q : ℝ[X]}
    (hm : q.Monic) (hirr : Irreducible q) (hd : q.natDegree = 2) (x : ℝ) : 0 < q.eval x :=
  zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    (fun y hy ↦ absurd hy (hirr.not_isRoot_of_natDegree_ne_one (by lia)))
    (hm.leadingCoeff ▸ zero_le_one)

section

variable [Nontrivial R] {q : R[X]} {n : ℕ}

lemma exists_eq_C_mul_X_sub_C_of_natDegree_le_one {p : R[X]} (hdeg : p.natDegree ≤ 1)
    {x : R} (hx : p.IsRoot x) :
    ∃ γ, p = C γ * (X - C x) := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  have h1 : (X - C x).leadingCoeff * q.leadingCoeff ≠ 0 := by
    rwa [(monic_X_sub_C x).leadingCoeff, one_mul, leadingCoeff_ne_zero]
  rw [natDegree_mul' h1, natDegree_X_sub_C] at hdeg
  refine ⟨q.coeff 0, ?_⟩
  nth_rw 1 [eq_C_of_natDegree_eq_zero (by lia : q.natDegree = 0), mul_comm]

lemma modByMonic_mem_degreeLT (hg : g.Monic) (q : R[X]) :
    q %ₘ g ∈ degreeLT R g.natDegree :=
  (mem_degreeLT_natDegree_iff hg.ne_zero).mpr <| degree_modByMonic_lt q hg

lemma divByMonic_mem_degreeLT (hg : g.Monic)
    (hq : q ∈ degreeLT R (g.natDegree + n)) : q /ₘ g ∈ degreeLT R n := by
  rw [mem_degreeLT] at hq ⊢
  rcases eq_or_ne (q /ₘ g) 0 with h | h
  · simp [h]
  have hq0 : q ≠ 0 := fun h0 ↦ h (by simp [h0])
  rw [← natDegree_lt_iff_degree_lt h, natDegree_divByMonic q hg]
  refine Nat.sub_lt_left_of_lt_add ?_ <| (natDegree_lt_iff_degree_lt hq0).mpr hq
  by_contra! hcon
  exact h <| (divByMonic_eq_zero_iff hg).mpr <| degree_lt_degree hcon

lemma eq_zero_of_monic_dvd_of_degree_lt (hg : g.Monic) (hdvd : g ∣ q)
    (hq : q.degree < g.degree) : q = 0 :=
  ((modByMonic_eq_self_iff hg).mpr hq).symm.trans <| (modByMonic_eq_zero_iff_dvd hg).mpr hdvd

private lemma Monic.divMod_mul_add (hg : g.Monic) (v u : R[X]) :
    (g * v + u) /ₘ g = v + u /ₘ g ∧ (g * v + u) %ₘ g = u %ₘ g := by
  refine div_modByMonic_unique _ _ hg ⟨?_, degree_modByMonic_lt u hg⟩
  conv_rhs => rw [← modByMonic_add_div u g]
  ring

lemma Monic.divByMonic_mul_add (hg : g.Monic) (v u : R[X]) :
    (g * v + u) /ₘ g = v + u /ₘ g :=
  (hg.divMod_mul_add v u).1

lemma Monic.modByMonic_mul_add (hg : g.Monic) (v u : R[X]) :
    (g * v + u) %ₘ g = u %ₘ g :=
  (hg.divMod_mul_add v u).2

end

section Sylvester

open Module LinearMap LinearEquiv

variable [Nontrivial R] {p : R[X]} {n : ℕ}

noncomputable def mulModByMonic (hg : g.Monic) (p : R[X]) :
    degreeLT R g.natDegree →ₗ[R] degreeLT R g.natDegree where
  toFun q := ⟨p * (q : R[X]) %ₘ g, modByMonic_mem_degreeLT hg _⟩
  map_add' q₁ q₂ := by ext1; simp [mul_add, add_modByMonic]
  map_smul' c q := by ext1; simp [smul_modByMonic]

@[simp]
lemma mulModByMonic_apply_coe (hg : g.Monic) (p : R[X])
    (q : degreeLT R g.natDegree) : (mulModByMonic hg p q : R[X]) = p * (q : R[X]) %ₘ g :=
  rfl

noncomputable def sylvesterEquivOne (hg : g.Monic) (n : ℕ) :
    (degreeLT R g.natDegree × degreeLT R n) ≃ₗ[R] degreeLT R (g.natDegree + n) :=
  ofBijective (sylvesterMap g 1 le_rfl (by simp)) <| by
    constructor
    · intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ h
      replace h : g * v + u = g * v' + u' := by simpa using congrArg Subtype.val h
      rw [mem_degreeLT_natDegree_iff hg.ne_zero] at hu hu'
      have hmod {w : R[X]} (hw : w.degree < g.degree) : w %ₘ g = w :=
        (modByMonic_eq_self_iff hg).mpr hw
      have hdiv {w : R[X]} (hw : w.degree < g.degree) : w /ₘ g = 0 :=
        (divByMonic_eq_zero_iff hg).mpr hw
      have h₁ : u = u' := by
        rw [← hmod hu, ← hmod hu', ← hg.modByMonic_mul_add v u, ← hg.modByMonic_mul_add v' u', h]
      have h₂ : v = v' := by
        have := congrArg (· /ₘ g) h
        simpa [hg.divByMonic_mul_add, hdiv hu, hdiv hu'] using this
      simp only [Prod.mk.injEq, Subtype.mk.injEq]
      exact ⟨h₁, h₂⟩
    · intro ⟨q, hq⟩
      refine ⟨(⟨q %ₘ g, modByMonic_mem_degreeLT hg q⟩,
        ⟨q /ₘ g, divByMonic_mem_degreeLT hg hq⟩), ?_⟩
      ext1
      simpa [add_comm] using modByMonic_add_div q g

@[simp]
lemma coe_sylvesterEquivOne (hg : g.Monic) (n : ℕ) :
    (sylvesterEquivOne hg n).toLinearMap = sylvesterMap g 1 le_rfl (by simp) :=
  rfl

lemma coe_sylvesterEquivOne_symm (hg : g.Monic) (n : ℕ)
    (q : degreeLT R (g.natDegree + n)) :
    ((((sylvesterEquivOne hg n).symm q).1 : R[X]) = (q : R[X]) %ₘ g) ∧
      ((((sylvesterEquivOne hg n).symm q).2 : R[X]) = (q : R[X]) /ₘ g) := by
  obtain ⟨w, rfl⟩ : ∃ w, q = sylvesterEquivOne hg n w :=
    ⟨_, ((sylvesterEquivOne hg n).apply_symm_apply q).symm⟩
  have hq : ((sylvesterEquivOne hg n w : degreeLT R (g.natDegree + n)) : R[X]) =
      g * (w.2 : R[X]) + (w.1 : R[X]) := by
    change ((sylvesterMap g 1 le_rfl (show (1 : R[X]).natDegree ≤ n by simp) w : degreeLT R (g.natDegree+n)) : R[X]) = _
    simp
  have h : (w.1 : R[X]).degree < g.degree := (mem_degreeLT_natDegree_iff hg.ne_zero).mp w.1.2
  rw [symm_apply_apply, hq]
  refine ⟨?_, ?_⟩
  · rw [hg.modByMonic_mul_add, (modByMonic_eq_self_iff hg).mpr h]
  · rw [hg.divByMonic_mul_add, (divByMonic_eq_zero_iff hg).mpr h, add_zero]

noncomputable def sylvesterBlock (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n) :
    degreeLT R g.natDegree × degreeLT R n →ₗ[R] degreeLT R g.natDegree × degreeLT R n :=
  (sylvesterEquivOne hg n).symm.toLinearMap ∘ₗ sylvesterMap g p le_rfl hp

lemma coe_sylvesterBlock_apply_fst (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n)
    (u : degreeLT R g.natDegree) (v : degreeLT R n) :
    ((sylvesterBlock hg p hp (u, v)).1 : R[X]) = p * (u : R[X]) %ₘ g := by
  rw [sylvesterBlock, comp_apply, LinearEquiv.coe_coe,
    (coe_sylvesterEquivOne_symm hg n _).1, sylvesterMap_apply_coe, hg.modByMonic_mul_add]

lemma coe_sylvesterBlock_apply_snd (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n)
    (u : degreeLT R g.natDegree) (v : degreeLT R n) :
    ((sylvesterBlock hg p hp (u, v)).2 : R[X]) = (v : R[X]) + p * (u : R[X]) /ₘ g := by
  rw [sylvesterBlock, comp_apply, LinearEquiv.coe_coe,
    (coe_sylvesterEquivOne_symm hg n _).2, sylvesterMap_apply_coe, hg.divByMonic_mul_add]

open Matrix in

lemma det_sylvesterBlock (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n) :
    LinearMap.det (sylvesterBlock hg p hp) = LinearMap.det (mulModByMonic hg p) := by
  set bm := degreeLT.basis R g.natDegree
  set bn := degreeLT.basis R n
  have hinl j : (bm.prod bn) (Sum.inl j) = (bm j, 0) :=
    Prod.ext (Basis.prod_apply_inl_fst ..) (Basis.prod_apply_inl_snd ..)
  have hinr j : (bm.prod bn) (Sum.inr j) = (0, bn j) :=
    Prod.ext (Basis.prod_apply_inr_fst ..) (Basis.prod_apply_inr_snd ..)

  have hfst u : (sylvesterBlock hg p hp (u, 0)).1 = mulModByMonic hg p u :=
    Subtype.ext <| by rw [coe_sylvesterBlock_apply_fst, mulModByMonic_apply_coe]
  have hz (v : degreeLT R n) :
      sylvesterBlock hg p hp ((0 : degreeLT R g.natDegree), v) = (0, v) :=
    Prod.ext (Subtype.ext <| by simp [coe_sylvesterBlock_apply_fst])
      (Subtype.ext <| by simp [coe_sylvesterBlock_apply_snd])
  rw [← det_toMatrix (bm.prod bn), ← det_toMatrix bm]
  have hmat : toMatrix (bm.prod bn) (bm.prod bn) (sylvesterBlock hg p hp) =
      fromBlocks (toMatrix bm bm (mulModByMonic hg p)) 0
        (.of fun i j ↦ bn.repr (sylvesterBlock hg p hp (bm j, 0)).2 i) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [toMatrix_apply, hinl, Basis.prod_repr_inl, fromBlocks_apply₁₁, toMatrix_apply, hfst]
    · rw [toMatrix_apply, hinr, hz, Basis.prod_repr_inl, fromBlocks_apply₁₂]
      simp
    · rw [toMatrix_apply, hinl, Basis.prod_repr_inr, fromBlocks_apply₂₁, of_apply]
    · rw [toMatrix_apply, hinr, hz, Basis.prod_repr_inr, fromBlocks_apply₂₂,
        Basis.repr_self, one_apply, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
  rw [hmat, det_fromBlocks_zero₁₂, det_one, mul_one]

end Sylvester

theorem Monic.irreducible_map_fraction_map_of_irreducible_map [IsIntegrallyClosed R]
    [IsDomain R] {S K : Type*} [CommRing S] [IsDomain S] [Field K] [Algebra R K]
    [IsFractionRing R K] (hg : g.Monic) (φ : R →+* S) (h : Irreducible (g.map φ)) :
    Irreducible (g.map (algebraMap R K)) :=
  (hg.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    (hg.irreducible_of_irreducible_map φ _ h)

end Polynomial

open Polynomial LinearMap LinearEquiv

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]} {n : ℕ}

@[simp]
lemma mk_modByMonic (hg : g.Monic) (q : R[X]) : mk g (q %ₘ g) = mk g q := by
  simpa using mk_leftInverse hg (mk g q)

lemma exists_degree_lt_mk_eq [Nontrivial R] (hg : g.Monic) (a : AdjoinRoot g) :
    ∃ p, p.degree < g.degree ∧ a = mk g p := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  exact ⟨q %ₘ g, degree_modByMonic_lt q hg, (mk_modByMonic hg q).symm⟩

lemma mk_eq_mk_iff_of_degree_lt [Nontrivial R] (hg : g.Monic) {p q : R[X]}
    (hp : p.degree < g.degree) (hq : q.degree < g.degree) :
    mk g p = mk g q ↔ p = q :=
  ⟨fun h ↦ sub_eq_zero.mp <| eq_zero_of_monic_dvd_of_degree_lt hg (mk_eq_mk.mp h) <|
    (degree_sub_le p q).trans_lt (max_lt hp hq), fun h ↦ h ▸ rfl⟩

noncomputable def degreeLTEquiv [Nontrivial R] (hg : g.Monic) :
    degreeLT R g.natDegree ≃ₗ[R] AdjoinRoot g :=
  ofBijective ((mkₐ g).toLinearMap ∘ₗ (degreeLT R g.natDegree).subtype) <| by
    constructor
    · intro ⟨q, hq⟩ ⟨q', hq'⟩ h
      replace h : mk g q = mk g q' := h
      rw [mk_eq_mk] at h
      rw [mem_degreeLT_natDegree_iff hg.ne_zero] at hq hq'
      refine Subtype.ext (sub_eq_zero.mp <| eq_zero_of_monic_dvd_of_degree_lt hg h ?_)
      exact (degree_sub_le q q').trans_lt (max_lt hq hq')
    · intro a
      obtain ⟨q, rfl⟩ := mk_surjective a
      exact ⟨⟨q %ₘ g, modByMonic_mem_degreeLT hg q⟩, mk_modByMonic hg q⟩

@[simp]
lemma degreeLTEquiv_apply [Nontrivial R] (hg : g.Monic)
    (q : degreeLT R g.natDegree) :
    degreeLTEquiv hg q = mk g (q : R[X]) :=
  rfl

theorem nonempty_algEquiv_complex {q : ℝ[X]} (hm : q.Monic) (hirr : Irreducible q)
    (hd : q.natDegree = 2) : Nonempty (AdjoinRoot q ≃ₐ[ℝ] ℂ) := by
  have : Fact (Irreducible q) := ⟨hirr⟩
  have : FiniteDimensional ℝ (AdjoinRoot q) := (powerBasis' hm).finite
  refine (Real.nonempty_algEquiv_or (AdjoinRoot q)).resolve_left fun ⟨e⟩ ↦
    absurd e.toLinearEquiv.finrank_eq (by
      rw [Module.finrank_self, (powerBasis' hm).finrank, powerBasis'_dim, hd]
      norm_num)

lemma norm_mk_eq_det_mulModByMonic [Nontrivial R] (hg : g.Monic) (p : R[X]) :
    Algebra.norm R (mk g p) = LinearMap.det (mulModByMonic hg p) := by
  rw [Algebra.norm_apply, ← det_conj (mulModByMonic hg p) (degreeLTEquiv hg)]
  congr 1
  refine ext fun a ↦ ?_
  obtain ⟨q, rfl⟩ := (degreeLTEquiv hg).surjective a
  simp only [comp_apply, LinearEquiv.coe_coe, symm_apply_apply]
  simp only [degreeLTEquiv_apply, mulModByMonic_apply_coe, Algebra.coe_lmul_eq_mul,
    mul_apply']
  rw [mk_modByMonic hg, map_mul]

lemma norm_mk_eq_resultant [Nontrivial R] (hg : g.Monic) (p : R[X]) :
    Algebra.norm R (mk g p) = g.resultant p g.natDegree p.natDegree := by
  set m := g.natDegree
  set k := p.natDegree
  set b₁ := ((degreeLT.basis R m).prod (degreeLT.basis R k)).reindex finSumFinEquiv
  set b₂ := degreeLT.basis R (m + k)
  have hΨ : (sylvesterMap g 1 le_rfl (by simp)) ∘ₗ sylvesterBlock hg p le_rfl =
      sylvesterMap g p le_rfl le_rfl := by
    rw [sylvesterBlock, ← LinearMap.comp_assoc, ← coe_sylvesterEquivOne hg k, comp_coe,
      symm_trans_self, refl_toLinearMap, id_comp]
  have key : (sylvesterMap g p le_rfl le_rfl).toMatrix b₁ b₂ =
      (sylvesterMap g 1 le_rfl (by simp)).toMatrix b₁ b₂ *
        (sylvesterBlock hg p le_rfl).toMatrix b₁ b₁ := by
    rw [← toMatrix_comp b₁ b₁ b₂, hΨ]
  rw [norm_mk_eq_det_mulModByMonic hg, ← det_sylvesterBlock hg p le_rfl,
    ← det_toMatrix b₁, resultant, ← toMatrix_sylvesterMap' g p le_rfl le_rfl, key,
    Matrix.det_mul, toMatrix_sylvesterMap' g 1 le_rfl (by simp), ← resultant,
    hg.resultant_one_right, one_mul]

theorem isIntegralElem_root_of_map {S : Type*} [CommRing S] (φ : R →+* S) {h : S[X]}
    (hg : g.Monic) (hmap : g.map φ = h) :
    ((algebraMap S (AdjoinRoot h)).comp φ).IsIntegralElem (root h) :=
  ⟨g, hg, by rw [← eval₂_map, hmap, ← aeval_def, aeval_eq, mk_self]⟩

section Map

variable {S : Type*} [CommRing S] (σ : R →+* S)

@[simp]
lemma map_mk {p : R[X]} {q : S[X]} (hq : q ∣ p.map σ) (g : R[X]) :
    AdjoinRoot.map σ p q hq (mk p g) = mk q (g.map σ) := by
  rw [AdjoinRoot.map, lift_mk, ← Polynomial.eval₂_map, ← algebraMap_eq, ← Polynomial.aeval_def,
    aeval_eq]

end Map

end AdjoinRoot

lemma AdjoinRoot.map_comp_algebraMap {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) {p : K[X]} {q : (v.adicCompletion K)[X]}
    (hq : q ∣ p.map (algebraMap K (v.adicCompletion K))) :
    (AdjoinRoot.map (algebraMap K (v.adicCompletion K)) p q hq).comp
        (algebraMap R (AdjoinRoot p)) =
      (algebraMap (v.adicCompletionIntegers K) (AdjoinRoot q)).comp
        (algebraMap R (v.adicCompletionIntegers K)) := by
  ext c
  simp only [RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply R K (AdjoinRoot p), AdjoinRoot.algebraMap_eq, map_of,
    IsScalarTower.algebraMap_apply (v.adicCompletionIntegers K) (v.adicCompletion K)
      (AdjoinRoot q), AdjoinRoot.algebraMap_eq]
  rfl

theorem Algebra.norm_prod {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Module.Free R A] [Module.Finite R A] [Module.Free R B] [Module.Finite R B]
    (x : A × B) : Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  have h : Algebra.lmul R (A × B) x = ((Algebra.lmul R A x.1).prodMap (Algebra.lmul R B x.2)) := by
    ext <;> simp
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, h, LinearMap.det_prodMap]

theorem Algebra.norm_pi {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {S : ι → Type*}
    [(i : ι) → CommRing (S i)] [(i : ι) → Algebra R (S i)]
    [(i : ι) → Module.Free R (S i)] [(i : ι) → Module.Finite R (S i)]
    (g : (i : ι) → S i) :
    Algebra.norm R g = ∏ i, Algebra.norm R (g i) := by
  have h : Algebra.lmul R ((i : ι) → S i) g
      = LinearMap.pi fun i ↦ (Algebra.lmul R (S i) (g i)).comp (LinearMap.proj i) := by
    ext x j
    simp [Algebra.lmul]
  rw [Algebra.norm_apply, h, LinearMap.det_pi']
  simp_rw [← Algebra.norm_apply]

section EtaleDecomposition

open Polynomial UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}

abbrev Factors (f : K[X]) : Type _ := {p : K[X] // p.Monic ∧ Irreducible p ∧ p ∣ f}

namespace Factors

lemma monic (p : f.Factors) : (p : K[X]).Monic := p.2.1

lemma irreducible (p : f.Factors) : Irreducible (p : K[X]) := p.2.2.1

lemma dvd (p : f.Factors) : (p : K[X]) ∣ f := p.2.2.2

lemma coe_eq (hf : Irreducible f) (hmon : f.Monic) (p : f.Factors) : (p : K[X]) = f :=
  Polynomial.eq_of_monic_of_associated p.monic hmon (p.irreducible.associated_of_dvd hf p.dvd)

abbrev unique (hf : Irreducible f) (hmon : f.Monic) : Unique f.Factors where
  default := ⟨f, hmon, hf, dvd_rfl⟩
  uniq p := Subtype.ext (coe_eq hf hmon p)

lemma ne_zero (p : f.Factors) : (p : K[X]) ≠ 0 := p.irreducible.ne_zero

lemma prime (p : f.Factors) : Prime (p : K[X]) := p.irreducible.prime

lemma separable (hf : f.Separable) (p : f.Factors) : (p : K[X]).Separable :=
  hf.of_dvd p.dvd

lemma mem_normalizedFactors_iff [DecidableEq K] (hf : f ≠ 0) {p : K[X]} :
    p ∈ normalizedFactors f ↔ p.Monic ∧ Irreducible p ∧ p ∣ f := by
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂ ▸ monic_normalize h₁.ne_zero, h₁, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₁.normalize_eq_self, h₃⟩⟩

lemma finite (hf : f ≠ 0) : Finite f.Factors := by
  classical
  have h : Finite {p : K[X] // p ∈ normalizedFactors f} :=
    (normalizedFactors f).finite_toSet.to_subtype
  exact .of_injective _
    (Subtype.impEmbedding _ (· ∈ normalizedFactors f)
      fun p hp ↦ (mem_normalizedFactors_iff hf).mpr hp).injective

lemma nonempty (hu : ¬ IsUnit f) : Nonempty f.Factors :=
  let ⟨p, hp⟩ := f.exists_monic_irreducible_factor hu
  ⟨⟨p, hp⟩⟩

noncomputable def linearEquivRoots :
    {p : f.Factors // (p : K[X]).natDegree = 1} ≃ {x : K // f.eval x = 0} where
  toFun p := ⟨-((p : f.Factors) : K[X]).coeff 0,
    eval_eq_zero_of_dvd_of_eval_eq_zero (p : f.Factors).dvd <| by
      conv_lhs => rw [(p : f.Factors).monic.eq_X_add_C p.2]
      simp⟩
  invFun x := ⟨⟨X - C (x : K), monic_X_sub_C _, irreducible_X_sub_C _,
    dvd_iff_isRoot.mpr x.2⟩, natDegree_X_sub_C _⟩
  left_inv p := by
    refine Subtype.ext (Subtype.ext ?_)
    show X - C (-((p : f.Factors) : K[X]).coeff 0) = _
    conv_rhs => rw [(p : f.Factors).monic.eq_X_add_C p.2]
    rw [map_neg, sub_neg_eq_add]
  right_inv x := by
    refine Subtype.ext ?_
    show -(X - C (x : K)).coeff 0 = _
    simp

lemma isCoprime {p q : f.Factors} (hne : p ≠ q) : IsCoprime (p : K[X]) (q : K[X]) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mp <| Ideal.isCoprime_iff_sup_eq.mpr <|
    Ideal.IsMaximal.coprime_of_ne
      (PrincipalIdealRing.isMaximal_of_irreducible p.irreducible)
      (PrincipalIdealRing.isMaximal_of_irreducible q.irreducible)
      fun h ↦ hne <| Subtype.ext <| eq_of_monic_of_associated p.monic q.monic <|
        Ideal.span_singleton_eq_span_singleton.mp h

lemma isCoprime_span {p q : f.Factors} (hne : p ≠ q) :
    IsCoprime (Ideal.span {(p : K[X])}) (Ideal.span {(q : K[X])}) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr (isCoprime hne)

lemma associated_prod [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f) :
    Associated (∏ p : f.Factors, (p : K[X])) f := by
  classical

  have hprod : ∏ p : f.Factors, (p : K[X]) =
      ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun p ↦ by
        rw [Multiset.mem_toFinset, mem_normalizedFactors_iff hf]) _ _
      fun x ↦ by rw [Equiv.subtypeEquivRight_apply]
  have hcoe : ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) =
      ∏ p ∈ (normalizedFactors f).toFinset, p :=
    Finset.prod_coe_sort _ fun x ↦ x
  rw [hprod, hcoe, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hf).mp hsq),
    Multiset.map_id']
  exact prod_normalizedFactors hf

lemma sum_natDegree_le [Fintype f.Factors] (hf : f ≠ 0) :
    ∑ p : f.Factors, (p : K[X]).natDegree ≤ f.natDegree := by
  rw [← natDegree_prod _ _ fun p _ ↦ p.ne_zero]
  exact natDegree_le_of_dvd
    (Fintype.prod_dvd_of_coprime (fun p q hpq ↦ isCoprime hpq) fun p ↦ p.dvd) hf

lemma span_eq_iInf_span (hf : f ≠ 0) (hsq : Squarefree f) :
    Ideal.span {f} = ⨅ p : f.Factors, Ideal.span {(p : K[X])} := by
  have : Fintype f.Factors := @Fintype.ofFinite _ (finite hf)
  rw [Ideal.iInf_span_singleton fun _ _ hpq ↦ isCoprime hpq]
  exact (Ideal.span_singleton_eq_span_singleton.mpr (associated_prod hf hsq)).symm

lemma exists_dvd_map {L : Type*} [Field L] (σ : K →+* L) (hf : f ≠ 0)
    {q : L[X]} (hq : Prime q) (hdvd : q ∣ f.map σ) :
    ∃ p : f.Factors, q ∣ (p : K[X]).map σ := by
  classical
  have h1 : Associated ((normalizedFactors f).map (Polynomial.map σ)).prod (f.map σ) := by
    have h2 := (prod_normalizedFactors hf).map (mapRingHom σ)
    rwa [map_multiset_prod, coe_mapRingHom] at h2
  obtain ⟨g, hgmem, hgdvd⟩ := hq.exists_mem_multiset_dvd (hdvd.trans h1.symm.dvd)
  obtain ⟨p₀, hp₀, rfl⟩ := Multiset.mem_map.mp hgmem
  exact ⟨⟨p₀, (mem_normalizedFactors_iff hf).mp hp₀⟩, hgdvd⟩

end Factors

end Polynomial

namespace AdjoinRoot

variable {K : Type*} [Field K] {f : K[X]}

instance instFactIrreducible (p : f.Factors) : Fact (Irreducible (p : K[X])) := ⟨p.irreducible⟩

instance instFiniteDimensional (p : f.Factors) : FiniteDimensional K (AdjoinRoot (p : K[X])) :=
  (powerBasis p.irreducible.ne_zero).finite

instance instNumberField [NumberField K] (p : f.Factors) :
    NumberField (AdjoinRoot (p : K[X])) :=
  .of_module_finite K _

theorem finrank_eq_natDegree (hf : f ≠ 0) : Module.finrank K (AdjoinRoot f) = f.natDegree := by
  rw [(powerBasis hf).finrank, powerBasis_dim]

lemma minpoly_root_factor (p : f.Factors) : minpoly K (root (p : K[X])) = (p : K[X]) := by
  rw [minpoly_root p.irreducible.ne_zero, p.monic.leadingCoeff, inv_one, map_one, mul_one]

theorem discr_powerBasis_eq_discr [Fact (Irreducible f)] [Algebra.IsSeparable K (AdjoinRoot f)]
    (hf : f.Monic) (hd : f.derivative.natDegree = f.natDegree - 1) :
    Algebra.discr K (powerBasis hf.ne_zero).basis = f.discr := by
  have : Module.Finite K (AdjoinRoot f) := (powerBasis hf.ne_zero).finite
  rw [Algebra.discr_powerBasis_eq_norm, (powerBasis hf.ne_zero).finrank, powerBasis_dim,
    powerBasis_gen, minpoly_root hf.ne_zero, hf.leadingCoeff, inv_one, map_one, mul_one,
    aeval_eq, norm_mk_eq_resultant hf, hd, resultant_deriv (Fact.out : Irreducible f).degree_pos,
    hf.leadingCoeff, mul_one, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

open IntermediateField in

lemma isSeparable_of_separable (hf : f.Separable) (p : f.Factors) :
    Algebra.IsSeparable K (AdjoinRoot (p : K[X])) := by
  have hsep : IsSeparable K (root (p : K[X])) := by
    rw [IsSeparable, minpoly_root_factor p]
    exact p.separable hf
  have htop : K⟮root (p : K[X])⟯ = ⊤ :=
    adjoin_eq_top_of_algebra (F := K) (S := {root (p : K[X])}) adjoinRoot_eq_top
  have h := (isSeparable_adjoin_simple_iff_isSeparable K (AdjoinRoot (p : K[X]))).2 hsep
  rw [htop] at h
  exact (isSeparable_top (F := K) (E := AdjoinRoot (p : K[X]))).mp h

noncomputable def equivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) :
    AdjoinRoot f ≃ₐ[K] ((p : f.Factors) → AdjoinRoot (p : K[X])) :=
  have : Finite f.Factors := Factors.finite hf
  AlgEquiv.ofRingEquiv (f :=
    (Ideal.quotEquivOfEq (Factors.span_eq_iInf_span hf hsq)).trans <|
      Ideal.quotientInfRingEquivPiQuotient _ fun _ _ hpq ↦ Factors.isCoprime_span hpq)
    fun _ ↦ rfl

@[simp]
lemma equivPiFactors_mk (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    equivPiFactors hf hsq (mk f q) p = mk (p : K[X]) q :=
  rfl

noncomputable def projFactor (hf : f ≠ 0) (hsq : Squarefree f) (p : f.Factors) :
    AdjoinRoot f →+* AdjoinRoot (p : K[X]) :=
  (Pi.evalRingHom _ p).comp (equivPiFactors hf hsq).toRingEquiv.toRingHom

@[simp]
lemma projFactor_mk (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    projFactor hf hsq p (mk f q) = mk (p : K[X]) q :=
  rfl

noncomputable def modPowEquivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) :
    Units.modPow (AdjoinRoot f) n ≃*
      ((p : f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) n) :=
  (Units.modPow.congr (equivPiFactors hf hsq).toMulEquiv n).trans <|
    Units.modPow.piEquiv (fun p : f.Factors ↦ AdjoinRoot (p : K[X])) n

@[simp]
lemma modPowEquivPiFactors_unit (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) {a : AdjoinRoot f}
    (ha : IsUnit a) (p : f.Factors) :
    modPowEquivPiFactors hf hsq n (ha.unit : Units.modPow (AdjoinRoot f) n) p =
      ((ha.map (projFactor hf hsq p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) n) := by
  simp only [modPowEquivPiFactors, MulEquiv.trans_apply, Units.modPow.congr,
    QuotientGroup.congrRangePowMonoidHom, QuotientGroup.congr_mk, Units.modPow.piEquiv,
    QuotientGroup.mulEquivPiModRangePowMonoidHom_apply]
  exact congrArg _ (Units.ext rfl)

@[simp]
lemma modPowEquivPiFactors_mk (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ)
    (u : (AdjoinRoot f)ˣ) (p : f.Factors) :
    modPowEquivPiFactors hf hsq n (QuotientGroup.mk u) p =
      QuotientGroup.mk (Units.map (projFactor hf hsq p).toMonoidHom u) := by
  have h := modPowEquivPiFactors_unit hf hsq n u.isUnit p
  rw [show u.isUnit.unit = u from Units.ext rfl] at h
  exact h.trans (congrArg QuotientGroup.mk (Units.ext rfl))

lemma modPow_mk_eq_one_iff_forall_factors (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ)
    (u : (AdjoinRoot f)ˣ) :
    (QuotientGroup.mk u : Units.modPow (AdjoinRoot f) n) = 1 ↔
      ∀ p : f.Factors,
        (QuotientGroup.mk (Units.map (projFactor hf hsq p).toMonoidHom u) :
          Units.modPow (AdjoinRoot (p : K[X])) n) = 1 := by
  rw [← map_eq_one_iff (modPowEquivPiFactors hf hsq n) (modPowEquivPiFactors hf hsq n).injective,
    funext_iff]
  exact forall_congr' fun p ↦ by rw [modPowEquivPiFactors_mk, Pi.one_apply]

theorem norm_eq_prod_norm_projFactor [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f)
    (a : AdjoinRoot f) :
    Algebra.norm K a = ∏ p : f.Factors, Algebra.norm K (projFactor hf hsq p a) := by
  rw [← Algebra.norm_eq_of_algEquiv (equivPiFactors hf hsq) a, Algebra.norm_pi]
  rfl

lemma norm_projFactor_mk_C_sub_X (hf : f ≠ 0) (hsq : Squarefree f) (p : f.Factors) (x : K) :
    Algebra.norm K (projFactor hf hsq p (mk f (C x - X))) = (p : K[X]).eval x := by
  have hd : (C x - X).natDegree = 1 := by compute_degree!
  rw [projFactor_mk, norm_mk_eq_resultant p.monic, hd, resultant_C_sub_X _ _ _ le_rfl]

end AdjoinRoot

end EtaleDecomposition

section NumberField

open NumberField

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

instance Rat.instIsPrincipalIdealRingRingOfIntegers : IsPrincipalIdealRing (𝓞 ℚ) :=
  .of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) Rat.ringOfIntegersEquiv.symm.surjective

theorem isIntegralClosure_int_integralClosure :
    IsIntegralClosure (integralClosure (𝓞 K) L) ℤ L := by
  refine ⟨Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · exact ⟨⟨x, IsIntegral.tower_top (A := 𝓞 K) hx⟩, rfl⟩
  · have hyint : IsIntegral (𝓞 K) (y : L) := y.2
    have := isIntegral_trans (R := ℤ) (y : L) hyint
    rwa [show (y : L) = x from hy] at this

variable [NumberField K] [FiniteDimensional K L]

theorem NumberField.finite_classGroup_integralClosure :
    Finite (ClassGroup (integralClosure (𝓞 K) L)) := by
  have : NumberField L := .of_module_finite K L
  have := isIntegralClosure_int_integralClosure K L
  have := ClassGroup.fintypeOfAdmissibleOfFinite ℚ L
    (S := integralClosure (𝓞 K) L) AbsoluteValue.absIsAdmissible
  exact Finite.of_fintype _

theorem NumberField.fg_units_integralClosure :
    Group.FG (integralClosure (𝓞 K) L)ˣ := by
  have : NumberField L := .of_module_finite K L
  have e : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] (𝓞 L) :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)
  have : Group.FG (𝓞 L)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  exact Group.fg_of_surjective
    (f := (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).toMonoidHom)
    (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).surjective

theorem NumberField.subsingleton_classGroup_integralClosure (h : IsPrincipalIdealRing (𝓞 L)) :
    Subsingleton (ClassGroup (integralClosure (𝓞 K) L)) := by
  have : NumberField L := .of_module_finite K L
  have e : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] 𝓞 L :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)
  have : IsPrincipalIdealRing (integralClosure (𝓞 K) L) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingEquiv.toRingHom e.symm.surjective
  exact Fintype.card_le_one_iff_subsingleton.mp card_classGroup_eq_one.le

theorem NumberField.finrank_additive_units_integralClosure :
    Module.finrank ℤ (Additive (integralClosure (𝓞 K) L)ˣ) =
      Module.finrank ℤ (Additive (𝓞 L)ˣ) := by
  have : NumberField L := .of_module_finite K L
  have e : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] 𝓞 L :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)
  exact (MulEquiv.toAdditive
    (Units.mapEquiv e.toRingEquiv.toMulEquiv)).toIntLinearEquiv.finrank_eq

end NumberField

section Discriminant

open NumberField Module

variable {K : Type*} [Field K] [NumberField K]

theorem NumberField.exists_eq_discr_mul_sq (pb : PowerBasis ℚ K)
    (hpb : IsIntegral ℤ pb.gen) {d : ℤ} (hd : Algebra.discr ℚ pb.basis = (d : ℚ)) :
    ∃ q : ℤ, d = discr K * q ^ 2 := by
  let b := (integralBasis K).reindex ((integralBasis K).indexEquiv pb.basis)
  have hP (i j : Fin pb.dim) : IsIntegral ℤ (b.toMatrix pb.basis i j) := by
    have hint : IsIntegral ℤ (pb.basis j) := by rw [pb.coe_basis]; exact hpb.pow _
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply,
      ← IsIntegralClosure.algebraMap_mk' (𝓞 K) (pb.basis j) hint, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hP)
  rw [eq_intCast (algebraMap ℤ ℚ)] at hq
  have key : Algebra.discr ℚ pb.basis = (b.toMatrix pb.basis).det ^ 2 * Algebra.discr ℚ b := by
    nth_rw 1 [← b.toMatrix_map_vecMul pb.basis]
    rw [Algebra.discr_of_matrix_vecMul]
  have hb : Algebra.discr ℚ ⇑b = (discr K : ℚ) := by
    rw [Basis.coe_reindex, Algebra.discr_reindex, ← coe_discr]
  refine ⟨q, ?_⟩
  have h : (d : ℚ) = ((discr K * q ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [← hd, key, hb, ← hq]
    ring
  exact_mod_cast h

theorem RingOfIntegers.finrank_additive_units_of_discr_neg (h3 : finrank ℚ K = 3)
    (hd : discr K < 0) : finrank ℤ (Additive (𝓞 K)ˣ) = 1 := by
  have hsign := sign_discr K
  rw [Int.sign_eq_neg_one_of_neg hd] at hsign
  have hodd : Odd (InfinitePlace.nrComplexPlaces K) := by
    by_contra hc
    rw [(Nat.not_odd_iff_even.mp hc).neg_one_pow] at hsign
    norm_num at hsign
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [h3] at h2
  rw [Units.finrank_eq]
  simp only [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  obtain ⟨k, hk⟩ := hodd
  lia

theorem RingOfIntegers.finrank_additive_units_of_discr_pos (h3 : finrank ℚ K = 3)
    (hd : 0 < discr K) : finrank ℤ (Additive (𝓞 K)ˣ) = 2 := by
  have hsign := sign_discr K
  rw [Int.sign_eq_one_of_pos hd] at hsign
  have heven : Even (InfinitePlace.nrComplexPlaces K) := by
    by_contra hc
    rw [(Nat.not_even_iff_odd.mp hc).neg_one_pow] at hsign
    norm_num at hsign
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [h3] at h2
  rw [Units.finrank_eq]
  simp only [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  obtain ⟨k, hk⟩ := heven
  lia

theorem RingOfIntegers.isPrincipalIdealRing_of_finrank_eq_three_of_abs_discr_le
    (h3 : finrank ℚ K = 3) (hd : |discr K| ≤ 49) : IsPrincipalIdealRing (𝓞 K) := by
  refine isPrincipalIdealRing_of_abs_discr_lt ?_
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [h3] at h2
  have hd' : (|discr K| : ℝ) ≤ 49 := by exact_mod_cast hd
  have hpi := Real.pi_gt_d4
  set s := InfinitePlace.nrComplexPlaces K
  have hs : s ≤ 1 := by lia
  rw [h3]
  interval_cases s <;> norm_num <;> nlinarith

end Discriminant

end

-- GlueStollFractionalIdeal

section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Classical

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace FractionalIdeal

section PrincipalIdeal

variable [IsDomain R]

lemma spanSingleton_eq_one_iff {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]

lemma toPrincipalIdeal_eq_one_iff (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, spanSingleton_eq_one_iff u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩

lemma _root_.ClassGroup.mk_eq_one_iff_exists {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h ↦ Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩

@[simp]
lemma _root_.ClassGroup.mk_toPrincipalIdeal (x : Kˣ) :
    ClassGroup.mk K (toPrincipalIdeal R K x) = 1 :=
  ClassGroup.mk_eq_one_iff_exists.mpr ⟨x, rfl⟩

end PrincipalIdeal

variable [IsDedekindDomain R]

theorem prod_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ count K v I = I := by
  obtain ⟨a, J, ha, haJ⟩ := exists_eq_spanSingleton_mul I
  simp_rw [fun v ↦ count_well_defined K v hI haJ]
  exact finprod_heightOneSpectrum_factorization hI haJ

noncomputable def unitOfPrime (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

@[simp] lemma coe_unitOfPrime (v : HeightOneSpectrum R) :
    ((unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = v.asIdeal := rfl

noncomputable def toFinsupp (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ count K v (I : FractionalIdeal R⁰ K)) (by
    have := finite_factors (I : FractionalIdeal R⁰ K)
    simpa [Function.support, Filter.eventually_cofinite] using this)

@[simp] lemma toFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    toFinsupp I v = count K v (I : FractionalIdeal R⁰ K) := rfl

noncomputable def ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) : (FractionalIdeal R⁰ K)ˣ :=
  g.prod (fun v e ↦ unitOfPrime v ^ e)

lemma coe_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) :
    ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = g.prod (fun v e ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
  rw [ofFinsupp, ← Units.coeHom_apply, map_finsuppProd]
  simp [Units.coeHom]

lemma count_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) (v : HeightOneSpectrum R) :
    count K v ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = g v := by
  rw [coe_ofFinsupp, count_finsuppProd]

lemma count_injective {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  apply Units.ext
  rw [← prod_count (Units.ne_zero I), ← prod_count (Units.ne_zero J)]
  exact finprod_congr fun v ↦ by rw [h v]

noncomputable def factorization :
    (FractionalIdeal R⁰ K)ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ) where
  toFun I := Multiplicative.ofAdd (toFinsupp I)
  invFun g := ofFinsupp (Multiplicative.toAdd g)
  left_inv I := count_injective fun v ↦ by rw [count_ofFinsupp]; rfl
  right_inv g := by
    apply Multiplicative.toAdd.injective
    ext
    simp only [toAdd_ofAdd, toFinsupp_apply, count_ofFinsupp]
  map_mul' I J := by
    apply Multiplicative.toAdd.injective
    ext v
    simp only [toAdd_ofAdd, Finsupp.coe_add, Pi.add_apply, toFinsupp_apply, Units.val_mul,
      toAdd_mul]
    exact count_mul K v (Units.ne_zero I) (Units.ne_zero J)

@[simp] lemma factorization_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    Multiplicative.toAdd (factorization I) v = count K v (I : FractionalIdeal R⁰ K) := rfl

lemma ofFinsupp_single (v : HeightOneSpectrum R) (m : ℤ) :
    (ofFinsupp (Finsupp.single v m) : (FractionalIdeal R⁰ K)ˣ) = unitOfPrime v ^ m := by
  rw [ofFinsupp, Finsupp.prod_single_index (zpow_zero _)]

@[simp]
lemma factorization_unitOfPrime (v : HeightOneSpectrum R) :
    factorization (unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) =
      Multiplicative.ofAdd (Finsupp.single v 1) := by
  apply Multiplicative.toAdd.injective
  ext w
  rw [toAdd_ofAdd, factorization_apply, coe_unitOfPrime, Finsupp.single_apply,
    count_maximal K w v]

lemma pow_left_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective fun I : (FractionalIdeal R⁰ K)ˣ ↦ I ^ n := by
  intro I J h
  have h2 := congrArg (Multiplicative.toAdd <| factorization ·) h
  simp only [map_pow, toAdd_pow] at h2
  refine factorization.injective (Multiplicative.toAdd.injective (Finsupp.ext fun v ↦ ?_))
  have := congrArg (· v) h2
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) this

noncomputable def _root_.IsDedekindDomain.HeightOneSpectrum.classGroupMk
    (v : HeightOneSpectrum R) : ClassGroup R :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

lemma _root_.IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_one_iff
    (v : HeightOneSpectrum R) : v.classGroupMk = 1 ↔ v.asIdeal.IsPrincipal :=
  ClassGroup.mk0_eq_one_iff _

lemma _root_.IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk_unitOfPrime (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
    v.classGroupMk = ClassGroup.mk K (unitOfPrime v) := by
  rw [HeightOneSpectrum.classGroupMk, ← ClassGroup.mk_mk0 K]
  exact congrArg _ (Units.ext rfl)

lemma _root_.IsDedekindDomain.HeightOneSpectrum.exists_pow_eq_span [Finite (ClassGroup R)]
    (v : HeightOneSpectrum R) :
    ∃ (n : ℕ) (π : R), 0 < n ∧ π ≠ 0 ∧ v.asIdeal ^ n = Ideal.span {π} := by
  set m := orderOf v.classGroupMk with hm
  refine ⟨m, ?_⟩
  have h1 : v.classGroupMk ^ m = 1 := pow_orderOf_eq_one _
  have hpow : (⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ : (Ideal R)⁰) ^ m =
      ⟨v.asIdeal ^ m, pow_mem (mem_nonZeroDivisors_of_ne_zero v.ne_bot) m⟩ :=
    Subtype.ext (SubmonoidClass.coe_pow _ m)
  rw [HeightOneSpectrum.classGroupMk, ← map_pow, hpow] at h1
  obtain ⟨π, hπ⟩ := (ClassGroup.mk0_eq_one_iff _).mp h1
  rw [Ideal.submodule_span_eq] at hπ
  refine ⟨π, by rw [hm]; exact orderOf_pos _, ?_, hπ⟩
  rintro rfl
  exact pow_ne_zero _ v.ne_bot (hπ.trans (by simp))

lemma mk_mem_closure_of_count_eq_zero {T : Set (HeightOneSpectrum R)}
    {I : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v ∉ T, count K v (I : FractionalIdeal R⁰ K) = 0) :
    ClassGroup.mk K I ∈ Subgroup.closure (HeightOneSpectrum.classGroupMk '' T) := by
  have hI : I = ofFinsupp (toFinsupp I) := (factorization.left_inv I).symm
  rw [hI, ofFinsupp, map_finsuppProd]
  refine Subgroup.prod_mem _ fun v hv ↦ ?_
  have hvT : v ∈ T := by
    by_contra hvn
    exact Finsupp.mem_support_iff.mp hv (by rw [toFinsupp_apply, h v hvn])
  show ClassGroup.mk K (unitOfPrime v ^ toFinsupp I v) ∈
    Subgroup.closure (HeightOneSpectrum.classGroupMk '' T)
  rw [map_zpow, ← v.classGroupMk_eq_mk_unitOfPrime K]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_image_of_mem _ hvT)) _

lemma mk0_mem_closure_of_count_eq {T : Set (HeightOneSpectrum R)} {J : (Ideal R)⁰} {x : Kˣ}
    (h : ∀ v ∉ T, count K v ((J : Ideal R) : FractionalIdeal R⁰ K) =
      count K v (spanSingleton R⁰ (x : K))) :
    ClassGroup.mk0 J ∈ Subgroup.closure (HeightOneSpectrum.classGroupMk '' T) := by
  have hmk : ClassGroup.mk0 J =
      ClassGroup.mk K (FractionalIdeal.mk0 K J * (toPrincipalIdeal R K x)⁻¹) := by
    rw [map_mul, map_inv, ClassGroup.mk_toPrincipalIdeal, inv_one, mul_one, ClassGroup.mk_mk0]
  rw [hmk]
  refine mk_mem_closure_of_count_eq_zero fun v hv ↦ ?_
  rw [Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
    Units.val_inv_eq_inv_val, count_inv, FractionalIdeal.coe_mk0, coe_toPrincipalIdeal, h v hv]
  exact add_neg_cancel _

theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (- count K v (spanSingleton R⁰ x)) := by
  have key (r : R) (hr : r ≠ 0) : v.valuation K (algebraMap R K r) =
      WithZero.exp (- count K v (spanSingleton R⁰ (algebraMap R K r))) := by
    rw [valuation_of_algebraMap, intValuation_apply, v.intValuationDef_if_neg hr,
      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hsa : spanSingleton R⁰ (algebraMap R K a) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hsb : spanSingleton R⁰ (algebraMap R K (b:R)) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hcount : count K v (spanSingleton R⁰ (algebraMap R K a / algebraMap R K (b:R))) =
      count K v (spanSingleton R⁰ (algebraMap R K a)) -
        count K v (spanSingleton R⁰ (algebraMap R K (b:R))) := by
    rw [← spanSingleton_div_spanSingleton, div_eq_mul_inv, count_mul K v hsa (inv_ne_zero hsb),
      count_inv, sub_eq_add_neg]
  rw [map_div₀, key a ha0, key (b:R) hb0, hcount, div_eq_mul_inv, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  ring

theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      - count K v (spanSingleton R⁰ (x : K)) := by
  have h : (v.valuationOfNeZero x : WithZero (Multiplicative ℤ)) =
      WithZero.exp (- count K v (spanSingleton R⁰ (x : K))) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, valuation_eq_exp_neg_count v x.ne_zero]
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  rw [h, toAdd_ofAdd]

section NthRoot

variable (R K)

def nDivisible (n : ℕ) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {I | ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)}
  one_mem' v := by rw [Units.val_one, count_one]; exact dvd_zero _
  mul_mem' {I J} hI hJ v := by
    rw [Units.val_mul, count_mul K v (Units.ne_zero I) (Units.ne_zero J)]
    exact dvd_add (hI v) (hJ v)
  inv_mem' {I} hI v := by
    rw [Units.val_inv_eq_inv_val, count_inv]; exact (hI v).neg_right

variable {R K} in
lemma mem_nDivisible {n : ℕ} {I : (FractionalIdeal R⁰ K)ˣ} :
    I ∈ nDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K) :=
  Iff.rfl

noncomputable def nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) : (FractionalIdeal R⁰ K)ˣ :=
  ofFinsupp (Finsupp.mapRange (· / (n:ℤ)) (by simp) (toFinsupp I))

lemma count_nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    count K v (nthRootFun R K n I : FractionalIdeal R⁰ K) =
      count K v (I : FractionalIdeal R⁰ K) / n := by
  rw [nthRootFun, count_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]

noncomputable def nthRootHom (n : ℕ) : nDivisible R K n →* (FractionalIdeal R⁰ K)ˣ where
  toFun I := nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ)
  map_one' := count_injective fun v ↦ by
    simp only [count_nthRootFun, Subgroup.coe_one, Units.val_one, count_one, Int.zero_ediv]
  map_mul' I J := count_injective fun v ↦ by
    rw [count_nthRootFun, Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      count_nthRootFun, count_nthRootFun, Subgroup.coe_mul, Units.val_mul,
      count_mul K v (Units.ne_zero _) (Units.ne_zero _), Int.add_ediv_of_dvd_left (I.2 v)]

variable {R K} in
@[simp] lemma nthRootHom_apply (n : ℕ) (I : nDivisible R K n) :
    nthRootHom R K n I = nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ) := rfl

lemma nthRootHom_pow (n : ℕ) (I : nDivisible R K n) :
    (nthRootHom R K n I) ^ n = (I : (FractionalIdeal R⁰ K)ˣ) := by
  apply count_injective
  intro v
  rw [Units.val_pow_eq_pow_val, count_pow, nthRootHom_apply,
    count_nthRootFun, Int.mul_ediv_cancel' (I.2 v)]

lemma exists_pow_eq (n : ℕ) {I : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)) :
    ∃ J : (FractionalIdeal R⁰ K)ˣ, J ^ n = I :=
  ⟨nthRootHom R K n ⟨I, h⟩, nthRootHom_pow R K n ⟨I, h⟩⟩

end NthRoot

section NthRootClass

variable (R K)

def unitsNDivisible (n : ℕ) : Subgroup Kˣ :=
  Subgroup.comap (toPrincipalIdeal R K) (nDivisible R K n)

variable {R K} in
lemma mem_unitsNDivisible {n : ℕ} {u : Kˣ} :
    u ∈ unitsNDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (spanSingleton R⁰ (u : K)) := by
  rw [unitsNDivisible, Subgroup.mem_comap, mem_nDivisible]
  simp only [coe_toPrincipalIdeal]

def unitsNDivisibleToNDivisible (n : ℕ) :
    unitsNDivisible R K n →* nDivisible R K n :=
  (toPrincipalIdeal R K).restrict fun _ hx ↦ hx

@[simp] lemma coe_unitsNDivisibleToNDivisible (n : ℕ) (u : unitsNDivisible R K n) :
    (unitsNDivisibleToNDivisible R K n u : (FractionalIdeal R⁰ K)ˣ) =
      toPrincipalIdeal R K (u : Kˣ) := rfl

noncomputable def nthRootClass (n : ℕ) : unitsNDivisible R K n →* ClassGroup R :=
  (ClassGroup.mk K).comp ((nthRootHom R K n).comp (unitsNDivisibleToNDivisible R K n))

@[simp]
lemma nthRootClass_apply (n : ℕ) (u : unitsNDivisible R K n) :
    nthRootClass R K n u =
      ClassGroup.mk K (nthRootHom R K n (unitsNDivisibleToNDivisible R K n u)) :=
  rfl

lemma nthRootClass_eq_one_iff {n : ℕ} (hn : n ≠ 0) (u : unitsNDivisible R K n) :
    nthRootClass R K n u = 1 ↔
      ∃ (a : Rˣ) (w : Kˣ), Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ) := by
  rw [nthRootClass_apply, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · intro ⟨w, hw⟩

    have hpow : toPrincipalIdeal R K (w ^ n) = toPrincipalIdeal R K (u : Kˣ) := by
      rw [map_pow, hw, nthRootHom_pow, coe_unitsNDivisibleToNDivisible]
    have h1 : toPrincipalIdeal R K ((u : Kˣ) * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, hpow, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (toPrincipalIdeal_eq_one_iff _).mp h1
    exact ⟨a, w, by rw [ha]; group⟩
  · intro ⟨a, w, hw⟩

    refine ⟨w, count_injective fun v ↦ ?_⟩
    have hcu : count K v ((toPrincipalIdeal R K (u : Kˣ) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = n * count K v
          ((toPrincipalIdeal R K w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
      rw [← hw, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        count_mul K v (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), count_pow,
        (toPrincipalIdeal_eq_one_iff _).mpr ⟨a, rfl⟩, Units.val_one, count_one, zero_add]
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcu,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

end NthRootClass

end FractionalIdeal

end

-- GlueStollSIntegers

section
open IsDedekindDomain FractionalIdeal

open scoped nonZeroDivisors Classical

section DenomIdeal

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]

abbrev IsDedekindDomain.SInteger.denomIdeal (x : K) : Ideal R := (1 : Submodule R K).colon {x}

lemma IsDedekindDomain.SInteger.mem_denomIdeal_iff {x : K} {r : R} :
    r ∈ denomIdeal K x ↔ ∃ s : R, algebraMap R K r * x = algebraMap R K s := by
  rw [Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one]
  exact exists_congr fun s ↦ eq_comm

end DenomIdeal

namespace IsDedekindDomain.SInteger

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

lemma mem_integer_iff {x : K} : x ∈ S.integer K ↔ ∀ v ∉ S, v.valuation K x ≤ 1 := Iff.rfl

lemma toSubring_le_valuationSubring {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (S.integer K).toSubring ≤ (v.valuation K).valuationSubring.toSubring :=
  fun _ hx ↦ hx v hv

example : IsFractionRing (S.integer K) K := inferInstance

instance isIntegrallyClosed : IsIntegrallyClosed (S.integer K) := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  refine ⟨⟨x, fun v hv ↦ ?_⟩, rfl⟩

  set V := (v.valuation K).valuationSubring with hV
  let _ : Algebra (S.integer K) V :=
    (Subring.inclusion (toSubring_le_valuationSubring K S hv)).toAlgebra
  have _ : IsScalarTower (S.integer K) V K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance (hx.tower_top (A := V))
  rw [← hy]
  exact y.property

lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)

lemma mem_integer_of_mem_inv {v : HeightOneSpectrum R} (hv : v ∈ S) {y : K}
    (hy : y ∈ (v.asIdeal : FractionalIdeal R⁰ K)⁻¹) : y ∈ S.integer K := by
  intro w hw
  obtain ⟨a, ha, haw⟩ := exists_mem_notMem (show w ≠ v by rintro rfl; exact hw hv)
  have h1 : y * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hy _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp h1
  have h2 : w.valuation K (y * algebraMap R K a) ≤ 1 := hr ▸ w.valuation_le_one r
  rwa [map_mul, w.valuation_eq_one_iff_notMem.mpr haw, mul_one] at h2

lemma map_asIdeal_eq_top {v : HeightOneSpectrum R} (hv : v ∈ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal = ⊤ := by
  set A := S.integer K with hA
  set M := Ideal.map (algebraMap R A) v.asIdeal with hM

  have h1 : (1 : K) ∈
      (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹ := by
    rw [FractionalIdeal.coe_ideal_mul_inv _ v.ne_bot]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at h1

  refine Ideal.eq_top_iff_one M |>.mpr ?_
  suffices H : ∀ x ∈ (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹,
      ∃ hx : x ∈ A, (⟨x, hx⟩ : A) ∈ M by
    obtain ⟨hx, hx'⟩ := H 1 (by rwa [← FractionalIdeal.coe_mul, FractionalIdeal.mem_coe] at h1)
    exact (show (⟨1, hx⟩ : A) = 1 from rfl) ▸ hx'
  intro x hx
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at hx
  refine Submodule.mul_induction_on hx (fun a ha y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · obtain ⟨a, ha', rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp
      ((FractionalIdeal.mem_coe (I := (v.asIdeal : FractionalIdeal R⁰ K))).mpr ha)
    have hyA : y ∈ A := mem_integer_of_mem_inv K S hv
      ((FractionalIdeal.mem_coe (I := (v.asIdeal : FractionalIdeal R⁰ K)⁻¹)).mpr hy)
    have haA : algebraMap R K a ∈ A := A.algebraMap_mem a
    refine ⟨mul_mem haA hyA, ?_⟩
    have he : (⟨algebraMap R K a * y, mul_mem haA hyA⟩ : A) = algebraMap R A a * ⟨y, hyA⟩ := rfl
    rw [he]
    exact Ideal.mul_mem_right _ M (Ideal.mem_map_of_mem _ ha')
  · obtain ⟨hx, hx'⟩ := hx
    obtain ⟨hy, hy'⟩ := hy
    exact ⟨add_mem hx hy, add_mem hx' hy'⟩

lemma denomIdeal_not_le {x : K} (hx : x ∈ S.integer K) {w : HeightOneSpectrum R} (hw : w ∉ S) :
    ¬ denomIdeal K x ≤ w.asIdeal := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x (hx w hw)
  refine fun hle ↦ d.property (hle ?_)
  rw [mem_denomIdeal_iff]
  exact ⟨n, by rw [mul_comm]; exact hnd⟩

lemma denomIdeal_ne_bot (x : K) : denomIdeal K x ≠ (⊥ : Ideal R) := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj R⁰ x
  refine fun h0 ↦ nonZeroDivisors.ne_zero hb ?_
  have : b ∈ denomIdeal K x := by rw [mem_denomIdeal_iff]; exact ⟨a, by rw [mul_comm]; exact hab⟩
  simpa [h0] using this

lemma map_denomIdeal_eq_top {x : K} (hx : x ∈ S.integer K) :
    Ideal.map (algebraMap R (S.integer K)) (denomIdeal K x) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have h𝔭le : denomIdeal K x ≤ M.comap (algebraMap R (S.integer K)) :=
    (Ideal.le_comap_map).trans (Ideal.comap_mono hle)
  have h𝔭ne : M.comap (algebraMap R (S.integer K)) ≠ ⊥ :=
    fun h0 ↦ denomIdeal_ne_bot K x (le_bot_iff.mp (h0 ▸ h𝔭le))
  have hprime : (M.comap (algebraMap R (S.integer K))).IsPrime := hM.isPrime.comap _
  have hwS : (⟨_, hprime, h𝔭ne⟩ : HeightOneSpectrum R) ∈ S :=
    by_contra fun hwn ↦ denomIdeal_not_le K S hx hwn h𝔭le
  have htop := map_asIdeal_eq_top K S hwS
  exact hM.ne_top (top_le_iff.mp (htop.ge.trans Ideal.map_comap_le))

theorem map_comap_eq (I : Ideal (S.integer K)) :
    Ideal.map (algebraMap R (S.integer K)) (I.comap (algebraMap R (S.integer K))) = I := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  set f := algebraMap R (S.integer K) with hf
  set J' := Ideal.map f (I.comap f) with hJ'
  have coeval (r : R) : ((f r : S.integer K) : K) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R (S.integer K) K]; rfl

  have key (d : R) (hd : d ∈ denomIdeal K (x : K)) : f d * x ∈ J' := by
    rw [mem_denomIdeal_iff] at hd
    obtain ⟨s, hs⟩ := hd
    have hfx : f d * x = f s := by
      apply Subtype.val_injective
      rw [Subalgebra.coe_mul, coeval d, coeval s, hs]
    rw [hfx]
    exact Ideal.mem_map_of_mem f (show f s ∈ I from hfx ▸ I.mul_mem_left _ hx)

  let K' : Ideal (S.integer K) :=
    { carrier := {r | r * x ∈ J'}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by simpa [add_mul] using J'.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        simpa only [smul_eq_mul, Set.mem_ofPred_eq, mul_assoc] using J'.mul_mem_left c ha }
  have hsub : Ideal.map f (denomIdeal K (x : K)) ≤ K' := Ideal.map_le_iff_le_comap.mpr key
  have hmtop : Ideal.map f (denomIdeal K (x : K)) = ⊤ := map_denomIdeal_eq_top K S x.property
  have h1 : (1 : S.integer K) * x ∈ J' := hsub (hmtop.ge Submodule.mem_top)
  simpa using h1

instance isNoetherianRing : IsNoetherianRing (S.integer K) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I ↦ ?_
  rw [← map_comap_eq K S I]
  exact Ideal.FG.map (IsNoetherian.noetherian (R := R) (I.comap (algebraMap R (S.integer K))))
    (algebraMap R (S.integer K))

lemma comap_ne_bot {P : Ideal (S.integer K)} (hP : P ≠ ⊥) :
    P.comap (algebraMap R (S.integer K)) ≠ ⊥ := by
  intro h0
  exact hP (by rw [← map_comap_eq K S P, h0, Ideal.map_bot])

instance dimensionLEOne : Ring.DimensionLEOne (S.integer K) := by
  refine ⟨fun {P} hP hPp ↦ ?_⟩
  set f := algebraMap R (S.integer K) with hf

  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hPp.ne_top
  have hcP : P.comap f ≠ ⊥ := comap_ne_bot K S hP
  have hMne : M ≠ ⊥ := fun h ↦ hP (le_bot_iff.mp (h ▸ hPM))
  have hcM : M.comap f ≠ ⊥ := comap_ne_bot K S hMne

  have hcPmax : (P.comap f).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hcP (hPp.comap f)
  have hcMprime : (M.comap f).IsPrime := hM.isPrime.comap f
  have heq : P.comap f = M.comap f :=
    hcPmax.eq_of_le hcMprime.ne_top (Ideal.comap_mono hPM)

  rwa [← map_comap_eq K S P, heq, map_comap_eq K S M]

instance isDedekindDomain : IsDedekindDomain (S.integer K) where

lemma map_asIdeal_ne_top {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊤ := by
  set f := algebraMap R (S.integer K) with hf
  have coeval (r : R) : ((f r : S.integer K) : K) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R (S.integer K) K]; rfl
  let 𝔪 : Ideal (S.integer K) :=
    { carrier := {x | v.valuation K (x : K) < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, Subalgebra.coe_add]
        exact lt_of_le_of_lt ((v.valuation K).map_add _ _) (max_lt ha hb)
      smul_mem' := fun c {a} ha ↦ by
        have hc : v.valuation K (c : K) ≤ 1 := c.property v hv
        rw [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul]
        calc v.valuation K (c : K) * v.valuation K (a : K)
            ≤ 1 * v.valuation K (a : K) := by gcongr
          _ = v.valuation K (a : K) := one_mul _
          _ < 1 := ha }
  have hle : Ideal.map f v.asIdeal ≤ 𝔪 :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      show v.valuation K ((f a : S.integer K) : K) < 1
      rw [coeval]; exact (v.valuation_lt_one_iff_mem a).mpr ha
  intro htop
  have h1 : v.valuation K ((1 : S.integer K) : K) < 1 := le_trans htop.ge hle Submodule.mem_top
  simp at h1

lemma comap_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).comap (algebraMap R (S.integer K)) =
      v.asIdeal := by
  set f := algebraMap R (S.integer K) with hf
  refine (v.isMaximal.eq_of_le ?_ Ideal.le_comap_map).symm
  rw [Ne, Ideal.comap_eq_top_iff]
  exact map_asIdeal_ne_top K S hv

lemma isMaximal_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsMaximal := by
  set f := algebraMap R (S.integer K) with hf
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_asIdeal_ne_top K S hv)
  have hcle : v.asIdeal ≤ M.comap f := (comap_map_asIdeal K S hv).ge.trans (Ideal.comap_mono hle)
  have hceq : M.comap f = v.asIdeal :=
    (v.isMaximal.eq_of_le (hM.isPrime.comap f).ne_top hcle).symm
  rwa [← map_comap_eq K S M, hceq] at hM

lemma map_asIdeal_ne_bot {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊥ := by
  intro h
  refine v.ne_bot ?_
  rw [← comap_map_asIdeal K S hv, h,
    Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (S.integer K))]

noncomputable def primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.map (algebraMap R (S.integer K)) v.asIdeal
  isPrime := (isMaximal_map_asIdeal K S hv).isPrime
  ne_bot := map_asIdeal_ne_bot K S hv

@[simp] lemma primeOfNotMem_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (primeOfNotMem K S hv).asIdeal = Ideal.map (algebraMap R (S.integer K)) v.asIdeal :=
  rfl

noncomputable def primeBelow (P : HeightOneSpectrum (S.integer K)) : HeightOneSpectrum R where
  asIdeal := P.asIdeal.comap (algebraMap R (S.integer K))
  isPrime := P.isPrime.comap _
  ne_bot := comap_ne_bot K S P.ne_bot

@[simp] lemma primeBelow_asIdeal (P : HeightOneSpectrum (S.integer K)) :
    (primeBelow K S P).asIdeal = P.asIdeal.comap (algebraMap R (S.integer K)) :=
  rfl

lemma primeBelow_notMem (P : HeightOneSpectrum (S.integer K)) : primeBelow K S P ∉ S := by
  intro hv
  have h1 := map_asIdeal_eq_top K S hv
  rw [primeBelow_asIdeal, map_comap_eq] at h1
  exact P.isPrime.ne_top h1

noncomputable def heightOneSpectrumEquiv :
    {v : HeightOneSpectrum R // v ∉ S} ≃ HeightOneSpectrum (S.integer K) where
  toFun v := primeOfNotMem K S v.property
  invFun P := ⟨primeBelow K S P, primeBelow_notMem K S P⟩
  left_inv v := Subtype.ext <| HeightOneSpectrum.ext <| comap_map_asIdeal K S v.property
  right_inv P := HeightOneSpectrum.ext <| map_comap_eq K S P.asIdeal

@[simp] lemma heightOneSpectrumEquiv_apply (v : {v : HeightOneSpectrum R // v ∉ S}) :
    heightOneSpectrumEquiv K S v = primeOfNotMem K S v.property :=
  rfl

@[simp] lemma heightOneSpectrumEquiv_symm_apply (P : HeightOneSpectrum (S.integer K)) :
    ((heightOneSpectrumEquiv K S).symm P : HeightOneSpectrum R) = primeBelow K S P :=
  rfl

lemma comap_map_pow {v : HeightOneSpectrum R} (hv : v ∉ S) (n : ℕ) :
    (Ideal.map (algebraMap R (S.integer K)) (v.asIdeal ^ n)).comap
        (algebraMap R (S.integer K)) = v.asIdeal ^ n := by
  set f := algebraMap R (S.integer K) with hf
  have hP0 : Ideal.map f v.asIdeal ≠ 0 := map_asIdeal_ne_bot K S hv
  have hPnu : ¬ IsUnit (Ideal.map f v.asIdeal) :=
    fun h ↦ map_asIdeal_ne_top K S hv (Ideal.isUnit_iff.mp h)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hdvd : (Ideal.map f (v.asIdeal ^ n)).comap f ∣ v.asIdeal ^ n :=
    Ideal.dvd_iff_le.mpr Ideal.le_comap_map
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow v.prime n).mp hdvd
  rw [associated_iff_eq] at hassoc
  have hmapQ : Ideal.map f ((Ideal.map f (v.asIdeal ^ n)).comap f) =
      Ideal.map f (v.asIdeal ^ n) := map_comap_eq K S _
  rw [hassoc, Ideal.map_pow, Ideal.map_pow] at hmapQ
  rw [hassoc, (pow_inj_of_not_isUnit hPnu hP0).mp hmapQ]

lemma intValuationDef_map {v : HeightOneSpectrum R} (hv : v ∉ S) (a : R) :
    (primeOfNotMem K S hv).intValuationDef (algebraMap R (S.integer K) a) =
      v.intValuationDef a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hfa : algebraMap R (S.integer K) a ≠ 0 := fun h ↦ ha
    (FaithfulSMul.algebraMap_injective R (S.integer K)
      (h.trans (map_zero (algebraMap R (S.integer K))).symm))
  have hmem (k : ℕ) : a ∈ v.asIdeal ^ k ↔
      algebraMap R (S.integer K) a ∈ (primeOfNotMem K S hv).asIdeal ^ k := by
    rw [primeOfNotMem_asIdeal, ← Ideal.map_pow, ← Ideal.mem_comap, comap_map_pow K S hv]
  suffices h : Associates.count (Associates.mk (primeOfNotMem K S hv).asIdeal)
        (Associates.mk (Ideal.span {algebraMap R (S.integer K) a})).factors =
      Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {a})).factors by
    rw [v.intValuationDef_if_neg ha, (primeOfNotMem K S hv).intValuationDef_if_neg hfa, h]
  refine Nat.le_antisymm ?_ ?_
  · exact (v.le_count_iff ha _).mpr
      ((hmem _).mpr (((primeOfNotMem K S hv).le_count_iff hfa _).mp le_rfl))
  · exact ((primeOfNotMem K S hv).le_count_iff hfa _).mpr
      ((hmem _).mp ((v.le_count_iff ha _).mp le_rfl))

lemma valuation_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S}) (x : K) :
    (heightOneSpectrumEquiv K S v).valuation K x = (v : HeightOneSpectrum R).valuation K x := by
  have hR (a : R) : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
      (v : HeightOneSpectrum R).valuation K (algebraMap R K a) := by
    have e1 : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
        (primeOfNotMem K S v.property).intValuationDef (algebraMap R (S.integer K) a) := by
      rw [IsScalarTower.algebraMap_apply R (S.integer K) K a,
        HeightOneSpectrum.valuation_of_algebraMap]; rfl
    rw [e1, intValuationDef_map K S v.property a, HeightOneSpectrum.valuation_of_algebraMap]; rfl
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, hR a, hR b]

instance : Module.IsTorsionFree R (S.integer K) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  exact FaithfulSMul.algebraMap_injective R (S.integer K)

lemma extendedHom_surjective :
    Function.Surjective (ClassGroup.extendedHom R (S.integer K)) := by
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : (I : Ideal (S.integer K)) ≠ ⊥ := by
    have := I.2; rwa [mem_nonZeroDivisors_iff_ne_zero] at this
  refine ⟨ClassGroup.mk0 ⟨(I : Ideal (S.integer K)).comap (algebraMap R (S.integer K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr (comap_ne_bot K S hI)⟩, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg _ (Subtype.ext (map_comap_eq K S _))

instance finite_classGroup [Finite (ClassGroup R)] : Finite (ClassGroup (S.integer K)) :=
  .of_surjective _ (extendedHom_surjective K S)

instance subsingleton_classGroup [Subsingleton (ClassGroup R)] :
    Subsingleton (ClassGroup (S.integer K)) :=
  (extendedHom_surjective K S).subsingleton

lemma map_le_map_pow_iff {v : HeightOneSpectrum R} (hv : v ∉ S) (J : Ideal R) (k : ℕ) :
    Ideal.map (algebraMap R (S.integer K)) J ≤ (primeOfNotMem K S hv).asIdeal ^ k ↔
      J ≤ v.asIdeal ^ k := by
  rw [primeOfNotMem_asIdeal, ← Ideal.map_pow]
  exact ⟨fun h ↦ Ideal.le_comap_map.trans ((Ideal.comap_mono h).trans (comap_map_pow K S hv k).le),
    Ideal.map_mono⟩

lemma count_map_coeIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) {J : Ideal R} (hJ : J ≠ ⊥) :
    count K (primeOfNotMem K S hv)
        ((Ideal.map (algebraMap R (S.integer K)) J : Ideal (S.integer K)) :
          FractionalIdeal (S.integer K)⁰ K) =
      count K v (J : FractionalIdeal R⁰ K) := by
  have hmJ := Ideal.map_ne_bot_of_ne_bot (S := S.integer K) hJ
  rw [count_coe K _ hmJ, count_coe K v hJ, Nat.cast_inj]
  refine Nat.le_antisymm
    ((v.le_count_iff_le hJ _).mpr ((map_le_map_pow_iff K S hv J _).mp
      (((primeOfNotMem K S hv).le_count_iff_le hmJ _).mp le_rfl)))
    (((primeOfNotMem K S hv).le_count_iff_le hmJ _).mpr ((map_le_map_pow_iff K S hv J _).mpr
      ((v.le_count_iff_le hJ _).mp le_rfl)))

lemma count_spanSingleton_primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) (x : Kˣ) :
    count K (primeOfNotMem K S hv) (spanSingleton (S.integer K)⁰ (x : K)) =
      count K v (spanSingleton R⁰ (x : K)) := by
  refine neg_injective (WithZero.exp_injective ?_)
  rw [← valuation_eq_exp_neg_count _ x.ne_zero, ← valuation_eq_exp_neg_count v x.ne_zero]
  exact valuation_heightOneSpectrumEquiv K S ⟨v, hv⟩ (x : K)

lemma closure_le_ker_extendedHom :
    Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) ≤
      (ClassGroup.extendedHom R (S.integer K)).ker := by
  rw [Subgroup.closure_le]
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, HeightOneSpectrum.classGroupMk,
    ClassGroup.extendedHom_mk0]
  refine (ClassGroup.mk0_eq_one_iff _).mpr ?_
  show (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsPrincipal
  rw [map_asIdeal_eq_top K S hv]
  exact ⟨1, by simp⟩

lemma ker_extendedHom_le :
    (ClassGroup.extendedHom R (S.integer K)).ker ≤
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) := by
  intro c hc
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
  rw [MonoidHom.mem_ker, ClassGroup.extendedHom_mk0, ← ClassGroup.mk_mk0 K,
    ClassGroup.mk_eq_one_iff_exists] at hc
  obtain ⟨x, hx⟩ := hc

  have hxval : spanSingleton (S.integer K)⁰ (x : K) =
      ((Ideal.map (algebraMap R (S.integer K)) (J : Ideal R) : Ideal (S.integer K)) :
        FractionalIdeal (S.integer K)⁰ K) := by
    have h := congrArg Units.val hx
    rwa [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0] at h
  refine FractionalIdeal.mk0_mem_closure_of_count_eq (x := x) fun v hv ↦ ?_
  rw [← count_map_coeIdeal K S hv (mem_nonZeroDivisors_iff_ne_zero.mp J.2), ← hxval,
    count_spanSingleton_primeOfNotMem K S hv x]

lemma ker_extendedHom :
    (ClassGroup.extendedHom R (S.integer K)).ker =
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) :=
  le_antisymm (ker_extendedHom_le K S) (closure_le_ker_extendedHom K S)

noncomputable def classGroupEquiv :
    ClassGroup (S.integer K) ≃*
      ClassGroup R ⧸ Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (extendedHom_surjective K S)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (ker_extendedHom K S))

end IsDedekindDomain.SInteger

end

-- GlueStollSelmerGroup

section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors

theorem Module.finite_int_additive (G : Type*) [CommGroup G] [Group.FG G] :
    Module.Finite ℤ (Additive G) :=
  Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr ‹_›)

theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : Group.FG G :=
  AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp h)

theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [Group.FG G] (H : Subgroup G) :
    Group.FG H :=
  have : Module.Finite ℤ (Additive G) := Module.finite_int_additive G
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)

theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : Group.FG φ.ker) (hrange : Group.FG φ.range) : Group.FG G := by
  obtain ⟨T, hT, hTfin⟩ := Group.fg_iff.mp hrange
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hker
  set σ : φ.range → G := Function.surjInv φ.rangeRestrict_surjective with hσ
  set U : Set G := σ '' T ∪ (φ.ker.subtype '' S) with hU
  refine Group.fg_iff.mpr ⟨U, ?_, (hTfin.image σ).union (hSfin.image _)⟩

  have hkerle : φ.ker ≤ Subgroup.closure U := by
    calc φ.ker = (⊤ : Subgroup φ.ker).map φ.ker.subtype := by
          rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      _ = (Subgroup.closure S).map φ.ker.subtype := by rw [hS]
      _ = Subgroup.closure (φ.ker.subtype '' S) := MonoidHom.map_closure ..
      _ ≤ Subgroup.closure U := Subgroup.closure_mono Set.subset_union_right

  have hmap : (Subgroup.closure U).map φ.rangeRestrict = ⊤ := by
    rw [eq_top_iff, ← hT]
    refine (Subgroup.closure_mono ?_).trans_eq (MonoidHom.map_closure ..).symm
    intro t ht
    exact ⟨σ t, Set.mem_union_left _ ⟨t, ht, rfl⟩, Function.surjInv_eq _ t⟩

  have h := Subgroup.comap_map_eq φ.rangeRestrict (Subgroup.closure U)
  rw [hmap, Subgroup.comap_top, MonoidHom.ker_rangeRestrict,
    sup_eq_left.mpr hkerle] at h
  exact h.symm

theorem CommGroup.finite_of_fg_of_pow_eq_one {G : Type*} [CommGroup G] [Group.FG G] (n : ℕ)
    [NeZero n] (hn : ∀ x : G, x ^ n = 1) : Finite G := by
  let _ : Module (ZMod n) (Additive G) := AddCommGroup.zmodModule (n := n) hn
  have h₁ : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.mpr (by rwa [AddGroup.fg_iff_mul_fg])
  have h₂ : Module.Finite (ZMod n) (Additive G) :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod n) (Additive G)
  have := Module.finite_of_finite (ZMod n) (M := Additive G)
  exact Finite.of_equiv _ (Additive.toMul (α := G))

theorem CommGroup.finite_modPow {G : Type*} [CommGroup G] [Group.FG G] (n : ℕ) [NeZero n] :
    Finite (G ⧸ (powMonoidHom n : G →* G).range) := by
  have : Group.FG (G ⧸ (powMonoidHom n : G →* G).range) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  refine finite_of_fg_of_pow_eq_one n fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g => exact (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩

theorem MonoidHom.card_ker_mul_card_range {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    Nat.card φ.ker * Nat.card φ.range = Nat.card G := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv.symm, mul_comm]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker).symm

theorem MonoidHom.index_range_eq_card_ker {G : Type*} [Group G] [Finite G] (φ : G →* G) :
    φ.range.index = Nat.card φ.ker := by
  have h1 : φ.range.index * Nat.card φ.range = Nat.card G := φ.range.index_mul_card
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans φ.card_ker_mul_card_range.symm)

theorem AddMonoidHom.card_ker_mul_card_range {G H : Type*} [AddGroup G] [AddGroup H] (φ : G →+ H) :
    Nat.card φ.ker * Nat.card φ.range = Nat.card G := by
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv.symm, mul_comm]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker).symm

theorem AddMonoidHom.index_range_eq_card_ker {G : Type*} [AddGroup G] [Finite G] (φ : G →+ G) :
    φ.range.index = Nat.card φ.ker := by
  have h1 : φ.range.index * Nat.card φ.range = Nat.card G := φ.range.index_mul_card
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans φ.card_ker_mul_card_range.symm)

theorem Subgroup.two_mul_card_inf_ker_le {G H : Type*} [Group G] [Group H] {X : Subgroup G}
    [Finite X] (φ : G →* H) {x : G} (hx : x ∈ X) (hφx : φ x ≠ 1) :
    2 * Nat.card (X ⊓ φ.ker : Subgroup G) ≤ Nat.card X := by
  set ψ := φ.comp X.subtype with hψ
  have : Finite ψ.range := Finite.of_surjective _ ψ.rangeRestrict_surjective
  have hker : Nat.card ψ.ker = Nat.card (X ⊓ φ.ker : Subgroup G) :=
    Nat.card_congr ⟨fun a ↦ ⟨a.1, a.1.2, a.2⟩, fun a ↦ ⟨⟨a.1, a.2.1⟩, a.2.2⟩,
      fun a ↦ rfl, fun a ↦ rfl⟩
  have hrange : 2 ≤ Nat.card ψ.range := by
    have : Nontrivial ψ.range :=
      ⟨1, ⟨ψ ⟨x, hx⟩, MonoidHom.mem_range.mpr ⟨⟨x, hx⟩, rfl⟩⟩,
        fun hc ↦ hφx (Subtype.ext_iff.mp hc).symm⟩
    exact Finite.one_lt_card
  calc 2 * Nat.card (X ⊓ φ.ker : Subgroup G) = 2 * Nat.card ψ.ker := by rw [hker]
    _ ≤ Nat.card ψ.range * Nat.card ψ.ker := Nat.mul_le_mul_right _ hrange
    _ = Nat.card X := by rw [mul_comm]; exact ψ.card_ker_mul_card_range

lemma AddMonoidHom.ker_nsmulAddMonoidHom {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {n : ℕ} (hn : n ≠ 0) : (nsmulAddMonoidHom (α := G) n).ker = ⊥ :=
  AddMonoidHom.ker_eq_bot _ fun a b hab ↦
    nsmul_right_injective hn (by simpa only [nsmulAddMonoidHom_apply] using hab)

lemma AddMonoidHom.range_nsmulAddMonoidHom (R : Type*) [CommRing R] (n : ℕ) :
    (nsmulAddMonoidHom (α := R) n).range = (Ideal.span {(n : R)}).toAddSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, Submodule.mem_toAddSubgroup,
    Ideal.mem_span_singleton']
  constructor <;> exact fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc, nsmul_eq_mul, mul_comm]⟩

open AddSubgroup in

private lemma relIndex_range_comp_subtype {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (n : ℕ) :
    (((nsmulAddMonoidHom (α := G) n).comp U.subtype).range).relIndex
        (nsmulAddMonoidHom (α := G) n).range =
      ((nsmulAddMonoidHom (α := G) n).ker ⊔ U).index := by
  set φG := nsmulAddMonoidHom (α := G) n
  set B : AddSubgroup G := (φG.comp U.subtype).range
  set C : AddSubgroup G := φG.ker ⊔ U
  set ρ := (QuotientAddGroup.mk' (B.addSubgroupOf φG.range)).comp φG.rangeRestrict with hρdef
  have hρ : Function.Surjective ρ :=
    (QuotientAddGroup.mk'_surjective _).comp φG.rangeRestrict_surjective
  have hker : ρ.ker = C := by
    ext g
    rw [AddMonoidHom.mem_ker, hρdef, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    constructor
    · intro ⟨u, hu⟩
      refine AddSubgroup.mem_sup.mpr ⟨g - u, ?_, u, u.2, by abel⟩
      rw [AddMonoidHom.mem_ker, map_sub]
      have : φG (u : G) = φG g := hu
      rw [this, sub_self]
    · intro hg
      obtain ⟨k, hk, u, hu, rfl⟩ := AddSubgroup.mem_sup.mp hg
      refine ⟨⟨u, hu⟩, ?_⟩
      have hk0 : φG k = 0 := hk
      show φG (u : G) = φG (k + u)
      rw [map_add, hk0, zero_add]
  calc B.relIndex φG.range
      = Nat.card (φG.range ⧸ B.addSubgroupOf φG.range) := rfl
    _ = Nat.card (G ⧸ C) := Nat.card_congr <| ((QuotientAddGroup.quotientKerEquivOfSurjective
          ρ hρ).symm.trans (QuotientAddGroup.quotientAddEquivOfEq hker)).toEquiv
    _ = C.index := rfl

open AddSubgroup in

private lemma relIndex_sup_ker_mul_card_ker {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (n : ℕ) :
    U.relIndex ((nsmulAddMonoidHom (α := G) n).ker ⊔ U) *
        Nat.card (nsmulAddMonoidHom (α := U) n).ker =
      Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  set φG := nsmulAddMonoidHom (α := G) n
  set φU := nsmulAddMonoidHom (α := U) n
  have h2 : Nat.card (φG.ker ⧸ U.addSubgroupOf φG.ker) = U.relIndex (φG.ker ⊔ U) :=
    Nat.card_congr (QuotientAddGroup.quotientInfEquivSumNormalQuotient φG.ker U).toEquiv
  have h3 : Nat.card (U.addSubgroupOf φG.ker) = Nat.card φU.ker :=
    Nat.card_congr
      ⟨fun x ↦ ⟨⟨(x : G), x.2⟩, Subtype.ext (x : φG.ker).2⟩,
        fun y ↦ ⟨⟨(y : U), congrArg Subtype.val y.2⟩, (y : U).2⟩,
        fun x ↦ rfl, fun y ↦ rfl⟩
  rw [← h2, ← h3]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).symm

open AddSubgroup in

theorem AddSubgroup.index_range_nsmul_mul_card_ker {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) [U.FiniteIndex] (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).range.index *
        Nat.card ((nsmulAddMonoidHom (α := U) n)).ker =
      Nat.card ((nsmulAddMonoidHom (α := G) n)).ker *
        (nsmulAddMonoidHom (α := U) n).range.index := by
  set φG := nsmulAddMonoidHom (α := G) n
  set φU := nsmulAddMonoidHom (α := U) n
  set B : AddSubgroup G := (φG.comp U.subtype).range
  set C : AddSubgroup G := φG.ker ⊔ U

  have hBA : B ≤ φG.range := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  have hBU : B ≤ U := by
    rintro _ ⟨u, rfl⟩
    exact U.nsmul_mem u.2 n
  have hUC : U ≤ C := le_sup_right

  have hrBU : B.relIndex U = φU.range.index := by
    have h : B.addSubgroupOf U = φU.range := by
      ext u
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, congrArg Subtype.val hw⟩⟩
    rw [relIndex, h]
  have hrBA : B.relIndex φG.range = C.index := relIndex_range_comp_subtype U n
  have hUK : U.relIndex C * Nat.card φU.ker = Nat.card φG.ker :=
    relIndex_sup_ker_mul_card_ker U n

  have h24 : C.index * φG.range.index = φU.range.index * U.index := by
    rw [← hrBA, ← hrBU, relIndex_mul_index hBA, relIndex_mul_index hBU]
  have hCne : C.index ≠ 0 := by
    intro h
    exact FiniteIndex.index_ne_zero (H := U)
      (Nat.eq_zero_of_zero_dvd (h ▸ AddSubgroup.index_dvd_of_le hUC))
  have hA : φG.range.index = φU.range.index * U.relIndex C := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hCne) ?_
    rw [h24, ← relIndex_mul_index hUC]
    ring
  calc φG.range.index * Nat.card φU.ker
      = φU.range.index * (U.relIndex C * Nat.card φU.ker) := by rw [hA]; ring
    _ = φU.range.index * Nat.card φG.ker := by rw [hUK]
    _ = Nat.card φG.ker * φU.range.index := mul_comm _ _

lemma AddEquiv.map_ker_nsmulAddMonoidHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (n : ℕ) :
    ((nsmulAddMonoidHom (α := M) n).ker).map e.toAddMonoidHom =
      (nsmulAddMonoidHom (α := N) n).ker := by
  ext x
  rw [AddSubgroup.mem_map_equiv]
  simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff]

lemma AddEquiv.index_range_nsmulAddMonoidHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).range.index = (nsmulAddMonoidHom (α := N) n).range.index := by
  simpa [AddEquiv.map_range_nsmulAddMonoidHom]
    using (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := M) n).range e).symm

lemma nsmulAddMonoidHom_range_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).range =
      ((nsmulAddMonoidHom (α := A) n).range).prod (nsmulAddMonoidHom (α := B) n).range := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_prod]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y.1, congrArg Prod.fst hy⟩, ⟨y.2, congrArg Prod.snd hy⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), Prod.ext ha hb⟩⟩

lemma nsmulAddMonoidHom_ker_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).ker =
      ((nsmulAddMonoidHom (α := A) n).ker).prod (nsmulAddMonoidHom (α := B) n).ker := by
  ext x
  simp [AddMonoidHom.mem_ker, AddSubgroup.mem_prod, Prod.ext_iff]

lemma Module.rank_eq_zero_of_finite (R M : Type*) [Ring R] [CharZero R] [AddCommGroup M]
    [Module R M] [Finite M] :
    Module.rank R M = 0 :=
  rank_eq_zero_iff.mpr fun x ↦ ⟨addOrderOf x, Nat.cast_ne_zero.mpr (addOrderOf_pos x).ne',
    by rw [Nat.cast_smul_eq_nsmul]; exact addOrderOf_nsmul_eq_zero x⟩

open scoped DirectSum in
open Module in

theorem AddSubgroup.index_range_nsmul_of_fg (G : Type*) [AddCommGroup G] [AddGroup.FG G]
    {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  obtain ⟨r, ι, fι, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hne (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have hTfin : Finite (⨁ i, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hidx : (nsmulAddMonoidHom (α := G) n).range.index
      = (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).range.index := by
    simpa [AddEquiv.map_range_nsmulAddMonoidHom]
      using (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := G) n).range eqv).symm
  have hker : Nat.card (nsmulAddMonoidHom (α := G) n).ker
      = Nat.card (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).ker := by
    rw [← eqv.map_ker_nsmulAddMonoidHom n]
    exact Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ eqv.toAddMonoidHom eqv.injective).toEquiv
  have hrk : finrank ℤ G = r := by
    have h1 : Module.rank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      set π := LinearMap.fst ℤ (Fin r →₀ ℤ) (⨁ i, ZMod (p i ^ e i)) with hπ
      have h0 : Module.rank ℤ (LinearMap.ker π) = 0 := by
        have e2 : LinearMap.ker π ≃ₗ[ℤ] ⨁ i, ZMod (p i ^ e i) :=
          { toFun x := x.1.2
            map_add' _ _ := rfl
            map_smul' _ _ := rfl
            invFun t := ⟨(0, t), rfl⟩
            left_inv x := Subtype.ext (Prod.ext (x.2 : x.1.1 = 0).symm rfl)
            right_inv t := rfl }
        rw [e2.rank_eq]
        exact Module.rank_eq_zero_of_finite ℤ _
      rw [← π.rank_range_add_rank_ker, LinearMap.range_eq_top.mpr Prod.fst_surjective, rank_top,
        rank_finsupp_self', Cardinal.mk_fin, h0, add_zero]
    have h2 : finrank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      simp [Module.finrank, h1]
    rw [eqv.toIntLinearEquiv.finrank_eq]
    convert h2 using 2
  have hkerF : (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr
      (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree hn)
  rw [hidx, hker, hrk, nsmulAddMonoidHom_range_prod, AddSubgroup.index_prod,
    AddSubgroup.index_range_nsmul, AddMonoidHom.index_range_eq_card_ker,
    nsmulAddMonoidHom_ker_prod, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, hkerF]
  simp

open Module in

theorem CommGroup.card_modPow (G : Type*) [CommGroup G] [Group.FG G] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      n ^ finrank ℤ (Additive G) * Nat.card (powMonoidHom n : G →* G).ker := by
  have : AddGroup.FG (Additive G) := AddGroup.fg_iff_mul_fg.mpr ‹_›
  have hrange : (powMonoidHom n : G →* G).range =
      AddSubgroup.toSubgroup' (nsmulAddMonoidHom (α := Additive G) n).range := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨Additive.ofMul y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y.toMul, hy⟩⟩
  have hker : (powMonoidHom n : G →* G).ker =
      AddSubgroup.toSubgroup' (nsmulAddMonoidHom (α := Additive G) n).ker := by
    ext x
    exact Iff.rfl
  rw [hrange, hker, ← Subgroup.index_eq_card]
  exact AddSubgroup.index_range_nsmul_of_fg (Additive G) hn

theorem Units.card_ker_powMonoidHom_two (R : Type*) [CommRing R] [IsDomain R]
    (h2 : ringChar R ≠ 2) :
    Nat.card ((powMonoidHom 2 : Rˣ →* Rˣ).ker) = 2 := by
  have hker : (powMonoidHom 2 : Rˣ →* Rˣ).ker = Subgroup.zpowers (-1 : Rˣ) := by
    ext x
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    constructor
    · intro hx
      have : (x : R) * x = 1 := by
        rw [← Units.val_mul, ← sq, hx, Units.val_one]
      rcases mul_self_eq_one_iff.mp this with h | h
      · exact ⟨0, by ext; simp [h]⟩
      · exact ⟨1, by ext; simp [h]⟩
    · rintro ⟨k, rfl⟩
      calc ((-1 : Rˣ) ^ k) ^ 2 = ((-1 : Rˣ) ^ 2) ^ k := by group
        _ = 1 := by simp
  have h1 : orderOf (-1 : Rˣ) = 2 := by
    rw [← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, if_neg h2]
  rw [hker, Nat.card_zpowers, h1]

open Module in

theorem Units.card_modPow_two (R : Type*) [CommRing R] [IsDomain R] [Group.FG Rˣ]
    (h2 : ringChar R ≠ 2) :
    Nat.card (Units.modPow R 2) = 2 ^ (finrank ℤ (Additive Rˣ) + 1) := by
  rw [Units.modPow, CommGroup.card_modPow Rˣ two_ne_zero, Units.card_ker_powMonoidHom_two R h2,
    pow_succ]

open Module in

theorem AddCommGroup.nonempty_addEquiv_int_of_finrank_le_one {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [IsAddTorsionFree G] [Nontrivial G] (h : Module.finrank ℤ G ≤ 1) :
    Nonempty (G ≃+ ℤ) := by
  have hfin : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr ‹_›
  have h1 : Module.finrank ℤ G = 1 := le_antisymm h Module.finrank_pos
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ G) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, h1]
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  exact ⟨((Module.Free.chooseBasis ℤ G).equiv (Basis.singleton Unit ℤ)
    (Equiv.equivPUnit _)).toAddEquiv⟩

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (S : Set (HeightOneSpectrum R))

noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl

theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in

noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm

@[simp]
lemma coe_unitsEquivEmptyUnit (a : Rˣ) :
    ((unitsEquivEmptyUnit R K a : ↥((∅ : Set (HeightOneSpectrum R)).unit K)) : Kˣ) =
      Units.map (algebraMap R K : R →* K) a :=
  Units.ext rfl

theorem fg_sUnit [Group.FG Rˣ] (hS : S.Finite) : Group.FG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : Group.FG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective

section Rank

open Module

noncomputable def sUnitLog : Additive (S.unit K) →ₗ[ℤ] (S → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x w ↦ Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w)
      map_zero' := by ext w; simp
      map_add' := fun x y ↦ by ext w; simp }

@[simp]
lemma sUnitLog_apply (x : Additive (S.unit K)) (w : S) :
    sUnitLog K S x w = Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) :=
  rfl

lemma mem_ker_sUnitLog_iff (x : Additive (S.unit K)) :
    x ∈ LinearMap.ker (sUnitLog K S) ↔
      Additive.toMul x ∈ MonoidHom.ker (sUnitValuation K S) := by
  simp only [LinearMap.mem_ker, MonoidHom.mem_ker]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · ext w
    have h2 : Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) = 0 :=
      congrFun hx w
    simpa using toAdd_eq_zero.mp h2
  · ext w
    show Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) = 0
    rw [hx]
    rfl

noncomputable def sUnitLogKerEquiv : ↥(LinearMap.ker (sUnitLog K S)) ≃ₗ[ℤ] Additive Rˣ :=
  have ekermul : ↥(MonoidHom.ker (sUnitValuation K S)) ≃* Rˣ :=
    ((unitsEquivEmptyUnit R K).trans <|
      ((Subgroup.subgroupOfEquivOfLe (Set.unit_mono S.empty_subset)).symm.trans
        (MulEquiv.subgroupCongr (ker_sUnitValuation K S)).symm)).symm
  AddEquiv.toIntLinearEquiv <|
    AddEquiv.trans
      { toFun := fun x ↦ Additive.ofMul (⟨Additive.toMul x.1, (mem_ker_sUnitLog_iff K S _).mp x.2⟩ :
          ↥(MonoidHom.ker (sUnitValuation K S)))
        invFun := fun y ↦ ⟨Additive.ofMul ((Additive.toMul y : _) : S.unit K),
          (mem_ker_sUnitLog_iff K S _).mpr (Additive.toMul y).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
      (MulEquiv.toAdditive ekermul)

variable [Finite (ClassGroup R)]

lemma exists_sUnit_valuation_single (v : S) :
    ∃ (x : S.unit K) (n : ℤ), n ≠ 0 ∧ sUnitValuation K S x v = Multiplicative.ofAdd n ∧
      ∀ w : S, w ≠ v → sUnitValuation K S x w = 1 := by
  classical
  obtain ⟨h, π, hpos, hπ0, hπ⟩ := (v : HeightOneSpectrum R).exists_pow_eq_span
  have hπK : algebraMap R K π ≠ 0 :=
    fun h0 ↦ hπ0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))

  have hmem : Units.mk0 (algebraMap R K π) hπK ∈ S.unit K := fun w hw ↦
    HeightOneSpectrum.valuation_algebraMap_eq_one_of_pow_eq_span
      (fun hc ↦ hw (by rw [hc]; exact v.2)) hπ

  have hval (w : S) : Multiplicative.toAdd
      (sUnitValuation K S ⟨Units.mk0 (algebraMap R K π) hπK, hmem⟩ w) =
        -(if (w : HeightOneSpectrum R) = v then (h : ℤ) else 0) := by
    show Multiplicative.toAdd
      ((w : HeightOneSpectrum R).valuationOfNeZero (Units.mk0 (algebraMap R K π) hπK)) = _
    rw [toAdd_valuationOfNeZero, Units.val_mk0, ← coeIdeal_span_singleton, ← hπ, coeIdeal_pow,
      count_pow, count_maximal]
    simp only [mul_ite, mul_one, mul_zero]
    exact congrArg Neg.neg (if_congr eq_comm rfl rfl)
  refine ⟨⟨Units.mk0 (algebraMap R K π) hπK, hmem⟩, -(h : ℤ),
    neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hpos.ne'), ?_, fun w hne ↦ ?_⟩
  · exact Multiplicative.toAdd.injective (by rw [toAdd_ofAdd, hval v, if_pos rfl])
  · exact Multiplicative.toAdd.injective (by
      rw [toAdd_one, hval w, if_neg (fun hc ↦ hne (Subtype.ext hc)), neg_zero])

open Module in

lemma finrank_range_sUnitLog (hS : S.Finite) :
    finrank ℤ ↥(LinearMap.range (sUnitLog K S)) = S.ncard := by
  classical
  have hSfin : Finite S := hS.to_subtype
  have hSfin' : Fintype S := Fintype.ofFinite S
  choose x n hn hxv hxw using fun v : S ↦ exists_sUnit_valuation_single K S v
  have hψx (v w : S) : sUnitLog K S (Additive.ofMul (x v)) w = if w = v then n v else 0 := by
    rw [sUnitLog_apply]
    rcases eq_or_ne w v with rfl | hne
    · rw [if_pos rfl, toMul_ofMul, hxv w, toAdd_ofAdd]
    · rw [if_neg hne, toMul_ofMul, hxw v w hne, toAdd_one]
  have hfam : LinearIndependent ℤ fun v : S ↦ sUnitLog K S (Additive.ofMul (x v)) := by
    refine linearIndependent_of_diagonal (fun v ↦ ?_) (fun v w hne ↦ ?_)
    · rw [hψx v v, if_pos rfl]
      exact hn v
    · rw [hψx v w, if_neg hne]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · have h := Submodule.finrank_le (LinearMap.range (sUnitLog K S))
    rwa [finrank_fintype_fun_eq_card] at h
  · have hfam' : LinearIndependent ℤ fun v : S ↦
        (⟨sUnitLog K S (Additive.ofMul (x v)), LinearMap.mem_range_self _ _⟩ :
          ↥(LinearMap.range (sUnitLog K S))) :=
      hfam.of_comp (LinearMap.range (sUnitLog K S)).subtype
    exact hfam'.fintype_card_le_finrank

open Module in

theorem finrank_sUnit [Group.FG Rˣ] (hS : S.Finite) :
    finrank ℤ (Additive (S.unit K)) = finrank ℤ (Additive Rˣ) + S.ncard := by
  have hFG : Group.FG (S.unit K) := fg_sUnit K S hS
  have hMfin : Module.Finite ℤ (Additive (S.unit K)) := Module.finite_int_additive _

  have hadd := Submodule.rank_quotient_add_rank (LinearMap.ker (sUnitLog K S))
  have hM := rank_lt_aleph0 ℤ (Additive (S.unit K))
  rw [← hadd] at hM
  have htn := congrArg Cardinal.toNat hadd
  rw [Cardinal.toNat_add (le_self_add.trans_lt hM) (le_add_self.trans_lt hM)] at htn

  have h₁ := congrArg Cardinal.toNat (LinearMap.quotKerEquivRange (sUnitLog K S)).lift_rank_eq
  have h₂ := congrArg Cardinal.toNat (sUnitLogKerEquiv K S).lift_rank_eq
  simp only [Cardinal.toNat_lift] at h₁ h₂
  rw [h₁, h₂] at htn
  rw [show Cardinal.toNat (Module.rank ℤ ↥(LinearMap.range (sUnitLog K S))) =
      finrank ℤ ↥(LinearMap.range (sUnitLog K S)) from rfl, finrank_range_sUnitLog K S hS] at htn
  have htn' : S.ncard + finrank ℤ (Additive Rˣ) = finrank ℤ (Additive (S.unit K)) := htn
  rw [← htn', Nat.add_comm]

end Rank

variable (S : Set (HeightOneSpectrum R)) (n : ℕ)

noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma coe_sUnitToSelmer (x : S.unit K) :
    (sUnitToSelmer K S n x : Units.modPow K n) = QuotientGroup.mk (x : Kˣ) :=
  rfl

noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩

lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]

lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  have lhs : (QuotientGroup.mk u : Units.modPow K n) ∈
        selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      ∀ v ∉ S, (n : ℤ) ∣ Multiplicative.toAdd
        ((v : HeightOneSpectrum R).valuationOfNeZero u) :=
    forall₂_congr fun v _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff v n u
  have rhs : u ∈ unitsNDivisible (S.integer K) K n ↔
      ∀ w : HeightOneSpectrum (S.integer K),
        (n : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
    refine forall_congr' fun w ↦ ?_
    rw [toAdd_valuationOfNeZero, Int.dvd_neg]
    show (n : ℤ) ∣ count K w ((toPrincipalIdeal (S.integer K) K u :
      (FractionalIdeal (S.integer K)⁰ K)ˣ) : FractionalIdeal (S.integer K)⁰ K) ↔ _
    rw [coe_toPrincipalIdeal]
  rw [lhs, rhs]
  constructor
  · intro h w
    rw [show w = SInteger.heightOneSpectrumEquiv K S
        ((SInteger.heightOneSpectrumEquiv K S).symm w) from
        ((SInteger.heightOneSpectrumEquiv K S).apply_symm_apply w).symm,
      SInteger.valuationOfNeZero_heightOneSpectrumEquiv]
    exact h _ ((SInteger.heightOneSpectrumEquiv K S).symm w).property
  · intro h v hv
    have := h (SInteger.heightOneSpectrumEquiv K S ⟨v, hv⟩)
    rwa [SInteger.valuationOfNeZero_heightOneSpectrumEquiv] at this

noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).restrict
    fun u hu ↦ (mem_selmerGroup_iff_unitsNDivisible K S n u).mpr hu

@[simp] lemma coe_selmerGroupFromUnits (u : unitsNDivisible (S.integer K) K n) :
    (selmerGroupFromUnits K S n u : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) := rfl

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩

lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩

noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl

theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  constructor
  · intro ⟨a, w, hw⟩
    refine ⟨(S.unitEquivUnitsInteger K).symm a, Subtype.ext ?_⟩
    show (QuotientGroup.mk _ : Units.modPow K n) = QuotientGroup.mk (u : Kˣ)
    have hwn : (QuotientGroup.mk (w ^ n) : Units.modPow K n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
    rw [coe_unitEquivUnitsInteger_symm, ← hw, QuotientGroup.mk_mul, hwn]
    exact (mul_one _).symm
  · intro ⟨s, hs⟩
    have hcoe : (QuotientGroup.mk (s : Kˣ) : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) :=
      congrArg Subtype.val hs
    obtain ⟨w, hw⟩ := QuotientGroup.eq.mp hcoe
    refine ⟨S.unitEquivUnitsInteger K s, w, ?_⟩
    have hmap : Units.map (algebraMap (S.integer K) K : S.integer K →* K)
        (S.unitEquivUnitsInteger K s) = (s : Kˣ) := by
      rw [← coe_unitEquivUnitsInteger_symm, MulEquiv.symm_apply_apply]
    rw [powMonoidHom_apply] at hw
    rw [hmap, hw]
    group

theorem range_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).range =
      (powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker := by
  ext c
  rw [MonoidHom.mem_ker, powMonoidHom_apply]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
    rw [toSClassGroup_selmerGroupFromUnits, nthRootClass_apply, ← map_pow, nthRootHom_pow]
    exact ClassGroup.mk_eq_one_iff_exists.mpr ⟨(u : Kˣ), rfl⟩
  · intro hc
    obtain ⟨I, rfl⟩ : ∃ I, ClassGroup.mk K I = c :=
      ClassGroup.induction (K := K) (fun I ↦ ⟨I, rfl⟩) c
    rw [← map_pow, ClassGroup.mk_eq_one_iff_exists] at hc
    obtain ⟨x, hx⟩ := hc
    have hcount (v : HeightOneSpectrum (S.integer K)) :
        count K v ((toPrincipalIdeal (S.integer K) K x : (FractionalIdeal (S.integer K)⁰ K)ˣ) :
            FractionalIdeal (S.integer K)⁰ K) =
          n * count K v ((I : (FractionalIdeal (S.integer K)⁰ K)ˣ) :
            FractionalIdeal (S.integer K)⁰ K) := by
      rw [hx, Units.val_pow_eq_pow_val, count_pow]
    have hmem : x ∈ unitsNDivisible (S.integer K) K n := fun v ↦ by
      rw [hcount v]; exact Dvd.intro _ rfl
    refine ⟨selmerGroupFromUnits K S n ⟨x, hmem⟩, ?_⟩
    rw [toSClassGroup_selmerGroupFromUnits, nthRootClass_apply]
    congr 1
    refine count_injective fun v ↦ ?_
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcount v,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne n))]

variable (R) in

theorem finite_selmerGroup [Finite (ClassGroup R)] [Group.FG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := CommGroup.finite_modPow (G := S.unit K) n
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker

theorem sUnitToSelmer_surjective [NeZero n] [Subsingleton (ClassGroup (S.integer K))] :
    Function.Surjective (sUnitToSelmer K S n) := fun x ↦ by
  have hx : x ∈ (sUnitToSelmer K S n).range := by
    rw [← ker_toSClassGroup, MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  exact hx

theorem card_selmerGroup_le [NeZero n] [Group.FG Rˣ] (hS : S.Finite)
    [Subsingleton (ClassGroup (S.integer K))] :
    Nat.card (selmerGroup (K := K) (S := S) (n := n)) ≤
      Nat.card (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) := by
  have := fg_sUnit K S hS
  have : Finite (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) :=
    CommGroup.finite_modPow n
  refine Nat.card_le_card_of_surjective (sUnitModPowToSelmer K S n) fun x ↦ ?_
  obtain ⟨u, hu⟩ := sUnitToSelmer_surjective K S n x
  exact ⟨QuotientGroup.mk u, hu⟩

theorem card_selmerGroup_empty_le [NeZero n] [Group.FG Rˣ] [Subsingleton (ClassGroup R)] :
    Nat.card (selmerGroup (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) ≤
      Nat.card (Units.modPow R n) := by
  refine (card_selmerGroup_le K ∅ n Set.finite_empty).trans_eq ?_
  exact Nat.card_congr
    (QuotientGroup.congrRangePowMonoidHom (unitsEquivEmptyUnit K (R := R)).symm n).toEquiv

section Etale

variable {ι : Type*} (L : ι → Type*) [(i : ι) → Field (L i)]
  (B : (i : ι) → Type*) [(i : ι) → CommRing (B i)] [(i : ι) → IsDedekindDomain (B i)]
  [(i : ι) → Algebra (B i) (L i)] [(i : ι) → IsFractionRing (B i) (L i)]
  (S : (i : ι) → Set (HeightOneSpectrum (B i))) (n : ℕ)

noncomputable def selmerGroupPi : Subgroup ((i : ι) → Units.modPow (L i) n) :=
  Subgroup.pi Set.univ fun i ↦ selmerGroup (R := B i) (K := L i) (S := S i) (n := n)

lemma mem_selmerGroupPi_iff (x : (i : ι) → Units.modPow (L i) n) :
    x ∈ selmerGroupPi L B S n ↔
      ∀ i, x i ∈ selmerGroup (R := B i) (K := L i) (S := S i) (n := n) := by
  simp [selmerGroupPi, Subgroup.mem_pi]

theorem finite_selmerGroupPi [Finite ι] [(i : ι) → Finite (ClassGroup (B i))]
    [(i : ι) → Group.FG (B i)ˣ] (hS : ∀ i, (S i).Finite) [NeZero n] :
    Finite (selmerGroupPi L B S n) := by
  have (i : ι) : Finite (selmerGroup (R := B i) (K := L i) (S := S i) (n := n)) :=
    finite_selmerGroup (B i) (L i) (S i) n (hS i)
  exact .of_injective (fun x i ↦ (⟨x.1 i, (mem_selmerGroupPi_iff L B S n x.1).mp x.2 i⟩ :
    selmerGroup (R := B i) (K := L i) (S := S i) (n := n)))
    fun x y hxy ↦ Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun hxy i)

variable {A : Type*} [CommRing A]

noncomputable def selmerGroupOfEquiv
    (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n)) :
    Subgroup (Units.modPow A n) :=
  (selmerGroupPi L B S n).comap e.toMonoidHom

lemma mem_selmerGroupOfEquiv_iff (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n))
    (x : Units.modPow A n) :
    x ∈ selmerGroupOfEquiv L B S n e ↔
      ∀ i, e x i ∈ selmerGroup (R := B i) (K := L i) (S := S i) (n := n) := by
  simp [selmerGroupOfEquiv, selmerGroupPi, Subgroup.mem_pi]

theorem finite_selmerGroupOfEquiv [Finite ι] [(i : ι) → Finite (ClassGroup (B i))]
    [(i : ι) → Group.FG (B i)ˣ] (hS : ∀ i, (S i).Finite) [NeZero n]
    (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n)) :
    Finite (selmerGroupOfEquiv L B S n e) := by
  have := finite_selmerGroupPi L B S n hS
  exact .of_injective (fun x ↦ (⟨e x.1, x.2⟩ : selmerGroupPi L B S n))
    fun x y hxy ↦ Subtype.ext <| e.injective <| congrArg Subtype.val hxy

end Etale

section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)

instance instGroupFGUnitsRingOfIntegers : Group.FG (𝓞 F)ˣ :=
  Group.fg_iff_monoid_fg.mpr inferInstance

theorem finite_selmerGroup_of_numberField [NeZero n] (hS : S.Finite) :
    Finite (selmerGroup (K := F) (S := S) (n := n)) :=
  finite_selmerGroup (𝓞 F) F S n hS

open Module in

theorem finrank_sUnit_of_numberField (hS : S.Finite) :
    finrank ℤ (Additive (S.unit F)) = NumberField.Units.rank F + S.ncard := by
  rw [finrank_sUnit F S hS, NumberField.Units.finrank_eq]

end NumberField

end IsDedekindDomain

end

-- GlueStollWeakMordellWeil

section
section CommRing

variable {R : Type*} [CommRing R]

lemma sq_add_add_eq_mul_mul_of_mul_mul_eq_zero {a b c : R} (h : a * b * c = 0) :
    (a * b + a * c + b * c) ^ 2 = (b * c - a) * (a * c - b) * (a * b - c) := by
  linear_combination (a ^ 2 - a * b * c + 2 * a + b ^ 2 + 2 * b + c ^ 2 + 2 * c + 1) * h

lemma sq_add_mul_eq_mul_mul_of_mul_eq_zero {a b c d e : R} (had : a * d = 0)
    (h : b * c = d - e ^ 2 * a) : (d + e * a) ^ 2 = (d - a) * b * c := by
  grobner

end CommRing

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)

lemma ringChar_ne_two [W.IsElliptic] [W.IsCharNeTwoNF] : ringChar K ≠ 2 := by
  have h := W.isUnit_Δ.ne_zero
  contrapose! h
  have h2 : (2 : K) = 0 := by
    have := ringChar.Nat.cast_ringChar (R := K)
    rw [h] at this
    exact_mod_cast this
  rw [Δ_of_isCharNeTwoNF W]
  linear_combination (-32 * W.a₂ ^ 3 * W.a₆ + 8 * W.a₂ ^ 2 * W.a₄ ^ 2 - 32 * W.a₄ ^ 3
    - 216 * W.a₆ ^ 2 + 144 * W.a₂ * W.a₄ * W.a₆) * h2

open Polynomial

noncomputable abbrev f : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

lemma natDegree_f : W.f.natDegree = 3 := by
  simp only [f]
  compute_degree!

lemma monic_f : W.f.Monic := by
  simp only [f]
  monicity!

lemma f_ne_zero : W.f ≠ 0 := W.monic_f.ne_zero

lemma degree_lt_degree_f {p : K[X]} (hp : p.natDegree ≤ 2) : p.degree < W.f.degree :=
  degree_lt_degree <| by rw [natDegree_f]; lia

lemma degree_f : W.f.degree = 3 := by
  rw [degree_eq_natDegree W.f_ne_zero, natDegree_f]; rfl

lemma discr_f : W.f.discr = W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆
    - 27 * W.a₆ ^ 2 + 18 * W.a₂ * W.a₄ * W.a₆ := by
  rw [Polynomial.discr_of_degree_eq_three W.degree_f]
  simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num

lemma Δ_eq_discr_f [W.IsCharNeTwoNF] : W.Δ = 16 * W.f.discr := by
  rw [Δ_of_isCharNeTwoNF W, W.discr_f]; ring

lemma discr_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.discr ≠ 0 := fun h ↦
  W.isUnit_Δ.ne_zero (by rw [W.Δ_eq_discr_f, h, mul_zero])

lemma derivative_f : derivative W.f = C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄ := by
  simp [f, C_ofNat]
  ring

lemma natDegree_derivative_f (h3 : (3 : K) ≠ 0) : (derivative W.f).natDegree = 2 :=
  W.derivative_f ▸ natDegree_quadratic h3

lemma separable_f [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.Separable := by
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  rw [separable_def', derivative_f, f]
  refine ⟨C (W.Δ)⁻¹ * (C (288 * W.a₄ - 96 * W.a₂ ^ 2) * X
      + C (240 * W.a₂ * W.a₄ - 64 * W.a₂ ^ 3 - 432 * W.a₆)),
    C (W.Δ)⁻¹ * (C (32 * W.a₂ ^ 2 - 96 * W.a₄) * X ^ 2
      + C (32 * W.a₂ ^ 3 - 112 * W.a₂ * W.a₄ + 144 * W.a₆) * X
      + C (16 * W.a₂ ^ 2 * W.a₄ - 64 * W.a₄ ^ 2 + 48 * W.a₂ * W.a₆)), ?_⟩
  rw [mul_assoc, mul_assoc (C (W.Δ)⁻¹), ← mul_add]
  refine mul_left_cancel₀ (C_ne_zero.mpr hΔ) ?_
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hΔ, Δ_of_isCharNeTwoNF]
  simp only [C_eq_algebraMap]
  algebra

lemma squarefree_f [W.IsElliptic] [W.IsCharNeTwoNF] : Squarefree W.f :=
  (separable_f W).squarefree

lemma eval_f (x : K) : W.f.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by simp [f]

lemma map_eval_f {L : Type*} [CommRing L] [Algebra K L] (x : K) :
    algebraMap K L (W.f.eval x) = algebraMap K L x ^ 3 +
      algebraMap K L W.a₂ * algebraMap K L x ^ 2 +
      algebraMap K L W.a₄ * algebraMap K L x + algebraMap K L W.a₆ := by
  simp [f]

lemma equation_iff_eval_f_eq_sq [W.IsCharNeTwoNF] (x y : K) :
    W.Equation x y ↔ W.f.eval x = y ^ 2 := by
  rw [equation_iff x y, eq_comm]
  simp [f]

@[simp]
lemma negY_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x y : K) : W.negY x y = -y := by
  rw [negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  ring

lemma ne_zero_of_eval_f_ne_zero [W.IsCharNeTwoNF] {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) : y ≠ 0 :=
  fun h0 ↦ hx <| by simp [(equation_iff_eval_f_eq_sq W x y).mp h, h0]

noncomputable abbrev fCofactor (x : K) : K[X] :=
  X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)

lemma natDegree_fCofactor (x : K) : (W.fCofactor x).natDegree = 2 := by
  simp only [fCofactor]
  compute_degree!

lemma monic_fCofactor (x : K) : (W.fCofactor x).Monic := by
  simp only [fCofactor]
  monicity!

lemma degree_lt_degree_fCofactor (x : K) {p : K[X]} (hp : p.natDegree ≤ 1) :
    p.degree < (W.fCofactor x).degree :=
  degree_lt_degree <| by rw [natDegree_fCofactor]; lia

lemma eval_fCofactor_self (x : K) :
    (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
  simp [fCofactor]
  ring

lemma fCofactor_mul_eq (x : K) : W.fCofactor x * (X - C x) = W.f - C (W.f.eval x) := by
  simp [fCofactor, f]
  algebra

lemma f_eq_mul_of_eval_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.f = W.fCofactor x * (X - C x) := by
  simp [fCofactor_mul_eq, hx]

lemma discr_fCofactor (x : K) :
    (W.fCofactor x).discr = (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) := by
  have hdeg : (W.fCofactor x).degree = 2 := by
    rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, W.natDegree_fCofactor x]; rfl
  rw [discr_of_degree_eq_two hdeg]
  simp only [fCofactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num

lemma discr_f_eq_discr_fCofactor_mul_sq {x : K} (hx : W.f.eval x = 0) :
    W.f.discr = (W.fCofactor x).discr * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
  conv_lhs => rw [W.f_eq_mul_of_eval_eq_zero hx, mul_comm]
  rw [discr_X_sub_C_mul (W.monic_fCofactor x) (by rw [W.natDegree_fCofactor]; norm_num) x,
    W.eval_fCofactor_self x]

private lemma f_dvd_of_fCofactor_dvd {x r s : K} (hx : W.f.eval x = 0) (hr : r ≠ 0)
    (hdvd : W.fCofactor x ∣ (C r * X + C s) ^ 2 - (C x - X)) :
    W.f ∣ (X - C (-s / r)) ^ 2 * (X - C x) - -(C (1 / r) * X + C (-x / r)) ^ 2 := by
  obtain ⟨q, hq⟩ := hdvd
  apply_fun (· * (X - C x)) at hq
  rw [mul_right_comm, ← f_eq_mul_of_eval_eq_zero _ hx] at hq
  replace hq : q * W.f = ((C r * X + C s) ^ 2 - (C x - X)) * (X - C x) := by
    rw [mul_comm]; exact hq.symm
  refine ⟨C (1 / r ^ 2) * q, ?_⟩
  rw [eq_comm, mul_comm W.f]
  apply_fun (C (r ^ 2) * ·) using mul_right_injective₀ <| by simp [hr]
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← map_mul]
  rw [mul_one_div_cancel <| pow_ne_zero 2 hr, map_one, one_mul, hq]
  conv_rhs =>
    rw [sub_neg_eq_add, mul_add, ← mul_assoc, map_pow, ← mul_pow, mul_sub (C r), ← map_mul,
      mul_div_cancel₀ _ hr]
    enter [2]
    rw [← mul_pow, mul_add, ← mul_assoc, ← map_mul, mul_one_div_cancel hr, map_one, one_mul,
      ← map_mul, mul_div_cancel₀ _ hr]
  simp only [C_eq_algebraMap]
  algebra

lemma fCofactor_eq_of_f_eq {xP xQ xR : K} (hf : W.f = (X - C xP) * (X - C xQ) * (X - C xR)) :
    W.fCofactor xP = (X - C xQ) * (X - C xR) ∧ W.fCofactor xQ = (X - C xP) * (X - C xR) ∧
      W.fCofactor xR = (X - C xP) * (X - C xQ) := by
  have key {u v w : K} (h : W.f = (X - C u) * ((X - C v) * (X - C w))) :
      W.fCofactor u = (X - C v) * (X - C w) := by
    have h₀ : W.f.eval u = 0 := by rw [h]; simp
    refine mul_left_cancel₀ (X_sub_C_ne_zero u) ?_
    rw [← h, W.f_eq_mul_of_eval_eq_zero h₀, mul_comm]
  exact ⟨key <| by rw [hf]; ring, key <| by rw [hf]; ring, key <| by rw [hf]; ring⟩

lemma deriv_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := by
  rw [eval_f] at hx
  have := W.Δ_of_isCharNeTwoNF ▸ W.isUnit_Δ |>.ne_zero
  contrapose! this
  linear_combination ((288 * W.a₄ - 96 * W.a₂ ^ 2) * x
      + (240 * W.a₂ * W.a₄ - 64 * W.a₂ ^ 3 - 432 * W.a₆)) * hx
    + ((32 * W.a₂ ^ 2 - 96 * W.a₄) * x ^ 2 + (32 * W.a₂ ^ 3 - 112 * W.a₂ * W.a₄ + 144 * W.a₆) * x
      + (16 * W.a₂ ^ 2 * W.a₄ - 64 * W.a₄ ^ 2 + 48 * W.a₂ * W.a₆)) * this

abbrev A : Type _ := AdjoinRoot W.f

lemma finrank_A : Module.finrank K W.A = 3 := by
  rw [(AdjoinRoot.powerBasis W.f_ne_zero).finrank, AdjoinRoot.powerBasis_dim, natDegree_f]

lemma exists_mk_eq (a : W.A) :
    ∃ r s t, a = AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq W.monic_f a
  rw [degree_eq_natDegree W.monic_f.ne_zero, natDegree_f] at hp
  exact ⟨_, _, _, congrArg (AdjoinRoot.mk W.f) <|
    eq_quadratic_of_degree_le_two <| Order.lt_succ_iff.mp hp⟩

lemma exists_X_sub_C_mul_eq (r s t : K) (hr : r ≠ 0) :
    ∃ ξ l m, AdjoinRoot.mk W.f (X - C ξ) * AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) =
       AdjoinRoot.mk W.f (C l * X + C m) := by
  conv => enter [1, ξ, 1, l, 1, m]; rw [← map_mul, ← sub_eq_zero, ← map_sub]
  have H (ξ l m : K) : (X - C ξ) * (C r * X ^ 2 + C s * X + C t) - (C l * X + C m) =
      C r * W.f + (C (-ξ * r + s - W.a₂ * r) * X ^ 2 + C (-ξ * s - l - W.a₄ * r + t) * X
        + C (-ξ * t - m - W.a₆ * r)) := by
    simp only [f, C_eq_algebraMap]
    algebra
  conv =>
    enter [1, ξ, 1, l, 1, m]
    rw [H, map_add, map_mul]
    enter [1, 1, 2]
    rw [AdjoinRoot.mk_self]
  simp only [mul_zero, zero_add]
  suffices ∃ ξ l m, -ξ * r + s - W.a₂ * r = 0 ∧ -ξ * s - l - W.a₄ * r + t = 0 ∧
      -ξ * t - m - W.a₆ * r = 0 by
    obtain ⟨ξ, l, m, h₂, h₁, h₀⟩ := this
    refine ⟨ξ, l, m, ?_⟩
    rw [h₂, h₁, h₀]
    simp
  refine ⟨s / r - W.a₂, t - W.a₄ * r - s ^ 2 / r + W.a₂ * s,
    -W.a₆ * r - t * s / r + W.a₂ * t, ?_, ?_, ?_⟩ <;> field

abbrev A' (x : K) : Type _ := AdjoinRoot (W.fCofactor x)

lemma exists_mk_eq' {x : K} (a : W.A' x) :
    ∃ r s, a = AdjoinRoot.mk (W.fCofactor x) (C r * X + C s) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq (W.monic_fCofactor x) a
  rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, natDegree_fCofactor] at hp
  exact ⟨_, _, congrArg (AdjoinRoot.mk (W.fCofactor x)) <|
    eq_X_add_C_of_natDegree_le_one <| natDegree_le_of_degree_le <| Order.lt_succ_iff.mp hp⟩

lemma norm_mk_C_sub_X (x : K) : Algebra.norm K (AdjoinRoot.mk W.f (C x - X)) = W.f.eval x := by
  have hd : (C x - X).natDegree = 1 := by compute_degree!
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, hd, resultant_C_sub_X _ _ _ le_rfl]

lemma norm_mk_C_sub_X_add_fCofactor {x : K} (hx : W.f.eval x = 0) :
    Algebra.norm K (AdjoinRoot.mk W.f (C x - X + W.fCofactor x))
      = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
  have hq : (W.fCofactor x).natDegree = 2 := W.natDegree_fCofactor x
  have hqx : (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ :=
    W.eval_fCofactor_self x
  have hp : (C x - X + W.fCofactor x).natDegree = 2 := by
    simp only [fCofactor]
    compute_degree!
  have hpx : (C x - X + W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    rw [eval_add, ← hqx]
    simp
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, hp, W.natDegree_f]
  conv_lhs => rw [W.f_eq_mul_of_eval_eq_zero hx]
  rw [show (3 : ℕ) = (W.fCofactor x).natDegree + (X - C x).natDegree by
        rw [hq, natDegree_X_sub_C],
    resultant_mul_left _ _ _ 2 hp.le, hq, natDegree_X_sub_C]

  rw [show (X - C x) = (X - C x) ^ 1 by rw [pow_one],
    resultant_X_sub_C_pow_left _ _ _ _ hp.le, pow_one, hpx]

  have hres : (W.fCofactor x).resultant (C x - X) 2 2 = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    have h := resultant_add_right_deg (W.fCofactor x) (C x - X) 2 1 1 (by compute_degree!)
    simp only [show (1 : ℕ) + 1 = 2 from rfl, pow_one] at h
    rw [h, show (W.fCofactor x).coeff 2 = 1 by
        rw [← hq]; exact (W.monic_fCofactor x).coeff_natDegree,
      one_mul, resultant_C_sub_X _ _ _ hq.le, hqx]
  rw [show C x - X + W.fCofactor x = (C x - X) + W.fCofactor x * 1 by ring,
    resultant_add_mul_right (W.fCofactor x) (C x - X) 1 2 2 (by simp) hq.le, hres]
  ring

lemma mk_derivative_f (g : K[X]) : AdjoinRoot.mk g (derivative W.f) =
    3 * AdjoinRoot.root g ^ 2 + 2 * algebraMap K (AdjoinRoot g) W.a₂ * AdjoinRoot.root g
      + algebraMap K (AdjoinRoot g) W.a₄ := by
  rw [derivative_f]
  simp [AdjoinRoot.mk_C, map_ofNat, ← AdjoinRoot.algebraMap_eq]

lemma norm_mk_derivative_f (h3 : (3 : K) ≠ 0) :
    Algebra.norm K (AdjoinRoot.mk W.f (derivative W.f)) = -W.f.discr := by
  have h := Polynomial.resultant_deriv (f := W.f)
    (by rw [← natDegree_pos_iff_degree_pos, natDegree_f]; norm_num)
  rw [natDegree_f, W.monic_f.leadingCoeff, mul_one] at h
  norm_num at h
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, W.natDegree_derivative_f h3, natDegree_f, h]

noncomputable def equivProdA' [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    W.A ≃+* K × W.A' x :=
  let eA : W.A ≃+* K[X] ⧸ (Ideal.span {X - C x} * Ideal.span {W.fCofactor x}) :=
    Ideal.quotEquivOfEq <| by
      rw [Ideal.span_singleton_mul_span_singleton, mul_comm, ← W.f_eq_mul_of_eval_eq_zero hx]
  have H : IsCoprime (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x}) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr <|
      (W.f_eq_mul_of_eval_eq_zero hx ▸ separable_f W).isCoprime.symm
  eA.trans <|
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x})
      H).trans <|
    RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv x |>.toRingEquiv) (RingEquiv.refl _)

lemma equivProdA'_apply [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) (p : K[X]) :
    W.equivProdA' hx (AdjoinRoot.mk W.f p) = (p.eval x, AdjoinRoot.mk (W.fCofactor x) p) :=
  rfl

lemma mk_eq_mk_iff [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p q : K[X]} :
    AdjoinRoot.mk W.f p = AdjoinRoot.mk W.f q ↔
      p.eval x = q.eval x ∧ AdjoinRoot.mk (W.fCofactor x) p = AdjoinRoot.mk (W.fCofactor x) q := by
  rw [← EquivLike.apply_eq_iff_eq <| W.equivProdA' hx]
  simpa only [equivProdA'_apply] using Prod.mk_inj

lemma isUnit_mk_iff [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p : K[X]} :
    IsUnit (AdjoinRoot.mk W.f p) ↔
      IsUnit (p.eval x) ∧ IsUnit (AdjoinRoot.mk (W.fCofactor x) p) := by
  let e := W.equivProdA' hx
  refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
  · have : IsUnit (e _) := e.toRingHom.isUnit_map H
    rwa [W.equivProdA'_apply hx, Prod.isUnit_iff] at this
  · have : IsUnit (eval x p, AdjoinRoot.mk (W.fCofactor x) p) := by rwa [Prod.isUnit_iff]
    have : IsUnit (e.symm _) := e.symm.toRingHom.isUnit_map this
    convert this
    rw [RingEquiv.eq_symm_apply, W.equivProdA'_apply hx]

variable {W}

lemma isUnit_mk_sub_X_of_eval_f_ne_zero {x : K} (h : W.f.eval x ≠ 0) :
    IsUnit <| AdjoinRoot.mk W.f (C x - X) := by
  refine .of_mul_eq_one (AdjoinRoot.mk W.f (C (W.f.eval x)⁻¹ * W.fCofactor x)) ?_
  rw [← map_mul, mul_left_comm,
    show (1 : W.A) = AdjoinRoot.mk W.f (1 - C (eval x W.f)⁻¹ * W.f) by simp]
  congr 1
  have h1 : (C x - X) * W.fCofactor x = C (W.f.eval x) - W.f := by
    linear_combination -W.fCofactor_mul_eq x
  rw [h1, mul_sub, ← C_mul, inv_mul_cancel₀ h, map_one]

section

variable [W.IsCharNeTwoNF]

lemma y_eq_zero_of_eval_f_eq_zero {x y : K} (h : W.Equation x y) (hf : W.f.eval x = 0) :
    y = 0 := by
  rwa [equation_iff_eval_f_eq_sq, hf, eq_comm, sq_eq_zero_iff] at h

variable [W.IsElliptic]

lemma isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero {x : K} (h : W.f.eval x = 0) :
    IsUnit <| AdjoinRoot.mk W.f <| C x - X + W.fCofactor x := by
  rw [isUnit_mk_iff W h]
  have H₀ : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := deriv_f_ne_zero W h
  have H₁ : eval x (C x - X + W.fCofactor x) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    rw [eval_add, W.eval_fCofactor_self]; simp
  have H₂ : (AdjoinRoot.mk (W.fCofactor x)) (C x - X + W.fCofactor x) =
      AdjoinRoot.mk (W.fCofactor x) (C x - X) := by
    simp
  rw [H₁, H₂, isUnit_iff_ne_zero]
  refine ⟨H₀, ?_⟩
  let u := AdjoinRoot.mk (W.fCofactor x) <|
    C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (X + C (2 * x + W.a₂))
  rw [isUnit_iff_exists_inv]
  refine ⟨u, ?_⟩
  rw [← map_mul]
  have : (C x - X) * (C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (X + C (2 * x + W.a₂))) =
      C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (-W.fCofactor x) + 1 := by
    rw [mul_left_comm]
    apply_fun (C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) * ·) using
      mul_right_injective₀ <| C_ne_zero.mpr H₀
    dsimp only
    rw [mul_add _ _ 1]
    simp_rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ H₀, map_one, one_mul, mul_one]
    simp only [C_eq_algebraMap, fCofactor]
    algebra
  rw [this, map_add, map_one, map_mul, map_neg]
  simp

lemma nonsingular_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.Nonsingular x 0 :=
  (equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp
    (by rw [equation_iff_eval_f_eq_sq, hx]; ring)

end

abbrev M : Type _ := Units.modPow W.A 2

noncomputable instance : CommGroup W.M := inferInstance

lemma M.sq_eq_one (m : W.M) : m ^ 2 = 1 := Units.modPow.pow_eq_one m

lemma M.mul_self (m : W.M) : m * m = 1 := by rw [← sq, sq_eq_one]

@[simp] lemma M.inv_eq_self (m : W.M) : m⁻¹ = m := inv_eq_of_mul_eq_one_right (M.mul_self m)

variable [DecidableEq K] [W.IsCharNeTwoNF]

section μ₀

variable [W.IsElliptic]

noncomputable def μX (x : K) : W.M :=
  if hx : W.f.eval x = 0
    then (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit
    else (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit

@[simp] lemma μX_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.μX x = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit := by
  simp only [μX, dif_pos hx]

@[simp] lemma μX_of_eval_f_ne_zero {x : K} (hx : W.f.eval x ≠ 0) :
    W.μX x = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit := by
  simp only [μX, dif_neg hx]

noncomputable def μ₀ : W.Point → W.M
  | 0 => 1
  | .some x _ _ => W.μX x

@[simp] lemma μ₀_zero : W.μ₀ 0 = 1 := rfl

@[simp] lemma μ₀_some {x y : K} (h : W.Nonsingular x y) : W.μ₀ (.some x y h) = W.μX x := rfl

end μ₀

lemma Point.some_add_some_add_some_eq_zero {xP yP xQ yQ xR yR : K}
    (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) :
    ∃ pol, (X - C xP) * (X - C xQ) * (X - C xR) = W.f - pol ^ 2 ∧ pol.natDegree ≤ 1 := by
  refine ⟨linePolynomial xP yP <| W.slope xP xQ yP yQ, ?_, ?_⟩
  · have hgeneric : ¬(xP = xQ ∧ yP = W.negY xQ yQ) := by
      by_contra H
      simp [add_of_Y_eq H.1 H.2] at hPQR
    have := addPolynomial_slope hP.1 hQ.1 hgeneric |>.symm
    rw [neg_eq_iff_eq_neg] at this
    convert this using 1
    · congr
      rw [add_eq_zero_iff_eq_neg, neg_some, add_some hgeneric] at hPQR
      grind
    · simp [addPolynomial, polynomial]
  · simp only [linePolynomial, natDegree_add_C]
    compute_degree

open Point in
private lemma xQ_ne_xP_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h : W.f.eval xP = 0) :
    xQ ≠ xP := by
  contrapose! hPQR
  rw! [hPQR] at hQ ⊢
  rw! [y_eq_zero_of_eval_f_eq_zero hP.1 h, y_eq_zero_of_eval_f_eq_zero hQ.1 h]
  rw [add_self_of_Y_eq <| by simp, zero_add]
  exact some_ne_zero hR

open Point in

private lemma f_eq_prod_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.f = (X - C xP) * (X - C xQ) * (X - C xR) := by
  have hPQ : xQ ≠ xP := xQ_ne_xP_of_eval_f_eq_zero hP hQ hR hPQR h₁
  obtain ⟨pol, hpol, hpol₁⟩ := Point.some_add_some_add_some_eq_zero hP hQ hR hPQR
  have hpol₀ : pol = 0 := by
    refine pol.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {xP, xQ} (fun x hx ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      apply_fun (·.eval x) at hpol
      rcases hx with rfl | rfl <;>
        rw [eval_sub, ‹eval x (f W) = 0›] at hpol <;>
        simpa using hpol
    · grind
  rwa [hpol₀, zero_pow two_ne_zero, sub_zero, eq_comm] at hpol

private lemma exists_pol_of_eq_two_smul {x y : K} (h : W.Nonsingular x y) {P : W.Point}
    (hP : Point.some x y h = 2 • P) :
    ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  match P with
  | 0 => simp at hP
  | .some ξ η h' =>
    rw [← sub_eq_zero, sub_eq_add_neg, two_smul, neg_add, ← add_assoc, add_rotate,
      Point.neg_some] at hP
    have H : W.Nonsingular ξ (W.negY ξ η) := (nonsingular_neg ξ η).mpr h'
    obtain ⟨pol, hpol, hpol₁⟩ := Point.some_add_some_add_some_eq_zero H H h hP
    rw [← sq] at hpol
    obtain ⟨l, m, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hpol₁
    exact ⟨_, _, _, hpol⟩

variable [W.IsElliptic]

section μ₀_helper_lemmas

open Point

lemma μ₀_mul_eq_one (P : W.Point) : W.μ₀ P * W.μ₀ (-P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => rw [Point.neg_some h, μ₀_some, μ₀_some, M.mul_self]

variable {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ)
  (hR : W.Nonsingular xR yR) (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0)

include hPQR

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  have hf := f_eq_prod_of_eval_f_eq_zero hP hQ hR hPQR h₁ h₂
  have h₃ : W.f.eval xR = 0 := by rw [hf]; simp
  obtain ⟨hfcP, hfcQ, hfcR⟩ := W.fCofactor_eq_of_f_eq hf
  rw [μX_of_eval_f_eq_zero h₁, μX_of_eval_f_eq_zero h₂, μX_of_eval_f_eq_zero h₃,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  simp only [hfcP, hfcQ, hfcR,
    show ∀ (a b c : K), C a - X + (X - C b) * (X - C c) =
      (X - C b) * (X - C c) - (X - C a) by intro a b c; ring]
  rw [map_sub, map_sub _ _ (X - C xQ), map_sub _ _ (X - C xR)]
  simp only [map_mul]
  rw [← sq_add_add_eq_mul_mul_of_mul_mul_eq_zero <| by rw [← map_mul, ← map_mul, ← hf]; simp]
  exact ⟨_, rfl⟩

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne (h : W.f.eval xP = 0)
    (hQ₀ : W.f.eval xQ ≠ 0) (hR₀ : W.f.eval xR ≠ 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rw [μX_of_eval_f_eq_zero h, μX_of_eval_f_ne_zero hQ₀, μX_of_eval_f_ne_zero hR₀,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.some_add_some_add_some_eq_zero hP hQ hR hPQR
  obtain ⟨γ, rfl⟩ : ∃ γ, pol = C γ * (X - C xP) := by
    apply_fun (·.eval xP) at hpol
    rw [eval_sub, h] at hpol
    exact exists_eq_C_mul_X_sub_C_of_natDegree_le_one hpol₁ (by simpa using hpol)
  rw [W.f_eq_mul_of_eval_eq_zero h, mul_assoc, mul_comm (W.fCofactor _),
    show (C γ * (X - C xP)) ^ 2 = (X - C xP) * (C γ ^ 2 * (X - C xP)) by ring, ← mul_sub] at hpol
  replace hpol := mul_left_cancel₀ (X_sub_C_ne_zero xP) hpol
  simp only [← map_mul]
  rw [show (C xP - X + fCofactor W xP) * (C xQ - X) * (C xR - X) =
    (fCofactor W xP - (X - C xP)) * (X - C xQ) * (X - C xR) by ring, map_mul, map_mul, map_sub]
  rw [← sq_add_mul_eq_mul_mul_of_mul_eq_zero (e := AdjoinRoot.mk W.f (C γ)) ?H₁ ?H₂]
  case H₁ =>
    rw [← map_mul, mul_comm, ← f_eq_mul_of_eval_eq_zero W h]
    simp
  case H₂ => simp only [← map_mul, ← map_pow, ← map_sub, hpol]
  exact ⟨_, rfl⟩

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero (h : W.f.eval xP = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  by_cases hQ₀ : W.f.eval xQ = 0
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hQ hR hPQR h hQ₀
  by_cases hR₀ : W.f.eval xR = 0
  · rw [mul_right_comm]
    rw [add_right_comm] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hR hQ hPQR h hR₀
  exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne hP hQ hR hPQR h hQ₀ hR₀

lemma μX_mul_mul_eq_one : W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rcases eq_or_ne (W.f.eval xP) 0 with HP | HP
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero hP hQ hR hPQR HP
  rcases eq_or_ne (W.f.eval xQ) 0 with HQ | HQ
  · rw [mul_comm (W.μX xP)]
    rw [add_comm (Point.some xP ..)] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hQ hP hR hPQR HQ
  rcases eq_or_ne (W.f.eval xR) 0 with HR | HR
  · rw [mul_comm, ← mul_assoc]
    rw [add_comm, ← add_assoc] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hR hP hQ hPQR HR
  rw [μX_of_eval_f_ne_zero HP, μX_of_eval_f_ne_zero HQ, μX_of_eval_f_ne_zero HR,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.some_add_some_add_some_eq_zero hP hQ hR hPQR
  simp only [← map_mul, hpol, neg_sub,
    show (C xP - X) * (C xQ - X) * (C xR - X) = -((X - C xP) * (X - C xQ) * (X - C xR))
      by algebra]
  simp

end μ₀_helper_lemmas

lemma μ₀_mul_mul_eq_one_of_add_add_eq_zero {P Q R : W.Point} (hPQR : P + Q + R = 0) :
    μ₀ P * μ₀ Q * μ₀ R = 1 := by
  match P, Q, R with
  | 0, _, _ =>
    rw [zero_add, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, one_mul, hPQR, μ₀_mul_eq_one]
  | .some .., 0, _
  | .some .., .some .., 0 =>
    rw [add_zero, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, mul_one, hPQR, μ₀_mul_eq_one]
  | .some xP yP hP, .some xQ yQ hQ, .some xR yR hR =>
    simp only [μ₀_some]
    exact μX_mul_mul_eq_one hP hQ hR hPQR

noncomputable def μ : Multiplicative W.Point →* W.M :=
  .ofMapMulMulEqOne (f := μ₀ ∘ Multiplicative.toAdd) (by simp) fun P' Q' R' ↦ by
    simp_rw [← toAdd_eq_zero, toAdd_mul, Function.comp_apply]
    exact μ₀_mul_mul_eq_one_of_add_add_eq_zero

@[simp]
lemma μ_apply (P : W.Point) : μ (.ofAdd P) = μ₀ P := rfl

@[simp]
lemma μ₀_two_nsmul (P : W.Point) : W.μ₀ (2 • P) = 1 := by
  rw [← μ_apply, ofAdd_nsmul, map_pow, M.sq_eq_one]

private lemma exists_eq_two_smul_of_identities {x y ξ l m : K} (h : W.Nonsingular x y)
    (H₂ : x + 2 * ξ = l ^ 2 - W.a₂) (H₁ : 2 * x * ξ + ξ ^ 2 = W.a₄ - 2 * l * m)
    (H₀ : x * ξ ^ 2 = -W.a₆ + m ^ 2) :
    ∃ P, Point.some x y h = 2 • P := by
  have h20 : (2 : K) ≠ 0 := Ring.two_ne_zero <| ringChar_ne_two W
  have hy₀ : l * ξ + m ≠ 0 := by
    have hΔ := W.isUnit_Δ.ne_zero
    rw [Δ_of_isCharNeTwoNF W] at hΔ
    contrapose! hΔ

    linear_combination
      (((288 * W.a₄ - 96 * W.a₂ ^ 2) * ξ + (240 * W.a₂ * W.a₄ - 64 * W.a₂ ^ 3 - 432 * W.a₆)) *
          ((l * ξ + m) * hΔ + ξ ^ 2 * H₂ - ξ * H₁ + H₀))
        + (((32 * W.a₂ ^ 2 - 96 * W.a₄) * ξ ^ 2
            + (32 * W.a₂ ^ 3 - 112 * W.a₂ * W.a₄ + 144 * W.a₆) * ξ
            + (16 * W.a₂ ^ 2 * W.a₄ - 64 * W.a₄ ^ 2 + 48 * W.a₂ * W.a₆)) *
          (2 * l * hΔ + 2 * ξ * H₂ - H₁))
  have hy : l * ξ + m ≠ W.negY ξ (l * ξ + m) := by
    rw [negY_of_isCharNeTwoNF]
    grind
  have hsl : W.slope ξ ξ (l * ξ + m) (l * ξ + m) = l := by
    simp only [slope_of_Y_ne rfl hy, a₁_of_isCharNeTwoNF, zero_mul, sub_zero,
      negY_of_isCharNeTwoNF, sub_neg_eq_add, ← two_mul]
    rw [mul_comm] at hy₀
    field_simp
    grobner
  have heq : W.Equation ξ (l * ξ + m) := by
    rw [equation_iff_eval_f_eq_sq, eval_f]
    linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀
  let P : W.Point := .some ξ (l * ξ + m) <| equation_iff_nonsingular.mp heq
  suffices .some x y h = 2 • P ∨ .some x y h = 2 • (-P) from this.casesOn (⟨_, ·⟩) (⟨_, ·⟩)
  simp only [smul_neg, P, two_smul, Point.add_self_of_Y_ne hy, ← Point.X_eq_iff, hsl, addX,
    a₁_of_isCharNeTwoNF, zero_mul, add_zero]
  linear_combination H₂

lemma exists_eq_two_smul_iff {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  refine ⟨fun ⟨P, hP⟩ ↦ exists_pol_of_eq_two_smul h hP, fun ⟨ξ, l, m, H⟩ ↦ ?_⟩
  have H' : X ^ 3 - C (x + 2 * ξ) * X ^ 2 + C (2 * x * ξ + ξ ^ 2) * X - C (x * ξ ^ 2) =
      X ^ 3 - C (l ^ 2 - W.a₂) * X ^ 2 + C (W.a₄ - 2 * l * m) * X - C (-W.a₆ + m ^ 2) := by
    simp only [f] at H
    convert H using 1 <;> { simp only [C_eq_algebraMap]; algebra }
  replace H' n := congrArg (fun p ↦ p.coeff n) H'
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at H'
  exact exists_eq_two_smul_of_identities h (by simpa using congrArg (-·) (H' 2))
    (by simpa using H' 1) (by simpa using congrArg (-·) (H' 0))

lemma exists_eq_two_smul_iff' {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, AdjoinRoot.mk W.f ((X - C ξ) ^ 2 * (X - C x)) =
        AdjoinRoot.mk W.f (-(C l * X + C m) ^ 2) := by
  rw [exists_eq_two_smul_iff]
  refine ⟨fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩, fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩⟩
  · rw [H, map_sub, sub_eq_add_neg, map_neg, add_eq_right]
    simp
  · rw [AdjoinRoot.mk_eq_mk, sub_neg_eq_add] at H
    have hmon : ((X - C ξ) ^ 2 * (X - C x) + (C l * X + C m) ^ 2).Monic := by monicity!
    have hf := eq_of_dvd_of_natDegree_le_of_leadingCoeff H
      (by rw [natDegree_f]; compute_degree!) (by rw [W.monic_f.leadingCoeff, hmon.leadingCoeff])
    linear_combination -hf

section kernel

variable {x y : K} (h : W.Nonsingular x y)

include h

private lemma eq_two_smul_of_μ_eq_one_of_ne (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x ≠ 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_ne_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨r, s, t, hrst⟩ := W.exists_mk_eq z
  rw [hrst] at hz
  have hr : r ≠ 0 := by
    intro rfl
    simp only [map_zero, zero_mul, zero_add, ← map_pow] at hz
    rw [AdjoinRoot.mk_eq_mk_iff_of_degree_lt W.monic_f
      (W.degree_lt_degree_f (by compute_degree!))
      (W.degree_lt_degree_f (by compute_degree!))] at hz
    apply_fun natDegree at hz
    have hd : (C x - X).natDegree = 1 := by compute_degree!
    rw [natDegree_pow, hd] at hz
    lia
  obtain ⟨ξ, l, m, H⟩ := W.exists_X_sub_C_mul_eq r s t hr
  rw [← map_mul] at H
  refine ⟨ξ, l, m, ?_⟩
  apply_fun (fun p ↦ AdjoinRoot.mk W.f (X - C ξ) ^ 2 * p) at hz
  rw [← neg_inj, eq_comm, ← map_pow, ← map_mul, ← map_neg] at hz
  conv_rhs at hz => rw [← map_pow, ← map_mul, ← mul_pow, map_pow, H, ← map_pow, ← map_neg]
  convert hz
  ring

private lemma eq_two_smul_of_μ_eq_one_of_eq (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x = 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_eq_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r, s, hrs⟩ := W.exists_mk_eq' (AdjoinRoot.mk (W.fCofactor x) p)
  rw [← hp, ← map_pow, AdjoinRoot.mk_eq_mk] at hz
  have hdvd : W.fCofactor x ∣ W.f := ⟨X - C x, W.f_eq_mul_of_eval_eq_zero hx⟩
  have hz' : AdjoinRoot.mk (W.fCofactor x) (p ^ 2) =
      AdjoinRoot.mk (W.fCofactor x) (C x - X + W.fCofactor x) :=
    AdjoinRoot.mk_eq_mk.mpr <| hdvd.trans hz
  rw [map_pow, hrs, map_add _ _ (fCofactor ..), AdjoinRoot.mk_self, add_zero] at hz'
  have hr₀ : r ≠ 0 := by
    intro rfl
    rw [map_zero, zero_mul, zero_add, ← map_pow,
      AdjoinRoot.mk_eq_mk_iff_of_degree_lt (W.monic_fCofactor x)
        (W.degree_lt_degree_fCofactor x (by compute_degree!))
        (W.degree_lt_degree_fCofactor x (by compute_degree!))] at hz'
    apply_fun natDegree at hz'
    have hd : (C x - X).natDegree = 1 := by compute_degree!
    rw [natDegree_pow, hd] at hz'
    lia
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz'
  exact ⟨-s / r, 1 / r, -x / r, AdjoinRoot.mk_eq_mk.mpr (W.f_dvd_of_fCofactor_dvd hx hr₀ hz')⟩

lemma eq_two_smul_of_μ_eq_one (hμ : (μ <| .ofAdd <| .some x y h) = 1) :
    ∃ P : W.Point, .some x y h = 2 • P := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · exact eq_two_smul_of_μ_eq_one_of_eq h hμ hx
  · exact eq_two_smul_of_μ_eq_one_of_ne h hμ hx

end kernel

lemma ker_μ_eq : (μ (W := W)).ker = (nsmulAddMonoidHom 2).range.toSubgroup := by
  ext P'
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  rw [MonoidHom.mem_ker, μ_apply, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
    AddMonoidHom.mem_range]
  simp only [nsmulAddMonoidHom_apply]
  constructor
  · match P with
    | 0 => exact fun _ ↦ ⟨0, by simp⟩
    | .some x y h => exact fun hμ ↦ (eq_two_smul_of_μ_eq_one h hμ).imp fun Q hQ ↦ hQ.symm
  · rintro ⟨Q, rfl⟩
    exact μ₀_two_nsmul Q

lemma finite_index_range_nsmulAddMonoidHom_two_iff :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex ↔ Finite (μ (W := W)).range := by
  rw [← AddSubgroup.finiteIndex_toSubgroup_iff, ← ker_μ_eq,
    Equiv.finite_iff (QuotientGroup.quotientKerEquivRange (μ (W := W))).symm.toEquiv]
  exact Subgroup.finiteIndex_iff_finite_quotient

lemma two_nsmul_some_eq_zero {x : K} (hx : W.f.eval x = 0) :
    (2 : ℕ) • (Point.some _ _ (W.nonsingular_of_eval_f_eq_zero hx) : W.Point) = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  refine ⟨rfl, ?_⟩
  rw [negY_of_isCharNeTwoNF, neg_zero]

lemma y_eq_zero_of_two_nsmul_eq_zero {x y : K} (h : W.Nonsingular x y)
    (h2 : (2 : ℕ) • (Point.some _ _ h : W.Point) = 0) :
    y = 0 := by
  have h20 : (2 : K) ≠ 0 := Ring.two_ne_zero <| ringChar_ne_two W
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at h2
  have hy : 2 * y = 0 := by linear_combination h2.2.trans (negY_of_isCharNeTwoNF ..)
  rcases mul_eq_zero.mp hy with h' | h'
  · exact absurd h' h20
  · exact h'

theorem card_ker_nsmul_two :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker =
      Nat.card {x : K // W.f.eval x = 0} + 1 := by
  have hfin : Finite {x : K | W.f.eval x = 0} :=
    Set.Finite.to_subtype (Polynomial.finite_setOfPred_isRoot W.f_ne_zero)
  set pt : {x : K | W.f.eval x = 0} → W.Point :=
    fun x ↦ Point.some _ _ (W.nonsingular_of_eval_f_eq_zero x.2)
  have hinj : Function.Injective pt := by
    intro a b hab
    exact Subtype.ext ((Point.some.injEq _ _ _ _ _ _).mp hab).1

  have hset : ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point) =
      insert 0 (Set.range pt) := by
    ext P
    constructor
    · intro hP
      induction P with
      | zero => exact Set.mem_insert _ _
      | some x y h =>
        have hy := W.y_eq_zero_of_two_nsmul_eq_zero h hP
        subst hy
        have hx : W.f.eval x = 0 := by
          have := (W.equation_iff_eval_f_eq_sq x 0).mp h.1
          simpa using this
        exact Set.mem_insert_of_mem _ ⟨⟨x, hx⟩, rfl⟩
    · intro hP
      rcases Set.mem_insert_iff.mp hP with rfl | ⟨x, rfl⟩
      · exact zero_mem _
      · exact W.two_nsmul_some_eq_zero x.2
  calc Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker
      = ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point).ncard :=
        Nat.card_coe_set_eq _
    _ = (insert 0 (Set.range pt)).ncard := by rw [hset]
    _ = (Set.range pt).ncard + 1 :=
        Set.ncard_insert_of_notMem (by intro ⟨x, hx⟩; exact Point.some_ne_zero _ hx)
    _ = Nat.card {x : K // W.f.eval x = 0} + 1 := by
        rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj]
        rfl

section Step5

noncomputable def normM : W.M →* Units.modPow K 2 :=
  Units.modPow.map (Algebra.norm K) 2

lemma normM_μX_eq_one {x y : K} (h : W.Equation x y) : W.normM (W.μX x) = 1 := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, normM, Units.modPow.map_unit, Units.modPow.unit_eq_one_iff]
    exact ⟨3 * x ^ 2 + 2 * W.a₂ * x + W.a₄, (W.norm_mk_C_sub_X_add_fCofactor hx).symm⟩
  · rw [μX_of_eval_f_ne_zero hx, normM, Units.modPow.map_unit, Units.modPow.unit_eq_one_iff]
    exact ⟨y, by rw [W.norm_mk_C_sub_X, (equation_iff_eval_f_eq_sq W x y).mp h]⟩

@[simp]
lemma normM_μ₀_eq_one (P : W.Point) : W.normM (W.μ₀ P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => exact normM_μX_eq_one h.1

lemma range_μ_le_ker_normM : (μ (W := W)).range ≤ (normM (W := W)).ker := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [MonoidHom.mem_ker, μ_apply]
  exact normM_μ₀_eq_one P

end Step5

end WeierstrassCurve.Affine

section Cubic

open Polynomial

variable {L Γ : Type*} [CommRing L] [Nontrivial L] [LinearOrderedCommGroupWithZero Γ]
  (ν : Valuation L Γ) {t a b c : L}

private lemma cubic_coeff_le_one (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1) :
    ∀ i < (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree,
      ν ((X ^ 3 + C a * X ^ 2 + C b * X + C c).coeff i) ≤ 1 := by
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  intro i hi
  rw [hdeg] at hi
  interval_cases i <;> simp [ha, hb, hc]

private lemma Valuation.map_cubic_of_one_lt (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1)
    (ht : 1 < ν t) :
    ν (t ^ 3 + a * t ^ 2 + b * t + c) = ν t ^ 3 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  have h := ν.map_eval_eq_of_one_lt hp (cubic_coeff_le_one ν ha hb hc) ht
  rw [hdeg] at h
  simpa using h

private lemma Valuation.le_one_of_root_cubic (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) :
    ν t ≤ 1 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  refine ν.le_one_of_root_monic hp (cubic_coeff_le_one ν ha hb hc) (by rw [hdeg]; norm_num) ?_
  simpa using heq

end Cubic

namespace WeierstrassCurve.Affine

open IsDedekindDomain Polynomial UniqueFactorizationMonoid

variable {K : Type*} [Field K] (W : Affine K)


def badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] :
    Set (HeightOneSpectrum R) :=
  {v | v.valuation K 2 ≠ 1} ∪ {v | v.valuation K W.Δ ≠ 1} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆

lemma finite_badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes R).Finite :=
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two W)
  ((((HeightOneSpectrum.finite_setOf_valuation_ne_one h2).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one W.isUnit_Δ.ne_zero)).union
      (HeightOneSpectrum.Support.finite R W.a₂)).union
        (HeightOneSpectrum.Support.finite R W.a₄)).union
          (HeightOneSpectrum.Support.finite R W.a₆)

open WithZero in

def discBadPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] : Set (HeightOneSpectrum R) :=
  {v | ¬ exp (-1 : ℤ) ≤ v.valuation K W.f.discr} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆

def badPrimes₂ (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] : Set (HeightOneSpectrum R) :=
  W.discBadPrimes R ∪ {v | v.valuation K 2 ≠ 1}

open WithZero in

lemma finite_discBadPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.discBadPrimes R).Finite :=
  have h : {v : HeightOneSpectrum R | ¬ exp (-1 : ℤ) ≤ v.valuation K W.f.discr} ⊆
      {v | v.valuation K W.f.discr ≠ 1} := fun v hv he ↦
    hv ((le_of_le_of_eq (exp_le_exp.mpr (by lia)) exp_zero).trans he.ge)
  ((((HeightOneSpectrum.finite_setOf_valuation_ne_one W.discr_f_ne_zero).subset h).union
    (HeightOneSpectrum.Support.finite R W.a₂)).union
      (HeightOneSpectrum.Support.finite R W.a₄)).union
        (HeightOneSpectrum.Support.finite R W.a₆)

lemma finite_badPrimes₂ (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes₂ R).Finite :=
  (W.finite_discBadPrimes R).union <|
    HeightOneSpectrum.finite_setOf_valuation_ne_one <| Ring.two_ne_zero (ringChar_ne_two W)

lemma normM_neg_one : W.normM (QuotientGroup.mk (-1 : W.Aˣ)) = QuotientGroup.mk (-1 : Kˣ) := by
  have hnorm : Algebra.norm K (-1 : W.A) = -1 := by
    rw [show (-1 : W.A) = algebraMap K W.A (-1) by simp, Algebra.norm_algebraMap, W.finrank_A]
    norm_num
  rw [normM, Units.modPow.map_mk]
  congr 1
  ext
  rw [Units.coe_map]
  simpa using hnorm

lemma normM_neg_one_ne_one (h : ¬ IsSquare (-1 : K)) :
    W.normM (QuotientGroup.mk (-1 : W.Aˣ)) ≠ 1 := by
  rw [W.normM_neg_one, Ne, Units.modPow.mk_eq_one_iff_isSquare]
  simpa using h

open WithZero in

lemma discBadPrimes_eq_empty (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] (ha₂ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₂ ≤ 1)
    (ha₄ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₄ ≤ 1)
    (ha₆ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₆ ≤ 1)
    (hd : ∀ v : HeightOneSpectrum R, exp (-1 : ℤ) ≤ v.valuation K W.f.discr) :
    W.discBadPrimes R = ∅ := by
  rw [discBadPrimes, Set.eq_empty_iff_forall_notMem]
  rintro v (((hv | hv) | hv) | hv) <;>
    simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_ofPred_eq] at hv
  exacts [hv (hd v), absurd hv (not_lt.mpr (ha₂ v)), absurd hv (not_lt.mpr (ha₄ v)),
    absurd hv (not_lt.mpr (ha₆ v))]

lemma discBadPrimes_eq_empty_of_squarefree (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] [IsPrincipalIdealRing R]
    (ha₂ : W.a₂ ∈ (algebraMap R K).range) (ha₄ : W.a₄ ∈ (algebraMap R K).range)
    (ha₆ : W.a₆ ∈ (algebraMap R K).range) {δ : R} (hδ : algebraMap R K δ = W.f.discr)
    (hsq : Squarefree δ) :
    W.discBadPrimes R = ∅ := by
  obtain ⟨a₂, ha₂⟩ := ha₂
  obtain ⟨a₄, ha₄⟩ := ha₄
  obtain ⟨a₆, ha₆⟩ := ha₆
  refine W.discBadPrimes_eq_empty R (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_)
  · rw [← ha₂]; exact v.valuation_le_one a₂
  · rw [← ha₄]; exact v.valuation_le_one a₄
  · rw [← ha₆]; exact v.valuation_le_one a₆
  · rw [← hδ]
    exact v.exp_neg_one_le_valuation_algebraMap (v.notMem_pow_two_of_squarefree hsq)

section BadPrimes

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R}

lemma valuation_a₂_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inl (.inr hlt)))

lemma valuation_a₄_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inr hlt))

lemma valuation_a₆_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inr hlt)

lemma valuation_Δ_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.Δ = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inr hne))))

lemma valuation_two_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inl hne))))

lemma valuation_discr_eq_one_of_notMem_badPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    v.valuation K W.f.discr = 1 := by
  have h16 : v.valuation K 16 = 1 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num, map_pow,
      W.valuation_two_eq_one_of_notMem_badPrimes R hv, one_pow]
  have hΔ := W.valuation_Δ_eq_one_of_notMem_badPrimes R hv
  rwa [W.Δ_eq_discr_f, map_mul, h16, one_mul] at hΔ

open WithZero in
lemma exp_neg_one_le_valuation_discr_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    exp (-1 : ℤ) ≤ v.valuation K W.f.discr :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl hne)))

lemma valuation_a₂_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inl (.inr hlt)))

lemma valuation_a₄_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inr hlt))

lemma valuation_a₆_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inr hlt)

lemma notMem_discBadPrimes_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    v ∉ W.discBadPrimes R :=
  fun h ↦ hv (.inl h)

lemma valuation_two_eq_one_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne ↦ hv (.inr hne)

lemma two_notMem_asIdeal_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    (2 : R) ∉ v.asIdeal := by
  have h := W.valuation_two_eq_one_of_notMem_badPrimes₂ R hv
  rw [← map_ofNat (algebraMap R K) 2] at h
  exact v.valuation_eq_one_iff_notMem.mp h

lemma discBadPrimes_subset_badPrimes₂ : W.discBadPrimes R ⊆ W.badPrimes₂ R :=
  Set.subset_union_left

open WithZero in

lemma badPrimes₂_subset_badPrimes [W.IsCharNeTwoNF] : W.badPrimes₂ R ⊆ W.badPrimes R := by
  refine fun v hv ↦ by_contra fun hb ↦ ?_
  rcases hv with (((hd | h) | h) | h) | h2
  · exact hd <| (le_of_le_of_eq (exp_le_exp.mpr (by lia)) exp_zero).trans
      (W.valuation_discr_eq_one_of_notMem_badPrimes R hb).ge
  · exact hb (.inl (.inl (.inr h)))
  · exact hb (.inl (.inr h))
  · exact hb (.inr h)
  · exact hb (.inl (.inl (.inl (.inl h2))))

end BadPrimes

section DerivativeUnit

lemma valuation_discr_le_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ)
    (ha₂ : ν W.a₂ ≤ 1) (ha₄ : ν W.a₄ ≤ 1) (ha₆ : ν W.a₆ ≤ 1) : ν W.f.discr ≤ 1 := by
  have h : W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ - 27 * W.a₆ ^ 2
      + 18 * W.a₂ * W.a₄ * W.a₆ ∈ ν.integer :=
    add_mem (sub_mem (sub_mem (sub_mem (mul_mem (pow_mem ha₂ 2) (pow_mem ha₄ 2))
      (mul_mem (ofNat_mem _ 4) (pow_mem ha₄ 3))) (mul_mem (mul_mem (ofNat_mem _ 4)
        (pow_mem ha₂ 3)) ha₆)) (mul_mem (ofNat_mem _ 27) (pow_mem ha₆ 2)))
      (mul_mem (mul_mem (mul_mem (ofNat_mem _ 18) ha₂) ha₄) ha₆)
  rw [W.discr_f]
  exact h

open WithZero in
private lemma eq_one_of_le_one_of_exp_neg_one_le_sq {t : ℤᵐ⁰} (h1 : t ≤ 1)
    (h2 : exp (-1) ≤ t ^ 2) : t = 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at h2
  rw [← exp_log ht0] at h1 h2 ⊢
  rw [← exp_nsmul, two_nsmul] at h2
  rw [← exp_zero] at h1
  rw [exp_eq_one]
  have h1' := exp_le_exp.mp h1
  have h2' := exp_le_exp.mp h2
  lia

open WithZero in

lemma valuation_deriv_eval_eq_one (ν : Valuation K ℤᵐ⁰) {x : K} (hx : W.f.eval x = 0)
    (ha₂ : ν W.a₂ ≤ 1) (ha₄ : ν W.a₄ ≤ 1) (ha₆ : ν W.a₆ ≤ 1)
    (hd : exp (-1) ≤ ν W.f.discr) :
    ν (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1 := by
  have hx1 : ν x ≤ 1 := by
    rw [eval_f] at hx
    exact ν.le_one_of_root_cubic ha₂ ha₄ ha₆ hx
  have hfx : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∈ ν.integer :=
    add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hx1 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) ha₂) hx1)) ha₄
  have hcd' : (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) ∈ ν.integer :=
    sub_mem (pow_mem (add_mem hx1 ha₂) 2) (mul_mem (ofNat_mem _ 4)
      (add_mem (add_mem (pow_mem hx1 2) (mul_mem ha₂ hx1)) ha₄))
  have hcd : ν (W.fCofactor x).discr ≤ 1 := by rw [W.discr_fCofactor x]; exact hcd'
  rw [W.discr_f_eq_discr_fCofactor_mul_sq hx, map_mul, map_pow] at hd
  exact eq_one_of_le_one_of_exp_neg_one_le_sq hfx (hd.trans (mul_le_of_le_one_left' hcd))

end DerivativeUnit

section RingOfIntegers

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
  [IsFractionRing R K]

noncomputable abbrev ringOfIntegersFactor (p : W.f.Factors) : Type _ :=
  integralClosure R ((AdjoinRoot (p : K[X])))

instance isDedekindDomain_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsDedekindDomain (W.ringOfIntegersFactor R p) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isDedekindDomain R K ((AdjoinRoot (p : K[X]))) _

instance isFractionRing_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsFractionRing (W.ringOfIntegersFactor R p) ((AdjoinRoot (p : K[X]))) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isFractionRing_of_finite_extension R K ((AdjoinRoot (p : K[X]))) _

instance instIsTorsionFreeRingOfIntegersFactor (p : W.f.Factors) :
    Module.IsTorsionFree R (W.ringOfIntegersFactor R p) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  have hinj : Function.Injective (algebraMap R ((AdjoinRoot (p : K[X])))) := by
    rw [IsScalarTower.algebraMap_eq R K ((AdjoinRoot (p : K[X])))]
    exact ((algebraMap K (AdjoinRoot (p : K[X])))).injective.comp (IsFractionRing.injective R K)
  exact fun a b hab ↦ hinj (congrArg Subtype.val hab)

lemma valuation_algebraMap_eq [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) (z : K) :
    (w.below R).valuation K z ^ ((w.below R).asIdeal.ramificationIdx' w.asIdeal) =
      w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) z) :=
  HeightOneSpectrum.valuation_liesOver _ _ _ z

lemma valuation_algebraMap_le_one [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) {z : K}
    (hz : (w.below R).valuation K z ≤ 1) :
    w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) z) ≤ 1 := by
  rw [← W.valuation_algebraMap_eq R p w z]
  simpa using pow_le_pow_left' hz _

lemma below_notMem_of_notMem_primesAbove [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    {S : Set (HeightOneSpectrum R)} {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
    (hw : w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) : w.below R ∉ S :=
  fun hv ↦ hw ((HeightOneSpectrum.mem_primesAbove_iff R _ _ w).mpr hv)

lemma root_cubic_eq_zero (p : W.f.Factors) :
    (AdjoinRoot.root (p : K[X])) ^ 3 + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (AdjoinRoot.root (p : K[X])) ^ 2 + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ * (AdjoinRoot.root (p : K[X])) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆ = 0 := by
  have hz : AdjoinRoot.mk (p : K[X]) W.f = 0 :=
    AdjoinRoot.mk_eq_zero.mpr p.dvd
  simpa [f, AdjoinRoot.algebraMap_eq] using hz

lemma deriv_root_mul_eq_discr_f (p : W.f.Factors) :
    (3 * (AdjoinRoot.root (p : K[X])) ^ 2 + 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (AdjoinRoot.root (p : K[X])) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄)
        * ((2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 2 - 6 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄) * (AdjoinRoot.root (p : K[X])) ^ 2
          + (2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 3 - 7 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ + 9 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆) * (AdjoinRoot.root (p : K[X]))
          + ((algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ - 4 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ ^ 2 + 3 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆)) =
      (algebraMap K (AdjoinRoot (p : K[X]))) W.f.discr := by
  have hd : (algebraMap K (AdjoinRoot (p : K[X]))) W.f.discr = (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ ^ 2 - 4 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ ^ 3
      - 4 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 3 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆ - 27 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆ ^ 2
      + 18 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆ := by
    rw [W.discr_f]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  rw [hd]
  linear_combination (-(18 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ - 6 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 2) * (AdjoinRoot.root (p : K[X]))
    - (15 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ - 4 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 3 - 27 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆)) * W.root_cubic_eq_zero p

lemma mk_fCofactor_eq (p : W.f.Factors) (x : K) :
    AdjoinRoot.mk (p : K[X]) (W.fCofactor x) =
      (AdjoinRoot.root (p : K[X])) ^ 2 + ((algebraMap K (AdjoinRoot (p : K[X]))) x + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂) * (AdjoinRoot.root (p : K[X])) + ((algebraMap K (AdjoinRoot (p : K[X]))) x ^ 2 + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X]))) x + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄) := by
  simp only [fCofactor, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← AdjoinRoot.algebraMap_eq]

variable [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
  {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
  (ha₂ : (w.below R).valuation K W.a₂ ≤ 1) (ha₄ : (w.below R).valuation K W.a₄ ≤ 1)
  (ha₆ : (w.below R).valuation K W.a₆ ≤ 1) (hd : (w.below R).valuation K W.f.discr = 1)

  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include ha₂ ha₄ ha₆ in

lemma valuation_root_le_one : w.valuation ((AdjoinRoot (p : K[X]))) ((AdjoinRoot.root (p : K[X]))) ≤ 1 :=
  Valuation.le_one_of_root_cubic _
    (W.valuation_algebraMap_le_one R p w ha₂)
    (W.valuation_algebraMap_le_one R p w ha₄)
    (W.valuation_algebraMap_le_one R p w ha₆)
    (W.root_cubic_eq_zero p)

lemma valuation_algebraMap_eq_one {z : K} (hz : (w.below R).valuation K z = 1) :
    w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) z) = 1 := by
  rw [← W.valuation_algebraMap_eq R p w z, hz, one_pow]

include ha₂ ha₄ ha₆ in

lemma valuation_deriv_root_le_one :
    w.valuation ((AdjoinRoot (p : K[X]))) (3 * (AdjoinRoot.root (p : K[X])) ^ 2 + 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (AdjoinRoot.root (p : K[X])) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄) ≤ 1 := by
  have ht := W.valuation_root_le_one R p ha₂ ha₄ ha₆
  have h : 3 * (AdjoinRoot.root (p : K[X])) ^ 2 + 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (AdjoinRoot.root (p : K[X])) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ ∈ (w.valuation ((AdjoinRoot (p : K[X])))).integer :=
    add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem ht 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) (W.valuation_algebraMap_le_one R p w ha₂)) ht))
      (W.valuation_algebraMap_le_one R p w ha₄)
  exact h

include ha₂ ha₄ ha₆ hd in

lemma valuation_deriv_root_eq_one :
    w.valuation ((AdjoinRoot (p : K[X]))) (3 * (AdjoinRoot.root (p : K[X])) ^ 2 + 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (AdjoinRoot.root (p : K[X])) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄) = 1 := by
  set L := (AdjoinRoot (p : K[X]))
  set ν := w.valuation L
  set t := (AdjoinRoot.root (p : K[X]))
  set A₂ := algebraMap K L W.a₂
  set A := algebraMap K L W.a₄
  set B := algebraMap K L W.a₆
  have hA₂ : ν A₂ ≤ 1 := W.valuation_algebraMap_le_one R p w ha₂
  have hA : ν A ≤ 1 := W.valuation_algebraMap_le_one R p w ha₄
  have hB : ν B ≤ 1 := W.valuation_algebraMap_le_one R p w ha₆
  have ht : ν t ≤ 1 := W.valuation_root_le_one R p ha₂ ha₄ ha₆

  have hD : ν (3 * t ^ 2 + 2 * A₂ * t + A) ≤ 1 :=
    W.valuation_deriv_root_le_one R p ha₂ ha₄ ha₆
  have hC : (2 * A₂ ^ 2 - 6 * A) * t ^ 2 + (2 * A₂ ^ 3 - 7 * A₂ * A + 9 * B) * t
      + (A₂ ^ 2 * A - 4 * A ^ 2 + 3 * A₂ * B) ∈ ν.integer := by
    refine add_mem (add_mem (mul_mem ?_ (pow_mem ht 2)) (mul_mem ?_ ht)) ?_
    · exact sub_mem (mul_mem (ofNat_mem _ 2) (pow_mem hA₂ 2)) (mul_mem (ofNat_mem _ 6) hA)
    · exact add_mem (sub_mem (mul_mem (ofNat_mem _ 2) (pow_mem hA₂ 3))
        (mul_mem (mul_mem (ofNat_mem _ 7) hA₂) hA)) (mul_mem (ofNat_mem _ 9) hB)
    · exact add_mem (sub_mem (mul_mem (pow_mem hA₂ 2) hA)
        (mul_mem (ofNat_mem _ 4) (pow_mem hA 2))) (mul_mem (mul_mem (ofNat_mem _ 3) hA₂) hB)
  refine ν.eq_one_of_mul_eq_one hD hC ?_
  rw [deriv_root_mul_eq_discr_f]
  exact W.valuation_algebraMap_eq_one R p hd

include ha₂ ha₄ ha₆ hderiv in

lemma valuation_cofactor_eq_one {x : K}
    (hx : w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x) ≤ 1)
    (hlt : w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x - (AdjoinRoot.root (p : K[X]))) < 1) :
    w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x ^ 2 + (AdjoinRoot.root (p : K[X])) * (algebraMap K (AdjoinRoot (p : K[X]))) x + (AdjoinRoot.root (p : K[X])) ^ 2
      + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * ((algebraMap K (AdjoinRoot (p : K[X]))) x + (AdjoinRoot.root (p : K[X]))) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄) = 1 := by
  set L := (AdjoinRoot (p : K[X]))
  set ν := w.valuation L
  set t := (AdjoinRoot.root (p : K[X]))
  set s := algebraMap K L x
  set A₂ := algebraMap K L W.a₂
  set A := algebraMap K L W.a₄
  have hA₂ : ν A₂ ≤ 1 := W.valuation_algebraMap_le_one R p w ha₂
  have ht : ν t ≤ 1 := W.valuation_root_le_one R p ha₂ ha₄ ha₆
  have h2t : s + 2 * t + A₂ ∈ ν.integer :=
    add_mem (add_mem hx (mul_mem (ofNat_mem _ 2) ht)) hA₂
  have hlt' : ν ((s - t) * (s + 2 * t + A₂)) < ν (3 * t ^ 2 + 2 * A₂ * t + A) := by
    rw [hderiv, map_mul]
    exact (mul_le_of_le_one_right' h2t).trans_lt hlt
  rw [show s ^ 2 + t * s + t ^ 2 + A₂ * (s + t) + A
      = (s - t) * (s + 2 * t + A₂) + (3 * t ^ 2 + 2 * A₂ * t + A) by ring,
    ν.map_add_eq_of_lt_right hlt', hderiv]

include ha₂ ha₄ ha₆ in

lemma valuation_projFactor_torsion_eq_one {x : K} (hx : W.f.eval x = 0)
    (hdx : (w.below R).valuation K (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1) :
    w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x - (AdjoinRoot.root (p : K[X])) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x)) = 1 := by
  rw [W.mk_fCofactor_eq p x]
  set L := (AdjoinRoot (p : K[X]))
  set ν := w.valuation L
  set t := (AdjoinRoot.root (p : K[X]))
  set s := algebraMap K L x with hsdef
  set A₂ := algebraMap K L W.a₂ with hA₂def
  set A := algebraMap K L W.a₄ with hAdef
  set B := algebraMap K L W.a₆ with hBdef
  have hA₂ : ν A₂ ≤ 1 := W.valuation_algebraMap_le_one R p w ha₂
  have hA : ν A ≤ 1 := W.valuation_algebraMap_le_one R p w ha₄
  have hB : ν B ≤ 1 := W.valuation_algebraMap_le_one R p w ha₆
  have ht : ν t ≤ 1 := W.valuation_root_le_one R p ha₂ ha₄ ha₆

  have hderiv : ν (3 * s ^ 2 + 2 * A₂ * s + A) = 1 := by
    simpa only [map_add, map_mul, map_pow, map_ofNat]
      using W.valuation_algebraMap_eq_one R p (w := w) hdx

  have hs : s ^ 3 + A₂ * s ^ 2 + A * s + B = 0 := by
    rw [hsdef, hA₂def, hAdef, hBdef, ← W.map_eval_f, hx, map_zero]
  have hs1 : ν s ≤ 1 := ν.le_one_of_root_cubic hA₂ hA hB hs
  have hprod : (s - t) * (t ^ 2 + (s + A₂) * t + (s ^ 2 + A₂ * s + A)) = 0 := by
    linear_combination hs - W.root_cubic_eq_zero p
  rcases mul_eq_zero.mp hprod with h0 | h0
  ·
    rw [h0, zero_add, show t ^ 2 + (s + A₂) * t + (s ^ 2 + A₂ * s + A)
        = 3 * s ^ 2 + 2 * A₂ * s + A by linear_combination -(t + 2 * s + A₂) * h0, hderiv]
  ·
    rw [h0, add_zero]
    have hst : s - t ∈ ν.integer := sub_mem hs1 ht
    have h2t : 2 * s + t + A₂ ∈ ν.integer :=
      add_mem (add_mem (mul_mem (ofNat_mem _ 2) hs1) ht) hA₂
    refine ν.eq_one_of_mul_eq_one hst h2t ?_
    rw [show (s - t) * (2 * s + t + A₂) = 3 * s ^ 2 + 2 * A₂ * s + A by linear_combination -h0,
      hderiv]

end RingOfIntegers

section Core

variable [W.IsElliptic] [W.IsCharNeTwoNF]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (p : W.f.Factors)
  {x y : K} (h : W.Equation x y) (hx : W.f.eval x ≠ 0)
  (u : (AdjoinRoot (p : K[X]))ˣ)
  (hu : (u : AdjoinRoot (p : K[X])) =
    algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]))
  (w : HeightOneSpectrum (W.ringOfIntegersFactor R p))
  (ha₂ : (w.below R).valuation K W.a₂ ≤ 1) (ha₄ : (w.below R).valuation K W.a₄ ≤ 1)
  (ha₆ : (w.below R).valuation K W.a₆ ≤ 1)

  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include h hx hu ha₂ ha₄ ha₆

lemma even_valuationOfNeZero_sub_root_of_one_lt
    (hx' : 1 < w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  set L := (AdjoinRoot (p : K[X]))
  set ν := w.valuation L
  have hx0 : algebraMap K L x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx'
    exact absurd hx' (by simp)
  have hx0' : ν (algebraMap K L x) ≠ 0 := ν.ne_zero_iff.mpr hx0
  have hy0 : algebraMap K L y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)

  have heq : (algebraMap K L y) ^ 2 = algebraMap K L x ^ 3 +
      algebraMap K L W.a₂ * algebraMap K L x ^ 2 +
      algebraMap K L W.a₄ * algebraMap K L x + algebraMap K L W.a₆ := by
    rw [← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hval : ν (algebraMap K L y) ^ 2 = ν (algebraMap K L x) ^ 3 := by
    rw [← map_pow, heq, ν.map_cubic_of_one_lt (W.valuation_algebraMap_le_one R p w ha₂)
      (W.valuation_algebraMap_le_one R p w ha₄) (W.valuation_algebraMap_le_one R p w ha₆) hx']

  have hu' : ν (u : L) = ν (algebraMap K L x) := by
    rw [hu]
    exact Valuation.map_sub_eq_of_lt_left _ ((W.valuation_root_le_one R p ha₂ ha₄ ha₆).trans_lt hx')
  have hkey : ν (u : L) = ν ((Units.mk0 _ (div_ne_zero hy0 hx0) : Lˣ) : L) ^ 2 := by
    rw [hu', Units.val_mk0, map_div₀, div_pow, hval, eq_div_iff (pow_ne_zero 2 hx0'), mul_comm]
    exact (pow_succ _ 2).symm
  simpa using w.dvd_toAdd_valuationOfNeZero hkey

include hderiv in

lemma even_valuationOfNeZero_sub_root_of_le_one
    (hx' : w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x) ≤ 1) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  set L := (AdjoinRoot (p : K[X]))
  set ν := w.valuation L
  set t := (AdjoinRoot.root (p : K[X]))
  set A₂ := algebraMap K L W.a₂ with hA₂def
  set A := algebraMap K L W.a₄ with hAdef
  have ht : ν t ≤ 1 := W.valuation_root_le_one R p ha₂ ha₄ ha₆

  have heqL : (algebraMap K L y) ^ 2 = algebraMap K L x ^ 3 + A₂ * algebraMap K L x ^ 2 +
      A * algebraMap K L x + algebraMap K L W.a₆ := by
    rw [hA₂def, hAdef, ← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hfac : (u : L) * (algebraMap K L x ^ 2 + t * algebraMap K L x + t ^ 2
        + A₂ * (algebraMap K L x + t) + A) =
      (algebraMap K L y) ^ 2 := by
    rw [hu]
    linear_combination -W.root_cubic_eq_zero p - heqL
  have hu1 : ν (u : L) ≤ 1 := by rw [hu]; exact ν.map_sub_le hx' ht
  by_cases hlt : ν (u : L) = 1
  ·
    have hkey : ν (u : L) = ν ((1 : Lˣ) : L) ^ 2 := by rw [Units.val_one, map_one, one_pow, hlt]
    simpa using w.dvd_toAdd_valuationOfNeZero hkey

  replace hlt : ν (u : L) < 1 := lt_of_le_of_ne hu1 hlt
  rw [hu] at hlt
  have hcof : ν (algebraMap K L x ^ 2 + t * algebraMap K L x + t ^ 2
      + A₂ * (algebraMap K L x + t) + A) = 1 :=
    W.valuation_cofactor_eq_one R p ha₂ ha₄ ha₆ hderiv hx' hlt
  have hy0 : algebraMap K L y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)
  have hkey : ν (u : L) = ν ((Units.mk0 _ hy0 : Lˣ) : L) ^ 2 := by
    rw [Units.val_mk0, ← map_pow, ← hfac, map_mul, hcof, mul_one]
  simpa using w.dvd_toAdd_valuationOfNeZero hkey

include hderiv in

lemma even_valuationOfNeZero_sub_root :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  by_cases hx' : 1 < w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x)
  · exact W.even_valuationOfNeZero_sub_root_of_one_lt R p h hx u hu w ha₂ ha₄ ha₆ hx'
  · exact W.even_valuationOfNeZero_sub_root_of_le_one R p h hx u hu w ha₂ ha₄ ha₆ hderiv
      (not_lt.mp hx')

end Core

section Selmer

lemma dvd_fCofactor_of_ne {x : K} (hx : W.f.eval x = 0) (p : W.f.Factors)
    (hp : (p : K[X]) ≠ X - C x) : (p : K[X]) ∣ W.fCofactor x := by
  have hdvd : (p : K[X]) ∣ W.fCofactor x * (X - C x) := by
    rw [← W.f_eq_mul_of_eval_eq_zero hx]
    exact p.dvd
  refine (p.prime.2.2 _ _ hdvd).resolve_right fun h ↦ hp ?_
  exact eq_of_monic_of_associated p.monic (monic_X_sub_C x)
    (p.irreducible.associated_of_dvd (irreducible_X_sub_C x) h)

lemma mk_fCofactor_eq_zero {x : K} (hx : W.f.eval x = 0) (p : W.f.Factors)
    (hp : (p : K[X]) ≠ X - C x) : AdjoinRoot.mk (p : K[X]) (W.fCofactor x) = 0 :=
  AdjoinRoot.mk_eq_zero.mpr (W.dvd_fCofactor_of_ne hx p hp)

variable [W.IsElliptic] [W.IsCharNeTwoNF]

lemma projFactor_mk_C_sub_X (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p (AdjoinRoot.mk W.f (C x - X)) =
      (algebraMap K (AdjoinRoot (p : K[X]))) x - (AdjoinRoot.root (p : K[X])) := by
  rw [AdjoinRoot.projFactor_mk, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

lemma projFactor_mk_C_sub_X_add_fCofactor (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p
        (AdjoinRoot.mk W.f (C x - X + W.fCofactor x)) =
      (algebraMap K (AdjoinRoot (p : K[X]))) x - (AdjoinRoot.root (p : K[X])) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x) := by
  rw [AdjoinRoot.projFactor_mk, map_add, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))

noncomputable def selmerGroupFactor (p : W.f.Factors) :
    Subgroup (Units.modPow ((AdjoinRoot (p : K[X]))) 2) :=
  IsDedekindDomain.selmerGroupAbove R (W.ringOfIntegersFactor R p) ((AdjoinRoot (p : K[X]))) S 2

noncomputable def selmerGroupPi :
    Subgroup ((p : W.f.Factors) → Units.modPow ((AdjoinRoot (p : K[X]))) 2) :=
  Subgroup.pi Set.univ (W.selmerGroupFactor R S)

noncomputable def selmerGroupA : Subgroup W.M :=
  (W.selmerGroupPi R S).comap
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).toMonoidHom

lemma mem_selmerGroupA_iff (m : W.M) :
    m ∈ W.selmerGroupA R S ↔ ∀ p : W.f.Factors,
      AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m p ∈
        W.selmerGroupFactor R S p := by
  simp [selmerGroupA, selmerGroupPi, Subgroup.mem_pi]

lemma mem_selmerGroupFactor_unit_iff (p : W.f.Factors) (u : ((AdjoinRoot (p : K[X])))ˣ) :
    (QuotientGroup.mk u : Units.modPow ((AdjoinRoot (p : K[X]))) 2) ∈ W.selmerGroupFactor R S p ↔
      ∀ w : HeightOneSpectrum (W.ringOfIntegersFactor R p),
        w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S →
          (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) :=
  forall₂_congr fun w _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff w 2 u

lemma mem_selmerGroupA_unit_iff (a : W.Aˣ) :
    (QuotientGroup.mk a : W.M) ∈ W.selmerGroupA R S ↔
      ∀ (p : W.f.Factors) (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)),
        w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S →
          (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero
            (Units.map (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom a)) := by
  rw [mem_selmerGroupA_iff]
  refine forall_congr' fun p ↦ ?_
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]

lemma neg_one_mem_selmerGroupA : (QuotientGroup.mk (-1 : W.Aˣ) : W.M) ∈ W.selmerGroupA R S := by
  rw [mem_selmerGroupA_unit_iff]
  intro p w hw
  set u := Units.map (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom
    (-1 : W.Aˣ) with hu
  have hsq : u ^ 2 = 1 := by rw [hu, ← map_pow]; simp
  have h1 : w.valuationOfNeZero u = 1 := by
    have h := congrArg w.valuationOfNeZero hsq
    rw [map_pow, map_one] at h
    exact pow_eq_one_iff_left two_ne_zero |>.mp h
  rw [h1]
  simp

variable (hSa₂ : ∀ v ∉ S, v.valuation K W.a₂ ≤ 1) (hSa₄ : ∀ v ∉ S, v.valuation K W.a₄ ≤ 1)
  (hSa₆ : ∀ v ∉ S, v.valuation K W.a₆ ≤ 1) (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1)

include hSa₂ hSa₄ hSa₆ hSd in

lemma mem_selmerGroupFactor_of_eval_f_ne_zero {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) (p : W.f.Factors) :
    (((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow ((AdjoinRoot (p : K[X]))) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.below_notMem_of_notMem_primesAbove R p hw
  refine W.even_valuationOfNeZero_sub_root R p h hx _ ?_ w (hSa₂ _ hv) (hSa₄ _ hv) (hSa₆ _ hv)
    (W.valuation_deriv_root_eq_one R p (hSa₂ _ hv) (hSa₄ _ hv) (hSa₆ _ hv) (hSd _ hv))
  exact W.projFactor_mk_C_sub_X x p

include hSa₂ hSa₄ hSa₆ hSd in

lemma mem_selmerGroupFactor_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0)
    (p : W.f.Factors) :
    (((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow ((AdjoinRoot (p : K[X]))) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.below_notMem_of_notMem_primesAbove R p hw
  set u := ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
    (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit with hudef
  have hd1 : WithZero.exp (-1 : ℤ) ≤ (w.below R).valuation K W.f.discr := by
    rw [hSd _ hv]
    exact (WithZero.exp_le_exp.mpr (by lia)).trans_eq WithZero.exp_zero
  have hval : w.valuation ((AdjoinRoot (p : K[X]))) (u : (AdjoinRoot (p : K[X]))) = 1 := by
    rw [hudef, IsUnit.unit_spec, W.projFactor_mk_C_sub_X_add_fCofactor x p]
    exact W.valuation_projFactor_torsion_eq_one R p (hSa₂ _ hv) (hSa₄ _ hv) (hSa₆ _ hv) hx
      (W.valuation_deriv_eval_eq_one _ hx (hSa₂ _ hv) (hSa₄ _ hv) (hSa₆ _ hv) hd1)
  simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1) (by simp [hval])

section

variable [DecidableEq K]

include hSa₂ hSa₄ hSa₆ hSd in

lemma μX_component_mem_selmerGroupFactor {x y : K} (h : W.Equation x y) (p : W.f.Factors) :
    AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 (W.μX x) p ∈
      W.selmerGroupFactor R S p := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_eq_zero R S hSa₂ hSa₄ hSa₆ hSd hx p
  · rw [μX_of_eval_f_ne_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_ne_zero R S hSa₂ hSa₄ hSa₆ hSd h hx p

include hSa₂ hSa₄ hSa₆ hSd in

theorem range_μ_le_selmerGroupA : (μ (W := W)).range ≤ W.selmerGroupA R S := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero]; exact one_mem _
  | .some x y h =>
    rw [μ₀_some, mem_selmerGroupA_iff]
    exact fun p ↦ W.μX_component_mem_selmerGroupFactor R S hSa₂ hSa₄ hSa₆ hSd h.1 p

end

section Step7

variable [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
  [(p : W.f.Factors) → Group.FG (W.ringOfIntegersFactor R p)ˣ]

theorem finite_selmerGroupFactor (hS : S.Finite) (p : W.f.Factors) :
    Finite (W.selmerGroupFactor R S p) :=
  finite_selmerGroup (W.ringOfIntegersFactor R p) ((AdjoinRoot (p : K[X])))
    (HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) 2
    (HeightOneSpectrum.primesAbove_finite R (W.ringOfIntegersFactor R p) hS)

theorem finite_selmerGroupA (hS : S.Finite) : Finite (W.selmerGroupA R S) := by
  have := Polynomial.Factors.finite W.f_ne_zero
  have (p : W.f.Factors) : Finite (W.selmerGroupFactor R S p) :=
    W.finite_selmerGroupFactor R S hS p
  have : Finite (W.selmerGroupPi R S) := Subgroup.instFinitePi
  exact Subgroup.finite_comap_of_injective
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective (W.selmerGroupPi R S)

theorem card_selmerGroupA_le_prod [Fintype W.f.Factors] (hS : S.Finite) :
    Nat.card (W.selmerGroupA R S) ≤ ∏ p : W.f.Factors, Nat.card (W.selmerGroupFactor R S p) := by
  have (p : W.f.Factors) : Finite (W.selmerGroupFactor R S p) :=
    W.finite_selmerGroupFactor R S hS p
  rw [← Nat.card_pi]
  refine Nat.card_le_card_of_injective
    (fun m p ↦ ⟨AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m.1 p,
      (W.mem_selmerGroupA_iff R S m.1).mp m.2 p⟩) fun m m' h ↦ ?_
  refine Subtype.ext
    ((AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective (funext fun p ↦ ?_))
  exact Subtype.ext_iff.mp (congrFun h p)

variable [DecidableEq K]

include R in

theorem finite_index_range_nsmulAddMonoidHom_two :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex := by
  rw [finite_index_range_nsmulAddMonoidHom_two_iff]
  have := W.finite_selmerGroupA R (W.badPrimes R) (W.finite_badPrimes R)
  exact ((W.selmerGroupA R (W.badPrimes R) : Set W.M).toFinite.subset
    (W.range_μ_le_selmerGroupA R (W.badPrimes R)
      (fun _ hv ↦ W.valuation_a₂_le_one_of_notMem_badPrimes R hv)
      (fun _ hv ↦ W.valuation_a₄_le_one_of_notMem_badPrimes R hv)
      (fun _ hv ↦ W.valuation_a₆_le_one_of_notMem_badPrimes R hv)
      (fun _ hv ↦ W.valuation_discr_eq_one_of_notMem_badPrimes R hv))).to_subtype

end Step7

end Selmer

end WeierstrassCurve.Affine

end

-- GlueStollMordellWeil

section
namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] {W' : Affine R}

open MvPolynomial Nat

lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

variable {F : Type*} [Field F] {W : Affine F}

lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose! h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose! H
    rw [b₂, b₄, b₆] at H
    grobner

section Decidable

variable [DecidableEq F]

lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

lemma addX_of_X_ne {xP yP xQ yQ : F} (hn : xP ≠ xQ) :
     W.addX xP xQ (W.slope xP xQ yP yQ) =
       ((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2 := by
  have hxPQ' : xP - xQ ≠ 0 := by grind only
  simp [addX, slope, hn, div_pow]
  field

lemma Point.xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

lemma Point.xRep_add_self_of_Y_eq {x y : F} (h : W.Nonsingular x y) (hn : y = W.negY x y) :
    (some x y h + some x y h).xRep = ![1, 0] := by
  simp only [add_self_of_Y_eq hn, xRep_zero]

lemma Point.xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

lemma Point.xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]

end Decidable

lemma finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_ofPred_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp

lemma finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (finite_preimage_xRep x).union (Set.finite_singleton 0) |>.subset this

lemma Point.sym2x_eq (P Q : W.Point) :
    P.sym2x Q = ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0,
      P.xRep 1 * Q.xRep 1] := by
  match P, Q with
  | 0, 0 => simp [Point.xRep_zero]
  | 0, .some x y h => simp [Point.xRep_zero, Point.xRep_some]
  | .some x y h, 0 => simp [Point.xRep_zero, Point.xRep_some]
  | .some x y h, .some x' y' h' => simp [Point.xRep_some]

private lemma Point.sym2x_P_P_eq_addSubMap (P : W.Point) :
    sym2x P P = fun i ↦ (addSubMap W i).eval <| P.sym2x 0 := by
  match P with
  | 0 =>
    simp only [sym2x_zero_zero, succ_eq_add_one, reduceAdd, addSubMap, Fin.isValue]
    ext i : 1
    fin_cases i <;> simp
  | some .. =>
    simp only [sym2x_some_some, succ_eq_add_one, reduceAdd, sym2x_some_zero, addSubMap, Fin.isValue]
    ext i : 1
    fin_cases i <;> simp [pow_two, two_mul]

section Decidable

variable [DecidableEq F]

private lemma Point.sym2x_P_add_P_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = fun i ↦ (addSubMap W i).eval <| P.sym2x P := by
  match P with
  | 0 =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [add_zero, sym2x_zero_zero, one_smul, addSubMap]
    ext i : 1
    fin_cases i <;> simp
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    have Hrs : (fun i ↦ (addSubMap W i).eval <| (some x y h).sym2x (some x y h)) =
          ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
            4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
      ext i : 1
      fin_cases i <;> simp [addSubMap] <;> ring
    rw [Hrs]
    by_cases! H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      refine ⟨_, H', ?_⟩
      simp [Point.sym2x_eq, Point.xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']

lemma Point.sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = fun i ↦ (addSubMap W i).eval <| sym2x P Q := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_P_add_P_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_neg_right, Point.sym2x_comm 0] using P.sym2x_P_add_P_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_P_P_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_neg_right, sym2x_comm _ Q] using Q.sym2x_P_P_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    have Hrs : (fun i ↦ (addSubMap W i).eval <| (some xP yP hP).sym2x (some xQ yQ hQ)) =
        ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
          2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆,
          (xP - xQ) ^ 2] := by
      ext i : 1
      fin_cases i <;> simp [addSubMap]
      ring
    have : xP - xQ ≠ 0 := sub_ne_zero_of_ne hxPQ
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 this, ?_⟩

    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    rw [Hrs, Point.sym2x_eq, Point.xRep_add_of_X_ne hP hQ hxPQ, Point.xRep_sub_of_X_ne hP hQ hxPQ,
      b₂, b₄, b₆, b₈]
    ext i : 1
    fin_cases i <;> simp [field] <;> grobner

end Decidable

section AAV

open Height

variable [AdmissibleAbsValues F]

noncomputable def Point.naiveHeight (P : W.Point) : ℝ :=
  logHeight P.xRep

lemma Point.naiveHeight_eq_logHeight (P : W.Point) : P.naiveHeight = logHeight P.xRep :=
  rfl

lemma Point.naiveHeight_eq_logHeight₁ {P : W.Point} :
    P.naiveHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [naiveHeight, xRep]
  | some .. => simpa [naiveHeight] using (logHeight₁_eq_logHeight _).symm

variable (W)

lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [P.naiveHeight_eq_logHeight, Q.naiveHeight_eq_logHeight, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.toAffine.IsElliptic]

theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)

  generalize (P + Q).naiveHeight + (P - Q).naiveHeight = A at haddsub ⊢
  generalize logHeight ((P + Q).sym2x (P - Q)) = B at hC haddsub
  generalize logHeight (P.sym2x Q) = B' at hPQ hC
  generalize P.naiveHeight + Q.naiveHeight = A' at hPQ ⊢
  grind only [= abs.eq_1, = max_def]

end AAV

section Northcott

open Height

variable [AdmissibleAbsValues F]

instance [Northcott (logHeight₁ (K := F))] : Northcott (Point.naiveHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.naiveHeight_eq_logHeight₁]
  rw [← Function.comp_def]
  have : Filter.TendstoCofinite fun P : W.Point ↦ P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_preimage_xRep0
  exact Northcott.comp_of_finite_fibers ..

variable [Northcott (logHeight₁ (K := F))]

variable (W) in

lemma finite_naiveHeight_le (B : ℝ) : {P : W.Point | P.naiveHeight ≤ B}.Finite :=
  Northcott.finite_le B

variable [DecidableEq F] [W.toAffine.IsElliptic]

theorem finite_torsion : Finite (AddCommGroup.torsion W.Point) := by
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.finite_torsion_of_descent' hC

theorem fg_point (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] [W.IsCharNeTwoNF]
    [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [(p : W.f.Factors) → Group.FG (W.ringOfIntegersFactor R p)ˣ] :
    AddGroup.FG W.Point := by
  have H₂ (P : W.Point) : 0 ≤ P.naiveHeight := by
    rw [Point.naiveHeight_eq_logHeight P]
    positivity
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' (W.finite_index_range_nsmulAddMonoidHom_two R) H₂ hC

theorem fg_point_of_variableChange (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (C : VariableChange F) [(C • W).IsCharNeTwoNF]
    [(p : (C • W).toAffine.f.Factors) →
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor R p))]
    [(p : (C • W).toAffine.f.Factors) →
      Group.FG ((C • W).toAffine.ringOfIntegersFactor R p)ˣ] :
    AddGroup.FG W.Point := by
  have := fg_point (W := (C • W).toAffine) R
  exact AddGroup.fg_of_surjective (f := (Point.equivVariableChange W C).toAddMonoidHom)
    (Point.equivVariableChange W C).surjective

end Northcott

section NumberField

open NumberField

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] {W : Affine F}
  [W.toAffine.IsElliptic]

theorem fg_point_of_numberField : AddGroup.FG W.Point := by
  have := invertibleOfNonzero (two_ne_zero (α := F))
  obtain ⟨C, hC⟩ := exists_variableChange_isCharNeTwoNF (W := W)
  have (p : (C • W).toAffine.f.Factors) :
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)) :=
    NumberField.finite_classGroup_integralClosure F (AdjoinRoot (p : Polynomial F))
  have (p : (C • W).toAffine.f.Factors) :
      Group.FG ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)ˣ :=
    NumberField.fg_units_integralClosure F (AdjoinRoot (p : Polynomial F))
  exact fg_point_of_variableChange (𝓞 F) C

end NumberField

end WeierstrassCurve.Affine

end

-- GlueMordellWeil

section
namespace ManinKP

theorem mordellWeilNumberField : MordellWeilNumberField := by
  intro K _ _ _ W _
  exact Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField (W := W.toAffine))

end ManinKP
end

-- ApproxAlgebra

section
namespace ManinKP.Approx

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {F : Type*} [Field F]

def IsShort (W : WeierstrassCurve.Affine F) : Prop :=
  W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0

def tCoord {W : WeierstrassCurve.Affine F} : W.Point → F
  | .zero => 0
  | .some x y _ => x / y

@[simp] theorem tCoord_zero {W : WeierstrassCurve.Affine F} :
    tCoord (0 : W.Point) = 0 := rfl

@[simp] theorem tCoord_some {W : WeierstrassCurve.Affine F} {x y : F}
    (h : W.Nonsingular x y) : tCoord (Point.some x y h) = x / y := rfl

variable {W : WeierstrassCurve.Affine F}

theorem equation_short (hW : IsShort W) {x y : F} (h : W.Equation x y) :
    y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
  obtain ⟨h1, h2, h3⟩ := hW
  rw [equation_iff, h1, h2, h3] at h
  linear_combination h

theorem negY_short (hW : IsShort W) (x y : F) : W.negY x y = -y := by
  obtain ⟨h1, -, h3⟩ := hW
  simp [negY, h1, h3]

theorem tCoord_neg (hW : IsShort W) (P : W.Point) : tCoord (-P) = -tCoord P := by
  cases P with
  | zero => show tCoord (0 : W.Point) = -tCoord (0 : W.Point); simp
  | some x y h =>
    rw [Point.neg_some]
    show x / W.negY x y = -(x / y)
    rw [negY_short hW]
    ring

theorem add_line_facts [DecidableEq F] (hW : IsShort W) {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    y₂ = W.slope x₁ x₂ y₁ y₂ * x₂ + (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁) ∧
    W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = W.slope x₁ x₂ y₁ y₂ ^ 2 - x₁ - x₂ ∧
    x₁ * x₂ + x₁ * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) +
        x₂ * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
      W.a₄ - 2 * W.slope x₁ x₂ y₁ y₂ * (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁) ∧
    x₁ * x₂ * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
      (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁) ^ 2 - W.a₆ ∧
    W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) =
      -(W.slope x₁ x₂ y₁ y₂ * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) +
        (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁)) := by
  have hp := W.addPolynomial_slope h₁ h₂ hxy
  rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hp
  simp only [Cubic.mk.injEq] at hp
  obtain ⟨-, -, hc, hd⟩ := hp
  obtain ⟨ha1, ha2, ha3⟩ := hW
  set ℓ := W.slope x₁ x₂ y₁ y₂ with hℓ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ W.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have := Y_eq_of_Y_ne h₁ h₂ hx hy
      rw [← hx, ← this]
      ring
    · have hsl : ℓ = (y₁ - y₂) / (x₁ - x₂) := slope_of_X_ne hx
      have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      have : ℓ * (x₁ - x₂) = y₁ - y₂ := by rw [hsl]; field_simp
      linear_combination this
  · simp [addX, ha1, ha2]
  · rw [ha1, ha3] at hc
    linear_combination -hc
  · rw [ha3] at hd
    linear_combination hd
  · simp only [addY, negAddY, negY, ha1, ha3]
    ring

theorem tsum_identity (a b ℓ μ x₁ x₂ x₃ : F) (he1 : x₃ = ℓ ^ 2 - x₁ - x₂)
    (he2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a - 2 * ℓ * μ) (he3 : x₁ * x₂ * x₃ = μ ^ 2 - b)
    (h1 : ℓ * x₁ + μ ≠ 0) (h2 : ℓ * x₂ + μ ≠ 0) (h3 : ℓ * x₃ + μ ≠ 0) :
    (ℓ * x₁ + μ) * (ℓ * x₂ + μ) * (ℓ * x₃ + μ) = μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3 ∧
    x₁ / (ℓ * x₁ + μ) + x₂ / (ℓ * x₂ + μ) + x₃ / (ℓ * x₃ + μ) =
      (2 * a * ℓ * μ - 3 * b * ℓ ^ 2) / (μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3) := by
  have hP : (ℓ * x₁ + μ) * (ℓ * x₂ + μ) * (ℓ * x₃ + μ) = μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3 := by
    linear_combination ℓ ^ 3 * he3 + ℓ ^ 2 * μ * he2 + ℓ * μ ^ 2 * he1
  refine ⟨hP, ?_⟩
  have hnum : x₁ * ((ℓ * x₂ + μ) * (ℓ * x₃ + μ)) + x₂ * ((ℓ * x₁ + μ) * (ℓ * x₃ + μ)) +
      x₃ * ((ℓ * x₁ + μ) * (ℓ * x₂ + μ)) = 2 * a * ℓ * μ - 3 * b * ℓ ^ 2 := by
    linear_combination 3 * ℓ ^ 2 * he3 + 2 * ℓ * μ * he2 + μ ^ 2 * he1
  rw [← hP, ← hnum]
  rw [div_add_div _ _ h1 h2, div_add_div _ _ (mul_ne_zero h1 h2) h3]
  congr 1
  ring

end ManinKP.Approx
end

-- ApproxValuation

section
namespace ManinKP.Approx

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation F Γ₀)

theorem v_natCast_le_one (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih (by simp)

theorem v_intCast_le_one (n : ℤ) : v (n : F) ≤ 1 := by
  cases n with
  | ofNat n => simpa using v_natCast_le_one v n
  | negSucc n =>
    rw [Int.cast_negSucc, Valuation.map_neg]
    exact_mod_cast v_natCast_le_one v (n + 1)

theorem v_mul_le_of_le_one_left {x y : F} {g : Γ₀} (hx : v x ≤ 1) (hy : v y ≤ g) :
    v (x * y) ≤ g := by
  rw [map_mul]; exact (mul_le_of_le_one_left' hx).trans hy

theorem formal_val {a b t s : F} (ha : v a ≤ 1) (hb : v b ≤ 1) (hs0 : s ≠ 0) (hs : v s < 1)
    (heq : s = t ^ 3 + a * t * s ^ 2 + b * s ^ 3) : v t < 1 ∧ v s = v t ^ 3 := by
  have hvs0 : 0 < v s := (Valuation.pos_iff v).mpr hs0
  have ht3 : t ^ 3 = s - (a * t * s ^ 2 + b * s ^ 3) := by linear_combination -heq
  have hlt : v t < 1 := by
    by_contra h
    push_neg at h
    have h3 : 1 ≤ v t ^ 3 := one_le_pow₀ h
    have hvt0 : 0 < v t := lt_of_lt_of_le zero_lt_one h
    have hA : v (a * t * s ^ 2) < v t ^ 3 := by
      calc v (a * t * s ^ 2) = v a * v t * v s ^ 2 := by simp [map_mul, map_pow]
        _ ≤ 1 * v t * v s ^ 2 := by gcongr
        _ = v t * v s ^ 2 := by rw [one_mul]
        _ < v t := mul_lt_of_lt_one_right hvt0 (pow_lt_one₀ zero_le' hs two_ne_zero)
        _ ≤ v t ^ 3 := le_self_pow₀ h (by norm_num)
    have hB : v (b * s ^ 3) < v t ^ 3 := by
      calc v (b * s ^ 3) = v b * v s ^ 3 := by simp [map_mul, map_pow]
        _ ≤ 1 * v s ^ 3 := by gcongr
        _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le' hs (by norm_num)
        _ ≤ v t ^ 3 := h3
    have hC : v s < v t ^ 3 := lt_of_lt_of_le hs h3
    have : v (t ^ 3) < v t ^ 3 := by
      rw [ht3]
      calc v (s - (a * t * s ^ 2 + b * s ^ 3))
          ≤ max (v s) (v (a * t * s ^ 2 + b * s ^ 3)) := Valuation.map_sub _ _ _
        _ < v t ^ 3 := max_lt hC (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB))
    rw [map_pow] at this
    exact lt_irrefl _ this
  refine ⟨hlt, ?_⟩
  have hts : v t * v s < 1 := lt_of_le_of_lt (mul_le_of_le_one_left' hlt.le) hs
  have hA : v (a * t * s ^ 2) < v s := by
    calc v (a * t * s ^ 2) = v a * v t * v s ^ 2 := by simp [map_mul, map_pow]
      _ ≤ 1 * v t * v s ^ 2 := by gcongr
      _ = v s * (v t * v s) := by rw [one_mul, sq, mul_left_comm]
      _ < v s := mul_lt_of_lt_one_right hvs0 hts
  have hB : v (b * s ^ 3) < v s := by
    calc v (b * s ^ 3) = v b * v s ^ 3 := by simp [map_mul, map_pow]
      _ ≤ 1 * v s ^ 3 := by gcongr
      _ = v s * v s ^ 2 := by rw [one_mul]; exact pow_succ' (v s) 2
      _ < v s := mul_lt_of_lt_one_right hvs0 (pow_lt_one₀ zero_le' hs two_ne_zero)
  have hX : v (a * t * s ^ 2 + b * s ^ 3) < v s :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB)
  have := Valuation.map_sub_eq_of_lt_left v hX
  rw [← ht3, map_pow] at this
  exact this.symm

variable {W : WeierstrassCurve.Affine F}

def InE1 : W.Point → Prop
  | .zero => True
  | .some _ y _ => 1 < v y

@[simp] theorem inE1_zero : InE1 v (0 : W.Point) := trivial

@[simp] theorem inE1_some {x y : F} (h : W.Nonsingular x y) :
    InE1 v (Point.some x y h) ↔ 1 < v y := Iff.rfl

theorem ts_equation (hW : IsShort W) {x y : F} (h : W.Equation x y) (hy : y ≠ 0) :
    y⁻¹ = (x / y) ^ 3 + W.a₄ * (x / y) * y⁻¹ ^ 2 + W.a₆ * y⁻¹ ^ 3 := by
  have hc := equation_short hW h
  have key : (x / y) ^ 3 + W.a₄ * (x / y) * y⁻¹ ^ 2 + W.a₆ * y⁻¹ ^ 3 =
      (x ^ 3 + W.a₄ * x + W.a₆) / y ^ 3 := by
    field_simp
  rw [key, ← hc]
  field_simp

theorem E1_some_facts (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1) {x y : F}
    (h : W.Nonsingular x y) (hv : 1 < v y) :
    y ≠ 0 ∧ v (x / y) < 1 ∧ v y⁻¹ = v (x / y) ^ 3 ∧ x / y ≠ 0 := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hv
  have hs : v y⁻¹ < 1 := (Valuation.one_lt_val_iff v hy).mp hv
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy
  obtain ⟨ht, hst⟩ := formal_val v ha hb hs0 hs (ts_equation hW h.1 hy)
  refine ⟨hy, ht, hst, ?_⟩
  intro h0
  rw [h0, map_zero, zero_pow (by norm_num)] at hst
  exact hs0 ((Valuation.zero_iff v).mp hst)

theorem v_two_le_one : v (2 : F) ≤ 1 := by
  have := v_natCast_le_one v 2; simpa using this

theorem v_three_le_one : v (3 : F) ≤ 1 := by
  have := v_natCast_le_one v 3; simpa using this

theorem tangent_identity {a b x y s ℓ : F} (hcurve : y ^ 2 = x ^ 3 + a * x + b)
    (hℓ2 : ℓ * (2 * y) = 3 * x ^ 2 + a) (hs : s * y = 1) :
    (y - ℓ * x) * ((x * s) ^ 2 + (x * s) * (x * s) + (x * s) ^ 2 + a * s ^ 2) +
      ℓ * (1 - a * (x * s) * (s + s) - b * (s ^ 2 + s * s + s ^ 2)) = 0 := by
  linear_combination 3 * ℓ * s ^ 2 * hcurve - s ^ 2 * y * hℓ2 - ℓ * (1 + s * y) * hs

theorem prod_identity (a b ℓ μ x₁ x₂ x₃ : F) (he1 : x₃ = ℓ ^ 2 - x₁ - x₂)
    (he2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a - 2 * ℓ * μ) (he3 : x₁ * x₂ * x₃ = μ ^ 2 - b) :
    (ℓ * x₁ + μ) * (ℓ * x₂ + μ) * (ℓ * x₃ + μ) = μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3 := by
  linear_combination ℓ ^ 3 * he3 + ℓ ^ 2 * μ * he2 + ℓ * μ ^ 2 * he1

theorem val_add [DecidableEq F] (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {x₁ y₁ x₂ y₂ : F} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hv₁ : 1 < v y₁) (hv₂ : 1 < v y₂) :
    InE1 v (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) ∧
    v (tCoord (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) - x₁ / y₁ - x₂ / y₂) ≤
      max (v (x₁ / y₁)) (v (x₂ / y₂)) ^ 4 * v (x₂ / y₂) := by
  obtain ⟨hy₁, ht₁, hst₁, -⟩ := E1_some_facts v hW ha hb h₁ hv₁
  obtain ⟨hy₂, ht₂, hst₂, -⟩ := E1_some_facts v hW ha hb h₂ hv₂
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    refine ⟨trivial, ?_⟩
    obtain ⟨rfl, hy⟩ := hxy
    rw [negY_short hW] at hy
    have : tCoord (0 : W.Point) - x₁ / y₁ - x₁ / y₂ = 0 := by
      rw [hy, tCoord_zero, div_neg]; ring
    rw [this, map_zero]
    exact zero_le'
  rw [Point.add_some hxy]
  obtain ⟨hl2, hx3, he2, he3, hy3⟩ := add_line_facts hW h₁.1 h₂.1 hxy
  have hc₁ := equation_short hW h₁.1
  have hc₂ := equation_short hW h₂.1
  have e₁ := ts_equation hW h₁.1 hy₁
  have e₂ := ts_equation hW h₂.1 hy₂
  simp only [tCoord_some, inE1_some]

  generalize hℓ : W.slope x₁ x₂ y₁ y₂ = ℓ at hl2 hx3 he2 he3 hy3 ⊢
  generalize hx₃ : W.addX x₁ x₂ ℓ = x₃ at hl2 hx3 he2 he3 hy3 ⊢
  rw [hy3]
  generalize ha4 : W.a₄ = a at ha he2 hc₁ hc₂ e₁ e₂ ⊢
  generalize ha6 : W.a₆ = b at hb he3 hc₁ hc₂ e₁ e₂ ⊢
  generalize hμ : y₁ - ℓ * x₁ = μ at hl2 he2 he3 ⊢
  generalize ht₁d : x₁ / y₁ = t₁ at ht₁ hst₁ e₁ ⊢
  generalize ht₂d : x₂ / y₂ = t₂ at ht₂ hst₂ e₂ ⊢
  generalize hs₁d : y₁⁻¹ = s₁ at hst₁ e₁
  generalize hs₂d : y₂⁻¹ = s₂ at hst₂ e₂
  set M := max (v t₁) (v t₂) with hMdef
  have hM1 : M < 1 := max_lt ht₁ ht₂
  have h1M : v t₁ ≤ M := le_max_left _ _
  have h2M : v t₂ ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := zero_le'

  have hA₁ : μ * s₁ + ℓ * t₁ = 1 := by
    rw [← hμ, ← hs₁d, ← ht₁d]
    calc (y₁ - ℓ * x₁) * y₁⁻¹ + ℓ * (x₁ / y₁) = (y₁ - ℓ * x₁ + ℓ * x₁) / y₁ := by ring
      _ = 1 := by rw [sub_add_cancel, div_self hy₁]
  have hA₂ : μ * s₂ + ℓ * t₂ = 1 := by
    rw [← hs₂d, ← ht₂d]
    have : μ + ℓ * x₂ = y₂ := by rw [hl2]; ring
    calc μ * y₂⁻¹ + ℓ * (x₂ / y₂) = (μ + ℓ * x₂) / y₂ := by ring
      _ = 1 := by rw [this, div_self hy₂]

  generalize hU : 1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) = U
  generalize hV : t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + a * s₁ ^ 2 = V
  have hs₁1 : v s₁ < 1 := by rw [hst₁]; exact pow_lt_one₀ zero_le' ht₁ (by norm_num)
  have hs₂1 : v s₂ < 1 := by rw [hst₂]; exact pow_lt_one₀ zero_le' ht₂ (by norm_num)
  have hvU : v U = 1 := by
    rw [← hU, sub_sub, sub_eq_add_neg]
    apply Valuation.map_one_add_of_lt
    rw [Valuation.map_neg]
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · rw [mul_assoc]
      apply lt_of_le_of_lt (v_mul_le_of_le_one_left v ha le_rfl)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_trans (Valuation.map_add _ _ _)
        (max_le hs₁1.le hs₂1.le))) ht₂
    · apply lt_of_le_of_lt (v_mul_le_of_le_one_left v hb le_rfl)
      apply lt_of_le_of_lt (Valuation.map_add _ _ _)
      refine max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)) ?_
      · rw [map_pow]; exact pow_lt_one₀ zero_le' hs₁1 (by norm_num)
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hs₂1.le) hs₁1
      · rw [map_pow]; exact pow_lt_one₀ zero_le' hs₂1 (by norm_num)
  have hU0 : U ≠ 0 := by
    intro h; rw [h, map_zero] at hvU; exact zero_ne_one hvU
  have hsec : (s₂ - s₁) * U = (t₂ - t₁) * V := by
    rw [← hU, ← hV]; linear_combination e₂ - e₁

  have hC : μ * V + ℓ * U = 0 := by
    by_cases htt : t₁ = t₂
    · have hss : s₁ = s₂ := by
        have : (s₂ - s₁) * U = 0 := by rw [hsec, htt, sub_self, zero_mul]
        rcases mul_eq_zero.mp this with h | h
        · exact (sub_eq_zero.mp h).symm
        · exact absurd h hU0
      have hyy : y₁ = y₂ := by
        rw [← hs₁d, ← hs₂d] at hss; exact inv_injective hss
      have hxx : x₁ = x₂ := by
        have : x₁ / y₁ = x₂ / y₂ := by rw [ht₁d, ht₂d, htt]
        rw [← hyy] at this
        exact (div_left_inj' hy₁).mp this
      have hyne : y₁ ≠ W.negY x₂ y₂ := fun h => hxy ⟨hxx, h⟩
      have hsl := slope_of_Y_ne hxx hyne
      rw [hℓ] at hsl
      obtain ⟨ha1, ha2, ha3⟩ := hW
      have hyne' : y₁ - W.negY x₁ y₁ ≠ 0 := by
        rw [negY_short ⟨ha1, ha2, ha3⟩]
        rw [negY_short ⟨ha1, ha2, ha3⟩, ← hyy] at hyne
        intro h; apply hyne; linear_combination h
      have hℓ2 : ℓ * (2 * y₁) = 3 * x₁ ^ 2 + a := by
        rw [hsl]
        rw [negY_short ⟨ha1, ha2, ha3⟩] at hyne' ⊢
        rw [ha1, ha2, ha4]
        rw [show (2:F) * y₁ = y₁ - -y₁ by ring, div_mul_cancel₀ _ hyne']
        ring
      have hs : s₁ * y₁ = 1 := by rw [← hs₁d]; exact inv_mul_cancel₀ hy₁
      have hts : t₁ = x₁ * s₁ := by rw [← ht₁d, ← hs₁d, div_eq_mul_inv]
      rw [← hU, ← hV, ← htt, ← hss, ← hμ, hts]
      linear_combination tangent_identity hc₁ hℓ2 hs
    · have h0 : (t₂ - t₁) * (μ * V + ℓ * U) = 0 := by
        linear_combination (-μ) * hsec + U * hA₂ - U * hA₁
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm htt))
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hC
    have hℓ0 : ℓ = 0 := (mul_eq_zero.mp hC).resolve_right hU0
    rw [h0, hℓ0] at hA₁
    simp at hA₁
  obtain ⟨lam, hlam⟩ : ∃ l, l = -ℓ / μ := ⟨_, rfl⟩
  obtain ⟨nu, hnu⟩ : ∃ n, n = 1 / μ := ⟨_, rfl⟩
  have hℓl : ℓ = -(lam * μ) := by rw [hlam]; field_simp
  have r1 : lam * U = V := by
    calc lam * U = (-(ℓ * U)) / μ := by rw [hlam]; ring
      _ = (μ * V) / μ := by congr 1; linear_combination -hC
      _ = V := mul_div_cancel_left₀ V hμ0
  have r2 : ∀ {s t : F}, μ * s + ℓ * t = 1 → s = lam * t + nu := by
    intro s t h
    calc s = (μ * s) / μ := (mul_div_cancel_left₀ s hμ0).symm
      _ = (1 - ℓ * t) / μ := by congr 1; linear_combination h
      _ = lam * t + nu := by rw [hlam, hnu]; ring
  have r2₂ := r2 hA₂

  have hVv : v V ≤ M ^ 2 := by
    rw [← hV]
    refine v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_
    · rw [map_pow]; exact pow_le_pow_left₀ zero_le' h1M 2
    · rw [map_mul, sq]; exact mul_le_mul' h1M h2M
    · rw [map_pow]; exact pow_le_pow_left₀ zero_le' h2M 2
    · apply v_mul_le_of_le_one_left v ha
      rw [map_pow, hst₁, ← pow_mul]
      exact (pow_le_pow_of_le_one zero_le' ht₁.le (by norm_num : 2 ≤ 3 * 2)).trans
        (pow_le_pow_left₀ zero_le' h1M 2)
  have hlamv : v lam ≤ M ^ 2 := by
    have := congrArg v r1
    rw [map_mul, hvU, mul_one] at this
    rw [this]; exact hVv
  have hM2 : M ^ 2 < 1 := pow_lt_one₀ zero_le' hM1 two_ne_zero
  have hlam1 : v lam < 1 := lt_of_le_of_lt hlamv hM2
  obtain ⟨Dn, hDn⟩ : ∃ d, d = 1 + a * lam ^ 2 + b * lam ^ 3 := ⟨_, rfl⟩
  have hvDn : v Dn = 1 := by
    rw [hDn, add_assoc]
    apply Valuation.map_one_add_of_lt
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · apply lt_of_le_of_lt (v_mul_le_of_le_one_left v ha le_rfl)
      rw [map_pow]; exact pow_lt_one₀ zero_le' hlam1 two_ne_zero
    · apply lt_of_le_of_lt (v_mul_le_of_le_one_left v hb le_rfl)
      rw [map_pow]; exact pow_lt_one₀ zero_le' hlam1 (by norm_num)
  have hDn0 : Dn ≠ 0 := by
    intro h; rw [h, map_zero] at hvDn; exact zero_ne_one hvDn
  have hnuv : v nu ≤ M ^ 2 * v t₂ := by
    have : nu = s₂ - lam * t₂ := by rw [r2₂]; ring
    rw [this]
    apply le_trans (Valuation.map_sub _ _ _)
    apply max_le
    · rw [hst₂, show v t₂ ^ 3 = v t₂ ^ 2 * v t₂ from pow_succ (v t₂) 2]
      exact mul_le_mul_left (pow_le_pow_left₀ zero_le' h2M 2) _
    · rw [map_mul]; exact mul_le_mul_left hlamv _

  obtain ⟨C0, hC0⟩ : ∃ c, c = (2 * a * ℓ * μ - 3 * b * ℓ ^ 2) / (μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3) :=
    ⟨_, rfl⟩
  have r3 : μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3 = μ ^ 3 * Dn := by rw [hDn, hℓl]; ring
  have r4 : 2 * a * ℓ * μ - 3 * b * ℓ ^ 2 = -(μ ^ 2) * (2 * a * lam + 3 * b * lam ^ 2) := by
    rw [hℓl]; ring
  have hC0' : C0 = -(nu * (2 * a * lam + 3 * b * lam ^ 2) / Dn) := by
    rw [hC0, r3, r4, hnu]; field_simp
  have hXv : v (2 * a * lam + 3 * b * lam ^ 2) ≤ v lam := by
    apply v.map_add_le
    · rw [mul_assoc]
      apply v_mul_le_of_le_one_left v (v_two_le_one v)
      exact v_mul_le_of_le_one_left v ha le_rfl
    · rw [mul_assoc]
      apply v_mul_le_of_le_one_left v (v_three_le_one v)
      apply v_mul_le_of_le_one_left v hb
      rw [map_pow]; exact pow_le_of_le_one zero_le' hlam1.le two_ne_zero
  have hC0v : v C0 ≤ M ^ 4 * v t₂ := by
    rw [hC0', Valuation.map_neg, map_div₀, hvDn, div_one, map_mul]
    calc v nu * v (2 * a * lam + 3 * b * lam ^ 2) ≤ (M ^ 2 * v t₂) * M ^ 2 :=
          mul_le_mul' hnuv (hXv.trans hlamv)
      _ = M ^ 4 * v t₂ := by
          rw [mul_right_comm, ← pow_add]

  have hy₁e : ℓ * x₁ + μ = y₁ := by linear_combination -hμ
  have hy₂e : ℓ * x₂ + μ = y₂ := by linear_combination -hl2
  have hprod := prod_identity a b ℓ μ x₁ x₂ x₃ hx3 he2 he3
  rw [hy₁e, hy₂e, r3] at hprod
  have hy₃0 : ℓ * x₃ + μ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact mul_ne_zero (pow_ne_zero 3 hμ0) hDn0 hprod.symm
  obtain ⟨-, hsum⟩ := tsum_identity a b ℓ μ x₁ x₂ x₃ hx3 he2 he3
    (by rw [hy₁e]; exact hy₁) (by rw [hy₂e]; exact hy₂) hy₃0
  rw [hy₁e, hy₂e, ht₁d, ht₂d, ← hC0] at hsum
  generalize hy₃d : ℓ * x₃ + μ = y₃ at hy₃0 hsum ⊢
  have hM4 : M ^ 4 * v t₂ ≤ M := by
    calc M ^ 4 * v t₂ ≤ 1 * M :=
          mul_le_mul' (pow_le_one₀ zero_le' hM1.le) h2M
      _ = M := one_mul M
  have ht₃v : v (x₃ / y₃) ≤ M := by
    have : x₃ / y₃ = C0 - t₁ - t₂ := by rw [← hsum]; ring
    rw [this]
    apply le_trans (Valuation.map_sub _ _ _) (max_le ?_ h2M)
    apply le_trans (Valuation.map_sub _ _ _) (max_le (hC0v.trans hM4) h1M)
  have hA₃ : μ * y₃⁻¹ + ℓ * (x₃ / y₃) = 1 := by
    calc μ * y₃⁻¹ + ℓ * (x₃ / y₃) = (ℓ * x₃ + μ) / y₃ := by ring
      _ = 1 := by rw [hy₃d, div_self hy₃0]
  have r2₃ := r2 hA₃
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_neg, Valuation.one_lt_val_iff v hy₃0, r2₃]
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    have hM3 : M ^ 2 * M < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hM1.le) hM2
    apply max_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' hlamv ht₃v) hM3
    · exact lt_of_le_of_lt (hnuv.trans (mul_le_mul_right h2M _)) hM3
  · have : x₃ / -y₃ - t₁ - t₂ = -C0 := by
      rw [div_neg, ← hsum]; ring
    rw [this, Valuation.map_neg]
    exact hC0v

theorem tCoord_val_lt_one (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {P : W.Point} (hP : InE1 v P) : v (tCoord P) < 1 := by
  cases P with
  | zero => show v (tCoord (0 : W.Point)) < 1; simp
  | some x y h => exact (E1_some_facts v hW ha hb h hP).2.1

theorem tCoord_ne_zero_of_inE1 (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {P : W.Point} (hP : InE1 v P) (hP0 : P ≠ 0) : tCoord P ≠ 0 := by
  cases P with
  | zero => exact absurd rfl hP0
  | some x y h => exact (E1_some_facts v hW ha hb h hP).2.2.2

theorem congr_step [DecidableEq F] (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {R : W.Point} (hR : InE1 v R) (hR0 : R ≠ 0) (k : ℕ) (P : W.Point) (hP0 : P ≠ 0)
    (hP : InE1 v P) (hPk : v (tCoord P - k * tCoord R) ≤ v (tCoord R) ^ 5) :
    InE1 v (P + R) ∧ v (tCoord (P + R) - (k + 1 : ℕ) * tCoord R) ≤ v (tCoord R) ^ 5 := by
  cases R with
  | zero => exact absurd rfl hR0
  | some x₂ y₂ h₂ =>
  cases P with
  | zero => exact absurd rfl hP0
  | some x₁ y₁ h₁ =>
  obtain ⟨hadd1, hadd2⟩ := val_add v hW ha hb h₁ h₂ hP hR
  refine ⟨hadd1, ?_⟩
  simp only [tCoord_some] at hPk ⊢
  have hτ1 : v (x₂ / y₂) ≤ 1 := (E1_some_facts v hW ha hb h₂ hR).2.1.le
  have hτ5 : v (x₂ / y₂) ^ 5 ≤ v (x₂ / y₂) := pow_le_of_le_one zero_le' hτ1 (by norm_num)
  have ht₁ : v (x₁ / y₁) ≤ v (x₂ / y₂) := by
    have : x₁ / y₁ = (x₁ / y₁ - k * (x₂ / y₂)) + k * (x₂ / y₂) := by ring
    rw [this]
    exact v.map_add_le (hPk.trans hτ5) (v_mul_le_of_le_one_left v (v_natCast_le_one v k) le_rfl)
  rw [max_eq_right ht₁, ← pow_succ] at hadd2
  have : tCoord (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) - ((k + 1 : ℕ) : F) * (x₂ / y₂) =
      (tCoord (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) - x₁ / y₁ - x₂ / y₂) +
        (x₁ / y₁ - k * (x₂ / y₂)) := by push_cast; ring
  rw [this]
  exact v.map_add_le hadd2 hPk

theorem nsmul_congr [DecidableEq F] (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {R : W.Point} (hR : InE1 v R) (hnt : ∀ k : ℕ, 0 < k → k • R ≠ 0) (k : ℕ) :
    InE1 v (k • R) ∧ v (tCoord (k • R) - k * tCoord R) ≤ v (tCoord R) ^ 5 := by
  have hR0 : R ≠ 0 := by simpa using hnt 1 one_pos
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hR]
    · rw [succ_nsmul]
      exact congr_step v hW ha hb hR hR0 k (k • R) (hnt k hk) ih.1 ih.2

theorem nsmul_val_le [DecidableEq F] (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {R : W.Point} (hR : InE1 v R) (hnt : ∀ k : ℕ, 0 < k → k • R ≠ 0) (k : ℕ) :
    v (tCoord (k • R)) ≤ v (tCoord R) := by
  have hτ1 : v (tCoord R) ≤ 1 := (tCoord_val_lt_one v hW ha hb hR).le
  have h := (nsmul_congr v hW ha hb hR hnt k).2
  have : tCoord (k • R) = (tCoord (k • R) - k * tCoord R) + k * tCoord R := by ring
  rw [this]
  exact v.map_add_le (h.trans (pow_le_of_le_one zero_le' hτ1 (by norm_num)))
    (v_mul_le_of_le_one_left v (v_natCast_le_one v k) le_rfl)

end ManinKP.Approx
end

-- ApproxLocal

section
namespace ManinKP.Approx

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open scoped NumberField WithZero

section General

variable {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation F Γ₀)

theorem disc_identity (a b x y : F) (hc : y ^ 2 = x ^ 3 + a * x + b) :
    4 * (4 * a ^ 3 + 27 * b ^ 2) =
      -9 * (2 * a * x - 3 * b) * (2 * y) ^ 2 + 4 * (6 * a * x ^ 2 - 9 * b * x + 4 * a ^ 2) *
        (3 * x ^ 2 + a) := by
  linear_combination 36 * (2 * a * x - 3 * b) * hc

theorem vle1_add {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x + y) ≤ 1 := v.map_add_le hx hy

theorem vle1_sub {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x - y) ≤ 1 :=
  (Valuation.map_sub _ _ _).trans (max_le hx hy)

theorem vle1_mul {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem vle1_pow {x : F} (hx : v x ≤ 1) (n : ℕ) : v (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one₀ zero_le' hx

theorem vle1_nat (n : ℕ) : v (n : F) ≤ 1 := v_natCast_le_one v n

theorem vle1_ofNat (n : ℕ) [n.AtLeastTwo] : v (OfNat.ofNat n : F) ≤ 1 := by
  rw [← Nat.cast_ofNat]; exact v_natCast_le_one v _

theorem disc_bound {a b x y : F} {ε : Γ₀} (ha : v a ≤ 1) (hb : v b ≤ 1) (hx : v x ≤ 1)
    (hc : y ^ 2 = x ^ 3 + a * x + b) (hε1 : ε ≤ 1) (h2y : v (2 * y) ≤ ε)
    (h3 : v (3 * x ^ 2 + a) ≤ ε) : v (4 * (4 * a ^ 3 + 27 * b ^ 2)) ≤ ε := by
  rw [disc_identity a b x y hc]
  apply v.map_add_le
  · apply v_mul_le_of_le_one_left v
    · refine vle1_mul v ?_ ?_
      · rw [Valuation.map_neg]; exact vle1_ofNat v 9
      · exact vle1_sub v (vle1_mul v (vle1_mul v (vle1_ofNat v 2) ha) hx)
          (vle1_mul v (vle1_ofNat v 3) hb)
    · rw [map_pow]
      exact (pow_le_pow_left₀ zero_le' h2y 2).trans (pow_le_of_le_one zero_le' hε1 two_ne_zero)
  · apply v_mul_le_of_le_one_left v _ h3
    refine vle1_mul v (vle1_ofNat v 4) ?_
    refine vle1_add v (vle1_sub v ?_ ?_) ?_
    · exact vle1_mul v (vle1_mul v (vle1_ofNat v 6) ha) (vle1_pow v hx 2)
    · exact vle1_mul v (vle1_mul v (vle1_ofNat v 9) hb) hx
    · exact vle1_mul v (vle1_ofNat v 4) (vle1_pow v ha 2)

theorem one_lt_vy_of_one_lt_vx {a b x y : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : y ^ 2 = x ^ 3 + a * x + b) (hx : 1 < v x) : 1 < v y := by
  by_contra hy
  push_neg at hy
  have hx0 : 0 < v x := lt_trans zero_lt_one hx
  have h1 : v (a * x + b) < v (x ^ 3) := by
    rw [map_pow]
    apply lt_of_le_of_lt (v.map_add_le (v_mul_le_of_le_one_left v ha le_rfl) (hb.trans hx.le))
    calc v x = v x ^ 1 := (pow_one _).symm
      _ < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  have h2 : v (y ^ 2) = v (x ^ 3) := by
    rw [hc, add_assoc]; exact Valuation.map_add_eq_of_lt_left v h1
  rw [map_pow, map_pow] at h2
  have : v y ^ 2 ≤ 1 := pow_le_one₀ zero_le' hy
  have : 1 < v x ^ 3 := one_lt_pow₀ hx (by norm_num)
  exact absurd h2 (ne_of_lt (by order))

variable {W : WeierstrassCurve.Affine F}

theorem diff_inE1_of_close [DecidableEq F] (hW : IsShort W) (ha : v W.a₄ ≤ 1)
    (hb : v W.a₆ ≤ 1) {x₁ y₁ x₂ y₂ : F} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hx₁ : v x₁ ≤ 1) (hx₂ : v x₂ ≤ 1) {ε : Γ₀} (hε1 : ε ≤ 1)
    (hdx : v (x₂ - x₁) ≤ ε) (hdy : v (y₂ - y₁) ≤ ε)
    (hD : ε < v (4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2))) :
    InE1 v (Point.some x₂ y₂ h₂ - Point.some x₁ y₁ h₁) := by
  have hc₁ := equation_short hW h₁.1
  have hc₂ := equation_short hW h₂.1
  rw [sub_eq_add_neg, Point.neg_some]
  have hneg : W.negY x₁ y₁ = -y₁ := negY_short hW x₁ y₁
  by_cases hxy : x₂ = x₁ ∧ y₂ = W.negY x₁ (W.negY x₁ y₁)
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]; trivial
  rw [Point.add_some hxy]
  simp only [inE1_some]
  obtain ⟨-, hx3, -, -, -⟩ := add_line_facts hW h₂.1 ((nonsingular_neg ..).mpr h₁).1 hxy
  set ℓ := W.slope x₂ x₁ y₂ (W.negY x₁ y₁) with hℓ

  have hℓv : 1 < v ℓ := by
    by_contra hℓ1
    push_neg at hℓ1
    have hfin : ∃ x y : F, y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ ∧ v x ≤ 1 ∧ v (2 * y) ≤ ε ∧
        v (3 * x ^ 2 + W.a₄) ≤ ε := by
      by_cases hx : x₂ = x₁
      · have hy : y₂ ≠ W.negY x₁ (W.negY x₁ y₁) := fun h => hxy ⟨hx, h⟩
        rw [negY_negY] at hy
        have hyy : y₂ = -y₁ := by
          have : (y₂ - y₁) * (y₂ + y₁) = 0 := by
            rw [← hx] at hc₁; linear_combination hc₂ - hc₁
          rcases mul_eq_zero.mp this with h | h
          · exact absurd (sub_eq_zero.mp h) hy
          · linear_combination h
        have hy2 : y₂ ≠ W.negY x₁ (W.negY x₁ y₁) := by rw [negY_negY]; exact hy
        have hsl := slope_of_Y_ne hx hy2
        rw [← hℓ] at hsl
        obtain ⟨ha1, ha2, ha3⟩ := hW
        have hden : y₂ - W.negY x₂ y₂ ≠ 0 := by
          rw [negY_short ⟨ha1, ha2, ha3⟩]
          intro h; apply hy; linear_combination h - hyy
        have hℓ2 : ℓ * (2 * y₂) = 3 * x₂ ^ 2 + W.a₄ := by
          rw [hsl, negY_short ⟨ha1, ha2, ha3⟩, ha1, ha2]
          rw [negY_short ⟨ha1, ha2, ha3⟩] at hden
          rw [show (2:F) * y₂ = y₂ - -y₂ by ring, div_mul_cancel₀ _ hden]
          ring
        refine ⟨x₂, y₂, hc₂, hx₂, ?_, ?_⟩
        · have : 2 * y₂ = y₂ - y₁ := by rw [hyy]; ring
          rw [this]; exact hdy
        · rw [← hℓ2, map_mul]
          refine (mul_le_of_le_one_left' hℓ1).trans ?_
          have : 2 * y₂ = y₂ - y₁ := by rw [hyy]; ring
          rw [this]; exact hdy
      · have hsl : ℓ = (y₂ - W.negY x₁ y₁) / (x₂ - x₁) := slope_of_X_ne hx
        rw [hneg] at hsl
        have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx
        have hl1 : ℓ * (x₂ - x₁) = y₂ + y₁ := by rw [hsl]; field_simp; ring
        have hl2 : ℓ * (y₂ - y₁) = x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + W.a₄ := by
          have : (x₂ - x₁) * (ℓ * (y₂ - y₁) - (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + W.a₄)) = 0 := by
            linear_combination (y₂ - y₁) * hl1 + hc₂ - hc₁
          linear_combination (mul_eq_zero.mp this).resolve_left hne
        refine ⟨x₁, y₁, hc₁, hx₁, ?_, ?_⟩
        · have : 2 * y₁ = ℓ * (x₂ - x₁) - (y₂ - y₁) := by rw [hl1]; ring
          rw [this]
          refine (Valuation.map_sub _ _ _).trans (max_le ?_ hdy)
          rw [map_mul]; exact (mul_le_of_le_one_left' hℓ1).trans hdx
        · have : 3 * x₁ ^ 2 + W.a₄ = ℓ * (y₂ - y₁) - (x₂ - x₁) * (x₂ + 2 * x₁) := by
            rw [hl2]; ring
          rw [this]
          refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
          · rw [map_mul]; exact (mul_le_of_le_one_left' hℓ1).trans hdy
          · rw [map_mul]
            refine (mul_le_of_le_one_right' ?_).trans hdx
            exact vle1_add v hx₂ (vle1_mul v (vle1_ofNat v 2) hx₁)
    obtain ⟨x, y, hc, hx, h2y, h3⟩ := hfin
    exact absurd (disc_bound v ha hb hx hc hε1 h2y h3) (not_le.mpr hD)

  have hx3v : 1 < v (W.addX x₂ x₁ ℓ) := by
    rw [hx3]
    have hsmall : v (x₂ + x₁) < v (ℓ ^ 2) := by
      rw [map_pow]
      exact lt_of_le_of_lt (vle1_add v hx₂ hx₁) (one_lt_pow₀ hℓv two_ne_zero)
    have : ℓ ^ 2 - x₂ - x₁ = ℓ ^ 2 - (x₂ + x₁) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left v hsmall, map_pow]
    exact one_lt_pow₀ hℓv two_ne_zero
  have hns := nonsingular_add h₂ ((nonsingular_neg ..).mpr h₁) hxy
  exact one_lt_vy_of_one_lt_vx v ha hb (equation_short hW hns.1) hx3v

end General

theorem exists_pow_le_of_lt_one {ρ ε : ℤᵐ⁰} (hρ : ρ < 1) (hε : ε ≠ 0) :
    ∃ n : ℕ, ρ ^ n ≤ ε := by
  obtain ⟨k, hk⟩ := WithZero.exists_exp_neg_natCast_lt hε
  have hρ' : ρ ≤ WithZero.exp (-1 : ℤ) := by
    rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using hρ
  refine ⟨k, ?_⟩
  calc ρ ^ k ≤ (WithZero.exp (-1 : ℤ)) ^ k := pow_le_pow_left₀ zero_le' hρ' k
    _ = WithZero.exp (-(k : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
    _ ≤ ε := hk.le

section Upgrade

variable {F : Type*} [Field F] [DecidableEq F] (v : Valuation F ℤᵐ⁰)
variable {W : WeierstrassCurve.Affine F}

theorem exists_deep_multiple (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {R : W.Point} (hR : InE1 v R) (hnt : ∀ k : ℕ, 0 < k → k • R ≠ 0) {q : ℕ}
    (hq0 : q ≠ 0) (hq : v (q : F) < 1) {ε : ℤᵐ⁰} (hε : ε ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ InE1 v (n • R) ∧ v (tCoord (n • R)) ≤ ε := by
  have hτ1 : v (tCoord R) < 1 := tCoord_val_lt_one v hW ha hb hR
  set ρ := max (v (q : F)) (v (tCoord R) ^ 4) with hρ
  have hρ1 : ρ < 1 := max_lt hq (pow_lt_one₀ zero_le' hτ1 (by norm_num))
  have hnt' : ∀ j : ℕ, ∀ k : ℕ, 0 < k → k • (q ^ j • R) ≠ 0 := by
    intro j k hk
    rw [smul_smul]
    exact hnt _ (Nat.mul_pos hk (pow_pos (Nat.pos_of_ne_zero hq0) j))
  have key : ∀ j : ℕ, InE1 v (q ^ j • R) ∧ v (tCoord (q ^ j • R)) ≤ ρ ^ j * v (tCoord R) := by
    intro j
    induction j with
    | zero => simp [hR]
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hc := nsmul_congr v hW ha hb ih1 (hnt' j) q
      have hle := nsmul_val_le v hW ha hb hR hnt (q ^ j)
      have hj : q ^ (j + 1) • R = q • (q ^ j • R) := by rw [smul_smul, pow_succ, mul_comm]
      rw [hj]
      refine ⟨hc.1, ?_⟩
      set τ := tCoord (q ^ j • R)
      have h1 : v (tCoord (q • (q ^ j • R))) ≤ v τ * ρ := by
        have : tCoord (q • (q ^ j • R)) = (tCoord (q • (q ^ j • R)) - q * τ) + q * τ := by ring
        rw [this]
        apply v.map_add_le
        · refine hc.2.trans ?_
          rw [show v τ ^ 5 = v τ * v τ ^ 4 from pow_succ' (v τ) 4]
          exact mul_le_mul_right ((pow_le_pow_left₀ zero_le' hle 4).trans (le_max_right _ _)) _
        · rw [map_mul, mul_comm]
          exact mul_le_mul_right (le_max_left _ _) _
      calc v (tCoord (q • (q ^ j • R))) ≤ v τ * ρ := h1
        _ ≤ ρ ^ j * v (tCoord R) * ρ := mul_le_mul_left ih2 _
        _ = ρ ^ (j + 1) * v (tCoord R) := by rw [mul_right_comm, ← pow_succ]
  obtain ⟨j, hj⟩ := exists_pow_le_of_lt_one hρ1 hε
  refine ⟨q ^ j, pow_pos (Nat.pos_of_ne_zero hq0) j, (key j).1, ?_⟩
  calc v (tCoord (q ^ j • R)) ≤ ρ ^ j * v (tCoord R) := (key j).2
    _ ≤ ρ ^ j * 1 := mul_le_mul_right hτ1.le _
    _ = ρ ^ j := mul_one _
    _ ≤ ε := hj

end Upgrade

end ManinKP.Approx
end

-- ApproxGlobal

section
namespace ManinKP.Approx

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open scoped NumberField WithZero

variable {L : Type*} [Field L] [NumberField L]

theorem exists_some_of_ne_zero {W : WeierstrassCurve.Affine L} {P : W.Point} (h : P ≠ 0) :
    ∃ x y : L, ∃ h' : W.Nonsingular x y, P = Point.some x y h' := by
  cases P with
  | zero => exact absurd rfl h
  | some x y h' => exact ⟨x, y, h', rfl⟩

theorem valuation_le_one_of_isIntegral (𝔭 : HeightOneSpectrum (𝓞 L)) {x : L}
    (hx : IsIntegral ℤ x) : 𝔭.valuation L x ≤ 1 := by
  have := 𝔭.valuation_le_one (K := L) (⟨x, hx⟩ : 𝓞 L)
  exact this

theorem valuation_intCast_ne_zero (𝔭 : HeightOneSpectrum (𝓞 L)) {m : ℤ} (hm : m ≠ 0) :
    𝔭.valuation L (m : L) ≠ 0 := by
  rw [Ne, Valuation.zero_iff]; exact_mod_cast hm

theorem valuation_intCast_lt_one (𝔭 : HeightOneSpectrum (𝓞 L)) {m : ℤ}
    (hm : (m : 𝓞 L) ∈ 𝔭.asIdeal) : 𝔭.valuation L (m : L) < 1 := by
  have := (𝔭.valuation_lt_one_iff_mem (K := L) (m : 𝓞 L)).mpr hm
  exact this

theorem exists_nsmul_inE1 [DecidableEq L] (𝔭 : HeightOneSpectrum (𝓞 L))
    {W : WeierstrassCurve.Affine L} (hW : IsShort W)
    (ha : 𝔭.valuation L W.a₄ ≤ 1) (hb : 𝔭.valuation L W.a₆ ≤ 1)
    (hΔ : 4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0) {Q : W.Point}
    (hnt : ∀ k : ℕ, 0 < k → k • Q ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ InE1 (𝔭.valuation L) (k • Q) := by
  classical
  set v := 𝔭.valuation L with hv
  have hD0 : v (4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact hΔ
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔭.ne_bot
  have hvπ : v (algebraMap (𝓞 L) L π) < 1 := (𝔭.valuation_lt_one_iff_mem (K := L) π).mpr hπ
  obtain ⟨n, hn⟩ := exists_pow_le_of_lt_one hvπ hD0
  set c : 𝓞 L := π ^ (n + 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ hπ0
  have hvc : v (algebraMap (𝓞 L) L c) < v (4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) := by
    rw [hc, map_pow, map_pow, pow_succ]
    calc v (algebraMap (𝓞 L) L π) ^ n * v (algebraMap (𝓞 L) L π)
        < v (algebraMap (𝓞 L) L π) ^ n * 1 := by
          apply mul_lt_mul_of_pos_left hvπ
          apply pow_pos
          rw [Valuation.pos_iff]
          simpa using hπ0
      _ = _ := mul_one _
      _ ≤ _ := hn
  have hvc0 : v (algebraMap (𝓞 L) L c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; simpa using hc0
  have hvc1 : v (algebraMap (𝓞 L) L c) ≤ 1 := 𝔭.valuation_le_one c
  let γ : (ℤᵐ⁰)ˣ := Units.mk0 _ hvc0
  have happrox : ∀ z : L, v z ≤ 1 → ∃ r : 𝓞 L, v (algebraMap (𝓞 L) L r - z) < γ :=
    fun z hz => 𝔭.exists_valuation_sub_lt_of_integer (K := L) hz γ
  haveI : Finite (𝓞 L ⧸ Ideal.span {c}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by rwa [Ne, Ideal.span_singleton_eq_bot])
  let res : L → 𝓞 L ⧸ Ideal.span {c} := fun z =>
    if h : v z ≤ 1 then Ideal.Quotient.mk _ (Classical.choose (happrox z h)) else 0
  have hres : ∀ z z' : L, v z ≤ 1 → v z' ≤ 1 → res z = res z' →
      v (z' - z) ≤ v (algebraMap (𝓞 L) L c) := by
    intro z z' hz hz' he
    simp only [res, dif_pos hz, dif_pos hz'] at he
    have h1 := Classical.choose_spec (happrox z hz)
    have h2 := Classical.choose_spec (happrox z' hz')
    set r := Classical.choose (happrox z hz)
    set r' := Classical.choose (happrox z' hz')
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at he
    obtain ⟨w, hw⟩ := he
    have hdiff : z' - z = (algebraMap (𝓞 L) L r - z) - (algebraMap (𝓞 L) L r' - z') -
        algebraMap (𝓞 L) L (r - r') := by rw [map_sub]; ring
    rw [hdiff]
    refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le h1.le ?_)) ?_)
    · exact h2.le
    · rw [← hw, map_mul, map_mul]
      exact mul_le_of_le_one_left' (𝔭.valuation_le_one w)
  by_contra hno
  push_neg at hno

  have hint : ∀ k : ℕ, 0 < k → ∃ x y : L, ∃ h' : W.Nonsingular x y,
      k • Q = Point.some x y h' ∧ v x ≤ 1 ∧ v y ≤ 1 := by
    intro k hk
    obtain ⟨x, y, h', hP⟩ := exists_some_of_ne_zero (hnt k hk)
    have hy : v y ≤ 1 := by
      have := hno k hk
      rw [hP, inE1_some] at this
      exact not_lt.mp this
    refine ⟨x, y, h', hP, ?_, hy⟩
    by_contra hx
    push_neg at hx
    exact absurd (one_lt_vy_of_one_lt_vx v ha hb (equation_short hW h'.1) hx) (not_lt.mpr hy)
  let xc : W.Point → L := fun P => match P with
    | .zero => 0
    | .some x _ _ => x
  let yc : W.Point → L := fun P => match P with
    | .zero => 0
    | .some _ y _ => y
  let f : ℕ → (𝓞 L ⧸ Ideal.span {c}) × (𝓞 L ⧸ Ideal.span {c}) :=
    fun k => (res (xc ((k + 1) • Q)), res (yc ((k + 1) • Q)))
  have main : ∀ i j : ℕ, i < j → f i = f j → False := by
    intro i j hij hf
    obtain ⟨x₁, y₁, h₁, hP₁, hx₁, hy₁⟩ := hint (i + 1) (Nat.succ_pos i)
    obtain ⟨x₂, y₂, h₂, hP₂, hx₂, hy₂⟩ := hint (j + 1) (Nat.succ_pos j)
    simp only [f, Prod.mk.injEq] at hf
    rw [hP₁, hP₂] at hf
    obtain ⟨hfx, hfy⟩ := hf
    have hdx := hres x₁ x₂ hx₁ hx₂ hfx
    have hdy : v (y₂ - y₁) ≤ v (algebraMap (𝓞 L) L c) := hres y₁ y₂ hy₁ hy₂ hfy
    have hE := diff_inE1_of_close v hW ha hb h₁ h₂ hx₁ hx₂ hvc1 hdx hdy hvc
    rw [← hP₁, ← hP₂, show j + 1 = (j - i) + (i + 1) by omega, add_nsmul, add_sub_cancel_right] at hE
    exact hno _ (by omega) hE
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with h | h
  · exact main i j h hf
  · exact main j i h hf.symm

theorem exists_good_multiple [DecidableEq L] (𝔭 : HeightOneSpectrum (𝓞 L))
    {W : WeierstrassCurve.Affine L} (hW : IsShort W)
    (ha : 𝔭.valuation L W.a₄ ≤ 1) (hb : 𝔭.valuation L W.a₆ ≤ 1)
    (hΔ : 4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0) {Q : W.Point}
    (hnt : ∀ k : ℕ, 0 < k → k • Q ≠ 0) {m : ℤ} (hm0 : m ≠ 0) (hm : (m : 𝓞 L) ∈ 𝔭.asIdeal) :
    ∃ M : ℕ, 0 < M ∧ InE1 (𝔭.valuation L) (M • Q) ∧
      𝔭.valuation L (tCoord (M • Q)) ^ 4 ≤ 𝔭.valuation L (m : L) := by
  set v := 𝔭.valuation L with hv
  obtain ⟨k, hk, hkE⟩ := exists_nsmul_inE1 𝔭 hW ha hb hΔ hnt
  have hntk : ∀ n : ℕ, 0 < n → n • (k • Q) ≠ 0 := by
    intro n hn; rw [smul_smul]; exact hnt _ (Nat.mul_pos hn hk)
  have hvm : v (m : L) < 1 := valuation_intCast_lt_one 𝔭 hm
  have hvq : v ((m.natAbs : ℕ) : L) < 1 := by
    rcases Int.natAbs_eq m with h | h
    · rw [h] at hvm; simpa using hvm
    · rw [h, Int.cast_neg, Valuation.map_neg] at hvm; simpa using hvm
  obtain ⟨n, hn, hnE, hnv⟩ := exists_deep_multiple v hW ha hb hkE hntk (Int.natAbs_ne_zero.mpr hm0) hvq
    (valuation_intCast_ne_zero 𝔭 hm0)
  refine ⟨n * k, Nat.mul_pos hn hk, ?_, ?_⟩
  · rw [← smul_smul]; exact hnE
  · rw [← smul_smul]
    have h1 : v (tCoord (n • k • Q)) ≤ 1 := (tCoord_val_lt_one v hW ha hb hnE).le
    exact (pow_le_of_le_one zero_le' h1 (by norm_num)).trans hnv

theorem exists_coprime_denominator {m : 𝓞 L} (hm : m ≠ 0) (y : L)
    (hy : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), m ∈ 𝔭.asIdeal → 𝔭.valuation L y ≤ 1) :
    ∃ u w : 𝓞 L, IsCoprime m w ∧ y * algebraMap (𝓞 L) L w = algebraMap (𝓞 L) L u := by
  let J : Ideal (𝓞 L) :=
    { carrier := {w | ∃ u : 𝓞 L, y * algebraMap (𝓞 L) L w = algebraMap (𝓞 L) L u}
      add_mem' := by
        rintro a b ⟨u, hu⟩ ⟨u', hu'⟩
        exact ⟨u + u', by rw [map_add, mul_add, hu, hu', map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨u, hu⟩
        refine ⟨c * u, ?_⟩
        simp only [smul_eq_mul, map_mul]
        rw [← hu]; ring }
  have htop : J ⊔ Ideal.span {m} = ⊤ := by
    by_contra h
    obtain ⟨𝔐, hmax, hle⟩ := Ideal.exists_le_maximal _ h
    have hm𝔐 : m ∈ 𝔐 := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self m))
    have hne : 𝔐 ≠ ⊥ := by
      intro h0; rw [h0, Ideal.mem_bot] at hm𝔐; exact hm hm𝔐
    let 𝔭 : HeightOneSpectrum (𝓞 L) := ⟨𝔐, hmax.isPrime, hne⟩
    obtain ⟨n, ⟨d, hd⟩, hnd⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer (K := L) y (hy 𝔭 hm𝔐)
    have hdJ : d ∈ J := ⟨n, hnd⟩
    exact hd (hle (Ideal.mem_sup_left hdJ))
  have h1 : (1 : 𝓞 L) ∈ J ⊔ Ideal.span {m} := by rw [htop]; trivial
  obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨α, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨u, hu⟩ := hw
  exact ⟨u, w, ⟨α, 1, by rw [one_mul, add_comm]; exact hwz⟩, hu⟩

theorem not_isUnit_two : ¬ IsUnit (2 : 𝓞 L) := by
  intro h
  have h' := h.map (Algebra.norm ℤ (S := 𝓞 L))
  rw [show (2 : 𝓞 L) = algebraMap ℤ (𝓞 L) 2 by simp, Algebra.norm_algebraMap] at h'
  rw [isUnit_pow_iff (Module.finrank_pos (R := ℤ) (M := 𝓞 L)).ne'] at h'
  rw [Int.isUnit_iff] at h'
  omega

theorem core_approx_nonunit [DecidableEq L] {W : WeierstrassCurve.Affine L} (hW : IsShort W)
    (ha : IsIntegral ℤ W.a₄) (hb : IsIntegral ℤ W.a₆)
    (hΔ : 4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0) {Q : W.Point}
    (hnt : ∀ k : ℕ, 0 < k → k • Q ≠ 0) (j m : ℤ) (hm0 : m ≠ 0)
    (hmu : ¬ IsUnit (m : 𝓞 L)) :
    ∃ k₁ k₂ : ℕ, tCoord (k₁ • Q) ≠ 0 ∧ tCoord (k₂ • Q) ≠ 0 ∧ ∃ b d : 𝓞 L, b ≠ 0 ∧ d ≠ 0 ∧
      algebraMap (𝓞 L) L b / algebraMap (𝓞 L) L d = tCoord (k₁ • Q) / tCoord (k₂ • Q) ∧
      IsCoprime (m : 𝓞 L) d ∧ (m : 𝓞 L) ∣ b - (j : 𝓞 L) * d := by
  classical
  have hm0' : (m : 𝓞 L) ≠ 0 := by exact_mod_cast hm0
  have hPfin : {𝔭 : HeightOneSpectrum (𝓞 L) | (m : 𝓞 L) ∈ 𝔭.asIdeal}.Finite := by
    have := Ring.HasFiniteQuotients.finite_setOfPred_mem (m : 𝓞 L) hm0'
    exact this.preimage (fun a _ b _ h => HeightOneSpectrum.ext h)
  obtain ⟨𝔭₀, h𝔭₀⟩ : ∃ 𝔭 : HeightOneSpectrum (𝓞 L), (m : 𝓞 L) ∈ 𝔭.asIdeal := by
    obtain ⟨𝔐, hmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(m : 𝓞 L)})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have hm𝔐 := hle (Ideal.mem_span_singleton_self _)
    refine ⟨⟨𝔐, hmax.isPrime, ?_⟩, hm𝔐⟩
    intro h0; rw [h0, Ideal.mem_bot] at hm𝔐; exact hm0' hm𝔐
  have hv1 : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), 𝔭.valuation L W.a₄ ≤ 1 :=
    fun 𝔭 => valuation_le_one_of_isIntegral 𝔭 ha
  have hv2 : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), 𝔭.valuation L W.a₆ ≤ 1 :=
    fun 𝔭 => valuation_le_one_of_isIntegral 𝔭 hb
  have hgood : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), ∃ M : ℕ, 0 < M ∧
      ((m : 𝓞 L) ∈ 𝔭.asIdeal → InE1 (𝔭.valuation L) (M • Q) ∧
        𝔭.valuation L (tCoord (M • Q)) ^ 4 ≤ 𝔭.valuation L (m : L)) := by
    intro 𝔭
    by_cases h : (m : 𝓞 L) ∈ 𝔭.asIdeal
    · obtain ⟨M, hM, h1, h2⟩ := exists_good_multiple 𝔭 hW (hv1 𝔭) (hv2 𝔭) hΔ hnt hm0 h
      exact ⟨M, hM, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose Mf hMf hMgood using hgood
  set M := ∏ 𝔭 ∈ hPfin.toFinset, Mf 𝔭 with hM
  have hMpos : 0 < M := Finset.prod_pos (fun 𝔭 _ => hMf 𝔭)
  set R := M • Q with hR
  have hntR : ∀ k : ℕ, 0 < k → k • R ≠ 0 := by
    intro k hk; rw [hR, smul_smul]; exact hnt _ (Nat.mul_pos hk hMpos)
  have hRgood : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), (m : 𝓞 L) ∈ 𝔭.asIdeal →
      InE1 (𝔭.valuation L) R ∧ 𝔭.valuation L (tCoord R) ^ 4 ≤ 𝔭.valuation L (m : L) := by
    intro 𝔭 h𝔭
    obtain ⟨hE, hle⟩ := hMgood 𝔭 h𝔭
    have hmem : 𝔭 ∈ hPfin.toFinset := by rw [Set.Finite.mem_toFinset]; exact h𝔭
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Mf hmem
    have hRc : R = c • (Mf 𝔭 • Q) := by rw [hR, hM, hc, smul_smul, mul_comm]
    have hntM : ∀ k : ℕ, 0 < k → k • (Mf 𝔭 • Q) ≠ 0 := by
      intro k hk; rw [smul_smul]; exact hnt _ (Nat.mul_pos hk (hMf 𝔭))
    rw [hRc]
    exact ⟨(nsmul_congr _ hW (hv1 𝔭) (hv2 𝔭) hE hntM c).1,
      (pow_le_pow_left₀ zero_le' (nsmul_val_le _ hW (hv1 𝔭) (hv2 𝔭) hE hntM c) 4).trans hle⟩
  have hR0 : R ≠ 0 := by simpa using hntR 1 one_pos
  set τ := tCoord R with hτ
  have hτ0 : τ ≠ 0 :=
    tCoord_ne_zero_of_inE1 (𝔭₀.valuation L) hW (hv1 𝔭₀) (hv2 𝔭₀) (hRgood 𝔭₀ h𝔭₀).1 hR0

  set K₁ : ℤ := j + (m.natAbs : ℤ) * (|j| + 1) with hK₁
  have hK₁pos : 0 < K₁ := by
    have h1 : (1 : ℤ) ≤ m.natAbs := by have := Int.natAbs_pos.mpr hm0; omega
    have h2 : |j| + 1 ≤ (m.natAbs : ℤ) * (|j| + 1) :=
      le_mul_of_one_le_left (by positivity) h1
    have h3 := neg_abs_le j
    omega
  set k₁ : ℕ := K₁.toNat with hk₁def
  have hk₁ : (k₁ : ℤ) = K₁ := Int.toNat_of_nonneg hK₁pos.le
  have hk₁pos : 0 < k₁ := by omega
  have hdvd : m ∣ (k₁ : ℤ) - j := by
    rw [hk₁, hK₁, add_sub_cancel_left]
    exact (Int.dvd_natAbs.mpr dvd_rfl).mul_right _
  obtain ⟨q, hq⟩ := hdvd
  have hk₁R : InE1 (𝔭₀.valuation L) (k₁ • R) :=
    (nsmul_congr _ hW (hv1 𝔭₀) (hv2 𝔭₀) (hRgood 𝔭₀ h𝔭₀).1 hntR k₁).1
  have ht₁0 : tCoord (k₁ • R) ≠ 0 :=
    tCoord_ne_zero_of_inE1 (𝔭₀.valuation L) hW (hv1 𝔭₀) (hv2 𝔭₀) hk₁R (hntR k₁ hk₁pos)
  set z : L := tCoord (k₁ • R) / τ - j with hz
  have hmL : (m : L) ≠ 0 := by exact_mod_cast hm0
  have hzloc : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), (m : 𝓞 L) ∈ 𝔭.asIdeal →
      𝔭.valuation L (z / m) ≤ 1 := by
    intro 𝔭 h𝔭
    obtain ⟨hE, hle⟩ := hRgood 𝔭 h𝔭
    have hc := (nsmul_congr (𝔭.valuation L) hW (hv1 𝔭) (hv2 𝔭) hE hntR k₁).2
    have hvτ0 : 𝔭.valuation L τ ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hτ0
    have hvm0 : 𝔭.valuation L (m : L) ≠ 0 := valuation_intCast_ne_zero 𝔭 hm0
    have h1 : 𝔭.valuation L (tCoord (k₁ • R) / τ - k₁) ≤ 𝔭.valuation L (m : L) := by
      have : tCoord (k₁ • R) / τ - k₁ = (tCoord (k₁ • R) - k₁ * τ) / τ := by
        field_simp
      rw [this, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hvτ0)]
      calc 𝔭.valuation L (tCoord (k₁ • R) - k₁ * τ) ≤ 𝔭.valuation L τ ^ 5 := hc
        _ = 𝔭.valuation L τ ^ 4 * 𝔭.valuation L τ := pow_succ _ _
        _ ≤ 𝔭.valuation L (m : L) * 𝔭.valuation L τ := mul_le_mul_left hle _
    have h2 : 𝔭.valuation L (((k₁ : ℤ) : L) - j) ≤ 𝔭.valuation L (m : L) := by
      have : ((k₁ : ℤ) : L) - (j : L) = (m : L) * (q : L) := by exact_mod_cast hq
      rw [this, map_mul]
      exact mul_le_of_le_one_right' (v_intCast_le_one _ q)
    have h3 : 𝔭.valuation L z ≤ 𝔭.valuation L (m : L) := by
      have : z = (tCoord (k₁ • R) / τ - k₁) + (((k₁ : ℤ) : L) - j) := by
        rw [hz]; push_cast; ring
      rw [this]; exact (𝔭.valuation L).map_add_le h1 h2
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hvm0)]
    exact h3
  obtain ⟨u, w, hcop, huw⟩ := exists_coprime_denominator hm0' (z / m) hzloc
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hmu (isCoprime_zero_right.mp hcop)
  have hW0 : algebraMap (𝓞 L) L w ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr hw0
  refine ⟨k₁ * M, M, ?_, ?_, (j : 𝓞 L) * w + (m : 𝓞 L) * u, w, ?_, hw0, ?_, hcop, ?_⟩
  · rw [← smul_smul]; exact ht₁0
  · exact hτ0
  · intro hb0
    have : algebraMap (𝓞 L) L ((j : 𝓞 L) * w + (m : 𝓞 L) * u) = 0 := by rw [hb0, map_zero]
    rw [map_add, map_mul, map_mul, map_intCast, map_intCast, ← huw] at this
    have h' : ((j : L) + z) * algebraMap (𝓞 L) L w = 0 := by
      rw [← this]; field_simp
    rcases mul_eq_zero.mp h' with h | h
    · rw [hz] at h
      have : tCoord (k₁ • R) / τ = 0 := by linear_combination h
      exact (div_ne_zero ht₁0 hτ0) this
    · exact hW0 h
  · rw [← smul_smul, ← hR, map_add, map_mul, map_mul, map_intCast, map_intCast, ← huw]
    rw [div_eq_iff hW0]
    field_simp
    rw [hz]
    ring
  · exact ⟨u, by ring⟩

theorem core_approx [DecidableEq L] {W : WeierstrassCurve.Affine L} (hW : IsShort W)
    (ha : IsIntegral ℤ W.a₄) (hb : IsIntegral ℤ W.a₆)
    (hΔ : 4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0) {Q : W.Point}
    (hnt : ∀ k : ℕ, 0 < k → k • Q ≠ 0) (j m : ℤ) (hm0 : m ≠ 0) :
    ∃ k₁ k₂ : ℕ, tCoord (k₁ • Q) ≠ 0 ∧ tCoord (k₂ • Q) ≠ 0 ∧ ∃ b d : 𝓞 L, b ≠ 0 ∧ d ≠ 0 ∧
      algebraMap (𝓞 L) L b / algebraMap (𝓞 L) L d = tCoord (k₁ • Q) / tCoord (k₂ • Q) ∧
      IsCoprime (m : 𝓞 L) d ∧ (m : 𝓞 L) ∣ b - (j : 𝓞 L) * d := by
  have h2m : (2 * m : ℤ) ≠ 0 := by omega
  have hnu : ¬ IsUnit (((2 * m : ℤ)) : 𝓞 L) := by
    intro h
    push_cast at h
    exact not_isUnit_two (isUnit_of_mul_isUnit_left h)
  obtain ⟨k₁, k₂, h1, h2, b, d, hb0, hd0, he, hcop, hdvd⟩ :=
    core_approx_nonunit hW ha hb hΔ hnt j (2 * m) h2m hnu
  refine ⟨k₁, k₂, h1, h2, b, d, hb0, hd0, he, ?_, ?_⟩
  · push_cast at hcop; exact hcop.of_mul_left_right
  · push_cast at hdvd; exact (dvd_mul_left _ _).trans hdvd

end ManinKP.Approx
end

-- ApproxPoonen

section
namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine Approx
open scoped NumberField WeierstrassCurve.Affine

def approxPoonenSet {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (L : Type*) [Field L]
    [Algebra K L] [DecidableEq L] (N : ℕ) : Set L :=
  { s | ∃ R₁ R₂ : (W⁄L).Point, tCoord (N • R₁) ≠ 0 ∧ tCoord (N • R₂) ≠ 0 ∧
      s = tCoord (N • R₁) / tCoord (N • R₂) }

theorem short_disc_ne_zero {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
  have hΔ := W.isUnit_Δ.ne_zero
  intro h
  apply hΔ
  rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, h1, h2, h3]
  linear_combination (-16) * h

theorem coprimeFractionApproximation_of_nonTorsion {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (hW : IsShort W)
    (hΔ : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0)
    (ha : IsIntegral ℤ W.a₄) (hb : IsIntegral ℤ W.a₆) (N : ℕ) (hN : 0 < N)
    (P : (W⁄K).Point) (hP : ∀ n : ℕ, 0 < n → n • P ≠ 0) :
    CoprimeFractionApproximation (approxPoonenSet W L N) := by
  obtain ⟨h1, h2, h3⟩ := hW
  have hW' : IsShort (W⁄L) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3]
  have ha' : IsIntegral ℤ (W⁄L).a₄ := by
    simpa using ha.algebraMap (B := L)
  have hb' : IsIntegral ℤ (W⁄L).a₆ := by
    simpa using hb.algebraMap (B := L)
  have hΔ' : 4 * (4 * (W⁄L).a₄ ^ 3 + 27 * (W⁄L).a₆ ^ 2) ≠ 0 := by
    have : (4 : L) * (4 * (W⁄L).a₄ ^ 3 + 27 * (W⁄L).a₆ ^ 2) =
        algebraMap K L (4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) := by simp only [map_mul, map_add, map_pow, map_ofNat, baseChange_a₄, baseChange_a₆]
    rw [this]
    exact (map_ne_zero _).mpr (mul_ne_zero (by norm_num : (4:K) ≠ 0) hΔ)
  set P' : (W⁄L).Point := Point.baseChange (W' := W) K L P with hP'
  have hnt : ∀ k : ℕ, 0 < k → k • (N • P') ≠ 0 := by
    intro k hk h
    have h0 : Point.baseChange (W' := W) K L ((k * N) • P) = 0 := by
      rw [map_nsmul, ← smul_smul]; exact h
    have := Point.map_injective (W' := W) (Algebra.ofId K L) (h0.trans (map_zero _).symm)
    exact hP _ (Nat.mul_pos hk hN) this
  intro j m hm
  obtain ⟨k₁, k₂, ht1, ht2, b, d, hb0, hd0, he, hcop, hdvd⟩ :=
    core_approx hW' ha' hb' hΔ' hnt j m hm
  refine ⟨b, d, hb0, hd0, ⟨k₁ • P', k₂ • P', ?_, ?_, ?_⟩, hcop, hdvd⟩
  · rw [smul_comm]; exact ht1
  · rw [smul_comm]; exact ht2
  · rw [smul_comm N k₁, smul_comm N k₂]; exact he

end ManinKP
end

-- PoonenSet

section
namespace ManinKP

open MvPolynomial

section FieldDioph

variable {L : Type} [Field L]

def IsPolyFn {ι : Type} (f : (ι → L) → L) : Prop :=
  ∃ p : MvPolynomial ι L, ∀ v, f v = eval v p

def IsDioph {ι : Type} (A : (ι → L) → Prop) : Prop :=
  ∃ (m n : Type) (_ : Finite m) (_ : Finite n) (P : m → MvPolynomial (ι ⊕ n) L),
    ∀ v, A v ↔ ∃ u : n → L, ∀ i, eval (Sum.elim v u) (P i) = 0

variable {ι : Type}

theorem isPolyFn_const (c : L) : IsPolyFn (fun _ : ι → L => c) :=
  ⟨C c, fun v => by simp⟩

theorem isPolyFn_proj (i : ι) : IsPolyFn (fun v : ι → L => v i) :=
  ⟨X i, fun v => by simp⟩

theorem isPolyFn_add {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v + g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun v => by simp [hp, hq]⟩

theorem isPolyFn_sub {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v - g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun v => by simp [hp, hq]⟩

theorem isPolyFn_mul {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v * g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun v => by simp [hp, hq]⟩

theorem isPolyFn_neg {f : (ι → L) → L} (hf : IsPolyFn f) :
    IsPolyFn (fun v => - f v) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun v => by simp [hp]⟩

theorem isPolyFn_pow {f : (ι → L) → L} (hf : IsPolyFn f) (k : ℕ) :
    IsPolyFn (fun v => f v ^ k) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ k, fun v => by simp [hp]⟩

theorem isPolyFn_lift {κ : Type} {f : (ι → L) → L} (hf : IsPolyFn f) :
    IsPolyFn (fun v : ι ⊕ κ → L => f (fun i => v (Sum.inl i))) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨rename Sum.inl p, fun v => by show f _ = _; rw [hp, eval_rename]; rfl⟩

theorem isDioph_congr {A B : (ι → L) → Prop} (h : ∀ v, A v ↔ B v) (hA : IsDioph A) :
    IsDioph B := by
  obtain ⟨m, n, hm, hn, P, hP⟩ := hA
  exact ⟨m, n, hm, hn, P, fun v => (h v).symm.trans (hP v)⟩

theorem isDioph_eq {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsDioph (fun v => f v = g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨Unit, Empty, inferInstance, inferInstance, fun _ => rename Sum.inl (p - q),
    fun v => ?_⟩
  simp only [eval_rename, Sum.elim_comp_inl, map_sub, sub_eq_zero, hp, hq]
  simp

theorem isDioph_and {A B : (ι → L) → Prop} (hA : IsDioph A) (hB : IsDioph B) :
    IsDioph (fun v => A v ∧ B v) := by
  obtain ⟨m₁, n₁, _, _, P₁, h₁⟩ := hA
  obtain ⟨m₂, n₂, _, _, P₂, h₂⟩ := hB
  refine ⟨m₁ ⊕ m₂, n₁ ⊕ n₂, inferInstance, inferInstance,
    Sum.elim (fun i => rename (Sum.map id Sum.inl) (P₁ i))
      (fun i => rename (Sum.map id Sum.inr) (P₂ i)), fun v => ?_⟩
  simp only [h₁, h₂, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_map,
    Function.comp_id]
  constructor
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    exact ⟨Sum.elim u₁ u₂, by simpa using hu₁, by simpa using hu₂⟩
  · rintro ⟨u, hu₁, hu₂⟩
    exact ⟨⟨_, hu₁⟩, ⟨_, hu₂⟩⟩

theorem isDioph_or {A B : (ι → L) → Prop} (hA : IsDioph A) (hB : IsDioph B) :
    IsDioph (fun v => A v ∨ B v) := by
  classical
  obtain ⟨m₁, n₁, _, _, P₁, h₁⟩ := hA
  obtain ⟨m₂, n₂, _, _, P₂, h₂⟩ := hB
  refine ⟨m₁ × m₂, n₁ ⊕ n₂, inferInstance, inferInstance,
    fun ij => rename (Sum.map id Sum.inl) (P₁ ij.1) *
      rename (Sum.map id Sum.inr) (P₂ ij.2), fun v => ?_⟩
  simp only [h₁, h₂, Prod.forall, map_mul, eval_rename, Sum.elim_comp_map,
    Function.comp_id]
  constructor
  · rintro (⟨u₁, hu₁⟩ | ⟨u₂, hu₂⟩)
    · exact ⟨Sum.elim u₁ 0, fun i j => by simp [hu₁ i]⟩
    · exact ⟨Sum.elim 0 u₂, fun i j => by simp [hu₂ j]⟩
  · rintro ⟨u, hu⟩
    by_cases hA' : ∀ i, eval (Sum.elim v (u ∘ Sum.inl)) (P₁ i) = 0
    · exact Or.inl ⟨_, hA'⟩
    · push_neg at hA'
      obtain ⟨i, hi⟩ := hA'
      exact Or.inr ⟨u ∘ Sum.inr, fun j => (mul_eq_zero.mp (hu i j)).resolve_left hi⟩

theorem isDioph_exists {κ : Type} [Finite κ] {B : (ι ⊕ κ → L) → Prop} (h : IsDioph B) :
    IsDioph (fun v : ι → L => ∃ w : κ → L, B (Sum.elim v w)) := by
  obtain ⟨m, n, _, _, P, hP⟩ := h
  refine ⟨m, κ ⊕ n, inferInstance, inferInstance,
    fun i => rename (Equiv.sumAssoc ι κ n) (P i), fun v => ?_⟩
  have key : ∀ u : κ ⊕ n → L, Sum.elim v u ∘ (Equiv.sumAssoc ι κ n) =
      Sum.elim (Sum.elim v (u ∘ Sum.inl)) (u ∘ Sum.inr) := by
    intro u
    funext x
    rcases x with (x | x) | x <;> rfl
  simp only [hP, eval_rename, key]
  constructor
  · rintro ⟨w, u, hu⟩
    exact ⟨Sum.elim w u, by simpa using hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u ∘ Sum.inl, u ∘ Sum.inr, hu⟩

theorem isDioph_exists1 {A : (ι → L) → L → Prop}
    (h : IsDioph (fun v : ι ⊕ Unit → L => A (fun i => v (Sum.inl i)) (v (Sum.inr ())))) :
    IsDioph (fun v => ∃ ℓ, A v ℓ) := by
  refine isDioph_congr (fun v => ?_) (isDioph_exists h)
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w (), hw⟩
  · rintro ⟨ℓ, hℓ⟩
    exact ⟨fun _ => ℓ, hℓ⟩

theorem isDioph_ne {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsDioph (fun v => f v ≠ g v) := by
  refine isDioph_congr (A := fun v => ∃ z, (f v - g v) * z = 1) (fun v => ?_)
    (isDioph_exists1 (isDioph_eq (isPolyFn_mul (isPolyFn_sub (isPolyFn_lift hf)
      (isPolyFn_lift hg)) (isPolyFn_proj _)) (isPolyFn_const 1)))
  constructor
  · rintro ⟨z, hz⟩ h
    simp [h] at hz
  · intro h
    exact ⟨(f v - g v)⁻¹, mul_inv_cancel₀ (sub_ne_zero.2 h)⟩

end FieldDioph

example : IsDioph (fun v : Fin 3 → ℚ => (v 0 = 0 ∧ v 1 ≠ v 2) ∨ ∃ ℓ, ℓ * v 0 = v 1 ^ 2 + 3) := by
  (repeat' (first | apply isDioph_and | apply isDioph_or | apply isDioph_exists1 | apply isDioph_ne | apply isDioph_eq | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))

end ManinKP
namespace ManinKP

open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

section EllipticCodes

variable {L : Type} [Field L] [DecidableEq L] (E : WeierstrassCurve.Affine L)

variable {ι : Type}

theorem isPolyFn_negY {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => E.negY (f v) (g v)) := by
  simp only [negY]
  (repeat' (first | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))

theorem isPolyFn_addX {f g h : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g)
    (hh : IsPolyFn h) : IsPolyFn (fun v => E.addX (f v) (g v) (h v)) := by
  simp only [addX]
  (repeat' (first | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))

theorem isPolyFn_addY {f g h k : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g)
    (hh : IsPolyFn h) (hk : IsPolyFn k) :
    IsPolyFn (fun v => E.addY (f v) (g v) (h v) (k v)) := by
  simp only [addY, negAddY, addX, negY]
  (repeat' (first | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))

def IsEnc : E.Point → L → L → L → Prop
  | .zero, e, x, y => e = 0 ∧ x = 0 ∧ y = 0
  | .some x' y' _, e, x, y => e = 1 ∧ x = x' ∧ y = y'

@[simp] theorem isEnc_zero (e x y : L) : IsEnc E 0 e x y ↔ e = 0 ∧ x = 0 ∧ y = 0 := Iff.rfl

@[simp] theorem isEnc_zero' (e x y : L) : IsEnc E .zero e x y ↔ e = 0 ∧ x = 0 ∧ y = 0 :=
  Iff.rfl

@[simp] theorem isEnc_some {x' y' : L} (h : E.Nonsingular x' y') (e x y : L) :
    IsEnc E (.some x' y' h) e x y ↔ e = 1 ∧ x = x' ∧ y = y' := Iff.rfl

theorem exists_isEnc (P : E.Point) : ∃ e x y, IsEnc E P e x y := by
  cases P with
  | zero => exact ⟨0, 0, 0, rfl, rfl, rfl⟩
  | some x y h => exact ⟨1, x, y, rfl, rfl, rfl⟩

theorem isEnc_unique {P Q : E.Point} {e x y : L} (hP : IsEnc E P e x y) (hQ : IsEnc E Q e x y) :
    P = Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x' y' h' =>
      exact absurd (hP.1.symm.trans hQ.1) zero_ne_one
  | some x y h =>
    cases Q with
    | zero =>
      exact absurd (hQ.1.symm.trans hP.1) zero_ne_one
    | some x' y' h' =>
      simp only [isEnc_some] at hP hQ
      obtain ⟨-, rfl, rfl⟩ := hP
      obtain ⟨-, h1, h2⟩ := hQ
      subst h1 h2
      rfl

def ValidCode (e x y : L) : Prop :=
  (e = 0 ∧ x = 0 ∧ y = 0) ∨
    (e = 1 ∧ (y ^ 2 + E.a₁ * x * y + E.a₃ * y - (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) = 0 ∧
      (E.a₁ * y - (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄) ≠ 0 ∨ 2 * y + E.a₁ * x + E.a₃ ≠ 0)))

theorem validCode_iff (e x y : L) : ValidCode E e x y ↔ ∃ P, IsEnc E P e x y := by
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact ⟨0, h⟩
    · rw [← equation_iff', ← nonsingular_iff'] at h
      exact ⟨.some x y h, by simp⟩
  · rintro ⟨P, hP⟩
    cases P with
    | zero => exact Or.inl hP
    | some x' y' h =>
      obtain ⟨rfl, rfl, rfl⟩ := hP
      refine Or.inr ⟨rfl, ?_⟩
      rw [← equation_iff', ← nonsingular_iff']
      exact h

def AddCode (e₁ x₁ y₁ e₂ x₂ y₂ e₃ x₃ y₃ : L) : Prop :=
  (e₁ = 0 ∧ e₃ = e₂ ∧ x₃ = x₂ ∧ y₃ = y₂) ∨
  (e₁ = 1 ∧ e₂ = 0 ∧ e₃ = 1 ∧ x₃ = x₁ ∧ y₃ = y₁) ∨
  (e₁ = 1 ∧ e₂ = 1 ∧ x₁ = x₂ ∧ y₁ = E.negY x₂ y₂ ∧ e₃ = 0 ∧ x₃ = 0 ∧ y₃ = 0) ∨
  (e₁ = 1 ∧ e₂ = 1 ∧ x₁ ≠ x₂ ∧ ∃ ℓ, ℓ * (x₁ - x₂) = y₁ - y₂ ∧
    e₃ = 1 ∧ x₃ = E.addX x₁ x₂ ℓ ∧ y₃ = E.addY x₁ x₂ y₁ ℓ) ∨
  (e₁ = 1 ∧ e₂ = 1 ∧ x₁ = x₂ ∧ y₁ ≠ E.negY x₂ y₂ ∧ ∃ ℓ, ℓ * (y₁ - E.negY x₁ y₁) =
      3 * x₁ ^ 2 + 2 * E.a₂ * x₁ + E.a₄ - E.a₁ * y₁ ∧
    e₃ = 1 ∧ x₃ = E.addX x₁ x₂ ℓ ∧ y₃ = E.addY x₁ x₂ y₁ ℓ)

theorem addCode_iff {P₁ P₂ : E.Point} {e₁ x₁ y₁ e₂ x₂ y₂ : L}
    (h₁ : IsEnc E P₁ e₁ x₁ y₁) (h₂ : IsEnc E P₂ e₂ x₂ y₂) (e₃ x₃ y₃ : L) :
    AddCode E e₁ x₁ y₁ e₂ x₂ y₂ e₃ x₃ y₃ ↔ IsEnc E (P₁ + P₂) e₃ x₃ y₃ := by
  cases P₁ with
  | zero =>
    obtain ⟨rfl, rfl, rfl⟩ := h₁
    rw [show (Point.zero : E.Point) = 0 from rfl, zero_add]
    cases P₂ with
    | zero =>
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      simp [AddCode]
    | some x y h =>
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      simp [AddCode]
  | some a b ha =>
    obtain ⟨rfl, h1, h2⟩ := h₁
    subst x₁ y₁
    cases P₂ with
    | zero =>
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      rw [show (Point.zero : E.Point) = 0 from rfl, add_zero]
      simp [AddCode]
    | some c d hc =>
      obtain ⟨rfl, h1, h2⟩ := h₂
      subst x₂ y₂
      by_cases hxy : a = c ∧ b = E.negY c d
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [AddCode, isEnc_zero, hxy.1, hxy.2, ne_eq, not_true_eq_false, false_and,
          and_false, false_or, or_false, true_and, one_ne_zero, zero_ne_one]
      · rw [Point.add_some hxy, isEnc_some]
        by_cases hx : a = c
        · subst hx
          have hy : b ≠ E.negY a d := fun h => hxy ⟨rfl, h⟩
          have hbd : b = d := Y_eq_of_Y_ne ha.1 hc.1 rfl hy
          have hden : b - E.negY a b ≠ 0 := by
            rw [sub_ne_zero]; rwa [hbd] at hy ⊢
          simp only [AddCode, hy, ne_eq, not_true_eq_false, not_false_eq_true, false_and,
            and_false, false_or, true_and, one_ne_zero, zero_ne_one]
          rw [slope_of_Y_ne rfl hy]
          constructor
          · rintro ⟨ℓ, hℓ, h3⟩
            have : ℓ = (3 * a ^ 2 + 2 * E.a₂ * a + E.a₄ - E.a₁ * b) / (b - E.negY a b) := by
              rw [eq_div_iff hden]; exact hℓ
            subst this
            exact h3
          · intro h3
            exact ⟨_, div_mul_cancel₀ _ hden, h3⟩
        · have hsub : a - c ≠ 0 := sub_ne_zero.2 hx
          simp only [AddCode, hx, ne_eq, not_false_eq_true, false_and, and_false, false_or,
            true_and, one_ne_zero, zero_ne_one, or_false]
          rw [slope_of_X_ne hx]
          constructor
          · rintro ⟨ℓ, hℓ, h3⟩
            have : ℓ = (b - d) / (a - c) := by
              rw [eq_div_iff hsub]; exact hℓ
            subst this
            exact h3
          · intro h3
            exact ⟨_, div_mul_cancel₀ _ hsub, h3⟩

def MulCode (n : ℕ) (c₁ c₂ c₃ d₁ d₂ d₃ : L) : Prop :=
  ∃ P : E.Point, IsEnc E P c₁ c₂ c₃ ∧ IsEnc E (n • P) d₁ d₂ d₃

theorem mulCode_zero (c₁ c₂ c₃ d₁ d₂ d₃ : L) :
    MulCode E 0 c₁ c₂ c₃ d₁ d₂ d₃ ↔ ValidCode E c₁ c₂ c₃ ∧ (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0) := by
  simp only [MulCode, zero_nsmul, isEnc_zero, validCode_iff]
  constructor
  · rintro ⟨P, h1, h2⟩
    exact ⟨⟨P, h1⟩, h2⟩
  · rintro ⟨⟨P, h1⟩, h2⟩
    exact ⟨P, h1, h2⟩

theorem mulCode_succ (n : ℕ) (c₁ c₂ c₃ d₁ d₂ d₃ : L) :
    MulCode E (n + 1) c₁ c₂ c₃ d₁ d₂ d₃ ↔ ∃ e₁ e₂ e₃,
      MulCode E n c₁ c₂ c₃ e₁ e₂ e₃ ∧ AddCode E e₁ e₂ e₃ c₁ c₂ c₃ d₁ d₂ d₃ := by
  constructor
  · rintro ⟨P, hc, hd⟩
    obtain ⟨e₁, e₂, e₃, he⟩ := exists_isEnc E (n • P)
    refine ⟨e₁, e₂, e₃, ⟨P, hc, he⟩, (addCode_iff E he hc _ _ _).2 ?_⟩
    rwa [← succ_nsmul]
  · rintro ⟨e₁, e₂, e₃, ⟨P, hc, he⟩, hadd⟩
    refine ⟨P, hc, ?_⟩
    rw [succ_nsmul]
    exact (addCode_iff E he hc _ _ _).1 hadd

theorem isDioph_validCode {f₁ f₂ f₃ : (ι → L) → L} (h₁ : IsPolyFn f₁) (h₂ : IsPolyFn f₂)
    (h₃ : IsPolyFn f₃) : IsDioph (fun v => ValidCode E (f₁ v) (f₂ v) (f₃ v)) := by
  unfold ValidCode
  (repeat' (first | apply isDioph_and | apply isDioph_or | apply isDioph_exists1 | apply isDioph_ne | apply isDioph_eq | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_addY | apply isPolyFn_addX | apply isPolyFn_negY | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))

theorem isDioph_addCode {f : Fin 9 → (ι → L) → L} (hf : ∀ i, IsPolyFn (f i)) :
    IsDioph (fun v => AddCode E (f 0 v) (f 1 v) (f 2 v) (f 3 v) (f 4 v) (f 5 v)
      (f 6 v) (f 7 v) (f 8 v)) := by
  have := hf 0; have := hf 1; have := hf 2; have := hf 3; have := hf 4; have := hf 5
  have := hf 6; have := hf 7; have := hf 8
  unfold AddCode
  (repeat' (first | apply isDioph_and | apply isDioph_or | apply isDioph_exists1 | apply isDioph_ne | apply isDioph_eq | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_addY | apply isPolyFn_addX | apply isPolyFn_negY | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))

end EllipticCodes

end ManinKP
namespace ManinKP

open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

def ellipticT {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} : W.Point → F
  | .zero => 0
  | .some x y _ => x / y

def poonenSet {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (L : Type*) [Field L]
    [Algebra K L] [DecidableEq L] (N : ℕ) : Set L :=
  { s | ∃ R₁ R₂ : (W⁄L).Point, ellipticT (N • R₁) ≠ 0 ∧ ellipticT (N • R₂) ≠ 0 ∧
      s = ellipticT (N • R₁) / ellipticT (N • R₂) }

theorem ellipticT_baseChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (P : (W⁄K).Point) :
    ellipticT (Point.baseChange (W' := W) K L P) = algebraMap K L (ellipticT P) := by
  cases P with
  | zero => exact (map_zero (algebraMap K L)).symm
  | some x y h => exact (map_div₀ (algebraMap K L) x y).symm

theorem poonenSet_subset_range {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (N : ℕ)
    (hN : ∀ R : (W⁄L).Point, ∃ P : (W⁄K).Point, N • R = Point.baseChange (W' := W) K L P) :
    poonenSet W L N ⊆ Set.range (algebraMap K L) := by
  rintro s ⟨R₁, R₂, -, -, rfl⟩
  obtain ⟨P₁, hP₁⟩ := hN R₁
  obtain ⟨P₂, hP₂⟩ := hN R₂
  exact ⟨ellipticT P₁ / ellipticT P₂, by
    rw [map_div₀, hP₁, hP₂, ellipticT_baseChange, ellipticT_baseChange]⟩

end ManinKP
namespace ManinKP

open MvPolynomial WeierstrassCurve.Affine
open scoped NumberField WeierstrassCurve.Affine

section MulCodes

variable {L : Type} [Field L] [DecidableEq L] (E : WeierstrassCurve.Affine L)

theorem isEnc_one {P : E.Point} {x y : L} (h : IsEnc E P 1 x y) :
    ∃ hP : E.Nonsingular x y, P = .some x y hP := by
  cases P with
  | zero => exact absurd h.1.symm zero_ne_one
  | some x' y' h' =>
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨h', rfl⟩

theorem isDioph_addCode' {ι : Type} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : (ι → L) → L}
    (h₁ : IsPolyFn f₁) (h₂ : IsPolyFn f₂) (h₃ : IsPolyFn f₃) (h₄ : IsPolyFn f₄)
    (h₅ : IsPolyFn f₅) (h₆ : IsPolyFn f₆) (h₇ : IsPolyFn f₇) (h₈ : IsPolyFn f₈)
    (h₉ : IsPolyFn f₉) :
    IsDioph (fun v => AddCode E (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v) (f₆ v)
      (f₇ v) (f₈ v) (f₉ v)) := by
  unfold AddCode
  (repeat' (first | apply isDioph_and | apply isDioph_or | apply isDioph_exists1 | apply isDioph_ne | apply isDioph_eq | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_addY | apply isPolyFn_addX | apply isPolyFn_negY | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))

theorem isDioph_mulCode (n : ℕ) : ∀ {ι : Type} {c₁ c₂ c₃ d₁ d₂ d₃ : (ι → L) → L},
    IsPolyFn c₁ → IsPolyFn c₂ → IsPolyFn c₃ → IsPolyFn d₁ → IsPolyFn d₂ → IsPolyFn d₃ →
    IsDioph (fun v => MulCode E n (c₁ v) (c₂ v) (c₃ v) (d₁ v) (d₂ v) (d₃ v)) := by
  induction n with
  | zero =>
    intro ι c₁ c₂ c₃ d₁ d₂ d₃ h₁ h₂ h₃ h₄ h₅ h₆
    refine isDioph_congr (fun v => (mulCode_zero E _ _ _ _ _ _).symm) ?_
    exact isDioph_and (isDioph_validCode E h₁ h₂ h₃) (by (repeat' (first | apply isDioph_and | apply isDioph_or | apply isDioph_exists1 | apply isDioph_ne | apply isDioph_eq | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_addY | apply isPolyFn_addX | apply isPolyFn_negY | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift))))
  | succ n ih =>
    intro ι c₁ c₂ c₃ d₁ d₂ d₃ h₁ h₂ h₃ h₄ h₅ h₆
    refine isDioph_congr (fun v => (mulCode_succ E n _ _ _ _ _ _).symm) ?_
    apply isDioph_exists1
    apply isDioph_exists1
    apply isDioph_exists1
    have l : ∀ {f : (ι → L) → L}, IsPolyFn f →
        IsPolyFn (fun v : ((ι ⊕ Unit) ⊕ Unit) ⊕ Unit → L =>
          f (fun i => v (Sum.inl (Sum.inl (Sum.inl i))))) :=
      fun hf => isPolyFn_lift (isPolyFn_lift (isPolyFn_lift hf))
    apply isDioph_and
    · exact ih (l h₁) (l h₂) (l h₃) (by (repeat' (first | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))) (by (repeat' (first | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))) (by (repeat' (first | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift))))
    · exact isDioph_addCode' E (by (repeat' (first | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))) (by (repeat' (first | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))) (by (repeat' (first | assumption | exact isPolyFn_const _ | exact isPolyFn_proj _ | apply isPolyFn_add | apply isPolyFn_sub | apply isPolyFn_mul | apply isPolyFn_neg | apply isPolyFn_pow | apply isPolyFn_lift | (beta_reduce; apply isPolyFn_lift)))) (l h₁) (l h₂) (l h₃)
        (l h₄) (l h₅) (l h₆)

end MulCodes

section PoonenFraction

theorem mem_poonenSet_iff {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (N : ℕ) (s : L) :
    s ∈ poonenSet W L N ↔ ∃ x₁ y₁ x₂ y₂ : L, x₁ ≠ 0 ∧ y₁ ≠ 0 ∧ x₂ ≠ 0 ∧ y₂ ≠ 0 ∧
      s * (x₂ * y₁) = x₁ * y₂ ∧
      (∃ c₁ c₂ c₃, MulCode (W⁄L) N c₁ c₂ c₃ 1 x₁ y₁) ∧
      (∃ c₁ c₂ c₃, MulCode (W⁄L) N c₁ c₂ c₃ 1 x₂ y₂) := by
  constructor
  · rintro ⟨R₁, R₂, h₁, h₂, rfl⟩
    obtain ⟨c₁, c₂, c₃, hc⟩ := exists_isEnc (W⁄L) R₁
    obtain ⟨c₄, c₅, c₆, hc'⟩ := exists_isEnc (W⁄L) R₂
    generalize hQ₁ : N • R₁ = Q₁ at h₁ ⊢
    generalize hQ₂ : N • R₂ = Q₂ at h₂ ⊢
    cases Q₁ with
    | zero => exact absurd rfl h₁
    | some x₁ y₁ hp₁ =>
      cases Q₂ with
      | zero => exact absurd rfl h₂
      | some x₂ y₂ hp₂ =>
        change x₁ / y₁ ≠ 0 at h₁
        change x₂ / y₂ ≠ 0 at h₂
        obtain ⟨hx₁, hy₁⟩ := div_ne_zero_iff.mp h₁
        obtain ⟨hx₂, hy₂⟩ := div_ne_zero_iff.mp h₂
        refine ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, ?_, ⟨c₁, c₂, c₃, R₁, hc, ?_⟩,
          ⟨c₄, c₅, c₆, R₂, hc', ?_⟩⟩
        · change x₁ / y₁ / (x₂ / y₂) * (x₂ * y₁) = x₁ * y₂
          field_simp
        · rw [hQ₁]; simp
        · rw [hQ₂]; simp
  · rintro ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hs, ⟨c₁, c₂, c₃, R₁, -, hR₁⟩,
      ⟨c₄, c₅, c₆, R₂, -, hR₂⟩⟩
    obtain ⟨hp₁, e₁⟩ := isEnc_one (W⁄L) hR₁
    obtain ⟨hp₂, e₂⟩ := isEnc_one (W⁄L) hR₂
    refine ⟨R₁, R₂, ?_, ?_, ?_⟩
    · rw [e₁]; exact div_ne_zero hx₁ hy₁
    · rw [e₂]; exact div_ne_zero hx₂ hy₂
    · rw [e₁, e₂]
      change s = x₁ / y₁ / (x₂ / y₂)
      field_simp
      linear_combination hs

theorem isDioph_poonenSet {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (N : ℕ) :
    IsDioph (fun v : Unit → L => v () ∈ poonenSet W L N) := by
  refine isDioph_congr (fun v => (mem_poonenSet_iff W N (v ())).symm) ?_
  repeat' (first
    | apply isDioph_and
    | apply isDioph_exists1
    | apply isDioph_ne
    | apply isDioph_eq
    | apply isDioph_mulCode
    | exact isPolyFn_const _
    | exact isPolyFn_proj _
    | apply isPolyFn_mul)

end PoonenFraction

end ManinKP
namespace ManinKP

open MvPolynomial
open scoped NumberField BigOperators

section FractionPolynomial

variable {R L σ : Type*} [CommRing R] [IsDomain R] [Field L]
  [Algebra R L] [IsFractionRing R L]

theorem polynomial_fractionPresentation (p : MvPolynomial σ L) :
    ∃ N D : MvPolynomial (σ ⊕ σ) R,
      ∀ (b d : σ → R), (∀ j, d j ≠ 0) →
        algebraMap R L (eval (Sum.elim b d) D) ≠ 0 ∧
          eval (fun j => algebraMap R L (b j) / algebraMap R L (d j)) p =
            algebraMap R L (eval (Sum.elim b d) N) /
              algebraMap R L (eval (Sum.elim b d) D) := by
  classical
  have hn (a : R) (h : a ≠ 0) : algebraMap R L a ≠ 0 :=
    fun hz => h ((IsFractionRing.injective R L) (by simpa using hz))
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨x, y, hy, hc⟩ := IsFractionRing.div_surjective R c
    refine ⟨C x, C y, fun _ _ _ => ⟨?_, ?_⟩⟩
    · simpa only [eval_C] using
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := L) hy)
    · simpa only [eval_C] using hc.symm
  | add p q ihp ihq =>
    obtain ⟨N, D, hND⟩ := ihp
    obtain ⟨M, E, hME⟩ := ihq
    refine ⟨N * E + D * M, D * E, fun b d hd => ?_⟩
    obtain ⟨hD, hp⟩ := hND b d hd
    obtain ⟨hE, hq⟩ := hME b d hd
    simp only [map_add, map_mul]
    exact ⟨mul_ne_zero hD hE, (congrArg₂ (· + ·) hp hq).trans (div_add_div _ _ hD hE)⟩
  | mul_X p j ih =>
    obtain ⟨N, D, hND⟩ := ih
    refine ⟨N * X (.inl j), D * X (.inr j), fun b d hd => ?_⟩
    obtain ⟨hD, hp⟩ := hND b d hd
    simp only [map_mul, eval_X, Sum.elim_inl, Sum.elim_inr]
    exact ⟨mul_ne_zero hD (hn _ (hd j)), by rw [hp, div_mul_div_comm]⟩

end FractionPolynomial

theorem fractionSystem_of_fieldPolynomialSystem
    {L : Type} [Field L] [NumberField L] {S : Set L}
    {m n : Type} [Finite m] [Finite n] (P : m → MvPolynomial (Unit ⊕ n) L)
    (hP : ∀ s : L, s ∈ S ↔
      ∃ u : n → L, ∀ i, eval (Sum.elim (fun _ => s) u) (P i) = 0) :
    FractionSystem S := by
  classical
  let : Fintype n := Fintype.ofFinite n
  choose N D h using fun i => polynomial_fractionPresentation (R := 𝓞 L) (P i)
  let W := (n ⊕ n) ⊕ Bool
  let V := Fin 2 ⊕ W
  let key : (Unit ⊕ n) ⊕ (Unit ⊕ n) → V
    | .inl (.inl _) => .inl 0
    | .inr (.inl _) => .inl 1
    | .inl (.inr j) => .inr (.inl (.inl j))
    | .inr (.inr j) => .inr (.inl (.inr j))
  let Z : MvPolynomial V (𝓞 L) :=
    X (.inl 1) * ∏ j : n, X (.inr (.inl (.inr j)))
  let x : MvPolynomial V (𝓞 L) := X (.inr (.inr false))
  let y : MvPolynomial V (𝓞 L) := X (.inr (.inr true))
  let Q : m ⊕ Unit → MvPolynomial V (𝓞 L) :=
    Sum.elim (fun i => rename key (N i)) (fun _ => (2*x-1)*(3*x-1) - y*Z)
  refine ⟨m ⊕ Unit, W, inferInstance, inferInstance, Q, ?_⟩
  intro b d
  let ν (u : W → 𝓞 L) : V → 𝓞 L := Sum.elim ![b,d] u
  let numerator (u : W → 𝓞 L) : Unit ⊕ n → 𝓞 L :=
    Sum.elim (fun _ => b) (fun j => u (.inl (.inl j)))
  let denominator (u : W → 𝓞 L) : Unit ⊕ n → 𝓞 L :=
    Sum.elim (fun _ => d) (fun j => u (.inl (.inr j)))
  have hv (u : W → 𝓞 L) :
      ν u ∘ key = Sum.elim (numerator u) (denominator u) := by
    ext k
    rcases k with (k | k) | (k | k) <;> rfl
  have hDen (u : W → 𝓞 L) :
      (∀ j, denominator u j ≠ 0) ↔ eval (ν u) Z ≠ 0 := by
    simp only [Z, map_mul, map_prod, eval_X]
    simp only [ν, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
    constructor
    · intro hd
      exact ⟨hd (.inl ()), fun j => hd (.inr j)⟩
    · rintro ⟨hd, hu⟩ (j | j)
      · exact hd
      · exact hu j
  have hEq (u : W → 𝓞 L) (du : ∀ j, denominator u j ≠ 0) (i : m) :
      eval (ν u) (Q (.inl i)) = 0 ↔
        eval (fun j => algebraMap (𝓞 L) L (numerator u j) /
          algebraMap (𝓞 L) L (denominator u j)) (P i) = 0 := by
    change eval (ν u) (rename key (N i)) = 0 ↔ _
    rw [eval_rename, hv, (h i (numerator u) (denominator u) du).2,
      div_eq_zero_iff]
    have hne := (h i (numerator u) (denominator u) du).1
    simp [hne]
  constructor
  · rintro ⟨hd, hmem⟩
    obtain ⟨s, hs⟩ := (hP _).mp hmem
    choose c e he hce using fun j => IsFractionRing.div_surjective (𝓞 L) (s j)
    have hn j : e j ≠ 0 := nonZeroDivisors.ne_zero (he j)
    obtain ⟨a, a', ha⟩ := (numberRing_ne_zero_iff_guard L (d * ∏ j, e j)).mp
      (mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)))
    let u : W → 𝓞 L := Sum.elim (Sum.elim c e) (fun j => if j then a' else a)
    have du : ∀ j, denominator u j ≠ 0 := by
      rintro (j | j)
      · exact hd
      · exact hn j
    refine ⟨u, ?_⟩
    rintro (i | i)
    · apply (hEq u du i).mpr
      have ha : (fun j => algebraMap (𝓞 L) L (numerator u j) /
            algebraMap (𝓞 L) L (denominator u j)) =
          Sum.elim (fun _ => (b : L) / (d : L)) s := by
        funext j
        rcases j with (j | j)
        · rfl
        · exact hce j
      rw [ha]
      exact hs i
    · simpa [Q, x, y, Z, ν, u, sub_eq_zero] using ha
  · rintro ⟨u, hu⟩
    have hQ : (2 * u (.inr false) - 1) * (3 * u (.inr false) - 1) =
        u (.inr true) * eval (ν u) Z := by
      simpa [Q, x, y, ν, sub_eq_zero] using hu (.inr ())
    have du := (hDen u).mpr
      ((numberRing_ne_zero_iff_guard L _).mpr ⟨_, _, hQ⟩)
    refine ⟨du (.inl ()), (hP _).mpr ⟨fun j =>
      algebraMap (𝓞 L) L (numerator u (.inr j)) /
        algebraMap (𝓞 L) L (denominator u (.inr j)), fun i => ?_⟩⟩
    have ha : Sum.elim (fun _ => (b : L) / (d : L))
          (fun j => algebraMap (𝓞 L) L (numerator u (.inr j)) /
            algebraMap (𝓞 L) L (denominator u (.inr j))) =
        (fun j => algebraMap (𝓞 L) L (numerator u j) /
          algebraMap (𝓞 L) L (denominator u j)) := by
      funext j
      rcases j with (j | j) <;> rfl
    rw [ha]
    exact (hEq u du i).mp (hu (.inl i))

theorem fractionSystem_of_isDioph {L : Type} [Field L] [NumberField L] {S : Set L}
    (h : IsDioph (fun v : Unit → L => v () ∈ S)) : FractionSystem S := by
  obtain ⟨m, n, _, _, P, hP⟩ := h
  exact fractionSystem_of_fieldPolynomialSystem P (fun s => hP (fun _ => s))

theorem fractionSystem_poonenSet {K L : Type} [Field K] [Field L] [NumberField L]
    [Algebra K L] [DecidableEq L] (W : WeierstrassCurve.Affine K) (N : ℕ) :
    FractionSystem (poonenSet W L N) :=
  fractionSystem_of_isDioph (isDioph_poonenSet W N)

end ManinKP
end

-- GlueAssembly

section
namespace ManinKP

open scoped NumberField

def PoonenSetProperties : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [DecidableEq K] [DecidableEq L],
    Module.finrank K L = 2 → RankStableData K L →
    ∃ S : Set L, FractionSystem S ∧ S ⊆ Set.range (algebraMap K L) ∧
      CoprimeFractionApproximation S

theorem quadraticCoprimeFractionSystems_of_rankStability_of_poonen
    (hMW : MordellWeilNumberField) (hKP : KoymansPaganoRankStability)
    (hP : PoonenSetProperties) : QuadraticCoprimeFractionSystems := by
  intro L _ _ _ K hK
  classical
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨D⟩ := exists_rankStableData hMW hKP K L hK
  exact hP K L hK D


end ManinKP
end

-- GlueFinal

section
namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

theorem tCoord_eq_ellipticT {F : Type*} [Field F] {V : WeierstrassCurve.Affine F}
    (P : V.Point) : Approx.tCoord P = ellipticT P := by
  cases P <;> rfl

theorem approxPoonenSet_eq_poonenSet {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type*) [Field L] [Algebra K L] [DecidableEq L] (N : ℕ) :
    approxPoonenSet W L N = poonenSet W L N := by
  ext s
  simp only [approxPoonenSet, poonenSet, Set.mem_setOf_eq, tCoord_eq_ellipticT]

theorem poonenSetProperties : PoonenSetProperties := by
  intro K L _ _ _ _ _ _ _ _ _ _ D
  have := D.elliptic
  refine ⟨poonenSet D.W.toAffine L D.N, fractionSystem_poonenSet _ _,
    poonenSet_subset_range _ _ D.nsmul_mem, ?_⟩
  rw [← approxPoonenSet_eq_poonenSet]
  exact coprimeFractionApproximation_of_nonTorsion D.W.toAffine ⟨D.a₁, D.a₂, D.a₃⟩
    (short_disc_ne_zero D.W D.a₁ D.a₂ D.a₃) D.a₄_int D.a₆_int D.N D.N_pos D.P D.P_nontorsion

theorem quadraticCoprimeFractionSystems_of_rankStability (hKP : KoymansPaganoRankStability) :
    QuadraticCoprimeFractionSystems :=
  quadraticCoprimeFractionSystems_of_rankStability_of_poonen mordellWeilNumberField hKP
    poonenSetProperties


end ManinKP
end

end

section
section
open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold
open scoped NumberField
open Nat.Partrec (Code)
open MvPolynomial
universe u

namespace IntegralEncoding

variable {K : Type u} [Field K] [NumberField K] {d m : ℕ}
  (b : Module.Basis (Fin d) ℤ (𝓞 K))

private abbrev TermData (d : ℕ) := List ℕ × (Fin d → ℤ)

private def Encodes (f : ℕ → (Fin m → 𝓞 K) → 𝓞 K) : Prop :=
  ∃ l : ℕ → List (TermData d), Primrec l ∧
    (∀ n, ∀ t ∈ l n, t.1.length = m) ∧
    ∀ n x, ((l n).map fun t =>
      b.equivFun.symm t.2 * ∏ i : Fin m, x i ^ t.1.getD i.val 0).sum = f n x

omit [NumberField K] in
private theorem encodeSum {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → (Fin m → 𝓞 K) → 𝓞 K) (h : ∀ i, Encodes b (f i)) :
    Encodes b (fun n x => ∑ i ∈ s, f i n x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => [], Primrec.const _, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨l, hl, vl, el⟩ := h a
    obtain ⟨r, hr, vr, er⟩ := ih
    refine ⟨fun n => l n ++ r n, Primrec.list_append.comp hl hr, ?_, ?_⟩
    · intro n t ht
      exact (List.mem_append.mp ht).elim (vl n t) (vr n t)
    · intro n x
      simp only [List.map_append, List.sum_append, el, er, Finset.sum_insert ha]

private theorem repeatTerm (t : TermData d) :
    Primrec (fun k : ℕ => List.replicate k t) := by
  refine (Primrec.nat_rec₁ ([] : List (TermData d))
    (f := fun _ l => t :: l) (Primrec.list_cons.comp (Primrec.const t) Primrec.snd)).of_eq ?_
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, ← ih]

-- 参数 n 以重复次数 n ^ e none 进入单项式列表，整基下的系数向量保持不变。
omit [NumberField K] in
private theorem encodeTerm (c : 𝓞 K) (e : Option (Fin m) → ℕ) :
    Encodes b (fun n x => c * ∏ i, (i.elim (n : 𝓞 K) x) ^ e i) := by
  let t : TermData d := (List.ofFn fun i : Fin m => e (some i), b.equivFun c)
  have hp : Primrec (fun n : ℕ => n ^ e none) :=
    (show Primrec₂ (fun n k : ℕ => n ^ k) from
      Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.id (Primrec.const _)
  refine ⟨fun n => List.replicate (n ^ e none) t, (repeatTerm t).comp hp, ?_, ?_⟩
  · intro n a ha
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
    simp [t]
  · intro n x
    have ht (i : Fin m) : t.1.getD i.val 0 = e (some i) := by
      rw [List.getD_eq_getElem _ _ (by simp [t])]
      simp [t]
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_pow, Fintype.prod_option]
    simp only [ht, show t.2 = b.equivFun c from rfl, LinearEquiv.symm_apply_apply,
      Option.elim_none, Option.elim_some]
    ac_rfl

theorem reduce_eval (p : MvPolynomial (Option (Fin m)) (𝓞 K)) :
    (fun n : ℕ => ∃ x : Fin m → 𝓞 K, eval (fun i => i.elim (n : 𝓞 K) x) p = 0)
      ≤₀ HasIntegralSolution b := by
  have he : Encodes b (fun n (x : Fin m → 𝓞 K) => eval (fun i => i.elim (n : 𝓞 K) x) p) := by
    simp_rw [eval_eq']
    exact encodeSum b p.support _ fun e => encodeTerm b (p.coeff e) e
  obtain ⟨l, hl, hlen, hval⟩ := he
  refine ⟨fun n => (m, l n), ((Primrec.const m).pair hl).to_comp, ?_⟩
  intro n
  change (∃ x : Fin m → 𝓞 K, eval (fun i => i.elim (n : 𝓞 K) x) p = 0) ↔
    (∀ t ∈ l n, t.1.length = m) ∧ ∃ x : Fin m → 𝓞 K,
    ((l n).map fun t => b.equivFun.symm t.2 * ∏ i, x i ^ t.1.getD i.val 0).sum = 0
  rw [and_iff_right (hlen n)]
  simp only [hval]

theorem undecidable_of_representation (p : MvPolynomial (Option (Fin m)) (𝓞 K))
    (h : ∀ c : Code, (c.eval 0).Dom ↔ ∃ x : Fin m → 𝓞 K,
      eval (fun i => i.elim (Encodable.encode c : 𝓞 K) x) p = 0) :
    ¬ ComputablePred (HasIntegralSolution b) := by
  intro hc
  apply ComputablePred.halting_problem 0
  exact ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.trans ⟨Encodable.encode, Computable.encode, h⟩ (reduce_eval b p)) hc

open NumberField

-- 不可约元 a 在分式域中仍非平方，否则其平方根整，从而属于整数环。
private theorem quadraticForm (K : Type u) [Field K] [NumberField K] :
    ∃ a : 𝓞 K, ∀ x y : 𝓞 K, x ^ 2 - a * y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  obtain ⟨w, hw, hnu⟩ := Ring.exists_not_isUnit_of_not_isField (RingOfIntegers.not_isField K)
  obtain ⟨a, ha, -⟩ := WfDvdMonoid.exists_irreducible_factor hnu hw
  refine ⟨a, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · by_cases hy : y = 0
    · subst y
      simpa using h
    exfalso
    let j := algebraMap (𝓞 K) K
    have he : (j x / j y) ^ 2 = j a := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.mpr hy)),
        ← map_pow, ← map_pow, ← map_mul, sub_eq_zero.mp h]
    have hi : IsIntegral ℤ (j x / j y) :=
      IsIntegral.of_pow (n := 2) (by decide) (he.symm ▸ a.isIntegral_coe)
    let z : 𝓞 K := ⟨_, hi⟩
    apply ha.not_isSquare
    refine (isSquare_iff_exists_sq _).2 ⟨z, RingOfIntegers.coe_injective ?_⟩
    rw [map_pow]
    exact he.symm
  · rintro ⟨rfl, rfl⟩
    simp

private theorem combine {σ ι : Type} [Fintype ι]
    (p : MvPolynomial σ (𝓞 K)) (q : ι → MvPolynomial σ (𝓞 K)) :
    ∃ r : MvPolynomial σ (𝓞 K), ∀ x,
      eval x r = 0 ↔ eval x p = 0 ∧ ∀ i, eval x (q i) = 0 := by
  classical
  obtain ⟨a, ha⟩ := quadraticForm K
  suffices ∀ s : Finset ι, ∃ r : MvPolynomial σ (𝓞 K), ∀ x,
      eval x r = 0 ↔ eval x p = 0 ∧ ∀ i ∈ s, eval x (q i) = 0 by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p, by simp⟩
  | insert i s _ ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r ^ 2 - C a * q i ^ 2, fun x => ?_⟩
    rw [map_sub, map_mul, map_pow, map_pow, eval_C, ha, hr, Finset.forall_mem_insert]
    exact and_assoc.trans (and_congr Iff.rfl and_comm)

private theorem finiteIndex {σ : Type} [Fintype σ]
    (p : MvPolynomial (Option σ) (𝓞 K))
    (h : ∀ c : Code, (c.eval 0).Dom ↔ ∃ x : σ → 𝓞 K,
      eval (fun i => i.elim (Encodable.encode c : 𝓞 K) x) p = 0) :
    ¬ ComputablePred (HasIntegralSolution b) := by
  let e := Fintype.equivFin σ
  apply undecidable_of_representation b (rename (Option.map e) p)
  intro c
  rw [h c]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ e.symm, ?_⟩
    rw [eval_rename]
    convert hx using 3
    funext i
    cases i <;> simp [Function.comp]
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ e, ?_⟩
    rw [eval_rename] at hx
    convert hx using 3
    funext i
    cases i <;> rfl

/-- 整数版 DPRM 定理应用于输入为 0 的停机集合。 -/
def IntegerHalting : Prop :=
  ∃ (m : ℕ) (p : MvPolynomial (Option (Fin m)) ℤ), ∀ c : Code,
    (c.eval 0).Dom ↔ ∃ x : Fin m → ℤ, eval (fun i => i.elim (Encodable.encode c : ℤ) x) p = 0

/-- 用整数环上的一个丢番图方程定义有理整数。 -/
def DefinesIntegers (K : Type u) [Field K] : Prop :=
  ∃ (l : ℕ) (q : MvPolynomial (Option (Fin l)) (𝓞 K)), ∀ z : 𝓞 K,
    (∃ k : ℤ, (k : 𝓞 K) = z) ↔ ∃ y : Fin l → 𝓞 K, eval (fun i => i.elim z y) q = 0

private theorem cast_zero (p : MvPolynomial (Option (Fin m)) ℤ)
    (n : ℕ) (x : Fin m → ℤ) :
    eval (fun i : Option (Fin m) => i.elim (n : 𝓞 K) (fun i => (x i : 𝓞 K)))
      (MvPolynomial.map (Int.castRingHom (𝓞 K)) p) = 0 ↔
    eval (fun i => i.elim (n : ℤ) x) p = 0 := by
  let j := Int.castRingHom (𝓞 K)
  have h : (fun i : Option (Fin m) => i.elim (n : 𝓞 K) (fun i => (x i : 𝓞 K))) =
      j ∘ (fun i : Option (Fin m) => i.elim (n : ℤ) x) := by
    funext i
    cases i <;> simp [j]
  rw [h, eval_map, ← eval₂_comp j, map_eq_zero_iff j (RingHom.injective_int _)]

theorem transfer (hp : IntegerHalting) (hq : DefinesIntegers K) :
    ¬ ComputablePred (HasIntegralSolution b) := by
  classical
  obtain ⟨m, p, h⟩ := hp
  obtain ⟨l, q, g⟩ := hq
  let σ := Fin m ⊕ (Fin m × Fin l)
  let left : Option (Fin m) → Option σ := Option.map Sum.inl
  let right (i : Fin m) : Option (Fin l) → Option σ :=
    fun j => some (j.elim (Sum.inl i) fun k => Sum.inr (i, k))
  let P := MvPolynomial.map (Int.castRingHom (𝓞 K)) p
  obtain ⟨r, hr⟩ := combine (rename left P) (fun i => rename (right i) q)
  apply finiteIndex b r
  intro c
  let n := Encodable.encode c
  let A (x : σ → 𝓞 K) (j : Option σ) := j.elim (n : 𝓞 K) x
  have hq' (x : σ → 𝓞 K) (i : Fin m) : eval (A x) (rename (right i) q) =
      eval (fun j => j.elim (x (Sum.inl i)) (fun k => x (Sum.inr (i,k)))) q := by
    rw [eval_rename]
    congr 2
    funext j
    cases j <;> rfl
  have hp' (x : σ → 𝓞 K) (a : Fin m → ℤ)
      (hx : ∀ i, (a i : 𝓞 K) = x (Sum.inl i)) :
      eval (A x) (rename left P) = 0 ↔ eval (fun j => j.elim (n : ℤ) a) p = 0 := by
    have he : A x ∘ left =
        fun j : Option (Fin m) => j.elim (n : 𝓞 K) (fun i => (a i : 𝓞 K)) := by
      funext j
      cases j with
      | none => rfl
      | some i => exact (hx i).symm
    rw [eval_rename, he]
    exact cast_zero p n a
  rw [h c]
  constructor
  · rintro ⟨a, ha⟩
    choose y hy using fun i => (g (a i)).mp ⟨a i, rfl⟩
    let x : σ → 𝓞 K := Sum.elim (fun i => (a i : 𝓞 K)) (fun z => y z.1 z.2)
    refine ⟨x, (hr (A x)).mpr ⟨(hp' x a fun _ => rfl).mpr ha, fun i => ?_⟩⟩
    rw [hq']
    exact hy i
  · rintro ⟨x, hx⟩
    obtain ⟨hx₁, hx₂⟩ := (hr (A x)).mp hx
    have hInt (i : Fin m) : ∃ k : ℤ, (k : 𝓞 K) = x (Sum.inl i) := by
      apply (g _).mpr
      refine ⟨fun j => x (Sum.inr (i,j)), ?_⟩
      rw [← hq']
      exact hx₂ i
    choose a ha using hInt
    exact ⟨a, (hp' x a ha).mp hx₁⟩



theorem defines_of_system {L : Type} [Field L] [NumberField L]
    (h : ManinKP.SystemDiophantine.{0,0} (ManinKP.integerImage (𝓞 L))) :
    DefinesIntegers L := by
  classical
  obtain ⟨s, t, hs, ht, q, hq⟩ := h
  letI := Fintype.ofFinite s
  letI := Fintype.ofFinite t
  let e := Fintype.equivFin t
  let g : Unit ⊕ t → Option (Fin (Fintype.card t)) :=
    Sum.elim (fun _ => none) (some ∘ e)
  obtain ⟨r, hr⟩ := combine 0 (fun i => rename g (q i))
  refine ⟨_, r, fun z => ?_⟩
  change z ∈ ManinKP.integerImage (𝓞 L) ↔ _
  rw [hq]
  have hh (y : Fin (Fintype.card t) → 𝓞 L) :
      (fun i => Option.elim i z y) ∘ g = Sum.elim (fun _ => z) (y ∘ e) := by
    funext i
    cases i <;> rfl
  simp only [hr, map_zero, true_and, eval_rename, hh]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ e.symm, ?_⟩
    simpa [Function.comp_def] using hy
  · rintro ⟨y, hy⟩
    exact ⟨y ∘ e, hy⟩

end IntegralEncoding

end
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under the Apache 2.0 license as described in the repository LICENSE.
Authors of the hilbert10 development: Cameron Freer.

The Hilbert10 code below is adapted from cameronfreer/hilbert10, release
v2.4.0. The port combines its modules into a single project proof and
adapts local declarations to the pinned Lean and Mathlib versions.
-/


-- 取自 open-math-agents 同题 R1.H1，保留到一元 DPRM 的依赖，并删去稀疏多项式编码。
section
-- Hilbert10.Internal.RegisterMachine
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
/-- An instruction over `k` registers.

`inc r j` increments register `r` and jumps to `j`. `dec r jpos jzero` jumps to `jzero` leaving
the registers alone if register `r` is zero, and otherwise decrements it and jumps to `jpos`. -/
inductive Instr (k : ℕ) where
  | inc (r : Fin k) (j : ℕ)
  | dec (r : Fin k) (jpos jzero : ℕ)
  deriving DecidableEq, Repr
/-- A program is a list of instructions; the program counter indexes into it. -/
abbrev Program (k : ℕ) := List (Instr k)
/-- A configuration: a program counter and a register file. -/
structure Config (k : ℕ) where
  /-- The program counter. Out of range means halted. -/
  pc : ℕ
  /-- The contents of the registers. -/
  regs : Fin k → ℕ
/-- The configuration reached by executing `i` on the register file `regs`. -/
def Instr.exec (i : Instr k) (regs : Fin k → ℕ) : Config k :=
  match i with
  | .inc r j => ⟨j, Function.update regs r (regs r + 1)⟩
  | .dec r jpos jzero =>
      if regs r = 0 then ⟨jzero, regs⟩ else ⟨jpos, Function.update regs r (regs r - 1)⟩
/-- One step of `P`. A configuration whose program counter is out of range steps to itself. -/
def step (P : Program k) (c : Config k) : Config k :=
  match P[c.pc]? with
  | none => c
  | some i => i.exec c.regs
/-- `c` is halted for `P` when its program counter is out of range. -/
def Halted (P : Program k) (c : Config k) : Prop := P.length ≤ c.pc
instance (P : Program k) (c : Config k) : Decidable (Halted P c) := Nat.decLe _ _
theorem halted_iff_getElem?_eq_none {P : Program k} {c : Config k} :
    Halted P c ↔ P[c.pc]? = none :=
  List.getElem?_eq_none_iff.symm
@[simp] theorem step_of_halted {P : Program k} {c : Config k} (h : Halted P c) : step P c = c := by
  simp [step, halted_iff_getElem?_eq_none.mp h]
theorem step_of_getElem? {P : Program k} {c : Config k} {i : Instr k} (h : P[c.pc]? = some i) :
    step P c = i.exec c.regs := by
  simp [step, h]
/-- `run P c n` is the configuration after `n` steps of `P` from `c`. -/
def run (P : Program k) (c : Config k) (n : ℕ) : Config k := (step P)^[n] c
@[simp] theorem run_zero (P : Program k) (c : Config k) : run P c 0 = c := rfl
theorem run_succ (P : Program k) (c : Config k) (n : ℕ) :
    run P c (n + 1) = step P (run P c n) :=
  Function.iterate_succ_apply' _ _ _
theorem run_succ' (P : Program k) (c : Config k) (n : ℕ) :
    run P c (n + 1) = run P (step P c) n :=
  Function.iterate_succ_apply _ _ _
theorem run_add (P : Program k) (c : Config k) (m n : ℕ) :
    run P c (m + n) = run P (run P c m) n := by
  simp [run, Nat.add_comm m n, Function.iterate_add_apply]
/-- Halting is stable: once out of range, the program counter stays out of range. -/
theorem run_of_halted {P : Program k} {c : Config k} {n : ℕ} (h : Halted P (run P c n)) (m : ℕ) :
    run P c (n + m) = run P c n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, run_succ, ih, step_of_halted h]
theorem halted_run_of_le {P : Program k} {c : Config k} {n m : ℕ} (h : Halted P (run P c n))
    (hnm : n ≤ m) : Halted P (run P c m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [run_of_halted h]
  exact h
/-- `P` halts from `c` when some run reaches an out-of-range program counter. -/
def Halts (P : Program k) (c : Config k) : Prop := ∃ n, Halted P (run P c n)
theorem halts_iff_step {P : Program k} {c : Config k} :
    Halts P c ↔ Halted P c ∨ Halts P (step P c) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n => exact Or.inr ⟨n, by rwa [← run_succ']⟩
  · rintro (h | ⟨n, hn⟩)
    · exact ⟨0, h⟩
    · exact ⟨n + 1, by rwa [run_succ']⟩
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.RegisterMachineComp
section
namespace Hilbert10
namespace RegisterMachine
variable {k k' k'' : ℕ}
/-- Rename the register an instruction touches. Jump targets are untouched. -/
def Instr.renameRegs (σ : Fin k → Fin k') : Instr k → Instr k'
  | .inc r j => .inc (σ r) j
  | .dec r jpos jzero => .dec (σ r) jpos jzero
/-- Rename every register of a program. -/
def renameRegs (σ : Fin k → Fin k') (P : Program k) : Program k' :=
  P.map (Instr.renameRegs σ)
@[simp] theorem Instr.renameRegs_id (i : Instr k) : i.renameRegs id = i := by
  cases i <;> rfl
@[simp] theorem Instr.renameRegs_comp (σ : Fin k → Fin k') (τ : Fin k' → Fin k'') (i : Instr k) :
    (i.renameRegs σ).renameRegs τ = i.renameRegs (τ ∘ σ) := by
  cases i <;> rfl
@[simp] theorem renameRegs_id (P : Program k) : renameRegs id P = P := by
  have : Instr.renameRegs (k := k) id = id := funext fun i => i.renameRegs_id
  simp [renameRegs, this]
@[simp] theorem renameRegs_comp (σ : Fin k → Fin k') (τ : Fin k' → Fin k'') (P : Program k) :
    renameRegs τ (renameRegs σ P) = renameRegs (τ ∘ σ) P := by
  simp [renameRegs, List.map_map, Function.comp_def]
@[simp] theorem length_renameRegs (σ : Fin k → Fin k') (P : Program k) :
    (renameRegs σ P).length = P.length :=
  List.length_map _
theorem getElem?_renameRegs (σ : Fin k → Fin k') (P : Program k) (n : ℕ) :
    (renameRegs σ P)[n]? = P[n]?.map (Instr.renameRegs σ) :=
  List.getElem?_map
/-- `c'` is `c` placed in a larger register file along `σ`: same program counter, and every
renamed register holds what the original did. Registers outside the image of `σ` are
unconstrained — that is the point, since they belong to the other machine. -/
structure Renamed (σ : Fin k → Fin k') (c : Config k) (c' : Config k') : Prop where
  /-- The program counters agree. -/
  pc : c'.pc = c.pc
  /-- Each renamed register holds the original's contents. -/
  regs : ∀ i, c'.regs (σ i) = c.regs i
theorem Renamed.exec {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {c : Config k}
    {c' : Config k'} (h : Renamed σ c c') (i : Instr k) :
    Renamed σ (i.exec c.regs) ((i.renameRegs σ).exec c'.regs) := by
  have key : ∀ (r m : Fin k) (v : ℕ),
      Function.update c'.regs (σ r) v (σ m) = Function.update c.regs r v m := by
    intro r m v
    by_cases hm : m = r
    · subst hm; simp
    · rw [Function.update_of_ne (fun hc => hm (hσ hc)), Function.update_of_ne hm, h.regs]
  cases i with
  | inc r j =>
    refine ⟨rfl, fun m => ?_⟩
    change Function.update c'.regs (σ r) (c'.regs (σ r) + 1) (σ m)
      = Function.update c.regs r (c.regs r + 1) m
    rw [h.regs r]
    exact key r m _
  | dec r jpos jzero =>
    have hr : c'.regs (σ r) = c.regs r := h.regs r
    simp only [Instr.renameRegs, Instr.exec, hr]
    split
    · exact ⟨rfl, h.regs⟩
    · exact ⟨rfl, fun m => key r m _⟩
theorem Renamed.halted_iff {σ : Fin k → Fin k'} {P : Program k} {c : Config k} {c' : Config k'}
    (h : Renamed σ c c') : Halted (renameRegs σ P) c' ↔ Halted P c := by
  simp [Halted, h.pc]
theorem Renamed.step {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {P : Program k}
    {c : Config k} {c' : Config k'} (h : Renamed σ c c') :
    Renamed σ (RegisterMachine.step P c) (RegisterMachine.step (renameRegs σ P) c') := by
  cases hp : P[c.pc]? with
  | none =>
    have hc : Halted P c := halted_iff_getElem?_eq_none.mpr hp
    rw [step_of_halted hc, step_of_halted (h.halted_iff.mpr hc)]
    exact h
  | some i =>
    have hp' : (renameRegs σ P)[c'.pc]? = some (i.renameRegs σ) := by
      rw [getElem?_renameRegs, h.pc, hp]; rfl
    rw [step_of_getElem? hp, step_of_getElem? hp']
    exact h.exec hσ i
theorem Renamed.run {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {P : Program k}
    {c : Config k} {c' : Config k'} (h : Renamed σ c c') (n : ℕ) :
    Renamed σ (RegisterMachine.run P c n) (RegisterMachine.run (renameRegs σ P) c' n) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [run_succ, run_succ]; exact ih.step hσ
/-- Renaming does not touch registers outside the image of `σ`. -/
theorem Instr.regs_exec_renameRegs_of_ne {σ : Fin k → Fin k'} {r : Fin k'} (hr : ∀ i, r ≠ σ i)
    (i : Instr k) (regs : Fin k' → ℕ) : ((i.renameRegs σ).exec regs).regs r = regs r := by
  cases i with
  | inc s j => exact Function.update_of_ne (hr s) _ _
  | dec s jpos jzero =>
    by_cases h : regs (σ s) = 0 <;>
      simp [Instr.renameRegs, Instr.exec, h, Function.update_of_ne (hr s)]
theorem regs_run_renameRegs_of_ne {σ : Fin k → Fin k'} {P : Program k} {c' : Config k'}
    {r : Fin k'} (hr : ∀ i, r ≠ σ i) (n : ℕ) :
    (RegisterMachine.run (renameRegs σ P) c' n).regs r = c'.regs r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ]
    cases hp : (renameRegs σ P)[(RegisterMachine.run (renameRegs σ P) c' n).pc]? with
    | none => rw [step_of_halted (halted_iff_getElem?_eq_none.mpr hp)]; exact ih
    | some i =>
      rw [step_of_getElem? hp, getElem?_renameRegs] at *
      obtain ⟨i0, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      rw [Instr.regs_exec_renameRegs_of_ne hr]
      exact ih
/-- **Execution equivariance.** Renaming registers along an injection does not change whether a
machine halts. -/
theorem halts_renameRegs_iff {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {P : Program k}
    {c : Config k} {c' : Config k'} (h : Renamed σ c c') :
    Halts (renameRegs σ P) c' ↔ Halts P c :=
  exists_congr fun n => (h.run hσ n).halted_iff
/-- Add `d` to every jump target of an instruction. -/
def Instr.shiftJumps (d : ℕ) : Instr k → Instr k
  | .inc r j => .inc r (j + d)
  | .dec r jpos jzero => .dec r (jpos + d) (jzero + d)
/-- Add `d` to every jump target of a program. -/
def shiftJumps (d : ℕ) (P : Program k) : Program k := P.map (Instr.shiftJumps d)
@[simp] theorem length_shiftJumps (d : ℕ) (P : Program k) : (shiftJumps d P).length = P.length :=
  List.length_map _
theorem getElem?_shiftJumps (d : ℕ) (P : Program k) (n : ℕ) :
    (shiftJumps d P)[n]? = P[n]?.map (Instr.shiftJumps d) :=
  List.getElem?_map
theorem Instr.exec_shiftJumps (d : ℕ) (i : Instr k) (regs : Fin k → ℕ) :
    (i.shiftJumps d).exec regs = ⟨(i.exec regs).pc + d, (i.exec regs).regs⟩ := by
  cases i with
  | inc r j => rfl
  | dec r jpos jzero => by_cases h : regs r = 0 <;> simp [Instr.shiftJumps, Instr.exec, h]
/-- Inside a longer program, a step taken strictly within the prefix is a step of the prefix. -/
theorem step_append_of_lt {P R : Program k} {c : Config k} (h : c.pc < P.length) :
    step (P ++ R) c = step P c := by
  rw [step, step, List.getElem?_append_left h]
/-- A run that never leaves the prefix is unchanged by appending to it. -/
theorem run_append_of_lt {P R : Program k} {c : Config k} {n : ℕ}
    (h : ∀ m < n, (run P c m).pc < P.length) : run (P ++ R) c n = run P c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep := ih fun m hm => h m (Nat.lt_succ_of_lt hm)
    rw [run_succ, run_succ, hstep, step_append_of_lt (h n (Nat.lt_succ_self n))]
/-- One step of the relocated suffix, seen from inside the concatenation. -/
theorem step_append_shiftJumps (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) :
    step (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ =
      ⟨(step Q ⟨p, regs⟩).pc + P.length, (step Q ⟨p, regs⟩).regs⟩ := by
  rw [step, step, List.getElem?_append_right (Nat.le_add_left _ _)]
  simp only [Nat.add_sub_cancel, getElem?_shiftJumps]
  cases hp : Q[p]? with
  | none => simp
  | some i => simp [Instr.exec_shiftJumps]
/-- **Sequencing.** Once control reaches the relocated suffix, it runs as `Q` does, with every
program counter offset by `P.length`. -/
theorem run_append_shiftJumps (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) (n : ℕ) :
    run (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ n =
      ⟨(run Q ⟨p, regs⟩ n).pc + P.length, (run Q ⟨p, regs⟩ n).regs⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih, step_append_shiftJumps]
theorem halted_append_shiftJumps_iff (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) :
    Halted (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ ↔ Halted Q ⟨p, regs⟩ := by
  simp only [Halted, List.length_append, length_shiftJumps]
  omega
/-- The suffix halts inside the concatenation exactly when it halts on its own. -/
theorem halts_append_shiftJumps_iff (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) :
    Halts (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ ↔ Halts Q ⟨p, regs⟩ :=
  exists_congr fun n => by
    rw [run_append_shiftJumps]
    exact halted_append_shiftJumps_iff P Q _ _
/-- **Composition.** If `P` exits at exactly `P.length` after `n` steps without leaving itself
first, then the concatenation halts iff `Q` halts from the register file `P` produced.

The two hypotheses are what each constructor case in #40–#43 must supply about the program it
builds; they are deliberately not packaged as a well-formedness predicate. -/
theorem halts_append_of_exits {P Q : Program k} {c : Config k} {n : ℕ}
    (hin : ∀ m < n, (run P c m).pc < P.length) (hexit : (run P c n).pc = P.length) :
    Halts (P ++ shiftJumps P.length Q) c ↔ Halts Q ⟨0, (run P c n).regs⟩ := by
  have hn : run (P ++ shiftJumps P.length Q) c n = ⟨0 + P.length, (run P c n).regs⟩ := by
    rw [run_append_of_lt hin, Nat.zero_add, ← hexit]
  constructor
  · rintro ⟨m, hm⟩
    refine (halts_append_shiftJumps_iff P Q 0 _).mp ⟨m, ?_⟩
    rw [← hn, ← run_add]
    exact halted_run_of_le hm (Nat.le_add_left m n)
  · intro hq
    obtain ⟨m, hm⟩ := (halts_append_shiftJumps_iff P Q 0 _).mpr hq
    exact ⟨n + m, by rw [run_add, hn]; exact hm⟩
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.RegisterMachineRealises
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
/-- `P` transforms the register file by `F`: from program counter `0` it stays inside itself,
exits at exactly `P.length`, and leaves `F regs`.

The exit position matters as much as the fact of halting. A program that jumps past its own end
would still halt, but concatenating it would drop control into the middle of whatever follows. -/
def Realises (P : Program k) (F : (Fin k → ℕ) → Fin k → ℕ) : Prop :=
  ∀ regs : Fin k → ℕ, ∃ n,
    (∀ m < n, (run P ⟨0, regs⟩ m).pc < P.length) ∧
      run P ⟨0, regs⟩ n = ⟨P.length, F regs⟩
theorem Realises.congr {P : Program k} {F G : (Fin k → ℕ) → Fin k → ℕ} (h : Realises P F)
    (hFG : ∀ regs, F regs = G regs) : Realises P G := by
  intro regs
  obtain ⟨n, hin, hex⟩ := h regs
  exact ⟨n, hin, by rw [hex, hFG]⟩
theorem length_append_shiftJumps (P Q : Program k) :
    (P ++ shiftJumps P.length Q).length = P.length + Q.length := by simp
/-- Once the prefix has exited into the join, the rest of the concatenation's run is `Q`'s,
offset by `P.length`. -/
theorem run_join {P Q : Program k} {regs mid : Fin k → ℕ} {nP : ℕ}
    (hPin : ∀ m < nP, (run P ⟨0, regs⟩ m).pc < P.length)
    (hPex : run P ⟨0, regs⟩ nP = ⟨P.length, mid⟩) (j : ℕ) :
    run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ (nP + j) =
      ⟨(run Q ⟨0, mid⟩ j).pc + P.length, (run Q ⟨0, mid⟩ j).regs⟩ := by
  have hmid : run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ nP = ⟨0 + P.length, mid⟩ := by
    rw [run_append_of_lt hPin, hPex, Nat.zero_add]
  rw [run_add, hmid, run_append_shiftJumps]
/-- Two exact exits splice into one. Shared by the total and partial sequencing lemmas, which
differ only in where the two halves' data comes from. -/
theorem join_exit {P Q : Program k} {regs mid out : Fin k → ℕ} {nP nQ : ℕ}
    (hPin : ∀ m < nP, (run P ⟨0, regs⟩ m).pc < P.length)
    (hPex : run P ⟨0, regs⟩ nP = ⟨P.length, mid⟩)
    (hQin : ∀ m < nQ, (run Q ⟨0, mid⟩ m).pc < Q.length)
    (hQex : run Q ⟨0, mid⟩ nQ = ⟨Q.length, out⟩) :
    (∀ m < nP + nQ, (run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ m).pc <
        (P ++ shiftJumps P.length Q).length) ∧
      run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ (nP + nQ) =
        ⟨(P ++ shiftJumps P.length Q).length, out⟩ := by
  have hlen := length_append_shiftJumps P Q
  refine ⟨fun m hm => ?_, ?_⟩
  · by_cases hmP : m < nP
    · rw [run_append_of_lt fun j hj => hPin j (Nat.lt_trans hj hmP)]
      exact Nat.lt_of_lt_of_le (hPin m hmP) (hlen ▸ Nat.le_add_right _ _)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hmP)
      have hj := hQin j (by omega)
      rw [run_join hPin hPex j, hlen]
      exact show (run Q ⟨0, mid⟩ j).pc + P.length < P.length + Q.length by omega
  · rw [run_join hPin hPex nQ, hQex, hlen]
    simp [Nat.add_comm]
/-- **Two in-range segments of one program compose.** Both loops in #51 chain segments this way:
the counted loop over its turns, and the terminating enumeration within a single turn. -/
theorem run_segment_trans {P : Program k} {c d e : Config k} {n₁ n₂ : ℕ}
    (h1in : ∀ m < n₁, (run P c m).pc < P.length) (h1ex : run P c n₁ = d)
    (h2in : ∀ m < n₂, (run P d m).pc < P.length) (h2ex : run P d n₂ = e) :
    (∀ m < n₁ + n₂, (run P c m).pc < P.length) ∧ run P c (n₁ + n₂) = e := by
  refine ⟨fun m hm => ?_, ?_⟩
  · by_cases hms : m < n₁
    · exact h1in m hms
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hms)
      rw [run_add, h1ex]
      exact h2in j (by omega)
  · rw [run_add, h1ex, h2ex]
/-- **A relocated segment with programs on both sides.** `run_append_shiftJumps` covers a
relocated suffix; a loop body has an instruction after it as well.

Validated by both loop shapes in #51: the counted loop of `unpair` and the
terminating-enumeration loop of `pair`. -/
theorem run_middle {A B C : Program k} {regs : Fin k → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run B ⟨0, regs⟩ m).pc < B.length) (m : ℕ) (hm : m ≤ n) :
    run (A ++ shiftJumps A.length B ++ C) ⟨0 + A.length, regs⟩ m =
      ⟨(run B ⟨0, regs⟩ m).pc + A.length, (run B ⟨0, regs⟩ m).regs⟩ := by
  have hpre : ∀ j < m, (run (A ++ shiftJumps A.length B) ⟨0 + A.length, regs⟩ j).pc <
      (A ++ shiftJumps A.length B).length := by
    intro j hj
    rw [run_append_shiftJumps, length_append_shiftJumps]
    have hj' := hin j (by omega)
    exact show (run B ⟨0, regs⟩ j).pc + A.length < A.length + B.length by omega
  rw [run_append_of_lt hpre, run_append_shiftJumps]
/-- **Sequencing.** Composing realised machines needs no reasoning about program counters at
the call site. -/
theorem Realises.append {P Q : Program k} {F G : (Fin k → ℕ) → Fin k → ℕ}
    (hP : Realises P F) (hQ : Realises Q G) :
    Realises (P ++ shiftJumps P.length Q) fun regs => G (F regs) := by
  intro regs
  obtain ⟨nP, hPin, hPex⟩ := hP regs
  obtain ⟨nQ, hQin, hQex⟩ := hQ (F regs)
  exact ⟨nP + nQ, join_exit hPin hPex hQin hQex⟩
/-- **Exact exits are unique.** Execution is deterministic, so a run that stops exactly at
`P.length` without leaving the program first does so at one time and in one state. -/
theorem exit_unique {P : Program k} {c : Config k} {o₁ o₂ : Fin k → ℕ} {n₁ n₂ : ℕ}
    (h1in : ∀ m < n₁, (run P c m).pc < P.length) (h1ex : run P c n₁ = ⟨P.length, o₁⟩)
    (h2in : ∀ m < n₂, (run P c m).pc < P.length) (h2ex : run P c n₂ = ⟨P.length, o₂⟩) :
    n₁ = n₂ ∧ o₁ = o₂ := by
  have hn : n₁ = n₂ := by
    rcases Nat.lt_trichotomy n₁ n₂ with h | h | h
    · exact absurd (h2in n₁ h) (by rw [h1ex]; exact Nat.not_lt.mpr (Nat.le_refl _))
    · exact h
    · exact absurd (h1in n₂ h) (by rw [h2ex]; exact Nat.not_lt.mpr (Nat.le_refl _))
  subst hn
  exact ⟨rfl, congrArg Config.regs (h1ex.symm.trans h2ex)⟩
/-- `P` partially transforms the register file by `F`.

Both clauses are load-bearing. Every value of `F` is reached by an *exact* exit at `P.length`;
and conversely, whenever `P` halts at all, `F` is defined there.

The converse clause is what rules out halting by jumping past the end. Without it a machine
could satisfy the first clause vacuously on an input where `F` diverges and still stop, and
concatenating that machine would drop control into the middle of whatever follows. -/
def PartRealises (P : Program k) (F : (Fin k → ℕ) →. (Fin k → ℕ)) : Prop :=
  ∀ regs : Fin k → ℕ,
    (∀ out ∈ F regs, ∃ n, (∀ m < n, (run P ⟨0, regs⟩ m).pc < P.length) ∧
        run P ⟨0, regs⟩ n = ⟨P.length, out⟩) ∧
      (Halts P ⟨0, regs⟩ → (F regs).Dom)
theorem PartRealises.exit {P : Program k} {F} (h : PartRealises P F) {regs out}
    (hout : out ∈ F regs) :
    ∃ n, (∀ m < n, (run P ⟨0, regs⟩ m).pc < P.length) ∧
      run P ⟨0, regs⟩ n = ⟨P.length, out⟩ :=
  (h regs).1 out hout
theorem PartRealises.dom {P : Program k} {F} (h : PartRealises P F) {regs}
    (hh : Halts P ⟨0, regs⟩) : (F regs).Dom :=
  (h regs).2 hh
/-- Halting and convergence coincide — the statement the two clauses exist to make true. -/
theorem PartRealises.halts_iff {P : Program k} {F} (h : PartRealises P F) (regs : Fin k → ℕ) :
    Halts P ⟨0, regs⟩ ↔ (F regs).Dom := by
  refine ⟨h.dom, fun hd => ?_⟩
  obtain ⟨n, _, hn⟩ := h.exit (Part.get_mem hd)
  exact ⟨n, by rw [hn]; exact Nat.le_refl _⟩
/-- The second clause is not redundant. `[inc r 5]` halts by jumping past its own end, and on an
input where the intended function diverges the first clause is vacuous — so only the converse
clause rejects it. -/
example (r : Fin k) (regs : Fin k → ℕ) :
    ¬ PartRealises [Instr.inc r 5] fun _ => (Part.none : Part (Fin k → ℕ)) := by
  intro h
  refine (h regs).2 ⟨1, ?_⟩
  rw [run_succ, run_zero, step_of_getElem? (i := .inc r 5) rfl]
  simp [Halted, Instr.exec]
theorem PartRealises.congr {P : Program k} {F G : (Fin k → ℕ) →. (Fin k → ℕ)}
    (h : PartRealises P F) (hFG : ∀ regs, F regs = G regs) : PartRealises P G := by
  intro regs
  rw [← hFG]
  exact h regs
/-- A total machine is a partial one. -/
theorem Realises.toPartRealises {P : Program k} {F} (h : Realises P F) :
    PartRealises P fun regs => Part.some (F regs) := by
  refine fun regs => ⟨fun out hout => ?_, fun _ => trivial⟩
  have hEq : out = F regs := by simpa using hout
  subst hEq
  exact h regs
/-- If a concatenation halts then its prefix does: a run that never leaves `P` never leaves
`P ++ R` either. -/
theorem halts_prefix_of_halts_append {P R : Program k} {c : Config k} (h : Halts (P ++ R) c) :
    Halts P c := by
  by_contra hn
  simp only [Halts, not_exists] at hn
  have hlt : ∀ m, (run P c m).pc < P.length := fun m => Nat.lt_of_not_le (hn m)
  obtain ⟨N, hN⟩ := h
  rw [run_append_of_lt fun j _ => hlt j] at hN
  exact absurd hN (Nat.not_le.mpr (Nat.lt_of_lt_of_le (hlt N) (by simp)))
/-- **Partial sequencing**, realising Kleisli composition. This is what #41 consumes for
`Code.comp`, where either half may diverge. -/
theorem PartRealises.append {P Q : Program k} {F G : (Fin k → ℕ) →. (Fin k → ℕ)}
    (hP : PartRealises P F) (hQ : PartRealises Q G) :
    PartRealises (P ++ shiftJumps P.length Q) fun regs => F regs >>= G := by
  refine fun regs => ⟨fun out hout => ?_, fun hh => ?_⟩
  · obtain ⟨mid, hmid, hout'⟩ := Part.mem_bind_iff.mp hout
    obtain ⟨nP, hPin, hPex⟩ := hP.exit hmid
    obtain ⟨nQ, hQin, hQex⟩ := hQ.exit hout'
    exact ⟨nP + nQ, join_exit hPin hPex hQin hQex⟩
  ·
    have hFd : (F regs).Dom := hP.dom (halts_prefix_of_halts_append hh)
    have hmid : (F regs).get hFd ∈ F regs := Part.get_mem hFd
    obtain ⟨nP, hPin, hPex⟩ := hP.exit hmid
    obtain ⟨N, hN⟩ := hh
    have hNge : nP ≤ N := by
      by_contra hlt
      rw [run_append_of_lt fun j hj => hPin j (Nat.lt_trans hj (Nat.not_le.mp hlt))] at hN
      exact absurd hN (Nat.not_le.mpr (Nat.lt_of_lt_of_le (hPin N (Nat.not_le.mp hlt)) (by simp)))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hNge
    rw [run_join hPin hPex j] at hN
    have hQh : Halts Q ⟨0, (F regs).get hFd⟩ := by
      refine ⟨j, ?_⟩
      have hle : (P ++ shiftJumps P.length Q).length
          ≤ (run Q ⟨0, (F regs).get hFd⟩ j).pc + P.length := hN
      rw [length_append_shiftJumps] at hle
      exact show Q.length ≤ (run Q ⟨0, (F regs).get hFd⟩ j).pc by omega
    have hGd := hQ.dom hQh
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind hmid (Part.get_mem hGd)⟩
/-- **Width lifting for total machines.** The caller supplies the lifted transformation `G` and
says how it behaves on the image of `σ` and off it; nothing here chooses registers.

The partial companion `PartComputesUnary.renameRegs` cannot be derived from this and vice versa,
so both exist. -/
theorem Realises.renameRegs {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    {P : Program k} {F : (Fin k → ℕ) → Fin k → ℕ} {G : (Fin k' → ℕ) → Fin k' → ℕ}
    (h : Realises P F) (hon : ∀ regs i, G regs (σ i) = F (regs ∘ σ) i)
    (hoff : ∀ regs r, (∀ i, r ≠ σ i) → G regs r = regs r) :
    Realises (RegisterMachine.renameRegs σ P) G := by
  classical
  intro regs
  have hren : Renamed σ ⟨0, regs ∘ σ⟩ ⟨0, regs⟩ := ⟨rfl, fun _ => rfl⟩
  obtain ⟨n, hin, hex⟩ := h (regs ∘ σ)
  have hr := hren.run (P := P) hσ n
  have hexr : (run P ⟨0, regs ∘ σ⟩ n).regs = F (regs ∘ σ) := by rw [hex]
  refine ⟨n, fun m hm => ?_, ?_⟩
  · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
    exact hin m hm
  · have hpc : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).pc =
        (RegisterMachine.renameRegs σ P).length := by
      rw [hr.pc, hex, length_renameRegs]
    have hregs : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).regs = G regs := by
      funext r
      by_cases hrng : ∃ i, r = σ i
      · obtain ⟨i, rfl⟩ := hrng
        rw [hr.regs i, hexr, hon]
      · push Not at hrng
        rw [regs_run_renameRegs_of_ne hrng n, hoff regs r hrng]
    rw [← hpc, ← hregs]
/-- `F` applied inside the block along `σ`, with everything outside it untouched. -/
noncomputable def blockState {k' : ℕ} (σ : Fin k → Fin k')
    (F : (Fin k → ℕ) → Fin k → ℕ) (regs : Fin k' → ℕ) : Fin k' → ℕ :=
  Function.extend σ (F (regs ∘ σ)) regs
theorem blockState_apply {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    (F : (Fin k → ℕ) → Fin k → ℕ) (regs : Fin k' → ℕ) (i : Fin k) :
    blockState σ F regs (σ i) = F (regs ∘ σ) i :=
  hσ.extend_apply _ _ _
theorem blockState_of_not_mem {k' : ℕ} {σ : Fin k → Fin k'} (F : (Fin k → ℕ) → Fin k → ℕ)
    (regs : Fin k' → ℕ) {r : Fin k'} (hr : ∀ i, r ≠ σ i) : blockState σ F regs r = regs r :=
  Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact hr i rfl)
theorem Realises.renameRegs_blockState {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    {P : Program k} {F : (Fin k → ℕ) → Fin k → ℕ} (h : Realises P F) :
    Realises (RegisterMachine.renameRegs σ P) (blockState σ F) :=
  h.renameRegs hσ (fun regs i => blockState_apply hσ F regs i)
    (fun regs _ hr => blockState_of_not_mem F regs hr)
/-- **Running a renamed machine from a matching state.** The run-level analogue of
`Realises.renameRegs_blockState`: it transports a single exact run rather than a `Realises`, which
is what a machine with more than one output register needs. -/
theorem run_renameRegs_of_exit {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    {P : Program k} {inRegs outRegs : Fin k → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run P ⟨0, inRegs⟩ m).pc < P.length)
    (hex : run P ⟨0, inRegs⟩ n = ⟨P.length, outRegs⟩)
    {regs : Fin k' → ℕ} (hreg : ∀ i, regs (σ i) = inRegs i) :
    (∀ m < n, (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ m).pc <
        (RegisterMachine.renameRegs σ P).length) ∧
      run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n =
        ⟨(RegisterMachine.renameRegs σ P).length, Function.extend σ outRegs regs⟩ := by
  classical
  have hcomp : regs ∘ σ = inRegs := funext hreg
  have hren : Renamed σ ⟨0, inRegs⟩ ⟨0, regs⟩ := ⟨rfl, fun i => congrFun hcomp i⟩
  have hexr : (run P ⟨0, inRegs⟩ n).regs = outRegs := by rw [hex]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
    exact hin m hm
  · have hpc : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).pc =
        (RegisterMachine.renameRegs σ P).length := by
      rw [(hren.run (P := P) hσ n).pc, hex, length_renameRegs]
    have hregs : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).regs =
        Function.extend σ outRegs regs := by
      funext r
      by_cases hrng : ∃ i, r = σ i
      · obtain ⟨i, rfl⟩ := hrng
        rw [(hren.run (P := P) hσ n).regs i, hexr, hσ.extend_apply]
      · push Not at hrng
        rw [regs_run_renameRegs_of_ne hrng n,
          Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact hrng i rfl)]
    rw [← hpc, ← hregs]
/-- Increment register `r`. -/
def incr (r : Fin k) : Program k := [.inc r 1]
theorem realises_incr (r : Fin k) :
    Realises (incr r) fun regs => Function.update regs r (regs r + 1) := by
  intro regs
  refine ⟨1, fun m hm => ?_, ?_⟩
  · rw [Nat.lt_one_iff.mp hm]
    exact Nat.zero_lt_one
  · rw [run_succ, run_zero, step_of_getElem? (i := .inc r 1) rfl]
    rfl
/-- Set register `r` to zero, by decrementing until it is. -/
def clear (r : Fin k) : Program k := [.dec r 0 1]
theorem run_clear (r : Fin k) (regs : Fin k → ℕ) :
    ∀ j ≤ regs r, run (clear r) ⟨0, regs⟩ j = ⟨0, Function.update regs r (regs r - j)⟩ := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hlt : j < regs r := by omega
    rw [run_succ, ih (by omega), step_of_getElem? (i := .dec r 0 1) rfl]
    have hval : Function.update regs r (regs r - j) r = regs r - j := by simp
    simp only [Instr.exec, hval]
    rw [if_neg (by omega), Function.update_idem,
      show regs r - j - 1 = regs r - (j + 1) by omega]
theorem realises_clear (r : Fin k) :
    Realises (clear r) fun regs => Function.update regs r 0 := by
  intro regs
  refine ⟨regs r + 1, fun m hm => ?_, ?_⟩
  · rw [run_clear r regs m (by omega)]
    exact Nat.zero_lt_one
  · rw [run_succ, run_clear r regs _ (Nat.le_refl _), step_of_getElem? (i := .dec r 0 1) rfl]
    simp [Instr.exec, clear]
def ComputesUnary (P : Program (k + 1)) (f : ℕ → ℕ) : Prop :=
  Realises P fun regs => Function.update regs 0 (f (regs 0))
/-- The machine for `Nat.Partrec.Code.zero`. -/
def zeroMachine (k : ℕ) : Program (k + 1) := clear 0
theorem computesUnary_zeroMachine : ComputesUnary (zeroMachine k) fun _ => 0 :=
  realises_clear 0
/-- The machine for `Nat.Partrec.Code.succ`. -/
def succMachine (k : ℕ) : Program (k + 1) := incr 0
theorem computesUnary_succMachine : ComputesUnary (succMachine k) fun n => n + 1 :=
  realises_incr 0
/-- `P` computes the unary partial function `f` in register `0`, leaving every other register
alone wherever it converges. -/
def PartComputesUnary (P : Program (k + 1)) (f : ℕ →. ℕ) : Prop :=
  PartRealises P fun regs => (f (regs 0)).map fun y => Function.update regs 0 y
theorem ComputesUnary.toPart {P : Program (k + 1)} {f : ℕ → ℕ} (h : ComputesUnary P f) :
    PartComputesUnary P fun n => Part.some (f n) :=
  h.toPartRealises.congr fun regs => by simp
theorem PartComputesUnary.congr {P : Program (k + 1)} {f g : ℕ →. ℕ} (h : PartComputesUnary P f)
    (hfg : ∀ x, f x = g x) : PartComputesUnary P g :=
  PartRealises.congr h fun regs => by rw [hfg]
/-- **Width lifting.** Renaming a compiled machine into a larger register file along an injection
that fixes register `0` preserves what it computes.

This is where #39 is consumed. `Renamed` pins the image and `regs_run_renameRegs_of_ne` pins the
complement, so the lifted machine still disturbs nothing but register `0` — with no allocator,
because the injection is supplied by the caller rather than chosen here. -/
theorem PartComputesUnary.renameRegs {k' : ℕ} {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : PartComputesUnary P f) {σ : Fin (k + 1) → Fin (k' + 1)} (hσ : Function.Injective σ)
    (hσ0 : σ 0 = 0) : PartComputesUnary (RegisterMachine.renameRegs σ P) f := by
  classical
  intro regs'
  have hren : Renamed σ ⟨0, regs' ∘ σ⟩ ⟨0, regs'⟩ := ⟨rfl, fun _ => rfl⟩
  have h0 : (regs' ∘ σ) 0 = regs' 0 := by simp [hσ0]
  refine ⟨fun out' hout' => ?_, fun hh => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (Part.mem_map_iff _).mp hout'
    obtain ⟨n, hin, hex⟩ := h.exit (Part.mem_map _ (show z ∈ f ((regs' ∘ σ) 0) from h0 ▸ hz))
    have hr := hren.run (P := P) hσ n
    refine ⟨n, fun m hm => ?_, ?_⟩
    · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
      exact hin m hm
    · have hpc : (run (RegisterMachine.renameRegs σ P) ⟨0, regs'⟩ n).pc =
          (RegisterMachine.renameRegs σ P).length := by rw [hr.pc, hex, length_renameRegs]
      have hregs : (run (RegisterMachine.renameRegs σ P) ⟨0, regs'⟩ n).regs =
          Function.update regs' 0 z := by
        have hexr : (run P ⟨0, regs' ∘ σ⟩ n).regs = Function.update (regs' ∘ σ) 0 z := by
          rw [hex]
        funext r
        by_cases hrng : ∃ i, r = σ i
        · obtain ⟨i, rfl⟩ := hrng
          rw [hr.regs i, hexr]
          by_cases hi : i = 0
          · subst hi; simp [hσ0]
          · rw [Function.update_of_ne hi,
              Function.update_of_ne (fun hc => hi (hσ (hc.trans hσ0.symm)))]
            rfl
        · push Not at hrng
          rw [regs_run_renameRegs_of_ne hrng n,
            Function.update_of_ne (by rintro rfl; exact hrng 0 hσ0.symm)]
      rw [← hpc, ← hregs]
  · have hd : (f ((regs' ∘ σ) 0)).Dom := h.dom ((halts_renameRegs_iff hσ hren).mp hh)
    rw [h0] at hd
    exact hd
example (r : Fin k) :
    Realises (clear r ++ shiftJumps (clear r).length (incr r))
      fun regs => Function.update regs r 1 := by
  refine ((realises_clear r).append (realises_incr r)).congr fun regs => ?_
  simp
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.RegisterMachineMacros
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
theorem run_one (P : Program k) (c : Config k) : run P c 1 = step P c := rfl
theorem step_dec_pos {P : Program k} {r : Fin k} {a b p : ℕ} {regs : Fin k → ℕ}
    (hp : P[p]? = some (.dec r a b)) (h : regs r ≠ 0) :
    step P ⟨p, regs⟩ = ⟨a, Function.update regs r (regs r - 1)⟩ := by
  rw [step_of_getElem? hp]
  simp [Instr.exec, h]
theorem step_dec_zero {P : Program k} {r : Fin k} {a b p : ℕ} {regs : Fin k → ℕ}
    (hp : P[p]? = some (.dec r a b)) (h : regs r = 0) : step P ⟨p, regs⟩ = ⟨b, regs⟩ := by
  rw [step_of_getElem? hp]
  simp [Instr.exec, h]
theorem step_inc {P : Program k} {r : Fin k} {a p : ℕ} {regs : Fin k → ℕ}
    (hp : P[p]? = some (.inc r a)) :
    step P ⟨p, regs⟩ = ⟨a, Function.update regs r (regs r + 1)⟩ := by
  rw [step_of_getElem? hp]
  rfl
/-- Sequential composition: `++` with the second program relocated. Named because the macros
below chain four of them and the raw form is unreadable at that length. -/
def seq (P Q : Program k) : Program k := P ++ shiftJumps P.length Q
@[simp] theorem length_seq (P Q : Program k) : (seq P Q).length = P.length + Q.length :=
  length_append_shiftJumps P Q
theorem Realises.seq {P Q : Program k} {F G : (Fin k → ℕ) → Fin k → ℕ} (hP : Realises P F)
    (hQ : Realises Q G) : Realises (RegisterMachine.seq P Q) fun regs => G (F regs) :=
  hP.append hQ
/-- Add `r` into `s`, leaving `r` at zero. -/
def move (r s : Fin k) : Program k := [.dec r 1 2, .inc s 0]
/-- The register file after `j` turns of `move`'s loop. -/
def moveState (r s : Fin k) (regs : Fin k → ℕ) (j : ℕ) : Fin k → ℕ :=
  fun i => if i = r then regs r - j else if i = s then regs s + j else regs i
/-- One turn of `move`'s loop, for an arbitrary register file. -/
theorem run_move_body {r s : Fin k} (hrs : r ≠ s) (R : Fin k → ℕ) (hR : R r ≠ 0) :
    run (move r s) ⟨0, R⟩ 2 =
      ⟨0, fun i => if i = r then R r - 1 else if i = s then R s + 1 else R i⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
    step_dec_pos (P := move r s) (b := 2) rfl hR,
    step_inc (P := move r s) (p := 1) (a := 0) rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all
theorem run_move {r s : Fin k} (hrs : r ≠ s) (regs : Fin k → ℕ) : ∀ j ≤ regs r,
    run (move r s) ⟨0, regs⟩ (2 * j) = ⟨0, moveState r s regs j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [moveState]
    split_ifs <;> simp_all
  | succ j ih =>
    intro hj
    have hval : moveState r s regs j r = regs r - j := by simp [moveState]
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, run_add, ih (by omega),
      run_move_body hrs _ (by rw [hval]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [moveState]
    split_ifs <;> simp_all <;> omega
theorem pc_run_move {r s : Fin k} (hrs : r ≠ s) (regs : Fin k → ℕ) :
    ∀ m < 2 * regs r + 1, (run (move r s) ⟨0, regs⟩ m).pc < (move r s).length := by
  intro m hm
  obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ m = 2 * j + c :=
    ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
  have hval : moveState r s regs j r = regs r - j := by simp [moveState]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · rw [Nat.add_zero, run_move hrs regs j (by omega)]
    simp [move]
  · rw [run_add, run_move hrs regs j (by omega), run_one,
      step_dec_pos (P := move r s) (b := 2) rfl (by rw [hval]; omega)]
    simp [move]
theorem realises_move {r s : Fin k} (hrs : r ≠ s) :
    Realises (move r s) fun regs i =>
      if i = r then 0 else if i = s then regs s + regs r else regs i := by
  intro regs
  refine ⟨2 * regs r + 1, pc_run_move hrs regs, ?_⟩
  have hval : moveState r s regs (regs r) r = 0 := by simp [moveState]
  rw [run_add, run_move hrs regs _ (Nat.le_refl _), run_one,
    step_dec_zero (P := move r s) (a := 1) rfl hval, show (move r s).length = 2 from rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [moveState]
  split_ifs <;> simp_all
/-- Add `r` into both `s` and `t`, leaving `r` at zero. -/
def moveTwo (r s t : Fin k) : Program k := [.dec r 1 3, .inc s 2, .inc t 0]
/-- The register file after `j` turns of `moveTwo`'s loop. -/
def moveTwoState (r s t : Fin k) (regs : Fin k → ℕ) (j : ℕ) : Fin k → ℕ :=
  fun i => if i = r then regs r - j else if i = s then regs s + j
    else if i = t then regs t + j else regs i
/-- One turn of `moveTwo`'s loop, for an arbitrary register file. -/
theorem run_moveTwo_body {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (R : Fin k → ℕ) (hR : R r ≠ 0) :
    run (moveTwo r s t) ⟨0, R⟩ 3 =
      ⟨0, fun i => if i = r then R r - 1 else if i = s then R s + 1
        else if i = t then R t + 1 else R i⟩ := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, run_add, run_add, run_one, run_one, run_one,
    step_dec_pos (P := moveTwo r s t) (b := 3) rfl hR,
    step_inc (P := moveTwo r s t) (p := 1) (a := 2) rfl,
    step_inc (P := moveTwo r s t) (p := 2) (a := 0) rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all
theorem run_moveTwo {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (regs : Fin k → ℕ) : ∀ j ≤ regs r,
    run (moveTwo r s t) ⟨0, regs⟩ (3 * j) = ⟨0, moveTwoState r s t regs j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [moveTwoState]
    split_ifs <;> simp_all
  | succ j ih =>
    intro hj
    have hval : moveTwoState r s t regs j r = regs r - j := by simp [moveTwoState]
    rw [show 3 * (j + 1) = 3 * j + 3 by omega, run_add, ih (by omega),
      run_moveTwo_body hrs hrt hst _ (by rw [hval]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [moveTwoState]
    split_ifs <;> simp_all <;> omega
theorem pc_run_moveTwo {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (regs : Fin k → ℕ) : ∀ m < 3 * regs r + 1,
    (run (moveTwo r s t) ⟨0, regs⟩ m).pc < (moveTwo r s t).length := by
  intro m hm
  obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 3 ∧ m = 3 * j + c :=
    ⟨m / 3, m % 3, Nat.mod_lt _ (by omega), by omega⟩
  have hjr : j ≤ regs r := by omega
  have hval : moveTwoState r s t regs j r = regs r - j := by simp [moveTwoState]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · rw [Nat.add_zero, run_moveTwo hrs hrt hst regs j hjr]
    simp [moveTwo]
  · rw [run_add, run_moveTwo hrs hrt hst regs j hjr, run_one,
      step_dec_pos (P := moveTwo r s t) (b := 3) rfl (by rw [hval]; omega)]
    simp [moveTwo]
  · rw [show 3 * j + 2 = 3 * j + 1 + 1 by omega, run_add, run_add,
      run_moveTwo hrs hrt hst regs j hjr, run_one, run_one,
      step_dec_pos (P := moveTwo r s t) (regs := moveTwoState r s t regs j) (b := 3) rfl
        (by rw [hval]; omega),
      step_inc (P := moveTwo r s t) (p := 1) (a := 2) rfl]
    simp [moveTwo]
theorem realises_moveTwo {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Realises (moveTwo r s t) fun regs i => if i = r then 0 else if i = s then regs s + regs r
      else if i = t then regs t + regs r else regs i := by
  intro regs
  refine ⟨3 * regs r + 1, pc_run_moveTwo hrs hrt hst regs, ?_⟩
  have hval : moveTwoState r s t regs (regs r) r = 0 := by simp [moveTwoState]
  rw [run_add, run_moveTwo hrs hrt hst regs _ (Nat.le_refl _), run_one,
    step_dec_zero (P := moveTwo r s t) (a := 1) rfl hval,
    show (moveTwo r s t).length = 3 from rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [moveTwoState]
  split_ifs <;> simp_all
/-- Copy `r` into `s`, using `t` as working storage and returning it at zero. `r` is unchanged. -/
def copy (r s t : Fin k) : Program k :=
  seq (clear s) (seq (clear t) (seq (moveTwo r s t) (move t r)))
theorem realises_copy {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Realises (copy r s t) fun regs i =>
      if i = s then regs r else if i = t then 0 else regs i := by
  refine (((realises_clear s).seq ((realises_clear t).seq
    ((realises_moveTwo hrs hrt hst).seq (realises_move (Ne.symm hrt))))).congr fun regs => ?_)
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all
/-- Decrement `hi` and `lo` together until one runs out.

Both exits land at exactly `length`. The `inc hi` at position 2 undoes the decrement taken on the
turn that discovered `lo = 0`, which is why the loop tests `hi` first: the register whose test
can fail mid-turn has to be the one that is cheap to restore. -/
def syncDec (hi lo : Fin k) : Program k := [.dec hi 1 3, .dec lo 0 2, .inc hi 3]
/-- The register file after `j` synchronised decrements. -/
def syncDecState (hi lo : Fin k) (regs : Fin k → ℕ) (j : ℕ) : Fin k → ℕ :=
  fun i => if i = hi then regs hi - j else if i = lo then regs lo - j else regs i
theorem run_syncDec_body {hi lo : Fin k} (hne : hi ≠ lo) (R : Fin k → ℕ)
    (hH : R hi ≠ 0) (hL : R lo ≠ 0) :
    run (syncDec hi lo) ⟨0, R⟩ 2 =
      ⟨0, fun i => if i = hi then R hi - 1 else if i = lo then R lo - 1 else R i⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
    step_dec_pos (P := syncDec hi lo) (b := 3) rfl hH,
    step_dec_pos (P := syncDec hi lo) (p := 1) (a := 0) (b := 2) rfl
      (by rwa [Function.update_of_ne hne.symm])]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all
theorem run_syncDec {hi lo : Fin k} (hne : hi ≠ lo) (regs : Fin k → ℕ) :
    ∀ j ≤ min (regs hi) (regs lo),
      run (syncDec hi lo) ⟨0, regs⟩ (2 * j) = ⟨0, syncDecState hi lo regs j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [syncDecState]
    split_ifs <;> simp_all
  | succ j ih =>
    intro hj
    have hvH : syncDecState hi lo regs j hi = regs hi - j := by simp [syncDecState]
    have hvL : syncDecState hi lo regs j lo = regs lo - j := by simp [syncDecState, hne.symm]
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, run_add, ih (by omega),
      run_syncDec_body hne _ (by rw [hvH]; omega) (by rw [hvL]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [syncDecState]
    split_ifs <;> simp_all <;> omega
theorem realises_syncDec {hi lo : Fin k} (hne : hi ≠ lo) :
    Realises (syncDec hi lo) fun regs i =>
      if i = hi then regs hi - regs lo else if i = lo then regs lo - regs hi else regs i := by
  intro regs
  have hstate : ∀ j, syncDecState hi lo regs j hi = regs hi - j := by
    intro j; simp [syncDecState]
  have hstateL : ∀ j, syncDecState hi lo regs j lo = regs lo - j := by
    intro j; simp [syncDecState, hne.symm]
  by_cases hle : regs hi ≤ regs lo
  ·
    refine ⟨2 * regs hi + 1, fun m hm => ?_, ?_⟩
    · obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ m = 2 * j + c :=
        ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · rw [Nat.add_zero, run_syncDec hne regs j (by omega)]
        simp [syncDec]
      · rw [run_add, run_syncDec hne regs j (by omega), run_one,
          step_dec_pos (P := syncDec hi lo) (b := 3) rfl (by rw [hstate]; omega)]
        simp [syncDec]
    · rw [run_add, run_syncDec hne regs (regs hi) (by omega), run_one,
        step_dec_zero (P := syncDec hi lo) (a := 1) rfl (by rw [hstate]; omega),
        show (syncDec hi lo).length = 3 from rfl]
      refine congrArg _ (funext fun i => ?_)
      simp only [syncDecState]
      split_ifs <;> simp_all
  ·
    refine ⟨2 * regs lo + 3, fun m hm => ?_, ?_⟩
    · obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ m = 2 * j + c :=
        ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
      rcases (show j ≤ regs lo ∨ j = regs lo + 1 by omega) with hjL | rfl
      · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · rw [Nat.add_zero, run_syncDec hne regs j (by omega)]
          simp [syncDec]
        · rw [run_add, run_syncDec hne regs j (by omega), run_one,
            step_dec_pos (P := syncDec hi lo) (b := 3) rfl (by rw [hstate]; omega)]
          simp [syncDec]
      · have hc0 : c = 0 := by omega
        subst hc0
        rw [show 2 * (regs lo + 1) + 0 = 2 * regs lo + 1 + 1 by omega, run_add, run_add,
          run_syncDec hne regs (regs lo) (by omega), run_one, run_one,
          step_dec_pos (P := syncDec hi lo) (regs := syncDecState hi lo regs (regs lo))
            (b := 3) rfl
            (by rw [hstate]; omega),
          step_dec_zero (P := syncDec hi lo) (p := 1) (a := 0) (b := 2) rfl
            (by rw [Function.update_of_ne hne.symm, hstateL]; omega)]
        simp [syncDec]
    · rw [show 2 * regs lo + 3 = 2 * regs lo + 1 + 1 + 1 by omega, run_add, run_add, run_add,
        run_syncDec hne regs (regs lo) (by omega), run_one, run_one, run_one,
        step_dec_pos (P := syncDec hi lo) (regs := syncDecState hi lo regs (regs lo)) (b := 3)
          rfl (by rw [hstate]; omega),
        step_dec_zero (P := syncDec hi lo) (p := 1) (a := 0) (b := 2) rfl
          (by rw [Function.update_of_ne hne.symm, hstateL]; omega),
        step_inc (P := syncDec hi lo) (p := 2) (a := 3) rfl,
        show (syncDec hi lo).length = 3 from rfl]
      refine congrArg _ (funext fun i => ?_)
      simp only [Function.update_apply, syncDecState]
      split_ifs <;> simp_all <;> omega
/-- Compare `a` and `b`, leaving both residuals: `lo = b - a` and `hi = a - b`.

`a` and `b` are untouched, `lo` and `hi` are overwritten, and `tmp` is returned at zero.

Note the absence of a `b ≠ hi` hypothesis, which the other eight distinctness conditions might
lead one to expect. It is genuinely unnecessary: `b` is read into `lo` before `hi` is written, so
if `b` and `hi` coincide the statement's `i = hi` branch describes what happens and the `regs b`
on the right still refers to the original contents. `a ≠ lo` is *not* similarly droppable — there
the overwrite happens before the read. -/
def compare (a b lo hi tmp : Fin k) : Program k :=
  seq (copy b lo tmp) (seq (copy a hi tmp) (syncDec hi lo))
theorem realises_compare {a b lo hi tmp : Fin k} (hlh : lo ≠ hi) (hlt : lo ≠ tmp)
    (hht : hi ≠ tmp) (hal : a ≠ lo) (hah : a ≠ hi) (hat : a ≠ tmp) (hbl : b ≠ lo)
    (hbt : b ≠ tmp) :
    Realises (compare a b lo hi tmp) fun regs i =>
      if i = lo then regs b - regs a else if i = hi then regs a - regs b
        else if i = tmp then 0 else regs i := by
  refine (((realises_copy hbl hbt hlt).seq
    ((realises_copy hah hat hht).seq (realises_syncDec hlh.symm))).congr fun regs => ?_)
  funext i
  split_ifs <;> simp_all
/-- Partway through draining: after `m` turns the register is down by `m` and control has not
moved. -/
theorem run_drain_partial {P : Program k} {r : Fin k} {p e : ℕ}
    (hp : P[p]? = some (.dec r p e)) (regs : Fin k → ℕ) :
    ∀ m ≤ regs r, run P ⟨p, regs⟩ m = ⟨p, Function.update regs r (regs r - m)⟩ := by
  intro m
  induction m with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  | succ m ih =>
    intro hm
    rw [show m + 1 = m + 1 from rfl, run_add, ih (by omega), run_one,
      step_dec_pos (P := P) hp (by rw [Function.update_self]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [Function.update_apply]
    split_ifs <;> omega
/-- Draining takes one turn per unit plus the turn that finds zero, then falls through to `e`. -/
theorem run_drain {P : Program k} {r : Fin k} {p e : ℕ} (hp : P[p]? = some (.dec r p e))
    (regs : Fin k → ℕ) :
    run P ⟨p, regs⟩ (regs r + 1) = ⟨e, Function.update regs r 0⟩ := by
  rw [run_add, run_drain_partial hp regs _ (Nat.le_refl _), run_one,
    step_dec_zero (P := P) hp (by rw [Function.update_self]; omega)]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.ForMathlib.PairingEnumeration
section
namespace Nat
/-- The successor in the pairing enumeration: the unique step from `p` to the pair whose code is
one greater. -/
def pairNext : ℕ × ℕ → ℕ × ℕ
  | (a, b) =>
      if a < b then (if a + 1 < b then (a + 1, b) else (b, 0))
      else if a = b then (0, a + 1)
      else (a, b + 1)
/-- **`pairNext` is the successor.** Proved by four cases on the shell position; no square root
and no reasoning about `Nat.sqrt` appears. -/
theorem pair_pairNext (p : ℕ × ℕ) :
    Nat.pair (pairNext p).1 (pairNext p).2 = Nat.pair p.1 p.2 + 1 := by
  obtain ⟨a, b⟩ := p
  rcases lt_trichotomy a b with h | h | h
  · by_cases h2 : a + 1 < b
    · rw [show pairNext (a, b) = (a + 1, b) by simp [pairNext, h, h2]]
      simp only [Nat.pair, if_pos h, if_pos h2]
      ring
    · have hb : b = a + 1 := by omega
      subst hb
      rw [show pairNext (a, a + 1) = (a + 1, 0) by simp [pairNext]]
      simp only [Nat.pair, if_pos h, if_neg (by omega : ¬ a + 1 < 0)]
      ring
  · subst h
    rw [show pairNext (a, a) = (0, a + 1) by simp [pairNext]]
    simp only [Nat.pair, if_pos (by omega : (0 : ℕ) < a + 1), if_neg (by omega : ¬ a < a)]
    ring
  · have hnlt : ¬ a < b := by omega
    have hne : ¬ a = b := by omega
    rw [show pairNext (a, b) = (a, b + 1) by simp [pairNext, hnlt, hne]]
    simp only [Nat.pair, if_neg (by omega : ¬ a < b + 1), if_neg (by omega : ¬ a < b)]
    ring
/-- **The `q`th pair of the enumeration has code `q`.** The counted-loop and
terminating-enumeration machines both need this, the second in the contrapositive form
`iterate_pairNext_ne_of_lt`. -/
theorem pair_iterate_pairNext (q : ℕ) :
    Nat.pair (pairNext^[q] (0, 0)).1 (pairNext^[q] (0, 0)).2 = q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', pair_pairNext, ih]
/-- Iterating from the origin enumerates the pairs in code order. -/
theorem iterate_pairNext (n : ℕ) : pairNext^[n] (0, 0) = Nat.unpair n := by
  conv_rhs => rw [← pair_iterate_pairNext n]
  rw [Nat.unpair_pair]
/-- **No early match.** Before step `Nat.pair a b` the enumeration has not reached `(a, b)`, so a
machine that walks it until its state matches stops exactly there. -/
theorem iterate_pairNext_ne_of_lt {q a b : ℕ} (h : q < Nat.pair a b) :
    pairNext^[q] (0, 0) ≠ (a, b) := by
  intro hq
  rw [← pair_iterate_pairNext q, hq] at h
  exact Nat.lt_irrefl _ h
/-- **The termination certificate for the `pair` direction.** Enumerating from the origin reaches
`(a, b)` after exactly `Nat.pair a b` steps, so a machine that walks the enumeration until its
state matches halts, and does so without an unbounded search. -/
theorem iterate_pairNext_pair (a b : ℕ) : pairNext^[Nat.pair a b] (0, 0) = (a, b) := by
  rw [iterate_pairNext, Nat.unpair_pair]
example : pairNext^[5] (0, 0) = (1, 2) := by decide
example : Nat.pair 1 2 = 5 := by decide
example : pairNext (2, 2) = (0, 3) := by decide
end Nat
end

-- Hilbert10.Internal.RegisterMachinePairing
section
namespace Hilbert10
namespace RegisterMachine
/-- Turn `compare`'s residuals into `pairNext`'s answer.

Positions 2, 5, 6 and 9 are drains: a `dec` whose positive branch is its own position. -/
def pairNextFinish : Program 5 :=
  [.dec 2 1 4,
   .dec 2 2 3,
   .dec 2 2 8,
   .inc 0 9,
   .dec 3 5 6,
   .dec 3 5 7,
   .dec 0 6 7,
   .inc 1 10,
   .inc 0 10,
   .dec 1 9 10]
/-- The register file `pairNextFinish` produces, as a function of the one it is given. -/
def finishState (regs : Fin 5 → ℕ) : Fin 5 → ℕ :=
  if 2 ≤ regs 2 then fun i => if i = 0 then regs 0 + 1 else if i = 2 then 0 else regs i
  else if regs 2 = 1 then
    fun i => if i = 0 then regs 0 + 1 else if i = 1 then 0 else if i = 2 then 0 else regs i
  else if regs 3 = 0 then fun i => if i = 0 then 0 else if i = 1 then regs 1 + 1 else regs i
  else fun i => if i = 1 then regs 1 + 1 else if i = 3 then 0 else regs i
theorem realises_pairNextFinish : Realises pairNextFinish finishState := by
  intro regs
  by_cases h2 : 2 ≤ regs 2
  ·
    have hL : regs 2 ≠ 0 := by omega
    have hpre : run pairNextFinish ⟨0, regs⟩ 2 =
        ⟨2, Function.update regs 2 (regs 2 - 2)⟩ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
        step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl hL,
        step_dec_pos (P := pairNextFinish) (p := 1) (a := 2) (b := 3) rfl
          (by rw [Function.update_self]; omega)]
      refine congrArg _ (funext fun i => ?_)
      simp only [Function.update_apply]
      split_ifs <;> omega
    have hdrain : run pairNextFinish ⟨2, Function.update regs 2 (regs 2 - 2)⟩
        (regs 2 - 2 + 1) = ⟨8, Function.update regs 2 0⟩ := by
      have h := run_drain (P := pairNextFinish) (r := 2) (p := 2) (e := 8) rfl
        (Function.update regs 2 (regs 2 - 2))
      rwa [Function.update_self, Function.update_idem] at h
    refine ⟨regs 2 + 2, fun m hm => ?_, ?_⟩
    · rcases (show m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ m ≤ regs 2) ∨ m = regs 2 + 1 by omega)
        with rfl | rfl | ⟨hm2, hm3⟩ | rfl
      · simp [pairNextFinish]
      · rw [run_one, step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl hL]
        simp [pairNextFinish]
      · rw [show m = 2 + (m - 2) by omega, run_add, hpre,
          run_drain_partial (P := pairNextFinish) (r := 2) (p := 2) (e := 8) rfl _ (m - 2)
            (by rw [Function.update_self]; omega)]
        simp [pairNextFinish]
      · rw [show regs 2 + 1 = 2 + (regs 2 - 2 + 1) by omega, run_add, hpre, hdrain]
        simp [pairNextFinish]
    · rw [show regs 2 + 2 = 2 + (regs 2 - 2 + 1) + 1 by omega, run_add, run_add, hpre, hdrain,
        run_one, step_inc (P := pairNextFinish) (p := 8) (a := 10) rfl,
        show pairNextFinish.length = 10 from rfl]
      refine congrArg _ (funext fun i => ?_)
      simp only [finishState, if_pos h2, Function.update_apply]
      split_ifs <;> simp_all
  · by_cases h1 : regs 2 = 1
    ·
      have hpre : run pairNextFinish ⟨0, regs⟩ 3 =
          ⟨9, Function.update (Function.update regs 2 0) 0 (regs 0 + 1)⟩ := by
        rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, run_add, run_add, run_one, run_one, run_one,
          step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
          step_dec_zero (P := pairNextFinish) (p := 1) (a := 2) (b := 3) rfl
            (by rw [Function.update_self]; omega),
          step_inc (P := pairNextFinish) (p := 3) (a := 9) rfl]
        refine congrArg _ (funext fun i => ?_)
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      have hdrain : run pairNextFinish
          ⟨9, Function.update (Function.update regs 2 0) 0 (regs 0 + 1)⟩ (regs 1 + 1) =
          ⟨10, Function.update
            (Function.update (Function.update regs 2 0) 0 (regs 0 + 1)) 1 0⟩ := by
        have h := run_drain (P := pairNextFinish) (r := 1) (p := 9) (e := 10) rfl
          (Function.update (Function.update regs 2 0) 0 (regs 0 + 1))
        rwa [show Function.update (Function.update regs 2 0) 0 (regs 0 + 1) 1 = regs 1 by
          simp] at h
      refine ⟨regs 1 + 4, fun m hm => ?_, ?_⟩
      · rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ (3 ≤ m ∧ m ≤ regs 1 + 3) by omega)
          with rfl | rfl | rfl | ⟨hm3, hm4⟩
        · simp [pairNextFinish]
        · rw [run_one, step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl
            (by omega)]
          simp [pairNextFinish]
        · rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
            step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
            step_dec_zero (P := pairNextFinish) (p := 1) (a := 2) (b := 3) rfl
              (by rw [Function.update_self]; omega)]
          simp [pairNextFinish]
        · rw [show m = 3 + (m - 3) by omega, run_add, hpre,
            run_drain_partial (P := pairNextFinish) (r := 1) (p := 9) (e := 10) rfl _ (m - 3)
              (by rw [show Function.update (Function.update regs 2 0) 0 (regs 0 + 1) 1 = regs 1 by
                simp]; omega)]
          simp [pairNextFinish]
      · rw [show regs 1 + 4 = 3 + (regs 1 + 1) by omega, run_add, hpre, hdrain,
          show pairNextFinish.length = 10 from rfl]
        refine congrArg _ (funext fun i => ?_)
        simp only [finishState, if_neg h2, if_pos h1, Function.update_apply]
        split_ifs <;> simp_all
    · by_cases h3 : regs 3 = 0
      ·
        have hpre : run pairNextFinish ⟨0, regs⟩ 2 = ⟨6, regs⟩ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
            step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
            step_dec_zero (P := pairNextFinish) (p := 4) (a := 5) (b := 6) rfl h3]
        have hdrain : run pairNextFinish ⟨6, regs⟩ (regs 0 + 1) =
            ⟨7, Function.update regs 0 0⟩ :=
          run_drain (P := pairNextFinish) (r := 0) (p := 6) (e := 7) rfl regs
        refine ⟨regs 0 + 4, fun m hm => ?_, ?_⟩
        · rcases (show m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ m ≤ regs 0 + 2) ∨ m = regs 0 + 3 by omega)
            with rfl | rfl | ⟨hm2, hm3⟩ | rfl
          · simp [pairNextFinish]
          · rw [run_one, step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl
              (by omega)]
            simp [pairNextFinish]
          · rw [show m = 2 + (m - 2) by omega, run_add, hpre,
              run_drain_partial (P := pairNextFinish) (r := 0) (p := 6) (e := 7) rfl _ (m - 2)
                (by omega)]
            simp [pairNextFinish]
          · rw [show regs 0 + 3 = 2 + (regs 0 + 1) by omega, run_add, hpre, hdrain]
            simp [pairNextFinish]
        · rw [show regs 0 + 4 = 2 + (regs 0 + 1) + 1 by omega, run_add, run_add, hpre, hdrain,
            run_one, step_inc (P := pairNextFinish) (p := 7) (a := 10) rfl,
            show pairNextFinish.length = 10 from rfl]
          refine congrArg _ (funext fun i => ?_)
          simp only [finishState, if_neg h2, if_neg h1, if_pos h3, Function.update_apply]
          split_ifs <;> simp_all
      ·
        have hpre : run pairNextFinish ⟨0, regs⟩ 2 =
            ⟨5, Function.update regs 3 (regs 3 - 1)⟩ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
            step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
            step_dec_pos (P := pairNextFinish) (p := 4) (a := 5) (b := 6) rfl h3]
        have hdrain : run pairNextFinish ⟨5, Function.update regs 3 (regs 3 - 1)⟩
            (regs 3 - 1 + 1) = ⟨7, Function.update regs 3 0⟩ := by
          have h := run_drain (P := pairNextFinish) (r := 3) (p := 5) (e := 7) rfl
            (Function.update regs 3 (regs 3 - 1))
          rwa [Function.update_self, Function.update_idem] at h
        refine ⟨regs 3 + 3, fun m hm => ?_, ?_⟩
        · rcases (show m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ m ≤ regs 3 + 1) ∨ m = regs 3 + 2 by omega)
            with rfl | rfl | ⟨hm2, hm3⟩ | rfl
          · simp [pairNextFinish]
          · rw [run_one, step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl
              (by omega)]
            simp [pairNextFinish]
          · rw [show m = 2 + (m - 2) by omega, run_add, hpre,
              run_drain_partial (P := pairNextFinish) (r := 3) (p := 5) (e := 7) rfl _ (m - 2)
                (by rw [Function.update_self]; omega)]
            simp [pairNextFinish]
          · rw [show regs 3 + 2 = 2 + (regs 3 - 1 + 1) by omega, run_add, hpre, hdrain]
            simp [pairNextFinish]
        · rw [show regs 3 + 3 = 2 + (regs 3 - 1 + 1) + 1 by omega, run_add, run_add, hpre,
            hdrain, run_one, step_inc (P := pairNextFinish) (p := 7) (a := 10) rfl,
            show pairNextFinish.length = 10 from rfl]
          refine congrArg _ (funext fun i => ?_)
          simp only [finishState, if_neg h2, if_neg h1, if_neg h3, Function.update_apply]
          split_ifs <;> simp_all
/-- One step along the pairing enumeration, on registers `0` and `1`. -/
def pairNextMachine : Program 5 := seq (compare 0 1 2 3 4) pairNextFinish
/-- **`pairNextMachine` realises `Nat.pairNext`.** Registers `0` and `1` become the components of
the successor pair; `2`, `3` and `4` come back at zero whatever they held.

The four `by_cases` fix which branch of `pairNext` applies *before* the register-by-register
comparison, rather than letting `split_ifs` enumerate the product of the two. That ordering is
not cosmetic: the other way round exhausts a million heartbeats. -/
theorem realises_pairNextMachine :
    Realises pairNextMachine fun regs i =>
      if i = 0 then (Nat.pairNext (regs 0, regs 1)).1
      else if i = 1 then (Nat.pairNext (regs 0, regs 1)).2
      else 0 := by
  refine ((realises_compare (a := 0) (b := 1) (lo := 2) (hi := 3) (tmp := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).seq realises_pairNextFinish).congr fun regs => ?_
  rw [finishState]
  simp only [Fin.reduceEq, if_true, if_false]
  by_cases h2 : 2 ≤ regs 1 - regs 0
  · rw [if_pos h2, show Nat.pairNext (regs 0, regs 1) = (regs 0 + 1, regs 1) by
      simp only [Nat.pairNext]
      rw [if_pos (show regs 0 < regs 1 by omega), if_pos (show regs 0 + 1 < regs 1 by omega)]]
    funext i
    fin_cases i <;> simp
    all_goals omega
  · rw [if_neg h2]
    by_cases h1 : regs 1 - regs 0 = 1
    · rw [if_pos h1, show Nat.pairNext (regs 0, regs 1) = (regs 0 + 1, 0) by
        simp only [Nat.pairNext]
        rw [if_pos (show regs 0 < regs 1 by omega), if_neg (show ¬ regs 0 + 1 < regs 1 by omega)]
        exact congrArg (fun x => (x, 0)) (by omega)]
      funext i
      fin_cases i <;> simp
      all_goals omega
    · rw [if_neg h1]
      by_cases h3 : regs 0 - regs 1 = 0
      · rw [if_pos h3, show Nat.pairNext (regs 0, regs 1) = (0, regs 0 + 1) by
          simp only [Nat.pairNext]
          rw [if_neg (show ¬ regs 0 < regs 1 by omega), if_pos (show regs 0 = regs 1 by omega)]]
        funext i
        fin_cases i <;> simp
        all_goals omega
      · rw [if_neg h3, show Nat.pairNext (regs 0, regs 1) = (regs 0, regs 1 + 1) by
          simp only [Nat.pairNext]
          rw [if_neg (show ¬ regs 0 < regs 1 by omega), if_neg (show ¬ regs 0 = regs 1 by omega)]]
        funext i
        fin_cases i <;> simp
        all_goals omega
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.CleanScratch
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
/-- The register file a clean machine is called with, and returns: the value in register `0` and
zero everywhere else. -/
def unaryConfig (k : ℕ) (x : ℕ) : Fin (k + 1) → ℕ := Function.update (fun _ => 0) 0 x
@[simp] theorem unaryConfig_zero (k x : ℕ) : unaryConfig k x 0 = x := by simp [unaryConfig]
theorem unaryConfig_of_ne {x : ℕ} {i : Fin (k + 1)} (h : i ≠ 0) : unaryConfig k x i = 0 := by
  simp [unaryConfig, h]
@[simp] theorem update_unaryConfig (k x y : ℕ) :
    Function.update (unaryConfig k x) 0 y = unaryConfig k y := by
  simp [unaryConfig, Function.update_idem]
/-- `P` computes `f` from a clean register file to a clean register file. -/
def CleanPartComputesUnary (P : Program (k + 1)) (f : ℕ →. ℕ) : Prop :=
  ∀ x : ℕ,
    (∀ y ∈ f x, ∃ n, (∀ m < n, (run P ⟨0, unaryConfig k x⟩ m).pc < P.length) ∧
        run P ⟨0, unaryConfig k x⟩ n = ⟨P.length, unaryConfig k y⟩) ∧
      (Halts P ⟨0, unaryConfig k x⟩ → (f x).Dom)
theorem CleanPartComputesUnary.exit {P : Program (k + 1)} {f} (h : CleanPartComputesUnary P f)
    {x y : ℕ} (hy : y ∈ f x) :
    ∃ n, (∀ m < n, (run P ⟨0, unaryConfig k x⟩ m).pc < P.length) ∧
      run P ⟨0, unaryConfig k x⟩ n = ⟨P.length, unaryConfig k y⟩ :=
  (h x).1 y hy
theorem CleanPartComputesUnary.dom {P : Program (k + 1)} {f} (h : CleanPartComputesUnary P f)
    {x : ℕ} (hh : Halts P ⟨0, unaryConfig k x⟩) : (f x).Dom :=
  (h x).2 hh
/-- Halting from a clean register file is convergence. As in `PartRealises`, only one direction
is taken as the definition; the other follows from the exit clause. -/
theorem CleanPartComputesUnary.halts_iff {P : Program (k + 1)} {f}
    (h : CleanPartComputesUnary P f) (x : ℕ) :
    Halts P ⟨0, unaryConfig k x⟩ ↔ (f x).Dom := by
  refine ⟨h.dom, fun hd => ?_⟩
  obtain ⟨n, _, hn⟩ := h.exit (Part.get_mem hd)
  exact ⟨n, by rw [hn]; exact Nat.le_refl _⟩
theorem CleanPartComputesUnary.congr {P : Program (k + 1)} {f g : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (hfg : ∀ x, f x = g x) : CleanPartComputesUnary P g := by
  intro x
  rw [← hfg]
  exact h x
/-- The framed contract is the stronger one: a machine that tolerates arbitrary scratch in
particular tolerates clean scratch. -/
theorem PartComputesUnary.toClean {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : PartComputesUnary P f) : CleanPartComputesUnary P f := by
  intro x
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · have hy' : y ∈ f (unaryConfig k x 0) := by simpa using hy
    obtain ⟨n, hin, hex⟩ := h.exit (regs := unaryConfig k x)
      (Part.mem_map (fun z => Function.update (unaryConfig k x) 0 z) hy')
    exact ⟨n, hin, by rw [hex]; simp⟩
  · have hd : (f (unaryConfig k x 0)).Dom := h.dom hh
    simpa using hd
/-- Clean contracts compose, by the same splicing argument as `PartRealises.append`. -/
theorem CleanPartComputesUnary.comp {P Q : Program (k + 1)} {inner outer : ℕ →. ℕ}
    (hP : CleanPartComputesUnary P inner) (hQ : CleanPartComputesUnary Q outer) :
    CleanPartComputesUnary (P ++ shiftJumps P.length Q) fun x => inner x >>= outer := by
  intro x
  refine ⟨fun z hz => ?_, fun hh => ?_⟩
  · obtain ⟨y, hy, hz'⟩ := Part.mem_bind_iff.mp hz
    obtain ⟨nP, hPin, hPex⟩ := hP.exit hy
    obtain ⟨nQ, hQin, hQex⟩ := hQ.exit hz'
    exact ⟨nP + nQ, join_exit hPin hPex hQin hQex⟩
  · have hPd : (inner x).Dom := hP.dom (halts_prefix_of_halts_append hh)
    have hy : (inner x).get hPd ∈ inner x := Part.get_mem hPd
    obtain ⟨nP, hPin, hPex⟩ := hP.exit hy
    obtain ⟨N, hN⟩ := hh
    have hNge : nP ≤ N := by
      by_contra hlt
      rw [run_append_of_lt fun j hj => hPin j (Nat.lt_trans hj (Nat.not_le.mp hlt))] at hN
      exact absurd hN (Nat.not_le.mpr (Nat.lt_of_lt_of_le (hPin N (Nat.not_le.mp hlt)) (by simp)))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hNge
    rw [run_join hPin hPex j] at hN
    have hQh : Halts Q ⟨0, unaryConfig k ((inner x).get hPd)⟩ := by
      refine ⟨j, ?_⟩
      have hle : (P ++ shiftJumps P.length Q).length
          ≤ (run Q ⟨0, unaryConfig k ((inner x).get hPd)⟩ j).pc + P.length := hN
      rw [length_append_shiftJumps] at hle
      exact show Q.length ≤ (run Q ⟨0, unaryConfig k ((inner x).get hPd)⟩ j).pc by omega
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind hy (Part.get_mem (hQ.dom hQh))⟩
/-- **Calling a clean machine from a wider register file.**

The caller picks the injection, seeds `σ 0` with the input and zeroes the rest of the image. On
return the image holds the output in `σ 0` and zeros elsewhere, and every register outside the
image is exactly as it was — so the caller may keep controller state there and the callee cannot
disturb it. -/
theorem CleanPartComputesUnary.call {k' : ℕ} {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) {σ : Fin (k + 1) → Fin (k' + 1)} (hσ : Function.Injective σ)
    {regs : Fin (k' + 1) → ℕ} {x : ℕ} (hx : regs (σ 0) = x)
    (hclean : ∀ i, i ≠ 0 → regs (σ i) = 0) :
    (∀ y ∈ f x, ∃ n out,
        (∀ m < n, (run (renameRegs σ P) ⟨0, regs⟩ m).pc < (renameRegs σ P).length) ∧
        run (renameRegs σ P) ⟨0, regs⟩ n = ⟨(renameRegs σ P).length, out⟩ ∧
        out (σ 0) = y ∧ (∀ i, i ≠ 0 → out (σ i) = 0) ∧
        ∀ r, (∀ i, r ≠ σ i) → out r = regs r) ∧
      (Halts (renameRegs σ P) ⟨0, regs⟩ → (f x).Dom) := by
  have hcomp : regs ∘ σ = unaryConfig k x := by
    funext i
    by_cases hi : i = 0
    · subst hi; simpa using hx
    · simpa [unaryConfig_of_ne hi] using hclean i hi
  have hren : Renamed σ ⟨0, unaryConfig k x⟩ ⟨0, regs⟩ := ⟨rfl, fun i => congrFun hcomp i⟩
  refine ⟨fun y hy => ?_, fun hh => h.dom ((halts_renameRegs_iff hσ hren).mp hh)⟩
  obtain ⟨n, hin, hex⟩ := h.exit hy
  have hexr : (run P ⟨0, unaryConfig k x⟩ n).regs = unaryConfig k y := by rw [hex]
  refine ⟨n, (run (renameRegs σ P) ⟨0, regs⟩ n).regs, fun m hm => ?_, ?_, ?_, fun i hi => ?_,
    fun r hr => ?_⟩
  · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
    exact hin m hm
  · have hpc : (run (renameRegs σ P) ⟨0, regs⟩ n).pc = (renameRegs σ P).length := by
      rw [(hren.run (P := P) hσ n).pc, hex, length_renameRegs]
    rw [← hpc]
  · rw [(hren.run (P := P) hσ n).regs 0, hexr, unaryConfig_zero]
  · rw [(hren.run (P := P) hσ n).regs i, hexr, unaryConfig_of_ne hi]
  · exact regs_run_renameRegs_of_ne hr n
/-- The register file after calling a clean machine through `σ` and getting `y`: the block along
`σ` holds `unaryConfig _ y`, and everything outside it is untouched. -/
noncomputable def callState {k k' : ℕ} (σ : Fin (k + 1) → Fin (k' + 1))
    (regs : Fin (k' + 1) → ℕ) (y : ℕ) : Fin (k' + 1) → ℕ :=
  Function.extend σ (unaryConfig k y) regs
variable {k' : ℕ} {σ : Fin (k + 1) → Fin (k' + 1)}
@[simp] theorem callState_apply (hσ : Function.Injective σ) (regs : Fin (k' + 1) → ℕ) (y : ℕ)
    (i : Fin (k + 1)) : callState σ regs y (σ i) = unaryConfig k y i :=
  hσ.extend_apply _ _ _
theorem callState_of_not_mem (regs : Fin (k' + 1) → ℕ) (y : ℕ) {r : Fin (k' + 1)}
    (hr : ∀ i, r ≠ σ i) : callState σ regs y r = regs r :=
  Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact hr i rfl)
/-- **The exit of a call, as one register file.** -/
theorem CleanPartComputesUnary.call_exit {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (hσ : Function.Injective σ) {regs : Fin (k' + 1) → ℕ}
    {x : ℕ} (hx : regs (σ 0) = x) (hclean : ∀ i, i ≠ 0 → regs (σ i) = 0) {y : ℕ}
    (hy : y ∈ f x) :
    ∃ n, (∀ m < n, (run (renameRegs σ P) ⟨0, regs⟩ m).pc < (renameRegs σ P).length) ∧
      run (renameRegs σ P) ⟨0, regs⟩ n =
        ⟨(renameRegs σ P).length, callState σ regs y⟩ := by
  classical
  obtain ⟨n, out, hin, hex, h0, hne, hoff⟩ := (h.call hσ hx hclean).1 y hy
  refine ⟨n, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  by_cases hrng : ∃ i, r = σ i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply hσ]
    by_cases hi : i = 0
    · subst hi; rw [h0, unaryConfig_zero]
    · rw [hne i hi, unaryConfig_of_ne hi]
  · push Not at hrng
    rw [callState_of_not_mem regs y hrng, hoff r hrng]
/-- **Halting of a call.** -/
theorem CleanPartComputesUnary.call_halts_iff {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (hσ : Function.Injective σ) {regs : Fin (k' + 1) → ℕ}
    {x : ℕ} (hx : regs (σ 0) = x) (hclean : ∀ i, i ≠ 0 → regs (σ i) = 0) :
    Halts (renameRegs σ P) ⟨0, regs⟩ ↔ (f x).Dom := by
  refine ⟨(h.call hσ hx hclean).2, fun hd => ?_⟩
  obtain ⟨n, _, hn⟩ := h.call_exit hσ hx hclean (Part.get_mem hd)
  exact ⟨n, by rw [hn]; exact Nat.le_refl _⟩
/-- `P` takes the clean configuration for `x` to the clean configuration for `y`, exactly. -/
def Accepts (P : Program (k + 1)) (x y : ℕ) : Prop :=
  ∃ n, (∀ m < n, (run P ⟨0, unaryConfig k x⟩ m).pc < P.length) ∧
    run P ⟨0, unaryConfig k x⟩ n = ⟨P.length, unaryConfig k y⟩
theorem CleanPartComputesUnary.accepts_iff {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (x y : ℕ) : Accepts P x y ↔ y ∈ f x := by
  constructor
  · rintro ⟨n, hin, hex⟩
    have hdom : (f x).Dom := h.dom ⟨n, by rw [hex]; exact Nat.le_refl _⟩
    obtain ⟨n', hin', hex'⟩ := h.exit (Part.get_mem hdom)
    obtain ⟨-, hoo⟩ := exit_unique hin hex hin' hex'
    have hy : y = (f x).get hdom := by simpa using congrFun hoo 0
    rw [hy]
    exact Part.get_mem hdom
  · intro hy
    exact h.exit hy
/-- **Width lifting for the clean contract.** The clean analogue of
`PartComputesUnary.renameRegs`, and a direct consequence of `call`. Named `widen` rather than
`renameRegs` because a theorem in the `CleanPartComputesUnary` namespace shadows the top-level
`renameRegs` inside every other theorem in that namespace: it is what lets two machines
obtained independently be brought to a common width before composing. -/
theorem CleanPartComputesUnary.widen {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) {σ : Fin (k + 1) → Fin (k' + 1)}
    (hσ : Function.Injective σ) (hσ0 : σ 0 = 0) :
    CleanPartComputesUnary (RegisterMachine.renameRegs σ P) f := by
  classical
  have hne : ∀ i, i ≠ 0 → σ i ≠ 0 := fun i hi hc => hi (hσ (hc.trans hσ0.symm))
  intro x
  have hx : unaryConfig k' x (σ 0) = x := by rw [hσ0, unaryConfig_zero]
  have hcl : ∀ i, i ≠ 0 → unaryConfig k' x (σ i) = 0 := fun i hi =>
    unaryConfig_of_ne (hne i hi)
  refine ⟨fun y hy => ?_, fun hh => (h.call_halts_iff hσ hx hcl).mp hh⟩
  obtain ⟨n, hin, hex⟩ := h.call_exit hσ hx hcl hy
  refine ⟨n, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  by_cases hrng : ∃ i, r = σ i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply hσ]
    by_cases hi : i = 0
    · subst hi; rw [hσ0, unaryConfig_zero, unaryConfig_zero]
    · rw [unaryConfig_of_ne hi, unaryConfig_of_ne (hne i hi)]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng,
      unaryConfig_of_ne (by rintro rfl; exact hrng 0 hσ0.symm),
      unaryConfig_of_ne (by rintro rfl; exact hrng 0 hσ0.symm)]
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.RegisterMachineUnpair
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
/-- `pairNextMachine` moved off register `0`, which the loop keeps for its counter. -/
def unpairBody : Program 6 := renameRegs Fin.succ pairNextMachine
theorem realises_unpairBody : Realises unpairBody fun regs i =>
    if i = 0 then regs 0
    else if i = 1 then (Nat.pairNext (regs 1, regs 2)).1
    else if i = 2 then (Nat.pairNext (regs 1, regs 2)).2
    else 0 := by
  refine realises_pairNextMachine.renameRegs (Fin.succ_injective 5) ?_ ?_
  · intro regs i
    fin_cases i <;> simp
  · intro regs r hr
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
    · simp
    · exact absurd rfl (hr i)
/-- Count down, advancing the candidate pair each turn. -/
def unpairLoop : Program 6 :=
  [Instr.dec 0 1 (unpairBody.length + 2)] ++ shiftJumps 1 unpairBody ++ [Instr.dec 5 0 0]
theorem length_unpairLoop : unpairLoop.length = unpairBody.length + 2 := by
  simp [unpairLoop]
/-- One turn: decrement the counter, advance the pair, jump back. -/
theorem run_turn (R : Fin 6 → ℕ) (hR : R 0 ≠ 0) :
    ∃ n, (∀ m < n, (run unpairLoop ⟨0, R⟩ m).pc < unpairLoop.length) ∧
      run unpairLoop ⟨0, R⟩ n = ⟨0, fun i => if i = 0 then R 0 - 1
        else if i = 1 then (Nat.pairNext (R 1, R 2)).1
        else if i = 2 then (Nat.pairNext (R 1, R 2)).2 else 0⟩ := by
  set R1 := Function.update R 0 (R 0 - 1) with hR1
  have hstep : step unpairLoop ⟨0, R⟩ = ⟨1, R1⟩ :=
    step_dec_pos (P := unpairLoop) (p := 0) (a := 1) (b := unpairBody.length + 2) rfl hR
  obtain ⟨nb, hbin, hbex⟩ := realises_unpairBody R1
  have hmid : ∀ m ≤ nb, run unpairLoop ⟨1, R1⟩ m =
      ⟨(run unpairBody ⟨0, R1⟩ m).pc + 1, (run unpairBody ⟨0, R1⟩ m).regs⟩ := fun m hm =>
    run_middle (A := [Instr.dec 0 1 (unpairBody.length + 2)]) (C := [Instr.dec 5 0 0])
      hbin m hm
  have hbody : run unpairLoop ⟨1, R1⟩ nb =
      ⟨unpairBody.length + 1, fun i => if i = 0 then R1 0
        else if i = 1 then (Nat.pairNext (R1 1, R1 2)).1
        else if i = 2 then (Nat.pairNext (R1 1, R1 2)).2 else 0⟩ := by
    rw [hmid nb (Nat.le_refl _), hbex]
  refine ⟨nb + 2, fun m hm => ?_, ?_⟩
  · rcases (show m = 0 ∨ (1 ≤ m ∧ m ≤ nb) ∨ m = nb + 1 by omega) with rfl | ⟨hm1, hm2⟩ | rfl
    · rw [length_unpairLoop]; simp
    · rw [show m = 1 + (m - 1) by omega, run_add, run_one, hstep, hmid (m - 1) (by omega),
        length_unpairLoop]
      have := hbin (m - 1) (by omega)
      exact show (run unpairBody ⟨0, R1⟩ (m - 1)).pc + 1 < unpairBody.length + 2 by omega
    · rw [show nb + 1 = 1 + nb by omega, run_add, run_one, hstep, hbody, length_unpairLoop]
      exact show unpairBody.length + 1 < unpairBody.length + 2 by omega
  · have hidx : unpairLoop[unpairBody.length + 1]? = some (Instr.dec 5 0 0) := by
      rw [unpairLoop, List.getElem?_append_right (by simp)]
      simp
    have hzero : (fun i : Fin 6 => if i = 0 then R1 0
        else if i = 1 then (Nat.pairNext (R1 1, R1 2)).1
        else if i = 2 then (Nat.pairNext (R1 1, R1 2)).2 else 0) 5 = 0 := by
      simp only [Fin.reduceEq, if_false]
    rw [show nb + 2 = 1 + nb + 1 by omega, run_add, run_add, run_one, run_one, hstep, hbody,
      step_dec_zero (P := unpairLoop) (p := unpairBody.length + 1) (a := 0) (b := 0) hidx hzero]
    refine congrArg _ (funext fun i => ?_)
    simp only [hR1, Function.update_apply]
    split_ifs <;> simp_all
/-- The register file after `q` turns, from the clean input configuration. `Nat.pairNext^[q]`
stays opaque here on purpose. -/
def loopState (n q : ℕ) : Fin 6 → ℕ :=
  fun i => if i = 0 then n - q
    else if i = 1 then (Nat.pairNext^[q] (0, 0)).1
    else if i = 2 then (Nat.pairNext^[q] (0, 0)).2 else 0
theorem run_loop (n : ℕ) : ∀ q ≤ n, ∃ steps,
    (∀ m < steps, (run unpairLoop ⟨0, unaryConfig 5 n⟩ m).pc < unpairLoop.length) ∧
      run unpairLoop ⟨0, unaryConfig 5 n⟩ steps = ⟨0, loopState n q⟩ := by
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    refine congrArg _ (funext fun i => ?_)
    simp only [loopState, unaryConfig, Function.update_apply, Function.iterate_zero_apply]
    split_ifs <;> simp_all
  | succ q ih =>
    intro hq
    obtain ⟨steps, hin, hex⟩ := ih (by omega)
    have hne : loopState n q 0 ≠ 0 := by simp [loopState]; omega
    obtain ⟨nt, htin, htex⟩ := run_turn (loopState n q) hne
    refine ⟨steps + nt, (run_segment_trans hin hex htin htex).1, ?_⟩
    · rw [(run_segment_trans hin hex htin htex).2]
      have hiter : Nat.pairNext^[q + 1] (0, 0) = Nat.pairNext (Nat.pairNext^[q] (0, 0)) :=
        Function.iterate_succ_apply' _ _ _
      refine congrArg _ (funext fun i => ?_)
      simp only [loopState, hiter, Fin.reduceEq, if_true, if_false, Prod.mk.eta]
      split_ifs <;> simp_all
      all_goals omega
/-- **The counted loop computes `Nat.unpair`.** From the clean input configuration it exits with
the two components in registers `1` and `2` and everything else at zero.

`Nat.iterate_pairNext` is used exactly here, at `q = n`, and nowhere inside the induction. -/
theorem run_unpairLoop (n : ℕ) : ∃ steps,
    (∀ m < steps, (run unpairLoop ⟨0, unaryConfig 5 n⟩ m).pc < unpairLoop.length) ∧
      run unpairLoop ⟨0, unaryConfig 5 n⟩ steps =
        ⟨unpairLoop.length, fun i => if i = 1 then (Nat.unpair n).1
          else if i = 2 then (Nat.unpair n).2 else 0⟩ := by
  obtain ⟨steps, hin, hex⟩ := run_loop n n (Nat.le_refl _)
  have hz : loopState n n 0 = 0 := by simp [loopState]
  refine ⟨steps + 1, fun m hm => ?_, ?_⟩
  · rcases (show m < steps ∨ m = steps by omega) with h | rfl
    · exact hin m h
    · rw [hex, length_unpairLoop]
      exact show 0 < unpairBody.length + 2 by omega
  · rw [run_add, hex, run_one,
      step_dec_zero (P := unpairLoop) (p := 0) (a := 1) (b := unpairBody.length + 2) rfl hz,
      length_unpairLoop]
    refine congrArg _ (funext fun i => ?_)
    simp only [loopState, Nat.iterate_pairNext]
    split_ifs <;> simp_all
/-- `Nat.Partrec.Code.left`. -/
def leftMachine : Program 6 := seq unpairLoop (seq (move 1 0) (clear 2))
/-- `Nat.Partrec.Code.right`. -/
def rightMachine : Program 6 := seq unpairLoop (seq (move 2 0) (clear 1))
theorem cleanPartComputesUnary_leftMachine :
    CleanPartComputesUnary leftMachine fun n => Part.some (Nat.unpair n).1 := by
  intro n
  refine ⟨fun y hy => ?_, fun _ => trivial⟩
  obtain rfl : y = (Nat.unpair n).1 := by simpa using hy
  obtain ⟨s1, h1in, h1ex⟩ := run_unpairLoop n
  obtain ⟨s2, h2in, h2ex⟩ := ((realises_move (show (1 : Fin 6) ≠ 0 by decide)).seq
    (realises_clear 2)) (fun i => if i = 1 then (Nat.unpair n).1
      else if i = 2 then (Nat.unpair n).2 else 0)
  refine ⟨s1 + s2, join_exit h1in h1ex h2in ?_⟩
  rw [h2ex]
  refine congrArg _ (funext fun i => ?_)
  simp only [unaryConfig, Function.update_apply, Fin.reduceEq, if_true, if_false]
  split_ifs <;> simp_all
theorem cleanPartComputesUnary_rightMachine :
    CleanPartComputesUnary rightMachine fun n => Part.some (Nat.unpair n).2 := by
  intro n
  refine ⟨fun y hy => ?_, fun _ => trivial⟩
  obtain rfl : y = (Nat.unpair n).2 := by simpa using hy
  obtain ⟨s1, h1in, h1ex⟩ := run_unpairLoop n
  obtain ⟨s2, h2in, h2ex⟩ := ((realises_move (show (2 : Fin 6) ≠ 0 by decide)).seq
    (realises_clear 1)) (fun i => if i = 1 then (Nat.unpair n).1
      else if i = 2 then (Nat.unpair n).2 else 0)
  refine ⟨s1 + s2, join_exit h1in h1ex h2in ?_⟩
  rw [h2ex]
  refine congrArg _ (funext fun i => ?_)
  simp only [unaryConfig, Function.update_apply, Fin.reduceEq, if_true, if_false]
  split_ifs <;> simp_all
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.RegisterMachinePair
section
namespace Hilbert10
namespace RegisterMachine
/-- Add the coordinatewise distance from `(3, 4)` to `(0, 1)` into register `5`. -/
def measure : Program 9 :=
  seq (compare 3 0 6 7 8)
    (seq (move 6 5) (seq (move 7 5)
      (seq (compare 4 1 6 7 8) (seq (move 6 5) (move 7 5)))))
theorem realises_measure : Realises measure fun regs i =>
    if i = 5 then regs 5 + ((regs 0 - regs 3) + (regs 3 - regs 0))
        + ((regs 1 - regs 4) + (regs 4 - regs 1))
      else if i = 6 then 0 else if i = 7 then 0 else if i = 8 then 0 else regs i := by
  refine (((realises_compare (a := 3) (b := 0) (lo := 6) (hi := 7) (tmp := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).seq
      ((realises_move (show (6 : Fin 9) ≠ 5 by decide)).seq
        ((realises_move (show (7 : Fin 9) ≠ 5 by decide)).seq
          ((realises_compare (a := 4) (b := 1) (lo := 6) (hi := 7) (tmp := 8)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).seq
              ((realises_move (show (6 : Fin 9) ≠ 5 by decide)).seq
                (realises_move (show (7 : Fin 9) ≠ 5 by decide))))))).congr fun regs => ?_)
  funext i
  fin_cases i <;> simp
  all_goals omega
/-- Where `pairNextMachine`'s five registers go: the candidate pair and the top three scratch
registers. The accumulator, register `5`, is deliberately outside the block. -/
def pairAdvanceIdx (i : Fin 5) : Fin 9 :=
  if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 6 else if i = 3 then 7 else 8
def pairAdvance : Program 9 := renameRegs pairAdvanceIdx pairNextMachine
theorem realises_pairAdvance : Realises pairAdvance fun regs i =>
    if i = 3 then (Nat.pairNext (regs 3, regs 4)).1
    else if i = 4 then (Nat.pairNext (regs 3, regs 4)).2
    else if i = 6 then 0 else if i = 7 then 0 else if i = 8 then 0 else regs i := by
  refine realises_pairNextMachine.renameRegs
    (show Function.Injective pairAdvanceIdx by decide) ?_ ?_
  · intro regs i
    fin_cases i <;> simp [pairAdvanceIdx]
  · intro regs r hr
    have h3 : r ≠ 3 := by simpa [pairAdvanceIdx] using hr 0
    have h4 : r ≠ 4 := by simpa [pairAdvanceIdx] using hr 1
    have h6 : r ≠ 6 := by simpa [pairAdvanceIdx] using hr 2
    have h7 : r ≠ 7 := by simpa [pairAdvanceIdx] using hr 3
    have h8 : r ≠ 8 := by simpa [pairAdvanceIdx] using hr 4
    simp [h3, h4, h6, h7, h8]
def pairState (a b q : ℕ) : Fin 9 → ℕ :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then q
    else if i = 3 then (Nat.pairNext^[q] (0, 0)).1
    else if i = 4 then (Nat.pairNext^[q] (0, 0)).2 else 0
/-- The measurement, then the branch on its result. -/
def pairPre : Program 9 :=
  measure ++ [Instr.dec 5 (measure.length + 1) (measure.length + pairAdvance.length + 3),
              Instr.dec 5 (measure.length + 1) (measure.length + 2)]
/-- Walk the enumeration, counting, until the candidate is the target. -/
def pairLoop : Program 9 := pairPre ++ shiftJumps pairPre.length pairAdvance ++ [Instr.inc 2 0]
theorem length_pairPre : pairPre.length = measure.length + 2 := by simp [pairPre]
theorem length_pairLoop : pairLoop.length = measure.length + pairAdvance.length + 3 := by
  simp [pairLoop, pairPre]
  omega
theorem getElem?_test : pairLoop[measure.length]? =
    some (Instr.dec 5 (measure.length + 1) (measure.length + pairAdvance.length + 3)) := by
  rw [pairLoop, List.getElem?_append_left (by simp [length_pairPre]; omega),
    List.getElem?_append_left (by rw [length_pairPre]; omega), pairPre,
    List.getElem?_append_right (Nat.le_refl _)]
  simp
theorem getElem?_drain : pairLoop[measure.length + 1]? =
    some (Instr.dec 5 (measure.length + 1) (measure.length + 2)) := by
  rw [pairLoop, List.getElem?_append_left (by simp [length_pairPre]; omega),
    List.getElem?_append_left (by rw [length_pairPre]; omega), pairPre,
    List.getElem?_append_right (by simp)]
  simp
theorem getElem?_inc :
    pairLoop[measure.length + pairAdvance.length + 2]? = some (Instr.inc 2 0) := by
  rw [pairLoop, List.getElem?_append_right (by simp [length_pairPre]; omega)]
  simp only [List.length_append, length_pairPre, length_shiftJumps]
  rw [show measure.length + pairAdvance.length + 2 -
    (measure.length + 2 + pairAdvance.length) = 0 by omega]
  rfl
theorem pairLoop_eq :
    pairLoop = measure ++ ([Instr.dec 5 (measure.length + 1)
        (measure.length + pairAdvance.length + 3),
      Instr.dec 5 (measure.length + 1) (measure.length + 2)]
      ++ shiftJumps pairPre.length pairAdvance ++ [Instr.inc 2 0]) := by
  simp [pairLoop, pairPre]
theorem run_measure_seg {R : Fin 9 → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run measure ⟨0, R⟩ m).pc < measure.length) (m : ℕ) (hm : m ≤ n) :
    run pairLoop ⟨0, R⟩ m = run measure ⟨0, R⟩ m := by
  rw [pairLoop_eq, run_append_of_lt (fun j hj => hin j (by omega))]
/-- The measurement, inside the loop, from a header state. `q` is kept abstract throughout: the
terminal turn instantiates it to `Nat.pair a b` only at the very end, since substituting it early
makes every subterm large enough to defeat `split_ifs`. -/
theorem run_measure_header (a b q : ℕ) :
    ∃ nm, (∀ m < nm, (run pairLoop ⟨0, pairState a b q⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b q⟩ nm = ⟨measure.length, fun i =>
        if i = 5 then ((a - (Nat.pairNext^[q] (0, 0)).1) + ((Nat.pairNext^[q] (0, 0)).1 - a))
          + ((b - (Nat.pairNext^[q] (0, 0)).2) + ((Nat.pairNext^[q] (0, 0)).2 - b))
        else pairState a b q i⟩ := by
  obtain ⟨nm, hmin, hmex⟩ := realises_measure (pairState a b q)
  refine ⟨nm, fun m hm => ?_, ?_⟩
  · rw [run_measure_seg hmin m (Nat.le_of_lt hm), length_pairLoop]
    have := hmin m hm
    omega
  · rw [run_measure_seg hmin nm (Nat.le_refl _), hmex]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [pairState]
/-- The terminal turn: the candidate is the target, so the branch exits. -/
theorem run_turn_eq (a b q : ℕ) (hcand : Nat.pairNext^[q] (0, 0) = (a, b)) :
    ∃ n, (∀ m < n, (run pairLoop ⟨0, pairState a b q⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b q⟩ n = ⟨pairLoop.length, pairState a b q⟩ := by
  obtain ⟨nm, h1in, h1ex⟩ := run_measure_header a b q
  have hfix : (fun i : Fin 9 =>
      if i = 5 then ((a - (Nat.pairNext^[q] (0, 0)).1) + ((Nat.pairNext^[q] (0, 0)).1 - a))
        + ((b - (Nat.pairNext^[q] (0, 0)).2) + ((Nat.pairNext^[q] (0, 0)).2 - b))
      else pairState a b q i) = pairState a b q := by
    funext i
    rw [hcand]
    by_cases h : i = 5
    · subst h; simp [pairState]
    · rw [if_neg h]
  rw [hfix] at h1ex
  have hzero : pairState a b q 5 = 0 := by simp [pairState]
  have h2ex : run pairLoop ⟨measure.length, pairState a b q⟩ 1 =
      ⟨pairLoop.length, pairState a b q⟩ := by
    rw [run_one, step_dec_zero getElem?_test hzero, length_pairLoop]
  exact ⟨nm + 1, run_segment_trans h1in h1ex (fun m hm => by
    rw [show m = 0 by omega, run_zero, length_pairLoop]
    exact show measure.length < measure.length + pairAdvance.length + 3 by omega) h2ex⟩
theorem run_advance_seg {R : Fin 9 → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run pairAdvance ⟨0, R⟩ m).pc < pairAdvance.length) (m : ℕ) (hm : m ≤ n) :
    run pairLoop ⟨0 + pairPre.length, R⟩ m =
      ⟨(run pairAdvance ⟨0, R⟩ m).pc + pairPre.length, (run pairAdvance ⟨0, R⟩ m).regs⟩ :=
  run_middle (A := pairPre) (C := [Instr.inc 2 0]) hin m hm
/-- An ordinary turn: the candidate is not the target, so the loop drains the distance, advances
the enumeration, counts, and jumps back. -/
theorem run_turn_ne (a b q : ℕ) (hne : Nat.pairNext^[q] (0, 0) ≠ (a, b)) :
    ∃ n, (∀ m < n, (run pairLoop ⟨0, pairState a b q⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b q⟩ n = ⟨0, pairState a b (q + 1)⟩ := by
  obtain ⟨nm, h1in, h1ex⟩ := run_measure_header a b q
  have hLp : pairLoop.length = measure.length + pairAdvance.length + 3 := length_pairLoop
  have hpre : (0 : ℕ) + pairPre.length = measure.length + 2 := by
    rw [Nat.zero_add, length_pairPre]
  set Rm : Fin 9 → ℕ := fun i =>
    if i = 5 then ((a - (Nat.pairNext^[q] (0, 0)).1) + ((Nat.pairNext^[q] (0, 0)).1 - a))
      + ((b - (Nat.pairNext^[q] (0, 0)).2) + ((Nat.pairNext^[q] (0, 0)).2 - b))
    else pairState a b q i with hRm
  have hd : Rm 5 ≠ 0 := by
    simp only [hRm, if_pos rfl]
    intro h0
    exact hne (Prod.ext_iff.mpr ⟨by omega, by omega⟩)
  have h2ex : run pairLoop ⟨measure.length, Rm⟩ 1 =
      ⟨measure.length + 1, Function.update Rm 5 (Rm 5 - 1)⟩ := by
    rw [run_one, step_dec_pos getElem?_test hd]
  have h3ex : run pairLoop ⟨measure.length + 1, Function.update Rm 5 (Rm 5 - 1)⟩ (Rm 5) =
      ⟨measure.length + 2, Function.update Rm 5 0⟩ := by
    have h := run_drain getElem?_drain (Function.update Rm 5 (Rm 5 - 1))
    rw [Function.update_self, Function.update_idem] at h
    rw [show Rm 5 = Rm 5 - 1 + 1 by omega]
    exact h
  obtain ⟨na, hain, haex⟩ := realises_pairAdvance (Function.update Rm 5 0)
  set Ra : Fin 9 → ℕ := fun i =>
    if i = 3 then (Nat.pairNext (Function.update Rm 5 0 3, Function.update Rm 5 0 4)).1
    else if i = 4 then (Nat.pairNext (Function.update Rm 5 0 3, Function.update Rm 5 0 4)).2
    else if i = 6 then 0 else if i = 7 then 0 else if i = 8 then 0
    else Function.update Rm 5 0 i with hRa
  have h4ex : run pairLoop ⟨measure.length + 2, Function.update Rm 5 0⟩ na =
      ⟨pairAdvance.length + pairPre.length, Ra⟩ := by
    rw [← hpre, run_advance_seg hain na (Nat.le_refl _), haex]
  have h5ex : run pairLoop ⟨pairAdvance.length + pairPre.length, Ra⟩ 1 =
      ⟨0, pairState a b (q + 1)⟩ := by
    rw [show pairAdvance.length + pairPre.length = measure.length + pairAdvance.length + 2 by
      rw [length_pairPre]; omega, run_one, step_inc getElem?_inc]
    have hiter : Nat.pairNext^[q + 1] (0, 0) = Nat.pairNext (Nat.pairNext^[q] (0, 0)) :=
      Function.iterate_succ_apply' _ _ _
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;>
      simp [hRa, hRm, pairState, hiter, Function.update_apply, Prod.mk.eta]
  have i2 : ∀ m < 1, (run pairLoop ⟨measure.length, Rm⟩ m).pc < pairLoop.length := by
    intro m hm
    rw [show m = 0 by omega, run_zero, hLp]
    exact show measure.length < measure.length + pairAdvance.length + 3 by omega
  have i3 : ∀ m < Rm 5, (run pairLoop ⟨measure.length + 1,
      Function.update Rm 5 (Rm 5 - 1)⟩ m).pc < pairLoop.length := by
    intro m hm
    rw [run_drain_partial getElem?_drain (Function.update Rm 5 (Rm 5 - 1)) m
      (by rw [Function.update_self]; omega), hLp]
    exact show measure.length + 1 < measure.length + pairAdvance.length + 3 by omega
  have i4 : ∀ m < na, (run pairLoop ⟨measure.length + 2, Function.update Rm 5 0⟩ m).pc <
      pairLoop.length := by
    intro m hm
    rw [← hpre, run_advance_seg hain m (Nat.le_of_lt hm), hLp, length_pairPre]
    have := hain m hm
    exact show (run pairAdvance ⟨0, Function.update Rm 5 0⟩ m).pc + (measure.length + 2) <
      measure.length + pairAdvance.length + 3 by omega
  have i5 : ∀ m < 1, (run pairLoop ⟨pairAdvance.length + pairPre.length, Ra⟩ m).pc <
      pairLoop.length := by
    intro m hm
    rw [show m = 0 by omega, run_zero, hLp, length_pairPre]
    exact show pairAdvance.length + (measure.length + 2) <
      measure.length + pairAdvance.length + 3 by omega
  obtain ⟨j2in, j2ex⟩ := run_segment_trans i4 h4ex i5 h5ex
  obtain ⟨j3in, j3ex⟩ := run_segment_trans i3 h3ex j2in j2ex
  obtain ⟨j4in, j4ex⟩ := run_segment_trans i2 h2ex j3in j3ex
  exact ⟨nm + (1 + (Rm 5 + (na + 1))), run_segment_trans h1in h1ex j4in j4ex⟩
theorem run_loop_to (a b : ℕ) : ∀ q ≤ Nat.pair a b, ∃ n,
    (∀ m < n, (run pairLoop ⟨0, pairState a b 0⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b 0⟩ n = ⟨0, pairState a b q⟩ := by
  intro q
  induction q with
  | zero => intro _; exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), rfl⟩
  | succ q ih =>
    intro hq
    obtain ⟨n, hin, hex⟩ := ih (by omega)
    obtain ⟨nt, htin, htex⟩ := run_turn_ne a b q (Nat.iterate_pairNext_ne_of_lt (by omega))
    exact ⟨n + nt, run_segment_trans hin hex htin htex⟩
/-- **The loop terminates, after exactly `Nat.pair a b` turns.** `Nat.iterate_pairNext_ne_of_lt`
rules out an earlier match and `Nat.iterate_pairNext_pair` supplies the terminal one. -/
theorem run_pairLoop (a b : ℕ) : ∃ n,
    (∀ m < n, (run pairLoop ⟨0, pairState a b 0⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b 0⟩ n =
        ⟨pairLoop.length, pairState a b (Nat.pair a b)⟩ := by
  obtain ⟨n, hin, hex⟩ := run_loop_to a b (Nat.pair a b) (Nat.le_refl _)
  obtain ⟨nt, htin, htex⟩ := run_turn_eq a b (Nat.pair a b) (Nat.iterate_pairNext_pair a b)
  exact ⟨n + nt, run_segment_trans hin hex htin htex⟩
/-- Clear everything but the two targets. -/
def pairPrologue : Program 9 :=
  seq (clear 2) (seq (clear 3) (seq (clear 4) (seq (clear 5) (seq (clear 6)
    (seq (clear 7) (clear 8))))))
/-- Clear the candidate the loop matched on. -/
def pairEpilogue : Program 9 := seq (clear 3) (clear 4)
/-- `Nat.pair` on registers `0` and `1`, with the answer in register `2`. -/
def pairMachine : Program 9 := seq pairPrologue (seq pairLoop pairEpilogue)
theorem realises_pairPrologue : Realises pairPrologue fun regs i =>
    if i = 0 then regs 0 else if i = 1 then regs 1 else 0 := by
  refine (((realises_clear 2).seq ((realises_clear 3).seq ((realises_clear 4).seq
    ((realises_clear 5).seq ((realises_clear 6).seq
      ((realises_clear 7).seq (realises_clear 8))))))).congr fun regs => ?_)
  funext i
  fin_cases i <;> simp
theorem realises_pairEpilogue : Realises pairEpilogue fun regs i =>
    if i = 3 then 0 else if i = 4 then 0 else regs i := by
  refine (((realises_clear 3).seq (realises_clear 4)).congr fun regs => ?_)
  funext i
  fin_cases i <;> simp
/-- **`pairMachine` computes `Nat.pair`.** The targets survive, the answer lands in register `2`,
and every other register comes back at zero whatever it held. -/
theorem realises_pairMachine : Realises pairMachine fun regs i =>
    if i = 0 then regs 0 else if i = 1 then regs 1
    else if i = 2 then Nat.pair (regs 0) (regs 1) else 0 := by
  intro regs
  obtain ⟨n0, h0in, h0ex⟩ := realises_pairPrologue regs
  have h0ex' : run pairPrologue ⟨0, regs⟩ n0 =
      ⟨pairPrologue.length, pairState (regs 0) (regs 1) 0⟩ := by
    rw [h0ex]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [pairState]
  obtain ⟨n1, h1in, h1ex⟩ := run_pairLoop (regs 0) (regs 1)
  obtain ⟨n2, h2in, h2ex⟩ :=
    realises_pairEpilogue (pairState (regs 0) (regs 1) (Nat.pair (regs 0) (regs 1)))
  have h2ex' : run pairEpilogue
      ⟨0, pairState (regs 0) (regs 1) (Nat.pair (regs 0) (regs 1))⟩ n2 =
      ⟨pairEpilogue.length, fun i => if i = 0 then regs 0 else if i = 1 then regs 1
        else if i = 2 then Nat.pair (regs 0) (regs 1) else 0⟩ := by
    rw [h2ex]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [pairState]
  obtain ⟨jin, jex⟩ := join_exit h1in h1ex h2in h2ex'
  exact ⟨n0 + (n1 + n2), join_exit h0in h0ex' jin jex⟩
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.CodePair
section
namespace Hilbert10
namespace RegisterMachine
/-- The applicative source semantics of `Code.pair`, as an existential. `cf`'s value is `a`,
`cg`'s is `b`, and the result is `Nat.pair a b` in that order. -/
theorem mem_eval_pair {f g : ℕ →. ℕ} {n y : ℕ} :
    y ∈ (Nat.pair <$> f n <*> g n) ↔ ∃ a ∈ f n, ∃ b ∈ g n, y = Nat.pair a b := by
  simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
/-- The evaluation of `Code.pair` really is that applicative expression. -/
theorem mem_eval_code_pair {cf cg : Nat.Partrec.Code} {n y : ℕ} :
    y ∈ (Nat.Partrec.Code.pair cf cg).eval n ↔
      ∃ a ∈ cf.eval n, ∃ b ∈ cg.eval n, y = Nat.pair a b :=
  mem_eval_pair
variable (k k' : ℕ)
/-- `cf`'s block, starting at register `11`. -/
def embedF (i : Fin (k + 1)) : Fin (k + k' + 13) := ⟨11 + i.val, by omega⟩
/-- `cg`'s block, immediately after `cf`'s. -/
def embedG (j : Fin (k' + 1)) : Fin (k + k' + 13) := ⟨12 + k + j.val, by omega⟩
/-- `pairMachine`'s nine registers, onto `1`–`9`. -/
def embedP (i : Fin 9) : Fin (k + k' + 13) := ⟨1 + i.val, by omega⟩
variable {k k'}
@[simp] theorem embedF_val (i : Fin (k + 1)) : (embedF k k' i).val = 11 + i.val := rfl
@[simp] theorem embedG_val (j : Fin (k' + 1)) : (embedG k k' j).val = 12 + k + j.val := rfl
@[simp] theorem embedP_val (i : Fin 9) : (embedP k k' i).val = 1 + i.val := rfl
/-- The temporary that `copy` borrows: the one fixed controller register outside `0`–`9`. -/
def ten : Fin (k + k' + 13) := ⟨10, by omega⟩
theorem embedF_injective : Function.Injective (embedF k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedG_injective : Function.Injective (embedG k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedP_injective : Function.Injective (embedP k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem zero_ne_embedF (i : Fin (k + 1)) : (0 : Fin (k + k' + 13)) ≠ embedF k k' i := by
  intro h; have := congrArg Fin.val h; simp at this; omega
theorem zero_ne_embedG (j : Fin (k' + 1)) : (0 : Fin (k + k' + 13)) ≠ embedG k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
theorem ten_ne_embedF (i : Fin (k + 1)) : (ten : Fin (k + k' + 13)) ≠ embedF k k' i := by
  intro h; have := congrArg Fin.val h; simp [ten] at this; omega
theorem ten_ne_embedG (j : Fin (k' + 1)) :
    (ten : Fin (k + k' + 13)) ≠ embedG k k' j := by
  intro h; have := congrArg Fin.val h; simp [ten] at this; omega
theorem embedF_ne_embedG (i : Fin (k + 1)) (j : Fin (k' + 1)) :
    embedF k k' i ≠ embedG k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega
theorem embedP_ne_embedF (i : Fin 9) (j : Fin (k + 1)) : embedP k k' i ≠ embedF k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega
theorem embedP_ne_embedG (i : Fin 9) (j : Fin (k' + 1)) : embedP k k' i ≠ embedG k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega
/-- `pairMachine`'s block is exactly registers `1`–`9`, so the controller's fixed registers `0`
and `10` are outside it too. -/
theorem embedP_ne_zero (i : Fin 9) : embedP k k' i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this
theorem embedP_ne_ten (i : Fin 9) : embedP k k' i ≠ (ten : Fin (k + k' + 13)) := by
  intro h
  have := congrArg Fin.val h
  simp [ten] at this
  omega
theorem layout_cases (r : Fin (k + k' + 13)) :
    r = 0 ∨ (∃ i, r = embedP k k' i) ∨ r = ten ∨
      (∃ i, r = embedF k k' i) ∨ ∃ j, r = embedG k k' j := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ (1 ≤ r.val ∧ r.val ≤ 9) ∨ r.val = 10 ∨
      (11 ≤ r.val ∧ r.val ≤ 11 + k) ∨ 12 + k ≤ r.val by omega) with h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl ⟨⟨r.val - 1, by omega⟩, Fin.ext (by simp [embedP]; omega)⟩)
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa [ten] using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 11, by omega⟩, Fin.ext (by simp [embedF]; omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 12 - k, by omega⟩, Fin.ext (by simp [embedG]; omega)⟩)))
variable (P : Program (k + 1)) (Q : Program (k' + 1))
/-- Unit 1: put the input where `cf` will read it. -/
def seedF : Program (k + k' + 13) := copy 0 (embedF k k' 0) ten
/-- Unit 3: save `cf`'s answer into register `1`, then seed `cg` from the untouched input.

Registers `1`, `2`, `3` are written as `embedP 0`, `embedP 1`, `embedP 2` throughout. They *are*
`pairMachine`'s two targets and its answer, so naming them that way records the connection and
keeps `Fin` numerals — whose `OfNat` goes through `%` — out of every proof. -/
def saveFSeedG : Program (k + k' + 13) :=
  seq (move (embedF k k' 0) (embedP k k' 0)) (copy 0 (embedG k k' 0) ten)
/-- Unit 5: save `cg`'s answer into register `2`, pair the two, and return the answer in `0`. -/
def saveGPair : Program (k + k' + 13) :=
  seq (move (embedG k k' 0) (embedP k k' 1)) (renameRegs (embedP k k') pairMachine)
/-- Unit 5b: discard the two operands and return the answer in register `0`. -/
def finishPair : Program (k + k' + 13) :=
  seq (clear (embedP k k' 0))
    (seq (clear (embedP k k' 1)) (seq (clear 0) (move (embedP k k' 2) 0)))
/-- Unit 5. -/
def saveGFinish : Program (k + k' + 13) :=
  seq (saveGPair (k := k) (k' := k')) (finishPair (k := k) (k' := k'))
/-- The whole controller. -/
def pairController : Program (k + k' + 13) :=
  seq (seedF (k := k) (k' := k'))
    (seq (renameRegs (embedF k k') P)
      (seq (saveFSeedG (k := k) (k' := k'))
        (seq (renameRegs (embedG k k') Q) (saveGFinish (k := k) (k' := k')))))
theorem zero_ne_ten : (0 : Fin (k + k' + 13)) ≠ ten := by
  intro h; have := congrArg Fin.val h; simp [ten] at this
/-- After unit 1: the input, and a copy of it where `cf` will read it. -/
def state1 (n : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedF k k' 0 then n else 0
/-- After calling `cf`: its answer sits in its own input register, the input is untouched. -/
def state2 (n a : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedF k k' 0 then a else 0
/-- After unit 3: `cf`'s answer saved, `cg` seeded from the still-untouched input. -/
def state3 (n a : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedG k k' 0 then n else 0
/-- After calling `cg`. -/
def state4 (n a b : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedG k k' 0 then b else 0
theorem run_seedF (n : ℕ) :
    ∃ N, (∀ m < N, (run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ m).pc <
        (seedF (k := k) (k' := k')).length) ∧
      run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ N =
        ⟨(seedF (k := k) (k' := k')).length, state1 n⟩ := by
  rw [seedF]
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := (0 : Fin (k + k' + 13))) (s := embedF k k' 0) (t := ten)
      (zero_ne_embedF 0) zero_ne_ten (Ne.symm (ten_ne_embedF 0)) (unaryConfig (k + k' + 12) n)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  simp only [state1, unaryConfig, Function.update_apply]
  by_cases h1 : r = embedF k k' 0
  · subst h1; simp [(zero_ne_embedF 0).symm]
  · by_cases h2 : r = ten
    · subst h2; simp [h1, zero_ne_ten.symm]
    · simp [h1, h2]
/-- The disequalities among the controller's fixed registers and the two block entry points.
Collected once; every state transition below simplifies with the whole set. -/
theorem entry_ne (k k' : ℕ) :
    embedF k k' 0 ≠ 0 ∧ embedG k k' 0 ≠ 0 ∧ embedP k k' 0 ≠ 0 ∧ embedP k k' 1 ≠ 0 ∧
      embedP k k' 2 ≠ 0 ∧ (ten : Fin (k + k' + 13)) ≠ 0 ∧
      embedF k k' 0 ≠ embedG k k' 0 ∧ embedF k k' 0 ≠ embedP k k' 0 ∧
      embedF k k' 0 ≠ embedP k k' 1 ∧ embedF k k' 0 ≠ ten ∧
      embedG k k' 0 ≠ embedP k k' 0 ∧ embedG k k' 0 ≠ embedP k k' 1 ∧
      embedG k k' 0 ≠ ten ∧ embedP k k' 0 ≠ ten ∧ embedP k k' 1 ≠ ten ∧
      embedP k k' 0 ≠ embedP k k' 1 :=
  ⟨(zero_ne_embedF 0).symm, (zero_ne_embedG 0).symm, embedP_ne_zero 0, embedP_ne_zero 1,
    embedP_ne_zero 2, zero_ne_ten.symm, embedF_ne_embedG 0 0, (embedP_ne_embedF 0 0).symm,
    (embedP_ne_embedF 1 0).symm, (ten_ne_embedF 0).symm, (embedP_ne_embedG 0 0).symm,
    (embedP_ne_embedG 1 0).symm, (ten_ne_embedG 0).symm, embedP_ne_ten 0, embedP_ne_ten 1,
    fun h => absurd (embedP_injective h) (by decide)⟩
theorem run_saveFSeedG (n a : ℕ) :
    ∃ N, (∀ m < N, (run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n a⟩ m).pc <
        (saveFSeedG (k := k) (k' := k')).length) ∧
      run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n a⟩ N =
        ⟨(saveFSeedG (k := k) (k' := k')).length, state3 n a⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have fg' := fg.symm; have fp0' := fp0.symm
  have fp1' := fp1.symm; have ft' := ft.symm; have gp0' := gp0.symm; have gp1' := gp1.symm
  have gt' := gt.symm; have p0t' := p0t.symm; have p1t' := p1t.symm; have p01' := p01.symm
  rw [saveFSeedG]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (Ne.symm (embedP_ne_embedF 0 0))).seq
      (realises_copy (r := (0 : Fin (k + k' + 13))) (s := embedG k k' 0) (t := ten)
        (zero_ne_embedG 0) zero_ne_ten (Ne.symm (ten_ne_embedG 0)))) (state2 n a)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  simp only [state2, state3]
  by_cases h1 : r = embedG k k' 0
  · subst h1
    simp_all
  · by_cases h2 : r = ten
    · subst h2
      simp_all
    · by_cases h3 : r = embedF k k' 0
      · subst h3
        simp_all
      · by_cases h4 : r = embedP k k' 0
        · subst h4
          simp_all
        · simp_all
theorem callState_state1 (n a : ℕ) :
    callState (embedF k k') (state1 (k := k) (k' := k') n) a = state2 n a := by
  classical
  funext r
  by_cases hrng : ∃ i, r = embedF k k' i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply embedF_injective]
    simp only [state2, if_neg (Ne.symm (zero_ne_embedF i))]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [if_neg fun h => hi (embedF_injective h), unaryConfig_of_ne hi]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp only [state1, state2, if_neg (hrng 0)]
theorem callState_state3 (n a b : ℕ) :
    callState (embedG k k') (state3 (k := k) (k' := k') n a) b = state4 n a b := by
  classical
  funext r
  by_cases hrng : ∃ j, r = embedG k k' j
  · obtain ⟨j, rfl⟩ := hrng
    rw [callState_apply embedG_injective]
    simp only [state4, if_neg (Ne.symm (zero_ne_embedG j)),
      if_neg (embedP_ne_embedG 0 j).symm]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg fun h => hj (embedG_injective h), unaryConfig_of_ne hj]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp only [state3, state4, if_neg (hrng 0)]
/-- After `pairMachine`: both operands still present, the answer beside them. -/
def state5 (n a b : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedP k k' 1 then b
    else if r = embedP k k' 2 then Nat.pair a b else 0
theorem run_saveGPair (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (saveGPair (k := k) (k' := k')) ⟨0, state4 n a b⟩ m).pc <
        (saveGPair (k := k) (k' := k')).length) ∧
      run (saveGPair (k := k) (k' := k')) ⟨0, state4 n a b⟩ N =
        ⟨(saveGPair (k := k) (k' := k')).length, state5 n a b⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have fg' := fg.symm; have fp0' := fp0.symm
  have fp1' := fp1.symm; have ft' := ft.symm; have gp0' := gp0.symm; have gp1' := gp1.symm
  have gt' := gt.symm; have p0t' := p0t.symm; have p1t' := p1t.symm; have p01' := p01.symm
  have pz : ∀ i : Fin 9, embedP k k' i ≠ 0 := embedP_ne_zero
  have pz' : ∀ i : Fin 9, (0 : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_zero i).symm
  have pt : ∀ i : Fin 9, embedP k k' i ≠ ten := embedP_ne_ten
  have pt' : ∀ i : Fin 9, (ten : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_ten i).symm
  have pf : ∀ (i : Fin 9) (j : Fin (k + 1)), embedP k k' i ≠ embedF k k' j := embedP_ne_embedF
  have pf' : ∀ (j : Fin (k + 1)) (i : Fin 9), embedF k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedF i j).symm
  have pg : ∀ (i : Fin 9) (j : Fin (k' + 1)), embedP k k' i ≠ embedG k k' j := embedP_ne_embedG
  have pg' : ∀ (j : Fin (k' + 1)) (i : Fin 9), embedG k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedG i j).symm
  have fz : ∀ i : Fin (k + 1), embedF k k' i ≠ 0 := fun i => (zero_ne_embedF i).symm
  have gz : ∀ j : Fin (k' + 1), embedG k k' j ≠ 0 := fun j => (zero_ne_embedG j).symm
  have hblock : (fun i => if i = embedG k k' 0 then 0
      else if i = embedP k k' 1 then
        state4 (k := k) (k' := k') n a b (embedP k k' 1) +
          state4 (k := k) (k' := k') n a b (embedG k k' 0)
      else state4 (k := k) (k' := k') n a b i) ∘ embedP k k' =
      fun j => if j = 0 then a else if j = 1 then b else 0 := by
    funext j
    fin_cases j <;>
      simp_all [state4, embedP_injective.eq_iff, embedP_ne_zero, embedP_ne_embedG]
  rw [saveGPair]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move gp1).seq
      (realises_pairMachine.renameRegs_blockState embedP_injective)) (state4 n a b)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  dsimp only
  rcases layout_cases r with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_zero i).symm)]
    simp_all [state4, state5]
  · rw [blockState_apply embedP_injective, hblock]
    simp only [state5]
    fin_cases i <;> simp_all [state4, embedP_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_ten i).symm)]
    simp_all [state4, state5]
  · rw [blockState_of_not_mem _ _ (fun j => (embedP_ne_embedF j i).symm)]
    simp_all [state4, state5]
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_embedG i j).symm)]
    simp_all [state4, state5, embedG_injective.eq_iff]
theorem run_finishPair (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (finishPair (k := k) (k' := k')) ⟨0, state5 n a b⟩ m).pc <
        (finishPair (k := k) (k' := k')).length) ∧
      run (finishPair (k := k) (k' := k')) ⟨0, state5 n a b⟩ N =
        ⟨(finishPair (k := k) (k' := k')).length,
          unaryConfig (k + k' + 12) (Nat.pair a b)⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have p01' := p01.symm
  have pz : ∀ i : Fin 9, embedP k k' i ≠ 0 := embedP_ne_zero
  have pz' : ∀ i : Fin 9, (0 : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_zero i).symm
  have pt : ∀ i : Fin 9, embedP k k' i ≠ ten := embedP_ne_ten
  have pt' : ∀ i : Fin 9, (ten : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_ten i).symm
  have pf : ∀ (i : Fin 9) (j : Fin (k + 1)), embedP k k' i ≠ embedF k k' j := embedP_ne_embedF
  have pf' : ∀ (j : Fin (k + 1)) (i : Fin 9), embedF k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedF i j).symm
  have pg : ∀ (i : Fin 9) (j : Fin (k' + 1)), embedP k k' i ≠ embedG k k' j := embedP_ne_embedG
  have pg' : ∀ (j : Fin (k' + 1)) (i : Fin 9), embedG k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedG i j).symm
  have fz : ∀ i : Fin (k + 1), embedF k k' i ≠ 0 := fun i => (zero_ne_embedF i).symm
  have gz : ∀ j : Fin (k' + 1), embedG k k' j ≠ 0 := fun j => (zero_ne_embedG j).symm
  rw [finishPair]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (embedP k k' 0)).seq
      ((realises_clear (embedP k k' 1)).seq
        ((realises_clear (0 : Fin (k + k' + 13))).seq (realises_move p2)))) (state5 n a b)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  dsimp only
  rcases layout_cases r with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · simp_all [state5, unaryConfig, embedP_injective.eq_iff]
  · simp only [Function.update_apply]
    fin_cases i <;>
      simp_all [state5, unaryConfig, embedP_injective.eq_iff]
  · simp_all [state5, unaryConfig]
  · simp_all [state5, unaryConfig]
  · simp_all [state5, unaryConfig]
/-- Unit 5, the two halves spliced. -/
theorem run_saveGFinish (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (saveGFinish (k := k) (k' := k')) ⟨0, state4 n a b⟩ m).pc <
        (saveGFinish (k := k) (k' := k')).length) ∧
      run (saveGFinish (k := k) (k' := k')) ⟨0, state4 n a b⟩ N =
        ⟨(saveGFinish (k := k) (k' := k')).length,
          unaryConfig (k + k' + 12) (Nat.pair a b)⟩ := by
  obtain ⟨N1, h1in, h1ex⟩ := run_saveGPair (k := k) (k' := k') n a b
  obtain ⟨N2, h2in, h2ex⟩ := run_finishPair (k := k) (k' := k') n a b
  exact ⟨N1 + N2, join_exit h1in h1ex h2in h2ex⟩
theorem CleanPartComputesUnary.pair {P : Program (k + 1)} {Q : Program (k' + 1)}
    {f g : ℕ →. ℕ} (hf : CleanPartComputesUnary P f) (hg : CleanPartComputesUnary Q g) :
    CleanPartComputesUnary (pairController P Q) fun n => Nat.pair <$> f n <*> g n := by
  intro n
  have hxF : state1 (k := k) (k' := k') n (embedF k k' 0) = n := by
    simp [state1, (zero_ne_embedF 0).symm]
  have hcF : ∀ i, i ≠ 0 → state1 (k := k) (k' := k') n (embedF k k' i) = 0 := by
    intro i hi
    have hne : embedF k k' i ≠ embedF k k' 0 := fun h => hi (embedF_injective h)
    simp [state1, (zero_ne_embedF i).symm, hne]
  have hxG : ∀ a, state3 (k := k) (k' := k') n a (embedG k k' 0) = n := by
    intro a
    simp [state3, (zero_ne_embedG 0).symm, (embedP_ne_embedG 0 0).symm]
  have hcG : ∀ a j, j ≠ 0 → state3 (k := k) (k' := k') n a (embedG k k' j) = 0 := by
    intro a j hj
    have hne : embedG k k' j ≠ embedG k k' 0 := fun h => hj (embedG_injective h)
    simp [state3, (zero_ne_embedG j).symm, (embedP_ne_embedG 0 j).symm, hne]
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_eval_pair.mp hy
    obtain ⟨N1, i1, e1⟩ := run_seedF (k := k) (k' := k') n
    obtain ⟨N2, i2, e2⟩ := hf.call_exit embedF_injective hxF hcF ha
    rw [callState_state1] at e2
    obtain ⟨N3, i3, e3⟩ := run_saveFSeedG (k := k) (k' := k') n a
    obtain ⟨N4, i4, e4⟩ := hg.call_exit embedG_injective (hxG a) (hcG a) hb
    rw [callState_state3] at e4
    obtain ⟨N5, i5, e5⟩ := run_saveGFinish (k := k) (k' := k') n a b
    obtain ⟨j45, f45⟩ := join_exit i4 e4 i5 e5
    obtain ⟨j345, f345⟩ := join_exit i3 e3 j45 f45
    obtain ⟨j2345, f2345⟩ := join_exit i2 e2 j345 f345
    exact ⟨N1 + (N2 + (N3 + (N4 + N5))), join_exit i1 e1 j2345 f2345⟩
  ·
    obtain ⟨N1, i1, e1⟩ := run_seedF (k := k) (k' := k') n
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ N1).regs =
      state1 n from by rw [e1]] at h1
    have hdf := (hf.call_halts_iff embedF_injective hxF hcF).mp (halts_prefix_of_halts_append h1)
    obtain ⟨N2, i2, e2⟩ := hf.call_exit embedF_injective hxF hcF (Part.get_mem hdf)
    rw [callState_state1] at e2
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (renameRegs (embedF k k') P) ⟨0, state1 n⟩ N2).regs =
      state2 n ((f n).get hdf) from by rw [e2]] at h2
    obtain ⟨N3, i3, e3⟩ := run_saveFSeedG (k := k) (k' := k') n ((f n).get hdf)
    have h3 := (halts_append_of_exits i3 (by rw [e3])).mp h2
    rw [show (run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n ((f n).get hdf)⟩ N3).regs =
      state3 n ((f n).get hdf) from by rw [e3]] at h3
    have hdg := (hg.call_halts_iff embedG_injective (hxG _) (hcG _)).mp
      (halts_prefix_of_halts_append h3)
    exact Part.dom_iff_mem.mpr ⟨Nat.pair ((f n).get hdf) ((g n).get hdg),
      mem_eval_pair.mpr ⟨_, Part.get_mem hdf, _, Part.get_mem hdg, rfl⟩⟩
/-- **`Code.pair`.** A corollary of the closure theorem and nothing else: the two `mem_` lemmas
identify the applicative source semantics with the existential the machine proof used. -/
theorem CleanPartComputesUnary.codePair {P : Program (k + 1)} {Q : Program (k' + 1)}
    {cf cg : Nat.Partrec.Code} (hf : CleanPartComputesUnary P cf.eval)
    (hg : CleanPartComputesUnary Q cg.eval) :
    CleanPartComputesUnary (pairController P Q) (Nat.Partrec.Code.pair cf cg).eval :=
  (hf.pair hg).congr fun n => Part.ext fun y => by rw [mem_eval_code_pair, mem_eval_pair]
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.CodePrec
section
namespace Hilbert10
namespace RegisterMachine
open Nat.Partrec (Code)
/-- The primitive-recursion recurrence, named. `a` is the preserved parameter, `k` the index, and
the accumulator is threaded through the bind. -/
def precSem (f g : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ
  | 0 => f a
  | k + 1 => precSem f g a k >>= fun acc => g (Nat.pair a (Nat.pair k acc))
@[simp] theorem precSem_zero (f g : ℕ →. ℕ) (a : ℕ) : precSem f g a 0 = f a := rfl
theorem precSem_succ (f g : ℕ →. ℕ) (a k : ℕ) :
    precSem f g a (k + 1) = precSem f g a k >>= fun acc => g (Nat.pair a (Nat.pair k acc)) :=
  rfl
/-- The step of the recurrence, as an existential — the form the loop's one-turn theorem wants. -/
theorem mem_precSem_succ {f g : ℕ →. ℕ} {a k y : ℕ} :
    y ∈ precSem f g a (k + 1) ↔
      ∃ acc ∈ precSem f g a k, y ∈ g (Nat.pair a (Nat.pair k acc)) := by
  rw [precSem_succ]
  exact Part.mem_bind_iff
/-- The base case converges whenever any later stage does. This is what lets the controller's
completeness proof invoke the base machine at all. -/
theorem mem_precSem_base {f g : ℕ →. ℕ} {a n y : ℕ} (hy : y ∈ precSem f g a n) :
    ∃ acc, acc ∈ f a := by
  induction n generalizing y with
  | zero => exact ⟨y, hy⟩
  | succ n ih =>
    obtain ⟨mid, hmid, _⟩ := mem_precSem_succ.mp hy
    exact ih hmid
/-- **The bridge.** `Code.prec`'s evaluation on a paired input is the recurrence. -/
theorem eval_prec_eq (cf cg : Code) (a n : ℕ) :
    (Code.prec cf cg).eval (Nat.pair a n) = precSem cf.eval cg.eval a n := by
  induction n with
  | zero => rw [Code.eval_prec_zero, precSem_zero]
  | succ n ih => rw [Code.eval_prec_succ, ih, precSem_succ]
/-- The same for an arbitrary input, which is what the machine actually receives. -/
theorem eval_prec_unpair (cf cg : Code) (x : ℕ) :
    (Code.prec cf cg).eval x = precSem cf.eval cg.eval x.unpair.1 x.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact eval_prec_eq cf cg _ _
/-- The loop invariant's semantic step: one successful call to the step machine advances the
accumulator from stage `k` to stage `k + 1`. -/
theorem mem_precSem_step {f g : ℕ →. ℕ} {a k acc acc' : ℕ} (h : acc ∈ precSem f g a k)
    (h' : acc' ∈ g (Nat.pair a (Nat.pair k acc))) : acc' ∈ precSem f g a (k + 1) :=
  mem_precSem_succ.mpr ⟨acc, h, h'⟩
variable (k k')
/-- The parameter `a`. -/ def rA : Fin (k + k' + 32) := ⟨1, by omega⟩
/-- The current index. -/ def rK : Fin (k + k' + 32) := ⟨2, by omega⟩
/-- The remaining iterations. -/ def rR : Fin (k + k' + 32) := ⟨3, by omega⟩
/-- The accumulator. -/ def rAcc : Fin (k + k' + 32) := ⟨4, by omega⟩
/-- The temporary `copy` borrows. -/ def rTmp : Fin (k + k' + 32) := ⟨5, by omega⟩
/-- The inner pairing block, for `Nat.pair k acc`. -/
def embedPairA (i : Fin 9) : Fin (k + k' + 32) := ⟨6 + i.val, by omega⟩
/-- The outer pairing block, for `Nat.pair a` of the inner result. -/
def embedPairB (i : Fin 9) : Fin (k + k' + 32) := ⟨15 + i.val, by omega⟩
/-- The `unpairLoop` block. -/
def embedUnpair (i : Fin 6) : Fin (k + k' + 32) := ⟨24 + i.val, by omega⟩
/-- The base callee's block. -/
def embedBase (i : Fin (k + 1)) : Fin (k + k' + 32) := ⟨30 + i.val, by omega⟩
/-- The step callee's block. -/
def embedStep (j : Fin (k' + 1)) : Fin (k + k' + 32) := ⟨31 + k + j.val, by omega⟩
variable {k k'}
@[simp] theorem rA_val : (rA k k').val = 1 := rfl
@[simp] theorem rK_val : (rK k k').val = 2 := rfl
@[simp] theorem rR_val : (rR k k').val = 3 := rfl
@[simp] theorem rAcc_val : (rAcc k k').val = 4 := rfl
@[simp] theorem rTmp_val : (rTmp k k').val = 5 := rfl
@[simp] theorem embedPairA_val (i : Fin 9) : (embedPairA k k' i).val = 6 + i.val := rfl
@[simp] theorem embedPairB_val (i : Fin 9) : (embedPairB k k' i).val = 15 + i.val := rfl
@[simp] theorem embedUnpair_val (i : Fin 6) : (embedUnpair k k' i).val = 24 + i.val := rfl
@[simp] theorem embedBase_val (i : Fin (k + 1)) : (embedBase k k' i).val = 30 + i.val := rfl
@[simp] theorem embedStep_val (j : Fin (k' + 1)) :
    (embedStep k k' j).val = 31 + k + j.val := rfl
theorem embedPairA_injective : Function.Injective (embedPairA k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedPairB_injective : Function.Injective (embedPairB k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedUnpair_injective : Function.Injective (embedUnpair k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedBase_injective : Function.Injective (embedBase k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedStep_injective : Function.Injective (embedStep k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
/-- **The layout is exhaustive**: `6 + 9 + 9 + 6 + (k+1) + (k'+1) = k + k' + 32`. -/
theorem precLayout_cases (r : Fin (k + k' + 32)) :
    r = 0 ∨ r = rA k k' ∨ r = rK k k' ∨ r = rR k k' ∨ r = rAcc k k' ∨ r = rTmp k k' ∨
      (∃ i, r = embedPairA k k' i) ∨ (∃ i, r = embedPairB k k' i) ∨
      (∃ i, r = embedUnpair k k' i) ∨ (∃ i, r = embedBase k k' i) ∨
      ∃ j, r = embedStep k k' j := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨
      (6 ≤ r.val ∧ r.val ≤ 14) ∨ (15 ≤ r.val ∧ r.val ≤ 23) ∨ (24 ≤ r.val ∧ r.val ≤ 29) ∨
      (30 ≤ r.val ∧ r.val ≤ 30 + k) ∨ 31 + k ≤ r.val by omega)
    with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 6, by omega⟩, Fin.ext (by simp; omega)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 15, by omega⟩, Fin.ext (by simp; omega)⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 24, by omega⟩, Fin.ext (by simp; omega)⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 30, by omega⟩, Fin.ext (by simp; omega)⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 31 - k, by omega⟩, Fin.ext (by simp; omega)⟩)))))))))
@[local simp] theorem precFixed_ne :
    (0 : Fin (k + k' + 32)) ≠ rA k k' ∧ (0 : Fin (k + k' + 32)) ≠ rK k k' ∧
    (0 : Fin (k + k' + 32)) ≠ rR k k' ∧ (0 : Fin (k + k' + 32)) ≠ rAcc k k' ∧
    (0 : Fin (k + k' + 32)) ≠ rTmp k k' ∧ rA k k' ≠ rK k k' ∧ rA k k' ≠ rR k k' ∧
    rA k k' ≠ rAcc k k' ∧ rA k k' ≠ rTmp k k' ∧ rK k k' ≠ rR k k' ∧ rK k k' ≠ rAcc k k' ∧
    rK k k' ≠ rTmp k k' ∧ rR k k' ≠ rAcc k k' ∧ rR k k' ≠ rTmp k k' ∧ rAcc k k' ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this)
@[local simp] theorem embedPairA_ne_fixed (i : Fin 9) :
    embedPairA k k' i ≠ 0 ∧ embedPairA k k' i ≠ rA k k' ∧ embedPairA k k' i ≠ rK k k' ∧
    embedPairA k k' i ≠ rR k k' ∧ embedPairA k k' i ≠ rAcc k k' ∧
    embedPairA k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem embedPairB_ne_fixed (i : Fin 9) :
    embedPairB k k' i ≠ 0 ∧ embedPairB k k' i ≠ rA k k' ∧ embedPairB k k' i ≠ rK k k' ∧
    embedPairB k k' i ≠ rR k k' ∧ embedPairB k k' i ≠ rAcc k k' ∧
    embedPairB k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem embedUnpair_ne_fixed (i : Fin 6) :
    embedUnpair k k' i ≠ 0 ∧ embedUnpair k k' i ≠ rA k k' ∧ embedUnpair k k' i ≠ rK k k' ∧
    embedUnpair k k' i ≠ rR k k' ∧ embedUnpair k k' i ≠ rAcc k k' ∧
    embedUnpair k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem embedBase_ne_fixed (i : Fin (k + 1)) :
    embedBase k k' i ≠ 0 ∧ embedBase k k' i ≠ rA k k' ∧ embedBase k k' i ≠ rK k k' ∧
    embedBase k k' i ≠ rR k k' ∧ embedBase k k' i ≠ rAcc k k' ∧
    embedBase k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem embedStep_ne_fixed (j : Fin (k' + 1)) :
    embedStep k k' j ≠ 0 ∧ embedStep k k' j ≠ rA k k' ∧ embedStep k k' j ≠ rK k k' ∧
    embedStep k k' j ≠ rR k k' ∧ embedStep k k' j ≠ rAcc k k' ∧
    embedStep k k' j ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem embedPairA_ne_embedPairB (i j : Fin 9) : embedPairA k k' i ≠ embedPairB k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairA_ne_embedUnpair (i : Fin 9) (j : Fin 6) :
    embedPairA k k' i ≠ embedUnpair k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairA_ne_embedBase (i : Fin 9) (j : Fin (k + 1)) :
    embedPairA k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairA_ne_embedStep (i : Fin 9) (j : Fin (k' + 1)) :
    embedPairA k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairB_ne_embedUnpair (i : Fin 9) (j : Fin 6) :
    embedPairB k k' i ≠ embedUnpair k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairB_ne_embedBase (i : Fin 9) (j : Fin (k + 1)) :
    embedPairB k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairB_ne_embedStep (i : Fin 9) (j : Fin (k' + 1)) :
    embedPairB k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedUnpair_ne_embedBase (i : Fin 6) (j : Fin (k + 1)) :
    embedUnpair k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedUnpair_ne_embedStep (i : Fin 6) (j : Fin (k' + 1)) :
    embedUnpair k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedBase_ne_embedStep (i : Fin (k + 1)) (j : Fin (k' + 1)) :
    embedBase k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem precFixed_ne' :
    rA k k' ≠ (0 : Fin (k + k' + 32)) ∧ rK k k' ≠ (0 : Fin (k + k' + 32)) ∧
    rR k k' ≠ (0 : Fin (k + k' + 32)) ∧ rAcc k k' ≠ (0 : Fin (k + k' + 32)) ∧
    rTmp k k' ≠ (0 : Fin (k + k' + 32)) ∧ rK k k' ≠ rA k k' ∧ rR k k' ≠ rA k k' ∧
    rAcc k k' ≠ rA k k' ∧ rTmp k k' ≠ rA k k' ∧ rR k k' ≠ rK k k' ∧ rAcc k k' ≠ rK k k' ∧
    rTmp k k' ≠ rK k k' ∧ rAcc k k' ≠ rR k k' ∧ rTmp k k' ≠ rR k k' ∧ rTmp k k' ≠ rAcc k k' :=
  ⟨precFixed_ne.1.symm, precFixed_ne.2.1.symm, precFixed_ne.2.2.1.symm,
    precFixed_ne.2.2.2.1.symm, precFixed_ne.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩
@[local simp] theorem embedPairA_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + k' + 32)) ≠ embedPairA k k' i ∧ rA k k' ≠ embedPairA k k' i ∧
    rK k k' ≠ embedPairA k k' i ∧
    rR k k' ≠ embedPairA k k' i ∧ rAcc k k' ≠ embedPairA k k' i ∧ rTmp k k' ≠ embedPairA k k' i :=
  ⟨(embedPairA_ne_fixed i).1.symm, (embedPairA_ne_fixed i).2.1.symm,
    (embedPairA_ne_fixed i).2.2.1.symm,
    (embedPairA_ne_fixed i).2.2.2.1.symm, (embedPairA_ne_fixed i).2.2.2.2.1.symm,
    (embedPairA_ne_fixed i).2.2.2.2.2.symm⟩
@[local simp] theorem embedPairB_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + k' + 32)) ≠ embedPairB k k' i ∧ rA k k' ≠ embedPairB k k' i ∧
    rK k k' ≠ embedPairB k k' i ∧
    rR k k' ≠ embedPairB k k' i ∧ rAcc k k' ≠ embedPairB k k' i ∧ rTmp k k' ≠ embedPairB k k' i :=
  ⟨(embedPairB_ne_fixed i).1.symm, (embedPairB_ne_fixed i).2.1.symm,
    (embedPairB_ne_fixed i).2.2.1.symm,
    (embedPairB_ne_fixed i).2.2.2.1.symm, (embedPairB_ne_fixed i).2.2.2.2.1.symm,
    (embedPairB_ne_fixed i).2.2.2.2.2.symm⟩
@[local simp] theorem embedUnpair_ne_fixed' (i : Fin 6) :
    (0 : Fin (k + k' + 32)) ≠ embedUnpair k k' i ∧ rA k k' ≠ embedUnpair k k' i ∧
    rK k k' ≠ embedUnpair k k' i ∧
    rR k k' ≠ embedUnpair k k' i ∧ rAcc k k' ≠ embedUnpair k k' i ∧
    rTmp k k' ≠ embedUnpair k k' i :=
  ⟨(embedUnpair_ne_fixed i).1.symm, (embedUnpair_ne_fixed i).2.1.symm,
    (embedUnpair_ne_fixed i).2.2.1.symm,
    (embedUnpair_ne_fixed i).2.2.2.1.symm, (embedUnpair_ne_fixed i).2.2.2.2.1.symm,
    (embedUnpair_ne_fixed i).2.2.2.2.2.symm⟩
@[local simp] theorem embedBase_ne_fixed' (i : Fin (k + 1)) :
    (0 : Fin (k + k' + 32)) ≠ embedBase k k' i ∧ rA k k' ≠ embedBase k k' i ∧
    rK k k' ≠ embedBase k k' i ∧
    rR k k' ≠ embedBase k k' i ∧ rAcc k k' ≠ embedBase k k' i ∧ rTmp k k' ≠ embedBase k k' i :=
  ⟨(embedBase_ne_fixed i).1.symm, (embedBase_ne_fixed i).2.1.symm,
    (embedBase_ne_fixed i).2.2.1.symm,
    (embedBase_ne_fixed i).2.2.2.1.symm, (embedBase_ne_fixed i).2.2.2.2.1.symm,
    (embedBase_ne_fixed i).2.2.2.2.2.symm⟩
@[local simp] theorem embedStep_ne_fixed' (i : Fin (k' + 1)) :
    (0 : Fin (k + k' + 32)) ≠ embedStep k k' i ∧ rA k k' ≠ embedStep k k' i ∧
    rK k k' ≠ embedStep k k' i ∧
    rR k k' ≠ embedStep k k' i ∧ rAcc k k' ≠ embedStep k k' i ∧ rTmp k k' ≠ embedStep k k' i :=
  ⟨(embedStep_ne_fixed i).1.symm, (embedStep_ne_fixed i).2.1.symm,
    (embedStep_ne_fixed i).2.2.1.symm,
    (embedStep_ne_fixed i).2.2.2.1.symm, (embedStep_ne_fixed i).2.2.2.2.1.symm,
    (embedStep_ne_fixed i).2.2.2.2.2.symm⟩
@[local simp] theorem embedPairB_ne_embedPairA (i : Fin 9) (j : Fin 9) : embedPairB k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedPairB j i).symm
@[local simp] theorem embedUnpair_ne_embedPairA (i : Fin 6) (j : Fin 9) :
    embedUnpair k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedUnpair j i).symm
@[local simp] theorem embedBase_ne_embedPairA (i : Fin (k + 1)) (j : Fin 9) :
    embedBase k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedBase j i).symm
@[local simp] theorem embedStep_ne_embedPairA (i : Fin (k' + 1)) (j : Fin 9) :
    embedStep k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedStep j i).symm
@[local simp] theorem embedUnpair_ne_embedPairB (i : Fin 6) (j : Fin 9) :
    embedUnpair k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedUnpair j i).symm
@[local simp] theorem embedBase_ne_embedPairB (i : Fin (k + 1)) (j : Fin 9) :
    embedBase k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedBase j i).symm
@[local simp] theorem embedStep_ne_embedPairB (i : Fin (k' + 1)) (j : Fin 9) :
    embedStep k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedStep j i).symm
@[local simp] theorem embedBase_ne_embedUnpair (i : Fin (k + 1)) (j : Fin 6) :
    embedBase k k' i ≠ embedUnpair k k' j :=
  (embedUnpair_ne_embedBase j i).symm
@[local simp] theorem embedStep_ne_embedUnpair (i : Fin (k' + 1)) (j : Fin 6) :
    embedStep k k' i ≠ embedUnpair k k' j :=
  (embedUnpair_ne_embedStep j i).symm
@[local simp] theorem embedStep_ne_embedBase (i : Fin (k' + 1)) (j : Fin (k + 1)) :
    embedStep k k' i ≠ embedBase k k' j :=
  (embedBase_ne_embedStep j i).symm

/-- The register file at a loop head. -/
def precLoopState (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc else 0
variable (P : Program (k + 1)) (Q : Program (k' + 1))
/-- `B1`: compute `Nat.pair k acc` in the inner block. -/
def precInner : Program (k + k' + 32) :=
  seq (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
    (seq (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
      (renameRegs (embedPairA k k') pairMachine))
/-- `B2`: compute `Nat.pair a` of that in the outer block. -/
def precOuter : Program (k + k' + 32) :=
  seq (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
    (seq (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
      (renameRegs (embedPairB k k') pairMachine))
/-- `B3`: hand the argument to the step callee and give both pairing blocks back clean. -/
def precSeedStep : Program (k + k' + 32) :=
  seq (copy (embedPairB k k' 2) (embedStep k k' 0) (rTmp k k'))
    (seq (clear (embedPairA k k' 0))
      (seq (clear (embedPairA k k' 1))
        (seq (clear (embedPairA k k' 2))
          (seq (clear (embedPairB k k' 0))
            (seq (clear (embedPairB k k' 1)) (clear (embedPairB k k' 2)))))))
/-- `B5`: replace the accumulator with the step callee's answer. -/
def precSaveAcc : Program (k + k' + 32) :=
  seq (clear (rAcc k k')) (move (embedStep k k' 0) (rAcc k k'))
/-- The whole turn body: the four total units around the one call. -/
def precBody : Program (k + k' + 32) :=
  seq (precInner (k := k) (k' := k'))
    (seq (precOuter (k := k) (k' := k'))
      (seq (precSeedStep (k := k) (k' := k'))
        (seq (renameRegs (embedStep k k') Q) (precSaveAcc (k := k) (k' := k')))))
/-- The loop: test the remaining count, run a turn, increment the index, jump back.

The `dec` at position `0` is the branch; there is no comparison and no stored target. The `inc`
at the end both counts and jumps back, so no jump gadget is needed either. -/
def precLoop : Program (k + k' + 32) :=
  [Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)] ++
    shiftJumps 1 (precBody (k := k) (k' := k') Q) ++ [Instr.inc (rK k k') 0]
theorem length_precLoop :
    (precLoop (k := k) (k' := k') Q).length = (precBody (k := k) (k' := k') Q).length + 2 := by
  simp [precLoop]
/-- After `B1`: the inner pairing done. -/
def precState2 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0
/-- After `B2`: the outer pairing done. -/
def precState3 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc
    else if r = embedPairB k k' 0 then a
    else if r = embedPairB k k' 1 then Nat.pair idx acc
    else if r = embedPairB k k' 2 then Nat.pair a (Nat.pair idx acc) else 0
/-- After `B3`: the step callee seeded, both pairing blocks clean. -/
def precState4 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedStep k k' 0 then Nat.pair a (Nat.pair idx acc) else 0
/-- After the call: the step callee's answer in its own input register. -/
def precState5 (a idx rem acc acc' : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedStep k k' 0 then acc' else 0
def precInnerA (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else 0
/-- After copying the accumulator into the inner block's second target. -/
def precInnerB (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 0 then idx else 0
/-- What `pairMachine` sees inside the inner block. Domain `Fin 9`, so `fin_cases` settles it and
no layout case split enters. -/
theorem precInnerB_comp_embedPairA (a idx rem acc : ℕ) :
    precInnerB (k := k) (k' := k') a idx rem acc ∘ embedPairA k k' =
      fun i => if i = 0 then idx else if i = 1 then acc else 0 := by
  have ha := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.1
  have hk := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.1
  have hr := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.2.1
  have hacc := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.2.2.1
  funext i
  fin_cases i <;>
    simp [precInnerB, embedPairA_injective.eq_iff, ha, hk, hr, hacc]
/-- Stage 1: the index reaches the inner block's first target. -/
theorem run_precInner_copyK (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
          ⟨0, precLoopState a idx rem acc⟩ m).pc <
        (copy (rK k k') (embedPairA k k' 0) (rTmp k k')).length) ∧
      run (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
        ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(copy (rK k k') (embedPairA k k' 0) (rTmp k k')).length,
          precInnerA a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rK k k') (s := embedPairA k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp)
      (precLoopState (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precLoopState, precInnerA, embedPairA_injective.eq_iff]
/-- Stage 2: the accumulator reaches the second target. -/
theorem run_precInner_copyAcc (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
          ⟨0, precInnerA a idx rem acc⟩ m).pc <
        (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k')).length) ∧
      run (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
        ⟨0, precInnerA a idx rem acc⟩ N =
        ⟨(copy (rAcc k k') (embedPairA k k' 1) (rTmp k k')).length,
          precInnerB a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rAcc k k') (s := embedPairA k k' 1) (t := rTmp k k')
      (by simp) (by simp) (by simp)
      (precInnerA (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precInnerA, precInnerB, embedPairA_injective.eq_iff]
/-- Stage 3: the block call. Its argument is `precInnerB`, a name — which is the point of having
named the interior at all. -/
theorem run_precInner_pair (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (embedPairA k k') pairMachine)
          ⟨0, precInnerB a idx rem acc⟩ m).pc <
        (renameRegs (embedPairA k k') pairMachine).length) ∧
      run (renameRegs (embedPairA k k') pairMachine) ⟨0, precInnerB a idx rem acc⟩ N =
        ⟨(renameRegs (embedPairA k k') pairMachine).length, precState2 a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState embedPairA_injective)
      (precInnerB (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_apply embedPairA_injective, precInnerB_comp_embedPairA]
    simp only [precState2]
    fin_cases i <;> simp [embedPairA_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
/-- `B1`, the three stages spliced. -/
theorem run_precInner (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precInner (k := k) (k' := k'))
          ⟨0, precLoopState a idx rem acc⟩ m).pc < (precInner (k := k) (k' := k')).length) ∧
      run (precInner (k := k) (k' := k')) ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(precInner (k := k) (k' := k')).length, precState2 a idx rem acc⟩ := by
  rw [precInner]
  obtain ⟨N1, i1, e1⟩ := run_precInner_copyK (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precInner_copyAcc (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precInner_pair (k := k) (k' := k') a idx rem acc
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩
/-- After copying the parameter into the outer block's first target. -/
def precOuterA (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedPairB k k' 0 then a
    else if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0
/-- After copying the inner pairing's result into the outer block's second target. -/
def precOuterB (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedPairB k k' 1 then Nat.pair idx acc
    else if r = embedPairB k k' 0 then a
    else if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0
/-- What `pairMachine` sees inside the outer block. -/
theorem precOuterB_comp_embedPairB (a idx rem acc : ℕ) :
    precOuterB (k := k) (k' := k') a idx rem acc ∘ embedPairB k k' =
      fun i => if i = 0 then a else if i = 1 then Nat.pair idx acc else 0 := by
  funext i
  fin_cases i <;> simp [precOuterB, embedPairB_injective.eq_iff]
/-- Stage 1: the parameter reaches the outer block's first target. -/
theorem run_precOuter_copyA (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
          ⟨0, precState2 a idx rem acc⟩ m).pc <
        (copy (rA k k') (embedPairB k k' 0) (rTmp k k')).length) ∧
      run (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
        ⟨0, precState2 a idx rem acc⟩ N =
        ⟨(copy (rA k k') (embedPairB k k' 0) (rTmp k k')).length,
          precOuterA a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rA k k') (s := embedPairB k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp) (precState2 (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precState2, precOuterA, embedPairA_injective.eq_iff, embedPairB_injective.eq_iff]
/-- Stage 2: the inner result reaches the second target. -/
theorem run_precOuter_copyInner (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
          ⟨0, precOuterA a idx rem acc⟩ m).pc <
        (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k')).length) ∧
      run (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
        ⟨0, precOuterA a idx rem acc⟩ N =
        ⟨(copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k')).length,
          precOuterB a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := embedPairA k k' 2) (s := embedPairB k k' 1) (t := rTmp k k')
      (by simp) (by simp) (by simp) (precOuterA (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precOuterA, precOuterB, embedPairA_injective.eq_iff, embedPairB_injective.eq_iff]
/-- Stage 3: the block call. -/
theorem run_precOuter_pair (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (embedPairB k k') pairMachine)
          ⟨0, precOuterB a idx rem acc⟩ m).pc <
        (renameRegs (embedPairB k k') pairMachine).length) ∧
      run (renameRegs (embedPairB k k') pairMachine) ⟨0, precOuterB a idx rem acc⟩ N =
        ⟨(renameRegs (embedPairB k k') pairMachine).length, precState3 a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState embedPairB_injective)
      (precOuterB (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precOuterB, precState3, embedPairA_injective.eq_iff]
  · rw [blockState_apply embedPairB_injective, precOuterB_comp_embedPairB]
    simp only [precState3]
    fin_cases i <;> simp [embedPairB_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]
/-- `B2`, the three stages spliced. -/
theorem run_precOuter (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precOuter (k := k) (k' := k'))
          ⟨0, precState2 a idx rem acc⟩ m).pc < (precOuter (k := k) (k' := k')).length) ∧
      run (precOuter (k := k) (k' := k')) ⟨0, precState2 a idx rem acc⟩ N =
        ⟨(precOuter (k := k) (k' := k')).length, precState3 a idx rem acc⟩ := by
  rw [precOuter]
  obtain ⟨N1, i1, e1⟩ := run_precOuter_copyA (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precOuter_copyInner (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precOuter_pair (k := k) (k' := k') a idx rem acc
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩
/-- `B3`: the argument reaches the step callee and both pairing blocks come back clean. -/
theorem run_precSeedStep (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precSeedStep (k := k) (k' := k'))
          ⟨0, precState3 a idx rem acc⟩ m).pc <
        (precSeedStep (k := k) (k' := k')).length) ∧
      run (precSeedStep (k := k) (k' := k')) ⟨0, precState3 a idx rem acc⟩ N =
        ⟨(precSeedStep (k := k) (k' := k')).length, precState4 a idx rem acc⟩ := by
  rw [precSeedStep]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_copy (r := embedPairB k k' 2) (s := embedStep k k' 0) (t := rTmp k k')
        (by simp) (by simp) (by simp)).seq
      ((realises_clear (embedPairA k k' 0)).seq
        ((realises_clear (embedPairA k k' 1)).seq
          ((realises_clear (embedPairA k k' 2)).seq
            ((realises_clear (embedPairB k k' 0)).seq
              ((realises_clear (embedPairB k k' 1)).seq
                (realises_clear (embedPairB k k' 2))))))))
      (precState3 (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  have sset : ∀ i : Fin (k' + 1), i ≠ 0 → precState4 (k := k) (k' := k') a idx rem acc
      (embedStep k k' i) = 0 := by
    intro i hi
    simp [precState4, embedStep_injective.eq_iff, hi]
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · fin_cases i <;>
      simp [precState3, precState4, embedPairA_injective.eq_iff]
  · fin_cases i <;>
      simp [precState3, precState4, embedPairB_injective.eq_iff]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · by_cases hi : i = 0
    · subst hi; simp [precState3, precState4, embedPairB_injective.eq_iff]
    · simp [precState3, precState4, embedStep_injective.eq_iff, hi]
/-- The call's exit, as one register file. -/
theorem callState_precState4 (a idx rem acc acc' : ℕ) :
    callState (embedStep k k') (precState4 (k := k) (k' := k') a idx rem acc) acc' =
      precState5 a idx rem acc acc' := by
  classical
  funext r
  by_cases hrng : ∃ j, r = embedStep k k' j
  · obtain ⟨j, rfl⟩ := hrng
    rw [callState_apply embedStep_injective]
    by_cases hj : j = 0
    · subst hj; simp [precState5]
    · rw [unaryConfig_of_ne hj]
      simp [precState5, embedStep_injective.eq_iff, hj]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [precState4, precState5, hrng 0]
/-- `B5`: the callee's answer becomes the accumulator, and the loop head is restored. -/
theorem run_precSaveAcc (a idx rem acc acc' : ℕ) :
    ∃ N, (∀ m < N, (run (precSaveAcc (k := k) (k' := k'))
          ⟨0, precState5 a idx rem acc acc'⟩ m).pc <
        (precSaveAcc (k := k) (k' := k')).length) ∧
      run (precSaveAcc (k := k) (k' := k')) ⟨0, precState5 a idx rem acc acc'⟩ N =
        ⟨(precSaveAcc (k := k) (k' := k')).length, precLoopState a idx rem acc'⟩ := by
  rw [precSaveAcc]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (rAcc k k')).seq
      (realises_move (r := embedStep k k' 0) (s := rAcc k k') (by simp)))
      (precState5 (k := k) (k' := k') a idx rem acc acc')
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · by_cases hi : i = 0
    · subst hi; simp [precLoopState]
    · simp [precState5, precLoopState, embedStep_injective.eq_iff, hi]
theorem run_precBody {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc acc' : ℕ) (hacc' : acc' ∈ g (Nat.pair a (Nat.pair idx acc))) :
    ∃ N, (∀ m < N, (run (precBody (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx rem acc⟩ m).pc < (precBody (k := k) (k' := k') Q).length) ∧
      run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(precBody (k := k) (k' := k') Q).length, precLoopState a idx rem acc'⟩ := by
  rw [precBody]
  obtain ⟨N1, i1, e1⟩ := run_precInner (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precOuter (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precSeedStep (k := k) (k' := k') a idx rem acc
  obtain ⟨N4, i4, e4⟩ :=
    hg.call_exit embedStep_injective (regs := precState4 (k := k) (k' := k') a idx rem acc)
      (by simp [precState4])
      (fun j hj => by simp [precState4, embedStep_injective.eq_iff, hj]) hacc'
  rw [callState_precState4] at e4
  obtain ⟨N5, i5, e5⟩ := run_precSaveAcc (k := k) (k' := k') a idx rem acc acc'
  obtain ⟨j45, f45⟩ := join_exit i4 e4 i5 e5
  obtain ⟨j345, f345⟩ := join_exit i3 e3 j45 f45
  obtain ⟨j2345, f2345⟩ := join_exit i2 e2 j345 f345
  exact ⟨N1 + (N2 + (N3 + (N4 + N5))), join_exit i1 e1 j2345 f2345⟩
theorem getElem?_precTest :
    (precLoop (k := k) (k' := k') Q)[0]? =
      some (Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)) := rfl
theorem getElem?_precInc :
    (precLoop (k := k) (k' := k') Q)[(precBody (k := k) (k' := k') Q).length + 1]? =
      some (Instr.inc (rK k k') 0) := by
  rw [precLoop, List.getElem?_append_right (by simp)]
  simp only [List.length_append, List.length_cons, List.length_nil, length_shiftJumps]
  rw [show (precBody (k := k) (k' := k') Q).length + 1 -
    (0 + 1 + (precBody (k := k) (k' := k') Q).length) = 0 by omega]
  rfl
/-- **Zero exit.** With nothing left to do the branch leaves the loop at once. -/
theorem run_precTurn_zero (a idx acc : ℕ) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx 0 acc⟩ m).pc < (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx 0 acc⟩ N =
        ⟨(precLoop (k := k) (k' := k') Q).length, precLoopState a idx 0 acc⟩ := by
  refine ⟨1, fun m hm => ?_, ?_⟩
  · rw [show m = 0 by omega, run_zero, length_precLoop]
    exact show 0 < (precBody (k := k) (k' := k') Q).length + 2 by omega
  · rw [run_one, step_dec_zero (getElem?_precTest Q) (by simp [precLoopState]), length_precLoop]
/-- **Positive turn.** Decrement, run the body, count the index, jump back. -/
theorem run_precTurn_succ {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc acc' : ℕ) (hacc' : acc' ∈ g (Nat.pair a (Nat.pair idx acc))) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx (rem + 1) acc⟩ m).pc <
        (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ N =
        ⟨0, precLoopState a (idx + 1) rem acc'⟩ := by
  obtain ⟨N, hin, hex⟩ := run_precBody (k := k) (k' := k') Q hg a idx rem acc acc' hacc'
  have hstep : step (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ =
      ⟨1, precLoopState a idx rem acc⟩ := by
    rw [step_dec_pos (getElem?_precTest Q) (by simp [precLoopState])]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [precLoopState]
  have hmid : ∀ m ≤ N, run (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ m =
      ⟨(run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ m).pc + 1,
        (run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ m).regs⟩ :=
    fun m hm => run_middle (A := [Instr.dec (rR k k') 1
      ((precBody (k := k) (k' := k') Q).length + 2)])
      (C := [Instr.inc (rK k k') 0]) hin m hm
  have hbody : run (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ N =
      ⟨(precBody (k := k) (k' := k') Q).length + 1, precLoopState a idx rem acc'⟩ := by
    rw [hmid N (Nat.le_refl _), hex]
  refine ⟨N + 2, fun m hm => ?_, ?_⟩
  · rcases (show m = 0 ∨ (1 ≤ m ∧ m ≤ N) ∨ m = N + 1 by omega) with rfl | ⟨hm1, hm2⟩ | rfl
    · rw [run_zero, length_precLoop]
      exact show 0 < (precBody (k := k) (k' := k') Q).length + 2 by omega
    · rw [show m = 1 + (m - 1) by omega, run_add, run_one, hstep, hmid (m - 1) (by omega),
        length_precLoop]
      have := hin (m - 1) (by omega)
      exact show (run (precBody (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx rem acc⟩ (m - 1)).pc + 1 <
        (precBody (k := k) (k' := k') Q).length + 2 by omega
    · rw [show N + 1 = 1 + N by omega, run_add, run_one, hstep, hbody, length_precLoop]
      exact show (precBody (k := k) (k' := k') Q).length + 1 <
        (precBody (k := k) (k' := k') Q).length + 2 by omega
  · rw [show N + 2 = 1 + N + 1 by omega, run_add, run_add, run_one, run_one, hstep, hbody,
      step_inc (getElem?_precInc Q)]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [precLoopState]
/-- A halting run through a relocated middle segment forces that segment to halt. Kept local
until a second controller wants it. -/
theorem halts_middle {A B C : Program (k + k' + 32)} {regs : Fin (k + k' + 32) → ℕ}
    (h : Halts (A ++ shiftJumps A.length B ++ C) ⟨0 + A.length, regs⟩) : Halts B ⟨0, regs⟩ := by
  by_contra hn
  simp only [Halts, not_exists] at hn
  have hlt : ∀ m, (run B ⟨0, regs⟩ m).pc < B.length := fun m => Nat.lt_of_not_le (hn m)
  obtain ⟨M, hM⟩ := h
  rw [run_middle (n := M) (fun j _ => hlt j) M (Nat.le_refl _)] at hM
  have hle : (A ++ shiftJumps A.length B ++ C).length ≤ (run B ⟨0, regs⟩ M).pc + A.length := hM
  simp only [List.length_append, length_shiftJumps] at hle
  have := hlt M
  omega
/-- **Halting inversion.** A turn halts exactly when the step call converges and the next loop
head halts. -/
theorem precTurn_halts_iff {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc : ℕ) :
    Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ ↔
      ∃ acc' ∈ g (Nat.pair a (Nat.pair idx acc)),
        Halts (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a (idx + 1) rem acc'⟩ := by
  constructor
  · intro hh
    have hstep : step (precLoop (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx (rem + 1) acc⟩ = ⟨1, precLoopState a idx rem acc⟩ := by
      rw [step_dec_pos (getElem?_precTest Q) (by simp [precLoopState])]
      refine congrArg _ (funext fun r => ?_)
      rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        simp [precLoopState]
    have hnh : ¬ Halted (precLoop (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx (rem + 1) acc⟩ := by
      intro hc
      have hle : (precLoop (k := k) (k' := k') Q).length ≤ 0 := hc
      rw [length_precLoop] at hle
      omega
    have h1 : Halts (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ := by
      rw [← hstep]
      exact (halts_iff_step.mp hh).resolve_left hnh
    have hbody : Halts (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ :=
      halts_middle (A := [Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)])
        (C := [Instr.inc (rK k k') 0]) h1
    rw [precBody] at hbody
    obtain ⟨N1, i1, e1⟩ := run_precInner (k := k) (k' := k') a idx rem acc
    have hb1 := (halts_append_of_exits i1 (by rw [e1])).mp hbody
    rw [show (run (precInner (k := k) (k' := k')) ⟨0, precLoopState a idx rem acc⟩ N1).regs =
      precState2 a idx rem acc from by rw [e1]] at hb1
    obtain ⟨N2, i2, e2⟩ := run_precOuter (k := k) (k' := k') a idx rem acc
    have hb2 := (halts_append_of_exits i2 (by rw [e2])).mp hb1
    rw [show (run (precOuter (k := k) (k' := k')) ⟨0, precState2 a idx rem acc⟩ N2).regs =
      precState3 a idx rem acc from by rw [e2]] at hb2
    obtain ⟨N3, i3, e3⟩ := run_precSeedStep (k := k) (k' := k') a idx rem acc
    have hb3 := (halts_append_of_exits i3 (by rw [e3])).mp hb2
    rw [show (run (precSeedStep (k := k) (k' := k')) ⟨0, precState3 a idx rem acc⟩ N3).regs =
      precState4 a idx rem acc from by rw [e3]] at hb3
    have hdom := (hg.call_halts_iff embedStep_injective
      (regs := precState4 (k := k) (k' := k') a idx rem acc)
      (x := Nat.pair a (Nat.pair idx acc)) (by simp [precState4])
      (fun j hj => by simp [precState4, embedStep_injective.eq_iff, hj])).mp
      (halts_prefix_of_halts_append hb3)
    refine ⟨_, Part.get_mem hdom, ?_⟩
    obtain ⟨N, hin, hex⟩ := run_precTurn_succ (k := k) (k' := k') Q hg a idx rem acc _
      (Part.get_mem hdom)
    obtain ⟨M, hM⟩ := hh
    have hMN : N ≤ M := by
      by_contra hlt
      exact absurd hM (Nat.not_le.mpr (hin M (Nat.not_le.mp hlt)))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
    rw [run_add, hex] at hM
    exact ⟨d, hM⟩
  · rintro ⟨acc', hacc', hnext⟩
    obtain ⟨N, hin, hex⟩ := run_precTurn_succ (k := k) (k' := k') Q hg a idx rem acc acc' hacc'
    obtain ⟨M, hM⟩ := hnext
    exact ⟨N + M, by rw [run_add, hex]; exact hM⟩
/-- **Segment completeness.** The trailing `tail` is what makes the induction line up: the
inductive step runs the hypothesis at `tail + 1` and then appends one turn. -/
theorem run_precTurns {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a : ℕ) :
    ∀ q idx acc tail out, acc ∈ precSem f g a idx → out ∈ precSem f g a (idx + q) →
      ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
            ⟨0, precLoopState a idx (q + tail) acc⟩ m).pc <
          (precLoop (k := k) (k' := k') Q).length) ∧
        run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (q + tail) acc⟩ N =
          ⟨0, precLoopState a (idx + q) tail out⟩ := by
  intro q
  induction q with
  | zero =>
    intro idx acc tail out hacc hout
    rw [Nat.add_zero] at hout
    obtain rfl : out = acc := Part.mem_unique hout hacc
    refine ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    rw [run_zero, show (0 : ℕ) + tail = tail from Nat.zero_add tail,
      show idx + 0 = idx from Nat.add_zero idx]
  | succ q ih =>
    intro idx acc tail out hacc hout
    rw [show idx + (q + 1) = idx + q + 1 by omega] at hout
    obtain ⟨mid, hmid, hstep⟩ := mem_precSem_succ.mp hout
    obtain ⟨N1, i1, e1⟩ := ih idx acc (tail + 1) mid hacc hmid
    obtain ⟨N2, i2, e2⟩ :=
      run_precTurn_succ (k := k) (k' := k') Q hg a (idx + q) tail mid out hstep
    rw [show q + 1 + tail = q + (tail + 1) by omega]
    rw [show idx + (q + 1) = idx + q + 1 by omega]
    exact ⟨N1 + N2, run_segment_trans i1 e1 i2 e2⟩
/-- **The loop's exact exit**, from the initial head to the program's end. -/
theorem run_precLoop {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a acc out rem : ℕ)
    (hacc : acc ∈ precSem f g a 0) (hout : out ∈ precSem f g a rem) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a 0 rem acc⟩ m).pc < (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a 0 rem acc⟩ N =
        ⟨(precLoop (k := k) (k' := k') Q).length, precLoopState a rem 0 out⟩ := by
  obtain ⟨N1, i1, e1⟩ :=
    run_precTurns (k := k) (k' := k') Q hg a rem 0 acc 0 out hacc (by simpa using hout)
  rw [show rem + 0 = rem from Nat.add_zero rem] at e1 i1
  rw [show 0 + rem = rem from Nat.zero_add rem] at e1
  obtain ⟨N2, i2, e2⟩ := run_precTurn_zero (k := k) (k' := k') Q a rem out
  exact ⟨N1 + N2, run_segment_trans i1 e1 i2 e2⟩
/-- **Soundness.** A halting loop delivers a value of the recurrence at the final stage. -/
theorem precLoop_halts_mem {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a : ℕ) :
    ∀ rem idx acc, acc ∈ precSem f g a idx →
      Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ →
      ∃ out, out ∈ precSem f g a (idx + rem) := by
  intro rem
  induction rem with
  | zero => intro idx acc hacc _; exact ⟨acc, by simpa using hacc⟩
  | succ rem ih =>
    intro idx acc hacc hh
    obtain ⟨acc', hacc', hnext⟩ := (precTurn_halts_iff (k := k) (k' := k') Q hg a idx rem acc).mp hh
    obtain ⟨out, hout⟩ := ih (idx + 1) acc' (mem_precSem_step hacc hacc') hnext
    exact ⟨out, by rw [show idx + (rem + 1) = idx + 1 + rem by omega]; exact hout⟩
/-- **Halting is convergence at the final stage.** -/
theorem precLoop_halts_iff {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a acc rem : ℕ)
    (hacc : acc ∈ precSem f g a 0) :
    Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a 0 rem acc⟩ ↔
      (precSem f g a rem).Dom := by
  constructor
  · intro hh
    obtain ⟨out, hout⟩ := precLoop_halts_mem (k := k) (k' := k') Q hg a rem 0 acc hacc hh
    rw [Nat.zero_add] at hout
    exact Part.dom_iff_mem.mpr ⟨out, hout⟩
  · intro hd
    obtain ⟨N, _, hex⟩ :=
      run_precLoop (k := k) (k' := k') Q hg a acc ((precSem f g a rem).get hd) rem hacc
        (Part.get_mem hd)
    exact ⟨N, by rw [hex]; exact Nat.le_refl _⟩
/-- Put the input where `unpairLoop` will read it, then split it. -/
def precSplit : Program (k + k' + 32) :=
  seq (copy 0 (embedUnpair k k' 0) (rTmp k k'))
    (renameRegs (embedUnpair k k') unpairLoop)
/-- Move the two components into their registers and seed the base callee. -/
def precSeedBase : Program (k + k' + 32) :=
  seq (move (embedUnpair k k' 1) (rA k k'))
    (seq (move (embedUnpair k k' 2) (rR k k'))
      (copy (rA k k') (embedBase k k' 0) (rTmp k k')))
/-- Take the base answer as the initial accumulator and clear the input register. -/
def precSaveBase : Program (k + k' + 32) :=
  seq (move (embedBase k k' 0) (rAcc k k')) (clear 0)
/-- Discard the loop's bookkeeping and return the accumulator. -/
def precFinish : Program (k + k' + 32) :=
  seq (clear (rA k k'))
    (seq (clear (rK k k')) (seq (clear (rR k k')) (move (rAcc k k') 0)))
/-- The whole controller. -/
def precController : Program (k + k' + 32) :=
  seq (precSplit (k := k) (k' := k'))
    (seq (precSeedBase (k := k) (k' := k'))
      (seq (renameRegs (embedBase k k') P)
        (seq (precSaveBase (k := k) (k' := k'))
          (seq (precLoop (k := k) (k' := k') Q) (precFinish (k := k) (k' := k'))))))
/-- After the input has been copied to the unpairing block. -/
def precCtlA (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedUnpair k k' 0 then x else if r = 0 then x else 0
/-- After unpairing: the two components still inside the block. -/
def precCtlB (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedUnpair k k' 1 then x.unpair.1
    else if r = embedUnpair k k' 2 then x.unpair.2
    else if r = 0 then x else 0
/-- After the components are moved out and the base callee is seeded. -/
def precCtlC (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedBase k k' 0 then x.unpair.1
    else if r = rA k k' then x.unpair.1 else if r = rR k k' then x.unpair.2
    else if r = 0 then x else 0
/-- After the base call. -/
def precCtlD (x acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedBase k k' 0 then acc
    else if r = rA k k' then x.unpair.1 else if r = rR k k' then x.unpair.2
    else if r = 0 then x else 0
theorem run_precSplit (x : ℕ) :
    ∃ N, (∀ m < N, (run (precSplit (k := k) (k' := k'))
          ⟨0, unaryConfig (k + k' + 31) x⟩ m).pc < (precSplit (k := k) (k' := k')).length) ∧
      run (precSplit (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 31) x⟩ N =
        ⟨(precSplit (k := k) (k' := k')).length, precCtlB x⟩ := by
  rw [precSplit]
  obtain ⟨N1, i1, e1⟩ :=
    realises_copy (r := (0 : Fin (k + k' + 32))) (s := embedUnpair k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp) (unaryConfig (k + k' + 31) x)
  have e1' : run (copy 0 (embedUnpair k k' 0) (rTmp k k'))
      ⟨0, unaryConfig (k + k' + 31) x⟩ N1 =
      ⟨(copy 0 (embedUnpair k k' 0) (rTmp k k')).length, precCtlA x⟩ := by
    rw [e1]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [unaryConfig, precCtlA, embedUnpair_injective.eq_iff]
  obtain ⟨N2, hu2, hu3⟩ := run_unpairLoop x
  obtain ⟨i2, e2⟩ :=
    run_renameRegs_of_exit embedUnpair_injective hu2 hu3
      (regs := precCtlA (k := k) (k' := k') x)
      (fun i => by
        rcases (show i = 0 ∨ i ≠ 0 by tauto) with rfl | hi
        · simp [precCtlA, unaryConfig]
        · simp [precCtlA, unaryConfig, embedUnpair_injective.eq_iff, hi])
  have e2' : run (renameRegs (embedUnpair k k') unpairLoop) ⟨0, precCtlA x⟩ N2 =
      ⟨(renameRegs (embedUnpair k k') unpairLoop).length, precCtlB x⟩ := by
    rw [e2]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.2.2 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedPairA_ne_embedUnpair i j).symm hj)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedPairB_ne_embedUnpair i j).symm hj)]
      simp [precCtlA, precCtlB]
    · rw [embedUnpair_injective.extend_apply]
      simp only [precCtlB]
      fin_cases i <;> simp [embedUnpair_injective.eq_iff]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedUnpair_ne_embedBase j i) hj)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedUnpair_ne_embedStep j i) hj)]
      simp [precCtlA, precCtlB]
  exact ⟨N1 + N2, join_exit i1 e1' i2 e2'⟩
theorem run_precSeedBase (x : ℕ) :
    ∃ N, (∀ m < N, (run (precSeedBase (k := k) (k' := k')) ⟨0, precCtlB x⟩ m).pc <
        (precSeedBase (k := k) (k' := k')).length) ∧
      run (precSeedBase (k := k) (k' := k')) ⟨0, precCtlB x⟩ N =
        ⟨(precSeedBase (k := k) (k' := k')).length, precCtlC x⟩ := by
  rw [precSeedBase]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := embedUnpair k k' 1) (s := rA k k') (by simp)).seq
      ((realises_move (r := embedUnpair k k' 2) (s := rR k k') (by simp)).seq
        (realises_copy (r := rA k k') (s := embedBase k k' 0) (t := rTmp k k')
          (by simp) (by simp) (by simp)))) (precCtlB (k := k) (k' := k') x)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC, embedUnpair_injective.eq_iff]
  · simp [precCtlB, precCtlC]
  · simp [precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · fin_cases i <;> simp [precCtlB, precCtlC, embedUnpair_injective.eq_iff]
  · by_cases hi : i = 0
    · subst hi; simp [precCtlB, precCtlC]
    · simp [precCtlB, precCtlC, embedBase_injective.eq_iff, hi]
  · simp [precCtlB, precCtlC]
theorem callState_precCtlC (x acc : ℕ) :
    callState (embedBase k k') (precCtlC (k := k) (k' := k') x) acc = precCtlD x acc := by
  classical
  funext r
  by_cases hrng : ∃ i, r = embedBase k k' i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply embedBase_injective]
    by_cases hi : i = 0
    · subst hi; simp [precCtlD]
    · rw [unaryConfig_of_ne hi]
      simp [precCtlD, embedBase_injective.eq_iff, hi]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [precCtlC, precCtlD, hrng 0]
theorem run_precSaveBase (x acc : ℕ) :
    ∃ N, (∀ m < N, (run (precSaveBase (k := k) (k' := k')) ⟨0, precCtlD x acc⟩ m).pc <
        (precSaveBase (k := k) (k' := k')).length) ∧
      run (precSaveBase (k := k) (k' := k')) ⟨0, precCtlD x acc⟩ N =
        ⟨(precSaveBase (k := k) (k' := k')).length,
          precLoopState x.unpair.1 0 x.unpair.2 acc⟩ := by
  rw [precSaveBase]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := embedBase k k' 0) (s := rAcc k k') (by simp)).seq
      (realises_clear (0 : Fin (k + k' + 32)))) (precCtlD (k := k) (k' := k') x acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · by_cases hi : i = 0
    · subst hi; simp [precCtlD, precLoopState]
    · simp [precCtlD, precLoopState, embedBase_injective.eq_iff, hi]
  · simp [precCtlD, precLoopState]
theorem run_precFinish (a n out : ℕ) :
    ∃ N, (∀ m < N, (run (precFinish (k := k) (k' := k'))
          ⟨0, precLoopState a n 0 out⟩ m).pc < (precFinish (k := k) (k' := k')).length) ∧
      run (precFinish (k := k) (k' := k')) ⟨0, precLoopState a n 0 out⟩ N =
        ⟨(precFinish (k := k) (k' := k')).length, unaryConfig (k + k' + 31) out⟩ := by
  rw [precFinish]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (rA k k')).seq
      ((realises_clear (rK k k')).seq
        ((realises_clear (rR k k')).seq
          (realises_move (r := rAcc k k') (s := (0 : Fin (k + k' + 32))) (by simp)))))
      (precLoopState (k := k) (k' := k') a n 0 out)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precLoopState, unaryConfig]
theorem CleanPartComputesUnary.prec {f g : ℕ →. ℕ} (hf : CleanPartComputesUnary P f)
    (hg : CleanPartComputesUnary Q g) :
    CleanPartComputesUnary (precController (k := k) (k' := k') P Q)
      fun x => precSem f g x.unpair.1 x.unpair.2 := by
  intro x
  have hclean : ∀ i, i ≠ 0 → precCtlC (k := k) (k' := k') x (embedBase k k' i) = 0 :=
    fun i hi => by simp [precCtlC, embedBase_injective.eq_iff, hi]
  have hseed : precCtlC (k := k) (k' := k') x (embedBase k k' 0) = x.unpair.1 := by simp [precCtlC]
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨acc, hacc⟩ := mem_precSem_base hy
    obtain ⟨N1, i1, e1⟩ := run_precSplit (k := k) (k' := k') x
    obtain ⟨N2, i2, e2⟩ := run_precSeedBase (k := k) (k' := k') x
    obtain ⟨N3, i3, e3⟩ := hf.call_exit embedBase_injective hseed hclean hacc
    rw [callState_precCtlC] at e3
    obtain ⟨N4, i4, e4⟩ := run_precSaveBase (k := k) (k' := k') x acc
    obtain ⟨N5, i5, e5⟩ :=
      run_precLoop (k := k) (k' := k') Q hg x.unpair.1 acc y x.unpair.2 hacc hy
    obtain ⟨N6, i6, e6⟩ := run_precFinish (k := k) (k' := k') x.unpair.1 x.unpair.2 y
    obtain ⟨j56, f56⟩ := join_exit i5 e5 i6 e6
    obtain ⟨j456, f456⟩ := join_exit i4 e4 j56 f56
    obtain ⟨j3456, f3456⟩ := join_exit i3 e3 j456 f456
    obtain ⟨j23456, f23456⟩ := join_exit i2 e2 j3456 f3456
    exact ⟨N1 + (N2 + (N3 + (N4 + (N5 + N6)))), join_exit i1 e1 j23456 f23456⟩
  · obtain ⟨N1, i1, e1⟩ := run_precSplit (k := k) (k' := k') x
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (precSplit (k := k) (k' := k'))
      ⟨0, unaryConfig (k + k' + 31) x⟩ N1).regs = precCtlB x from by rw [e1]] at h1
    obtain ⟨N2, i2, e2⟩ := run_precSeedBase (k := k) (k' := k') x
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (precSeedBase (k := k) (k' := k'))
      ⟨0, precCtlB x⟩ N2).regs = precCtlC x from by rw [e2]] at h2
    have hdom := (hf.call_halts_iff embedBase_injective hseed hclean).mp
      (halts_prefix_of_halts_append h2)
    obtain ⟨N3, i3, e3⟩ := hf.call_exit embedBase_injective hseed hclean (Part.get_mem hdom)
    rw [callState_precCtlC] at e3
    have h3 := (halts_append_of_exits i3 (by rw [e3])).mp h2
    rw [show (run (renameRegs (embedBase k k') P) ⟨0, precCtlC x⟩ N3).regs =
      precCtlD x ((f x.unpair.1).get hdom) from by rw [e3]] at h3
    obtain ⟨N4, i4, e4⟩ := run_precSaveBase (k := k) (k' := k') x ((f x.unpair.1).get hdom)
    have h4 := (halts_append_of_exits i4 (by rw [e4])).mp h3
    rw [show (run (precSaveBase (k := k) (k' := k'))
      ⟨0, precCtlD x ((f x.unpair.1).get hdom)⟩ N4).regs =
      precLoopState x.unpair.1 0 x.unpair.2 ((f x.unpair.1).get hdom) from by rw [e4]] at h4
    exact (precLoop_halts_iff (k := k) (k' := k') Q hg x.unpair.1 ((f x.unpair.1).get hdom)
      x.unpair.2 (Part.get_mem hdom)).mp (halts_prefix_of_halts_append h4)
/-- **`Code.prec`.** A `congr` corollary of the closure theorem, through `eval_prec_unpair`. -/
theorem CleanPartComputesUnary.codePrec {cf cg : Code} (hf : CleanPartComputesUnary P cf.eval)
    (hg : CleanPartComputesUnary Q cg.eval) :
    CleanPartComputesUnary (precController (k := k) (k' := k') P Q) (Code.prec cf cg).eval :=
  (CleanPartComputesUnary.prec (k := k) (k' := k') P Q hf hg).congr fun x =>
    (eval_prec_unpair cf cg x).symm
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.CodeRfind
section
namespace Hilbert10
namespace RegisterMachine
open Nat.Partrec (Code)
/-- Minimisation from an offset, named. -/
def rfindSem (f : ℕ →. ℕ) (a m : ℕ) : Part ℕ :=
  (Nat.rfind fun n => (fun z => z = 0) <$> f (Nat.pair a (n + m))).map (· + m)
/-- The predicate the search minimises, spelled out: `true` means the callee returned zero. -/
theorem mem_map_decide_true {f : ℕ →. ℕ} {u : ℕ} :
    true ∈ ((fun z => decide (z = 0)) <$> f u) ↔ 0 ∈ f u := by
  rw [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨z, hz, hz0⟩
    have hz' : z = 0 := by simpa using hz0
    exact hz' ▸ hz
  · intro h
    exact ⟨0, h, by simp⟩
theorem mem_map_decide_false {f : ℕ →. ℕ} {u : ℕ} :
    false ∈ ((fun z => decide (z = 0)) <$> f u) ↔ ∃ z ∈ f u, z ≠ 0 := by
  rw [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz, by simpa using hz0⟩
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz, by simpa using hz0⟩
/-- **The search characterisation**, counting unsuccessful turns. -/
theorem mem_rfindSem {f : ℕ →. ℕ} {a m y : ℕ} :
    y ∈ rfindSem f a m ↔
      ∃ q, y = q + m ∧ 0 ∈ f (Nat.pair a (q + m)) ∧
        ∀ j < q, ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0 := by
  rw [rfindSem, Part.mem_map_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hsearch := (Nat.mem_rfind (p := fun n =>
      (fun z => decide (z = 0)) <$> f (Nat.pair a (n + m)))).mp hq
    exact ⟨q, rfl, mem_map_decide_true.mp hsearch.1,
      fun j hj => mem_map_decide_false.mp (hsearch.2 hj)⟩
  · rintro ⟨q, rfl, hq, hmin⟩
    exact ⟨q, Nat.mem_rfind.mpr ⟨mem_map_decide_true.mpr hq,
      fun {j} hj => mem_map_decide_false.mpr (hmin j hj)⟩, rfl⟩
/-- **The bridge.** `Code.rfind'`'s evaluation on a paired input is the named search. -/
theorem eval_rfind_eq (cf : Code) (a m : ℕ) :
    (Code.rfind' cf).eval (Nat.pair a m) = rfindSem cf.eval a m := by
  rw [Code.eval, Nat.unpaired, Nat.unpair_pair]
  rfl
/-- The same for an arbitrary input, which is what the machine receives. -/
theorem eval_rfind_unpair (cf : Code) (x : ℕ) :
    (Code.rfind' cf).eval x = rfindSem cf.eval x.unpair.1 x.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact eval_rfind_eq cf _ _
variable (k)
/-- The parameter. -/ def sA : Fin (k + 20) := ⟨1, by omega⟩
/-- The current candidate. -/ def sC : Fin (k + 20) := ⟨2, by omega⟩
/-- The temporary. -/ def sT : Fin (k + 20) := ⟨3, by omega⟩
/-- The pairing block. -/
def sPair (i : Fin 9) : Fin (k + 20) := ⟨4 + i.val, by omega⟩
/-- The unpairing block. -/
def sUnpair (i : Fin 6) : Fin (k + 20) := ⟨13 + i.val, by omega⟩
/-- The predicate callee's block. -/
def sCall (i : Fin (k + 1)) : Fin (k + 20) := ⟨19 + i.val, by omega⟩
variable {k}
@[simp] theorem sA_val : (sA k).val = 1 := rfl
@[simp] theorem sC_val : (sC k).val = 2 := rfl
@[simp] theorem sT_val : (sT k).val = 3 := rfl
@[simp] theorem sPair_val (i : Fin 9) : (sPair k i).val = 4 + i.val := rfl
@[simp] theorem sUnpair_val (i : Fin 6) : (sUnpair k i).val = 13 + i.val := rfl
@[simp] theorem sCall_val (i : Fin (k + 1)) : (sCall k i).val = 19 + i.val := rfl
theorem sPair_injective : Function.Injective (sPair k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem sUnpair_injective : Function.Injective (sUnpair k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem sCall_injective : Function.Injective (sCall k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
/-- **The layout is exhaustive**: `4 + 9 + 6 + (k+1) = k + 20`. -/
theorem sLayout_cases (r : Fin (k + 20)) :
    r = 0 ∨ r = sA k ∨ r = sC k ∨ r = sT k ∨ (∃ i, r = sPair k i) ∨
      (∃ i, r = sUnpair k i) ∨ ∃ i, r = sCall k i := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ (4 ≤ r.val ∧ r.val ≤ 12) ∨
      (13 ≤ r.val ∧ r.val ≤ 18) ∨ 19 ≤ r.val by omega) with h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 13, by omega⟩, Fin.ext (by simp; omega)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 19, by omega⟩, Fin.ext (by simp; omega)⟩)))))
@[local simp] theorem sFixed_ne :
    (0 : Fin (k + 20)) ≠ sA k ∧ (0 : Fin (k + 20)) ≠ sC k ∧ (0 : Fin (k + 20)) ≠ sT k ∧
    sA k ≠ sC k ∧ sA k ≠ sT k ∧ sC k ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; simp at this)
@[local simp] theorem sFixed_ne' :
    sA k ≠ (0 : Fin (k + 20)) ∧ sC k ≠ (0 : Fin (k + 20)) ∧ sT k ≠ (0 : Fin (k + 20)) ∧
    sC k ≠ sA k ∧ sT k ≠ sA k ∧ sT k ≠ sC k :=
  ⟨sFixed_ne.1.symm, sFixed_ne.2.1.symm, sFixed_ne.2.2.1.symm, sFixed_ne.2.2.2.1.symm,
    sFixed_ne.2.2.2.2.1.symm, sFixed_ne.2.2.2.2.2.symm⟩
@[local simp] theorem sPair_ne_fixed (i : Fin 9) :
    sPair k i ≠ 0 ∧ sPair k i ≠ sA k ∧ sPair k i ≠ sC k ∧ sPair k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem sUnpair_ne_fixed (i : Fin 6) :
    sUnpair k i ≠ 0 ∧ sUnpair k i ≠ sA k ∧ sUnpair k i ≠ sC k ∧ sUnpair k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem sCall_ne_fixed (i : Fin (k + 1)) :
    sCall k i ≠ 0 ∧ sCall k i ≠ sA k ∧ sCall k i ≠ sC k ∧ sCall k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem sPair_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + 20)) ≠ sPair k i ∧ sA k ≠ sPair k i ∧ sC k ≠ sPair k i ∧ sT k ≠ sPair k i :=
  ⟨(sPair_ne_fixed i).1.symm, (sPair_ne_fixed i).2.1.symm, (sPair_ne_fixed i).2.2.1.symm,
    (sPair_ne_fixed i).2.2.2.symm⟩
@[local simp] theorem sUnpair_ne_fixed' (i : Fin 6) :
    (0 : Fin (k + 20)) ≠ sUnpair k i ∧ sA k ≠ sUnpair k i ∧ sC k ≠ sUnpair k i ∧
      sT k ≠ sUnpair k i :=
  ⟨(sUnpair_ne_fixed i).1.symm, (sUnpair_ne_fixed i).2.1.symm, (sUnpair_ne_fixed i).2.2.1.symm,
    (sUnpair_ne_fixed i).2.2.2.symm⟩
@[local simp] theorem sCall_ne_fixed' (i : Fin (k + 1)) :
    (0 : Fin (k + 20)) ≠ sCall k i ∧ sA k ≠ sCall k i ∧ sC k ≠ sCall k i ∧ sT k ≠ sCall k i :=
  ⟨(sCall_ne_fixed i).1.symm, (sCall_ne_fixed i).2.1.symm, (sCall_ne_fixed i).2.2.1.symm,
    (sCall_ne_fixed i).2.2.2.symm⟩
@[local simp] theorem sPair_ne_sUnpair (i : Fin 9) (j : Fin 6) : sPair k i ≠ sUnpair k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem sPair_ne_sCall (i : Fin 9) (j : Fin (k + 1)) : sPair k i ≠ sCall k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem sUnpair_ne_sCall (i : Fin 6) (j : Fin (k + 1)) : sUnpair k i ≠ sCall k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem sUnpair_ne_sPair (j : Fin 6) (i : Fin 9) : sUnpair k j ≠ sPair k i :=
  (sPair_ne_sUnpair i j).symm
@[local simp] theorem sCall_ne_sPair (j : Fin (k + 1)) (i : Fin 9) : sCall k j ≠ sPair k i :=
  (sPair_ne_sCall i j).symm
@[local simp] theorem sCall_ne_sUnpair (j : Fin (k + 1)) (i : Fin 6) : sCall k j ≠ sUnpair k i :=
  (sUnpair_ne_sCall i j).symm

variable (Cf : Program (k + 1))
/-- Compute `Nat.pair a c` in the pairing block. -/
def rfindPairUp : Program (k + 20) :=
  seq (copy (sA k) (sPair k 0) (sT k))
    (seq (copy (sC k) (sPair k 1) (sT k)) (renameRegs (sPair k) pairMachine))
/-- Hand it to the callee and give the pairing block back clean. -/
def rfindSeedCall : Program (k + 20) :=
  seq (copy (sPair k 2) (sCall k 0) (sT k))
    (seq (clear (sPair k 0)) (seq (clear (sPair k 1)) (clear (sPair k 2))))
/-- One evaluation of the predicate at the current candidate. -/
def rfindBody : Program (k + 20) :=
  seq (rfindPairUp (k := k)) (seq (rfindSeedCall (k := k)) (renameRegs (sCall k) Cf))
/-- The search: evaluate, and on a nonzero answer discard it, step the candidate and repeat.

The `dec` at `rfindBody.length` is the branch — a zero answer leaves the loop, anything else
falls into the drain and then the increment, which also jumps back. -/
def rfindLoop : Program (k + 20) :=
  rfindBody (k := k) Cf ++
    [Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 3),
      Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 2),
      Instr.inc (sC k) 0]
theorem length_rfindLoop :
    (rfindLoop (k := k) Cf).length = (rfindBody (k := k) Cf).length + 3 := by
  simp [rfindLoop]
/-- Split the input. -/
def rfindSplit : Program (k + 20) :=
  seq (copy 0 (sUnpair k 0) (sT k)) (renameRegs (sUnpair k) unpairLoop)
/-- Move the parameter and the initial candidate into place. -/
def rfindSeed : Program (k + 20) :=
  seq (move (sUnpair k 1) (sA k)) (seq (move (sUnpair k 2) (sC k)) (clear 0))
/-- Return the candidate the search stopped at. -/
def rfindFinish : Program (k + 20) := seq (clear (sA k)) (move (sC k) 0)
/-- The whole controller. -/
def rfindController : Program (k + 20) :=
  seq (rfindSplit (k := k))
    (seq (rfindSeed (k := k)) (seq (rfindLoop (k := k) Cf) (rfindFinish (k := k))))
variable {Cf}
/-- The register file at a loop head. -/
def searchState (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c else 0
/-- After the pairing: the candidate's argument built. -/
def searchPaired (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sPair k 0 then a else if r = sPair k 1 then c
    else if r = sPair k 2 then Nat.pair a c else 0
/-- After the callee is seeded and the pairing block cleaned. -/
def searchSeeded (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sCall k 0 then Nat.pair a c else 0
/-- After the call. -/
def searchAnswered (a c z : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sCall k 0 then z else 0
/-- After the parameter reaches the pairing block. -/
def searchPairA (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sPair k 0 then a
    else if r = sA k then a else if r = sC k then c else 0
/-- After the candidate reaches it. -/
def searchPairB (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sPair k 1 then c else if r = sPair k 0 then a
    else if r = sA k then a else if r = sC k then c else 0
theorem searchPairB_comp_sPair (a c : ℕ) :
    searchPairB (k := k) a c ∘ sPair k = fun i => if i = 0 then a else if i = 1 then c else 0 := by
  funext i
  fin_cases i <;> simp [searchPairB, sPair_injective.eq_iff]
theorem run_rfindPairUp_copyA (a c : ℕ) :
    ∃ N, (∀ m < N, (run (copy (sA k) (sPair k 0) (sT k)) ⟨0, searchState a c⟩ m).pc <
        (copy (sA k) (sPair k 0) (sT k)).length) ∧
      run (copy (sA k) (sPair k 0) (sT k)) ⟨0, searchState a c⟩ N =
        ⟨(copy (sA k) (sPair k 0) (sT k)).length, searchPairA a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := sA k) (s := sPair k 0) (t := sT k) (by simp) (by simp) (by simp)
      (searchState (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchState, searchPairA, sPair_injective.eq_iff]
theorem run_rfindPairUp_copyC (a c : ℕ) :
    ∃ N, (∀ m < N, (run (copy (sC k) (sPair k 1) (sT k)) ⟨0, searchPairA a c⟩ m).pc <
        (copy (sC k) (sPair k 1) (sT k)).length) ∧
      run (copy (sC k) (sPair k 1) (sT k)) ⟨0, searchPairA a c⟩ N =
        ⟨(copy (sC k) (sPair k 1) (sT k)).length, searchPairB a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := sC k) (s := sPair k 1) (t := sT k) (by simp) (by simp) (by simp)
      (searchPairA (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchPairA, searchPairB, sPair_injective.eq_iff]
theorem run_rfindPairUp_pair (a c : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (sPair k) pairMachine) ⟨0, searchPairB a c⟩ m).pc <
        (renameRegs (sPair k) pairMachine).length) ∧
      run (renameRegs (sPair k) pairMachine) ⟨0, searchPairB a c⟩ N =
        ⟨(renameRegs (sPair k) pairMachine).length, searchPaired a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState sPair_injective) (searchPairB (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_apply sPair_injective, searchPairB_comp_sPair]
    simp only [searchPaired]
    fin_cases i <;> simp [sPair_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [searchPairB, searchPaired]
theorem run_rfindPairUp (a c : ℕ) :
    ∃ N, (∀ m < N, (run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ m).pc <
        (rfindPairUp (k := k)).length) ∧
      run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ N =
        ⟨(rfindPairUp (k := k)).length, searchPaired a c⟩ := by
  rw [rfindPairUp]
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp_copyA (k := k) a c
  obtain ⟨N2, i2, e2⟩ := run_rfindPairUp_copyC (k := k) a c
  obtain ⟨N3, i3, e3⟩ := run_rfindPairUp_pair (k := k) a c
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩
theorem run_rfindSeedCall (a c : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ m).pc <
        (rfindSeedCall (k := k)).length) ∧
      run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ N =
        ⟨(rfindSeedCall (k := k)).length, searchSeeded a c⟩ := by
  rw [rfindSeedCall]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_copy (r := sPair k 2) (s := sCall k 0) (t := sT k)
        (by simp) (by simp) (by simp)).seq
      ((realises_clear (sPair k 0)).seq
        ((realises_clear (sPair k 1)).seq (realises_clear (sPair k 2)))))
      (searchPaired (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · fin_cases i <;> simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · by_cases hi : i = 0
    · subst hi; simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
    · simp [searchPaired, searchSeeded, sCall_injective.eq_iff, hi]
theorem callState_searchSeeded (a c z : ℕ) :
    callState (sCall k) (searchSeeded (k := k) a c) z = searchAnswered a c z := by
  classical
  funext r
  by_cases hrng : ∃ i, r = sCall k i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply sCall_injective]
    by_cases hi : i = 0
    · subst hi; simp [searchAnswered]
    · rw [unaryConfig_of_ne hi]
      simp [searchAnswered, sCall_injective.eq_iff, hi]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [searchSeeded, searchAnswered, hrng 0]
/-- **One evaluation of the predicate.** -/
theorem run_rfindBody {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c z : ℕ)
    (hz : z ∈ f (Nat.pair a c)) :
    ∃ N, (∀ m < N, (run (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindBody (k := k) Cf).length) ∧
      run (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ N =
        ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ := by
  rw [rfindBody]
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp (k := k) a c
  obtain ⟨N2, i2, e2⟩ := run_rfindSeedCall (k := k) a c
  obtain ⟨N3, i3, e3⟩ :=
    hf.call_exit sCall_injective (regs := searchSeeded (k := k) a c)
      (x := Nat.pair a c) (by simp [searchSeeded])
      (fun i hi => by simp [searchSeeded, sCall_injective.eq_iff, hi]) hz
  rw [callState_searchSeeded] at e3
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩
theorem getElem?_sBranch :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length]? =
      some (Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 3)) := by
  rw [rfindLoop, List.getElem?_append_right (Nat.le_refl _)]
  simp
theorem getElem?_sDrain :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length + 1]? =
      some (Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 2)) := by
  rw [rfindLoop, List.getElem?_append_right (by omega)]
  simp
theorem getElem?_sInc :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length + 2]? =
      some (Instr.inc (sC k) 0) := by
  rw [rfindLoop, List.getElem?_append_right (by omega)]
  simp
theorem run_body_in_loop {S : Fin (k + 20) → ℕ} {N : ℕ}
    (hin : ∀ m < N, (run (rfindBody (k := k) Cf) ⟨0, S⟩ m).pc <
      (rfindBody (k := k) Cf).length) (m : ℕ) (hm : m ≤ N) :
    run (rfindLoop (k := k) Cf) ⟨0, S⟩ m = run (rfindBody (k := k) Cf) ⟨0, S⟩ m := by
  rw [rfindLoop, run_append_of_lt (fun j hj => hin j (by omega))]
/-- **Zero turn.** The predicate answered zero, so the branch leaves the loop at the current
candidate. -/
theorem run_rfindTurn_zero {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c : ℕ)
    (hz : 0 ∈ f (Nat.pair a c)) :
    ∃ N, (∀ m < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
        ⟨(rfindLoop (k := k) Cf).length, searchState a c⟩ := by
  obtain ⟨N, hin, hex⟩ := run_rfindBody (k := k) hf a c 0 hz
  have hb : run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c 0⟩ := by
    rw [run_body_in_loop hin N (Nat.le_refl _), hex]
  refine ⟨N + 1, fun j hj => ?_, ?_⟩
  · rcases (show j ≤ N by omega).lt_or_eq with hlt | rfl
    · rw [run_body_in_loop hin j (by omega), length_rfindLoop]
      have := hin j hlt
      omega
    · rw [hb, length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length < (rfindBody (k := k) Cf).length + 3 by omega
  · rw [show N + 1 = N + 1 from rfl, run_add, hb, run_one,
      step_dec_zero (getElem?_sBranch (Cf := Cf)) (by simp [searchAnswered]), length_rfindLoop]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [searchAnswered, searchState]
/-- **Nonzero turn.** The predicate answered something else, so the loop discards it, steps the
candidate and returns to the head. The step count is positive, which is what the halting-time
induction needs. -/
theorem run_rfindTurn_ne {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c z : ℕ)
    (hzm : z ∈ f (Nat.pair a c)) (hz : z ≠ 0) :
    ∃ N, 0 < N ∧ (∀ m < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N = ⟨0, searchState a (c + 1)⟩ := by
  obtain ⟨N, hin, hex⟩ := run_rfindBody (k := k) hf a c z hzm
  have hval : searchAnswered (k := k) a c z (sCall k 0) = z := by simp [searchAnswered]
  have hb : run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ := by
    rw [run_body_in_loop hin N (Nat.le_refl _), hex]
  have hstep : step (rfindLoop (k := k) Cf)
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ =
      ⟨(rfindBody (k := k) Cf).length + 1,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1)⟩ := by
    rw [step_dec_pos (getElem?_sBranch (Cf := Cf)) (by rw [hval]; exact hz), hval]
  have hdrain : run (rfindLoop (k := k) Cf)
      ⟨(rfindBody (k := k) Cf).length + 1,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1)⟩ z =
      ⟨(rfindBody (k := k) Cf).length + 2,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) 0⟩ := by
    have h := run_drain (getElem?_sDrain (Cf := Cf))
      (Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1))
    rw [Function.update_self, Function.update_idem,
      show z - 1 + 1 = z from by omega] at h
    exact h
  refine ⟨N + (1 + (z + 1)), by omega, fun j hj => ?_, ?_⟩
  · rcases (show j ≤ N ∨ (N + 1 ≤ j ∧ j ≤ N + z) ∨ j = N + 1 + z by omega)
      with hle | ⟨h1, h2⟩ | rfl
    · rcases hle.lt_or_eq with hlt | rfl
      · rw [run_body_in_loop hin j (by omega), length_rfindLoop]
        have := hin j hlt
        omega
      · rw [hb, length_rfindLoop]
        exact show (rfindBody (k := k) Cf).length < (rfindBody (k := k) Cf).length + 3 by omega
    · rw [show j = N + 1 + (j - N - 1) by omega, run_add, run_add, run_one, hb, hstep,
        run_drain_partial (getElem?_sDrain (Cf := Cf)) _ (j - N - 1)
          (by rw [Function.update_self]; omega), length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length + 1 <
        (rfindBody (k := k) Cf).length + 3 by omega
    · rw [show N + 1 + z = N + 1 + z from rfl, run_add, run_add, run_one, hb, hstep, hdrain,
        length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length + 2 <
        (rfindBody (k := k) Cf).length + 3 by omega
  · rw [show N + (1 + (z + 1)) = N + 1 + z + 1 by omega, run_add, run_add, run_add,
      run_one, run_one, hb, hstep, hdrain, step_inc (getElem?_sInc (Cf := Cf))]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · by_cases hi : i = 0
      · subst hi; simp [searchAnswered, searchState]
      · simp [searchAnswered, searchState, sCall_injective.eq_iff, hi]
/-- A halting loop forces the predicate to converge at the current candidate. -/
theorem rfindLoop_call_dom {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c : ℕ)
    (hh : Halts (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩) : (f (Nat.pair a c)).Dom := by
  have hbody : Halts (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ := by
    rw [rfindLoop] at hh
    exact halts_prefix_of_halts_append hh
  rw [rfindBody] at hbody
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp (k := k) a c
  have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hbody
  rw [show (run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ N1).regs =
    searchPaired a c from by rw [e1]] at h1
  obtain ⟨N2, i2, e2⟩ := run_rfindSeedCall (k := k) a c
  have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
  rw [show (run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ N2).regs =
    searchSeeded a c from by rw [e2]] at h2
  exact (hf.call_halts_iff sCall_injective (regs := searchSeeded (k := k) a c)
    (x := Nat.pair a c) (by simp [searchSeeded])
    (fun i hi => by simp [searchSeeded, sCall_injective.eq_iff, hi])).mp h2
/-- **Soundness, with an explicit halting time.** A loop that halts at time `N` from candidate
`q + m` exhibits a stopping point `d ≥ q`, together with the failures in between. -/
theorem rfindLoop_sound_at {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    ∀ N q, Halted (rfindLoop (k := k) Cf)
        (run (rfindLoop (k := k) Cf) ⟨0, searchState a (q + m)⟩ N) →
      ∃ d, 0 ∈ f (Nat.pair a (d + m)) ∧ q ≤ d ∧
        ∀ j, q ≤ j → j < d → ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro q hN
    have hdom := rfindLoop_call_dom (k := k) hf a (q + m) ⟨N, hN⟩
    by_cases hz : (f (Nat.pair a (q + m))).get hdom = 0
    · exact ⟨q, hz ▸ Part.get_mem hdom, Nat.le_refl q,
        fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
    · obtain ⟨steps, hpos, hin, hex⟩ :=
        run_rfindTurn_ne (k := k) hf a (q + m) _ (Part.get_mem hdom) hz
      have hle : steps ≤ N := by
        by_contra hlt
        exact absurd hN (Nat.not_le.mpr (hin N (Nat.not_le.mp hlt)))
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [run_add, hex] at hN
      have hnext : Halted (rfindLoop (k := k) Cf)
          (run (rfindLoop (k := k) Cf) ⟨0, searchState a (q + 1 + m)⟩ t) := by
        rw [show q + 1 + m = q + m + 1 from by omega]
        exact hN
      obtain ⟨d, hd0, hdq, hdj⟩ := ih t (by omega) (q + 1) hnext
      refine ⟨d, hd0, by omega, fun j h1 h2 => ?_⟩
      rcases (show j = q ∨ q + 1 ≤ j by omega) with rfl | h3
      · exact ⟨_, Part.get_mem hdom, hz⟩
      · exact hdj j h3 h2
/-- **Segment completeness.** Given `q` failures, the loop walks from candidate `m` to `q + m`. -/
theorem run_rfindFailures {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    ∀ q, (∀ j < q, ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0) →
      ∃ steps, (∀ s < steps, (run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ s).pc <
          (rfindLoop (k := k) Cf).length) ∧
        run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ steps =
          ⟨0, searchState a (q + m)⟩ := by
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨0, fun s hs => absurd hs (Nat.not_lt_zero s), ?_⟩
    rw [run_zero, show (0 : ℕ) + m = m from Nat.zero_add m]
  | succ q ih =>
    intro hfail
    obtain ⟨s1, i1, e1⟩ := ih (fun j hj => hfail j (by omega))
    obtain ⟨z, hz, hz0⟩ := hfail q (by omega)
    obtain ⟨s2, _, i2, e2⟩ := run_rfindTurn_ne (k := k) hf a (q + m) z hz hz0
    rw [show q + m + 1 = q + 1 + m from by omega] at e2
    exact ⟨s1 + s2, run_segment_trans i1 e1 i2 e2⟩
/-- **The loop's exact exit.** -/
theorem run_rfindLoop {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m y : ℕ)
    (hy : y ∈ rfindSem f a m) :
    ∃ N, (∀ s < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ s).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ N =
        ⟨(rfindLoop (k := k) Cf).length, searchState a y⟩ := by
  obtain ⟨q, rfl, hq, hmin⟩ := mem_rfindSem.mp hy
  obtain ⟨s1, i1, e1⟩ := run_rfindFailures (k := k) hf a m q hmin
  obtain ⟨s2, i2, e2⟩ := run_rfindTurn_zero (k := k) hf a (q + m) hq
  exact ⟨s1 + s2, run_segment_trans i1 e1 i2 e2⟩
/-- **The semantic endpoint of the loop.** -/
theorem rfindLoop_halts_iff {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    Halts (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ ↔ (rfindSem f a m).Dom := by
  constructor
  · rintro ⟨N, hN⟩
    have hN' : Halted (rfindLoop (k := k) Cf)
        (run (rfindLoop (k := k) Cf) ⟨0, searchState a (0 + m)⟩ N) := by
      rw [show (0 : ℕ) + m = m from Nat.zero_add m]
      exact hN
    obtain ⟨d, hd0, _, hdj⟩ := rfindLoop_sound_at (k := k) hf a m N 0 hN'
    exact Part.dom_iff_mem.mpr ⟨d + m,
      mem_rfindSem.mpr ⟨d, rfl, hd0, fun j hj => hdj j (Nat.zero_le j) hj⟩⟩
  · intro hd
    obtain ⟨N, _, hex⟩ :=
      run_rfindLoop (k := k) hf a m ((rfindSem f a m).get hd) (Part.get_mem hd)
    exact ⟨N, by rw [hex]; exact Nat.le_refl _⟩
/-- After the input has been copied to the unpairing block. -/
def rfindCtlA (x : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sUnpair k 0 then x else if r = 0 then x else 0
/-- After unpairing. -/
def rfindCtlB (x : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sUnpair k 1 then x.unpair.1 else if r = sUnpair k 2 then x.unpair.2
    else if r = 0 then x else 0
theorem run_rfindSplit (x : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ m).pc <
        (rfindSplit (k := k)).length) ∧
      run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ N =
        ⟨(rfindSplit (k := k)).length, rfindCtlB x⟩ := by
  rw [rfindSplit]
  obtain ⟨N1, i1, e1⟩ :=
    realises_copy (r := (0 : Fin (k + 20))) (s := sUnpair k 0) (t := sT k)
      (by simp) (by simp) (by simp) (unaryConfig (k + 19) x)
  have e1' : run (copy 0 (sUnpair k 0) (sT k)) ⟨0, unaryConfig (k + 19) x⟩ N1 =
      ⟨(copy 0 (sUnpair k 0) (sT k)).length, rfindCtlA x⟩ := by
    rw [e1]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [unaryConfig, rfindCtlA, sUnpair_injective.eq_iff]
  obtain ⟨N2, hu2, hu3⟩ := run_unpairLoop x
  obtain ⟨i2, e2⟩ :=
    run_renameRegs_of_exit sUnpair_injective hu2 hu3 (regs := rfindCtlA (k := k) x)
      (fun i => by
        rcases (show i = 0 ∨ i ≠ 0 by tauto) with rfl | hi
        · simp [rfindCtlA, unaryConfig]
        · simp [rfindCtlA, unaryConfig, sUnpair_injective.eq_iff, hi])
  have e2' : run (renameRegs (sUnpair k) unpairLoop) ⟨0, rfindCtlA x⟩ N2 =
      ⟨(renameRegs (sUnpair k) unpairLoop).length, rfindCtlB x⟩ := by
    rw [e2]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.2.1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.2.2 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact (sUnpair_ne_sPair j i) hj)]
      simp [rfindCtlA, rfindCtlB]
    · rw [sUnpair_injective.extend_apply]
      simp only [rfindCtlB]
      fin_cases i <;> simp [sUnpair_injective.eq_iff]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact (sUnpair_ne_sCall j i) hj)]
      simp [rfindCtlA, rfindCtlB]
  exact ⟨N1 + N2, join_exit i1 e1' i2 e2'⟩
theorem run_rfindSeed (x : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ m).pc <
        (rfindSeed (k := k)).length) ∧
      run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ N =
        ⟨(rfindSeed (k := k)).length, searchState x.unpair.1 x.unpair.2⟩ := by
  rw [rfindSeed]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := sUnpair k 1) (s := sA k) (by simp)).seq
      ((realises_move (r := sUnpair k 2) (s := sC k) (by simp)).seq
        (realises_clear (0 : Fin (k + 20))))) (rfindCtlB (k := k) x)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · fin_cases i <;> simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
theorem run_rfindFinish (a y : ℕ) :
    ∃ N, (∀ m < N, (run (rfindFinish (k := k)) ⟨0, searchState a y⟩ m).pc <
        (rfindFinish (k := k)).length) ∧
      run (rfindFinish (k := k)) ⟨0, searchState a y⟩ N =
        ⟨(rfindFinish (k := k)).length, unaryConfig (k + 19) y⟩ := by
  rw [rfindFinish]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (sA k)).seq
      (realises_move (r := sC k) (s := (0 : Fin (k + 20))) (by simp)))
      (searchState (k := k) a y)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchState, unaryConfig]
/-- **`Code.rfind'`'s closure theorem.** -/
theorem CleanPartComputesUnary.rfind' {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) :
    CleanPartComputesUnary (rfindController (k := k) Cf)
      fun x => rfindSem f x.unpair.1 x.unpair.2 := by
  intro x
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨N1, i1, e1⟩ := run_rfindSplit (k := k) x
    obtain ⟨N2, i2, e2⟩ := run_rfindSeed (k := k) x
    obtain ⟨N3, i3, e3⟩ := run_rfindLoop (k := k) hf x.unpair.1 x.unpair.2 y hy
    obtain ⟨N4, i4, e4⟩ := run_rfindFinish (k := k) x.unpair.1 y
    obtain ⟨j34, f34⟩ := join_exit i3 e3 i4 e4
    obtain ⟨j234, f234⟩ := join_exit i2 e2 j34 f34
    exact ⟨N1 + (N2 + (N3 + N4)), join_exit i1 e1 j234 f234⟩
  · obtain ⟨N1, i1, e1⟩ := run_rfindSplit (k := k) x
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ N1).regs =
      rfindCtlB x from by rw [e1]] at h1
    obtain ⟨N2, i2, e2⟩ := run_rfindSeed (k := k) x
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ N2).regs =
      searchState x.unpair.1 x.unpair.2 from by rw [e2]] at h2
    exact (rfindLoop_halts_iff (k := k) hf x.unpair.1 x.unpair.2).mp
      (halts_prefix_of_halts_append h2)
/-- **`Code.rfind'`.** `congr` through the source-semantics bridge, and nothing else. -/
theorem CleanPartComputesUnary.codeRfind {cf : Code} (hf : CleanPartComputesUnary Cf cf.eval) :
    CleanPartComputesUnary (rfindController (k := k) Cf) (Code.rfind' cf).eval :=
  (CleanPartComputesUnary.rfind' (k := k) hf).congr fun x => (eval_rfind_unpair cf x).symm
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.CodeMachine
section
namespace Hilbert10
namespace RegisterMachine
open Nat.Partrec (Code)
/-- **Every code is computed by a clean machine.** -/
theorem exists_cleanMachine (c : Code) :
    ∃ (k : ℕ) (P : Program (k + 1)), CleanPartComputesUnary P c.eval := by
  induction c with
  | zero =>
    exact ⟨0, zeroMachine 0, computesUnary_zeroMachine.toPart.toClean.congr fun x => rfl⟩
  | succ =>
    exact ⟨0, succMachine 0, computesUnary_succMachine.toPart.toClean.congr fun x => rfl⟩
  | left => exact ⟨5, leftMachine, cleanPartComputesUnary_leftMachine.congr fun x => rfl⟩
  | right => exact ⟨5, rightMachine, cleanPartComputesUnary_rightMachine.congr fun x => rfl⟩
  | pair cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    exact ⟨kf + kg + 12, _, hf.codePair hg⟩
  | comp cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    have hf' := hf.widen (k' := max kf kg)
      (σ := Fin.castLE (by omega)) (Fin.castLE_injective _) (by simp)
    have hg' := hg.widen (k' := max kf kg)
      (σ := Fin.castLE (by omega)) (Fin.castLE_injective _) (by simp)
    exact ⟨max kf kg, _, (hg'.comp hf').congr fun x => rfl⟩
  | prec cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    exact ⟨kf + kg + 31, _, CleanPartComputesUnary.codePrec (k := kf) (k' := kg) Pf Pg hf hg⟩
  | rfind' cf ihf =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    exact ⟨kf + 19, _, CleanPartComputesUnary.codeRfind hf⟩
/-- **The graph endpoint.** A fixed machine whose trace relation is exactly the code's graph —
which is what #21 arithmetises. -/
theorem exists_machine_graph (c : Code) :
    ∃ (k : ℕ) (P : Program (k + 1)), ∀ x y, Accepts P x y ↔ y ∈ c.eval x := by
  obtain ⟨k, P, h⟩ := exists_cleanMachine c
  exact ⟨k, P, fun x y => h.accepts_iff x y⟩
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.ExpDioph
section
namespace Hilbert10
variable {α β : Type}
/-- Syntax of exponential polynomials over `ℕ`. -/
inductive ExpTerm (α : Type) : Type
  | var : α → ExpTerm α
  | const : ℕ → ExpTerm α
  | add : ExpTerm α → ExpTerm α → ExpTerm α
  | mul : ExpTerm α → ExpTerm α → ExpTerm α
  | pow : ExpTerm α → ExpTerm α → ExpTerm α
  | div : ExpTerm α → ExpTerm α → ExpTerm α
  | mod : ExpTerm α → ExpTerm α → ExpTerm α
  | sub : ExpTerm α → ExpTerm α → ExpTerm α
namespace ExpTerm
/-- Value of an exponential term at an assignment. -/
def eval : ExpTerm α → (α → ℕ) → ℕ
  | var i, x => x i
  | const n, _ => n
  | add s t, x => s.eval x + t.eval x
  | mul s t, x => s.eval x * t.eval x
  | pow s t, x => s.eval x ^ t.eval x
  | div s t, x => s.eval x / t.eval x
  | mod s t, x => s.eval x % t.eval x
  | sub s t, x => s.eval x - t.eval x
/-- **The bridge.** Every exponential term denotes a Diophantine function.

One structural induction, each case a mathlib combinator; `pow` is where
`Pell.eq_pow_of_pell` enters, through `Dioph.pow_dioph`. -/
theorem diophFn (t : ExpTerm α) : Dioph.DiophFn fun x => t.eval x := by
  induction t with
  | var i => exact Dioph.proj_dioph i
  | const n => exact Dioph.const_dioph n
  | add s t hs ht => exact Dioph.add_dioph hs ht
  | mul s t hs ht => exact Dioph.mul_dioph hs ht
  | pow s t hs ht => exact Dioph.pow_dioph hs ht
  | div s t hs ht => exact Dioph.div_dioph hs ht
  | mod s t hs ht => exact Dioph.mod_dioph hs ht
  | sub s t hs ht => exact Dioph.sub_dioph hs ht
/-- Reindex the variables of a term. -/
def map (f : α → β) : ExpTerm α → ExpTerm β
  | var i => var (f i)
  | const n => const n
  | add s t => add (s.map f) (t.map f)
  | mul s t => mul (s.map f) (t.map f)
  | pow s t => pow (s.map f) (t.map f)
  | div s t => div (s.map f) (t.map f)
  | mod s t => mod (s.map f) (t.map f)
  | sub s t => sub (s.map f) (t.map f)
@[simp] theorem eval_map (f : α → β) (t : ExpTerm α) (x : β → ℕ) :
    (t.map f).eval x = t.eval (x ∘ f) := by
  induction t <;> simp_all [map, eval]
/-- Substitute a term for each variable. Unlike `map`, which only renames variables, this
replaces them by arbitrary terms — which is what an arithmetisation needs when a local
witness variable has to become a lookup into a coded sequence. -/
def subst (f : α → ExpTerm β) : ExpTerm α → ExpTerm β
  | var i => f i
  | const n => const n
  | add s t => add (s.subst f) (t.subst f)
  | mul s t => mul (s.subst f) (t.subst f)
  | pow s t => pow (s.subst f) (t.subst f)
  | div s t => div (s.subst f) (t.subst f)
  | mod s t => mod (s.subst f) (t.subst f)
  | sub s t => sub (s.subst f) (t.subst f)
@[simp] theorem eval_subst (f : α → ExpTerm β) (t : ExpTerm α) (v : β → ℕ) :
    (t.subst f).eval v = t.eval fun i => (f i).eval v := by
  induction t <;> simp_all [subst, eval]
end ExpTerm
/-- A set is exponential Diophantine when it is the projection of an equality between two
exponential terms. -/
def ExpDioph (S : Set (α → ℕ)) : Prop :=
  ∃ (β : Type) (s t : ExpTerm (α ⊕ β)),
    ∀ v, v ∈ S ↔ ∃ w : β → ℕ, s.eval (Sum.elim v w) = t.eval (Sum.elim v w)
namespace ExpDioph
/-- **Exponential Diophantine implies Diophantine.** The witnesses are projected away by
`Dioph.ex_dioph`, and the equation is `Dioph` by `Dioph.eq_dioph` applied to the two
`DiophFn`s from `ExpTerm.diophFn`. -/
theorem dioph {S : Set (α → ℕ)} (h : ExpDioph S) : Dioph S := by
  obtain ⟨β, s, t, hst⟩ := h
  have heq : Dioph {z : α ⊕ β → ℕ | s.eval z = t.eval z} :=
    Dioph.eq_dioph s.diophFn t.diophFn
  exact (Dioph.ex_dioph heq).ext fun v => (hst v).symm
theorem and {S T : Set (α → ℕ)} (hS : ExpDioph S) (hT : ExpDioph T) : ExpDioph (S ∩ T) := by
  obtain ⟨β, s₁, t₁, h₁⟩ := hS
  obtain ⟨γ, s₂, t₂, h₂⟩ := hT
  let f₁ : α ⊕ β → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))
  let f₂ : α ⊕ γ → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ,
    .add (.add (.sub (s₁.map f₁) (t₁.map f₁)) (.sub (t₁.map f₁) (s₁.map f₁)))
      (.add (.sub (s₂.map f₂) (t₂.map f₂)) (.sub (t₂.map f₂) (s₂.map f₂))),
    .const 0, fun v => ?_⟩
  have key : ∀ (w : (β ⊕ γ) → ℕ),
      (Sum.elim v w ∘ f₁ = Sum.elim v (w ∘ Sum.inl)) ∧
        (Sum.elim v w ∘ f₂ = Sum.elim v (w ∘ Sum.inr)) := by
    intro w
    constructor <;> (funext z; cases z <;> rfl)
  constructor
  · rintro ⟨hv₁, hv₂⟩
    obtain ⟨w₁, hw₁⟩ := (h₁ v).mp hv₁
    obtain ⟨w₂, hw₂⟩ := (h₂ v).mp hv₂
    refine ⟨Sum.elim w₁ w₂, ?_⟩
    have e := key (Sum.elim w₁ w₂)
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
    omega
  · rintro ⟨w, hw⟩
    have e := key w
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2] at hw
    refine ⟨(h₁ v).mpr ⟨w ∘ Sum.inl, by omega⟩, (h₂ v).mpr ⟨w ∘ Sum.inr, by omega⟩⟩
/-- `ExpDioph` is closed under disjunction, via the *product* of the two symmetric equality
gaps: a product of naturals vanishes exactly when one factor does. Finite dispatch over a fixed
program's instruction list (#45) is repeated use of this, which is why it is worth having
alongside `and` rather than routing through complements. -/
theorem or {S T : Set (α → ℕ)} (hS : ExpDioph S) (hT : ExpDioph T) : ExpDioph (S ∪ T) := by
  obtain ⟨β, s₁, t₁, h₁⟩ := hS
  obtain ⟨γ, s₂, t₂, h₂⟩ := hT
  let f₁ : α ⊕ β → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))
  let f₂ : α ⊕ γ → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ,
    .mul (.add (.sub (s₁.map f₁) (t₁.map f₁)) (.sub (t₁.map f₁) (s₁.map f₁)))
      (.add (.sub (s₂.map f₂) (t₂.map f₂)) (.sub (t₂.map f₂) (s₂.map f₂))),
    .const 0, fun v => ?_⟩
  have key : ∀ (w : (β ⊕ γ) → ℕ),
      (Sum.elim v w ∘ f₁ = Sum.elim v (w ∘ Sum.inl)) ∧
        (Sum.elim v w ∘ f₂ = Sum.elim v (w ∘ Sum.inr)) := by
    intro w
    constructor <;> (funext z; cases z <;> rfl)
  constructor
  · rintro (hv | hv)
    · obtain ⟨w₁, hw₁⟩ := (h₁ v).mp hv
      refine ⟨Sum.elim w₁ (fun _ => 0), ?_⟩
      have e := key (Sum.elim w₁ (fun _ => 0))
      simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact Nat.mul_eq_zero.mpr (Or.inl (by omega))
    · obtain ⟨w₂, hw₂⟩ := (h₂ v).mp hv
      refine ⟨Sum.elim (fun _ => 0) w₂, ?_⟩
      have e := key (Sum.elim (fun _ => 0) w₂)
      simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact Nat.mul_eq_zero.mpr (Or.inr (by omega))
  · rintro ⟨w, hw⟩
    have e := key w
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2] at hw
    rcases Nat.mul_eq_zero.mp hw with h | h
    · exact Or.inl ((h₁ v).mpr ⟨w ∘ Sum.inl, by omega⟩)
    · exact Or.inr ((h₂ v).mpr ⟨w ∘ Sum.inr, by omega⟩)
theorem congr {S T : Set (α → ℕ)} (h : ExpDioph S) (hST : ∀ v, v ∈ S ↔ v ∈ T) :
    ExpDioph T := by
  obtain ⟨β, s, t, hst⟩ := h
  exact ⟨β, s, t, fun v => (hST v).symm.trans (hst v)⟩
/-- Reindexing the variables of an exponential Diophantine set. -/
theorem reindex {S : Set (α → ℕ)} (h : ExpDioph S) (f : α → β) :
    ExpDioph {v : β → ℕ | (v ∘ f) ∈ S} := by
  obtain ⟨γ, s, t, hst⟩ := h
  refine ⟨γ, s.map (Sum.map f id), t.map (Sum.map f id), fun v => ?_⟩
  have e : ∀ w : γ → ℕ,
      Sum.elim v w ∘ Sum.map f id = Sum.elim (v ∘ f) w := by
    intro w
    funext z
    cases z <;> rfl
  simp only [Set.mem_ofPred_eq, ExpTerm.eval_map, e]
  exact hst (v ∘ f)
/-- Projecting away the last block of variables. Mirrors `Dioph.ex_dioph`; this is the
primary projection operation, not a variant of another lemma. -/
theorem ex {S : Set (α ⊕ β → ℕ)} (h : ExpDioph S) :
    ExpDioph {v : α → ℕ | ∃ w : β → ℕ, Sum.elim v w ∈ S} := by
  obtain ⟨γ, s, t, hst⟩ := h
  let f : (α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ) :=
    Sum.elim (Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))) (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ, s.map f, t.map f, fun v => ?_⟩
  have e : ∀ (w : β → ℕ) (u : γ → ℕ),
      Sum.elim v (Sum.elim w u) ∘ f = Sum.elim (Sum.elim v w) u := by
    intro w u
    funext z
    rcases z with (a | b) | c <;> rfl
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := (hst (Sum.elim v w)).mp hw
    exact ⟨Sum.elim w u, by simpa only [ExpTerm.eval_map, e w u] using hu⟩
  · rintro ⟨wu, hwu⟩
    refine ⟨wu ∘ Sum.inl, (hst _).mpr ⟨wu ∘ Sum.inr, ?_⟩⟩
    have := hwu
    simp only [ExpTerm.eval_map] at this
    rwa [show Sum.elim v wu ∘ f
        = Sum.elim (Sum.elim v (wu ∘ Sum.inl)) (wu ∘ Sum.inr) by
      funext z; rcases z with (a | b) | c <;> rfl] at this
/-- `≤` between exponential terms, via a slack witness. -/
theorem of_le {s t : ExpTerm α} : ExpDioph {v | s.eval v ≤ t.eval v} := by
  refine ⟨Unit, .add (s.map Sum.inl) (.var (Sum.inr ())), t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_map, Sum.elim_comp_inl]
  constructor
  · intro h
    exact ⟨fun _ => t.eval v - s.eval v, by simp [Sum.elim_inr]; omega⟩
  · rintro ⟨w, hw⟩
    simp only [Sum.elim_inr] at hw
    omega
/-- `<` between exponential terms, via a slack witness. -/
theorem of_lt {s t : ExpTerm α} : ExpDioph {v | s.eval v < t.eval v} := by
  refine ⟨Unit, .add (.add (s.map Sum.inl) (.var (Sum.inr ()))) (.const 1),
    t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_map, Sum.elim_comp_inl]
  constructor
  · intro h
    exact ⟨fun _ => t.eval v - s.eval v - 1, by simp [Sum.elim_inr]; omega⟩
  · rintro ⟨w, hw⟩
    simp only [Sum.elim_inr] at hw
    omega
theorem of_eq {s t : ExpTerm α} : ExpDioph {v | s.eval v = t.eval v} := by
  refine ⟨PEmpty, s.map Sum.inl, t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, ExpTerm.eval_map]
  exact ⟨fun h => ⟨PEmpty.elim, by simpa using h⟩, fun ⟨_, hw⟩ => by simpa using hw⟩
/-- The trivial condition. Needed as the base case of a finite conjunction, and as the branch
a statically false side condition collapses to. -/
theorem of_true : ExpDioph (Set.univ : Set (α → ℕ)) :=
  (of_eq (s := (.const 0 : ExpTerm α)) (t := .const 0)).congr fun _ => by simp
/-- A conjunction indexed by a list. Distinct from `ex`, whose quantifier ranges over an input
of the problem: the length here is fixed when the condition is written down. -/
theorem list_and {ι : Type} {S : ι → Set (α → ℕ)} (h : ∀ i, ExpDioph (S i)) :
    ∀ l : List ι, ExpDioph {v | ∀ i ∈ l, v ∈ S i}
  | [] => of_true.congr fun _ => by simp
  | i :: l => (((h i).and (list_and h l)).congr fun v => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ⟨hi, hl⟩ j (rfl | hj)
        · exact hi
        · exact hl j hj
      · intro hall
        exact ⟨hall i (Or.inl rfl), fun j hj => hall j (Or.inr hj)⟩)
/-- **A finite conjunction over a fixed index type.** The number of conjuncts is determined by
the problem, not by its input, so this adds no quantifier: it unfolds to nested `and`. -/
theorem fin_and {ι : Type} [Finite ι] {S : ι → Set (α → ℕ)} (h : ∀ i, ExpDioph (S i)) :
    ExpDioph {v | ∀ i, v ∈ S i} := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (list_and h (Finset.univ : Finset ι).toList).congr fun v => by
    simp [Finset.mem_toList]
end ExpDioph
namespace ExpTerm
/-- The sum of a finite family of terms. -/
noncomputable def sumTerm {ι : Type} [Fintype ι] (t : ι → ExpTerm α) : ExpTerm α :=
  (((Finset.univ : Finset ι).toList).map t).foldr ExpTerm.add (ExpTerm.const 0)
theorem eval_foldr_add (v : α → ℕ) :
    ∀ l : List (ExpTerm α),
      (l.foldr ExpTerm.add (ExpTerm.const 0)).eval v = (l.map (fun t => t.eval v)).sum
  | [] => rfl
  | t :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, eval]
    rw [eval_foldr_add v l]
@[simp] theorem eval_sumTerm {ι : Type} [Fintype ι] (t : ι → ExpTerm α) (v : α → ℕ) :
    (sumTerm t).eval v = ∑ i, (t i).eval v := by
  rw [sumTerm, eval_foldr_add, List.map_map]
  exact Finset.sum_map_toList Finset.univ fun i => (t i).eval v
end ExpTerm
end Hilbert10
end

-- Hilbert10.Internal.TupleCoding
section
namespace Hilbert10
variable {α : Type}
/-- A tuple as one number, pairing to the right. -/
def tupleCode : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair (v 0) (tupleCode fun i => v i.succ)
/-- Drop the first `i` components of a code. -/
def tupleDrop : ℕ → ℕ → ℕ
  | 0, z => z
  | i + 1, z => tupleDrop i z.unpair.2
/-- The decoder: component `i` is the first half of what is left after dropping `i`. -/
def tupleDecode (n : ℕ) (z : ℕ) : Fin n → ℕ := fun i => (tupleDrop i z).unpair.1
@[simp] theorem tupleCode_zero (v : Fin 0 → ℕ) : tupleCode v = 0 := rfl
theorem tupleCode_succ {n : ℕ} (v : Fin (n + 1) → ℕ) :
    tupleCode v = Nat.pair (v 0) (tupleCode fun i => v i.succ) := rfl
/-- **The round trip.** -/
theorem tupleDecode_tupleCode : ∀ {n : ℕ} (v : Fin n → ℕ), tupleDecode n (tupleCode v) = v
  | 0, v => funext fun i => i.elim0
  | n + 1, v => by
    funext i
    refine Fin.cases ?_ ?_ i
    · change (tupleDrop 0 (tupleCode v)).unpair.1 = v 0
      rw [tupleCode_succ]
      simp [tupleDrop]
    · intro j
      change (tupleDrop ((j : ℕ) + 1) (tupleCode v)).unpair.1 = v j.succ
      rw [tupleCode_succ]
      have : tupleDrop ((j : ℕ) + 1) (Nat.pair (v 0) (tupleCode fun i => v i.succ))
          = tupleDrop (j : ℕ) (tupleCode fun i => v i.succ) := by
        simp [tupleDrop]
      rw [this]
      exact congrFun (tupleDecode_tupleCode (fun i => v i.succ)) j
theorem computable_tupleDrop (i : ℕ) : Computable (tupleDrop i) := by
  induction i with
  | zero => exact Computable.id
  | succ i ih =>
    have h : Computable fun z : ℕ => z.unpair.2 :=
      Computable.snd.comp (Primrec.unpair.to_comp)
    exact (ih.comp h).of_eq fun z => rfl
/-- The decoder at a fixed arity is computable. Transferred through the `List.Vector`
equivalence that `Primcodable (Fin n → ℕ)` is built from. -/
theorem computable_tupleDecode (n : ℕ) : Computable (tupleDecode n) := by
  have h1 : Computable fun z : ℕ =>
      List.Vector.ofFn (fun i : Fin n => (tupleDrop i z).unpair.1) :=
    Computable.vector_ofFn fun i => Computable.fst.comp
      (Primrec.unpair.to_comp.comp (computable_tupleDrop i))
  have h2 := (Primrec.of_equiv_symm (e := (Equiv.vectorEquivFin ℕ n).symm)).to_comp.comp h1
  refine h2.of_eq fun z => ?_
  funext i
  simp [Equiv.vectorEquivFin, tupleDecode]
/-- `Nat.pair` is piecewise polynomial, so its graph is a union of two polynomial conditions. -/
theorem expDioph_pair (a b c : ExpTerm α) :
    ExpDioph {v : α → ℕ | Nat.pair (a.eval v) (b.eval v) = c.eval v} := by
  refine (ExpDioph.or
    (ExpDioph.and (ExpDioph.of_lt (s := a) (t := b))
      (ExpDioph.of_eq (s := c) (t := .add (.mul b b) a)))
    (ExpDioph.and (ExpDioph.of_le (s := b) (t := a))
      (ExpDioph.of_eq (s := c) (t := .add (.add (.mul a a) a) b)))).congr fun v => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, ExpTerm.eval, Nat.pair]
  by_cases h : a.eval v < b.eval v
  · rw [if_pos h]
    constructor
    · rintro (⟨-, hc⟩ | ⟨hle, -⟩)
      · exact hc.symm
      · omega
    · intro hc
      exact Or.inl ⟨h, hc.symm⟩
  · rw [if_neg h]
    constructor
    · rintro (⟨hlt, -⟩ | ⟨-, hc⟩)
      · omega
      · exact hc.symm
    · intro hc
      exact Or.inr ⟨by omega, hc.symm⟩
/-- **The encoder's graph.** The tuple sits on `Fin n` variables and its code on the extra one;
the induction adds one existential per component, which is `finite existential composition` and
not a quantifier over anything the problem supplies. -/
theorem expDioph_tupleCode_graph :
    ∀ n : ℕ, ExpDioph {u : (Fin n ⊕ Unit) → ℕ |
      tupleCode (fun i => u (.inl i)) = u (.inr ())}
  | 0 => by
    refine (ExpDioph.of_eq (s := .const 0) (t := .var (.inr ()))).congr fun u => ?_
    simp [ExpTerm.eval]
  | n + 1 => by
    let f : Fin n ⊕ Unit → (Fin (n + 1) ⊕ Unit) ⊕ Unit :=
      Sum.elim (fun i => .inl (.inl i.succ)) (fun _ => .inr ())
    refine (ExpDioph.congr (ExpDioph.ex (ExpDioph.and
      (ExpDioph.reindex (expDioph_tupleCode_graph n) f)
      (expDioph_pair (.var (.inl (.inl 0))) (.var (.inr ())) (.var (.inl (.inr ()))))))
      fun u => ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Function.comp, ExpTerm.eval, f,
      Sum.elim_inl, Sum.elim_inr, tupleCode_succ]
    constructor
    · rintro ⟨w, h1, h2⟩
      rw [← h2, h1]
    · intro h
      exact ⟨fun _ => tupleCode (fun i : Fin n => u (.inl i.succ)), rfl, by rw [← h]⟩
end Hilbert10
end

-- Hilbert10.Internal.ConfigCoding
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
/-- Digit `i` of `code`, reading `code` in base `2 ^ w`. -/
def configField (w code i : ℕ) : ℕ := code / (2 ^ w) ^ i % 2 ^ w
theorem configField_zero (w x : ℕ) : configField w x 0 = x % 2 ^ w := by
  simp [configField]
theorem configField_succ (w x i : ℕ) : configField w x (i + 1) = configField w (x / 2 ^ w) i := by
  rw [configField, configField, Nat.div_div_eq_div_mul,
    show (2 ^ w) ^ (i + 1) = 2 ^ w * (2 ^ w) ^ i by ring]
theorem configField_lt (w x i : ℕ) : configField w x i < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)
/-- Fields below `i` depend only on `code % (2 ^ w) ^ i`. -/
theorem configField_of_mod {w x i j : ℕ} (hj : j < i) :
    configField w (x % (2 ^ w) ^ i) j = configField w x j := by
  have key : ∀ y : ℕ, configField w y j = y % (2 ^ w) ^ (j + 1) / (2 ^ w) ^ j := by
    intro y
    rw [configField, show (2 ^ w) ^ (j + 1) = (2 ^ w) ^ j * 2 ^ w by ring,
      Nat.mod_mul_right_div_self]
  rw [key, key, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hj)]
/-- Fields above `i` depend only on `code / (2 ^ w) ^ (i + 1)`. -/
theorem configField_div {w x i j : ℕ} (h : i < j) :
    configField w (x / (2 ^ w) ^ (i + 1)) (j - (i + 1)) = configField w x j := by
  rw [configField, configField, Nat.div_div_eq_div_mul, ← pow_add,
    show i + 1 + (j - (i + 1)) = j by omega]
/-- Overwrite digit `i` of `code` with `value`, in base `2 ^ w`. Total: the low part is kept,
the old digit dropped, and the high part shifted back into place. -/
def setField (w code i value : ℕ) : ℕ :=
  code % (2 ^ w) ^ i + value * (2 ^ w) ^ i + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1)
/-- `setField` regrouped so that everything above digit `i` is a single multiple of
`(2 ^ w) ^ i`. Every lemma below is a division or a modulus applied to this form. -/
theorem setField_eq (w code i value : ℕ) :
    setField w code i value
      = code % (2 ^ w) ^ i + (value + code / (2 ^ w) ^ (i + 1) * 2 ^ w) * (2 ^ w) ^ i := by
  rw [setField, show (2 ^ w) ^ (i + 1) = (2 ^ w) ^ i * 2 ^ w by ring]
  ring
theorem setField_mod (w code i value : ℕ) :
    setField w code i value % (2 ^ w) ^ i = code % (2 ^ w) ^ i := by
  rw [setField_eq, Nat.add_mul_mod_self_right, Nat.mod_mod_of_dvd _ dvd_rfl]
/-- The written value is bounded, so the high part is untouched. -/
theorem setField_div {w code i value : ℕ} (hv : value < 2 ^ w) :
    setField w code i value / (2 ^ w) ^ (i + 1) = code / (2 ^ w) ^ (i + 1) := by
  have hlow : code % (2 ^ w) ^ i + value * (2 ^ w) ^ i < (2 ^ w) ^ (i + 1) := by
    calc code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        < (2 ^ w) ^ i + value * (2 ^ w) ^ i :=
          by have := Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i); omega
      _ = (value + 1) * (2 ^ w) ^ i := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ i := Nat.mul_le_mul_right _ hv
      _ = (2 ^ w) ^ (i + 1) := by ring
  rw [show setField w code i value
      = code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) from rfl,
    Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos w) (i + 1)), Nat.div_eq_of_lt hlow,
    Nat.zero_add]
/-- **Read after write.** -/
theorem configField_setField_self {w code i value : ℕ} (hv : value < 2 ^ w) :
    configField w (setField w code i value) i = value := by
  rw [configField, setField_eq,
    Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos w) i),
    Nat.div_eq_of_lt (Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i)),
    Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
/-- **Read another field.** -/
theorem configField_setField_of_ne {w code i value j : ℕ} (hv : value < 2 ^ w) (hj : j ≠ i) :
    configField w (setField w code i value) j = configField w code j := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [← configField_of_mod h, setField_mod, configField_of_mod h]
  · have h : i < j := by omega
    rw [← configField_div h, setField_div hv, configField_div h]
/-- Writing a field inside range keeps the number inside range. -/
theorem setField_lt {w n code i value : ℕ} (hc : code < (2 ^ w) ^ n) (hi : i < n)
    (hv : value < 2 ^ w) : setField w code i value < (2 ^ w) ^ n := by
  have hlow : code % (2 ^ w) ^ i + value * (2 ^ w) ^ i < (2 ^ w) ^ (i + 1) := by
    calc code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        < (2 ^ w) ^ i + value * (2 ^ w) ^ i :=
          by have := Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i); omega
      _ = (value + 1) * (2 ^ w) ^ i := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ i := Nat.mul_le_mul_right _ hv
      _ = (2 ^ w) ^ (i + 1) := by ring
  have hhigh : code / (2 ^ w) ^ (i + 1) < (2 ^ w) ^ (n - (i + 1)) := by
    refine Nat.div_lt_of_lt_mul ?_
    calc code < (2 ^ w) ^ n := hc
      _ = (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (n - (i + 1)) := by
          rw [← pow_add]; congr 1; omega
  calc setField w code i value
      = code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) := rfl
    _ < (2 ^ w) ^ (i + 1) + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) := by omega
    _ = (code / (2 ^ w) ^ (i + 1) + 1) * (2 ^ w) ^ (i + 1) := by ring
    _ ≤ (2 ^ w) ^ (n - (i + 1)) * (2 ^ w) ^ (i + 1) := Nat.mul_le_mul_right _ hhigh
    _ = (2 ^ w) ^ n := by rw [← pow_add]; congr 1; omega
/-- The base-`2 ^ w` code of a field vector: `f i` in place `i`. -/
def fieldsCode (w : ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ)
theorem fieldsCode_succ (w n : ℕ) (f : Fin (n + 1) → ℕ) :
    fieldsCode w f = f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := rfl
theorem fieldsCode_lt {w : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < 2 ^ w) →
    fieldsCode w f < (2 ^ w) ^ n := by
  intro n
  induction n with
  | zero => intro f _; simp [fieldsCode]
  | succ n ih =>
    intro f hf
    have hrest : fieldsCode w (f ∘ Fin.succ) < (2 ^ w) ^ n := ih fun i => hf i.succ
    calc fieldsCode w f = f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := rfl
      _ < 2 ^ w + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := by have := hf 0; omega
      _ = 2 ^ w * (fieldsCode w (f ∘ Fin.succ) + 1) := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ n := Nat.mul_le_mul_left _ hrest
      _ = (2 ^ w) ^ (n + 1) := by ring
@[simp] theorem fieldsCode_const_zero (w : ℕ) : ∀ {n : ℕ}, fieldsCode w (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by
    rw [fieldsCode_succ, show ((fun _ : Fin (n + 1) => 0) ∘ Fin.succ) = fun _ : Fin n => 0 from rfl,
      fieldsCode_const_zero w]
    simp
theorem field_fieldsCode {w : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < 2 ^ w) →
    ∀ i : Fin n, configField w (fieldsCode w f) i = f i := by
  intro n
  induction n with
  | zero => intro f _ i; exact i.elim0
  | succ n ih =>
    intro f hf i
    refine Fin.cases ?_ ?_ i
    · rw [show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, fieldsCode_succ, configField_zero,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · intro j
      rw [Fin.val_succ, configField_succ, fieldsCode_succ,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      exact ih (fun i => hf i.succ) j
/-- Every number below `(2 ^ w) ^ n` is the code of its own first `n` fields. -/
theorem fieldsCode_configField {w : ℕ} : ∀ {n z : ℕ}, z < (2 ^ w) ^ n →
    fieldsCode w (fun i : Fin n => configField w z i) = z := by
  intro n
  induction n with
  | zero => intro z hz; simp only [pow_zero] at hz; simpa [fieldsCode] using (by omega : 0 = z)
  | succ n ih =>
    intro z hz
    have hz' : z / 2 ^ w < (2 ^ w) ^ n := by
      refine Nat.div_lt_of_lt_mul ?_
      calc z < (2 ^ w) ^ (n + 1) := hz
        _ = 2 ^ w * (2 ^ w) ^ n := by ring
    rw [fieldsCode_succ,
      show ((fun i : Fin (n + 1) => configField w z i) ∘ Fin.succ)
          = fun i : Fin n => configField w (z / 2 ^ w) i from by
        funext i; simp only [Function.comp_apply, Fin.val_succ]; exact configField_succ w z i,
      ih hz', show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, configField_zero]
    exact Nat.mod_add_div z (2 ^ w)
/-- Two numbers below `(2 ^ w) ^ n` with the same first `n` fields are equal. This is the
extensionality principle every `configCode` computation below goes through. -/
theorem eq_of_configField_eq {w n x y : ℕ} (hx : x < (2 ^ w) ^ n) (hy : y < (2 ^ w) ^ n)
    (h : ∀ i < n, configField w x i = configField w y i) : x = y := by
  rw [← fieldsCode_configField hx, ← fieldsCode_configField hy]
  exact congrArg _ (funext fun i => h i i.isLt)
/-- A configuration as a number: the program counter in digit `0`, register `i` in digit
`i + 1`, base `2 ^ w`. -/
def configCode (w : ℕ) (c : Config k) : ℕ := fieldsCode w (@Fin.cons k (fun _ => ℕ) c.pc c.regs)
/-- `c` fits in width `w` when its program counter and every register are below `2 ^ w`. -/
def FitsConfig (w : ℕ) (c : Config k) : Prop := c.pc < 2 ^ w ∧ ∀ r, c.regs r < 2 ^ w
theorem configFields_lt {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    ∀ i : Fin (k + 1), @Fin.cons k (fun _ => ℕ) c.pc c.regs i < 2 ^ w := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa using h.1
  · intro r; simpa using h.2 r
theorem field_configCode_zero {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configField w (configCode w c) 0 = c.pc := by
  have := field_fieldsCode (configFields_lt h) 0
  simpa [configCode] using this
theorem field_configCode_succ {w : ℕ} {c : Config k} (h : FitsConfig w c) (r : Fin k) :
    configField w (configCode w c) ((r : ℕ) + 1) = c.regs r := by
  have := field_fieldsCode (configFields_lt h) r.succ
  simpa [configCode] using this
theorem configCode_lt {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < (2 ^ w) ^ (k + 1) :=
  fieldsCode_lt (configFields_lt h)
/-- The bound in the shape `BlockPacking` wants: a configuration is a datum of width
`w * (k + 1)`. -/
theorem configCode_lt_two_pow {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < 2 ^ (w * (k + 1)) := by
  rw [pow_mul]; exact configCode_lt h
theorem configCode_injective {w : ℕ} {c₁ c₂ : Config k} (h₁ : FitsConfig w c₁)
    (h₂ : FitsConfig w c₂) (h : configCode w c₁ = configCode w c₂) : c₁ = c₂ := by
  have hpc : c₁.pc = c₂.pc := by
    rw [← field_configCode_zero h₁, ← field_configCode_zero h₂, h]
  have hregs : c₁.regs = c₂.regs := by
    funext r
    rw [← field_configCode_succ h₁ r, ← field_configCode_succ h₂ r, h]
  obtain ⟨p₁, r₁⟩ := c₁
  obtain ⟨p₂, r₂⟩ := c₂
  simp only [Config.mk.injEq]
  exact ⟨hpc, hregs⟩
/-- The exhaustive partition of a field index: the program counter, or one register. -/
theorem index_cases {i : ℕ} (hi : i < k + 1) : i = 0 ∨ ∃ r : Fin k, (r : ℕ) + 1 = i := by
  cases i with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨⟨n, by omega⟩, rfl⟩
/-- Jumping: writing the program counter field is exactly the code of the jumped-to
configuration. -/
theorem configCode_setPc {w : ℕ} {c : Config k} (h : FitsConfig w c) {j : ℕ} (hj : j < 2 ^ w) :
    configCode w (⟨j, c.regs⟩ : Config k) = setField w (configCode w c) 0 j := by
  have hfit : FitsConfig w (⟨j, c.regs⟩ : Config k) := ⟨hj, h.2⟩
  refine eq_of_configField_eq (configCode_lt hfit)
    (setField_lt (configCode_lt h) (Nat.succ_pos k) hj) ?_
  intro i hi
  rcases index_cases hi with rfl | ⟨r, rfl⟩
  · rw [field_configCode_zero hfit, configField_setField_self hj]
  · rw [field_configCode_succ hfit r, configField_setField_of_ne hj (by omega),
      field_configCode_succ h r]
/-- Jumping and updating one register at once. Both machine instructions have this shape, and
this is the only place `configCode` is computed field by field. -/
theorem configCode_update {w : ℕ} {c : Config k} (h : FitsConfig w c) {j : ℕ} (hj : j < 2 ^ w)
    (r : Fin k) {v : ℕ} (hv : v < 2 ^ w) :
    configCode w (⟨j, Function.update c.regs r v⟩ : Config k)
      = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1) v := by
  have hfit : FitsConfig w (⟨j, Function.update c.regs r v⟩ : Config k) := by
    refine ⟨hj, fun s => ?_⟩
    rcases eq_or_ne s r with rfl | hs
    · simpa using hv
    · simpa [Function.update_of_ne hs] using h.2 s
  have hr : (r : ℕ) + 1 < k + 1 := by have := r.isLt; omega
  refine eq_of_configField_eq (configCode_lt hfit)
    (setField_lt (setField_lt (configCode_lt h) (Nat.succ_pos k) hj) hr hv) ?_
  intro i hi
  rcases index_cases hi with rfl | ⟨s, rfl⟩
  · rw [field_configCode_zero hfit, configField_setField_of_ne hv (by omega),
      configField_setField_self hj]
  · rw [field_configCode_succ hfit s]
    rcases eq_or_ne s r with rfl | hs
    · rw [configField_setField_self hv]
      simp
    · have hsr : (s : ℕ) ≠ (r : ℕ) := fun hh => hs (Fin.ext hh)
      rw [configField_setField_of_ne hv (by omega), configField_setField_of_ne hj (by omega),
        field_configCode_succ h s]
      simp [Function.update_of_ne hs]
/-- The configuration a number codes, read field by field. -/
def decodeConfig (w z : ℕ) : Config k :=
  ⟨configField w z 0, fun r => configField w z ((r : ℕ) + 1)⟩
/-- Unconditional: every extracted field is a remainder modulo `2 ^ w`. -/
theorem fits_decodeConfig {w z : ℕ} : FitsConfig w (decodeConfig (k := k) w z) :=
  ⟨configField_lt w z 0, fun r => configField_lt w z ((r : ℕ) + 1)⟩
theorem configCode_decodeConfig {w z : ℕ} (hz : z < 2 ^ (w * (k + 1))) :
    configCode w (decodeConfig (k := k) w z) = z := by
  rw [pow_mul] at hz
  rw [configCode,
    show @Fin.cons k (fun _ => ℕ) (decodeConfig (k := k) w z).pc (decodeConfig (k := k) w z).regs
        = fun i : Fin (k + 1) => configField w z i from by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro r; rw [Fin.cons_succ, Fin.val_succ]; rfl]
  exact fieldsCode_configField hz
theorem decodeConfig_configCode {w : ℕ} {c : Config k} (hc : FitsConfig w c) :
    decodeConfig w (configCode w c) = c := by
  obtain ⟨p, r⟩ := c
  simp only [decodeConfig, Config.mk.injEq]
  exact ⟨field_configCode_zero hc, funext fun s => field_configCode_succ hc s⟩
/-- The encoded effect of the single instruction `I` sitting at index `p`. The first conjunct
pins the program counter, which is what makes the disjunction below exclusive. -/
def Instr.EncodedStep (w p : ℕ) : Instr k → ℕ → ℕ → Prop
  | .inc r j => fun b a =>
      configField w b 0 = p ∧ j < 2 ^ w ∧ configField w b ((r : ℕ) + 1) + 1 < 2 ^ w ∧
        a = setField w (setField w b 0 j) ((r : ℕ) + 1) (configField w b ((r : ℕ) + 1) + 1)
  | .dec r jpos jzero => fun b a =>
      configField w b 0 = p ∧
        ((configField w b ((r : ℕ) + 1) = 0 ∧ jzero < 2 ^ w ∧ a = setField w b 0 jzero) ∨
          (0 < configField w b ((r : ℕ) + 1) ∧ jpos < 2 ^ w ∧
            a = setField w (setField w b 0 jpos) ((r : ℕ) + 1)
              (configField w b ((r : ℕ) + 1) - 1)))
/-- The disjunction over a suffix of the program whose first instruction sits at index `p`. -/
def encodedStepFrom (w : ℕ) : ℕ → Program k → ℕ → ℕ → Prop
  | _, [], _, _ => False
  | p, I :: rest, b, a => I.EncodedStep w p b a ∨ encodedStepFrom w (p + 1) rest b a
/-- **One step of a fixed program, as a relation between two codes.** -/
def EncodedStep (P : Program k) (w b a : ℕ) : Prop := encodedStepFrom w 0 P b a
/-- The disjunction, read as a bounded existential over instruction indices. -/
theorem encodedStepFrom_iff (w : ℕ) : ∀ (L : Program k) (p b a : ℕ),
    encodedStepFrom w p L b a ↔ ∃ q, ∃ _ : q < L.length, (L[q]).EncodedStep w (p + q) b a := by
  intro L
  induction L with
  | nil => intro p b a; simp [encodedStepFrom]
  | cons I rest ih =>
    intro p b a
    rw [show encodedStepFrom w p (I :: rest) b a
        = (I.EncodedStep w p b a ∨ encodedStepFrom w (p + 1) rest b a) from rfl, ih]
    constructor
    · rintro (hI | ⟨q, hq, hstep⟩)
      · exact ⟨0, by simp, by simpa using hI⟩
      · exact ⟨q + 1, by simpa using hq, by simpa [Nat.add_assoc, Nat.add_comm 1 q] using hstep⟩
    · rintro ⟨q, hq, hstep⟩
      cases q with
      | zero => exact Or.inl (by simpa using hstep)
      | succ q =>
        refine Or.inr ⟨q, by simpa using hq, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 q] using hstep
theorem encodedStep_iff_exists {P : Program k} {w b a : ℕ} :
    EncodedStep P w b a ↔ ∃ q, ∃ _ : q < P.length, (P[q]).EncodedStep w q b a := by
  rw [EncodedStep]
  simpa using encodedStepFrom_iff w P 0 b a
/-- The instruction at the current program counter, encoded, is satisfied by exactly the code of
the successor configuration — and only when that successor fits. -/
theorem instr_encodedStep_iff {P : Program k} {w : ℕ} {c : Config k} {z : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) :
    (P[c.pc]'hpc).EncodedStep w c.pc (configCode w c) z ↔
      FitsConfig w (step P c) ∧ z = configCode w (step P c) := by
  have hstep : step P c = (P[c.pc]'hpc).exec c.regs :=
    step_of_getElem? (List.getElem?_eq_getElem hpc)
  have hpc0 : configField w (configCode w c) 0 = c.pc := field_configCode_zero hc
  rcases hI : (P[c.pc]'hpc) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
  ·
    have hexec : step P c = ⟨j, Function.update c.regs r (c.regs r + 1)⟩ := by
      rw [hstep, hI]; rfl
    have hreg : configField w (configCode w c) ((r : ℕ) + 1) = c.regs r :=
      field_configCode_succ hc r
    have hE : Instr.EncodedStep w c.pc (Instr.inc r j) (configCode w c) z ↔
        (j < 2 ^ w ∧ c.regs r + 1 < 2 ^ w ∧
          z = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1) (c.regs r + 1)) := by
      rw [show Instr.EncodedStep w c.pc (Instr.inc r j) (configCode w c) z
          = (configField w (configCode w c) 0 = c.pc ∧ j < 2 ^ w ∧
              configField w (configCode w c) ((r : ℕ) + 1) + 1 < 2 ^ w ∧
              z = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1)
                (configField w (configCode w c) ((r : ℕ) + 1) + 1)) from rfl, hreg]
      exact and_iff_right hpc0
    rw [hE, hexec]
    constructor
    · rintro ⟨hj, hv, hz⟩
      refine ⟨⟨hj, fun s => ?_⟩, by rw [hz, configCode_update hc hj r hv]⟩
      rcases eq_or_ne s r with rfl | hs
      · simpa using hv
      · simpa [Function.update_of_ne hs] using hc.2 s
    · rintro ⟨hfit, hz⟩
      have hj : j < 2 ^ w := hfit.1
      have hv : c.regs r + 1 < 2 ^ w := by simpa using hfit.2 r
      exact ⟨hj, hv, by rw [hz, configCode_update hc hj r hv]⟩
  ·
    have hreg : configField w (configCode w c) ((r : ℕ) + 1) = c.regs r :=
      field_configCode_succ hc r
    have hE : Instr.EncodedStep w c.pc (Instr.dec r jpos jzero) (configCode w c) z ↔
        ((c.regs r = 0 ∧ jzero < 2 ^ w ∧ z = setField w (configCode w c) 0 jzero) ∨
          (0 < c.regs r ∧ jpos < 2 ^ w ∧
            z = setField w (setField w (configCode w c) 0 jpos) ((r : ℕ) + 1)
              (c.regs r - 1))) := by
      rw [show Instr.EncodedStep w c.pc (Instr.dec r jpos jzero) (configCode w c) z
          = (configField w (configCode w c) 0 = c.pc ∧
              ((configField w (configCode w c) ((r : ℕ) + 1) = 0 ∧ jzero < 2 ^ w ∧
                  z = setField w (configCode w c) 0 jzero) ∨
                (0 < configField w (configCode w c) ((r : ℕ) + 1) ∧ jpos < 2 ^ w ∧
                  z = setField w (setField w (configCode w c) 0 jpos) ((r : ℕ) + 1)
                    (configField w (configCode w c) ((r : ℕ) + 1) - 1)))) from rfl,
        hreg]
      exact and_iff_right hpc0
    rw [hE]
    rcases Nat.eq_zero_or_pos (c.regs r) with hz | hz
    · have hexec : step P c = ⟨jzero, c.regs⟩ := by rw [hstep, hI]; simp [Instr.exec, hz]
      rw [hexec]
      constructor
      · rintro (⟨-, hj, h⟩ | ⟨h, -, -⟩)
        · exact ⟨⟨hj, hc.2⟩, by rw [h, configCode_setPc hc hj]⟩
        · omega
      · rintro ⟨hfit, h⟩
        exact Or.inl ⟨hz, hfit.1, by rw [h, configCode_setPc hc hfit.1]⟩
    · have hexec : step P c = ⟨jpos, Function.update c.regs r (c.regs r - 1)⟩ := by
        rw [hstep, hI]; simp [Instr.exec, Nat.ne_of_gt hz]
      have hv : c.regs r - 1 < 2 ^ w := by have := hc.2 r; omega
      rw [hexec]
      constructor
      · rintro (⟨h, -, -⟩ | ⟨-, hj, h⟩)
        · omega
        · refine ⟨⟨hj, fun s => ?_⟩, by rw [h, configCode_update hc hj r hv]⟩
          rcases eq_or_ne s r with rfl | hs
          · simpa using hv
          · simpa [Function.update_of_ne hs] using hc.2 s
      · rintro ⟨hfit, h⟩
        exact Or.inr ⟨hz, hfit.1, by rw [h, configCode_update hc hfit.1 r hv]⟩
/-- **The headline theorem.** For an in-range configuration that fits, the encoded step relation
holds of exactly one number, and only when the real successor fits too.

The successor-fit conjunct is not decoration. `setField` is permissive, so an out-of-range
written value carries into the next field and the resulting code is still bounded: with `w = 2`,
`[inc 0 1, dec 1 2 2]` from `⟨0, ![3, 0]⟩` would encode `⟨1, ![4, 0]⟩` as `17`, whose digits are
`(1, 0, 1)`, and the encoded run would then decrement the carried `1` and terminate at `0` where
the machine terminates at `4`. Every code stays below the bound throughout, so no outer block
constraint catches it. The per-instruction bound conjuncts are what rule it out, and #48 needs
them because the successor-fit hypothesis is not available during soundness.

Only in-range configurations get a case. `Accepts` never steps its terminal configuration, so
there is no out-of-range branch to add — and adding one would cost a disequality guard in every
disjunct downstream. -/
theorem encodedStep_iff {P : Program k} {w : ℕ} {c : Config k} {z : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) :
    EncodedStep P w (configCode w c) z ↔
      FitsConfig w (step P c) ∧ z = configCode w (step P c) := by
  rw [encodedStep_iff_exists]
  constructor
  · rintro ⟨q, hq, hstep⟩
    have hqc : q = c.pc := by
      rcases hI : (P[q]'hq) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩ <;>
        · rw [hI] at hstep
          have := hstep.1
          rw [field_configCode_zero hc] at this
          omega
    subst hqc
    exact (instr_encodedStep_iff hc hpc).mp hstep
  · intro h
    exact ⟨c.pc, hpc, (instr_encodedStep_iff hc hpc).mpr h⟩
theorem encodedStep_configCode {P : Program k} {w : ℕ} {c : Config k} (hc : FitsConfig w c)
    (hs : FitsConfig w (step P c)) (hpc : c.pc < P.length) :
    EncodedStep P w (configCode w c) (configCode w (step P c)) :=
  (encodedStep_iff hc hpc).mpr ⟨hs, rfl⟩
theorem not_encodedStep_of_not_fits {P : Program k} {w : ℕ} {c : Config k}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) (hs : ¬ FitsConfig w (step P c)) (z : ℕ) :
    ¬ EncodedStep P w (configCode w c) z :=
  fun h => hs ((encodedStep_iff hc hpc).mp h).1
/-- The counterexample above, kept as a regression: at width `2` the machine's first step
overflows register `0`, and the strengthened relation has no successor for it. -/
example (z : ℕ) :
    ¬ EncodedStep ([.inc 0 1, .dec 1 2 2] : Program 2) 2
      (configCode 2 ⟨0, fun i : Fin 2 => if i = 0 then 3 else 0⟩) z := by
  refine not_encodedStep_of_not_fits ⟨by norm_num, fun r => ?_⟩ (by norm_num) (fun h => ?_) z
  · dsimp only; split <;> norm_num
  · have := h.2 0
    rw [show step ([.inc 0 1, .dec 1 2 2] : Program 2) ⟨0, fun i : Fin 2 => if i = 0 then 3 else 0⟩
        = ⟨1, Function.update (fun i : Fin 2 => if i = 0 then 3 else 0) 0 4⟩ from rfl] at this
    norm_num at this
/-- The program counter of a related code is in range. #48 needs this before it can apply
`encodedStep_iff`, and the relation already contains it: every disjunct pins the field. -/
theorem configField_zero_lt_of_encodedStep {P : Program k} {w b a : ℕ}
    (h : EncodedStep P w b a) : configField w b 0 < P.length := by
  obtain ⟨q, hq, hstep⟩ := encodedStep_iff_exists.mp h
  rcases hI : (P[q]'hq) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩ <;>
    · rw [hI] at hstep
      rw [hstep.1]
      exact hq
/-- **Soundness of one step, decoded.** Only the bound on `b` is needed: the strengthened
`encodedStep_iff` already proves that the real successor fits and that `a` is its exact code. -/
theorem decodeConfig_step_of_encodedStep {P : Program k} {w b a : ℕ}
    (hb : b < 2 ^ (w * (k + 1))) (h : EncodedStep P w b a) :
    decodeConfig w a = step P (decodeConfig (k := k) w b) := by
  have hc : FitsConfig w (decodeConfig (k := k) w b) := fits_decodeConfig
  have hcode : configCode w (decodeConfig (k := k) w b) = b := configCode_decodeConfig hb
  have hpc : (decodeConfig (k := k) w b).pc < P.length :=
    configField_zero_lt_of_encodedStep h
  rw [← hcode] at h
  obtain ⟨hfit, ha⟩ := (encodedStep_iff hc hpc).mp h
  rw [ha, decodeConfig_configCode hfit]
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.ConfigCodingDioph
section
namespace Hilbert10
namespace RegisterMachine
variable {α : Type} {k : ℕ}
/-- The base, `2 ^ w`, given a term for `w`. -/
def widthTerm (W : ExpTerm α) : ExpTerm α := .pow (.const 2) W
/-- Reading field `i`. -/
def fieldTerm (W t : ExpTerm α) (i : ℕ) : ExpTerm α :=
  .mod (.div t (.pow (widthTerm W) (.const i))) (widthTerm W)
@[simp] theorem eval_fieldTerm (W t : ExpTerm α) (i : ℕ) (v : α → ℕ) :
    (fieldTerm W t i).eval v = configField (W.eval v) (t.eval v) i := rfl
/-- Writing `u` into field `i`. -/
def setFieldTerm (W t : ExpTerm α) (i : ℕ) (u : ExpTerm α) : ExpTerm α :=
  .add (.add (.mod t (.pow (widthTerm W) (.const i))) (.mul u (.pow (widthTerm W) (.const i))))
    (.mul (.div t (.pow (widthTerm W) (.const (i + 1)))) (.pow (widthTerm W) (.const (i + 1))))
@[simp] theorem eval_setFieldTerm (W t : ExpTerm α) (i : ℕ) (u : ExpTerm α) (v : α → ℕ) :
    (setFieldTerm W t i u).eval v = setField (W.eval v) (t.eval v) i (u.eval v) := rfl
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.ForMathlib.ChooseDigit
section
namespace Nat
/-- The base-`u` value of a list of the form `(range m).map f`. -/
theorem ofDigits_range_map (u : ℕ) :
    ∀ (m : ℕ) (f : ℕ → ℕ),
      Nat.ofDigits u ((List.range m).map f) = ∑ i ∈ Finset.range m, f i * u ^ i := by
  intro m
  induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits_cons]
    simp only [Function.comp_def]
    rw [ih (fun i => f (i + 1)), Finset.sum_range_succ' (fun i => f i * u ^ i) m]
    simp only [pow_zero, mul_one, pow_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
/-- The digit list of `(u + 1) ^ n` in base `u`, when `u` is large enough. -/
theorem digits_add_one_pow {u n : ℕ} (hu : 2 ^ n < u) :
    Nat.digits u ((u + 1) ^ n) = (List.range (n + 1)).map (n.choose ·) := by
  have hu1 : 1 < u := lt_of_le_of_lt (Nat.one_le_two_pow) hu
  have hval : Nat.ofDigits u ((List.range (n + 1)).map (n.choose ·)) = (u + 1) ^ n := by
    rw [ofDigits_range_map]
    rw [add_pow u 1 n]
    exact (Finset.sum_congr rfl fun i _ => by push_cast; ring).symm
  rw [← hval]
  refine Nat.digits_ofDigits u hu1 _ (fun l hl => ?_) (fun h => ?_)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact lt_of_le_of_lt (Nat.choose_le_two_pow n i) hu
  · rw [List.getLast_map, List.getLast_range]
    simp
/-- **Binomial coefficients are base-`u` digits.** Unconditional in `k`. -/
theorem choose_eq_baseDigit (n k : ℕ) :
    n.choose k = ((2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ k) % 2 ^ (n + 1) := by
  set u := 2 ^ (n + 1) with hu
  have hun : 2 ^ n < u := by
    rw [hu]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hu2 : 2 ≤ u := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hgetD := Nat.getD_digits ((u + 1) ^ n) k hu2
  rw [digits_add_one_pow hun] at hgetD
  rw [← hgetD]
  by_cases hk : k < n + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using Nat.not_lt.mp hk)]
    exact Nat.choose_eq_zero_of_lt (show n < k by omega)
end Nat
end

-- Hilbert10.Internal.ForMathlib.BinarySubmask
section
namespace Nat
/-- Every binary digit of `a` is at most the corresponding digit of `b`. -/
def IsBinarySubmask (a b : ℕ) : Prop := ∀ i, a.testBit i = true → b.testBit i = true
@[simp] theorem isBinarySubmask_zero_iff {x : ℕ} : IsBinarySubmask x 0 ↔ x = 0 := by
  constructor
  · intro h
    refine Nat.zero_of_testBit_eq_false fun i => ?_
    by_contra hc
    simpa using h i (by simpa using hc)
  · rintro rfl i hi
    simp at hi
theorem IsBinarySubmask.trans {a b c : ℕ} (hab : IsBinarySubmask a b)
    (hbc : IsBinarySubmask b c) : IsBinarySubmask a c := fun i h => hbc i (hab i h)
/-- A number is a submask of `2 ^ k - 1` exactly when it fits in `k` bits, since `2 ^ k - 1`
is precisely the low `k` bits. -/
theorem isBinarySubmask_two_pow_sub_one_iff {k x : ℕ} :
    IsBinarySubmask x (2 ^ k - 1) ↔ x < 2 ^ k := by
  simp only [IsBinarySubmask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · intro h
    refine Nat.lt_pow_two_of_testBit x fun i hi => ?_
    by_contra hc
    exact absurd (h i (by simpa using hc)) (by omega)
  · intro hx i hi
    by_contra hik
    have hle : (2 : ℕ) ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle)] at hi
    simp at hi
/-- A submask condition splits at a power-of-two boundary: below the boundary and above it
are independent bit ranges. The hypothesis is what makes `a` the low part. -/
theorem isBinarySubmask_add_mul_two_pow_iff {width x a b : ℕ} (ha : a < 2 ^ width) :
    IsBinarySubmask x (a + 2 ^ width * b) ↔
      IsBinarySubmask (x % 2 ^ width) a ∧ IsBinarySubmask (x / 2 ^ width) b := by
  have hmask : ∀ j, (a + 2 ^ width * b).testBit j =
      if j < width then a.testBit j else b.testBit (j - width) := by
    intro j
    have h : a + 2 ^ width * b = 2 ^ width * b + a := by omega
    rw [h, Nat.testBit_two_pow_mul_add b ha j]
  simp only [IsBinarySubmask, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i hi.2
      rw [hmask i, if_pos hi.1] at this
      exact this
    · have := h (i + width) hi
      rw [hmask _, if_neg (by omega)] at this
      simpa using this
  · rintro ⟨hlo, hhi⟩ i hi
    rw [hmask i]
    by_cases hiw : i < width
    · rw [if_pos hiw]
      exact hlo i ⟨hiw, hi⟩
    · rw [if_neg hiw]
      exact hhi (i - width) (by rwa [Nat.sub_add_cancel (by omega)])
end Nat
end

-- Hilbert10.Internal.ForMathlib.SubmaskChoose
section
namespace Nat
/-- The local Lucas factor at bit `i`: `1` unless `k` has a bit that `n` lacks. -/
theorem choose_bit_eq_one_iff (n k i : ℕ) :
    (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 1 ↔ (k.testBit i = true → n.testBit i = true) := by
  rw [← toNat_testBit, ← toNat_testBit]
  cases hn : n.testBit i <;> cases hk : k.testBit i <;> simp
/-- Bits at or above a bound where both numbers vanish impose no constraint. -/
theorem submask_iff_forall_lt {k n a : ℕ} (hk : k < 2 ^ a) :
    IsBinarySubmask k n ↔ ∀ i < a, k.testBit i = true → n.testBit i = true := by
  constructor
  · intro h i _ hi
    exact h i hi
  · intro h i hi
    by_cases hia : i < a
    · exact h i hia hi
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk
        (Nat.pow_le_pow_right (by omega) (by omega)))] at hi
      simp at hi
/-- **Binary submask is binomial parity.** Unconditional: no `k ≤ n` hypothesis. -/
theorem isBinarySubmask_iff_odd_choose (k n : ℕ) :
    IsBinarySubmask k n ↔ Odd (n.choose k) := by
  classical
  set a := max n k + 1 with ha
  have hn : n < 2 ^ a := lt_of_le_of_lt (le_max_left n k) (by
    have := Nat.lt_two_pow_self (n := max n k)
    calc max n k < 2 ^ max n k := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega))
  have hk : k < 2 ^ a := lt_of_le_of_lt (le_max_right n k) (by
    have := Nat.lt_two_pow_self (n := max n k)
    calc max n k < 2 ^ max n k := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega))
  have hluc : n.choose k ≡ ∏ i ∈ Finset.range a,
      (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) [MOD 2] :=
    Choose.lucas_theorem_nat hn hk
  have hodd : Odd (n.choose k) ↔
      (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) % 2 = 1 := by
    rw [Nat.odd_iff]
    exact ⟨fun h => by rwa [← hluc], fun h => by rwa [hluc]⟩
  have hfac : ∀ i, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) ≤ 1 := by
    intro i
    rw [← toNat_testBit, ← toNat_testBit]
    cases n.testBit i <;> cases k.testBit i <;> simp
  have hprod : (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) % 2 = 1 ↔
      ∀ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 1 := by
    constructor
    · intro h i hi
      by_contra hne
      have hzero : (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 0 := by
        have := hfac i; omega
      rw [Finset.prod_eq_zero hi hzero] at h
      simp at h
    · intro h
      have hone : (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) = 1 := by
        rw [Finset.prod_congr rfl h]
        simp
      rw [hone]
  rw [hodd, hprod, submask_iff_forall_lt hk]
  exact ⟨fun h i hi => (choose_bit_eq_one_iff n k i).mpr (h i (Finset.mem_range.mp hi)),
    fun h i hi => (choose_bit_eq_one_iff n k i).mp (h i (Finset.mem_range.mpr hi))⟩
end Nat
end

-- Hilbert10.Internal.ExpDiophChoose
section
namespace Hilbert10
variable {α : Type}
namespace ExpTerm
/-- The base used to read binomial coefficients off as digits: `2 ^ (n + 1)`. -/
def chooseBase (n : ExpTerm α) : ExpTerm α := .pow (.const 2) (.add n (.const 1))
/-- `n.choose k`, as an exponential term in `n` and `k`. -/
def chooseTerm (n k : ExpTerm α) : ExpTerm α :=
  .mod (.div (.pow (.add (chooseBase n) (.const 1)) n) (.pow (chooseBase n) k)) (chooseBase n)
@[simp] theorem eval_chooseTerm (n k : ExpTerm α) (v : α → ℕ) :
    (chooseTerm n k).eval v = (n.eval v).choose (k.eval v) := by
  simp only [chooseTerm, chooseBase, eval]
  exact (Nat.choose_eq_baseDigit (n.eval v) (k.eval v)).symm
end ExpTerm
namespace ExpDioph
theorem of_isBinarySubmask (a b : ExpTerm α) :
    ExpDioph {v : α → ℕ | Nat.IsBinarySubmask (a.eval v) (b.eval v)} := by
  refine (of_eq (s := .mod (ExpTerm.chooseTerm b a) (.const 2)) (t := .const 1)).congr fun v => ?_
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_chooseTerm]
  rw [Nat.isBinarySubmask_iff_odd_choose, Nat.odd_iff]
end ExpDioph
end Hilbert10
end

-- Hilbert10.Internal.BlockPacking
section
namespace Hilbert10
open Finset
/-- `∑ i < t, b ^ i`, the geometric sum that counts one decrement per step. -/
def geom (b t : ℕ) : ℕ := ∑ i ∈ range t, b ^ i
/-- Peeling the first digit: one more step multiplies the geometric sum by the base. -/
theorem geom_succ (b n : ℕ) : geom b (n + 1) = 1 + b * geom b n := by
  simp only [geom, Finset.sum_range_succ']
  rw [Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]
/-- The geometric identity, in the subtraction-free form the arithmetisation needs. Holds
for every base, including degenerate ones. -/
theorem geom_spec (b t : ℕ) : geom b t * b + 1 = geom b t + b ^ t := by
  induction t with
  | zero => simp [geom]
  | succ t ih =>
    rw [geom_succ, pow_succ]
    nlinarith [ih]
/-- The geometric identity determines its solution, for any base at least `2`. This is what
lets an encoding carry the geometric sum as a *variable* rather than a computed value. -/
theorem geom_unique {b t G : ℕ} (hb : 2 ≤ b) (h : G * b + 1 = G + b ^ t) :
    G = geom b t := by
  obtain ⟨C, hC⟩ : ∃ C, b = C + 1 := ⟨b - 1, by omega⟩
  have hC0 : 0 < C := by omega
  have h1 : G * C + 1 = b ^ t := by
    have h' : G * C + G + 1 = G + b ^ t := by
      calc G * C + G + 1 = G * (C + 1) + 1 := by ring
        _ = G + b ^ t := by rw [← hC]; exact h
    omega
  have h2 : geom b t * C + 1 = b ^ t := by
    have hg := geom_spec b t
    have h' : geom b t * C + geom b t + 1 = geom b t + b ^ t := by
      calc geom b t * C + geom b t + 1 = geom b t * (C + 1) + 1 := by ring
        _ = geom b t + b ^ t := by rw [← hC]; exact hg
    omega
  exact Nat.eq_of_mul_eq_mul_right hC0 (Nat.add_right_cancel (h1.trans h2.symm))
/-- Permitted register values are `< 2 ^ k`. -/
def dataBound (k : ℕ) : ℕ := 2 ^ k
/-- The packing base: one guard bit above the data field. -/
def blockBase (k : ℕ) : ℕ := 2 ^ (k + 1)
def guardMask (k t : ℕ) : ℕ := (dataBound k - 1) * geom (blockBase k) t
theorem guardMask_zero (k : ℕ) : guardMask k 0 = 0 := by simp [guardMask, geom]
/-- One more block, prepended below the rest. -/
theorem guardMask_succ (k t : ℕ) :
    guardMask k (t + 1) = (dataBound k - 1) + blockBase k * guardMask k t := by
  simp only [guardMask, geom_succ, Nat.mul_add, mul_one]
  ring
/-- The split, specialised to the block layout. The content is generic — see
`Nat.isBinarySubmask_add_mul_two_pow_iff` — since `blockBase k` is a power of two. -/
theorem isBinarySubmask_split {k x a b : ℕ} (ha : a < blockBase k) :
    Nat.IsBinarySubmask x (a + blockBase k * b) ↔
      Nat.IsBinarySubmask (x % blockBase k) a ∧ Nat.IsBinarySubmask (x / blockBase k) b :=
  Nat.isBinarySubmask_add_mul_two_pow_iff ha
theorem isBinarySubmask_dataBound_sub_one_iff {k x : ℕ} :
    Nat.IsBinarySubmask x (dataBound k - 1) ↔ x < dataBound k :=
  Nat.isBinarySubmask_two_pow_sub_one_iff
/-- **The mask characterisation.** Stated as an equivalence, so that it serves soundness
(every block bound, plus the global bound), completeness (the mask reduced to ordinary bounds
on packed values), and fixes #34's exact semantic contract. -/
theorem isBinarySubmask_guardMask_iff {k t R : ℕ} :
    Nat.IsBinarySubmask R (guardMask k t) ↔
      R < blockBase k ^ t ∧ ∀ i < t, (R / blockBase k ^ i) % blockBase k < dataBound k := by
  induction t generalizing R with
  | zero =>
    simp only [guardMask_zero, pow_zero, Nat.lt_one_iff, Nat.isBinarySubmask_zero_iff]
    constructor
    · intro h
      exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      exact h
  | succ t ih =>
    have hlow : dataBound k - 1 < blockBase k := by
      simp only [dataBound, blockBase]
      have h1 : 0 < 2 ^ k := Nat.two_pow_pos k
      have h2 : (2 : ℕ) ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    rw [guardMask_succ, isBinarySubmask_split hlow, isBinarySubmask_dataBound_sub_one_iff, ih]
    have hB : 0 < blockBase k := by simp [blockBase]
    constructor
    · rintro ⟨hmod, hdiv, hblk⟩
      refine ⟨?_, fun i hi => ?_⟩
      · rw [pow_succ]
        exact (Nat.div_lt_iff_lt_mul hB).mp hdiv
      · cases i with
        | zero => simpa using hmod
        | succ i =>
          have := hblk i (by omega)
          rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this
    · rintro ⟨hlt, hblk⟩
      refine ⟨by simpa using hblk 0 (by omega), ?_, fun i hi => ?_⟩
      · refine (Nat.div_lt_iff_lt_mul hB).mpr ?_
        rwa [← pow_succ]
      · have := hblk (i + 1) (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_succ']
end Hilbert10
end

-- Hilbert10.Internal.RunWidth
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
/-- Everything a single configuration needs to fit, added up. -/
def configWeight (c : Config k) : ℕ := c.pc + ∑ r, c.regs r
/-- The jump targets of one instruction, added up. -/
def Instr.jumpWeight : Instr k → ℕ
  | .inc _ j => j
  | .dec _ jpos jzero => jpos + jzero
/-- Everything the program's own constants need to fit, added up. -/
def programWeight (P : Program k) : ℕ := P.length + (P.map Instr.jumpWeight).sum
/-- A width large enough for the first `n + 1` configurations of the run from `c`, and for the
program's constants. -/
def runWidth (P : Program k) (c : Config k) (n : ℕ) : ℕ :=
  programWeight P + ∑ i ∈ Finset.range (n + 1), configWeight (run P c i)
theorem pc_le_configWeight (c : Config k) : c.pc ≤ configWeight c := Nat.le_add_right _ _
theorem regs_le_configWeight (c : Config k) (r : Fin k) : c.regs r ≤ configWeight c :=
  le_trans (Finset.single_le_sum (f := c.regs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
    (Nat.le_add_left _ _)
theorem length_le_programWeight (P : Program k) : P.length ≤ programWeight P :=
  Nat.le_add_right _ _
theorem programWeight_le_runWidth (P : Program k) (c : Config k) (n : ℕ) :
    programWeight P ≤ runWidth P c n := Nat.le_add_right _ _
theorem configWeight_le_runWidth {P : Program k} {c : Config k} {i n : ℕ} (hi : i ≤ n) :
    configWeight (run P c i) ≤ runWidth P c n :=
  le_trans (Finset.single_le_sum (f := fun j => configWeight (run P c j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))) (Nat.le_add_left _ _)
/-- The one arithmetic fact this file uses: a weight is dwarfed by two to that weight. -/
theorem lt_two_pow_runWidth {P : Program k} {c : Config k} {n m : ℕ} (h : m ≤ runWidth P c n) :
    m < 2 ^ runWidth P c n :=
  lt_of_le_of_lt h Nat.lt_two_pow_self
theorem fits_runWidth {P : Program k} {c : Config k} {i n : ℕ} (hi : i ≤ n) :
    FitsConfig (runWidth P c n) (run P c i) :=
  ⟨lt_two_pow_runWidth (le_trans (pc_le_configWeight _) (configWeight_le_runWidth hi)),
    fun r => lt_two_pow_runWidth
      (le_trans (regs_le_configWeight _ r) (configWeight_le_runWidth hi))⟩
theorem length_lt_two_pow_runWidth (P : Program k) (c : Config k) (n : ℕ) :
    P.length < 2 ^ runWidth P c n :=
  lt_two_pow_runWidth (le_trans (length_le_programWeight P) (programWeight_le_runWidth P c n))
theorem encodedStep_run {P : Program k} {c : Config k} {i n : ℕ} (hi : i < n)
    (hpc : (run P c i).pc < P.length) :
    EncodedStep P (runWidth P c n) (configCode (runWidth P c n) (run P c i))
      (configCode (runWidth P c n) (run P c (i + 1))) := by
  have hstep : step P (run P c i) = run P c (i + 1) := (run_succ P c i).symm
  rw [← hstep]
  exact encodedStep_configCode (fits_runWidth (by omega))
    (hstep ▸ fits_runWidth (P := P) (c := c) (i := i + 1) (n := n) (by omega)) hpc
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.PackedRun
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
/-- **A packed run.** `R` codes `n + 1` configurations in blocks of width `w * (k + 1) + 1`,
consecutive blocks are related by one step of `P`, and the first and last are `start` and
`finish`. -/
def EncodedRun (P : Program k) (w n R start finish : ℕ) : Prop :=
  Nat.IsBinarySubmask R (guardMask (w * (k + 1)) (n + 1)) ∧
    configField (w * (k + 1) + 1) R 0 = start ∧
      configField (w * (k + 1) + 1) R n = finish ∧
        ∀ i < n, EncodedStep P w (configField (w * (k + 1) + 1) R i)
          (configField (w * (k + 1) + 1) R (i + 1))
/-- The packing: block `i` is the code of the `i`-th configuration. -/
def packRun (P : Program k) (c : Config k) (w n : ℕ) : ℕ :=
  fieldsCode (w * (k + 1) + 1) fun i : Fin (n + 1) => configCode w (run P c i)
/-- Each block of a configuration code sits strictly inside its data field, leaving the guard
bit clear. This is the one numeric fact the outer layer needs about the inner one. -/
theorem configCode_lt_dataBound {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < dataBound (w * (k + 1)) :=
  configCode_lt_two_pow h
theorem configCode_lt_blockBase {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < 2 ^ (w * (k + 1) + 1) :=
  lt_trans (configCode_lt_two_pow h) (Nat.pow_lt_pow_right (by norm_num) (by omega))
/-- Extraction: the blocks of `packRun` are the configuration codes. -/
theorem field_packRun {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) {i : ℕ} (hi : i ≤ n) :
    configField (w * (k + 1) + 1) (packRun P c w n) i = configCode w (run P c i) := by
  have := field_fieldsCode
    (w := w * (k + 1) + 1) (f := fun j : Fin (n + 1) => configCode w (run P c j))
    (fun j => configCode_lt_blockBase (hfit j (by omega))) ⟨i, by omega⟩
  simpa [packRun] using this
theorem packRun_lt {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) :
    packRun P c w n < blockBase (w * (k + 1)) ^ (n + 1) :=
  fieldsCode_lt fun j => configCode_lt_blockBase (hfit j (by omega))
/-- The guard bits are clear. Immediately from `BlockPacking`'s characterisation, since each
block is a configuration code and so below `dataBound`. -/
theorem isBinarySubmask_packRun {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) :
    Nat.IsBinarySubmask (packRun P c w n) (guardMask (w * (k + 1)) (n + 1)) := by
  refine isBinarySubmask_guardMask_iff.mpr ⟨packRun_lt hfit, fun i hi => ?_⟩
  rw [show packRun P c w n / blockBase (w * (k + 1)) ^ i % blockBase (w * (k + 1))
      = configField (w * (k + 1) + 1) (packRun P c w n) i from rfl,
    field_packRun hfit (by omega)]
  exact configCode_lt_dataBound (hfit i (by omega))
/-- **Every prefix of a run packs.** The width is #46's, so no fitting hypothesis is needed. -/
theorem encodedRun_packRun {P : Program k} {c : Config k} {n : ℕ}
    (hin : ∀ i < n, (run P c i).pc < P.length) :
    EncodedRun P (runWidth P c n) n (packRun P c (runWidth P c n) n)
      (configCode (runWidth P c n) c) (configCode (runWidth P c n) (run P c n)) := by
  set w := runWidth P c n with hw
  have hfit : ∀ i ≤ n, FitsConfig w (run P c i) := fun i hi => fits_runWidth hi
  refine ⟨isBinarySubmask_packRun hfit, ?_, field_packRun hfit le_rfl, fun i hi => ?_⟩
  · rw [field_packRun hfit (Nat.zero_le n), run_zero]
  · rw [field_packRun hfit (by omega), field_packRun hfit (by omega)]
    exact encodedStep_run hi (hin i hi)
/-- **The endpoint #49 consumes.** An accepting run of `P` is a packed run from the clean input
configuration to the clean output configuration, *with the boundary constants bounded*.

The three bounds are not redundant with the mask. `EncodedRun` bounds its blocks, but an
oversized `x`, `y` or `P.length` carries inside `configCode` exactly as an oversized register
value carried inside `setField` before #45 was corrected, and the packed run would still satisfy
every block constraint. Stating them is what lets #48 recover the *exact* clean boundary
configurations rather than merely bounded ones. They are free at #46's width and cheap for
`ExpDioph`, being three `of_lt` conjuncts.

`Accepts` supplies exactly what `encodedRun_packRun` needs: the run length, the in-range program
counter at every transition, and the exit equation. Fitting comes from #46 internally and is
never an obligation on the caller. -/
theorem exists_encodedRun_of_accepts {P : Program (k + 1)} {x y : ℕ} (h : Accepts P x y) :
    ∃ n w R, x < 2 ^ w ∧ y < 2 ^ w ∧ P.length < 2 ^ w ∧
      EncodedRun P w n R
        (configCode w (⟨0, unaryConfig k x⟩ : Config (k + 1)))
        (configCode w (⟨P.length, unaryConfig k y⟩ : Config (k + 1))) := by
  obtain ⟨n, hin, hex⟩ := h
  refine ⟨n, runWidth P ⟨0, unaryConfig k x⟩ n,
    packRun P ⟨0, unaryConfig k x⟩ (runWidth P ⟨0, unaryConfig k x⟩ n) n, ?_, ?_,
    length_lt_two_pow_runWidth P ⟨0, unaryConfig k x⟩ n, ?_⟩
  · have := (fits_runWidth (P := P) (c := ⟨0, unaryConfig k x⟩) (i := 0) (n := n)
      (Nat.zero_le n)).2 0
    rw [run_zero] at this
    simpa using this
  · have := (fits_runWidth (P := P) (c := ⟨0, unaryConfig k x⟩) (i := n) (n := n) le_rfl).2 0
    rw [hex] at this
    simpa using this
  · have := encodedRun_packRun (P := P) (c := ⟨0, unaryConfig k x⟩) (n := n) hin
    rwa [hex] at this
/-- The code of a clean configuration, in closed form. The register file is zero above
register `0`, so the whole code is two terms — which is what makes the endpoint equalities of
#49 ordinary exponential terms rather than nested sums. -/
theorem configCode_unaryConfig (w p x : ℕ) :
    configCode w (⟨p, unaryConfig k x⟩ : Config (k + 1)) = p + 2 ^ w * x := by
  have h1 : (@Fin.cons (k + 1) (fun _ => ℕ) p (unaryConfig k x)) ∘ Fin.succ = unaryConfig k x := by
    funext i; simp
  have h2 : (unaryConfig k x) ∘ Fin.succ = fun _ : Fin k => 0 := by
    funext i; exact unaryConfig_of_ne (Fin.succ_ne_zero i)
  rw [configCode, fieldsCode_succ, h1, fieldsCode_succ, h2, fieldsCode_const_zero]
  simp
/-- **A packed run really is a run.** Generic in the boundary configurations; the clean
specialisation comes after.

The invariant is that block `i`, decoded, is the `i`-th configuration of the run. It is
maintained by `decodeConfig_step_of_encodedStep`, which needs only the block bound the mask
already supplies, and `n = 0` needs no separate case because the base case is the identification
of block `0`. -/
theorem encodedRun_sound {P : Program k} {w n R : ℕ} {start finish : Config k}
    (hs : FitsConfig w start) (hf : FitsConfig w finish)
    (h : EncodedRun P w n R (configCode w start) (configCode w finish)) :
    (∀ i < n, (run P start i).pc < P.length) ∧ run P start n = finish := by
  obtain ⟨hmask, h0, hn, hstep⟩ := h
  have hblk : ∀ i < n + 1, configField (w * (k + 1) + 1) R i < 2 ^ (w * (k + 1)) := fun i hi =>
    (isBinarySubmask_guardMask_iff.mp hmask).2 i hi
  have key : ∀ i, i ≤ n → decodeConfig w (configField (w * (k + 1) + 1) R i) = run P start i := by
    intro i
    induction i with
    | zero => intro _; rw [h0, decodeConfig_configCode hs, run_zero]
    | succ i ih =>
      intro hi
      rw [decodeConfig_step_of_encodedStep (hblk i (by omega)) (hstep i (by omega)),
        ih (by omega), run_succ]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [← key i (by omega)]
    exact configField_zero_lt_of_encodedStep (hstep i hi)
  · rw [← key n le_rfl, hn, decodeConfig_configCode hf]
/-- The clean boundary configurations fit as soon as their two constants do. -/
theorem fitsConfig_unaryConfig {w p x : ℕ} (hp : p < 2 ^ w) (hx : x < 2 ^ w) :
    FitsConfig w (⟨p, unaryConfig k x⟩ : Config (k + 1)) := by
  refine ⟨hp, fun i => ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · simpa using hx
  · simp [unaryConfig_of_ne hi]
/-- **The exact endpoint.** `Accepts` — the trace relation #20 hands over — is *equivalent* to
the existence of a packed run with bounded boundary constants.

`EncodedRun` itself stays generic; the boundary bounds live only here, where they are needed to
pin the endpoints down to the clean configurations. #49 targets this right-hand side verbatim. -/
theorem accepts_iff_exists_encodedRun {P : Program (k + 1)} {x y : ℕ} :
    Accepts P x y ↔
      ∃ n w R, x < 2 ^ w ∧ y < 2 ^ w ∧ P.length < 2 ^ w ∧
        EncodedRun P w n R
          (configCode w (⟨0, unaryConfig k x⟩ : Config (k + 1)))
          (configCode w (⟨P.length, unaryConfig k y⟩ : Config (k + 1))) := by
  refine ⟨exists_encodedRun_of_accepts, ?_⟩
  rintro ⟨n, w, R, hx, hy, hlen, hrun⟩
  exact ⟨n, encodedRun_sound (fitsConfig_unaryConfig (Nat.two_pow_pos w) hx)
    (fitsConfig_unaryConfig hlen hy) hrun⟩
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.AcceptsDioph
section
namespace Hilbert10
namespace RegisterMachine
variable {α : Type} {k : ℕ}
/-- The data width of one block: `w * (k + 1)` for a `k`-register machine. -/
def dataBaseTerm (k : ℕ) (W : ExpTerm α) : ExpTerm α :=
  .pow (.const 2) (.mul W (.const (k + 1)))
@[simp] theorem eval_dataBaseTerm (k : ℕ) (W : ExpTerm α) (v : α → ℕ) :
    (dataBaseTerm k W).eval v = 2 ^ (W.eval v * (k + 1)) := rfl
/-- The outer packing base: one block is the data plus one guard bit. -/
def outerBaseTerm (k : ℕ) (W : ExpTerm α) : ExpTerm α :=
  .pow (.const 2) (.add (.mul W (.const (k + 1))) (.const 1))
@[simp] theorem eval_outerBaseTerm (k : ℕ) (W : ExpTerm α) (v : α → ℕ) :
    (outerBaseTerm k W).eval v = 2 ^ (W.eval v * (k + 1) + 1) := rfl
/-- **Outer block lookup at a variable index.** -/
def blockTerm (k : ℕ) (W R I : ExpTerm α) : ExpTerm α :=
  .mod (.div R (.pow (outerBaseTerm k W) I)) (outerBaseTerm k W)
@[simp] theorem eval_blockTerm (k : ℕ) (W R I : ExpTerm α) (v : α → ℕ) :
    (blockTerm k W R I).eval v
      = configField (W.eval v * (k + 1) + 1) (R.eval v) (I.eval v) := rfl
/-- **The obligation for one program**: a bounded conjunction of step relations over a variable
number of block indices, bundled with the two facts any proof of it would have to assume anyway.

Stated with `N`, `W`, `R` as terms and the index quantified semantically, so that it cannot be
satisfied by making the index a numeral or by assuming a representable lookup function.

Separated from `Aggregation` because it is provable for particular programs — see
`Spike/SelectorSliceDioph` — long before it is provable for all of them, and the endpoint below
only ever needs it at the one program it is applied to. -/
def StepBundle (P : Program k) (N W R : ExpTerm α) : Set (α → ℕ) :=
  {v : α → ℕ |
    P.length < 2 ^ W.eval v ∧
    Nat.IsBinarySubmask (R.eval v) (guardMask (W.eval v * (k + 1)) (N.eval v + 1)) ∧
    ∀ i < N.eval v,
      EncodedStep P (W.eval v)
        (configField (W.eval v * (k + 1) + 1) (R.eval v) i)
        (configField (W.eval v * (k + 1) + 1) (R.eval v) (i + 1))}
/-- **The sole remaining representability obligation of #21**: `StepBundle`, uniformly in the
program. -/
def Aggregation (k : ℕ) : Prop :=
  ∀ {α : Type} (P : Program k) (N W R : ExpTerm α), ExpDioph (StepBundle P N W R)
/-- The witness block of `expDioph_accepts`: `0` is the run length, `1` the width, `2` the
packed run. There is no fourth witness — the geometric sum moved inside `Aggregation`. -/
def runBody (P : Program (k + 1)) (X Y : ExpTerm α) : Set ((α ⊕ Fin 3) → ℕ) :=
  {u | (X.map Sum.inl).eval u < 2 ^ u (Sum.inr 1) ∧
    (Y.map Sum.inl).eval u < 2 ^ u (Sum.inr 1) ∧
    configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) 0
      = 2 ^ u (Sum.inr 1) * (X.map Sum.inl).eval u ∧
    configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) (u (Sum.inr 0))
      = P.length + 2 ^ u (Sum.inr 1) * (Y.map Sum.inl).eval u ∧
    (P.length < 2 ^ u (Sum.inr 1) ∧
      Nat.IsBinarySubmask (u (Sum.inr 2))
        (guardMask (u (Sum.inr 1) * (k + 1 + 1)) (u (Sum.inr 0) + 1)) ∧
      ∀ i < u (Sum.inr 0),
        EncodedStep P (u (Sum.inr 1))
          (configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) i)
          (configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) (i + 1)))}
theorem expDioph_runBody_of_bundle {P : Program (k + 1)}
    (hP : ∀ {β : Type} (N W R : ExpTerm β), ExpDioph (StepBundle P N W R)) (X Y : ExpTerm α) :
    ExpDioph (runBody P X Y) := by
  refine ExpDioph.congr (ExpDioph.and
    (ExpDioph.of_lt (s := X.map Sum.inl) (t := widthTerm (.var (Sum.inr 1)))) (ExpDioph.and
    (ExpDioph.of_lt (s := Y.map Sum.inl) (t := widthTerm (.var (Sum.inr 1)))) (ExpDioph.and
    (ExpDioph.of_eq
      (s := blockTerm (k + 1) (.var (Sum.inr 1)) (.var (Sum.inr 2)) (.const 0))
      (t := .mul (widthTerm (.var (Sum.inr 1))) (X.map Sum.inl))) (ExpDioph.and
    (ExpDioph.of_eq
      (s := blockTerm (k + 1) (.var (Sum.inr 1)) (.var (Sum.inr 2)) (.var (Sum.inr 0)))
      (t := .add (.const P.length) (.mul (widthTerm (.var (Sum.inr 1))) (Y.map Sum.inl))))
    (hP (.var (Sum.inr 0)) (.var (Sum.inr 1)) (.var (Sum.inr 2))))))) ?_
  intro u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, runBody, StepBundle, widthTerm, ExpTerm.eval,
    eval_blockTerm]
theorem expDioph_accepts_of_bundle {P : Program (k + 1)}
    (hP : ∀ {β : Type} (N W R : ExpTerm β), ExpDioph (StepBundle P N W R)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} := by
  refine ExpDioph.congr (ExpDioph.ex (expDioph_runBody_of_bundle hP X Y)) fun v => ?_
  simp only [runBody, Set.mem_ofPred_eq, ExpTerm.eval_map, Sum.elim_comp_inl, Sum.elim_inr]
  rw [accepts_iff_exists_encodedRun]
  simp only [EncodedRun, configCode_unaryConfig, Nat.zero_add]
  constructor
  · rintro ⟨u, hx, hy, h0, hn, hlen, hmask, hstep⟩
    exact ⟨u 0, u 1, u 2, hx, hy, hlen, hmask, h0, hn, hstep⟩
  · rintro ⟨n, w, R, hx, hy, hlen, hmask, h0, hn, hstep⟩
    exact ⟨![n, w, R], hx, hy, h0, hn, hlen, hmask, hstep⟩
/-- **The endpoint, conditional on aggregation.** -/
theorem expDioph_accepts (hagg : Aggregation (k + 1)) (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  expDioph_accepts_of_bundle (fun {β} N W R => hagg (α := β) P N W R) X Y
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.SelectorMask
section
namespace Hilbert10
namespace RegisterMachine
variable {W : ℕ}
theorem fieldsCode_add (W : ℕ) : ∀ {n : ℕ} (a c : Fin n → ℕ),
    fieldsCode W a + fieldsCode W c = fieldsCode W fun i => a i + c i
  | 0, _, _ => rfl
  | n + 1, a, c => by
    rw [fieldsCode_succ, fieldsCode_succ, fieldsCode_succ,
      show ((fun i => a i + c i) ∘ Fin.succ) = (fun i => (a ∘ Fin.succ) i + (c ∘ Fin.succ) i) from
        rfl,
      ← fieldsCode_add W (a ∘ Fin.succ) (c ∘ Fin.succ)]
    ring
theorem fieldsCode_smul (W m : ℕ) : ∀ {n : ℕ} (a : Fin n → ℕ),
    m * fieldsCode W a = fieldsCode W fun i => m * a i
  | 0, _ => by simp [fieldsCode]
  | n + 1, a => by
    rw [fieldsCode_succ, fieldsCode_succ,
      show ((fun i => m * a i) ∘ Fin.succ) = (fun i => m * (a ∘ Fin.succ) i) from rfl,
      ← fieldsCode_smul W m (a ∘ Fin.succ)]
    ring
/-- Base-`2 ^ W` uniqueness, in packing form. -/
theorem fieldsCode_injective {n : ℕ} {a c : Fin n → ℕ} (ha : ∀ i, a i < 2 ^ W)
    (hc : ∀ i, c i < 2 ^ W) (h : fieldsCode W a = fieldsCode W c) : a = c := by
  funext i
  rw [← field_fieldsCode ha i, ← field_fieldsCode hc i, h]
theorem fieldsCode_sum {ι : Type} (W : ℕ) {n : ℕ} (s : Finset ι) (g : ι → Fin n → ℕ) :
    ∑ p ∈ s, fieldsCode W (g p) = fieldsCode W fun i => ∑ p ∈ s, g p i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, ih, fieldsCode_add]
    exact congrArg _ (funext fun i => (Finset.sum_insert (f := fun q => g q i) hp).symm)
theorem fieldsCode_sum_smul {ι : Type} (W : ℕ) {n : ℕ} (s : Finset ι)
    (m : ι → ℕ) (g : ι → Fin n → ℕ) :
    ∑ p ∈ s, m p * fieldsCode W (g p) = fieldsCode W fun i => ∑ p ∈ s, m p * g p i := by
  rw [← fieldsCode_sum]
  exact Finset.sum_congr rfl fun p _ => fieldsCode_smul W (m p) (g p)
/-- The selector-condition shape: one global equation between a scaled sum of lanes and a lane
is the family of its block equations. -/
theorem fieldsCode_sum_smul_eq_iff {ι : Type} {W n : ℕ} {s : Finset ι}
    {m : ι → ℕ} {g : ι → Fin n → ℕ} {d : Fin n → ℕ}
    (h : ∀ i, ∑ p ∈ s, m p * g p i < 2 ^ W) (hd : ∀ i, d i < 2 ^ W) :
    ∑ p ∈ s, m p * fieldsCode W (g p) = fieldsCode W d ↔ ∀ i, ∑ p ∈ s, m p * g p i = d i := by
  rw [fieldsCode_sum_smul]
  constructor
  · intro heq i
    exact congrFun (fieldsCode_injective h hd heq) i
  · intro heq
    exact congrArg _ (funext heq)
/-- **Only selected scalars have to fit.** A scaled sum of selectors is blockwise exactly when
every selector that is used *somewhere* carries a scalar below the block bound; a selector that
is identically zero imposes nothing at all.

This is the mechanism behind the disjunctions `Sₚ = 0 ∨ targetₚ < 2 ^ w` in the condition list.
It is what stops an oversized target on an unreachable branch from being required to fit, and it
is why the bound must be stated per branch rather than over the whole program. -/
theorem fieldsCode_selected_smul_eq_iff {ι : Type} {W n : ℕ} {s : Finset ι} {m : ι → ℕ}
    {sel : ι → Fin n → ℕ} {d : Fin n → ℕ}
    (hone : ∀ i, ∑ p ∈ s, sel p i = 1)
    (hfit : ∀ p ∈ s, (∀ i, sel p i = 0) ∨ m p < 2 ^ W)
    (hd : ∀ i, d i < 2 ^ W) :
    ∑ p ∈ s, m p * fieldsCode W (sel p) = fieldsCode W d ↔
      ∀ i, ∑ p ∈ s, m p * sel p i = d i := by
  classical
  refine fieldsCode_sum_smul_eq_iff (fun i => ?_) hd
  obtain ⟨p₀, hp₀s, hp₀⟩ : ∃ p ∈ s, sel p i ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    have h1 := hone i
    rw [Finset.sum_congr rfl fun p hp => hcon p hp] at h1
    simp at h1
  have hle : sel p₀ i ≤ ∑ p ∈ s, sel p i :=
    Finset.single_le_sum (f := fun p => sel p i) (fun _ _ => Nat.zero_le _) hp₀s
  rw [hone i] at hle
  have hp₀one : sel p₀ i = 1 := by omega
  have hsplit : sel p₀ i + ∑ p ∈ s.erase p₀, sel p i = 1 :=
    (Finset.add_sum_erase s (fun p => sel p i) hp₀s).trans (hone i)
  have hzero : ∑ p ∈ s.erase p₀, sel p i = 0 := by omega
  have herase : ∑ p ∈ s.erase p₀, m p * sel p i = 0 :=
    Finset.sum_eq_zero fun p hp => by rw [Finset.sum_eq_zero_iff.mp hzero p hp, mul_zero]
  have hval : ∑ p ∈ s, m p * sel p i = m p₀ := by
    rw [← Finset.add_sum_erase s (fun p => m p * sel p i) hp₀s, herase, hp₀one, mul_one]
    omega
  rw [hval]
  rcases hfit p₀ hp₀s with h | h
  · exact absurd (h i) hp₀
  · exact h
theorem fieldsCode_const (W v : ℕ) : ∀ {t : ℕ},
    fieldsCode W (fun _ : Fin t => v) = v * geom (2 ^ W) t
  | 0 => by simp [fieldsCode, geom]
  | t + 1 => by
    rw [fieldsCode_succ,
      show ((fun _ : Fin (t + 1) => v) ∘ Fin.succ) = fun _ : Fin t => v from rfl,
      fieldsCode_const W v, geom_succ]
    ring
/-- **The lane mask says exactly what it should.** Being a submask of `(2 ^ v - 1)` repeated in
every block is being below `(2 ^ W) ^ t` with every block below `2 ^ v`. Mirrors
`isBinarySubmask_guardMask_iff`, which is the same statement at `v = W - 1`. -/
theorem isBinarySubmask_constMask_iff {W v : ℕ} (hv : v ≤ W) : ∀ {t X : ℕ},
    Nat.IsBinarySubmask X ((2 ^ v - 1) * geom (2 ^ W) t) ↔
      X < (2 ^ W) ^ t ∧ ∀ i < t, configField W X i < 2 ^ v := by
  intro t
  induction t with
  | zero =>
    intro X
    simp only [geom, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, Nat.lt_one_iff,
      Nat.isBinarySubmask_zero_iff]
    exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
  | succ t ih =>
    intro X
    have hlow : 2 ^ v - 1 < 2 ^ W := by
      have h1 : (2 : ℕ) ^ v ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hv
      have h2 : 0 < (2 : ℕ) ^ v := Nat.two_pow_pos v
      omega
    have hB : 0 < (2 : ℕ) ^ W := Nat.two_pow_pos W
    rw [geom_succ, Nat.mul_add, mul_one,
      show (2 ^ v - 1) * (2 ^ W * geom (2 ^ W) t) = 2 ^ W * ((2 ^ v - 1) * geom (2 ^ W) t) by ring,
      Nat.isBinarySubmask_add_mul_two_pow_iff hlow,
      Nat.isBinarySubmask_two_pow_sub_one_iff, ih]
    constructor
    · rintro ⟨hmod, hlt, hblk⟩
      refine ⟨?_, fun i hi => ?_⟩
      · rw [pow_succ]
        exact (Nat.div_lt_iff_lt_mul hB).mp hlt
      · cases i with
        | zero => rwa [configField_zero]
        | succ i => rw [configField_succ]; exact hblk i (by omega)
    · rintro ⟨hlt, hblk⟩
      refine ⟨by have := hblk 0 (by omega); rwa [configField_zero] at this, ?_,
        fun i hi => ?_⟩
      · refine (Nat.div_lt_iff_lt_mul hB).mpr ?_
        rwa [← pow_succ]
      · have := hblk (i + 1) (by omega)
        rwa [configField_succ] at this
/-- **Normalising a packed witness.** Every masked number is the packing of its own fields, with
each field bounded. This is the first move in every soundness argument: apply it once per
witness, and afterwards work only with `Fin t` functions. -/
theorem packed_eq_fieldsCode {W v t X : ℕ} (hv : v ≤ W)
    (h : Nat.IsBinarySubmask X ((2 ^ v - 1) * geom (2 ^ W) t)) :
    X = fieldsCode W (fun i : Fin t => configField W X i) ∧
      ∀ i : Fin t, configField W X i < 2 ^ v := by
  obtain ⟨hlt, hblk⟩ := (isBinarySubmask_constMask_iff hv).mp h
  exact ⟨(fieldsCode_configField hlt).symm, fun i => hblk i i.isLt⟩
theorem fieldsCode_eq_sum (W : ℕ) : ∀ {n : ℕ} (f : Fin n → ℕ),
    fieldsCode W f = ∑ i : Fin n, (2 ^ W) ^ (i : ℕ) * f i := by
  intro n
  induction n with
  | zero => simp [fieldsCode]
  | succ n ih =>
    intro f
    rw [fieldsCode_succ, ih (f ∘ Fin.succ), Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Function.comp_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
/-- **`R` is the scaled sum of its lanes.** The identity that lets the selector encoding talk
about registers separately while #47's packed run stays exactly as it is. -/
theorem fieldsCode_configCode_eq_lanes {k : ℕ} (w : ℕ) {n : ℕ} (cs : Fin n → Config k) :
    fieldsCode (w * (k + 1) + 1) (fun i => configCode w (cs i))
      = ∑ j : Fin (k + 1), (2 ^ w) ^ (j : ℕ) *
          fieldsCode (w * (k + 1) + 1)
            (fun i => (@Fin.cons k (fun _ => ℕ) (cs i).pc (cs i).regs) j) := by
  rw [fieldsCode_sum_smul]
  exact congrArg _ (funext fun i => fieldsCode_eq_sum w _)
theorem fieldsCode_snoc (W : ℕ) : ∀ {n : ℕ} (f : Fin (n + 1) → ℕ),
    fieldsCode W f = fieldsCode W (Fin.init f) + (2 ^ W) ^ n * f (Fin.last n) := by
  intro n
  induction n with
  | zero =>
    intro f
    rw [fieldsCode_succ]
    simp [fieldsCode]
  | succ n ih =>
    intro f
    have h2 : ((Fin.init f) ∘ Fin.succ) = Fin.init (f ∘ Fin.succ) := by
      funext i
      exact congrArg f (Fin.ext (by simp))
    have h3 : (f ∘ Fin.succ) (Fin.last n) = f (Fin.last (n + 1)) :=
      congrArg f (Fin.ext (by simp))
    rw [fieldsCode_succ, fieldsCode_succ W n (Fin.init f), h2, ih (f ∘ Fin.succ), h3,
      show (Fin.init f) 0 = f 0 from congrArg f (Fin.ext (by simp))]
    ring
theorem fieldsCode_mod_pow {W n : ℕ} {f : Fin (n + 1) → ℕ} (hf : ∀ i, f i < 2 ^ W) :
    fieldsCode W f % (2 ^ W) ^ n = fieldsCode W (Fin.init f) := by
  rw [fieldsCode_snoc, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (fieldsCode_lt fun i => hf _)
theorem fieldsCode_div (W : ℕ) {n : ℕ} (f : Fin (n + 1) → ℕ) (h0 : f 0 < 2 ^ W) :
    fieldsCode W f / 2 ^ W = fieldsCode W (f ∘ Fin.succ) := by
  rw [fieldsCode_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt h0,
    Nat.zero_add]
theorem sum_indicator {L m : ℕ} (h : m < L) (f : Fin L → ℕ) :
    ∑ p : Fin L, (if (p : ℕ) = m then f p else 0) = f ⟨m, h⟩ := by
  rw [Finset.sum_congr rfl (g := fun p : Fin L => if p = ⟨m, h⟩ then f p else 0) fun p _ => ?_]
  · simp
  · by_cases hp : (p : ℕ) = m
    · rw [if_pos hp, if_pos (Fin.ext hp)]
    · rw [if_neg hp, if_neg (fun he : p = ⟨m, h⟩ => hp (by rw [he]))]
/-- A sum whose family vanishes off one index collapses to that index. -/
theorem sum_eq_of_vanishing {L : ℕ} {g : Fin L → ℕ} {q : Fin L} (h : ∀ p, p ≠ q → g p = 0) :
    ∑ p : Fin L, g p = g q :=
  Finset.sum_eq_single q (fun p _ hp => h p hp) (fun hq => absurd (Finset.mem_univ q) hq)
/-- A family of naturals summing to `1` is `1` at one index and `0` everywhere else. -/
theorem exists_unique_of_sum_eq_one {L : ℕ} {g : Fin L → ℕ} (h : ∑ p : Fin L, g p = 1) :
    ∃ q, g q = 1 ∧ ∀ p, p ≠ q → g p = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ p : Fin L, g p ≠ 0)
  have hsplit : g q + ∑ p ∈ Finset.univ.erase q, g p = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ q)]; exact h
  refine ⟨q, by omega, fun p hp => ?_⟩
  have hz : ∑ p ∈ Finset.univ.erase q, g p = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp hz) p (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.SelectorRegs
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
namespace Instr
/-- The target of the ordinary branch. -/
def jumpPos : Instr k → ℕ
  | .inc _ j => j
  | .dec _ jpos _ => jpos
/-- The target of the zero branch; an increment has none. -/
def jumpZero : Instr k → ℕ
  | .inc _ _ => 0
  | .dec _ _ jzero => jzero
/-- Whether a zero branch exists at all. -/
def branches : Instr k → ℕ
  | .inc _ _ => 0
  | .dec _ _ _ => 1
/-- The register the instruction acts on, and whose value its branch tests. -/
def testReg : Instr k → Fin k
  | .inc r _ => r
  | .dec r _ _ => r
/-- What the ordinary branch adds to register `r`. -/
def gainAt [DecidableEq (Fin k)] (r : Fin k) : Instr k → ℕ
  | .inc r' _ => if r' = r then 1 else 0
  | .dec _ _ _ => 0
/-- What the ordinary branch removes from register `r`; also which decrements test `r`. -/
def lossAt [DecidableEq (Fin k)] (r : Fin k) : Instr k → ℕ
  | .inc _ _ => 0
  | .dec r' _ _ => if r' = r then 1 else 0
theorem gainAt_le_one (r : Fin k) (I : Instr k) : gainAt r I ≤ 1 := by
  unfold gainAt; split <;> [split; skip] <;> omega
theorem lossAt_le_one (r : Fin k) (I : Instr k) : lossAt r I ≤ 1 := by
  unfold lossAt; split <;> [skip; split] <;> omega
end Instr
/-- Two configurations agreeing on the program counter and every register are equal. -/
theorem config_ext {c₁ c₂ : Config k} (hpc : c₁.pc = c₂.pc) (hr : ∀ r, c₁.regs r = c₂.regs r) :
    c₁ = c₂ := by
  obtain ⟨p₁, r₁⟩ := c₁
  obtain ⟨p₂, r₂⟩ := c₂
  simp only [Config.mk.injEq]
  exact ⟨hpc, funext hr⟩
/-- **The sub-sums stay one-hot.** A coefficient family bounded by `1`, summed against either
selector of a one-hot pair, is itself at most `1`. Every register equation below is an instance,
which is why no register equation can carry. -/
theorem subSum_le_one {L : ℕ} {A Z g : Fin L → ℕ} (hg : ∀ p, g p ≤ 1)
    (hone : (∑ p : Fin L, (A p + Z p)) = 1) :
    (∑ p : Fin L, g p * A p) ≤ 1 ∧ (∑ p : Fin L, g p * Z p) ≤ 1 := by
  constructor
  · calc (∑ p : Fin L, g p * A p) ≤ ∑ p : Fin L, (A p + Z p) :=
          Finset.sum_le_sum fun p _ => by
            calc g p * A p ≤ 1 * A p := Nat.mul_le_mul_right _ (hg p)
              _ = A p := one_mul _
              _ ≤ A p + Z p := Nat.le_add_right _ _
      _ = 1 := hone
  · calc (∑ p : Fin L, g p * Z p) ≤ ∑ p : Fin L, (A p + Z p) :=
          Finset.sum_le_sum fun p _ => by
            calc g p * Z p ≤ 1 * Z p := Nat.mul_le_mul_right _ (hg p)
              _ = Z p := one_mul _
              _ ≤ A p + Z p := Nat.le_add_left _ _
      _ = 1 := hone
/-- **The selector conditions at one step, for an arbitrary program on `k + 1` registers.**

Read in order: the selectors are one-hot; the program counter names the selected instruction and
jumps to its target; every register has its own subtraction-free update equation; only a
decrement may take a zero branch, and a zero branch on `r` forces `r` to vanish; every register
has a positive residual; and each selected target fits. -/
def BlockStepK (P : Program (k + 1)) (w pcHere pcNext : ℕ)
    (regsHere regsNext res : Fin (k + 1) → ℕ) (A Z : Fin P.length → ℕ) : Prop :=
  (∑ p : Fin P.length, (A p + Z p)) = 1 ∧
  pcHere = ∑ p : Fin P.length, (p : ℕ) * (A p + Z p) ∧
  pcNext = ∑ p : Fin P.length, ((P.get p).jumpPos * A p + (P.get p).jumpZero * Z p) ∧
  (∀ r, regsNext r + ∑ p : Fin P.length, (P.get p).lossAt r * A p
    = regsHere r + ∑ p : Fin P.length, (P.get p).gainAt r * A p) ∧
  (∀ p, Z p ≤ (P.get p).branches) ∧
  (∀ r, (∑ p : Fin P.length, (P.get p).lossAt r * Z p) = 1 → regsHere r = 0) ∧
  (∀ r, regsHere r = res r + ∑ p : Fin P.length, (P.get p).lossAt r * A p) ∧
  (∀ r, res r < 2 ^ w) ∧
  (∀ p, A p = 1 → (P.get p).jumpPos < 2 ^ w) ∧
  (∀ p, Z p = 1 → (P.get p).jumpZero < 2 ^ w) ∧
  pcNext < 2 ^ w ∧ (∀ r, regsNext r < 2 ^ w)
/-- The ordinary selector of a configuration: the instruction at the program counter is selected
unless it is a decrement whose tested register has run out. -/
def ordFlagK (P : Program (k + 1)) (c : Config (k + 1)) (p : Fin P.length) : ℕ :=
  if (P.get p).branches = 1 ∧ c.regs ((P.get p).testReg) = 0 then 0 else 1
theorem ordFlagK_le_one (P : Program (k + 1)) (c : Config (k + 1)) (p : Fin P.length) :
    ordFlagK P c p ≤ 1 := by
  unfold ordFlagK; split <;> omega
/-- **The blockwise equivalence, for an arbitrary program on `k + 1` registers.** -/
theorem blockStepK_iff (P : Program (k + 1)) (w n : ℕ) (cs : ℕ → Config (k + 1))
    (hfit : ∀ i, FitsConfig w (cs i)) :
    (∀ i < n, EncodedStep P w (configCode w (cs i)) (configCode w (cs (i + 1)))) ↔
      ∃ A Z : ℕ → Fin P.length → ℕ, ∃ res : ℕ → Fin (k + 1) → ℕ, ∀ i < n,
        BlockStepK P w (cs i).pc (cs (i + 1)).pc (cs i).regs (cs (i + 1)).regs (res i)
          (A i) (Z i) := by
  constructor
  · intro h
    refine ⟨fun i p => if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0,
      fun i p => if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0,
      fun i r => (cs i).regs r - ∑ p : Fin P.length, (P.get p).lossAt r *
        (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0), ?_⟩
    intro i hi
    dsimp only
    have hstep := h i hi
    have hpc : (cs i).pc < P.length := by
      have := configField_zero_lt_of_encodedStep hstep
      rwa [field_configCode_zero (hfit i)] at this
    obtain ⟨hfits, hz⟩ := (encodedStep_iff (hfit i) hpc).mp hstep
    have hnext : cs (i + 1) = step P (cs i) :=
      configCode_injective (hfit (i + 1)) hfits hz
    set q : Fin P.length := ⟨(cs i).pc, hpc⟩ with hq
    have hget : step P (cs i) = (P.get q).exec (cs i).regs :=
      step_of_getElem? (by simp [hq])
    have hsumA : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = f q * ordFlagK P (cs i) q := by
      intro f
      have e : (fun p : Fin P.length =>
          f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length =>
            if (p : ℕ) = (cs i).pc then f p * ordFlagK P (cs i) p else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp, Nat.mul_zero]
      rw [show (∑ p : Fin P.length,
          f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = ∑ p : Fin P.length,
            (if (p : ℕ) = (cs i).pc then f p * ordFlagK P (cs i) p else 0) from by rw [e],
        sum_indicator hpc]
    have hsumZ : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = f q * (1 - ordFlagK P (cs i) q) := by
      intro f
      have e : (fun p : Fin P.length =>
          f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length =>
            if (p : ℕ) = (cs i).pc then f p * (1 - ordFlagK P (cs i) p) else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp, Nat.mul_zero]
      rw [show (∑ p : Fin P.length,
          f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = ∑ p : Fin P.length,
            (if (p : ℕ) = (cs i).pc then f p * (1 - ordFlagK P (cs i) p) else 0) from by rw [e],
        sum_indicator hpc]
    have hsum1 : (∑ p : Fin P.length,
        ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
          + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))) = 1 := by
      have e : (fun p : Fin P.length =>
          (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length => if (p : ℕ) = (cs i).pc then 1 else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hle := ordFlagK_le_one P (cs i) p
          rw [if_pos hp, if_pos hp, if_pos hp]
          omega
        · rw [if_neg hp, if_neg hp, if_neg hp]
      rw [show (∑ p : Fin P.length,
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = ∑ p : Fin P.length, (if (p : ℕ) = (cs i).pc then 1 else 0) from by rw [e]]
      simpa using sum_indicator hpc (fun _ => 1)
    have hsumPc : (∑ p : Fin P.length, (p : ℕ) *
        ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
          + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))) = (cs i).pc := by
      have e : (fun p : Fin P.length => (p : ℕ) *
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = fun p : Fin P.length => if (p : ℕ) = (cs i).pc then (p : ℕ) else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hle := ordFlagK_le_one P (cs i) p
          rw [if_pos hp, if_pos hp, if_pos hp,
            show ordFlagK P (cs i) p + (1 - ordFlagK P (cs i) p) = 1 from by omega, Nat.mul_one]
        · rw [if_neg hp, if_neg hp, if_neg hp]
          simp
      rw [show (∑ p : Fin P.length, (p : ℕ) *
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = ∑ p : Fin P.length, (if (p : ℕ) = (cs i).pc then (p : ℕ) else 0) from by rw [e],
        sum_indicator hpc (fun p => (p : ℕ))]
    have hbr : ∀ r, (cs i).regs r < 2 ^ w := (hfit i).2
    have hb0 : (cs (i + 1)).pc < 2 ^ w := (hfit (i + 1)).1
    have hb1 : ∀ r, (cs (i + 1)).regs r < 2 ^ w := (hfit (i + 1)).2
    rcases hinstr : (P.get q) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
    ·
      have hord : ordFlagK P (cs i) q = 1 := by
        unfold ordFlagK
        rw [hinstr]
        simp [Instr.branches]
      have hexec : cs (i + 1) = ⟨j, Function.update (cs i).regs r ((cs i).regs r + 1)⟩ := by
        rw [hnext, hget, hinstr]
        rfl
      have hpcn : (cs (i + 1)).pc = j := by rw [hexec]
      have hrn : ∀ s, (cs (i + 1)).regs s
          = (cs i).regs s + (if r = s then 1 else 0) := by
        intro s
        rw [hexec]
        by_cases hs : s = r
        · subst hs; simp
        · simp [Function.update_of_ne hs, Ne.symm hs]
      refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
        (try dsimp only)
      · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
          hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
        simp [Instr.jumpPos, hpcn]
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
          hinstr, hrn s]
        simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one]
        split <;> omega
      · intro p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hpq : p = q := Fin.ext hp
          rw [if_pos hp, hpq, hord]
          simp
        · simp [hp]
      · intro s hzs
        exfalso
        rw [hsumZ (fun p => (P.get p).lossAt s), hord] at hzs
        simp at hzs
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
        simp [Instr.lossAt]
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
        simp only [Instr.lossAt, Nat.mul_one, Nat.sub_zero]
        exact hbr s
      · intro p hA
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hpq : p = q := Fin.ext hp
          rw [hpq, hinstr]
          simpa [Instr.jumpPos, hpcn] using hb0
        · rw [if_neg hp] at hA; omega
      · intro p hZ
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hZ; omega
        · rw [if_neg hp] at hZ; omega
      · exact hb1
    ·
      rcases eq_or_ne ((cs i).regs r) 0 with hz0 | hz0
      ·
        have hord : ordFlagK P (cs i) q = 0 := by
          unfold ordFlagK
          rw [hinstr]
          simp [Instr.branches, Instr.testReg, hz0]
        have hexec : cs (i + 1) = ⟨jzero, (cs i).regs⟩ := by
          rw [hnext, hget, hinstr]
          simp only [Instr.exec]
          rw [if_pos hz0]
        have hpcn : (cs (i + 1)).pc = jzero := by rw [hexec]
        have hrn : ∀ s, (cs (i + 1)).regs s = (cs i).regs s := by intro s; rw [hexec]
        refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
          (try dsimp only)
        · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
          simp [Instr.jumpZero, hpcn]
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
            hrn s]
          simp
        · intro p
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [if_pos hp, hpq, hord, hinstr]
            simp [Instr.branches]
          · simp [hp]
        · intro s hzs
          rw [hsumZ (fun p => (P.get p).lossAt s), hord, hinstr] at hzs
          simp only [Instr.lossAt, Nat.sub_zero, Nat.mul_one] at hzs
          by_cases hs : r = s
          · subst hs; exact hz0
          · rw [if_neg hs] at hzs; omega
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord]
          simp
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord]
          simpa using hbr s
        · intro p hA
          by_cases hp : (p : ℕ) = (cs i).pc
          · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hA; omega
          · rw [if_neg hp] at hA; omega
        · intro p hZ
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [hpq, hinstr]
            simpa [Instr.jumpZero, hpcn] using hb0
          · rw [if_neg hp] at hZ; omega
        · exact hb1
      ·
        have hord : ordFlagK P (cs i) q = 1 := by
          unfold ordFlagK
          rw [hinstr]
          simp [Instr.branches, Instr.testReg, hz0]
        have hexec : cs (i + 1)
            = ⟨jpos, Function.update (cs i).regs r ((cs i).regs r - 1)⟩ := by
          rw [hnext, hget, hinstr]
          simp only [Instr.exec]
          rw [if_neg hz0]
        have hpcn : (cs (i + 1)).pc = jpos := by rw [hexec]
        have hpos : 0 < (cs i).regs r := Nat.pos_of_ne_zero hz0
        have hrn : ∀ s, (cs (i + 1)).regs s + (if r = s then 1 else 0) = (cs i).regs s := by
          intro s
          rw [hexec]
          by_cases hs : s = r
          · subst hs; simp; omega
          · simp [Function.update_of_ne hs, Ne.symm hs]
        refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
          (try dsimp only)
        · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
          simp [Instr.jumpPos, hpcn]
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
            hinstr]
          simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero]
          exact hrn s
        · intro p
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [if_pos hp, hpq, hord, hinstr]
            simp [Instr.branches]
          · simp [hp]
        · intro s hzs
          exfalso
          rw [hsumZ (fun p => (P.get p).lossAt s), hord] at hzs
          simp at hzs
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
          simp only [Instr.lossAt, Nat.mul_one]
          have := hrn s
          by_cases hs : r = s
          · subst hs; rw [if_pos rfl] at this ⊢; omega
          · rw [if_neg hs] at this ⊢; omega
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
          simp only [Instr.lossAt, Nat.mul_one]
          have := hbr s
          omega
        · intro p hA
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [hpq, hinstr]
            simpa [Instr.jumpPos, hpcn] using hb0
          · rw [if_neg hp] at hA; omega
        · intro p hZ
          by_cases hp : (p : ℕ) = (cs i).pc
          · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hZ; omega
          · rw [if_neg hp] at hZ; omega
        · exact hb1
  · rintro ⟨A, Z, res, h⟩ i hi
    obtain ⟨hone, hpcH, hpcN, hupd, hzb, hzero, hres, hresb, htA, htZ, hpb, hrb⟩ := h i hi
    obtain ⟨q, hq1, hq0⟩ := exists_unique_of_sum_eq_one hone
    have hcollapse : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (A i p + Z i p)) = f q * (A i q + Z i q) :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show A i p + Z i p = 0 from by omega, Nat.mul_zero]
    have hpcq : (cs i).pc = (q : ℕ) := by
      rw [hpcH, show (∑ p : Fin P.length, (p : ℕ) * (A i p + Z i p))
        = (q : ℕ) * (A i q + Z i q) from hcollapse _, hq1, mul_one]
    have hpcLt : (cs i).pc < P.length := by rw [hpcq]; exact q.isLt
    have hAZ : (A i q = 1 ∧ Z i q = 0) ∨ (A i q = 0 ∧ Z i q = 1) := by omega
    have hsumA : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * A i p) = f q * A i q :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show A i p = 0 from by omega, Nat.mul_zero]
    have hsumZ : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * Z i p) = f q * Z i q :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show Z i p = 0 from by omega, Nat.mul_zero]
    have hget : step P (cs i) = (P.get ⟨(cs i).pc, hpcLt⟩).exec (cs i).regs :=
      step_of_getElem? (by simp)
    have hqe : (⟨(cs i).pc, hpcLt⟩ : Fin P.length) = q := Fin.ext hpcq
    rw [hqe] at hget
    have hnext : cs (i + 1) = step P (cs i) := by
      rw [hget]
      rcases hinstr : (P.get q) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
      ·
        have hZq : Z i q = 0 := by
          have := hzb q
          rw [hinstr] at this
          simpa [Instr.branches] using this
        have hAq : A i q = 1 := by omega
        have hpcn : (cs (i + 1)).pc = j := by
          rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
          simp [Instr.jumpPos]
        have hrn : ∀ s, (cs (i + 1)).regs s
            = (cs i).regs s + (if r = s then 1 else 0) := by
          intro s
          have hu := hupd s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hAq,
            hinstr] at hu
          simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero] at hu
          exact hu
        simp only [Instr.exec]
        refine config_ext (by simpa using hpcn) fun s => ?_
        change (cs (i + 1)).regs s = Function.update (cs i).regs r ((cs i).regs r + 1) s
        rcases eq_or_ne s r with rfl | hs
        · rw [Function.update_self]
          have h1 := hrn s
          rw [if_pos rfl] at h1
          omega
        · rw [Function.update_of_ne hs]
          have h1 := hrn s
          rw [if_neg (Ne.symm hs)] at h1
          omega
      · rcases hAZ with ⟨hAq, hZq⟩ | ⟨hAq, hZq⟩
        ·
          have hloss : (∑ p : Fin P.length, (P.get p).lossAt r * A i p) = 1 := by
            rw [hsumA (fun p => (P.get p).lossAt r), hAq, hinstr]
            simp [Instr.lossAt]
          have hpos : 0 < (cs i).regs r := by have := hres r; omega
          have hpcn : (cs (i + 1)).pc = jpos := by
            rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
              hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
            simp [Instr.jumpPos]
          have hrn : ∀ s, (cs (i + 1)).regs s + (if r = s then 1 else 0) = (cs i).regs s := by
            intro s
            have hu := hupd s
            rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hAq,
              hinstr] at hu
            simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero] at hu
            exact hu
          simp only [Instr.exec]
          rw [if_neg (by omega : ¬ (cs i).regs r = 0)]
          refine config_ext (by simpa using hpcn) fun s => ?_
          change (cs (i + 1)).regs s = Function.update (cs i).regs r ((cs i).regs r - 1) s
          rcases eq_or_ne s r with rfl | hs
          · rw [Function.update_self]
            have h1 := hrn s
            rw [if_pos rfl] at h1
            omega
          · rw [Function.update_of_ne hs]
            have h1 := hrn s
            rw [if_neg (Ne.symm hs)] at h1
            omega
        ·
          have hzsum : (∑ p : Fin P.length, (P.get p).lossAt r * Z i p) = 1 := by
            rw [hsumZ (fun p => (P.get p).lossAt r), hZq, hinstr]
            simp [Instr.lossAt]
          have hr0 : (cs i).regs r = 0 := hzero r hzsum
          have hpcn : (cs (i + 1)).pc = jzero := by
            rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
              hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
            simp [Instr.jumpZero]
          have hrn : ∀ s, (cs (i + 1)).regs s = (cs i).regs s := by
            intro s
            have hu := hupd s
            rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s),
              hAq] at hu
            simp only [Nat.mul_zero, Nat.add_zero] at hu
            exact hu
          simp only [Instr.exec]
          rw [if_pos hr0]
          exact config_ext (by simpa using hpcn) fun s => by simpa using hrn s
    have hfits : FitsConfig w (step P (cs i)) := by rw [← hnext]; exact hfit (i + 1)
    have := encodedStep_configCode (hfit i) hfits hpcLt
    rwa [← hnext] at this
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.SelectorRegsGlobal
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ} {P : Program (k + 1)} {w n R : ℕ}
/-- The `w`-bit data mask over `t` blocks of width `W`. -/
def laneMaskAt (W w t : ℕ) : ℕ := (2 ^ w - 1) * geom (2 ^ W) t
/-- The one-bit-per-block mask over `t` blocks of width `W`. -/
def bitMaskAt (W t : ℕ) : ℕ := geom (2 ^ W) t
theorem lane_normAt {W w t X : ℕ} (hv : w ≤ W) (h : Nat.IsBinarySubmask X (laneMaskAt W w t)) :
    X = fieldsCode W (fun i : Fin t => configField W X i) ∧
      ∀ i : Fin t, configField W X i < 2 ^ w :=
  packed_eq_fieldsCode hv h
theorem selector_normAt {W t S : ℕ} (hW : 1 ≤ W)
    (h : Nat.IsBinarySubmask S (bitMaskAt W t)) :
    S = fieldsCode W (fun i : Fin t => configField W S i) ∧
      ∀ i : Fin t, configField W S i < 2 := by
  have hb : Nat.IsBinarySubmask S ((2 ^ 1 - 1) * geom (2 ^ W) t) := by
    simpa [bitMaskAt] using h
  have := packed_eq_fieldsCode (v := 1) (W := W) hW hb
  simpa using this
theorem laneOfAt {W w t : ℕ} (hv : w ≤ W) (f : Fin t → ℕ) (hf : ∀ i, f i < 2 ^ w) :
    Nat.IsBinarySubmask (fieldsCode W f) (laneMaskAt W w t) := by
  have hlt : (2 : ℕ) ^ w ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hv
  rw [laneMaskAt]
  refine (isBinarySubmask_constMask_iff hv).mpr
    ⟨fieldsCode_lt (fun i => lt_of_lt_of_le (hf i) hlt), fun i hi => ?_⟩
  rw [field_fieldsCode (fun j => lt_of_lt_of_le (hf j) hlt) ⟨i, hi⟩]
  exact hf ⟨i, hi⟩
theorem bitOfAt {W t : ℕ} (hW : 1 ≤ W) (f : Fin t → ℕ) (hf : ∀ i, f i < 2) :
    Nat.IsBinarySubmask (fieldsCode W f) (bitMaskAt W t) := by
  have hlt : (2 : ℕ) ≤ 2 ^ W := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  rw [bitMaskAt, show geom (2 ^ W) t = (2 ^ 1 - 1) * geom (2 ^ W) t from by norm_num]
  refine (isBinarySubmask_constMask_iff (v := 1) hW).mpr
    ⟨fieldsCode_lt (fun i => lt_of_lt_of_le (hf i) hlt), fun i hi => ?_⟩
  rw [field_fieldsCode (fun j => lt_of_lt_of_le (hf j) hlt) ⟨i, hi⟩]
  simpa using hf ⟨i, hi⟩
/-- The instruction index a branch belongs to. -/
def branchIdx (P : Program (k + 1)) : Fin P.length ⊕ Fin P.length → ℕ
  | .inl p => (p : ℕ)
  | .inr p => (p : ℕ)
/-- The target a branch jumps to. -/
def branchTgt (P : Program (k + 1)) : Fin P.length ⊕ Fin P.length → ℕ
  | .inl p => (P.get p).jumpPos
  | .inr p => (P.get p).jumpZero
theorem branchIdx_lt (hlen : P.length < 2 ^ w) (c : Fin P.length ⊕ Fin P.length) :
    branchIdx P c < 2 ^ w := by
  cases c with
  | inl p => exact lt_of_lt_of_le p.isLt (by omega)
  | inr p => exact lt_of_lt_of_le p.isLt (by omega)
theorem two_pow_lt_block (w k : ℕ) : 2 ^ w < 2 ^ (w * (k + 2) + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
theorem two_mul_length_lt_block (hlen : P.length < 2 ^ w) :
    2 * P.length < 2 ^ (w * (k + 2) + 1) := by
  have h1 : (2 : ℕ) ^ (w + 1) ≤ 2 ^ (w * (k + 2) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h2 : (2 : ℕ) ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  omega
/-- The zero branch's carry bound at the wider block. -/
theorem zero_carry_block {x s z : ℕ} (hx : x < 2 ^ w) (hs : s ≤ 1) (hz : z < 2 ^ w) :
    x + s * (2 ^ w - 1) + z < 2 ^ (w * (k + 2) + 1) := by
  have hpos : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
  have hpos2 : 0 < (2 : ℕ) ^ (w * (k + 2) + 1) := Nat.two_pow_pos _
  have hdouble : (2 : ℕ) ^ (w * (k + 2) + 1) = 2 * 2 ^ (w * (k + 2)) := by rw [pow_succ]; ring
  have hsq : (2 : ℕ) ^ w * 2 ^ w ≤ 2 ^ (w * (k + 2)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hsb : s * (2 ^ w - 1) ≤ 2 ^ w - 1 := by
    calc s * (2 ^ w - 1) ≤ 1 * (2 ^ w - 1) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ w - 1 := one_mul _
  rcases Nat.lt_or_ge (2 ^ w) 2 with hsmall | hbig
  · have h1 : (2 : ℕ) ^ w = 1 := by omega
    have hzero : x + s * (2 ^ w - 1) + z = 0 := by rw [h1]; omega
    omega
  · have h4 : 2 * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hbig
    omega
/-- **The global selector conditions for an arbitrary program on `k + 1` registers.**

`X j` is lane `j` of the packed run: `X 0` the program counter, `X r.succ` register `r`.
`S (.inl p)` and `S (.inr p)` are instruction `p`'s two branch lanes, and `Res r`, `Zres r` are
register `r`'s two residual lanes. -/
def GlobalConditionsK (P : Program (k + 1)) (w n R : ℕ) (X : Fin (k + 2) → ℕ)
    (S : Fin P.length ⊕ Fin P.length → ℕ) (Res Zres : Fin (k + 1) → ℕ) : Prop :=
  P.length < 2 ^ w ∧
  (∀ j, Nat.IsBinarySubmask (X j) (laneMaskAt (w * (k + 2) + 1) w (n + 1))) ∧
  R = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j ∧
  (∀ c, Nat.IsBinarySubmask (S c) (bitMaskAt (w * (k + 2) + 1) n)) ∧
  (∑ c, S c) = bitMaskAt (w * (k + 2) + 1) n ∧
  X 0 % (2 ^ (w * (k + 2) + 1)) ^ n = ∑ c, branchIdx P c * S c ∧
  X 0 / 2 ^ (w * (k + 2) + 1) = ∑ c, branchTgt P c * S c ∧
  (∀ r, X r.succ / 2 ^ (w * (k + 2) + 1)
      + ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p)
    = X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
      + ∑ p : Fin P.length, (P.get p).gainAt r * S (.inl p)) ∧
  (∀ p, (P.get p).branches = 0 → S (.inr p) = 0) ∧
  (∀ r, X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
      + (∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p)) * (2 ^ w - 1) + Zres r
    = laneMaskAt (w * (k + 2) + 1) w n) ∧
  (∀ r, Nat.IsBinarySubmask (Zres r) (laneMaskAt (w * (k + 2) + 1) w n)) ∧
  (∀ r, X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
    = Res r + ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p)) ∧
  (∀ r, Nat.IsBinarySubmask (Res r) (laneMaskAt (w * (k + 2) + 1) w n)) ∧
  (∀ c, S c = 0 ∨ branchTgt P c < 2 ^ w)
/-- **Soundness of the global system.** -/
theorem globalConditionsK_sound {X : Fin (k + 2) → ℕ}
    {S : Fin P.length ⊕ Fin P.length → ℕ} {Res Zres : Fin (k + 1) → ℕ}
    (h : GlobalConditionsK P w n R X S Res Zres) :
    P.length < 2 ^ w ∧
      Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)) ∧
      ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
        (configField (w * (k + 2) + 1) R (i + 1)) := by
  obtain ⟨hlen, hmX, hR, hmS, hsum, hpcEq, hjump, hupd, hzb, hzeq, hzm, hres, hresm, htgt⟩ := h
  have hwW : w ≤ w * (k + 2) + 1 := by nlinarith
  have h1W : 1 ≤ w * (k + 2) + 1 := by omega
  have hwlt : (2 : ℕ) ^ w < 2 ^ (w * (k + 2) + 1) := two_pow_lt_block w k
  have hpowmul : ((2 : ℕ) ^ w) ^ (k + 2) = 2 ^ (w * (k + 2)) := by rw [← pow_mul]
  have hstep : (2 : ℕ) ^ (w * (k + 2)) < 2 ^ (w * (k + 2) + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have eX : ∀ j, X j = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) (X j) i) :=
    fun j => (lane_normAt hwW (hmX j)).1
  have bX : ∀ j, ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) (X j) i < 2 ^ w :=
    fun j => (lane_normAt hwW (hmX j)).2
  have eS : ∀ c, S c = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i) :=
    fun c => (selector_normAt h1W (hmS c)).1
  have bS : ∀ c, ∀ i : Fin n, configField (w * (k + 2) + 1) (S c) i < 2 :=
    fun c => (selector_normAt h1W (hmS c)).2
  have eRes : ∀ r, Res r = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (Res r) i) :=
    fun r => (lane_normAt hwW (hresm r)).1
  have bRes : ∀ r, ∀ i : Fin n, configField (w * (k + 2) + 1) (Res r) i < 2 ^ w :=
    fun r => (lane_normAt hwW (hresm r)).2
  have bZres : ∀ r, ∀ i : Fin n, configField (w * (k + 2) + 1) (Zres r) i < 2 ^ w :=
    fun r => (lane_normAt hwW (hzm r)).2
  have eZres : ∀ r, Zres r = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (Zres r) i) :=
    fun r => (lane_normAt hwW (hzm r)).1
  have hbd : ∀ i : Fin (n + 1),
      fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i)
        < 2 ^ (w * (k + 2) + 1) := by
    intro i
    have h1 := fieldsCode_lt (w := w) (fun j : Fin (k + 2) => bX j i)
    omega
  have hRe : R = fieldsCode (w * (k + 2) + 1) (fun i : Fin (n + 1) =>
      fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i)) := by
    rw [hR, show (∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j)
        = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * fieldsCode (w * (k + 2) + 1)
          (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) (X j) i) from
      Finset.sum_congr rfl fun j _ => congrArg _ (eX j),
      fieldsCode_sum_smul]
    exact congrArg _ (funext fun i => (fieldsCode_eq_sum w _).symm)
  have hblk : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i
      = fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i) := by
    intro i
    rw [hRe, field_fieldsCode hbd i]
  have hRblk : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i < 2 ^ (w * (k + 2)) := by
    intro i
    rw [hblk i]
    have h1 := fieldsCode_lt (w := w) (fun j : Fin (k + 2) => bX j i)
    omega
  have hRlt : R < (2 ^ (w * (k + 2) + 1)) ^ (n + 1) := by
    rw [hRe]
    exact fieldsCode_lt hbd
  refine ⟨hlen, isBinarySubmask_guardMask_iff.mpr ⟨hRlt, fun i hi => hRblk ⟨i, hi⟩⟩, ?_⟩
  set cs : ℕ → Config (k + 1) :=
    fun i => decodeConfig w (configField (w * (k + 2) + 1) R i) with hcs
  have hcode : ∀ i : Fin (n + 1), configCode w (cs i) = configField (w * (k + 2) + 1) R i :=
    fun i => configCode_decodeConfig (by simpa using hRblk i)
  have hfitcs : ∀ i, FitsConfig w (cs i) := fun _ => fits_decodeConfig
  have hlane : ∀ (i : Fin (n + 1)) (j : Fin (k + 2)),
      configField w (configField (w * (k + 2) + 1) R i) (j : ℕ)
        = configField (w * (k + 2) + 1) (X j) i := by
    intro i j
    rw [hblk i, field_fieldsCode (fun j => bX j i) j]
  have hpcv : ∀ i : Fin (n + 1), (cs i).pc = configField (w * (k + 2) + 1) (X 0) i := by
    intro i
    change configField w (configField (w * (k + 2) + 1) R i) 0 = _
    exact hlane i 0
  have hregv : ∀ (i : Fin (n + 1)) (r : Fin (k + 1)),
      (cs i).regs r = configField (w * (k + 2) + 1) (X r.succ) i := by
    intro i r
    change configField w (configField (w * (k + 2) + 1) R i) ((r : ℕ) + 1) = _
    exact hlane i r.succ
  have hone : ∀ i : Fin n,
      (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i) = 1 := by
    have hbit : bitMaskAt (w * (k + 2) + 1) n
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
      rw [fieldsCode_const]; simp [bitMaskAt]
    have hkey : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => ∑ c : Fin P.length ⊕ Fin P.length,
          configField (w * (k + 2) + 1) (S c) i)
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
      rw [← fieldsCode_sum (w * (k + 2) + 1) Finset.univ
        (fun c => fun i : Fin n => configField (w * (k + 2) + 1) (S c) i),
        show (∑ c : Fin P.length ⊕ Fin P.length, fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
            = ∑ c : Fin P.length ⊕ Fin P.length, S c from
          Finset.sum_congr rfl fun c _ => (eS c).symm, hsum, hbit]
    have hcard : Fintype.card (Fin P.length ⊕ Fin P.length) = 2 * P.length := by
      rw [Fintype.card_sum, Fintype.card_fin]; ring
    have h2L : 2 * P.length < 2 ^ (w * (k + 2) + 1) := two_mul_length_lt_block hlen
    have hbdd : ∀ i : Fin n,
        (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i)
          < 2 ^ (w * (k + 2) + 1) := by
      intro i
      have hle : (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i)
          ≤ ∑ _c : Fin P.length ⊕ Fin P.length, 1 :=
        Finset.sum_le_sum fun c _ => by have := bS c i; omega
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] at hle
      omega
    have hone_lt : (1 : ℕ) < 2 ^ (w * (k + 2) + 1) := by
      calc (1 : ℕ) < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (w * (k + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact fun i => congrFun (fieldsCode_injective hbdd (fun _ => hone_lt) hkey) i
  have honeL : ∀ i : Fin n, (∑ p : Fin P.length,
      (configField (w * (k + 2) + 1) (S (.inl p)) i
        + configField (w * (k + 2) + 1) (S (.inr p)) i)) = 1 := by
    intro i
    calc (∑ p : Fin P.length, (configField (w * (k + 2) + 1) (S (.inl p)) i
          + configField (w * (k + 2) + 1) (S (.inr p)) i))
        = (∑ p : Fin P.length, configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length, configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i :=
          (Fintype.sum_sum_type (fun c => configField (w * (k + 2) + 1) (S c) i)).symm
      _ = 1 := hone i
  have hmod : ∀ j : Fin (k + 2), X j % (2 ^ (w * (k + 2) + 1)) ^ n
      = fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X j) i) := by
    intro j
    conv_lhs => rw [eX j]
    exact fieldsCode_mod_pow (fun i => lt_trans (bX j i) hwlt)
  have hdiv : ∀ j : Fin (k + 2), X j / 2 ^ (w * (k + 2) + 1)
      = fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X j) ((i : ℕ) + 1)) := by
    intro j
    conv_lhs => rw [eX j]
    exact fieldsCode_div _ _ (lt_trans (bX j 0) hwlt)
  have hsubA : ∀ (g : Fin P.length → ℕ), (∀ p, g p ≤ 1) → ∀ i : Fin n,
      (∑ p : Fin P.length, g p * configField (w * (k + 2) + 1) (S (.inl p)) i) ≤ 1 :=
    fun g hg i => (subSum_le_one hg (honeL i)).1
  have hsubZ : ∀ (g : Fin P.length → ℕ), (∀ p, g p ≤ 1) → ∀ i : Fin n,
      (∑ p : Fin P.length, g p * configField (w * (k + 2) + 1) (S (.inr p)) i) ≤ 1 :=
    fun g hg i => (subSum_le_one hg (honeL i)).2
  have hlossle : ∀ r : Fin (k + 1), ∀ p : Fin P.length, (P.get p).lossAt r ≤ 1 :=
    fun r p => Instr.lossAt_le_one r _
  have hgainle : ∀ r : Fin (k + 1), ∀ p : Fin P.length, (P.get p).gainAt r ≤ 1 :=
    fun r p => Instr.gainAt_le_one r _
  have hA : ∀ i : Fin n, configField (w * (k + 2) + 1) (X 0) i
      = ∑ p : Fin P.length, (p : ℕ) * (configField (w * (k + 2) + 1) (S (.inl p)) i
        + configField (w * (k + 2) + 1) (S (.inr p)) i) := by
    have heq : (∑ c : Fin P.length ⊕ Fin P.length, branchIdx P c * fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X 0) i) := by
      rw [← hmod 0, hpcEq]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (eS c).symm
    have hkey := (fieldsCode_selected_smul_eq_iff (m := branchIdx P) hone
      (fun c _ => Or.inr (lt_trans (branchIdx_lt hlen c) hwlt))
      (fun i => lt_trans (bX 0 i.castSucc) hwlt)).mp heq
    intro i
    calc configField (w * (k + 2) + 1) (X 0) i
        = ∑ c : Fin P.length ⊕ Fin P.length,
            branchIdx P c * configField (w * (k + 2) + 1) (S c) i := (hkey i).symm
      _ = (∑ p : Fin P.length,
            branchIdx P (.inl p) * configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length,
              branchIdx P (.inr p) * configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Fintype.sum_sum_type (fun c => branchIdx P c * configField (w * (k + 2) + 1) (S c) i)
      _ = ∑ p : Fin P.length, ((p : ℕ) * configField (w * (k + 2) + 1) (S (.inl p)) i
            + (p : ℕ) * configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_add_distrib.symm
      _ = ∑ p : Fin P.length, (p : ℕ) * (configField (w * (k + 2) + 1) (S (.inl p)) i
            + configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_congr rfl fun p _ => (Nat.mul_add _ _ _).symm
  have hB : ∀ i : Fin n, configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)
      = ∑ p : Fin P.length, ((P.get p).jumpPos * configField (w * (k + 2) + 1) (S (.inl p)) i
        + (P.get p).jumpZero * configField (w * (k + 2) + 1) (S (.inr p)) i) := by
    have heq : (∑ c : Fin P.length ⊕ Fin P.length, branchTgt P c * fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)) := by
      rw [← hdiv 0, hjump]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (eS c).symm
    have hkey := (fieldsCode_selected_smul_eq_iff (m := branchTgt P) hone
      (fun c _ => by
        rcases htgt c with hzero | hfit
        · exact Or.inl fun i => by rw [hzero]; simp [configField]
        · exact Or.inr (lt_trans hfit hwlt))
      (fun i => by
        have h1 : configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1) < 2 ^ w :=
          bX 0 ⟨(i : ℕ) + 1, by omega⟩
        exact lt_trans h1 hwlt)).mp heq
    intro i
    calc configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)
        = ∑ c : Fin P.length ⊕ Fin P.length,
            branchTgt P c * configField (w * (k + 2) + 1) (S c) i := (hkey i).symm
      _ = (∑ p : Fin P.length,
            branchTgt P (.inl p) * configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length,
              branchTgt P (.inr p) * configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Fintype.sum_sum_type (fun c => branchTgt P c * configField (w * (k + 2) + 1) (S c) i)
      _ = ∑ p : Fin P.length,
            ((P.get p).jumpPos * configField (w * (k + 2) + 1) (S (.inl p)) i
              + (P.get p).jumpZero * configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_add_distrib.symm
  have hC : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1)
        + ∑ p : Fin P.length,
          (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i
      = configField (w * (k + 2) + 1) (X r.succ) i
        + ∑ p : Fin P.length,
          (P.get p).gainAt r * configField (w * (k + 2) + 1) (S (.inl p)) i := by
    intro r
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1)
          + ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i)
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i
            + ∑ p : Fin P.length,
              (P.get p).gainAt r * configField (w * (k + 2) + 1) (S (.inl p)) i) := by
      rw [← fieldsCode_add, ← fieldsCode_add, ← fieldsCode_sum_smul, ← fieldsCode_sum_smul,
        ← hdiv r.succ, ← hmod r.succ,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm,
        show (∑ p : Fin P.length, (P.get p).gainAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).gainAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      exact hupd r
    refine fun i => congrFun (fieldsCode_injective (fun i => ?_) (fun i => ?_) heq) i
    · have h1 : configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1) < 2 ^ w :=
        bX r.succ ⟨(i : ℕ) + 1, by omega⟩
      have h2 := hsubA (fun p => (P.get p).lossAt r) (hlossle r) i
      omega
    · have h1 : configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w :=
        bX r.succ i.castSucc
      have h2 := hsubA (fun p => (P.get p).gainAt r) (hgainle r) i
      omega
  have hD : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) i
      + (∑ p : Fin P.length,
          (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1)
      + configField (w * (k + 2) + 1) (Zres r) i = 2 ^ w - 1 := by
    intro r
    have hlaneEq : laneMaskAt (w * (k + 2) + 1) w n
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) :=
      (fieldsCode_const _ _).symm
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i
          + (∑ p : Fin P.length,
              (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1)
          + configField (w * (k + 2) + 1) (Zres r) i)
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) := by
      rw [← fieldsCode_add, ← fieldsCode_add, ← hlaneEq, ← hzeq r, ← hmod r.succ, ← eZres r,
        show (fun i : Fin n => (∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1))
          = (fun i : Fin n => (2 ^ w - 1) * ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) from
            funext fun i => Nat.mul_comm _ _,
        ← fieldsCode_smul, ← fieldsCode_sum_smul,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inr p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      rw [Nat.mul_comm (2 ^ w - 1)
        (∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p))]
    refine fun i => congrFun (fieldsCode_injective (fun i => ?_)
      (fun _ => lt_trans (by omega : 2 ^ w - 1 < 2 ^ w) hwlt) heq) i
    have h1 : configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w := bX r.succ i.castSucc
    exact zero_carry_block h1 (hsubZ (fun p => (P.get p).lossAt r) (hlossle r) i) (bZres r i)
  have hE : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) i
        = configField (w * (k + 2) + 1) (Res r) i
          + ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i := by
    intro r
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i)
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (Res r) i
            + ∑ p : Fin P.length,
              (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i) := by
      rw [← fieldsCode_add, ← fieldsCode_sum_smul, ← hmod r.succ, ← eRes r,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      exact hres r
    refine fun i => congrFun (fieldsCode_injective
      (fun i => lt_trans (show configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w from
        bX r.succ i.castSucc) hwlt) (fun i => ?_) heq) i
    have h1 : configField (w * (k + 2) + 1) (Res r) (i : ℕ) < 2 ^ w := bRes r i
    have h2 := hsubA (fun p => (P.get p).lossAt r) (hlossle r) i
    omega
  intro i hi
  rw [show configField (w * (k + 2) + 1) R i = configCode w (cs i) from (hcode ⟨i, by omega⟩).symm,
    show configField (w * (k + 2) + 1) R (i + 1) = configCode w (cs (i + 1)) from
      (hcode ⟨i + 1, by omega⟩).symm]
  refine (blockStepK_iff P w n cs hfitcs).mpr
    ⟨fun i p => configField (w * (k + 2) + 1) (S (.inl p)) i,
      fun i p => configField (w * (k + 2) + 1) (S (.inr p)) i,
      fun i r => configField (w * (k + 2) + 1) (Res r) i, ?_⟩ i hi
  intro j hj
  dsimp only
  refine ⟨honeL ⟨j, hj⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (cs j).pc = configField (w * (k + 2) + 1) (X 0) j from hpcv ⟨j, by omega⟩]
    exact hA ⟨j, hj⟩
  · rw [show (cs (j + 1)).pc = configField (w * (k + 2) + 1) (X 0) (j + 1) from
      hpcv ⟨j + 1, by omega⟩]
    exact hB ⟨j, hj⟩
  · intro r
    rw [show (cs (j + 1)).regs r = configField (w * (k + 2) + 1) (X r.succ) (j + 1) from
        hregv ⟨j + 1, by omega⟩ r,
      show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    exact hC r ⟨j, hj⟩
  · intro p
    dsimp only
    rcases Nat.eq_zero_or_pos ((P.get p).branches) with hz | hz
    · rw [hzb p hz]
      simp [configField]
    · have h1 : configField (w * (k + 2) + 1) (S (.inr p)) j < 2 := bS (.inr p) ⟨j, hj⟩
      omega
  · intro r hzsum
    have hd := hD r ⟨j, hj⟩
    dsimp only at hd
    rw [hzsum, one_mul] at hd
    rw [show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    have h1 : configField (w * (k + 2) + 1) (X r.succ) j < 2 ^ w :=
      bX r.succ (⟨j, by omega⟩ : Fin (n + 1))
    have h2 : configField (w * (k + 2) + 1) (Zres r) j < 2 ^ w := bZres r (⟨j, hj⟩ : Fin n)
    have h3 : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
    omega
  · intro r
    rw [show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    exact hE r ⟨j, hj⟩
  · exact fun r => bRes r ⟨j, hj⟩
  · intro p hA1
    dsimp only at hA1
    rcases htgt (.inl p) with hzero | hfit
    · rw [hzero] at hA1; simp [configField] at hA1
    · exact hfit
  · intro p hZ1
    dsimp only at hZ1
    rcases htgt (.inr p) with hzero | hfit
    · rw [hzero] at hZ1; simp [configField] at hZ1
    · exact hfit
  · exact (hfitcs (j + 1)).1
  · exact (hfitcs (j + 1)).2
/-- **Completeness of the global system.** -/
theorem globalConditionsK_complete (hlen : P.length < 2 ^ w)
    (hmask : Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)))
    (hstep : ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
      (configField (w * (k + 2) + 1) R (i + 1))) :
    ∃ (X : Fin (k + 2) → ℕ) (S : Fin P.length ⊕ Fin P.length → ℕ)
      (Res Zres : Fin (k + 1) → ℕ), GlobalConditionsK P w n R X S Res Zres := by
  have hwW : w ≤ w * (k + 2) + 1 := by nlinarith
  have h1W : 1 ≤ w * (k + 2) + 1 := by omega
  have hwlt : (2 : ℕ) ^ w < 2 ^ (w * (k + 2) + 1) := two_pow_lt_block w k
  obtain ⟨hRlt, hRblk⟩ := isBinarySubmask_guardMask_iff.mp hmask
  have hRlt' : R < (2 ^ (w * (k + 2) + 1)) ^ (n + 1) := hRlt
  set cs : ℕ → Config (k + 1) :=
    fun i => decodeConfig w (configField (w * (k + 2) + 1) R i) with hcs
  have hblkR : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i < 2 ^ (w * (k + 2)) :=
    fun i => hRblk i i.isLt
  have hfitcs : ∀ i, FitsConfig w (cs i) := fun _ => fits_decodeConfig
  have hcode : ∀ i : Fin (n + 1), configCode w (cs i) = configField (w * (k + 2) + 1) R i :=
    fun i => configCode_decodeConfig (by simpa using hblkR i)
  have hstep' : ∀ i < n,
      EncodedStep P w (configCode w (cs i)) (configCode w (cs (i + 1))) := by
    intro i hi
    rw [show configCode w (cs i) = configField (w * (k + 2) + 1) R i from hcode ⟨i, by omega⟩,
      show configCode w (cs (i + 1)) = configField (w * (k + 2) + 1) R (i + 1) from
        hcode ⟨i + 1, by omega⟩]
    exact hstep i hi
  obtain ⟨A, Z, res, hbs⟩ := (blockStepK_iff P w n cs hfitcs).mp hstep'
  have hbs' : ∀ i : Fin n, BlockStepK P w (cs (i : ℕ)).pc (cs ((i : ℕ) + 1)).pc
      (cs (i : ℕ)).regs (cs ((i : ℕ) + 1)).regs (res (i : ℕ)) (A (i : ℕ)) (Z (i : ℕ)) :=
    fun i => hbs i i.isLt
  set lane : Fin (k + 2) → Fin (n + 1) → ℕ :=
    fun j i => (@Fin.cons (k + 1) (fun _ => ℕ) (cs (i : ℕ)).pc (cs (i : ℕ)).regs) j with hlane
  have hlaneb : ∀ (j : Fin (k + 2)) (i : Fin (n + 1)), lane j i < 2 ^ w := by
    intro j i
    refine Fin.cases ?_ ?_ j
    · simpa [hlane] using (hfitcs (i : ℕ)).1
    · intro r; simpa [hlane] using (hfitcs (i : ℕ)).2 r
  have hlane0 : ∀ i : Fin (n + 1), lane 0 i = (cs (i : ℕ)).pc := fun i => by simp [hlane]
  have hlaneS : ∀ (r : Fin (k + 1)) (i : Fin (n + 1)),
      lane r.succ i = (cs (i : ℕ)).regs r := fun r i => by simp [hlane]
  set selv : Fin P.length ⊕ Fin P.length → Fin n → ℕ :=
    Sum.elim (fun p i => A (i : ℕ) p) (fun p i => Z (i : ℕ) p) with hselv
  have hone : ∀ i : Fin n, (∑ c : Fin P.length ⊕ Fin P.length, selv c i) = 1 := by
    intro i
    calc (∑ c : Fin P.length ⊕ Fin P.length, selv c i)
        = (∑ p : Fin P.length, A (i : ℕ) p) + ∑ p : Fin P.length, Z (i : ℕ) p :=
          Fintype.sum_sum_type (fun c => selv c i)
      _ = ∑ p : Fin P.length, (A (i : ℕ) p + Z (i : ℕ) p) := Finset.sum_add_distrib.symm
      _ = 1 := (hbs' i).1
  have hbnd : ∀ (c : Fin P.length ⊕ Fin P.length) (i : Fin n), selv c i < 2 := by
    intro c i
    have hle : selv c i ≤ ∑ c' : Fin P.length ⊕ Fin P.length, selv c' i :=
      Finset.single_le_sum (f := fun c' => selv c' i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    rw [hone i] at hle
    omega
  have hbitEq : bitMaskAt (w * (k + 2) + 1) n
      = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
    rw [fieldsCode_const]; simp [bitMaskAt]
  have hlaneEq : laneMaskAt (w * (k + 2) + 1) w n
      = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) :=
    (fieldsCode_const _ _).symm
  have hmod : ∀ j : Fin (k + 2),
      (fieldsCode (w * (k + 2) + 1) (lane j)) % (2 ^ (w * (k + 2) + 1)) ^ n
        = fieldsCode (w * (k + 2) + 1) (fun i : Fin n => lane j i.castSucc) :=
    fun j => fieldsCode_mod_pow (fun i => lt_trans (hlaneb j i) hwlt)
  have hdiv : ∀ j : Fin (k + 2),
      (fieldsCode (w * (k + 2) + 1) (lane j)) / 2 ^ (w * (k + 2) + 1)
        = fieldsCode (w * (k + 2) + 1) (fun i : Fin n => lane j i.succ) :=
    fun j => fieldsCode_div _ _ (lt_trans (hlaneb j 0) hwlt)
  have hzsum : ∀ (r : Fin (k + 1)) (i : Fin n),
      (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) ≤ 1 :=
    fun r i => (subSum_le_one (fun p => Instr.lossAt_le_one r _) (hbs' i).1).2
  have hzres : ∀ (r : Fin (k + 1)) (i : Fin n),
      (cs (i : ℕ)).regs r
        + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1)
        + ((2 ^ w - 1) - ((cs (i : ℕ)).regs r
          + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1)))
      = 2 ^ w - 1 := by
    intro r i
    have h1 : (cs (i : ℕ)).regs r < 2 ^ w := (hfitcs (i : ℕ)).2 r
    have h2 := hzsum r i
    rcases (by omega : (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) = 0
        ∨ (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) = 1) with h | h
    · rw [h]; omega
    · rw [h, (hbs' i).2.2.2.2.2.1 r h]; omega
  refine ⟨fun j => fieldsCode (w * (k + 2) + 1) (lane j),
    fun c => fieldsCode (w * (k + 2) + 1) (selv c),
    fun r => fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => res (i : ℕ) r),
    fun r => fieldsCode (w * (k + 2) + 1) (fun i : Fin n =>
      (2 ^ w - 1) - ((cs (i : ℕ)).regs r
        + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1))),
    hlen, fun j => laneOfAt hwW _ (hlaneb j), ?_, fun c => bitOfAt h1W _ (hbnd c), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) R i) = R :=
      fieldsCode_configField hRlt'
    calc R = fieldsCode (w * (k + 2) + 1) (fun i : Fin (n + 1) => configCode w (cs (i : ℕ))) := by
          rw [← h1]
          exact congrArg _ (funext fun i => (hcode i).symm)
      _ = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * fieldsCode (w * (k + 2) + 1) (lane j) :=
          fieldsCode_configCode_eq_lanes w (fun i : Fin (n + 1) => cs (i : ℕ))
  ·
    dsimp only
    rw [fieldsCode_sum (w * (k + 2) + 1) Finset.univ selv, hbitEq]
    exact congrArg _ (funext hone)
  ·
    dsimp only
    rw [hmod 0, fieldsCode_sum_smul]
    refine congrArg _ (funext fun i => ?_)
    calc lane 0 i.castSucc = (cs (i : ℕ)).pc := hlane0 i.castSucc
      _ = ∑ p : Fin P.length, (p : ℕ) * (A (i : ℕ) p + Z (i : ℕ) p) := (hbs' i).2.1
      _ = ∑ p : Fin P.length, ((p : ℕ) * A (i : ℕ) p + (p : ℕ) * Z (i : ℕ) p) :=
          Finset.sum_congr rfl fun p _ => Nat.mul_add _ _ _
      _ = (∑ p : Fin P.length, (p : ℕ) * A (i : ℕ) p)
            + ∑ p : Fin P.length, (p : ℕ) * Z (i : ℕ) p := Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, branchIdx P c * selv c i :=
          (Fintype.sum_sum_type (fun c => branchIdx P c * selv c i)).symm
  ·
    dsimp only
    rw [hdiv 0, fieldsCode_sum_smul]
    refine congrArg _ (funext fun i => ?_)
    calc lane 0 i.succ = (cs ((i : ℕ) + 1)).pc := hlane0 i.succ
      _ = ∑ p : Fin P.length, ((P.get p).jumpPos * A (i : ℕ) p
            + (P.get p).jumpZero * Z (i : ℕ) p) := (hbs' i).2.2.1
      _ = (∑ p : Fin P.length, (P.get p).jumpPos * A (i : ℕ) p)
            + ∑ p : Fin P.length, (P.get p).jumpZero * Z (i : ℕ) p := Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, branchTgt P c * selv c i :=
          (Fintype.sum_sum_type (fun c => branchTgt P c * selv c i)).symm
  ·
    intro r
    dsimp only
    rw [hdiv r.succ, hmod r.succ, fieldsCode_sum_smul, fieldsCode_sum_smul, fieldsCode_add,
      fieldsCode_add]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.succ, hlaneS r i.castSucc]
    exact (hbs' i).2.2.2.1 r
  ·
    intro p hp
    dsimp only
    have hz : ∀ i : Fin n, Z (i : ℕ) p = 0 := by
      intro i
      have := (hbs' i).2.2.2.2.1 p
      omega
    rw [show selv (.inr p) = (fun _ : Fin n => 0) from funext hz]
    simp
  ·
    intro r
    dsimp only
    rw [hmod r.succ, fieldsCode_sum_smul, Nat.mul_comm (fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => ∑ p : Fin P.length,
          (P.get p).lossAt r * selv (.inr p) i)) (2 ^ w - 1),
      fieldsCode_smul, fieldsCode_add, fieldsCode_add, hlaneEq]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.castSucc, Nat.mul_comm (2 ^ w - 1)]
    exact hzres r i
  · intro r
    exact laneOfAt hwW _ fun i => by have := (hfitcs (i : ℕ)).2 r; omega
  ·
    intro r
    dsimp only
    rw [hmod r.succ, fieldsCode_sum_smul, fieldsCode_add]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.castSucc]
    exact (hbs' i).2.2.2.2.2.2.1 r
  · intro r
    exact laneOfAt hwW _ fun i => (hbs' i).2.2.2.2.2.2.2.1 r
  ·
    intro c
    dsimp only
    by_cases hall : ∀ i : Fin n, selv c i = 0
    · left
      rw [show selv c = (fun _ : Fin n => 0) from funext hall]
      simp
    · right
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h1 : selv c i = 1 := by have := hbnd c i; omega
      cases c with
      | inl p => exact (hbs' i).2.2.2.2.2.2.2.2.1 p h1
      | inr p => exact (hbs' i).2.2.2.2.2.2.2.2.2.1 p h1
/-- **The global equivalence, for an arbitrary program on `k + 1` registers.** -/
theorem globalConditionsK_iff (P : Program (k + 1)) (w n R : ℕ) :
    (P.length < 2 ^ w ∧ Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)) ∧
        ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
          (configField (w * (k + 2) + 1) R (i + 1))) ↔
      ∃ (X : Fin (k + 2) → ℕ) (S : Fin P.length ⊕ Fin P.length → ℕ)
        (Res Zres : Fin (k + 1) → ℕ), GlobalConditionsK P w n R X S Res Zres := by
  constructor
  · rintro ⟨hlen, hmask, hstep⟩
    exact globalConditionsK_complete hlen hmask hstep
  · rintro ⟨_, _, _, _, h⟩
    exact globalConditionsK_sound h
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.SelectorRegsDioph
section
namespace Hilbert10
namespace RegisterMachine
variable {α : Type} {k : ℕ}
/-- The witness block: the lanes, the branch selectors, the two residual families, and the
geometric sum. -/
abbrev RegsWitness (P : Program (k + 1)) :=
  Fin (k + 2) ⊕ (Fin P.length ⊕ Fin P.length) ⊕ Fin (k + 1) ⊕ Fin (k + 1) ⊕ Unit
namespace RegsWitness
/-- Lane `j`. -/
abbrev lane {P : Program (k + 1)} (j : Fin (k + 2)) : RegsWitness P := .inl j
/-- Branch selector `c`. -/
abbrev sel {P : Program (k + 1)} (c : Fin P.length ⊕ Fin P.length) : RegsWitness P :=
  .inr (.inl c)
/-- Register `r`'s positive residual. -/
abbrev pos {P : Program (k + 1)} (r : Fin (k + 1)) : RegsWitness P := .inr (.inr (.inl r))
/-- Register `r`'s zero residual. -/
abbrev zero {P : Program (k + 1)} (r : Fin (k + 1)) : RegsWitness P :=
  .inr (.inr (.inr (.inl r)))
/-- The geometric sum. -/
abbrev geo {P : Program (k + 1)} : RegsWitness P := .inr (.inr (.inr (.inr ())))
end RegsWitness
open RegsWitness in
/-- The body under the witnesses: the geometric sum is pinned, and the rest is
`GlobalConditionsK` verbatim. -/
def regsBody (P : Program (k + 1)) (N W R : ExpTerm α) :
    Set ((α ⊕ RegsWitness P) → ℕ) :=
  {u | u (.inr geo) * 2 ^ ((W.map Sum.inl).eval u * (k + 2) + 1) + 1
        = u (.inr geo)
          + (2 ^ ((W.map Sum.inl).eval u * (k + 2) + 1)) ^ (N.map Sum.inl).eval u ∧
      GlobalConditionsK P ((W.map Sum.inl).eval u) ((N.map Sum.inl).eval u)
        ((R.map Sum.inl).eval u) (fun j => u (.inr (lane j))) (fun c => u (.inr (sel c)))
        (fun r => u (.inr (pos r))) (fun r => u (.inr (zero r)))}
open RegsWitness in
theorem expDioph_regsBody (P : Program (k + 1)) (N W R : ExpTerm α) :
    ExpDioph (regsBody P N W R) := by
  set W' : ExpTerm (α ⊕ RegsWitness P) := W.map Sum.inl with hW'
  set N' : ExpTerm (α ⊕ RegsWitness P) := N.map Sum.inl with hN'
  set R' : ExpTerm (α ⊕ RegsWitness P) := R.map Sum.inl with hR'
  set pw : ExpTerm (α ⊕ RegsWitness P) := .pow (.const 2) W' with hpw
  set B : ExpTerm (α ⊕ RegsWitness P) :=
    .pow (.const 2) (.add (.mul W' (.const (k + 2))) (.const 1)) with hB
  set Bn : ExpTerm (α ⊕ RegsWitness P) := .pow B N' with hBn
  set vX : Fin (k + 2) → ExpTerm (α ⊕ RegsWitness P) :=
    fun j => .var (.inr (lane j)) with hvX
  set vS : Fin P.length ⊕ Fin P.length → ExpTerm (α ⊕ RegsWitness P) :=
    fun c => .var (.inr (sel c)) with hvS
  set vRes : Fin (k + 1) → ExpTerm (α ⊕ RegsWitness P) :=
    fun r => .var (.inr (pos r)) with hvRes
  set vZres : Fin (k + 1) → ExpTerm (α ⊕ RegsWitness P) :=
    fun r => .var (.inr (zero r)) with hvZres
  set vG : ExpTerm (α ⊕ RegsWitness P) := .var (.inr geo) with hvG
  set laneN : ExpTerm (α ⊕ RegsWitness P) := .mul (.sub pw (.const 1)) vG with hlaneN
  set laneS : ExpTerm (α ⊕ RegsWitness P) :=
    .mul (.sub pw (.const 1)) (.add (.const 1) (.mul B vG)) with hlaneS
  have c14 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ c, u (.inr (sel c)) = 0 ∨ branchTgt P c < 2 ^ W'.eval u} :=
    ExpDioph.fin_and fun c =>
      ExpDioph.or (ExpDioph.of_eq (s := vS c) (t := .const 0))
        (ExpDioph.of_lt (s := .const (branchTgt P c)) (t := pw))
  have c13 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, Nat.IsBinarySubmask (u (.inr (pos r))) (laneN.eval u)} :=
    ExpDioph.fin_and fun r => ExpDioph.of_isBinarySubmask (vRes r) laneN
  have c12 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.mod (vX r.succ) Bn).eval u
        = (ExpTerm.add (vRes r) (ExpTerm.sumTerm fun p : Fin P.length =>
            .mul (.const ((P.get p).lossAt r)) (vS (.inl p)))).eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .mod (vX r.succ) Bn)
      (t := .add (vRes r) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).lossAt r)) (vS (.inl p))))
  have c11 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, Nat.IsBinarySubmask (u (.inr (zero r))) (laneN.eval u)} :=
    ExpDioph.fin_and fun r => ExpDioph.of_isBinarySubmask (vZres r) laneN
  have c10 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.add (.add (.mod (vX r.succ) Bn)
          (.mul (ExpTerm.sumTerm fun p : Fin P.length =>
            .mul (.const ((P.get p).lossAt r)) (vS (.inr p))) (.sub pw (.const 1))))
        (vZres r)).eval u = laneN.eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .add (.add (.mod (vX r.succ) Bn)
        (.mul (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).lossAt r)) (vS (.inr p))) (.sub pw (.const 1)))) (vZres r))
      (t := laneN)
  have c9 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ p, (P.get p).branches = 0 → u (.inr (sel (.inr p))) = 0} :=
    ExpDioph.fin_and fun p => by
      by_cases hp : (P.get p).branches = 0
      · exact (ExpDioph.of_eq (s := vS (.inr p)) (t := .const 0)).congr fun u => by
          simp only [Set.mem_ofPred_eq, hvS, ExpTerm.eval]
          exact ⟨fun h _ => h, fun h => h hp⟩
      · exact ExpDioph.of_true.congr fun u => by
          simp only [Set.mem_univ, true_iff]
          exact fun h => absurd h hp
  have c8 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.add (.div (vX r.succ) B) (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).lossAt r)) (vS (.inl p)))).eval u
        = (ExpTerm.add (.mod (vX r.succ) Bn) (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).gainAt r)) (vS (.inl p)))).eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .add (.div (vX r.succ) B) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).lossAt r)) (vS (.inl p))))
      (t := .add (.mod (vX r.succ) Bn) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).gainAt r)) (vS (.inl p))))
  have c7 := ExpDioph.and (ExpDioph.of_eq (s := .div (vX 0) B)
    (t := ExpTerm.sumTerm fun c => .mul (.const (branchTgt P c)) (vS c)))
    (ExpDioph.and c8 (ExpDioph.and c9 (ExpDioph.and c10
      (ExpDioph.and c11 (ExpDioph.and c12 (ExpDioph.and c13 c14))))))
  have c6 := ExpDioph.and (ExpDioph.of_eq (s := .mod (vX 0) Bn)
    (t := ExpTerm.sumTerm fun c => .mul (.const (branchIdx P c)) (vS c))) c7
  have c5 := ExpDioph.and
    (ExpDioph.of_eq (s := ExpTerm.sumTerm fun c => vS c) (t := vG)) c6
  have c4 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ c, Nat.IsBinarySubmask (u (.inr (sel c))) (vG.eval u)} :=
    ExpDioph.fin_and fun c => ExpDioph.of_isBinarySubmask (vS c) vG
  have c3 := ExpDioph.and (ExpDioph.of_eq (s := R')
    (t := ExpTerm.sumTerm fun j : Fin (k + 2) =>
      .mul (.pow pw (.const (j : ℕ))) (vX j))) (ExpDioph.and c4 c5)
  have c2 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ j, Nat.IsBinarySubmask (u (.inr (lane j))) (laneS.eval u)} :=
    ExpDioph.fin_and fun j => ExpDioph.of_isBinarySubmask (vX j) laneS
  have c1 := ExpDioph.and (ExpDioph.of_lt (s := .const P.length) (t := pw))
    (ExpDioph.and c2 c3)
  have c0 := ExpDioph.and
    (ExpDioph.of_eq (s := .add (.mul vG B) (.const 1)) (t := .add vG Bn)) c1
  refine ExpDioph.congr c0 ?_
  intro u
  have hb : (2 : ℕ) ≤ 2 ^ (W'.eval u * (k + 2) + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W'.eval u * (k + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, regsBody, GlobalConditionsK, laneMaskAt,
    bitMaskAt, geom_succ, hlaneN, hlaneS, hpw, hB, hBn, hvX, hvS, hvRes, hvZres, hvG,
    hW', hN', hR', ExpTerm.eval, ExpTerm.eval_sumTerm]
  constructor
  · rintro ⟨hpin, rest⟩
    have hG := geom_unique hb hpin
    refine ⟨hpin, ?_⟩
    rw [← hG]
    exact rest
  · rintro ⟨hpin, rest⟩
    have hG := geom_unique hb hpin
    refine ⟨hpin, ?_⟩
    rw [← hG] at rest
    exact rest
open RegsWitness in
/-- **The obligation, for every program on `k + 1` registers.** -/
theorem expDioph_stepBundle_regs (P : Program (k + 1)) (N W R : ExpTerm α) :
    ExpDioph (StepBundle P N W R) := by
  refine ExpDioph.congr (ExpDioph.ex (expDioph_regsBody P N W R)) fun v => ?_
  simp only [StepBundle, regsBody, Set.mem_ofPred_eq, ExpTerm.eval_map, Sum.elim_comp_inl,
    Sum.elim_inr, show k + 1 + 1 = k + 2 from rfl]
  rw [globalConditionsK_iff]
  constructor
  · rintro ⟨u, _, h⟩
    exact ⟨fun j => u (lane j), fun c => u (sel c), fun r => u (pos r), fun r => u (zero r), h⟩
  · rintro ⟨X, S, Res, Zres, h⟩
    refine ⟨Sum.elim X (Sum.elim S (Sum.elim Res (Sum.elim Zres
      (fun _ => geom (2 ^ (W.eval v * (k + 2) + 1)) (N.eval v))))), geom_spec _ _, h⟩
/-- **`Aggregation` at every register count.** -/
theorem aggregation_succ (k : ℕ) : Aggregation (k + 1) :=
  fun P N W R => expDioph_stepBundle_regs P N W R
/-- **Acceptance by any register machine is Diophantine**, unconditionally. -/
theorem expDioph_accepts_regs (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  expDioph_accepts (aggregation_succ k) P X Y
end RegisterMachine
end Hilbert10
end

-- Hilbert10.DPRM
section
namespace Hilbert10
open Nat.Partrec (Code)
open RegisterMachine
theorem Nat.Partrec.dom_dioph {f : ℕ →. ℕ} (hf : _root_.Nat.Partrec f) :
    Dioph {v : Fin 1 → ℕ | (f (v 0)).Dom} := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  obtain ⟨k, P, hP⟩ := exists_machine_graph c
  refine (ExpDioph.congr (ExpDioph.ex (expDioph_accepts_regs P
    (.var (Sum.inl 0)) (.var (Sum.inr ())))) fun v => ?_).dioph
  simp only [Set.mem_ofPred_eq, Part.dom_iff_mem]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w (), by rw [← hc]; exact (hP (v 0) (w ())).mp hw⟩
  · rintro ⟨y, hy⟩
    exact ⟨fun _ => y, (hP (v 0) y).mpr (by rw [hc]; exact hy)⟩
/-- **DPRM on `ℕ`.** A recursively enumerable predicate on the naturals is Diophantine.

The `Unit`-valued witness of `REPred` is turned into a partial function with the same domain,
exactly as in `HaltingComplete`; its domain is then Diophantine. -/
theorem REPred.dioph_nat {R : ℕ → Prop} (h : REPred R) : Dioph {v : Fin 1 → ℕ | R (v 0)} := by
  have hf : Partrec fun a : ℕ =>
      (Part.assert (R a) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    h.map (Computable.const (0 : ℕ)).to₂
  set f : ℕ →. ℕ := fun a => (Part.assert (R a) fun _ => Part.some ()).map fun _ => (0 : ℕ)
    with hf_def
  have hdom : ∀ a, (f a).Dom ↔ R a := by
    intro a
    simp [hf_def, Part.assert]
  have hset : {v : Fin 1 → ℕ | R (v 0)} = {v : Fin 1 → ℕ | (f (v 0)).Dom} :=
    Set.ext fun v => (hdom (v 0)).symm
  rw [hset]
  exact Nat.Partrec.dom_dioph (Partrec.nat_iff.mp hf)

end Hilbert10
end
end

open Nat.Partrec (Code)
open MvPolynomial
namespace IntegralEncoding
-- Mathlib 的 Dioph 允许任意辅助变量类型。只保留多项式实际用到的有限多个变量。
private theorem finitise {σ : Type} (p : MvPolynomial (Option σ) ℤ) :
    ∃ (m : ℕ) (q : MvPolynomial (Option (Fin m)) ℤ), ∀ n : ℤ,
      (∃ x : σ → ℤ, eval (fun i => i.elim n x) p = 0) ↔
      ∃ y : Fin m → ℤ, eval (fun i => i.elim n y) q = 0 := by
  obtain ⟨m, f, hf, p, rfl⟩ := exists_fin_rename p
  let k (i : Fin m) := (f i).map fun _ => i
  refine ⟨m, rename k p, fun n => ?_⟩
  simp only [eval_rename]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => (f i).elim n x, ?_⟩
    convert hx using 3
    funext i
    simp only [Function.comp_apply, k]
    cases e : f i <;> simp [e]
  · rintro ⟨y, hy⟩
    refine ⟨fun j => Function.extend f y (fun _ => 0) (some j), ?_⟩
    convert hy using 3
    funext i
    simp only [Function.comp_apply, k]
    have he := hf.extend_apply y (fun _ => 0) i
    cases hi : f i with
    | none => rfl
    | some j => rw [hi] at he; exact he

private def four {β : Type} (x : β × Fin 4 → ℤ) (i : β) : ℕ :=
  (x (i,0) ^ 2 + x (i,1) ^ 2 + x (i,2) ^ 2 + x (i,3) ^ 2).toNat

private theorem four_surj {β : Type} (t : β → ℕ) : ∃ x, four x = t := by
  choose a b c d h using fun i => Nat.sum_four_squares (t i)
  refine ⟨fun z => ![(a z.1 : ℤ), b z.1, c z.1, d z.1] z.2, ?_⟩
  funext i
  change ((a i : ℤ) ^ 2 + (b i : ℤ) ^ 2 + (c i : ℤ) ^ 2 + (d i : ℤ) ^ 2).toNat = t i
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, h, Int.toNat_natCast]

private theorem translate {β : Type} (p : Poly (Unit ⊕ β)) :
    ∃ q : MvPolynomial (Option (β × Fin 4)) ℤ, ∀ (n : ℕ) (x : β × Fin 4 → ℤ),
      eval (fun i => i.elim (n : ℤ) x) q = p (Sum.elim (fun _ => n) (four x)) := by
  induction p using Poly.induction with
  | H1 j =>
    cases j with
    | inl => exact ⟨X none, by intros; rw [eval_X]; rfl⟩
    | inr i =>
      refine ⟨X (some (i,0)) ^ 2 + X (some (i,1)) ^ 2 +
        X (some (i,2)) ^ 2 + X (some (i,3)) ^ 2, fun n x => ?_⟩
      simp only [map_add, map_pow, eval_X, Option.elim_some, Poly.proj_apply, Sum.elim_inr, four]
      exact (Int.toNat_of_nonneg (add_nonneg (add_nonneg (add_nonneg
        (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))).symm
  | H2 c => exact ⟨C c, by simp⟩
  | H3 f g ih ig =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ig
    exact ⟨p - q, by simp only [map_sub, hp, hq, Poly.sub_apply, implies_true]⟩
  | H4 f g ih ig =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ig
    exact ⟨p * q, by simp only [map_mul, hp, hq, Poly.mul_apply, implies_true]⟩

def UnaryDPRM : Prop := ∀ P : ℕ → Prop, REPred P → Dioph {x : Unit → ℕ | P (x ())}

theorem integer_of_dprm (dprm : UnaryDPRM) : IntegerHalting := by
  let P := fun n => ((Denumerable.ofNat Code n).eval 0).Dom
  have hP : REPred P :=
    (Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)).dom_re
  obtain ⟨β, p, hp⟩ := dprm P hP
  obtain ⟨q, hq⟩ := translate p
  obtain ⟨m, r, hr⟩ := finitise q
  refine ⟨m, r, fun c => ?_⟩
  have hc : (c.eval 0).Dom ↔ ∃ t, p (Sum.elim (fun _ => Encodable.encode c) t) = 0 := by
    simpa [P] using hp (fun _ => Encodable.encode c)
  rw [hc, ← hr]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨x, rfl⟩ := four_surj t
    exact ⟨x, (hq _ x).trans ht⟩
  · rintro ⟨x, hx⟩
    exact ⟨four x, (hq _ x).symm.trans hx⟩


theorem integer_halting : IntegerHalting := by
  apply integer_of_dprm
  intro P hP
  exact Dioph.reindex_dioph Unit (fun _ : Fin 1 => ()) (Hilbert10.REPred.dioph_nat hP)

end IntegralEncoding
end

theorem OMA.solution : OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2.H1 := by
  intro hs K _ _ d b
  apply IntegralEncoding.transfer b IntegralEncoding.integer_halting
  apply IntegralEncoding.defines_of_system
  exact ManinKP.integerSystems_of_real_and_quadratic ManinKP.totallyRealIntegerSystems_by_trace
    (ManinKP.quadraticIntegerRingSystems_of_coprimeFractionSystems
      (ManinKP.quadraticCoprimeFractionSystems_of_rankStability hs)) K
