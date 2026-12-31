import OMAReductions.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @SkylerIreland (statement), @MonMothma1ABY (reduction)
-- Source: https://arxiv.org/abs/2612.06353
-- Credit: @SkylerIreland
-- Credit: @MonMothma1ABY

namespace LangDoubling
noncomputable section

open NumberField IsDedekindDomain WeierstrassCurve.Affine
open OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves
open OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R1 (nonsing)
open scoped nonZeroDivisors WithZero Classical

-- Pick only from nonempty fibers. This works even if the domain is empty.
private theorem representatives {X Y : Type} [Finite Y] (f : X → Y) :
    ∃ T : Finset X, ∀ x, ∃ t ∈ T, f x = f t := by
  classical
  let g : Set.range f → X := fun y => Classical.choose y.property
  have h : (Set.range g).Finite := by
    haveI : Finite (Set.range f) := (Set.toFinite (Set.range f)).to_subtype
    exact Set.finite_range g
  refine ⟨h.toFinset, fun x => ?_⟩
  let y : Set.range f := ⟨f x, x, rfl⟩
  exact ⟨g y, h.mem_toFinset.mpr ⟨y, rfl⟩, (Classical.choose_spec y.property).symm⟩

private def Covers (G : Type) [AddCommGroup G] : Prop :=
  ∃ S : Finset G, ∀ p : G, ∃ r ∈ S, ∃ q : G, p = r + (2 : ℕ) • q

-- First choose a rational base point in each occupied class upstairs.
-- The differences of the halves with their conjugates then have order dividing two.
private theorem descend {G H I : Type} [AddCommGroup G] [AddCommGroup H] [Finite I]
    (j : G →+ H) (hj : Function.Injective j) (σ : I → H →+ H)
    (fix : ∀ i p, σ i (j p) = j p)
    (lift : ∀ q, (∀ i, σ i q = q) → ∃ p, j p = q)
    (ht : Finite {q : H // (2 : ℕ) • q = 0}) (hc : Covers H) : Covers G := by
  classical
  letI := ht
  obtain ⟨S, hS⟩ := hc
  have hex (p : G) : ∃ r : ↥S, ∃ q : H, j p = r.val + (2 : ℕ) • q := by
    obtain ⟨r, hr, q, hq⟩ := hS (j p)
    exact ⟨⟨r, hr⟩, q, hq⟩
  choose r q hq using hex
  let b : ↥(Set.range r) → G := fun s => Classical.choose s.property
  let a (p : G) := b ⟨r p, p, rfl⟩
  have ha (p : G) : r (a p) = r p := Classical.choose_spec
    (show r p ∈ Set.range r from ⟨p, rfl⟩)
  let d (p : G) := q p - q (a p)
  have hd (p : G) : (2 : ℕ) • d p = j (p - a p) := by
    rw [map_sub, hq p, hq (a p), ha, add_sub_add_left_eq_sub, ← smul_sub]
  have ht' (p : G) (i : I) : (2 : ℕ) • (σ i (d p) - d p) = 0 := by
    rw [smul_sub, ← map_nsmul, hd, fix, sub_self]
  let c (p : G) (i : I) : {q : H // (2 : ℕ) • q = 0} :=
    ⟨σ i (d p) - d p, ht' p i⟩
  obtain ⟨T, hT⟩ := representatives (fun p => (r p, c p))
  refine ⟨T, fun p => ?_⟩
  obtain ⟨t, htm, he⟩ := hT p
  have hab : a p = a t := congrArg b (Subtype.ext (congrArg Prod.fst he))
  have hf (i : I) : σ i (d p - d t) = d p - d t := by
    have e : σ i (d p) - d p = σ i (d t) - d t :=
      congrArg Subtype.val (congrFun (congrArg Prod.snd he) i)
    rw [map_sub]
    calc
      _ = (σ i (d p) - d p) - (σ i (d t) - d t) + (d p - d t) := by abel
      _ = _ := by rw [e, sub_self, zero_add]
  obtain ⟨u, hu⟩ := lift _ hf
  refine ⟨t, htm, u, hj ?_⟩
  rw [map_add, map_nsmul, hu, smul_sub, hd, hd, hab, map_sub, map_sub]
  abel

section Galois

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [DecidableEq K] [DecidableEq L]

private theorem descendCurve (W : WeierstrassCurve.Affine K)
    (ht : Finite {q : (W.baseChange L).Point // (2 : ℕ) • q = 0})
    (hc : Covers (W.baseChange L).Point) : Covers W.Point := by
  let j := Point.baseChange (W' := W) K L
  let s (σ : L ≃ₐ[K] L) := Point.map (W' := W) σ.toAlgHom
  refine descend j (Point.map_injective (W' := W) (Algebra.ofId K L)) s
    (fun σ p => Point.map_baseChange (W' := W) σ.toAlgHom p) ?_ ht hc
  rintro (_ | ⟨x, y, h⟩) hf
  · exact ⟨0, rfl⟩
  have hxy (σ : L ≃ₐ[K] L) : σ x = x ∧ σ y = y := by
    have he := hf σ
    unfold s at he
    rw [Point.map_some, Point.some.injEq] at he
    exact he
  obtain ⟨u, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr
    (fun σ => (hxy σ).1)
  obtain ⟨v, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) y).mpr
    (fun σ => (hxy σ).2)
  exact ⟨Point.some u v ((W.baseChange_nonsingular (Algebra.ofId K L).injective u v).mp h),
    rfl⟩

end Galois

section Ideals

variable {R : Type} [CommRing R] [IsDedekindDomain R]

private def exponentAt (I : Ideal R) (v : HeightOneSpectrum R) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk I).factors

-- The part with odd exponents is a product over a subset of S.
private theorem idealParts (S : Finset (HeightOneSpectrum R)) (I : Ideal R) (hi : I ≠ 0)
    (he : ∀ v, v ∉ S → exponentAt I v % 2 = 0) :
    ∃ J : (Ideal R)⁰, ∃ D : ↥(S.powerset),
      I = J.val ^ 2 * ∏ v ∈ D.val, v.asIdeal := by
  classical
  let n := exponentAt I
  have hu : (Function.mulSupport (fun v : HeightOneSpectrum R => v.maxPowDividing I)).Finite :=
    Ideal.hasFiniteMulSupport hi
  let U := hu.toFinset
  let T := S ∪ U
  let J := ∏ v ∈ T, v.asIdeal ^ (n v / 2)
  let D := S.filter fun v => n v % 2 ≠ 0
  have hs : Function.mulSupport (fun v : HeightOneSpectrum R => v.maxPowDividing I) ⊆
      (T : Set (HeightOneSpectrum R)) := by
    intro v hv
    exact Finset.mem_union_right S (hu.mem_toFinset.mpr hv)
  have hrem : (∏ v ∈ T, v.asIdeal ^ (n v % 2)) = ∏ v ∈ D, v.asIdeal := by
    calc
      _ = ∏ v ∈ S, v.asIdeal ^ (n v % 2) := by
        symm
        apply Finset.prod_subset (Finset.subset_union_left (s₁ := S) (s₂ := U))
        intro v _ hv
        rw [show n v % 2 = 0 from he v hv, pow_zero]
      _ = _ := by
        unfold D
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro v _
        by_cases h : n v % 2 = 0
        · simp [h]
        · rw [if_pos h, show n v % 2 = 1 by omega, pow_one]
  have hfac : I = J ^ 2 * ∏ v ∈ D, v.asIdeal := by
    calc
      I = ∏ v ∈ T, v.maxPowDividing I :=
        (Ideal.finprod_heightOneSpectrum_factorization hi).symm.trans
          (finprod_eq_finsetProd_of_mulSupport_subset _ hs)
      _ = _ := by
        unfold J
        rw [← hrem, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro v _
        change v.asIdeal ^ n v = _
        rw [← pow_mul, ← pow_add, show n v / 2 * 2 + n v % 2 = n v by omega]
  have hj : J ≠ 0 := fun h => hi (by rw [hfac, h, zero_pow (by decide : 2 ≠ 0), zero_mul])
  exact ⟨⟨J, mem_nonZeroDivisors_of_ne_zero hj⟩,
    ⟨D, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, hfac⟩

private theorem sameClass {a b : R} {J J' : (Ideal R)⁰} {D : Ideal R}
    (ha : Ideal.span {a} = J.val ^ 2 * D) (hb : Ideal.span {b} = J'.val ^ 2 * D)
    (hc : ClassGroup.mk0 J = ClassGroup.mk0 J') :
    ∃ x y : R, y ≠ 0 ∧ ∃ u : Rˣ, (x ^ 2 * b) * ↑u = y ^ 2 * a := by
  obtain ⟨x, y, _, hy, h⟩ := ClassGroup.mk0_eq_mk0_iff.mp hc.symm
  refine ⟨x, y, hy, Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ha, hb, ← mul_assoc,
    ← mul_assoc, ← mul_pow, ← mul_pow, h]

end Ideals

section Arithmetic

variable (K : Type) [Field K] [NumberField K]

private theorem unitCover :
    ∃ U : Finset (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ∃ r ∈ U, ∃ w : (𝓞 K)ˣ, u = r * w ^ 2 := by
  classical
  let f := NumberField.Units.fundSystem K
  let g (z : NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → Fin 2)) :=
    z.1.val * ∏ i, f i ^ (z.2 i).val
  have hg := Set.finite_range g
  refine ⟨hg.toFinset, fun u => ?_⟩
  obtain ⟨⟨ζ, m⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  let r (i : Fin (NumberField.Units.rank K)) : Fin 2 := ⟨(m i % 2).toNat, by omega⟩
  refine ⟨g (ζ, r), hg.mem_toFinset.mpr ⟨(ζ, r), rfl⟩, ∏ i, f i ^ (m i / 2), ?_⟩
  change u = ζ.val * ∏ i, f i ^ m i at hu
  change u = (ζ.val * ∏ i, f i ^ (r i).val) * _
  rw [hu, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast, ← zpow_natCast (f i ^ (m i / 2)), ← zpow_mul, ← zpow_add]
  congr 1
  dsimp [r]
  omega

private def Good (S : Finset (HeightOneSpectrum (𝓞 K))) (x : K) : Prop :=
  x ≠ 0 ∧ ∀ v, v ∉ S → ∃ t : ℤᵐ⁰, v.valuation K x = t ^ 2

variable {K}

private theorem integralPart {S : Finset (HeightOneSpectrum (𝓞 K))} {x : K}
    (hx : Good K S x) :
    ∃ a : 𝓞 K, ∃ d : K, d ≠ 0 ∧ algebraMap (𝓞 K) K a = x * d ^ 2 ∧
      ∃ J : (Ideal (𝓞 K))⁰, ∃ D : ↥(S.powerset),
        Ideal.span {a} = J.val ^ 2 * ∏ v ∈ D.val, v.asIdeal := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  let d := algebraMap (𝓞 K) K b
  have hd : d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have h : algebraMap (𝓞 K) K (a * b) = x * d ^ 2 := by
    rw [map_mul, ← hab]
    change algebraMap (𝓞 K) K a * d = algebraMap (𝓞 K) K a / d * d ^ 2
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hd]
  have hn : a * b ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact mul_ne_zero hx.1 (pow_ne_zero 2 hd) h.symm
  refine ⟨a * b, d, hd, h, idealParts S _ (Submodule.span_singleton_eq_bot.mp.mt hn) ?_⟩
  intro v hv
  obtain ⟨t, ht⟩ := hx.2 v hv
  have hv' := congrArg (v.valuation K) h
  rw [v.valuation_of_algebraMap, v.intValuation_if_neg hn, map_mul, map_pow, ht,
    ← mul_pow] at hv'
  have he := congrArg WithZero.log hv'
  rw [WithZero.log_exp, WithZero.log_pow, two_nsmul] at he
  change -((exponentAt (Ideal.span {a * b}) v : ℕ) : ℤ) =
    WithZero.log (t * v.valuation K d) + WithZero.log (t * v.valuation K d) at he
  clear * - he
  omega

-- Passing to generators leaves a unit and a square in the field.
private theorem compareParts {x z d e : K} {a b : 𝓞 K} {J J' : (Ideal (𝓞 K))⁰}
    {D : Ideal (𝓞 K)} (hd : d ≠ 0)
    (hx : algebraMap (𝓞 K) K a = x * d ^ 2) (hz : algebraMap (𝓞 K) K b = z * e ^ 2)
    (ha : Ideal.span {a} = J.val ^ 2 * D) (hb : Ideal.span {b} = J'.val ^ 2 * D)
    (hc : ClassGroup.mk0 J = ClassGroup.mk0 J') :
    ∃ u : (𝓞 K)ˣ, ∃ t : K, x = z * algebraMap (𝓞 K) K (u : 𝓞 K) * t ^ 2 := by
  obtain ⟨m, n, hn, u, h⟩ := sameClass ha hb hc
  let j := algebraMap (𝓞 K) K
  have hn' : j n ≠ 0 := (map_ne_zero_iff j (IsFractionRing.injective (𝓞 K) K)).mpr hn
  have h' := congrArg j h
  change j a = _ at hx
  change j b = _ at hz
  rw [map_mul, map_mul, map_pow, map_mul, map_pow, hx, hz] at h'
  refine ⟨u, j m * e / (j n * d), ?_⟩
  change x = z * j u.val * _
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 (mul_ne_zero hn' hd))]
  linear_combination -h'

private theorem squareCover (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ C : Finset K, ∀ x, Good K S x → ∃ c ∈ C, ∃ t : K, x = c * t ^ 2 := by
  classical
  let X := {x : K // Good K S x}
  choose a d hd hx J D hJ using (fun x : X => integralPart x.property)
  obtain ⟨T, hT⟩ := representatives (fun x => (ClassGroup.mk0 (J x), D x))
  obtain ⟨U, hU⟩ := unitCover K
  let j := algebraMap (𝓞 K) K
  let g (p : X × (𝓞 K)ˣ) := p.1.val * j p.2.val
  refine ⟨(T ×ˢ U).image g, fun x h => ?_⟩
  let p : X := ⟨x, h⟩
  obtain ⟨q, hq, he⟩ := hT p
  have hD : D q = D p := (congrArg Prod.snd he).symm
  have hb := hJ q
  rw [hD] at hb
  obtain ⟨u, t, hu⟩ := compareParts (hd p) (hx p) (hx q) (hJ p) hb (congrArg Prod.fst he)
  obtain ⟨r, hr, w, hw⟩ := hU u
  refine ⟨g (q, r), Finset.mem_image.mpr ⟨(q, r), Finset.mem_product.mpr ⟨hq, hr⟩, rfl⟩,
    j w.val * t, ?_⟩
  change p.val = q.val * j r.val * (j w.val * t) ^ 2
  change p.val = q.val * j u.val * t ^ 2 at hu
  rw [hu, hw, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  ring

-- Every fixed nonzero difference of roots is a unit almost everywhere,
-- including when the individual roots have denominators.
private theorem almostUnitInt {a : 𝓞 K} (ha : a ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
  have hi : Ideal.span {a} ≠ 0 := Submodule.span_singleton_eq_bot.mp.mt ha
  filter_upwards [Associates.finite_factors hi] with v hv
  rw [v.valuation_of_algebraMap, v.intValuation_if_neg ha, hv, neg_zero, WithZero.exp_zero]

private theorem almostUnit {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, v.valuation K x = 1 := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at hx
    exact hx rfl
  filter_upwards [almostUnitInt ha, almostUnitInt (mem_nonZeroDivisors_iff_ne_zero.mp hb)]
    with v h₁ h₂
  rw [map_div₀, h₁, h₂, div_one]

private theorem localSquare (v : Valuation K ℤᵐ⁰) {x y a b c : K}
    (hab : v (a - b) = 1) (hac : v (a - c) = 1)
    (hy : y ≠ 0) (h : y ^ 2 = (x - a) * (x - b) * (x - c)) :
    ∃ t : ℤᵐ⁰, v (x - a) = t ^ 2 := by
  by_cases ha : v (x - a) = 1
  · exact ⟨1, by rw [ha, one_pow]⟩
  have aux (z : K) (hz : v (a - z) = 1) : v (x - z) = max (v (x - a)) 1 := by
    have hn : v (x - a) ≠ v (a - z) := by rwa [hz]
    rw [← sub_add_sub_cancel x a z, v.map_add_of_distinct_val hn, hz]
  have he := congrArg v h
  rw [map_pow, map_mul, map_mul, aux c hac, ← aux b hab, mul_assoc, ← sq] at he
  have hb : v (x - b) ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
    exact pow_ne_zero 2 (v.ne_zero_iff.mpr hy) he
  exact ⟨v y / v (x - b), by rw [div_pow, eq_div_iff (pow_ne_zero 2 hb), ← he]⟩

end Arithmetic

section Geometry

variable {K : Type} [Field K] [NumberField K] {A B a b c : K}

private structure Roots (A B a b c : K) : Prop where
  hd : disc A B ≠ 0
  sum : a + b + c = 0
  lin : A = a*b + a*c + b*c
  const : B = -(a*b*c)
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

private theorem Roots.factor (h : Roots A B a b c) (x : K) :
    x^3 + A*x + B = (x-a)*(x-b)*(x-c) := by
  rw [h.lin, h.const]
  linear_combination x^2 * h.sum

private theorem coords {x y : K} (hp : (curve A B).Nonsingular x y) :
    y^2 = x^3 + A*x + B := by
  simpa [equation_iff, curve] using hp.1

private theorem Roots.values (h : Roots A B a b c) {x y : K}
    (hp : (curve A B).Nonsingular x y) :
    y^2 = (x-a)*(x-b)*(x-c) :=
  (coords hp).trans (h.factor x)

private theorem Roots.goodPair (h : Roots A B a b c) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ x y, (curve A B).Nonsingular x y →
      y ≠ 0 → Good K S (x-a) ∧ Good K S (x-b) := by
  classical
  have hev : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      v.valuation K (a-b) = 1 ∧ v.valuation K (a-c) = 1 ∧ v.valuation K (b-c) = 1 :=
    (almostUnit (sub_ne_zero.mpr h.ab)).and
      ((almostUnit (sub_ne_zero.mpr h.ac)).and (almostUnit (sub_ne_zero.mpr h.bc)))
  have hf := Filter.eventually_cofinite.mp hev
  have outside (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ hf.toFinset) :
      v.valuation K (a-b) = 1 ∧ v.valuation K (a-c) = 1 ∧ v.valuation K (b-c) = 1 := by
    by_contra hn
    exact hv (hf.mem_toFinset.mpr hn)
  refine ⟨hf.toFinset, fun x y hp hy => ?_⟩
  have e := h.values hp
  have hn := pow_ne_zero 2 hy
  rw [e, mul_ne_zero_iff, mul_ne_zero_iff] at hn
  refine ⟨⟨hn.1.1, ?_⟩, ⟨hn.1.2, ?_⟩⟩
  · intro v hv
    obtain ⟨hab, hac, _⟩ := outside v hv
    exact localSquare _ hab hac hy e
  · intro v hv
    obtain ⟨hab, _, hbc⟩ := outside v hv
    rw [(v.valuation K).map_sub_swap] at hab
    exact localSquare _ hab hbc hy (by rw [e, mul_comm (x-a) (x-b)])

variable [DecidableEq K]

private theorem Roots.exceptions (h : Roots A B a b c) :
    ∃ T : Finset (curve A B).Point, 0 ∈ T ∧
      ∀ x : K, ∀ hp : (curve A B).Nonsingular x 0, Point.some x 0 hp ∈ T := by
  classical
  have ha : (curve A B).Nonsingular a 0 := nonsing h.hd (by rw [h.factor]; simp)
  have hb : (curve A B).Nonsingular b 0 := nonsing h.hd (by rw [h.factor]; simp)
  have hc : (curve A B).Nonsingular c 0 := nonsing h.hd (by rw [h.factor]; simp)
  refine ⟨{0, Point.some a 0 ha, Point.some b 0 hb, Point.some c 0 hc}, by simp, ?_⟩
  intro x hp
  have e := (h.values hp).symm
  rw [zero_pow (by decide : 2 ≠ 0)] at e
  simp only [mul_eq_zero, sub_eq_zero] at e
  rcases e with (rfl | rfl) | rfl <;> simp

private theorem Roots.finiteTwo (h : Roots A B a b c) :
    Finite {p : (curve A B).Point // (2 : ℕ) • p = 0} := by
  obtain ⟨T, h0, hT⟩ := h.exceptions
  change Finite ↥{p : (curve A B).Point | (2 : ℕ) • p = 0}
  apply Set.finite_coe_iff.mpr
  apply T.finite_toSet.subset
  rintro (_ | ⟨x, y, hp⟩) he
  · exact h0
  change (2 : ℕ) • Point.some x y hp = 0 at he
  rw [two_nsmul] at he
  have hn : y = (curve A B).negY x y := by
    by_contra hn
    rw [Point.add_of_Y_ne hn] at he
    exact Point.some_ne_zero _ he
  simp only [negY, curve, zero_mul, sub_zero] at hn
  have hy : y = 0 := by linear_combination hn / 2
  subst y
  exact hT _ _

private theorem sumNe {x u v : K} (hne : a ≠ b)
    (hu : x-a = u^2) (hv : x-b = v^2) : u + v ≠ 0 := by
  intro e
  apply hne
  linear_combination hv - hu + (v-u) * e

-- Express the derivative as the sum of the pairwise products of the three factors.
private theorem Roots.tangent (h : Roots A B a b c) {X r s t : K}
    (ha : X-a = (r+s)*(r+t)) (hb : X-b = (r+s)*(s+t))
    (hc : X-c = (r+t)*(s+t)) :
    3*X^2 + A = (r+s+t) * (2 * ((r+s)*(r+t)*(s+t))) := by
  calc
    _ = (X-a)*(X-b) + (X-a)*(X-c) + (X-b)*(X-c) := by
      rw [h.lin]
      linear_combination 2 * X * h.sum
    _ = _ := by rw [ha, hb, hc]; ring

private theorem Roots.half (h : Roots A B a b c) {x y r s t : K}
    (hp : (curve A B).Nonsingular x y)
    (hr : x-a = r^2) (hs : x-b = s^2) (ht : x-c = t^2) (hy : r*s*t = y) :
    ∃ q : (curve A B).Point, Point.some x y hp = (2 : ℕ) • q := by
  let X := x + r*s + r*t + s*t
  let Y := (r+s)*(r+t)*(s+t)
  have ha : X-a = (r+s)*(r+t) := by unfold X; linear_combination hr
  have hb : X-b = (r+s)*(s+t) := by unfold X; linear_combination hs
  have hc : X-c = (r+t)*(s+t) := by unfold X; linear_combination ht
  have hY : Y ≠ 0 := mul_ne_zero (mul_ne_zero (sumNe h.ab hr hs) (sumNe h.ac hr ht))
    (sumNe h.bc hs ht)
  have hQ : (curve A B).Nonsingular X Y := by
    apply nonsing h.hd
    rw [h.factor, ha, hb, hc]
    unfold Y
    ring
  have hn : Y ≠ (curve A B).negY X Y := by
    simp only [curve, negY, zero_mul, sub_zero]
    intro he
    apply hY
    linear_combination he / 2
  have hl : (curve A B).slope X X Y Y = r+s+t := by
    rw [slope_of_Y_ne rfl hn]
    simp only [curve, negY, mul_zero, zero_mul, add_zero, sub_zero, sub_neg_eq_add, ← two_mul]
    exact (div_eq_iff (mul_ne_zero (by norm_num) hY)).mpr (h.tangent ha hb hc)
  have hx : (curve A B).addX X X ((curve A B).slope X X Y Y) = x := by
    rw [hl]
    simp only [addX, curve, zero_mul, add_zero, sub_zero]
    unfold X
    linear_combination -hr - hs - ht - h.sum
  have hy' : (curve A B).addY X X Y ((curve A B).slope X X Y Y) = y := by
    rw [addY, negAddY, hx, hl]
    simp only [curve, negY, zero_mul, sub_zero]
    unfold X Y
    linear_combination hy
  refine ⟨Point.some X Y hQ, ?_⟩
  rw [two_nsmul, Point.add_of_Y_ne hn, Point.some.injEq]
  exact ⟨hx.symm, hy'.symm⟩

private theorem Roots.halfOfTwo (h : Roots A B a b c) {x y : K}
    (hp : (curve A B).Nonsingular x y) (hy : y ≠ 0)
    (ha : ∃ r : K, x-a = r^2) (hb : ∃ s : K, x-b = s^2) :
    ∃ q : (curve A B).Point, Point.some x y hp = (2 : ℕ) • q := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  have e := h.values hp
  rw [hr, hs, ← mul_pow] at e
  have hn : r*s ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), zero_mul] at e
    exact pow_ne_zero 2 hy e
  apply h.half (t := y / (r*s)) hp hr hs
  · rw [div_pow, eq_div_iff (pow_ne_zero 2 hn), e, mul_comm]
  · exact mul_div_cancel₀ _ hn

open Polynomial in
private theorem lineValue {e : K} (he : e^3 + A*e + B = 0) (x y l : K) :
    ((curve A B).addPolynomial x y l).eval e = (l*(e-x)+y)^2 := by
  rw [addPolynomial_eq]
  simp only [Cubic.toPoly, curve, eval_neg, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination -he

-- The addition polynomial treats secants and tangents together.
private theorem chord {x y z w e : K} (he : e^3 + A*e + B = 0)
    (hp : (curve A B).Nonsingular x y) (hq : (curve A B).Nonsingular z w)
    (hne : ¬(x = z ∧ y = (curve A B).negY z w))
    (hx : x-e ≠ 0) (hz : z-e ≠ 0)
    {k r s : K} (hr : x-e = k*r^2) (hs : z-e = k*s^2) :
    ∃ t : K, (curve A B).addX x z ((curve A B).slope x z y w) - e = t^2 := by
  let l := (curve A B).slope x z y w
  let X := (curve A B).addX x z l
  have h := congrArg (Polynomial.eval e) (addPolynomial_slope hp.1 hq.1 hne)
  rw [lineValue he] at h
  simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at h
  have hv : (l*(e-x)+y)^2 = (x-e)*(z-e)*(X-e) := by
    change (l*(e-x)+y)^2 = -((e-x)*(e-z)*(e-X)) at h
    rw [h]
    ring
  have hu : (x-e)*(z-e) = (k*r*s)^2 := by rw [hr, hs]; ring
  have hn : (k*r*s)^2 ≠ 0 := by rw [← hu]; exact mul_ne_zero hx hz
  refine ⟨(l*(e-x)+y) / (k*r*s), ?_⟩
  change X-e = _
  rw [div_pow, eq_div_iff hn, hv, hu, mul_comm]

-- Work with sums, so that the final representatives are negatives of the
-- selected points, translated by the four exceptional points.
private theorem Roots.sumClass (h : Roots A B a b c)
    {T : Finset (curve A B).Point} (h0 : 0 ∈ T)
    (hT : ∀ x : K, ∀ hp : (curve A B).Nonsingular x 0, Point.some x 0 hp ∈ T)
    {x y z w : K} (hp : (curve A B).Nonsingular x y) (hq : (curve A B).Nonsingular z w)
    (hy : y ≠ 0) (hw : w ≠ 0)
    {k m r s u v : K} (hr : x-a = k*r^2) (hs : z-a = k*s^2)
    (hu : x-b = m*u^2) (hv : z-b = m*v^2) :
    ∃ t ∈ T, ∃ q : (curve A B).Point,
      Point.some x y hp + Point.some z w hq = t + (2 : ℕ) • q := by
  by_cases he : x = z ∧ y = (curve A B).negY z w
  · exact ⟨0, h0, 0, by rw [Point.add_of_Y_eq he.1 he.2, smul_zero, add_zero]⟩
  have h1 := pow_ne_zero 2 hy
  have h2 := pow_ne_zero 2 hw
  rw [h.values hp, mul_ne_zero_iff, mul_ne_zero_iff] at h1
  rw [h.values hq, mul_ne_zero_iff, mul_ne_zero_iff] at h2
  have ha := chord (e := a) (by rw [h.factor]; simp) hp hq he h1.1.1 h2.1.1 hr hs
  have hb := chord (e := b) (by rw [h.factor]; simp) hp hq he h1.1.2 h2.1.2 hu hv
  have aux (X Y : K) (H : (curve A B).Nonsingular X Y)
      (h₁ : ∃ r : K, X-a = r^2) (h₂ : ∃ s : K, X-b = s^2) :
      ∃ t ∈ T, ∃ q : (curve A B).Point, Point.some X Y H = t + (2 : ℕ) • q := by
    by_cases hY : Y = 0
    · subst Y
      exact ⟨_, hT X H, 0, by rw [smul_zero, add_zero]⟩
    obtain ⟨q, hq⟩ := h.halfOfTwo H hY h₁ h₂
    exact ⟨0, h0, q, by rw [zero_add, hq]⟩
  rw [Point.add_some he]
  exact aux _ _ _ ha hb

private theorem Roots.cover (h : Roots A B a b c) : Covers (curve A B).Point := by
  classical
  obtain ⟨T, h0, hT⟩ := h.exceptions
  obtain ⟨S, hS⟩ := h.goodPair
  obtain ⟨C, hC⟩ := squareCover S
  let D := {p : K × K // (curve A B).Nonsingular p.1 p.2 ∧ p.2 ≠ 0}
  let P (p : D) := Point.some p.val.1 p.val.2 p.property.1
  have key (p : D) : ∃ k m : ↥C, ∃ r s : K,
      p.val.1-a = k.val*r^2 ∧ p.val.1-b = m.val*s^2 := by
    obtain ⟨ha, hb⟩ := hS _ _ p.property.1 p.property.2
    obtain ⟨k, hk, r, hr⟩ := hC _ ha
    obtain ⟨m, hm, s, hs⟩ := hC _ hb
    exact ⟨⟨k, hk⟩, ⟨m, hm⟩, r, s, hr, hs⟩
  choose k m r s hr hs using key
  obtain ⟨U, hU⟩ := representatives (fun p => (k p, m p))
  let g (v : D × (curve A B).Point) := -P v.1 + v.2
  refine ⟨T ∪ (U ×ˢ T).image g, ?_⟩
  rintro (_ | ⟨x, y, hp⟩)
  · refine ⟨0, Finset.mem_union_left _ h0, 0, ?_⟩
    change (0 : (curve A B).Point) = _
    rw [smul_zero, add_zero]
  by_cases hy : y = 0
  · subst y
    exact ⟨_, Finset.mem_union_left _ (hT x hp), 0, by rw [smul_zero, add_zero]⟩
  let p : D := ⟨(x,y), hp, hy⟩
  obtain ⟨z, hz, he⟩ := hU p
  have hk : k z = k p := (congrArg Prod.fst he).symm
  have hm : m z = m p := (congrArg Prod.snd he).symm
  have ha := hr z
  have hb := hs z
  rw [hk] at ha
  rw [hm] at hb
  obtain ⟨t, ht, q, hq⟩ := h.sumClass h0 hT p.property.1 z.property.1 p.property.2
    z.property.2 (hr p) ha (hs p) hb
  refine ⟨g (z,t), Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(z,t), Finset.mem_product.mpr ⟨hz, ht⟩, rfl⟩), q, ?_⟩
  change P p + P z = t + (2 : ℕ) • q at hq
  change P p = -P z + t + (2 : ℕ) • q
  rw [add_assoc, ← hq]
  abel

end Geometry

section Splitting

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

private theorem splitOver (A B : K) (hd : disc A B ≠ 0)
    (L : Type) [Field L] [Algebra K L] [NumberField L] [IsGalois K L]
    (hs : (((⟨1, 0, A, B⟩ : Cubic K).toPoly).map (algebraMap K L)).Splits) :
    Covers (curve A B).Point := by
  classical
  let f : Cubic K := ⟨1, 0, A, B⟩
  let j := algebraMap K L
  have h1 : f.a ≠ 0 := one_ne_zero
  have hd' : f.discr ≠ 0 := by
    have he : f.discr = -disc A B := by
      unfold f Cubic.discr disc
      ring
    rw [he]
    exact neg_ne_zero.mpr hd
  obtain ⟨a, b, c, hr⟩ := (Cubic.splits_iff_roots_eq_three (φ := j) h1).mp hs
  obtain ⟨hab, hac, hbc⟩ := (Cubic.discr_ne_zero_iff_roots_ne h1 hr).mp hd'
  have hs' : Roots (j A) (j B) a b c := by
    refine ⟨?_, ?_, ?_, ?_, hab, hac, hbc⟩
    · have e : disc (j A) (j B) = j (disc A B) := by
        simp only [disc, map_add, map_mul, map_pow, map_ofNat]
      rw [e]
      exact (map_ne_zero j).mpr hd
    · have h := Cubic.b_eq_three_roots h1 hr
      change j 0 = j 1 * -(a+b+c) at h
      rw [map_zero, map_one, one_mul] at h
      exact neg_eq_zero.mp h.symm
    · simpa only [f, map_one, one_mul] using Cubic.c_eq_three_roots h1 hr
    · simpa only [f, map_one, one_mul] using Cubic.d_eq_three_roots h1 hr
  have hw : (curve A B).baseChange L = curve (j A) (j B) := by
    simp [curve, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, j]
  apply descendCurve (L := L) (curve A B)
  · rw [hw]
    exact hs'.finiteTwo
  · rw [hw]
    exact hs'.cover

theorem weak (A B : K) (hd : disc A B ≠ 0) :
    ∃ S : Finset (curve A B).Point, ∀ p : (curve A B).Point,
      ∃ r ∈ S, ∃ q : (curve A B).Point, p = r + (2 : ℕ) • q := by
  let f := (⟨1, 0, A, B⟩ : Cubic K).toPoly
  let L := f.SplittingField
  letI : NumberField L := NumberField.of_module_finite K L
  -- In characteristic zero the finite normal extension is separable.
  letI : IsGalois K L := ⟨⟩
  exact splitOver A B hd L (Polynomial.SplittingField.splits f)

end Splitting

end
end LangDoubling

theorem OMA.solution :
    OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R1.H1 := by
  intro K _ _ _ A B hd
  exact LangDoubling.weak A B hd
