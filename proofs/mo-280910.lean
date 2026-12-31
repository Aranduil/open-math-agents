import OMAStatements.S_mo_280910
import Mathlib

-- Problem: mo-280910
-- Upstream: https://mathoverflow.net/questions/280910
-- Credit: @huurou

/-!
種数2の曲線`C : v² = f(t)`から`E : y² = x³ - x`と`E' : y² = x³ + x + 1`への非定数写像
`φ`、`φ'`(次数`n`、`n'`)が同時に存在しないことの証明

1. 5と19のFrobeniusの跡が`E`と`E'`で1だけ異なるので、ねじれ点からGalois加群への同変な準同型の像は
   0でしか交わらない
2. 引き戻し`α : E[n] → Pic⁰(C)`と`β : E'[n'] → Pic⁰(C)`の像が作る群の位数は、種数2の因子類
   `[z - x]`の数え上げから`2nn'`以下になる
3. 核の位数はKummer理論で`n`と`n'`を割るので、どちらかの核の位数は次数に等しく、写像は不分岐になる
4. 種数2から種数1への写像は必ず分岐するので矛盾する
-/

open Polynomial

namespace G2

noncomputable section

/-! ## 場所と付値 (M1) -/

section Places

variable (k K : Type) [Field k] [Field K] [Algebra k K]

/-- `K`は`k`上の1変数関数体 -/
class FF : Prop where
  exists_trans : ∃ t : K, Transcendental k t ∧
    FiniteDimensional (IntermediateField.adjoin k {t}) K

/-- `k`を含む`K`の自明でない付値環 -/
structure Pl where
  O : ValuationSubring K
  const_mem : ∀ c : k, algebraMap k K c ∈ O
  ne_top : O ≠ ⊤

variable {k K}

theorem Pl.ext' {x x' : Pl k K} (h : x.O = x'.O) : x = x' := by
  cases x; cases x'; cases h; rfl

/-- `v`が場所`x`の正規化された付値であること 値`v 0`は0と約束する -/
structure IsOrd (x : Pl k K) (v : K → ℤ) : Prop where
  zero : v 0 = 0
  mul : ∀ g h : K, g ≠ 0 → h ≠ 0 → v (g * h) = v g + v h
  unif : ∃ u : K, u ≠ 0 ∧ v u = 1
  mem : ∀ h : K, h ≠ 0 → (h ∈ x.O ↔ 0 ≤ v h)

open Classical in
/-- 正規化された付値 -/
def ord (x : Pl k K) : K → ℤ :=
  if h : ∃ v, IsOrd x v then h.choose else 0

variable [CharZero k] [IsAlgClosed k] [FF k K]

/-- 付値環の上で整な元は付値環に入る -/
theorem m1a_mem_of_integral {K : Type} [Field K] (O : ValuationSubring K) {R : Type} [CommRing R]
    [Algebra R K] (hR : ∀ r : R, algebraMap R K r ∈ O) {b : K} (hb : IsIntegral R b) : b ∈ O := by
  let f : R →+* O := (algebraMap R K).codRestrict O hR
  have h1 : IsIntegral O b :=
    IsIntegral.map_of_comp_eq f (RingHom.id K) (by ext r; rfl) hb
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 h1
  rw [← hy]; exact y.2

open IntermediateField.algebraAdjoinAdjoin in
omit [CharZero k] [IsAlgClosed k] in
theorem m1a_finite_adjoin (h : K) (hh : Transcendental k h) :
    FiniteDimensional (IntermediateField.adjoin k {h}) K := by
  obtain ⟨t, ht, hf⟩ := FF.exists_trans (k := k) (K := K)
  have hess : Algebra.EssFiniteType k K := by
    have h1 : Algebra.EssFiniteType k (IntermediateField.adjoin k {t}) :=
      IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton t))
    exact Algebra.EssFiniteType.comp k (IntermediateField.adjoin k {t}) K
  have h1 : Algebra.trdeg k K = 1 := by
    have h2 : IsTranscendenceBasis k (fun _ : Unit => t) := by
      rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
      refine ⟨algebraicIndependent_unique_type_iff.2 ht, ?_⟩
      rw [Set.range_const]
      exact Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k {t}) _
    simpa using h2.cardinalMk_eq_trdeg.symm
  have hb : IsTranscendenceBasis k (fun _ : Unit => h) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      (algebraicIndependent_unique_type_iff.2 hh) (by simp [h1])
  have h2 := hb.isAlgebraic_field
  rw [Set.range_const] at h2
  have h3 : Algebra.EssFiniteType (IntermediateField.adjoin k {h}) K :=
    Algebra.EssFiniteType.of_comp k _ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

open IntermediateField.algebraAdjoinAdjoin in
omit [IsAlgClosed k] in
/-- `h`を含む場所をすべて素イデアルとして見るためのDedekind整域 -/
theorem m1a_exists_dedekind (h : K) (hh : Transcendental k h) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDedekindDomain B) (_ : Algebra B K)
      (_ : IsFractionRing B K), (∃ b : B, algebraMap B K b = h) ∧
      ∀ x : Pl k K, h ∈ x.O → ∀ b : B, algebraMap B K b ∈ x.O := by
  have hf := m1a_finite_adjoin h hh
  have : CharZero (IntermediateField.adjoin k {h}) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have hP : IsPrincipalIdealRing (Algebra.adjoin k {h}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective (aeval (R := k) h).rangeRestrict
      (aeval (R := k) h).rangeRestrict_surjective
  have hD := integralClosure.isDedekindDomain (Algebra.adjoin k {h})
    (IntermediateField.adjoin k {h}) K
  have hF := integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {h})
    (IntermediateField.adjoin k {h}) K
  refine ⟨integralClosure (Algebra.adjoin k {h}) K, inferInstance, hD,
    inferInstance, hF, ⟨algebraMap (Algebra.adjoin k {h}) _
      ⟨h, Algebra.self_mem_adjoin_singleton k h⟩, rfl⟩, fun x hx b => ?_⟩
  refine m1a_mem_of_integral x.O (R := Algebra.adjoin k {h}) (fun r => ?_) b.2
  obtain ⟨r, hr⟩ := r
  change r ∈ x.O
  induction hr using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hx
  | algebraMap c => exact x.const_mem c
  | add _ _ _ _ h1 h2 => exact x.O.add_mem _ _ h1 h2
  | mul _ _ _ _ h1 h2 => exact x.O.mul_mem _ _ h1 h2

open IsDedekindDomain in
omit [CharZero k] [IsAlgClosed k] [FF k K] in
/-- `B`を含む場所は`B`の素イデアルでの局所化になる -/
theorem m1a_exists_prime {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B K]
    [IsFractionRing B K] (x : Pl k K) (hB : ∀ b : B, algebraMap B K b ∈ x.O) :
    ∃ v : HeightOneSpectrum B, (v.valuation K).valuationSubring = x.O := by
  let f : B →+* x.O := (algebraMap B K).codRestrict x.O hB
  let p : Ideal B := (IsLocalRing.maximalIdeal x.O).comap f
  have hu : ∀ b : B, b ∉ p → (algebraMap B K b)⁻¹ ∈ x.O := by
    intro b hb
    have h1 : IsUnit (f b) := by
      by_contra h2
      exact hb ((IsLocalRing.mem_maximalIdeal _).2 h2)
    obtain ⟨u, hu⟩ := h1
    have h2 : ((u⁻¹ : (x.O)ˣ) : x.O).1 = (algebraMap B K b)⁻¹ := by
      have h3 : (algebraMap B K b) * ((u⁻¹ : (x.O)ˣ) : x.O).1 = 1 := by
        have := congrArg Subtype.val u.mul_inv
        rw [hu] at this
        exact this
      exact eq_inv_of_mul_eq_one_right h3
    rw [← h2]; exact Subtype.property _
  have hp : p ≠ ⊥ := by
    intro h0
    refine x.ne_top (top_unique fun g _ => ?_)
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) g
    rw [div_eq_mul_inv]
    refine x.O.mul_mem _ _ (hB a) (hu b ?_)
    rw [h0, Ideal.mem_bot]
    exact nonZeroDivisors.ne_zero hb
  let v : HeightOneSpectrum B := ⟨p, inferInstance, hp⟩
  refine ⟨v, ?_⟩
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ x.ne_top
  rintro _ ⟨a, s, hs, rfl⟩
  exact x.O.mul_mem _ _ (hB a) (hu s hs)
omit [IsAlgClosed k] in
/-- 任意の場所はあるDedekind整域の素イデアルから来る -/
theorem m1a_exists_valuation (x : Pl k K) : ∃ v : Valuation K (WithZero (Multiplicative ℤ)),
    Function.Surjective v ∧ v.valuationSubring = x.O := by
  obtain ⟨t, ht, -⟩ := FF.exists_trans (k := k) (K := K)
  obtain ⟨s, hs, hsx⟩ : ∃ s : K, Transcendental k s ∧ s ∈ x.O := by
    rcases x.O.mem_or_inv_mem t with h | h
    · exact ⟨t, ht, h⟩
    · exact ⟨t⁻¹, fun h' => ht (by simpa using h'.inv), h⟩
  obtain ⟨B, _, _, _, _, -, hB⟩ := m1a_exists_dedekind s hs
  obtain ⟨v, hv⟩ := m1a_exists_prime x (hB x hsx)
  exact ⟨v.valuation K, v.valuation_surjective K, hv⟩

theorem isOrd (x : Pl k K) : IsOrd x (ord x) := by
  have h : ∃ v, IsOrd x v := by
    obtain ⟨v, hs, hv⟩ := m1a_exists_valuation x
    refine ⟨fun g => -WithZero.log (v g), by simp, fun g h hg hh => ?_, ?_, fun h hh => ?_⟩
    · rw [map_mul, WithZero.log_mul ((v.ne_zero_iff).2 hg) ((v.ne_zero_iff).2 hh)]; ring
    · obtain ⟨u, hu⟩ := hs (WithZero.exp (-1))
      refine ⟨u, fun h0 => ?_, by simp [hu]⟩
      rw [h0, map_zero] at hu
      exact WithZero.exp_ne_zero hu.symm
    · rw [← hv, Valuation.mem_valuationSubring_iff, neg_nonneg,
        WithZero.log_le_iff_le_exp ((v.ne_zero_iff).2 hh), WithZero.exp_zero]
  unfold ord
  rw [dif_pos h]
  exact h.choose_spec

theorem m1a_ord_one (x : Pl k K) : ord x (1 : K) = 0 := by
  have := (isOrd x).mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this; omega

theorem m1a_ord_inv (x : Pl k K) (h : K) : ord x h⁻¹ = -ord x h := by
  by_cases hh : h = 0
  · simp [hh, (isOrd x).zero]
  have := (isOrd x).mul h h⁻¹ hh (inv_ne_zero hh)
  rw [mul_inv_cancel₀ hh, m1a_ord_one] at this; omega

theorem m1a_ord_div (x : Pl k K) (g h : K) (hg : g ≠ 0) (hh : h ≠ 0) :
    ord x (g / h) = ord x g - ord x h := by
  rw [div_eq_mul_inv, (isOrd x).mul g _ hg (inv_ne_zero hh), m1a_ord_inv]; ring

theorem m1a_ord_pow (x : Pl k K) (h : K) (hh : h ≠ 0) (n : ℕ) : ord x (h ^ n) = n * ord x h := by
  induction n with
  | zero => simp [m1a_ord_one]
  | succ n ih => rw [pow_succ, (isOrd x).mul _ _ (pow_ne_zero n hh) hh, ih]; push_cast; ring

theorem m1a_ord_zpow (x : Pl k K) (h : K) (hh : h ≠ 0) (n : ℤ) : ord x (h ^ n) = n * ord x h := by
  cases n with
  | ofNat n => simpa using m1a_ord_pow x h hh n
  | negSucc n =>
    rw [zpow_negSucc, m1a_ord_inv, m1a_ord_pow x h hh, Int.negSucc_eq]; push_cast; ring

theorem m1a_ord_prod (x : Pl k K) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    ord x (∏ i ∈ s, f i) = ∑ i ∈ s, ord x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [m1a_ord_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, (isOrd x).mul _ _ (hf a (by simp))
      (Finset.prod_ne_zero_iff.2 fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]

theorem m1a_ord_const (x : Pl k K) (c : k) : ord x (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · simp [hc, (isOrd x).zero]
  have h0 : algebraMap k K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have h1 := ((isOrd x).mem _ h0).1 (x.const_mem c)
  have h2 := ((isOrd x).mem _ (inv_ne_zero h0)).1 (by rw [← map_inv₀]; exact x.const_mem _)
  rw [m1a_ord_inv] at h2; omega

theorem m1a_ord_neg (x : Pl k K) (h : K) : ord x (-h) = ord x h := by
  by_cases hh : h = 0
  · simp [hh]
  have h1 : (-h) = algebraMap k K (-1) * h := by simp
  rw [h1, (isOrd x).mul _ _ (by simp) hh, m1a_ord_const, zero_add]

theorem m1a_ord_add_ge (x : Pl k K) (g h : K) (n : ℤ) (hg : g = 0 ∨ n ≤ ord x g)
    (hh : h = 0 ∨ n ≤ ord x h) : g + h = 0 ∨ n ≤ ord x (g + h) := by
  by_cases h0 : g + h = 0
  · exact Or.inl h0
  right
  obtain ⟨u, hu0, hu⟩ := (isOrd x).unif
  have key : ∀ f : K, f = 0 ∨ n ≤ ord x f → f / u ^ n ∈ x.O := by
    rintro f (rfl | hf)
    · simp
    · by_cases hf0 : f = 0
      · simp [hf0]
      rw [(isOrd x).mem _ (div_ne_zero hf0 (zpow_ne_zero _ hu0)),
        m1a_ord_div x _ _ hf0 (zpow_ne_zero _ hu0), m1a_ord_zpow x u hu0, hu]
      omega
  have h1 := x.O.add_mem _ _ (key g hg) (key h hh)
  rw [← add_div, (isOrd x).mem _ (div_ne_zero h0 (zpow_ne_zero _ hu0)),
    m1a_ord_div x _ _ h0 (zpow_ne_zero _ hu0), m1a_ord_zpow x u hu0, hu] at h1
  omega

theorem m1a_ord_add_eq (x : Pl k K) (g h : K) (hg : g ≠ 0) (hh : h = 0 ∨ ord x g < ord x h) :
    g + h ≠ 0 ∧ ord x (g + h) = ord x g := by
  have h0 : g + h ≠ 0 := by
    intro h0
    rcases hh with hh | hh
    · rw [hh, add_zero] at h0; exact hg h0
    · rw [eq_neg_of_add_eq_zero_left h0, m1a_ord_neg] at hh; omega
  refine ⟨h0, ?_⟩
  have h1 := m1a_ord_add_ge x g h (ord x g) (Or.inr le_rfl) (hh.imp_right le_of_lt)
  have h2 := m1a_ord_add_ge x (g + h) (-h) (ord x g + 1) 
  by_contra h3
  rcases h2 (Or.inr (by have := h1.resolve_left h0; omega))
    (hh.imp (by simp) (by rw [m1a_ord_neg]; omega)) with h4 | h4
  · rw [add_neg_cancel_right] at h4; exact hg h4
  · rw [add_neg_cancel_right] at h4; omega

/-- 零点を持つことは、極大イデアルに入ることと同じ -/
theorem m1a_ord_pos_iff (x : Pl k K) (h : K) (hh : h ≠ 0) : 0 < ord x h ↔ h⁻¹ ∉ x.O := by
  rw [(isOrd x).mem _ (inv_ne_zero hh), m1a_ord_inv]; omega

theorem m1a_finite_pos (h : K) (hh : Transcendental k h) : {x : Pl k K | 0 < ord x h}.Finite := by
  obtain ⟨B, _, _, _, _, ⟨b, hb⟩, hB⟩ := m1a_exists_dedekind h hh
  have hh0 : h ≠ 0 := fun h0 => hh (by rw [h0]; exact isAlgebraic_zero)
  have hb0 : b ≠ 0 := by rintro rfl; exact hh0 (by simpa using hb.symm)
  have hfin := (Ideal.finite_factors (R := B) (I := Ideal.span {b}) (by simpa using hb0)).image
    fun v => (v.valuation K).valuationSubring
  refine (hfin.preimage (f := fun x : Pl k K => x.O) (fun a _ c _ hac => Pl.ext' hac)).subset
    fun x hx => ?_
  have hx' : 0 < ord x h := hx
  have hxO : h ∈ x.O := ((isOrd x).mem h hh0).2 hx'.le
  obtain ⟨v, hv⟩ := m1a_exists_prime x (hB x hxO)
  refine ⟨v, ?_, hv⟩
  change v.asIdeal ∣ Ideal.span {b}
  rw [m1a_ord_pos_iff x h hh0, ← hv, Valuation.mem_valuationSubring_iff, map_inv₀, not_le,
    one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh0)), ← hb] at hx'
  exact (v.valuation_lt_one_iff_dvd b).1 hx'

omit [CharZero k] [FF k K] in
/-- `k`上代数的な元は定数 -/
theorem m1a_const_of_algebraic (h : K) (hh : ¬ Transcendental k h) :
    ∃ c : k, algebraMap k K c = h := by
  have h1 : IsIntegral k h := isAlgebraic_iff_isIntegral.1 (not_not.1 hh)
  have h2 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h1)
  exact minpoly.mem_range_of_degree_eq_one k h h2

theorem m1a_ord_of_not_mem (x : Pl k K) (h : K) (hh : h ∉ x.O) : ord x h < 0 := by
  have h0 : h ≠ 0 := by rintro rfl; exact hh x.O.zero_mem
  rw [(isOrd x).mem h h0] at hh; omega

omit [CharZero k] [IsAlgClosed k] in
/-- 場所は、有限次拡大になる部分体を含まない -/
theorem m1a_exists_nonunit (x : Pl k K) (h : K) (hh : Transcendental k h) (hx : h ∈ x.O) :
    ∃ f : k[X], f ≠ 0 ∧ (aeval h f)⁻¹ ∉ x.O := by
  by_contra! hc
  have hf := m1a_finite_adjoin h hh
  have hp : ∀ f : k[X], aeval h f ∈ x.O := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact x.O.add_mem _ _ hp hq
    | monomial n a =>
      rw [aeval_monomial]; exact x.O.mul_mem _ _ (x.const_mem a) (pow_mem hx n)
  refine x.ne_top (top_unique fun g _ => ?_)
  refine m1a_mem_of_integral x.O (R := IntermediateField.adjoin k {h}) (fun r => ?_)
    (Algebra.IsIntegral.isIntegral g)
  obtain ⟨r, hr⟩ := r
  change r ∈ x.O
  obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k r).1 hr
  rw [div_eq_mul_inv]
  by_cases hb : b = 0
  · simp [hb]
  · exact x.O.mul_mem _ _ (hp a) (hc b hb)

/-- 剰余体は`k`に等しい -/
theorem exists_res (x : Pl k K) (h : K) (hh : h ∈ x.O) :
    ∃! c : k, h = algebraMap k K c ∨ 0 < ord x (h - algebraMap k K c) := by
  have hex : ∃ c : k, h = algebraMap k K c ∨ 0 < ord x (h - algebraMap k K c) := by
    by_cases ht : Transcendental k h
    · obtain ⟨f, hf, hfx⟩ := m1a_exists_nonunit x h ht hh
      by_contra! hc
      apply hfx
      have hs := IsAlgClosed.splits f
      rw [hs.eq_prod_roots, map_mul, aeval_C, map_multiset_prod, mul_inv, ← map_inv₀]
      refine x.O.mul_mem _ _ (x.const_mem _) ?_
      rw [Multiset.map_map]
      generalize f.roots = s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, mul_inv]
        refine x.O.mul_mem _ _ ?_ ih
        have h1 := hc a
        have h2 : h - algebraMap k K a ≠ 0 := sub_ne_zero.2 h1.1
        simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
        rw [(isOrd x).mem _ (inv_ne_zero h2), m1a_ord_inv]
        omega
    · obtain ⟨c, hc⟩ := m1a_const_of_algebraic h ht
      exact ⟨c, Or.inl hc.symm⟩
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, hc, fun d hd => ?_⟩
  by_contra hne
  have h1 := m1a_ord_add_ge x (h - algebraMap k K d) (-(h - algebraMap k K c)) 1
    (hd.imp sub_eq_zero.2 (by omega))
    (hc.imp (fun h => neg_eq_zero.2 (sub_eq_zero.2 h)) (by rw [m1a_ord_neg]; omega))
  have h2 : h - algebraMap k K d + -(h - algebraMap k K c) = algebraMap k K (c - d) := by
    rw [map_sub]; ring
  rw [h2, m1a_ord_const, _root_.map_eq_zero, sub_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact hne h1.symm
  · omega

theorem finite_ord (h : K) (hh : h ≠ 0) : {x : Pl k K | ord x h ≠ 0}.Finite := by
  by_cases ht : Transcendental k h
  · have ht' : Transcendental k h⁻¹ := fun h' => ht (by simpa using h'.inv)
    refine ((m1a_finite_pos h ht).union (m1a_finite_pos h⁻¹ ht')).subset fun x hx => ?_
    have hx' : ord x h ≠ 0 := hx
    simp only [Set.mem_union, Set.mem_ofPred_eq, m1a_ord_inv]
    omega
  · obtain ⟨c, rfl⟩ := m1a_const_of_algebraic h ht
    simp [m1a_ord_const]

/-- 定数でない元はどこかに極を持つ -/
theorem exists_pole (h : K) (hh : Transcendental k h) : ∃ x : Pl k K, ord x h < 0 := by
  have hI : IsIntegrallyClosedIn (integralClosure k K).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure k K) K)
  have hR : h ∉ (integralClosure k K).toSubring := fun h' =>
    hh (isAlgebraic_iff_isIntegral.2 h')
  obtain ⟨V, hV, hVh⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hR
  refine ⟨⟨V, fun c => hV ((integralClosure k K).algebraMap_mem c), ?_⟩,
    m1a_ord_of_not_mem _ h hVh⟩
  rintro rfl; exact hVh trivial

/-- 定数でない元の上では有限次拡大になる -/
theorem finite_adjoin (h : K) (hh : Transcendental k h) :
    FiniteDimensional (IntermediateField.adjoin k {h}) K := m1a_finite_adjoin h hh

theorem m1a_exists_not_mem (x y : Pl k K) (hxy : x ≠ y) :
    ∃ a : K, a ≠ 0 ∧ 0 ≤ ord x a ∧ ord y a < 0 := by
  by_contra! hc
  have hunit : ∀ a : K, a ≠ 0 → ord x a = 0 → ord y a = 0 := fun a ha h0 => by
    have h1 := hc a ha h0.ge
    have h2 := hc a⁻¹ (inv_ne_zero ha) (by rw [m1a_ord_inv]; omega)
    rw [m1a_ord_inv] at h2; omega
  obtain ⟨u, hu0, hu⟩ := (isOrd x).unif
  obtain ⟨w, hw0, hw⟩ := (isOrd y).unif
  have key : ∀ g : K, g ≠ 0 → ord y g = ord x g * ord y u := fun g hg => by
    have h1 := hunit (g / u ^ ord x g) (div_ne_zero hg (zpow_ne_zero _ hu0)) (by
      rw [m1a_ord_div x _ _ hg (zpow_ne_zero _ hu0), m1a_ord_zpow x u hu0, hu]; ring)
    rw [m1a_ord_div y _ _ hg (zpow_ne_zero _ hu0), m1a_ord_zpow y u hu0] at h1
    omega
  have h1 : ord y u = 1 := Int.eq_one_of_dvd_one (hc u hu0 (by omega))
    ⟨ord x w, by rw [← hw, key w hw0]; ring⟩
  refine hxy (Pl.ext' (ValuationSubring.ext _ _ fun g => ?_))
  by_cases hg : g = 0
  · simp [hg]
  · rw [(isOrd x).mem g hg, (isOrd y).mem g hg, key g hg, h1, mul_one]

theorem m1a_exists_sep_two (x y : Pl k K) (hxy : x ≠ y) :
    ∃ c : K, c ≠ 0 ∧ ord x c < 0 ∧ 0 < ord y c := by
  obtain ⟨a, ha, hax, hay⟩ := m1a_exists_not_mem x y hxy
  obtain ⟨b, hb, hby, hbx⟩ := m1a_exists_not_mem y x hxy.symm
  refine ⟨b / a, div_ne_zero hb ha, ?_, ?_⟩
  · rw [m1a_ord_div x _ _ hb ha]; omega
  · rw [m1a_ord_div y _ _ hb ha]; omega

theorem m1a_exists_bound (S : Finset (Pl k K)) (c : K) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ y ∈ S, 0 < m + ord y c := by
  refine ⟨S.sup (fun y => (ord y c).natAbs) + 2, by omega, fun y hy => ?_⟩
  have := Finset.le_sup (f := fun y => (ord y c).natAbs) hy
  omega

/-- 1つの場所で極、残りの場所で零点を持つ元 -/
theorem m1a_exists_sep (x : Pl k K) (S : Finset (Pl k K)) (hS : x ∉ S) :
    ∃ z : K, z ≠ 0 ∧ ord x z < 0 ∧ ∀ y ∈ S, 0 < ord y z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu0, hu⟩ := (isOrd x).unif
    exact ⟨u⁻¹, inv_ne_zero hu0, by rw [m1a_ord_inv]; omega, by simp⟩
  | insert y₀ S hy₀ ih =>
    obtain ⟨z, hz0, hzx, hzS⟩ := ih fun h => hS (Finset.mem_insert_of_mem h)
    obtain ⟨c, hc0, hcx, hcy⟩ := m1a_exists_sep_two x y₀ fun h => hS (by simp [h])
    obtain ⟨m, hm, hmS⟩ := m1a_exists_bound S c
    have hzm := pow_ne_zero m hz0
    have hneg : ∀ y : Pl k K, ord y z < 0 → (m : ℤ) * ord y z < 0 := fun y h =>
      mul_neg_of_pos_of_neg (by omega) h
    have hge : ∀ y ∈ S, (m : ℤ) ≤ m * ord y z := fun y h =>
      le_mul_of_one_le_right (by omega) (hzS y h)
    by_cases h0 : 0 ≤ ord y₀ z
    · refine ⟨z ^ m * c, mul_ne_zero hzm hc0, ?_, fun y hy => ?_⟩
      · rw [(isOrd x).mul _ _ hzm hc0, m1a_ord_pow x z hz0]
        have := hneg x hzx; omega
      · rw [(isOrd y).mul _ _ hzm hc0, m1a_ord_pow y z hz0]
        rcases Finset.mem_insert.1 hy with rfl | hy
        · have : 0 ≤ (m : ℤ) * ord y z := mul_nonneg (by omega) h0
          omega
        · have := hge y hy; have := hmS y hy; omega
    · -- `z ^ m / (z ^ m + 1)`は`x`と`y₀`で単数、`S`では高い位数の零点を持つ
      have hpole : ∀ y : Pl k K, ord y z < 0 →
          z ^ m + 1 ≠ 0 ∧ ord y (z ^ m + 1) = ord y (z ^ m) := fun y hy =>
        m1a_ord_add_eq y _ _ hzm (Or.inr (by
          rw [m1a_ord_one, m1a_ord_pow y z hz0]; exact hneg y hy))
      have hne := (hpole x hzx).1
      have hord : ∀ y : Pl k K, ord y (z ^ m / (z ^ m + 1) * c) =
          ord y (z ^ m) - ord y (z ^ m + 1) + ord y c := fun y => by
        rw [(isOrd y).mul _ _ (div_ne_zero hzm hne) hc0, m1a_ord_div y _ _ hzm hne]
      refine ⟨z ^ m / (z ^ m + 1) * c, mul_ne_zero (div_ne_zero hzm hne) hc0, ?_, fun y hy => ?_⟩
      · rw [hord, (hpole x hzx).2]; omega
      · rw [hord]
        rcases Finset.mem_insert.1 hy with rfl | hy
        · rw [(hpole y (by omega)).2]; omega
        · have h1 := (m1a_ord_add_eq y 1 (z ^ m) one_ne_zero (Or.inr (by
            rw [m1a_ord_one, m1a_ord_pow y z hz0]; have := hge y hy; omega))).2
          rw [add_comm, m1a_ord_one] at h1
          rw [h1, m1a_ord_pow y z hz0]
          have := hge y hy; have := hmS y hy; omega

/-- 1つの場所で位数1、残りの場所で位数0の元 -/
theorem m1a_exists_single (x : Pl k K) (S : Finset (Pl k K)) (hS : x ∉ S) :
    ∃ e : K, e ≠ 0 ∧ ord x e = 1 ∧ ∀ y ∈ S, ord y e = 0 := by
  obtain ⟨z, hz0, hzx, hzS⟩ := m1a_exists_sep x S hS
  obtain ⟨u, hu0, hu⟩ := (isOrd x).unif
  obtain ⟨N, hN, hNS⟩ := m1a_exists_bound S u
  have hzN := pow_ne_zero N hz0
  have huz := mul_ne_zero hu0 hzN
  have hle : (N : ℤ) * ord x z ≤ -N := by nlinarith
  have h1 := m1a_ord_add_eq x z 1 hz0 (Or.inr (by rw [m1a_ord_one]; exact hzx))
  have h2 := m1a_ord_add_eq x (u * z ^ N) 1 huz (Or.inr (by
    rw [m1a_ord_one, (isOrd x).mul _ _ hu0 hzN, m1a_ord_pow x z hz0, hu]; omega))
  have h1N := pow_ne_zero N h1.1
  refine ⟨(u * z ^ N + 1) / (z + 1) ^ N, div_ne_zero h2.1 h1N, ?_, fun y hy => ?_⟩
  · rw [m1a_ord_div x _ _ h2.1 h1N, h2.2, m1a_ord_pow x _ h1.1, h1.2,
      (isOrd x).mul _ _ hu0 hzN, m1a_ord_pow x z hz0, hu]; ring
  · have h3 := (m1a_ord_add_eq y 1 z one_ne_zero (Or.inr (by
      rw [m1a_ord_one]; exact hzS y hy))).2
    have h4 := (m1a_ord_add_eq y 1 (u * z ^ N) one_ne_zero (Or.inr (by
      rw [m1a_ord_one, (isOrd y).mul _ _ hu0 hzN, m1a_ord_pow y z hz0]
      have h5 : (N : ℤ) ≤ N * ord y z := le_mul_of_one_le_right (by omega) (hzS y hy)
      have := hNS y hy; omega))).2
    rw [add_comm, m1a_ord_one] at h3 h4
    rw [m1a_ord_div y _ _ h2.1 h1N, h4, m1a_ord_pow y _ h1.1, h3]; ring

/-- 有限個の場所での弱近似 -/
theorem weak_approx (S : Finset (Pl k K)) (m : Pl k K → ℤ) :
    ∃ h : K, h ≠ 0 ∧ ∀ x ∈ S, ord x h = m x := by
  classical
  choose e he0 he1 he using fun x : Pl k K => m1a_exists_single x (S.erase x) (by simp)
  have hne : ∀ x ∈ S, e x ^ m x ≠ 0 := fun x _ => zpow_ne_zero _ (he0 x)
  refine ⟨∏ x ∈ S, e x ^ m x, Finset.prod_ne_zero_iff.2 hne, fun y hy => ?_⟩
  rw [m1a_ord_prod y S _ hne, Finset.sum_eq_single_of_mem y hy fun x hx hxy => ?_]
  · rw [m1a_ord_zpow y _ (he0 y), he1, mul_one]
  · rw [m1a_ord_zpow y _ (he0 x), he x y (Finset.mem_erase.2 ⟨hxy.symm, hy⟩), mul_zero]

theorem restr_ne_top (L : Type) [Field L] [Algebra k L] [Algebra L K] [IsScalarTower k L K]
    [FiniteDimensional L K] (x : Pl k K) : x.O.comap (algebraMap L K) ≠ ⊤ := by
  intro h
  refine x.ne_top (top_unique fun g _ => ?_)
  refine m1a_mem_of_integral x.O (R := L) (fun r => ?_) (Algebra.IsIntegral.isIntegral g)
  have h1 : r ∈ x.O.comap (algebraMap L K) := by rw [h]; trivial
  exact h1

section Restr

variable {L : Type} [Field L] [Algebra k L] [FF k L] [Algebra L K] [IsScalarTower k L K]
  [FiniteDimensional L K]

variable (L) in
/-- 場所の部分体への制限 -/
def restr (x : Pl k K) : Pl k L where
  O := x.O.comap (algebraMap L K)
  const_mem c := by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact x.const_mem c
  ne_top := restr_ne_top L x

variable (L) in
/-- 分岐指数 -/
def ram (x : Pl k K) : ℕ :=
  (ord x (algebraMap L K (isOrd (restr L x)).unif.choose)).toNat

/-! ### 正規化された付値の基本性質 -/

section
omit [CharZero k] [IsAlgClosed k] [FF k K]

theorem m1b_isOrd_one {x : Pl k K} {v : K → ℤ} (hv : IsOrd x v) : v 1 = 0 := by
  have := hv.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at this; omega

theorem m1b_isOrd_inv {x : Pl k K} {v : K → ℤ} (hv : IsOrd x v) (g : K) : v g⁻¹ = -v g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [hv.zero]
  have := hv.mul g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, m1b_isOrd_one hv] at this; omega

end

theorem m1b_ord_zero (x : Pl k K) : ord x (0 : K) = 0 := (isOrd x).zero

theorem m1b_ord_one (x : Pl k K) : ord x (1 : K) = 0 := m1b_isOrd_one (isOrd x)

theorem m1b_ord_inv (x : Pl k K) (g : K) : ord x g⁻¹ = -ord x g := m1b_isOrd_inv (isOrd x) g

theorem m1b_ord_mul (x : Pl k K) {g h : K} (hg : g ≠ 0) (hh : h ≠ 0) :
    ord x (g * h) = ord x g + ord x h := (isOrd x).mul g h hg hh

theorem m1b_ord_div (x : Pl k K) {g h : K} (hg : g ≠ 0) (hh : h ≠ 0) :
    ord x (g / h) = ord x g - ord x h := by
  rw [div_eq_mul_inv, m1b_ord_mul x hg (inv_ne_zero hh), m1b_ord_inv]; ring

theorem m1b_ord_pow (x : Pl k K) (g : K) (n : ℕ) : ord x (g ^ n) = n * ord x g := by
  rcases eq_or_ne g 0 with rfl | hg
  · rcases n with _ | n
    · simp [m1b_ord_one]
    · simp [m1b_ord_zero]
  induction n with
  | zero => simp [m1b_ord_one]
  | succ n ih => rw [pow_succ, m1b_ord_mul x (pow_ne_zero n hg) hg, ih]; push_cast; ring

theorem m1b_ord_zpow (x : Pl k K) (g : K) (n : ℤ) : ord x (g ^ n) = n * ord x g := by
  rcases n with n | n
  · simpa using m1b_ord_pow x g n
  · rw [zpow_negSucc, m1b_ord_inv, m1b_ord_pow, Int.negSucc_eq]; push_cast; ring

theorem m1b_ord_prod {ι : Type*} (x : Pl k K) (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ≠ 0) : ord x (∏ i ∈ s, f i) = ∑ i ∈ s, ord x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [m1b_ord_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      m1b_ord_mul x (hf a (by simp)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]

theorem m1b_mem_iff (x : Pl k K) {h : K} (hh : h ≠ 0) : h ∈ x.O ↔ 0 ≤ ord x h :=
  (isOrd x).mem h hh

theorem m1b_mem_iff' (x : Pl k K) (h : K) : h ∈ x.O ↔ 0 ≤ ord x h := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [m1b_ord_zero, x.O.zero_mem]
  · exact m1b_mem_iff x hh

/-- 極大イデアルに入ることの言い換え -/
theorem m1b_lt_one_iff (x : Pl k K) (h : K) :
    x.O.valuation h < 1 ↔ h = 0 ∨ 0 < ord x h := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  rw [← not_le, ← inv_le_one₀ (by simpa [zero_lt_iff] using hh), ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, m1b_mem_iff', m1b_ord_inv]
  simp [hh]

theorem m1b_ord_const (x : Pl k K) (c : k) : ord x (algebraMap k K c) = 0 := by
  have h1 := (m1b_mem_iff' x _).1 (x.const_mem c)
  have h2 := (m1b_mem_iff' x _).1 (x.const_mem c⁻¹)
  rw [map_inv₀, m1b_ord_inv] at h2; omega

/-- 付値の差が正の倍数になること -/
theorem m1b_ord_eq_mul (x : Pl k K) (v : K → ℤ)
    (hmul : ∀ g h : K, g ≠ 0 → h ≠ 0 → v (g * h) = v g + v h)
    (hO : ∀ h : K, h ≠ 0 → h ∈ x.O → 0 ≤ v h) {u : K} (hu : u ≠ 0) (hu1 : ord x u = 1)
    (g : K) (hg : g ≠ 0) : v g = v u * ord x g := by
  have h1 : v 1 = 0 := by
    have := hmul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at this; omega
  have hinv : ∀ a : K, a ≠ 0 → v a⁻¹ = -v a := fun a ha => by
    have := hmul a a⁻¹ ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, h1] at this; omega
  have hpow : ∀ n : ℕ, v (u ^ n) = v u * n := fun n => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hmul _ _ (pow_ne_zero n hu) hu, ih]; push_cast; ring
  have hz : ∀ n : ℤ, v (u ^ n) = v u * n := fun n => by
    rcases n with n | n
    · simpa using hpow n
    · rw [zpow_negSucc, hinv _ (pow_ne_zero _ hu), hpow, Int.negSucc_eq]; push_cast; ring
  have hw : ∀ w : K, w ≠ 0 → ord x w = 0 → v w = 0 := fun w hw hw0 => by
    have h2 := hO w hw ((m1b_mem_iff x hw).2 hw0.ge)
    have h3 := hO w⁻¹ (inv_ne_zero hw) ((m1b_mem_iff' x _).2 (by rw [m1b_ord_inv]; omega))
    rw [hinv w hw] at h3; omega
  have hne := zpow_ne_zero (ord x g) hu
  have h4 := hw (g / u ^ ord x g) (div_ne_zero hg hne) (by
    rw [m1b_ord_div x hg hne, m1b_ord_zpow, hu1]; ring)
  have h5 := hmul (g / u ^ ord x g) (u ^ ord x g) (div_ne_zero hg hne) hne
  rw [div_mul_cancel₀ g hne, h4, hz] at h5; omega

/-- 場所の付値環どうしに真の包含はない -/
theorem m1b_eq_of_le {x y : Pl k K} (h : x.O ≤ y.O) : x = y := by
  obtain ⟨u, hu, hu1⟩ := (isOrd x).unif
  obtain ⟨w, hw, hw1⟩ := (isOrd y).unif
  have key := m1b_ord_eq_mul x (ord y) (fun g h => m1b_ord_mul y)
    (fun g hg hx => (m1b_mem_iff y hg).1 (h hx)) hu hu1
  have h0 : 0 ≤ ord y u := (m1b_mem_iff y hu).1 (h ((m1b_mem_iff x hu).2 (by omega)))
  have h1 := key w hw
  rw [hw1] at h1
  have h2 : ord y u = 1 := Int.eq_one_of_mul_eq_one_right h0 h1.symm
  refine Pl.ext' (SetLike.ext fun g => ?_)
  rcases eq_or_ne g 0 with rfl | hg
  · simp [ZeroMemClass.zero_mem]
  · rw [m1b_mem_iff' x, m1b_mem_iff' y, key g hg, h2, one_mul]

omit [FF k L] in
theorem m1b_mem_restr (x : Pl k K) (g : L) : g ∈ (restr L x).O ↔ algebraMap L K g ∈ x.O :=
  Iff.rfl

theorem m1b_ord_map_pos (x : Pl k K) {u : L} (h : 0 < ord (restr L x) u) :
    0 < ord x (algebraMap L K u) := by
  by_contra hc
  have h1 : algebraMap L K u⁻¹ ∈ x.O := by
    rw [m1b_mem_iff', map_inv₀, m1b_ord_inv]; omega
  have h2 := (m1b_mem_iff' (restr L x) _).1 ((m1b_mem_restr x _).2 h1)
  rw [m1b_ord_inv] at h2; omega

theorem ram_pos (x : Pl k K) : 0 < ram L x := by
  have h := (isOrd (restr L x)).unif.choose_spec
  have := m1b_ord_map_pos x (by rw [h.2]; exact one_pos)
  unfold ram; omega

theorem ord_algebraMap (x : Pl k K) (g : L) :
    ord x (algebraMap L K g) = ram L x * ord (restr L x) g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [m1b_ord_zero]
  have h := (isOrd (restr L x)).unif.choose_spec
  have h1 := m1b_ord_map_pos x (by rw [h.2]; exact one_pos)
  have hinj := (algebraMap L K).injective
  have h2 := m1b_ord_eq_mul (restr L x) (fun a => ord x (algebraMap L K a))
    (fun a b ha hb => by
      rw [map_mul]
      exact m1b_ord_mul x ((_root_.map_ne_zero _).2 ha) ((_root_.map_ne_zero _).2 hb))
    (fun a ha hx => (m1b_mem_iff' x _).1 ((m1b_mem_restr x _).1 hx)) h.1 h.2 g hg
  rw [h2]; unfold ram; rw [Int.toNat_of_nonneg h1.le]

theorem finite_fiber (Q : Pl k L) : {x : Pl k K | restr L x = Q}.Finite := by
  obtain ⟨u, hu, hu1⟩ := (isOrd Q).unif
  refine (finite_ord (k := k) (algebraMap L K u) ((_root_.map_ne_zero _).2 hu)).subset fun x hx => ?_
  have hx' : restr L x = Q := hx
  have := m1b_ord_map_pos x (by rw [hx', hu1]; exact one_pos)
  exact this.ne'

/-- `Q`の上のすべての場所で正則な元は`Q`の付値環の上で整 -/
theorem m1b_isIntegral {A : Type} [CommRing A] [Algebra A L] [Algebra A K] [IsScalarTower A L K]
    (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g) (h : K)
    (hh : ∀ x : Pl k K, restr L x = Q → h ∈ x.O) : IsIntegral A h := by
  have e := Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure A K).toSubring)
  have : h ∈ (integralClosure A K).toSubring := by
    rw [e, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hQ : ∀ g ∈ Q.O, algebraMap L K g ∈ V := fun g hg => by
      obtain ⟨a, rfl⟩ := (hA g).1 hg
      rw [← IsScalarTower.algebraMap_apply]
      exact hV (show algebraMap A K a ∈ integralClosure A K from (integralClosure A K).algebraMap_mem a)
    by_cases ht : V = ⊤
    · subst ht; trivial
    let x : Pl k K := ⟨V, fun c => by
      rw [IsScalarTower.algebraMap_apply k L K]; exact hQ _ (Q.const_mem c), ht⟩
    exact hh x (m1b_eq_of_le (x := Q) (y := restr L x) hQ).symm
  exact this

omit [FF k L] in
/-- 整な元はどの場所でも正則 -/
theorem m1b_of_isIntegral {A : Type} [CommRing A] [Algebra A L] [Algebra A K] [IsScalarTower A L K]
    (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g) (h : K)
    (hh : IsIntegral A h) (x : Pl k K) (hx : restr L x = Q) : h ∈ x.O := by
  have hm : ∀ a : A, algebraMap A K a ∈ x.O := fun a => by
    rw [IsScalarTower.algebraMap_apply A L K, ← m1b_mem_restr, hx]
    exact (hA _).2 ⟨a, rfl⟩
  have h1 : IsIntegral x.O h := by
    simpa using hh.map_of_comp_eq ((algebraMap A K).codRestrict x.O hm) (RingHom.id K) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  rw [← hy]; exact y.2

section Dedekind

variable {A B : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [IsLocalRing A]
  [Algebra A L] [IsFractionRing A L] [Algebra A K] [IsScalarTower A L K]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
  [IsIntegralClosure B A K]

omit [IsLocalRing A] in
variable (K L A B) in
theorem m1b_dedekind [CharZero L] : IsDedekindDomain B ∧ IsFractionRing B K ∧ Module.Finite A B ∧
    Module.Free A B ∧ Module.finrank A B = Module.finrank L K ∧ Module.IsTorsionFree A B ∧
    Algebra.IsSeparable L K := by
  have : Algebra.IsSeparable L K := inferInstance
  have : Module.IsTorsionFree A K := by
    refine Module.isTorsionFree_iff_algebraMap_injective.2 ?_
    rw [IsScalarTower.algebraMap_eq A L K]
    exact (algebraMap L K).injective.comp (IsFractionRing.injective A L)
  have : Module.IsTorsionFree A B := by
    refine Module.isTorsionFree_iff_algebraMap_injective.2 ?_
    have := Module.isTorsionFree_iff_algebraMap_injective.1 ‹Module.IsTorsionFree A K›
    rw [IsScalarTower.algebraMap_eq A B K] at this
    exact Function.Injective.of_comp this
  exact ⟨IsIntegralClosure.isDedekindDomain A L K B,
    IsIntegralClosure.isFractionRing_of_finite_extension A L K B,
    IsIntegralClosure.finite A L K B, IsIntegralClosure.module_free A L K B,
    IsIntegralClosure.rank A L K B, ‹_›, ‹_›⟩

omit [IsAlgClosed k] [FF k L] in
theorem m1b_charZero (_ : Pl k L) : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap k L).injective

omit [IsDomain A] [IsPrincipalIdealRing A] [IsLocalRing A] [IsFractionRing A L] [IsDomain B]
  [Algebra A B] [IsScalarTower A B K] in
/-- `B`の元であることと、`Q`の上のすべての場所で正則であることは同じ -/
theorem m1b_mem_range (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g)
    (h : K) : (∃ b : B, algebraMap B K b = h) ↔ ∀ x : Pl k K, restr L x = Q → 0 ≤ ord x h := by
  rw [← IsIntegralClosure.isIntegral_iff (R := A) (A := B)]
  constructor
  · intro hi x hx
    exact (m1b_mem_iff' x h).1 (m1b_of_isIntegral Q hA h hi x hx)
  · intro hh
    exact m1b_isIntegral Q hA h fun x hx => (m1b_mem_iff' x h).2 (hh x hx)

omit [IsDomain A] [IsPrincipalIdealRing A] [IsLocalRing A] [IsFractionRing A L] [IsDomain B]
  [Algebra A B] [IsScalarTower A B K] in
theorem m1b_nonneg (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g)
    (b : B) (x : Pl k K) (hx : restr L x = Q) : 0 ≤ ord x (algebraMap B K b) :=
  (m1b_mem_range (A := A) (B := B) Q hA _).1 ⟨b, rfl⟩ x hx

omit [IsDomain A] [IsPrincipalIdealRing A] [IsLocalRing A] [IsFractionRing A L] [IsDomain B]
  [Algebra A B] [IsScalarTower A B K] in
/-- `x`だけで1位の零点を持つ元が生成するイデアル -/
theorem m1b_mem_span (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g)
    (x : Pl k K) (hx : restr L x = Q) (β : B) (h1 : ord x (algebraMap B K β) = 1)
    (h0 : ∀ y : Pl k K, restr L y = Q → y ≠ x → ord y (algebraMap B K β) = 0) (b : B) :
    b ∈ Ideal.span {β} ↔ b = 0 ∨ 0 < ord x (algebraMap B K b) := by
  have inj : Function.Injective (algebraMap B K) := IsIntegralClosure.algebraMap_injective B A K
  have hβ : algebraMap B K β ≠ 0 := fun h => by simp [h, m1b_ord_zero] at h1
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · right
      rw [map_mul, m1b_ord_mul x hβ ((map_ne_zero_iff _ inj).2 hc), h1]
      have := m1b_nonneg (A := A) Q hA c x hx
      omega
  · intro h
    rcases eq_or_ne b 0 with rfl | hb
    · exact dvd_zero _
    have hb' := (map_ne_zero_iff _ inj).2 hb
    have h := h.resolve_left hb
    obtain ⟨c, hc⟩ := (m1b_mem_range (A := A) (B := B) Q hA
        (algebraMap B K b / algebraMap B K β)).2 fun y hy => by
      rw [m1b_ord_div y hb' hβ]
      by_cases hyx : y = x
      · subst hyx; omega
      · rw [h0 y hy hyx]; have := m1b_nonneg (A := A) Q hA b y hy; omega
    refine ⟨c, inj ?_⟩
    rw [map_mul, hc, mul_div_cancel₀ _ hβ]

omit [IsDomain A] [IsPrincipalIdealRing A] [IsLocalRing A] [IsFractionRing A L]
  [Algebra A B] [IsScalarTower A B K] in
theorem m1b_span_prime (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g)
    (x : Pl k K) (hx : restr L x = Q) (β : B) (h1 : ord x (algebraMap B K β) = 1)
    (h0 : ∀ y : Pl k K, restr L y = Q → y ≠ x → ord y (algebraMap B K β) = 0) :
    (Ideal.span {β}).IsPrime := by
  have inj : Function.Injective (algebraMap B K) := IsIntegralClosure.algebraMap_injective B A K
  have key := m1b_mem_span Q hA x hx β h1 h0
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have := (key 1).1 (h ▸ Submodule.mem_top)
    simp [m1b_ord_one] at this
  · rw [key] at hab ⊢
    rw [key]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have h := hab.resolve_left (mul_ne_zero ha hb)
    rw [map_mul, m1b_ord_mul x ((map_ne_zero_iff _ inj).2 ha) ((map_ne_zero_iff _ inj).2 hb)] at h
    have := m1b_nonneg (A := A) Q hA a x hx
    have := m1b_nonneg (A := A) Q hA b x hx
    by_cases h' : 0 < ord x (algebraMap B K a)
    · exact Or.inl (Or.inr h')
    · exact Or.inr (Or.inr (by omega))

omit [IsDomain A] [IsPrincipalIdealRing A] in
/-- `A`の極大イデアルは`Q`の一意化元で生成される -/
theorem m1b_maximalIdeal (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g)
    (a : A) (ha : ord Q (algebraMap A L a) = 1) :
    IsLocalRing.maximalIdeal A = Ideal.span {a} := by
  have inj : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  have ha0 : algebraMap A L a ≠ 0 := fun h => by simp [h, m1b_ord_zero] at ha
  have hn : ∀ b : A, 0 ≤ ord Q (algebraMap A L b) := fun b =>
    (m1b_mem_iff' Q _).1 ((hA _).2 ⟨b, rfl⟩)
  ext b
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton]
  constructor
  · intro hb
    rcases eq_or_ne b 0 with rfl | hb0
    · exact dvd_zero _
    have hb' := (map_ne_zero_iff _ inj).2 hb0
    have h1 : ord Q (algebraMap A L b) ≠ 0 := fun h => hb <| by
      obtain ⟨c, hc⟩ := (hA (algebraMap A L b)⁻¹).1 ((m1b_mem_iff' Q _).2 (by
        rw [m1b_ord_inv, h]; simp))
      exact IsUnit.of_mul_eq_one c (inj (by rw [map_mul, hc, mul_inv_cancel₀ hb', map_one]))
    obtain ⟨c, hc⟩ := (hA (algebraMap A L b / algebraMap A L a)).1 ((m1b_mem_iff' Q _).2 (by
      rw [m1b_ord_div Q hb' ha0]; have := hn b; omega))
    exact ⟨c, inj (by rw [map_mul, hc, mul_div_cancel₀ _ ha0])⟩
  · rintro ⟨c, rfl⟩ hu
    obtain ⟨d, hd⟩ := hu.exists_right_inv
    have h2 := congrArg (fun z => ord Q (algebraMap A L z)) hd
    have hcd : c * d ≠ 0 := fun h => by simp [mul_assoc, h] at hd
    simp only [mul_assoc] at h2
    rw [map_mul, m1b_ord_mul Q ha0 ((map_ne_zero_iff _ inj).2 hcd), ha, map_one, m1b_ord_one] at h2
    have := hn (c * d); omega

theorem m1b_liesOver (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g)
    (x : Pl k K) (hx : restr L x = Q) (β : B) (h1 : ord x (algebraMap B K β) = 1)
    (h0 : ∀ y : Pl k K, restr L y = Q → y ≠ x → ord y (algebraMap B K β) = 0) :
    (Ideal.span {β}).IsMaximal ∧
      (Ideal.span {β}).LiesOver (IsLocalRing.maximalIdeal A) := by
  have := m1b_charZero Q
  obtain ⟨_, _, _, _, _, _, _⟩ := m1b_dedekind K L A B
  have hp := m1b_span_prime Q hA x hx β h1 h0
  have hβ : β ≠ 0 := fun h => by simp [h, m1b_ord_zero] at h1
  have hm : (Ideal.span {β}).IsMaximal := hp.isMaximal (by simpa using hβ)
  have : Algebra.IsIntegral A B := inferInstance
  exact ⟨hm, ⟨(IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) (Ideal.span {β}))).symm⟩⟩

theorem m1b_inertia (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g)
    (x : Pl k K) (hx : restr L x = Q) (β : B) (h1 : ord x (algebraMap B K β) = 1)
    (h0 : ∀ y : Pl k K, restr L y = Q → y ≠ x → ord y (algebraMap B K β) = 0) :
    (Ideal.span {β}).inertiaDeg A = 1 := by
  obtain ⟨hm, hl⟩ := m1b_liesOver Q hA x hx β h1 h0
  rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal A)]
  let : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
  let : Field (B ⧸ Ideal.span {β}) := Ideal.Quotient.field _
  refine finrank_eq_one (1 : B ⧸ Ideal.span {β}) one_ne_zero fun w => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨c, hc, -⟩ := exists_res x (algebraMap B K b)
    ((m1b_mem_iff' x _).2 (m1b_nonneg (A := A) Q hA b x hx))
  obtain ⟨a, ha⟩ := (hA (algebraMap k L c)).1 (Q.const_mem c)
  have ha' : algebraMap B K (algebraMap A B a) = algebraMap k K c := by
    rw [← IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A L K, ha,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  rw [Algebra.smul_def, mul_one]
  change Ideal.Quotient.mk _ (algebraMap A B a) = _
  rw [eq_comm, Ideal.Quotient.eq, m1b_mem_span Q hA x hx β h1 h0, map_sub, ha', sub_eq_zero]
  refine hc.imp_left fun h => ?_
  exact IsIntegralClosure.algebraMap_injective B A K (h.trans ha'.symm)

theorem m1b_ramification (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g)
    (x : Pl k K) (hx : restr L x = Q) (β : B) (h1 : ord x (algebraMap B K β) = 1)
    (h0 : ∀ y : Pl k K, restr L y = Q → y ≠ x → ord y (algebraMap B K β) = 0) :
    (Ideal.span {β}).ramificationIdx A = ram L x := by
  have := m1b_charZero Q
  obtain ⟨_, _, _, _, _, _, _⟩ := m1b_dedekind K L A B
  obtain ⟨hm, hl⟩ := m1b_liesOver Q hA x hx β h1 h0
  have inj : Function.Injective (algebraMap B K) := IsIntegralClosure.algebraMap_injective B A K
  obtain ⟨u, hu, hu1⟩ := (isOrd Q).unif
  obtain ⟨a, rfl⟩ := (hA u).1 ((m1b_mem_iff' Q _).2 (by omega))
  have hmap : (IsLocalRing.maximalIdeal A).map (algebraMap A B) =
      Ideal.span {algebraMap A B a} := by
    rw [m1b_maximalIdeal Q hA a hu1, Ideal.map_span, Set.image_singleton]
  have hab : algebraMap B K (algebraMap A B a) = algebraMap L K (algebraMap A L a) := by
    rw [← IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A L K]
  have ha0 : algebraMap B K (algebraMap A B a) ≠ 0 := by
    rw [hab]; exact (_root_.map_ne_zero _).2 hu
  have hord : ∀ y : Pl k K, restr L y = Q → ord y (algebraMap B K (algebraMap A B a)) = ram L y :=
    fun y hy => by rw [hab, ord_algebraMap, hy, hu1, mul_one]
  have hβ : algebraMap B K β ≠ 0 := fun h => by simp [h, m1b_ord_zero] at h1
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (IsLocalRing.maximalIdeal A) _
    (by
      rw [hmap, Ne, Ideal.span_singleton_eq_bot]
      exact fun h => ha0 (by rw [h, map_zero])), hmap]
  refine multiplicity_eq_of_dvd_of_not_dvd ?_ ?_
  · rw [Ideal.span_singleton_pow, Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
    obtain ⟨c, hc⟩ := (m1b_mem_range (A := A) (B := B) Q hA
        (algebraMap B K (algebraMap A B a) / algebraMap B K β ^ ram L x)).2 fun y hy => by
      rw [m1b_ord_div y ha0 (pow_ne_zero _ hβ), m1b_ord_pow, hord y hy]
      by_cases hyx : y = x
      · subst hyx; rw [h1]; omega
      · rw [h0 y hy hyx]; omega
    exact ⟨c, inj (by rw [map_mul, map_pow, hc, mul_div_cancel₀ _ (pow_ne_zero _ hβ)])⟩
  · rw [Ideal.span_singleton_pow, Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hc0 : algebraMap B K c ≠ 0 := fun h => ha0 (by rw [hc, map_mul, h, mul_zero])
    have h2 := hord x hx
    rw [hc, map_mul, map_pow, m1b_ord_mul x (pow_ne_zero _ hβ) hc0, m1b_ord_pow, h1] at h2
    have := m1b_nonneg (A := A) Q hA c x hx
    push_cast at h2; omega

omit [IsDomain A] [IsPrincipalIdealRing A] [IsLocalRing A] [IsFractionRing A L] [IsDomain B]
  [Algebra A B] [IsScalarTower A B K] in
variable (B) in
/-- `Q`の上の場所ごとに、そこだけで1位の零点を持つ`B`の元を選ぶ -/
theorem m1b_exists_beta (Q : Pl k L)
    (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g) :
    ∃ β : Pl k K → B, ∀ x : Pl k K, restr L x = Q → ord x (algebraMap B K (β x)) = 1 ∧
      ∀ y : Pl k K, restr L y = Q → y ≠ x → ord y (algebraMap B K (β x)) = 0 := by
  classical
  have h : ∀ x : Pl k K, ∃ β : B, restr L x = Q → ord x (algebraMap B K β) = 1 ∧
      ∀ y : Pl k K, restr L y = Q → y ≠ x → ord y (algebraMap B K β) = 0 := fun x => by
    obtain ⟨π, -, hπ⟩ := weak_approx (finite_fiber (K := K) Q).toFinset
      (fun y => if y = x then 1 else 0)
    have hπ' : ∀ y : Pl k K, restr L y = Q → ord y π = if y = x then 1 else 0 :=
      fun y hy => hπ y (by simpa using hy)
    obtain ⟨β, hβ⟩ := (m1b_mem_range (A := A) (B := B) Q hA π).2 fun y hy => by
      rw [hπ' y hy]; split_ifs <;> simp
    refine ⟨β, fun hx => ⟨by rw [hβ, hπ' x hx, if_pos rfl], fun y hy hyx => ?_⟩⟩
    rw [hβ, hπ' y hy, if_neg hyx]
  exact ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩

/-- `Q`の上の場所と、極大イデアルの上の素イデアルの対応 -/
theorem m1b_bijective (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g)
    (β : Pl k K → B) (hβ : ∀ x : Pl k K, restr L x = Q → ord x (algebraMap B K (β x)) = 1 ∧
      ∀ y : Pl k K, restr L y = Q → y ≠ x → ord y (algebraMap B K (β x)) = 0) :
    Function.Bijective (fun x : {x : Pl k K // restr L x = Q} =>
      (⟨Ideal.span {β x.1}, m1b_span_prime Q hA x.1 x.2 _ (hβ x.1 x.2).1 (hβ x.1 x.2).2,
        (m1b_liesOver Q hA x.1 x.2 _ (hβ x.1 x.2).1 (hβ x.1 x.2).2).2⟩ :
        (IsLocalRing.maximalIdeal A).primesOver B)) := by
  classical
  have := m1b_charZero Q
  obtain ⟨_, _, _, _, _, _, _⟩ := m1b_dedekind K L A B
  have inj : Function.Injective (algebraMap B K) := IsIntegralClosure.algebraMap_injective B A K
  have hne : ∀ x : Pl k K, restr L x = Q → algebraMap B K (β x) ≠ 0 := fun x hx h => by
    have := (hβ x hx).1
    simp [h, m1b_ord_zero] at this
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    by_contra hc
    have hc' : y ≠ x := fun h => hc (by subst h; rfl)
    have h1 : Ideal.span {β x} = Ideal.span {β y} := congrArg Subtype.val hxy
    have h2 : β x ∈ Ideal.span {β y} := h1 ▸ Ideal.mem_span_singleton_self _
    rw [m1b_mem_span Q hA y hy _ (hβ y hy).1 (hβ y hy).2, (hβ x hx).2 y hy hc'] at h2
    rcases h2 with h2 | h2
    · exact hne x hx (by rw [h2, map_zero])
    · exact lt_irrefl _ h2
  · rintro ⟨q, hq, hl⟩
    obtain ⟨u, hu, hu1⟩ := (isOrd Q).unif
    obtain ⟨a, rfl⟩ := (hA u).1 ((m1b_mem_iff' Q _).2 (by omega))
    have haq : algebraMap A B a ∈ q := by
      have : a ∈ IsLocalRing.maximalIdeal A := by
        rw [m1b_maximalIdeal Q hA a hu1]; exact Ideal.mem_span_singleton_self _
      rw [hl.over] at this; exact this
    have hab : algebraMap B K (algebraMap A B a) = algebraMap L K (algebraMap A L a) := by
      rw [← IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A L K]
    have ha0 : algebraMap B K (algebraMap A B a) ≠ 0 := by
      rw [hab]; exact (_root_.map_ne_zero _).2 hu
    set S := (finite_fiber (K := K) Q).toFinset with hS
    have hmS : ∀ x, x ∈ S ↔ restr L x = Q := fun x => by simp [hS]
    have hprod : ∏ x ∈ S, algebraMap B K (β x) ^ ram L x ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun x hx => pow_ne_zero _ (hne x ((hmS x).1 hx))
    -- 一意化元は`β`の積と単数倍しか違わない
    obtain ⟨c, hc⟩ := (m1b_mem_range (A := A) (B := B) Q hA
        ((∏ x ∈ S, algebraMap B K (β x) ^ ram L x) / algebraMap B K (algebraMap A B a))).2
        fun y hy => by
      rw [m1b_ord_div y hprod ha0, hab, ord_algebraMap, hy, hu1, m1b_ord_prod y S _
        (fun x hx => pow_ne_zero _ (hne x ((hmS x).1 hx))), Finset.sum_eq_single y]
      · rw [m1b_ord_pow, (hβ y hy).1]; omega
      · intro x hx hxy
        rw [m1b_ord_pow, (hβ x ((hmS x).1 hx)).2 y hy hxy.symm, mul_zero]
      · intro h; exact absurd ((hmS y).2 hy) h
    have hmem : ∏ x ∈ S, β x ^ ram L x ∈ q := by
      have : ∏ x ∈ S, β x ^ ram L x = algebraMap A B a * c := inj (by
        rw [map_mul, hc, mul_div_cancel₀ _ ha0, map_prod]; simp)
      rw [this]; exact q.mul_mem_right _ haq
    obtain ⟨x, hx, hxq⟩ := (hq.prod_mem_iff).1 hmem
    have hx' := (hmS x).1 hx
    refine ⟨⟨x, hx'⟩, Subtype.ext ?_⟩
    exact (m1b_liesOver Q hA x hx' _ (hβ x hx').1 (hβ x hx').2).1.eq_of_le hq.ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (hq.mem_of_pow_mem _ hxq))

variable (A B) in
include B in
theorem m1b_sum_ram (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g) :
    ∑ᶠ (x : Pl k K) (_ : restr L x = Q), ram L x = Module.finrank L K := by
  have := m1b_charZero Q
  obtain ⟨_, _, _, _, hr, _, _⟩ := m1b_dedekind K L A B
  obtain ⟨β, hβ⟩ := m1b_exists_beta (K := K) B Q hA
  have hF := m1b_bijective Q hA β hβ
  have : Finite {x : Pl k K // restr L x = Q} := (finite_fiber (K := K) Q).to_subtype
  have := Fintype.ofFinite {x : Pl k K // restr L x = Q}
  have := Fintype.ofBijective _ hF
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, ← hr,
    ← Ideal.sum_ramification_inertia_eq_finrank (IsLocalRing.maximalIdeal A) B,
    ← (Equiv.ofBijective _ hF).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := hβ x.1 x.2
  exact ((congrArg₂ (· * ·) (m1b_ramification Q hA x.1 x.2 _ h.1 h.2)
    (m1b_inertia Q hA x.1 x.2 _ h.1 h.2)).trans (mul_one _)).symm

variable (A B) in
include B in
theorem m1b_ord_norm (Q : Pl k L) (hA : ∀ g : L, g ∈ Q.O ↔ ∃ a : A, algebraMap A L a = g)
    (h : K) (hh : h ≠ 0) :
    ord Q (Algebra.norm L h) = ∑ᶠ (x : Pl k K) (_ : restr L x = Q), ord x h := by
  classical
  have := m1b_charZero Q
  obtain ⟨_, _, _, _, hr, _, _⟩ := m1b_dedekind K L A B
  have inj : Function.Injective (algebraMap B K) := IsIntegralClosure.algebraMap_injective B A K
  obtain ⟨β, hβ⟩ := m1b_exists_beta (K := K) B Q hA
  have hne : ∀ x : Pl k K, restr L x = Q → algebraMap B K (β x) ≠ 0 := fun x hx h => by
    have := (hβ x hx).1
    simp [h, m1b_ord_zero] at this
  set S := (finite_fiber (K := K) Q).toFinset with hS
  have hmS : ∀ x, x ∈ S ↔ restr L x = Q := fun x => by simp [hS]
  have hN0 : ∀ g : K, g ≠ 0 → Algebra.norm L g ≠ 0 := fun g hg => Algebra.norm_ne_zero_iff.2 hg
  let N : K →*₀ L := { Algebra.norm L with map_zero' := Algebra.norm_zero }
  have hNinv : ∀ g : K, Algebra.norm L g⁻¹ = (Algebra.norm L g)⁻¹ := map_inv₀ N
  have hNdiv : ∀ g g' : K, Algebra.norm L (g / g') = Algebra.norm L g / Algebra.norm L g' :=
    map_div₀ N
  have hNz : ∀ (g : K) (n : ℤ), Algebra.norm L (g ^ n) = Algebra.norm L g ^ n := map_zpow₀ N
  -- 正則な元のノルムは正則
  have hreg : ∀ g : K, (∀ y : Pl k K, restr L y = Q → 0 ≤ ord y g) →
      0 ≤ ord Q (Algebra.norm L g) := fun g hg => by
    have h1 : IsIntegral A g := m1b_isIntegral Q hA g fun y hy => (m1b_mem_iff' y g).2 (hg y hy)
    exact (m1b_mem_iff' Q _).1 ((hA _).2
      (IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm L h1)))
  set c : Pl k K → ℤ := fun x => ord Q (Algebra.norm L (algebraMap B K (β x))) with hcdef
  -- ノルムの位数は各場所の位数の一次結合
  have hlin : ∀ g : K, g ≠ 0 → ord Q (Algebra.norm L g) = ∑ x ∈ S, ord x g * c x := fun g hg => by
    have hz : ∀ x ∈ S, algebraMap B K (β x) ^ ord x g ≠ 0 := fun x hx =>
      zpow_ne_zero _ (hne x ((hmS x).1 hx))
    have hP : ∏ x ∈ S, algebraMap B K (β x) ^ ord x g ≠ 0 := Finset.prod_ne_zero_iff.2 hz
    have hw : ∀ y : Pl k K, restr L y = Q →
        ord y (g / ∏ x ∈ S, algebraMap B K (β x) ^ ord x g) = 0 := fun y hy => by
      rw [m1b_ord_div y hg hP, m1b_ord_prod y S _ hz, Finset.sum_eq_single y]
      · rw [m1b_ord_zpow, (hβ y hy).1]; ring
      · intro x hx hxy
        rw [m1b_ord_zpow, (hβ x ((hmS x).1 hx)).2 y hy hxy.symm, mul_zero]
      · intro h; exact absurd ((hmS y).2 hy) h
    have h1 := hreg _ fun y hy => (hw y hy).ge
    have h2 := hreg (g / ∏ x ∈ S, algebraMap B K (β x) ^ ord x g)⁻¹ fun y hy => by
      rw [m1b_ord_inv, hw y hy]; simp
    rw [hNinv, m1b_ord_inv] at h2
    have h3 : ord Q (Algebra.norm L (g / ∏ x ∈ S, algebraMap B K (β x) ^ ord x g)) = 0 := by omega
    rw [hNdiv, m1b_ord_div Q (hN0 _ hg) (hN0 _ hP), map_prod,
      m1b_ord_prod Q S _ fun x hx => hN0 _ (hz x hx), sub_eq_zero] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun x _ => by rw [hNz, m1b_ord_zpow]
  have hpos : ∀ x ∈ S, 1 ≤ c x := fun x hx => by
    have hx' := (hmS x).1 hx
    have e : algebraMap B K (algebraMap A B (Algebra.intNorm A B (β x))) =
        algebraMap L K (Algebra.norm L (algebraMap B K (β x))) := by
      rw [← Algebra.algebraMap_intNorm (A := A) (K := L) (L := K) (B := B),
        ← IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A L K]
    have h1 := (m1b_mem_span Q hA x hx' _ (hβ x hx').1 (hβ x hx').2 _).1
      (Ideal.mem_span_singleton.2 (Algebra.dvd_algebraMap_intNorm_self A B (β x)))
    have hn := hN0 _ (hne x hx')
    rcases h1 with h1 | h1
    · rw [h1, map_zero] at e
      exact absurd e.symm ((_root_.map_ne_zero _).2 hn)
    · rw [e, ord_algebraMap, hx'] at h1
      exact (pos_iff_pos_of_mul_pos h1).1 (by exact_mod_cast ram_pos (L := L) x)
  have hsum : ∑ x ∈ S, (ram L x : ℤ) = Module.finrank L K := by
    rw [← m1b_sum_ram A B Q hA, ← Nat.cast_sum]
    exact congrArg _ (finsum_mem_eq_finite_toFinset_sum _ (finite_fiber (K := K) Q)).symm
  obtain ⟨u, hu, hu1⟩ := (isOrd Q).unif
  have h1 := hlin (algebraMap L K u) ((_root_.map_ne_zero _).2 hu)
  rw [Algebra.norm_algebraMap, m1b_ord_pow, hu1, mul_one, ← hsum] at h1
  have h2 : ∑ x ∈ S, (ram L x : ℤ) * (c x - 1) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [sub_eq_zero, h1]
    exact Finset.sum_congr rfl fun x hx => by rw [ord_algebraMap, (hmS x).1 hx, hu1, mul_one]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
    mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.2 (hpos x hx))).1 h2
  have h4 : ∀ x ∈ S, c x = 1 := fun x hx => by
    have := (mul_eq_zero.1 (h3 x hx)).resolve_left (by exact_mod_cast (ram_pos (L := L) x).ne')
    omega
  rw [hlin h hh]
  refine Eq.trans ?_ (finsum_mem_eq_finite_toFinset_sum _ (finite_fiber (K := K) Q)).symm
  exact Finset.sum_congr rfl fun x hx => by rw [h4 x hx, mul_one]

end Dedekind

theorem m1b_principal (Q : Pl k K) : IsPrincipalIdealRing Q.O := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · subst hI; exact ⟨0, by simp⟩
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hex : ∃ n : ℕ, ∃ a ∈ I, a ≠ 0 ∧ (ord Q (a : K)).toNat = n := ⟨_, b, hb, hb0, rfl⟩
  obtain ⟨a, ha, ha0, han⟩ := Nat.find_spec hex
  have ha0' : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
  refine ⟨a, le_antisymm (fun c hc => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ha)⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · exact Submodule.zero_mem _
  have hc0' : (c : K) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have h1 := Nat.find_min' hex ⟨c, hc, hc0, rfl⟩
  have h2 := (m1b_mem_iff' Q _).1 a.2
  have h3 := (m1b_mem_iff' Q _).1 c.2
  refine Ideal.mem_span_singleton.2 ⟨⟨(c : K) / a, (m1b_mem_iff' Q _).2 ?_⟩, Subtype.ext ?_⟩
  · rw [m1b_ord_div Q hc0' ha0']; omega
  · exact (mul_div_cancel₀ _ ha0').symm

theorem sum_ram (Q : Pl k L) :
    ∑ᶠ (x : Pl k K) (_ : restr L x = Q), ram L x = Module.finrank L K := by
  have := m1b_principal Q
  let : Algebra Q.O K := ((algebraMap L K).comp (algebraMap Q.O L)).toAlgebra
  have : IsScalarTower Q.O L K := .of_algebraMap_eq' rfl
  exact m1b_sum_ram Q.O (integralClosure Q.O K) Q fun g =>
    ⟨fun hg => ⟨⟨g, hg⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩

theorem ord_norm (Q : Pl k L) (h : K) (hh : h ≠ 0) :
    ord Q (Algebra.norm L h) = ∑ᶠ (x : Pl k K) (_ : restr L x = Q), ord x h := by
  have := m1b_principal Q
  let : Algebra Q.O K := ((algebraMap L K).comp (algebraMap Q.O L)).toAlgebra
  have : IsScalarTower Q.O L K := .of_algebraMap_eq' rfl
  exact m1b_ord_norm Q.O (integralClosure Q.O K) Q (fun g =>
    ⟨fun hg => ⟨⟨g, hg⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩) h hh

/-- `Q`の上のすべての場所で零点を持つ元のトレースは`Q`で零点を持つ -/
theorem ord_trace (Q : Pl k L) (h : K)
    (hh : ∀ x : Pl k K, restr L x = Q → h = 0 ∨ 0 < ord x h) :
    Algebra.trace L K h = 0 ∨ 0 < ord Q (Algebra.trace L K h) := by
  have := m1b_charZero Q
  -- 代数閉包の付値環`V`で`Q`の付値環を支配するものを取り、共役ごとに調べる
  let E := AlgebraicClosure L
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap L E).comp (algebraMap Q.O L))
  have hQV : ∀ g ∈ Q.O, algebraMap L E g ∈ V := fun g hg => hV ⟨g, hg⟩
  have hVQ : ∀ g : L, g ≠ 0 → 0 < ord Q g → algebraMap L E g⁻¹ ∉ V := fun g hg hg1 hc => by
    have hgO : g ∈ Q.O := (m1b_mem_iff' Q g).2 hg1.le
    have hu : IsUnit (⟨g, hgO⟩ : Q.O) := hloc.map_nonunit _ <|
      IsUnit.of_mul_eq_one (⟨_, hc⟩ : V.toSubring) (Subtype.ext (by
        change algebraMap L E g * algebraMap L E g⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hg, map_one]))
    obtain ⟨d, hd⟩ := hu.exists_right_inv
    have hd' : g * (d : L) = 1 := congrArg Subtype.val hd
    have h1 := (m1b_mem_iff' Q _).1 d.2
    rw [eq_inv_of_mul_eq_one_right hd', m1b_ord_inv] at h1
    omega
  have hlt : ∀ z : E, V.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ V := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    rw [← not_le, ← inv_le_one₀ (by simpa [zero_lt_iff] using hz), ← map_inv₀,
      ValuationSubring.valuation_le_one_iff]
    simp [hz]
  obtain ⟨u, hu, hu1⟩ := (isOrd Q).unif
  have hσ : ∀ σ : K →ₐ[L] E, V.valuation (σ h) < 1 := fun σ => by
    let x : Pl k K := ⟨V.comap (σ : K →+* E), fun c => by
      rw [ValuationSubring.mem_comap, IsScalarTower.algebraMap_apply k L K]
      simpa using hQV _ (Q.const_mem c), fun ht => by
      have h1 : algebraMap L K u⁻¹ ∈ V.comap (σ : K →+* E) := ht ▸ trivial
      rw [ValuationSubring.mem_comap] at h1
      exact hVQ u hu (by omega) (by simpa using h1)⟩
    have hx : restr L x = Q := (m1b_eq_of_le fun g hg => by
      rw [m1b_mem_restr]
      change σ (algebraMap L K g) ∈ V
      rw [σ.commutes]; exact hQV g hg).symm
    rw [hlt]
    refine (hh x hx).imp (fun h0 => by rw [h0, map_zero]) fun h0 hc => ?_
    have h1 : h⁻¹ ∈ x.O := by
      change σ h⁻¹ ∈ V
      rwa [map_inv₀]
    rw [m1b_mem_iff', m1b_ord_inv] at h1; omega
  have hT : V.valuation (algebraMap L E (Algebra.trace L K h)) < 1 := by
    rw [trace_eq_sum_embeddings E]
    exact Valuation.map_sum_lt _ one_ne_zero fun σ _ => hσ σ
  rw [hlt, _root_.map_eq_zero] at hT
  refine hT.imp_right fun h1 => ?_
  by_contra h2
  exact h1 (by
    rw [← map_inv₀]
    exact hQV _ ((m1b_mem_iff' Q _).2 (by rw [m1b_ord_inv]; omega)))

end Restr

theorem m1c_ord_zero (x : Pl k K) : ord x (0 : K) = 0 := (isOrd x).zero

theorem m1c_ord_mul (x : Pl k K) {g h : K} (hg : g ≠ 0) (hh : h ≠ 0) :
    ord x (g * h) = ord x g + ord x h := (isOrd x).mul g h hg hh

theorem m1c_ord_inv (x : Pl k K) (g : K) : ord x g⁻¹ = -ord x g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [m1c_ord_zero]
  have h1 := m1c_ord_mul x (one_ne_zero (α := K)) one_ne_zero
  have h2 := m1c_ord_mul x hg (inv_ne_zero hg)
  rw [one_mul] at h1
  rw [mul_inv_cancel₀ hg] at h2; omega

theorem m1c_ord_div (x : Pl k K) {g h : K} (hg : g ≠ 0) (hh : h ≠ 0) :
    ord x (g / h) = ord x g - ord x h := by
  rw [div_eq_mul_inv, m1c_ord_mul x hg (inv_ne_zero hh), m1c_ord_inv]; ring

theorem m1c_mem_iff (x : Pl k K) (h : K) : h ∈ x.O ↔ 0 ≤ ord x h := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [m1c_ord_zero, x.O.zero_mem]
  · exact (isOrd x).mem h hh

theorem m1c_ord_const (x : Pl k K) (c : k) : ord x (algebraMap k K c) = 0 := by
  have h1 := (m1c_mem_iff x _).1 (x.const_mem c)
  have h2 := (m1c_mem_iff x _).1 (x.const_mem c⁻¹)
  rw [map_inv₀, m1c_ord_inv] at h2; omega

/-- 極大イデアルに入ることの言い換え -/
theorem m1c_lt_one_iff (x : Pl k K) (h : K) :
    x.O.valuation h < 1 ↔ h = 0 ∨ 0 < ord x h := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  rw [← not_le, ← inv_le_one₀ (by simpa [zero_lt_iff] using hh), ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, m1c_mem_iff, m1c_ord_inv]
  simp [hh]

/-- 位数が真に大きい元を足しても位数は変わらない -/
theorem m1c_ord_add (x : Pl k K) {a b : K} (ha : a ≠ 0) (h : b = 0 ∨ ord x a < ord x b) :
    a + b ≠ 0 ∧ ord x (a + b) = ord x a := by
  have h1 : x.O.valuation (b / a) < 1 := by
    rw [m1c_lt_one_iff]
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · right; rw [m1c_ord_div x hb ha]; have := h.resolve_left hb; omega
  have h2 : x.O.valuation (1 + b / a) = 1 := Valuation.map_one_add_of_lt _ h1
  have h3 : 1 + b / a ≠ 0 := fun h => by simp [h] at h2
  have h4 : 0 ≤ ord x (1 + b / a) := (m1c_mem_iff x _).1 ((x.O.valuation_le_one_iff _).1 h2.le)
  have h5 : ¬ 0 < ord x (1 + b / a) := fun h => ((m1c_lt_one_iff x _).2 (Or.inr h)).ne h2
  have h6 : a + b = a * (1 + b / a) := by field_simp
  rw [h6]
  exact ⟨mul_ne_zero ha h3, by rw [m1c_ord_mul x ha h3]; omega⟩

/-- 極を持つ元の多項式の位数は次数で決まる -/
theorem m1c_ord_aeval (x : Pl k K) (t : K) (ht : ord x t < 0) (n : ℕ) :
    ∀ p : k[X], p.natDegree = n → p ≠ 0 → aeval t p ≠ 0 ∧ ord x (aeval t p) = n * ord x t := by
  have ht0 : t ≠ 0 := fun h => by simp [h, m1c_ord_zero] at ht
  induction n with
  | zero =>
    intro p hp hp0
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hp
    have hc : c ≠ 0 := fun h => hp0 (by rw [h, C_0])
    rw [aeval_C]
    exact ⟨(_root_.map_ne_zero _).2 hc, by simp [m1c_ord_const]⟩
  | succ n ih =>
    intro p hp hp0
    have h1 : p.divX.natDegree = n := by rw [natDegree_divX_eq_natDegree_tsub_one, hp]; rfl
    have h2 : p.divX ≠ 0 := fun h => by
      have := divX_mul_X_add p
      rw [h, zero_mul, zero_add] at this
      rw [← this, natDegree_C] at hp; omega
    obtain ⟨h3, h4⟩ := ih _ h1 h2
    have h5 : aeval t p = aeval t p.divX * t + algebraMap k K (p.coeff 0) := by
      conv_lhs => rw [← divX_mul_X_add p]
      simp
    have h6 : ord x (aeval t p.divX * t) = (n + 1 : ℕ) * ord x t := by
      rw [m1c_ord_mul x h3 ht0, h4]; push_cast; ring
    have h7 := m1c_ord_add x (mul_ne_zero h3 ht0) (b := algebraMap k K (p.coeff 0)) (Or.inr (by
      rw [h6, m1c_ord_const]; exact mul_neg_of_pos_of_neg (by positivity) ht))
    rw [h5]
    exact ⟨h7.1, h7.2.trans h6⟩

/-- `k(t)`の元の、`t`の極での位数は`t`の位数の共通の倍数 -/
theorem m1c_ord_gen (t : K) (ht : IntermediateField.adjoin k {t} = ⊤) (g : K) (hg : g ≠ 0) :
    ∃ m : ℤ, ∀ Q : Pl k K, ord Q t < 0 → ord Q g = m * ord Q t := by
  have hm : g ∈ IntermediateField.adjoin k {t} := ht ▸ IntermediateField.mem_top
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k g).1 hm
  obtain ⟨hr, hs⟩ := div_ne_zero_iff.1 hg
  refine ⟨r.natDegree - s.natDegree, fun Q hQ => ?_⟩
  rw [m1c_ord_div Q hr hs,
    (m1c_ord_aeval Q t hQ _ r rfl fun h => hr (by rw [h, map_zero])).2,
    (m1c_ord_aeval Q t hQ _ s rfl fun h => hs (by rw [h, map_zero])).2]
  ring

/-- `k(t)`で`t`が極を持つ場所はただ1つで、位数は-1 -/
theorem m1c_pole_gen (t : K) (ht : IntermediateField.adjoin k {t} = ⊤) (Q : Pl k K)
    (hQ : ord Q t < 0) : ord Q t = -1 ∧ ∀ Q' : Pl k K, ord Q' t < 0 → Q' = Q := by
  constructor
  · obtain ⟨u, hu, hu1⟩ := (isOrd Q).unif
    obtain ⟨m, hm⟩ := m1c_ord_gen t ht u hu
    have h1 := hm Q hQ
    rw [hu1] at h1
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right m h1.symm) with h | h
    · omega
    · exact h
  · intro Q' hQ'
    refine Pl.ext' (SetLike.ext fun g => ?_)
    rcases eq_or_ne g 0 with rfl | hg0
    · simp [ZeroMemClass.zero_mem]
    obtain ⟨m, hm⟩ := m1c_ord_gen t ht g hg0
    have e : ∀ a : ℤ, a < 0 → (0 ≤ m * a ↔ m ≤ 0) := fun a ha =>
      ⟨fun h => by by_contra hc; nlinarith, fun h => mul_nonneg_of_nonpos_of_nonpos h ha.le⟩
    rw [m1c_mem_iff, m1c_mem_iff, hm Q' hQ', hm Q hQ, e _ hQ', e _ hQ]

/-- 定数でない元の極の次数は拡大次数に等しい -/
theorem sum_poles (h : K) (hh : Transcendental k h) :
    ∑ᶠ x : Pl k K, max 0 (-ord x h) =
      (Module.finrank (IntermediateField.adjoin k {h}) K : ℤ) := by
  classical
  let F := IntermediateField.adjoin k {h}
  let t : F := IntermediateField.AdjoinSimple.gen k h
  have hth : algebraMap F K t = h := rfl
  have ht : IntermediateField.adjoin k {t} = ⊤ := by
    apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]; rfl
  have htr : Transcendental k t := fun hc => hh (by
    rw [← hth]; exact hc.algebraMap)
  have : FF k F := ⟨t, htr, by
    rw [ht]
    exact Module.Finite.of_surjective (Algebra.linearMap (⊤ : IntermediateField k F) F)
      fun y => ⟨⟨y, IntermediateField.mem_top⟩, rfl⟩⟩
  have : FiniteDimensional F K := finite_adjoin h hh
  obtain ⟨x₀, hx₀⟩ := exists_pole h hh
  have hord : ∀ x : Pl k K, ord x h = ram F x * ord (restr F x) t := fun x => by
    rw [← ord_algebraMap, hth]
  have hneg : ∀ x : Pl k K, ord x h < 0 → ord (restr F x) t < 0 := fun x hx => by
    rw [hord] at hx
    exact neg_of_mul_neg_right hx (Int.natCast_nonneg _)
  obtain ⟨h1, h2⟩ := m1c_pole_gen t ht (restr F x₀) (hneg x₀ hx₀)
  have key : ∀ x : Pl k K, max 0 (-ord x h) =
      ∑ᶠ (_ : restr F x = restr F x₀), (ram F x : ℤ) := fun x => by
    by_cases hx : restr F x = restr F x₀
    · rw [finsum_eq_if, if_pos hx, hord, hx, h1]; simp
    · rw [finsum_eq_if, if_neg hx]
      have : ¬ ord x h < 0 := fun hc => hx (h2 _ (hneg x hc))
      omega
  have hf := finite_fiber (K := K) (restr F x₀)
  rw [finsum_congr key, ← sum_ram (restr F x₀)]
  refine (finsum_mem_eq_finite_toFinset_sum (fun x => (ram F x : ℤ)) hf).trans ?_
  rw [← Nat.cast_sum]
  exact congrArg _ (finsum_mem_eq_finite_toFinset_sum _ hf).symm

theorem sum_ord (h : K) (hh : h ≠ 0) : ∑ᶠ x : Pl k K, ord x h = 0 := by
  by_cases ht : Transcendental k h
  · have hinv : Transcendental k h⁻¹ := fun hc => ht (by simpa using hc.inv)
    have e : IntermediateField.adjoin k {h⁻¹} = IntermediateField.adjoin k {h} := by
      apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
      · exact inv_mem (IntermediateField.mem_adjoin_simple_self k h)
      · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k h⁻¹)
    have h1 := sum_poles h ht
    have h2 := sum_poles h⁻¹ hinv
    rw [e, ← h1] at h2
    simp only [m1c_ord_inv, neg_neg] at h2
    have hf := finite_ord (k := k) h hh
    have h3 : ∀ x : Pl k K, ord x h = max 0 (ord x h) - max 0 (-ord x h) := fun x => by omega
    rw [finsum_congr h3, finsum_sub_distrib, h2, sub_self]
    · exact hf.subset fun x hx h0 => hx (by simp [h0])
    · exact hf.subset fun x hx h0 => hx (by simp [h0])
  · -- `k`は代数閉なので、代数的な元は定数
    have hi : IsIntegral k h := (not_not.1 ht : IsAlgebraic k h).isIntegral
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k h
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi))
    simp [m1c_ord_const]

end Places

/-! ## 楕円曲線 (M2) -/

/-- 不変微分に対応する微分の存在 -/
def HasInvDeriv (k L : Type) [Field k] [Field L] [Algebra k L] : Prop :=
  ∃ D : Derivation k L L, ∀ Q : Pl k L, (∀ g ∈ Q.O, D g ∈ Q.O) ∧
    ∃ u : L, ord Q u = 1 ∧ D u ≠ 0 ∧ ord Q (D u) = 0

section Elliptic

open WeierstrassCurve
open scoped Classical

variable {R k K : Type} [Field R] [Field k] [Field K] [Algebra k K] [Algebra R k] [Algebra R K]
  [IsScalarTower R k K] [CharZero k] [IsAlgClosed k] [FF k K]
variable (W : WeierstrassCurve R) [W.IsElliptic]

/-- `F`に値を持つ点 -/
abbrev Pt (F : Type) [Field F] [Algebra R F] : Type := (W.baseChange F).toAffine.Point

/-- 点の係数拡大 -/
abbrev mp (k : Type) {F F' : Type} [Field k] [Field F] [Field F'] [Algebra R k] [Algebra k F]
    [Algebra R F] [IsScalarTower R k F] [Algebra k F'] [Algebra R F'] [IsScalarTower R k F']
    (i : F →ₐ[k] F') : Pt W F →+ Pt W F' := Affine.Point.map (W' := W.toAffine) (S := k) i

variable (k K) in
/-- 定数点 -/
abbrev cst : Pt W k →+ Pt W K := mp W k (Algebra.ofId k K)

/-- 点のX座標 無限遠点では0と約束する -/
def xc {F : Type} [Field F] [Algebra R F] : Pt W F → F
  | .zero => 0
  | .some X _ _ => X

/-- `s`が場所`x`での特殊化であること -/
structure IsSp (x : Pl k K) (s : Pt W K →+ Pt W k) : Prop where
  const : ∀ P, s (cst k K W P) = P
  pole : ∀ (X Y : K) (h : (W.baseChange K).toAffine.Nonsingular X Y),
    X ∉ x.O → s (.some X Y h) = 0
  reg : ∀ (X Y : K) (h : (W.baseChange K).toAffine.Nonsingular X Y), X ∈ x.O →
    Y ∈ x.O ∧ ∃ (a b : k) (h' : (W.baseChange k).toAffine.Nonsingular a b),
      s (.some X Y h) = .some a b h' ∧
      (X = algebraMap k K a ∨ 0 < ord x (X - algebraMap k K a)) ∧
      (Y = algebraMap k K b ∨ 0 < ord x (Y - algebraMap k K b))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cdebdd26d95642174e08610b9b7d795b55c9074d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.lean
-- Credit: @drdedge
-- 弦の傾きと整な点の還元の加法性(`m2a_chord_of_slope`〜`m2a_red0_add`)は上の資料の`IntegralSubgroup`による
-- 上の資料が挙げる出典(縦座標の2次方程式): https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_nonsingular_nsmul_eq_zero_and_two_nsmul_ne_zero_of_eval_prePsi_eq_zero.lean
-- copyright 2026 Anthropic, PBC. Apache-2.0.

/-- 弦または接線の傾きが満たす2つの式 -/
def m2a_Chord {F : Type} [CommRing F] (E : Affine F) (x z y w m : F) : Prop :=
  m * (x - z) = y - w ∧
  m * (y + w + E.a₁ * z + E.a₃) =
    x ^ 2 + x * z + z ^ 2 + E.a₂ * (x + z) + E.a₄ - E.a₁ * y

theorem m2a_chord_of_slope {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}
    (a : E.Nonsingular x y) (b : E.Nonsingular z w)
    (h : ¬ (x = z ∧ y = E.negY z w)) : m2a_Chord E x z y w (E.slope x z y w) := by
  by_cases hx : x = z
  · have hy : y ≠ E.negY z w := fun e => h ⟨hx, e⟩
    have he := Affine.Y_eq_of_Y_ne a.1 b.1 hx hy
    subst z w
    rw [Affine.slope_of_Y_ne rfl hy]
    refine ⟨by ring, ?_⟩
    rw [show y + y + E.a₁ * x + E.a₃ = y - E.negY x y by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · have hm : E.slope x z y w * (x - z) = y - w := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hm, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
    have ha := (Affine.equation_iff ..).mp a.1
    have hb := (Affine.equation_iff ..).mp b.1
    linear_combination (y + w + E.a₁ * z + E.a₃) * hm + ha - hb

theorem m2a_slope_of_chord {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}
    (a : E.Nonsingular x y) {m : F} (h : m2a_Chord E x z y w m) :
    ¬ (x = z ∧ y = E.negY z w) ∧ E.slope x z y w = m := by
  obtain ⟨h₁, h₂⟩ := h
  by_cases hx : x = z
  · subst z
    rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at h₁
    subst w
    have hy : y ≠ E.negY x y := by
      intro e
      have hx' := ((Affine.nonsingular_iff ..).mp a).2.resolve_right (not_not.mpr e)
      apply hx'
      rw [Affine.negY] at e
      linear_combination h₂ - m * e
    refine ⟨fun k => hy k.2, ?_⟩
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy), Affine.negY]
    linear_combination -h₂
  · exact ⟨fun k => hx k.1, by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      exact h₁.symm⟩

/-- 付値環の元を係数とする2次方程式の根は付値環に入る -/
theorem m2a_quad {F : Type} [Field F] (A : ValuationSubring F) (t : F) (b c : A)
    (h : t ^ 2 + b * t + c = 0) : t ∈ A := by
  by_contra ht
  have ht0 : t ≠ 0 := fun e => ht (e ▸ A.zero_mem)
  have hi := (A.mem_or_inv_mem t).resolve_left ht
  apply ht
  have e : t = ((-b - c * ⟨t⁻¹, hi⟩ : A) : F) := by
    push_cast
    field_simp
    linear_combination h
  rw [e]
  exact SetLike.coe_mem _

section M2aRed

variable {F E : Type} [Field F] [Field E] [DecidableEq F] [DecidableEq E]
  {A : ValuationSubring F} {φ : A →+* E} {V : Affine A}

omit [DecidableEq F] [DecidableEq E] in
theorem m2a_chord_map {x z y w m : A}
    (h : m2a_Chord (V.map A.subtype) (x : F) z y w m) :
    m2a_Chord (V.map φ) (φ x) (φ z) (φ y) (φ w) (φ m) := by
  have hr : m2a_Chord V x z y w m := by
    constructor
    · apply Subtype.val_injective
      push_cast
      exact h.1
    · apply Subtype.val_injective
      push_cast
      exact h.2
  constructor
  · simpa only [map_mul, map_sub] using congrArg φ hr.1
  · have hφ := congrArg φ hr.2
    simp only [map_mul, map_sub, map_add, map_pow] at hφ
    exact hφ

omit [DecidableEq F] in
theorem m2a_y_mem {x y : F} (a : (V.map A.subtype).Nonsingular x y) (hx : x ∈ A) : y ∈ A := by
  have h := (Affine.equation_iff ..).mp a.1
  refine m2a_quad A y (V.a₁ * ⟨x, hx⟩ + V.a₃)
    (-(⟨x, hx⟩ ^ 3 + V.a₂ * ⟨x, hx⟩ ^ 2 + V.a₄ * ⟨x, hx⟩ + V.a₆)) ?_
  push_cast
  change y ^ 2 + (V.a₁ : F) * x * y + (V.a₃ : F) * y =
    x ^ 3 + (V.a₂ : F) * x ^ 2 + (V.a₄ : F) * x + (V.a₆ : F) at h
  linear_combination h

omit [DecidableEq F] in
theorem m2a_slope_mem (x z : A) (m : F) (hs : (V.map A.subtype).addX x z m ∈ A) : m ∈ A := by
  refine m2a_quad A m V.a₁ (-(V.a₂ + x + z + ⟨_, hs⟩)) ?_
  push_cast
  change m ^ 2 + (V.a₁ : F) * m + -((V.a₂ : F) + x + z +
    (m ^ 2 + (V.a₁ : F) * m - (V.a₂ : F) - x - z)) = 0
  ring

omit [DecidableEq E] in
/-- 極を持つ点と整な点の和は整 -/
theorem m2a_sum_mem (hφ : ∀ t : F, t ∉ A → ∀ h : t⁻¹ ∈ A, φ ⟨t⁻¹, h⟩ = 0)
    {x y : F} {z w : A} (a : (V.map A.subtype).Nonsingular x y)
    (b : (V.map A.subtype).Nonsingular (z : F) (w : F)) (hx : x ∉ A) :
    (V.map A.subtype).addX x z ((V.map A.subtype).slope x z y w) ∈ A := by
  by_contra hX
  have hxz : ¬ (x = z ∧ y = (V.map A.subtype).negY z w) := fun e => hx (e.1 ▸ z.2)
  obtain ⟨h₁, h₂⟩ := m2a_chord_of_slope a b hxz
  generalize (V.map A.subtype).slope x z y w = m at *
  have hs : x + (V.map A.subtype).addX x z m = m ^ 2 + V.a₁ * m - V.a₂ - z := by
    change x + (m ^ 2 + (V.a₁ : F) * m - (V.a₂ : F) - x - z) = _
    ring
  generalize (V.map A.subtype).addX x z m = x' at *
  change m * (y + w + (V.a₁ : F) * z + (V.a₃ : F)) =
    x ^ 2 + x * z + (z : F) ^ 2 + (V.a₂ : F) * (x + z) + (V.a₄ : F) - (V.a₁ : F) * y at h₂
  -- 直線と曲線の交点のX座標の2次の対称式
  have hp : x * x' = V.a₄ - (2 * m + V.a₁) * (w - m * z) - V.a₃ * m - z * (x + x') := by
    have e : x' = m ^ 2 + V.a₁ * m - V.a₂ - z - x := by linear_combination hs
    have ey : y = w + m * (x - z) := by linear_combination -h₁
    subst ey
    rw [e]
    linear_combination h₂
  have hx0 : x ≠ 0 := fun e => hx (e ▸ A.zero_mem)
  have hX0 : x' ≠ 0 := fun e => hX (e ▸ A.zero_mem)
  have ix := (A.mem_or_inv_mem x).resolve_left hx
  have iX := (A.mem_or_inv_mem x').resolve_left hX
  by_cases hm : m ∈ A
  · -- 傾きが整なら和と積が整になり、`x`も整になる
    apply hx
    let r : A := ⟨m, hm⟩
    let s : A := r ^ 2 + V.a₁ * r - V.a₂ - z
    let p : A := V.a₄ - (r + r + V.a₁) * (w - r * z) - V.a₃ * r - z * s
    refine m2a_quad A x (-s) p ?_
    have es : (s : F) = x + x' := by rw [hs]; simp [s, r]
    have ep : (p : F) = x * x' := by rw [hp, ← es]; simp only [p, r]; push_cast; ring
    push_cast
    rw [es, ep]
    ring
  · -- 傾きが極を持つなら、`m²`で割って剰余を取ると`0 = 1`になる
    have hm0 : m ≠ 0 := fun e => hm (e ▸ A.zero_mem)
    have im := (A.mem_or_inv_mem m).resolve_left hm
    let n : A := ⟨m⁻¹, im⟩
    let s : A := 1 + V.a₁ * n - (V.a₂ + z) * n ^ 2
    let p : A := V.a₄ * n ^ 2 - (1 + 1 + V.a₁ * n) * (w * n - z) - V.a₃ * n - z * s
    have es : (s : F) = (x + x') * (m⁻¹) ^ 2 := by
      rw [hs]; simp only [s, n]; push_cast; field_simp; ring
    have ep : (p : F) = (x * x') * (m⁻¹) ^ 2 := by
      simp only [p]; push_cast; rw [es, hp]; simp only [n]; field_simp; ring
    have e : p * (⟨x⁻¹, ix⟩ + ⟨x'⁻¹, iX⟩) = s := by
      apply Subtype.val_injective
      push_cast
      rw [es, ep]
      field_simp
      ring
    have e' := congrArg φ e
    rw [map_mul, map_add, hφ x hx ix, hφ x' hX iX] at e'
    have hn : φ n = 0 := hφ m hm im
    simp [s, hn] at e'

/-- 整な点とその還元 -/
def m2a_Red0 (V : Affine A) (φ : A →+* E)
    (P : (V.map A.subtype).Point) (Q : (V.map φ).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨
    ∃ (x y : A) (a : (V.map A.subtype).Nonsingular (x : F) (y : F))
      (b : (V.map φ).Nonsingular (φ x) (φ y)),
      P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

/-- 極を持つ点 -/
def m2a_Pole (V : Affine A) (P : (V.map A.subtype).Point) : Prop :=
  ∃ (x y : F) (a : (V.map A.subtype).Nonsingular x y), P = Affine.Point.some _ _ a ∧ x ∉ A

def m2a_Red (V : Affine A) (φ : A →+* E)
    (P : (V.map A.subtype).Point) (Q : (V.map φ).Point) : Prop :=
  m2a_Red0 V φ P Q ∨ (m2a_Pole V P ∧ Q = 0)

omit [DecidableEq F] [DecidableEq E] in
theorem m2a_not_pole {P : (V.map A.subtype).Point} {Q : (V.map φ).Point}
    (h : m2a_Red0 V φ P Q) (h' : m2a_Pole V P) : False := by
  obtain ⟨x', y', a', e, hx⟩ := h'
  rcases h with ⟨rfl, _⟩ | ⟨x, y, a, b, rfl, _⟩
  · cases e
  · rw [Affine.Point.some.injEq] at e
    exact hx (e.1 ▸ x.2)

omit [DecidableEq F] [DecidableEq E] in
theorem m2a_red_unique {P : (V.map A.subtype).Point} {Q Q' : (V.map φ).Point}
    (h : m2a_Red V φ P Q) (h' : m2a_Red V φ P Q') : Q = Q' := by
  rcases h with h | ⟨h, rfl⟩ <;> rcases h' with h' | ⟨h', rfl⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨x, y, a, b, rfl, rfl⟩ <;>
      rcases h' with ⟨e, rfl⟩ | ⟨x', y', a', b', e, rfl⟩
    · rfl
    · cases e
    · cases e
    · rw [Affine.Point.some.injEq] at e
      have hx : x = x' := Subtype.ext e.1
      have hy : y = y' := Subtype.ext e.2
      subst x' y'
      rfl
  · exact (m2a_not_pole h h').elim
  · exact (m2a_not_pole h' h).elim
  · rfl

omit [DecidableEq F] [DecidableEq E] in
theorem m2a_red_some (hd : (V.map φ).Δ ≠ 0) (x y : A)
    (a : (V.map A.subtype).Nonsingular (x : F) (y : F)) :
    (V.map φ).Nonsingular (φ x) (φ y) := by
  have he : V.Equation x y := (V.map_equation (f := A.subtype) A.subtype_injective x y).mp a.1
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (he.map φ)

omit [DecidableEq F] [DecidableEq E] in
theorem m2a_exists_red (hd : (V.map φ).Δ ≠ 0) (P : (V.map A.subtype).Point) :
    ∃ Q, m2a_Red V φ P Q := by
  cases P with
  | zero => exact ⟨0, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  | some x y a =>
    by_cases hx : x ∈ A
    · have hy := m2a_y_mem a hx
      exact ⟨_, Or.inl (Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, a, m2a_red_some hd ⟨x, hx⟩ ⟨y, hy⟩ a, rfl, rfl⟩)⟩
    · exact ⟨0, Or.inr ⟨⟨x, y, a, rfl, hx⟩, rfl⟩⟩

omit [DecidableEq F] [DecidableEq E] in
theorem m2a_red_of_values {x y : F} {z w : E}
    {a : (V.map A.subtype).Nonsingular x y} {b : (V.map φ).Nonsingular z w}
    (r s : A) (hx : x = r) (hy : y = s) (hz : z = φ r) (hw : w = φ s) :
    m2a_Red0 V φ (Affine.Point.some _ _ a) (Affine.Point.some _ _ b) := by
  subst x y z w
  exact Or.inr ⟨r, s, a, b, rfl, rfl⟩

omit [DecidableEq F] [DecidableEq E] in
theorem m2a_red0_neg {P : (V.map A.subtype).Point} {Q : (V.map φ).Point}
    (h : m2a_Red0 V φ P Q) : m2a_Red0 V φ (-P) (-Q) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, a, b, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [Affine.Point.neg_some, Affine.Point.neg_some]
    exact m2a_red_of_values x (V.negY x y) rfl (Affine.map_negY (W' := V) A.subtype x y) rfl
      (Affine.map_negY (W' := V) φ x y)

/-- 整な点どうしの和 -/
theorem m2a_red0_add (hφ : ∀ t : F, t ∉ A → ∀ h : t⁻¹ ∈ A, φ ⟨t⁻¹, h⟩ = 0)
    {P P' : (V.map A.subtype).Point} {Q Q' : (V.map φ).Point}
    (h : m2a_Red0 V φ P Q) (h' : m2a_Red0 V φ P' Q') :
    m2a_Red V φ (P + P') (Q + Q') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, a, b, rfl, rfl⟩
  · rw [zero_add, zero_add]; exact Or.inl h'
  rcases h' with ⟨rfl, rfl⟩ | ⟨z, w, c, d, rfl, rfl⟩
  · rw [add_zero, add_zero]
    exact Or.inl (Or.inr ⟨x, y, a, b, rfl, rfl⟩)
  by_cases hv : (x : F) = z ∧ (y : F) = (V.map A.subtype).negY z w
  · have hx : x = z := Subtype.ext hv.1
    have hy : y = V.negY z w := by
      apply A.subtype_injective
      rw [← Affine.map_negY]
      exact hv.2
    exact Or.inl (Or.inl ⟨Affine.Point.add_of_Y_eq hv.1 hv.2,
      Affine.Point.add_of_Y_eq (congrArg φ hx) (by rw [hy, Affine.map_negY])⟩)
  have ht₀ := m2a_chord_of_slope a c hv
  by_cases hm : (V.map A.subtype).slope (x : F) z y w ∈ A
  · obtain ⟨r, hr⟩ : ∃ r : A, (r : F) = (V.map A.subtype).slope (x : F) z y w := ⟨⟨_, hm⟩, rfl⟩
    have ht : m2a_Chord (V.map A.subtype) (x : F) z y w r := hr ▸ ht₀
    obtain ⟨hv', he⟩ := m2a_slope_of_chord b (m2a_chord_map (φ := φ) ht)
    rw [Affine.Point.add_some hv, Affine.Point.add_some hv']
    refine Or.inl (m2a_red_of_values (V.addX x z r) (V.addY x z y r) ?_ ?_ ?_ ?_)
    · rw [← hr]; exact Affine.map_addX (W' := V) A.subtype x z r
    · rw [← hr]; exact Affine.map_addY (W' := V) A.subtype x y z r
    · rw [he, Affine.map_addX]
    · rw [he, Affine.map_addY]
  · -- 傾きが極を持つとき、和も極を持ち、還元した2点は互いに逆元になる
    refine Or.inr ⟨⟨_, _, _, Affine.Point.add_some hv, fun hs => hm (m2a_slope_mem x z _ hs)⟩, ?_⟩
    generalize (V.map A.subtype).slope (x : F) z y w = m at *
    obtain ⟨h₁, h₂⟩ := ht₀
    have hm0 : m ≠ 0 := fun e => hm (e ▸ A.zero_mem)
    have im := (A.mem_or_inv_mem m).resolve_left hm
    have hn : φ ⟨m⁻¹, im⟩ = 0 := hφ m hm im
    have e₁ : x - z = ⟨m⁻¹, im⟩ * (y - w) := by
      apply Subtype.val_injective
      push_cast
      rw [← h₁]
      field_simp
    have e₂ : y + w + V.a₁ * z + V.a₃ = ⟨m⁻¹, im⟩ *
        (x ^ 2 + x * z + z ^ 2 + V.a₂ * (x + z) + V.a₄ - V.a₁ * y) := by
      apply Subtype.val_injective
      push_cast
      change m * ((y : F) + w + (V.a₁ : F) * z + (V.a₃ : F)) = (x : F) ^ 2 + x * z + (z : F) ^ 2 +
        (V.a₂ : F) * (x + z) + (V.a₄ : F) - (V.a₁ : F) * y at h₂
      rw [← h₂]
      field_simp
    have f₁ := congrArg φ e₁
    have f₂ := congrArg φ e₂
    rw [map_mul, hn, zero_mul] at f₁ f₂
    apply Affine.Point.add_of_Y_eq
    · rw [map_sub] at f₁
      exact sub_eq_zero.mp f₁
    · rw [map_add, map_add, map_add, map_mul] at f₂
      change φ y = -φ w - φ V.a₁ * φ z - φ V.a₃
      linear_combination f₂

/-- 極を持つ点を足しても還元は変わらない -/
theorem m2a_pole_add (hφ : ∀ t : F, t ∉ A → ∀ h : t⁻¹ ∈ A, φ ⟨t⁻¹, h⟩ = 0)
    (hd : (V.map φ).Δ ≠ 0) {P P' : (V.map A.subtype).Point} {Q' : (V.map φ).Point}
    (h : m2a_Pole V P) (h' : m2a_Red0 V φ P' Q') : m2a_Red V φ (P + P') Q' := by
  obtain ⟨S, hS⟩ := m2a_exists_red (φ := φ) hd (P + P')
  have h₀ : m2a_Red0 V φ (P + P') S ∨ P' = 0 := by
    rcases hS with hS | ⟨⟨x₀, y₀, a₀, e₀, hx₀⟩, _⟩
    · exact Or.inl hS
    · right
      rcases h' with ⟨h', _⟩ | ⟨z, w, c, d, rfl, rfl⟩
      · exact h'
      · exfalso
        obtain ⟨x, y, a, rfl, hx⟩ := h
        have hv : ¬ (x = z ∧ y = (V.map A.subtype).negY z w) := fun e => hx (e.1 ▸ z.2)
        rw [Affine.Point.add_some hv, Affine.Point.some.injEq] at e₀
        exact hx₀ (e₀.1 ▸ m2a_sum_mem hφ a c hx)
  rcases h₀ with h₀ | rfl
  · have k := m2a_red0_add hφ h₀ (m2a_red0_neg h')
    rw [add_neg_cancel_right] at k
    have : S + -Q' = 0 := m2a_red_unique k (Or.inr ⟨h, rfl⟩)
    rw [← sub_eq_add_neg, sub_eq_zero] at this
    exact this ▸ hS
  · have : Q' = 0 := m2a_red_unique (Or.inl h') (Or.inl (Or.inl ⟨rfl, rfl⟩))
    rw [add_zero, this]
    exact Or.inr ⟨h, rfl⟩

omit [DecidableEq F] in
theorem m2a_pole_neg {P : (V.map A.subtype).Point} (h : m2a_Pole V P) : m2a_Pole V (-P) := by
  obtain ⟨x, y, a, rfl, hx⟩ := h
  exact ⟨_, _, _, Affine.Point.neg_some a, hx⟩

theorem m2a_red_add (hφ : ∀ t : F, t ∉ A → ∀ h : t⁻¹ ∈ A, φ ⟨t⁻¹, h⟩ = 0)
    (hd : (V.map φ).Δ ≠ 0) {P P' : (V.map A.subtype).Point} {Q Q' : (V.map φ).Point}
    (h : m2a_Red V φ P Q) (h' : m2a_Red V φ P' Q') : m2a_Red V φ (P + P') (Q + Q') := by
  rcases h with h | ⟨h, rfl⟩ <;> rcases h' with h' | ⟨h', rfl⟩
  · exact m2a_red0_add hφ h h'
  · rw [add_zero, add_comm]
    exact m2a_pole_add hφ hd h' h
  · rw [zero_add]
    exact m2a_pole_add hφ hd h h'
  · obtain ⟨S, hS⟩ := m2a_exists_red (φ := φ) hd (P + P')
    rw [add_zero]
    rcases hS with hS | ⟨hS, _⟩
    · -- 和が整なら`P' = -P + (P + P')`の還元と比べる
      have k := m2a_pole_add hφ hd (m2a_pole_neg h) hS
      rw [neg_add_cancel_left] at k
      have : S = 0 := m2a_red_unique k (Or.inr ⟨h', rfl⟩)
      exact Or.inl (this ▸ hS)
    · exact Or.inr ⟨hS, rfl⟩

/-- 付値環の剰余による還元の準同型 -/
theorem m2a_reduce (hφ : ∀ t : F, t ∉ A → ∀ h : t⁻¹ ∈ A, φ ⟨t⁻¹, h⟩ = 0)
    (VF : WeierstrassCurve F) (VE : WeierstrassCurve E) (hF : V.map A.subtype = VF)
    (hE : V.map φ = VE) (hd : VE.Δ ≠ 0) :
    ∃ s : VF.toAffine.Point →+ VE.toAffine.Point,
      (∀ (x y : F) (h : VF.toAffine.Nonsingular x y), x ∉ A → s (.some x y h) = 0) ∧
      ∀ (x y : F) (h : VF.toAffine.Nonsingular x y) (hx : x ∈ A), ∃ (hy : y ∈ A)
        (h' : VE.toAffine.Nonsingular (φ ⟨x, hx⟩) (φ ⟨y, hy⟩)),
          s (.some x y h) = .some _ _ h' := by
  subst hF hE
  choose f hf using m2a_exists_red (V := V) (φ := φ) hd
  refine ⟨⟨⟨f, m2a_red_unique (hf 0) (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩, fun P P' =>
    m2a_red_unique (hf _) (m2a_red_add hφ hd (hf P) (hf P'))⟩, ?_, ?_⟩
  · intro x y h hx
    exact m2a_red_unique (hf _) (Or.inr ⟨⟨x, y, h, rfl, hx⟩, rfl⟩)
  · intro x y h hx
    have hy := m2a_y_mem h hx
    have h' := m2a_red_some hd ⟨x, hx⟩ ⟨y, hy⟩ h
    exact ⟨hy, h', m2a_red_unique (hf _) (Or.inl (Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, h, h', rfl, rfl⟩))⟩

end M2aRed

/-- 位数が正であることを付値環の付値で表す -/
theorem m2a_small (x : Pl k K) (g : K) : (g = 0 ∨ 0 < ord x g) ↔ x.O.valuation g < 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have H := isOrd x
  have h1 : ord x 1 = 0 := by
    have := H.mul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    omega
  have hi : ord x g⁻¹ = -ord x g := by
    have := H.mul g g⁻¹ hg (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg, h1] at this
    omega
  have hv : x.O.valuation g < 1 ↔ g⁻¹ ∉ x.O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg))).symm
  rw [hv, H.mem _ (inv_ne_zero hg), hi]
  simp only [hg, false_or]
  omega

/-- 剰余を取る準同型 -/
theorem m2a_res (x : Pl k K) : ∃ φ : x.O →+* k,
    (∀ c, φ ⟨algebraMap k K c, x.const_mem c⟩ = c) ∧
    (∀ t : x.O, (t : K) = algebraMap k K (φ t) ∨ 0 < ord x (t - algebraMap k K (φ t))) ∧
    ∀ t : K, t ∉ x.O → ∀ h : t⁻¹ ∈ x.O, φ ⟨t⁻¹, h⟩ = 0 := by
  have key (t : K) (c : k) : (t = algebraMap k K c ∨ 0 < ord x (t - algebraMap k K c)) ↔
      x.O.valuation (t - algebraMap k K c) < 1 := by
    rw [← m2a_small, sub_eq_zero]
  have ex (t : x.O) := exists_res x (t : K) t.2
  simp only [key] at ex ⊢
  choose f hf hu using ex
  have hc (c : k) : f ⟨algebraMap k K c, x.const_mem c⟩ = c :=
    (hu _ _ (by simp)).symm
  refine ⟨⟨⟨⟨f, ?_⟩, ?_⟩, ?_, ?_⟩, hc, hf, ?_⟩
  · exact (hu _ _ (by simp)).symm
  · intro s t
    refine (hu _ _ ?_).symm
    have e : ((s * t : x.O) : K) - algebraMap k K (f s * f t) =
        (s - algebraMap k K (f s)) * t + algebraMap k K (f s) * (t - algebraMap k K (f t)) := by
      change (s : K) * t - _ = _; rw [map_mul]; ring
    beta_reduce
    rw [e]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hf s) (x.O.valuation_le_one t)
    · rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right ((x.O.valuation_le_one_iff _).mpr (x.const_mem _))
        zero_le (hf t)
  · exact (hu _ _ (by simp)).symm
  · intro s t
    refine (hu _ _ ?_).symm
    have e : ((s + t : x.O) : K) - algebraMap k K (f s + f t) =
        (s - algebraMap k K (f s)) + (t - algebraMap k K (f t)) := by
      change (s : K) + t - _ = _; rw [map_add]; ring
    beta_reduce
    rw [e]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (hf s) (hf t))
  · intro t ht h
    refine (hu _ _ ?_).symm
    have ht0 : t ≠ 0 := fun e => ht (e ▸ x.O.zero_mem)
    beta_reduce
    rw [map_zero, sub_zero, map_inv₀]
    rw [← ValuationSubring.valuation_le_one_iff, not_le] at ht
    exact inv_lt_one_of_one_lt₀ ht

theorem exists_sp (x : Pl k K) : ∃ s, IsSp W x s := by
  obtain ⟨φ, hc, hr, hφ⟩ := m2a_res x
  let i : k →+* x.O := (algebraMap k K).codRestrict x.O.toSubring x.const_mem
  have hi (c : k) : φ (i c) = c := hc c
  have hK : (W.map (i.comp (algebraMap R k))).map x.O.subtype = W.baseChange K := by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext r
    exact (IsScalarTower.algebraMap_apply R k K r).symm
  have hk : (W.map (i.comp (algebraMap R k))).map φ = W.baseChange k := by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext r
    exact hi _
  have hd : (W.baseChange k).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (W.isUnit_Δ.map (algebraMap R k)).ne_zero
  obtain ⟨s, h₀, h₁⟩ := m2a_reduce hφ _ _ hK hk hd
  refine ⟨s, ?_, h₀, ?_⟩
  · intro P
    cases P with
    | zero => exact map_zero s
    | some a b h =>
      obtain ⟨hy, h', e⟩ := h₁ (algebraMap k K a) (algebraMap k K b)
        ((W.toAffine.baseChange_nonsingular (Algebra.ofId k K).injective ..).mpr h) (x.const_mem a)
      refine e.trans ?_
      rw [Affine.Point.some.injEq]
      exact ⟨hc a, hc b⟩
  · intro X Y h hX
    obtain ⟨hY, h', e⟩ := h₁ X Y h hX
    exact ⟨hY, _, _, h', e, hr ⟨X, hX⟩, hr ⟨Y, hY⟩⟩

/-- 特殊化 -/
def sp (x : Pl k K) : Pt W K →+ Pt W k := (exists_sp W x).choose

theorem isSp (x : Pl k K) : IsSp W x (sp W x) := (exists_sp W x).choose_spec

theorem IsSp.unique {x : Pl k K} {s s' : Pt W K →+ Pt W k} (h : IsSp W x s) (h' : IsSp W x s') :
    s = s' := by
  ext P
  cases P with
  | zero => exact (map_zero s).trans (map_zero s').symm
  | some X Y a =>
    by_cases hX : X ∈ x.O
    · obtain ⟨hY, a₁, b₁, h₁, e₁, hx₁, hy₁⟩ := h.reg X Y a hX
      obtain ⟨-, a₂, b₂, h₂, e₂, hx₂, hy₂⟩ := h'.reg X Y a hX
      rw [e₁, e₂, Affine.Point.some.injEq]
      exact ⟨(exists_res x X hX).unique hx₁ hx₂, (exists_res x Y hY).unique hy₁ hy₂⟩
    · rw [h.pole X Y a hX, h'.pole X Y a hX]

/-- 部分体の元が定数に合同なら、制限した場所でも合同 -/
theorem m2b_restr {L : Type} [Field L] [Algebra k L] [FF k L]
    [Algebra L K] [IsScalarTower k L K] [FiniteDimensional L K] (x : Pl k K) (g : L) (a : k)
    (h : algebraMap L K g = algebraMap k K a ∨ 0 < ord x (algebraMap L K g - algebraMap k K a)) :
    g = algebraMap k L a ∨ 0 < ord (restr L x) (g - algebraMap k L a) := by
  rw [IsScalarTower.algebraMap_apply k L K] at h
  rcases h with h | h
  · exact Or.inl ((algebraMap L K).injective h)
  · right
    rw [← map_sub, ord_algebraMap] at h
    by_contra hn
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (not_lt.mp hn))

/-- 特殊化は制限と両立する -/
theorem sp_restr {L : Type} [Field L] [Algebra k L] [Algebra R L] [IsScalarTower R k L] [FF k L]
    [Algebra L K] [IsScalarTower k L K] [FiniteDimensional L K] (γ : Pt W L) (x : Pl k K) :
    sp W x (mp W k (IsScalarTower.toAlgHom k L K) γ) = sp W (restr L x) γ := by
  have H := isSp W x
  have h : IsSp W (restr L x) ((sp W x).comp (mp W k (IsScalarTower.toAlgHom k L K))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro P
      refine Eq.trans ?_ (H.const P)
      refine congrArg (sp W x) ?_
      refine (Affine.Point.map_map _ _ P).trans ?_
      exact congrArg (fun i => mp W k i P) (Subsingleton.elim _ _)
    · intro X Y a hX
      exact H.pole _ _ ((W.toAffine.baseChange_nonsingular
        (IsScalarTower.toAlgHom k L K).injective ..).mpr a) hX
    · intro X Y a hX
      obtain ⟨hY, a₁, b₁, h₁, e₁, hx₁, hy₁⟩ := H.reg _ _ ((W.toAffine.baseChange_nonsingular
        (IsScalarTower.toAlgHom k L K).injective ..).mpr a) hX
      exact ⟨hY, a₁, b₁, h₁, e₁, m2b_restr x X a₁ hx₁, m2b_restr x Y b₁ hy₁⟩
  exact DFunLike.congr_fun (IsSp.unique W h (isSp W (restr L x))) γ

/-- 楕円曲線の関数体と生成点の性質をまとめたもの -/
structure EllField (L : Type) [Field L] [Algebra k L] [Algebra R L] [IsScalarTower R k L] [FF k L]
    (γ : Pt W L) : Prop where
  /-- 場所と点の対応 -/
  bij : Function.Bijective fun Q : Pl k L => sp W Q γ
  /-- 主因子の和は0 -/
  abel : ∀ g : L, g ≠ 0 → ∑ᶠ Q : Pl k L, ord Q g • sp W Q γ = 0
  /-- 直線の因子 -/
  line : ∀ P P' : Pt W k, ∃ g : L, g ≠ 0 ∧ ∀ Q : Pl k L, ord Q g =
    (if sp W Q γ = P then 1 else 0) + (if sp W Q γ = P' then 1 else 0)
      - (if sp W Q γ = P + P' then 1 else 0) - (if sp W Q γ = 0 then 1 else 0)
  deriv : HasInvDeriv k L
  /-- X座標は無限遠点だけに位数2の極を持つ -/
  xpole : ∀ Q : Pl k L, sp W Q γ = 0 → ord Q (xc W γ) = -2
  /-- 生成点の行き先が埋め込みを決める -/
  uniq : ∀ (F : Type) [Field F] [Algebra k F] [Algebra R F] [IsScalarTower R k F]
    (i j : L →ₐ[k] F), mp W k i γ = mp W k j γ → i = j
  /-- 関数体は生成点の座標で生成される -/
  top : ∀ S : IntermediateField k L, (∃ φ : Pt W S, mp W k S.val φ = γ) → S = ⊤
  /-- 定数でない点は埋め込みから来る -/
  lift : ∀ (F : Type) [Field F] [Algebra k F] [Algebra R F] [IsScalarTower R k F] [FF k F]
    (φ : Pt W F), φ ∉ (cst k F W).range →
    ∃ i : L →ₐ[k] F, mp W k i γ = φ ∧
      (letI := i.toRingHom.toAlgebra; FiniteDimensional L F)

section EL

variable (k : Type) [Field k] [Algebra R k] [CharZero k] [IsAlgClosed k]

/-- 楕円曲線の関数体 -/
abbrev EL : Type := (W.baseChange k).toAffine.FunctionField

section M2c

variable {W k}

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in

/-- 座標環の元`p + qY`の関数体での値 -/
theorem m2c_val (p q : k[X]) :
    algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (p • 1 + q • Affine.CoordinateRing.mk _ X) =
    aeval (algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ (C X))) p +
    aeval (algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ (C X))) q *
      algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
        (Affine.CoordinateRing.mk _ X) := by
  have h (p : k[X]) : aeval (algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ (C X))) p =
      algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
        (Affine.CoordinateRing.mk _ (C p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow, map_mul,
        map_pow]
      congr 1
  rw [h, h, Affine.CoordinateRing.smul, Affine.CoordinateRing.smul, mul_one, map_add, map_mul]

theorem m2c_ell (F : Type) [Field F] [Algebra R F] : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap R F)).IsElliptic

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in
/-- 生成点の座標の方程式 -/
theorem m2c_eq {x y : EL W k}
    (hx : x = algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ (C X)))
    (hy : y = algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ X)) :
    y ^ 2 + algebraMap R (EL W k) W.a₁ * x * y + algebraMap R (EL W k) W.a₃ * y -
      (x ^ 3 + algebraMap R (EL W k) W.a₂ * x ^ 2 + algebraMap R (EL W k) W.a₄ * x +
        algebraMap R (EL W k) W.a₆) = 0 := by
  have h : algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (AdjoinRoot.mk (W.baseChange k).toAffine.polynomial (X ^ 2 +
        C (C (algebraMap R k W.a₁) * X + C (algebraMap R k W.a₃)) * X -
        C (X ^ 3 + C (algebraMap R k W.a₂) * X ^ 2 + C (algebraMap R k W.a₄) * X +
          C (algebraMap R k W.a₆)))) = 0 := by
    rw [AdjoinRoot.mk_eq_zero.2 ⟨1, by rw [Affine.polynomial, mul_one]; rfl⟩, map_zero]
  have hc (a : R) : algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (AdjoinRoot.mk (W.baseChange k).toAffine.polynomial (C (C (algebraMap R k a)))) =
      algebraMap R (EL W k) a := by
    rw [IsScalarTower.algebraMap_apply R k (EL W k)]; rfl
  simp only [map_add, map_sub, map_mul, map_pow, hc] at h
  rw [hx, hy]
  linear_combination h

end M2c

instance EL.ff : FF k (EL W k) := by
  set A := (W.baseChange k).toAffine.CoordinateRing
  set x : EL W k := algebraMap A _ (Affine.CoordinateRing.mk _ (C X)) with hx
  set y : EL W k := algebraMap A _ (Affine.CoordinateRing.mk _ X) with hy
  refine ⟨x, ?_, ?_⟩
  · rw [transcendental_iff]
    intro p hp
    have h := m2c_val (W := W) p 0
    rw [← hx, hp, map_zero, zero_mul, add_zero] at h
    exact (Affine.CoordinateRing.smul_basis_eq_zero
      ((IsFractionRing.injective A (EL W k)) (h.trans (map_zero _).symm))).1
  · set L := IntermediateField.adjoin k {x}
    have hxL : x ∈ L := IntermediateField.mem_adjoin_simple_self k x
    have hint : IsIntegral L y := by
      have he := m2c_eq hx hy
      let c (a : R) : L := algebraMap k L (algebraMap R k a)
      have hc (a : R) : algebraMap L (EL W k) (c a) = algebraMap R (EL W k) a := by
        rw [← IsScalarTower.algebraMap_apply k L, ← IsScalarTower.algebraMap_apply R k]
      let x' : L := ⟨x, hxL⟩
      have hx' : algebraMap L (EL W k) x' = x := rfl
      refine ⟨X ^ 2 + (C (c W.a₁ * x' + c W.a₃) * X -
        C (x' ^ 3 + c W.a₂ * x' ^ 2 + c W.a₄ * x' + c W.a₆)), ?_, ?_⟩
      · refine monic_X_pow_add ?_
        compute_degree
        norm_num
      · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, map_add, map_mul,
          map_pow, hc, hx']
        linear_combination he
    have htop : IntermediateField.adjoin L {y} = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hp (p : k[X]) : aeval x p ∈ IntermediateField.adjoin L {y} := by
        have : aeval x p = algebraMap L _ (aeval (⟨x, hxL⟩ : L) p) :=
          (aeval_algebraMap_apply (EL W k) (⟨x, hxL⟩ : L) p)
        rw [this]
        exact IntermediateField.algebraMap_mem _ _
      have hA (a : A) : algebraMap A (EL W k) a ∈ IntermediateField.adjoin L {y} := by
        obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq a
        rw [m2c_val]
        exact add_mem (hp p) (mul_mem (hp q) (IntermediateField.mem_adjoin_simple_self L y))
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
      exact div_mem (hA a) (hA b)
    have := IntermediateField.adjoin.finiteDimensional hint
    rw [htop] at this
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := L) (E := EL W k)).toLinearEquiv

/-- 生成点 -/
theorem exists_gen : ∃ γ : Pt W (EL W k), ∃ h, γ = .some
    (algebraMap (W.baseChange k).toAffine.CoordinateRing _
      (Affine.CoordinateRing.mk _ (C X)))
    (algebraMap (W.baseChange k).toAffine.CoordinateRing _
      (Affine.CoordinateRing.mk _ X)) h :=
  have := m2c_ell (W := W) (EL W k)
  ⟨_, (Affine.equation_iff_nonsingular (W := W.baseChange (EL W k))).1
    ((Affine.equation_iff' _ _).2 (m2c_eq rfl rfl)), rfl⟩

/-- 生成点 -/
def gen : Pt W (EL W k) := (exists_gen W k).choose

/-! #### 座標環のイデアル -/

section M2dIdeal

variable {k : Type} [Field k] {E : WeierstrassCurve.Affine k}

/-- 点に対応する座標環のイデアル 無限遠点には全体を対応させる -/
def m2d_I : E.Point → Ideal E.CoordinateRing
  | .zero => ⊤
  | .some x y _ => Affine.CoordinateRing.XYIdeal E x (C y)

theorem m2d_I_zero : m2d_I (0 : E.Point) = ⊤ := rfl

/-- 2点の和とイデアルの積 -/
theorem m2d_I_add (P P' : E.Point) : ∃ r s : E.CoordinateRing, r ≠ 0 ∧ s ≠ 0 ∧
    Ideal.span {r} * (m2d_I P * m2d_I P') = Ideal.span {s} * m2d_I (P + P') := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    rw [← Affine.Point.zero_def, zero_add, m2d_I_zero, Ideal.top_mul]
  rcases P' with _ | ⟨x₂, y₂, h₂⟩
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    rw [← Affine.Point.zero_def, add_zero, m2d_I_zero, Ideal.mul_top]
  by_cases hxy : x₁ = x₂ ∧ y₁ = E.negY x₂ y₂
  · refine ⟨1, Affine.CoordinateRing.XClass E x₂, one_ne_zero,
      Affine.CoordinateRing.XClass_ne_zero x₂, ?_⟩
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, m2d_I_zero, Ideal.mul_top, Ideal.span_singleton_one,
      Ideal.top_mul]
    obtain ⟨rfl, rfl⟩ := hxy
    exact Affine.CoordinateRing.XYIdeal_neg_mul h₂
  · rw [Affine.Point.add_some hxy]
    exact ⟨_, _, Affine.CoordinateRing.XClass_ne_zero _, Affine.CoordinateRing.YClass_ne_zero _,
      Affine.CoordinateRing.XYIdeal_mul_XYIdeal h₁.1 h₂.1 hxy⟩

/-- 点の列の和とイデアルの積 -/
theorem m2d_I_sum (s : Multiset E.Point) : ∃ r t : E.CoordinateRing, r ≠ 0 ∧ t ≠ 0 ∧
    Ideal.span {r} * (s.map m2d_I).prod = Ideal.span {t} * m2d_I s.sum := by
  induction s using Multiset.induction with
  | empty => exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp [m2d_I_zero]⟩
  | cons P s ih =>
    obtain ⟨r, t, hr, ht, h⟩ := ih
    obtain ⟨r', t', hr', ht', h'⟩ := m2d_I_add P s.sum
    refine ⟨r' * r, t * t', mul_ne_zero hr' hr, mul_ne_zero ht ht', ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc (Ideal.span {t}), ← h', mul_mul_mul_comm, h]
    ring

theorem m2d_some_ne (x y : k) (h : E.Nonsingular x y) (p : E.CoordinateRing) (hp : p ≠ 0)
    (e : Affine.CoordinateRing.XYIdeal E x (C y) = Ideal.span {p}) : False := by
  have h1 : ClassGroup.mk E.FunctionField (Affine.CoordinateRing.XYIdeal' (W := E) h) = 1 :=
    (ClassGroup.mk_eq_one_of_coe_ideal (Affine.CoordinateRing.XYIdeal'_eq (W := E) h)).2 ⟨p, hp, e⟩
  exact Affine.Point.some_ne_zero h ((Affine.Point.toClass_eq_zero (W := E) (.some x y h)).1 h1)

/-- 主イデアル倍して主イデアルになるイデアルは主イデアル -/
theorem m2d_principal {A : Type} [CommRing A] [IsDomain A] (I : Ideal A) (a t : A) (ha : a ≠ 0)
    (ht : t ≠ 0) (e : Ideal.span {a} = Ideal.span {t} * I) : ∃ p, p ≠ 0 ∧ I = Ideal.span {p} := by
  have hm : a ∈ Ideal.span {t} := by
    have h : a ∈ Ideal.span {t} * I := by rw [← e]; exact Ideal.mem_span_singleton_self a
    exact Ideal.mul_le_left h
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.1 hm
  refine ⟨p, left_ne_zero_of_mul ha, ?_⟩
  rw [mul_comm p, ← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_right_inj ht] at e
  exact e.symm

/-- 主イデアルを点のイデアルの積で表したとき、点の和は0 -/
theorem m2d_sum_eq_zero (s : Multiset E.Point) (g : E.CoordinateRing) (hg : g ≠ 0)
    (h : Ideal.span {g} = (s.map m2d_I).prod) : s.sum = 0 := by
  obtain ⟨r, t, hr, ht, e⟩ := m2d_I_sum s
  rw [← h, Ideal.span_singleton_mul_span_singleton] at e
  obtain ⟨p, hp0, hp⟩ := m2d_principal _ _ _ (mul_ne_zero hr hg) ht e
  generalize s.sum = S at hp
  rcases S with _ | ⟨x, y, hxy⟩
  · rfl
  · exact (m2d_some_ne x y hxy p hp0 hp).elim

theorem m2d_I_ne_top (x y : k) (h : E.Nonsingular x y) : m2d_I (.some x y h) ≠ ⊤ := by
  intro ht
  have e := Affine.CoordinateRing.quotientXYIdealEquiv (W' := E) (y := C y) h.1
  have : Subsingleton (E.CoordinateRing ⧸ Affine.CoordinateRing.XYIdeal E x (C y)) :=
    Ideal.Quotient.subsingleton_iff.2 ht
  exact not_subsingleton k e.symm.toEquiv.subsingleton

theorem m2d_I_max (x y : k) (h : E.Nonsingular x y) : (m2d_I (.some x y h)).IsMaximal := by
  have e := Affine.CoordinateRing.quotientXYIdealEquiv (W' := E) (y := C y) h.1
  exact Ideal.Quotient.maximal_of_isField _ (e.toMulEquiv.isField (Field.toIsField k))

/-- 真のイデアルはある点のイデアルに含まれる -/
theorem m2d_exists_le [IsAlgClosed k] [WeierstrassCurve.IsElliptic E] (I : Ideal E.CoordinateRing)
    (hI : I ≠ ⊤) :
    ∃ (x y : k) (h : E.Nonsingular x y), I ≤ m2d_I (.some x y h) := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType k E.CoordinateRing := .trans (S := k[X]) inferInstance inferInstance
  have : Algebra.FiniteType k (E.CoordinateRing ⧸ M) := inferInstance
  have : Module.Finite k (E.CoordinateRing ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  have hs := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := E.CoordinateRing ⧸ M)).2
  obtain ⟨x, hx⟩ := hs (Ideal.Quotient.mk M (Affine.CoordinateRing.mk E (C X)))
  obtain ⟨y, hy⟩ := hs (Ideal.Quotient.mk M (Affine.CoordinateRing.mk E X))
  have hc (c : k) : algebraMap k (E.CoordinateRing ⧸ M) c =
    Ideal.Quotient.mk M (Affine.CoordinateRing.mk E (C (C c))) := rfl
  have he : E.Equation x y := by
    have h : Ideal.Quotient.mk M (AdjoinRoot.mk E.polynomial (X ^ 2 +
        C (C E.a₁ * X + C E.a₃) * X -
        C (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆))) = 0 := by
      rw [AdjoinRoot.mk_eq_zero.2 ⟨1, by rw [Affine.polynomial, mul_one]⟩, map_zero]
    simp only [map_add, map_sub, map_mul, map_pow] at h
    rw [← hx, ← hy, ← hc, ← hc, ← hc, ← hc, ← hc] at h
    rw [Affine.equation_iff']
    apply (algebraMap k (E.CoordinateRing ⧸ M)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_zero]
    linear_combination h
  have hn := (Affine.equation_iff_nonsingular (W := E)).1 he
  refine ⟨x, y, hn, hIM.trans (le_of_eq ?_)⟩
  refine ((m2d_I_max x y hn).eq_of_le hM.ne_top ?_).symm
  refine Ideal.span_le.2 ?_
  rintro _ (rfl | rfl)
  · refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [Affine.CoordinateRing.XClass, C_sub, map_sub, map_sub, ← hx, hc, sub_self]
  · refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [Affine.CoordinateRing.YClass, map_sub, map_sub, ← hy, hc, sub_self]

/-- 0でないイデアルは点のイデアルの積 -/
theorem m2d_exists_prod [IsAlgClosed k] [WeierstrassCurve.IsElliptic E]
    (I : Ideal E.CoordinateRing) :
    I ≠ ⊥ → ∃ s : Multiset E.Point, I = (s.map m2d_I).prod := by
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    intro hI
    by_cases ht : I = ⊤
    · exact ⟨0, by simp [ht]⟩
    obtain ⟨x, y, h, hle⟩ := m2d_exists_le I ht
    have hx := Affine.CoordinateRing.XClass_ne_zero (W' := E) x
    set m := m2d_I (.some x y h) with hm
    set m' := Affine.CoordinateRing.XYIdeal E x (C (E.negY x y))
    set t := Affine.CoordinateRing.XClass E x
    have hmm : m' * m = Ideal.span {t} := Affine.CoordinateRing.XYIdeal_neg_mul h
    -- `I * m' = (t) * J`となる`J`を取る
    obtain ⟨J, hJ⟩ : ∃ J, I * m' = Ideal.span {t} * J := by
      have hle' : I * m' ≤ Ideal.span {t} := by
        rw [← hmm, mul_comm m']
        exact Ideal.mul_mono_left hle
      refine ⟨Submodule.comap (LinearMap.mulLeft E.CoordinateRing t) (I * m'), le_antisymm ?_ ?_⟩
      · intro a ha
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 (hle' ha)
        rw [mul_comm b]
        refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_comm t b]
        exact ha
      · rw [Ideal.span_singleton_mul_le_iff]
        exact fun z hz => hz
    have e : I = J * m := by
      rw [← Ideal.span_singleton_mul_right_inj hx, ← mul_assoc, ← hJ, mul_assoc, hmm, mul_comm]
    have hlt : I < J := by
      refine lt_of_le_of_ne (e.le.trans Ideal.mul_le_left) fun hIJ => ?_
      rw [← hIJ] at e
      obtain ⟨r, hr, hr'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul m I
        (IsNoetherian.noetherian I) (by rw [smul_eq_mul, mul_comm]; exact e.le)
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have h1 : r = 1 := mul_right_cancel₀ ha0 ((hr' a ha).trans (one_mul a).symm)
      exact m2d_I_ne_top x y h ((Ideal.eq_top_iff_one _).2 (h1 ▸ hr))
    obtain ⟨s, hs⟩ := ih J hlt (by rintro rfl; exact hI (by rw [e, Ideal.bot_mul]))
    exact ⟨.some x y h ::ₘ s, by rw [Multiset.map_cons, Multiset.prod_cons, ← hs, e, mul_comm]⟩

end M2dIdeal

/-! #### 位数の基本性質 -/

section M2dOrd

variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] [FF k K]
  (x : Pl k K)

theorem m2d_ord_one : ord x 1 = 0 := by
  have h := (isOrd x).mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

theorem m2d_ord_inv (a : K) (ha : a ≠ 0) : ord x a⁻¹ = -ord x a := by
  have h := (isOrd x).mul a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, m2d_ord_one] at h
  omega

theorem m2d_ord_div (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ord x (a / b) = ord x a - ord x b := by
  rw [div_eq_mul_inv, (isOrd x).mul _ _ ha (inv_ne_zero hb), m2d_ord_inv x b hb]
  ring

theorem m2d_ord_pow (a : K) (ha : a ≠ 0) (n : ℕ) : ord x (a ^ n) = n * ord x a := by
  induction n with
  | zero => simp [m2d_ord_one]
  | succ n ih =>
    rw [pow_succ, (isOrd x).mul _ _ (pow_ne_zero n ha) ha, ih]
    push_cast; ring

theorem m2d_ord_zpow (a : K) (ha : a ≠ 0) (n : ℤ) : ord x (a ^ n) = n * ord x a := by
  rcases n with n | n
  · simpa using m2d_ord_pow x a ha n
  · rw [zpow_negSucc, m2d_ord_inv x _ (pow_ne_zero _ ha), m2d_ord_pow x a ha, Int.negSucc_eq]
    push_cast; ring

/-- 位数が`n`以上であることを付値環への所属で言い換える -/
theorem m2d_le_iff (n : ℤ) : ∃ c : K, c ≠ 0 ∧ ∀ a : K, (a = 0 ∨ n ≤ ord x a) ↔ a * c ∈ x.O := by
  obtain ⟨u, hu, hu1⟩ := (isOrd x).unif
  refine ⟨u ^ (-n), zpow_ne_zero _ hu, fun a => ?_⟩
  by_cases ha : a = 0
  · simp [ha, x.O.zero_mem]
  · rw [(isOrd x).mem _ (mul_ne_zero ha (zpow_ne_zero _ hu)),
      (isOrd x).mul _ _ ha (zpow_ne_zero _ hu), m2d_ord_zpow x u hu, hu1]
    simp only [ha, false_or]
    omega

theorem m2d_le_add {n : ℤ} {a b : K} (ha : a = 0 ∨ n ≤ ord x a) (hb : b = 0 ∨ n ≤ ord x b) :
    a + b = 0 ∨ n ≤ ord x (a + b) := by
  obtain ⟨c, -, h⟩ := m2d_le_iff x n
  rw [h] at ha hb ⊢
  rw [add_mul]
  exact x.O.add_mem _ _ ha hb

theorem m2d_le_mul {n m : ℤ} {a b : K} (ha : a = 0 ∨ n ≤ ord x a) (hb : b = 0 ∨ m ≤ ord x b) :
    a * b = 0 ∨ n + m ≤ ord x (a * b) := by
  rcases ha with rfl | ha
  · simp
  rcases hb with rfl | hb
  · simp
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hb0 : b = 0
  · simp [hb0]
  right
  rw [(isOrd x).mul _ _ ha0 hb0]
  omega

theorem m2d_ord_neg (a : K) : ord x (-a) = ord x a := by
  by_cases ha : a = 0
  · simp [ha]
  have h1 := (isOrd x).mul (-1) (-1) (by simp) (by simp)
  rw [neg_mul_neg, mul_one, m2d_ord_one] at h1
  have h2 := (isOrd x).mul (-1) a (by simp) ha
  rw [neg_one_mul] at h2
  omega

theorem m2d_ord_add {a b : K} (ha : a ≠ 0) (hb : b = 0 ∨ ord x a < ord x b) :
    a + b ≠ 0 ∧ ord x (a + b) = ord x a := by
  rcases hb with rfl | hb
  · simp [ha]
  have h0 : a + b ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_right h, m2d_ord_neg] at hb
    omega
  refine ⟨h0, le_antisymm ?_ ?_⟩
  · by_contra hlt
    have h := m2d_le_add x (n := ord x a + 1) (a := a + b) (b := -b) (Or.inr (by omega))
      (Or.inr (by rw [m2d_ord_neg]; omega))
    rw [add_neg_cancel_right] at h
    rcases h with h | h
    · exact ha h
    · omega
  · rcases m2d_le_add x (n := ord x a) (a := a) (b := b) (Or.inr le_rfl) (Or.inr hb.le) with h | h
    · exact (h0 h).elim
    · exact h

theorem m2d_ord_const (c : k) : ord x (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, (isOrd x).zero]
  have h0 : algebraMap k K c ≠ 0 := by simpa using hc
  have h1 := ((isOrd x).mem _ h0).1 (x.const_mem c)
  have h2 := ((isOrd x).mem _ (inv_ne_zero h0)).1 (by rw [← map_inv₀]; exact x.const_mem _)
  rw [m2d_ord_inv x _ h0] at h2
  omega

/-- 付値環に入る元の剰余は1つだけ -/
theorem m2d_res_unique {z : K} {a b : k} (ha : z = algebraMap k K a ∨ 0 < ord x (z - algebraMap k K a))
    (hb : z = algebraMap k K b ∨ 0 < ord x (z - algebraMap k K b)) : a = b := by
  by_contra hab
  have h0 : algebraMap k K (a - b) ≠ 0 := by simpa [sub_eq_zero] using hab
  have h := m2d_le_add x (n := 1) (a := z - algebraMap k K b) (b := -(z - algebraMap k K a))
    (hb.imp sub_eq_zero.2 (by omega)) (ha.imp (fun h => by rw [sub_eq_zero.2 h, neg_zero])
      (by rw [m2d_ord_neg]; omega))
  have e : z - algebraMap k K b + -(z - algebraMap k K a) = algebraMap k K (a - b) := by
    rw [map_sub]; ring
  rw [e, m2d_ord_const] at h
  rcases h with h | h
  · exact h0 h
  · omega

/-- 定数でない元の多項式の、極での位数 -/
theorem m2d_ord_aeval (z : K) (hz : z ∉ x.O) (p : k[X]) (hp : p ≠ 0) :
    aeval z p ≠ 0 ∧ ord x (aeval z p) = p.natDegree * ord x z := by
  have hz0 : z ≠ 0 := by rintro rfl; exact hz x.O.zero_mem
  have hzn : ord x z < 0 := by
    by_contra h
    exact hz (((isOrd x).mem z hz0).2 (by omega))
  induction hd : p.natDegree generalizing p with
  | zero =>
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hd
    rw [aeval_C, m2d_ord_const]
    refine ⟨fun h => hp ?_, by simp⟩
    rw [(map_eq_zero _).1 h, C_0]
  | succ d ih =>
    have hq : p.divX ≠ 0 := by
      intro h
      rw [divX_eq_zero_iff] at h
      rw [h, natDegree_C] at hd
      omega
    obtain ⟨h1, h2⟩ := ih p.divX hq (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    have h3 : ord x (aeval z p.divX * z) = (d + 1 : ℕ) * ord x z := by
      rw [(isOrd x).mul _ _ h1 hz0, h2]; push_cast; ring
    have h4 := m2d_ord_add x (a := aeval z p.divX * z) (b := algebraMap k K (p.coeff 0))
      (mul_ne_zero h1 hz0) (Or.inr (by
        rw [h3, m2d_ord_const]
        exact mul_neg_of_pos_of_neg (by positivity) hzn))
    have h5 : aeval z p = aeval z p.divX * z + algebraMap k K (p.coeff 0) := by
      conv_lhs => rw [← divX_mul_X_add p]
      simp
    rw [h5, ← h3]
    exact h4

variable {A : Type} [CommRing A] [Algebra A K]

/-- イデアル`I`の位数が`n`であること -/
def m2d_IO (I : Ideal A) (n : ℤ) : Prop :=
  (∀ a ∈ I, algebraMap A K a = 0 ∨ n ≤ ord x (algebraMap A K a)) ∧
    ∃ a ∈ I, algebraMap A K a ≠ 0 ∧ ord x (algebraMap A K a) = n

variable {x}

omit [CharZero k] [IsAlgClosed k] [FF k K] in
theorem m2d_IO.unique {I : Ideal A} {n m : ℤ} (h : m2d_IO x I n) (h' : m2d_IO x I m) : n = m := by
  obtain ⟨h1, a, ha, ha0, rfl⟩ := h
  obtain ⟨h2, b, hb, hb0, rfl⟩ := h'
  exact le_antisymm ((h1 b hb).resolve_left hb0) ((h2 a ha).resolve_left ha0)

theorem m2d_IO.mul {I J : Ideal A} {n m : ℤ} (h : m2d_IO x I n) (h' : m2d_IO x J m) :
    m2d_IO x (I * J) (n + m) := by
  obtain ⟨h1, a, ha, ha0, rfl⟩ := h
  obtain ⟨h2, b, hb, hb0, rfl⟩ := h'
  refine ⟨fun c hc => ?_, a * b, Ideal.mul_mem_mul ha hb, ?_, ?_⟩
  · induction hc using Submodule.mul_induction_on' with
    | mem_mul_mem r hr s hs => rw [map_mul]; exact m2d_le_mul x (h1 r hr) (h2 s hs)
    | add r _ s _ hr hs => rw [map_add]; exact m2d_le_add x hr hs
  · rw [map_mul]; exact mul_ne_zero ha0 hb0
  · rw [map_mul, (isOrd x).mul _ _ ha0 hb0]

theorem m2d_IO.span (hA : ∀ a : A, algebraMap A K a ∈ x.O) (g : A) (hg : algebraMap A K g ≠ 0) :
    m2d_IO x (Ideal.span {g}) (ord x (algebraMap A K g)) := by
  refine ⟨fun a ha => ?_, g, Ideal.mem_span_singleton_self g, hg, rfl⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [map_mul]
  have h : algebraMap A K b = 0 ∨ 0 ≤ ord x (algebraMap A K b) := by
    by_cases hb : algebraMap A K b = 0
    · exact Or.inl hb
    · exact Or.inr (((isOrd x).mem _ hb).1 (hA b))
  simpa using m2d_le_mul x h (Or.inr (le_refl (ord x (algebraMap A K g))))

theorem m2d_IO.top (hA : ∀ a : A, algebraMap A K a ∈ x.O) : m2d_IO x (⊤ : Ideal A) 0 := by
  have h := m2d_IO.span hA 1 (by rw [map_one]; exact one_ne_zero)
  rwa [Ideal.span_singleton_one, map_one, m2d_ord_one] at h

theorem m2d_IO.prod (hA : ∀ a : A, algebraMap A K a ∈ x.O) {ι : Type} (I : ι → Ideal A) (n : ι → ℤ)
    (h : ∀ i, m2d_IO x (I i) (n i)) (s : Multiset ι) :
    m2d_IO x (s.map I).prod (s.map n).sum := by
  induction s using Multiset.induction with
  | empty => simpa [Ideal.one_eq_top] using m2d_IO.top hA
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact (h i).mul ih

/-- 2元で生成されるイデアルの位数 -/
theorem m2d_IO.pair (hA : ∀ a : A, algebraMap A K a ∈ x.O) (f g : A) (hf : algebraMap A K f ≠ 0)
    (hg : algebraMap A K g ≠ 0) :
    m2d_IO x (Ideal.span {f, g}) (min (ord x (algebraMap A K f)) (ord x (algebraMap A K g))) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨b, c, rfl⟩ := Ideal.mem_span_pair.1 ha
    rw [map_add]
    refine m2d_le_add x ?_ ?_
    · exact ((m2d_IO.span hA f hf).1 _ (Ideal.mem_span_singleton'.2 ⟨b, rfl⟩)).imp id
        ((min_le_left _ _).trans)
    · exact ((m2d_IO.span hA g hg).1 _ (Ideal.mem_span_singleton'.2 ⟨c, rfl⟩)).imp id
        ((min_le_right _ _).trans)
  · rcases min_choice (ord x (algebraMap A K f)) (ord x (algebraMap A K g)) with h | h
    · exact ⟨f, Ideal.subset_span (by simp), hf, h.symm⟩
    · exact ⟨g, Ideal.subset_span (by simp), hg, h.symm⟩

end M2dOrd

/-! #### 関数体の場所 -/

section M2dPlace

/-- 生成点のX座標 -/
def m2d_x : EL W k := algebraMap (W.baseChange k).toAffine.CoordinateRing _
  (Affine.CoordinateRing.mk _ (C X))

/-- 生成点のY座標 -/
def m2d_y : EL W k := algebraMap (W.baseChange k).toAffine.CoordinateRing _
  (Affine.CoordinateRing.mk _ X)

theorem m2d_gen : ∃ h, gen W k = .some (m2d_x W k) (m2d_y W k) h := (exists_gen W k).choose_spec

theorem m2d_ell (F : Type) [Field F] [Algebra R F] : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap R F)).IsElliptic

variable {W k}

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in
theorem m2d_inj {r : (W.baseChange k).toAffine.CoordinateRing} (hr : r ≠ 0) :
    algebraMap _ (EL W k) r ≠ 0 :=
  fun h => hr (IsFractionRing.injective _ (EL W k) (h.trans (map_zero _).symm))

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in
theorem m2d_val_C (p : k[X]) : algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
    (Affine.CoordinateRing.mk _ (C p)) = aeval (m2d_x W k) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow, map_mul,
      map_pow]
    congr 1

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in
/-- 座標環の元`p + qY`の関数体での値 -/
theorem m2d_val (p q : k[X]) :
    algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (p • 1 + q • Affine.CoordinateRing.mk _ X) =
    aeval (m2d_x W k) p + aeval (m2d_x W k) q * m2d_y W k := by
  rw [Affine.CoordinateRing.smul, Affine.CoordinateRing.smul, mul_one, map_add, map_mul,
    m2d_val_C, m2d_val_C]
  rfl

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in
theorem m2d_val_X (a : k) : algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
    (Affine.CoordinateRing.XClass _ a) = m2d_x W k - algebraMap k _ a := by
  rw [Affine.CoordinateRing.XClass, m2d_val_C, map_sub, aeval_X, aeval_C]

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in
theorem m2d_val_Y (b : k) : algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
    (Affine.CoordinateRing.YClass _ (C b)) = m2d_y W k - algebraMap k _ b := by
  rw [Affine.CoordinateRing.YClass, map_sub, map_sub, m2d_val_C, aeval_C]
  rfl

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in
theorem m2d_x_trans : Transcendental k (m2d_x W k) := by
  rw [transcendental_iff]
  intro p hp
  have h := m2d_val (W := W) p 0
  rw [hp, map_zero, zero_mul, add_zero] at h
  by_contra hp0
  exact m2d_inj (fun h => hp0 (Affine.CoordinateRing.smul_basis_eq_zero h).1) h

theorem m2d_eqn : m2d_y W k * (m2d_y W k +
      (algebraMap k (EL W k) (algebraMap R k W.a₁) * m2d_x W k +
        algebraMap k (EL W k) (algebraMap R k W.a₃))) =
    aeval (m2d_x W k) (C 1 * X ^ 3 + C (algebraMap R k W.a₂) * X ^ 2 +
      C (algebraMap R k W.a₄) * X + C (algebraMap R k W.a₆)) := by
  obtain ⟨h, -⟩ := m2d_gen W k
  have e : m2d_y W k ^ 2 + algebraMap R (EL W k) W.a₁ * m2d_x W k * m2d_y W k +
      algebraMap R (EL W k) W.a₃ * m2d_y W k -
      (m2d_x W k ^ 3 + algebraMap R (EL W k) W.a₂ * m2d_x W k ^ 2 +
        algebraMap R (EL W k) W.a₄ * m2d_x W k + algebraMap R (EL W k) W.a₆) = 0 :=
    (Affine.equation_iff' _ _).1 h.1
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one,
    ← IsScalarTower.algebraMap_apply R k (EL W k)]
  linear_combination e

/-- 有限の場所での特殊化 -/
theorem m2d_fin (Q : Pl k (EL W k)) (hQ : m2d_x W k ∈ Q.O) : m2d_y W k ∈ Q.O ∧
    ∃ (a b : k) (h' : (W.baseChange k).toAffine.Nonsingular a b),
      sp W Q (gen W k) = .some a b h' ∧
      (m2d_x W k = algebraMap k _ a ∨ 0 < ord Q (m2d_x W k - algebraMap k _ a)) ∧
      (m2d_y W k = algebraMap k _ b ∨ 0 < ord Q (m2d_y W k - algebraMap k _ b)) := by
  obtain ⟨h, e⟩ := m2d_gen W k
  rw [e]
  exact (isSp W Q).reg _ _ h hQ

theorem m2d_zero_iff (Q : Pl k (EL W k)) : sp W Q (gen W k) = 0 ↔ m2d_x W k ∉ Q.O := by
  constructor
  · intro h hx
    obtain ⟨-, a, b, h', e, -⟩ := m2d_fin Q hx
    rw [h] at e
    exact Affine.Point.some_ne_zero h' e.symm
  · intro hx
    obtain ⟨h, e⟩ := m2d_gen W k
    rw [e]
    exact (isSp W Q).pole _ _ h hx

theorem m2d_mem (Q : Pl k (EL W k)) (hQ : m2d_x W k ∈ Q.O)
    (r : (W.baseChange k).toAffine.CoordinateRing) : algebraMap _ (EL W k) r ∈ Q.O := by
  have hp (p : k[X]) : aeval (m2d_x W k) p ∈ Q.O := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Q.O.add_mem _ _ hp hq
    | monomial n a =>
      rw [aeval_monomial]
      exact Q.O.mul_mem _ _ (Q.const_mem a) (pow_mem hQ n)
  obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq r
  rw [m2d_val]
  exact Q.O.add_mem _ _ (hp p) (Q.O.mul_mem _ _ (hp q) (m2d_fin Q hQ).1)

/-- 点のイデアルの位数(正規化前) -/
theorem m2d_IO_pre (Q : Pl k (EL W k)) (hQ : m2d_x W k ∈ Q.O) : ∃ e : ℤ, 0 < e ∧
    ∀ P : Pt W k, m2d_IO Q (m2d_I P) (if sp W Q (gen W k) = P then e else 0) := by
  obtain ⟨hy, a, b, h, e, hxa, hyb⟩ := m2d_fin Q hQ
  have hA := m2d_mem Q hQ
  have nx (a : k) : m2d_x W k - algebraMap k _ a ≠ 0 := by
    rw [← m2d_val_X]; exact m2d_inj (Affine.CoordinateRing.XClass_ne_zero a)
  have ny (b : k) : m2d_y W k - algebraMap k _ b ≠ 0 := by
    rw [← m2d_val_Y]; exact m2d_inj (Affine.CoordinateRing.YClass_ne_zero (C b))
  have hp (a' b' : k) (h' : (W.baseChange k).toAffine.Nonsingular a' b') :
      m2d_IO Q (m2d_I (.some a' b' h')) (min (ord Q (m2d_x W k - algebraMap k _ a'))
        (ord Q (m2d_y W k - algebraMap k _ b'))) := by
    have := m2d_IO.pair hA (Affine.CoordinateRing.XClass _ a')
      (Affine.CoordinateRing.YClass _ (C b')) (by rw [m2d_val_X]; exact nx a')
      (by rw [m2d_val_Y]; exact ny b')
    rwa [m2d_val_X, m2d_val_Y] at this
  have hxa := hxa.resolve_left (fun h => nx a (sub_eq_zero.2 h))
  have hyb := hyb.resolve_left (fun h => ny b (sub_eq_zero.2 h))
  refine ⟨_, lt_min hxa hyb, fun P => ?_⟩
  rw [e]
  rcases P with _ | ⟨a', b', h'⟩
  · rw [if_neg (by exact Affine.Point.some_ne_zero h)]
    exact m2d_IO.top hA
  split_ifs with hP
  · rw [← hP]; exact hp a b h
  · have h0 : min (ord Q (m2d_x W k - algebraMap k _ a')) (ord Q (m2d_y W k - algebraMap k _ b')) =
        0 := by
      have gx := ((isOrd Q).mem _ (nx a')).1 (sub_mem hQ (Q.const_mem a'))
      have gy := ((isOrd Q).mem _ (ny b')).1 (sub_mem hy (Q.const_mem b'))
      refine le_antisymm ?_ (le_min gx gy)
      by_contra hlt
      rw [not_le, lt_min_iff] at hlt
      have e1 := m2d_res_unique Q (Or.inr hxa) (Or.inr hlt.1)
      have e2 := m2d_res_unique Q (Or.inr hyb) (Or.inr hlt.2)
      subst e1 e2
      exact hP rfl
    rw [← h0]; exact hp a' b' h'

omit [CharZero k] in
theorem m2d_span (r : (W.baseChange k).toAffine.CoordinateRing) (hr : r ≠ 0) :
    ∃ s : Multiset (Pt W k), Ideal.span {r} = (s.map m2d_I).prod := by
  have := m2d_ell W k
  exact m2d_exists_prod (E := (W.baseChange k).toAffine) _ (by simpa using hr)

/-- 点のイデアルの位数 -/
theorem m2d_IO_I (Q : Pl k (EL W k)) (hQ : m2d_x W k ∈ Q.O) (P : Pt W k) :
    m2d_IO Q (m2d_I P) (if sp W Q (gen W k) = P then 1 else 0) := by
  obtain ⟨e, he, h⟩ := m2d_IO_pre Q hQ
  have hA := m2d_mem Q hQ
  have hd (r : (W.baseChange k).toAffine.CoordinateRing) (hr : r ≠ 0) :
      e ∣ ord Q (algebraMap _ (EL W k) r) := by
    obtain ⟨s, hs⟩ := m2d_span r hr
    have h1 := m2d_IO.span hA r (m2d_inj hr)
    rw [hs] at h1
    rw [h1.unique (m2d_IO.prod hA _ _ h s)]
    refine Multiset.dvd_sum fun z hz => ?_
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hz
    split_ifs
    · exact dvd_rfl
    · exact dvd_zero e
  obtain ⟨u, hu, hu1⟩ := (isOrd Q).unif
  obtain ⟨α, β, hβ, rfl⟩ :=
    IsFractionRing.div_surjective (A := (W.baseChange k).toAffine.CoordinateRing) u
  have hβ0 : β ≠ 0 := nonZeroDivisors.ne_zero hβ
  have hα0 : α ≠ 0 := by rintro rfl; simp at hu
  rw [m2d_ord_div Q _ _ (m2d_inj hα0) (m2d_inj hβ0)] at hu1
  have h1 : e = 1 := Int.eq_one_of_dvd_one he.le (hu1 ▸ dvd_sub (hd α hα0) (hd β hβ0))
  subst h1
  exact h P

/-- 座標環の元の、有限の場所での位数 -/
theorem m2d_ord_fin (r : (W.baseChange k).toAffine.CoordinateRing) (hr : r ≠ 0)
    (s : Multiset (Pt W k)) (hs : Ideal.span {r} = (s.map m2d_I).prod) (Q : Pl k (EL W k))
    (hQ : m2d_x W k ∈ Q.O) :
    ord Q (algebraMap _ (EL W k) r) = s.count (sp W Q (gen W k)) := by
  have hA := m2d_mem Q hQ
  have h1 := m2d_IO.span hA r (m2d_inj hr)
  rw [hs] at h1
  rw [h1.unique (m2d_IO.prod hA _ _ (m2d_IO_I Q hQ) s)]
  clear h1 hs
  induction s using Multiset.induction with
  | empty => simp
  | cons P s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    push_cast
    ring

/-- 無限遠の場所での座標の位数 -/
theorem m2d_inf_xy (Q : Pl k (EL W k)) (hQ : m2d_x W k ∉ Q.O) : m2d_y W k ≠ 0 ∧
    ord Q (m2d_x W k) < 0 ∧ 2 * ord Q (m2d_y W k) = 3 * ord Q (m2d_x W k) := by
  have hx0 : m2d_x W k ≠ 0 := by intro h; rw [h] at hQ; exact hQ Q.O.zero_mem
  have hxn : ord Q (m2d_x W k) < 0 := by
    by_contra h
    exact hQ (((isOrd Q).mem _ hx0).2 (by omega))
  have hd : (C 1 * X ^ 3 + C (algebraMap R k W.a₂) * X ^ 2 +
      C (algebraMap R k W.a₄) * X + C (algebraMap R k W.a₆)).natDegree = 3 :=
    natDegree_cubic one_ne_zero
  obtain ⟨h0, h1⟩ := m2d_ord_aeval Q (m2d_x W k) hQ _ (ne_zero_of_natDegree_gt (n := 0) (by
    rw [hd]; norm_num))
  rw [hd, ← m2d_eqn] at h1
  rw [← m2d_eqn] at h0
  have hy := left_ne_zero_of_mul h0
  have hz := right_ne_zero_of_mul h0
  rw [(isOrd Q).mul _ _ hy hz] at h1
  have hc (c : k) : algebraMap k (EL W k) c = 0 ∨ 0 ≤ ord Q (algebraMap k (EL W k) c) :=
    Or.inr (m2d_ord_const Q c).ge
  have hm := m2d_le_mul Q (hc (algebraMap R k W.a₁)) (Or.inr (le_refl (ord Q (m2d_x W k))))
  rw [zero_add] at hm
  have hl := m2d_le_add Q hm ((hc (algebraMap R k W.a₃)).imp id hxn.le.trans)
  refine ⟨hy, hxn, ?_⟩
  push_cast at h1
  by_cases hlt : ord Q (m2d_y W k) < ord Q (m2d_x W k)
  · rw [(m2d_ord_add Q hy (hl.imp id hlt.trans_le)).2] at h1
    omega
  · have := (m2d_le_add Q (Or.inr (not_lt.1 hlt)) hl).resolve_left hz
    omega

/-- 座標環の元の、無限遠の場所での位数 -/
theorem m2d_ord_inf (r : (W.baseChange k).toAffine.CoordinateRing) (hr : r ≠ 0) :
    ∃ d : ℤ, ∀ Q : Pl k (EL W k), m2d_x W k ∉ Q.O →
      2 * ord Q (algebraMap _ (EL W k) r) = d * ord Q (m2d_x W k) := by
  obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq r
  rw [m2d_val]
  by_cases hq : q = 0
  · have hp : p ≠ 0 := by rintro rfl; exact hr (by rw [hq]; simp)
    refine ⟨2 * p.natDegree, fun Q hQ => ?_⟩
    rw [hq, map_zero, zero_mul, add_zero, (m2d_ord_aeval Q _ hQ p hp).2]
    ring
  have hb (Q : Pl k (EL W k)) (hQ : m2d_x W k ∉ Q.O) : aeval (m2d_x W k) q * m2d_y W k ≠ 0 ∧
      2 * ord Q (aeval (m2d_x W k) q * m2d_y W k) =
        (2 * q.natDegree + 3) * ord Q (m2d_x W k) := by
    obtain ⟨h1, h2⟩ := m2d_ord_aeval Q _ hQ q hq
    obtain ⟨hy, -, h3⟩ := m2d_inf_xy Q hQ
    refine ⟨mul_ne_zero h1 hy, ?_⟩
    rw [(isOrd Q).mul _ _ h1 hy, h2]
    linear_combination h3
  by_cases hp : p = 0
  · refine ⟨2 * q.natDegree + 3, fun Q hQ => ?_⟩
    rw [hp, map_zero, zero_add, (hb Q hQ).2]
  rcases lt_or_gt_of_ne (show (2 * p.natDegree : ℤ) ≠ 2 * q.natDegree + 3 by omega) with hlt | hlt
  · refine ⟨2 * q.natDegree + 3, fun Q hQ => ?_⟩
    obtain ⟨h1, h2⟩ := m2d_ord_aeval Q _ hQ p hp
    obtain ⟨h3, h4⟩ := hb Q hQ
    have hx := (m2d_inf_xy Q hQ).2.1
    rw [add_comm, (m2d_ord_add Q h3 (Or.inr (by nlinarith))).2, h4]
  · refine ⟨2 * p.natDegree, fun Q hQ => ?_⟩
    obtain ⟨h1, h2⟩ := m2d_ord_aeval Q _ hQ p hp
    obtain ⟨h3, h4⟩ := hb Q hQ
    have hx := (m2d_inf_xy Q hQ).2.1
    rw [(m2d_ord_add Q h1 (Or.inr (by nlinarith))).2, h2]
    ring

theorem m2d_inf_x (Q : Pl k (EL W k)) (hQ : m2d_x W k ∉ Q.O) : ord Q (m2d_x W k) = -2 := by
  obtain ⟨u, hu, hu1⟩ := (isOrd Q).unif
  obtain ⟨α, β, hβ, rfl⟩ :=
    IsFractionRing.div_surjective (A := (W.baseChange k).toAffine.CoordinateRing) u
  have hβ0 : β ≠ 0 := nonZeroDivisors.ne_zero hβ
  have hα0 : α ≠ 0 := by rintro rfl; simp at hu
  rw [m2d_ord_div Q _ _ (m2d_inj hα0) (m2d_inj hβ0)] at hu1
  obtain ⟨d, hd⟩ := m2d_ord_inf α hα0
  obtain ⟨d', hd'⟩ := m2d_ord_inf β hβ0
  obtain ⟨-, hn, h3⟩ := m2d_inf_xy Q hQ
  have h : (d - d') * ord Q (m2d_x W k) = 2 := by
    rw [sub_mul, ← hd Q hQ, ← hd' Q hQ]; omega
  have hle := Int.le_of_dvd two_pos ((neg_dvd).2 (Dvd.intro_left _ h))
  omega

omit [W.IsElliptic] in
/-- 場所は座標環の元の位数で決まる -/
theorem m2d_ext (Q Q' : Pl k (EL W k)) (h : ∀ r : (W.baseChange k).toAffine.CoordinateRing, r ≠ 0 →
    ord Q (algebraMap _ (EL W k) r) = ord Q' (algebraMap _ (EL W k) r)) : Q = Q' := by
  refine Pl.ext' (SetLike.ext fun z => ?_)
  obtain ⟨α, β, hβ, rfl⟩ :=
    IsFractionRing.div_surjective (A := (W.baseChange k).toAffine.CoordinateRing) z
  have hβ0 : β ≠ 0 := nonZeroDivisors.ne_zero hβ
  by_cases hα0 : α = 0
  · simp [hα0, Q.O.zero_mem, Q'.O.zero_mem]
  have hz := div_ne_zero (m2d_inj hα0) (m2d_inj hβ0)
  rw [(isOrd Q).mem _ hz, (isOrd Q').mem _ hz, m2d_ord_div Q _ _ (m2d_inj hα0) (m2d_inj hβ0),
    m2d_ord_div Q' _ _ (m2d_inj hα0) (m2d_inj hβ0), h α hα0, h β hβ0]

/-- 有限の点の上の場所の存在 -/
theorem m2d_exists_fin (a b : k) (h : (W.baseChange k).toAffine.Nonsingular a b) :
    ∃ Q : Pl k (EL W k), sp W Q (gen W k) = .some a b h := by
  set A := (W.baseChange k).toAffine.CoordinateRing
  let e : A ≃+* (algebraMap A (EL W k)).range :=
    RingEquiv.ofBijective (algebraMap A (EL W k)).rangeRestrict
      ⟨fun u v huv => IsFractionRing.injective A (EL W k) (congrArg Subtype.val huv),
        (algebraMap A (EL W k)).rangeRestrict_surjective⟩
  let I := (m2d_I (.some a b h)).comap e.symm.toRingHom
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I
    (Ideal.comap_ne_top _ (m2d_I_ne_top a b h))
  have hmem (r : A) : algebraMap A (EL W k) r ∈ B := hAB ⟨r, rfl⟩
  have hnon (r : A) (hr : r ∈ m2d_I (.some a b h)) : B.valuation (algebraMap A (EL W k) r) < 1 := by
    refine (ValuationSubring.mem_nonunits_iff _).1 (hIB ⟨e r, ?_, rfl⟩)
    change e.symm (e r) ∈ m2d_I (.some a b h)
    rwa [e.symm_apply_apply]
  have hinv (r : A) (hr : r ∈ m2d_I (.some a b h)) (hr0 : r ≠ 0) :
      (algebraMap A (EL W k) r)⁻¹ ∉ B := by
    intro hi
    have h1 := (B.valuation_le_one_iff _).2 hi
    have h2 := mul_lt_one_of_lt_of_le (hnon r hr) h1
    rw [← map_mul, mul_inv_cancel₀ (m2d_inj hr0), map_one] at h2
    exact lt_irrefl _ h2
  have hX : Affine.CoordinateRing.XClass (W.baseChange k).toAffine a ∈ m2d_I (.some a b h) :=
    Ideal.subset_span (by simp)
  have hY : Affine.CoordinateRing.YClass (W.baseChange k).toAffine (C b) ∈ m2d_I (.some a b h) :=
    Ideal.subset_span (by simp)
  let Q : Pl k (EL W k) := ⟨B, fun c => by
    have := hmem (Affine.CoordinateRing.mk _ (C (C c)))
    rwa [m2d_val_C, aeval_C] at this, by
    rintro rfl
    exact hinv _ hX (Affine.CoordinateRing.XClass_ne_zero a) (ValuationSubring.mem_top _)⟩
  have hpos (r : A) (hr : r ∈ m2d_I (.some a b h)) (hr0 : r ≠ 0) :
      0 < ord Q (algebraMap A (EL W k) r) := by
    have h1 : 0 ≤ ord Q (algebraMap A (EL W k) r) :=
      ((isOrd Q).mem _ (m2d_inj hr0)).1 (hmem r)
    have h2 : ¬ 0 ≤ -ord Q (algebraMap A (EL W k) r) := fun h =>
      hinv r hr hr0 (((isOrd Q).mem _ (inv_ne_zero (m2d_inj hr0))).2
        (h.trans_eq (m2d_ord_inv Q _ (m2d_inj hr0)).symm))
    omega
  have hx := hpos _ hX (Affine.CoordinateRing.XClass_ne_zero a)
  have hy := hpos _ hY (Affine.CoordinateRing.YClass_ne_zero (C b))
  rw [m2d_val_X] at hx
  rw [m2d_val_Y] at hy
  obtain ⟨-, a', b', h', e', hxa, hyb⟩ := m2d_fin Q (hmem _)
  have e1 := m2d_res_unique Q hxa (Or.inr hx)
  have e2 := m2d_res_unique Q hyb (Or.inr hy)
  subst e1 e2
  exact ⟨Q, e'⟩

end M2dPlace

theorem gen_bij : Function.Bijective fun Q : Pl k (EL W k) => sp W Q (gen W k) := by
  constructor
  · intro Q Q' h
    change sp W Q (gen W k) = sp W Q' (gen W k) at h
    refine m2d_ext Q Q' fun r hr => ?_
    by_cases hQ : m2d_x W k ∈ Q.O
    · have hQ' : m2d_x W k ∈ Q'.O := by
        by_contra hn
        exact (m2d_zero_iff Q).1 (h.trans ((m2d_zero_iff Q').2 hn)) hQ
      obtain ⟨s, hs⟩ := m2d_span r hr
      rw [m2d_ord_fin r hr s hs Q hQ, m2d_ord_fin r hr s hs Q' hQ', h]
    · have hQ' : m2d_x W k ∉ Q'.O := (m2d_zero_iff Q').1 (h.symm.trans ((m2d_zero_iff Q).2 hQ))
      obtain ⟨d, hd⟩ := m2d_ord_inf r hr
      have h1 := hd Q hQ
      have h2 := hd Q' hQ'
      rw [m2d_inf_x Q hQ] at h1
      rw [m2d_inf_x Q' hQ'] at h2
      omega
  · intro P
    rcases P with _ | ⟨a, b, h⟩
    · obtain ⟨Q, hQ⟩ := exists_pole (m2d_x W k) m2d_x_trans
      refine ⟨Q, (m2d_zero_iff Q).2 fun h => ?_⟩
      have h0 : m2d_x W k ≠ 0 := by intro h; rw [h, (isOrd Q).zero] at hQ; omega
      have := ((isOrd Q).mem _ h0).1 h
      omega
    · exact m2d_exists_fin a b h

/-- 1点の指示関数の和は1 -/
theorem m2d_delta {G : Type} [DecidableEq G] (a : G) :
    (Function.support fun p => if p = a then (1 : ℤ) else 0).Finite ∧
    ∑ᶠ p, (if p = a then (1 : ℤ) else 0) = 1 := by
  refine ⟨(Set.finite_singleton a).subset fun p hp => ?_, ?_⟩
  · by_contra h
    exact hp (if_neg h)
  · rw [finsum_eq_single _ a fun p hp => if_neg hp, if_pos rfl]

theorem gen_line (P P' : Pt W k) : ∃ g : EL W k, g ≠ 0 ∧ ∀ Q : Pl k (EL W k), ord Q g =
    (if sp W Q (gen W k) = P then 1 else 0) + (if sp W Q (gen W k) = P' then 1 else 0)
      - (if sp W Q (gen W k) = P + P' then 1 else 0) - (if sp W Q (gen W k) = 0 then 1 else 0) := by
  obtain ⟨r, s, hr, hs, e⟩ := m2d_I_add P P'
  have hg := div_ne_zero (m2d_inj hs) (m2d_inj hr)
  refine ⟨_, hg, ?_⟩
  -- 有限の場所ではイデアルの等式から従う
  have hfin (Q : Pl k (EL W k)) (hQ : sp W Q (gen W k) ≠ 0) :
      ord Q (algebraMap _ (EL W k) s / algebraMap _ (EL W k) r) =
      (if sp W Q (gen W k) = P then 1 else 0) + (if sp W Q (gen W k) = P' then 1 else 0)
        - (if sp W Q (gen W k) = P + P' then 1 else 0)
        - (if sp W Q (gen W k) = 0 then 1 else 0) := by
    have hx : m2d_x W k ∈ Q.O := by
      by_contra h
      exact hQ ((m2d_zero_iff Q).2 h)
    have hA := m2d_mem Q hx
    have h1 := (m2d_IO.span hA r (m2d_inj hr)).mul ((m2d_IO_I Q hx P).mul (m2d_IO_I Q hx P'))
    rw [e] at h1
    have h2 := h1.unique ((m2d_IO.span hA s (m2d_inj hs)).mul (m2d_IO_I Q hx (P + P')))
    rw [m2d_ord_div Q _ _ (m2d_inj hs) (m2d_inj hr), if_neg hQ]
    linarith
  -- 無限遠の場所では位数の総和が0であることから従う
  intro Q
  by_cases hQ : sp W Q (gen W k) = 0
  swap
  · exact hfin Q hQ
  let f (p : Pt W k) : ℤ := (if p = P then 1 else 0) + (if p = P' then 1 else 0)
    - (if p = P + P' then 1 else 0) - (if p = 0 then 1 else 0)
  have hf : (Function.support f).Finite ∧ ∑ᶠ p, f p = 0 := by
    obtain ⟨a1, a2⟩ := m2d_delta P
    obtain ⟨b1, b2⟩ := m2d_delta P'
    obtain ⟨c1, c2⟩ := m2d_delta (P + P')
    obtain ⟨d1, d2⟩ := m2d_delta (0 : Pt W k)
    have ab := (a1.union b1).subset (Function.support_add _ _)
    have abc := (ab.union c1).subset (Function.support_sub _ _)
    have abcd := (abc.union d1).subset (Function.support_sub _ _)
    refine ⟨abcd, ?_⟩
    have := finsum_sub_distrib abc d1
    have h2 := finsum_sub_distrib ab c1
    have h3 := finsum_add_distrib a1 b1
    rw [this, h2, h3, a2, b2, c2, d2]
    norm_num
  have h1 : ∑ᶠ Q : Pl k (EL W k), f (sp W Q (gen W k)) = 0 :=
    (finsum_comp (g := f) _ (gen_bij W k)).trans hf.2
  have h2 := sum_ord (k := k) _ hg
  have h3 := finsum_sub_distrib (finite_ord (k := k) _ hg)
    (hf.1.preimage (gen_bij W k).1.injOn)
  rw [h2] at h3
  have h4 : ∑ᶠ Q : Pl k (EL W k), (ord Q (algebraMap _ (EL W k) s / algebraMap _ (EL W k) r) -
      f (sp W Q (gen W k))) = 0 - 0 := h3.trans (congrArg _ h1)
  rw [finsum_eq_single _ Q fun Q' hQ' => sub_eq_zero.2 (hfin Q' fun h =>
    hQ' ((gen_bij W k).1 (h.trans hQ.symm)))] at h4
  linarith

theorem m2d_abel_ring (r : (W.baseChange k).toAffine.CoordinateRing) (hr : r ≠ 0) :
    ∑ᶠ Q : Pl k (EL W k), ord Q (algebraMap _ (EL W k) r) • sp W Q (gen W k) = 0 := by
  obtain ⟨s, hs⟩ := m2d_span r hr
  have h (Q : Pl k (EL W k)) : ord Q (algebraMap _ (EL W k) r) • sp W Q (gen W k) =
      s.count (sp W Q (gen W k)) • sp W Q (gen W k) := by
    by_cases hQ : m2d_x W k ∈ Q.O
    · rw [m2d_ord_fin r hr s hs Q hQ, natCast_zsmul]
    · rw [(m2d_zero_iff Q).2 hQ, smul_zero, smul_zero]
  rw [finsum_congr h, finsum_comp (g := fun p : Pt W k => s.count p • p) _ (gen_bij W k),
    finsum_eq_sum_of_support_subset (s := s.toFinset), ← Finset.sum_multiset_count]
  · exact m2d_sum_eq_zero s r hr hs
  · intro p hp
    by_contra hn
    refine hp ?_
    have : p ∉ s := fun h => hn (by simpa using h)
    simp [this]

theorem gen_abel (g : EL W k) (hg : g ≠ 0) :
    ∑ᶠ Q : Pl k (EL W k), ord Q g • sp W Q (gen W k) = 0 := by
  obtain ⟨α, β, hβ, rfl⟩ :=
    IsFractionRing.div_surjective (A := (W.baseChange k).toAffine.CoordinateRing) g
  have hβ0 : β ≠ 0 := nonZeroDivisors.ne_zero hβ
  have hα0 : α ≠ 0 := by rintro rfl; simp at hg
  have hs (r : (W.baseChange k).toAffine.CoordinateRing) (hr : r ≠ 0) :
      (Function.support fun Q : Pl k (EL W k) =>
        ord Q (algebraMap _ (EL W k) r) • sp W Q (gen W k)).Finite := by
    refine (finite_ord (k := k) _ (m2d_inj hr)).subset fun Q hQ h => hQ ?_
    change ord Q _ • _ = _
    rw [h, zero_smul]
  rw [finsum_congr fun Q => by
    rw [m2d_ord_div Q _ _ (m2d_inj hα0) (m2d_inj hβ0), sub_smul],
    finsum_sub_distrib (hs α hα0) (hs β hβ0), m2d_abel_ring W k α hα0, m2d_abel_ring W k β hβ0,
    sub_zero]

theorem gen_xpole (Q : Pl k (EL W k)) (h : sp W Q (gen W k) = 0) :
    ord Q (xc W (gen W k)) = -2 := by
  have h1 := m2d_inf_x Q ((m2d_zero_iff Q).1 h)
  obtain ⟨h2, e⟩ := m2d_gen W k
  rw [e]
  exact h1

section m2e_Local

variable {k L : Type} [Field k] [Field L] [Algebra k L] {Q : Pl k L}

theorem m2e_const (c : k) : Q.O.valuation (algebraMap k L c) ≤ 1 :=
  (Q.O.valuation_le_one_iff _).2 (Q.const_mem c)

theorem m2e_const_eq {c : k} (hc : c ≠ 0) : Q.O.valuation (algebraMap k L c) = 1 := by
  refine le_antisymm (m2e_const c) ?_
  have h := m2e_const (Q := Q) c⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using hc)] at h
  exact h

theorem m2e_mul {g h : L} (hg : Q.O.valuation g ≤ 1) (hh : Q.O.valuation h < 1) : Q.O.valuation (g * h) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hg zero_le hh

theorem m2e_add {g h : L} (hg : Q.O.valuation g < 1) (hh : Q.O.valuation h < 1) : Q.O.valuation (g + h) < 1 :=
  Valuation.map_add_lt _ hg hh

theorem m2e_unit {c : k} {g : L} (hc : c ≠ 0) (hg : Q.O.valuation g < 1) : Q.O.valuation (algebraMap k L c + g) = 1 := by
  rw [Valuation.map_add_eq_of_lt_left _ (by rwa [m2e_const_eq hc]), m2e_const_eq hc]

/-- `S`の元と定数から、和、積、単数の逆元で作られる元 -/
inductive m2e_Gen (Q : Pl k L) (S : Set L) : L → Prop
  | const (c : k) : m2e_Gen Q S (algebraMap k L c)
  | base {g : L} : g ∈ S → m2e_Gen Q S g
  | add {g h : L} : m2e_Gen Q S g → m2e_Gen Q S h → m2e_Gen Q S (g + h)
  | mul {g h : L} : m2e_Gen Q S g → m2e_Gen Q S h → m2e_Gen Q S (g * h)
  | inv {g : L} : m2e_Gen Q S g → Q.O.valuation g = 1 → m2e_Gen Q S g⁻¹

variable {S : Set L}

theorem m2e_Gen.neg {g : L} (h : m2e_Gen Q S g) : m2e_Gen Q S (-g) := by
  have := (m2e_Gen.const (Q := Q) (S := S) (-1)).mul h
  simpa using this

theorem m2e_Gen.sub {g h : L} (hg : m2e_Gen Q S g) (hh : m2e_Gen Q S h) : m2e_Gen Q S (g - h) :=
  sub_eq_add_neg g h ▸ hg.add hh.neg

theorem m2e_Gen.pow {g : L} (hg : m2e_Gen Q S g) (n : ℕ) : m2e_Gen Q S (g ^ n) := by
  induction n with
  | zero => simpa using m2e_Gen.const (Q := Q) (S := S) 1
  | succ n ih => rw [pow_succ]; exact ih.mul hg

theorem m2e_Gen.le {g : L} (h : m2e_Gen Q S g) (hS : ∀ s ∈ S, Q.O.valuation s ≤ 1) : Q.O.valuation g ≤ 1 := by
  induction h with
  | const c => exact m2e_const c
  | base h => exact hS _ h
  | add _ _ h₁ h₂ => exact Valuation.map_add_le _ h₁ h₂
  | mul _ _ h₁ h₂ => rw [map_mul]; exact mul_le_one' h₁ h₂
  | inv _ h _ => rw [map_inv₀, h, inv_one]

theorem m2e_Gen.deriv {g : L} (h : m2e_Gen Q S g) (hS : ∀ s ∈ S, Q.O.valuation s ≤ 1) (D : Derivation k L L)
    (hD : ∀ s ∈ S, Q.O.valuation (D s) ≤ 1) : Q.O.valuation (D g) ≤ 1 := by
  induction h with
  | const c => simp
  | base h => exact hD _ h
  | add _ _ h₁ h₂ => rw [map_add]; exact Valuation.map_add_le _ h₁ h₂
  | mul h h' h₁ h₂ =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
    exacts [mul_le_one' (h.le hS) h₂, mul_le_one' (h'.le hS) h₁]
  | inv _ h h₁ =>
    rw [D.leibniz_inv, smul_eq_mul, map_mul, Valuation.map_neg, map_pow, map_inv₀, h]
    simpa using h₁

/-- 剰余を引くと`u`で割り切れる -/
theorem m2e_Gen.div {u : L} (hu : Q.O.valuation u < 1) (hS' : ∀ s ∈ S, Q.O.valuation s ≤ 1)
    (hS : ∀ s ∈ S, ∃ (c : k) (t : L), m2e_Gen Q S t ∧ s = algebraMap k L c + u * t)
    {g : L} (h : m2e_Gen Q S g) :
    ∃ (c : k) (t : L), m2e_Gen Q S t ∧ g = algebraMap k L c + u * t := by
  induction h with
  | const c => exact ⟨c, _, .const 0, by simp⟩
  | base h => exact hS _ h
  | add _ _ h₁ h₂ =>
    obtain ⟨c, t, ht, rfl⟩ := h₁
    obtain ⟨d, s, hs, rfl⟩ := h₂
    exact ⟨c + d, t + s, ht.add hs, by rw [map_add]; ring⟩
  | mul h h' h₁ h₂ =>
    obtain ⟨c, t, ht, rfl⟩ := h₁
    obtain ⟨d, s, hs, rfl⟩ := h₂
    exact ⟨c * d, _, ((m2e_Gen.const c).mul hs).add (ht.mul h'), by rw [map_mul]; ring⟩
  | @inv g h h₀ h₁ =>
    obtain ⟨c, t, ht, e⟩ := h₁
    have hc : c ≠ 0 := by
      rintro rfl
      rw [e, map_zero, zero_add, mul_comm] at h₀
      exact (m2e_mul (ht.le hS') hu).ne h₀
    have hc' : algebraMap k L c ≠ 0 := by simpa using hc
    have hg : g ≠ 0 := by rintro rfl; simp at h₀
    refine ⟨c⁻¹, _, (((m2e_Gen.const c⁻¹).mul ht).mul (h.inv h₀)).neg, ?_⟩
    rw [map_inv₀]
    field_simp
    linear_combination -e

variable [CharZero k] [IsAlgClosed k] [FF k L]

theorem m2e_lt {g : L} (hg : g ≠ 0) : Q.O.valuation g < 1 ↔ 0 < ord Q g := by
  have h := (isOrd Q).mem g⁻¹ (inv_ne_zero hg)
  have h₁ := (isOrd Q).mul g g⁻¹ hg (inv_ne_zero hg)
  have h₂ := (isOrd Q).mul 1 1 one_ne_zero one_ne_zero
  rw [mul_inv_cancel₀ hg] at h₁
  rw [mul_one] at h₂
  rw [← Q.O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using hg)] at h
  rw [← not_le, h]
  omega

theorem m2e_le {g : L} (hg : g ≠ 0) : Q.O.valuation g ≤ 1 ↔ 0 ≤ ord Q g := by
  rw [Q.O.valuation_le_one_iff, (isOrd Q).mem g hg]

theorem m2e_eq {g : L} (hg : g ≠ 0) : Q.O.valuation g = 1 ↔ ord Q g = 0 := by
  have h := m2e_le (Q := Q) hg
  have h' := m2e_lt (Q := Q) hg
  rw [le_iff_lt_or_eq, h'] at h
  constructor
  · intro e
    have := h.1 (.inr e)
    have : ¬ 0 < ord Q g := fun h => (h'.2 h).ne e
    omega
  · intro e
    exact (h.2 e.ge).resolve_left (by omega)

theorem m2e_res {g : L} (hg : Q.O.valuation g ≤ 1) : ∃ c : k, Q.O.valuation (g - algebraMap k L c) < 1 := by
  obtain ⟨c, h, _⟩ := exists_res Q g ((Q.O.valuation_le_one_iff _).1 hg)
  refine ⟨c, ?_⟩
  by_cases e : g - algebraMap k L c = 0
  · rw [e, map_zero]; exact zero_lt_one
  · exact (m2e_lt e).2 (h.resolve_left fun h => e (sub_eq_zero.2 h))

/-- 0でない元は`u`のべきと単数の積になる -/
theorem m2e_Gen.factor {u : L} (hu₀ : u ≠ 0) (hu : Q.O.valuation u < 1) (hS' : ∀ s ∈ S, Q.O.valuation s ≤ 1)
    (hS : ∀ s ∈ S, ∃ (c : k) (t : L), m2e_Gen Q S t ∧ s = algebraMap k L c + u * t) (n : ℕ) :
    ∀ g : L, m2e_Gen Q S g → g ≠ 0 → ord Q g ≤ n →
      ∃ (m : ℕ) (v : L), m2e_Gen Q S v ∧ Q.O.valuation v = 1 ∧ g = u ^ m * v := by
  induction n with
  | zero =>
    intro g hg h₀ hn
    have := (m2e_le h₀).1 (hg.le hS')
    exact ⟨0, g, hg, (m2e_eq h₀).2 (by simp at hn; omega), by simp⟩
  | succ n ih =>
    intro g hg h₀ hn
    by_cases h₁ : Q.O.valuation g = 1
    · exact ⟨0, g, hg, h₁, by simp⟩
    · obtain ⟨c, t, ht, e⟩ := hg.div hu hS' hS
      have hc : c = 0 := by
        by_contra hc
        exact h₁ (e ▸ m2e_unit hc (by rw [mul_comm]; exact m2e_mul (ht.le hS') hu))
      rw [hc, map_zero, zero_add] at e
      have ht₀ : t ≠ 0 := by rintro rfl; exact h₀ (by simpa using e)
      have h₂ := (isOrd Q).mul u t hu₀ ht₀
      have h₃ := (m2e_lt hu₀).1 hu
      rw [← e] at h₂
      obtain ⟨m, v, hv, hv', e'⟩ := ih t ht ht₀ (by push_cast at hn; omega)
      exact ⟨m + 1, v, hv, hv', by rw [e, e', pow_succ]; ring⟩

/-- 局所環の生成元と一意化元が分かれば、微分は場所を保つ -/
theorem m2e_local {u : L} (hu₀ : u ≠ 0) (hu : Q.O.valuation u < 1) (hS' : ∀ s ∈ S, Q.O.valuation s ≤ 1)
    (hS : ∀ s ∈ S, ∃ (c : k) (t : L), m2e_Gen Q S t ∧ s = algebraMap k L c + u * t)
    (hL : IntermediateField.adjoin k S = ⊤) (D : Derivation k L L)
    (hD : ∀ s ∈ S, Q.O.valuation (D s) ≤ 1) (hDu : Q.O.valuation (D u) = 1) :
    (∀ g ∈ Q.O, D g ∈ Q.O) ∧ ∃ u : L, ord Q u = 1 ∧ D u ≠ 0 ∧ ord Q (D u) = 0 := by
  have hord := (m2e_lt hu₀).1 hu
  -- すべての元は商の形に書ける
  have hfrac : ∀ g : L, ∃ a s : L, m2e_Gen Q S a ∧ m2e_Gen Q S s ∧ s ≠ 0 ∧ g = a / s := by
    intro g
    have hg : g ∈ IntermediateField.adjoin k S := hL ▸ IntermediateField.mem_top
    induction hg using IntermediateField.adjoin_induction with
    | mem x hx => exact ⟨x, _, .base hx, .const 1, by simp, by simp⟩
    | algebraMap c => exact ⟨_, _, .const c, .const 1, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, s, ha, hs, h, rfl⟩ := hx
      obtain ⟨b, t, hb, ht, h', rfl⟩ := hy
      exact ⟨_, _, (ha.mul ht).add (hs.mul hb), hs.mul ht, mul_ne_zero h h', by field_simp⟩
    | inv x _ hx =>
      obtain ⟨a, s, ha, hs, h, rfl⟩ := hx
      by_cases h' : a = 0
      · exact ⟨_, _, .const 0, .const 1, by simp, by simp [h']⟩
      · exact ⟨_, _, hs, ha, h', by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, s, ha, hs, h, rfl⟩ := hx
      obtain ⟨b, t, hb, ht, h', rfl⟩ := hy
      exact ⟨_, _, ha.mul hb, hs.mul ht, mul_ne_zero h h', by field_simp⟩
  have hfac : ∀ g : L, g ≠ 0 → ∃ (m n : ℕ) (v : L), m2e_Gen Q S v ∧ Q.O.valuation v = 1 ∧
      g * u ^ n = u ^ m * v := by
    intro g hg
    obtain ⟨a, s, ha, hs, h, rfl⟩ := hfrac g
    have ha₀ : a ≠ 0 := by rintro rfl; simp at hg
    obtain ⟨m, v, hv, hv', e⟩ := m2e_Gen.factor hu₀ hu hS' hS _ a ha ha₀ (Int.self_le_toNat _)
    obtain ⟨n, w, hw, hw', e'⟩ := m2e_Gen.factor hu₀ hu hS' hS _ s hs h (Int.self_le_toNat _)
    refine ⟨m, n, _, hv.mul (hw.inv hw'), by simp [hv', hw'], ?_⟩
    have : w ≠ 0 := by rintro rfl; simp at hw'
    rw [e, e']
    field_simp
  have hpow : ∀ n : ℕ, ord Q (u ^ n) = n * ord Q u := by
    intro n
    induction n with
    | zero => simp [(m2e_eq (Q := Q) one_ne_zero).1 (map_one _)]
    | succ n ih => rw [pow_succ, (isOrd Q).mul _ _ (pow_ne_zero _ hu₀) hu₀, ih]; push_cast; ring
  have hval : ∀ g : L, g ≠ 0 → ∀ (m n : ℕ) (v : L), Q.O.valuation v = 1 → g * u ^ n = u ^ m * v →
      ord Q g = (m - n) * ord Q u := by
    intro g hg m n v hv e
    have hv₀ : v ≠ 0 := by rintro rfl; simp at hv
    have h := (isOrd Q).mul g _ hg (pow_ne_zero n hu₀)
    rw [e, (isOrd Q).mul _ v (pow_ne_zero m hu₀) hv₀, (m2e_eq hv₀).1 hv, hpow, hpow] at h
    linear_combination -h
  constructor
  · intro g hg
    by_cases hg₀ : g = 0
    · rw [hg₀, map_zero]; exact Q.O.zero_mem
    obtain ⟨m, n, v, hv, hv', e⟩ := hfac g hg₀
    have h := hval g hg₀ m n v hv' e
    have h' := ((isOrd Q).mem g hg₀).1 hg
    have hmn : n ≤ m := by
      by_contra hmn
      have : (m : ℤ) - n < 0 := by omega
      nlinarith
    have hg' : g = u ^ (m - n) * v := by
      apply mul_right_cancel₀ (pow_ne_zero n hu₀)
      rw [e, ← Nat.sub_add_cancel hmn, pow_add, Nat.add_sub_cancel]; ring
    rw [← Q.O.valuation_le_one_iff, hg', D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul]
    have hun : ∀ n : ℕ, Q.O.valuation (u ^ n) ≤ 1 := fun n => by
      rw [map_pow]; exact pow_le_one' hu.le n
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact mul_le_one' (hun _) (hv.deriv hS' D hD)
    · rw [map_mul, hv', one_mul, nsmul_eq_mul, map_mul, smul_eq_mul, map_mul, hDu, mul_one]
      refine mul_le_one' ?_ (hun _)
      simp
  · have hDu₀ : D u ≠ 0 := by intro h; rw [h] at hDu; simp at hDu
    refine ⟨u, ?_, hDu₀, (m2e_eq hDu₀).1 hDu⟩
    obtain ⟨t, ht₀, ht⟩ := (isOrd Q).unif
    obtain ⟨m, n, v, hv, hv', e⟩ := hfac t ht₀
    have h := hval t ht₀ m n v hv' e
    rw [ht] at h
    exact Int.eq_one_of_dvd_one hord.le ⟨_, h.trans (mul_comm _ _)⟩

omit [CharZero k] [IsAlgClosed k] [FF k L] in
theorem m2e_div {s p A B : L} (hB : B ≠ 0) (h : s * B = -(p * A)) : s = p * -(A * B⁻¹) := by
  field_simp
  linear_combination h

/-- 有限の点 -/
theorem m2e_affine {a₁ a₂ a₃ a₄ a₆ a b : k} {p q : L} (hp : Q.O.valuation p < 1)
    (hq : Q.O.valuation q < 1) (D : Derivation k L L)
    (E : (algebraMap k L b + q) ^ 2 + algebraMap k L a₁ * (algebraMap k L a + p) *
      (algebraMap k L b + q) + algebraMap k L a₃ * (algebraMap k L b + q) =
      (algebraMap k L a + p) ^ 3 + algebraMap k L a₂ * (algebraMap k L a + p) ^ 2 +
      algebraMap k L a₄ * (algebraMap k L a + p) + algebraMap k L a₆)
    (hDp : D p = 2 * (algebraMap k L b + q) + algebraMap k L a₁ * (algebraMap k L a + p) +
      algebraMap k L a₃)
    (hDq : D q = 3 * (algebraMap k L a + p) ^ 2 + 2 * algebraMap k L a₂ * (algebraMap k L a + p) +
      algebraMap k L a₄ - algebraMap k L a₁ * (algebraMap k L b + q))
    (hL : IntermediateField.adjoin k {p, q} = ⊤)
    (hns : b ^ 2 + a₁ * a * b + a₃ * b = a ^ 3 + a₂ * a ^ 2 + a₄ * a + a₆ →
      a₁ * b - (3 * a ^ 2 + 2 * a₂ * a + a₄) ≠ 0 ∨ 2 * b + a₁ * a + a₃ ≠ 0) :
    (∀ g ∈ Q.O, D g ∈ Q.O) ∧ ∃ u : L, ord Q u = 1 ∧ D u ≠ 0 ∧ ord Q (D u) = 0 := by
  have hS' : ∀ s ∈ ({p, q} : Set L), Q.O.valuation s ≤ 1 := by
    rintro s (rfl | rfl)
    exacts [hp.le, hq.le]
  have gp : m2e_Gen Q {p, q} p := .base (by simp)
  have gq : m2e_Gen Q {p, q} q := .base (by simp)
  have gc := fun c : k => m2e_Gen.const (Q := Q) (S := {p, q}) c
  -- 式を`p`と`q`で割り切れる部分に分ける
  have g₁ := (gc (3 * a + a₂)).add gp
  have h₁ : Q.O.valuation (-((algebraMap k L (3 * a + a₂) + p) * p)) < 1 := by
    rw [Valuation.map_neg]; exact m2e_mul (g₁.le hS') hp
  have h₂ : Q.O.valuation (q + algebraMap k L a₁ * p) < 1 := m2e_add hq (m2e_mul (m2e_const _) hp)
  have gA := (gc (a₁ * b - (3 * a ^ 2 + 2 * a₂ * a + a₄))).add (g₁.mul gp).neg
  have gB := (gc (2 * b + a₁ * a + a₃)).add (gq.add ((gc a₁).mul gp))
  have hab : b ^ 2 + a₁ * a * b + a₃ * b = a ^ 3 + a₂ * a ^ 2 + a₄ * a + a₆ := by
    by_contra h
    refine (m2e_const_eq (Q := Q) (L := L) (sub_ne_zero.2 h)).not_lt ?_
    have h₃ := m2e_add (m2e_mul (gA.neg.le hS') hp) (m2e_mul (gB.neg.le hS') hq)
    convert h₃ using 2
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination E
  have key : q * (algebraMap k L (2 * b + a₁ * a + a₃) + (q + algebraMap k L a₁ * p)) =
      -(p * (algebraMap k L (a₁ * b - (3 * a ^ 2 + 2 * a₂ * a + a₄)) +
        -((algebraMap k L (3 * a + a₂) + p) * p))) := by
    have hab := congrArg (algebraMap k L) hab
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hab ⊢
    linear_combination E - hab
  have gDp : m2e_Gen Q {p, q} (D p) := by
    rw [hDp, ← map_ofNat (algebraMap k L) 2]
    exact (((gc _).mul ((gc _).add gq)).add ((gc _).mul ((gc _).add gp))).add (gc _)
  have gDq : m2e_Gen Q {p, q} (D q) := by
    rw [hDq, ← map_ofNat (algebraMap k L) 2, ← map_ofNat (algebraMap k L) 3]
    exact ((((gc _).mul (((gc _).add gp).pow 2)).add (((gc _).mul (gc _)).mul
      ((gc _).add gp))).add (gc _)).sub ((gc _).mul ((gc _).add gq))
  have hD : ∀ s ∈ ({p, q} : Set L), Q.O.valuation (D s) ≤ 1 := by
    rintro s (rfl | rfl)
    exacts [gDp.le hS', gDq.le hS']
  by_cases hy : 2 * b + a₁ * a + a₃ = 0
  · have hx := (hns hab).resolve_right (not_not.2 hy)
    have hu := m2e_unit hx h₁
    have hu₀ : algebraMap k L (a₁ * b - (3 * a ^ 2 + 2 * a₂ * a + a₄)) +
        -((algebraMap k L (3 * a + a₂) + p) * p) ≠ 0 := by
      intro h; rw [h] at hu; simp at hu
    have hDu : Q.O.valuation (D q) = 1 := by
      have h₃ := m2e_unit (Q := Q) (L := L) (neg_ne_zero.2 hx)
        (m2e_add (m2e_mul (((gc (6 * a + 2 * a₂)).add ((gc 3).mul gp)).le hS') hp)
          (m2e_mul (m2e_const (-a₁)) hq))
      convert h₃ using 2
      rw [hDq]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg]
      ring
    refine m2e_local (u := q) (S := {p, q}) (fun h => ?_) hq hS' ?_ hL D hD hDu
    · rw [h] at hDu; simp at hDu
    · rintro s (rfl | rfl)
      · refine ⟨0, _, (gB.mul (gA.inv hu)).neg, ?_⟩
        rw [map_zero, zero_add]
        exact m2e_div hu₀ (by linear_combination key)
      · exact ⟨0, _, gc 1, by simp⟩
  · have hu := m2e_unit hy h₂
    have hu₀ : algebraMap k L (2 * b + a₁ * a + a₃) + (q + algebraMap k L a₁ * p) ≠ 0 := by
      intro h; rw [h] at hu; simp at hu
    have hDu : Q.O.valuation (D p) = 1 := by
      have h₃ := m2e_unit (Q := Q) (L := L) hy
        (m2e_add (m2e_mul (m2e_const 2) hq) (m2e_mul (m2e_const a₁) hp))
      convert h₃ using 2
      rw [hDp]
      simp only [map_add, map_mul, map_ofNat]
      ring
    refine m2e_local (u := p) (S := {p, q}) (fun h => ?_) hp hS' ?_ hL D hD hDu
    · rw [h] at hDu; simp at hDu
    · rintro s (rfl | rfl)
      · exact ⟨0, _, gc 1, by simp⟩
      · refine ⟨0, _, (gA.mul (gB.inv hu)).neg, ?_⟩
        rw [map_zero, zero_add]
        exact m2e_div hu₀ key

/-- 無限遠点 -/
theorem m2e_infty {a₁ a₂ a₃ a₄ a₆ : k} {z w : L} (hz : Q.O.valuation z < 1)
    (hw : Q.O.valuation w < 1) (D : Derivation k L L)
    (E : w * (algebraMap k L 1 + ((algebraMap k L a₁ - algebraMap k L a₂ * z) * z +
      (algebraMap k L a₃ - algebraMap k L a₄ * z - algebraMap k L a₆ * w) * w)) = z ^ 3)
    (hDz : D z = algebraMap k L (-1) + ((algebraMap k L (-a₁) + algebraMap k L a₂ * z) * z +
      (algebraMap k L (-2 * a₃) + algebraMap k L (2 * a₄) * z + algebraMap k L (3 * a₆) * w) * w))
    (hDw : D w = -(algebraMap k L 3 * z ^ 2 + algebraMap k L (2 * a₂) * z * w +
      algebraMap k L a₄ * w ^ 2 - algebraMap k L a₁ * w))
    (hL : IntermediateField.adjoin k {z, w} = ⊤) :
    (∀ g ∈ Q.O, D g ∈ Q.O) ∧ ∃ u : L, ord Q u = 1 ∧ D u ≠ 0 ∧ ord Q (D u) = 0 := by
  have hS' : ∀ s ∈ ({z, w} : Set L), Q.O.valuation s ≤ 1 := by
    rintro s (rfl | rfl)
    exacts [hz.le, hw.le]
  have gz : m2e_Gen Q {z, w} z := .base (by simp)
  have gw : m2e_Gen Q {z, w} w := .base (by simp)
  have gc := fun c : k => m2e_Gen.const (Q := Q) (S := {z, w}) c
  have g₁ := (gc a₁).sub ((gc a₂).mul gz)
  have g₂ := ((gc a₃).sub ((gc a₄).mul gz)).sub ((gc a₆).mul gw)
  have hu := m2e_unit (one_ne_zero (α := k)) (m2e_add (m2e_mul (g₁.le hS') hz)
    (m2e_mul (g₂.le hS') hw))
  have hu₀ : algebraMap k L 1 + ((algebraMap k L a₁ - algebraMap k L a₂ * z) * z +
      (algebraMap k L a₃ - algebraMap k L a₄ * z - algebraMap k L a₆ * w) * w) ≠ 0 := by
    intro h; rw [h] at hu; simp at hu
  have hDu : Q.O.valuation (D z) = 1 := by
    rw [hDz]
    exact m2e_unit (by simp) (m2e_add (m2e_mul (((gc _).add ((gc _).mul gz)).le hS') hz)
      (m2e_mul ((((gc _).add ((gc _).mul gz)).add ((gc _).mul gw)).le hS') hw))
  refine m2e_local (u := z) (S := {z, w}) (fun h => ?_) hz hS' ?_ hL D ?_ hDu
  · rw [h] at hDu; simp at hDu
  · rintro s (rfl | rfl)
    · exact ⟨0, _, gc 1, by simp⟩
    · refine ⟨0, _, (gz.pow 2).mul (((gc 1).add ((g₁.mul gz).add (g₂.mul gw))).inv hu), ?_⟩
      rw [map_zero, zero_add, ← mul_assoc, ← div_eq_mul_inv, eq_div_iff hu₀, E]
      ring
  · rintro s (rfl | rfl)
    · exact hDu.le
    · rw [hDw]
      exact ((((gc _).mul (gz.pow 2)).add (((gc _).mul gz).mul gw)).add
        ((gc _).mul (gw.pow 2))).sub ((gc _).mul gw) |>.neg.le hS'

/-- 楕円曲線の式をみたす2元が生成する体の、微分と場所 -/
theorem m2e_main {a₁ a₂ a₃ a₄ a₆ : k} {x y : L} (Q : Pl k L) (D : Derivation k L L)
    (E : y ^ 2 + algebraMap k L a₁ * x * y + algebraMap k L a₃ * y =
      x ^ 3 + algebraMap k L a₂ * x ^ 2 + algebraMap k L a₄ * x + algebraMap k L a₆)
    (hDx : D x = 2 * y + algebraMap k L a₁ * x + algebraMap k L a₃)
    (hDy : D y = 3 * x ^ 2 + 2 * algebraMap k L a₂ * x + algebraMap k L a₄ - algebraMap k L a₁ * y)
    (hL : ∀ S : IntermediateField k L, x ∈ S → y ∈ S → S = ⊤)
    (hns : ∀ a b : k, b ^ 2 + a₁ * a * b + a₃ * b = a ^ 3 + a₂ * a ^ 2 + a₄ * a + a₆ →
      a₁ * b - (3 * a ^ 2 + 2 * a₂ * a + a₄) ≠ 0 ∨ 2 * b + a₁ * a + a₃ ≠ 0) :
    (∀ g ∈ Q.O, D g ∈ Q.O) ∧ ∃ u : L, ord Q u = 1 ∧ D u ≠ 0 ∧ ord Q (D u) = 0 := by
  have gc := fun c : k => Q.const_mem c
  by_cases hx : x ∈ Q.O
  · have hy : y ∈ Q.O := by
      rcases Q.O.mem_or_inv_mem y with h | h
      · exact h
      by_cases hy₀ : y = 0
      · rw [hy₀]; exact Q.O.zero_mem
      have e : y = (x ^ 3 + algebraMap k L a₂ * x ^ 2 + algebraMap k L a₄ * x + algebraMap k L a₆) *
          y⁻¹ - (algebraMap k L a₁ * x + algebraMap k L a₃) := by
        field_simp
        linear_combination E
      have h₁ : x ^ 3 + algebraMap k L a₂ * x ^ 2 + algebraMap k L a₄ * x + algebraMap k L a₆
          ∈ Q.O := add_mem (add_mem (add_mem (pow_mem hx _) (mul_mem (gc _) (pow_mem hx _)))
            (mul_mem (gc _) hx)) (gc _)
      have h₂ : algebraMap k L a₁ * x + algebraMap k L a₃ ∈ Q.O := add_mem (mul_mem (gc _) hx) (gc _)
      rw [e]
      exact sub_mem (mul_mem h₁ h) h₂
    obtain ⟨a, ha⟩ := m2e_res ((Q.O.valuation_le_one_iff _).2 hx)
    obtain ⟨b, hb⟩ := m2e_res ((Q.O.valuation_le_one_iff _).2 hy)
    obtain ⟨p, rfl⟩ : ∃ p, x = algebraMap k L a + p := ⟨x - algebraMap k L a, by ring⟩
    obtain ⟨q, rfl⟩ : ∃ q, y = algebraMap k L b + q := ⟨y - algebraMap k L b, by ring⟩
    rw [add_sub_cancel_left] at ha hb
    rw [map_add, D.map_algebraMap, zero_add] at hDx hDy
    refine m2e_affine ha hb D E hDx hDy (hL _ ?_ ?_) (hns a b) <;>
      exact add_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin _ _ (by simp))
  · have hx₀ : x ≠ 0 := by rintro rfl; exact hx Q.O.zero_mem
    have hxi : Q.O.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 fun h => hx ((Q.O.valuation_le_one_iff _).1 h))
    have hr : ¬ Q.O.valuation (y * x⁻¹) ≤ 1 := by
      intro hr
      have hr' := (Q.O.valuation_le_one_iff _).1 hr
      have hs := (Q.O.valuation_le_one_iff _).1 hxi.le
      have h : ((y * x⁻¹) ^ 2 + algebraMap k L a₁ * (y * x⁻¹) + algebraMap k L a₃ * (y * x⁻¹) * x⁻¹ -
          algebraMap k L a₂ - algebraMap k L a₄ * x⁻¹ - algebraMap k L a₆ * x⁻¹ ^ 2) ∈ Q.O :=
        sub_mem (sub_mem (sub_mem (add_mem (add_mem (pow_mem hr' _) (mul_mem (gc _) hr'))
          (mul_mem (mul_mem (gc _) hr') hs)) (gc _)) (mul_mem (gc _) hs))
          (mul_mem (gc _) (pow_mem hs _))
      have h₁ := m2e_mul ((Q.O.valuation_le_one_iff _).2 h) hxi
      refine h₁.ne ?_
      rw [← map_one Q.O.valuation]
      congr 1
      field_simp
      linear_combination E
    have hy₀ : y ≠ 0 := by rintro rfl; simp at hr
    have hz : Q.O.valuation (x / y) < 1 := by
      have : x / y = (y * x⁻¹)⁻¹ := by field_simp
      rw [this, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 hr)
    have hw : Q.O.valuation y⁻¹ < 1 := by
      have : y⁻¹ = x / y * x⁻¹ := by field_simp
      rw [this]
      exact m2e_mul hz.le hxi
    refine m2e_infty (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) hz hw D ?_ ?_ ?_ ?_
    · rw [map_one]
      field_simp
      linear_combination E
    · rw [D.leibniz_div, hDx, hDy]
      simp only [map_mul, map_neg, map_one, map_ofNat, smul_eq_mul]
      field_simp
      linear_combination 3 * E
    · rw [D.leibniz_inv, hDy]
      simp only [map_mul, map_ofNat, smul_eq_mul]
      field_simp
    · have h₁ : y ∈ IntermediateField.adjoin k {x / y, y⁻¹} := by
        have := inv_mem (IntermediateField.subset_adjoin k {x / y, y⁻¹}
          (show y⁻¹ ∈ ({x / y, y⁻¹} : Set L) by simp))
        rwa [inv_inv] at this
      refine hL _ ?_ h₁
      have := mul_mem (IntermediateField.subset_adjoin k {x / y, y⁻¹}
          (show x / y ∈ ({x / y, y⁻¹} : Set L) by simp)) h₁
      rwa [div_mul_cancel₀ _ hy₀] at this

end m2e_Local

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in
/-- 生成点の座標を含む中間体は全体に等しい -/
theorem m2e_top (S : IntermediateField k (EL W k))
    (hX : algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ (C X)) ∈ S)
    (hY : algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ X) ∈ S) : S = ⊤ := by
  have hC : ∀ p : k[X], algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ (C p)) ∈ S := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow, map_mul, map_pow]
      exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem hX n)
  have hA : ∀ a : (W.baseChange k).toAffine.CoordinateRing,
      algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k) a ∈ S := by
    intro a
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      exact S.mul_mem (hC a) (S.pow_mem hY n)
  rw [eq_top_iff]
  intro g _
  obtain ⟨a, s, _, rfl⟩ := IsFractionRing.div_surjective
    (A := (W.baseChange k).toAffine.CoordinateRing) g
  exact S.div_mem (hA a) (hA s)

theorem m2e_coord {L : Type} [Field L] (a b : L) :
    (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber L).fst = a ∧
      (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber L).snd = b := by
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
  exact ⟨by rw [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero],
    by rw [TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]⟩

/-- 接線方向にずらした点も曲線の式をみたす -/
theorem m2e_dual {L : Type} [Field L] (x y c₁ c₂ c₃ c₄ c₆ : L)
    (E : y ^ 2 + c₁ * x * y + c₃ * y = x ^ 3 + c₂ * x ^ 2 + c₄ * x + c₆) :
    let x' : DualNumber L := TrivSqZeroExt.inl x + TrivSqZeroExt.inr (2 * y + c₁ * x + c₃)
    let y' : DualNumber L := TrivSqZeroExt.inl y +
      TrivSqZeroExt.inr (3 * x ^ 2 + 2 * c₂ * x + c₄ - c₁ * y)
    y' * y' + TrivSqZeroExt.inl c₁ * x' * y' + TrivSqZeroExt.inl c₃ * y' -
      (x' * x' * x' + TrivSqZeroExt.inl c₂ * (x' * x') + TrivSqZeroExt.inl c₄ * x' +
        TrivSqZeroExt.inl c₆) = 0 := by
  intro x' y'
  have h₁ : x'.fst = x := (m2e_coord _ _).1
  have h₂ : x'.snd = 2 * y + c₁ * x + c₃ := (m2e_coord _ _).2
  have h₃ : y'.fst = y := (m2e_coord _ _).1
  have h₄ : y'.snd = 3 * x ^ 2 + 2 * c₂ * x + c₄ - c₁ * y := (m2e_coord _ _).2
  clear_value x' y'
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero, h₁, h₃]
    linear_combination E
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_zero,
      h₁, h₂, h₃, h₄, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring

/-- 座標環の商体の微分 双対数への準同型として作る -/
theorem m2e_deriv {k : Type} [Field k] (V : Affine k) (x y : V.FunctionField)
    (hx : x = algebraMap V.CoordinateRing _ (Affine.CoordinateRing.mk V (C X)))
    (hy : y = algebraMap V.CoordinateRing _ (Affine.CoordinateRing.mk V X)) :
    (y ^ 2 + algebraMap k V.FunctionField V.a₁ * x * y + algebraMap k V.FunctionField V.a₃ * y =
      x ^ 3 + algebraMap k V.FunctionField V.a₂ * x ^ 2 + algebraMap k V.FunctionField V.a₄ * x +
        algebraMap k V.FunctionField V.a₆) ∧
    ∃ D : Derivation k V.FunctionField V.FunctionField,
      D x = 2 * y + algebraMap k V.FunctionField V.a₁ * x + algebraMap k V.FunctionField V.a₃ ∧
      D y = 3 * x ^ 2 + 2 * algebraMap k V.FunctionField V.a₂ * x +
        algebraMap k V.FunctionField V.a₄ - algebraMap k V.FunctionField V.a₁ * y := by
  have E : y ^ 2 + algebraMap k V.FunctionField V.a₁ * x * y +
      algebraMap k V.FunctionField V.a₃ * y =
      x ^ 3 + algebraMap k V.FunctionField V.a₂ * x ^ 2 + algebraMap k V.FunctionField V.a₄ * x +
        algebraMap k V.FunctionField V.a₆ := by
    have h : algebraMap V.CoordinateRing V.FunctionField (Affine.CoordinateRing.mk V V.polynomial)
        = 0 := by rw [AdjoinRoot.mk_self, map_zero]
    have hc : ∀ c : k, algebraMap V.CoordinateRing V.FunctionField
        (Affine.CoordinateRing.mk V (C (C c))) = algebraMap k V.FunctionField c := fun c => rfl
    simp only [Affine.polynomial, map_add, map_sub, map_mul, map_pow, hc, ← hx, ← hy] at h
    linear_combination h
  refine ⟨E, ?_⟩
  let T := DualNumber V.FunctionField
  let x' : T := TrivSqZeroExt.inl x + TrivSqZeroExt.inr
    (2 * y + algebraMap k V.FunctionField V.a₁ * x + algebraMap k V.FunctionField V.a₃)
  let y' : T := TrivSqZeroExt.inl y + TrivSqZeroExt.inr
    (3 * x ^ 2 + 2 * algebraMap k V.FunctionField V.a₂ * x +
        algebraMap k V.FunctionField V.a₄ - algebraMap k V.FunctionField V.a₁ * y)
  have hE : V.polynomial.eval₂ (aeval x' : k[X] →ₐ[k] T) y' = 0 := by
    have hc : ∀ c : k, algebraMap k T c = TrivSqZeroExt.inl (algebraMap k V.FunctionField c) :=
      fun c => rfl
    simp only [Affine.polynomial, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      RingHom.coe_coe, map_add, map_mul, map_pow, aeval_X, aeval_C, hc]
    have h := m2e_dual _ _ _ _ _ _ _ E
    linear_combination h
  let f : V.CoordinateRing →ₐ[k] T := AdjoinRoot.liftAlgHom _ (aeval x' : k[X] →ₐ[k] T) y' hE
  have hf : ∀ a, (f a).fst = algebraMap V.CoordinateRing V.FunctionField a := by
    have : (TrivSqZeroExt.fstHom k V.FunctionField V.FunctionField).comp f =
        IsScalarTower.toAlgHom k V.CoordinateRing V.FunctionField := by
      apply AdjoinRoot.algHom_ext'
      · apply Polynomial.algHom_ext
        change (f (AdjoinRoot.of _ X)).fst = algebraMap V.CoordinateRing V.FunctionField
          (AdjoinRoot.of V.polynomial X)
        rw [AdjoinRoot.liftAlgHom_of, aeval_X]
        exact (m2e_coord _ _).1.trans hx
      · change (f (AdjoinRoot.root _)).fst = algebraMap V.CoordinateRing V.FunctionField
          (AdjoinRoot.root V.polynomial)
        rw [AdjoinRoot.liftAlgHom_root]
        exact (m2e_coord _ _).1.trans hy
    exact fun a => DFunLike.congr_fun this a
  have hu : ∀ a : nonZeroDivisors V.CoordinateRing, IsUnit (f a) := by
    intro a
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hf]
    exact IsLocalization.map_units _ a
  let F : V.FunctionField →ₐ[k] T := IsLocalization.liftAlgHom (M := nonZeroDivisors V.CoordinateRing)
    (f := f) hu
  have hF : ∀ a, F (algebraMap V.CoordinateRing V.FunctionField a) = f a :=
    fun a => IsLocalization.lift_eq _ a
  have hF₁ : ∀ g, (F g).fst = g := by
    intro g
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := V.CoordinateRing) g
    have h := map_mul F (algebraMap V.CoordinateRing V.FunctionField a /
      algebraMap V.CoordinateRing V.FunctionField s) (algebraMap V.CoordinateRing V.FunctionField s)
    have hs' : algebraMap V.CoordinateRing V.FunctionField s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    rw [div_mul_cancel₀ _ hs', hF, hF] at h
    have h := congrArg TrivSqZeroExt.fst h
    rw [TrivSqZeroExt.fst_mul, hf, hf] at h
    exact (eq_div_iff hs').2 h.symm
  refine ⟨Derivation.mk' ((TrivSqZeroExt.sndHom V.FunctionField V.FunctionField).restrictScalars k ∘ₗ
    F.toLinearMap) fun a b => ?_, ?_, ?_⟩
  · change (F (a * b)).snd = a • (F b).snd + b • (F a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hF₁, hF₁]
    simp [mul_comm]
  · change (F x).snd = _
    have : f (Affine.CoordinateRing.mk V (C X)) = x' :=
      (AdjoinRoot.liftAlgHom_of _ _ _ hE _).trans (aeval_X _)
    rw [hx, hF, this, ← hx]
    exact (m2e_coord _ _).2
  · change (F y).snd = _
    have : f (Affine.CoordinateRing.mk V X) = y' := AdjoinRoot.liftAlgHom_root _ _ _ hE
    rw [hy, hF, this, ← hy]
    exact (m2e_coord _ _).2

theorem gen_deriv : HasInvDeriv k (EL W k) := by
  obtain ⟨E, D, hDx, hDy⟩ := m2e_deriv (W.baseChange k).toAffine _ _ rfl rfl
  refine ⟨D, fun Q => m2e_main Q D E hDx hDy (m2e_top W k) fun a b h => ?_⟩
  have : (W.baseChange k).toAffine.IsElliptic :=
    inferInstanceAs (W.map (algebraMap R k)).IsElliptic
  have h₁ := (Affine.equation_iff (W := (W.baseChange k).toAffine) a b).2 h
  exact ((Affine.nonsingular_iff' (W := (W.baseChange k).toAffine) a b).1
    (Affine.equation_iff_nonsingular.1 h₁)).2

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in
/-- 生成点の座標を含む中間体は全体に等しい -/
theorem m2f_top (S : IntermediateField k (EL W k))
    (hX : algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ (C X)) ∈ S)
    (hY : algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ X) ∈ S) : S = ⊤ := by
  have hC : ∀ p : k[X], algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ (C p)) ∈ S := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow, map_mul, map_pow]
      exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem hX n)
  have hA : ∀ a : (W.baseChange k).toAffine.CoordinateRing,
      algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k) a ∈ S := by
    intro a
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      exact S.mul_mem (hC a) (S.pow_mem hY n)
  rw [eq_top_iff]
  intro g _
  obtain ⟨a, s, _, rfl⟩ := IsFractionRing.div_surjective
    (A := (W.baseChange k).toAffine.CoordinateRing) g
  exact S.div_mem (hA a) (hA s)

/-- 生成点の座標 -/
theorem m2f_gen : ∃ h, gen W k = .some
    (algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ (C X)))
    (algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ X)) h := (exists_gen W k).choose_spec

omit [W.IsElliptic] [CharZero k] [IsAlgClosed k] in
theorem m2f_some {F F' : Type} [Field F] [Field F'] [Algebra k F] [Algebra R F]
    [IsScalarTower R k F] [Algebra k F'] [Algebra R F'] [IsScalarTower R k F'] (i : F →ₐ[k] F')
    (x y : F) (h) : ∃ h', mp W k i (.some x y h) = .some (i x) (i y) h' := ⟨_, rfl⟩

theorem gen_uniq (F : Type) [Field F] [Algebra k F] [Algebra R F] [IsScalarTower R k F]
    (i j : EL W k →ₐ[k] F) (h : mp W k i (gen W k) = mp W k j (gen W k)) : i = j := by
  obtain ⟨h₀, e⟩ := m2f_gen W k
  obtain ⟨h₁, e₁⟩ := m2f_some W k i _ _ h₀
  obtain ⟨h₂, e₂⟩ := m2f_some W k j _ _ h₀
  rw [e, e₁, e₂, Affine.Point.some.injEq] at h
  let S : IntermediateField k (EL W k) :=
    { AlgHom.equalizer i j with
      inv_mem' := fun x hx => by
        have hx : i x = j x := hx
        change i x⁻¹ = j x⁻¹
        rw [map_inv₀, map_inv₀, hx] }
  have hS : S = ⊤ := m2f_top W k S h.1 h.2
  refine AlgHom.ext fun x => ?_
  have : x ∈ S := hS ▸ IntermediateField.mem_top
  exact this

theorem gen_top (S : IntermediateField k (EL W k)) (h : ∃ φ : Pt W S, mp W k S.val φ = gen W k) :
    S = ⊤ := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨h₀, e⟩ := m2f_gen W k
  rw [e] at h
  cases φ with
  | zero => cases h
  | some a b hab =>
    obtain ⟨h₁, e₁⟩ := m2f_some W k S.val _ _ hab
    rw [e₁, Affine.Point.some.injEq] at h
    exact m2f_top W k S (h.1 ▸ a.2) (h.2 ▸ b.2)

/-- 有限次性は、像が大きい体の上へ移る -/
theorem m2f_finite {L F : Type} [Field L] [Field F] [Algebra L F] {k : Type} [Field k]
    [Algebra k F] (S : IntermediateField k F) [FiniteDimensional S F]
    (h : ∀ s ∈ S, ∃ l : L, algebraMap L F l = s) : FiniteDimensional L F := by
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := S) (M := F)
  refine ⟨⟨T, eq_top_iff.2 fun x _ => ?_⟩⟩
  have hx : x ∈ Submodule.span S (T : Set F) := hT ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
  | smul s x _ hx =>
    obtain ⟨l, hl⟩ := h s s.2
    have : s • x = l • x := by rw [Algebra.smul_def l, hl]; rfl
    exact this ▸ Submodule.smul_mem _ l (hx trivial)

theorem m2f_const {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {a : F}
    (ha : IsIntegral k a) : ∃ c : k, algebraMap k F c = a := by
  have h := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha)
  exact minpoly.mem_range_of_degree_eq_one k a h

omit [W.IsElliptic] [CharZero k] in
/-- 定数でない点のX座標は超越的 -/
theorem m2f_trans (F : Type) [Field F] [Algebra k F] [Algebra R F] [IsScalarTower R k F]
    (a b : F) (h : (W.baseChange F).toAffine.Nonsingular a b)
    (hφ : (.some a b h : Pt W F) ∉ (cst k F W).range) : Transcendental k a := by
  intro ha
  obtain ⟨c, rfl⟩ := m2f_const ha.isIntegral
  have hb : IsIntegral k b := by
    refine ⟨X ^ 2 + C ((W.baseChange k).a₁ * c + (W.baseChange k).a₃) * X
      - C (c ^ 3 + (W.baseChange k).a₂ * c ^ 2 + (W.baseChange k).a₄ * c + (W.baseChange k).a₆),
      by monicity!, ?_⟩
    have := (Affine.equation_iff _ _).1 h.1
    simp [← IsScalarTower.algebraMap_apply] at this ⊢
    linear_combination this
  obtain ⟨d, rfl⟩ := m2f_const hb
  exact hφ ⟨.some c d ((Affine.baseChange_nonsingular (W := W.toAffine) (f := Algebra.ofId k F)
    (algebraMap k F).injective c d).1 h), rfl⟩

/-- 定数でない点は関数体の埋め込みから来る -/
theorem gen_lift (F : Type) [Field F] [Algebra k F] [Algebra R F] [IsScalarTower R k F] [FF k F]
    (φ : Pt W F) (hφ : φ ∉ (cst k F W).range) :
    ∃ i : EL W k →ₐ[k] F, mp W k i (gen W k) = φ ∧
      (letI := i.toRingHom.toAlgebra; FiniteDimensional (EL W k) F) := by
  cases φ with
  | zero => exact absurd ⟨0, rfl⟩ hφ
  | some a b h =>
  have ha := m2f_trans W k F a b h hφ
  have hE : (W.baseChange k).toAffine.polynomial.eval₂ (aeval a : k[X] →ₐ[k] F) b = 0 := by
    have := (Affine.equation_iff _ _).1 h.1
    simp [Affine.polynomial, eval₂_pow, ← IsScalarTower.algebraMap_apply] at this ⊢
    linear_combination this
  let f : (W.baseChange k).toAffine.CoordinateRing →ₐ[k] F :=
    AdjoinRoot.liftAlgHom _ (aeval a : k[X] →ₐ[k] F) b hE
  have hf : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have : Module.Finite k[X] (W.baseChange k).toAffine.CoordinateRing :=
      .of_basis (Affine.CoordinateRing.basis _)
    apply Ideal.eq_bot_of_comap_eq_bot (R := k[X])
    rw [eq_bot_iff]
    intro p hp
    have hp : f (AdjoinRoot.of _ p) = 0 := hp
    rw [AdjoinRoot.liftAlgHom_of] at hp
    exact (transcendental_iff.1 ha) p hp
  let i : EL W k →ₐ[k] F := IsFractionRing.liftAlgHom (g := f) hf
  have hi : ∀ x, i (algebraMap _ _ x) = f x := fun x => IsFractionRing.lift_algebraMap hf x
  have hX : i (algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ (C X))) = a := by
    rw [hi]; simp [f]
  have hY : i (algebraMap (W.baseChange k).toAffine.CoordinateRing (EL W k)
      (Affine.CoordinateRing.mk _ X)) = b := by
    rw [hi]; simp [f]
  refine ⟨i, ?_, ?_⟩
  · obtain ⟨h₀, e⟩ := m2f_gen W k
    obtain ⟨h₁, e₁⟩ := m2f_some W k i _ _ h₀
    rw [e, e₁, Affine.Point.some.injEq]
    exact ⟨hX, hY⟩
  · let _ := i.toRingHom.toAlgebra
    have := finite_adjoin a ha
    refine m2f_finite (IntermediateField.adjoin k {a}) fun s hs => ?_
    have : IntermediateField.adjoin k {a} ≤ i.fieldRange := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨_, hX⟩
    exact this hs

theorem gen_ellField : EllField (k := k) W (EL W k) (gen W k) :=
  ⟨gen_bij W k, gen_abel W k, gen_line W k, gen_deriv W k, gen_xpole W k, gen_uniq W k,
    gen_top W k, gen_lift W k⟩

end EL

end Elliptic

/-! ## 種数2 (M3) -/

section GenusTwo

variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k]

/-- `K = k(t, y)`、`y² = f(t)`、`f`は平方因子なしの5次か6次 -/
structure Hyp (f : k[X]) (t y : K) : Prop where
  sqf : Squarefree f
  deg : f.natDegree = 5 ∨ f.natDegree = 6
  trans : Transcendental k t
  eq : y ^ 2 = aeval t f
  gen : IntermediateField.adjoin k {t, y} = ⊤

theorem m3a_adjoin_eq_top {f : k[X]} {t y : K} (H : Hyp f t y) :
    IntermediateField.adjoin (IntermediateField.adjoin k {t}) {y} = ⊤ := by
  rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
    IntermediateField.adjoin_adjoin_left, ← H.gen]
  rfl

theorem m3a_isIntegral {f : k[X]} {t y : K} (H : Hyp f t y) :
    IsIntegral (IntermediateField.adjoin k {t}) y := by
  have h : IsIntegral (IntermediateField.adjoin k {t}) (y ^ 2) := by
    rw [H.eq, show aeval t f = algebraMap (IntermediateField.adjoin k {t}) K
      (aeval (IntermediateField.AdjoinSimple.gen k t) f) by
        rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]]
    exact isIntegral_algebraMap
  exact h.of_pow two_pos

theorem Hyp.ff {f : k[X]} {t y : K} (H : Hyp f t y) : FF k K := by
  refine ⟨t, H.trans, ?_⟩
  have h := IntermediateField.adjoin.finiteDimensional (m3a_isIntegral H)
  rw [m3a_adjoin_eq_top H] at h
  exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv

open scoped Classical in
/-- 点`x`の因子 -/
def dl [FF k K] (x p : Pl k K) : ℤ := if p = x then 1 else 0

variable [FF k K] {f : k[X]} {t y : K}

/-! ### 付値の基本計算 -/

theorem m3b_ord_one (x : Pl k K) : ord x 1 = 0 := by
  have h := (isOrd x).mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h; omega

theorem m3b_ord_inv (x : Pl k K) {h : K} (hh : h ≠ 0) : ord x h⁻¹ = -ord x h := by
  have := (isOrd x).mul h h⁻¹ hh (inv_ne_zero hh)
  rw [mul_inv_cancel₀ hh, m3b_ord_one] at this; omega

theorem m3b_ord_pow (x : Pl k K) {h : K} (hh : h ≠ 0) (n : ℕ) : ord x (h ^ n) = n * ord x h := by
  induction n with
  | zero => simp [m3b_ord_one]
  | succ n ih => rw [pow_succ, (isOrd x).mul _ _ (pow_ne_zero n hh) hh, ih]; push_cast; ring

theorem m3b_ord_const (x : Pl k K) (c : k) : ord x (algebraMap k K c) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, (isOrd x).zero]
  · have hc' : algebraMap k K c ≠ 0 := by simpa using hc
    have h1 := ((isOrd x).mem _ hc').1 (x.const_mem c)
    have h2 := ((isOrd x).mem _ (inv_ne_zero hc')).1 (by rw [← map_inv₀]; exact x.const_mem _)
    rw [m3b_ord_inv x hc'] at h2; omega

theorem m3b_ord_neg (x : Pl k K) (h : K) : ord x (-h) = ord x h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [neg_zero]
  · have := (isOrd x).mul (algebraMap k K (-1)) h (by simp) hh
    rw [m3b_ord_const] at this
    simpa using this

theorem m3b_ord_add (x : Pl k K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    min (ord x a) (ord x b) ≤ ord x (a + b) := by
  wlog h : ord x a ≤ ord x b generalizing a b
  · rw [min_comm, add_comm]; exact this hb ha (by rwa [add_comm]) (by omega)
  have h1 : b * a⁻¹ ∈ x.O := ((isOrd x).mem _ (mul_ne_zero hb (inv_ne_zero ha))).2 (by
    rw [(isOrd x).mul _ _ hb (inv_ne_zero ha), m3b_ord_inv x ha]; omega)
  have e : a + b = a * (1 + b * a⁻¹) := by field_simp
  have h2 : 1 + b * a⁻¹ ≠ 0 := fun h0 => hab (by rw [e, h0, mul_zero])
  have h3 := ((isOrd x).mem _ h2).1 (x.O.add_mem _ _ x.O.one_mem h1)
  rw [e, (isOrd x).mul _ _ ha h2, min_eq_left h]; omega

theorem m3b_ord_add_lt (x : Pl k K) {a b : K} (ha : a ≠ 0) (h : b = 0 ∨ ord x a < ord x b) :
    a + b ≠ 0 ∧ ord x (a + b) = ord x a := by
  rcases h with rfl | h
  · simpa using ha
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using ha
  have hab : a + b ≠ 0 := by
    intro h0
    rw [show b = -a by linear_combination h0, m3b_ord_neg] at h
    omega
  refine ⟨hab, ?_⟩
  have h1 := m3b_ord_add x ha hb hab
  have h2 := m3b_ord_add x hab (neg_ne_zero.2 hb) (by simpa using ha)
  rw [m3b_ord_neg, add_neg_cancel_right] at h2
  omega

/-- 場所`x`での位数が`n`以上の元 -/
def m3b_V (x : Pl k K) (n : ℤ) : Submodule k K where
  carrier := {h | h = 0 ∨ n ≤ ord x h}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb
    rcases eq_or_ne b 0 with rfl | hb0
    · simpa using ha
    rcases eq_or_ne (a + b) 0 with h0 | h0
    · exact Or.inl h0
    have := m3b_ord_add x ha0 hb0 h0
    have h1 := ha.resolve_left ha0
    have h2 := hb.resolve_left hb0
    right; omega
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    rcases eq_or_ne c 0 with rfl | hc
    · left; simp
    rcases ha with rfl | ha
    · left; simp
    rcases eq_or_ne a 0 with rfl | ha0
    · left; simp
    right
    rw [Algebra.smul_def, (isOrd x).mul _ _ (by simpa using hc) ha0, m3b_ord_const]; omega

theorem m3b_mem_V {x : Pl k K} {n : ℤ} {h : K} : h ∈ m3b_V x n ↔ h = 0 ∨ n ≤ ord x h := Iff.rfl

/-- 位数の条件を1つ強めると次元は高々1減る -/
theorem m3b_finrank_step (W : Submodule k K) [FiniteDimensional k W] (x : Pl k K) (n : ℤ)
    (hW : W ≤ m3b_V x n) :
    Module.finrank k W ≤ Module.finrank k (W ⊓ m3b_V x (n + 1) : Submodule k K) + 1 := by
  by_cases h : W ≤ m3b_V x (n + 1)
  · rw [inf_eq_left.2 h]; omega
  obtain ⟨g, hgW, hg⟩ := SetLike.not_le_iff_exists.1 h
  rw [m3b_mem_V, not_or] at hg
  obtain ⟨hg0, hg1⟩ := hg
  have hgn : ord x g = n := by have := (hW hgW).resolve_left hg0; omega
  have hle : W ≤ (W ⊓ m3b_V x (n + 1)) ⊔ Submodule.span k {g} := by
    intro a ha
    have hq : a * g⁻¹ ∈ x.O := by
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      refine ((isOrd x).mem _ (mul_ne_zero ha0 (inv_ne_zero hg0))).2 ?_
      rw [(isOrd x).mul _ _ ha0 (inv_ne_zero hg0), m3b_ord_inv x hg0]
      have := (hW ha).resolve_left ha0; omega
    obtain ⟨c, hc, -⟩ := exists_res x _ hq
    have e : a - c • g = (a * g⁻¹ - algebraMap k K c) * g := by
      rw [Algebra.smul_def]; field_simp
    have hmem : a - c • g ∈ W ⊓ m3b_V x (n + 1) := by
      refine ⟨W.sub_mem ha (W.smul_mem c hgW), ?_⟩
      change _ = 0 ∨ _
      rcases eq_or_ne (a * g⁻¹ - algebraMap k K c) 0 with h0 | h0
      · left; rw [e, h0, zero_mul]
      · right
        have := hc.resolve_left (fun h' => h0 (by rw [h', sub_self]))
        rw [e, (isOrd x).mul _ _ h0 hg0]; omega
    rw [show a = (a - c • g) + c • g by abel]
    exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g))
  have : FiniteDimensional k (W ⊓ m3b_V x (n + 1) : Submodule k K) :=
    Submodule.finiteDimensional_inf_left _ _
  calc Module.finrank k W ≤ Module.finrank k
        ((W ⊓ m3b_V x (n + 1)) ⊔ Submodule.span k {g} : Submodule k K) :=
        Submodule.finrank_mono hle
    _ ≤ _ := (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add_left (finrank_span_singleton hg0).le _)

/-! ### `t`の多項式の位数 -/

theorem m3b_aeval_mem (x : Pl k K) {t : K} (ht : t ∈ x.O) (P : k[X]) : aeval t P ∈ x.O := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact x.O.mul_mem _ _ (x.const_mem _) (pow_mem ht i)

theorem m3b_aeval_ne {t : K} (ht : Transcendental k t) {P : k[X]} (hP : P ≠ 0) : aeval t P ≠ 0 :=
  fun h => hP (transcendental_iff.1 ht P h)

/-- 無限遠の場所での多項式の位数 -/
theorem m3b_ord_infty (x : Pl k K) {t : K} (ht : Transcendental k t) (hx : ord x t < 0)
    {P : k[X]} (_ : P ≠ 0) : ord x (aeval t P) = P.natDegree * ord x t := by
  have ht0 : t ≠ 0 := fun h => by rw [h, (isOrd x).zero] at hx; omega
  by_cases hd : 0 < P.degree
  · refine Polynomial.degree_pos_induction_on
      (P := fun P => ord x (aeval t P) = P.natDegree * ord x t) P hd ?_ ?_ ?_
    · intro a ha
      rw [map_mul, aeval_C, aeval_X, (isOrd x).mul _ _ (by simpa using ha) ht0, m3b_ord_const,
        natDegree_C_mul_X _ ha]; simp
    · intro p hp ih
      have hp0 : p ≠ 0 := fun h => by simp [h] at hp
      rw [map_mul, aeval_X, (isOrd x).mul _ _ (m3b_aeval_ne ht hp0) ht0, ih,
        natDegree_mul_X hp0]; push_cast; ring
    · intro p a hp ih
      have hp0 : p ≠ 0 := fun h => by simp [h] at hp
      have hn : 0 < p.natDegree := natDegree_pos_iff_degree_pos.2 hp
      rw [map_add, aeval_C, (m3b_ord_add_lt x (m3b_aeval_ne ht hp0) (Or.inr ?_)).2, ih,
        natDegree_add_C]
      rw [ih, m3b_ord_const]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hn) hx
  · rw [eq_C_of_degree_le_zero (not_lt.1 hd), aeval_C, m3b_ord_const, natDegree_C]; simp

/-- 有限の場所での多項式の位数 -/
theorem m3b_ord_finite (x : Pl k K) {t : K} (ht : Transcendental k t) {c : k}
    (hx : 0 < ord x (t - algebraMap k K c)) {P : k[X]} (hP : P ≠ 0) :
    ord x (aeval t P) = P.rootMultiplicity c * ord x (t - algebraMap k K c) := by
  have hs0 : t - algebraMap k K c ≠ 0 := fun h => by rw [h, (isOrd x).zero] at hx; omega
  have htO : t ∈ x.O := by
    have := x.O.add_mem _ _ (((isOrd x).mem _ hs0).2 hx.le) (x.const_mem c)
    simpa using this
  obtain ⟨Q, hQ, hQc⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP c
  have hQ0 : Q ≠ 0 := fun h => hQc (by rw [h]; exact dvd_zero _)
  have hev : Q.eval c ≠ 0 := fun h => hQc (dvd_iff_isRoot.2 h)
  have hcQ : ord x (aeval t Q) = 0 := by
    have e : aeval t Q = algebraMap k K (Q.eval c) +
        (t - algebraMap k K c) * aeval t (Q /ₘ (X - C c)) := by
      conv_lhs => rw [← modByMonic_add_div Q (X - C c), modByMonic_X_sub_C_eq_C_eval]
      simp
    rw [e, (m3b_ord_add_lt x (by simpa using hev) ?_).2, m3b_ord_const]
    rcases eq_or_ne (aeval t (Q /ₘ (X - C c))) 0 with h0 | h0
    · left; rw [h0, mul_zero]
    · right
      have := ((isOrd x).mem _ h0).1 (m3b_aeval_mem x htO _)
      rw [m3b_ord_const, (isOrd x).mul _ _ hs0 h0]; omega
  conv_lhs => rw [hQ]
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C,
    (isOrd x).mul _ _ (pow_ne_zero _ hs0) (m3b_aeval_ne ht hQ0), m3b_ord_pow x hs0, hcQ, add_zero]

theorem m3b_trans_sub {t : K} (ht : Transcendental k t) (c : k) :
    Transcendental k (t - algebraMap k K c) := fun h => ht (by
  have := h.add (isAlgebraic_algebraMap (R := k) (A := K) c)
  simpa using this)

/-- `t = c`となる場所がある -/
theorem m3b_exists_finite {t : K} (ht : Transcendental k t) (c : k) :
    ∃ x : Pl k K, 0 < ord x (t - algebraMap k K c) := by
  have h := m3b_trans_sub ht c
  have h0 : t - algebraMap k K c ≠ 0 := fun e => h (by rw [e]; exact isAlgebraic_zero)
  obtain ⟨x, hx⟩ := exists_pole (t - algebraMap k K c)⁻¹ (fun e => h (by simpa using e.inv))
  rw [m3b_ord_inv x h0] at hx
  exact ⟨x, by omega⟩

/-! ### 二次拡大としての構造 -/

theorem m3b_frac {t q : K} (hq : q ∈ IntermediateField.adjoin k {t}) (hq0 : q ≠ 0) :
    ∃ r s : k[X], r ≠ 0 ∧ s ≠ 0 ∧ aeval t r ≠ 0 ∧ aeval t s ≠ 0 ∧ q = aeval t r / aeval t s := by
  obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff k q).1 hq
  have hr : aeval t r ≠ 0 := fun h0 => hq0 (by rw [h, h0, zero_div])
  have hs : aeval t s ≠ 0 := fun h0 => hq0 (by rw [h, h0, div_zero])
  exact ⟨r, s, fun h0 => hr (by rw [h0, map_zero]), fun h0 => hs (by rw [h0, map_zero]), hr, hs, h⟩

theorem m3b_f_ne (H : Hyp f t y) : f ≠ 0 := H.sqf.ne_zero

theorem m3b_y_ne (H : Hyp f t y) : y ≠ 0 := fun h =>
  m3b_aeval_ne H.trans (m3b_f_ne H) (by rw [← H.eq, h]; simp)

theorem m3b_sq_ne (hf : Squarefree f) (hd : f.natDegree ≠ 0) {r s : k[X]} (hs : s ≠ 0) :
    r ^ 2 ≠ f * s ^ 2 := by
  intro h1
  obtain ⟨u, hu⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1
    (Dvd.intro_left f h1.symm)
  have h3 : u * u = f := by
    have : s ^ 2 * (u * u) = s ^ 2 * f := by rw [mul_comm _ f, ← h1, hu]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hs) this
  have hu0 : u ≠ 0 := fun h => hf.ne_zero (by rw [← h3, h, zero_mul])
  apply hd
  rw [← h3, natDegree_mul hu0 hu0, natDegree_eq_zero_of_isUnit (hf u h3.dvd)]

theorem m3b_y_notMem (H : Hyp f t y) : y ∉ IntermediateField.adjoin k {t} := by
  intro hy
  obtain ⟨r, s, hr0, hs0, hr, hs, e⟩ := m3b_frac hy (m3b_y_ne H)
  have h0 : aeval t r = y * aeval t s := (div_eq_iff hs).1 e.symm
  have h2 : aeval t (r ^ 2 - f * s ^ 2) = 0 := by
    rw [map_sub, map_mul, map_pow, map_pow, h0, ← H.eq]; ring
  exact m3b_sq_ne H.sqf (by have := H.deg; omega) hs0
    (sub_eq_zero.1 (transcendental_iff.1 H.trans _ h2))

theorem m3b_eq_algebraMap (H : Hyp f t y) : y ^ 2 =
    algebraMap (IntermediateField.adjoin k {t}) K
      (aeval (IntermediateField.AdjoinSimple.gen k t) f) := by
  rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, H.eq]

theorem m3b_finrank (H : Hyp f t y) :
    Module.finrank (IntermediateField.adjoin k {t}) K = 2 := by
  have hi : IsIntegral (IntermediateField.adjoin k {t}) y := by
    refine IsIntegral.of_pow two_pos ?_
    rw [m3b_eq_algebraMap H]; exact isIntegral_algebraMap
  have htop : IntermediateField.adjoin (IntermediateField.adjoin k {t}) {y} = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
      IntermediateField.adjoin_adjoin_left, ← H.gen]
    rfl
  have h := IntermediateField.adjoin.finrank hi
  rw [htop, IntermediateField.finrank_top'] at h
  have h1 : (minpoly (IntermediateField.adjoin k {t}) y).natDegree ≤ 2 := by
    rw [← natDegree_X_pow_sub_C (n := 2) (r := aeval (IntermediateField.AdjoinSimple.gen k t) f)]
    refine natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (X_pow_sub_C_ne_zero two_pos _)
    rw [map_sub, map_pow, aeval_X, aeval_C, m3b_eq_algebraMap H, sub_self]
  have h2 := minpoly.natDegree_pos hi
  have h3 : (minpoly (IntermediateField.adjoin k {t}) y).natDegree ≠ 1 := fun h0 => by
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h0
    exact m3b_y_notMem H (ha ▸ a.2)
  omega

/-- 共役 `y ↦ -y` -/
theorem m3b_exists_conj (H : Hyp f t y) : ∃ σ : K ≃ₐ[k] K, σ t = t ∧
    ∀ g, (σ g = g → g ∈ IntermediateField.adjoin k {t}) ∧
      ∃ b ∈ IntermediateField.adjoin k {t}, g - σ g = b * y := by
  have hfr := m3b_finrank H
  have : FiniteDimensional (IntermediateField.adjoin k {t}) K :=
    Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsQuadraticExtension (IntermediateField.adjoin k {t}) K := ⟨hfr⟩
  have hcard := (IsGalois.card_aut_eq_finrank (IntermediateField.adjoin k {t}) K).trans hfr
  obtain ⟨σ, hσ1, hσ⟩ := (Nat.card_eq_two_iff' 1).1 hcard
  have hfix : ∀ g, σ g = g → g ∈ IntermediateField.adjoin k {t} := by
    intro g hg
    obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed g).2 (fun τ => by
      rcases eq_or_ne τ 1 with rfl | hτ
      · rfl
      · rw [hσ τ hτ, hg])
    exact ha ▸ a.2
  have hy : σ y = -y := by
    have h1 : σ y ^ 2 = y ^ 2 := by
      rw [← map_pow, m3b_eq_algebraMap H, AlgEquiv.commutes]
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_left fun h => m3b_y_notMem H (hfix y h)
  have hσσ : ∀ g, σ (σ g) = g := by
    intro g
    have h1 : σ ^ 2 = 1 := by rw [← hcard]; exact pow_card_eq_one'
    have := DFunLike.congr_fun h1 g
    rwa [pow_two] at this
  refine ⟨σ.restrictScalars k, ?_, fun g => ⟨hfix g, (g - σ g) / y, hfix _ ?_, ?_⟩⟩
  · exact σ.commutes (IntermediateField.AdjoinSimple.gen k t)
  · rw [map_div₀, map_sub, hσσ, hy, div_neg, ← neg_div, neg_sub]
  · exact (div_mul_cancel₀ _ (m3b_y_ne H)).symm

theorem m3b_ord_unique (x : Pl k K) {v : K → ℤ} (hv : IsOrd x v) : v = ord x := by
  have hw := isOrd x
  obtain ⟨u, hu0, hu⟩ := hw.unif
  have one : ∀ {w : K → ℤ}, IsOrd x w → w 1 = 0 := fun h => by
    have := h.mul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this; omega
  have inv : ∀ {w : K → ℤ}, IsOrd x w → ∀ g, g ≠ 0 → w g⁻¹ = -w g := fun h g hg => by
    have := h.mul g g⁻¹ hg (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg, one h] at this; omega
  have zp : ∀ {w : K → ℤ}, IsOrd x w → ∀ n : ℤ, w (u ^ n) = n * w u := fun {w} h n => by
    have np : ∀ m : ℕ, w (u ^ m) = m * w u := fun m => by
      induction m with
      | zero => simp [one h]
      | succ m ih => rw [pow_succ, h.mul _ _ (pow_ne_zero m hu0) hu0, ih]; push_cast; ring
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, np]
    · rw [zpow_neg, zpow_natCast, inv h _ (pow_ne_zero m hu0), np]; ring
  have key : ∀ h, h ≠ 0 → v h = ord x h * v u := by
    intro h hh
    have hz : u ^ (-ord x h) ≠ 0 := zpow_ne_zero _ hu0
    have h0 := mul_ne_zero hh hz
    have e1 : ord x (h * u ^ (-ord x h)) = 0 := by rw [hw.mul _ _ hh hz, zp hw, hu]; ring
    have e2 := (hv.mem _ h0).1 ((hw.mem _ h0).2 e1.ge)
    have e3 := (hv.mem _ (inv_ne_zero h0)).1 ((hw.mem _ (inv_ne_zero h0)).2 (by
      rw [inv hw _ h0, e1]; simp))
    rw [inv hv _ h0] at e3
    have e4 : v (h * u ^ (-ord x h)) = 0 := by omega
    rw [hv.mul _ _ hh hz, zp hv] at e4
    linear_combination e4
  have hvu : v u = 1 := by
    obtain ⟨u', hu0', hu'⟩ := hv.unif
    have h1 := key u' hu0'
    have h2 := (hv.mem _ hu0).1 ((hw.mem _ hu0).2 (by omega))
    rw [hu'] at h1
    exact Int.eq_one_of_mul_eq_one_left h2 h1.symm
  funext h
  rcases eq_or_ne h 0 with rfl | hh
  · rw [hv.zero, hw.zero]
  · rw [key h hh, hvu, mul_one]

/-- 自己同型による場所の引き戻し -/
def m3b_pull (σ : K ≃ₐ[k] K) (x : Pl k K) : Pl k K where
  O := x.O.comap (σ : K →+* K)
  const_mem c := by
    rw [ValuationSubring.mem_comap]
    simpa using x.const_mem c
  ne_top h := x.ne_top (by
    rw [eq_top_iff]
    intro g _
    have : σ.symm g ∈ x.O.comap (σ : K →+* K) := h ▸ ValuationSubring.mem_top _
    simpa [ValuationSubring.mem_comap] using this)

theorem m3b_ord_pull (σ : K ≃ₐ[k] K) (x : Pl k K) (h : K) :
    ord (m3b_pull σ x) h = ord x (σ h) := by
  have hw := isOrd x
  refine (congr_fun (m3b_ord_unique (m3b_pull σ x) (v := fun h => ord x (σ h))
    ⟨?_, ?_, ?_, ?_⟩) h).symm
  · rw [map_zero, hw.zero]
  · intro a b ha hb
    rw [map_mul, hw.mul _ _ (by simpa using ha) (by simpa using hb)]
  · obtain ⟨u, hu0, hu⟩ := hw.unif
    exact ⟨σ.symm u, by simpa using hu0, by simpa using hu⟩
  · intro a ha
    exact hw.mem (σ a) (by simpa using ha)

/-- 極が`t`の極の2倍以下の元は`k(t)`に入る -/
theorem m3b_mem_of_bound (H : Hyp f t y) {g : K}
    (hg : ∀ p : Pl k K, g ∈ m3b_V p (2 * min 0 (ord p t))) :
    g ∈ IntermediateField.adjoin k {t} := by
  obtain ⟨σ, hσt, hσ⟩ := m3b_exists_conj H
  obtain ⟨hfix, b, hb, e⟩ := hσ g
  have hs : ∀ p : Pl k K, g - σ g ∈ m3b_V p (2 * min 0 (ord p t)) := by
    intro p
    refine sub_mem (hg p) ?_
    have h1 := hg (m3b_pull σ p)
    rw [m3b_mem_V, m3b_ord_pull, m3b_ord_pull, hσt] at h1
    exact h1.imp_left fun h => by rw [h, map_zero]
  by_contra hcon
  have hs0 : g - σ g ≠ 0 := fun h => hcon (hfix (sub_eq_zero.1 h).symm)
  have hb0 : b ≠ 0 := fun h => hs0 (by rw [e, h, zero_mul])
  obtain ⟨B, D, hB, hD, hB', hD', rfl⟩ := m3b_frac hb hb0
  have hf := m3b_f_ne H
  have hf' := m3b_aeval_ne H.trans hf
  have e2 : aeval t D ^ 2 * (g - σ g) ^ 2 = aeval t B ^ 2 * aeval t f := by
    rw [e, ← H.eq]; field_simp
  have e3 : ∀ p : Pl k K, 2 * ord p (aeval t D) + 2 * ord p (g - σ g) =
      2 * ord p (aeval t B) + ord p (aeval t f) := by
    intro p
    have h1 := congr_arg (ord p) e2
    rw [(isOrd p).mul _ _ (pow_ne_zero 2 hD') (pow_ne_zero 2 hs0),
      (isOrd p).mul _ _ (pow_ne_zero 2 hB') hf', m3b_ord_pow p hD', m3b_ord_pow p hs0,
      m3b_ord_pow p hB'] at h1
    exact_mod_cast h1
  have hle : D.roots ≤ B.roots := by
    classical
    rw [Multiset.le_iff_count]
    intro c
    rw [count_roots, count_roots]
    obtain ⟨x, hx⟩ := m3b_exists_finite (K := K) H.trans c
    have h1 := e3 x
    rw [m3b_ord_finite x H.trans hx hD, m3b_ord_finite x H.trans hx hB,
      m3b_ord_finite x H.trans hx hf] at h1
    have h2 : f.rootMultiplicity c ≤ 1 := by
      by_contra h3
      have h4 := (le_rootMultiplicity_iff hf).1 (show 2 ≤ f.rootMultiplicity c by omega)
      rw [pow_two] at h4
      exact not_isUnit_X_sub_C c (H.sqf _ h4)
    have ht0 : 0 ≤ ord x t := by
      by_contra h3
      have h4 := (m3b_ord_add_lt x (a := t) (b := -algebraMap k K c)
        (fun h => by rw [h, (isOrd x).zero] at h3; omega)
        (Or.inr (by rw [m3b_ord_neg, m3b_ord_const]; omega))).2
      rw [← sub_eq_add_neg] at h4; omega
    have h3 := (hs x).resolve_left hs0
    rw [min_eq_left ht0] at h3
    have h4 : (2 * (D.rootMultiplicity c : ℤ)) * ord x (t - algebraMap k K c) ≤
        (2 * B.rootMultiplicity c + f.rootMultiplicity c) * ord x (t - algebraMap k K c) := by
      linarith
    have h5 := le_of_mul_le_mul_right h4 hx
    omega
  have hdeg : D.natDegree ≤ B.natDegree := by
    rw [← splits_iff_card_roots.1 (IsAlgClosed.splits D),
      ← splits_iff_card_roots.1 (IsAlgClosed.splits B)]
    exact Multiset.card_le_card hle
  obtain ⟨x, hx⟩ := exists_pole (k := k) t H.trans
  have h1 := e3 x
  rw [m3b_ord_infty x H.trans hx hD, m3b_ord_infty x H.trans hx hB,
    m3b_ord_infty x H.trans hx hf] at h1
  have h3 := (hs x).resolve_left hs0
  rw [min_eq_right hx.le] at h3
  have h4 : (2 * (B.natDegree : ℤ) + f.natDegree) * -ord x t ≤
      (2 * D.natDegree + 4) * -ord x t := by linarith
  have h5 := le_of_mul_le_mul_right h4 (by omega)
  have := H.deg
  omega

/-! ### 因子の計算 -/

theorem m3b_finite (h : K) : (Function.support fun p : Pl k K => ord p h).Finite := by
  rcases eq_or_ne h 0 with rfl | hh
  · convert! Set.finite_empty
    ext p; simp [(isOrd p).zero]
  · exact finite_ord h hh

variable (k) in
/-- 主因子 -/
def m3b_dv (h : K) : Pl k K →₀ ℤ := Finsupp.ofSupportFinite (fun p => ord p h) (m3b_finite h)

variable (k) in
/-- 極因子 -/
def m3b_po (h : K) : Pl k K →₀ ℤ := Finsupp.ofSupportFinite (fun p => max 0 (-ord p h))
  ((m3b_finite (k := k) h).subset fun p hp => by
    rw [Function.mem_support] at *
    intro h0; rw [h0] at hp; simp at hp)

theorem m3b_dv_apply (h : K) (p : Pl k K) : m3b_dv k h p = ord p h := rfl

theorem m3b_po_apply (h : K) (p : Pl k K) : m3b_po k h p = max 0 (-ord p h) := rfl

theorem m3b_dv_mul {g h : K} (hg : g ≠ 0) (hh : h ≠ 0) :
    m3b_dv k (g * h) = m3b_dv k g + m3b_dv k h := by
  ext p; exact (isOrd p).mul g h hg hh

theorem m3b_dv_inv {h : K} (hh : h ≠ 0) : m3b_dv k h⁻¹ = -m3b_dv k h := by
  ext p; exact m3b_ord_inv p hh

theorem m3b_dv_one : m3b_dv k (1 : K) = 0 := by
  ext p; exact m3b_ord_one p

theorem m3b_degree (D : Pl k K →₀ ℤ) : D.degree = ∑ᶠ p, D p := by
  rw [Finsupp.degree_apply, finsum_eq_sum_of_support_subset _ (s := D.support)]
  intro p hp; simpa using hp

theorem m3b_degree_dv {h : K} (hh : h ≠ 0) : (m3b_dv k h).degree = 0 := by
  rw [m3b_degree]; exact sum_ord h hh

theorem m3b_degree_po (H : Hyp f t y) : (m3b_po k t).degree = 2 := by
  rw [m3b_degree]
  exact (sum_poles t H.trans).trans (by rw [m3b_finrank H]; rfl)

theorem m3b_eff_pos {E : Pl k K →₀ ℤ} (h0 : ∀ p, 0 ≤ E p) (h : 0 < E.degree) : ∃ a, 0 < E a := by
  by_contra! hc
  have : E = 0 := by ext p; exact le_antisymm (hc p) (h0 p)
  rw [this, map_zero] at h; omega

theorem m3b_eff_sub {E : Pl k K →₀ ℤ} (h0 : ∀ p, 0 ≤ E p) {a : Pl k K} (ha : 0 < E a) (p : Pl k K) :
    0 ≤ (E - Finsupp.single a 1 : Pl k K →₀ ℤ) p := by
  classical
  rw [Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · simpa using h0 p

theorem m3b_eff_zero {E : Pl k K →₀ ℤ} (h0 : ∀ p, 0 ≤ E p) (h : E.degree = 0) : E = 0 := by
  by_contra hE
  obtain ⟨a, ha⟩ : ∃ a, 0 < E a := by
    by_contra! hc
    exact hE (by ext p; exact le_antisymm (hc p) (h0 p))
  have h1 : 0 ≤ (E - Finsupp.single a 1).degree := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_nonneg fun p _ => m3b_eff_sub h0 ha p
  rw [map_sub, Finsupp.degree_single, h] at h1
  omega

/-- 次数2の有効因子は2点の和 -/
theorem m3b_eff_two {E : Pl k K →₀ ℤ} (h0 : ∀ p, 0 ≤ E p) (h : E.degree = 2) {a : Pl k K}
    (ha : 0 < E a) : ∃ b, Finsupp.single a 1 + Finsupp.single b 1 = E := by
  have h1 := m3b_eff_sub h0 ha
  have d1 : (E - Finsupp.single a 1).degree = 1 := by
    rw [map_sub, Finsupp.degree_single, h]; rfl
  obtain ⟨b, hb⟩ := m3b_eff_pos h1 (by rw [d1]; exact one_pos)
  have h2 := m3b_eff_zero (m3b_eff_sub h1 hb) (by rw [map_sub, d1, Finsupp.degree_single]; rfl)
  exact ⟨b, by rw [eq_comm, ← sub_eq_zero, ← h2]; abel⟩

/-! ### 次数2の写像`t`のファイバーと対合 -/

/-- `i`は`t`のファイバーの入れ替え、`w a`は`a`を含むファイバーを定める元 -/
structure m3b_Inv (t : K) (i : Pl k K → Pl k K) (w : Pl k K → K) : Prop where
  ne : ∀ a, w a ≠ 0
  mem : ∀ a, w a ∈ IntermediateField.adjoin k {t}
  dv : ∀ a, Finsupp.single a 1 + Finsupp.single (i a) 1 = m3b_dv k (w a) + m3b_po k t
  inv : ∀ a, i (i a) = a
  one : ∃ a, w a = 1
  sub : ∀ c, ∃ a, w a = t - algebraMap k K c

theorem m3b_exists_i (H : Hyp f t y) : ∃ i w, m3b_Inv (k := k) t i w := by
  have ht0 : t ≠ 0 := fun h => H.trans (by rw [h]; exact isAlgebraic_zero)
  have hs0 : ∀ c, t - algebraMap k K c ≠ 0 := fun c h =>
    m3b_trans_sub H.trans c (by rw [h]; exact isAlgebraic_zero)
  let T : Set K := {w | w = 1 ∨ ∃ c, w = t - algebraMap k K c}
  have hT0 : ∀ w ∈ T, w ≠ 0 := by
    rintro w (rfl | ⟨c, rfl⟩)
    exacts [one_ne_zero, hs0 c]
  have hdeg : ∀ w ∈ T, (m3b_dv k w + m3b_po k t).degree = 2 := fun w hw => by
    rw [map_add, m3b_degree_dv (hT0 w hw), m3b_degree_po H]; rfl
  have hpole : ∀ (p : Pl k K) c, ord p t < 0 → ord p (t - algebraMap k K c) = ord p t := by
    intro p c hp
    rw [sub_eq_add_neg]
    exact (m3b_ord_add_lt p ht0 (Or.inr (by rw [m3b_ord_neg, m3b_ord_const]; exact hp))).2
  have hfin : ∀ (p : Pl k K) c, 0 ≤ ord p t → 0 ≤ ord p (t - algebraMap k K c) := by
    intro p c hp
    refine ((isOrd p).mem _ (hs0 c)).1 (sub_mem (((isOrd p).mem _ ht0).2 hp) (p.const_mem c))
  have hnn : ∀ w ∈ T, ∀ p, 0 ≤ (m3b_dv k w + m3b_po k t) p := by
    rintro w (rfl | ⟨c, rfl⟩) p <;> rw [Finsupp.add_apply, m3b_dv_apply, m3b_po_apply]
    · rw [m3b_ord_one]; omega
    · rcases lt_or_ge (ord p t) 0 with hp | hp
      · rw [hpole p c hp]; omega
      · have := hfin p c hp; omega
  have hex : ∀ a : Pl k K, ∃ w ∈ T, 0 < (m3b_dv k w + m3b_po k t) a := by
    intro a
    rcases lt_or_ge (ord a t) 0 with hp | hp
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [Finsupp.add_apply, m3b_dv_apply, m3b_po_apply, m3b_ord_one]; omega
    · obtain ⟨c, hc, -⟩ := exists_res a t (((isOrd a).mem _ ht0).2 hp)
      refine ⟨_, Or.inr ⟨c, rfl⟩, ?_⟩
      have := hc.resolve_left (fun h => hs0 c (sub_eq_zero.2 h))
      rw [Finsupp.add_apply, m3b_dv_apply, m3b_po_apply]; omega
  have huniq : ∀ (a : Pl k K), ∀ w ∈ T, ∀ w' ∈ T, 0 < (m3b_dv k w + m3b_po k t) a →
      0 < (m3b_dv k w' + m3b_po k t) a → w = w' := by
    have h1 : ∀ (a : Pl k K) c, 0 < (m3b_dv k (1 : K) + m3b_po k t) a →
        ¬ 0 < (m3b_dv k (t - algebraMap k K c) + m3b_po k t) a := by
      intro a c h h'
      rw [Finsupp.add_apply, m3b_dv_apply, m3b_po_apply] at h h'
      rw [m3b_ord_one] at h
      rw [hpole a c (by omega)] at h'; omega
    rintro a w (rfl | ⟨c, rfl⟩) w' (rfl | ⟨c', rfl⟩) h h'
    · rfl
    · exact absurd h' (h1 a c' h)
    · exact absurd h (h1 a c h')
    · rw [Finsupp.add_apply, m3b_dv_apply, m3b_po_apply] at h h'
      have hp : 0 ≤ ord a t := by
        by_contra hp
        rw [hpole a c (by omega)] at h; omega
      obtain ⟨d, -, hd⟩ := exists_res a t (((isOrd a).mem _ ht0).2 hp)
      rw [hd c (Or.inr (by omega)), hd c' (Or.inr (by omega))]
  choose w hwT hw using hex
  choose i hi using fun a => m3b_eff_two (hnn _ (hwT a)) (hdeg _ (hwT a)) (hw a)
  have hself : ∀ a, ∀ v ∈ T, 0 < (m3b_dv k v + m3b_po k t) a → w a = v := fun a v hv h =>
    huniq a _ (hwT a) v hv (hw a) h
  have hsurj : ∀ v ∈ T, ∃ a, w a = v := by
    intro v hv
    obtain ⟨a, ha⟩ := m3b_eff_pos (hnn v hv) (by rw [hdeg v hv]; omega)
    exact ⟨a, hself a v hv ha⟩
  refine ⟨i, w, fun a => hT0 _ (hwT a), fun a => ?_, hi, fun a => ?_, hsurj 1 (Or.inl rfl),
    fun c => hsurj _ (Or.inr ⟨c, rfl⟩)⟩
  · rcases hwT a with h | ⟨c, h⟩ <;> rw [h]
    · exact one_mem _
    · exact sub_mem (IntermediateField.mem_adjoin_simple_self k t)
        (IntermediateField.algebraMap_mem _ c)
  · have h1 : w (i a) = w a := by
      refine hself (i a) _ (hwT a) ?_
      classical
      rw [← hi a, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply]
      split_ifs <;> simp
    have h2 := hi (i a)
    rw [h1, ← hi a, add_comm (Finsupp.single a 1), add_right_inj] at h2
    exact Finsupp.single_left_injective one_ne_zero h2

/-! ### 4点を2点に減らす -/

/-- 極が`D`以下の元の空間 -/
def m3b_L (D : Pl k K →₀ ℤ) : Submodule k K := ⨅ p, m3b_V p (-D p)

theorem m3b_mem_L {D : Pl k K →₀ ℤ} {h : K} : h ∈ m3b_L D ↔ ∀ p, h = 0 ∨ -D p ≤ ord p h := by
  simp only [m3b_L, Submodule.mem_iInf, m3b_mem_V]

theorem m3b_L_step (D : Pl k K →₀ ℤ) (W : Submodule k K) [FiniteDimensional k W]
    (hW : W ≤ m3b_L D) (a : Pl k K) :
    ∃ W' : Submodule k K, FiniteDimensional k W' ∧ W' ≤ m3b_L (D - Finsupp.single a 1) ∧
      Module.finrank k W ≤ Module.finrank k W' + 1 := by
  refine ⟨W ⊓ m3b_V a (-D a + 1), Submodule.finiteDimensional_inf_left _ _, ?_,
    m3b_finrank_step W a (-D a) (hW.trans (iInf_le _ a))⟩
  rintro h ⟨h1, h2⟩
  rw [m3b_mem_L]
  intro p
  classical
  rw [Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs with hp
  · subst hp
    exact h2.imp_right fun h => by omega
  · simpa using m3b_mem_L.1 (hW h1) p

theorem m3b_aeval_mem_adjoin (t : K) (P : k[X]) :
    aeval t P ∈ IntermediateField.adjoin k {t} :=
  (IntermediateField.mem_adjoin_simple_iff k _).2 ⟨P, 1, by rw [map_one (aeval t), div_one]⟩

theorem m3b_linInd (H : Hyp f t y) :
    LinearIndependent k ![(1 : K), t, t ^ 2, t ^ 3, y] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_five, Matrix.cons_val, Algebra.smul_def] at hg
  have hP : aeval t (C (g 0) + C (g 1) * X + C (g 2) * X ^ 2 + C (g 3) * X ^ 3) =
      -(algebraMap k K (g 4) * y) := by
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X]
    linear_combination hg
  have h4 : g 4 = 0 := by
    by_contra h4
    apply m3b_y_notMem H
    have h4' : algebraMap k K (g 4) ≠ 0 := by simpa using h4
    rw [show y = -(aeval t (C (g 0) + C (g 1) * X + C (g 2) * X ^ 2 + C (g 3) * X ^ 3)) /
      algebraMap k K (g 4) from eq_div_of_mul_eq h4' (by rw [hP]; ring)]
    refine div_mem (neg_mem ?_) (IntermediateField.algebraMap_mem _ _)
    exact m3b_aeval_mem_adjoin t _
  rw [h4, map_zero, zero_mul, neg_zero] at hP
  have h0 := transcendental_iff.1 H.trans _ hP
  have c0 := congr_arg (coeff · 0) h0
  have c1 := congr_arg (coeff · 1) h0
  have c2 := congr_arg (coeff · 2) h0
  have c3 := congr_arg (coeff · 3) h0
  simp [coeff_X, coeff_C, coeff_X_pow] at c0 c1 c2 c3
  intro i
  fin_cases i <;> assumption

theorem m3b_ord_y (H : Hyp f t y) (p : Pl k K) : 3 * min 0 (ord p t) ≤ ord p y := by
  have h0 := m3b_aeval_ne H.trans (m3b_f_ne H)
  have h1 := m3b_ord_pow p (m3b_y_ne H) 2
  rw [H.eq] at h1
  have ht0 : t ≠ 0 := fun h => H.trans (by rw [h]; exact isAlgebraic_zero)
  rcases lt_or_ge (ord p t) 0 with hp | hp
  · rw [m3b_ord_infty p H.trans hp (m3b_f_ne H)] at h1
    rw [min_eq_right hp.le]
    push_cast at h1
    rcases H.deg with h | h <;> rw [h] at h1 <;> push_cast at h1 <;> omega
  · have := ((isOrd p).mem _ h0).1 (m3b_aeval_mem p (((isOrd p).mem _ ht0).2 hp) f)
    push_cast at h1
    omega

/-- 極が`3κ`以下で、与えた4点で消える元 -/
theorem m3b_exists_fn (H : Hyp f t y) (a b c d : Pl k K) : ∃ h : K, h ≠ 0 ∧
    h ∈ m3b_L (3 • m3b_po k t - Finsupp.single a 1 - Finsupp.single b 1 - Finsupp.single c 1
      - Finsupp.single d 1) := by
  have ht0 : t ≠ 0 := fun h => H.trans (by rw [h]; exact isAlgebraic_zero)
  have hW : Submodule.span k (Set.range ![(1 : K), t, t ^ 2, t ^ 3, y]) ≤
      m3b_L (3 • m3b_po k t) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, m3b_mem_L]
    intro p
    right
    rw [Finsupp.smul_apply, m3b_po_apply]
    have hy := m3b_ord_y H p
    have h1 := m3b_ord_one p
    have h2 := m3b_ord_pow p ht0 2
    have h3 := m3b_ord_pow p ht0 3
    push_cast at h2 h3
    fin_cases j <;> simp only [Matrix.cons_val, nsmul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Nat.cast_ofNat] <;> omega
  have : FiniteDimensional k (Submodule.span k (Set.range ![(1 : K), t, t ^ 2, t ^ 3, y])) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  have h0 := finrank_span_eq_card (m3b_linInd H)
  rw [Fintype.card_fin] at h0
  obtain ⟨W₁, _, hW₁, h1⟩ := m3b_L_step _ _ hW a
  obtain ⟨W₂, _, hW₂, h2⟩ := m3b_L_step _ _ hW₁ b
  obtain ⟨W₃, _, hW₃, h3⟩ := m3b_L_step _ _ hW₂ c
  obtain ⟨W₄, _, hW₄, h4⟩ := m3b_L_step _ _ hW₃ d
  have h5 : W₄ ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at h4; omega
  obtain ⟨h, hh, hh0⟩ := (Submodule.ne_bot_iff _).1 h5
  exact ⟨h, hh0, hW₄ hh⟩

theorem m3b_four (H : Hyp f t y) (a b c d : Pl k K) : ∃ (z x : Pl k K) (h : K), h ≠ 0 ∧
    Finsupp.single a 1 - Finsupp.single c 1 + (Finsupp.single b 1 - Finsupp.single d 1) =
      Finsupp.single z 1 - Finsupp.single x 1 + m3b_dv k h := by
  obtain ⟨i, w, I⟩ := m3b_exists_i H
  obtain ⟨h, hh0, hh⟩ := m3b_exists_fn H c d (i a) (i b)
  rw [m3b_mem_L] at hh
  have hnn : ∀ p, 0 ≤ (3 • m3b_po k t - Finsupp.single c 1 - Finsupp.single d 1
      - Finsupp.single (i a) 1 - Finsupp.single (i b) 1 + m3b_dv k h : Pl k K →₀ ℤ) p := by
    intro p
    have := (hh p).resolve_left hh0
    rw [Finsupp.add_apply, m3b_dv_apply]; omega
  have hdeg : (3 • m3b_po k t - Finsupp.single c 1 - Finsupp.single d 1
      - Finsupp.single (i a) 1 - Finsupp.single (i b) 1 + m3b_dv k h :
      Pl k K →₀ ℤ).degree = 2 := by
    simp only [map_add, map_sub, map_nsmul, Finsupp.degree_single, m3b_degree_dv hh0,
      m3b_degree_po H]
    rfl
  obtain ⟨z, hz⟩ := m3b_eff_pos hnn (by rw [hdeg]; exact two_pos)
  obtain ⟨x, hx⟩ := m3b_eff_two hnn hdeg hz
  refine ⟨z, i x, w a * w b * w x * h⁻¹, mul_ne_zero (mul_ne_zero (mul_ne_zero (I.ne a) (I.ne b))
    (I.ne x)) (inv_ne_zero hh0), ?_⟩
  rw [m3b_dv_mul (mul_ne_zero (mul_ne_zero (I.ne a) (I.ne b)) (I.ne x)) (inv_ne_zero hh0),
    m3b_dv_mul (mul_ne_zero (I.ne a) (I.ne b)) (I.ne x), m3b_dv_mul (I.ne a) (I.ne b),
    m3b_dv_inv hh0]
  ext p
  have e₁ := DFunLike.congr_fun hx p
  have e₂ := DFunLike.congr_fun (I.dv a) p
  have e₃ := DFunLike.congr_fun (I.dv b) p
  have e₄ := DFunLike.congr_fun (I.dv x) p
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat] at *
  linarith

theorem m3b_dl (z p : Pl k K) : dl z p = Finsupp.single z (1 : ℤ) p := by
  classical
  rw [Finsupp.single_apply, dl]
  simp only [eq_comm]

theorem exists_rep (H : Hyp f t y) (D : Pl k K →₀ ℤ) (hD : D.sum (fun _ m => m) = 0) :
    ∃ (z x : Pl k K) (h : K), h ≠ 0 ∧ ∀ p, D p = dl z p - dl x p + ord p h := by
  obtain ⟨b, -⟩ := exists_pole (k := k) t H.trans
  let S : AddSubgroup (Pl k K →₀ ℤ) :=
    { carrier := {D | ∃ (z x : Pl k K) (h : K), h ≠ 0 ∧ D - Finsupp.single b D.degree =
        Finsupp.single z 1 - Finsupp.single x 1 + m3b_dv k h}
      zero_mem' := ⟨b, b, 1, one_ne_zero, by simp [m3b_dv_one]⟩
      add_mem' := by
        rintro D₁ D₂ ⟨z₁, x₁, h₁, h₁0, e₁⟩ ⟨z₂, x₂, h₂, h₂0, e₂⟩
        obtain ⟨z, x, h, h0, e⟩ := m3b_four H z₁ z₂ x₁ x₂
        refine ⟨z, x, h * h₁ * h₂, mul_ne_zero (mul_ne_zero h0 h₁0) h₂0, ?_⟩
        rw [m3b_dv_mul (mul_ne_zero h0 h₁0) h₂0, m3b_dv_mul h0 h₁0, map_add, Finsupp.single_add]
        rw [show D₁ + D₂ - (Finsupp.single b D₁.degree + Finsupp.single b D₂.degree) =
          (D₁ - Finsupp.single b D₁.degree) + (D₂ - Finsupp.single b D₂.degree) by abel, e₁, e₂,
          show ∀ a b c d e f : Pl k K →₀ ℤ, a - b + c + (d - e + f) = a - b + (d - e) + c + f by
            intros; abel, e]
        abel
      neg_mem' := by
        rintro D ⟨z, x, h, h0, e⟩
        refine ⟨x, z, h⁻¹, inv_ne_zero h0, ?_⟩
        rw [m3b_dv_inv h0, map_neg, Finsupp.single_neg]
        rw [show -D - -Finsupp.single b D.degree = -(D - Finsupp.single b D.degree) by abel, e]
        abel }
  have hS : ∀ D, D ∈ S := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => exact S.zero_mem
    | add D₁ D₂ h₁ h₂ => exact S.add_mem h₁ h₂
    | single p n =>
      have h1 : Finsupp.single p 1 ∈ S :=
        ⟨p, b, 1, one_ne_zero, by rw [m3b_dv_one, Finsupp.degree_single, add_zero]⟩
      have h2 := S.zsmul_mem h1 n
      rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h2
  obtain ⟨z, x, h, h0, e⟩ := hS D
  have hD' : D.degree = 0 := hD
  rw [hD', Finsupp.single_zero, sub_zero] at e
  refine ⟨z, x, h, h0, fun p => ?_⟩
  rw [m3b_dl, m3b_dl]
  exact DFunLike.congr_fun e p

/-! ### 一意性 -/

/-- `k(t)`の元の因子は`G + i^* G`の形になる -/
theorem m3b_even (H : Hyp f t y) {i : Pl k K → Pl k K} {w : Pl k K → K} (I : m3b_Inv t i w)
    {q : K} (hq : q ∈ IntermediateField.adjoin k {t}) (hq0 : q ≠ 0) :
    ∃ G : Pl k K → ℤ, ∀ p, ord p q = G p + G (i p) := by
  have hsingle : ∀ a p, Finsupp.single (i a) (1 : ℤ) p = Finsupp.single a 1 (i p) := by
    classical
    intro a p
    rw [Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr ⟨fun h => by rw [← h, I.inv], fun h => by rw [h, I.inv]⟩ rfl rfl
  obtain ⟨b, hb⟩ := I.one
  have hlin : ∀ c, ∃ G : Pl k K → ℤ, ∀ p, ord p (t - algebraMap k K c) = G p + G (i p) := by
    intro c
    obtain ⟨a, ha⟩ := I.sub c
    refine ⟨fun p => Finsupp.single a 1 p - Finsupp.single b 1 p, fun p => ?_⟩
    have e₁ := DFunLike.congr_fun (I.dv a) p
    have e₂ := DFunLike.congr_fun (I.dv b) p
    rw [ha] at e₁
    rw [hb] at e₂
    simp only [Finsupp.add_apply, m3b_dv_apply, m3b_ord_one, hsingle] at e₁ e₂
    simp only
    linarith
  have hpoly : ∀ r : k[X], r ≠ 0 →
      ∃ G : Pl k K → ℤ, ∀ p, ord p (aeval t r) = G p + G (i p) := by
    intro r
    have hr : r.Splits := IsAlgClosed.splits r
    induction hr using Submonoid.closure_induction with
    | mem r hr =>
      intro _
      rcases hr with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨0, fun p => by rw [aeval_C, m3b_ord_const]; rfl⟩
      · obtain ⟨G, hG⟩ := hlin (-c)
        exact ⟨G, fun p => by rw [← hG, map_add, aeval_X, aeval_C, map_neg, sub_neg_eq_add]⟩
    | one => exact fun _ => ⟨0, fun p => by rw [map_one, m3b_ord_one]; rfl⟩
    | mul r s _ _ hr hs =>
      intro h
      obtain ⟨G, hG⟩ := hr (left_ne_zero_of_mul h)
      obtain ⟨G', hG'⟩ := hs (right_ne_zero_of_mul h)
      refine ⟨G + G', fun p => ?_⟩
      rw [map_mul, (isOrd p).mul _ _ (m3b_aeval_ne H.trans (left_ne_zero_of_mul h))
        (m3b_aeval_ne H.trans (right_ne_zero_of_mul h)), hG, hG']
      simp only [Pi.add_apply]; ring
  obtain ⟨r, s, hr, hs, hr', hs', rfl⟩ := m3b_frac hq hq0
  obtain ⟨G, hG⟩ := hpoly r hr
  obtain ⟨G', hG'⟩ := hpoly s hs
  refine ⟨G - G', fun p => ?_⟩
  rw [div_eq_mul_inv, (isOrd p).mul _ _ hr' (inv_ne_zero hs'), m3b_ord_inv p hs', hG, hG']
  simp only [Pi.sub_apply]; ring

/-- 組合せの部分 -/
theorem m3b_comb {i : Pl k K → Pl k K} (hi : ∀ a, i (i a) = a) {z₁ x₁ z₂ x₂ : Pl k K}
    (hne : z₁ ≠ x₁) {G : Pl k K → ℤ}
    (h : ∀ p, dl z₁ p - dl x₁ p - dl z₂ p + dl x₂ p = G p + G (i p)) :
    (z₂ = z₁ ∧ x₂ = x₁) ∨ (z₂ = i x₁ ∧ x₂ = i z₁) := by
  have h1 := h z₁
  have h2 := h (i z₁)
  have h3 := h x₁
  have h4 := h (i x₁)
  rw [hi] at h2 h4
  simp only [dl] at h1 h2 h3 h4
  grind

/-- 超楕円対合による場所の対応と、表し方の一意性 -/
theorem exists_inv (H : Hyp f t y) : ∃ i : Pl k K → Pl k K, Function.Involutive i ∧
    (∀ z w : Pl k K, ∃ h : K, h ≠ 0 ∧ ∀ p, ord p h = dl z p + dl (i z) p - dl w p - dl (i w) p) ∧
    (∀ (z₁ x₁ z₂ x₂ : Pl k K) (h : K), h ≠ 0 → z₁ ≠ x₁ →
      (∀ p, dl z₁ p - dl x₁ p = dl z₂ p - dl x₂ p + ord p h) →
      (z₂ = z₁ ∧ x₂ = x₁) ∨ (z₂ = i x₁ ∧ x₂ = i z₁)) := by
  obtain ⟨i, w, I⟩ := m3b_exists_i H
  have hdv : ∀ a p, dl a p + dl (i a) p = ord p (w a) + max 0 (-ord p t) := fun a p => by
    rw [m3b_dl, m3b_dl]; exact DFunLike.congr_fun (I.dv a) p
  refine ⟨i, I.inv, fun z v => ⟨w z * (w v)⁻¹, mul_ne_zero (I.ne z) (inv_ne_zero (I.ne v)),
    fun p => ?_⟩, ?_⟩
  · rw [(isOrd p).mul _ _ (I.ne z) (inv_ne_zero (I.ne v)), m3b_ord_inv p (I.ne v)]
    have := hdv z p
    have := hdv v p
    omega
  intro z₁ x₁ z₂ x₂ h h0 hne e
  have hdl : ∀ a p : Pl k K, 0 ≤ dl a p := fun a p => by
    unfold dl; split_ifs <;> simp
  have hww := mul_ne_zero (I.ne x₁) (I.ne z₂)
  have hg : h * (w x₁ * w z₂) ∈ IntermediateField.adjoin k {t} := by
    refine m3b_mem_of_bound H fun p => Or.inr ?_
    rw [(isOrd p).mul _ _ h0 hww, (isOrd p).mul _ _ (I.ne x₁) (I.ne z₂)]
    have := e p
    have := hdv x₁ p
    have := hdv z₂ p
    have := hdl z₁ p
    have := hdl x₂ p
    have := hdl (i x₁) p
    have := hdl (i z₂) p
    omega
  have hh : h ∈ IntermediateField.adjoin k {t} := by
    rw [show h = h * (w x₁ * w z₂) / (w x₁ * w z₂) from (mul_div_cancel_right₀ h hww).symm]
    exact div_mem hg (mul_mem (I.mem _) (I.mem _))
  obtain ⟨G, hG⟩ := m3b_even H I hh h0
  exact m3b_comb (G := G) I.inv hne fun p => by rw [← hG]; have := e p; omega

/-- 異なる2点は線形同値でない -/
theorem dl_inj (H : Hyp f t y) (z x : Pl k K) (h : K) (hh : h ≠ 0)
    (e : ∀ p, dl z p - dl x p = ord p h) : z = x := by
  obtain ⟨i, hi, -, hu⟩ := exists_inv H
  by_contra hne
  rcases hu z x z z h hh hne (fun p => by rw [e p]; ring) with ⟨-, h1⟩ | ⟨h1, h2⟩
  · exact hne h1
  · exact hne (hi.injective (h2.symm.trans h1))

/-- `z`の位数が`m`以上であること(`z = 0`を含む) -/
def m3c_V {k K : Type} [Field k] [Field K] [Algebra k K] (x : Pl k K) (m : ℤ) (z : K) : Prop :=
  z = 0 ∨ m ≤ ord x z

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] [FF k K]
  {x : Pl k K}

theorem m3c_ord_one : ord x (1 : K) = 0 := by
  have := (isOrd x).mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at this; omega

theorem m3c_ord_inv {a : K} (ha : a ≠ 0) : ord x a⁻¹ = -ord x a := by
  have := (isOrd x).mul a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, m3c_ord_one] at this; omega

theorem m3c_ord_pow {a : K} (ha : a ≠ 0) (n : ℕ) : ord x (a ^ n) = n * ord x a := by
  induction n with
  | zero => simp [m3c_ord_one]
  | succ n ih =>
    rw [pow_succ, (isOrd x).mul _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem m3c_ord_zpow {a : K} (ha : a ≠ 0) (n : ℤ) : ord x (a ^ n) = n * ord x a := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, m3c_ord_pow ha]
  · rw [zpow_neg, zpow_natCast, m3c_ord_inv (pow_ne_zero _ ha), m3c_ord_pow ha]; ring

theorem m3c_V_zero_iff {z : K} : m3c_V x 0 z ↔ z ∈ x.O := by
  rcases eq_or_ne z 0 with rfl | h
  · simp [m3c_V, x.O.zero_mem]
  · simp [m3c_V, h, (isOrd x).mem z h]

theorem m3c_V.mul {m n : ℤ} {a b : K} (ha : m3c_V x m a) (hb : m3c_V x n b) :
    m3c_V x (m + n) (a * b) := by
  by_cases h : a = 0
  · left; simp [h]
  by_cases h' : b = 0
  · left; simp [h']
  right
  rw [(isOrd x).mul a b h h']
  exact add_le_add (ha.resolve_left h) (hb.resolve_left h')

omit [CharZero k] [IsAlgClosed k] [FF k K] in
theorem m3c_V.mono {m n : ℤ} {a : K} (ha : m3c_V x m a) (h : n ≤ m) : m3c_V x n a :=
  ha.imp_right h.trans

theorem m3c_V.add {m : ℤ} {a b : K} (ha : m3c_V x m a) (hb : m3c_V x m b) :
    m3c_V x m (a + b) := by
  obtain ⟨u, hu, hu1⟩ := (isOrd x).unif
  have hn : m3c_V x (-m) (u ^ (-m)) := Or.inr (by rw [m3c_ord_zpow hu, hu1]; simp)
  have hp : m3c_V x m (u ^ m) := Or.inr (by rw [m3c_ord_zpow hu, hu1]; simp)
  have h1 := hn.mul ha
  have h2 := hn.mul hb
  rw [neg_add_cancel, m3c_V_zero_iff] at h1 h2
  have h3 := hp.mul (m3c_V_zero_iff.2 (x.O.add_mem _ _ h1 h2))
  rw [add_zero] at h3
  convert h3 using 1
  rw [zpow_neg]; field_simp

theorem m3c_V.neg {m : ℤ} {a : K} (ha : m3c_V x m a) : m3c_V x m (-a) := by
  have h := m3c_V.mul (m3c_V_zero_iff.2 (x.O.neg_mem _ x.O.one_mem)) ha
  simpa using h

theorem m3c_V.sub {m : ℤ} {a b : K} (ha : m3c_V x m a) (hb : m3c_V x m b) :
    m3c_V x m (a - b) := by rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem m3c_V_sum {ι : Type} (s : Finset ι) (m : ℤ) (g : ι → K) (h : ∀ i ∈ s, m3c_V x m (g i)) :
    m3c_V x m (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem m3c_V_const (c : k) : m3c_V x 0 (algebraMap k K c) := m3c_V_zero_iff.2 (x.const_mem c)

theorem m3c_ord_const {c : k} (hc : c ≠ 0) : ord x (algebraMap k K c) = 0 := by
  have hc' : algebraMap k K c ≠ 0 := by simpa using hc
  have h1 := (m3c_V_const (x := x) c).resolve_left hc'
  have h2 := (m3c_V_const (x := x) c⁻¹).resolve_left (by simpa using hc)
  rw [map_inv₀, m3c_ord_inv hc'] at h2; omega

variable {L : Type} [Field L] [Algebra k L] [FF k L] [Algebra L K] [IsScalarTower k L K]
  [FiniteDimensional L K]

theorem m3c_V_algebraMap {m : ℤ} {g : L} (h : m3c_V (restr L x) m g) :
    m3c_V x (ram L x * m) (algebraMap L K g) := by
  rcases h with rfl | h
  · left; simp
  · right; rw [ord_algebraMap]; exact mul_le_mul_of_nonneg_left h (by positivity)

/-- トレースの位数の下からの評価 -/
theorem m3c_V_trace (Q : Pl k L) (m : ℤ) (h : K)
    (hh : ∀ x : Pl k K, restr L x = Q → h = 0 ∨ ram L x * (m - 1) < ord x h) :
    m3c_V Q m (Algebra.trace L K h) := by
  by_contra hc
  simp only [m3c_V, not_or, not_le] at hc
  obtain ⟨hg, hlt⟩ := hc
  set g := Algebra.trace L K h with hgdef
  have hg' : algebraMap L K g ≠ 0 := by simpa using hg
  have key := ord_trace Q (g⁻¹ • h) (fun x hx => by
    rcases eq_or_ne h 0 with h0 | h0
    · left; simp [h0]
    right
    have h1 := (hh x hx).resolve_left h0
    rw [Algebra.smul_def, map_inv₀, (isOrd x).mul _ _ (inv_ne_zero hg') h0, m3c_ord_inv hg',
      ord_algebraMap, hx]
    have : (ram L x : ℤ) * ord Q g ≤ ram L x * (m - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega)
  rw [map_smul, ← hgdef, smul_eq_mul, inv_mul_cancel₀ hg, m3c_ord_one] at key
  simp at key

omit [IsAlgClosed k] [FF k K] [FF k L] in
/-- 微分の有限次拡大への延長 -/
theorem m3c_ext (D : Derivation k L L) :
    ∃ D' : Derivation k K K, ∀ g, D' (algebraMap L K g) = algebraMap L K (D g) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let _ : Differential L := ⟨D.restrictScalars ℤ⟩
  let _ : Differential K := Differential.differentialFiniteDimensional L K
  have : DifferentialAlgebra L K := Differential.differentialAlgebraFiniteDimensional
  have key : ∀ g : L, (Differential.deriv (algebraMap L K g) : K) = algebraMap L K (D g) :=
    fun g => DifferentialAlgebra.deriv_algebraMap g
  refine ⟨Derivation.mk'
    { toFun := fun z => Differential.deriv z
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c z => ?_ } ?_, key⟩
  · rw [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, IsScalarTower.algebraMap_apply k L K,
      key, D.map_algebraMap]
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k L K]
  · intro a b
    exact Derivation.leibniz _ a b

omit [CharZero k] [IsAlgClosed k] [FF k K] in
/-- 有限個の元の位数の下界 -/
theorem m3c_exists_bound {ι : Type} [Finite ι] (x : ι → Pl k K) (w : ι → K) :
    ∃ C : ℕ, ∀ i, m3c_V (x i) (-C) (w i) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => (-ord (x i) (w i)).toNat
  exact ⟨C, fun i => Or.inr (by have := hC i; omega)⟩

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] [FF k K]
  {L : Type} [Field L] [Algebra k L] [FF k L] [Algebra L K] [IsScalarTower k L K]
  [FiniteDimensional L K]

/-- 付値環を保つ微分は位数を高々1しか下げない -/
theorem m3c_V_deriv {Q : Pl k L} (D : Derivation k L L) (hD : ∀ g ∈ Q.O, D g ∈ Q.O) {m : ℤ}
    {c : L} (hc : m3c_V Q m c) : m3c_V Q (m - 1) (D c) := by
  obtain ⟨u, hu, hu1⟩ := (isOrd Q).unif
  have hz : ∀ n : ℤ, m3c_V Q n (u ^ n) := fun n =>
    Or.inr (by rw [m3c_ord_zpow hu, hu1]; simp)
  have hv : m3c_V Q 0 (u ^ (-m) * c) := by simpa using (hz (-m)).mul hc
  have e : c = u ^ m * (u ^ (-m) * c) := by rw [zpow_neg]; field_simp
  have hu0 : m3c_V Q 0 (D u) :=
    m3c_V_zero_iff.2 (hD u (m3c_V_zero_iff.1 (Or.inr (by omega))))
  have hDv := m3c_V_zero_iff.2 (hD _ (m3c_V_zero_iff.1 hv))
  rw [e, Derivation.leibniz, Derivation.leibniz_zpow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    zsmul_eq_mul]
  refine m3c_V.add (((hz m).mul hDv).mono (by omega)) ?_
  have hi : m3c_V Q 0 ((m : ℤ) : L) := by
    have := m3c_V_const (x := Q) ((m : ℤ) : k)
    simpa using this
  exact (hv.mul (hi.mul ((hz (m - 1)).mul hu0))).mono (by omega)

/-- 延長した微分が付値環の元の位数を下げる量は有界 -/
theorem m3c_bound (x : Pl k K) (D : Derivation k L L)
    (hD : ∀ g ∈ (restr L x).O, D g ∈ (restr L x).O) (D' : Derivation k K K)
    (hD' : ∀ g, D' (algebraMap L K g) = algebraMap L K (D g)) :
    ∃ C : ℕ, ∀ z ∈ x.O, m3c_V x (-C) (D' z) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set S := (finite_fiber (K := K) (restr L x)).toFinset with hS
  have hSm : ∀ x', x' ∈ S ↔ restr L x' = restr L x := by simp [hS]
  let b := Module.finBasis L K
  obtain ⟨C₁, h₁⟩ := m3c_exists_bound (fun p : S × Fin (Module.finrank L K) => p.1.1)
    (fun p => b.traceDual p.2)
  obtain ⟨C₂, h₂⟩ := m3c_exists_bound (fun _ : Fin (Module.finrank L K) => x) (fun i => b i)
  obtain ⟨C₃, h₃⟩ := m3c_exists_bound (fun _ : Fin (Module.finrank L K) => x) (fun i => D' (b i))
  -- 上のすべての場所で整な元での評価
  have hB : ∀ z : K, (∀ x' ∈ S, m3c_V x' 0 z) →
      m3c_V x (-((ram L x * (C₁ + 1) + C₂ + C₃ : ℕ) : ℤ)) (D' z) := by
    intro z hz
    have hc : ∀ i, m3c_V (restr L x) (-C₁) (Algebra.trace L K (z * b.traceDual i)) := by
      intro i
      refine m3c_V_trace _ _ _ fun x' hx' => ?_
      have hx'S := (hSm x').2 hx'
      refine ((hz x' hx'S).mul (h₁ (⟨x', hx'S⟩, i))).imp_right fun h => ?_
      have hr : (1 : ℤ) ≤ ram L x' := by exact_mod_cast ram_pos (L := L) x'
      dsimp only at h
      nlinarith [Int.natCast_nonneg C₁]
    have ez : z = ∑ i, algebraMap L K (Algebra.trace L K (z * b.traceDual i)) * b i := by
      conv_lhs => rw [← b.sum_repr z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      congr 2
      have := b.traceDual.traceDual_repr_apply z i
      rw [Module.Basis.traceDual_traceDual] at this
      rw [this, Algebra.traceForm_apply]
    rw [ez, map_sum]
    refine m3c_V_sum _ _ _ fun i _ => ?_
    rw [Derivation.leibniz, hD', smul_eq_mul, smul_eq_mul]
    refine m3c_V.add (((m3c_V_algebraMap (hc i)).mul (h₃ i)).mono ?_)
      (((h₂ i).mul (m3c_V_algebraMap (m3c_V_deriv D hD (hc i)))).mono ?_)
    · push_cast; nlinarith [Int.natCast_nonneg C₁, Int.natCast_nonneg C₂, Int.natCast_nonneg C₃,
        Int.natCast_nonneg (ram L x)]
    · push_cast; nlinarith [Int.natCast_nonneg C₁, Int.natCast_nonneg C₂, Int.natCast_nonneg C₃,
        Int.natCast_nonneg (ram L x)]
  refine ⟨ram L x * (C₁ + 1) + C₂ + C₃, fun z hz => ?_⟩
  -- ほかの場所の極を消す元を掛けて帰着する
  obtain ⟨s, hs, hsm⟩ := weak_approx S fun x' => if x' = x then 0 else max 0 (-ord x' z)
  have hsx : ord x s = 0 := by simpa using hsm x ((hSm x).2 rfl)
  have hs0 : ∀ x' ∈ S, m3c_V x' 0 s := fun x' hx' => Or.inr (by
    rw [hsm x' hx']; split_ifs <;> simp)
  have ha0 : ∀ x' ∈ S, m3c_V x' 0 (s * z) := fun x' hx' => by
    by_cases hx : x' = x
    · subst hx; simpa using (hs0 _ hx').mul (m3c_V_zero_iff.2 hz)
    by_cases hz0 : z = 0
    · left; simp [hz0]
    right
    rw [(isOrd x').mul _ _ hs hz0, hsm x' hx', if_neg hx]
    have := le_max_right 0 (-ord x' z); omega
  have e : D' z = s⁻¹ * (D' (s * z) - z * D' s) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hsi : m3c_V x 0 s⁻¹ := Or.inr (by rw [m3c_ord_inv hs, hsx]; simp)
  rw [e]
  have h4 := (m3c_V_zero_iff.2 hz).mul (hB s hs0)
  rw [zero_add] at h4
  have h5 := hsi.mul ((hB _ ha0).sub h4)
  rwa [zero_add] at h5

/-- 不分岐な場所では延長した微分も付値環を保つ -/
theorem m3c_pres (x : Pl k K) (hx : ram L x = 1) (D : Derivation k L L)
    (hD : ∀ g ∈ (restr L x).O, D g ∈ (restr L x).O) (D' : Derivation k K K)
    (hD' : ∀ g, D' (algebraMap L K g) = algebraMap L K (D g)) :
    ∀ z ∈ x.O, D' z ∈ x.O := by
  obtain ⟨C, hC⟩ := m3c_bound x D hD D' hD'
  obtain ⟨u, hu, hu1⟩ := (isOrd (restr L x)).unif
  have hux : ord x (algebraMap L K u) = 1 := by rw [ord_algebraMap, hx, hu1]; simp
  have hu' : algebraMap L K u ≠ 0 := by simpa using hu
  have hDu : m3c_V x 0 (D' (algebraMap L K u)) := by
    rw [hD']
    have := m3c_V_algebraMap (K := K)
      (m3c_V_zero_iff.2 (hD u (m3c_V_zero_iff.1 (Or.inr (by omega)))))
    simpa using this
  have step : ∀ j : ℕ, (∀ z ∈ x.O, m3c_V x (-(j + 1 : ℕ)) (D' z)) →
      ∀ z ∈ x.O, m3c_V x (-(j : ℕ)) (D' z) := by
    intro j hj z hz
    obtain ⟨c, hc, -⟩ := exists_res x z hz
    have hc' : m3c_V x 1 (z - algebraMap k K c) := by
      rcases hc with hc | hc
      · left; rw [hc, sub_self]
      · right; omega
    have hz1 : m3c_V x 0 ((algebraMap L K u)⁻¹ * (z - algebraMap k K c)) := by
      have := m3c_V.mul (x := x) (m := -1) (a := (algebraMap L K u)⁻¹)
        (Or.inr (by rw [m3c_ord_inv hu', hux])) hc'
      simpa using this
    have e : D' z = D' (algebraMap L K u * ((algebraMap L K u)⁻¹ * (z - algebraMap k K c))) := by
      rw [mul_inv_cancel_left₀ hu', map_sub, D'.map_algebraMap, sub_zero]
    rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine m3c_V.add ?_ ((hz1.mul hDu).mono (by simp))
    have := m3c_V.mul (x := x) (m := 1) (Or.inr hux.ge) (hj _ (m3c_V_zero_iff.1 hz1))
    exact this.mono (by push_cast; omega)
  have all : ∀ j : ℕ, (∀ z ∈ x.O, m3c_V x (-(j : ℕ)) (D' z)) → ∀ z ∈ x.O, D' z ∈ x.O := by
    intro j
    induction j with
    | zero => intro h z hz; exact m3c_V_zero_iff.1 (by simpa using h z hz)
    | succ j ih => intro h; exact ih (step j h)
  exact all C hC

end

omit [CharZero k] [IsAlgClosed k] [FF k K] in
theorem m3c_aeval_mem {x : Pl k K} {t : K} (ht : t ∈ x.O) (p : k[X]) : aeval t p ∈ x.O := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact x.O.add_mem _ _ hp hq
  | monomial n a =>
    rw [aeval_monomial]; exact x.O.mul_mem _ _ (x.const_mem a) (pow_mem ht n)

omit [CharZero k] [IsAlgClosed k] [FF k K] in
theorem m3c_transc (H : Hyp f t y) (a : k) : Transcendental k (t - algebraMap k K a)⁻¹ := by
  intro h
  have h1 := h.inv
  rw [inv_inv] at h1
  have h2 := h1.add (isAlgebraic_algebraMap (R := k) (A := K) a)
  rw [sub_add_cancel] at h2
  exact H.trans h2

omit [CharZero k] [IsAlgClosed k] [FF k K] in
theorem m3c_f_ne (H : Hyp f t y) : f ≠ 0 := by
  rintro rfl
  have := H.deg
  simp at this

omit [CharZero k] [IsAlgClosed k] [FF k K] in
theorem m3c_y_ne (H : Hyp f t y) : y ≠ 0 := by
  rintro rfl
  have h := H.eq
  rw [zero_pow two_ne_zero] at h
  exact H.trans ⟨f, m3c_f_ne H, h.symm⟩

/-- 分岐点では`t`の微分が零点を持つ -/
theorem m3c_branch (H : Hyp f t y) (D : Derivation k K K) (x : Pl k K)
    (hD : ∀ z ∈ x.O, D z ∈ x.O) (a : k) (ha : f.IsRoot a)
    (hx : 0 < ord x (t - algebraMap k K a)) : m3c_V x 1 (D t) := by
  have hs1 : m3c_V x 1 (t - algebraMap k K a) := Or.inr (by omega)
  have ht : t ∈ x.O := by
    have := (hs1.mono zero_le_one).add (m3c_V_const (x := x) a)
    rw [sub_add_cancel] at this
    exact m3c_V_zero_iff.1 this
  have hs : t - algebraMap k K a ≠ 0 := by intro h; rw [h, (isOrd x).zero] at hx; omega
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 ha
  have hga : g.eval a ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 h
    exact not_isUnit_X_sub_C a (H.sqf (X - C a) ⟨q, by rw [hg, hq]; ring⟩)
  set w := aeval t g with hw
  have hwO : w ∈ x.O := m3c_aeval_mem ht g
  have hw1 : m3c_V x 1 (w - algebraMap k K (g.eval a)) := by
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := g)
    have h := congrArg (aeval t) hq
    simp only [map_sub, map_mul, aeval_X, aeval_C] at h
    rw [hw, h]
    simpa using hs1.mul (m3c_V_zero_iff.2 (m3c_aeval_mem ht q))
  have hcne : algebraMap k K (g.eval a) ≠ 0 := by simpa using hga
  have hw0 : ¬ m3c_V x 1 w := by
    intro h
    have h1 := h.sub hw1
    rw [sub_sub_cancel] at h1
    have h2 := h1.resolve_left hcne
    rw [m3c_ord_const hga] at h2; omega
  have hwne : w ≠ 0 := fun h => hw0 (Or.inl h)
  have hword : ord x w = 0 := by
    have h1 := (m3c_V_zero_iff.2 hwO).resolve_left hwne
    have h2 : ¬ 1 ≤ ord x w := fun h => hw0 (Or.inr h)
    omega
  have hy2 : y * y = (t - algebraMap k K a) * w := by
    rw [← pow_two, H.eq, hg]; simp [hw]
  have hy1 : m3c_V x 1 y := by
    right
    have h := (isOrd x).mul y y (m3c_y_ne H) (m3c_y_ne H)
    rw [hy2, (isOrd x).mul _ _ hs hwne] at h
    omega
  have hDy := m3c_V_zero_iff.2 (hD y (m3c_V_zero_iff.1 (hy1.mono zero_le_one)))
  have hDw := m3c_V_zero_iff.2 (hD w hwO)
  have e : D t = w⁻¹ * (y * D y + y * D y - (t - algebraMap k K a) * D w) := by
    have h := congrArg D hy2
    rw [Derivation.leibniz, Derivation.leibniz, map_sub, D.map_algebraMap, sub_zero] at h
    simp only [smul_eq_mul] at h
    rw [h]; field_simp; ring
  have hwi : m3c_V x 0 w⁻¹ := Or.inr (by rw [m3c_ord_inv hwne, hword]; simp)
  have h1 := hy1.mul hDy
  have h2 := hwi.mul ((h1.add h1).sub (hs1.mul hDw))
  rw [e]
  simpa using h2

/-- `t`の極での微分の評価 -/
theorem m3c_at_pole (D : Derivation k K K) (x : Pl k K) (hD : ∀ z ∈ x.O, D z ∈ x.O)
    (hx : ord x t < 0) : m3c_V x (2 * ord x t) (D t) := by
  have ht : t ≠ 0 := by intro h; rw [h, (isOrd x).zero] at hx; omega
  have hi : m3c_V x 0 t⁻¹ := Or.inr (by rw [m3c_ord_inv ht]; omega)
  have h1 := m3c_V_zero_iff.2 (hD _ (m3c_V_zero_iff.1 hi))
  have h2 : m3c_V x (ord x t) t := Or.inr le_rfl
  have e : D t = -(t * t * D t⁻¹) := by
    rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
  rw [e]
  exact (((h2.mul h2).mul h1).mono (by omega)).neg

omit [IsAlgClosed k] [FF k K] in
/-- `t`を消す微分は0 -/
theorem m3c_deriv_ne (H : Hyp f t y) (D : Derivation k K K) (hD : D ≠ 0) : D t ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  intro ht
  have hp : ∀ p : k[X], D (aeval t p) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | monomial n a =>
      rw [aeval_monomial, Derivation.leibniz, D.map_algebraMap, Derivation.leibniz_pow, ht]; simp
  have hy : D y = 0 := by
    have h := hp f
    rw [← H.eq, Derivation.leibniz_pow] at h
    simpa [m3c_y_ne H] using h
  apply hD
  ext z
  have hz : z ∈ IntermediateField.adjoin k {t, y} := by rw [H.gen]; trivial
  rw [Derivation.zero_apply]
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => rcases hx with rfl | rfl <;> assumption
  | algebraMap c => exact D.map_algebraMap c
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | inv a _ ha => rw [Derivation.leibniz_inv, ha, smul_zero]
  | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]

omit [CharZero k] [IsAlgClosed k] [FF k K] in
theorem m3c_finrank (H : Hyp f t y) :
    Module.finrank (IntermediateField.adjoin k {t}) K ≤ 2 := by
  set F := IntermediateField.adjoin k {t} with hF
  have ht : t ∈ F := IntermediateField.mem_adjoin_simple_self k t
  let p : F[X] := X ^ 2 - C (aeval (⟨t, ht⟩ : F) f)
  have hpm : p.Monic := monic_X_pow_sub_C _ two_ne_zero
  have hp0 : aeval y p = 0 := by
    have : algebraMap F K (aeval (⟨t, ht⟩ : F) f) = aeval t f := by
      rw [← aeval_algebraMap_apply]; rfl
    simp only [p, map_sub, map_pow, aeval_X, aeval_C]
    rw [this, H.eq, sub_self]
  have hint : IsIntegral F y := ⟨p, hpm, hp0⟩
  have htop : IntermediateField.adjoin F {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [hF, IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← H.gen]
    rfl
  have h1 := IntermediateField.adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top'] at h1
  rw [h1]
  refine (natDegree_le_of_dvd (minpoly.dvd F y hp0) hpm.ne_zero).trans ?_
  simp [p]

/-- 種数1の体の上の種数2の被覆は必ず分岐する -/
theorem exists_ramified (H : Hyp f t y) (L : Type) [Field L] [Algebra k L] [FF k L] [Algebra L K]
    [IsScalarTower k L K] [FiniteDimensional L K]
    (hD : HasInvDeriv k L) :
    ∃ x : Pl k K, 2 ≤ ram L x := by
  classical
  by_contra hcon
  push Not at hcon
  have hram : ∀ x : Pl k K, ram L x = 1 := fun x => by
    have := hcon x; have := ram_pos (L := L) x; omega
  obtain ⟨D₀, hD₀⟩ := hD
  obtain ⟨D, hext⟩ := m3c_ext (K := K) D₀
  have hpres : ∀ x : Pl k K, ∀ z ∈ x.O, D z ∈ x.O := fun x =>
    m3c_pres x (hram x) D₀ (hD₀ _).1 D hext
  have hDne : D ≠ 0 := by
    obtain ⟨x, -⟩ := exists_pole t H.trans
    obtain ⟨u, -, hu, -⟩ := (hD₀ (restr L x)).2
    intro h
    have := hext u
    rw [h, Derivation.zero_apply] at this
    exact hu (by simpa using this.symm)
  have hDt := m3c_deriv_ne H D hDne
  -- 分岐点の場所を選ぶ
  have hbr : ∀ a : k, ∃ x : Pl k K, 0 < ord x (t - algebraMap k K a) := by
    intro a
    obtain ⟨x, hx⟩ := exists_pole _ (m3c_transc H a)
    have hne : t - algebraMap k K a ≠ 0 := by
      intro h; rw [h, inv_zero, (isOrd x).zero] at hx; omega
    rw [m3c_ord_inv hne] at hx
    exact ⟨x, by omega⟩
  choose X₀ hX₀ using hbr
  have hinj : Function.Injective X₀ := by
    intro a b hab
    by_contra hne
    have h1 : m3c_V (X₀ a) 1 (t - algebraMap k K a) := Or.inr (hX₀ a)
    have h2 : m3c_V (X₀ a) 1 (t - algebraMap k K b) := Or.inr (hab ▸ hX₀ b)
    have h3 := h2.sub h1
    rw [sub_sub_sub_cancel_left, ← map_sub] at h3
    have hne' : a - b ≠ 0 := sub_ne_zero.2 hne
    have h4 := h3.resolve_left ((map_ne_zero (algebraMap k K)).2 hne')
    rw [m3c_ord_const hne'] at h4; omega
  set Z := f.roots.toFinset.image X₀ with hZ
  have hcard : 5 ≤ Z.card := by
    rw [hZ, Finset.card_image_of_injective _ hinj, Multiset.toFinset_card_of_nodup
      (nodup_roots (PerfectField.separable_iff_squarefree.2 H.sqf)),
      ← (IsAlgClosed.splits f).natDegree_eq_card_roots]
    have := H.deg; omega
  have ht0 : t ≠ 0 := fun h => H.trans (h ▸ isAlgebraic_zero)
  -- 場所ごとの評価
  have hloc : ∀ x : Pl k K,
      (if x ∈ Z then (1 : ℤ) else 0) - 2 * max 0 (-ord x t) ≤ ord x (D t) := by
    intro x
    by_cases hp : ord x t < 0
    · have h := (m3c_at_pole D x (hpres x) hp).resolve_left hDt
      have hx : x ∉ Z := by
        intro hx
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
        have h1 : m3c_V (X₀ a) 0 (t - algebraMap k K a) := Or.inr (hX₀ a).le
        have h2 := h1.add (m3c_V_const a)
        rw [sub_add_cancel] at h2
        exact absurd (h2.resolve_left ht0) (by omega)
      rw [if_neg hx, max_eq_right (by omega)]; omega
    · rw [max_eq_left (by omega)]
      split_ifs with hx
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        have h := (m3c_branch H D _ (hpres _) a (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ha))
          (hX₀ a)).resolve_left hDt
        omega
      · have h := (m3c_V_zero_iff.2 (hpres x t ((isOrd x).mem t ht0 |>.2 (by omega)))).resolve_left
          hDt
        omega
  set S := (finite_ord (k := k) (D t) hDt).toFinset ∪ (finite_ord (k := k) t ht0).toFinset ∪ Z
    with hS
  have s1 := sum_ord (k := k) (D t) hDt
  rw [finsum_eq_sum_of_support_subset (s := S) _ (by
    intro x hx; simp only [Function.mem_support] at hx; simp [hS, hx])] at s1
  have s2 := sum_poles (k := k) t H.trans
  rw [finsum_eq_sum_of_support_subset (s := S) _ (by
    intro x hx
    have : ord x t ≠ 0 := by rintro h; simp [h] at hx
    simp [hS, this])] at s2
  have s3 := Finset.sum_le_sum fun x (_ : x ∈ S) => hloc x
  have s4 : ∑ x ∈ S, (if x ∈ Z then (1 : ℤ) else 0) = Z.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (by rw [hS]; exact Finset.subset_union_right)]
    simp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2, s4] at s3
  have := m3c_finrank H
  omega

end GenusTwo

/-! ## ねじれ点とFrobenius (M4) -/

section Torsion

open WeierstrassCurve
open scoped Classical

/-! ### 位数による濾過 -/

section M4aVal

variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] [FF k K]

lemma m4a_ord_one (x : Pl k K) : ord x (1 : K) = 0 := by
  have h := (isOrd x).mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

lemma m4a_ord_const (x : Pl k K) (c : k) : ord x (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · subst hc; rw [map_zero]; exact (isOrd x).zero
  have hc' : algebraMap k K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have h1 := ((isOrd x).mem _ hc').1 (x.const_mem c)
  have h2 := ((isOrd x).mem _ (inv_ne_zero hc')).1 (by rw [← map_inv₀]; exact x.const_mem _)
  have h3 := (isOrd x).mul _ _ hc' (inv_ne_zero hc')
  rw [mul_inv_cancel₀ hc', m4a_ord_one] at h3
  omega

lemma m4a_ord_pow (x : Pl k K) {a : K} (ha : a ≠ 0) (n : ℕ) : ord x (a ^ n) = n * ord x a := by
  induction n with
  | zero => simp [m4a_ord_one]
  | succ n ih =>
    rw [pow_succ, (isOrd x).mul _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

lemma m4a_ord_add (x : Pl k K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (h : ord x a ≤ ord x b) : ord x a ≤ ord x (a + b) := by
  have h1 : b = a * (b / a) := by field_simp
  have h2 : a + b = a * (1 + b / a) := by field_simp
  have h3 : b / a ≠ 0 := div_ne_zero hb ha
  have h4 : 1 + b / a ≠ 0 := fun h => hab (by rw [h2, h, mul_zero])
  have h5 := (isOrd x).mul a (b / a) ha h3
  rw [← h1] at h5
  have h6 : b / a ∈ x.O := ((isOrd x).mem _ h3).2 (by omega)
  have h7 := ((isOrd x).mem _ h4).1 (x.O.add_mem _ _ x.O.one_mem h6)
  have h8 := (isOrd x).mul a _ ha h4
  rw [← h2] at h8
  omega

/-- `x`での位数が`m`以上の元の全体 -/
def m4a_V (x : Pl k K) (m : ℤ) : AddSubgroup K where
  carrier := {h | h = 0 ∨ m ≤ ord x h}
  zero_mem' := Or.inl rfl
  neg_mem' := by
    rintro a (h | h)
    · exact Or.inl (by simp [h])
    by_cases a0 : a = 0
    · exact Or.inl (by simp [a0])
    have h1 := (isOrd x).mul (algebraMap k K (-1)) a (by simp) a0
    rw [m4a_ord_const, map_neg, map_one, neg_one_mul] at h1
    exact Or.inr (by omega)
  add_mem' := by
    intro a b ha hb
    by_cases a0 : a = 0
    · simpa [a0] using hb
    by_cases b0 : b = 0
    · simpa [b0] using ha
    by_cases c0 : a + b = 0
    · exact Or.inl c0
    have ha' := ha.resolve_left a0
    have hb' := hb.resolve_left b0
    refine Or.inr ?_
    rcases le_total (ord x a) (ord x b) with h | h
    · exact ha'.trans (m4a_ord_add x a0 b0 c0 h)
    · rw [add_comm] at c0 ⊢
      exact hb'.trans (m4a_ord_add x b0 a0 c0 h)

lemma m4a_mem_V {x : Pl k K} {m : ℤ} {h : K} : h ∈ m4a_V x m ↔ h = 0 ∨ m ≤ ord x h := Iff.rfl

lemma m4a_V_mono {x : Pl k K} {m m' : ℤ} (hm : m' ≤ m) {h : K} (hh : h ∈ m4a_V x m) :
    h ∈ m4a_V x m' := hh.imp_right hm.trans

lemma m4a_V_mul {x : Pl k K} {m m' : ℤ} {a b : K} (ha : a ∈ m4a_V x m) (hb : b ∈ m4a_V x m') :
    a * b ∈ m4a_V x (m + m') := by
  by_cases a0 : a = 0
  · exact Or.inl (by simp [a0])
  by_cases b0 : b = 0
  · exact Or.inl (by simp [b0])
  refine Or.inr ?_
  rw [(isOrd x).mul a b a0 b0]
  exact add_le_add (ha.resolve_left a0) (hb.resolve_left b0)

lemma m4a_V_const (x : Pl k K) (c : k) : algebraMap k K c ∈ m4a_V x 0 :=
  Or.inr (m4a_ord_const x c).ge

lemma m4a_V_pow {x : Pl k K} {m : ℤ} {a : K} (ha : a ∈ m4a_V x m) (j : ℕ) :
    a ^ j ∈ m4a_V x (j * m) := by
  induction j with
  | zero => simpa using m4a_V_const (K := K) x 1
  | succ j ih =>
    rw [pow_succ]
    exact m4a_V_mono (by push_cast; linarith) (m4a_V_mul ih ha)

lemma m4a_V_O {x : Pl k K} {a : K} : a ∈ m4a_V x 0 ↔ a ∈ x.O := by
  by_cases a0 : a = 0
  · simp [a0, x.O.zero_mem]
  · rw [m4a_mem_V, or_iff_right a0, (isOrd x).mem a a0]

lemma m4a_V_smul {x : Pl k K} {c : K} (hc : c ≠ 0) (m : ℤ) (z : K) :
    c * z ∈ m4a_V x (ord x c + m) ↔ z ∈ m4a_V x m := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [m4a_mem_V, hc, hz, (isOrd x).mul c z hc hz]

lemma m4a_V_prime {x : Pl k K} {m n : ℤ} {a b : K}
    (h : a * b ∈ m4a_V x (m + n + 1)) : a ∈ m4a_V x (m + 1) ∨ b ∈ m4a_V x (n + 1) := by
  by_cases a0 : a = 0
  · exact Or.inl (Or.inl a0)
  by_cases b0 : b = 0
  · exact Or.inr (Or.inl b0)
  have h' := h.resolve_left (mul_ne_zero a0 b0)
  rw [(isOrd x).mul a b a0 b0] at h'
  by_cases h1 : m + 1 ≤ ord x a
  · exact Or.inl (Or.inr h1)
  · exact Or.inr (Or.inr (by omega))

/-! ### 射影座標の位数の最小値 -/

/-- `v`の成分の位数の最小値が`m`であること -/
def m4a_N (x : Pl k K) {n : ℕ} (v : Fin n → K) (m : ℤ) : Prop :=
  (∀ i, v i ∈ m4a_V x m) ∧ ¬ ∀ i, v i ∈ m4a_V x (m + 1)

lemma m4a_N_unique {x : Pl k K} {n : ℕ} {v w : Fin n → K} {m m' : ℤ} {c : K} (hc : c ≠ 0)
    (e : ∀ i, c * v i = w i) (h : m4a_N x v m) (h' : m4a_N x w m') : m' = ord x c + m := by
  have a : ∀ j, (∀ i, w i ∈ m4a_V x (ord x c + j)) ↔ ∀ i, v i ∈ m4a_V x j := fun j => by
    simp_rw [← e, m4a_V_smul hc]
  have h1 := (a m).2 h.1
  rcases lt_trichotomy m' (ord x c + m) with l | l | l
  · exact absurd (fun i => m4a_V_mono (by omega) (h1 i)) h'.2
  · exact l
  · exact absurd ((a (m + 1)).1 fun i => m4a_V_mono (by omega) (h'.1 i)) h.2

/-- Gaussの補題 -/
lemma m4a_gauss {x : Pl k K} {v w : Fin 2 → K} {m n : ℤ} (hv : m4a_N x v m) (hw : m4a_N x w n) :
    m4a_N x ![v 0 * w 0, v 0 * w 1 + v 1 * w 0, v 1 * w 1] (m + n) := by
  obtain ⟨v1, v2⟩ := hv
  obtain ⟨w1, w2⟩ := hw
  rw [Fin.forall_fin_two] at v2 w2
  refine ⟨fun i => ?_, fun h => ?_⟩
  · fin_cases i
    · exact m4a_V_mul (v1 0) (w1 0)
    · exact add_mem (m4a_V_mul (v1 0) (w1 1)) (m4a_V_mul (v1 1) (w1 0))
    · exact m4a_V_mul (v1 1) (w1 1)
  have h0 : v 0 * w 0 ∈ m4a_V x (m + n + 1) := h 0
  have h1 : v 0 * w 1 + v 1 * w 0 ∈ m4a_V x (m + n + 1) := h 1
  have h2 : v 1 * w 1 ∈ m4a_V x (m + n + 1) := h 2
  rcases m4a_V_prime h0 with a | a <;>
    rcases m4a_V_prime h2 with b | b
  · exact v2 ⟨a, b⟩
  · have := sub_mem h1 (m4a_V_mono (by omega) (m4a_V_mul a (w1 1)) : v 0 * w 1 ∈ _)
    rw [add_sub_cancel_left] at this
    exact (m4a_V_prime this).elim (fun c => v2 ⟨a, c⟩) fun c => w2 ⟨c, b⟩
  · have := sub_mem h1 (m4a_V_mono (by omega) (m4a_V_mul b (w1 0)) : v 1 * w 0 ∈ _)
    rw [add_sub_cancel_right] at this
    exact (m4a_V_prime this).elim (fun c => v2 ⟨c, b⟩) fun c => w2 ⟨a, c⟩
  · exact w2 ⟨a, b⟩

lemma m4a_hom {x : Pl k K} {n : ℕ} {p : MvPolynomial (Fin n) k} {d : ℕ} (hp : p.IsHomogeneous d)
    {v : Fin n → K} {m : ℤ} (hv : ∀ i, v i ∈ m4a_V x m) :
    MvPolynomial.aeval v p ∈ m4a_V x (d * m) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine sum_mem fun s hs => ?_
  have h1 : ∀ T : Finset (Fin n), ∏ i ∈ T, v i ^ s i ∈ m4a_V x ((∑ i ∈ T, s i : ℕ) * m) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using m4a_V_const (K := K) x 1
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact m4a_V_mono (by push_cast; linarith) (m4a_V_mul (m4a_V_pow (hv a) (s a)) ih)
  have h2 : ∑ i, s i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.1 hs)
  have h3 := m4a_V_mul (m4a_V_const (K := K) x (p.coeff s)) (h1 Finset.univ)
  rwa [h2, zero_add] at h3

lemma m4a_asm (E : WeierstrassCurve k) [E.IsElliptic] {x : Pl k K} {v : Fin 3 → K} {m : ℤ}
    (h : m4a_N x v m) : m4a_N x (fun j => MvPolynomial.aeval v (E.addSubMap j)) (2 * m) := by
  refine ⟨fun j => m4a_hom (E.isHomogeneous_addSubMap j) h.1, fun hc => h.2 fun i => ?_⟩
  have e : ∑ j, (MvPolynomial.C (↑E.Δ'⁻¹ : k) * E.addSubMapCoeff (i, j)) * E.addSubMap j =
      MvPolynomial.X i ^ 4 := MvPolynomial.funext fun y => by
    simpa using E.addSubMapCoeff_condition y i
  have h4 : v i ^ 4 ∈ m4a_V x (4 * m + 1) := by
    have e' := congrArg (MvPolynomial.aeval v) e
    rw [map_sum, map_pow, MvPolynomial.aeval_X] at e'
    rw [← e']
    refine sum_mem fun j _ => ?_
    rw [map_mul]
    exact m4a_V_mono (by push_cast; linarith)
      (m4a_V_mul (m4a_hom ((E.isHomogeneous_addSubMapCoeff (i, j)).C_mul _) h.1) (hc j))
  by_cases h0 : v i = 0
  · exact Or.inl h0
  have := h4.resolve_left (pow_ne_zero 4 h0)
  rw [m4a_ord_pow x h0] at this
  exact Or.inr (by push_cast at this; omega)

end M4aVal

/-! ### `P + Q`と`P - Q`のX座標 -/

section M4aSym

variable {F : Type} [Field F]

theorem m4a_dup {a₁ a₂ a₃ a₄ a₆ p y l : F}
    (hE : y ^ 2 + a₁ * p * y + a₃ * y = p ^ 3 + a₂ * p ^ 2 + a₄ * p + a₆)
    (hl : l * (y - (-y - a₁ * p - a₃)) = 3 * p ^ 2 + 2 * a₂ * p + a₄ - a₁ * y) :
    (y - (-y - a₁ * p - a₃)) ^ 2 * (l ^ 2 + a₁ * l - a₂ - p - p) =
      (p * p) ^ 2 - (2 * a₄ + a₁ * a₃) * (p * p) - (a₃ ^ 2 + 4 * a₆) * (p + p) -
        (a₁ ^ 2 * a₆ + 4 * a₂ * a₆ - a₁ * a₃ * a₄ + a₂ * a₃ ^ 2 - a₄ ^ 2) := by
  grind

theorem m4a_dup' {a₁ a₂ a₃ a₄ a₆ p y : F}
    (hE : y ^ 2 + a₁ * p * y + a₃ * y = p ^ 3 + a₂ * p ^ 2 + a₄ * p + a₆) :
    (y - (-y - a₁ * p - a₃)) ^ 2 = 2 * (p + p) * (p * p) + (a₁ ^ 2 + 4 * a₂) * (p * p) +
      (2 * a₄ + a₁ * a₃) * (p + p) + (a₃ ^ 2 + 4 * a₆) := by
  grind

theorem m4a_add' {a₁ a₂ a₃ a₄ a₆ p q y z l m : F}
    (h₁ : y ^ 2 + a₁ * p * y + a₃ * y = p ^ 3 + a₂ * p ^ 2 + a₄ * p + a₆)
    (h₂ : z ^ 2 + a₁ * q * z + a₃ * z = q ^ 3 + a₂ * q ^ 2 + a₄ * q + a₆)
    (hl : l * (p - q) = y - z) (hm : m * (p - q) = y - (-z - a₁ * q - a₃)) :
    (p - q) ^ 2 * ((l ^ 2 + a₁ * l - a₂ - p - q) + (m ^ 2 + a₁ * m - a₂ - p - q)) =
      2 * (p + q) * (p * q) + (a₁ ^ 2 + 4 * a₂) * (p * q) +
      (2 * a₄ + a₁ * a₃) * (p + q) + (a₃ ^ 2 + 4 * a₆) := by
  grind

theorem m4a_add {a₁ a₂ a₃ a₄ a₆ p q y z l m : F} (h0 : p - q ≠ 0)
    (h₁ : y ^ 2 + a₁ * p * y + a₃ * y = p ^ 3 + a₂ * p ^ 2 + a₄ * p + a₆)
    (h₂ : z ^ 2 + a₁ * q * z + a₃ * z = q ^ 3 + a₂ * q ^ 2 + a₄ * q + a₆)
    (hl : l * (p - q) = y - z) (hm : m * (p - q) = y - (-z - a₁ * q - a₃)) :
    (p - q) ^ 2 * ((l ^ 2 + a₁ * l - a₂ - p - q) * (m ^ 2 + a₁ * m - a₂ - p - q)) =
      (p * q) ^ 2 - (2 * a₄ + a₁ * a₃) * (p * q) - (a₃ ^ 2 + 4 * a₆) * (p + q) -
        (a₁ ^ 2 * a₆ + 4 * a₂ * a₆ - a₁ * a₃ * a₄ + a₂ * a₃ ^ 2 - a₄ ^ 2) := by
  refine mul_left_cancel₀ (pow_ne_zero 2 h0) ?_
  have e₁ : (p - q) ^ 2 * (l ^ 2 + a₁ * l - a₂ - p - q) =
    (y - z) ^ 2 + a₁ * (y - z) * (p - q) - (a₂ + p + q) * (p - q) ^ 2 := by rw [← hl]; ring
  have e₂ : (p - q) ^ 2 * (m ^ 2 + a₁ * m - a₂ - p - q) =
    (y + z + a₁ * q + a₃) ^ 2 + a₁ * (y + z + a₁ * q + a₃) * (p - q) -
      (a₂ + p + q) * (p - q) ^ 2 := by
    rw [show y + z + a₁ * q + a₃ = m * (p - q) by rw [hm]; ring]; ring
  have e : ∀ u v w : F, w * (w * (u * v)) = (w * u) * (w * v) := fun u v w => by ring
  rw [e, e₁, e₂]
  clear e e₁ e₂ hl hm
  grind

/-- 点の組のX座標の対称式 -/
def m4a_S {V : WeierstrassCurve F} (P Q : V.toAffine.Point) : Fin 3 → F :=
  ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1]

lemma m4a_S_comm {V : WeierstrassCurve F} (P Q : V.toAffine.Point) : m4a_S P Q = m4a_S Q P := by
  simp only [m4a_S, mul_comm, add_comm]

lemma m4a_S_neg {V : WeierstrassCurve F} (P Q : V.toAffine.Point) :
    m4a_S P (-Q) = m4a_S P Q := by
  simp only [m4a_S, Affine.Point.xRep_neg]

lemma m4a_sym_zero {V : WeierstrassCurve F} (P : V.toAffine.Point) (j : Fin 3) :
    m4a_S P P j = MvPolynomial.eval (m4a_S P 0) (V.addSubMap j) := by
  fin_cases j <;> simp [m4a_S, addSubMap] <;> ring

lemma m4a_sym_two {V : WeierstrassCurve F} [V.IsElliptic] (P : V.toAffine.Point) (hP : P ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∀ j, c * m4a_S (P + P) 0 j =
      MvPolynomial.eval (m4a_S P P) (V.addSubMap j) := by
  rcases P with _ | ⟨p, y, h⟩
  · exact absurd rfl hP
  have hE := (Affine.equation_iff p y).1 h.1
  have h2 := m4a_dup' hE
  by_cases hy : y = V.toAffine.negY p y
  · have hy' : y - (-y - V.a₁ * p - V.a₃) = 0 := sub_eq_zero.2 hy
    rw [hy', zero_pow two_ne_zero] at h2
    have h0 := V.addSubMap_ne_zero (x := m4a_S (.some p y h) (.some p y h))
      fun e => one_ne_zero (α := F) (by simpa [m4a_S] using congrFun e 2)
    have h1 : MvPolynomial.eval (m4a_S (.some p y h) (.some p y h)) (V.addSubMap 1) = 0 := by
      simp only [m4a_S, addSubMap, b₂, b₄, b₆]
      simp
      linear_combination -h2
    have h3 : MvPolynomial.eval (m4a_S (.some p y h) (.some p y h)) (V.addSubMap 2) = 0 := by
      simp [m4a_S, addSubMap]
      ring
    refine ⟨MvPolynomial.eval (m4a_S (.some p y h) (.some p y h)) (V.addSubMap 0),
      fun e => h0 ?_, fun j => ?_⟩
    · ext j
      fin_cases j
      exacts [e, h1, h3]
    · rw [Affine.Point.add_self_of_Y_eq hy]
      fin_cases j
      · simp [m4a_S]
      · refine Eq.trans ?_ h1.symm
        simp [m4a_S]
      · refine Eq.trans ?_ h3.symm
        simp [m4a_S]
  · have hy' : y - (-y - V.a₁ * p - V.a₃) ≠ 0 := sub_ne_zero.2 hy
    refine ⟨_, pow_ne_zero 2 hy', fun j => ?_⟩
    have hl : V.toAffine.slope p p y y * (y - (-y - V.a₁ * p - V.a₃)) =
        3 * p ^ 2 + 2 * V.a₂ * p + V.a₄ - V.a₁ * y := by
      rw [Affine.slope_of_Y_ne rfl hy]
      exact div_mul_cancel₀ _ hy'
    have h3 := m4a_dup hE hl
    rw [Affine.Point.add_self_of_Y_ne hy]
    fin_cases j
    · simp only [m4a_S, addSubMap, b₄, b₆, b₈, Affine.addX]
      simp
      linear_combination h3
    · simp only [m4a_S, addSubMap, b₂, b₄, b₆, Affine.addX]
      simp
      linear_combination h2
    · simp [m4a_S, addSubMap]
      ring

/-- `(x(P+Q), x(P-Q))`の対称式は、`(x(P), x(Q))`の対称式の2次式で表される -/
lemma m4a_sym {V : WeierstrassCurve F} [V.IsElliptic] (P Q : V.toAffine.Point) :
    ∃ c : F, c ≠ 0 ∧ ∀ j, c * m4a_S (P + Q) (P - Q) j =
      MvPolynomial.eval (m4a_S P Q) (V.addSubMap j) := by
  by_cases hQ : Q = 0
  · subst hQ
    exact ⟨1, one_ne_zero, fun j => by rw [one_mul, add_zero, sub_zero, m4a_sym_zero]⟩
  by_cases hP : P = 0
  · subst hP
    exact ⟨1, one_ne_zero, fun j => by
      rw [one_mul, zero_add, zero_sub, m4a_S_neg, m4a_sym_zero, m4a_S_comm Q]⟩
  by_cases h1 : P = Q
  · subst h1
    rw [sub_self]
    exact m4a_sym_two P hP
  by_cases h2 : P = -Q
  · obtain rfl : Q = -P := by rw [h2, neg_neg]
    rw [add_neg_cancel, sub_neg_eq_add, m4a_S_comm, m4a_S_neg]
    exact m4a_sym_two P hP
  rcases P with _ | ⟨p, y, hp⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨q, z, hq⟩
  · exact absurd rfl hQ
  have hx : p ≠ q := fun e => (Affine.Point.X_eq_iff.1 e).elim h1 h2
  have h0 := sub_ne_zero.2 hx
  have e1 := (Affine.equation_iff p y).1 hp.1
  have e2 := (Affine.equation_iff q z).1 hq.1
  have hl : V.toAffine.slope p q y z * (p - q) = y - z := by
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ h0]
  have hm : V.toAffine.slope p q y (V.toAffine.negY q z) * (p - q) =
      y - (-z - V.a₁ * q - V.a₃) := by
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ h0, Affine.negY]
  have h3 := m4a_add h0 e1 e2 hl hm
  have h4 := m4a_add' e1 e2 hl hm
  refine ⟨_, pow_ne_zero 2 h0, fun j => ?_⟩
  rw [sub_eq_add_neg (Affine.Point.some p y hp), Affine.Point.neg_some, Affine.Point.add_of_X_ne hx,
    Affine.Point.add_of_X_ne hx]
  fin_cases j
  · simp only [m4a_S, addSubMap, b₄, b₆, b₈, Affine.addX, Affine.Point.xRep_some]
    generalize V.toAffine.slope p q y (V.toAffine.negY q z) = m at h3 ⊢
    simp
    linear_combination h3
  · simp only [m4a_S, addSubMap, b₂, b₄, b₆, Affine.addX, Affine.Point.xRep_some]
    generalize V.toAffine.slope p q y (V.toAffine.negY q z) = m at h4 ⊢
    simp
    linear_combination h4
  · simp [m4a_S, addSubMap]
    ring

end M4aSym

/-! ### 高さ -/

section M4aHt

variable {R k K : Type} [Field R] [Field k] [Field K] [Algebra k K] [Algebra R k] [Algebra R K]
  [IsScalarTower R k K] [CharZero k] [IsAlgClosed k] [FF k K]
variable (W : WeierstrassCurve R) [W.IsElliptic]

/-- X座標の極の位数 -/
def m4a_l (x : Pl k K) (P : Pt W K) : ℤ := max 0 (-ord x (xc W P))

omit [IsScalarTower R k K] [Algebra R k] [W.IsElliptic] in
lemma m4a_N_xRep (x : Pl k K) (P : Pt W K) : m4a_N x P.xRep (-m4a_l W x P) := by
  have h1 : ∀ m : ℤ, (1 : K) ∈ m4a_V x m ↔ m ≤ 0 := fun m => by
    rw [m4a_mem_V, m4a_ord_one]; simp
  rcases P with _ | ⟨p, y, h⟩
  · have e : m4a_l W x (.zero : Pt W K) = 0 := by simp [m4a_l, xc, (isOrd x).zero]
    rw [e]
    refine ⟨fun i => ?_, fun hc => ?_⟩
    · fin_cases i
      · exact (h1 _).2 (by simp)
      · exact zero_mem _
    · exact absurd ((h1 _).1 (hc 0)) (by simp)
  · have e : m4a_l W x (.some p y h) = max 0 (-ord x p) := rfl
    rw [e]
    refine ⟨fun i => ?_, fun hc => ?_⟩
    · fin_cases i
      · exact (Or.inr (by omega) : p ∈ m4a_V x (-max 0 (-ord x p)))
      · exact (h1 _).2 (by omega)
    · have a := (h1 _).1 (hc 1)
      have a' : p ∈ m4a_V x _ := hc 0
      rcases a' with b | b
      · rw [b, (isOrd x).zero] at a
        simp at a
      · omega

/-- 平行四辺形の法則の局所版 -/
lemma m4a_par_loc (P Q : Pt W K) : ∃ c : K, c ≠ 0 ∧ ∀ x : Pl k K,
    m4a_l W x (P + Q) + m4a_l W x (P - Q) = 2 * m4a_l W x P + 2 * m4a_l W x Q + ord x c := by
  have i₁ : (W.baseChange K).IsElliptic := inferInstanceAs (W.map (algebraMap R K)).IsElliptic
  have i₂ : (W.baseChange k).IsElliptic := inferInstanceAs (W.map (algebraMap R k)).IsElliptic
  obtain ⟨c, hc, h⟩ := m4a_sym P Q
  refine ⟨c, hc, fun x => ?_⟩
  have h1 := m4a_gauss (m4a_N_xRep W x (P + Q)) (m4a_N_xRep W x (P - Q))
  have h2 := m4a_asm (W.baseChange k) (m4a_gauss (m4a_N_xRep W x P) (m4a_N_xRep W x Q))
  have h3 := m4a_N_unique hc (fun j => (h j).trans ?_) h1 h2
  · omega
  have b : ∀ r : R, algebraMap R K r = algebraMap k K (algebraMap R k r) :=
    IsScalarTower.algebraMap_apply R k K
  have b2 : (W.baseChange K).b₂ = algebraMap k K (W.baseChange k).b₂ :=
    (W.map_b₂ _).trans ((b _).trans (congrArg _ (W.map_b₂ _).symm))
  have b4 : (W.baseChange K).b₄ = algebraMap k K (W.baseChange k).b₄ :=
    (W.map_b₄ _).trans ((b _).trans (congrArg _ (W.map_b₄ _).symm))
  have b6 : (W.baseChange K).b₆ = algebraMap k K (W.baseChange k).b₆ :=
    (W.map_b₆ _).trans ((b _).trans (congrArg _ (W.map_b₆ _).symm))
  have b8 : (W.baseChange K).b₈ = algebraMap k K (W.baseChange k).b₈ :=
    (W.map_b₈ _).trans ((b _).trans (congrArg _ (W.map_b₈ _).symm))
  have a2 : algebraMap k K 2 = 2 := map_ofNat _ 2
  have a4 : algebraMap k K 4 = 4 := map_ofNat _ 4
  fin_cases j <;> simp [m4a_S, addSubMap, b2, b4, b6, b8, a2, a4]

variable (k) in
/-- X座標の極の次数 -/
def m4a_h (P : Pt W K) : ℤ := ∑ᶠ x : Pl k K, m4a_l W x P

omit [IsScalarTower R k K] [Algebra R k] [W.IsElliptic] in
lemma m4a_l_supp (P : Pt W K) : (fun x : Pl k K => m4a_l W x P).support.Finite := by
  by_cases h : xc W P = 0
  · refine Set.finite_empty.subset fun x hx => hx ?_
    simp [m4a_l, h, (isOrd x).zero]
  · refine (finite_ord (k := k) _ h).subset fun x hx h0 => hx ?_
    simp [m4a_l, h0]

lemma m4a_par (P Q : Pt W K) :
    m4a_h k W (P + Q) + m4a_h k W (P - Q) = 2 * m4a_h k W P + 2 * m4a_h k W Q := by
  obtain ⟨c, hc, h⟩ := m4a_par_loc (k := k) W P Q
  have s2 : ∀ P : Pt W K, (fun x : Pl k K => 2 * m4a_l W x P).support.Finite := fun P =>
    (m4a_l_supp W P).subset fun x hx h0 => hx (by simp [show m4a_l W x P = 0 from h0])
  unfold m4a_h
  rw [← finsum_add_distrib (m4a_l_supp W _) (m4a_l_supp W _), finsum_congr h,
    finsum_add_distrib (((s2 P).union (s2 Q)).subset (Function.support_add _ _)) (finite_ord c hc),
    finsum_add_distrib (s2 P) (s2 Q), sum_ord c hc, add_zero, mul_finsum, mul_finsum]

omit [W.IsElliptic] in
lemma m4a_h_cst (P : Pt W k) : m4a_h k W (cst k K W P) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  have : xc W (cst k K W P) = algebraMap k K (xc W P) := by
    cases P
    · exact (map_zero _).symm
    · rfl
  rw [m4a_l, this, m4a_ord_const]
  rfl

lemma m4a_h_nsmul (γ : Pt W K) (h : m4a_h k W γ = 2) (n : ℕ) : m4a_h k W (n • γ) = 2 * n ^ 2 := by
  have key : ∀ n : ℕ, m4a_h k W (n • γ) = 2 * n ^ 2 ∧
      m4a_h k W ((n + 1) • γ) = 2 * (n + 1) ^ 2 := by
    intro n
    induction n with
    | zero =>
      have h0 := m4a_h_cst (K := K) W (0 : Pt W k)
      rw [map_zero] at h0
      simp [h, h0]
    | succ n ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have h1 := m4a_par (k := k) W ((n + 1) • γ) γ
      rw [← succ_nsmul, succ_nsmul γ n, add_sub_cancel_right, ← succ_nsmul, ih.1, ih.2, h] at h1
      push_cast
      linarith
  exact (key n).1

lemma m4a_xc_ord {x : Pl k K} {P : Pt W K} (h : sp W x P ≠ 0) : 0 ≤ ord x (xc W P) := by
  rcases P with _ | ⟨p, y, hp⟩
  · exact (isOrd x).zero.ge
  · have h1 : p ∈ x.O := by
      by_contra hc
      exact h ((isSp W x).pole p y hp hc)
    rcases m4a_V_O.2 h1 with h2 | h2
    · exact (h2 ▸ (isOrd x).zero.ge : 0 ≤ ord x p)
    · exact h2

variable {L : Type} [Field L] [Algebra k L] [Algebra R L] [IsScalarTower R k L] [FF k L]

lemma m4a_h_gen {γ : Pt W L} (H : EllField (k := k) W L γ) : m4a_h k W γ = 2 := by
  obtain ⟨Q, hQ⟩ := H.bij.2 0
  unfold m4a_h
  rw [finsum_eq_single _ Q fun Q' h => ?_]
  · rw [m4a_l, H.xpole Q hQ]; rfl
  · have := m4a_xc_ord W (P := γ) (x := Q') fun h0 => h (H.bij.1 (h0.trans hQ.symm))
    simp [m4a_l, this]

variable [Algebra L K] [IsScalarTower k L K] [FiniteDimensional L K]

lemma m4a_h_map {γ : Pt W L} (H : EllField (k := k) W L γ) :
    m4a_h k W (mp W k (IsScalarTower.toAlgHom k L K) γ) = 2 * Module.finrank L K := by
  obtain ⟨Q, hQ⟩ := H.bij.2 0
  have e : xc W (mp W k (IsScalarTower.toAlgHom k L K) γ) = algebraMap L K (xc W γ) := by
    cases γ
    · exact (map_zero _).symm
    · rfl
  have h1 : ∀ x : Pl k K, m4a_l W x (mp W k (IsScalarTower.toAlgHom k L K) γ) =
      ∑ᶠ _ : restr L x = Q, 2 * (ram L x : ℤ) := fun x => by
    rw [m4a_l, e, ord_algebraMap, finsum_eq_if]
    split_ifs with h
    · rw [h, H.xpole Q hQ]; omega
    · have h2 := m4a_xc_ord W (P := γ) (x := restr L x) fun h0 => h (H.bij.1 (h0.trans hQ.symm))
      have h3 : 0 ≤ (ram L x : ℤ) * ord (restr L x) (xc W γ) := by positivity
      omega
  have h2 := finsum_mem_eq_finite_toFinset_sum (fun x => 2 * (ram L x : ℤ))
    (finite_fiber (K := K) Q)
  have h3 := finsum_mem_eq_finite_toFinset_sum (fun x => ram L x) (finite_fiber (K := K) Q)
  rw [m4a_h, finsum_congr h1, ← sum_ram (K := K) Q]
  refine h2.trans ?_
  rw [← Finset.mul_sum]
  refine congrArg (2 * ·) ?_
  rw [← Nat.cast_sum]
  exact congrArg _ h3.symm

/-! ### 分岐と個数 -/

omit [Algebra R K] [IsScalarTower R k K] [Algebra R L] [IsScalarTower R k L] [Algebra R k] in
/-- 分岐する場所は有限個 -/
lemma m4a_unram (hD : HasInvDeriv k K) :
    ∃ S : Set (Pl k K), S.Finite ∧ ∀ x ∉ S, ram L x = 1 := by
  obtain ⟨D, hD⟩ := hD
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  by_cases h : ∃ g : L, D (algebraMap L K g) ≠ 0
  · obtain ⟨g, hg⟩ := h
    have hg0 : algebraMap L K g ≠ 0 := fun h0 => hg (by rw [h0, map_zero])
    refine ⟨_, (finite_ord (k := k) _ hg).union (finite_ord (k := k) _ hg0), fun x hx => ?_⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hx
    have h1 : g ∈ (restr L x).O := by
      change algebraMap L K g ∈ x.O
      exact ((isOrd x).mem _ hg0).2 hx.2.ge
    obtain ⟨c, hc, -⟩ := exists_res (restr L x) g h1
    obtain ⟨u, hu, hu1⟩ := (isOrd x).unif
    obtain ⟨r, hr⟩ : ∃ r, ram L x = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (ram_pos x)).symm⟩
    set z := algebraMap L K (g - algebraMap k L c) with hz
    have h2 : z ∈ m4a_V x (ram L x) := by
      rcases hc with hc | hc
      · exact Or.inl (by rw [hz, hc, sub_self, map_zero])
      · refine Or.inr ?_
        rw [hz, ord_algebraMap]
        exact le_mul_of_one_le_right (by positivity) hc
    have h3 : D z = D (algebraMap L K g) := by
      rw [hz, map_sub, ← IsScalarTower.algebraMap_apply, map_sub, D.map_algebraMap, sub_zero]
    have hur : ord x (u ^ (r + 1)) = ram L x := by rw [m4a_ord_pow x hu, hu1, hr]; simp
    have h4 : z = u ^ (r + 1) * (z / u ^ (r + 1)) := by field_simp
    have h5 : z / u ^ (r + 1) ∈ m4a_V x 0 := by
      rw [← m4a_V_smul (pow_ne_zero (r + 1) hu), ← h4, hur, add_zero]
      exact h2
    have hDu : D u ∈ m4a_V x 0 :=
      m4a_V_O.2 ((hD x).1 u (m4a_V_O.1 (Or.inr (by omega))))
    have h6 : D z ∈ m4a_V x r := by
      have hu2 : ∀ j : ℕ, u ^ j ∈ m4a_V x j := fun j => Or.inr (by rw [m4a_ord_pow x hu, hu1]; simp)
      have hc : ((r + 1 : ℕ) : K) ∈ m4a_V x 0 := by
        simpa using m4a_V_const (K := K) x ((r + 1 : ℕ) : k)
      rw [h4, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        nsmul_eq_mul, Nat.add_sub_cancel]
      refine add_mem (m4a_V_mono (by push_cast; omega) (m4a_V_mul (hu2 (r + 1))
        (m4a_V_O.2 ((hD x).1 _ (m4a_V_O.1 h5))))) ?_
      exact m4a_V_mono (by omega) (m4a_V_mul h5 (m4a_V_mul hc (m4a_V_mul (hu2 r) hDu)))
    rw [h3] at h6
    have := h6.resolve_left hg
    omega
  · push Not at h
    refine ⟨∅, Set.finite_empty, fun x _ => ?_⟩
    obtain ⟨u, -, hu, -⟩ := (hD x).2
    let D' : Derivation L K K := Derivation.mk'
      { toFun := D
        map_add' := map_add D
        map_smul' := fun a b => by
          rw [RingHom.id_apply, Algebra.smul_def a b, D.leibniz, h, smul_zero, add_zero,
            smul_eq_mul, Algebra.smul_def a (D b)] } fun a b => D.leibniz a b
    have : Algebra.FormallyUnramified L K := .of_isSeparable L K
    have h1 : D' = 0 := by
      rw [← D'.liftKaehlerDifferential_comp, Subsingleton.elim D'.liftKaehlerDifferential 0]
      ext; simp
    exact absurd (DFunLike.congr_fun h1 u) hu

omit [Algebra R K] [IsScalarTower R k K] [Algebra R L] [IsScalarTower R k L] [Algebra R k] in
lemma m4a_inf [Nonempty (Pl k L)] : Infinite (Pl k L) := by
  by_contra hc
  rw [not_infinite_iff_finite] at hc
  have := Fintype.ofFinite (Pl k L)
  obtain ⟨h, h0, h1⟩ := weak_approx (Finset.univ : Finset (Pl k L)) fun _ => 1
  have h2 := sum_ord (k := k) h h0
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl h1] at h2
  simp at h2

/-- `n`倍写像のファイバーの個数は次数に等しい -/
lemma m4a_count {γ : Pt W L} (H : EllField (k := k) W L γ) {δ : Pt W K}
    (H' : EllField (k := k) W K δ) (n : ℕ)
    (h : mp W k (IsScalarTower.toAlgHom k L K) γ = n • δ) :
    Nat.card {P : Pt W k // n • P = 0} = Module.finrank L K := by
  obtain ⟨S, hS, hr⟩ := m4a_unram (L := L) H'.deriv
  have : Nonempty (Pl k L) := ⟨(H.bij.2 0).choose⟩
  have := m4a_inf (k := k) (L := L)
  obtain ⟨Q, hQ⟩ := (hS.image (restr L)).exists_notMem
  have h1 : Nat.card {x : Pl k K // restr L x = Q} = Module.finrank L K := by
    have h3 := finsum_mem_eq_finite_toFinset_sum (fun x => ram L x) (finite_fiber (K := K) Q)
    rw [← sum_ram (K := K) Q]
    refine Eq.trans ?_ h3.symm
    rw [Finset.sum_congr rfl fun x hx => hr x fun hc => hQ ⟨x, hc, by simpa using hx⟩]
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    exact Nat.card_eq_card_finite_toFinset _
  have h2 : ∀ x : Pl k K, restr L x = Q ↔ n • sp W x δ = sp W Q γ := fun x => by
    rw [← map_nsmul, ← h, sp_restr]
    exact H.bij.1.eq_iff.symm
  have h4 : Nat.card {x : Pl k K // restr L x = Q} =
      Nat.card {P : Pt W k // n • P = sp W Q γ} :=
    Nat.card_congr ((Equiv.ofBijective _ H'.bij).subtypeEquiv fun x => h2 x)
  rw [h1] at h4
  have hpos : 0 < Module.finrank L K := Module.finrank_pos
  obtain ⟨⟨P₁, h5⟩⟩ : Nonempty {P : Pt W k // n • P = sp W Q γ} :=
    (Nat.card_pos_iff.1 (h4 ▸ hpos)).1
  rw [h4]
  exact Nat.card_congr ((Equiv.addRight P₁).subtypeEquiv fun P => by
    simp [smul_add, h5])

omit [Algebra L K] [IsScalarTower k L K] [FiniteDimensional L K] in
/-- 代数閉体上の`n`ねじれ点の個数 -/
theorem m4a_main {γ : Pt W L} (H : EllField (k := k) W L γ) (n : ℕ) (hn : 0 < n) :
    Nat.card {P : Pt W k // n • P = 0} = n ^ 2 := by
  have h1 := m4a_h_nsmul (k := k) W _ (m4a_h_gen W H) n
  obtain ⟨i, hi, hfin⟩ := H.lift L (n • γ) fun ⟨P, hP⟩ => by
    rw [← hP, m4a_h_cst] at h1
    have : (0 : ℤ) < n := by exact_mod_cast hn
    nlinarith
  let a := i.toRingHom.toAlgebra
  have : @IsScalarTower k L L _ a.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq _ _ _ _ _ _ _ a _ fun c => (i.commutes c).symm
  have e : mp W k (@IsScalarTower.toAlgHom k L L _ _ _ _ a _ this) γ = n • γ := by
    rw [← hi]
    exact congrArg (fun j => mp W k j γ) (AlgHom.ext fun _ => rfl)
  have h2 := @m4a_h_map R k L _ _ _ _ _ _ _ _ _ _ W _ L _ _ _ _ _ a this hfin _ H
  rw [e, h1] at h2
  rw [@m4a_count R k L _ _ _ _ _ _ _ _ _ _ W _ L _ _ _ _ _ a this hfin _ H _ H n e]
  exact_mod_cast (mul_left_cancel₀ two_ne_zero h2).symm

end M4aHt

theorem card_torsion (W : WeierstrassCurve ℚ) [W.IsElliptic] (n : ℕ) (hn : 0 < n) :
    Nat.card {P : Pt W (AlgebraicClosure ℚ) // n • P = 0} = n ^ 2 := by
  convert m4a_main W (gen_ellField W (AlgebraicClosure ℚ)) n hn

/-- `y² = x³ - x` -/
def W₁ : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- `y² = x³ + x + 1` -/
def W₂ : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 1⟩

/-- Galois群の点への作用 -/
abbrev gal (W : WeierstrassCurve ℚ) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Pt W (AlgebraicClosure ℚ) →+ Pt W (AlgebraicClosure ℚ) := mp W ℚ σ.toAlgHom

-- 証明の方針 位数の積を`5^e * m`(`5 ∤ m`)に分け、`m`ねじれ部分は`p = 5`、`5^e`ねじれ部分は
-- `p = 19`のFrobeniusで消す 両曲線のFrobeniusの跡の差が1になることを使う

-- ねじれ点の座標の整性(付値環での形式群の評価)
section M4bInt

variable {K : Type} [Field K]

/-- 無限遠に近い点の評価 -/
theorem m4b_pt (V : ValuationSubring K) {a b x y : K} (ha : V.valuation a ≤ 1)
    (hb : V.valuation b ≤ 1) (he : y ^ 2 = x ^ 3 + a * x + b) (hx : 1 < V.valuation x) :
    y ≠ 0 ∧ V.valuation (x / y) ≠ 0 ∧ V.valuation (x / y) < 1 ∧
      V.valuation (x / y) ^ 2 * V.valuation x = 1 ∧
      V.valuation (1 / y) = V.valuation (x / y) ^ 3 := by
  set v := V.valuation
  have hx0 : v x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have hlt : v x < v x ^ 3 := by
    calc v x = v x * 1 * 1 := by simp
      _ < v x * v x * v x := by
          gcongr <;> simp [zero_lt_iff, hx0]
      _ = v x ^ 3 := by rw [pow_succ, pow_two]
  have h1 : v (a * x + b) < v (x ^ 3) := by
    calc v (a * x + b) ≤ v x := by
          apply Valuation.map_add_le
          · rw [map_mul]; exact mul_le_of_le_one_left' ha
          · exact hb.trans hx.le
      _ < v x ^ 3 := hlt
      _ = v (x ^ 3) := (map_pow _ _ _).symm
  have hy : v y ^ 2 = v x ^ 3 := by
    rw [← map_pow, ← map_pow, he, add_assoc, Valuation.map_add_eq_of_lt_left _ h1]
  have hy0 : v y ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at hy; exact pow_ne_zero 3 hx0 hy.symm
  have hy0' : y ≠ 0 := by intro h; exact hy0 (by rw [h, map_zero])
  have ht2 : v (x / y) ^ 2 * v x = 1 := by
    rw [map_div₀, div_pow, hy]
    field_simp
  have ht0 : v (x / y) ≠ 0 := by
    intro h; rw [h] at ht2; simp at ht2
  refine ⟨hy0', ht0, ?_, ht2, ?_⟩
  · by_contra hc
    push Not at hc
    have : 1 * v x ≤ v (x / y) ^ 2 * v x := by gcongr; exact one_le_pow₀ hc
    rw [ht2, one_mul] at this
    exact absurd hx (not_lt.mpr this)
  · rw [map_div₀, map_div₀, map_one, div_pow]
    have : v y ^ 3 = v y * v x ^ 3 := by rw [← hy, pow_succ']
    rw [this]
    field_simp

theorem m4b_eqn (E : WeierstrassCurve K) (h1 : E.a₁ = 0) (h2 : E.a₂ = 0) (h3 : E.a₃ = 0)
    {x y : K} (h : E.toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + E.a₄ * x + E.a₆ := by
  have := (Affine.equation_iff _ _).mp h.1
  simp only [h1, h2, h3, zero_mul, add_zero] at this
  exact this

/-- 座標`t = x/y`、`s = 1/y`での割線の関係式 -/
theorem m4b_sec {a b t₁ t₂ s₁ s₂ ℓ ν : K}
    (c₁ : s₁ = t₁ ^ 3 + a * t₁ * s₁ ^ 2 + b * s₁ ^ 3)
    (c₂ : s₂ = t₂ ^ 3 + a * t₂ * s₂ ^ 2 + b * s₂ ^ 3)
    (L₁ : ν * s₁ + ℓ * t₁ = 1) (L₂ : ν * s₂ + ℓ * t₂ = 1)
    (hU : 1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) ≠ 0)
    (hne : ¬(t₁ = t₂ ∧ s₁ = s₂)) :
    -ℓ * (1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) =
      ν * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + a * s₁ ^ 2) := by
  have I2 : (s₂ - s₁) * (1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) =
      (t₂ - t₁) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + a * s₁ ^ 2) := by
    linear_combination c₂ - c₁
  have ht : t₂ - t₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at I2
    have hs := (mul_eq_zero.mp I2).resolve_right hU
    exact hne ⟨by linear_combination -h0, by linear_combination -hs⟩
  apply mul_left_cancel₀ ht
  linear_combination ν * I2 - (1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) * (L₂ - L₁)

/-- 2点を通る直線の関係式 -/
theorem m4b_key (E : WeierstrassCurve K) (h1 : E.a₁ = 0) (h2 : E.a₂ = 0) (h3 : E.a₃ = 0)
    {x₁ y₁ x₂ y₂ : K} (hP : E.toAffine.Nonsingular x₁ y₁) (hQ : E.toAffine.Nonsingular x₂ y₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂))
    (hU : 1 - E.a₄ * (x₂ / y₂) * (1 / y₁ + 1 / y₂) -
      E.a₆ * ((1 / y₁) ^ 2 + 1 / y₁ * (1 / y₂) + (1 / y₂) ^ 2) ≠ 0) :
    y₂ = E.toAffine.slope x₁ x₂ y₁ y₂ * x₂ + (y₁ - E.toAffine.slope x₁ x₂ y₁ y₂ * x₁) ∧
    -E.toAffine.slope x₁ x₂ y₁ y₂ * (1 - E.a₄ * (x₂ / y₂) * (1 / y₁ + 1 / y₂) -
      E.a₆ * ((1 / y₁) ^ 2 + 1 / y₁ * (1 / y₂) + (1 / y₂) ^ 2)) =
    (y₁ - E.toAffine.slope x₁ x₂ y₁ y₂ * x₁) *
      ((x₁ / y₁) ^ 2 + x₁ / y₁ * (x₂ / y₂) + (x₂ / y₂) ^ 2 + E.a₄ * (1 / y₁) ^ 2) := by
  have e₁ := m4b_eqn E h1 h2 h3 hP
  have e₂ := m4b_eqn E h1 h2 h3 hQ
  have hnegY : ∀ x y : K, E.toAffine.negY x y = -y := by
    intro x y; simp [Affine.negY, h1, h3]
  set a := E.a₄
  set b := E.a₆
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hyy := Affine.Y_eq_of_Y_ne hP.1 hQ.1 hx hy
    subst hx hyy
    rw [hnegY] at hy
    have h2y : y₁ - -y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne rfl (by rwa [hnegY]), hnegY]
    have ha4 : E.toAffine.a₄ = a := rfl
    simp only [h1, h2, ha4, mul_zero, zero_mul, add_zero, sub_zero]
    refine ⟨by ring, ?_⟩
    have h2' : (2 : K) ≠ 0 := by
      intro h; apply h2y; linear_combination y₁ * h
    rw [show y₁ - -y₁ = 2 * y₁ by ring]
    field_simp
    linear_combination (-3 * (3 * x₁ ^ 2 + a)) * e₁
  · rw [Affine.slope_of_X_ne hx]
    have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hline : y₂ = (y₁ - y₂) / (x₁ - x₂) * x₂ + (y₁ - (y₁ - y₂) / (x₁ - x₂) * x₁) := by
      field_simp; ring
    refine ⟨hline, ?_⟩
    generalize (y₁ - y₂) / (x₁ - x₂) = ℓ at hline ⊢
    apply m4b_sec
    · field_simp; linear_combination e₁
    · field_simp; linear_combination e₂
    · field_simp; ring
    · have : y₁ - ℓ * x₁ = y₂ - ℓ * x₂ := by linear_combination -hline
      rw [this]; field_simp; ring
    · exact hU
    · rintro ⟨ht, hs⟩
      have hyy : y₁ = y₂ := by
        field_simp at hs; exact hs.symm
      subst hyy
      field_simp at ht
      exact hx ht

/-- 和のX座標の根と係数の関係 -/
theorem m4b_vieta (E : WeierstrassCurve K) (h1 : E.a₁ = 0) (h2 : E.a₂ = 0) (h3 : E.a₃ = 0)
    {x₁ y₁ x₂ y₂ : K} (hP : E.toAffine.Nonsingular x₁ y₁) (hQ : E.toAffine.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) :
    x₁ * x₂ * E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) =
      (y₁ - E.toAffine.slope x₁ x₂ y₁ y₂ * x₁) ^ 2 - E.a₆ ∧
    x₁ * x₂ + x₁ * E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) +
      x₂ * E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) =
      E.a₄ - 2 * E.toAffine.slope x₁ x₂ y₁ y₂ * (y₁ - E.toAffine.slope x₁ x₂ y₁ y₂ * x₁) ∧
    x₁ + x₂ + E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) =
      E.toAffine.slope x₁ x₂ y₁ y₂ ^ 2 := by
  have hV := Affine.addPolynomial_slope hP.1 hQ.1 hxy
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hV
  obtain ⟨-, he1, he2, he3⟩ := Cubic.mk.inj hV
  have ha1 : E.toAffine.a₁ = 0 := h1
  have ha2 : E.toAffine.a₂ = 0 := h2
  have ha3 : E.toAffine.a₃ = 0 := h3
  simp only [ha1, ha2, ha3] at he1 he2 he3
  refine ⟨by linear_combination he3, by linear_combination -he2, by linear_combination he1⟩

/-- 3点の`x/y`の和 -/
theorem m4b_tsum {a b x₁ x₂ x₃ y₁ y₂ ℓ ν : K} (hy₁ : y₁ = ℓ * x₁ + ν) (hy₂ : y₂ = ℓ * x₂ + ν)
    (e3 : x₁ * x₂ * x₃ = ν ^ 2 - b) (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a - 2 * ℓ * ν)
    (e1 : x₁ + x₂ + x₃ = ℓ ^ 2) (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : ℓ * x₃ + ν ≠ 0) (hν : ν ≠ 0) :
    (x₃ / -(ℓ * x₃ + ν) - x₁ / y₁ - x₂ / y₂) * (1 + a * (ℓ / ν) ^ 2 - b * (ℓ / ν) ^ 3) =
      1 / ν * (3 * b * (ℓ / ν) ^ 2 - 2 * a * (ℓ / ν)) := by
  have hi : y₁ * y₂ * (ℓ * x₃ + ν) = ν ^ 3 + a * ℓ ^ 2 * ν - b * ℓ ^ 3 := by
    rw [hy₁, hy₂]
    linear_combination ℓ ^ 3 * e3 + ℓ ^ 2 * ν * e2 + ℓ * ν ^ 2 * e1
  have hii : x₁ * y₂ * (ℓ * x₃ + ν) + x₂ * y₁ * (ℓ * x₃ + ν) + x₃ * y₁ * y₂ =
      2 * a * ℓ * ν - 3 * b * ℓ ^ 2 := by
    rw [hy₁, hy₂]
    linear_combination 3 * ℓ ^ 2 * e3 + 2 * ℓ * ν * e2 + ν ^ 2 * e1
  have hD : ν ^ 3 + a * ℓ ^ 2 * ν - b * ℓ ^ 3 ≠ 0 := by
    rw [← hi]; exact mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  have hfac : 1 + a * (ℓ / ν) ^ 2 - b * (ℓ / ν) ^ 3 =
      (ν ^ 3 + a * ℓ ^ 2 * ν - b * ℓ ^ 3) / ν ^ 3 := by
    field_simp
  rw [hfac]
  generalize ℓ * x₃ + ν = Y₃ at hi hii h₃ ⊢
  have hs : x₃ / -Y₃ - x₁ / y₁ - x₂ / y₂ =
      -(x₁ * y₂ * Y₃ + x₂ * y₁ * Y₃ + x₃ * y₁ * y₂) / (y₁ * y₂ * Y₃) := by
    field_simp; ring
  rw [hs, hi, hii]
  generalize ν ^ 3 + a * ℓ ^ 2 * ν - b * ℓ ^ 3 = D at hD ⊢
  field_simp
  ring


theorem m4b_nat (V : ValuationSubring K) (n : ℕ) : V.valuation (n : K) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr (natCast_mem V n)

theorem m4b_mul_lt (V : ValuationSubring K) {x y : K} (hx : V.valuation x ≤ 1)
    (hy : V.valuation y < 1) : V.valuation (x * y) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hx zero_le hy

/-- 無限遠に近い2点の和の評価 -/
theorem m4b_add (V : ValuationSubring K) (E : WeierstrassCurve K) (h1 : E.a₁ = 0)
    (h2 : E.a₂ = 0) (h3 : E.a₃ = 0) (ha : V.valuation E.a₄ ≤ 1) (hb : V.valuation E.a₆ ≤ 1)
    {x₁ y₁ x₂ y₂ : K} (hP : E.toAffine.Nonsingular x₁ y₁) (hQ : E.toAffine.Nonsingular x₂ y₂)
    (hx₁ : 1 < V.valuation x₁) (hx₂ : 1 < V.valuation x₂)
    (hle : V.valuation (x₂ / y₂) ≤ V.valuation (x₁ / y₁))
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) :
    1 < V.valuation (E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂)) ∧
    V.valuation (E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) /
        E.toAffine.addY x₁ x₂ y₁ (E.toAffine.slope x₁ x₂ y₁ y₂) - x₁ / y₁ - x₂ / y₂) <
      V.valuation (x₁ / y₁) := by
  have e₁ := m4b_eqn E h1 h2 h3 hP
  have e₂ := m4b_eqn E h1 h2 h3 hQ
  obtain ⟨hy₁, hτ₁0, hτ₁1, hX₁, hs₁⟩ := m4b_pt V ha hb e₁ hx₁
  obtain ⟨hy₂, hτ₂0, hτ₂1, hX₂, hs₂⟩ := m4b_pt V ha hb e₂ hx₂
  have hS := Affine.nonsingular_add hP hQ hxy
  have hY3 : E.toAffine.addY x₁ x₂ y₁ (E.toAffine.slope x₁ x₂ y₁ y₂) =
      -(E.toAffine.slope x₁ x₂ y₁ y₂ * E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) +
        (y₁ - E.toAffine.slope x₁ x₂ y₁ y₂ * x₁)) := by
    have ha1 : E.toAffine.a₁ = 0 := h1
    have ha3 : E.toAffine.a₃ = 0 := h3
    simp only [Affine.addY, Affine.negY, Affine.negAddY, ha1, ha3]
    ring
  set v := V.valuation
  set a := E.a₄
  set b := E.a₆
  set ℓ := E.toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := E.toAffine.addX x₁ x₂ ℓ
  set ν := y₁ - ℓ * x₁ with hν
  set t₁ := x₁ / y₁
  set t₂ := x₂ / y₂
  set s₁ := 1 / y₁
  set s₂ := 1 / y₂
  set τ₁ := v t₁
  set τ₂ := v t₂
  have hs₁1 : v s₁ < 1 := by rw [hs₁]; exact pow_lt_one₀ zero_le hτ₁1 (by norm_num)
  have hs₂1 : v s₂ < 1 := by rw [hs₂]; exact pow_lt_one₀ zero_le hτ₂1 (by norm_num)
  -- `U`は単数
  have hU : v (1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) = 1 := by
    have hW : v (a * t₂ * (s₁ + s₂) + b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) < 1 := by
      apply Valuation.map_add_lt
      · rw [mul_comm]
        exact m4b_mul_lt V (Valuation.map_add_le _ hs₁1.le hs₂1.le) (m4b_mul_lt V ha hτ₂1)
      · apply m4b_mul_lt V hb
        refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
        · rw [pow_two]; exact m4b_mul_lt V hs₁1.le hs₁1
        · exact m4b_mul_lt V hs₁1.le hs₂1
        · rw [pow_two]; exact m4b_mul_lt V hs₂1.le hs₂1
    have : v (1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) - 1) < v 1 := by
      rw [map_one, show 1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) - 1 =
        -(a * t₂ * (s₁ + s₂) + b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) by ring, Valuation.map_neg]
      exact hW
    rw [Valuation.map_eq_of_sub_lt _ this, map_one]
  have hU0 : 1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) ≠ 0 := by
    intro h; rw [h, map_zero] at hU; exact zero_ne_one hU
  obtain ⟨hline, hkey⟩ := m4b_key E h1 h2 h3 hP hQ hy₁ hy₂ hxy hU0
  obtain ⟨e3, e2, e1⟩ := m4b_vieta E h1 h2 h3 hP hQ hxy
  replace hline : y₂ = ℓ * x₂ + ν := hline
  replace hkey : -ℓ * (1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) =
      ν * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + a * s₁ ^ 2) := hkey
  replace e3 : x₁ * x₂ * x₃ = ν ^ 2 - b := e3
  replace e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a - 2 * ℓ * ν := e2
  replace e1 : x₁ + x₂ + x₃ = ℓ ^ 2 := e1
  have hν0 : ν ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hkey
    have hl : ℓ = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_right hU0)
    apply hy₁
    have : y₁ = ν + ℓ * x₁ := by rw [hν]; ring
    rw [this, h0, hl, zero_mul, add_zero]
  have hvν0 : v ν ≠ 0 := (Valuation.ne_zero_iff v).mpr hν0
  -- `N`の評価
  have hN : v (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + a * s₁ ^ 2) ≤ τ₁ ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
    · exact (map_pow _ _ _).le
    · rw [map_mul, pow_two]; gcongr
    · rw [map_pow]; exact pow_le_pow_left₀ zero_le hle 2
    · rw [map_mul, map_pow, hs₁, ← pow_mul]
      calc v a * τ₁ ^ (3 * 2) ≤ 1 * τ₁ ^ 2 :=
            mul_le_mul' ha (pow_le_pow_of_le_one zero_le hτ₁1.le (by norm_num))
        _ = τ₁ ^ 2 := one_mul _
  have hμ : v (ℓ / ν) ≤ τ₁ ^ 2 := by
    have h := congrArg v hkey
    rw [map_mul, map_mul, Valuation.map_neg, hU, mul_one] at h
    rw [map_div₀, h, mul_div_cancel_left₀ _ hvν0]
    exact hN
  have hμ1 : v (ℓ / ν) < 1 := hμ.trans_lt (pow_lt_one₀ zero_le hτ₁1 two_ne_zero)
  -- `1/ν`の評価
  have hβeq : 1 / ν = s₂ + ℓ / ν * t₂ := by
    simp only [s₂, t₂]; field_simp; linear_combination hline
  have hβ : v (1 / ν) ≤ τ₁ ^ 2 * τ₂ := by
    rw [hβeq]
    apply Valuation.map_add_le
    · rw [hs₂, pow_succ]; gcongr
    · rw [map_mul]; gcongr
  have hpos : 0 < τ₁ * τ₂ := zero_lt_iff.mpr (mul_ne_zero hτ₁0 hτ₂0)
  have hβlt : v (1 / ν) < τ₁ * τ₂ := by
    refine hβ.trans_lt ?_
    calc τ₁ ^ 2 * τ₂ = τ₁ * (τ₁ * τ₂) := by rw [pow_two, mul_assoc]
      _ < 1 * (τ₁ * τ₂) := mul_lt_mul_of_pos_right hτ₁1 hpos
      _ = τ₁ * τ₂ := one_mul _
  have hνβ : v ν * v (1 / ν) = 1 := by rw [← map_mul, mul_one_div_cancel hν0, map_one]
  have hβ1 : v (1 / ν) < 1 := hβlt.trans_le (mul_le_one' hτ₁1.le hτ₂1.le)
  have hν1 : 1 < v ν := by
    by_contra h
    push Not at h
    have : v ν * v (1 / ν) < 1 := mul_lt_one_of_nonneg_of_lt_one_right h zero_le hβ1
    rw [hνβ] at this
    exact lt_irrefl _ this
  -- 和のX座標
  have hx3v : v x₁ * v x₂ * v x₃ = v ν ^ 2 := by
    rw [← map_mul, ← map_mul, e3, ← map_pow]
    apply Valuation.map_sub_eq_of_lt_left
    calc v b ≤ 1 := hb
      _ < v ν ^ 2 := one_lt_pow₀ hν1 two_ne_zero
      _ = v (ν ^ 2) := (map_pow _ _ _).symm
  have hx3β : v x₃ * v (1 / ν) ^ 2 = (τ₁ * τ₂) ^ 2 := by
    calc v x₃ * v (1 / ν) ^ 2 =
          (τ₁ ^ 2 * v x₁) * (τ₂ ^ 2 * v x₂) * (v x₃ * v (1 / ν) ^ 2) := by
          rw [hX₁, hX₂, one_mul, one_mul]
      _ = (τ₁ * τ₂) ^ 2 * ((v x₁ * v x₂ * v x₃) * v (1 / ν) ^ 2) := by rw [mul_pow]; ac_rfl
      _ = (τ₁ * τ₂) ^ 2 * (v ν * v (1 / ν)) ^ 2 := by rw [hx3v, mul_pow (v ν)]
      _ = (τ₁ * τ₂) ^ 2 := by rw [hνβ, one_pow, mul_one]
  have hx3 : 1 < v x₃ := by
    by_contra h
    push Not at h
    have h1' : v x₃ * v (1 / ν) ^ 2 ≤ v (1 / ν) ^ 2 := mul_le_of_le_one_left' h
    have h2' : v (1 / ν) ^ 2 < (τ₁ * τ₂) ^ 2 := pow_lt_pow_left₀ hβlt zero_le two_ne_zero
    rw [hx3β] at h1'
    exact lt_irrefl _ (h1'.trans_lt h2')
  refine ⟨hx3, ?_⟩
  rw [hY3] at hS ⊢
  have e₃ := m4b_eqn E h1 h2 h3 hS
  obtain ⟨hy₃, -, -, -, -⟩ := m4b_pt V ha hb e₃ hx3
  have hY0 : ℓ * x₃ + ν ≠ 0 := fun h => hy₃ (by rw [h, neg_zero])
  have htsum : (x₃ / -(ℓ * x₃ + ν) - t₁ - t₂) * (1 + a * (ℓ / ν) ^ 2 - b * (ℓ / ν) ^ 3) =
      1 / ν * (3 * b * (ℓ / ν) ^ 2 - 2 * a * (ℓ / ν)) :=
    m4b_tsum (by rw [hν]; ring) hline e3 e2 e1 hy₁ hy₂ hY0 hν0
  have hD1 : v (1 + a * (ℓ / ν) ^ 2 - b * (ℓ / ν) ^ 3) = 1 := by
    have hlt : v (a * (ℓ / ν) ^ 2 - b * (ℓ / ν) ^ 3) < 1 := by
      apply Valuation.map_sub_lt
      · exact m4b_mul_lt V ha (by rw [map_pow]; exact pow_lt_one₀ zero_le hμ1 two_ne_zero)
      · exact m4b_mul_lt V hb (by rw [map_pow]; exact pow_lt_one₀ zero_le hμ1 three_ne_zero)
    rw [add_sub_assoc, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hnum : v (3 * b * (ℓ / ν) ^ 2 - 2 * a * (ℓ / ν)) ≤ 1 := by
    have h3 : v (3 : K) ≤ 1 := by have := m4b_nat V 3; rwa [Nat.cast_ofNat] at this
    have h2 : v (2 : K) ≤ 1 := by have := m4b_nat V 2; rwa [Nat.cast_ofNat] at this
    apply Valuation.map_sub_le
    · rw [map_mul, map_mul, map_pow]
      exact mul_le_one' (mul_le_one' h3 hb) (pow_le_one₀ zero_le hμ1.le)
    · rw [map_mul, map_mul]
      exact mul_le_one' (mul_le_one' h2 ha) hμ1.le
  have hv := congrArg v htsum
  rw [map_mul, map_mul, hD1, mul_one] at hv
  rw [hv]
  calc v (1 / ν) * v (3 * b * (ℓ / ν) ^ 2 - 2 * a * (ℓ / ν)) ≤ v (1 / ν) * 1 := by gcongr
    _ < τ₁ * τ₂ := by rw [mul_one]; exact hβlt
    _ ≤ τ₁ * 1 := by gcongr
    _ = τ₁ := mul_one _

/-- 点の`x/y` 無限遠点では0 -/
def m4b_tf {E : WeierstrassCurve K} : E.toAffine.Point → K
  | .zero => 0
  | .some x y _ => x / y

/-- 剰余標数と素な位数のねじれ点の座標は整 -/
theorem m4b_int (V : ValuationSubring K) (E : WeierstrassCurve K) (h1 : E.a₁ = 0)
    (h2 : E.a₂ = 0) (h3 : E.a₃ = 0) (ha : V.valuation E.a₄ ≤ 1) (hb : V.valuation E.a₆ ≤ 1)
    (n : ℕ) (hn : V.valuation (n : K) = 1) {x y : K} (h : E.toAffine.Nonsingular x y)
    (ht : n • Affine.Point.some x y h = 0) : V.valuation x ≤ 1 := by
  by_contra hx
  push Not at hx
  obtain ⟨hy0, hτ0, hτ1, -, -⟩ := m4b_pt V ha hb (m4b_eqn E h1 h2 h3 h) hx
  have hnegY : ∀ x y : K, E.toAffine.negY x y = -y := by
    intro x y; simp [Affine.negY, h1, h3]
  -- `k P`は無限遠に近く、`x/y`はほぼ`k`倍
  have claim : ∀ k : ℕ, (k • Affine.Point.some x y h = 0 ∨
      ∃ x' y' h', k • Affine.Point.some x y h = Affine.Point.some x' y' h' ∧
        1 < V.valuation x') ∧
      V.valuation (m4b_tf (k • Affine.Point.some x y h) - k * (x / y)) <
        V.valuation (x / y) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Or.inl (zero_nsmul _), ?_⟩
      rw [zero_nsmul, Nat.cast_zero, zero_mul, sub_zero]
      exact zero_lt_iff.mpr (by simpa [m4b_tf] using hτ0)
    | succ k ih =>
      obtain ⟨hk, hkv⟩ := ih
      rw [succ_nsmul]
      rcases hk with hk0 | ⟨x₂, y₂, h₂, hkP, hx₂⟩
      · rw [hk0, zero_add]
        refine ⟨Or.inr ⟨x, y, h, rfl, hx⟩, ?_⟩
        rw [hk0] at hkv
        have e : m4b_tf (Affine.Point.some x y h) - ((k + 1 : ℕ) : K) * (x / y) =
            m4b_tf (0 : E.toAffine.Point) - k * (x / y) := by
          simp only [m4b_tf]; push_cast; ring
        rwa [e]
      · rw [hkP] at hkv ⊢
        have hle : V.valuation (x₂ / y₂) ≤ V.valuation (x / y) := by
          have e : x₂ / y₂ = (x₂ / y₂ - k * (x / y)) + k * (x / y) := by ring
          rw [e]
          apply Valuation.map_add_le _ hkv.le
          rw [map_mul]; exact mul_le_of_le_one_left' (m4b_nat V k)
        rw [add_comm (Affine.Point.some x₂ y₂ h₂)]
        by_cases hxy : x = x₂ ∧ y = E.toAffine.negY x₂ y₂
        · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
          refine ⟨Or.inl rfl, ?_⟩
          obtain ⟨hxx, hyy⟩ := hxy
          rw [hnegY] at hyy
          have e : m4b_tf (0 : E.toAffine.Point) - ((k + 1 : ℕ) : K) * (x / y) =
              m4b_tf (Affine.Point.some x₂ y₂ h₂) - k * (x / y) := by
            simp only [m4b_tf]
            rw [← hxx, show y₂ = -y by rw [hyy, neg_neg], div_neg]
            push_cast; ring
          rwa [e]
        · rw [Affine.Point.add_some hxy]
          obtain ⟨hx₃, hd⟩ := m4b_add V E h1 h2 h3 ha hb h h₂ hx hx₂ hle hxy
          refine ⟨Or.inr ⟨_, _, _, rfl, hx₃⟩, ?_⟩
          simp only [m4b_tf] at hkv ⊢
          rw [show ∀ u : K, u - ((k + 1 : ℕ) : K) * (x / y) =
              (u - x / y - x₂ / y₂) + (x₂ / y₂ - k * (x / y)) by intro u; push_cast; ring]
          exact Valuation.map_add_lt _ hd hkv
  obtain ⟨-, hc⟩ := claim n
  rw [ht] at hc
  simp only [m4b_tf, zero_sub, Valuation.map_neg, map_mul, hn, one_mul] at hc
  exact lt_irrefl _ hc

end M4bInt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cdebdd26d95642174e08610b9b7d795b55c9074d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H3.lean
-- Credit: Frobenius equation adapted from @drdedge, #355704 (Apache-2.0), section ProofOuterH3.
-- 有限体上の楕円曲線のFrobenius方程式(上流の`TraceEq`節を名前だけ変えて取り込んだ)
section M4bTrace
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Polynomial
open scoped Classical nonZeroDivisors
section
variable {K : Type} [Field K] (W : Affine K)

open Ideal
lemma m4b_te.pairMul {R : Type} [CommRing R] (a b y r : R)
    (hc : IsCoprime a r) (h : r*y ∈ Ideal.span {a,y} * Ideal.span {b,y}) :
    Ideal.span {a,y} * Ideal.span {b,y} = Ideal.span {a*b,y} := by
  have ay : a*y ∈ Ideal.span {a,y} * Ideal.span {b,y} :=
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  obtain ⟨s,t,st⟩ := hc
  have hy : y ∈ Ideal.span {a,y} * Ideal.span {b,y} := by
    have e : y = s*(a*y)+t*(r*y) := by rw [← mul_assoc,← mul_assoc,← add_mul,st,one_mul]
    have m := Ideal.add_mem _ (Ideal.mul_mem_left _ s ay) (Ideal.mul_mem_left _ t h)
    rwa [← e] at m
  refine le_antisymm ?_ ?_
  · rw [span_pair_mul_span_pair]
    have hy' : y ∈ Ideal.span {a*b,y} := Ideal.subset_span (by simp)
    rw [span_le]
    rintro x (rfl|rfl|rfl|h)
    · exact subset_span (by simp)
    · exact Ideal.mul_mem_left _ _ hy'
    · exact Ideal.mul_mem_right _ _ hy'
    · have : x = y*y := h
      rw [this]; exact Ideal.mul_mem_left _ _ hy'
  · rw [span_insert, sup_le_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem]
    exact ⟨Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)),hy⟩

def m4b_te.ev : K[X] →+* W.CoordinateRing := (CoordinateRing.mk W).comp Polynomial.C

def m4b_te.sectionIdeal (f p : K[X]) := Ideal.span {ev W p, YClass W f}

lemma m4b_te.eqJoint (f : K[X]) (a : K) :
    XYIdeal W a (C (f.eval a)) = sectionIdeal W f (X-C a) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := a)
  have e : YClass W (C (f.eval a)) = YClass W f + ev W (X-C a) * ev W q := by
    rw [← map_mul,← hq]
    simp only [YClass,ev,RingHom.comp_apply,map_sub]
    ring
  rw [XYIdeal,e]
  exact Ideal.span_pair_add_left_mul _ _ _

def m4b_te.inter (f : K[X]) := f^2 + (C W.a₁ * X+C W.a₃)*f -
  (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆)

def m4b_te.tangent (f : K[X]) := 2*f+(C W.a₁ * X+C W.a₃)

lemma m4b_te.curveEq (f : K[X]) :
    ev W (inter W f) = -(YClass W f + ev W (tangent W f))*YClass W f := by
  have e : CoordinateRing.mk W W.polynomial = 0 := AdjoinRoot.mk_self
  simp only [Affine.polynomial,ev,inter,YClass,tangent,RingHom.comp_apply,map_sub,map_add,map_mul,map_pow,map_ofNat] at *
  linear_combination e

lemma m4b_te.copEv (p : K[X]) (a : K) (ha : p.eval a ≠ 0) :
    IsCoprime (ev W (X-C a)) (ev W p) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  apply IsCoprime.map _ (ev W)
  refine ⟨-q*C (p.eval a)⁻¹,C (p.eval a)⁻¹,?_⟩
  calc
    _ = C (p.eval a)⁻¹ * (p-(X-C a)*q) := by ring
    _ = 1 := by rw [← hq,sub_sub_cancel,← map_mul,inv_mul_cancel₀ ha,map_one]

lemma m4b_te.prodJoint (f p : K[X]) (a : K)
    (dv : (X-C a)*p ∣ inter W f)
    (n : p.eval a ≠ 0 ∨ (tangent W f).eval a ≠ 0) :
    sectionIdeal W f (X-C a) * sectionIdeal W f p = sectionIdeal W f ((X-C a)*p) := by
  unfold sectionIdeal
  rw [map_mul]
  rcases n with n|n
  · apply pairMul _ _ _ _ (copEv W p a n)
    rw [mul_comm]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  apply pairMul _ _ _ _ (copEv W _ _ n)
  obtain ⟨c,hc⟩ := dv
  have e := curveEq W f
  rw [hc,map_mul,map_mul] at e
  rw [show ev W (tangent W f) * YClass W f =
      -((ev W (X-C a)*ev W p)*ev W c) - YClass W f*YClass W f by linear_combination e]
  exact Ideal.sub_mem _ (neg_mem (Ideal.mul_mem_right _ _
    (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))))
    (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))

lemma m4b_te.principal (f p : K[X]) (c : K) (hc : c ≠ 0) (h : inter W f = C c * p) :
    sectionIdeal W f p = YIdeal W f := by
  have e := curveEq W f
  rw [h,map_mul] at e
  have u : IsUnit (ev W (C c)) := (isUnit_iff_ne_zero.mpr hc).map ((ev W).comp C)
  have d : YClass W f ∣ ev W (C c) * ev W p := ⟨_, e.trans (mul_comm ..)⟩
  rw [u.dvd_mul_left] at d
  rw [sectionIdeal,YIdeal,span_insert,sup_eq_right,span_singleton_le_iff_mem,Ideal.mem_span_singleton]
  exact d

variable {ι : Type} [Fintype ι]
def m4b_te.fac (x : ι → K) (s : Finset ι) := ∏ i ∈ s, (X - C (x i))

lemma m4b_te.facDvd (x : ι → K) (hx : Function.Injective x) (p : K[X]) (h : ∀ i, p.eval (x i) = 0) :
    fac x Finset.univ ∣ p := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hx.ne hij)))
  · intro i _
    exact dvd_iff_isRoot.mpr (h i)

lemma m4b_te.facEq (x : ι → K) (hx : Function.Injective x) (p : K[X])
    (h : ∀ i, p.eval (x i) = 0) (d : p.natDegree = Fintype.card ι) (hp : p ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ p = C c * fac x Finset.univ := by
  obtain ⟨r,e⟩ := facDvd x hx p h
  have a := (mul_ne_zero_iff.mp (e ▸ hp : fac x Finset.univ*r ≠ 0))
  rw [e,natDegree_mul a.1 a.2] at d
  have df : (fac x Finset.univ).natDegree = Fintype.card ι := by
    unfold fac
    rw [natDegree_prod _ _ (by intros; exact X_sub_C_ne_zero _)]
    simp
  have dr := eq_C_of_natDegree_eq_zero (p := r) (by omega)
  refine ⟨r.coeff 0,fun h => a.2 (by rw [dr,h,map_zero]),?_⟩
  rw [← dr,mul_comm,e]

lemma m4b_te.jointAll (x : ι → K) (hx : Function.Injective x) (f : K[X]) (a : K)
    (ha : (tangent W f).eval a ≠ 0)
    (dvd : fac x Finset.univ * (X-C a)^2 ∣ inter W f)
    (s : Finset ι) :
    (∏ i ∈ s, XYIdeal W (x i) (C (f.eval (x i)))) * (XYIdeal W a (C (f.eval a)))^2 =
      sectionIdeal W f (fac x s * (X-C a)^2) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,fac,one_mul,eqJoint,pow_two]
    apply prodJoint W f (X-C a) a _ (Or.inr ha)
    rw [← pow_two]
    exact dvd_trans (dvd_mul_left _ _) dvd
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_assoc,ih,eqJoint,show fac x (insert i s) =
      (X-C (x i))*fac x s by simp [fac,hi],mul_assoc]
    apply prodJoint
    · rw [← mul_assoc]
      have dh : fac x (insert i s) ∣ fac x Finset.univ := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
      rw [show fac x (insert i s) = (X-C (x i))*fac x s by simp [fac,hi]] at dh
      exact dvd_trans (mul_dvd_mul dh (dvd_refl _)) dvd
    by_cases e : x i = a
    · right; rwa [e]
    left
    rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    apply mul_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr e))
    rw [fac,eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => by
      rw [eval_sub,eval_X,eval_C]; exact sub_ne_zero.mpr (hx.ne (by rintro rfl; contradiction)))

open FractionalIdeal
lemma m4b_te.idealSum (P : ι → W.Point) (A : W.Point)
    (I : ι → Ideal W.CoordinateRing) (J : Ideal W.CoordinateRing)
    (U : ι → (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ)
    (V : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ)
    (u : ∀ i, (U i).val = I i) (v : V.val = J)
    (p : ∀ i, (Point.toClass (P i)).toMul = ClassGroup.mk W.FunctionField (U i))
    (a : (Point.toClass A).toMul = ClassGroup.mk W.FunctionField V)
    (y : W.CoordinateRing) (hy : y ≠ 0) (e : (∏ i, I i) * J^2 = Ideal.span {y}) :
    (∑ i, P i) + (A+A) = 0 := by
  have coe : ((∏ i, U i)*V^2).val = ((∏ i, I i)*J^2 : Ideal W.CoordinateRing) := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,v,coeIdeal_mul,← coeIdeal_pow]
    congr 1
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,Units.val_mul,ih,u,coeIdeal_mul]
  apply (Point.toClass_eq_zero _).mp
  rw [map_add,map_add,map_sum]
  apply Additive.toMul.injective
  rw [toMul_add,toMul_add,toMul_sum,toMul_zero]
  simp only [p,a,← map_prod,← map_pow,← map_mul,← pow_two]
  exact (ClassGroup.mk_eq_one_of_coe_ideal coe).mpr ⟨y,hy,e⟩

lemma m4b_te.abel (P : ι → W.Point) (A : W.Point)
    (f : K[X]) (a : K) (x : ι → K) (hx : Function.Injective x)
    (ha : (tangent W f).eval a ≠ 0)
    (aP : ∃ h, A = .some a (f.eval a) h)
    (pt : ∀ i, ∃ h, P i = .some (x i) (f.eval (x i)) h)
    (c : K) (hc : c ≠ 0) (e : inter W f = C c * (fac x Finset.univ * (X-C a)^2)) :
    (∑ i, P i) + (A+A) = 0 := by
  obtain ⟨g,rfl⟩ := aP
  choose h ph using pt
  have dv : fac x Finset.univ * (X-C a)^2 ∣ inter W f := by rw [e]; exact dvd_mul_left _ _
  refine idealSum W P _ _ _ (fun i => XYIdeal' (W := W) (h i)) (XYIdeal' (W := W) g)
    (fun i => XYIdeal'_eq (h i)) (XYIdeal'_eq g) ?_ rfl _ (YClass_ne_zero (W' := W) f) ?_
  · intro i
    rw [ph i]
    rfl
  · exact (jointAll W x hx f a ha dv Finset.univ).trans (principal W f _ c hc e)
end
section
variable {K : Type} [Field K] (W : Affine K)

def m4b_te.c (a b : K) := b - W.negY a b
def m4b_te.L (a b : K) := 3*a^2 + 2*W.a₂*a + W.a₄ - W.a₁*b
def m4b_te.M (a b : K) (q : ℕ) : K[X] :=
  C (c W a b)⁻¹ * (C (L W a b) - (X^q - C a)*(X-C a))
def m4b_te.Fline (a b : K) (q : ℕ) := C b + (X-C a)*M W a b q
def m4b_te.fiber (a b : K) (q : ℕ) := M W a b q ^ 2 + C W.a₁ * M W a b q -
  C W.a₂ - X - C a - X^q

lemma m4b_te.fiberDegree (a b : K) (hc : c W a b ≠ 0) (q : ℕ) (hq : 1 < q) :
    (fiber W a b q).natDegree = 2*q+2 := by
  have dm : (M W a b q).natDegree = q+1 := by
    rw [M,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)),
      ← natDegree_neg,neg_sub]
    have nx : (X^q - C a) ≠ 0 := by
      intro e
      have v := natDegree_X_pow_sub_C (n := q) (r := a)
      rw [e,natDegree_zero] at v
      omega
    have deg := natDegree_mul nx (X_sub_C_ne_zero a)
    rw [natDegree_X_pow_sub_C,natDegree_X_sub_C] at deg
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [deg,natDegree_C]; omega),deg]
  have d₁ := natDegree_C_mul_le W.a₁ (M W a b q)
  have d₂ := natDegree_pow (M W a b q) 2
  have d₃ := natDegree_add_eq_left_of_natDegree_lt (show
    (C W.a₁*M W a b q).natDegree < (M W a b q^2).natDegree by omega)
  rw [fiber,natDegree_sub_eq_left_of_natDegree_lt,natDegree_sub_eq_left_of_natDegree_lt,
    natDegree_sub_eq_left_of_natDegree_lt,natDegree_sub_eq_left_of_natDegree_lt,d₃,d₂,dm]
  all_goals repeat' rw [natDegree_sub_eq_left_of_natDegree_lt]
  all_goals first | omega | simp only [natDegree_X_pow,natDegree_X,natDegree_C,d₃,d₂,dm]; omega

lemma m4b_te.fiberInter (a b : K) (hab : W.Equation a b) (hc : c W a b ≠ 0) (q : ℕ) :
    inter W (Fline W a b q) = fiber W a b q * (X-C a)^2 := by
  have cm : C (c W a b) * M W a b q = C (L W a b) - (X^q-C a)*(X-C a) := by
    rw [M,← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have eb := congrArg C ((equation_iff ..).mp hab)
  simp only [c,L,negY,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at cm eb
  rw [inter,Fline,fiber]
  linear_combination eb + (X-C a)*cm

lemma m4b_te.lineSlope {a b x y : K} (hab : W.Equation a b) (hc : c W a b ≠ 0)
    (hxy : W.Equation x y) (ne : ¬ (x=a ∧ y = W.negY a b)) (q : ℕ)
    (e : W.addX x a (W.slope x a y b) = x^q) :
    (M W a b q).eval x = W.slope x a y b ∧ (Fline W a b q).eval x = y ∧
      (fiber W a b q).eval x = 0 := by
  have es : y = b+(x-a)*W.slope x a y b := by
    by_cases h : x = a
    · simpa [h] using Y_eq_of_Y_ne hxy hab h (fun g => ne ⟨h,g⟩)
    · rw [slope_of_X_ne h,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]; ring
  have em : (M W a b q).eval x = W.slope x a y b := by
    simp only [M,eval_mul,eval_sub,eval_pow,eval_X,eval_C]
    by_cases h : x = a
    · have t := Y_eq_of_Y_ne hxy hab h (fun g => ne ⟨h,g⟩)
      subst x y
      rw [slope_of_Y_ne rfl (fun g => ne ⟨rfl,g⟩),sub_self,mul_zero,sub_zero]
      exact (div_eq_inv_mul ..).symm
    apply (inv_mul_eq_iff_eq_mul₀ hc).mpr
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    rw [equation_iff] at hab hxy
    rw [es] at hxy
    rw [addX] at e
    unfold c negY L
    linear_combination hab - hxy + (x-a)^2*e
  refine ⟨em,?_,?_⟩
  · simpa only [Fline,eval_add,eval_mul,eval_sub,eval_C,eval_X,em] using es.symm
  · simp only [fiber,eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_pow,em]
    exact sub_eq_zero.mpr e
end
section
variable {K : Type} [Field K] (W : Affine K)

variable {W} {q : ℕ} {F : W.Point →+ W.Point}

def m4b_te.PowX (W : Affine K) (q : ℕ) (F : W.Point →+ W.Point) :=
  ∀ x y (h : W.Nonsingular x y), ∃ y' h', F (.some x y h) = .some (x^q) y' h'

lemma m4b_te.onFiber (powX : PowX W q F) {a b : K} (g : W.Nonsingular a b)
    (hc : c W a b ≠ 0) (P : W.Point)
    (hp : P + .some a b g = F P ∨ P + .some a b g = -F P) :
    ∃ x, (fiber W a b q).eval x = 0 ∧ ∃ h, P = .some x ((Fline W a b q).eval x) h := by
  cases P with
  | zero =>
    change (0:W.Point) + _ = F 0 ∨ (0:W.Point) + _ = -F 0 at hp
    simp [Point.some_ne_zero] at hp
  | some x y h =>
    obtain ⟨z,hz,ez⟩ := powX x y h
    rw [ez,Point.neg_some] at hp
    have ne : ¬(x=a ∧ y=W.negY a b) := by
      rintro ⟨e,t⟩
      rw [Point.add_of_Y_eq e t] at hp
      rcases hp with k|k <;> cases k
    rw [Point.add_some ne] at hp
    have e : W.addX x a (W.slope x a y b) = x^q := by
      rcases hp with k|k <;> exact (Point.some.inj k).1
    obtain ⟨_,ey,hf⟩ := lineSlope W g.1 hc h.1 ne q e
    refine ⟨x,hf,?_⟩
    rw [ey]
    exact ⟨h,rfl⟩

lemma m4b_te.intersection {ι : Type} [Fintype ι] (powX : PowX W q F)
    (hq : 1 < q) (P : ι → W.Point) (inj : Function.Injective P) (A : W.Point)
    (na : A ≠ -A) (count : Fintype.card ι = 2*q+2)
    (hp : ∀ i, P i + A = F (P i) ∨ P i + A = -F (P i)) :
    (∑ i, P i) + (A+A) = 0 := by
  cases A with
  | zero => exact (na (neg_zero.symm)).elim
  | some a b g =>
    have hc : c W a b ≠ 0 := by
      intro h
      have ne := sub_eq_zero.mp h
      apply na
      rw [Point.neg_some]
      congr 1
    choose x hx pt using fun i => onFiber powX g hc (P i) (hp i)
    have ix : Function.Injective x := by
      intro i j e
      apply inj
      obtain ⟨hi,pi⟩ := pt i
      obtain ⟨hj,pj⟩ := pt j
      rw [pi,pj]
      congr 1
      · rw [e]
    have deg := fiberDegree W a b hc q hq
    have hn : fiber W a b q ≠ 0 := by
      intro he
      rw [he,natDegree_zero] at deg
      omega
    obtain ⟨u,hu,he⟩ := facEq x ix _ hx (deg.trans count.symm) hn
    have ea : (Fline W a b q).eval a = b := by simp [Fline]
    refine abel W P _ (Fline W a b q) a x ix ?_ ?_ pt u hu ?_
    · rw [tangent,eval_add,eval_mul,eval_ofNat,ea,eval_add,eval_mul,eval_C,eval_X,eval_C]
      convert hc using 1
      unfold c negY
      ring
    · rw [ea]
      exact ⟨g,rfl⟩
    · rw [fiberInter W a b g.1 hc,he,mul_assoc]
end
section
variable {K : Type} [Field K] (W : Affine K)

variable [W.IsElliptic] [IsAlgClosed K]

lemma m4b_te.existsOrdinate (x : K) : ∃ y, W.Nonsingular x y := by
  let p : K[X] := X^2+C (W.a₁*x+W.a₃)*X-C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
  have dp : p.degree = 2 := by unfold p; compute_degree!
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p (by rw [dp]; norm_num)
  refine ⟨y,(equation_iff_nonsingular ..).mp ?_⟩
  simp [p,IsRoot.def] at hy
  rw [equation_iff']
  linear_combination hy

omit [IsAlgClosed K] [W.IsElliptic] in
lemma m4b_te.doubleEq {x y : K} (h : W.Equation x y) (a : K) :
    (L W x y)^2 + W.a₁*(L W x y)*c W x y - (W.a₂+2*x+a)*(c W x y)^2 =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ - a*(4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆) := by
  rw [equation_iff] at h
  simp only [L,c,negY,b₂,b₄,b₆,b₈]
  linear_combination -(W.a₁^2+4*W.a₂+8*x+4*a)*h

lemma m4b_te.doublePreimage (P : W.Point) : ∃ Q, Q+Q = P := by
  cases P with
  | zero => exact ⟨0,zero_add _⟩
  | some a b g =>
    let p : K[X] := X^4-C W.b₄*X^2-2*C W.b₆*X-C W.b₈-
      C a*(4*X^3+C W.b₂*X^2+2*C W.b₄*X+C W.b₆)
    have dp : p.degree = 4 := by unfold p; compute_degree!
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (by rw [dp]; norm_num)
    obtain ⟨y,h⟩ := existsOrdinate W x
    have e := doubleEq W h.1 a
    simp only [p,IsRoot.def,eval_sub,eval_mul,eval_X,eval_C,eval_pow,eval_add,eval_ofNat] at hx
    rw [hx] at e
    have hn : c W x y ≠ 0 := by
      intro he
      rw [he] at e
      have nz : L W x y = 0 := by simpa using e
      rcases ((nonsingular_iff ..).mp h).2 with bad|bad
      · apply bad
        unfold L at nz
        linear_combination -nz
      · exact bad (sub_eq_zero.mp he)
    have ne : y ≠ W.negY x y := sub_ne_zero.mp hn
    have ex : W.addX x x (W.slope x x y y) = a := by
      rw [slope_of_Y_ne rfl ne,addX]
      change (L W x y/c W x y)^2 + W.a₁*(L W x y/c W x y)-W.a₂-x-x = a
      field_simp
      linear_combination e
    let Q : W.Point := .some x y h
    have ht : Q+Q = .some a b g ∨ Q+Q = -(.some a b g : W.Point) := by
      unfold Q
      rw [Point.add_some (fun t => ne t.2)]
      exact Point.X_eq_iff.mp ex
    rcases ht with t|t
    · exact ⟨Q,t⟩
    · exact ⟨-Q,by rw [← neg_add,t,neg_neg]⟩

lemma m4b_te.nonPeriodic {q : ℕ} {F : W.Point →+ W.Point} (powX : PowX W q F) (hq : 1 < q) :
    ∃ P, F (F P) ≠ P := by
  have nq : 1 < q*q := by nlinarith
  have inf : Infinite K := inferInstance
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset
    (X^(q*q)-X : K[X]).roots.toFinset
  obtain ⟨y,h⟩ := existsOrdinate W x
  refine ⟨.some x y h,?_⟩
  obtain ⟨z,g,e⟩ := powX x y h
  obtain ⟨w,t,d⟩ := powX _ _ g
  rw [e,d]
  intro he
  apply hx
  rw [Multiset.mem_toFinset,mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K nq)]
  simp only [IsRoot.def,eval_sub,eval_X,eval_pow,sub_eq_zero,pow_mul]
  exact (Point.some.inj he).1
end
section
variable {K : Type} [Field K] (W : Affine K)

section Groups
variable {G : Type} [AddCommGroup G]

lemma m4b_te.extend (A E : G →+ G) (half : ∀ x : G, ∃ y, y+y=x) (hn : ∃ x, A x ≠ 0)
    (B : G) (h : ∀ x, A x ≠ -A x → B + (E x+E x) = 0) : ∀ x, E x = 0 := by
  let D := A+A
  have test (x) (hx : D x ≠ 0) : B + (E x + E x) = 0 := by
    apply h
    intro eq
    apply hx
    change A x + A x = 0
    exact eq_neg_iff_add_eq_zero.mp eq
  have find (x) : ∃ t, D t ≠ 0 ∧ D (t+x) ≠ 0 := by
    by_cases hx : D x = 0
    · obtain ⟨z,hz⟩ := hn
      obtain ⟨u,rfl⟩ := half z
      rw [map_add] at hz
      refine ⟨u,hz,?_⟩
      rw [map_add,hx,add_zero]
      exact hz
    by_cases hh : D (x+x) = 0
    · obtain ⟨u,hu⟩ := half x
      refine ⟨u,?_,?_⟩
      · intro e
        exact hx (by rw [← hu,map_add,e,zero_add])
      · intro e
        have h' : D ((u+x)+(u+x)) = 0 := by rw [map_add,e,zero_add]
        rw [show (u+x)+(u+x) = (u+u)+(x+x) by abel,hu,map_add,hh,add_zero] at h'
        exact hx h'
    exact ⟨x,hx,hh⟩
  intro x
  obtain ⟨u,rfl⟩ := half x
  obtain ⟨t,ht,htu⟩ := find u
  have e := add_left_cancel ((test _ htu).trans (test _ ht).symm)
  rw [map_add,add_add_add_comm] at e
  rw [map_add]
  exact add_left_cancel (e.trans (add_zero _).symm)

abbrev m4b_te.Plus (F : G →+ G) := {P // F P = P}
abbrev m4b_te.Minus (F : G →+ G) := {P // F P = -P}

def m4b_te.shifted (F : G →+ G) (P : G) : Plus F ⊕ Minus F → G
  | .inl x => x.val + (F P + P)
  | .inr x => x.val + (P - F P)

lemma m4b_te.leftShift (F : G →+ G) (P : G) (x : Plus F) :
    shifted F P (.inl x) + (F (F P) - P) = F (shifted F P (.inl x)) := by
  simp only [shifted,map_add,x.property]
  abel

lemma m4b_te.rightShift (F : G →+ G) (P : G) (x : Minus F) :
    shifted F P (.inr x) + (F (F P) - P) = -F (shifted F P (.inr x)) := by
  simp only [shifted,map_add,map_sub,x.property]
  abel

lemma m4b_te.injShift (F : G →+ G) (inj : Function.Injective F) (P : G)
    (h : F (F P)-P ≠ -(F (F P)-P)) : Function.Injective (shifted F P) := by
  have cross (x : Plus F) (y : Minus F) : shifted F P (.inl x) ≠ shifted F P (.inr y) := by
    intro e
    have a := leftShift F P x
    rw [e] at a
    have b := a.symm.trans (rightShift F P y)
    have d := inj (b.trans (map_neg F _).symm)
    apply h
    apply add_left_cancel (a := shifted F P (.inr y))
    nth_rw 2 [d]
    rw [← neg_add,a,b.symm]
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (Subtype.ext (add_right_cancel e))
  · exact (cross _ _ e).elim
  · exact (cross _ _ e.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (add_right_cancel e))

lemma m4b_te.traceCalc (x y z B : G) (q n m : ℕ) (ct : n+m = 2*q+2)
    (h : B + (n • (y+x) + m • (x-y)) + ((z-x)+(z-x)) = 0) :
    B + ((z+(q:ℤ) • x - ((q:ℤ)+1-n) • y) + (z+(q:ℤ) • x - ((q:ℤ)+1-n) • y)) = 0 := by
  have em : (m:ℤ) = 2*(q:ℤ)+2-n := by omega
  rw [← Nat.cast_smul_eq_nsmul ℤ,← Nat.cast_smul_eq_nsmul ℤ m,em] at h
  rw [← h]
  simp only [add_smul,sub_smul,mul_smul,one_smul,two_smul,smul_add,smul_sub]
  abel

end Groups

lemma m4b_te.relation [W.IsElliptic] [IsAlgClosed K] (F : W.Point →+ W.Point) (q : ℕ)
    (hq : 1 < q) (powX : PowX W q F) (inj : Function.Injective F)
    [Fintype (Plus F)] [Fintype (Minus F)]
    (ct : Fintype.card (Plus F)+Fintype.card (Minus F) = 2*q+2) (P : W.Point) :
    F (F P) + (q:ℤ) • P = ((q:ℤ)+1-Fintype.card (Plus F)) • F P := by
  let A := F.comp F - AddMonoidHom.id _
  let E := F.comp F + (q:ℤ) • AddMonoidHom.id _ - ((q:ℤ)+1-Fintype.card (Plus F)) • F
  let B := (∑ i : Plus F, i.val) + ∑ i : Minus F, i.val
  have hn : ∃ x, A x ≠ 0 := by
    obtain ⟨x,hx⟩ := nonPeriodic W powX hq
    exact ⟨x,sub_ne_zero.mpr hx⟩
  apply sub_eq_zero.mp
  refine extend A E (doublePreimage W) hn B ?_ P
  intro x hx
  have t := intersection powX hq (shifted F x) (injShift F inj x hx)
    (F (F x)-x) hx (by rwa [Fintype.card_sum])
    (by rintro (i|i); exact Or.inl (leftShift _ _ _); exact Or.inr (rightShift _ _ _))
  rw [Fintype.sum_sum_type] at t
  simp only [shifted] at t
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Finset.card_univ] at t
  conv at t => lhs; lhs; rw [add_add_add_comm]
  exact traceCalc x (F x) (F (F x)) B _ _ _ ct t
end
section
variable {K : Type} [Field K] (W : Affine K)

section Counts
variable {G β : Type} [AddCommGroup G] (F : G →+ G)

def m4b_te.unpack : Plus F ⊕ Minus F → G
  | .inl p => p.val
  | .inr p => p.val

lemma m4b_te.countTwo (π : Plus F ⊕ Minus F → β) (b : β) (P : G)
    (hp : F P = P ∨ F P = -P)
    (hπ : ∀ i, π i = b ↔ unpack F i = P ∨ unpack F i = -P) :
    Nat.card {i // π i = b} = 2 := by
  have pair (x y : Plus F ⊕ Minus F) (ne : x ≠ y) (hx : unpack F x = P)
      (hy : unpack F y = -P)
      (cover : ∀ i, π i = b → i = x ∨ i = y) : Nat.card {i // π i = b} = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨⟨x,(hπ x).mpr (Or.inl hx)⟩,⟨y,(hπ y).mpr (Or.inr hy)⟩,
      fun e => ne (congrArg Subtype.val e),?_⟩
    ext i
    simpa [Subtype.ext_iff] using cover i.val i.property
  by_cases t : P = -P
  · have a : F P = P := hp.elim id (fun e => e.trans t.symm)
    apply pair (.inl ⟨P,a⟩) (.inr ⟨P,a.trans t⟩) (by simp) rfl t
    intro i h
    have e := ((hπ i).mp h).elim id (fun u => u.trans t.symm)
    cases i with
    | inl j => exact Or.inl (congrArg Sum.inl (Subtype.ext e))
    | inr j => exact Or.inr (congrArg Sum.inr (Subtype.ext e))
  rcases hp with a|a
  · apply pair (.inl ⟨P,a⟩) (.inl ⟨-P,by rw [map_neg,a]⟩)
      (fun e => t (congrArg Subtype.val (Sum.inl.inj e))) rfl rfl
    intro i h
    have e := (hπ i).mp h
    cases i with
    | inl j => exact e.imp (fun w => congrArg Sum.inl (Subtype.ext w)) (fun w => congrArg Sum.inl (Subtype.ext w))
    | inr j =>
      have d := j.property
      change j.val = P ∨ j.val = -P at e
      rcases e with u|u
      · rw [u,a] at d; contradiction
      · rw [u,map_neg,a,neg_neg] at d; exact (t d.symm).elim
  · apply pair (.inr ⟨P,a⟩) (.inr ⟨-P,by rw [map_neg,a]⟩)
      (fun e => t (congrArg Subtype.val (Sum.inr.inj e))) rfl rfl
    intro i h
    have e := (hπ i).mp h
    cases i with
    | inr j => exact e.imp (fun w => congrArg Sum.inr (Subtype.ext w)) (fun w => congrArg Sum.inr (Subtype.ext w))
    | inl j =>
      have d := j.property
      change j.val = P ∨ j.val = -P at e
      rcases e with u|u
      · rw [u,a] at d; exact (t d.symm).elim
      · rw [u,map_neg,a,neg_neg] at d; contradiction

lemma m4b_te.countAll [Fintype β] (π : Plus F ⊕ Minus F → β)
    (h : ∀ b, Nat.card {i // π i = b} = 2) :
    Nat.card (Plus F ⊕ Minus F) = 2*Fintype.card β := by
  have fin (b : β) : Finite {i // π i = b} := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π),Nat.card_sigma]
  simp [h,mul_comm]

end Counts

variable {W}
def m4b_te.abscissa : W.Point → Option K
  | .zero => none
  | .some x _ _ => some x

lemma m4b_te.projEq (P Q : W.Point) : abscissa P = abscissa Q ↔ P = Q ∨ P = -Q := by
  cases P <;> cases Q
  · simp [abscissa]
  · simp [abscissa,Point.neg_some]
  · change _ ↔ _ = (0:W.Point) ∨ _ = -(0:W.Point)
    simp [abscissa,Point.some_ne_zero]
  · exact Option.some.injEq .. |>.to_iff.trans Point.X_eq_iff

variable {k : Type} [Field k] [Fintype k] [Algebra k K]

lemma m4b_te.ratPow (x : K) (h : x^Fintype.card k = x) : ∃ z : k, algebraMap k K z = x := by
  let p : k[X] := X ^ Fintype.card k - X
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have sp : p.Splits := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k hq,← Finset.card_def,Finset.card_univ]
  have mem : x ∈ (p.map (algebraMap k K)).roots := by
    rw [show p.map (algebraMap k K) = X^Fintype.card k-X by simp [p],
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K hq)]
    simp [IsRoot.def,h]
  rw [sp.roots_map,Multiset.mem_map] at mem
  obtain ⟨z,_,e⟩ := mem
  exact ⟨z,e⟩
end
variable {K : Type} [Field K] (W : Affine K)

variable {k : Type} [Field k] [Fintype k] [Algebra k K]
variable {W}

lemma m4b_te.signedCount [W.IsElliptic] [IsAlgClosed K] (F : W.Point →+ W.Point)
    (h : PowX W (Fintype.card k) F) :
    Nat.card (Plus F ⊕ Minus F) = 2 * (Fintype.card k+1) := by
  let i := algebraMap k K
  have hi : Function.Injective (Option.map i) := by
    rintro (_|x) (_|y) e <;> simp [i] at *
    exact e
  have aux (j : Plus F ⊕ Minus F) :
      ∃ z : Option k, Option.map i z = abscissa (unpack F j) := by
    have hj : F (unpack F j) = unpack F j ∨ F (unpack F j) = -unpack F j := by
      cases j with
      | inl p => exact Or.inl p.property
      | inr p => exact Or.inr p.property
    generalize unpack F j = p at *
    cases p with
    | zero => exact ⟨none,rfl⟩
    | some x y g =>
      obtain ⟨b,g',e⟩ := h x y g
      rw [e,Point.neg_some] at hj
      have t : x^Fintype.card k = x := by rcases hj with u|u <;> exact (Point.some.inj u).1
      obtain ⟨z,hz⟩ := ratPow x t
      exact ⟨some z,congrArg some hz⟩
  choose π hp using aux
  rw [← Fintype.card_option]
  apply countAll F π
  intro z
  have mk : ∃ P : W.Point, abscissa P = Option.map i z ∧ abscissa (F P) = abscissa P := by
    cases z with
    | none => exact ⟨0,rfl,by rw [map_zero]⟩
    | some a =>
      obtain ⟨b,g⟩ := existsOrdinate W (i a)
      obtain ⟨b',g',e⟩ := h (i a) b g
      refine ⟨.some (i a) b g,rfl,?_⟩
      rw [e]
      exact congrArg some (by rw [← map_pow,FiniteField.pow_card])
  obtain ⟨P,hP,e⟩ := mk
  apply countTwo F π z P ((projEq ..).mp e)
  intro j
  rw [← projEq,hP,← hp,hi.eq_iff]

def m4b_te.inc (D : Affine k) : D.Point → (D.baseChange K).Point
  | .zero => .zero
  | .some x y g => .some _ _ ((D.map_nonsingular (algebraMap k K).injective x y).mpr g)

lemma m4b_te.fixedCard (D : Affine k) :
    let F := Point.map (W' := D) (FiniteField.frobeniusAlgHom k K)
    Nat.card (Plus F) = Nat.card D.Point := by
  intro F
  have hf (P : D.Point) : F (inc (K := K) D P) = inc D P := by
    cases P with
    | zero => rfl
    | some x y g =>
      erw [inc,Point.map_some]
      congr 1 <;> exact AlgHom.commutes _ _
  let j : D.Point → Plus F := fun P => ⟨_,hf P⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective j ?_)
  constructor
  · intro P Q h
    have e : inc (K := K) D P = inc D Q := congrArg Subtype.val h
    cases P <;> cases Q <;> simp [inc] at e ⊢
    simpa using Point.some.inj e
  · rintro ⟨P,h⟩
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y g =>
      have e := Point.some.inj (show Point.some _ _ _ = Point.some x y g from h)
      obtain ⟨a,rfl⟩ := ratPow (k := k) x e.1
      obtain ⟨b,rfl⟩ := ratPow (k := k) y e.2
      exact ⟨.some a b ((D.map_nonsingular (algebraMap k K).injective a b).mp g),rfl⟩


/-- 有限体上のFrobenius方程式 -/
theorem m4b_te.frob (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k) [D.IsElliptic] :
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
    ∀ P, F (F P) + (Nat.card k : ℤ) • P =
      ((Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point) • F P := by
  intro F P
  let K := AlgebraicClosure k
  let W := D.toAffine.baseChange K
  have hW : W.IsElliptic := by
    change (D.map (algebraMap k K)).IsElliptic
    infer_instance
  have hx : PowX W (Fintype.card k) F := fun _ _ _ => ⟨_,_,rfl⟩
  have ct := signedCount (k := k) F hx
  have hs : Finite (Plus (G := W.Point) F ⊕ Minus (G := W.Point) F) :=
    Nat.finite_of_card_ne_zero (by rw [ct]; omega)
  have fp : Finite (Plus (G := W.Point) F) := Finite.of_injective
    (Sum.inl : Plus (G := W.Point) F → _ ⊕ Minus (G := W.Point) F) Sum.inl_injective
  have fm : Finite (Minus (G := W.Point) F) := Finite.of_injective
    (Sum.inr : Minus (G := W.Point) F → Plus (G := W.Point) F ⊕ _) Sum.inr_injective
  let plusType : Fintype (Plus (G := W.Point) F) := Fintype.ofFinite _
  let minusType : Fintype (Minus (G := W.Point) F) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sum] at ct
  have hp : Fintype.card (Plus (G := W.Point) F) = Nat.card D.toAffine.Point := by
    rw [← Nat.card_eq_fintype_card]
    exact fixedCard (K := K) D.toAffine
  rw [Nat.card_eq_fintype_card,← hp]
  exact relation W F _ Fintype.one_lt_card hx (Affine.Point.map_injective _) (by omega) P
end M4bTrace

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cdebdd26d95642174e08610b9b7d795b55c9074d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.lean
-- Credit: @drdedge
-- 剰余Frobeniusの持ち上げ(上流の`FrobeniusTrace`節 `5`を一般の`N`に替えた)と
-- 整な点の還元(上流の`IntegralSubgroup`節と`reduceIntegral`)
section M4bFrob
set_option maxHeartbeats 1000000 in
theorem m4b_residue_lift (A B G : Type) [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    (p : ℕ) [Fact p.Prime] (f : A →+* ZMod p) :
    ∃ (φ : B →+* AlgebraicClosure (ZMod p)) (g : G), ∀ b : B, φ (g • b) = φ b ^ p := by
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨n, map_natCast f n⟩
  let P : Ideal A := RingHom.ker f
  have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective f hf
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) P
  have : Q.IsMaximal := hQ
  have : Q.LiesOver P := hQP
  let : Field (A ⧸ P) := Ideal.Quotient.field P
  let : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let e : (A ⧸ P) ≃+* ZMod p := RingHom.quotientKerEquivOfSurjective hf
  let : Fintype (A ⧸ P) := Fintype.ofEquiv (ZMod p) e.symm.toEquiv
  have hc : Fintype.card (A ⧸ P) = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  let L := AlgebraicClosure (ZMod p)
  let : Algebra (A ⧸ P) L := ((algebraMap (ZMod p) L).comp e.toRingHom).toAlgebra
  let ι : (B ⧸ Q) →ₐ[A ⧸ P] L := IsAlgClosed.lift
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (A ⧸ P) (B ⧸ Q)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q F
  refine ⟨ι.toRingHom.comp (Ideal.Quotient.mk Q), g.val, ?_⟩
  intro b
  have he := DFunLike.congr_fun hg (Ideal.Quotient.mk Q b)
  change Ideal.Quotient.mk Q (g.val • b) = (Ideal.Quotient.mk Q b) ^ Fintype.card (A ⧸ P) at he
  change ι (Ideal.Quotient.mk Q (g.val • b)) = ι (Ideal.Quotient.mk Q b) ^ p
  rw [he, hc, map_pow]

theorem m4b_canonical (F : Type) [Field F] : IsAlgClosure F (AlgebraicClosure F) :=
  inferInstance

theorem m4b_algClosure : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
  convert! m4b_canonical ℚ using 1

theorem m4b_invariants (A : Subalgebra ℤ ℚ) [IsIntegrallyClosed A] :
    Algebra.IsInvariant A (integralClosure A (AlgebraicClosure ℚ))
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := by
  have := m4b_algClosure
  refine ⟨fun b hb => ?_⟩
  have hfix (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : σ b.val = b.val :=
    congrArg Subtype.val (hb σ)
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) b.val).mpr hfix
  have hint : IsIntegral A q := by
    apply (isIntegral_algebraMap_iff (R := A) (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mp
    rw [hq]
    exact b.property
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  exact ⟨a, Subtype.ext ((congrArg (algebraMap ℚ (AlgebraicClosure ℚ)) ha).trans hq)⟩

theorem m4b_continuous_action (A : Subalgebra ℤ ℚ)
    [TopologicalSpace (integralClosure A (AlgebraicClosure ℚ))]
    [DiscreteTopology (integralClosure A (AlgebraicClosure ℚ))] :
    ContinuousSMul (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (integralClosure A (AlgebraicClosure ℚ)) := by
  have := m4b_algClosure
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro b
  have eq : (MulAction.stabilizer (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) b :
        Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) =
      (MulAction.stabilizer (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) b.val :
        Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
    ext σ
    change σ • b = b ↔ σ b.val = b.val
    exact Subtype.ext_iff
  rw [eq]
  exact stabilizer_isOpen_of_isIntegral (K := ℚ) b.val

-- 上流では`5`だったところを、`p`で割れない一般の`N`に置き換えた
theorem m4b_inv_mem (N : ℕ) (A : Subalgebra ℤ ℚ) [IsLocalization.Away (N : ℤ) A] :
    (N : AlgebraicClosure ℚ)⁻¹ ∈ integralClosure A (AlgebraicClosure ℚ) := by
  let a : A := IsLocalization.Away.invSelf (N : ℤ)
  have ha : (N : A) * a = 1 := by
    simpa only [map_natCast] using IsLocalization.Away.mul_invSelf (S := A) (N : ℤ)
  have h : (N : AlgebraicClosure ℚ) * algebraMap A (AlgebraicClosure ℚ) a = 1 := by
    simpa only [map_mul, map_one, map_natCast] using
      congrArg (algebraMap A (AlgebraicClosure ℚ)) ha
  rw [inv_eq_of_mul_eq_one_right h]
  exact (integralClosure A (AlgebraicClosure ℚ)).algebraMap_mem a

set_option maxHeartbeats 1000000 in
/-- `p`の上の剰余Frobeniusの持ち上げ `N`は逆元を持つ -/
theorem m4b_frob_lift (p : ℕ) [Fact p.Prime] (N : ℕ) (hN : ¬p ∣ N) :
    ∃ (R : Subring (AlgebraicClosure ℚ)) (φ : R →+* AlgebraicClosure (ZMod p))
      (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      (N : AlgebraicClosure ℚ)⁻¹ ∈ R ∧ (∀ x : AlgebraicClosure ℚ, IsIntegral R x → x ∈ R) ∧
      ∀ x y : R, σ x.val = y.val → φ y = φ x ^ p := by
  have := m4b_algClosure
  have hN0 : (N : ℤ) ≠ 0 := by
    rintro h
    exact hN (by rw [Int.natCast_eq_zero.mp h]; exact dvd_zero p)
  have nd := powers_le_nonZeroDivisors_of_noZeroDivisors hN0
  let A := Localization.subalgebra ℚ (Submonoid.powers (N : ℤ)) nd
  have : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_isLocalization A (Submonoid.powers (N : ℤ)) nd
  have hu : IsUnit (Int.castRingHom (ZMod p) (N : ℤ)) := by
    rw [isUnit_iff_ne_zero, map_natCast]
    exact fun h => hN ((ZMod.natCast_eq_zero_iff N p).mp h)
  let f : A →+* ZMod p := IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom (ZMod p)) hu
  let B := integralClosure A (AlgebraicClosure ℚ)
  have : FaithfulSMul A B := FaithfulSMul.tower_bot A B (AlgebraicClosure ℚ)
  have : Algebra.IsInvariant A B (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    m4b_invariants A
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) B :=
    m4b_continuous_action A
  have : SMulCommClass (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) A B :=
    ⟨fun g a b => Subtype.ext (smul_comm g a (b : AlgebraicClosure ℚ))⟩
  obtain ⟨φ, σ, hσ⟩ :=
    m4b_residue_lift A B (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) p f
  refine ⟨B.toSubring, φ, σ, m4b_inv_mem N A, ?_, ?_⟩
  · intro x hx
    exact Subring.isIntegrallyClosedIn_iff.mp
      (inferInstance : IsIntegrallyClosedIn B.toSubring (AlgebraicClosure ℚ)) hx
  · change ∀ x y : B, σ x.val = y.val → φ y = φ x ^ p
    intro x y h
    have he : σ • x = y := Subtype.ext h
    rw [← he, hσ]

end M4bFrob

section M4bRed
open Polynomial WeierstrassCurve

def m4b_is.Chord {F : Type} [CommRing F] (E : Affine F) (x z y w m : F) : Prop :=
  m * (x - z) = y - w ∧
  m * (y + w + E.a₁ * z + E.a₃) =
    x ^ 2 + x * z + z ^ 2 + E.a₂ * (x + z) + E.a₄ - E.a₁ * y

section Field
variable {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}

theorem m4b_is.chord_of_slope (a : E.Nonsingular x y) (b : E.Nonsingular z w)
    (h : ¬ (x = z ∧ y = E.negY z w)) : Chord E x z y w (E.slope x z y w) := by
  by_cases hx : x = z
  · have hy : y ≠ E.negY z w := fun e => h ⟨hx,e⟩
    have he := Affine.Y_eq_of_Y_ne a.1 b.1 hx hy
    subst z w
    rw [Affine.slope_of_Y_ne rfl hy]
    refine ⟨by ring, ?_⟩
    rw [show y + y + E.a₁ * x + E.a₃ = y - E.negY x y by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · have hm : E.slope x z y w * (x - z) = y - w := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hm, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
    have ha := (Affine.equation_iff ..).mp a.1
    have hb := (Affine.equation_iff ..).mp b.1
    linear_combination (y + w + E.a₁ * z + E.a₃) * hm + ha - hb

theorem m4b_is.slope_of_chord (a : E.Nonsingular x y) {m : F} (h : Chord E x z y w m) :
    ¬ (x = z ∧ y = E.negY z w) ∧ E.slope x z y w = m := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases hx : x = z
  · subst z
    rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at h₁
    subst w
    have hy : y ≠ E.negY x y := by
      intro e
      have hx' := ((Affine.nonsingular_iff ..).mp a).2.resolve_right (not_not.mpr e)
      apply hx'
      rw [Affine.negY] at e
      linear_combination h₂ - m * e
    refine ⟨fun k => hy k.2, ?_⟩
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy), Affine.negY]
    linear_combination -h₂
  · exact ⟨fun k => hx k.1, by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      exact h₁.symm⟩

end Field

variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {R : Subring K} {φ : R →+* L} {W : Affine R}

theorem m4b_is.chord_specialises {x z y w m : R}
    (h : Chord (W.map R.subtype) x z y w m) :
    Chord (W.map φ) (φ x) (φ z) (φ y) (φ w) (φ m) := by
  have hr : Chord W x z y w m := by
    constructor
    · apply R.subtype_injective
      simp only [map_mul, map_sub]
      exact h.1
    · apply R.subtype_injective
      simp only [map_mul, map_add, map_sub, map_pow]
      exact h.2
  constructor
  · simpa only [map_mul, map_sub] using congrArg φ hr.1
  · have hφ := congrArg φ hr.2
    simp only [map_mul, map_sub, map_add, map_pow] at hφ
    exact hφ

theorem m4b_is.slope_mem (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (x z : R) (m : K) (hs : (W.map R.subtype).addX x z m ∈ R) : m ∈ R := by
  let b : R := W.a₂ + x + z + ⟨_, hs⟩
  apply hi
  refine ⟨X ^ 2 + C W.a₁ * X - C b, by monicity!, ?_⟩
  change aeval m (X ^ 2 + C W.a₁ * X - C b) = 0
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change m ^ 2 + (W.a₁ : K) * m - ((W.a₂ : K) + x + z +
    (m ^ 2 + (W.a₁ : K) * m - (W.a₂ : K) - x - z)) = 0
  ring

def m4b_is.Red (W : Affine R) (φ : R →+* L)
    (P : (W.map R.subtype).Point) (Q : (W.map φ).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨
    ∃ (x y : R) (a : (W.map R.subtype).Nonsingular x y) (b : (W.map φ).Nonsingular (φ x) (φ y)),
      P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

theorem m4b_is.red_unique {P : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P Q') : Q = Q' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩ <;>
    rcases h' with ⟨e,rfl⟩ | ⟨x',y',a',b',e,rfl⟩
  · rfl
  · cases e
  · cases e
  · rw [Affine.Point.some.injEq] at e
    have hx : x = x' := Subtype.ext e.1
    have hy : y = y' := Subtype.ext e.2
    subst x' y'
    rfl

theorem m4b_is.red_some (hd : (W.map φ).Δ ≠ 0) (x y : R)
    (a : (W.map R.subtype).Nonsingular x y) :
    (W.map φ).Nonsingular (φ x) (φ y) := by
  have he : W.Equation x y := (W.map_equation R.subtype_injective x y).mp a.1
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (he.map φ)

theorem m4b_is.red_of_values {x y : K} {z w : L}
    {a : (W.map R.subtype).Nonsingular x y} {b : (W.map φ).Nonsingular z w}
    (r s : R) (hx : x = r) (hy : y = s) (hz : z = φ r) (hw : w = φ s) :
    Red W φ (Affine.Point.some _ _ a) (Affine.Point.some _ _ b) := by
  subst x y z w
  exact Or.inr ⟨r,s,a,b,rfl,rfl⟩

set_option maxHeartbeats 380000 in
theorem m4b_is.red_add (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    {P P' : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P' Q')
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      P + P' = Affine.Point.some _ _ a → x ∈ R) :
    Red W φ (P + P') (Q + Q') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩
  · simpa only [zero_add] using h'
  rcases h' with ⟨rfl,rfl⟩ | ⟨z,w,c,d,rfl,rfl⟩
  · rw [add_zero, add_zero]
    exact Or.inr ⟨x,y,a,b,rfl,rfl⟩
  by_cases hv : (x : K) = z ∧ (y : K) = (W.map R.subtype).negY z w
  · have hx : x = z := Subtype.ext hv.1
    have hy : y = W.negY z w := by
      apply R.subtype_injective
      rw [← Affine.map_negY]
      exact hv.2
    exact Or.inl ⟨Affine.Point.add_of_Y_eq hv.1 hv.2,
      Affine.Point.add_of_Y_eq (congrArg φ hx) (by rw [hy, Affine.map_negY])⟩
  let m : K := (W.map R.subtype).slope x z y w
  have hm : m ∈ R := slope_mem hi x z m (W := W) (hc _ _ _ (Affine.Point.add_some hv))
  let r : R := ⟨m,hm⟩
  have ht : Chord (W.map R.subtype) x z y w r := chord_of_slope a c hv
  obtain ⟨hv',he⟩ := slope_of_chord b (chord_specialises (φ := φ) (m := r) ht)
  rw [Affine.Point.add_some hv, Affine.Point.add_some hv']
  apply red_of_values (W.addX x z r) (W.addY x z y r)
  · exact Affine.map_addX (W' := W) R.subtype x z r
  · exact Affine.map_addY (W' := W) R.subtype x y z r
  · rw [he, Affine.map_addX]
  · rw [he, Affine.map_addY]

theorem m4b_is.lift_points (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R) (hd : (W.map φ).Δ ≠ 0)
    (T : AddSubgroup (W.map R.subtype).Point)
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      Affine.Point.some _ _ a ∈ T → x ∈ R ∧ y ∈ R) :
    ∃ r : T →+ (W.map φ).Point, Function.Injective r ∧
      ∀ (P : T) (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        P.val = Affine.Point.some _ _ a →
          ∃ b : (W.map φ).Nonsingular (φ x) (φ y), r P = Affine.Point.some _ _ b := by
  have hred (P : T) : ∃ Q, Red W φ P.val Q := by
    cases he : P.val with
    | zero => exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
    | some x y a =>
      obtain ⟨hx,hy⟩ := hc x y a (he ▸ P.property)
      have b := red_some hd ⟨x,hx⟩ ⟨y,hy⟩ a
      exact ⟨Affine.Point.some _ _ b, Or.inr ⟨⟨x,hx⟩,⟨y,hy⟩,a,b,rfl,rfl⟩⟩
  choose f hf using hred
  let r : T →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨rfl,rfl⟩)
      map_add' := by
        intro P Q
        apply red_unique (hf (P + Q))
        apply red_add hi (hf P) (hf Q)
        intro x y a he
        exact (hc x y a (he ▸ T.add_mem P.property Q.property)).1 }
  refine ⟨r, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro P e
    rcases hf P with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext h
    · change f P = 0 at e
      rw [h] at e
      cases e
  · intro P x y a he
    have b := red_some hd x y a
    exact ⟨b, red_unique (hf P) (Or.inr ⟨x,y,a,b,he,rfl⟩)⟩


-- 上流の`reduceIntegral`に、`K`側の曲線を等式で受け取る形を足した
theorem m4b_reduce (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (R : Subring K) (φ : R →+* L) (hi : ∀ x : K, _root_.IsIntegral R x → x ∈ R)
    (W : WeierstrassCurve ℤ) (E : WeierstrassCurve K) (hE : E = W.baseChange K)
    (V : WeierstrassCurve L) (hV : V = W.baseChange L) (hd : V.Δ ≠ 0)
    (T : AddSubgroup E.toAffine.Point)
    (hc : ∀ x y : K, ∀ h : E.toAffine.Nonsingular x y,
      Affine.Point.some x y h ∈ T → x ∈ R ∧ y ∈ R) :
    ∃ r : T →+ V.toAffine.Point, Function.Injective r ∧
      ∀ (P : T) (x y : R) (h : E.toAffine.Nonsingular (x : K) (y : K)),
        P.val = Affine.Point.some _ _ h →
          ∃ h' : V.toAffine.Nonsingular (φ x) (φ y), r P = Affine.Point.some _ _ h' := by
  subst hE hV
  have hK : (W.baseChange R).map R.subtype = W.baseChange K := by
    unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    congr 1
  have hL : (W.baseChange R).map φ = W.baseChange L := by
    unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  revert hc
  revert T
  revert hd
  rw [← hK, ← hL]
  exact fun hd T hc => m4b_is.lift_points (W.baseChange R).toAffine φ hi hd T hc

end M4bRed

section M4bMain

-- 位数が`R`で可逆な点の座標は`R`に入る
theorem m4b_coord {K : Type} [Field K] (R : Subring K)
    (hi : ∀ x : K, IsIntegral R x → x ∈ R) (E : WeierstrassCurve K) (h1 : E.a₁ = 0)
    (h2 : E.a₂ = 0) (h3 : E.a₃ = 0) (h4 : E.a₄ ∈ R) (h6 : E.a₆ ∈ R) (n : ℕ)
    (hn0 : (n : K) ≠ 0) (hn : (n : K)⁻¹ ∈ R) {x y : K} (h : E.toAffine.Nonsingular x y)
    (ht : n • Affine.Point.some x y h = 0) : x ∈ R ∧ y ∈ R := by
  have : IsIntegrallyClosedIn R K := Subring.isIntegrallyClosedIn_iff.mpr hi
  have hx : x ∈ R := by
    by_contra hx
    obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
    have hv (z : K) (hz : z ∈ R) : V.valuation z ≤ 1 := (V.valuation_le_one_iff z).mpr (hRV hz)
    -- `n`は`V`の単元
    have hN : V.valuation (n : K) = 1 := by
      have hu : IsUnit (⟨n, hRV (natCast_mem R n)⟩ : V) :=
        IsUnit.of_mul_eq_one ⟨_, hRV hn⟩ (Subtype.ext (mul_inv_cancel₀ hn0))
      exact (V.valuation_eq_one_iff _).mp hu
    exact hxV ((V.valuation_le_one_iff x).mp
      (m4b_int V E h1 h2 h3 (hv _ h4) (hv _ h6) n hN h ht))
  refine ⟨hx, hi y ?_⟩
  let z : R := ⟨x, hx⟩
  let b : R := z ^ 3 + ⟨E.a₄, h4⟩ * z + ⟨E.a₆, h6⟩
  refine ⟨X ^ 2 - C b, by monicity!, ?_⟩
  change aeval y (X ^ 2 - C b) = 0
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  change y ^ 2 - (x ^ 3 + E.a₄ * x + E.a₆) = 0
  have he := (Affine.equation_iff x y).mp h.1
  have h1' : E.toAffine.a₁ = 0 := h1
  have h2' : E.toAffine.a₂ = 0 := h2
  have h3' : E.toAffine.a₃ = 0 := h3
  have h4' : E.toAffine.a₄ = E.a₄ := rfl
  have h6' : E.toAffine.a₆ = E.a₆ := rfl
  rw [h1', h2', h3', h4', h6'] at he
  linear_combination he

/-- `N`ねじれ点の上でのFrobeniusの2次式 -/
theorem m4b_rel (p : ℕ) [Fact p.Prime] (N : ℕ) (hN0 : (N : AlgebraicClosure ℚ) ≠ 0)
    (R : Subring (AlgebraicClosure ℚ)) (φ : R →+* AlgebraicClosure (ZMod p))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hinv : (N : AlgebraicClosure ℚ)⁻¹ ∈ R)
    (hi : ∀ x : AlgebraicClosure ℚ, IsIntegral R x → x ∈ R)
    (hσ : ∀ x y : R, σ x.val = y.val → φ y = φ x ^ p)
    (W : WeierstrassCurve ℚ) (Z : WeierstrassCurve ℤ) (h1 : Z.a₁ = 0) (h2 : Z.a₂ = 0)
    (h3 : Z.a₃ = 0)
    (hW : W.baseChange (AlgebraicClosure ℚ) = Z.baseChange (AlgebraicClosure ℚ))
    (hd : (Z.baseChange (ZMod p)).Δ ≠ 0) (P : Pt W (AlgebraicClosure ℚ)) (hP : N • P = 0) :
    gal W σ (gal W σ P) + (p : ℤ) • P =
      ((p : ℤ) + 1 - Nat.card (Z.baseChange (ZMod p)).toAffine.Point) • gal W σ P := by
  let K := AlgebraicClosure ℚ
  let L := AlgebraicClosure (ZMod p)
  let D := Z.baseChange (ZMod p)
  have : D.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  let T : AddSubgroup (Pt W K) := AddSubgroup.torsionBy _ (N : ℤ)
  have hV : D.baseChange L = Z.baseChange L := by
    unfold D WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    congr 1
  have hdL : (D.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr hd
  have hc (x y : K) (h : (W.baseChange K).toAffine.Nonsingular x y)
      (hm : Affine.Point.some x y h ∈ T) : x ∈ R ∧ y ∈ R := by
    have hZ (c : ℤ) : algebraMap ℤ K c ∈ R := by rw [eq_intCast]; exact intCast_mem R c
    have hz (c : ℤ) (hc : c = 0) : algebraMap ℤ K c = 0 := by rw [hc, map_zero]
    refine m4b_coord R hi (W.baseChange K) ?_ ?_ ?_ ?_ ?_ N hN0 hinv h
      ((AddSubgroup.torsionBy.nsmul_iff (n := N)).mp hm)
    all_goals rw [hW]
    exacts [hz _ h1, hz _ h2, hz _ h3, hZ _, hZ _]
  obtain ⟨r, hr, hr'⟩ :=
    m4b_reduce K L R φ hi Z (W.baseChange K) hW (D.baseChange L) hV hdL T hc
  have hT (P : Pt W K) (hP : P ∈ T) : gal W σ P ∈ T := by
    rw [AddSubgroup.torsionBy.nsmul_iff] at hP ⊢
    rw [← map_nsmul, hP, map_zero]
  let F := Affine.Point.map (W' := D.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
  -- 還元はGaloisの作用をFrobeniusへ移す(上流の証明と同じ手順)
  have hcomm (P Q : T) (e : gal W σ P.val = Q.val) : F (r P) = r Q := by
    cases eP : P.val with
    | zero =>
      have hP : P = 0 := Subtype.ext eP
      rw [hP] at e
      have hQ : Q = 0 := Subtype.ext (e.symm.trans (map_zero _))
      rw [hP, hQ, map_zero, map_zero]
    | some x y h =>
      obtain ⟨hx, hy⟩ := hc x y h (eP ▸ P.property)
      rw [eP] at e
      erw [Affine.Point.map_some] at e
      have hxy := ((W.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr h)
      obtain ⟨hx', hy'⟩ := hc (σ x) (σ y) hxy (e.symm ▸ Q.property)
      obtain ⟨a, ha⟩ := hr' P ⟨x, hx⟩ ⟨y, hy⟩ h eP
      obtain ⟨b, hb⟩ := hr' Q ⟨σ x, hx'⟩ ⟨σ y, hy'⟩ hxy e.symm
      erw [ha, hb, Affine.Point.map_some, Affine.Point.some.injEq]
      change (φ ⟨x, hx⟩) ^ Fintype.card (ZMod p) = _ ∧ (φ ⟨y, hy⟩) ^ Fintype.card (ZMod p) = _
      rw [ZMod.card]
      exact ⟨(hσ _ _ rfl).symm, (hσ _ _ rfl).symm⟩
  have hF := m4b_te.frob (ZMod p) D
  rw [Nat.card_zmod] at hF
  let P₀ : T := ⟨P, (AddSubgroup.torsionBy.nsmul_iff (n := N)).mpr hP⟩
  let P₁ : T := ⟨gal W σ P, hT _ P₀.2⟩
  let P₂ : T := ⟨gal W σ (gal W σ P), hT _ P₁.2⟩
  have e₁ : F (r P₀) = r P₁ := hcomm P₀ P₁ rfl
  have e₂ : F (r P₁) = r P₂ := hcomm P₁ P₂ rfl
  have hz : P₂ + (p : ℤ) • P₀ -
      ((p : ℤ) + 1 - Nat.card D.toAffine.Point) • P₁ = 0 := by
    apply hr
    rw [map_sub, map_add, map_zsmul, map_zsmul, map_zero, ← e₂, ← e₁, hF (r P₀), sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val hz)

/-- 整数係数のモデル `y² = x³ - x` -/
def m4b_Z₁ : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, 0⟩

/-- 整数係数のモデル `y² = x³ + x + 1` -/
def m4b_Z₂ : WeierstrassCurve ℤ := ⟨0, 0, 0, 1, 1⟩

theorem m4b_hW₁ : W₁.baseChange (AlgebraicClosure ℚ) = m4b_Z₁.baseChange (AlgebraicClosure ℚ) := by
  ext <;> simp [W₁, m4b_Z₁]

theorem m4b_hW₂ : W₂.baseChange (AlgebraicClosure ℚ) = m4b_Z₂.baseChange (AlgebraicClosure ℚ) := by
  ext <;> simp [W₂, m4b_Z₂]

/-- 同じ`σ`が2つの曲線の`N`ねじれ点でFrobeniusとして振る舞う -/
theorem m4b_both (p : ℕ) [Fact p.Prime] (N : ℕ) (hN : ¬p ∣ N) (n₁ n₂ : ℕ)
    (hd₁ : (m4b_Z₁.baseChange (ZMod p)).Δ ≠ 0) (hd₂ : (m4b_Z₂.baseChange (ZMod p)).Δ ≠ 0)
    (hc₁ : Nat.card (m4b_Z₁.baseChange (ZMod p)).toAffine.Point = n₁)
    (hc₂ : Nat.card (m4b_Z₂.baseChange (ZMod p)).toAffine.Point = n₂) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ P : Pt W₁ (AlgebraicClosure ℚ), N • P = 0 →
        gal W₁ σ (gal W₁ σ P) + (p : ℤ) • P = ((p : ℤ) + 1 - n₁) • gal W₁ σ P) ∧
      (∀ Q : Pt W₂ (AlgebraicClosure ℚ), N • Q = 0 →
        gal W₂ σ (gal W₂ σ Q) + (p : ℤ) • Q = ((p : ℤ) + 1 - n₂) • gal W₂ σ Q) := by
  obtain ⟨R, φ, σ, hinv, hi, hσ⟩ := m4b_frob_lift p N hN
  have hN0 : (N : AlgebraicClosure ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rintro rfl; exact hN (dvd_zero p))
  refine ⟨σ, fun P hP => ?_, fun Q hQ => ?_⟩
  · rw [← hc₁]
    exact m4b_rel p N hN0 R φ σ hinv hi hσ W₁ m4b_Z₁ rfl rfl rfl m4b_hW₁ hd₁ P hP
  · rw [← hc₂]
    exact m4b_rel p N hN0 R φ σ hinv hi hσ W₂ m4b_Z₂ rfl rfl rfl m4b_hW₂ hd₂ Q hQ

/-- 有限体上の点の個数を方程式の解の個数で表す -/
theorem m4b_card (k : Type) [Field k] [Finite k] (Z : WeierstrassCurve ℤ) (h1 : Z.a₁ = 0)
    (h2 : Z.a₂ = 0) (h3 : Z.a₃ = 0) (hd : (Z.baseChange k).Δ ≠ 0) :
    Nat.card (Z.baseChange k).toAffine.Point =
      Nat.card {xy : k × k // xy.2 ^ 2 = xy.1 ^ 3 + (Z.a₄ : k) * xy.1 + Z.a₆} + 1 := by
  have : (Z.baseChange k).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  rw [Nat.card_congr (Affine.pointEquiv (Z.baseChange k).toAffine)]
  change Nat.card (Option _) = _
  rw [Finite.card_option]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun xy => ?_)
  rw [Affine.equation_iff]
  change xy.2 ^ 2 + algebraMap ℤ k Z.a₁ * xy.1 * xy.2 + algebraMap ℤ k Z.a₃ * xy.2 =
      xy.1 ^ 3 + algebraMap ℤ k Z.a₂ * xy.1 ^ 2 + algebraMap ℤ k Z.a₄ * xy.1 +
        algebraMap ℤ k Z.a₆ ↔ _
  rw [h1, h2, h3, eq_intCast, eq_intCast]
  simp

end M4bMain

section M4bSplit

theorem m4b_Δ₁ (p : ℕ) (h : (64 : ZMod p) ≠ 0) : (m4b_Z₁.baseChange (ZMod p)).Δ ≠ 0 := by
  rw [WeierstrassCurve.baseChange, map_Δ,
    show m4b_Z₁.Δ = 64 by
      norm_num [m4b_Z₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈], map_ofNat]
  exact h

theorem m4b_Δ₂ (p : ℕ) (h : (-496 : ZMod p) ≠ 0) : (m4b_Z₂.baseChange (ZMod p)).Δ ≠ 0 := by
  rw [WeierstrassCurve.baseChange, map_Δ,
    show m4b_Z₂.Δ = -496 by
      norm_num [m4b_Z₂, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈], map_neg, map_ofNat]
  exact h

-- 点の個数 #E₁(F₅) = 8, #E₂(F₅) = 9, #E₁(F₁₉) = 20, #E₂(F₁₉) = 21
theorem m4b_card₁₅ : Nat.card (m4b_Z₁.baseChange (ZMod 5)).toAffine.Point = 8 := by
  have hc : Nat.card {xy : ZMod 5 × ZMod 5 //
      xy.2 ^ 2 = xy.1 ^ 3 + (m4b_Z₁.a₄ : ZMod 5) * xy.1 + m4b_Z₁.a₆} = 7 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [m4b_card (ZMod 5) m4b_Z₁ rfl rfl rfl (m4b_Δ₁ 5 (by decide))]
  exact congrArg (· + 1) hc

theorem m4b_card₂₅ : Nat.card (m4b_Z₂.baseChange (ZMod 5)).toAffine.Point = 9 := by
  have hc : Nat.card {xy : ZMod 5 × ZMod 5 //
      xy.2 ^ 2 = xy.1 ^ 3 + (m4b_Z₂.a₄ : ZMod 5) * xy.1 + m4b_Z₂.a₆} = 8 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [m4b_card (ZMod 5) m4b_Z₂ rfl rfl rfl (m4b_Δ₂ 5 (by decide))]
  exact congrArg (· + 1) hc

theorem m4b_card₁₁₉ : Nat.card (m4b_Z₁.baseChange (ZMod 19)).toAffine.Point = 20 := by
  have hc : Nat.card {xy : ZMod 19 × ZMod 19 //
      xy.2 ^ 2 = xy.1 ^ 3 + (m4b_Z₁.a₄ : ZMod 19) * xy.1 + m4b_Z₁.a₆} = 19 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [m4b_card (ZMod 19) m4b_Z₁ rfl rfl rfl (m4b_Δ₁ 19 (by decide))]
  exact congrArg (· + 1) hc

theorem m4b_card₂₁₉ : Nat.card (m4b_Z₂.baseChange (ZMod 19)).toAffine.Point = 21 := by
  have hc : Nat.card {xy : ZMod 19 × ZMod 19 //
      xy.2 ^ 2 = xy.1 ^ 3 + (m4b_Z₂.a₄ : ZMod 19) * xy.1 + m4b_Z₂.a₆} = 20 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [m4b_card (ZMod 19) m4b_Z₂ rfl rfl rfl (m4b_Δ₂ 19 (by decide))]
  exact congrArg (· + 1) hc

/-- 同じ`σ`についてのFrobeniusの2次式の係数が1だけずれると、共通の像は0になる -/
theorem m4b_kill (M : Type) [AddCommGroup M]
    (act : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → M →+ M)
    (hact : ∀ σ, Function.Injective (act σ))
    (a : Pt W₁ (AlgebraicClosure ℚ) →+ M) (b : Pt W₂ (AlgebraicClosure ℚ) →+ M)
    (ha : ∀ σ P, a (gal W₁ σ P) = act σ (a P)) (hb : ∀ σ P, b (gal W₂ σ P) = act σ (b P))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (N : ℕ) (q c₁ c₂ : ℤ)
    (hc : c₁ = c₂ + 1)
    (h₁ : ∀ P : Pt W₁ (AlgebraicClosure ℚ), N • P = 0 →
      gal W₁ σ (gal W₁ σ P) + q • P = c₁ • gal W₁ σ P)
    (h₂ : ∀ Q : Pt W₂ (AlgebraicClosure ℚ), N • Q = 0 →
      gal W₂ σ (gal W₂ σ Q) + q • Q = c₂ • gal W₂ σ Q)
    (P : Pt W₁ (AlgebraicClosure ℚ)) (Q : Pt W₂ (AlgebraicClosure ℚ))
    (hP : N • P = 0) (hQ : N • Q = 0) (h : a P = b Q) : a P = 0 := by
  have e₁ := congrArg a (h₁ P hP)
  have e₂ := congrArg b (h₂ Q hQ)
  simp only [map_add, map_zsmul, ha] at e₁
  simp only [map_add, map_zsmul, hb, ← h] at e₂
  rw [e₁, hc, add_zsmul, one_zsmul, add_eq_left] at e₂
  exact hact σ (e₂.trans (map_zero _).symm)

theorem m4b_part {G : Type} [AddCommGroup G] (X : G) (k l : ℕ) (hX : (k * l) • X = 0)
    (z : ℤ) : k • (((l : ℤ) * z) • X) = 0 := by
  rw [← natCast_zsmul, smul_smul,
    show (k : ℤ) * ((l : ℤ) * z) = z * ((k * l : ℕ) : ℤ) by push_cast; ring,
    ← smul_smul, natCast_zsmul, hX, smul_zero]

end M4bSplit

/-- 2つの曲線のねじれ点からGalois加群への同変な準同型は、像が0でしか交わらない -/
theorem split (M : Type) [AddCommGroup M]
    (act : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → M →+ M)
    (hact : ∀ σ, Function.Injective (act σ))
    (a : Pt W₁ (AlgebraicClosure ℚ) →+ M)
    (b : Pt W₂ (AlgebraicClosure ℚ) →+ M)
    (ha : ∀ σ P, a (gal W₁ σ P) = act σ (a P)) (hb : ∀ σ P, b (gal W₂ σ P) = act σ (b P))
    (P : Pt W₁ (AlgebraicClosure ℚ))
    (Q : Pt W₂ (AlgebraicClosure ℚ))
    (hP : IsOfFinAddOrder P) (hQ : IsOfFinAddOrder Q) (h : a P = b Q) : a P = 0 := by
  have hnP : (addOrderOf P * addOrderOf Q) • P = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _)
  have hnQ : (addOrderOf P * addOrderOf Q) • Q = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_left _ _)
  have hn0 : addOrderOf P * addOrderOf Q ≠ 0 :=
    Nat.mul_ne_zero hP.addOrderOf_pos.ne' hQ.addOrderOf_pos.ne'
  -- 位数を5の冪`5^e`と5で割れない`m`に分け、Bezoutの等式で点を分解する
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 5 (by norm_num)
  rw [hnm] at hnP hnQ
  have hcop : Nat.Coprime (5 ^ e) m :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm)
  have hB := Nat.gcd_eq_gcd_ab (5 ^ e) m
  rw [hcop.gcd_eq_one, Nat.cast_one] at hB
  have hdec {G : Type} [AddCommGroup G] (X : G) :
      X = (((5 ^ e : ℕ) : ℤ) * Nat.gcdA (5 ^ e) m) • X + ((m : ℤ) * Nat.gcdB (5 ^ e) m) • X := by
    rw [← add_zsmul, ← hB, one_zsmul]
  have hmP : (m * 5 ^ e) • P = 0 := by rw [mul_comm]; exact hnP
  have hmQ : (m * 5 ^ e) • Q = 0 := by rw [mul_comm]; exact hnQ
  have hz (z : ℤ) : a (z • P) = b (z • Q) := by rw [map_zsmul, map_zsmul, h]
  -- 5と素な位数の部分は`p = 5`のFrobeniusで消える
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨σ, h₁, h₂⟩ := m4b_both 5 m hm 8 9 (m4b_Δ₁ 5 (by decide)) (m4b_Δ₂ 5 (by decide))
    m4b_card₁₅ m4b_card₂₅
  have k₁ := m4b_kill M act hact a b ha hb σ m _ _ _ (by norm_num) h₁ h₂ _ _
    (m4b_part P _ _ hmP _) (m4b_part Q _ _ hmQ _) (hz (((5 ^ e : ℕ) : ℤ) * Nat.gcdA (5 ^ e) m))
  -- 5の冪の位数の部分は`p = 19`のFrobeniusで消える
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h19 : ¬19 ∣ 5 ^ e := fun hd => by
    have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) hd)
    norm_num at this
  obtain ⟨τ, g₁, g₂⟩ := m4b_both 19 (5 ^ e) h19 20 21 (m4b_Δ₁ 19 (by decide))
    (m4b_Δ₂ 19 (by decide)) m4b_card₁₁₉ m4b_card₂₁₉
  have k₂ := m4b_kill M act hact a b ha hb τ (5 ^ e) _ _ _ (by norm_num) g₁ g₂ _ _
    (m4b_part P _ _ hnP _) (m4b_part Q _ _ hnQ _) (hz ((m : ℤ) * Nat.gcdB (5 ^ e) m))
  rw [hdec P, map_add, k₁, k₂, add_zero]

end Torsion

/-! ## Kummer (M5) -/

section Kummer

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] [FF k K]
  [Field L] [Algebra k L] [FF k L] [Algebra L K] [IsScalarTower k L K] [FiniteDimensional L K]

/-- `z`の位数が`m`以上であること(`z = 0`を含む) -/
def m5_V {k K : Type} [Field k] [Field K] [Algebra k K] (x : Pl k K) (m : ℤ) (z : K) : Prop :=
  z = 0 ∨ m ≤ ord x z

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] [FF k K]
  {x : Pl k K}

theorem m5_ord_one : ord x (1 : K) = 0 := by
  have := (isOrd x).mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at this; omega

theorem m5_ord_inv {a : K} (ha : a ≠ 0) : ord x a⁻¹ = -ord x a := by
  have := (isOrd x).mul a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, m5_ord_one] at this; omega

theorem m5_ord_pow {a : K} (ha : a ≠ 0) (n : ℕ) : ord x (a ^ n) = n * ord x a := by
  induction n with
  | zero => simp [m5_ord_one]
  | succ n ih =>
    rw [pow_succ, (isOrd x).mul _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem m5_ord_zpow {a : K} (ha : a ≠ 0) (n : ℤ) : ord x (a ^ n) = n * ord x a := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, m5_ord_pow ha]
  · rw [zpow_neg, zpow_natCast, m5_ord_inv (pow_ne_zero _ ha), m5_ord_pow ha]; ring

theorem m5_V_zero_iff {z : K} : m5_V x 0 z ↔ z ∈ x.O := by
  rcases eq_or_ne z 0 with rfl | h
  · simp [m5_V, x.O.zero_mem]
  · simp [m5_V, h, (isOrd x).mem z h]

theorem m5_V.mul {m n : ℤ} {a b : K} (ha : m5_V x m a) (hb : m5_V x n b) :
    m5_V x (m + n) (a * b) := by
  by_cases h : a = 0
  · left; simp [h]
  by_cases h' : b = 0
  · left; simp [h']
  right
  rw [(isOrd x).mul a b h h']
  exact add_le_add (ha.resolve_left h) (hb.resolve_left h')

omit [CharZero k] [IsAlgClosed k] [FF k K] in
theorem m5_V.mono {m n : ℤ} {a : K} (ha : m5_V x m a) (h : n ≤ m) : m5_V x n a :=
  ha.imp_right h.trans

theorem m5_V.add {m : ℤ} {a b : K} (ha : m5_V x m a) (hb : m5_V x m b) :
    m5_V x m (a + b) := by
  obtain ⟨u, hu, hu1⟩ := (isOrd x).unif
  have hn : m5_V x (-m) (u ^ (-m)) := Or.inr (by rw [m5_ord_zpow hu, hu1]; simp)
  have hp : m5_V x m (u ^ m) := Or.inr (by rw [m5_ord_zpow hu, hu1]; simp)
  have h1 := hn.mul ha
  have h2 := hn.mul hb
  rw [neg_add_cancel, m5_V_zero_iff] at h1 h2
  have h3 := hp.mul (m5_V_zero_iff.2 (x.O.add_mem _ _ h1 h2))
  rw [add_zero] at h3
  convert h3 using 1
  rw [zpow_neg]; field_simp

theorem m5_V.neg {m : ℤ} {a : K} (ha : m5_V x m a) : m5_V x m (-a) := by
  have h := m5_V.mul (m5_V_zero_iff.2 (x.O.neg_mem _ x.O.one_mem)) ha
  simpa using h

theorem m5_V.sub {m : ℤ} {a b : K} (ha : m5_V x m a) (hb : m5_V x m b) :
    m5_V x m (a - b) := by rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem m5_V_sum {ι : Type} (s : Finset ι) (m : ℤ) (g : ι → K) (h : ∀ i ∈ s, m5_V x m (g i)) :
    m5_V x m (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem m5_V_const (c : k) : m5_V x 0 (algebraMap k K c) := m5_V_zero_iff.2 (x.const_mem c)

theorem m5_ord_const {c : k} (hc : c ≠ 0) : ord x (algebraMap k K c) = 0 := by
  have hc' : algebraMap k K c ≠ 0 := by simpa using hc
  have h1 := (m5_V_const (x := x) c).resolve_left hc'
  have h2 := (m5_V_const (x := x) c⁻¹).resolve_left (by simpa using hc)
  rw [map_inv₀, m5_ord_inv hc'] at h2; omega

variable {L : Type} [Field L] [Algebra k L] [FF k L] [Algebra L K] [IsScalarTower k L K]
  [FiniteDimensional L K]

theorem m5_V_algebraMap {m : ℤ} {g : L} (h : m5_V (restr L x) m g) :
    m5_V x (ram L x * m) (algebraMap L K g) := by
  rcases h with rfl | h
  · left; simp
  · right; rw [ord_algebraMap]; exact mul_le_mul_of_nonneg_left h (by positivity)

/-- トレースの位数の下からの評価 -/
theorem m5_V_trace (Q : Pl k L) (m : ℤ) (h : K)
    (hh : ∀ x : Pl k K, restr L x = Q → h = 0 ∨ ram L x * (m - 1) < ord x h) :
    m5_V Q m (Algebra.trace L K h) := by
  by_contra hc
  simp only [m5_V, not_or, not_le] at hc
  obtain ⟨hg, hlt⟩ := hc
  set g := Algebra.trace L K h with hgdef
  have hg' : algebraMap L K g ≠ 0 := by simpa using hg
  have key := ord_trace Q (g⁻¹ • h) (fun x hx => by
    rcases eq_or_ne h 0 with h0 | h0
    · left; simp [h0]
    right
    have h1 := (hh x hx).resolve_left h0
    rw [Algebra.smul_def, map_inv₀, (isOrd x).mul _ _ (inv_ne_zero hg') h0, m5_ord_inv hg',
      ord_algebraMap, hx]
    have : (ram L x : ℤ) * ord Q g ≤ ram L x * (m - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega)
  rw [map_smul, ← hgdef, smul_eq_mul, inv_mul_cancel₀ hg, m5_ord_one] at key
  simp at key

end

section
variable {k K L : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] [FF k K]
  [Field L] [Algebra k L] [FF k L] [Algebra L K] [IsScalarTower k L K] [FiniteDimensional L K]

/-- 極を持たない元は定数 -/
theorem m5_const (w : K) (hw : ∀ x : Pl k K, 0 ≤ ord x w) : ∃ c : k, algebraMap k K c = w := by
  have h : IsAlgebraic k w := by
    by_contra h
    obtain ⟨x, hx⟩ := exists_pole w h
    exact absurd (hw x) (by omega)
  exact minpoly.mem_range_of_degree_eq_one k w
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))

open scoped Classical in
/-- 因子が`φ*(P) - φ*(Q)`の元のトレースは0 -/
theorem m5_orth {G : Type} [AddCommGroup G] (pt : Pl k L → G) (hpt : Function.Bijective pt)
    (abel : ∀ g : L, g ≠ 0 → ∑ᶠ Q : Pl k L, ord Q g • pt Q = 0) (P Q : G) (hPQ : P ≠ Q) (z : K)
    (hz : ∀ x : Pl k K, ord x z = ram L x *
      ((if pt (restr L x) = P then 1 else 0) - (if pt (restr L x) = Q then 1 else 0))) :
    Algebra.trace L K z = 0 := by
  by_contra hg
  set g := Algebra.trace L K z with hgdef
  let d : Pl k L → ℤ := fun R => (if pt R = P then 1 else 0) - (if pt R = Q then 1 else 0)
  have hge : ∀ R, d R ≤ ord R g := by
    intro R
    refine (m5_V_trace (K := K) R (d R) z fun x hx => Or.inr ?_).resolve_left hg
    rw [hz x, hx]
    have : (0 : ℤ) < ram L x := by exact_mod_cast ram_pos (L := L) x
    exact mul_lt_mul_of_pos_left (by simp only [d]; omega) this
  obtain ⟨RP, hRP⟩ := hpt.2 P
  obtain ⟨RQ, hRQ⟩ := hpt.2 Q
  have hP : ∀ R, pt R = P ↔ R = RP := fun R => by rw [← hRP]; exact hpt.1.eq_iff
  have hQ : ∀ R, pt R = Q ↔ R = RQ := fun R => by rw [← hRQ]; exact hpt.1.eq_iff
  set S := (finite_ord (k := k) g hg).toFinset ∪ {RP, RQ} with hS
  have hPS : RP ∈ S := by simp [hS]
  have hQS : RQ ∈ S := by simp [hS]
  have hsub : ∀ R, ord R g ≠ 0 → R ∈ S := fun R hR => by simp [hS, hR]
  have s1 := sum_ord (k := k) g hg
  rw [finsum_eq_sum_of_support_subset (s := S) _ (fun R hR => hsub R hR)] at s1
  have s2 : ∑ R ∈ S, d R = 0 := by
    simp only [d, hP, hQ, Finset.sum_sub_distrib, Finset.sum_ite_eq', hPS, hQS, if_true, sub_self]
  have heq := (Finset.sum_eq_sum_iff_of_le fun R (_ : R ∈ S) => hge R).1 (s2.trans s1.symm)
  have s3 := abel g hg
  rw [finsum_eq_sum_of_support_subset (s := S) _ (fun R hR => hsub R fun h => hR (by simp [h])),
    Finset.sum_congr rfl fun R hR => by rw [← heq R hR]] at s3
  simp only [d, hP, hQ, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', hPS, hQS, if_true, hRP, hRQ] at s3
  exact hPQ (sub_eq_zero.1 s3)

/-- トレースで直交する族の係数はトレースで取り出せる -/
theorem m5_coef {ι : Type} [Fintype ι] (h : ι → K) (hne : ∀ i, h i ≠ 0)
    (horth : ∀ i j, i ≠ j → Algebra.trace L K (h i * (h j)⁻¹) = 0) (c : ι → L) (j : ι) :
    Algebra.trace L K ((∑ i, c i • h i) * (h j)⁻¹) = c j * Module.finrank L K := by
  classical
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single j]
  · rw [smul_mul_assoc, mul_inv_cancel₀ (hne j), map_smul, ← map_one (algebraMap L K),
      Algebra.trace_algebraMap]
    simp
  · intro i _ hij
    rw [smul_mul_assoc, map_smul, horth i j hij, smul_zero]
  · simp

theorem m5_linInd [CharZero L] {ι : Type} [Fintype ι] (h : ι → K) (hne : ∀ i, h i ≠ 0)
    (horth : ∀ i j, i ≠ j → Algebra.trace L K (h i * (h j)⁻¹) = 0) : LinearIndependent L h := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := m5_coef h hne horth c j
  rw [hc, zero_mul, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_right
    (Nat.cast_ne_zero.2 (Module.finrank_pos (R := L) (M := K)).ne')

/-- 各ファイバーで位数がそろった直交基底があれば不分岐 -/
theorem m5_unram {ι : Type} [Fintype ι] (h : ι → K) (hne : ∀ i, h i ≠ 0)
    (horth : ∀ i j, i ≠ j → Algebra.trace L K (h i * (h j)⁻¹) = 0)
    (hcard : Fintype.card ι = Module.finrank L K) (d : ι → Pl k L → ℤ)
    (hord : ∀ i (x : Pl k K), ord x (h i) = ram L x * d i (restr L x)) (x : Pl k K) :
    ram L x = 1 := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  by_contra hx
  have hx2 : 2 ≤ ram L x := by have := ram_pos (L := L) x; omega
  obtain ⟨w, hw, hwm⟩ := weak_approx (finite_fiber (K := K) (restr L x)).toFinset
    fun x' => if x' = x then -1 else 0
  have hwx : ord x w = -1 := by simpa using hwm x (by simp)
  have hspan : w ∈ Submodule.span L (Set.range h) := by
    rw [(m5_linInd h hne horth).span_eq_top_of_card_eq_finrank' hcard]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hspan
  have hn : (Module.finrank L K : L) ≠ 0 :=
    Nat.cast_ne_zero.2 (Module.finrank_pos (R := L) (M := K)).ne'
  have hcV : ∀ i, m5_V (restr L x) (-d i (restr L x)) (c i) := by
    intro i
    have h1 : m5_V (restr L x) (-d i (restr L x)) (Algebra.trace L K (w * (h i)⁻¹)) := by
      refine m5_V_trace _ _ _ fun x' hx' => Or.inr ?_
      have hr := ram_pos (L := L) x'
      rw [(isOrd x').mul _ _ hw (inv_ne_zero (hne i)), m5_ord_inv (hne i), hord, hx',
        hwm x' (by simpa using hx'), mul_sub, mul_neg]
      split_ifs with hxx
      · subst hxx; omega
      · omega
    have h2 : m5_V (restr L x) 0 ((Module.finrank L K : L)⁻¹) := by
      have := m5_V_const (x := restr L x) ((Module.finrank L K : k)⁻¹)
      simpa using this
    have h3 := h1.mul h2
    rwa [add_zero, ← hc, m5_coef h hne horth, mul_inv_cancel_right₀ hn] at h3
  have hwV : m5_V x 0 w := by
    rw [← hc]
    refine m5_V_sum _ _ _ fun i _ => ?_
    rw [Algebra.smul_def]
    have h1 : m5_V x (ram L x * d i (restr L x)) (h i) := Or.inr (hord i x).ge
    exact ((m5_V_algebraMap (hcV i)).mul h1).mono (by rw [mul_neg]; omega)
  have := hwV.resolve_left hw
  omega

/-- 積で閉じた一次独立な族の個数は拡大次数を割る -/
theorem m5_dvd {ι : Type} [Fintype ι] (h : ι → K) (hli : LinearIndependent L h)
    (hone : (1 : K) ∈ Submodule.span L (Set.range h))
    (hmul : ∀ i j, h i * h j ∈ Submodule.span L (Set.range h)) :
    Fintype.card ι ∣ Module.finrank L K := by
  let S : Subalgebra L K := (Submodule.span L (Set.range h)).toSubalgebra hone (by
    intro a b ha hb
    have h1 := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hmul i j)
  let E : IntermediateField L K := S.toIntermediateField fun a ha =>
    S.inv_mem_of_algebraic (x := ⟨a, ha⟩) (Algebra.IsAlgebraic.isAlgebraic (R := L) a)
  have h1 : Module.finrank L E = Fintype.card ι := finrank_span_eq_card hli
  exact ⟨Module.finrank E K, by rw [← h1, Module.finrank_mul_finrank]⟩

end

open scoped Classical in
/-- `A`は点の有限群 `pt`は`L`の場所と点の対応 `h P`の因子は`φ*(P) - φ*(O)` -/
theorem kummer {G : Type} [AddCommGroup G] (pt : Pl k L → G) (hpt : Function.Bijective pt)
    (line : ∀ P Q : G, ∃ g : L, g ≠ 0 ∧ ∀ R : Pl k L, ord R g =
      (if pt R = P then 1 else 0) + (if pt R = Q then 1 else 0)
        - (if pt R = P + Q then 1 else 0) - (if pt R = 0 then 1 else 0))
    (abel : ∀ g : L, g ≠ 0 → ∑ᶠ Q : Pl k L, ord Q g • pt Q = 0)
    (A : AddSubgroup G) [Finite A]
    (hA : ∀ P ∈ A, ∃ h : K, h ≠ 0 ∧ ∀ x : Pl k K, ord x h =
      ram L x * ((if pt (restr L x) = P then 1 else 0) - (if pt (restr L x) = 0 then 1 else 0))) :
    Nat.card A ∣ Module.finrank L K ∧
      (Nat.card A = Module.finrank L K → ∀ x : Pl k K, ram L x = 1) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have := Fintype.ofFinite A
  choose h hne hord using fun P : A => hA P.1 P.2
  have horth : ∀ P Q : A, P ≠ Q → Algebra.trace L K (h P * (h Q)⁻¹) = 0 := by
    intro P Q hPQ
    refine m5_orth pt hpt abel P.1 Q.1 (fun e => hPQ (Subtype.ext e)) _ fun x => ?_
    rw [(isOrd x).mul _ _ (hne P) (inv_ne_zero (hne Q)), m5_ord_inv (hne Q), hord, hord]; ring
  rw [Nat.card_eq_fintype_card]
  refine ⟨m5_dvd h (m5_linInd h hne horth) ?_ ?_, fun hc => m5_unram h hne horth hc
    (fun P R => (if pt R = P then 1 else 0) - (if pt R = 0 then 1 else 0)) hord⟩
  · obtain ⟨c, hc⟩ := m5_const (h 0) fun x => by rw [hord]; simp
    have hc0 : algebraMap k K c ≠ 0 := hc ▸ hne 0
    have : (1 : K) = (algebraMap k L c)⁻¹ • h 0 := by
      rw [Algebra.smul_def, map_inv₀, ← IsScalarTower.algebraMap_apply, ← hc, inv_mul_cancel₀ hc0]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · intro P Q
    obtain ⟨g, hg, hgord⟩ := line P Q
    have hg' : algebraMap L K g ≠ 0 := by simpa using hg
    have hn1 := mul_ne_zero (hne P) (hne Q)
    have hn2 := mul_ne_zero (hne (P + Q)) hg'
    obtain ⟨c, hc⟩ := m5_const (h P * h Q * (h (P + Q) * algebraMap L K g)⁻¹) fun x : Pl k K => by
      rw [(isOrd x).mul _ _ hn1 (inv_ne_zero hn2), m5_ord_inv hn2, (isOrd x).mul _ _ (hne P) (hne Q),
        (isOrd x).mul _ _ (hne (P + Q)) hg', hord, hord, hord, ord_algebraMap, hgord]
      push_cast
      apply le_of_eq; ring
    have : h P * h Q = (algebraMap k L c * g) • h (P + Q) := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, hc]
      have := hne (P + Q)
      field_simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P + Q, rfl⟩)

end Kummer

/-! ## 引き戻しと数え上げ (M6) -/

section Core

open WeierstrassCurve
open scoped Classical

variable {R k K : Type} [Field R] [Field k] [Field K] [Algebra k K] [Algebra R k] [Algebra R K]
  [IsScalarTower R k K] [CharZero k] [IsAlgClosed k] [FF k K]

/-- 主因子であること -/
def Prin (D : Pl k K → ℤ) : Prop := ∃ h : K, h ≠ 0 ∧ ∀ x, D x = ord x h

variable {L : Type} [Field L] [Algebra k L] [Algebra R L] [IsScalarTower R k L] [FF k L]
  [Algebra L K] [IsScalarTower k L K] [FiniteDimensional L K]

/-- 因子`(P) - (0)`の引き戻し -/
def pull (W : WeierstrassCurve R) [W.IsElliptic] (γ : Pt W L) (P : Pt W k) (x : Pl k K) : ℤ :=
  ram L x * ((if sp W (restr L x) γ = P then 1 else 0) - (if sp W (restr L x) γ = 0 then 1 else 0))

variable (W : WeierstrassCurve R) [W.IsElliptic]

theorem finite_pull {γ : Pt W L} (hγ : EllField (k := k) W L γ) (P : Pt W k) :
    {x : Pl k K | pull W γ P x ≠ 0}.Finite := by
  obtain ⟨Q₁, h₁⟩ := hγ.bij.2 P
  obtain ⟨Q₀, h₀⟩ := hγ.bij.2 0
  refine ((finite_fiber (K := K) Q₁).union (finite_fiber (K := K) Q₀)).subset fun x hx => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hc
  have e₁ : sp W (restr L x) γ ≠ P := fun e => hc.1 (hγ.bij.1 (e.trans h₁.symm))
  have e₀ : sp W (restr L x) γ ≠ 0 := fun e => hc.2 (hγ.bij.1 (e.trans h₀.symm))
  exact hx (by simp [pull, e₁, e₀])

theorem pull_add {γ : Pt W L} (hγ : EllField (k := k) W L γ) (P P' : Pt W k) :
    Prin fun x : Pl k K => pull W γ P x + pull W γ P' x - pull W γ (P + P') x := by
  obtain ⟨g, hg, h⟩ := hγ.line P P'
  refine ⟨algebraMap L K g, by simpa using hg, fun x => ?_⟩
  rw [ord_algebraMap, h]
  simp only [pull]
  ring

/-- 有限台の和を写像`r`の像ごとにまとめる -/
theorem m6a_fiber {ι κ G : Type} [AddCommGroup G] (r : ι → κ) (m : ι → ℤ)
    (hm : {x | m x ≠ 0}.Finite) (g : κ → G) :
    ∑ᶠ x, m x • g (r x) = ∑ᶠ Q, (∑ᶠ (x : ι) (_ : r x = Q), m x) • g Q := by
  have e : ∀ Q, ∑ᶠ (x : ι) (_ : r x = Q), m x = ∑ x ∈ hm.toFinset with r x = Q, m x := fun Q =>
    finsum_mem_eq_sum_of_subset (s := {x | r x = Q}) m
      (fun x hx => by simpa using ⟨hx.2, hx.1⟩) (fun x hx => by simpa using (by simpa using hx :
        m x ≠ 0 ∧ r x = Q).2)
  simp_rw [e]
  rw [finsum_eq_sum_of_support_subset (s := hm.toFinset) _ (fun x hx => by
      simpa using fun h0 : m x = 0 => hx (by simp [h0])),
    finsum_eq_sum_of_support_subset (s := hm.toFinset.image r) _ (fun Q hQ => ?_),
    ← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem r hx)]
  · refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  · by_contra hc
    refine hQ ?_
    have : (hm.toFinset.filter fun x => r x = Q) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx hr =>
        hc (by simpa using ⟨x, by simpa using hx, hr⟩)
    simp only [this, Finset.sum_empty, zero_smul]

/-- 主因子の像の和は0 -/
theorem sum_prin (φ : Pt W K) (D : Pl k K → ℤ) (hD : Prin D) :
    ∑ᶠ x : Pl k K, D x • sp W x φ = 0 := by
  obtain ⟨h, hh, e⟩ := hD
  simp_rw [e]
  by_cases hφ : φ ∈ (cst k K W).range
  · obtain ⟨P, rfl⟩ := hφ
    simp_rw [(isSp W _).const]
    rw [← finsum_smul' (finite_ord h hh), sum_ord h hh, zero_smul]
  · obtain ⟨i, hi, hfin⟩ := gen_lift W k K φ hφ
    letI := i.toRingHom.toAlgebra
    haveI : IsScalarTower k (EL W k) K := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
    haveI : FiniteDimensional (EL W k) K := hfin
    have hs : ∀ x : Pl k K, sp W x φ = sp W (restr (EL W k) x) (gen W k) := fun x => by
      rw [← sp_restr, ← hi]
      exact congrArg (fun j => sp W x (mp W k j (gen W k))) (AlgHom.ext fun _ => rfl)
    simp_rw [hs]
    rw [m6a_fiber (restr (EL W k)) (fun x => ord x h) (finite_ord h hh)
      (fun Q => sp W Q (gen W k)),
      ← gen_abel W k (Algebra.norm (EL W k) h) (Algebra.norm_ne_zero_iff.mpr hh)]
    exact finsum_congr fun Q => by rw [ord_norm Q h hh]

variable {L' : Type} [Field L'] [Algebra k L'] [Algebra R L'] [IsScalarTower R k L'] [FF k L']
  [Algebra L' K] [IsScalarTower k L' K] [FiniteDimensional L' K]
  (W' : WeierstrassCurve R) [W'.IsElliptic]

/-! ### 位数による濾過 -/

lemma m6b_ord_one (x : Pl k K) : ord x (1 : K) = 0 := by
  have h := (isOrd x).mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

lemma m6b_ord_const (x : Pl k K) (c : k) : ord x (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · subst hc; rw [map_zero]; exact (isOrd x).zero
  have hc' : algebraMap k K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have h1 := ((isOrd x).mem _ hc').1 (x.const_mem c)
  have h2 := ((isOrd x).mem _ (inv_ne_zero hc')).1 (by rw [← map_inv₀]; exact x.const_mem _)
  have h3 := (isOrd x).mul _ _ hc' (inv_ne_zero hc')
  rw [mul_inv_cancel₀ hc', m6b_ord_one] at h3
  omega

lemma m6b_ord_neg (x : Pl k K) (h : K) : ord x (-h) = ord x h := by
  by_cases h0 : h = 0
  · simp [h0]
  have h1 := (isOrd x).mul (algebraMap k K (-1)) h (by simp) h0
  rw [m6b_ord_const, zero_add] at h1
  rw [← h1]; simp

lemma m6b_ord_add (x : Pl k K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (h : ord x a ≤ ord x b) : ord x a ≤ ord x (a + b) := by
  have h1 : b = a * (b / a) := by field_simp
  have h2 : a + b = a * (1 + b / a) := by field_simp
  have h3 : b / a ≠ 0 := div_ne_zero hb ha
  have h4 : 1 + b / a ≠ 0 := fun h => hab (by rw [h2, h, mul_zero])
  have h5 := (isOrd x).mul a (b / a) ha h3
  rw [← h1] at h5
  have h6 : b / a ∈ x.O := ((isOrd x).mem _ h3).2 (by omega)
  have h7 := ((isOrd x).mem _ h4).1 (x.O.add_mem _ _ x.O.one_mem h6)
  have h8 := (isOrd x).mul a _ ha h4
  rw [← h2] at h8
  omega

/-- `x`での位数が`m`以上の元の全体 -/
def m6b_V (x : Pl k K) (m : ℤ) : AddSubgroup K where
  carrier := {h | h = 0 ∨ m ≤ ord x h}
  zero_mem' := Or.inl rfl
  neg_mem' := by
    rintro a (h | h)
    · exact Or.inl (by simp [h])
    · exact Or.inr (by rwa [m6b_ord_neg])
  add_mem' := by
    intro a b ha hb
    by_cases a0 : a = 0
    · simpa [a0] using hb
    by_cases b0 : b = 0
    · simpa [b0] using ha
    by_cases c0 : a + b = 0
    · exact Or.inl c0
    have ha' := ha.resolve_left a0
    have hb' := hb.resolve_left b0
    refine Or.inr ?_
    rcases le_total (ord x a) (ord x b) with h | h
    · exact ha'.trans (m6b_ord_add x a0 b0 c0 h)
    · rw [add_comm] at c0 ⊢
      exact hb'.trans (m6b_ord_add x b0 a0 c0 h)

lemma m6b_V_mono {x : Pl k K} {m m' : ℤ} (hm : m' ≤ m) {h : K} (hh : h ∈ m6b_V x m) :
    h ∈ m6b_V x m' := hh.imp_right hm.trans

lemma m6b_V_mul {x : Pl k K} {m m' : ℤ} {a b : K} (ha : a ∈ m6b_V x m) (hb : b ∈ m6b_V x m') :
    a * b ∈ m6b_V x (m + m') := by
  by_cases a0 : a = 0
  · exact Or.inl (by simp [a0])
  by_cases b0 : b = 0
  · exact Or.inl (by simp [b0])
  refine Or.inr ?_
  rw [(isOrd x).mul a b a0 b0]
  exact add_le_add (ha.resolve_left a0) (hb.resolve_left b0)

lemma m6b_V_const (x : Pl k K) (c : k) : algebraMap k K c ∈ m6b_V x 0 :=
  Or.inr (m6b_ord_const x c).ge

lemma m6b_V_pow {x : Pl k K} {m : ℤ} {a : K} (ha : a ∈ m6b_V x m) (j : ℕ) :
    a ^ j ∈ m6b_V x (j * m) := by
  induction j with
  | zero => simpa using m6b_V_const (K := K) x 1
  | succ j ih =>
    rw [pow_succ]
    exact m6b_V_mono (by push_cast; linarith) (m6b_V_mul ih ha)

lemma m6b_V_map {x : Pl k K} {m : ℤ} {g : L} (hg : g ∈ m6b_V (restr L x) m) :
    algebraMap L K g ∈ m6b_V x (ram L x * m) := by
  by_cases g0 : g = 0
  · exact Or.inl (by simp [g0])
  refine Or.inr ?_
  rw [ord_algebraMap]
  exact mul_le_mul_of_nonneg_left (hg.resolve_left g0) (by positivity)

/-- 定数での値がすべて位数`m`以上なら、係数も位数`m`以上 -/
lemma m6b_coeff (Q : Pl k K) (m : ℤ) (p : K[X])
    (h : ∀ c : k, p.eval (algebraMap k K c) ∈ m6b_V Q m) (j : ℕ) : p.coeff j ∈ m6b_V Q m := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq k (p.natDegree + 1)
  have hv : Set.InjOn (algebraMap k K) (s : Set k) := (algebraMap k K).injective.injOn
  have hp := Lagrange.eq_interpolate (f := p) hv
    (degree_le_natDegree.trans_lt (by rw [hs]; exact_mod_cast Nat.lt_succ_self _))
  rw [hp, Lagrange.interpolate_apply, finsetSum_coeff]
  refine sum_mem fun c _ => ?_
  have hb : Lagrange.basis s (algebraMap k K) c = (Lagrange.basis s id c).map (algebraMap k K) := by
    simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod]
  rw [coeff_C_mul, hb, coeff_map]
  simpa using m6b_V_mul (h c) (m6b_V_const (K := K) Q _)

/-- 特性多項式 -/
lemma m6b_char (s : K) : ∃ p : L[X], p.natDegree ≤ Module.finrank L K ∧
    ∀ c : L, p.eval c = Algebra.norm L (algebraMap L K c - s) := by
  refine ⟨(Algebra.lmul L K s).charpoly, (LinearMap.charpoly_natDegree _).le, fun c => ?_⟩
  rw [LinearMap.eval_charpoly, Algebra.norm_apply]
  congr 1
  ext z
  simp [Algebra.smul_def]

/-! ### 場所にわたる和 -/

lemma m6b_fubini {α β M : Type*} [AddCommMonoid M] (r : α → β) (f : α → M)
    (hf : f.support.Finite) : ∑ᶠ b, ∑ᶠ (a) (_ : r a = b), f a = ∑ᶠ a, f a := by
  have inner : ∀ b, ∑ᶠ (a) (_ : r a = b), f a = ∑ a ∈ hf.toFinset with r a = b, f a := fun b =>
    finsum_mem_eq_sum_of_inter_support_eq f (s := {a | r a = b}) (by ext a; simp; tauto)
  simp_rw [inner]
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset.image r),
    finsum_eq_sum_of_support_subset (s := hf.toFinset) f (by simp)]
  · exact Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem r ha) f
  · intro b hb
    obtain ⟨a, ha, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 hb)
    rw [Finset.mem_filter] at ha
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, ha⟩)

lemma m6b_fiber_supp {M : Type*} [AddCommGroup M] (g : Pl k L → M) (hg : g.support.Finite) :
    (fun x : Pl k K => ram L x • g (restr L x)).support.Finite := by
  refine (hg.preimage' (f := restr L) fun Q _ => finite_fiber (K := K) Q).subset fun x hx => ?_
  exact fun h => hx (by simp [h])

/-- 制限で決まる値の和は、拡大次数倍になる -/
lemma m6b_fiber {M : Type*} [AddCommGroup M] (g : Pl k L → M) (hg : g.support.Finite) :
    ∑ᶠ x : Pl k K, ram L x • g (restr L x) = Module.finrank L K • ∑ᶠ Q, g Q := by
  rw [← m6b_fubini (restr L) _ (m6b_fiber_supp g hg), ← nsmulAddMonoidHom_apply,
    AddMonoidHom.map_finsum _ hg]
  refine finsum_congr fun Q => ?_
  rw [nsmulAddMonoidHom_apply, ← sum_ram (K := K) Q]
  have e1 := finsum_mem_eq_finite_toFinset_sum (fun x => ram L x • g (restr L x))
    (finite_fiber (K := K) Q)
  have e2 := finsum_mem_eq_finite_toFinset_sum (fun x => ram L x) (finite_fiber (K := K) Q)
  refine e1.trans ?_
  refine Eq.trans ?_ (congrArg (· • g Q) e2.symm)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Set.Finite.mem_toFinset _).1 hx]

lemma m6b_surj (Q : Pl k L) : ∃ x : Pl k K, restr L x = Q := by
  by_contra! h
  have h1 := sum_ram (K := K) Q
  have h2 : Module.finrank L K ≠ 0 := Module.finrank_pos.ne'
  apply h2
  rw [← h1]
  simp [h]

/-- 主因子の和が0であることからの個数の評価 -/
lemma m6b_count (R : K) (hR : R ≠ 0) (F : Pl k K → ℤ) (hF : F.support.Finite)
    (hF0 : ∀ x, 0 ≤ F x) (h : ∀ x, -F x ≤ ord x R) (X : Finset (Pl k K))
    (hX : ∀ x ∈ X, 1 ≤ ord x R) : (X.card : ℤ) ≤ ∑ᶠ x, F x := by
  set T := X ∪ (hF.toFinset ∪ (finite_ord R hR).toFinset) with hT
  have e1 : ∑ x ∈ T, ord x R = 0 := by
    rw [← sum_ord (k := k) R hR]
    refine (finsum_eq_sum_of_support_subset _ fun x hx => ?_).symm
    simp only [hT, Finset.coe_union, Set.Finite.coe_toFinset]
    exact Or.inr (Or.inr hx)
  have e2 : ∑ᶠ x, F x = ∑ x ∈ T, F x := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    simp only [hT, Finset.coe_union, Set.Finite.coe_toFinset]
    exact Or.inr (Or.inl hx)
  calc (X.card : ℤ) = ∑ x ∈ X, 1 := by simp
    _ ≤ ∑ x ∈ X, (ord x R + F x) :=
      Finset.sum_le_sum fun x hx => by linarith [hX x hx, hF0 x]
    _ ≤ ∑ x ∈ T, (ord x R + F x) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun x _ _ => by linarith [h x]
    _ = ∑ᶠ x, F x := by rw [Finset.sum_add_distrib, e1, e2, zero_add]

/-! ### 特性多項式を代入した関数 -/

/-- `s`の極の位数 -/
def m6b_pl (s : K) (x : Pl k K) : ℤ := max 0 (-ord x s)

omit [CharZero k] [IsAlgClosed k] [FF k K] in
lemma m6b_pl_nonneg (s : K) (x : Pl k K) : 0 ≤ m6b_pl s x := le_max_left _ _

lemma m6b_pl_supp (s : K) (hs : s ≠ 0) : (m6b_pl (k := k) s).support.Finite := by
  refine (finite_ord s hs).subset fun x hx h => hx ?_
  simp [m6b_pl, h]

lemma m6b_V_pl (s : K) (x : Pl k K) : s ∈ m6b_V x (-m6b_pl s x) :=
  Or.inr (by have := le_max_right 0 (-ord x s); unfold m6b_pl; omega)

/-- `Q`の上での`s`の極の位数の和 -/
def m6b_mm (s : K) (Q : Pl k L) : ℤ := ∑ᶠ (x : Pl k K) (_ : restr L x = Q), m6b_pl s x

lemma m6b_fib (Q : Pl k L) (f : Pl k K → ℤ) : ∑ᶠ (x : Pl k K) (_ : restr L x = Q), f x =
    ∑ x ∈ (finite_fiber (K := K) Q).toFinset, f x :=
  finsum_mem_eq_finite_toFinset_sum f (finite_fiber (K := K) Q)

lemma m6b_mm_nonneg (s : K) (Q : Pl k L) : 0 ≤ m6b_mm s Q := by
  rw [m6b_mm, m6b_fib]
  exact Finset.sum_nonneg fun x _ => m6b_pl_nonneg s x

lemma m6b_mm_eq_zero (s : K) (Q : Pl k L) (h : ∀ w : Pl k K, restr L w = Q → 0 ≤ ord w s) :
    m6b_mm s Q = 0 := by
  rw [m6b_mm, m6b_fib]
  refine Finset.sum_eq_zero fun x hx => ?_
  have := h x ((finite_fiber (K := K) Q).mem_toFinset.1 hx)
  simp [m6b_pl, this]

lemma m6b_norm_ge (s : K) (hs : ∀ c : k, algebraMap k K c - s ≠ 0) (c : k) (Q : Pl k L) :
    Algebra.norm L (algebraMap k K c - s) ∈ m6b_V Q (-m6b_mm s Q) := by
  refine Or.inr ?_
  rw [ord_norm Q _ (hs c), m6b_mm, m6b_fib, m6b_fib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : algebraMap k K c - s ∈ m6b_V x (-m6b_pl s x) :=
    sub_mem (m6b_V_mono (by have := m6b_pl_nonneg s x; omega) (m6b_V_const x c)) (m6b_V_pl s x)
  exact h1.resolve_left (hs c)

lemma m6b_norm_pos (s : K) (hs : ∀ c : k, algebraMap k K c - s ≠ 0) (c : k) (Q : Pl k L)
    (h : ∀ w : Pl k K, restr L w = Q → 0 ≤ ord w s) (z : Pl k K) (hz : restr L z = Q)
    (hc : s - algebraMap k K c ∈ m6b_V z 1) :
    Algebra.norm L (algebraMap k K c - s) ∈ m6b_V Q 1 := by
  refine Or.inr ?_
  have h0 : ∀ w : Pl k K, restr L w = Q → 0 ≤ ord w (algebraMap k K c - s) := fun w hw =>
    (sub_mem (m6b_V_const w c) (show s ∈ m6b_V w 0 from Or.inr (h w hw))).resolve_left (hs c)
  have h1 : 1 ≤ ord z (algebraMap k K c - s) := by
    have := neg_mem hc
    rw [neg_sub] at this
    exact this.resolve_left (hs c)
  rw [ord_norm Q _ (hs c), m6b_fib]
  refine h1.trans (Finset.single_le_sum (f := fun w => ord w (algebraMap k K c - s))
    (fun w hw => h0 w ((finite_fiber (K := K) Q).mem_toFinset.1 hw))
    ((finite_fiber (K := K) Q).mem_toFinset.2 hz))

/-- 係数を`i`で写し、`s`を代入した元 -/
def m6b_R (p : L[X]) (i : L →ₐ[k] L) (s : K) : K :=
  ∑ j ∈ Finset.range (p.natDegree + 1), algebraMap L K (i (p.coeff j)) * s ^ j

lemma m6b_V_i {i : L →ₐ[k] L} {x : Pl k K} {Q : Pl k L}
    (hQ : ∀ g, ord (restr L x) (i g) = ord Q g) {m : ℤ} {g : L} (hg : g ∈ m6b_V Q m) :
    algebraMap L K (i g) ∈ m6b_V x (ram L x * m) := by
  refine m6b_V_map ?_
  rcases hg with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by rwa [hQ])

lemma m6b_R_low (p : L[X]) (i : L →ₐ[k] L) (s : K) (x : Pl k K) (Q : Pl k L)
    (hQ : ∀ g, ord (restr L x) (i g) = ord Q g) (m : ℤ) (hp : ∀ j, p.coeff j ∈ m6b_V Q (-m))
    (n : ℕ) (hn : p.natDegree ≤ n) :
    m6b_R p i s ∈ m6b_V x (-(ram L x * m + n * m6b_pl s x)) := by
  refine sum_mem fun j hj => ?_
  refine m6b_V_mono ?_ (m6b_V_mul (m6b_V_i hQ (hp j)) (m6b_V_pow (m6b_V_pl s x) j))
  have h1 : (j : ℤ) ≤ n := by have := Finset.mem_range.1 hj; omega
  have h2 := mul_le_mul_of_nonneg_right h1 (m6b_pl_nonneg s x)
  linarith

lemma m6b_pow_sub {x : Pl k K} {s : K} {a : k} (ha : s - algebraMap k K a ∈ m6b_V x 1) (j : ℕ) :
    s ^ j - algebraMap k K a ^ j ∈ m6b_V x 1 := by
  have hs : s ∈ m6b_V x 0 := by
    have := add_mem (m6b_V_mono zero_le_one ha) (m6b_V_const x a)
    rwa [sub_add_cancel] at this
  induction j with
  | zero => simp [zero_mem]
  | succ j ih =>
    have e : s ^ (j + 1) - algebraMap k K a ^ (j + 1) =
        (s ^ j - algebraMap k K a ^ j) * s + algebraMap k K a ^ j * (s - algebraMap k K a) := by
      ring
    rw [e]
    refine add_mem (by simpa using m6b_V_mul ih hs) ?_
    rw [← map_pow]
    simpa using m6b_V_mul (m6b_V_const x (a ^ j)) ha

lemma m6b_R_cong (p : L[X]) (i : L →ₐ[k] L) (s : K) (x : Pl k K) (Q : Pl k L)
    (hQ : ∀ g, ord (restr L x) (i g) = ord Q g) (hp : ∀ j, p.coeff j ∈ m6b_V Q 0)
    (a : k) (ha : s - algebraMap k K a ∈ m6b_V x 1) :
    m6b_R p i s - algebraMap L K (i (p.eval (algebraMap k L a))) ∈ m6b_V x 1 := by
  rw [m6b_R, eval_eq_sum_range, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
    ← mul_sub]
  simpa using m6b_V_mul (m6b_V_i hQ (hp j)) (m6b_pow_sub ha j)

/-- 平行移動した特性多項式の零点の個数の評価 -/
theorem m6b_bound (s : K) (hs : ∀ c : k, algebraMap k K c - s ≠ 0) (i : L →ₐ[k] L)
    (τ : Pl k L → Pl k L) (hτb : Function.Bijective τ) (hτ : ∀ Q g, ord Q (i g) = ord (τ Q) g)
    (X : Finset (Pl k K))
    (hX : ∀ x ∈ X, ∃ z, restr L z = τ (restr L x) ∧
      (∀ w : Pl k K, restr L w = restr L z → 0 ≤ ord w s) ∧
      ∃ a : k, s - algebraMap k K a ∈ m6b_V x 1 ∧ s - algebraMap k K a ∈ m6b_V z 1)
    (x₀ : Pl k K) (a₀ : k) (h₀ : s - algebraMap k K a₀ ∈ m6b_V x₀ 1)
    (h₀' : ∀ w : Pl k K, restr L w = τ (restr L x₀) → 0 ≤ ord w s)
    (h₀'' : ord (τ (restr L x₀)) (Algebra.norm L (algebraMap k K a₀ - s)) = 0) :
    (X.card : ℤ) ≤ 2 * (Module.finrank L K * ∑ᶠ x : Pl k K, m6b_pl s x) := by
  obtain ⟨p, hp1, hp2⟩ := m6b_char (L := L) s
  have hev : ∀ c : k, p.eval (algebraMap k L c) = Algebra.norm L (algebraMap k K c - s) :=
    fun c => by rw [hp2, ← IsScalarTower.algebraMap_apply]
  have hco : ∀ Q j, p.coeff j ∈ m6b_V Q (-m6b_mm s Q) := fun Q j =>
    m6b_coeff Q _ p (fun c => by rw [hev]; exact m6b_norm_ge s hs c Q) j
  have hco0 : ∀ Q : Pl k L, (∀ w : Pl k K, restr L w = Q → 0 ≤ ord w s) →
      ∀ j, p.coeff j ∈ m6b_V Q 0 := fun Q hQ j => by
    have := hco Q j
    rwa [m6b_mm_eq_zero s Q hQ, neg_zero] at this
  have hR : m6b_R p i s ≠ 0 := by
    intro h0
    have h1 := neg_mem (m6b_R_cong p i s x₀ _ (hτ _) (hco0 _ h₀') a₀ h₀)
    rw [h0, zero_sub, neg_neg, hev] at h1
    rcases h1 with h1 | h1
    · rw [map_eq_zero, map_eq_zero, Algebra.norm_eq_zero_iff] at h1
      exact hs _ h1
    · rw [ord_algebraMap, hτ, h₀''] at h1
      omega
  have hs0 : s ≠ 0 := fun h => hs 0 (by simp [h])
  have hpl := m6b_pl_supp (k := k) s hs0
  have hmm : (m6b_mm (k := k) (L := L) s).support.Finite := by
    refine (hpl.image (restr L)).subset fun Q hQ => ?_
    by_contra hc
    refine hQ (finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_)
    by_contra h
    exact hc ⟨x, h, hx⟩
  have hmt : (fun Q : Pl k L => m6b_mm s (τ Q)).support.Finite :=
    hmm.preimage hτb.injective.injOn
  have hf1 := m6b_fiber_supp (K := K) _ hmt
  have hf2 : (fun x : Pl k K => (Module.finrank L K : ℤ) * m6b_pl s x).support.Finite :=
    hpl.subset fun x hx h => hx (by simp [h])
  have hsum : ∑ᶠ x : Pl k K, (ram L x • m6b_mm s (τ (restr L x)) +
      (Module.finrank L K : ℤ) * m6b_pl s x) =
      2 * (Module.finrank L K * ∑ᶠ x : Pl k K, m6b_pl s x) := by
    rw [finsum_add_distrib hf1 hf2, m6b_fiber _ hmt, finsum_comp (g := m6b_mm s) τ hτb,
      ← mul_finsum]
    rw [show ∑ᶠ Q : Pl k L, m6b_mm s Q = ∑ᶠ x : Pl k K, m6b_pl s x from
      m6b_fubini (restr L) _ hpl, nsmul_eq_mul]
    ring
  rw [← hsum]
  refine m6b_count (m6b_R p i s) hR _ ((hf1.union hf2).subset (Function.support_add _ _)) ?_ ?_ X ?_
  · intro x
    have h1 := m6b_mm_nonneg s (τ (restr L x))
    have h2 := m6b_pl_nonneg s x
    positivity
  · intro x
    rw [nsmul_eq_mul]
    exact (m6b_R_low p i s x _ (hτ _) _ (hco _) _ hp1).resolve_left hR
  · intro x hx
    obtain ⟨z, hz, hw, a, hax, haz⟩ := hX x hx
    have h1 := m6b_R_cong p i s x _ (hτ _) (hco0 _ (hz ▸ hw)) a hax
    have h2 : p.eval (algebraMap k L a) ∈ m6b_V (τ (restr L x)) 1 := by
      rw [hev]
      exact m6b_norm_pos s hs a _ (hz ▸ hw) z hz haz
    have h3 := m6b_V_i (hτ (restr L x)) h2
    have h4 := add_mem h1 (m6b_V_mono (by have := ram_pos (L := L) x; omega) h3)
    rw [sub_add_cancel] at h4
    exact h4.resolve_left hR

/-! ### 点による平行移動と座標 -/

lemma m6b_transport {M : Type} [Field M] [Algebra k M] [Algebra R M] [IsScalarTower R k M]
    [FF k M] (i : L →ₐ[k] M) (hi : Function.Surjective i) (γ : Pt W L) (Q : Pl k M) :
    ∃ Q' : Pl k L, (∀ g, ord Q (i g) = ord Q' g) ∧ sp W Q (mp W k i γ) = sp W Q' γ := by
  let _ : Algebra L M := i.toRingHom.toAlgebra
  have _ : IsScalarTower k L M := .of_algebraMap_eq fun c => (i.commutes c).symm
  have _ : FiniteDimensional L M := Module.Finite.of_surjective (Algebra.linearMap L M) hi
  have hr : (ram L Q : ℤ) = 1 := by
    obtain ⟨u, -, hu⟩ := (isOrd Q).unif
    obtain ⟨g, rfl⟩ := hi u
    have h1 : ord Q (i g) = ram L Q * ord (restr L Q) g := ord_algebraMap Q g
    rw [hu] at h1
    exact Int.eq_one_of_mul_eq_one_right (by positivity) h1.symm
  refine ⟨restr L Q, fun g => ?_, ?_⟩
  · have h1 : ord Q (i g) = ram L Q * ord (restr L Q) g := ord_algebraMap Q g
    rw [h1, hr, one_mul]
  · exact sp_restr W γ Q

lemma m6b_gen_ne {γ : Pt W L} (hγ : EllField (k := k) W L γ) : γ ∉ (cst k L W).range := by
  rintro ⟨P, hP⟩
  obtain ⟨Q, hQ⟩ := hγ.bij.surjective 0
  have h1 : P = 0 := by
    rw [← (isSp W Q).const P, hP]
    exact hQ
  have h2 := hγ.xpole Q hQ
  rw [← hP, h1, map_zero] at h2
  have h3 : xc W (0 : Pt W L) = 0 := rfl
  rw [h3, (isOrd Q).zero] at h2
  omega

omit [CharZero k] [IsAlgClosed k] [FF k L] [W.IsElliptic] in
lemma m6b_mp_cst (i : L →ₐ[k] L) (T : Pt W k) : mp W k i (cst k L W T) = cst k L W T := by
  rw [cst, mp, mp, WeierstrassCurve.Affine.Point.map_map]
  congr 2
  exact Subsingleton.elim _ _

/-- 点`T`による平行移動 -/
lemma m6b_translate {γ : Pt W L} (hγ : EllField (k := k) W L γ) (T : Pt W k) :
    ∃ (i : L →ₐ[k] L) (τ : Pl k L → Pl k L), Function.Bijective τ ∧
      (∀ Q g, ord Q (i g) = ord (τ Q) g) ∧ ∀ Q, sp W (τ Q) γ = sp W Q γ + T := by
  have key : ∀ T : Pt W k, ∃ i : L →ₐ[k] L, mp W k i γ = γ + cst k L W T := fun T => by
    obtain ⟨i, hi, -⟩ := hγ.lift L (γ + cst k L W T) fun h => m6b_gen_ne W hγ <| by
      simpa using sub_mem h (⟨T, rfl⟩ : cst k L W T ∈ (cst k L W).range)
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := key T
  obtain ⟨j, hj⟩ := key (-T)
  have hij : i.comp j = AlgHom.id k L := by
    refine hγ.uniq L _ _ ?_
    have h1 : mp W k (i.comp j) γ = mp W k i (mp W k j γ) :=
      (WeierstrassCurve.Affine.Point.map_map j i γ).symm
    have h2 : mp W k (AlgHom.id k L) γ = γ := by
      cases γ <;> rfl
    rw [h1, h2, hj, map_add, hi, m6b_mp_cst, map_neg]
    abel
  have hs : Function.Surjective i := fun g => ⟨j g, DFunLike.congr_fun hij g⟩
  choose τ hτ hτ' using m6b_transport (k := k) W i hs γ
  have hT : ∀ Q, sp W (τ Q) γ = sp W Q γ + T := fun Q => by
    rw [← hτ', hi, map_add, (isSp W Q).const]
  refine ⟨i, τ, ⟨fun Q Q' h => ?_, fun Q => ?_⟩, hτ, hT⟩
  · refine hγ.bij.injective ?_
    have h1 := hT Q
    rw [h, hT Q'] at h1
    exact (add_right_cancel h1).symm
  · obtain ⟨Q', hQ'⟩ := hγ.bij.surjective (sp W Q γ - T)
    refine ⟨Q', hγ.bij.injective ?_⟩
    have h1 := hT Q'
    simp only at hQ' ⊢
    rw [h1, hQ', sub_add_cancel]

omit [Algebra R K] [IsScalarTower R k K] in
/-- 座標関数 -/
lemma m6b_coord {γ : Pt W L} (hγ : EllField (k := k) W L γ) : ∃ s : K,
    (∀ x : Pl k K, sp W (restr L x) γ = 0 → ord x s = ram L x * (-2)) ∧
    ∀ x y : Pl k K, sp W (restr L x) γ = sp W (restr L y) γ → sp W (restr L x) γ ≠ 0 →
      ∃ a : k, s - algebraMap k K a ∈ m6b_V x 1 ∧ s - algebraMap k K a ∈ m6b_V y 1 := by
  refine ⟨algebraMap L K (xc W γ), fun x hx => by rw [ord_algebraMap, hγ.xpole _ hx], ?_⟩
  have key : ∀ x : Pl k K, sp W (restr L x) γ ≠ 0 → algebraMap L K (xc W γ) -
      algebraMap k K (xc W (sp W (restr L x) γ)) ∈ m6b_V x 1 := fun x hx => by
    have hs := isSp W (restr L x)
    have h1 : xc W γ - algebraMap k L (xc W (sp W (restr L x) γ)) ∈ m6b_V (restr L x) 1 := by
      generalize sp W (restr L x) = s at hs hx
      cases γ with
      | zero => exact absurd (map_zero s) hx
      | some X Y h =>
        have hX : X ∈ (restr L x).O := by
          by_contra hX
          exact hx (hs.pole X Y h hX)
        obtain ⟨-, a, b, h', e, h2, -⟩ := hs.reg X Y h hX
        rw [e]
        rcases h2 with h2 | h2
        · exact Or.inl (sub_eq_zero.2 h2)
        · exact Or.inr h2
    have h2 := m6b_V_map h1
    rw [map_sub, ← IsScalarTower.algebraMap_apply] at h2
    exact m6b_V_mono (by have := ram_pos (L := L) x; omega) h2
  exact fun x y h hx => ⟨_, key x hx, h ▸ key y (h ▸ hx)⟩

/-! ### 引き戻しの和 -/

lemma m6b_single {γ : Pt W L} (hγ : EllField (k := k) W L γ) (P : Pt W k) {M : Type*}
    [AddCommMonoid M] (c : M) :
    ∑ᶠ Q : Pl k L, (if sp W Q γ = P then c else 0) = c := by
  obtain ⟨Q, hQ⟩ := hγ.bij.surjective P
  simp only at hQ
  rw [finsum_eq_single _ Q, if_pos hQ]
  exact fun Q' h => if_neg fun h' => h (hγ.bij.injective (h'.trans hQ.symm))

lemma m6b_single_supp {γ : Pt W L} (hγ : EllField (k := k) W L γ) (P : Pt W k) {M : Type*}
    [AddCommMonoid M] (c : M) :
    (fun Q : Pl k L => if sp W Q γ = P then c else 0).support.Finite := by
  obtain ⟨Q, hQ⟩ := hγ.bij.surjective P
  refine (Set.finite_singleton Q).subset fun Q' h => ?_
  by_contra h1
  exact h (if_neg fun h' => h1 (hγ.bij.injective (h'.trans hQ.symm)))

omit [Algebra R K] [IsScalarTower R k K] in
lemma m6b_pull_deg {γ : Pt W L} (hγ : EllField (k := k) W L γ) (P : Pt W k) :
    ∑ᶠ x : Pl k K, pull W γ P x = 0 := by
  have h := m6b_fiber (K := K) (fun Q : Pl k L => (if sp W Q γ = P then (1 : ℤ) else 0) -
    if sp W Q γ = 0 then 1 else 0)
    (((m6b_single_supp W hγ P (1 : ℤ)).union (m6b_single_supp W hγ 0 (1 : ℤ))).subset
      (Function.support_sub _ _))
  rw [finsum_sub_distrib (m6b_single_supp W hγ P (1 : ℤ)) (m6b_single_supp W hγ 0 (1 : ℤ)),
    m6b_single W hγ, m6b_single W hγ, sub_self, smul_zero] at h
  rw [← h]
  exact finsum_congr fun x => by rw [pull, nsmul_eq_mul]

lemma m6b_pull_sp {γ : Pt W L} (hγ : EllField (k := k) W L γ) (P : Pt W k) :
    ∑ᶠ x : Pl k K, pull W γ P x • sp W x (mp W k (IsScalarTower.toAlgHom k L K) γ) =
      Module.finrank L K • P := by
  have h := m6b_fiber (K := K) _ (m6b_single_supp W hγ P P)
  rw [m6b_single W hγ] at h
  rw [← h]
  refine finsum_congr fun x => ?_
  rw [sp_restr, pull, mul_smul, natCast_zsmul]
  congr 1
  by_cases h2 : sp W (restr L x) γ = 0
  · by_cases h1 : P = 0 <;> simp [h1, h2, eq_comm]
  · by_cases h1 : sp W (restr L x) γ = P
    · rw [if_pos h1, if_neg h2, if_pos h1, sub_zero, one_smul, h1]
    · rw [if_neg h1, if_neg h2, if_neg h1, sub_zero, zero_smul]

/-! ### 主因子の計算 -/

omit [CharZero k] [IsAlgClosed k] [FF k K] in
lemma m6b_prin_congr {D D' : Pl k K → ℤ} (h : Prin D) (e : ∀ x, D x = D' x) : Prin D' :=
  (funext e : D = D') ▸ h

lemma m6b_prin_zero : Prin fun _ : Pl k K => 0 :=
  ⟨1, one_ne_zero, fun x => (m6b_ord_one x).symm⟩

lemma m6b_prin_add {D D' : Pl k K → ℤ} (h : Prin D) (h' : Prin D') :
    Prin fun x => D x + D' x := by
  obtain ⟨g, g0, hg⟩ := h
  obtain ⟨g', g0', hg'⟩ := h'
  exact ⟨g * g', mul_ne_zero g0 g0', fun x => by
    rw [(isOrd x).mul g g' g0 g0', ← hg, ← hg']⟩

lemma m6b_prin_neg {D : Pl k K → ℤ} (h : Prin D) : Prin fun x => -D x := by
  obtain ⟨g, g0, hg⟩ := h
  refine ⟨g⁻¹, inv_ne_zero g0, fun x => ?_⟩
  have h1 := (isOrd x).mul g g⁻¹ g0 (inv_ne_zero g0)
  rw [mul_inv_cancel₀ g0, m6b_ord_one] at h1
  have h2 := hg x
  change -D x = _
  omega

lemma m6b_prin_sub {D D' : Pl k K → ℤ} (h : Prin D) (h' : Prin D') :
    Prin fun x => D x - D' x :=
  m6b_prin_congr (m6b_prin_add h (m6b_prin_neg h')) fun _ => (sub_eq_add_neg _ _).symm

omit [Algebra R K] [IsScalarTower R k K] in
lemma m6b_pull_zero (γ : Pt W L) (x : Pl k K) : pull W γ 0 x = 0 := by simp [pull]

lemma m6b_pull_neg {γ : Pt W L} (hγ : EllField (k := k) W L γ) (P : Pt W k) :
    Prin fun x : Pl k K => pull W γ P x + pull W γ (-P) x :=
  m6b_prin_congr (pull_add W hγ P (-P)) fun x => by
    rw [add_neg_cancel, m6b_pull_zero, sub_zero]

lemma m6b_pull_sub {γ : Pt W L} (hγ : EllField (k := k) W L γ) (P P' : Pt W k) :
    Prin fun x : Pl k K => pull W γ P x - pull W γ P' x - pull W γ (P - P') x :=
  m6b_prin_congr (m6b_prin_neg (pull_add W hγ (P - P') P')) fun x => by
    rw [sub_add_cancel]; ring

variable (K) in
/-- 引き戻しが主因子になる点の群 -/
def m6b_A {γ : Pt W L} (hγ : EllField (k := k) W L γ) : AddSubgroup (Pt W k) where
  carrier := {P | Prin (pull (K := K) W γ P)}
  zero_mem' := m6b_prin_congr m6b_prin_zero fun x => (m6b_pull_zero W γ x).symm
  add_mem' := fun {P P'} h h' =>
    m6b_prin_congr (m6b_prin_sub (m6b_prin_add h h') (pull_add W hγ P P')) fun x => by ring
  neg_mem' := fun {P} h =>
    m6b_prin_congr (m6b_prin_sub (m6b_pull_neg W hγ P) h) fun x => by ring

lemma m6b_A_tors {γ : Pt W L} (hγ : EllField (k := k) W L γ) {P : Pt W k}
    (h : P ∈ m6b_A K W hγ) : Module.finrank L K • P = 0 := by
  rw [← m6b_pull_sp W hγ]
  exact sum_prin W _ _ h

omit [CharZero k] [IsAlgClosed k] [W.IsElliptic] in
lemma m6b_tors_fin (hc : ∀ n : ℕ, 0 < n → Nat.card {P : Pt W k // n • P = 0} = n ^ 2)
    (m : ℕ) (hm : 0 < m) (c : Pt W k) : {P : Pt W k | m • P = c}.Finite := by
  have h0 : {P : Pt W k | m • P = 0}.Finite :=
    Nat.finite_of_card_ne_zero (α := {P : Pt W k // m • P = 0}) (by rw [hc m hm]; positivity)
  rcases Set.eq_empty_or_nonempty {P : Pt W k | m • P = c} with h | ⟨P₀, h⟩
  · rw [h]; exact Set.finite_empty
  · refine (h0.image (· + P₀)).subset fun P hP => ⟨P - P₀, ?_, sub_add_cancel _ _⟩
    simp only [Set.mem_ofPred_eq] at h hP ⊢
    rw [smul_sub, h, hP, sub_self]

/-- 主因子になる点の群の位数は拡大次数の半分以下 -/
lemma m6b_card_A {f : k[X]} {t y : K} (H : Hyp f t y) {γ : Pt W L}
    (hγ : EllField (k := k) W L γ)
    (hc : ∀ n : ℕ, 0 < n → Nat.card {P : Pt W k // n • P = 0} = n ^ 2) :
    Finite (m6b_A K W hγ) ∧ 2 * Nat.card (m6b_A K W hγ) ≤ Module.finrank L K := by
  have h0 := m6b_tors_fin W hc (Module.finrank L K) Module.finrank_pos 0
  have hs : (m6b_A K W hγ : Set (Pt W k)) ⊆ {P | Module.finrank L K • P = 0} := by
    intro P hP
    exact m6b_A_tors W hγ hP
  have hfin : Finite (m6b_A K W hγ) := (h0.subset hs).to_subtype
  refine ⟨hfin, ?_⟩
  obtain ⟨⟨j, hj⟩, h2⟩ := kummer (K := K) (fun Q : Pl k L => sp W Q γ) hγ.bij
    (fun P P' => by
      obtain ⟨g, g0, hg⟩ := hγ.line P P'
      exact ⟨g, g0, fun Q => by convert hg Q⟩) hγ.abel
    (m6b_A K W hγ) fun P ⟨h, h0, e⟩ => ⟨h, h0, fun x => by rw [← e x, pull]; congr!⟩
  obtain ⟨x, hx⟩ := exists_ramified H L hγ.deriv
  have hn : 0 < Module.finrank L K := Module.finrank_pos
  have h3 : Nat.card (m6b_A K W hγ) ≠ Module.finrank L K := fun h => by
    have := h2 h x
    omega
  have h4 : j ≠ 0 := by rintro rfl; omega
  have h5 : j ≠ 1 := by rintro rfl; omega
  have h6 : 2 ≤ j := by omega
  rw [hj, mul_comm]
  exact Nat.mul_le_mul_left _ h6

omit [CharZero k] [IsAlgClosed k] in
lemma m6b_dl_sum {M : Type*} [AddCommGroup M] (z x : Pl k K) (g : Pl k K → M) :
    ∑ᶠ p, (dl z p - dl x p) • g p = g z - g x := by
  have hs : ∀ w : Pl k K, (fun p => dl w p • g p).support.Finite := fun w =>
    (Set.finite_singleton w).subset fun p hp => by
      by_contra h
      exact hp (by simp [dl, show p ≠ w from h])
  have h1 : ∀ w : Pl k K, ∑ᶠ p, dl w p • g p = g w := fun w => by
    rw [finsum_eq_single _ w fun p hp => by simp [dl, hp]]
    simp [dl]
  simp_rw [sub_smul]
  rw [finsum_sub_distrib (hs z) (hs x), h1, h1]

omit [CharZero k] [IsAlgClosed k] [FF k K] in
lemma m6b_sum3 {M : Type*} [AddCommGroup M] {D₁ D₂ D₃ : Pl k K → ℤ} (h₁ : D₁.support.Finite)
    (h₂ : D₂.support.Finite) (h₃ : D₃.support.Finite) (g : Pl k K → M) :
    ∑ᶠ p, (D₁ p + D₂ p + D₃ p) • g p =
      ∑ᶠ p, D₁ p • g p + ∑ᶠ p, D₂ p • g p + ∑ᶠ p, D₃ p • g p := by
  have hs : ∀ D : Pl k K → ℤ, D.support.Finite → (fun p => D p • g p).support.Finite :=
    fun D hD => hD.subset fun p hp h => hp (by simp [h])
  simp_rw [add_smul]
  rw [finsum_add_distrib (((hs _ h₁).union (hs _ h₂)).subset (Function.support_add _ _)) (hs _ h₃),
    finsum_add_distrib (hs _ h₁) (hs _ h₂)]

/-- 差が`(z) - (x)`と線形同値なら、特殊化の和は両端の差になる -/
lemma m6b_eval (φ : Pt W K) (D : Pl k K → ℤ) (hD : D.support.Finite) (z x : Pl k K)
    (h : Prin fun p => D p - (dl z p - dl x p)) :
    ∑ᶠ p, D p • sp W p φ = sp W z φ - sp W x φ := by
  have h1 := sum_prin W φ _ h
  have hs : (fun p => D p • sp W p φ).support.Finite :=
    hD.subset fun p hp h => hp (by simp [h])
  have hs' : (fun p => (dl z p - dl x p) • sp W p φ).support.Finite :=
    ((Set.finite_singleton z).union (Set.finite_singleton x)).subset fun p hp => by
      by_contra h
      simp only [Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      exact hp (by simp [dl, h.1, h.2])
  simp_rw [sub_smul (D _)] at h1
  rw [finsum_sub_distrib hs hs', m6b_dl_sum] at h1
  exact sub_eq_zero.1 h1

lemma m6b_rep {f : k[X]} {t y : K} (H : Hyp f t y) (D : Pl k K → ℤ) (hD : D.support.Finite)
    (h0 : ∑ᶠ p, D p = 0) : ∃ z x : Pl k K, Prin fun p => D p - (dl z p - dl x p) := by
  obtain ⟨z, x, h, hh, e⟩ := exists_rep H (Finsupp.ofSupportFinite D hD) <| by
    rw [← h0, Finsupp.sum, finsum_eq_sum_of_support_subset D (s := hD.toFinset) (by simp)]
    exact Finset.sum_congr (by ext; simp [Finsupp.ofSupportFinite]) fun _ _ => rfl
  refine ⟨z, x, h, hh, fun p => ?_⟩
  have h1 : D p = _ := e p
  change D p - _ = _
  rw [h1]; ring

/-- 主因子でない類を`(z₁) - (z₂)`と表す`z₁`は有限個 -/
lemma m6b_rep_fin {i : Pl k K → Pl k K}
    (h3 : ∀ (z₁ x₁ z₂ x₂ : Pl k K) (h : K), h ≠ 0 → z₁ ≠ x₁ →
      (∀ p, dl z₁ p - dl x₁ p = dl z₂ p - dl x₂ p + ord p h) →
      (z₂ = z₁ ∧ x₂ = x₁) ∨ (z₂ = i x₁ ∧ x₂ = i z₁)) (D : Pl k K → ℤ) (hD : ¬ Prin D) :
    {z₁ : Pl k K | ∃ z₂, Prin fun p => D p - (dl z₁ p - dl z₂ p)}.Finite := by
  rcases Set.eq_empty_or_nonempty {z₁ : Pl k K | ∃ z₂, Prin fun p => D p - (dl z₁ p - dl z₂ p)}
    with h | ⟨z, x, hzx⟩
  · rw [h]; exact Set.finite_empty
  · refine (Set.toFinite {z, i x}).subset ?_
    rintro z₁ ⟨z₂, hz⟩
    have hne : z ≠ x := by
      rintro rfl
      exact hD (m6b_prin_congr hzx fun p => by ring)
    obtain ⟨h, h0, e⟩ := m6b_prin_sub hz hzx
    rcases h3 z x z₁ z₂ h h0 hne fun p => by rw [← e]; ring with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1

/-! ### 上からの評価と下からの評価 -/

omit [Algebra R K] [IsScalarTower R k K] in
lemma m6b_q_fin {γ : Pt W L} (hγ : EllField (k := k) W L γ) {B : Set (Pt W k)} (hB : B.Finite) :
    {x : Pl k K | sp W (restr L x) γ ∈ B}.Finite :=
  (hB.preimage (f := fun Q : Pl k L => sp W Q γ) hγ.bij.injective.injOn).preimage'
    (f := restr (K := K) L) fun Q _ => finite_fiber (K := K) Q

omit [Algebra R K] [IsScalarTower R k K] in
/-- 平行移動量`T`が有限個の例外を除くとき、対応する場所は`4nn'`個以下 -/
theorem m6b_upper {γ : Pt W L} (hγ : EllField (k := k) W L γ) {γ' : Pt W' L'}
    (hγ' : EllField (k := k) W' L' γ') (hP : ∃ P : Pt W' k, P ≠ 0) :
    ∃ B : Set (Pt W k), B.Finite ∧ ∀ T ∉ B, ∀ X : Finset (Pl k K),
      (∀ x ∈ X, ∃ z : Pl k K, sp W (restr L z) γ = sp W (restr L x) γ + T ∧
        sp W' (restr L' z) γ' = sp W' (restr L' x) γ' ∧
        ∀ w : Pl k K, sp W (restr L w) γ = sp W (restr L z) γ → sp W' (restr L' w) γ' ≠ 0) →
      X.card ≤ 4 * (Module.finrank L K * Module.finrank L' K) := by
  obtain ⟨s, hs1, hs2⟩ := m6b_coord (K := K) W' hγ'
  -- 極は`φ'`が0になる場所だけにある
  have hreg : ∀ x : Pl k K, sp W' (restr L' x) γ' ≠ 0 → 0 ≤ ord x s := fun x hx => by
    obtain ⟨a, ha, -⟩ := hs2 x x rfl hx
    have h1 := add_mem (m6b_V_mono zero_le_one ha) (m6b_V_const x a)
    rw [sub_add_cancel] at h1
    rcases h1 with h1 | h1
    · rw [h1, (isOrd x).zero]
    · exact h1
  have hs : ∀ c : k, algebraMap k K c - s ≠ 0 := fun c hc => by
    obtain ⟨Q, hQ⟩ := hγ'.bij.surjective 0
    obtain ⟨x, rfl⟩ := m6b_surj (K := K) Q
    have h1 := hs1 x hQ
    rw [← sub_eq_zero.1 hc, m6b_ord_const] at h1
    have := ram_pos (L := L') x
    omega
  have hpole : ∑ᶠ x : Pl k K, m6b_pl s x = 2 * Module.finrank L' K := by
    have h := m6b_fiber (K := K) _ (m6b_single_supp W' hγ' 0 (2 : ℤ))
    rw [m6b_single W' hγ', nsmul_eq_mul, mul_comm] at h
    rw [← h]
    refine finsum_congr fun x => ?_
    rw [m6b_pl]
    split_ifs with hx
    · rw [hs1 x hx, nsmul_eq_mul, max_eq_right (by omega)]
      · ring
    · rw [smul_zero, max_eq_left (by have := hreg x hx; omega)]
  obtain ⟨P, hP0⟩ := hP
  obtain ⟨Q₀, hQ₀⟩ := hγ'.bij.surjective P
  obtain ⟨x₀, rfl⟩ := m6b_surj (K := K) Q₀
  have hx₀ : sp W' (restr L' x₀) γ' ≠ 0 := fun h => hP0 (hQ₀.symm.trans h)
  obtain ⟨a₀, ha₀, -⟩ := hs2 x₀ x₀ rfl hx₀
  have hN : Algebra.norm L (algebraMap k K a₀ - s) ≠ 0 :=
    fun h => hs a₀ (Algebra.norm_eq_zero_iff.1 h)
  have hbad : ({Q : Pl k L | ord Q (Algebra.norm L (algebraMap k K a₀ - s)) ≠ 0} ∪
      restr L '' {w : Pl k K | sp W' (restr L' w) γ' ∈ ({0} : Set (Pt W' k))}).Finite :=
    (finite_ord _ hN).union ((m6b_q_fin W' hγ' (Set.finite_singleton 0)).image _)
  refine ⟨_, hbad.image fun Q => sp W Q γ - sp W (restr L x₀) γ, fun T hT X hX => ?_⟩
  obtain ⟨i, τ, hτb, hτ, hτT⟩ := m6b_translate W hγ T
  have hgood : τ (restr L x₀) ∉ ({Q : Pl k L | ord Q (Algebra.norm L (algebraMap k K a₀ - s)) ≠ 0} ∪
      restr L '' {w : Pl k K | sp W' (restr L' w) γ' ∈ ({0} : Set (Pt W' k))}) := fun h =>
    hT ⟨_, h, by simp only [hτT]; abel⟩
  rw [Set.mem_union, not_or] at hgood
  have key := m6b_bound s hs i τ hτb hτ X ?_ x₀ a₀ ha₀
    (fun w hw => hreg w fun h => hgood.2 ⟨w, h, hw⟩) (not_not.1 hgood.1)
  · rw [hpole] at key
    have : (X.card : ℤ) ≤ (4 * (Module.finrank L K * Module.finrank L' K) : ℕ) := by
      push_cast; linarith
    exact_mod_cast this
  · intro x hx
    obtain ⟨z, h1, h2, h3⟩ := hX x hx
    refine ⟨z, hγ.bij.injective (h1.trans (hτT _).symm), fun w hw => hreg w (h3 w (by rw [hw])), ?_⟩
    exact hs2 x z h2.symm (h2 ▸ h3 z rfl)

omit [CharZero k] [IsAlgClosed k] [W.IsElliptic] in
/-- ねじれ点は無限個あるので、`n`倍が有限集合を避けるねじれ点がある -/
lemma m6b_exists_S (hc : ∀ n : ℕ, 0 < n → Nat.card {P : Pt W k // n • P = 0} = n ^ 2)
    (n : ℕ) (hn : 0 < n) {B : Set (Pt W k)} (hB : B.Finite) :
    ∃ S : Pt W k, IsOfFinAddOrder S ∧ n • S ∉ B := by
  by_contra! h
  have hF : {S : Pt W k | n • S ∈ B}.Finite :=
    hB.preimage' (f := fun S : Pt W k => n • S) fun c _ => m6b_tors_fin W hc n hn c
  set N := {S : Pt W k | n • S ∈ B}.ncard + 1 with hN
  have h1 : {P : Pt W k | N • P = 0} ⊆ {S : Pt W k | n • S ∈ B} := fun P hP =>
    h P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.succ_pos _, hP⟩)
  have h2 := Set.ncard_le_ncard h1 hF
  have h3 : {P : Pt W k | N • P = 0}.ncard = N ^ 2 := hc N (Nat.succ_pos _)
  rw [h3] at h2
  have h4 : N * 1 ≤ N * N := Nat.mul_le_mul_left _ (Nat.succ_pos _)
  rw [sq] at h2
  omega

/-- 同じ値になる組が`A × A'`の差しか持たないときの像の個数の評価 -/
lemma m6b_comb {G G' α : Type*} [AddCommGroup G] [AddCommGroup G'] (T : Finset (G × G'))
    (A : AddSubgroup G) (A' : AddSubgroup G') [Finite A] [Finite A'] (Φ : (G × G') × Bool → α)
    (hfib : ∀ e e', e.1 ∈ T → e'.1 ∈ T → Φ e = Φ e' → e.1.1 - e'.1.1 ∈ A ∧ e.1.2 - e'.1.2 ∈ A')
    (hne : ∀ d ∈ T, Φ (d, true) ≠ Φ (d, false)) :
    2 * T.card ≤ Nat.card A * Nat.card A' * ((T ×ˢ Finset.univ).image Φ).card := by
  have hAf : (A : Set G).Finite := Set.toFinite _
  have hAf' : (A' : Set G').Finite := Set.toFinite _
  have hcA : Nat.card A = hAf.toFinset.card := Nat.card_eq_card_finite_toFinset hAf
  have hcA' : Nat.card A' = hAf'.toFinset.card := Nat.card_eq_card_finite_toFinset hAf'
  have hcT : (T ×ˢ (Finset.univ : Finset Bool)).card = 2 * T.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  rw [← hcT, hcA, hcA', ← Finset.card_product]
  refine Finset.card_le_mul_card_image _ _ fun x hx => ?_
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 hx
  have he₀' := (Finset.mem_product.1 he₀).1
  refine Finset.card_le_card_of_injOn (fun e => (e.1.1 - e₀.1.1, e.1.2 - e₀.1.2)) ?_ ?_
  · intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
    have h5 := hfib e e₀ (Finset.mem_product.1 he1).1 he₀' he2
    exact Finset.mem_product.2 ⟨hAf.mem_toFinset.2 h5.1, hAf'.mem_toFinset.2 h5.2⟩
  · rintro ⟨⟨P, P'⟩, b⟩ he ⟨⟨Q, Q'⟩, b'⟩ he' h
    obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
    obtain ⟨-, he2'⟩ := Finset.mem_filter.1 he'
    simp only [Prod.mk.injEq, sub_left_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    have h5 := hne _ (Finset.mem_product.1 he1).1
    have h6 := he2.trans he2'.symm
    cases b <;> cases b'
    · rfl
    · exact absurd h6.symm h5
    · exact absurd h6 h5
    · rfl

/-- 場所の組`(z, x)`が異なる`x`を十分多く与える -/
theorem m6b_lower {f : k[X]} {t y : K} (H : Hyp f t y)
    {γ : Pt W L} (hγ : EllField (k := k) W L γ) {γ' : Pt W' L'} (hγ' : EllField (k := k) W' L' γ')
    (hc : ∀ n : ℕ, 0 < n → Nat.card {P : Pt W k // n • P = 0} = n ^ 2)
    (hc' : ∀ n : ℕ, 0 < n → Nat.card {P : Pt W' k // n • P = 0} = n ^ 2)
    (h₁ : ∀ (P : Pt W k) (P' : Pt W' k), IsOfFinAddOrder P → IsOfFinAddOrder P' →
      Prin (fun x : Pl k K => pull W γ P x - pull W' γ' P' x) → Prin (pull (K := K) W γ P))
    (h₂ : ∀ P : Pt W k, IsOfFinAddOrder P → ∑ᶠ x : Pl k K,
      pull W γ P x • sp W' x (mp W' k (IsScalarTower.toAlgHom k L' K) γ') = 0)
    (h₃ : ∀ P : Pt W' k, IsOfFinAddOrder P → ∑ᶠ x : Pl k K,
      pull W' γ' P x • sp W x (mp W k (IsScalarTower.toAlgHom k L K) γ) = 0) :
    ∃ B : Set (Pt W k), B.Finite ∧ ∀ S : Pt W k, IsOfFinAddOrder S →
      Module.finrank L K • S ∉ B → ∃ X : Finset (Pl k K),
      (∀ x ∈ X, ∃ z : Pl k K,
        sp W (restr L z) γ = sp W (restr L x) γ + Module.finrank L K • S ∧
        sp W' (restr L' z) γ' = sp W' (restr L' x) γ' ∧
        ∀ w : Pl k K, sp W (restr L w) γ = sp W (restr L z) γ → sp W' (restr L' w) γ' ≠ 0) ∧
      2 * (Module.finrank L K ^ 2 * Module.finrank L' K ^ 2) ≤
        Nat.card (m6b_A K W hγ) * Nat.card (m6b_A K W' hγ') * X.card := by
  obtain ⟨i, -, hi2, hi3⟩ := exists_inv H
  have hn : 0 < Module.finrank L K := Module.finrank_pos
  have hn' : 0 < Module.finrank L' K := Module.finrank_pos
  have hE := m6b_tors_fin W hc _ hn 0
  have hE' := m6b_tors_fin W' hc' _ hn' 0
  have ht : ∀ P : Pt W k, Module.finrank L K • P = 0 → IsOfFinAddOrder P := fun P hP =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, hn, hP⟩
  have ht' : ∀ P : Pt W' k, Module.finrank L' K • P = 0 → IsOfFinAddOrder P := fun P hP =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, hn', hP⟩
  -- 2つの引き戻しの和が主因子なら、それぞれが主因子
  have hsplit : ∀ (P : Pt W k) (P' : Pt W' k), Module.finrank L K • P = 0 →
      Module.finrank L' K • P' = 0 → Prin (fun x : Pl k K => pull W γ P x + pull W' γ' P' x) →
      P ∈ m6b_A K W hγ ∧ P' ∈ m6b_A K W' hγ' := by
    intro P P' hP hP' h
    have h5 : Prin (pull (K := K) W γ P) := by
      refine h₁ P (-P') (ht P hP) (ht' P' hP').neg ?_
      exact m6b_prin_congr (m6b_prin_sub h (m6b_pull_neg W' hγ' P')) fun x => by ring
    exact ⟨h5, m6b_prin_congr (m6b_prin_sub h h5) fun x => by ring⟩
  -- 端点の特殊化の関係
  have hfinD : ∀ (S P : Pt W k) (P' : Pt W' k), (fun x : Pl k K =>
      pull W γ S x + pull W γ P x + pull W' γ' P' x).support.Finite := fun S P P' =>
    (((finite_pull W hγ S).union (finite_pull W hγ P)).union (finite_pull W' hγ' P')).subset
      ((Function.support_add _ _).trans
        (Set.union_subset_union_left _ (Function.support_add _ _)))
  have hq : ∀ S P : Pt W k, ∀ P' : Pt W' k, IsOfFinAddOrder S → Module.finrank L K • P = 0 →
      Module.finrank L' K • P' = 0 → ∀ z x : Pl k K,
      Prin (fun p => pull W γ S p + pull W γ P p + pull W' γ' P' p - (dl z p - dl x p)) →
      sp W (restr L z) γ = sp W (restr L x) γ + Module.finrank L K • S ∧
        sp W' (restr L' z) γ' = sp W' (restr L' x) γ' := by
    intro S P P' hS hP hP' z x h
    have e1 := m6b_eval W (mp W k (IsScalarTower.toAlgHom k L K) γ) _ (hfinD S P P') z x h
    have e2 := m6b_eval W' (mp W' k (IsScalarTower.toAlgHom k L' K) γ') _ (hfinD S P P') z x h
    rw [m6b_sum3 (finite_pull W hγ S) (finite_pull W hγ P) (finite_pull W' hγ' P'),
      m6b_pull_sp W hγ, m6b_pull_sp W hγ, h₃ P' (ht' P' hP'), hP, add_zero, add_zero,
      sp_restr, sp_restr] at e1
    rw [m6b_sum3 (finite_pull W hγ S) (finite_pull W hγ P) (finite_pull W' hγ' P'),
      m6b_pull_sp W' hγ', h₂ S hS, h₂ P (ht P hP), hP', add_zero, add_zero,
      sp_restr, sp_restr] at e2
    exact ⟨by rw [e1]; abel, (sub_eq_zero.1 e2.symm)⟩
  -- 避けるべき`z`の集合
  obtain ⟨w₀⟩ : Nonempty (Pl k K) := by
    obtain ⟨Q, -⟩ := hγ.bij.surjective 0
    exact ⟨(m6b_surj (K := K) Q).choose⟩
  set c' := sp W' (restr L' w₀) γ' + sp W' (restr L' (i w₀)) γ' with hc'def
  have hinv : ∀ z, sp W' (restr L' z) γ' + sp W' (restr L' (i z)) γ' = c' := by
    intro z
    obtain ⟨h, h0, e⟩ := hi2 z w₀
    have e1 := m6b_eval W' (mp W' k (IsScalarTower.toAlgHom k L' K) γ')
      (fun p => dl z p - dl w₀ p) (((Set.finite_singleton z).union (Set.finite_singleton w₀)).subset
        fun p hp => by
          by_contra h
          simp only [Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
          exact hp (by simp [dl, h.1, h.2])) (i w₀) (i z) ⟨h, h0, fun p => by rw [e]; ring⟩
    rw [m6b_dl_sum, sp_restr, sp_restr, sp_restr, sp_restr] at e1
    rw [hc'def, ← sub_eq_zero]
    rw [← sub_eq_zero] at e1
    rw [← e1]; abel
  set Z₁ : Set (Pl k K) := ⋃ d ∈ {P : Pt W k | Module.finrank L K • P = 0} ×ˢ
    {P : Pt W' k | Module.finrank L' K • P = 0}, {z₁ : Pl k K |
      ¬ Prin (fun x : Pl k K => pull W γ d.1 x + pull W' γ' d.2 x) ∧ ∃ z₂, Prin fun p : Pl k K =>
        pull W γ d.1 p + pull W' γ' d.2 p - (dl z₁ p - dl z₂ p)} with hZ₁
  have hZ₁m : ∀ (P : Pt W k) (P' : Pt W' k), Module.finrank L K • P = 0 →
      Module.finrank L' K • P' = 0 → ¬ Prin (fun x : Pl k K => pull W γ P x + pull W' γ' P' x) →
      ∀ z₁ z₂ : Pl k K, Prin (fun p => pull W γ P p + pull W' γ' P' p - (dl z₁ p - dl z₂ p)) →
      z₁ ∈ Z₁ := fun P P' hP hP' hn z₁ z₂ hz =>
    Set.mem_iUnion₂.2 ⟨(P, P'), ⟨hP, hP'⟩, hn, z₂, hz⟩
  have hZ₁f : Z₁.Finite := (hE.prod hE').biUnion fun d _ => by
    by_cases hd : Prin (fun x : Pl k K => pull W γ d.1 x + pull W' γ' d.2 x)
    · simp [hd]
    · exact (m6b_rep_fin hi3 _ hd).subset fun z hz => hz.2
  set Z₂ : Set (Pl k K) := {z | sp W' (restr L' z) γ' ∈ {P : Pt W' k | 2 • P = c'}} with hZ₂
  have hZ₂f : Z₂.Finite := m6b_q_fin W' hγ' (m6b_tors_fin W' hc' 2 two_pos c')
  set Z₃ : Set (Pl k K) := {z | sp W (restr L z) γ ∈ (fun w : Pl k K => sp W (restr L w) γ) ''
    {w | sp W' (restr L' w) γ' ∈ ({0} : Set (Pt W' k))}} with hZ₃
  have hZ₃f : Z₃.Finite :=
    m6b_q_fin W hγ ((m6b_q_fin W' hγ' (Set.finite_singleton 0)).image _)
  have hZf : (Z₁ ∪ Z₂ ∪ Z₃).Finite := (hZ₁f.union hZ₂f).union hZ₃f
  have hXf : {x : Pl k K | sp W' (restr L' x) γ' ∈
      (fun z : Pl k K => sp W' (restr L' z) γ') '' (Z₁ ∪ Z₂ ∪ Z₃)}.Finite :=
    m6b_q_fin W' hγ' (hZf.image _)
  refine ⟨_, (hZf.prod hXf).image fun e => sp W (restr L e.1) γ - sp W (restr L e.2) γ,
    fun S hS hSB => ?_⟩
  have hav : ∀ z x : Pl k K, sp W (restr L z) γ = sp W (restr L x) γ + Module.finrank L K • S →
      sp W' (restr L' z) γ' = sp W' (restr L' x) γ' → z ∉ Z₁ ∪ Z₂ ∪ Z₃ := fun z x e1 e2 hz =>
    hSB ⟨(z, x), ⟨hz, ⟨z, hz, e2⟩⟩, by simp only [e1]; abel⟩
  -- 表し方を選ぶ
  have hrep : ∀ d : Pt W k × Pt W' k, ∃ z x : Pl k K, Prin fun p => pull W γ S p + pull W γ d.1 p +
      pull W' γ' d.2 p - (dl z p - dl x p) := fun d => by
    refine m6b_rep H _ (hfinD S d.1 d.2) ?_
    have := m6b_sum3 (finite_pull W hγ S) (finite_pull W hγ d.1) (finite_pull W' hγ' d.2)
      fun _ : Pl k K => (1 : ℤ)
    simp only [smul_eq_mul, mul_one] at this
    rw [this, m6b_pull_deg W hγ, m6b_pull_deg W hγ, m6b_pull_deg W' hγ']
    simp
  choose Zf Xf hZX using hrep
  set T : Finset (Pt W k × Pt W' k) := hE.toFinset ×ˢ hE'.toFinset with hT
  have hTm : ∀ d ∈ T, Module.finrank L K • d.1 = 0 ∧ Module.finrank L' K • d.2 = 0 :=
    fun d hd => by simpa [hT] using hd
  -- 各`d`から2通りの組を作る
  set Φ : (Pt W k × Pt W' k) × Bool → Pl k K := fun e => bif e.2 then i (Zf e.1) else Xf e.1
    with hΦ
  set Ψ : (Pt W k × Pt W' k) × Bool → Pl k K := fun e => bif e.2 then i (Xf e.1) else Zf e.1
    with hΨ
  have hpr : ∀ e, Prin fun p => pull W γ S p + pull W γ e.1.1 p + pull W' γ' e.1.2 p -
      (dl (Ψ e) p - dl (Φ e) p) := by
    rintro ⟨d, _ | _⟩
    · exact hZX d
    · obtain ⟨h, h0, e⟩ := hi2 (Zf d) (Xf d)
      exact m6b_prin_congr (m6b_prin_add (hZX d) ⟨h, h0, fun p => (e p).symm⟩) fun p => by
        simp only [hΦ, hΨ, cond_true]; ring
  have hrel : ∀ e : (Pt W k × Pt W' k) × Bool, e.1 ∈ T →
      sp W (restr L (Ψ e)) γ = sp W (restr L (Φ e)) γ + Module.finrank L K • S ∧
        sp W' (restr L' (Ψ e)) γ' = sp W' (restr L' (Φ e)) γ' := fun e he =>
    hq S e.1.1 e.1.2 hS (hTm e.1 he).1 (hTm e.1 he).2 (Ψ e) (Φ e) (hpr e)
  have hnot : ∀ e : (Pt W k × Pt W' k) × Bool, e.1 ∈ T → Ψ e ∉ Z₁ ∪ Z₂ ∪ Z₃ := fun e he =>
    hav (Ψ e) (Φ e) (hrel e he).1 (hrel e he).2
  have hfib : ∀ e e', e.1 ∈ T → e'.1 ∈ T → Φ e = Φ e' →
      e.1.1 - e'.1.1 ∈ m6b_A K W hγ ∧ e.1.2 - e'.1.2 ∈ m6b_A K W' hγ' := by
    intro e e' he he' h
    have hd1 : Module.finrank L K • (e.1.1 - e'.1.1) = 0 := by
      rw [smul_sub, (hTm _ he).1, (hTm _ he').1, sub_zero]
    have hd2 : Module.finrank L' K • (e.1.2 - e'.1.2) = 0 := by
      rw [smul_sub, (hTm _ he).2, (hTm _ he').2, sub_zero]
    by_contra hc0
    refine hnot e he (Or.inl (Or.inl ?_))
    refine hZ₁m _ _ hd1 hd2 (fun hp => hc0 (hsplit _ _ hd1 hd2 hp)) (Ψ e) (Ψ e') ?_
    refine m6b_prin_congr (m6b_prin_sub (m6b_prin_sub (m6b_prin_sub (hpr e) (hpr e'))
      (m6b_pull_sub W hγ e.1.1 e'.1.1)) (m6b_pull_sub W' hγ' e.1.2 e'.1.2)) fun p => ?_
    rw [h]; ring
  have hne : ∀ d ∈ T, i (Zf d) ≠ Xf d := by
    intro d hd h
    refine hnot (d, false) hd (Or.inl (Or.inr ?_))
    have e1 := (hrel (d, false) hd).2
    have e2 := hinv (Zf d)
    rw [h] at e2
    simp only [hΦ, hΨ, cond_false] at e1
    change 2 • sp W' (restr L' (Zf d)) γ' = c'
    rw [← e2, ← e1, two_nsmul]
  refine ⟨(T ×ˢ Finset.univ).image Φ, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    have he' := (Finset.mem_product.1 he).1
    exact ⟨Ψ e, (hrel e he').1, (hrel e he').2, fun w hw hw' =>
      hnot e he' (Or.inr ⟨w, hw', hw⟩)⟩
  · have hcT : T.card = Module.finrank L K ^ 2 * Module.finrank L' K ^ 2 := by
      rw [hT, Finset.card_product, ← Nat.card_eq_card_finite_toFinset hE,
        ← Nat.card_eq_card_finite_toFinset hE']
      congr 1
      · exact hc _ hn
      · exact hc' _ hn'
    have := (m6b_card_A W H hγ hc).1
    have := (m6b_card_A W' H hγ' hc').1
    rw [← hcT]
    exact m6b_comb T _ _ Φ hfib hne
/-- 数え上げの本体 -/
theorem core {f : k[X]} {t y : K} (H : Hyp f t y)
    {γ : Pt W L} (hγ : EllField (k := k) W L γ) {γ' : Pt W' L'} (hγ' : EllField (k := k) W' L' γ')
    (hc : ∀ n : ℕ, 0 < n → Nat.card {P : Pt W k // n • P = 0} = n ^ 2)
    (hc' : ∀ n : ℕ, 0 < n → Nat.card {P : Pt W' k // n • P = 0} = n ^ 2)
    (h₁ : ∀ (P : Pt W k) (P' : Pt W' k), IsOfFinAddOrder P → IsOfFinAddOrder P' →
      Prin (fun x : Pl k K => pull W γ P x - pull W' γ' P' x) → Prin (pull (K := K) W γ P))
    (h₂ : ∀ P : Pt W k, IsOfFinAddOrder P → ∑ᶠ x : Pl k K,
      pull W γ P x • sp W' x (mp W' k (IsScalarTower.toAlgHom k L' K) γ') = 0)
    (h₃ : ∀ P : Pt W' k, IsOfFinAddOrder P → ∑ᶠ x : Pl k K,
      pull W' γ' P x • sp W x (mp W k (IsScalarTower.toAlgHom k L K) γ) = 0) : False := by
  obtain ⟨B₁, hB₁, h4⟩ := m6b_lower W W' H hγ hγ' hc hc' h₁ h₂ h₃
  have hP : ∃ P : Pt W' k, P ≠ 0 := by
    by_contra! h
    have h5 := hc' 2 two_pos
    have : Subsingleton {P : Pt W' k // 2 • P = 0} :=
      ⟨fun P Q => Subtype.ext ((h P).trans (h Q).symm)⟩
    have h6 := Finite.card_le_one_iff_subsingleton.2 this
    omega
  obtain ⟨B₂, hB₂, h5⟩ := m6b_upper (K := K) W W' hγ hγ' hP
  have hn : 0 < Module.finrank L K := Module.finrank_pos
  have hn' : 0 < Module.finrank L' K := Module.finrank_pos
  obtain ⟨S, hS, hSB⟩ := m6b_exists_S W hc _ hn (hB₁.union hB₂)
  rw [Set.mem_union, not_or] at hSB
  obtain ⟨X, hX, h6⟩ := h4 S hS hSB.1
  have h7 := h5 _ hSB.2 X hX
  have h8 := (m6b_card_A W H hγ hc).2
  have h9 := (m6b_card_A W' H hγ' hc').2
  generalize Module.finrank L K = n at *
  generalize Module.finrank L' K = n' at *
  generalize Nat.card (m6b_A K W hγ) = a at *
  generalize Nat.card (m6b_A K W' hγ') = a' at *
  have e1 : (2 * a) * (2 * a') ≤ n * n' := Nat.mul_le_mul h8 h9
  have e2 : a * a' * X.card ≤ a * a' * (4 * (n * n')) := Nat.mul_le_mul_left _ h7
  have e3 : (2 * a) * (2 * a') * (n * n') ≤ (n * n') * (n * n') := Nat.mul_le_mul_right _ e1
  have e4 : 0 < (n * n') * (n * n') := by positivity
  have e5 : 2 * (n ^ 2 * n' ^ 2) = 2 * ((n * n') * (n * n')) := by ring
  have e6 : a * a' * (4 * (n * n')) = (2 * a) * (2 * a') * (n * n') := by ring
  omega

end Core

/-! ## Galois作用 (M7) -/

section Galois

open WeierstrassCurve
open scoped Classical

variable {K L L' : Type} [Field K] [Algebra (AlgebraicClosure ℚ) K] [Algebra ℚ K]
  [IsScalarTower ℚ (AlgebraicClosure ℚ) K] [FF (AlgebraicClosure ℚ) K]
  [Field L] [Algebra (AlgebraicClosure ℚ) L] [Algebra ℚ L]
  [IsScalarTower ℚ (AlgebraicClosure ℚ) L] [FF (AlgebraicClosure ℚ) L]
  [Algebra L K] [IsScalarTower (AlgebraicClosure ℚ) L K] [FiniteDimensional L K]
  [Field L'] [Algebra (AlgebraicClosure ℚ) L'] [Algebra ℚ L']
  [IsScalarTower ℚ (AlgebraicClosure ℚ) L'] [FF (AlgebraicClosure ℚ) L']
  [Algebra L' K] [IsScalarTower (AlgebraicClosure ℚ) L' K] [FiniteDimensional L' K]

section Move

variable {R k F : Type} [Field R] [Field k] [Field F] [Algebra k F] [Algebra R k] [Algebra R F]

/-- 逆写像どうしの両立 -/
theorem m7_symm {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c)) (c : k) :
    T.symm (algebraMap k F c) = algebraMap k F (σ.symm c) := by
  rw [AlgEquiv.symm_apply_eq, hT, AlgEquiv.apply_symm_apply]

/-- 自己同型による場所の移動 -/
def m7_mv (σ : k ≃ₐ[R] k) (T : F ≃ₐ[R] F)
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c)) (x : Pl k F) : Pl k F where
  O := x.O.comap (T.symm : F →+* F)
  const_mem c := by
    rw [ValuationSubring.mem_comap]
    exact (m7_symm hT c).symm ▸ x.const_mem _
  ne_top h := x.ne_top <| by
    ext a
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have : T a ∈ x.O.comap (T.symm : F →+* F) := h ▸ (trivial : T a ∈ (⊤ : ValuationSubring F))
    simpa [ValuationSubring.mem_comap] using this

theorem m7_mem {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c)) (x : Pl k F) (h : F) :
    h ∈ (m7_mv σ T hT x).O ↔ T.symm h ∈ x.O := Iff.rfl

/-- 場所の移動は全単射 -/
def m7_eqv (σ : k ≃ₐ[R] k) (T : F ≃ₐ[R] F)
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c)) : Pl k F ≃ Pl k F where
  toFun := m7_mv σ T hT
  invFun := m7_mv σ.symm T.symm (m7_symm hT)
  left_inv x := Pl.ext' <| by
    ext h
    rw [m7_mem, m7_mem]
    simp
  right_inv x := Pl.ext' <| by
    ext h
    rw [m7_mem, m7_mem]
    simp

theorem m7_zpow {x : Pl k F} {v : F → ℤ} (hv : IsOrd x v) {u : F} (hu : u ≠ 0) (n : ℤ) :
    v (u ^ n) = n * v u := by
  let f : Fˣ →* Multiplicative ℤ := MonoidHom.mk' (fun a => Multiplicative.ofAdd (v a))
    (fun a b => by simp [hv.mul, ofAdd_add])
  have := congrArg Multiplicative.toAdd (map_zpow f (Units.mk0 u hu) n)
  simpa [f] using this

/-- 正規化された付値は場所から決まる -/
theorem m7_isOrd_unique {x : Pl k F} {v w : F → ℤ} (hv : IsOrd x v) (hw : IsOrd x w) : v = w := by
  have hinv : ∀ {v : F → ℤ}, IsOrd x v → ∀ h : F, h ≠ 0 → v h⁻¹ = -v h := fun hv h hh => by
    simpa using m7_zpow hv hh (-1)
  have h0 : ∀ h : F, h ≠ 0 → v h = 0 → w h = 0 := fun h hh e => by
    have h₁ := (hw.mem h hh).1 ((hv.mem h hh).2 e.ge)
    have h₂ := (hw.mem h⁻¹ (inv_ne_zero hh)).1
      ((hv.mem h⁻¹ (inv_ne_zero hh)).2 (by rw [hinv hv h hh, e, neg_zero]))
    rw [hinv hw h hh] at h₂
    omega
  obtain ⟨u, hu, hu1⟩ := hv.unif
  have key : ∀ h : F, h ≠ 0 → w h = v h * w u := fun h hh => by
    have hz : u ^ (-v h) ≠ 0 := zpow_ne_zero _ hu
    have := h0 (h * u ^ (-v h)) (mul_ne_zero hh hz)
      (by rw [hv.mul _ _ hh hz, m7_zpow hv hu, hu1]; ring)
    rw [hw.mul _ _ hh hz, m7_zpow hw hu] at this
    linarith
  obtain ⟨u', hu', hu1'⟩ := hw.unif
  have h₁ : 0 ≤ w u := (hw.mem u hu).1 ((hv.mem u hu).2 (by omega))
  have h₂ : w u = 1 := by
    have := key u' hu'
    rw [hu1'] at this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' this.symm with h | h <;> omega
  funext h
  by_cases hh : h = 0
  · rw [hh, hv.zero, hw.zero]
  · rw [key h hh, h₂, mul_one]

open WeierstrassCurve
open scoped Classical

variable (W : WeierstrassCurve R)

theorem m7_symm_apply {A : Type} [Field A] [Algebra R A] (T : A ≃ₐ[R] A) (P : Pt W A) :
    mp W R T.symm.toAlgHom (mp W R T.toAlgHom P) = P := by
  cases P with
  | zero => rfl
  | some X Y a =>
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨T.symm_apply_apply X, T.symm_apply_apply Y⟩

theorem m7_apply_symm {A : Type} [Field A] [Algebra R A] (T : A ≃ₐ[R] A) (P : Pt W A) :
    mp W R T.toAlgHom (mp W R T.symm.toAlgHom P) = P := m7_symm_apply W T.symm P

theorem m7_cst [IsScalarTower R k F] {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c)) (P : Pt W k) :
    mp W R T.toAlgHom (cst k F W P) = cst k F W (mp W R σ.toAlgHom P) := by
  cases P with
  | zero => rfl
  | some X Y a =>
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hT X, hT Y⟩

variable [CharZero k] [IsAlgClosed k] [FF k F]

theorem m7_ord {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c)) (x : Pl k F) (h : F) :
    ord (m7_mv σ T hT x) (T h) = ord x h := by
  have H := isOrd x
  have : IsOrd (m7_mv σ T hT x) fun h => ord x (T.symm h) := by
    refine ⟨by simp [H.zero], fun g h hg hh => ?_, ?_, fun h hh => ?_⟩
    · simpa using H.mul (T.symm g) (T.symm h) (by simpa using hg) (by simpa using hh)
    · obtain ⟨u, hu, e⟩ := H.unif
      exact ⟨T u, by simpa using hu, by simpa using e⟩
    · exact (m7_mem hT x h).trans (H.mem _ (by simpa using hh))
  rw [m7_isOrd_unique (isOrd _) this]
  simp

variable [IsScalarTower R k F] [W.IsElliptic]

/-- 特殊化は自己同型と両立する -/
theorem m7_sp {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c)) (x : Pl k F) (φ : Pt W F) :
    sp W (m7_mv σ T hT x) (mp W R T.toAlgHom φ) = mp W R σ.toAlgHom (sp W x φ) := by
  have H := isSp W x
  have hc : ∀ (Z : F) (c : k), (T.symm Z = algebraMap k F c ∨
      0 < ord x (T.symm Z - algebraMap k F c)) →
      (Z = algebraMap k F (σ c) ∨ 0 < ord (m7_mv σ T hT x) (Z - algebraMap k F (σ c))) := by
    intro Z c h
    rw [← hT]
    rcases h with h | h
    · exact Or.inl ((T.symm_apply_eq).1 h)
    · right
      rwa [← T.apply_symm_apply Z, ← map_sub, m7_ord]
  have h : IsSp W (m7_mv σ T hT x)
      ((mp W R σ.toAlgHom).comp ((sp W x).comp (mp W R T.symm.toAlgHom))) := by
    refine ⟨fun P => ?_, fun X Y a hX => ?_, fun X Y a hX => ?_⟩
    · simp only [AddMonoidHom.comp_apply]
      rw [m7_cst W (m7_symm hT), H.const, m7_apply_symm]
    · refine (congrArg (mp W R σ.toAlgHom) (H.pole _ _ ((W.toAffine.baseChange_nonsingular
        T.symm.toAlgHom.injective ..).mpr a) hX)).trans (map_zero _)
    · obtain ⟨hY, a₁, b₁, h₁, e₁, hx₁, hy₁⟩ := H.reg _ _ ((W.toAffine.baseChange_nonsingular
        T.symm.toAlgHom.injective ..).mpr a) hX
      exact ⟨hY, σ a₁, σ b₁, (W.toAffine.baseChange_nonsingular
        σ.toAlgHom.injective ..).mpr h₁, congrArg (mp W R σ.toAlgHom) e₁, hc X a₁ hx₁, hc Y b₁ hy₁⟩
  rw [IsSp.unique W (isSp W _) h]
  simp only [AddMonoidHom.comp_apply]
  rw [m7_symm_apply]

section Pull

variable {E : Type} [Field E] [Algebra k E] [Algebra R E] [IsScalarTower R k E] [FF k E]
  [Algebra E F] [IsScalarTower k E F] [FiniteDimensional E F]

variable {W}

/-- 生成点の像が固定されるなら、部分体の像も保たれる -/
theorem m7_image {γ : Pt W E} (hγ : EllField (k := k) W E γ) {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c))
    (hφ : mp W R T.toAlgHom (mp W k (IsScalarTower.toAlgHom k E F) γ) =
      mp W k (IsScalarTower.toAlgHom k E F) γ) (l : E) :
    ∃ l' : E, T (algebraMap E F l) = algebraMap E F l' := by
  let S : IntermediateField k E := Subfield.toIntermediateField
    ((algebraMap E F).fieldRange.comap ((T : F →+* F).comp (algebraMap E F))) fun c =>
      ⟨algebraMap k E (σ c), by
        simp [← IsScalarTower.algebraMap_apply, hT]⟩
  have hS : S = ⊤ := hγ.top S <| by
    cases γ with
    | zero => exact ⟨0, rfl⟩
    | some X Y a =>
      simp only [Affine.Point.map_some, Affine.Point.some.injEq] at hφ
      exact ⟨.some (⟨X, X, hφ.1.symm⟩ : S) ⟨Y, Y, hφ.2.symm⟩
        ((W.toAffine.baseChange_nonsingular S.val.injective ..).mp a), rfl⟩
  obtain ⟨l', h⟩ := (hS ▸ IntermediateField.mem_top : l ∈ S)
  exact ⟨l', h.symm⟩

theorem m7_ram_dvd {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c))
    (hE : ∀ l : E, ∃ l' : E, T (algebraMap E F l) = algebraMap E F l') (x : Pl k F) :
    ram E (m7_mv σ T hT x) ∣ ram E x := by
  obtain ⟨u, -, hu⟩ := (isOrd (restr E x)).unif
  obtain ⟨u', e⟩ := hE u
  have h := m7_ord hT x (algebraMap E F u)
  rw [e, ord_algebraMap, ord_algebraMap, hu, mul_one] at h
  exact Int.natCast_dvd_natCast.1 ⟨_, h.symm⟩

variable {γ : Pt W E} (hγ : EllField (k := k) W E γ) {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
  (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c))
  (hφ : mp W R T.toAlgHom (mp W k (IsScalarTower.toAlgHom k E F) γ) =
    mp W k (IsScalarTower.toAlgHom k E F) γ)

include hγ hφ in
theorem m7_ram (x : Pl k F) : ram E (m7_mv σ T hT x) = ram E x := by
  refine Nat.dvd_antisymm (m7_ram_dvd hT (m7_image hγ hT hφ) x) ?_
  have h := m7_ram_dvd (m7_symm hT) (m7_image hγ (m7_symm hT)
    (by conv_lhs => rw [← hφ, m7_symm_apply])) (m7_mv σ T hT x)
  rwa [show m7_mv σ.symm T.symm (m7_symm hT) (m7_mv σ T hT x) = x from
    (m7_eqv σ T hT).left_inv x] at h

include hγ hφ in
/-- 引き戻しの同変性 -/
theorem m7_pull (P : Pt W k) (x : Pl k F) :
    pull W γ (mp W R σ.toAlgHom P) (m7_mv σ T hT x) = pull W γ P x := by
  have e : sp W (restr E (m7_mv σ T hT x)) γ = mp W R σ.toAlgHom (sp W (restr E x) γ) := by
    rw [← sp_restr, ← sp_restr, ← m7_sp W hT x, hφ]
  have hi : Function.Injective (mp W R σ.toAlgHom) :=
    Function.LeftInverse.injective (m7_symm_apply W σ)
  unfold pull
  rw [m7_ram hγ hT hφ, e]
  simp only [hi.eq_iff, map_eq_zero_iff _ hi]

variable {W' : WeierstrassCurve R} [W'.IsElliptic] (φ : Pt W' F)

theorem m7_fin {M : Type} [AddCommGroup M] (g : Pl k F → M) (P : Pt W k)
    (hγ : EllField (k := k) W E γ) :
    Function.HasFiniteSupport fun x : Pl k F => pull W γ P x • g x :=
  (finite_pull W hγ P).subset fun x hx h => hx (by simp [h])

/-- 引き戻した因子を別の曲線へ写して和をとる準同型 -/
def m7_s : Pt W k →+ Pt W' k :=
  AddMonoidHom.mk' (fun P => ∑ᶠ x : Pl k F, pull W γ P x • sp W' x φ) fun P P' => by
    have h := sum_prin W' φ _ (pull_add (K := F) W hγ P P')
    simp only [sub_smul, add_smul] at h
    rw [finsum_sub_distrib ((m7_fin _ P hγ).union (m7_fin _ P' hγ) |>.subset
        (Function.support_add _ _)) (m7_fin _ _ hγ),
      finsum_add_distrib (m7_fin _ P hγ) (m7_fin _ P' hγ), sub_eq_zero] at h
    exact h.symm

include hT hφ in
theorem m7_s_gal (hφ' : mp W' R T.toAlgHom φ = φ) (P : Pt W k) :
    m7_s hγ φ (mp W R σ.toAlgHom P) = mp W' R σ.toAlgHom (m7_s hγ φ P) := by
  change ∑ᶠ x : Pl k F, _ = mp W' R σ.toAlgHom (∑ᶠ x : Pl k F, _)
  rw [AddMonoidHom.map_finsum _ (m7_fin _ P hγ), ← finsum_comp_equiv (m7_eqv σ T hT)]
  refine finsum_congr fun x => ?_
  change pull W γ _ (m7_mv σ T hT x) • sp W' (m7_mv σ T hT x) φ = _
  rw [m7_pull hγ hT hφ, map_zsmul, ← m7_sp W' hT x, hφ']

end Pull

variable (k F) in
/-- 主因子のなす部分群 -/
def m7_P : AddSubgroup (Pl k F →₀ ℤ) where
  carrier := {D | Prin D}
  zero_mem' := ⟨1, one_ne_zero, fun x => by
    have := (isOrd x).mul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    simpa using (by omega : 0 = ord x 1)⟩
  add_mem' := by
    rintro D D' ⟨h, hh, e⟩ ⟨h', hh', e'⟩
    exact ⟨h * h', mul_ne_zero hh hh', fun x => by
      rw [(isOrd x).mul _ _ hh hh', ← e, ← e', Finsupp.add_apply]⟩
  neg_mem' := by
    rintro D ⟨h, hh, e⟩
    exact ⟨h⁻¹, inv_ne_zero hh, fun x => by
      have := m7_zpow (isOrd x) hh (-1)
      rw [zpow_neg_one, ← e] at this
      simp [this]⟩

theorem m7_mem_P (D : Pl k F →₀ ℤ) : D ∈ m7_P k F ↔ Prin D := Iff.rfl

theorem m7_prin_iff {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c)) (D : Pl k F →₀ ℤ) :
    Finsupp.domCongr (m7_eqv σ T hT) D ∈ m7_P k F ↔ D ∈ m7_P k F := by
  rw [m7_mem_P, m7_mem_P]
  constructor
  · rintro ⟨h, hh, e⟩
    refine ⟨T.symm h, by simpa using hh, fun x => ?_⟩
    rw [← m7_ord hT, T.apply_symm_apply]
    refine Eq.trans ?_ (e (m7_eqv σ T hT x))
    simp
  · rintro ⟨h, hh, e⟩
    refine ⟨T h, by simpa using hh, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (m7_eqv σ T hT).surjective x
    refine Eq.trans ?_ ((e x).trans (m7_ord hT x h).symm)
    simp

/-- 因子類群への作用 -/
def m7_act {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c)) :
    (Pl k F →₀ ℤ) ⧸ m7_P k F →+ (Pl k F →₀ ℤ) ⧸ m7_P k F :=
  QuotientAddGroup.map _ _ (Finsupp.domCongr (m7_eqv σ T hT)).toAddMonoidHom
    fun D hD => (m7_prin_iff hT D).2 hD

theorem m7_act_inj {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c)) :
    Function.Injective (m7_act hT) := by
  rw [injective_iff_map_eq_zero]
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H D =>
    intro h
    exact (QuotientAddGroup.eq_zero_iff D).2 ((m7_prin_iff hT D).1
      ((QuotientAddGroup.eq_zero_iff _).1 h))

section Alpha

variable {E : Type} [Field E] [Algebra k E] [Algebra R E] [IsScalarTower R k E] [FF k E]
  [Algebra E F] [IsScalarTower k E F] [FiniteDimensional E F]
  {W} {γ : Pt W E} (hγ : EllField (k := k) W E γ)

variable (F) in
/-- 引き戻しの因子 -/
def m7_D (P : Pt W k) : Pl k F →₀ ℤ := Finsupp.ofSupportFinite (pull W γ P) (finite_pull W hγ P)

variable (F) in
/-- 引き戻しの類をとる準同型 -/
def m7_al : Pt W k →+ (Pl k F →₀ ℤ) ⧸ m7_P k F :=
  AddMonoidHom.mk' (fun P => QuotientAddGroup.mk (m7_D F hγ P)) fun P P' => by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    obtain ⟨h, hh, e⟩ := pull_add (K := F) W hγ P P'
    refine ⟨h, hh, fun x => (e x).symm ▸ ?_⟩
    change -(pull W γ (P + P') x) + (pull W γ P x + pull W γ P' x) = _
    ring

theorem m7_al_gal {σ : k ≃ₐ[R] k} {T : F ≃ₐ[R] F}
    (hT : ∀ c, T (algebraMap k F c) = algebraMap k F (σ c))
    (hφ : mp W R T.toAlgHom (mp W k (IsScalarTower.toAlgHom k E F) γ) =
      mp W k (IsScalarTower.toAlgHom k E F) γ) (P : Pt W k) :
    m7_al F hγ (mp W R σ.toAlgHom P) = m7_act hT (m7_al F hγ P) := by
  refine congrArg QuotientAddGroup.mk (Finsupp.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := (m7_eqv σ T hT).surjective x
  refine (m7_pull hγ hT hφ P x).trans ?_
  change _ = Finsupp.domCongr (m7_eqv σ T hT) (m7_D F hγ P) (m7_eqv σ T hT x)
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  rfl

end Alpha

end Move

theorem galois [W₁.IsElliptic] [W₂.IsElliptic]
    {γ : Pt W₁ L} (hγ : EllField (k := AlgebraicClosure ℚ) W₁ L γ)
    {γ' : Pt W₂ L'} (hγ' : EllField (k := AlgebraicClosure ℚ) W₂ L' γ')
    (τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → (K ≃ₐ[ℚ] K))
    (hτ : ∀ σ c, τ σ (algebraMap _ K c) = algebraMap _ K (σ c))
    (hφ : ∀ σ, mp W₁ ℚ (τ σ).toAlgHom
        (mp W₁ (AlgebraicClosure ℚ) (IsScalarTower.toAlgHom _ L K) γ) =
      mp W₁ (AlgebraicClosure ℚ) (IsScalarTower.toAlgHom _ L K) γ)
    (hφ' : ∀ σ, mp W₂ ℚ (τ σ).toAlgHom
        (mp W₂ (AlgebraicClosure ℚ) (IsScalarTower.toAlgHom _ L' K) γ') =
      mp W₂ (AlgebraicClosure ℚ) (IsScalarTower.toAlgHom _ L' K) γ') :
    (∀ (P : Pt W₁ (AlgebraicClosure ℚ)) (P' : Pt W₂ (AlgebraicClosure ℚ)),
      IsOfFinAddOrder P → IsOfFinAddOrder P' →
      Prin (fun x : Pl (AlgebraicClosure ℚ) K => pull W₁ γ P x - pull W₂ γ' P' x) →
        Prin (pull (K := K) W₁ γ P)) ∧
    (∀ P : Pt W₁ (AlgebraicClosure ℚ), IsOfFinAddOrder P → ∑ᶠ x : Pl (AlgebraicClosure ℚ) K,
      pull W₁ γ P x • sp W₂ x (mp W₂ (AlgebraicClosure ℚ) (IsScalarTower.toAlgHom _ L' K) γ') = 0) ∧
    (∀ P : Pt W₂ (AlgebraicClosure ℚ), IsOfFinAddOrder P → ∑ᶠ x : Pl (AlgebraicClosure ℚ) K,
      pull W₂ γ' P x • sp W₁ x (mp W₁ (AlgebraicClosure ℚ) (IsScalarTower.toAlgHom _ L K) γ) = 0) := by
  refine ⟨fun P P' hP hP' h => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · have e : m7_al K hγ P = m7_al K hγ' P' := by
      refine QuotientAddGroup.eq.2 (neg_mem_iff.1 ?_)
      obtain ⟨g, hg, e⟩ := h
      refine ⟨g, hg, fun x => (e x).symm ▸ ?_⟩
      change -(-(pull W₁ γ P x) + pull W₂ γ' P' x) = _
      ring
    exact (QuotientAddGroup.eq_zero_iff _).1 (split _ (fun σ => m7_act (hτ σ))
      (fun σ => m7_act_inj (hτ σ)) (m7_al K hγ) (m7_al K hγ')
      (fun σ P => m7_al_gal hγ (hτ σ) (hφ σ) P) (fun σ P => m7_al_gal hγ' (hτ σ) (hφ' σ) P)
      P P' hP hP' e)
  · exact split _ (gal W₂) (fun σ => Function.LeftInverse.injective (m7_symm_apply W₂ σ))
      (m7_s hγ _) (AddMonoidHom.id _) (fun σ P => m7_s_gal hγ (hτ σ) (hφ σ) _ (hφ' σ) P)
      (fun _ _ => rfl) P _ hP ((m7_s hγ _).isOfFinAddOrder hP) rfl
  · exact split _ (gal W₁) (fun σ => Function.LeftInverse.injective (m7_symm_apply W₁ σ))
      (AddMonoidHom.id _) (m7_s hγ' _) (fun _ _ => rfl)
      (fun σ P => m7_s_gal hγ' (hτ σ) (hφ' σ) _ (hφ σ) P) _ P
      ((m7_s hγ' _).isOfFinAddOrder hP) hP rfl

end Galois

/-! ## 元の命題への接続 (M8) -/

section Bridge

open WeierstrassCurve
open scoped Classical

instance m8_ell₁ : W₁.IsElliptic := ⟨by
  rw [isUnit_iff_ne_zero]
  norm_num [W₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]⟩

instance m8_ell₂ : W₂.IsElliptic := ⟨by
  rw [isUnit_iff_ne_zero]
  norm_num [W₂, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]⟩

/-- 同時被覆とGalois作用がそろえば矛盾する -/
theorem m8_aux {K : Type} [Field K] [Algebra (AlgebraicClosure ℚ) K] [Algebra ℚ K]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) K] {f : (AlgebraicClosure ℚ)[X]} {t y : K}
    (H : Hyp f t y) (φ : Pt W₁ K) (φ' : Pt W₂ K)
    (hφ : φ ∉ (cst (AlgebraicClosure ℚ) K W₁).range)
    (hφ' : φ' ∉ (cst (AlgebraicClosure ℚ) K W₂).range)
    (τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → (K ≃ₐ[ℚ] K))
    (hτ : ∀ σ c, τ σ (algebraMap _ K c) = algebraMap _ K (σ c))
    (h : ∀ σ, mp W₁ ℚ (τ σ).toAlgHom φ = φ) (h' : ∀ σ, mp W₂ ℚ (τ σ).toAlgHom φ' = φ') :
    False := by
  have : FF (AlgebraicClosure ℚ) K := H.ff
  have e := gen_ellField W₁ (AlgebraicClosure ℚ)
  have e' := gen_ellField W₂ (AlgebraicClosure ℚ)
  obtain ⟨i, hi, hfin⟩ := gen_lift W₁ (AlgebraicClosure ℚ) K φ hφ
  obtain ⟨i', hi', hfin'⟩ := gen_lift W₂ (AlgebraicClosure ℚ) K φ' hφ'
  generalize gen W₁ (AlgebraicClosure ℚ) = γ at e hi
  generalize gen W₂ (AlgebraicClosure ℚ) = γ' at e' hi'
  let _ := i.toRingHom.toAlgebra
  let _ := i'.toRingHom.toAlgebra
  have : IsScalarTower (AlgebraicClosure ℚ) (EL W₁ (AlgebraicClosure ℚ)) K :=
    IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  have : IsScalarTower (AlgebraicClosure ℚ) (EL W₂ (AlgebraicClosure ℚ)) K :=
    IsScalarTower.of_algebraMap_eq fun c => (i'.commutes c).symm
  have : FiniteDimensional (EL W₁ (AlgebraicClosure ℚ)) K := hfin
  have : FiniteDimensional (EL W₂ (AlgebraicClosure ℚ)) K := hfin'
  have q : IsScalarTower.toAlgHom (AlgebraicClosure ℚ) (EL W₁ (AlgebraicClosure ℚ)) K = i :=
    AlgHom.ext fun _ => rfl
  have q' : IsScalarTower.toAlgHom (AlgebraicClosure ℚ) (EL W₂ (AlgebraicClosure ℚ)) K = i' :=
    AlgHom.ext fun _ => rfl
  obtain ⟨h₁, h₂, h₃⟩ := galois e e' τ hτ (fun σ => by rw [q, hi]; exact h σ)
    (fun σ => by rw [q', hi']; exact h' σ)
  exact core W₁ W₂ H e e' (fun n hn => card_torsion W₁ n hn) (fun n hn => card_torsion W₂ n hn)
    h₁ h₂ h₃

/-- 方程式の解から、定数でなく、係数体を動かす自己同型で固定される点を作る -/
theorem m8_point {K A : Type} [Field K] [Algebra (AlgebraicClosure ℚ) K] [Algebra ℚ K]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) K] [CommRing A] [Algebra ℚ A] (ρ : A →+* K)
    (hρ : Function.Injective ρ) (W : WeierstrassCurve ℚ) [W.IsElliptic] (a b : ℤ)
    (hW : W = ⟨0, 0, 0, a, b⟩) (x y : A) (hx : Transcendental ℚ x)
    (h : y ^ 2 = x ^ 3 + (a : A) * x + b) :
    ∃ φ : Pt W K, φ ∉ (cst (AlgebraicClosure ℚ) K W).range ∧
      ∀ τ : K ≃ₐ[ℚ] K, (∀ c, τ (ρ c) = ρ c) → mp W ℚ τ.toAlgHom φ = φ := by
  have e : (W.baseChange K).toAffine.Equation (ρ x) (ρ y) := by
    rw [Affine.equation_iff]
    have := congrArg ρ h
    simp only [map_pow, map_add, map_mul, map_intCast] at this
    subst hW
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast]
    linear_combination this
  have : (W.baseChange K).IsElliptic := inferInstanceAs (W.map (algebraMap ℚ K)).IsElliptic
  have n : (W.baseChange K).toAffine.Nonsingular (ρ x) (ρ y) :=
    (Affine.equation_iff_nonsingular (W := (W.baseChange K).toAffine)).mp e
  refine ⟨.some _ _ n, ?_, fun τ hτ => ?_⟩
  · rintro ⟨P, hP⟩
    rcases P with _ | ⟨u, v, huv⟩
    · exact Affine.Point.some_ne_zero n (hP.symm.trans (map_zero (cst (AlgebraicClosure ℚ) K W)))
    · rw [cst, mp, Affine.Point.map_some, Affine.Point.some.injEq] at hP
      have hu : IsAlgebraic ℚ u := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic u
      obtain ⟨p, hp0, hp⟩ := hu
      refine hx ⟨p, hp0, hρ ?_⟩
      have h1 : ρ (aeval x p) = aeval (ρ x) p := by
        have := Polynomial.hom_eval₂ p (algebraMap ℚ A) ρ x
        rw [aeval_def, this, aeval_def]
        congr 1
        exact Subsingleton.elim _ _
      rw [h1, map_zero, ← hP.1]
      have h2 : aeval (Algebra.ofId (AlgebraicClosure ℚ) K u) p =
          algebraMap (AlgebraicClosure ℚ) K (aeval u p) := by
        rw [Algebra.ofId_apply, aeval_algebraMap_apply]
      rw [h2, hp, map_zero]
  · rw [mp, Affine.Point.map_some]
    simp only [Affine.Point.some.injEq]
    exact ⟨hτ _, hτ _⟩

/-- 平方因子なしで次数が正なら`X² - f`は既約 -/
theorem m8_irr (F : Type) [Field F] (f : F[X]) (hf : Squarefree f) (hd : 0 < f.natDegree) :
    Irreducible (X ^ 2 - C (algebraMap F[X] (RatFunc F) f) : (RatFunc F)[X]) := by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := F[X])
    (x := b) two_pos (by rw [hb]; exact isIntegral_algebraMap)
  rw [← map_pow] at hb
  have hp : p ^ 2 = f := RatFunc.algebraMap_injective F hb
  have hu : IsUnit p := hf p ⟨1, by rw [← hp]; ring⟩
  rw [← hp, natDegree_pow, natDegree_eq_zero_of_isUnit hu] at hd
  exact absurd hd (by norm_num)

/-- `k(t)`に`f`の平方根を添加した環 -/
abbrev HF (F : Type) [Field F] (f : F[X]) : Type :=
  AdjoinRoot (X ^ 2 - C (algebraMap F[X] (RatFunc F) f) : (RatFunc F)[X])

theorem m8_hyp (F : Type) [Field F] (f : F[X]) (hf : Squarefree f)
    (hd : f.natDegree = 5 ∨ f.natDegree = 6)
    [Fact (Irreducible (X ^ 2 - C (algebraMap F[X] (RatFunc F) f) : (RatFunc F)[X]))] :
    Hyp (k := F) (K := HF F f) f (algebraMap (RatFunc F) (HF F f) RatFunc.X) (AdjoinRoot.root _) := by
  have hae : ∀ p : F[X], aeval (algebraMap (RatFunc F) (HF F f) RatFunc.X) p =
      algebraMap (RatFunc F) (HF F f) (algebraMap F[X] (RatFunc F) p) := fun p => by
    rw [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  refine ⟨hf, hd, ?_, ?_, ?_⟩
  · rw [transcendental_iff_injective]
    intro p q hpq
    have hpq' : aeval (algebraMap (RatFunc F) (HF F f) RatFunc.X) p =
      aeval (algebraMap (RatFunc F) (HF F f) RatFunc.X) q := hpq
    rw [hae, hae] at hpq'
    exact RatFunc.algebraMap_injective F ((algebraMap (RatFunc F) (HF F f)).injective hpq')
  · rw [hae]
    have := AdjoinRoot.eval₂_root (X ^ 2 - C (algebraMap F[X] (RatFunc F) f) : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at this
    exact this
  · rw [eq_top_iff]
    intro z _
    set S := IntermediateField.adjoin F
      {algebraMap (RatFunc F) (HF F f) RatFunc.X, AdjoinRoot.root _}
    have ht : algebraMap (RatFunc F) (HF F f) RatFunc.X ∈ S :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hy : AdjoinRoot.root _ ∈ S := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hp : ∀ p : F[X], algebraMap (RatFunc F) (HF F f) (algebraMap F[X] (RatFunc F) p) ∈ S :=
      fun p => by
        rw [← hae]
        exact (IntermediateField.aeval_coe S ⟨_, ht⟩ p) ▸ (aeval (⟨_, ht⟩ : S) p).2
    have hr : ∀ r : RatFunc F, algebraMap (RatFunc F) (HF F f) r ∈ S := fun r => by
      rw [← RatFunc.num_div_denom r, map_div₀]
      exact S.div_mem (hp _) (hp _)
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact S.add_mem (hp trivial) (hq trivial)
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
        exact S.mul_mem (hr a) (pow_mem hy n)

/-- 係数の準同型が引き起こす有理関数体の準同型 -/
def m8_rat {F F' : Type} [Field F] [Field F'] (j : F →+* F') : RatFunc F →+* RatFunc F' :=
  IsFractionRing.map (A := F[X]) (B := F'[X]) (j := mapRingHom j) (map_injective j j.injective)

theorem m8_rat_apply {F F' : Type} [Field F] [Field F'] (j : F →+* F') (p : F[X]) :
    m8_rat j (algebraMap F[X] (RatFunc F) p) = algebraMap F'[X] (RatFunc F') (p.map j) :=
  IsLocalization.map_eq (M := nonZeroDivisors F[X]) (T := nonZeroDivisors F'[X])
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (map_injective j j.injective)) p

/-- 係数の準同型が引き起こす`HF`の準同型 -/
def m8_map {F F' : Type} [Field F] [Field F'] (j : F →+* F') (f : F[X]) (f' : F'[X])
    (h : f.map j = f') : HF F f →+* HF F' f' :=
  AdjoinRoot.map (m8_rat j) _ _ (by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, m8_rat_apply, h])

theorem m8_map_of {F F' : Type} [Field F] [Field F'] (j : F →+* F') (f : F[X]) (f' : F'[X])
    (h : f.map j = f') (p : F[X]) :
    m8_map j f f' h (AdjoinRoot.of _ (algebraMap F[X] (RatFunc F) p)) =
      AdjoinRoot.of _ (algebraMap F'[X] (RatFunc F') (p.map j)) := by
  rw [m8_map, AdjoinRoot.map_of, m8_rat_apply]

theorem m8_map_root {F F' : Type} [Field F] [Field F'] (j : F →+* F') (f : F[X]) (f' : F'[X])
    (h : f.map j = f') : m8_map j f f' h (AdjoinRoot.root _) = AdjoinRoot.root _ := by
  rw [m8_map, AdjoinRoot.map_root]

theorem m8_ext {F S : Type} [Field F] [CommRing S] {f : F[X]} (u v : HF F f →+* S)
    (h : ∀ p : F[X], u (AdjoinRoot.of _ (algebraMap F[X] (RatFunc F) p)) =
      v (AdjoinRoot.of _ (algebraMap F[X] (RatFunc F) p)))
    (h' : u (AdjoinRoot.root _) = v (AdjoinRoot.root _)) : u = v :=
  AdjoinRoot.ringHom_ext (IsLocalization.ringHom_ext (nonZeroDivisors F[X]) (RingHom.ext h)) h'

theorem m8_final (f : ℚ[X]) (hf : Squarefree f) (hd : f.natDegree = 5 ∨ f.natDegree = 6)
    (x y : HF ℚ f) (hx : Transcendental ℚ x) (h : y ^ 2 = x ^ 3 + ((-1 : ℤ) : HF ℚ f) * x + (0 : ℤ))
    (x' y' : HF ℚ f) (hx' : Transcendental ℚ x')
    (h' : y' ^ 2 = x' ^ 3 + ((1 : ℤ) : HF ℚ f) * x' + (1 : ℤ)) : False := by
  set g : (AlgebraicClosure ℚ)[X] := f.map (algebraMap ℚ (AlgebraicClosure ℚ)) with hg
  have hgs : Squarefree g := ((PerfectField.separable_iff_squarefree.mpr hf).map).squarefree
  have hgd : g.natDegree = 5 ∨ g.natDegree = 6 := by rwa [hg, natDegree_map]
  have : Fact (Irreducible (X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) f) : (RatFunc ℚ)[X])) :=
    ⟨m8_irr ℚ f hf (by omega)⟩
  have : Fact (Irreducible (X ^ 2 - C (algebraMap (AlgebraicClosure ℚ)[X]
      (RatFunc (AlgebraicClosure ℚ)) g) : (RatFunc (AlgebraicClosure ℚ))[X])) :=
    ⟨m8_irr _ g hgs (by omega)⟩
  have H := m8_hyp (AlgebraicClosure ℚ) g hgs hgd
  let ρ : HF ℚ f →+* HF (AlgebraicClosure ℚ) g := m8_map (algebraMap ℚ _) f g rfl
  have fix (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
      g.map (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) = g := by
    rw [hg, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  let T (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
      HF (AlgebraicClosure ℚ) g →+* HF (AlgebraicClosure ℚ) g := m8_map (σ : _ →+* _) g g (fix σ)
  have inv (σ) : (T σ).comp (T σ.symm) = RingHom.id _ := by
    refine m8_ext _ _ (fun p => ?_) ?_
    · simp only [T, RingHom.comp_apply, m8_map_of, RingHom.id_apply, Polynomial.map_map]
      congr 2
      convert Polynomial.map_id
      ext c
      simp
    · simp only [T, RingHom.comp_apply, m8_map_root, RingHom.id_apply]
  let τ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
      HF (AlgebraicClosure ℚ) g ≃ₐ[ℚ] HF (AlgebraicClosure ℚ) g :=
    (RingEquiv.ofRingHom (T σ) (T σ.symm) (inv σ) (inv σ.symm)).toRatAlgEquiv
  have hτ (σ) (c) : τ σ c = T σ c := rfl
  have hρ (σ) (c) : τ σ (ρ c) = ρ c := by
    rw [hτ]
    refine congrArg (fun u : HF ℚ f →+* HF (AlgebraicClosure ℚ) g => u c)
      (m8_ext ((T σ).comp ρ) ρ (fun p => ?_) ?_)
    · simp only [T, ρ, RingHom.comp_apply, m8_map_of, Polynomial.map_map]
      congr 3
      exact Subsingleton.elim _ _
    · simp only [T, ρ, RingHom.comp_apply, m8_map_root]
  obtain ⟨φ, hφ, hφτ⟩ := m8_point ρ ρ.injective W₁ (-1) 0 (by simp [W₁]) x y hx h
  obtain ⟨φ', hφ', hφτ'⟩ := m8_point ρ ρ.injective W₂ 1 1 (by simp [W₂]) x' y' hx' h'
  refine m8_aux H φ φ' hφ hφ' τ (fun σ c => ?_) (fun σ => hφτ _ (hρ σ)) (fun σ => hφτ' _ (hρ σ))
  have hc (c : AlgebraicClosure ℚ) : algebraMap (AlgebraicClosure ℚ) (HF (AlgebraicClosure ℚ) g) c =
      AdjoinRoot.of _ (algebraMap _ (RatFunc (AlgebraicClosure ℚ)) (C c)) := rfl
  rw [hτ, hc, hc, m8_map_of, map_C]
  rfl

end Bridge

end

end G2

theorem OMA.solution : type_of% @OMA.S_mo_280910.main := by
  rintro ⟨f, hf, hd, ⟨x, y, hx, h⟩, ⟨x', y', hx', h'⟩⟩
  exact G2.m8_final f hf hd x y hx h x' y' hx' h'
