import OMAReductions.R_mo_358187_R1

namespace OMA.P_mo_358187_R1_H3

open Polynomial Filter Topology Set
open scoped Classical

-- ============================================================================
-- Section 1: Factorization over RatFunc ℚ, Denominator Clearing, Monic Transform
-- ============================================================================

private lemma rat_poly_clear_den (p : ℚ[X]) :
    ∃ (m : ℕ) (q : ℤ[X]), 0 < m ∧ q.map (Int.castRingHom ℚ) = C (m : ℚ) * p := by
  let m : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hm_pos : 0 < m := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hdvd : ∀ i, (p.coeff i).den ∣ m := fun i => by
    by_cases hi : i ∈ p.support
    · exact Finset.dvd_prod_of_mem _ hi
    · have h0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0]; simp
  let q : ℤ[X] := ∑ i ∈ p.support, Polynomial.monomial i
    ((m / (p.coeff i).den : ℕ) * (p.coeff i).num)
  refine ⟨m, q, hm_pos, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [q]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, map_mul, map_natCast, eq_intCast]
      have hmul : (m / (p.coeff i).den : ℕ) * (p.coeff i).den = m := Nat.div_mul_cancel (hdvd i)
      have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff i).den_nz
      calc ((m / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).num : ℚ)
          = ((m / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) *
              (((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ)) := by field_simp
        _ = (m : ℚ) * p.coeff i := by
            rw [← Nat.cast_mul, hmul, Rat.num_div_den]
    · intro j _ hji; simp [hji]
    · intro hni; exact (hni hi).elim
  · rw [Finset.sum_eq_zero fun j hj => if_neg (fun (h : j = i) => hi (h ▸ hj))]
    have h0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    simp [h0]

private lemma bivar_rat_clear_den (P : Polynomial ℚ[X]) :
    ∃ (m : ℕ) (Q : Polynomial ℤ[X]), 0 < m ∧
      Q.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) = C (C (m : ℚ)) * P := by
  choose ms qs hms_pos hqs_eq using fun i => rat_poly_clear_den (P.coeff i)
  let m : ℕ := ∏ i ∈ P.support, ms i
  have hm_pos : 0 < m := Finset.prod_pos fun i _ => hms_pos i
  let Q : Polynomial ℤ[X] := ∑ i ∈ P.support, Polynomial.monomial i
    (C ((m / ms i : ℕ) : ℤ) * qs i)
  refine ⟨m, Q, hm_pos, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [Q]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
        hqs_eq i, ← mul_assoc, ← Polynomial.C_mul]
      simp only [eq_intCast, Int.cast_natCast, ← Nat.cast_mul]
      rw [Nat.div_mul_cancel (Finset.dvd_prod_of_mem ms hi)]
    · intro j _ hji; simp [hji]
    · intro hni; exact (hni hi).elim
  · rw [Finset.sum_eq_zero fun j hj => if_neg (fun (h : j = i) => hi (h ▸ hj))]
    have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    simp [h0]

private lemma ratfunc_poly_clear_den (g : Polynomial (RatFunc ℚ)) :
    ∃ (d : ℚ[X]) (G : Polynomial ℚ[X]), d ≠ 0 ∧
      G.map (algebraMap ℚ[X] (RatFunc ℚ)) = C (algebraMap ℚ[X] (RatFunc ℚ) d) * g := by
  have hsurj : ∀ i, ∃ (num den : ℚ[X]), den ≠ 0 ∧
      g.coeff i * algebraMap ℚ[X] (RatFunc ℚ) den = algebraMap ℚ[X] (RatFunc ℚ) num := fun i => by
    obtain ⟨⟨num, ⟨den, hden⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors ℚ[X]) (g.coeff i)
    exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, h⟩
  choose num den hden_ne hden_eq using hsurj
  let d : ℚ[X] := ∏ i ∈ g.support, den i
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
  let G : Polynomial ℚ[X] := ∑ i ∈ g.support, Polynomial.monomial i
    ((∏ j ∈ g.support.erase i, den j) * num i)
  refine ⟨d, G, hd_ne, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [G]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hi : i ∈ g.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, map_mul]
      rw [← hden_eq i]
      have hprod : (∏ j ∈ g.support.erase i, den j) * den i = d := by
        rw [mul_comm]; exact Finset.mul_prod_erase g.support den hi
      rw [← hprod, map_mul]
      ring
    · intro j _ hji; simp [hji]
    · intro hni; exact (hni hi).elim
  · rw [Finset.sum_eq_zero fun j hj => if_neg (fun (h : j = i) => hi (h ▸ hj))]
    have h0 : g.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    simp [h0]

private lemma ratfunc_poly_factor_list (f : Polynomial (RatFunc ℚ)) (hf : f ≠ 0) :
    ∃ (c : RatFunc ℚ) (L : List (Polynomial (RatFunc ℚ))),
      c ≠ 0 ∧ (∀ g ∈ L, Irreducible g) ∧ f = C c * L.prod := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0
      have hfc : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
      have hc0 : f.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hfc; exact hf hfc
      exact ⟨f.coeff 0, [], hc0, by simp, by simpa using hfc⟩
    · by_cases hirr : Irreducible f
      · exact ⟨1, [f], one_ne_zero, by simpa using hirr, by simp⟩
      · have hnotu : ¬ IsUnit f := by
          intro hu
          have := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        have hred : ∃ a b, f = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
          by_contra h
          push Not at h
          exact hirr ⟨hnotu, fun a b hab => by
            by_cases ha : IsUnit a
            · exact Or.inl ha
            · exact Or.inr (h a b hab ha)⟩
        obtain ⟨a, b, hab, ha_nu, hb_nu⟩ := hred
        have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hf hab
        have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hf hab
        have ha_pos : 0 < a.natDegree := by
          by_contra h; push Not at h
          have h0' : a.natDegree = 0 := Nat.eq_zero_of_le_zero h
          have heq := Polynomial.eq_C_of_natDegree_eq_zero h0'
          have hc0 : a.coeff 0 ≠ 0 := by intro hc; rw [hc, map_zero] at heq; exact ha0 heq
          exact ha_nu (heq ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
        have hb_pos : 0 < b.natDegree := by
          by_contra h; push Not at h
          have h0' : b.natDegree = 0 := Nat.eq_zero_of_le_zero h
          have heq := Polynomial.eq_C_of_natDegree_eq_zero h0'
          have hc0 : b.coeff 0 ≠ 0 := by intro hc; rw [hc, map_zero] at heq; exact hb0 heq
          exact hb_nu (heq ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
        have hdeg : a.natDegree + b.natDegree = n := by
          rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hn]
        obtain ⟨ca, La, hca, hLa_irr, hLa_eq⟩ := ih a.natDegree (by omega) a ha0 rfl
        obtain ⟨cb, Lb, hcb, hLb_irr, hLb_eq⟩ := ih b.natDegree (by omega) b hb0 rfl
        refine ⟨ca * cb, La ++ Lb, mul_ne_zero hca hcb, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with h1 | h2
          · exact hLa_irr g h1
          · exact hLb_irr g h2
        · rw [hab, hLa_eq, hLb_eq, List.prod_append, map_mul]
          ring

private lemma rat_root_of_monic_int {p : ℤ[X]} (hp : p.Monic) {z : ℚ}
    (hz : (p.map (Int.castRingHom ℚ)).eval z = 0) : ∃ m : ℤ, (m : ℚ) = z := by
  let d := p.natDegree
  have hden_pos : (0 : ℚ) < (z.den : ℚ) := Nat.cast_pos.mpr z.pos
  have hden_ne : (z.den : ℚ) ≠ 0 := hden_pos.ne'
  have heval : (p.map (Int.castRingHom ℚ)).eval z =
      ∑ k ∈ Finset.range (d + 1), (p.coeff k : ℚ) * z ^ k := by
    rw [Polynomial.eval_eq_sum_range' (n := d + 1)]
    · refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; rfl
    · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [heval, Finset.sum_range_succ, hp.coeff_natDegree, Int.cast_one, one_mul] at hz
  have hmul : ((z.num : ℤ) ^ d +
      ∑ k ∈ Finset.range d, p.coeff k * (z.num : ℤ) ^ k * (z.den : ℤ) ^ (d - k) : ℤ) = 0 := by
    have hq : (((z.num : ℤ) ^ d +
        ∑ k ∈ Finset.range d, p.coeff k * (z.num : ℤ) ^ k * (z.den : ℤ) ^ (d - k) : ℤ) : ℚ) = 0 := by
      push_cast
      have hz_mul : z * (z.den : ℚ) = (z.num : ℚ) := by
        calc z * (z.den : ℚ) = ((z.num : ℚ) / (z.den : ℚ)) * (z.den : ℚ) :=
              congrArg (· * (z.den : ℚ)) (Rat.num_div_den z).symm
          _ = (z.num : ℚ) := div_mul_cancel₀ _ hden_ne
      have h1 : (∑ k ∈ Finset.range d, (p.coeff k : ℚ) * z ^ k + z ^ d) * (z.den : ℚ) ^ d = 0 := by
        rw [hz, zero_mul]
      rw [← h1, add_mul, Finset.sum_mul, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkd : k ≤ d := le_of_lt (Finset.mem_range.mp hk)
        have hsplit : (z.den : ℚ) ^ d = (z.den : ℚ) ^ k * (z.den : ℚ) ^ (d - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkd]
        rw [hsplit]
        calc (p.coeff k : ℚ) * (z.num : ℚ) ^ k * (z.den : ℚ) ^ (d - k)
            = (p.coeff k : ℚ) * (z * (z.den : ℚ)) ^ k * (z.den : ℚ) ^ (d - k) := by rw [hz_mul]
          _ = (p.coeff k : ℚ) * z ^ k * ((z.den : ℚ) ^ k * (z.den : ℚ) ^ (d - k)) := by
              rw [mul_pow]; ring
      · rw [← mul_pow, hz_mul]
    exact_mod_cast hq
  have hdvd_int : (z.den : ℤ) ∣ (z.num : ℤ) ^ d := by
    have hsum_dvd : (z.den : ℤ) ∣ ∑ k ∈ Finset.range d, p.coeff k * (z.num : ℤ) ^ k * (z.den : ℤ) ^ (d - k) := by
      refine Finset.dvd_sum fun k hk => ?_
      have hpos : 1 ≤ d - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hneg : (z.num : ℤ) ^ d = -(∑ k ∈ Finset.range d, p.coeff k * (z.num : ℤ) ^ k * (z.den : ℤ) ^ (d - k)) := by
      linarith
    rw [hneg]
    exact dvd_neg.mpr hsum_dvd
  have hdvd_nat : z.den ∣ z.num.natAbs ^ d := by
    have h := Int.natCast_dvd.mp hdvd_int
    rwa [Int.natAbs_pow] at h
  have hcop : Nat.Coprime z.den (z.num.natAbs ^ d) := (z.reduced.symm).pow_right d
  have hden1 : z.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  refine ⟨z.num, ?_⟩
  conv_rhs => rw [← Rat.num_div_den z]
  rw [hden1, Nat.cast_one, div_one]

-- Canonical embedding ℤ[X][Z] → (RatFunc ℚ)[Z]
private noncomputable def toRatFuncPoly : Polynomial ℤ[X] →+* Polynomial (RatFunc ℚ) :=
  Polynomial.mapRingHom ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))

private lemma toRatFuncPoly_injective : Function.Injective toRatFuncPoly := by
  have h1 : Function.Injective ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) :=
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp (Polynomial.map_injective _ Int.cast_injective)
  exact Polynomial.map_injective _ h1

-- Monic transform of H : Polynomial ℤ[X] of degree d ≥ 2
private noncomputable def monicTransform (H : Polynomial ℤ[X]) : Polynomial ℤ[X] :=
  let d := H.natDegree
  let a := H.leadingCoeff
  Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.monomial k (a ^ (d - 1 - k) * H.coeff k)

private lemma monicTransform_monic {H : Polynomial ℤ[X]} (hd : 1 ≤ H.natDegree) :
    (monicTransform H).Monic ∧ (monicTransform H).natDegree = H.natDegree := by
  let d := H.natDegree
  let S : Polynomial ℤ[X] := ∑ k ∈ Finset.range d, Polynomial.monomial k (H.leadingCoeff ^ (d - 1 - k) * H.coeff k)
  have hS_deg : S.natDegree < d ∨ S = 0 := by
    by_cases h0 : S = 0
    · exact Or.inr h0
    · left
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      change (Finset.range d).sup (fun k => (Polynomial.monomial k (H.leadingCoeff ^ (d - 1 - k) * H.coeff k)).natDegree) < d
      rw [Finset.sup_lt_iff (by omega : 0 < d)]
      intro k hk
      exact (Polynomial.natDegree_monomial_le _).trans_lt (Finset.mem_range.mp hk)
  have hdeg_lt : S.degree < (Polynomial.X ^ d : Polynomial ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    rcases hS_deg with hlt | h0
    · exact (Polynomial.degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr hlt)
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
  have hmon : (monicTransform H).Monic := by
    change (Polynomial.X ^ d + S).Monic
    exact (Polynomial.monic_X_pow d).add_of_left hdeg_lt
  have hdeg : (monicTransform H).natDegree = d := by
    change (Polynomial.X ^ d + S).natDegree = d
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  exact ⟨hmon, hdeg⟩

private lemma monicTransform_eval_scale {H : Polynomial ℤ[X]} (hd : 1 ≤ H.natDegree)
    (t : ℚ) (y : ℚ) :
    let a : ℚ := (H.leadingCoeff.map (Int.castRingHom ℚ)).eval t
    let ev : ℤ[X] →+* ℚ := (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    ((monicTransform H).map ev).eval (a * y) = a ^ (H.natDegree - 1) * (H.map ev).eval y := by
  intro a ev
  let d := H.natDegree
  have ha : a = ev H.leadingCoeff := rfl
  rw [monicTransform, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum]
  have hHeval : (H.map ev).eval y =
      ∑ k ∈ Finset.range d, ev (H.coeff k) * y ^ k + a * y ^ d := by
    rw [Polynomial.eval_eq_sum_range' (n := d + 1)]
    · rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]
      · rw [Polynomial.coeff_map]; rfl
    · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [hHeval, mul_add, add_comm]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow, ← ha, mul_pow]
    have hkd : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    have hpow : a ^ (d - 1 - k) * a ^ k = a ^ (d - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hkd]
    calc a ^ (d - 1 - k) * ev (H.coeff k) * (a ^ k * y ^ k)
        = (a ^ (d - 1 - k) * a ^ k) * (ev (H.coeff k) * y ^ k) := by ring
      _ = a ^ (d - 1) * (ev (H.coeff k) * y ^ k) := by rw [hpow]
  · rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]

private lemma monicTransform_irreducible {H : Polynomial ℤ[X]} (hd : 2 ≤ H.natDegree)
    (hirr : Irreducible (toRatFuncPoly H)) :
    Irreducible (toRatFuncPoly (monicTransform H)) := by
  let K := RatFunc ℚ
  let φ : ℤ[X] →+* K := (algebraMap ℚ[X] K).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hφ_inj : Function.Injective φ :=
    (IsFractionRing.injective ℚ[X] K).comp (Polynomial.map_injective _ Int.cast_injective)
  have hH_ne : H ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hd; omega
  have ha_ne : φ H.leadingCoeff ≠ 0 := by
    intro h; exact Polynomial.leadingCoeff_ne_zero.mpr hH_ne (hφ_inj (h.trans (map_zero φ).symm))
  let a : K := φ H.leadingCoeff
  let d := H.natDegree
  let e : Polynomial K ≃+* Polynomial K :=
    { toFun := fun P => P.comp (C a * Polynomial.X)
      invFun := fun P => P.comp (C a⁻¹ * Polynomial.X)
      left_inv := fun P => by
        dsimp only
        rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha_ne, map_one, one_mul, Polynomial.comp_X]
      right_inv := fun P => by
        dsimp only
        rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha_ne, map_one, one_mul, Polynomial.comp_X]
      map_mul' := fun P Q => Polynomial.mul_comp P Q _
      map_add' := fun P Q => Polynomial.add_comp }
  have he_eq : e (toRatFuncPoly (monicTransform H)) = C (a ^ (d - 1)) * toRatFuncPoly H := by
    change (toRatFuncPoly (monicTransform H)).comp (C a * Polynomial.X) = _
    have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → Polynomial K) (q : Polynomial K),
        (∑ k ∈ s, f k).comp q = ∑ k ∈ s, (f k).comp q := fun s f q => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih => rw [Finset.sum_cons, Polynomial.add_comp, ih, Finset.sum_cons]
    dsimp only [monicTransform, toRatFuncPoly]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      hsum_comp]
    have hHsum : Polynomial.map φ H =
        ∑ k ∈ Finset.range d, C (φ (H.coeff k)) * Polynomial.X ^ k + C a * Polynomial.X ^ d := by
      rw [Polynomial.as_sum_range' (Polynomial.map φ H) (d + 1)
        (Nat.lt_succ_of_le Polynomial.natDegree_map_le), Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by
          rw [Polynomial.coeff_map, Polynomial.C_mul_X_pow_eq_monomial]
      · rw [Polynomial.coeff_map, Polynomial.C_mul_X_pow_eq_monomial]; rfl
    rw [hHsum, mul_add, add_comm]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        map_mul, map_pow, mul_pow]
      have hkd : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      have hpow : a ^ (d - 1 - k) * a ^ k = a ^ (d - 1) := by
        rw [← pow_add, Nat.sub_add_cancel hkd]
      calc C (a ^ (d - 1 - k) * φ (H.coeff k)) * (C a ^ k * Polynomial.X ^ k)
          = C (a ^ (d - 1 - k) * a ^ k) * (C (φ (H.coeff k)) * Polynomial.X ^ k) := by
              simp only [map_mul, map_pow]; ring
        _ = C (a ^ (d - 1)) * (C (φ (H.coeff k)) * Polynomial.X ^ k) := by rw [hpow]
    · rw [mul_pow, ← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d),
        map_pow]
  have hirr_rhs : Irreducible (C (a ^ (d - 1)) * toRatFuncPoly H) := by
    have hu : IsUnit (C (a ^ (d - 1)) : Polynomial K) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha_ne))
    exact (Associated.irreducible_iff ⟨hu.unit, by rw [mul_comm]; rfl⟩).mp hirr
  rw [← he_eq] at hirr_rhs
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr_rhs

-- ============================================================================
-- Section 2: Partial Derivatives, Real Evaluation, Implicit Derivative Sequence, Bezout
-- ============================================================================

private noncomputable def dZ (G : Polynomial ℤ[X]) : Polynomial ℤ[X] :=
  G.derivative

private noncomputable def dT (G : Polynomial ℤ[X]) : Polynomial ℤ[X] :=
  ∑ k ∈ G.support, Polynomial.monomial k (G.coeff k).derivative

private noncomputable def evalR (G : Polynomial ℤ[X]) (t z : ℝ) : ℝ :=
  (G.map ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)))).eval z

private lemma evalR_add (G₁ G₂ : Polynomial ℤ[X]) (t z : ℝ) :
    evalR (G₁ + G₂) t z = evalR G₁ t z + evalR G₂ t z := by
  simp [evalR]

private lemma evalR_sub (G₁ G₂ : Polynomial ℤ[X]) (t z : ℝ) :
    evalR (G₁ - G₂) t z = evalR G₁ t z - evalR G₂ t z := by
  simp [evalR]

private lemma evalR_neg (G : Polynomial ℤ[X]) (t z : ℝ) :
    evalR (-G) t z = -evalR G t z := by
  simp [evalR]

private lemma evalR_mul (G₁ G₂ : Polynomial ℤ[X]) (t z : ℝ) :
    evalR (G₁ * G₂) t z = evalR G₁ t z * evalR G₂ t z := by
  simp [evalR]

private lemma evalR_C (p : ℤ[X]) (t z : ℝ) :
    evalR (C p) t z = (p.map (Int.castRingHom ℝ)).eval t := by
  simp [evalR]

private lemma evalR_zsmul (m : ℤ) (G : Polynomial ℤ[X]) (t z : ℝ) :
    evalR (m • G) t z = (m : ℝ) * evalR G t z := by
  rw [zsmul_eq_mul, evalR_mul]
  have h1 : evalR (m : Polynomial ℤ[X]) t z = (m : ℝ) := by
    simp [evalR]
  rw [h1]

private lemma evalR_eq_sum (G : Polynomial ℤ[X]) (t z : ℝ) :
    evalR G t z = ∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval t * z ^ k := by
  unfold evalR
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [Finset.sum_subset (Polynomial.support_map_subset _ _)]
  · refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; rfl
  · intro k _ hk
    rw [Polynomial.notMem_support_iff.mp hk, zero_mul]

private lemma hasDerivAt_evalR_z (G : Polynomial ℤ[X]) (t z : ℝ) :
    HasDerivAt (fun w => evalR G t w) (evalR (dZ G) t z) z := by
  have h := Polynomial.hasDerivAt (G.map ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)))) z
  simpa [evalR, dZ, Polynomial.derivative_map] using h

private lemma hasDerivAt_evalR_t (G : Polynomial ℤ[X]) (t z : ℝ) :
    HasDerivAt (fun r => evalR G r z) (evalR (dT G) t z) t := by
  have h1 : (fun r => evalR G r z) =
      fun r => ∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval r * z ^ k :=
    funext fun r => evalR_eq_sum G r z
  rw [h1]
  have hd : HasDerivAt (fun r => ∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval r * z ^ k)
      (∑ k ∈ G.support, (((G.coeff k).map (Int.castRingHom ℝ)).derivative.eval t) * z ^ k) t :=
    HasDerivAt.fun_sum fun k _ => (Polynomial.hasDerivAt _ t).mul_const (z ^ k)
  refine hd.congr_deriv ?_
  dsimp only [dT]
  unfold evalR
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_monomial, Polynomial.eval_monomial]
  simp [Polynomial.derivative_map]

private lemma hasDerivAt_evalR_comp (G : Polynomial ℤ[X]) {y : ℝ → ℝ} {t y' : ℝ}
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun r => evalR G r (y r)) (evalR (dT G) t (y t) + evalR (dZ G) t (y t) * y') t := by
  have h1 : (fun r => evalR G r (y r)) =
      fun r => ∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval r * (y r) ^ k :=
    funext fun r => evalR_eq_sum G r (y r)
  rw [h1]
  have hd : HasDerivAt (fun r => ∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval r * (y r) ^ k)
      (∑ k ∈ G.support, (((G.coeff k).map (Int.castRingHom ℝ)).derivative.eval t * (y t) ^ k +
        ((G.coeff k).map (Int.castRingHom ℝ)).eval t * ((k : ℝ) * (y t) ^ (k - 1) * y'))) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hA := Polynomial.hasDerivAt ((G.coeff k).map (Int.castRingHom ℝ)) t
    have hB := hy.pow k
    simpa [mul_assoc] using hA.fun_mul hB
  refine hd.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · dsimp only [dT]; unfold evalR
    rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_monomial, Polynomial.eval_monomial]
    simp [Polynomial.derivative_map]
  · have hZ := (hasDerivAt_evalR_z G t (y t)).deriv
    have hZ2 : deriv (fun w => ∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval t * w ^ k) (y t) =
        ∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval t * ((k : ℝ) * (y t) ^ (k - 1)) := by
      have hd2 : HasDerivAt (fun w => ∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval t * w ^ k)
          (∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval t * ((k : ℝ) * (y t) ^ (k - 1))) (y t) :=
        HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k (y t)).const_mul _
      exact hd2.deriv
    have hfun : (fun w => evalR G t w) =
        fun w => ∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval t * w ^ k :=
      funext fun w => evalR_eq_sum G t w
    rw [hfun, hZ2] at hZ
    rw [← hZ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring

private lemma continuous_evalR (G : Polynomial ℤ[X]) :
    Continuous (fun p : ℝ × ℝ => evalR G p.1 p.2) := by
  have h : (fun p : ℝ × ℝ => evalR G p.1 p.2) =
      fun p => ∑ k ∈ G.support, ((G.coeff k).map (Int.castRingHom ℝ)).eval p.1 * p.2 ^ k :=
    funext fun p => evalR_eq_sum G p.1 p.2
  rw [h]
  exact continuous_finsetSum _ fun k _ =>
    ((Polynomial.continuous _).comp continuous_fst).mul (continuous_snd.pow k)

-- Implicit derivative numerator polynomials P_seq F k so that y^(k+1) = P_seq F k / (dZ F)^(2k+1)
private noncomputable def P_seq (F : Polynomial ℤ[X]) : ℕ → Polynomial ℤ[X]
  | 0 => -dT F
  | k + 1 =>
      (dT (P_seq F k) * dZ F - dZ (P_seq F k) * dT F) * dZ F -
        ((2 * k + 1 : ℕ) : ℤ) • (P_seq F k * (dT (dZ F) * dZ F - dZ (dZ F) * dT F))

private lemma real_poly_eventually_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    ∃ T : ℝ, ∀ t : ℝ, T < t → (p.map (Int.castRingHom ℝ)).eval t ≠ 0 := by
  have hpR : p.map (Int.castRingHom ℝ) ≠ 0 := by
    intro h; exact hp (Polynomial.map_injective _ Int.cast_injective (h.trans (Polynomial.map_zero _).symm))
  let S : Finset ℝ := (p.map (Int.castRingHom ℝ)).roots.toFinset
  refine ⟨if h : S.Nonempty then S.max' h else 0, fun t ht hroot => ?_⟩
  have htS : t ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpR).mpr hroot)
  have hne : S.Nonempty := ⟨t, htS⟩
  rw [dif_pos hne] at ht
  exact not_le_of_gt ht (Finset.le_max' S t htS)

-- Bezout dichotomies in (RatFunc ℚ)[Z]
private lemma bezout_dichotomy {F : Polynomial ℤ[X]} (hF_irr : Irreducible (toRatFuncPoly F))
    (G : Polynomial ℤ[X]) :
    (toRatFuncPoly F ∣ toRatFuncPoly G) ∨
      ∃ T : ℝ, ∀ t : ℝ, T < t → ∀ z : ℝ, evalR F t z = 0 → evalR G t z ≠ 0 := by
  by_cases hdvd : toRatFuncPoly F ∣ toRatFuncPoly G
  · exact Or.inl hdvd
  · right
    let K := RatFunc ℚ
    let FK := toRatFuncPoly F
    let GK := toRatFuncPoly G
    let g := EuclideanDomain.gcd FK GK
    have hg_unit : IsUnit g := by
      have hdivF : g ∣ FK := EuclideanDomain.gcd_dvd_left FK GK
      obtain ⟨q, hq⟩ := hdivF
      rcases hF_irr.isUnit_or_isUnit hq with hu | hqu
      · exact hu
      · exfalso
        have hF_dvd_g : FK ∣ g := by
          obtain ⟨u, hu⟩ := hqu
          refine ⟨(u⁻¹ : (Polynomial K)ˣ), ?_⟩
          rw [hq, mul_assoc, ← hu, Units.mul_inv, mul_one]
        exact hdvd (hF_dvd_g.trans (EuclideanDomain.gcd_dvd_right FK GK))
    obtain ⟨u, hu⟩ := hg_unit
    let U : Polynomial K := (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA FK GK
    let V : Polynomial K := (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB FK GK
    have hbez : U * FK + V * GK = 1 := by
      have h := EuclideanDomain.gcd_eq_gcd_ab FK GK
      calc U * FK + V * GK
          = (u⁻¹ : (Polynomial K)ˣ) * (FK * EuclideanDomain.gcdA FK GK + GK * EuclideanDomain.gcdB FK GK) := by
              dsimp only [U, V]; ring
        _ = (u⁻¹ : (Polynomial K)ˣ) * g := by rw [← h]
        _ = 1 := by rw [← hu, Units.inv_mul]
    obtain ⟨dU, UQ, hdU_ne, hUQ⟩ := ratfunc_poly_clear_den U
    obtain ⟨dV, VQ, hdV_ne, hVQ⟩ := ratfunc_poly_clear_den V
    obtain ⟨mU, UZ, hmU_pos, hUZ⟩ := bivar_rat_clear_den UQ
    obtain ⟨mV, VZ, hmV_pos, hVZ⟩ := bivar_rat_clear_den VQ
    let dQ : ℚ[X] := C (mU : ℚ) * C (mV : ℚ) * dU * dV
    have hdQ_ne : dQ ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hdU_ne) hdV_ne
      · exact Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hmU_pos.ne')
      · exact Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hmV_pos.ne')
    obtain ⟨mD, cZ, hmD_pos, hcZ⟩ := rat_poly_clear_den dQ
    have hcZ_ne : cZ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hcZ
      have hmD_ne : (C (mD : ℚ) : ℚ[X]) ≠ 0 := Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hmD_pos.ne')
      exact mul_ne_zero hmD_ne hdQ_ne hcZ.symm
    obtain ⟨m1, dUZ, hm1_pos, hdUZ⟩ := rat_poly_clear_den dU
    obtain ⟨m2, dVZ, hm2_pos, hdVZ⟩ := rat_poly_clear_den dV
    -- Build integer polynomials A, B and nonzero c0 : ℤ[X] with A * F + B * G = C c0
    let A : Polynomial ℤ[X] := C (C ((mD * m1 * mV : ℕ) : ℤ) * dVZ) * UZ
    let B : Polynomial ℤ[X] := C (C ((mD * m2 * mU : ℕ) : ℤ) * dUZ) * VZ
    let c0 : ℤ[X] := C ((m1 * m2 : ℕ) : ℤ) * cZ
    have hc0_ne : c0 ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast (mul_pos hm1_pos hm2_pos).ne')) hcZ_ne
    have hAB : A * F + B * G = C c0 := by
      apply toRatFuncPoly_injective
      have hmap_int_q : ∀ p : Polynomial ℤ[X],
          toRatFuncPoly p = (p.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map (algebraMap ℚ[X] (RatFunc ℚ)) := fun p => by
        dsimp only [toRatFuncPoly]
        rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
      have hUZ_K : toRatFuncPoly UZ = C (algebraMap ℚ[X] (RatFunc ℚ) (C (mU : ℚ) * dU)) * U := by
        rw [hmap_int_q, hUZ, Polynomial.map_mul, Polynomial.map_C, hUQ, ← mul_assoc,
          ← Polynomial.C_mul, ← map_mul]
      have hVZ_K : toRatFuncPoly VZ = C (algebraMap ℚ[X] (RatFunc ℚ) (C (mV : ℚ) * dV)) * V := by
        rw [hmap_int_q, hVZ, Polynomial.map_mul, Polynomial.map_C, hVQ, ← mul_assoc,
          ← Polynomial.C_mul, ← map_mul]
      have hc0_K : toRatFuncPoly (C c0) =
          C (algebraMap ℚ[X] (RatFunc ℚ) (C ((m1 * m2 * mD : ℕ) : ℚ) * dQ)) := by
        rw [hmap_int_q, Polynomial.map_C, Polynomial.map_C, Polynomial.coe_mapRingHom]
        dsimp only [c0]
        rw [Polynomial.map_mul, Polynomial.map_C, hcZ, ← mul_assoc, ← Polynomial.C_mul]
        congr 2
        simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]
      have hA_K : toRatFuncPoly A =
          C (algebraMap ℚ[X] (RatFunc ℚ) (C ((m1 * m2 * mD : ℕ) : ℚ) * dQ)) * U := by
        dsimp only [A]
        rw [map_mul, hUZ_K, hmap_int_q, Polynomial.map_C, Polynomial.map_C, Polynomial.coe_mapRingHom,
          Polynomial.map_mul, Polynomial.map_C, hdVZ, ← mul_assoc, ← Polynomial.C_mul, ← map_mul]
        congr 2; congr 1
        dsimp only [dQ]
        simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]
        ring
      have hB_K : toRatFuncPoly B =
          C (algebraMap ℚ[X] (RatFunc ℚ) (C ((m1 * m2 * mD : ℕ) : ℚ) * dQ)) * V := by
        dsimp only [B]
        rw [map_mul, hVZ_K, hmap_int_q, Polynomial.map_C, Polynomial.map_C, Polynomial.coe_mapRingHom,
          Polynomial.map_mul, Polynomial.map_C, hdUZ, ← mul_assoc, ← Polynomial.C_mul, ← map_mul]
        congr 2; congr 1
        dsimp only [dQ]
        simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]
        ring
      rw [map_add, map_mul toRatFuncPoly A F, map_mul toRatFuncPoly B G, hA_K, hB_K, hc0_K,
        mul_assoc _ U, mul_assoc _ V, ← mul_add, hbez, mul_one]
    obtain ⟨T, hT⟩ := real_poly_eventually_ne_zero hc0_ne
    refine ⟨T, fun t ht z hFz hGz => ?_⟩
    have h1 := congrArg (fun P => evalR P t z) hAB
    rw [evalR_add, evalR_mul A F, evalR_mul B G, evalR_C, hFz, hGz, mul_zero, mul_zero, add_zero] at h1
    exact hT t ht h1.symm

private lemma dvd_implies_evalR_zero {F G : Polynomial ℤ[X]}
    (hdvd : toRatFuncPoly F ∣ toRatFuncPoly G) :
    ∃ T : ℝ, ∀ t : ℝ, T < t → ∀ z : ℝ, evalR F t z = 0 → evalR G t z = 0 := by
  obtain ⟨Q, hQ⟩ := hdvd
  obtain ⟨dQ, QQ, hdQ_ne, hQQ⟩ := ratfunc_poly_clear_den Q
  obtain ⟨mQ, QZ, hmQ_pos, hQZ⟩ := bivar_rat_clear_den QQ
  obtain ⟨mD, dZ0, hmD_pos, hdZ0⟩ := rat_poly_clear_den dQ
  let c0 : ℤ[X] := C (mQ : ℤ) * dZ0
  have hc0_ne : c0 ≠ 0 := by
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast hmQ_pos.ne')) ?_
    intro h0; rw [h0, Polynomial.map_zero] at hdZ0
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hmD_pos.ne')) hdQ_ne hdZ0.symm
  have hmul : C c0 * G = F * (C (C (mD : ℤ)) * QZ) := by
    apply toRatFuncPoly_injective
    have hmap_int_q : ∀ p : Polynomial ℤ[X],
        toRatFuncPoly p = (p.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map (algebraMap ℚ[X] (RatFunc ℚ)) := fun p => by
      dsimp only [toRatFuncPoly]; rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
    have hQZ_K : toRatFuncPoly QZ = C (algebraMap ℚ[X] (RatFunc ℚ) (C (mQ : ℚ) * dQ)) * Q := by
      rw [hmap_int_q, hQZ, Polynomial.map_mul, Polynomial.map_C, hQQ, ← mul_assoc,
        ← Polynomial.C_mul, ← map_mul]
    have hc0_K : toRatFuncPoly (C c0) =
        C (algebraMap ℚ[X] (RatFunc ℚ) (C (mD : ℚ) * (C (mQ : ℚ) * dQ))) := by
      rw [hmap_int_q, Polynomial.map_C, Polynomial.map_C, Polynomial.coe_mapRingHom]
      dsimp only [c0]
      rw [Polynomial.map_mul, Polynomial.map_C, hdZ0]
      congr 2
      simp only [eq_intCast, Int.cast_natCast]
      ring
    have hmD_K : toRatFuncPoly (C (C (mD : ℤ))) =
        C (algebraMap ℚ[X] (RatFunc ℚ) (C (mD : ℚ))) := by
      rw [hmap_int_q, Polynomial.map_C, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
      simp
    rw [map_mul toRatFuncPoly (C c0) G, map_mul toRatFuncPoly F (C (C (mD : ℤ)) * QZ),
      map_mul toRatFuncPoly (C (C (mD : ℤ))) QZ, hQ, hQZ_K, hc0_K, hmD_K]
    simp only [map_mul]; ring
  obtain ⟨T, hT⟩ := real_poly_eventually_ne_zero hc0_ne
  refine ⟨T, fun t ht z hFz => ?_⟩
  have h1 := congrArg (fun P => evalR P t z) hmul
  rw [evalR_mul (C c0) G, evalR_mul F _, evalR_C, hFz, zero_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (hT t ht)

private lemma dZ_eventually_ne_zero {F : Polynomial ℤ[X]} (hF_deg : 2 ≤ F.natDegree)
    (hF_irr : Irreducible (toRatFuncPoly F)) :
    ∃ T : ℝ, ∀ t : ℝ, T < t → ∀ z : ℝ, evalR F t z = 0 → evalR (dZ F) t z ≠ 0 := by
  rcases bezout_dichotomy hF_irr (dZ F) with hdvd | hgood
  · exfalso
    have hFK_deg : (toRatFuncPoly F).natDegree = F.natDegree := by
      have h1 : Function.Injective ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) :=
        (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp (Polynomial.map_injective _ Int.cast_injective)
      exact Polynomial.natDegree_map_eq_of_injective h1 F
    have hdZ_eq : toRatFuncPoly (dZ F) = (toRatFuncPoly F).derivative := by
      dsimp only [dZ, toRatFuncPoly]; exact (Polynomial.derivative_map F _).symm
    rw [hdZ_eq] at hdvd
    have hder_ne : (toRatFuncPoly F).derivative ≠ 0 := by
      have hpos : 0 < (toRatFuncPoly F).natDegree := by omega
      intro h0
      have := Polynomial.derivative_eq_zero.mp h0
      omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd hder_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : (toRatFuncPoly F).natDegree ≠ 0)
    omega
  · exact hgood

-- ============================================================================
-- Section 3: Smooth Real Branches of a Monic Separable Polynomial on (T0, ∞)
-- ============================================================================

private lemma cauchy_root_bound {F : Polynomial ℤ[X]} (hmon : F.Monic) (t z : ℝ)
    (hz : evalR F t z = 0) :
    |z| ≤ 1 + ∑ k ∈ Finset.range F.natDegree, |((F.coeff k).map (Int.castRingHom ℝ)).eval t| := by
  let d := F.natDegree
  let S : ℝ := ∑ k ∈ Finset.range d, |((F.coeff k).map (Int.castRingHom ℝ)).eval t|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  by_contra hgt
  push Not at hgt
  have hz_gt1 : 1 < |z| := by linarith
  have hz_pos : 0 < |z| := by linarith
  have heval : evalR F t z = z ^ d + ∑ k ∈ Finset.range d, ((F.coeff k).map (Int.castRingHom ℝ)).eval t * z ^ k := by
    unfold evalR
    rw [Polynomial.eval_eq_sum_range' (n := d + 1), Finset.sum_range_succ, add_comm]
    · congr 1
      · rw [Polynomial.coeff_map, hmon.coeff_natDegree]; simp
      · refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; rfl
    · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [heval] at hz
  have hzd : |z| ^ d = |∑ k ∈ Finset.range d, ((F.coeff k).map (Int.castRingHom ℝ)).eval t * z ^ k| := by
    have : z ^ d = -(∑ k ∈ Finset.range d, ((F.coeff k).map (Int.castRingHom ℝ)).eval t * z ^ k) := by linarith
    rw [← abs_pow, this, abs_neg]
  have hle : |∑ k ∈ Finset.range d, ((F.coeff k).map (Int.castRingHom ℝ)).eval t * z ^ k| ≤ S * |z| ^ (d - 1) := by
    calc |∑ k ∈ Finset.range d, ((F.coeff k).map (Int.castRingHom ℝ)).eval t * z ^ k|
        ≤ ∑ k ∈ Finset.range d, |((F.coeff k).map (Int.castRingHom ℝ)).eval t * z ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range d, |((F.coeff k).map (Int.castRingHom ℝ)).eval t| * |z| ^ k := by
          refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
      _ ≤ ∑ k ∈ Finset.range d, |((F.coeff k).map (Int.castRingHom ℝ)).eval t| * |z| ^ (d - 1) := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact pow_le_pow_right₀ hz_gt1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
      _ = S * |z| ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  by_cases hd0 : d = 0
  · rw [hd0] at hz
    simp at hz
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hpow : |z| ^ d = |z| * |z| ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd1]
    have hpow_pos : 0 < |z| ^ (d - 1) := pow_pos hz_pos _
    have hlt : S * |z| ^ (d - 1) < |z| * |z| ^ (d - 1) :=
      mul_lt_mul_of_pos_right (by linarith : S < |z|) hpow_pos
    linarith [hzd, hle, hpow, hlt]

private lemma real_poly_growth_bound (p : ℤ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |(p.map (Int.castRingHom ℝ)).eval t| ≤ C * t ^ p.natDegree := by
  let C : ℝ := 1 + ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)|
  refine ⟨C, by positivity, fun t ht => ?_⟩
  have hev : (p.map (Int.castRingHom ℝ)).eval t =
      ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℝ) * t ^ k := by
    rw [Polynomial.eval_eq_sum_range' (n := p.natDegree + 1)]
    · refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; rfl
    · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [hev]
  calc |∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℝ) * t ^ k|
      ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ) * t ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)| * t ^ k := by
        refine Finset.sum_congr rfl fun k _ => by
          rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ t)]
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)| * t ^ p.natDegree := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = (∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)|) * t ^ p.natDegree :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ C * t ^ p.natDegree := by
        have htp : 0 ≤ t ^ p.natDegree := pow_nonneg (by linarith) _
        dsimp only [C]; nlinarith

private lemma monic_root_poly_growth {F : Polynomial ℤ[X]} (hmon : F.Monic) :
    let M := (Finset.range F.natDegree).sup (fun k => (F.coeff k).natDegree)
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ z : ℝ, evalR F t z = 0 → |z| ≤ C * t ^ M := by
  intro M
  choose Cs hCs_pos hCs_le using fun k => real_poly_growth_bound (F.coeff k)
  let C : ℝ := 1 + ∑ k ∈ Finset.range F.natDegree, Cs k
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hnn : 0 ≤ ∑ k ∈ Finset.range F.natDegree, Cs k := Finset.sum_nonneg fun k _ => (hCs_pos k).le
    linarith
  refine ⟨C, hC_pos, fun t ht z hz => ?_⟩
  have h1 := cauchy_root_bound hmon t z hz
  have htp : 1 ≤ t ^ M := one_le_pow₀ ht
  have hsum : ∑ k ∈ Finset.range F.natDegree, |((F.coeff k).map (Int.castRingHom ℝ)).eval t| ≤
      (∑ k ∈ Finset.range F.natDegree, Cs k) * t ^ M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    calc |((F.coeff k).map (Int.castRingHom ℝ)).eval t|
        ≤ Cs k * t ^ (F.coeff k).natDegree := hCs_le k t ht
      _ ≤ Cs k * t ^ M := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ht (Finset.le_sup (f := fun k => (F.coeff k).natDegree) hk)) (hCs_pos k).le
  dsimp only [C]
  nlinarith

-- Helper for differentiability of a continuous local branch in a box where sgn * dZ F > 0
private lemma local_branch_hasDerivAt {F : Polynomial ℤ[X]} {t₀ z₀ δ₁ δ η sgn : ℝ}
    {y : ℝ → ℝ}
    (hδ_le : δ ≤ δ₁)
    (hdZ_box : ∀ t ∈ Icc (t₀ - δ₁) (t₀ + δ₁), ∀ z ∈ Icc (z₀ - η) (z₀ + η),
      0 < sgn * evalR (dZ F) t z)
    (hy_spec : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), y t ∈ Ioo (z₀ - η) (z₀ + η) ∧ evalR F t (y t) = 0)
    (hy_cont : ∀ t₁ ∈ Ioo (t₀ - δ) (t₀ + δ), ContinuousAt y t₁)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (t₀ - δ) (t₀ + δ)) :
    evalR (dZ F) t₁ (y t₁) ≠ 0 ∧
      HasDerivAt y (-evalR (dT F) t₁ (y t₁) / evalR (dZ F) t₁ (y t₁)) t₁ := by
  have ht1_box : t₁ ∈ Icc (t₀ - δ₁) (t₀ + δ₁) := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have hy1 := hy_spec t₁ ht₁
  have hdZ1_ne : evalR (dZ F) t₁ (y t₁) ≠ 0 := by
    have hp := hdZ_box t₁ ht1_box (y t₁) (Ioo_subset_Icc_self hy1.1)
    intro h0; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
  refine ⟨hdZ1_ne, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hcont_quot : ContinuousAt (fun p : ℝ × ℝ × ℝ => -evalR (dT F) p.1 (y t₁) / evalR (dZ F) p.2.1 p.2.2)
      (t₁, t₁, y t₁) := by
    have h1 : Continuous (fun p : ℝ × ℝ × ℝ => -evalR (dT F) p.1 (y t₁)) :=
      ((continuous_evalR (dT F)).comp (continuous_fst.prodMk continuous_const)).neg
    have h2 : Continuous (fun p : ℝ × ℝ × ℝ => evalR (dZ F) p.2.1 p.2.2) :=
      (continuous_evalR (dZ F)).comp continuous_snd
    exact h1.continuousAt.div h2.continuousAt hdZ1_ne
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont_quot ε hε
  obtain ⟨σ, hσ_pos, hσ⟩ := Metric.continuousAt_iff.mp (hy_cont t₁ ht₁) ρ hρ_pos
  let d := min (min ρ σ) (min (t₁ - (t₀ - δ)) (t₀ + δ - t₁))
  have hd_pos : 0 < d := lt_min (lt_min hρ_pos hσ_pos) (lt_min (by linarith [ht₁.1]) (by linarith [ht₁.2]))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₁ hd_pos), self_mem_nhdsWithin] with t ht_ball ht_ne
  have ht_lt_d : dist t t₁ < d := ht_ball
  have ht_in : t ∈ Ioo (t₀ - δ) (t₀ + δ) := by
    rw [Real.dist_eq, abs_lt] at ht_lt_d
    have h1 : d ≤ t₁ - (t₀ - δ) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : d ≤ t₀ + δ - t₁ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have ht_box : t ∈ Icc (t₀ - δ₁) (t₀ + δ₁) := ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩
  have hy_t := hy_spec t ht_in
  have hMVT_t : ∃ τ ∈ Icc (min t₁ t) (max t₁ t),
      evalR F t (y t₁) - evalR F t₁ (y t₁) = evalR (dT F) τ (y t₁) * (t - t₁) := by
    rcases lt_or_gt_of_ne (Ne.symm (Set.mem_compl_singleton_iff.mp ht_ne)) with hlt | hgt
    · obtain ⟨τ, hτ, heq⟩ := exists_hasDerivAt_eq_slope (fun r => evalR F r (y t₁))
        (fun r => evalR (dT F) r (y t₁)) hlt
        ((continuous_evalR F).comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun r _ => hasDerivAt_evalR_t F r (y t₁))
      refine ⟨τ, ⟨by rw [min_eq_left hlt.le]; exact hτ.1.le, by rw [max_eq_right hlt.le]; exact hτ.2.le⟩, ?_⟩
      rw [heq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    · obtain ⟨τ, hτ, heq⟩ := exists_hasDerivAt_eq_slope (fun r => evalR F r (y t₁))
        (fun r => evalR (dT F) r (y t₁)) hgt
        ((continuous_evalR F).comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun r _ => hasDerivAt_evalR_t F r (y t₁))
      refine ⟨τ, ⟨by rw [min_eq_right hgt.le]; exact hτ.1.le, by rw [max_eq_left hgt.le]; exact hτ.2.le⟩, ?_⟩
      have h1 : evalR F t₁ (y t₁) - evalR F t (y t₁) = evalR (dT F) τ (y t₁) * (t₁ - t) := by
        rw [heq, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      linarith
  have hMVT_z : ∃ ζ ∈ Icc (min (y t₁) (y t)) (max (y t₁) (y t)),
      evalR F t (y t) - evalR F t (y t₁) = evalR (dZ F) t ζ * (y t - y t₁) := by
    by_cases hy_eq : y t = y t₁
    · refine ⟨y t₁, ⟨by simp [hy_eq], by simp [hy_eq]⟩, by simp [hy_eq]⟩
    · rcases lt_or_gt_of_ne (Ne.symm hy_eq) with hlt | hgt
      · obtain ⟨ζ, hζ, heq⟩ := exists_hasDerivAt_eq_slope (fun w => evalR F t w)
          (fun w => evalR (dZ F) t w) hlt
          ((continuous_evalR F).comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun w _ => hasDerivAt_evalR_z F t w)
        refine ⟨ζ, ⟨by rw [min_eq_left hlt.le]; exact hζ.1.le, by rw [max_eq_right hlt.le]; exact hζ.2.le⟩, ?_⟩
        rw [heq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      · obtain ⟨ζ, hζ, heq⟩ := exists_hasDerivAt_eq_slope (fun w => evalR F t w)
          (fun w => evalR (dZ F) t w) hgt
          ((continuous_evalR F).comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun w _ => hasDerivAt_evalR_z F t w)
        refine ⟨ζ, ⟨by rw [min_eq_right hgt.le]; exact hζ.1.le, by rw [max_eq_left hgt.le]; exact hζ.2.le⟩, ?_⟩
        have h1 : evalR F t (y t₁) - evalR F t (y t) = evalR (dZ F) t ζ * (y t₁ - y t) := by
          rw [heq, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
        linarith
  obtain ⟨τ, hτ, hEq_t⟩ := hMVT_t
  obtain ⟨ζ, hζ, hEq_z⟩ := hMVT_z
  have hζ_in : ζ ∈ Icc (z₀ - η) (z₀ + η) :=
    ⟨le_trans (le_min hy1.1.1.le hy_t.1.1.le) hζ.1, le_trans hζ.2 (max_le hy1.1.2.le hy_t.1.2.le)⟩
  have hdZ_ζ_ne : evalR (dZ F) t ζ ≠ 0 := by
    have hp := hdZ_box t ht_box ζ hζ_in
    intro h0; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
  have hsum0 : evalR (dZ F) t ζ * (y t - y t₁) + evalR (dT F) τ (y t₁) * (t - t₁) = 0 := by
    linarith [hEq_t, hEq_z, hy1.2, hy_t.2]
  have hslope_eq : slope y t₁ t = -evalR (dT F) τ (y t₁) / evalR (dZ F) t ζ := by
    rw [slope_def_field]
    have hne : t - t₁ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht_ne)
    rw [div_eq_div_iff hne hdZ_ζ_ne]
    linarith
  rw [hslope_eq]
  have hdist_t : dist t t₁ < ρ := lt_of_lt_of_le ht_lt_d ((min_le_left _ _).trans (min_le_left _ _))
  have hdist_y : dist (y t) (y t₁) < ρ := hσ (lt_of_lt_of_le ht_lt_d ((min_le_left _ _).trans (min_le_right _ _)))
  have hdist_τ : dist τ t₁ < ρ := by
    rw [Real.dist_eq, abs_lt] at hdist_t ⊢
    constructor
    · have : min t₁ t ≤ τ := hτ.1
      rcases min_cases t₁ t with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith only [this, h, hdist_t.1, hdist_t.2, hρ_pos]
    · have : τ ≤ max t₁ t := hτ.2
      rcases max_cases t₁ t with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith only [this, h, hdist_t.1, hdist_t.2, hρ_pos]
  have hdist_ζ : dist ζ (y t₁) < ρ := by
    rw [Real.dist_eq, abs_lt] at hdist_y ⊢
    constructor
    · have : min (y t₁) (y t) ≤ ζ := hζ.1
      rcases min_cases (y t₁) (y t) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith only [this, h, hdist_y.1, hdist_y.2, hρ_pos]
    · have : ζ ≤ max (y t₁) (y t) := hζ.2
      rcases max_cases (y t₁) (y t) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith only [this, h, hdist_y.1, hdist_y.2, hρ_pos]
  have hdist3 : dist ((τ, t, ζ) : ℝ × ℝ × ℝ) (t₁, t₁, y t₁) < ρ := by
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨hdist_τ, hdist_t, hdist_ζ⟩
  have hlt := hρ hdist3
  dsimp only at hlt
  rw [Real.dist_eq] at hlt ⊢
  exact hlt

-- Local implicit branch at a simple real root (t0, z0)
private lemma local_simple_root_branch {F : Polynomial ℤ[X]} {t₀ z₀ : ℝ}
    (hroot : evalR F t₀ z₀ = 0) (hder : evalR (dZ F) t₀ z₀ ≠ 0) (η₀ : ℝ) (hη₀ : 0 < η₀) :
    ∃ (δ η : ℝ) (y : ℝ → ℝ),
      0 < δ ∧ 0 < η ∧ η ≤ η₀ ∧ y t₀ = z₀ ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), y t ∈ Ioo (z₀ - η) (z₀ + η) ∧ evalR F t (y t) = 0 ∧
        ∀ z ∈ Icc (z₀ - η) (z₀ + η), evalR F t z = 0 → z = y t) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), evalR (dZ F) t (y t) ≠ 0 ∧
        HasDerivAt y (-evalR (dT F) t (y t) / evalR (dZ F) t (y t)) t) := by
  let sgn : ℝ := if 0 < evalR (dZ F) t₀ z₀ then 1 else -1
  have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_pos : 0 < sgn * evalR (dZ F) t₀ z₀ := by
    dsimp only [sgn]; split_ifs with h
    · linarith
    · have hlt : evalR (dZ F) t₀ z₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hder
      linarith
  -- Find a box [t0 - δ1, t0 + δ1] × [z0 - η, z0 + η] where sgn * dZ F > 0
  have hcont_dZ : ContinuousAt (fun p : ℝ × ℝ => sgn * evalR (dZ F) p.1 p.2) (t₀, z₀) :=
    (continuous_const.mul (continuous_evalR (dZ F))).continuousAt
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcont_dZ (sgn * evalR (dZ F) t₀ z₀ / 2) (by linarith)
  let η : ℝ := min η₀ (r / 2)
  have hη_pos : 0 < η := lt_min hη₀ (by linarith)
  let δ₁ : ℝ := r / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; linarith
  have hdZ_box : ∀ t ∈ Icc (t₀ - δ₁) (t₀ + δ₁), ∀ z ∈ Icc (z₀ - η) (z₀ + η),
      0 < sgn * evalR (dZ F) t z := by
    intro t ht z hz
    have hdist : dist (t, z) (t₀, z₀) < r := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      have hηr : η ≤ r / 2 := min_le_right _ _
      dsimp only [δ₁] at ht
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
    have hval := hr_ball hdist
    rw [Real.dist_eq, abs_lt] at hval
    linarith [hval.1]
  have hstrict : ∀ t ∈ Icc (t₀ - δ₁) (t₀ + δ₁), StrictMonoOn (fun z => sgn * evalR F t z) (Icc (z₀ - η) (z₀ + η)) := by
    intro t ht
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact (continuous_const.mul ((continuous_evalR F).comp (continuous_const.prodMk continuous_id))).continuousOn
    · intro z hz
      rw [interior_Icc] at hz
      have hd : HasDerivAt (fun w => sgn * evalR F t w) (sgn * evalR (dZ F) t z) z :=
        (hasDerivAt_evalR_z F t z).const_mul sgn
      rw [hd.deriv]
      exact hdZ_box t ht z (Ioo_subset_Icc_self hz)
  have hlo₀ : sgn * evalR F t₀ (z₀ - η) < 0 := by
    have h1 := hstrict t₀ ⟨by linarith [hδ₁_pos], by linarith [hδ₁_pos]⟩
      (a := z₀ - η) (b := z₀)
      ⟨le_rfl, by linarith [hη_pos]⟩ ⟨by linarith [hη_pos], by linarith [hη_pos]⟩ (by linarith [hη_pos])
    simpa [hroot] using h1
  have hhi₀ : 0 < sgn * evalR F t₀ (z₀ + η) := by
    have h1 := hstrict t₀ ⟨by linarith [hδ₁_pos], by linarith [hδ₁_pos]⟩
      (a := z₀) (b := z₀ + η)
      ⟨by linarith [hη_pos], by linarith [hη_pos]⟩ ⟨by linarith [hη_pos], le_rfl⟩ (by linarith [hη_pos])
    simpa [hroot] using h1
  have hcont_lo : ContinuousAt (fun t => sgn * evalR F t (z₀ - η)) t₀ :=
    (continuous_const.mul ((continuous_evalR F).comp (continuous_id.prodMk continuous_const))).continuousAt
  have hcont_hi : ContinuousAt (fun t => sgn * evalR F t (z₀ + η)) t₀ :=
    (continuous_const.mul ((continuous_evalR F).comp (continuous_id.prodMk continuous_const))).continuousAt
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lo⟩ := Metric.continuousAt_iff.mp hcont_lo (-(sgn * evalR F t₀ (z₀ - η)) / 2) (by linarith)
  obtain ⟨δ₃, hδ₃_pos, hδ₃_hi⟩ := Metric.continuousAt_iff.mp hcont_hi ((sgn * evalR F t₀ (z₀ + η)) / 2) (by linarith)
  let δ : ℝ := min δ₁ (min (δ₂ / 2) (δ₃ / 2))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min (by linarith) (by linarith))
  have hlo : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), sgn * evalR F t (z₀ - η) < 0 := by
    intro t ht
    have hlt : dist t t₀ < δ₂ := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hv := hδ₂_lo hlt
    rw [Real.dist_eq, abs_lt] at hv; linarith
  have hhi : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), 0 < sgn * evalR F t (z₀ + η) := by
    intro t ht
    have hlt : dist t t₀ < δ₃ := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hv := hδ₃_hi hlt
    rw [Real.dist_eq, abs_lt] at hv; linarith
  have hex : ∀ t : ℝ, ∃ z : ℝ, t ∈ Ioo (t₀ - δ) (t₀ + δ) →
      z ∈ Ioo (z₀ - η) (z₀ + η) ∧ evalR F t z = 0 := by
    intro t
    by_cases ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)
    · have hcont : ContinuousOn (fun z => sgn * evalR F t z) (Icc (z₀ - η) (z₀ + η)) :=
        (continuous_const.mul ((continuous_evalR F).comp (continuous_const.prodMk continuous_id))).continuousOn
      have h0mem : (0 : ℝ) ∈ Icc (sgn * evalR F t (z₀ - η)) (sgn * evalR F t (z₀ + η)) :=
        ⟨(hlo t ht).le, (hhi t ht).le⟩
      obtain ⟨z, hzIcc, hzeq⟩ := intermediate_value_Icc (by linarith : z₀ - η ≤ z₀ + η) hcont h0mem
      have hzlo : z₀ - η < z := lt_of_le_of_ne hzIcc.1 (by intro he; rw [← he] at hzeq; linarith [hlo t ht])
      have hzhi : z < z₀ + η := lt_of_le_of_ne hzIcc.2 (by intro he; rw [he] at hzeq; linarith [hhi t ht])
      exact ⟨z, fun _ => ⟨⟨hzlo, hzhi⟩, (mul_eq_zero.mp hzeq).resolve_left hsgn_ne⟩⟩
    · exact ⟨z₀, fun h => (ht h).elim⟩
  choose y hy_spec using hex
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have huniq : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ z ∈ Icc (z₀ - η) (z₀ + η), evalR F t z = 0 → z = y t := by
    intro t ht z hz hFz
    have ht1 : t ∈ Icc (t₀ - δ₁) (t₀ + δ₁) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hy_in := (hy_spec t ht).1
    have hy_eq := (hy_spec t ht).2
    exact (hstrict t ht1).injOn hz (Ioo_subset_Icc_self hy_in) (by simp [hFz, hy_eq])
  have hy_t0 : y t₀ = z₀ := (huniq t₀ ⟨by linarith, by linarith⟩ z₀ ⟨by linarith, by linarith⟩ hroot).symm
  -- Continuity of y on Ioo (t0 - δ) (t0 + δ)
  have hy_cont : ∀ t₁ ∈ Ioo (t₀ - δ) (t₀ + δ), ContinuousAt y t₁ := by
    intro t₁ ht₁
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hy1 := hy_spec t₁ ht₁
    let ε' := min (ε / 2) (min ((y t₁ - (z₀ - η)) / 2) ((z₀ + η - y t₁) / 2))
    have hε'_pos : 0 < ε' := lt_min (by linarith) (lt_min (by linarith [hy1.1.1]) (by linarith [hy1.1.2]))
    have hsub_Icc : Icc (y t₁ - ε') (y t₁ + ε') ⊆ Icc (z₀ - η) (z₀ + η) := by
      have h1 : ε' ≤ (y t₁ - (z₀ - η)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : ε' ≤ (z₀ + η - y t₁) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have ht1_box : t₁ ∈ Icc (t₀ - δ₁) (t₀ + δ₁) := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have hlo1 : sgn * evalR F t₁ (y t₁ - ε') < 0 := by
      have h := hstrict t₁ ht1_box (hsub_Icc ⟨le_rfl, by linarith⟩) (Ioo_subset_Icc_self hy1.1) (by linarith)
      simpa [hy1.2] using h
    have hhi1 : 0 < sgn * evalR F t₁ (y t₁ + ε') := by
      have h := hstrict t₁ ht1_box (Ioo_subset_Icc_self hy1.1) (hsub_Icc ⟨by linarith, le_rfl⟩) (by linarith)
      simpa [hy1.2] using h
    have hc_lo : ContinuousAt (fun t => sgn * evalR F t (y t₁ - ε')) t₁ :=
      (continuous_const.mul ((continuous_evalR F).comp (continuous_id.prodMk continuous_const))).continuousAt
    have hc_hi : ContinuousAt (fun t => sgn * evalR F t (y t₁ + ε')) t₁ :=
      (continuous_const.mul ((continuous_evalR F).comp (continuous_id.prodMk continuous_const))).continuousAt
    obtain ⟨d1, hd1_pos, hd1⟩ := Metric.continuousAt_iff.mp hc_lo (-(sgn * evalR F t₁ (y t₁ - ε')) / 2) (by linarith)
    obtain ⟨d2, hd2_pos, hd2⟩ := Metric.continuousAt_iff.mp hc_hi ((sgn * evalR F t₁ (y t₁ + ε')) / 2) (by linarith)
    let d := min (min d1 d2) (min (t₁ - (t₀ - δ)) (t₀ + δ - t₁))
    refine ⟨d, lt_min (lt_min hd1_pos hd2_pos) (lt_min (by linarith [ht₁.1]) (by linarith [ht₁.2])), fun t ht => ?_⟩
    have ht_in : t ∈ Ioo (t₀ - δ) (t₀ + δ) := by
      rw [Real.dist_eq, abs_lt] at ht
      have hle1 : d ≤ t₁ - (t₀ - δ) := (min_le_right _ _).trans (min_le_left _ _)
      have hle2 : d ≤ t₀ + δ - t₁ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hlo_t : sgn * evalR F t (y t₁ - ε') < 0 := by
      have hv := hd1 (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq, abs_lt] at hv; linarith
    have hhi_t : 0 < sgn * evalR F t (y t₁ + ε') := by
      have hv := hd2 (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq, abs_lt] at hv; linarith
    have hcont : ContinuousOn (fun z => sgn * evalR F t z) (Icc (y t₁ - ε') (y t₁ + ε')) :=
      (continuous_const.mul ((continuous_evalR F).comp (continuous_const.prodMk continuous_id))).continuousOn
    obtain ⟨z, hzIcc, hzeq⟩ := intermediate_value_Icc (by linarith : y t₁ - ε' ≤ y t₁ + ε') hcont ⟨hlo_t.le, hhi_t.le⟩
    have hzeq_y : z = y t := huniq t ht_in z (hsub_Icc hzIcc) ((mul_eq_zero.mp hzeq).resolve_left hsgn_ne)
    rw [Real.dist_eq, abs_lt, ← hzeq_y]
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith [hzIcc.1], by linarith [hzIcc.2]⟩
  exact ⟨δ, η, y, hδ_pos, hη_pos, min_le_left _ _, hy_t0,
    fun t ht => ⟨(hy_spec t ht).1, (hy_spec t ht).2, huniq t ht⟩,
    fun t₁ ht₁ => local_branch_hasDerivAt hδ_le_δ₁ hdZ_box hy_spec hy_cont ht₁⟩

-- Global smooth branches on (T0, ∞) covering all real roots of monic separable F
private lemma global_smooth_branches {F : Polynomial ℤ[X]} (hmon : F.Monic) {T₀ : ℝ}
    (hsep : ∀ t : ℝ, T₀ < t → ∀ z : ℝ, evalR F t z = 0 → evalR (dZ F) t z ≠ 0) :
    ∃ (r : ℕ) (B : Fin r → ℝ → ℝ),
      r ≤ F.natDegree ∧
      (∀ j t, T₀ < t → evalR F t (B j t) = 0 ∧
        HasDerivAt (B j) (-evalR (dT F) t (B j t) / evalR (dZ F) t (B j t)) t) ∧
      (∀ t, T₀ < t → ∀ z : ℝ, evalR F t z = 0 → ∃ j, B j t = z) := by
  let polyAt : ℝ → Polynomial ℝ := fun t =>
    F.map ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)))
  have hpoly_mon : ∀ t, (polyAt t).Monic := fun t => hmon.map _
  have hpoly_ne : ∀ t, polyAt t ≠ 0 := fun t => (hpoly_mon t).ne_zero
  let Rset : ℝ → Finset ℝ := fun t => (polyAt t).roots.toFinset
  have hmem_Rset : ∀ t z, z ∈ Rset t ↔ evalR F t z = 0 := fun t z => by
    simp [Rset, polyAt, evalR, Polynomial.mem_roots (hpoly_ne t)]
  have hcard_le : ∀ t, (Rset t).card ≤ F.natDegree := fun t => by
    calc (Rset t).card ≤ (polyAt t).roots.card := Multiset.toFinset_card_le _
      _ ≤ (polyAt t).natDegree := Polynomial.card_roots' _
      _ ≤ F.natDegree := Polynomial.natDegree_map_le
  -- Local constancy of Rset.card and local agreement with smooth branches around any t0 > T0
  have hlocal : ∀ t₀ : ℝ, T₀ < t₀ → ∃ δ : ℝ, 0 < δ ∧ T₀ < t₀ - δ ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), (Rset t).card = (Rset t₀).card) ∧
      ∃ (y : Fin (Rset t₀).card → ℝ → ℝ),
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), StrictMono (fun j => y j t)) ∧
        (∀ j, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
          y j t ∈ Rset t ∧ HasDerivAt (y j) (-evalR (dT F) t (y j t) / evalR (dZ F) t (y j t)) t) := by
    intro t₀ ht₀
    let r := (Rset t₀).card
    let emb : Fin r ↪o ℝ := (Rset t₀).orderEmbOfFin rfl
    -- Minimum separation η0 between distinct roots at t0
    let gaps : Finset ℝ := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2) |>.image (fun p => emb p.2 - emb p.1)
    let η₀ : ℝ := if h : gaps.Nonempty then (gaps.min' h) / 3 else 1
    have hη₀_pos : 0 < η₀ := by
      dsimp only [η₀]
      split_ifs with h
      · have hmem := Finset.min'_mem gaps h
        obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.mem_image.mp hmem
        have hlt : emb i < emb j := emb.strictMono (Finset.mem_filter.mp hij).2
        linarith
      · norm_num
    have hη₀_sep : ∀ i j : Fin r, i < j → 2 * η₀ < emb j - emb i := by
      intro i j hij
      have hmem : emb j - emb i ∈ gaps :=
        Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
      have hne : gaps.Nonempty := ⟨_, hmem⟩
      have hle : gaps.min' hne ≤ emb j - emb i := Finset.min'_le gaps _ hmem
      have hlt : emb i < emb j := emb.strictMono hij
      dsimp only [η₀]; rw [dif_pos hne]; linarith
    -- Local branch at each root emb i
    have hbr : ∀ i : Fin r, ∃ (δi ηi : ℝ) (yi : ℝ → ℝ),
        0 < δi ∧ 0 < ηi ∧ ηi ≤ η₀ ∧ yi t₀ = emb i ∧
        (∀ t ∈ Ioo (t₀ - δi) (t₀ + δi), yi t ∈ Ioo (emb i - ηi) (emb i + ηi) ∧ evalR F t (yi t) = 0 ∧
          ∀ z ∈ Icc (emb i - ηi) (emb i + ηi), evalR F t z = 0 → z = yi t) ∧
        (∀ t ∈ Ioo (t₀ - δi) (t₀ + δi), evalR (dZ F) t (yi t) ≠ 0 ∧
          HasDerivAt yi (-evalR (dT F) t (yi t) / evalR (dZ F) t (yi t)) t) := fun i => by
      have hroot : evalR F t₀ (emb i) = 0 := (hmem_Rset t₀ (emb i)).mp ((Rset t₀).orderEmbOfFin_mem rfl i)
      exact local_simple_root_branch hroot (hsep t₀ ht₀ _ hroot) η₀ hη₀_pos
    choose δi ηi yi hδi_pos hηi_pos hηi_le hyi0 hyi_box hyi_der using hbr
    -- Uniform root bound B0 for |t - t0| ≤ 1
    let B₀ : ℝ := 1 + ∑ k ∈ Finset.range F.natDegree,
      (1 + ∑ m ∈ Finset.range ((F.coeff k).natDegree + 1),
        |((F.coeff k).coeff m : ℝ)| * (|t₀| + 1) ^ m)
    have hB₀_bound : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ z : ℝ, evalR F t z = 0 → |z| ≤ B₀ := by
      intro t ht z hz
      have h1 := cauchy_root_bound hmon t z hz
      refine h1.trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_))
      have hev : ((F.coeff k).map (Int.castRingHom ℝ)).eval t =
          ∑ m ∈ Finset.range ((F.coeff k).natDegree + 1), ((F.coeff k).coeff m : ℝ) * t ^ m := by
        rw [Polynomial.eval_eq_sum_range' (n := (F.coeff k).natDegree + 1)]
        · refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_map]; rfl
        · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
      rw [hev]
      have ht_abs : |t| ≤ |t₀| + 1 := by
        have : |t - t₀| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        calc |t| = |(t - t₀) + t₀| := by ring_nf
          _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
          _ ≤ |t₀| + 1 := by linarith
      calc |∑ m ∈ Finset.range ((F.coeff k).natDegree + 1), ((F.coeff k).coeff m : ℝ) * t ^ m|
          ≤ ∑ m ∈ Finset.range ((F.coeff k).natDegree + 1), |((F.coeff k).coeff m : ℝ) * t ^ m| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range ((F.coeff k).natDegree + 1), |((F.coeff k).coeff m : ℝ)| * (|t₀| + 1) ^ m := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht_abs m) (abs_nonneg _)
        _ ≤ 1 + ∑ m ∈ Finset.range ((F.coeff k).natDegree + 1), |((F.coeff k).coeff m : ℝ)| * (|t₀| + 1) ^ m := by
            linarith
    -- Compact remainder Kcomp = [-B0, B0] \ ⋃ i, Ioo (emb i - ηi i) (emb i + ηi i)
    let Kcomp : Set ℝ := Icc (-B₀) B₀ \ ⋃ i : Fin r, Ioo (emb i - ηi i) (emb i + ηi i)
    have hK_compact : IsCompact Kcomp :=
      isCompact_Icc.diff (isOpen_iUnion fun i => isOpen_Ioo)
    have hK_pos : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ Kcomp, m ≤ |evalR F t₀ z| := by
      by_cases hne : Kcomp.Nonempty
      · have hcont : ContinuousOn (fun z => |evalR F t₀ z|) Kcomp :=
          ((continuous_evalR F).comp (continuous_const.prodMk continuous_id)).abs.continuousOn
        obtain ⟨z_min, hz_min, hmin⟩ := hK_compact.exists_isMinOn hne hcont
        have hval_pos : 0 < |evalR F t₀ z_min| := by
          rw [abs_pos]
          intro h0
          have hz_mem : z_min ∈ Rset t₀ := (hmem_Rset t₀ z_min).mpr h0
          have hz_range : z_min ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]; exact hz_mem
          obtain ⟨i, hi⟩ := hz_range
          exact hz_min.2 (Set.mem_iUnion.mpr ⟨i, by rw [← hi]; exact ⟨by linarith [hηi_pos i], by linarith [hηi_pos i]⟩⟩)
        exact ⟨|evalR F t₀ z_min|, hval_pos, fun z hz => hmin hz⟩
      · exact ⟨1, one_pos, fun z hz => (hne ⟨z, hz⟩).elim⟩
    obtain ⟨m_val, hm_pos, hm_le⟩ := hK_pos
    -- Uniform continuity in t on [-B0, B0]: |evalR F t z - evalR F t0 z| < m_val for |t - t0| < δ_unif
    have hunif : ∃ δu : ℝ, 0 < δu ∧ ∀ t, |t - t₀| < δu → ∀ z ∈ Icc (-B₀) B₀,
        |evalR F t z - evalR F t₀ z| < m_val := by
      have hB_nn : 0 ≤ B₀ := by
        dsimp only [B₀]
        have h1 : 0 ≤ ∑ k ∈ Finset.range F.natDegree,
            (1 + ∑ m ∈ Finset.range ((F.coeff k).natDegree + 1),
              |((F.coeff k).coeff m : ℝ)| * (|t₀| + 1) ^ m) :=
          Finset.sum_nonneg fun k _ => by
            have h2 : 0 ≤ ∑ m ∈ Finset.range ((F.coeff k).natDegree + 1),
                |((F.coeff k).coeff m : ℝ)| * (|t₀| + 1) ^ m :=
              Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [abs_nonneg t₀]) m)
            linarith
        linarith
      have hcont_k : ∀ k ∈ Finset.range F.natDegree,
          ContinuousAt (fun t => ((F.coeff k).map (Int.castRingHom ℝ)).eval t) t₀ := fun k _ =>
        (Polynomial.continuous _).continuousAt
      let M_pow : ℝ := 1 + ∑ k ∈ Finset.range F.natDegree, B₀ ^ k
      have hM_pos : 0 < M_pow := by
        dsimp only [M_pow]
        have h1 : 0 ≤ ∑ k ∈ Finset.range F.natDegree, B₀ ^ k :=
          Finset.sum_nonneg fun k _ => pow_nonneg hB_nn k
        linarith
      have hδk : ∀ k : Fin F.natDegree, ∃ dk : ℝ, 0 < dk ∧ ∀ t, |t - t₀| < dk →
          |((F.coeff k.1).map (Int.castRingHom ℝ)).eval t -
            ((F.coeff k.1).map (Int.castRingHom ℝ)).eval t₀| < m_val / M_pow := fun k => by
        obtain ⟨dk, hdk_pos, hdk⟩ := Metric.continuousAt_iff.mp (hcont_k k.1 (Finset.mem_range.mpr k.2))
          (m_val / M_pow) (div_pos hm_pos hM_pos)
        exact ⟨dk, hdk_pos, fun t ht => by simpa [Real.dist_eq] using hdk (by simpa [Real.dist_eq] using ht)⟩
      choose dk hdk_pos hdk_lt using hδk
      let δu : ℝ := if h : (Finset.univ : Finset (Fin F.natDegree)).Nonempty then
        (Finset.univ.image dk).min' (h.image dk) else 1
      have hδu_pos : 0 < δu := by
        dsimp only [δu]; split_ifs with h
        · obtain ⟨k, _, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image dk))
          rw [← heq]; exact hdk_pos k
        · norm_num
      refine ⟨δu, hδu_pos, fun t ht z hz => ?_⟩
      have hdiff : evalR F t z - evalR F t₀ z =
          ∑ k ∈ Finset.range F.natDegree,
            (((F.coeff k).map (Int.castRingHom ℝ)).eval t -
              ((F.coeff k).map (Int.castRingHom ℝ)).eval t₀) * z ^ k := by
        have hev : ∀ s, evalR F s z = z ^ F.natDegree +
            ∑ k ∈ Finset.range F.natDegree, ((F.coeff k).map (Int.castRingHom ℝ)).eval s * z ^ k := fun s => by
          unfold evalR
          rw [Polynomial.eval_eq_sum_range' (n := F.natDegree + 1), Finset.sum_range_succ, add_comm]
          · congr 1
            · rw [Polynomial.coeff_map, hmon.coeff_natDegree]; simp
            · refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; rfl
          · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
        rw [hev t, hev t₀, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdiff]
      have hz_abs : |z| ≤ B₀ := abs_le.mpr hz
      calc |∑ k ∈ Finset.range F.natDegree,
              (((F.coeff k).map (Int.castRingHom ℝ)).eval t -
                ((F.coeff k).map (Int.castRingHom ℝ)).eval t₀) * z ^ k|
          ≤ ∑ k ∈ Finset.range F.natDegree,
              |(((F.coeff k).map (Int.castRingHom ℝ)).eval t -
                ((F.coeff k).map (Int.castRingHom ℝ)).eval t₀) * z ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range F.natDegree, (m_val / M_pow) * B₀ ^ k := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_pow]
            have hlt_k : |t - t₀| < dk ⟨k, Finset.mem_range.mp hk⟩ := by
              have hne : (Finset.univ : Finset (Fin F.natDegree)).Nonempty := ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _⟩
              have hle : δu ≤ dk ⟨k, Finset.mem_range.mp hk⟩ := by
                dsimp only [δu]; rw [dif_pos hne]
                exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
              exact lt_of_lt_of_le ht hle
            exact mul_le_mul (hdk_lt ⟨k, Finset.mem_range.mp hk⟩ t hlt_k).le
              (pow_le_pow_left₀ (abs_nonneg _) hz_abs k) (pow_nonneg (abs_nonneg _) k) (div_pos hm_pos hM_pos).le
        _ = (m_val / M_pow) * (∑ k ∈ Finset.range F.natDegree, B₀ ^ k) := (Finset.mul_sum _ _ _).symm
        _ < (m_val / M_pow) * M_pow :=
            mul_lt_mul_of_pos_left (by dsimp only [M_pow]; linarith) (div_pos hm_pos hM_pos)
        _ = m_val := div_mul_cancel₀ _ hM_pos.ne'
    obtain ⟨δu, hδu_pos, hδu⟩ := hunif
    let δ_br : ℝ := if h : (Finset.univ : Finset (Fin r)).Nonempty then
      (Finset.univ.image δi).min' (h.image δi) else 1
    have hδ_br_pos : 0 < δ_br := by
      dsimp only [δ_br]; split_ifs with h
      · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image δi))
        rw [← heq]; exact hδi_pos i
      · norm_num
    let δ : ℝ := min (min 1 ((t₀ - T₀) / 2)) (min δu δ_br)
    have hδ_pos : 0 < δ := lt_min (lt_min one_pos (by linarith)) (lt_min hδu_pos hδ_br_pos)
    have hδ_le_i : ∀ i : Fin r, δ ≤ δi i := fun i => by
      have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i, Finset.mem_univ _⟩
      have h1 : δ_br ≤ δi i := by
        dsimp only [δ_br]; rw [dif_pos hne]
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans h1
    have hmono : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), StrictMono (fun i : Fin r => yi i t) := by
      intro t ht i j hij
      have hti : t ∈ Ioo (t₀ - δi i) (t₀ + δi i) := ⟨by linarith [ht.1, hδ_le_i i], by linarith [ht.2, hδ_le_i i]⟩
      have htj : t ∈ Ioo (t₀ - δi j) (t₀ + δi j) := ⟨by linarith [ht.1, hδ_le_i j], by linarith [ht.2, hδ_le_i j]⟩
      have hi_hi : yi i t < emb i + ηi i := (hyi_box i t hti).1.2
      have hj_lo : emb j - ηi j < yi j t := (hyi_box j t htj).1.1
      linarith [hη₀_sep i j hij, hηi_le i, hηi_le j]
    have hset_eq : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Rset t = Finset.univ.image (fun i : Fin r => yi i t) := by
      intro t ht
      ext z
      rw [hmem_Rset, Finset.mem_image]
      constructor
      · intro hFz
        have ht1 : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
          have h1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hzB : z ∈ Icc (-B₀) B₀ := abs_le.mp (hB₀_bound t ht1 z hFz)
        have hz_in_union : z ∈ ⋃ i : Fin r, Ioo (emb i - ηi i) (emb i + ηi i) := by
          by_contra hnot
          have hzK : z ∈ Kcomp := ⟨hzB, hnot⟩
          have ht_u : |t - t₀| < δu := by
            have h1 : δ ≤ δu := (min_le_right _ _).trans (min_le_left _ _)
            exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hlt := hδu t ht_u z hzB
          rw [hFz, zero_sub, abs_neg] at hlt
          linarith [hm_le z hzK]
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz_in_union
        have hti : t ∈ Ioo (t₀ - δi i) (t₀ + δi i) := ⟨by linarith [ht.1, hδ_le_i i], by linarith [ht.2, hδ_le_i i]⟩
        exact ⟨i, Finset.mem_univ _, ((hyi_box i t hti).2.2 z (Ioo_subset_Icc_self hi) hFz).symm⟩
      · rintro ⟨i, _, rfl⟩
        have hti : t ∈ Ioo (t₀ - δi i) (t₀ + δi i) := ⟨by linarith [ht.1, hδ_le_i i], by linarith [ht.2, hδ_le_i i]⟩
        exact (hyi_box i t hti).2.1
    have hδ_le_half : δ ≤ (t₀ - T₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨δ, hδ_pos, by linarith only [hδ_le_half, ht₀],
      fun t ht => ?_, yi, hmono, fun i t ht => ?_⟩
    · rw [hset_eq t ht, Finset.card_image_of_injective _ (hmono t ht).injective, Finset.card_fin]
    · have hti : t ∈ Ioo (t₀ - δi i) (t₀ + δi i) := ⟨by linarith [ht.1, hδ_le_i i], by linarith [ht.2, hδ_le_i i]⟩
      exact ⟨(hmem_Rset t _).mpr (hyi_box i t hti).2.1, (hyi_der i t hti).2⟩
  -- Constant cardinality on connected Ioi T0
  let r₀ : ℕ := (Rset (T₀ + 1)).card
  have hcard_const : ∀ t : ℝ, T₀ < t → (Rset t).card = r₀ := by
    have hloc_const : IsLocallyConstant (fun x : Ioi T₀ => (Rset x.1).card) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      obtain ⟨δ, hδ_pos, _, hcard_eq, _⟩ := hlocal x.1 x.2
      have hopen : IsOpen {y : Ioi T₀ | y.1 ∈ Ioo (x.1 - δ) (x.1 + δ)} :=
        isOpen_Ioo.preimage continuous_subtype_val
      have hx_mem : x ∈ {y : Ioi T₀ | y.1 ∈ Ioo (x.1 - δ) (x.1 + δ)} := ⟨by linarith, by linarith⟩
      filter_upwards [hopen.mem_nhds hx_mem] with y hy
      exact hcard_eq y.1 hy
    intro t ht
    have : PreconnectedSpace (Ioi T₀) := Subtype.preconnectedSpace (convex_Ioi T₀).isPreconnected
    exact congrFun (hloc_const.eq_const ⟨T₀ + 1, lt_add_one T₀⟩) ⟨t, ht⟩
  -- Define global sorted branches B j t
  let B : Fin r₀ → ℝ → ℝ := fun j t =>
    if h : T₀ < t then ((Rset t).orderEmbOfFin (hcard_const t h)) j else 0
  refine ⟨r₀, B, hcard_le (T₀ + 1), fun j t₀ ht₀ => ?_, fun t ht z hFz => ?_⟩
  · obtain ⟨δ, hδ_pos, hδ_T₀, _, y, hmono, hy_spec⟩ := hlocal t₀ ht₀
    have hcr : (Rset t₀).card = r₀ := hcard_const t₀ ht₀
    let j' : Fin (Rset t₀).card := j.cast hcr.symm
    have hev : B j =ᶠ[𝓝 t₀] y j' := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ))] with t ht
      have ht_gt : T₀ < t := lt_trans hδ_T₀ ht.1
      dsimp only [B]; rw [dif_pos ht_gt]
      -- Both (Rset t).orderEmbOfFin _ and (fun i => y (i.cast hcr.symm) t) are strictly increasing maps Fin r0 → Rset t
      let f1 : Fin r₀ ↪o ℝ := (Rset t).orderEmbOfFin (hcard_const t ht_gt)
      let f2 : Fin r₀ ↪o ℝ := OrderEmbedding.ofStrictMono (fun k => y (k.cast hcr.symm) t)
        (fun a b hab => hmono t ht hab)
      have hrange : Set.range f1 = Set.range f2 := by
        rw [Finset.range_orderEmbOfFin]
        have hsub : Finset.univ.image (fun k : Fin r₀ => y (k.cast hcr.symm) t) ⊆ Rset t := by
          intro x hx
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          exact (hy_spec _ t ht).1
        have hinj_f2 : Function.Injective (fun k : Fin r₀ => y (k.cast hcr.symm) t) := f2.injective
        have hcard_im : (Finset.univ.image (fun k : Fin r₀ => y (k.cast hcr.symm) t)).card = (Rset t).card := by
          rw [Finset.card_image_of_injective _ hinj_f2, Finset.card_fin, hcard_const t ht_gt]
        have heq_fs := Finset.eq_of_subset_of_card_le hsub hcard_im.ge
        rw [← heq_fs, Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl
      have h := Finset.orderEmbOfFin_unique (hcard_const t ht_gt) (f := f2)
        (fun k => by
          have hk : f2 k ∈ Set.range f2 := ⟨k, rfl⟩
          rw [← hrange, Finset.range_orderEmbOfFin] at hk
          exact hk) f2.strictMono
      exact congrFun h.symm j
    have h0 : B j t₀ = y j' t₀ := hev.self_of_nhds
    have hsp := hy_spec j' t₀ ⟨by linarith, by linarith⟩
    refine ⟨by rw [h0]; exact (hmem_Rset t₀ _).mp hsp.1, ?_⟩
    rw [h0]
    exact hsp.2.congr_of_eventuallyEq hev
  · have hz_mem : z ∈ Rset t := (hmem_Rset t z).mpr hFz
    have hz_rng : z ∈ Set.range ((Rset t).orderEmbOfFin (hcard_const t ht)) := by
      rw [Finset.range_orderEmbOfFin]; exact hz_mem
    obtain ⟨j, hj⟩ := hz_rng
    exact ⟨j, by dsimp only [B]; rw [dif_pos ht]; exact hj⟩

-- ============================================================================
-- Section 4: Higher Derivatives, Repeated Rolle, Lagrange Interpolation, Counting Bound
-- ============================================================================

private lemma branch_iteratedDeriv_eq {F : Polynomial ℤ[X]} {T₀ : ℝ} {y : ℝ → ℝ}
    (_hy_root : ∀ t, T₀ < t → evalR F t (y t) = 0)
    (hy_dZ : ∀ t, T₀ < t → evalR (dZ F) t (y t) ≠ 0)
    (hy_der : ∀ t, T₀ < t → HasDerivAt y (-evalR (dT F) t (y t) / evalR (dZ F) t (y t)) t) :
    ∀ k : ℕ, ∀ t, T₀ < t →
      iteratedDeriv (k + 1) y t = evalR (P_seq F k) t (y t) / (evalR (dZ F) t (y t)) ^ (2 * k + 1) ∧
      HasDerivAt (iteratedDeriv (k + 1) y)
        (evalR (P_seq F (k + 1)) t (y t) / (evalR (dZ F) t (y t)) ^ (2 * (k + 1) + 1)) t := by
  have hstep : ∀ (k : ℕ) (t : ℝ), T₀ < t →
      HasDerivAt (fun r => evalR (P_seq F k) r (y r) / (evalR (dZ F) r (y r)) ^ (2 * k + 1))
        (evalR (P_seq F (k + 1)) t (y t) / (evalR (dZ F) t (y t)) ^ (2 * (k + 1) + 1)) t := by
    intro k t ht
    have hN := hasDerivAt_evalR_comp (P_seq F k) (hy_der t ht)
    have hD : HasDerivAt (fun r => (evalR (dZ F) r (y r)) ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * (evalR (dZ F) t (y t)) ^ (2 * k) *
          (evalR (dT (dZ F)) t (y t) + evalR (dZ (dZ F)) t (y t) * (-evalR (dT F) t (y t) / evalR (dZ F) t (y t)))) t := by
      have h1 := (hasDerivAt_pow (2 * k + 1) (evalR (dZ F) t (y t))).comp t
        (hasDerivAt_evalR_comp (dZ F) (hy_der t ht))
      simpa only [Function.comp_def, Nat.add_sub_cancel] using h1
    have hQ := hN.fun_div hD (pow_ne_zero _ (hy_dZ t ht))
    refine hQ.congr_deriv ?_
    have hne : evalR (dZ F) t (y t) ≠ 0 := hy_dZ t ht
    have hPsucc : evalR (P_seq F (k + 1)) t (y t) =
        (evalR (dT (P_seq F k)) t (y t) * evalR (dZ F) t (y t) -
          evalR (dZ (P_seq F k)) t (y t) * evalR (dT F) t (y t)) * evalR (dZ F) t (y t) -
        ((2 * k + 1 : ℕ) : ℝ) * (evalR (P_seq F k) t (y t) *
          (evalR (dT (dZ F)) t (y t) * evalR (dZ F) t (y t) -
            evalR (dZ (dZ F)) t (y t) * evalR (dT F) t (y t))) := by
      change evalR ((dT (P_seq F k) * dZ F - dZ (P_seq F k) * dT F) * dZ F -
        ((2 * k + 1 : ℕ) : ℤ) • (P_seq F k * (dT (dZ F) * dZ F - dZ (dZ F) * dT F))) t (y t) = _
      simp only [evalR_sub, evalR_mul, evalR_zsmul, Int.cast_natCast]
    rw [hPsucc]
    have hpow1 : (evalR (dZ F) t (y t)) ^ (2 * k + 1) =
        (evalR (dZ F) t (y t)) ^ (2 * k) * evalR (dZ F) t (y t) := by rw [pow_succ]
    have hpow2 : (evalR (dZ F) t (y t)) ^ (2 * (k + 1) + 1) =
        (evalR (dZ F) t (y t)) ^ (2 * k) * (evalR (dZ F) t (y t)) ^ 3 := by
      rw [← pow_add]; congr 1
    have hAne : (evalR (dZ F) t (y t)) ^ (2 * k) ≠ 0 := pow_ne_zero _ hne
    rw [hpow1, hpow2]
    generalize (evalR (dZ F) t (y t)) ^ (2 * k) = A at hAne ⊢
    push_cast
    field_simp
    ring
  intro k
  induction k with
  | zero =>
    have h1 : ∀ t, T₀ < t → iteratedDeriv 1 y t = evalR (P_seq F 0) t (y t) / (evalR (dZ F) t (y t)) ^ 1 := by
      intro t ht
      rw [iteratedDeriv_one, (hy_der t ht).deriv, P_seq, evalR_neg, pow_one]
    intro t ht
    refine ⟨h1 t ht, ?_⟩
    have hev : iteratedDeriv 1 y =ᶠ[𝓝 t] fun r => evalR (P_seq F 0) r (y r) / (evalR (dZ F) r (y r)) ^ 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr; exact h1 r hr
    exact (hstep 0 t ht).congr_of_eventuallyEq hev
  | succ k ih =>
    have h1 : ∀ t, T₀ < t →
        iteratedDeriv (k + 2) y t = evalR (P_seq F (k + 1)) t (y t) / (evalR (dZ F) t (y t)) ^ (2 * (k + 1) + 1) := by
      intro t ht
      rw [iteratedDeriv_succ]
      exact (ih t ht).2.deriv
    intro t ht
    refine ⟨h1 t ht, ?_⟩
    have hev : iteratedDeriv (k + 2) y =ᶠ[𝓝 t]
        fun r => evalR (P_seq F (k + 1)) r (y r) / (evalR (dZ F) r (y r)) ^ (2 * (k + 1) + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr; exact h1 r hr
    exact (hstep (k + 1) t ht).congr_of_eventuallyEq hev

private lemma repeated_rolle {T₀ : ℝ} :
    ∀ k : ℕ, ∀ {h : ℝ → ℝ},
      (∀ m < k, ∀ t, T₀ < t → DifferentiableAt ℝ (iteratedDeriv m h) t) →
      ∀ pts : Fin (k + 1) → ℝ, StrictMono pts → (∀ j, T₀ < pts j) →
      (∀ j, h (pts j) = 0) →
      ∃ ξ ∈ Icc (pts 0) (pts (Fin.last k)), iteratedDeriv k h ξ = 0 := by
  intro k
  induction k with
  | zero =>
    intro h _ pts _ _ hz
    exact ⟨pts 0, ⟨le_rfl, le_rfl⟩, by simpa using hz 0⟩
  | succ k ih =>
    intro h hdiff pts hmono hgt hz
    have hstep : ∀ j : Fin (k + 1), ∃ s ∈ Ioo (pts j.castSucc) (pts j.succ), deriv h s = 0 := by
      intro j
      have hlt : pts j.castSucc < pts j.succ := hmono j.castSucc_lt_succ
      have hcont : ContinuousOn h (Icc (pts j.castSucc) (pts j.succ)) := fun t ht =>
        (hdiff 0 (Nat.zero_lt_succ k) t (lt_of_lt_of_le (hgt j.castSucc) ht.1)).continuousAt.continuousWithinAt
      exact exists_deriv_eq_zero hlt hcont ((hz j.castSucc).trans (hz j.succ).symm)
    choose s hs_mem hs_der using hstep
    have hs_mono : StrictMono s := by
      intro a b hab
      have h1 : s a < pts a.succ := (hs_mem a).2
      have h2 : pts a.succ ≤ pts b.castSucc := hmono.monotone (by
        change a.1 + 1 ≤ b.1; exact hab)
      have h3 : pts b.castSucc < s b := (hs_mem b).1
      linarith
    have hs_gt : ∀ j, T₀ < s j := fun j => lt_trans (hgt j.castSucc) (hs_mem j).1
    have hdiff' : ∀ m < k, ∀ t, T₀ < t → DifferentiableAt ℝ (iteratedDeriv m (deriv h)) t := by
      intro m hm t ht
      have heq : iteratedDeriv m (deriv h) = iteratedDeriv (m + 1) h := iteratedDeriv_succ'.symm
      rw [heq]
      exact hdiff (m + 1) (Nat.succ_lt_succ hm) t ht
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := ih hdiff' s hs_mono hs_gt hs_der
    rw [← iteratedDeriv_succ'] at hξ_eq
    refine ⟨ξ, ⟨le_trans (hs_mem 0).1.le hξ_mem.1, le_trans hξ_mem.2 (hs_mem (Fin.last k)).2.le⟩, hξ_eq⟩

private lemma poly_antideriv (p : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, Q.derivative = p ∧ Q.natDegree ≤ p.natDegree + 1 := by
  let Q : Polynomial ℝ := ∑ k ∈ p.support, Polynomial.monomial (k + 1) (p.coeff k / (k + 1 : ℝ))
  refine ⟨Q, ?_, ?_⟩
  · ext n
    dsimp only [Q]
    rw [Polynomial.derivative_sum, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.derivative_monomial, Polynomial.coeff_monomial, Nat.add_sub_cancel]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · rw [if_pos rfl]
        simp only [Nat.cast_add, Nat.cast_one]
        exact div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)
      · intro k _ hkn; simp [hkn]
      · intro hni; exact (hni hn).elim
    · rw [Finset.sum_eq_zero fun k hk => if_neg (fun (h : k = n) => hn (h ▸ hk))]
      exact (Polynomial.notMem_support_iff.mp hn).symm
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    change p.support.sup (fun k => (Polynomial.monomial (k + 1) (p.coeff k / (k + 1 : ℝ))).natDegree) ≤ p.natDegree + 1
    rw [Finset.sup_le_iff]
    intro k hk
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.succ_le_succ (Polynomial.le_natDegree_of_mem_supp k hk))

private lemma zero_iteratedDeriv_is_poly {T₁ : ℝ} :
    ∀ m : ℕ, 1 ≤ m → ∀ {h : ℝ → ℝ},
      (∀ k < m, ∀ t, T₁ < t → HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h t) t) →
      (∀ t, T₁ < t → iteratedDeriv m h t = 0) →
      ∃ g : Polynomial ℝ, g.natDegree < m ∧ ∀ t, T₁ < t → h t = g.eval t := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ h hder hzero
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨C (h (T₁ + 1)), by simp, fun t ht => ?_⟩
      simp only [Polynomial.eval_C]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := T₁ + 1) (b := t)
        (fun r hr => by
          have hr_gt : T₁ < r := by
            rw [mem_uIcc] at hr
            rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          have hd := hder 0 one_pos r hr_gt
          simpa [hzero r hr_gt] using hd)
        intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hftc
      linarith
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hder' : ∀ k < m, ∀ t, T₁ < t →
          HasDerivAt (iteratedDeriv k (deriv h)) (iteratedDeriv (k + 1) (deriv h) t) t := by
        intro k hk t ht
        rw [← iteratedDeriv_succ' (n := k), ← iteratedDeriv_succ' (n := k + 1)]
        exact hder (k + 1) (Nat.succ_lt_succ hk) t ht
      have hzero' : ∀ t, T₁ < t → iteratedDeriv m (deriv h) t = 0 := fun t ht => by
        rw [← iteratedDeriv_succ' (n := m)]; exact hzero t ht
      obtain ⟨g', hg'_deg, hg'_eq⟩ := ih hm1 hder' hzero'
      obtain ⟨Q, hQ_der, hQ_deg⟩ := poly_antideriv g'
      let c : ℝ := h (T₁ + 1) - Q.eval (T₁ + 1)
      refine ⟨Q + C c, ?_, fun t ht => ?_⟩
      · exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by omega) (by simp))
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := T₁ + 1) (b := t)
          (f := fun r => h r - Q.eval r) (f' := fun _ => 0)
          (fun r hr => by
            have hr_gt : T₁ < r := by
              rw [mem_uIcc] at hr
              rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
            have hd1 := hder 0 (by omega) r hr_gt
            rw [iteratedDeriv_zero, iteratedDeriv_one] at hd1
            have hd2 : HasDerivAt (fun x => Q.eval x) (g'.eval r) r := by
              simpa [hQ_der] using Polynomial.hasDerivAt Q r
            simpa [hg'_eq r hr_gt] using hd1.fun_sub hd2)
          intervalIntegrable_const
        simp only [intervalIntegral.integral_zero] at hftc
        simp only [Polynomial.eval_add, Polynomial.eval_C, c]
        linarith

-- MonotoneOn lower bound from iteratedDeriv ≥ ε (zero integrability needed!)
private lemma iteratedDeriv_poly_lower_bound {a ε : ℝ} (hε : 0 < ε) :
    ∀ k : ℕ, ∀ {h : ℝ → ℝ},
      (∀ j < k, ∀ t, a ≤ t → HasDerivAt (iteratedDeriv j h) (iteratedDeriv (j + 1) h t) t) →
      (∀ t, a ≤ t → ε ≤ iteratedDeriv k h t) →
      ∃ Q : Polynomial ℝ, (∀ m, k ≤ m → Q.coeff m = 0) ∧
        ∀ t, a ≤ t → ε / (k.factorial : ℝ) * (t - a) ^ k + Q.eval t ≤ h t := by
  intro k
  induction k with
  | zero =>
    intro h _ hge
    exact ⟨0, fun _ _ => Polynomial.coeff_zero _, fun t ht => by simpa using hge t ht⟩
  | succ k ih =>
    intro h hder hge
    have hder' : ∀ j < k, ∀ t, a ≤ t →
        HasDerivAt (iteratedDeriv j (deriv h)) (iteratedDeriv (j + 1) (deriv h) t) t := by
      intro j hj t ht
      rw [← iteratedDeriv_succ' (n := j), ← iteratedDeriv_succ' (n := j + 1)]
      exact hder (j + 1) (Nat.succ_lt_succ hj) t ht
    have hge' : ∀ t, a ≤ t → ε ≤ iteratedDeriv k (deriv h) t := fun t ht => by
      rw [← iteratedDeriv_succ' (n := k)]; exact hge t ht
    obtain ⟨Q, hQ_coeff, hQ_le⟩ := ih hder' hge'
    obtain ⟨Qa, hQa_der, hQa_deg⟩ := poly_antideriv Q
    let Qnew : Polynomial ℝ := Qa + C (h a - Qa.eval a)
    refine ⟨Qnew, fun m hm => ?_, fun t ht => ?_⟩
    · have hQ_deg : Q.natDegree < k ∨ Q = 0 := by
        by_cases h0 : Q = 0
        · exact Or.inr h0
        · left; by_contra hge_k; push Not at hge_k
          exact Polynomial.leadingCoeff_ne_zero.mpr h0 (hQ_coeff Q.natDegree hge_k)
      have hQa_lt : Qa.natDegree < k + 1 := by
        rcases hQ_deg with hlt | h0
        · omega
        · rw [h0] at hQa_der
          have hdeg0 := (Polynomial.derivative_eq_zero).mp hQa_der
          omega
      have hnew_lt : Qnew.natDegree < k + 1 :=
        (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hQa_lt (by simp))
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hnew_lt hm)
    · let G : ℝ → ℝ := fun r => ε / ((k + 1).factorial : ℝ) * (r - a) ^ (k + 1) + Qa.eval r
      have hG_der : ∀ r, HasDerivAt G (ε / (k.factorial : ℝ) * (r - a) ^ k + Q.eval r) r := fun r => by
        have h1 : HasDerivAt (fun x => (x - a) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (r - a) ^ k) r := by
          have hsub : HasDerivAt (fun x : ℝ => x - a) 1 r := (hasDerivAt_id r).sub_const a
          have hcomp := (hasDerivAt_pow (k + 1) (r - a)).comp r hsub
          simpa only [Function.comp_def, Nat.add_sub_cancel, mul_one] using hcomp
        have h2 : HasDerivAt (fun x => ε / ((k + 1).factorial : ℝ) * (x - a) ^ (k + 1))
            (ε / (k.factorial : ℝ) * (r - a) ^ k) r := by
          refine (h1.const_mul _).congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp
        have h3 : HasDerivAt (fun x => Qa.eval x) (Q.eval r) r := by
          simpa [hQa_der] using Polynomial.hasDerivAt Qa r
        exact h2.add h3
      have hmono : MonotoneOn (fun r => h r - G r) (Ici a) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici a) ?_ ?_ ?_
        · intro r hr
          have hd1 := (hder 0 (Nat.zero_lt_succ k) r hr).continuousAt
          exact (hd1.sub (hG_der r).continuousAt).continuousWithinAt
        · intro r hr
          rw [interior_Ici] at hr
          exact ((hder 0 (Nat.zero_lt_succ k) r hr.le).fun_sub (hG_der r)).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Ici] at hr
          have hd1 := hder 0 (Nat.zero_lt_succ k) r hr.le
          rw [iteratedDeriv_zero, iteratedDeriv_one] at hd1
          rw [(hd1.fun_sub (hG_der r)).deriv]
          linarith [hQ_le r hr.le]
      have hle := hmono (Set.mem_Ici.mpr le_rfl) ht ht
      dsimp only [G, Qnew] at hle ⊢
      simp only [sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_add,
        Polynomial.eval_add, Polynomial.eval_C] at hle ⊢
      linarith

private lemma poly_bound_of_coeff_zero {Q : Polynomial ℝ} {M : ℕ}
    (hQ : ∀ m, M + 1 ≤ m → Q.coeff m = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → |Q.eval t| ≤ K * t ^ M := by
  let K : ℝ := 1 + ∑ k ∈ Finset.range (M + 1), |Q.coeff k|
  refine ⟨K, by positivity, fun t ht => ?_⟩
  have hev : Q.eval t = ∑ k ∈ Finset.range (M + 1), Q.coeff k * t ^ k := by
    rw [Polynomial.eval_eq_sum_range' (n := M + 1)]
    by_cases h0 : Q = 0
    · simp [h0]
    · by_contra hge; push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr h0 (hQ Q.natDegree hge)
  rw [hev]
  calc |∑ k ∈ Finset.range (M + 1), Q.coeff k * t ^ k|
      ≤ ∑ k ∈ Finset.range (M + 1), |Q.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (M + 1), |Q.coeff k| * t ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ t)]
    _ ≤ ∑ k ∈ Finset.range (M + 1), |Q.coeff k| * t ^ M := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = (∑ k ∈ Finset.range (M + 1), |Q.coeff k|) * t ^ M := (Finset.sum_mul _ _ _).symm
    _ ≤ K * t ^ M := by
        have htp : 0 ≤ t ^ M := pow_nonneg (by linarith) _
        dsimp only [K]; nlinarith

private lemma branch_higher_deriv_tendsto_zero {T₁ C : ℝ} {M : ℕ} {y : ℝ → ℝ}
    (hT₁ : 1 ≤ T₁) (_hC : 0 < C)
    (hy_bound : ∀ t, T₁ ≤ t → |y t| ≤ C * t ^ M)
    (hy_der : ∀ k ≤ M + 2, ∀ t, T₁ < t → HasDerivAt (iteratedDeriv k y) (iteratedDeriv (k + 1) y t) t)
    (hM1_ne : ∀ t, T₁ < t → iteratedDeriv (M + 1) y t ≠ 0)
    (hM2_ne : ∀ t, T₁ < t → iteratedDeriv (M + 2) y t ≠ 0) :
    Tendsto (iteratedDeriv (M + 1) y) atTop (𝓝 0) := by
  let a : ℝ := T₁ + 1
  have ha_gt : T₁ < a := by dsimp only [a]; linarith
  have ha_ge1 : 1 ≤ a := by dsimp only [a]; linarith
  have hsign : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici a) → (∀ t ≥ a, f t ≠ 0) →
      (∀ t ≥ a, 0 < f t) ∨ (∀ t ≥ a, f t < 0) := by
    intro f hf hne
    rcases lt_or_gt_of_ne (hne a le_rfl) with hneg | hpos
    · right; intro t ht
      by_contra hge; push Not at hge
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht (hf.mono fun x hx => hx.1) ⟨hneg.le, hge⟩
      exact hne c hc.1 hc0
    · left; intro t ht
      by_contra hle; push Not at hle
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht (hf.mono fun x hx => hx.1) ⟨hle, hpos.le⟩
      exact hne c hc.1 hc0
  have hf1_cont : ContinuousOn (iteratedDeriv (M + 1) y) (Ici a) := fun t ht =>
    (hy_der (M + 1) (by omega) t (lt_of_lt_of_le ha_gt ht)).continuousAt.continuousWithinAt
  have hf2_cont : ContinuousOn (iteratedDeriv (M + 2) y) (Ici a) := fun t ht =>
    (hy_der (M + 2) le_rfl t (lt_of_lt_of_le ha_gt ht)).continuousAt.continuousWithinAt
  -- Helper: no ε > 0 can satisfy ε ≤ iteratedDeriv (M + 1) h t on Ici a for |h t| ≤ C t^M
  have hno_eps : ∀ (h : ℝ → ℝ), (∀ t, T₁ ≤ t → |h t| ≤ C * t ^ M) →
      (∀ k ≤ M, ∀ t, T₁ < t → HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h t) t) →
      ∀ ε : ℝ, 0 < ε → ¬ (∀ t ≥ a, ε ≤ iteratedDeriv (M + 1) h t) := by
    intro h hb hd ε hε hge
    obtain ⟨Q, hQ_coeff, hQ_le⟩ := iteratedDeriv_poly_lower_bound hε (M + 1)
      (fun j hj t ht => hd j (Nat.lt_succ_iff.mp hj) t (lt_of_lt_of_le ha_gt ht)) hge
    obtain ⟨K, hK_pos, hK_le⟩ := poly_bound_of_coeff_zero hQ_coeff
    -- Take t large enough that t ≥ 2a and ε / (M+1)! * (t/2)^(M+1) > (C + K) * t^M
    let c0 : ℝ := ε / ((M + 1).factorial : ℝ) / (2 : ℝ) ^ (M + 1)
    have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
    let t : ℝ := max (2 * a) ((C + K) / c0 + 1)
    have ht_2a : 2 * a ≤ t := le_max_left _ _
    have ht_a : a ≤ t := by linarith
    have ht_T₁ : T₁ ≤ t := by linarith
    have ht_ge1 : 1 ≤ t := by linarith
    have ht_pos : 0 < t := by linarith
    have hlow := hQ_le t ht_a
    have hhalf : t / 2 ≤ t - a := by linarith
    have hpow : (t / 2) ^ (M + 1) ≤ (t - a) ^ (M + 1) :=
      pow_le_pow_left₀ (by linarith) hhalf _
    have hfac_pos : 0 < ε / ((M + 1).factorial : ℝ) := by positivity
    have hterm1 : c0 * t ^ (M + 1) ≤ ε / ((M + 1).factorial : ℝ) * (t - a) ^ (M + 1) := by
      have h1 : c0 * t ^ (M + 1) = ε / ((M + 1).factorial : ℝ) * (t / 2) ^ (M + 1) := by
        dsimp only [c0]; rw [div_pow]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hpow hfac_pos.le
    have hup : h t ≤ C * t ^ M := (le_abs_self (h t)).trans (hb t ht_T₁)
    have hQabs : -Q.eval t ≤ K * t ^ M := (neg_le_abs _).trans (hK_le t ht_ge1)
    have hbig : (C + K) * t ^ M < c0 * t ^ (M + 1) := by
      rw [pow_succ]
      have htp : 0 < t ^ M := pow_pos ht_pos M
      have ht_gt : (C + K) / c0 < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have h1 : C + K < c0 * t := by rwa [div_lt_iff₀ hc0_pos, mul_comm] at ht_gt
      calc (C + K) * t ^ M < (c0 * t) * t ^ M := mul_lt_mul_of_pos_right h1 htp
        _ = c0 * (t ^ M * t) := by ring
    linarith
  -- Prove for both signs of y^(M+1): WLOG reduce negative case by negating y!
  have hpos_case : ∀ (h : ℝ → ℝ), (∀ t, T₁ ≤ t → |h t| ≤ C * t ^ M) →
      (∀ k ≤ M + 2, ∀ t, T₁ < t → HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h t) t) →
      (∀ t ≥ a, 0 < iteratedDeriv (M + 1) h t) →
      (∀ t ≥ a, iteratedDeriv (M + 2) h t ≠ 0) →
      Tendsto (iteratedDeriv (M + 1) h) atTop (𝓝 0) := by
    intro h hb hd hpos h2ne
    have h2cont : ContinuousOn (iteratedDeriv (M + 2) h) (Ici a) := fun t ht =>
      (hd (M + 2) le_rfl t (lt_of_lt_of_le ha_gt ht)).continuousAt.continuousWithinAt
    rcases hsign h2cont h2ne with h2pos | h2neg
    · -- Impossible: h^(M+1) would be increasing, hence ≥ h^(M+1)(a) > 0 everywhere!
      exfalso
      have hmono : MonotoneOn (iteratedDeriv (M + 1) h) (Ici a) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici a)
          (fun t ht => (hd (M + 1) (by omega) t (lt_of_lt_of_le ha_gt ht)).continuousAt.continuousWithinAt)
          (fun t ht => (hd (M + 1) (by omega) t (lt_of_lt_of_le ha_gt (interior_subset ht))).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            rw [(hd (M + 1) (by omega) t (lt_of_lt_of_le ha_gt ht.le)).deriv]
            exact (h2pos t ht.le).le)
      exact hno_eps h hb (fun k hk => hd k (by omega)) (iteratedDeriv (M + 1) h a) (hpos a le_rfl)
        (fun t ht => hmono (Set.mem_Ici.mpr le_rfl) ht ht)
    · -- h^(M+1) is positive and antitone on Ici a!
      have hanti : AntitoneOn (iteratedDeriv (M + 1) h) (Ici a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici a)
          (fun t ht => (hd (M + 1) (by omega) t (lt_of_lt_of_le ha_gt ht)).continuousAt.continuousWithinAt)
          (fun t ht => (hd (M + 1) (by omega) t (lt_of_lt_of_le ha_gt (interior_subset ht))).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            rw [(hd (M + 1) (by omega) t (lt_of_lt_of_le ha_gt ht.le)).deriv]
            exact (h2neg t ht.le).le)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hex_lt : ∃ t₀ ≥ a, iteratedDeriv (M + 1) h t₀ < ε := by
        by_contra hnot; push Not at hnot
        exact hno_eps h hb (fun k hk => hd k (by omega)) ε hε hnot
      obtain ⟨t₀, ht₀, ht₀_lt⟩ := hex_lt
      filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
      rw [Real.dist_eq, sub_zero, abs_of_pos (hpos t (le_trans ht₀ ht))]
      exact lt_of_le_of_lt (hanti ht₀ (le_trans ht₀ ht) ht) ht₀_lt
  rcases hsign hf1_cont (fun t ht => hM1_ne t (lt_of_lt_of_le ha_gt ht)) with hpos | hneg
  · exact hpos_case y hy_bound hy_der hpos (fun t ht => hM2_ne t (lt_of_lt_of_le ha_gt ht))
  · have hneg_iter : ∀ k : ℕ, iteratedDeriv k (fun t => -y t) = fun t => -iteratedDeriv k y t := by
      intro k; ext t; exact iteratedDeriv_neg k y t
    have hlim := hpos_case (fun t => -y t)
      (fun t ht => by simpa [abs_neg] using hy_bound t ht)
      (fun k hk t ht => by
        rw [hneg_iter k, hneg_iter (k + 1)]
        exact (hy_der k hk t ht).neg)
      (fun t ht => by rw [hneg_iter]; linarith [hneg t ht])
      (fun t ht => by rw [hneg_iter]; exact neg_ne_zero.mpr (hM2_ne t (lt_of_lt_of_le ha_gt ht)))
    rw [hneg_iter] at hlim
    simpa using hlim.neg

-- Lagrange interpolation polynomial of degree ≤ m matching (pts j, vals j)
private noncomputable def lagrangePoly {m : ℕ} (pts vals : Fin (m + 1) → ℝ) : Polynomial ℝ :=
  ∑ j : Fin (m + 1),
    C (vals j / ∏ l ∈ Finset.univ.erase j, (pts j - pts l)) *
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - C (pts l))

private lemma lagrangePoly_eval {m : ℕ} {pts vals : Fin (m + 1) → ℝ} (hinj : Function.Injective pts)
    (i : Fin (m + 1)) :
    (lagrangePoly pts vals).eval (pts i) = vals i := by
  dsimp only [lagrangePoly]
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hne : (∏ l ∈ Finset.univ.erase i, (pts i - pts l)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hl).1 (hinj h).symm
    exact div_mul_cancel₀ _ hne
  · intro j _ hji
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have h0 : ∏ l ∈ Finset.univ.erase j, (Polynomial.X - C (pts l)).eval (pts i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp)
    rw [h0, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma lagrangePoly_natDegree_le {m : ℕ} (pts vals : Fin (m + 1) → ℝ) :
    (lagrangePoly pts vals).natDegree ≤ m := by
  dsimp only [lagrangePoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  change Finset.univ.sup (fun j : Fin (m + 1) =>
    (C (vals j / ∏ l ∈ Finset.univ.erase j, (pts j - pts l)) *
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - C (pts l))).natDegree) ≤ m
  rw [Finset.sup_le_iff]
  intro j _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simp [Finset.card_erase_of_mem]

private lemma poly_iteratedDeriv_top :
    ∀ (m : ℕ) {p : Polynomial ℝ}, p.natDegree ≤ m → ∀ ξ : ℝ,
      iteratedDeriv m (fun x => p.eval x) ξ = (m.factorial : ℝ) * p.coeff m := by
  intro m
  induction m with
  | zero =>
    intro p hdeg ξ
    have h0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    simp
  | succ m ih =>
    intro p hdeg ξ
    have hder_eq : deriv (fun x => p.eval x) = fun x => p.derivative.eval x :=
      funext fun x => (Polynomial.hasDerivAt p x).deriv
    rw [iteratedDeriv_succ', hder_eq]
    have hdeg' : p.derivative.natDegree ≤ m := by
      calc p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
        _ ≤ m := by omega
    rw [ih hdeg' ξ, Polynomial.coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

private lemma lagrangePoly_coeff_top {m : ℕ} (pts vals : Fin (m + 1) → ℝ) :
    (lagrangePoly pts vals).coeff m =
      ∑ j : Fin (m + 1), vals j / ∏ l ∈ Finset.univ.erase j, (pts j - pts l) := by
  dsimp only [lagrangePoly]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul]
  have hmon : (∏ l ∈ Finset.univ.erase j, (Polynomial.X - C (pts l))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _
  have hdeg : (∏ l ∈ Finset.univ.erase j, (Polynomial.X - C (pts l))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun l _ => Polynomial.monic_X_sub_C _)]
    simp [Finset.card_erase_of_mem]
  have hcoeff : (∏ l ∈ Finset.univ.erase j, (Polynomial.X - C (pts l))).coeff m = 1 := by
    rw [← hmon.coeff_natDegree, hdeg]
  rw [hcoeff, mul_one]

-- Counting lemma for a SINGLE smooth branch y of monic irreducible F of degree ≥ 2!
private lemma branch_few_int_values {F : Polynomial ℤ[X]} (hmon : F.Monic)
    (hdeg : 2 ≤ F.natDegree) (hF_irr : Irreducible (toRatFuncPoly F))
    {T₀ : ℝ} {y : ℝ → ℝ}
    (hy_root : ∀ t, T₀ < t → evalR F t (y t) = 0)
    (hy_dZ : ∀ t, T₀ < t → evalR (dZ F) t (y t) ≠ 0)
    (hy_der : ∀ t, T₀ < t → HasDerivAt y (-evalR (dT F) t (y t) / evalR (dZ F) t (y t)) t)
    (L : ℕ) (_hL : 1 ≤ L) :
    let M := (Finset.range F.natDegree).sup (fun k => (F.coeff k).natDegree)
    ∃ T₂ : ℕ, ∀ X : ℕ, T₂ ≤ X →
      ((Finset.Ico X (X + L)).filter (fun u : ℕ => ∃ w : ℤ, y (u : ℝ) = (w : ℝ))).card ≤ M + 1 := by
  intro M
  have hiter := branch_iteratedDeriv_eq hy_root hy_dZ hy_der
  have hy_all_der : ∀ k : ℕ, ∀ t, T₀ < t →
      HasDerivAt (iteratedDeriv k y) (iteratedDeriv (k + 1) y t) t := by
    intro k t ht
    cases k with
    | zero =>
      rw [iteratedDeriv_zero, iteratedDeriv_one]
      have h := hy_der t ht
      rwa [h.deriv]
    | succ k =>
      have h := hiter k t ht
      have hnext := hiter (k + 1) t ht
      rw [hnext.1]
      exact h.2
  -- Case split on whether F divides P_seq F M or P_seq F (M + 1) in (RatFunc ℚ)[Z]!
  rcases bezout_dichotomy hF_irr (P_seq F M) with hdivM | ⟨TM1, hTM1⟩
  · -- Subcase A1: F ∣ P_seq F M ⇒ y^(M+1) ≡ 0 for t > T1 ⇒ y is a real polynomial of degree ≤ M!
    obtain ⟨T₁, hT₁⟩ := dvd_implies_evalR_zero hdivM
    let T₂ : ℕ := Nat.ceil (max T₀ T₁) + 1
    refine ⟨T₂, fun X hX => ?_⟩
    by_contra hgt; push Not at hgt
    let S := (Finset.Ico X (X + L)).filter (fun u : ℕ => ∃ w : ℤ, y (u : ℝ) = (w : ℝ))
    have hcard : M + 2 ≤ S.card := hgt
    let emb : Fin (M + 2) ↪o ℕ := (Fin.castLEOrderEmb hcard).trans (S.orderEmbOfFin rfl)
    have hT_big : max T₀ T₁ < (T₂ : ℝ) := by
      dsimp only [T₂]; push_cast; linarith [Nat.le_ceil (max T₀ T₁)]
    have hzeroM1 : ∀ t, max T₀ T₁ < t → iteratedDeriv (M + 1) y t = 0 := fun t ht => by
      have ht0 : T₀ < t := lt_of_le_of_lt (le_max_left _ _) ht
      have ht1 : T₁ < t := lt_of_le_of_lt (le_max_right _ _) ht
      rw [(hiter M t ht0).1, hT₁ t ht1 (y t) (hy_root t ht0), zero_div]
    obtain ⟨g, hg_deg, hg_eq⟩ := zero_iteratedDeriv_is_poly (M + 1) (Nat.succ_pos M)
      (fun k hk t ht => hy_all_der k t (lt_of_le_of_lt (le_max_left _ _) ht)) hzeroM1
    -- Construct rational polynomial pQ matching y at emb 0, ..., emb M (M+1 points)
    have hemb_mem : ∀ j : Fin (M + 1), emb j.castSucc ∈ S := fun j =>
      S.orderEmbOfFin_mem rfl (Fin.castLEOrderEmb hcard j.castSucc)
    have hvals : ∀ j : Fin (M + 1), ∃ w : ℤ, y ((emb j.castSucc : ℕ) : ℝ) = (w : ℝ) := fun j =>
      (Finset.mem_filter.mp (hemb_mem j)).2
    choose w hw using hvals
    let pQ : ℚ[X] := ∑ j : Fin (M + 1),
      C ((w j : ℚ) / ∏ l ∈ Finset.univ.erase j, (((emb j.castSucc : ℕ) : ℚ) - ((emb l.castSucc : ℕ) : ℚ))) *
        ∏ l ∈ Finset.univ.erase j, (Polynomial.X - C ((emb l.castSucc : ℕ) : ℚ))
    have hpQ_map : pQ.map (Rat.castHom ℝ) = lagrangePoly (fun j => ((emb j.castSucc : ℕ) : ℝ)) (fun j => (w j : ℝ)) := by
      dsimp only [pQ, lagrangePoly]
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
      congr 1
      · congr 1; simp [map_div₀, map_prod]
      · refine Finset.prod_congr rfl fun l _ => by simp
    have hpQ_deg : (pQ.map (Rat.castHom ℝ)).natDegree ≤ M := by
      rw [hpQ_map]; exact lagrangePoly_natDegree_le _ _
    have hg_eq_pQ : g = pQ.map (Rat.castHom ℝ) := by
      by_contra hne
      have hdiff_ne : g - pQ.map (Rat.castHom ℝ) ≠ 0 := sub_ne_zero.mpr hne
      have hdiff_deg : (g - pQ.map (Rat.castHom ℝ)).natDegree ≤ M :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (Nat.lt_succ_iff.mp hg_deg) hpQ_deg)
      have hroots : ∀ j : Fin (M + 1),
          ((emb j.castSucc : ℕ) : ℝ) ∈ (g - pQ.map (Rat.castHom ℝ)).roots.toFinset := fun j => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, hpQ_map]
        have hinj : Function.Injective (fun j : Fin (M + 1) => ((emb j.castSucc : ℕ) : ℝ)) :=
          Nat.cast_injective.comp (emb.injective.comp (Fin.castSucc_injective _))
        rw [lagrangePoly_eval hinj j, ← hw j]
        have hgt_T : max T₀ T₁ < ((emb j.castSucc : ℕ) : ℝ) := by
          have hgeX : X ≤ emb j.castSucc := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hemb_mem j)).1).1
          have hgeT₂ : (T₂ : ℝ) ≤ ((emb j.castSucc : ℕ) : ℝ) := Nat.cast_le.mpr (le_trans hX hgeX)
          linarith
        rw [← hg_eq _ hgt_T, sub_self]
      have hcard_roots : M + 1 ≤ (g - pQ.map (Rat.castHom ℝ)).roots.toFinset.card := by
        have hsub : Finset.univ.image (fun j : Fin (M + 1) => ((emb j.castSucc : ℕ) : ℝ)) ⊆
            (g - pQ.map (Rat.castHom ℝ)).roots.toFinset := by
          intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hroots j
        have h1 := Finset.card_le_card hsub
        have hinj : Function.Injective (fun j : Fin (M + 1) => ((emb j.castSucc : ℕ) : ℝ)) :=
          Nat.cast_injective.comp (emb.injective.comp (Fin.castSucc_injective _))
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at h1
        exact h1
      have hle_deg := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (g - pQ.map (Rat.castHom ℝ)))
      omega
    -- Now F(t, pQ(t)) = 0 for ALL t > max T0 T1 ⇒ X - C(pQ) ∣ toRatFuncPoly F, contradicting irreducibility!
    have hFpQ_zero : (toRatFuncPoly F).eval (algebraMap ℚ[X] (RatFunc ℚ) pQ) = 0 := by
      -- Evaluate F(T, pQ(T)) as a polynomial in ℚ[X]
      let FQ : Polynomial ℚ[X] := F.map (Polynomial.mapRingHom (Int.castRingHom ℚ))
      have hev_eq : (toRatFuncPoly F).eval (algebraMap ℚ[X] (RatFunc ℚ) pQ) =
          algebraMap ℚ[X] (RatFunc ℚ) (FQ.eval pQ) := by
        dsimp only [toRatFuncPoly, FQ]
        rw [Polynomial.coe_mapRingHom, ← Polynomial.map_map, Polynomial.eval_map_apply]
      rw [hev_eq]
      have hFQ0 : FQ.eval pQ = 0 := by
        by_contra hne0
        have hRne0 : (FQ.eval pQ).map (Rat.castHom ℝ) ≠ 0 := by
          intro h0; exact hne0 (Polynomial.map_injective _ Rat.cast_injective (h0.trans (Polynomial.map_zero _).symm))
        let Rpts := ((FQ.eval pQ).map (Rat.castHom ℝ)).roots.toFinset
        let t_big : ℝ := max (max T₀ T₁) (if h : Rpts.Nonempty then Rpts.max' h else 0) + 1
        have ht_gt : max T₀ T₁ < t_big := by
          dsimp only [t_big]
          linarith [le_max_left (max T₀ T₁) (if h : Rpts.Nonempty then Rpts.max' h else 0)]
        have ht_root : ((FQ.eval pQ).map (Rat.castHom ℝ)).eval t_big = 0 := by
          have hev_r : ((FQ.eval pQ).map (Rat.castHom ℝ)).eval t_big =
              evalR F t_big ((pQ.map (Rat.castHom ℝ)).eval t_big) := by
            let ψ : ℚ[X] →+* ℝ := (Polynomial.evalRingHom t_big).comp (Polynomial.mapRingHom (Rat.castHom ℝ))
            have hhom : ψ.comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
                (Polynomial.evalRingHom t_big).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)) := by
              apply Polynomial.ringHom_ext
              · intro a; simp [ψ]
              · simp [ψ]
            change ψ (FQ.eval pQ) = evalR F t_big (ψ pQ)
            dsimp only [FQ, evalR]
            rw [← Polynomial.eval_map_apply, Polynomial.map_map, hhom]
          rw [hev_r, ← hg_eq_pQ, ← hg_eq t_big ht_gt]
          exact hy_root t_big (lt_of_le_of_lt (le_max_left _ _) ht_gt)
        have ht_mem : t_big ∈ Rpts := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne0).mpr ht_root)
        have hne_r : Rpts.Nonempty := ⟨t_big, ht_mem⟩
        have hle_max : t_big ≤ Rpts.max' hne_r := Finset.le_max' Rpts t_big ht_mem
        have hlt_big : Rpts.max' hne_r < t_big := by
          dsimp only [t_big]
          rw [dif_pos hne_r]
          linarith [le_max_right (max T₀ T₁) (Rpts.max' hne_r)]
        linarith
      rw [hFQ0, map_zero]
    have hdvd_lin : Polynomial.X - C (algebraMap ℚ[X] (RatFunc ℚ) pQ) ∣ toRatFuncPoly F :=
      Polynomial.dvd_iff_isRoot.mpr hFpQ_zero
    obtain ⟨Q, hQ⟩ := hdvd_lin
    rcases hF_irr.isUnit_or_isUnit hQ with hu | hQu
    · have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at h1; omega
    · have hFK_deg : (toRatFuncPoly F).natDegree = F.natDegree := by
        have h1 : Function.Injective ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) :=
          (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp (Polynomial.map_injective _ Int.cast_injective)
        exact Polynomial.natDegree_map_eq_of_injective h1 F
      have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hF_irr.ne_zero hQ
      have hX_ne : Polynomial.X - C (algebraMap ℚ[X] (RatFunc ℚ) pQ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hmul_deg := congrArg Polynomial.natDegree hQ
      rw [Polynomial.natDegree_mul hX_ne hQ_ne, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_eq_zero_of_isUnit hQu, hFK_deg] at hmul_deg
      omega
  · -- Now P_seq F M is NOT divisible by F! Case split on P_seq F (M + 1)!
    rcases bezout_dichotomy hF_irr (P_seq F (M + 1)) with hdivM1 | ⟨TM2, hTM2⟩
    · -- Subcase A2: F ∣ P_seq F (M + 1) ⇒ y^(M+2) ≡ 0 for t > T1 ⇒ y is polynomial of degree ≤ M + 1!
      -- Wait: if y^(M+2) ≡ 0 on (T1, ∞), then y^(M+1) is a CONSTANT c on (T1, ∞)!
      -- Since c ≠ 0 (by hTM1!), |y(t)| ~ |c|/(M+1)! t^(M+1), contradicting |y(t)| ≤ C t^M!
      exfalso
      obtain ⟨T1, hT1⟩ := dvd_implies_evalR_zero hdivM1
      obtain ⟨C, hC_pos, hC_le⟩ := monic_root_poly_growth hmon
      let Tbig : ℝ := max (max T₀ 1) (max TM1 T1) + 1
      have hTbig_0 : T₀ < Tbig := by dsimp only [Tbig]; linarith [le_max_left T₀ 1, le_max_left (max T₀ 1) (max TM1 T1)]
      have hTbig_1 : 1 ≤ Tbig := by dsimp only [Tbig]; linarith [le_max_right T₀ 1, le_max_left (max T₀ 1) (max TM1 T1)]
      have hTbig_M1 : TM1 < Tbig := by dsimp only [Tbig]; linarith [le_max_left TM1 T1, le_max_right (max T₀ 1) (max TM1 T1)]
      have hTbig_T1 : T1 < Tbig := by dsimp only [Tbig]; linarith [le_max_right TM1 T1, le_max_right (max T₀ 1) (max TM1 T1)]
      have hconst : ∀ t ≥ Tbig, iteratedDeriv (M + 1) y t = iteratedDeriv (M + 1) y Tbig := fun t ht => by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Tbig) (b := t)
          (f := iteratedDeriv (M + 1) y) (f' := fun _ => 0)
          (fun r hr => by
            have hr_ge : Tbig ≤ r := by rw [Set.uIcc_of_le ht] at hr; exact hr.1
            have hd := hy_all_der (M + 1) r (lt_of_lt_of_le hTbig_0 hr_ge)
            have h0 : iteratedDeriv (M + 2) y r = 0 := by
              rw [(hiter (M + 1) r (lt_of_lt_of_le hTbig_0 hr_ge)).1,
                hT1 r (lt_of_lt_of_le hTbig_T1 hr_ge) (y r) (hy_root r (lt_of_lt_of_le hTbig_0 hr_ge)), zero_div]
            simpa [h0] using hd)
          intervalIntegrable_const
        simp only [intervalIntegral.integral_zero] at hftc
        linarith
      have hc_ne : iteratedDeriv (M + 1) y Tbig ≠ 0 := by
        rw [(hiter M Tbig hTbig_0).1]
        exact div_ne_zero (hTM1 Tbig hTbig_M1 (y Tbig) (hy_root Tbig hTbig_0))
          (pow_ne_zero _ (hy_dZ Tbig hTbig_0))
      -- Either c > 0 (contradicts y ≤ C t^M) or c < 0 (contradicts -y ≤ C t^M)
      have hcontra : ∀ (h : ℝ → ℝ), (∀ t ≥ Tbig, |h t| ≤ C * t ^ M) →
          (∀ j < M + 1, ∀ t ≥ Tbig, HasDerivAt (iteratedDeriv j h) (iteratedDeriv (j + 1) h t) t) →
          ∀ c : ℝ, 0 < c → (∀ t ≥ Tbig, iteratedDeriv (M + 1) h t = c) → False := by
        intro h hb hd c hc hceq
        obtain ⟨Q, hQ_coeff, hQ_le⟩ := iteratedDeriv_poly_lower_bound hc (M + 1) hd (fun t ht => (hceq t ht).ge)
        obtain ⟨K, hK_pos, hK_le⟩ := poly_bound_of_coeff_zero hQ_coeff
        let c0 : ℝ := c / ((M + 1).factorial : ℝ) / (2 : ℝ) ^ (M + 1)
        have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
        let t : ℝ := max (2 * Tbig) ((C + K) / c0 + 1)
        have ht_2 : 2 * Tbig ≤ t := le_max_left _ _
        have ht_ge : Tbig ≤ t := by linarith
        have ht_ge1 : 1 ≤ t := by linarith
        have ht_pos : 0 < t := by linarith
        have hlow := hQ_le t ht_ge
        have hpow : (t / 2) ^ (M + 1) ≤ (t - Tbig) ^ (M + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
        have hterm1 : c0 * t ^ (M + 1) ≤ c / ((M + 1).factorial : ℝ) * (t - Tbig) ^ (M + 1) := by
          have h1 : c0 * t ^ (M + 1) = c / ((M + 1).factorial : ℝ) * (t / 2) ^ (M + 1) := by
            dsimp only [c0]; rw [div_pow]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
        have hup : h t ≤ C * t ^ M := (le_abs_self _).trans (hb t ht_ge)
        have hQabs : -Q.eval t ≤ K * t ^ M := (neg_le_abs _).trans (hK_le t ht_ge1)
        have hbig : (C + K) * t ^ M < c0 * t ^ (M + 1) := by
          rw [pow_succ]
          have ht_gt : (C + K) / c0 < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
          have h1 : C + K < c0 * t := by rwa [div_lt_iff₀ hc0_pos, mul_comm] at ht_gt
          calc (C + K) * t ^ M < (c0 * t) * t ^ M := mul_lt_mul_of_pos_right h1 (pow_pos ht_pos M)
            _ = c0 * (t ^ M * t) := by ring
        linarith
      rcases lt_or_gt_of_ne hc_ne with hneg | hpos
      · have hneg_iter : ∀ k : ℕ, iteratedDeriv k (fun t => -y t) = fun t => -iteratedDeriv k y t :=
          fun k => funext fun t => iteratedDeriv_neg k y t
        exact hcontra (fun t => -y t)
          (fun t ht => by simpa [abs_neg] using hC_le t (le_trans hTbig_1 ht) (y t) (hy_root t (lt_of_lt_of_le hTbig_0 ht)))
          (fun j _ t ht => by
            rw [hneg_iter j, hneg_iter (j + 1)]
            exact (hy_all_der j t (lt_of_lt_of_le hTbig_0 ht)).neg)
          (-iteratedDeriv (M + 1) y Tbig) (by linarith)
          (fun t ht => by rw [hneg_iter]; linarith [hconst t ht])
      · exact hcontra y
          (fun t ht => hC_le t (le_trans hTbig_1 ht) (y t) (hy_root t (lt_of_lt_of_le hTbig_0 ht)))
          (fun j _ t ht => hy_all_der j t (lt_of_lt_of_le hTbig_0 ht))
          (iteratedDeriv (M + 1) y Tbig) hpos hconst
    · -- Subcase B: Neither P_seq F M nor P_seq F (M + 1) is divisible by F ⇒ y^(M+1) → 0!
      obtain ⟨C, hC_pos, hC_le⟩ := monic_root_poly_growth hmon
      let T₁ : ℝ := max (max T₀ 1) (max TM1 TM2)
      have hT₁_1 : 1 ≤ T₁ := (le_max_right T₀ 1).trans (le_max_left _ _)
      have hT₁_0 : T₀ ≤ T₁ := (le_max_left T₀ 1).trans (le_max_left _ _)
      have hT₁_M1 : TM1 ≤ T₁ := (le_max_left TM1 TM2).trans (le_max_right _ _)
      have hT₁_M2 : TM2 ≤ T₁ := (le_max_right TM1 TM2).trans (le_max_right _ _)
      have hM1_ne : ∀ t, T₁ < t → iteratedDeriv (M + 1) y t ≠ 0 := fun t ht => by
        rw [(hiter M t (lt_of_le_of_lt hT₁_0 ht)).1]
        exact div_ne_zero (hTM1 t (lt_of_le_of_lt hT₁_M1 ht) (y t) (hy_root t (lt_of_le_of_lt hT₁_0 ht)))
          (pow_ne_zero _ (hy_dZ t (lt_of_le_of_lt hT₁_0 ht)))
      have hM2_ne : ∀ t, T₁ < t → iteratedDeriv (M + 2) y t ≠ 0 := fun t ht => by
        rw [(hiter (M + 1) t (lt_of_le_of_lt hT₁_0 ht)).1]
        exact div_ne_zero (hTM2 t (lt_of_le_of_lt hT₁_M2 ht) (y t) (hy_root t (lt_of_le_of_lt hT₁_0 ht)))
          (pow_ne_zero _ (hy_dZ t (lt_of_le_of_lt hT₁_0 ht)))
      let T₁' : ℝ := T₁ + 1
      have hT₁'_1 : 1 ≤ T₁' := by dsimp only [T₁']; linarith
      have htend : Tendsto (iteratedDeriv (M + 1) y) atTop (𝓝 0) :=
        branch_higher_deriv_tendsto_zero hT₁'_1 hC_pos
          (fun t ht => hC_le t (le_trans hT₁_1 (by dsimp only [T₁'] at ht; linarith))
            (y t) (hy_root t (lt_of_le_of_lt hT₁_0 (by dsimp only [T₁'] at ht; linarith))))
          (fun k _ t ht => hy_all_der k t (lt_of_le_of_lt hT₁_0 (by dsimp only [T₁'] at ht; linarith)))
          (fun t ht => hM1_ne t (by dsimp only [T₁'] at ht; linarith))
          (fun t ht => hM2_ne t (by dsimp only [T₁'] at ht; linarith))
      let ε : ℝ := ((M + 1).factorial : ℝ) / ((L.factorial : ℝ) ^ (M + 1))
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        have h1 : (0 : ℝ) < ((M + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h2 : (0 : ℝ) < (L.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        positivity
      obtain ⟨T_lim, hT_lim⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htend ε hε_pos)
      let T₂ : ℕ := Nat.ceil (max T₁ T_lim) + 1
      refine ⟨T₂, fun X hX => ?_⟩
      by_contra hgt; push Not at hgt
      let S := (Finset.Ico X (X + L)).filter (fun u : ℕ => ∃ w : ℤ, y (u : ℝ) = (w : ℝ))
      have hcard : M + 2 ≤ S.card := hgt
      let emb : Fin (M + 2) ↪o ℕ := (Fin.castLEOrderEmb hcard).trans (S.orderEmbOfFin rfl)
      have hemb_mem : ∀ j : Fin (M + 2), emb j ∈ S := fun j =>
        S.orderEmbOfFin_mem rfl (Fin.castLEOrderEmb hcard j)
      have hemb_Ico : ∀ j : Fin (M + 2), X ≤ emb j ∧ emb j < X + L := fun j =>
        Finset.mem_Ico.mp (Finset.mem_filter.mp (hemb_mem j)).1
      have hvals : ∀ j : Fin (M + 2), ∃ w : ℤ, y ((emb j : ℕ) : ℝ) = (w : ℝ) := fun j =>
        (Finset.mem_filter.mp (hemb_mem j)).2
      choose w hw using hvals
      let pts : Fin (M + 2) → ℝ := fun j => ((emb j : ℕ) : ℝ)
      let vals : Fin (M + 2) → ℝ := fun j => (w j : ℝ)
      let p : Polynomial ℝ := lagrangePoly pts vals
      let h : ℝ → ℝ := fun t => y t - p.eval t
      have hpts_mono : StrictMono pts := fun a b hab => Nat.cast_lt.mpr (emb.strictMono hab)
      have hT_big : max T₁ T_lim < (T₂ : ℝ) := by
        dsimp only [T₂]; push_cast; linarith [Nat.le_ceil (max T₁ T_lim)]
      have hpts_gt_max : ∀ j : Fin (M + 2), max T₁ T_lim < pts j := fun j => by
        have hge : (T₂ : ℝ) ≤ pts j := Nat.cast_le.mpr (le_trans hX (hemb_Ico j).1)
        linarith
      have hpts_gt : ∀ j : Fin (M + 2), T₁ < pts j := fun j =>
        lt_of_le_of_lt (le_max_left _ _) (hpts_gt_max j)
      have hpoly_der : ∀ (m : ℕ) (q : Polynomial ℝ) (t : ℝ),
          HasDerivAt (iteratedDeriv m (fun x => q.eval x))
            (iteratedDeriv (m + 1) (fun x => q.eval x) t) t := by
        intro m
        induction m with
        | zero =>
          intro q t
          rw [iteratedDeriv_zero, iteratedDeriv_one]
          have hd := Polynomial.hasDerivAt q t
          rwa [hd.deriv]
        | succ m ih =>
          intro q t
          have heq : deriv (fun x => q.eval x) = fun x => q.derivative.eval x :=
            funext fun x => (Polynomial.hasDerivAt q x).deriv
          rw [iteratedDeriv_succ', iteratedDeriv_succ', heq]
          exact ih q.derivative t
      have hsub_iter : ∀ m : ℕ, ∀ t, T₀ < t →
          iteratedDeriv m h t = iteratedDeriv m y t - iteratedDeriv m (fun x => p.eval x) t := by
        intro m
        induction m with
        | zero => intro t _; rfl
        | succ m ih =>
          intro t ht
          rw [iteratedDeriv_succ]
          have hevq : iteratedDeriv m h =ᶠ[𝓝 t]
              fun r => iteratedDeriv m y r - iteratedDeriv m (fun x => p.eval x) r :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun r hr => ih r hr
          rw [hevq.deriv_eq]
          exact ((hy_all_der m t ht).sub (hpoly_der m p t)).deriv
      have hh_diff : ∀ m < M + 1, ∀ t, T₁ < t → DifferentiableAt ℝ (iteratedDeriv m h) t := by
        intro m _ t ht
        have ht0 : T₀ < t := lt_of_le_of_lt hT₁_0 ht
        have hevq : iteratedDeriv m h =ᶠ[𝓝 t]
            fun r => iteratedDeriv m y r - iteratedDeriv m (fun x => p.eval x) r :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht0) fun r hr => hsub_iter m r hr
        exact (((hy_all_der m t ht0).sub (hpoly_der m p t)).differentiableAt).congr_of_eventuallyEq hevq
      have hh_zero : ∀ j : Fin (M + 2), h (pts j) = 0 := fun j => by
        dsimp only [h, p]
        rw [lagrangePoly_eval hpts_mono.injective j, hw j, sub_self]
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := repeated_rolle (M + 1) hh_diff pts hpts_mono hpts_gt hh_zero
      have hξ_gt_max : max T₁ T_lim < ξ := lt_of_lt_of_le (hpts_gt_max 0) hξ_mem.1
      have hξ_gt_T1 : T₁ < ξ := lt_of_le_of_lt (le_max_left _ _) hξ_gt_max
      have hξ_gt_T0 : T₀ < ξ := lt_of_le_of_lt hT₁_0 hξ_gt_T1
      have hξ_ge_lim : T_lim ≤ ξ := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hξ_gt_max)
      rw [hsub_iter (M + 1) ξ hξ_gt_T0,
        poly_iteratedDeriv_top (M + 1) (lagrangePoly_natDegree_le pts vals) ξ,
        lagrangePoly_coeff_top] at hξ_eq
      let c : ℝ := ∑ j : Fin (M + 2), vals j / ∏ l ∈ Finset.univ.erase j, (pts j - pts l)
      have hyξ_eq : iteratedDeriv (M + 1) y ξ = ((M + 1).factorial : ℝ) * c := by
        change iteratedDeriv (M + 1) y ξ - ((M + 1).factorial : ℝ) * c = 0 at hξ_eq
        linarith
      have hc_ne : c ≠ 0 := by
        intro hc0
        rw [hc0, mul_zero] at hyξ_eq
        exact hM1_ne ξ hξ_gt_T1 hyξ_eq
      -- Show ((L.factorial : ℝ) ^ (M + 1)) * c is an integer!
      have hdvd_term : ∀ j : Fin (M + 2),
          (∏ l ∈ Finset.univ.erase j, ((emb j : ℤ) - (emb l : ℤ))) ∣ (L.factorial : ℤ) ^ (M + 1) := by
        intro j
        have hcard_er : (Finset.univ.erase j).card = M + 1 := by
          simp [Finset.card_erase_of_mem]
        have hpow_eq : (L.factorial : ℤ) ^ (M + 1) = ∏ _l ∈ Finset.univ.erase j, (L.factorial : ℤ) := by
          rw [Finset.prod_const, hcard_er]
        rw [hpow_eq]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun l hl => ?_
        have hne : l ≠ j := (Finset.mem_erase.mp hl).1
        have hlj : emb l ≠ emb j := fun h => hne (emb.injective h)
        have hjI := hemb_Ico j
        have hlI := hemb_Ico l
        rcases lt_or_gt_of_ne hlj with hlt | hgt'
        · have hdvd_nat : emb j - emb l ∣ L.factorial :=
            Nat.dvd_factorial (by omega) (by omega)
          have hsub_eq : (emb j : ℤ) - (emb l : ℤ) = ((emb j - emb l : ℕ) : ℤ) := by omega
          rw [hsub_eq]
          exact Int.natCast_dvd_natCast.mpr hdvd_nat
        · have hdvd_nat : emb l - emb j ∣ L.factorial :=
            Nat.dvd_factorial (by omega) (by omega)
          have hsub_eq : (emb j : ℤ) - (emb l : ℤ) = -(((emb l - emb j : ℕ) : ℤ)) := by omega
          rw [hsub_eq]
          exact neg_dvd.mpr (Int.natCast_dvd_natCast.mpr hdvd_nat)
      choose qz hqz using hdvd_term
      let N : ℤ := ∑ j : Fin (M + 2), w j * qz j
      have hN_eq : (N : ℝ) = ((L.factorial : ℝ) ^ (M + 1)) * c := by
        dsimp only [N, c]
        rw [Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        have hprod_ne : (∏ l ∈ Finset.univ.erase j, (pts j - pts l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr fun h =>
            (Finset.mem_erase.mp hl).1 (hpts_mono.injective h).symm
        have hqzR : ((L.factorial : ℝ) ^ (M + 1)) =
            (∏ l ∈ Finset.univ.erase j, (pts j - pts l)) * (qz j : ℝ) := by
          have hcast := congrArg (fun x : ℤ => (x : ℝ)) (hqz j)
          simpa [pts] using hcast
        rw [hqzR]
        dsimp only [vals]
        field_simp
      have hN_ne : N ≠ 0 := by
        intro hN0
        rw [hN0, Int.cast_zero] at hN_eq
        have hLf_ne : ((L.factorial : ℝ) ^ (M + 1)) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))
        exact mul_ne_zero hLf_ne hc_ne hN_eq.symm
      have hN_abs_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
        exact_mod_cast h1
      have hLfac_pos : (0 : ℝ) < (L.factorial : ℝ) ^ (M + 1) :=
        pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos L)) _
      have hc_ge : 1 / ((L.factorial : ℝ) ^ (M + 1)) ≤ |c| := by
        rw [hN_eq, abs_mul, abs_of_pos hLfac_pos] at hN_abs_ge1
        rwa [div_le_iff₀ hLfac_pos, mul_comm]
      have hsmall : |iteratedDeriv (M + 1) y ξ| < ε := by
        have h := hT_lim ξ hξ_ge_lim
        simpa [Real.dist_eq] using h
      have hMfac_pos : (0 : ℝ) < ((M + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hbig : ε ≤ |iteratedDeriv (M + 1) y ξ| := by
        rw [hyξ_eq, abs_mul, abs_of_pos hMfac_pos]
        dsimp only [ε]
        calc ((M + 1).factorial : ℝ) / ((L.factorial : ℝ) ^ (M + 1))
            = ((M + 1).factorial : ℝ) * (1 / ((L.factorial : ℝ) ^ (M + 1))) := by ring
          _ ≤ ((M + 1).factorial : ℝ) * |c| := mul_le_mul_of_nonneg_left hc_ge hMfac_pos.le
      linarith

-- ============================================================================
-- Section 5: Counting Integer Roots of Monic Irreducibles & Final Assembly (H3)
-- ============================================================================

private lemma monic_irred_few_int_roots {F : Polynomial ℤ[X]} (hmon : F.Monic)
    (hdeg : 2 ≤ F.natDegree) (hF_irr : Irreducible (toRatFuncPoly F))
    (L : ℕ) (hL : 1 ≤ L) :
    let M := (Finset.range F.natDegree).sup (fun k => (F.coeff k).natDegree)
    ∃ T₂ : ℕ, ∀ X : ℕ, T₂ ≤ X →
      ((Finset.Ico X (X + L)).filter (fun u : ℕ => ∃ w : ℤ, evalR F (u : ℝ) (w : ℝ) = 0)).card ≤
        F.natDegree * (M + 1) := by
  intro M
  obtain ⟨T₀, hT₀⟩ := dZ_eventually_ne_zero hdeg hF_irr
  obtain ⟨r, y, hr_le, hy_spec, hy_cover⟩ := global_smooth_branches hmon hT₀
  have hy_root : ∀ j t, T₀ < t → evalR F t (y j t) = 0 := fun j t ht => (hy_spec j t ht).1
  have hy_dZ : ∀ j t, T₀ < t → evalR (dZ F) t (y j t) ≠ 0 := fun j t ht => hT₀ t ht _ (hy_root j t ht)
  have hy_der : ∀ j t, T₀ < t → HasDerivAt (y j) (-evalR (dT F) t (y j t) / evalR (dZ F) t (y j t)) t :=
    fun j t ht => (hy_spec j t ht).2
  have hbr : ∀ j : Fin r, ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ((Finset.Ico X (X + L)).filter (fun u : ℕ => ∃ w : ℤ, y j (u : ℝ) = (w : ℝ))).card ≤ M + 1 :=
    fun j => branch_few_int_values hmon hdeg hF_irr (hy_root j) (hy_dZ j) (hy_der j) L hL
  choose T_br hT_br using hbr
  let T₂ : ℕ := max (Nat.ceil T₀ + 1) (Finset.univ.sup T_br)
  refine ⟨T₂, fun X hX => ?_⟩
  have hsub : (Finset.Ico X (X + L)).filter (fun u : ℕ => ∃ w : ℤ, evalR F (u : ℝ) (w : ℝ) = 0) ⊆
      Finset.univ.biUnion (fun j : Fin r =>
        (Finset.Ico X (X + L)).filter (fun u : ℕ => ∃ w : ℤ, y j (u : ℝ) = (w : ℝ))) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨w, hw⟩ := hu.2
    have hu_gt : T₀ < (u : ℝ) := by
      have h1 : (Nat.ceil T₀ + 1 : ℕ) ≤ u := le_trans (le_trans (le_max_left _ _) hX) (Finset.mem_Ico.mp hu.1).1
      have h2 : (Nat.ceil T₀ : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil T₀]
    obtain ⟨j, hj⟩ := hy_cover (u : ℝ) hu_gt (w : ℝ) hw
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hu.1, ⟨w, hj⟩⟩⟩
  calc ((Finset.Ico X (X + L)).filter (fun u : ℕ => ∃ w : ℤ, evalR F (u : ℝ) (w : ℝ) = 0)).card
      ≤ (Finset.univ.biUnion (fun j : Fin r =>
          (Finset.Ico X (X + L)).filter (fun u : ℕ => ∃ w : ℤ, y j (u : ℝ) = (w : ℝ)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : Fin r,
          ((Finset.Ico X (X + L)).filter (fun u : ℕ => ∃ w : ℤ, y j (u : ℝ) = (w : ℝ))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin r, (M + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact hT_br j X (le_trans (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _)) hX)
    _ = r * (M + 1) := by simp
    _ ≤ F.natDegree * (M + 1) := Nat.mul_le_mul_right _ hr_le

private lemma rat_poly_nat_eventually_ne_zero (f : ℚ[X]) (hf : f ≠ 0) :
    ∃ N : ℕ, ∀ u : ℕ, N ≤ u → f.eval (u : ℚ) ≠ 0 := by
  let S : Finset ℚ := f.roots.toFinset
  refine ⟨S.sup (fun q => Nat.ceil q) + 1, fun u hu hroot => ?_⟩
  have huS : (u : ℚ) ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr hroot)
  have hle : Nat.ceil (u : ℚ) ≤ S.sup (fun q => Nat.ceil q) := Finset.le_sup huS
  have hceil : Nat.ceil (u : ℚ) = u := Nat.ceil_natCast u
  omega

private lemma evalR_of_rat_int (F : Polynomial ℤ[X]) (u : ℕ) (w : ℤ) :
    evalR F (u : ℝ) (w : ℝ) =
      (((F.map ((Polynomial.evalRingHom (u : ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))).eval (w : ℚ) : ℚ) : ℝ) := by
  rw [evalR_eq_sum]
  let evQ : ℤ[X] →+* ℚ := (Polynomial.evalRingHom (u : ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hQ : (F.map evQ).eval (w : ℚ) =
      ∑ k ∈ F.support, ((F.coeff k).map (Int.castRingHom ℚ)).eval (u : ℚ) * (w : ℚ) ^ k := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    rw [Finset.sum_subset (Polynomial.support_map_subset _ _)]
    · refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; rfl
    · intro k _ hk; rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
  rw [hQ]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hhom : ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) = Int.castRingHom ℝ := by
    ext1; simp
  change ((F.coeff k).map (Int.castRingHom ℝ)).eval (u : ℝ) =
    (Rat.castHom ℝ) (((F.coeff k).map (Int.castRingHom ℚ)).eval (u : ℚ))
  rw [← Polynomial.eval_map_apply, Polynomial.map_map, hhom]
  simp

lemma H3_proof : OMA.R_mo_358187_R1.H3 := by
  intro R hR
  let K := RatFunc ℚ
  let ι : ℚ[X] →+* K := algebraMap ℚ[X] K
  have hι_inj : Function.Injective ι := IsFractionRing.injective ℚ[X] K
  let RK : Polynomial K := R.map ι
  have hRK_ne : RK ≠ 0 := by
    intro h0; exact hR (Polynomial.map_injective ι hι_inj (h0.trans (Polynomial.map_zero _).symm))
  obtain ⟨c, Lfac, hc_ne, hLfac_irr, hRK_eq⟩ := ratfunc_poly_factor_list RK hRK_ne
  obtain ⟨⟨cnum, ⟨cden, hcden⟩⟩, hc_eq⟩ := IsLocalization.surj (nonZeroDivisors ℚ[X]) c
  have hcden_ne : cden ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hcden
  have hcnum_ne : cnum ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc_eq
    have hcden_K : ι cden ≠ 0 := fun h => hcden_ne (hι_inj (h.trans (map_zero ι).symm))
    exact mul_ne_zero hc_ne hcden_K hc_eq
  -- Clear denominators for each irreducible factor Lfac[i]
  have hfac_clear : ∀ i : Fin Lfac.length,
      ∃ (d : ℚ[X]) (m : ℕ) (H : Polynomial ℤ[X]),
        d ≠ 0 ∧ 0 < m ∧
        toRatFuncPoly H = C (ι (C (m : ℚ) * d)) * Lfac[i] := fun i => by
    obtain ⟨d, G, hd_ne, hG⟩ := ratfunc_poly_clear_den Lfac[i]
    obtain ⟨m, H, hm_pos, hH⟩ := bivar_rat_clear_den G
    refine ⟨d, m, H, hd_ne, hm_pos, ?_⟩
    dsimp only [toRatFuncPoly]
    rw [Polynomial.coe_mapRingHom, ← Polynomial.map_map, hH, Polynomial.map_mul, Polynomial.map_C,
      hG, ← mul_assoc, ← Polynomial.C_mul, ← map_mul]
  choose df mf Hf hdf_ne hmf_pos hHf_eq using hfac_clear
  have hHf_irr : ∀ i : Fin Lfac.length, Irreducible (toRatFuncPoly (Hf i)) := fun i => by
    have hgi : Irreducible Lfac[i] := hLfac_irr Lfac[i] (List.getElem_mem _)
    have hfac_ne : C (mf i : ℚ) * df i ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (hmf_pos i).ne')) (hdf_ne i)
    have hunit : IsUnit (C (ι (C (mf i : ℚ) * df i))) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h => hfac_ne (hι_inj (h.trans (map_zero ι).symm)))
    rw [hHf_eq i]
    exact (Associated.irreducible_iff ⟨hunit.unit, by rw [mul_comm]; rfl⟩).mp hgi
  have hHf_deg_eq : ∀ i : Fin Lfac.length, (Hf i).natDegree = (toRatFuncPoly (Hf i)).natDegree := fun i => by
    have h1 : Function.Injective (ι.comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) :=
      hι_inj.comp (Polynomial.map_injective _ Int.cast_injective)
    exact (Polynomial.natDegree_map_eq_of_injective h1 (Hf i)).symm
  have hHf_deg_pos : ∀ i : Fin Lfac.length, 1 ≤ (Hf i).natDegree := fun i => by
    rw [hHf_deg_eq i]
    by_contra h0; push Not at h0
    have hd0 : (toRatFuncPoly (Hf i)).natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hirr := hHf_irr i
    have hc0 : (toRatFuncPoly (Hf i)).coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hC; exact hirr.ne_zero hC
    exact hirr.not_isUnit (hC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  -- Product identity in Polynomial ℚ[X]
  let D_prod : ℚ[X] := cden * ∏ i : Fin Lfac.length, (C (mf i : ℚ) * df i)
  have hprod_id : C D_prod * R =
      C cnum * ∏ i : Fin Lfac.length, (Hf i).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
    apply Polynomial.map_injective ι hι_inj
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    have hLprod : Lfac.prod = ∏ i : Fin Lfac.length, Lfac[i] := by
      rw [← List.prod_ofFn]
      congr 1
      exact List.ofFn_getElem.symm
    have hLHS : C (ι D_prod) * R.map ι =
        C (ι cnum) * ∏ i : Fin Lfac.length, (C (ι (C (mf i : ℚ) * df i)) * Lfac[i]) := by
      change C (ι D_prod) * RK = _
      rw [hRK_eq, hLprod, Finset.prod_mul_distrib]
      dsimp only [D_prod]
      rw [map_mul, Polynomial.C_mul, map_prod]
      have hCprod : C (∏ i : Fin Lfac.length, ι (C (mf i : ℚ) * df i)) =
          ∏ i : Fin Lfac.length, C (ι (C (mf i : ℚ) * df i)) := map_prod Polynomial.C _ _
      rw [hCprod]
      calc C (ι cden) * (∏ i : Fin Lfac.length, C (ι (C (mf i : ℚ) * df i))) *
              (C c * ∏ i : Fin Lfac.length, Lfac[i])
          = (C c * C (ι cden)) *
              ((∏ i : Fin Lfac.length, C (ι (C (mf i : ℚ) * df i))) * ∏ i : Fin Lfac.length, Lfac[i]) := by ring
        _ = C (ι cnum) *
              ((∏ i : Fin Lfac.length, C (ι (C (mf i : ℚ) * df i))) * ∏ i : Fin Lfac.length, Lfac[i]) := by
            rw [← Polynomial.C_mul, hc_eq]
    rw [hLHS]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hHf_eq i]
    dsimp only [toRatFuncPoly]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
  -- Split factors into degree 1 (linear) and degree ≥ 2 (higher)
  let linIdx : Finset (Fin Lfac.length) := Finset.univ.filter (fun i => (Hf i).natDegree = 1)
  let hiIdx : Finset (Fin Lfac.length) := Finset.univ.filter (fun i => 2 ≤ (Hf i).natDegree)
  let eLin : {x // x ∈ linIdx} ≃ Fin linIdx.card := linIdx.equivFin
  let p : Fin linIdx.card → ℚ[X] := fun j => -(((Hf (eLin.symm j).1).coeff 0).map (Int.castRingHom ℚ))
  let q : Fin linIdx.card → ℚ[X] := fun j => ((Hf (eLin.symm j).1).coeff 1).map (Int.castRingHom ℚ)
  have hq_ne : ∀ j : Fin linIdx.card, q j ≠ 0 := fun j => by
    have hdeg1 : (Hf (eLin.symm j).1).natDegree = 1 := (Finset.mem_filter.mp (eLin.symm j).2).2
    have hne0 : Hf (eLin.symm j).1 ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg1; omega
    have hlc_ne : (Hf (eLin.symm j).1).coeff 1 ≠ 0 := by
      rw [← hdeg1]; exact Polynomial.leadingCoeff_ne_zero.mpr hne0
    intro h0
    exact hlc_ne (Polynomial.map_injective _ Int.cast_injective (h0.trans (Polynomial.map_zero _).symm))
  -- For each high-degree factor, build monic transform F_i and count its integer roots
  let M_of : Fin Lfac.length → ℕ := fun i =>
    (Finset.range (monicTransform (Hf i)).natDegree).sup (fun k => ((monicTransform (Hf i)).coeff k).natDegree)
  let L : ℕ := 1 + ∑ i ∈ hiIdx, (monicTransform (Hf i)).natDegree * (M_of i + 1)
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hhi_bound : ∀ i : Fin Lfac.length,
      ∃ T : ℕ, i ∈ hiIdx → ∀ X : ℕ, T ≤ X →
        ((Finset.Ico X (X + L)).filter (fun u : ℕ =>
          ∃ w : ℤ, evalR (monicTransform (Hf i)) (u : ℝ) (w : ℝ) = 0)).card ≤
          (monicTransform (Hf i)).natDegree * (M_of i + 1) := fun i => by
    by_cases hi : i ∈ hiIdx
    · have hdeg2 : 2 ≤ (Hf i).natDegree := (Finset.mem_filter.mp hi).2
      have hmon_deg := monicTransform_monic (by omega : 1 ≤ (Hf i).natDegree)
      have hirrF := monicTransform_irreducible hdeg2 (hHf_irr i)
      obtain ⟨T, hT⟩ := monic_irred_few_int_roots hmon_deg.1 (by omega) hirrF L hL_pos
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose T_hi hT_hi using hhi_bound
  obtain ⟨N_cnum, hN_cnum⟩ := rat_poly_nat_eventually_ne_zero cnum hcnum_ne
  have hq_nat : ∀ j : Fin linIdx.card, ∃ N : ℕ, ∀ u : ℕ, N ≤ u → (q j).eval (u : ℚ) ≠ 0 :=
    fun j => rat_poly_nat_eventually_ne_zero (q j) (hq_ne j)
  choose N_q hN_q using hq_nat
  let T_all : ℕ := max (max N_cnum (Finset.univ.sup N_q)) (hiIdx.sup T_hi)
  refine ⟨linIdx.card, p, q, hq_ne, ?_⟩
  rw [Filter.Frequently, Filter.eventually_cofinite]
  -- Prove the set of good t : ℚ is infinite by showing ∀ N : ℕ, ∃ u ≥ N, good (u : ℚ)
  have hgood_inf : ∀ N : ℕ, ∃ u : ℕ, N ≤ u ∧
      ∀ y : ℚ, (R.map (Polynomial.evalRingHom (u : ℚ))).eval y = 0 →
        ∃ j : Fin linIdx.card, y = (p j).eval (u : ℚ) / (q j).eval (u : ℚ) := by
    intro N
    let X : ℕ := max N T_all
    let bad : Finset ℕ := hiIdx.biUnion (fun i =>
      (Finset.Ico X (X + L)).filter (fun u : ℕ =>
        ∃ w : ℤ, evalR (monicTransform (Hf i)) (u : ℝ) (w : ℝ) = 0))
    have hbad_lt : bad.card < (Finset.Ico X (X + L)).card := by
      have hcard_Ico : (Finset.Ico X (X + L)).card = L := by simp
      rw [hcard_Ico]
      calc bad.card
          ≤ ∑ i ∈ hiIdx, ((Finset.Ico X (X + L)).filter (fun u : ℕ =>
              ∃ w : ℤ, evalR (monicTransform (Hf i)) (u : ℝ) (w : ℝ) = 0)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i ∈ hiIdx, (monicTransform (Hf i)).natDegree * (M_of i + 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact hT_hi i hi X (le_trans (le_trans (Finset.le_sup hi) (le_max_right _ _)) (le_max_right N T_all))
        _ < L := by dsimp only [L]; omega
    have hdiff_ne : ((Finset.Ico X (X + L)) \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.Ico X (X + L) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨u, hu_mem⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hu_mem
    have hu_ge_X : X ≤ u := (Finset.mem_Ico.mp hu_mem.1).1
    have hu_ge_N : N ≤ u := le_trans (le_max_left N T_all) hu_ge_X
    have hu_ge_Tall : T_all ≤ u := le_trans (le_max_right N T_all) hu_ge_X
    refine ⟨u, hu_ge_N, fun y hy => ?_⟩
    -- Evaluate product identity at (u, y)
    have hprod_eval := congrArg (fun P => (P.map (Polynomial.evalRingHom (u : ℚ))).eval y) hprod_id
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, hy, mul_zero,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod] at hprod_eval
    have hcnum_u : cnum.eval (u : ℚ) ≠ 0 :=
      hN_cnum u (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_ge_Tall)
    have hprod_zero : ∏ i : Fin Lfac.length,
        (((Hf i).map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map (Polynomial.evalRingHom (u : ℚ))).eval y = 0 :=
      (mul_eq_zero.mp hprod_eval.symm).resolve_left hcnum_u
    obtain ⟨i, _, hi_root⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
    let ev_u : ℤ[X] →+* ℚ := (Polynomial.evalRingHom (u : ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have hi_root' : ((Hf i).map ev_u).eval y = 0 := by
      simpa [ev_u, Polynomial.map_map] using hi_root
    by_cases hdeg1 : (Hf i).natDegree = 1
    · have hi_lin : i ∈ linIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdeg1⟩
      let j : Fin linIdx.card := eLin ⟨i, hi_lin⟩
      have hj_eq : (eLin.symm j).1 = i := by simp [j]
      refine ⟨j, ?_⟩
      have hev_lin : ((Hf i).map ev_u).eval y = ev_u ((Hf i).coeff 0) + ev_u ((Hf i).coeff 1) * y := by
        rw [Polynomial.eval_eq_sum_range' (n := 2)]
        · simp [Finset.sum_range_succ, Polynomial.coeff_map]
        · have hle : ((Hf i).map ev_u).natDegree ≤ (Hf i).natDegree := Polynomial.natDegree_map_le
          omega
      rw [hev_lin] at hi_root'
      have hpj : (p j).eval (u : ℚ) = -ev_u ((Hf i).coeff 0) := by
        dsimp only [p]; rw [hj_eq, Polynomial.eval_neg]; rfl
      have hqj : (q j).eval (u : ℚ) = ev_u ((Hf i).coeff 1) := by
        dsimp only [q]; rw [hj_eq]; rfl
      have hqj_ne : (q j).eval (u : ℚ) ≠ 0 :=
        hN_q j u (le_trans (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _))
          (le_trans (le_max_left _ _) hu_ge_Tall))
      rw [hpj, hqj]
      rw [hqj] at hqj_ne
      field_simp
      linarith
    · -- Degree ≥ 2: impossible because u ∉ bad!
      exfalso
      have hdeg2 : 2 ≤ (Hf i).natDegree := by have := hHf_deg_pos i; omega
      have hi_hi : i ∈ hiIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdeg2⟩
      let a : ℚ := ((Hf i).leadingCoeff.map (Int.castRingHom ℚ)).eval (u : ℚ)
      have hscale := monicTransform_eval_scale (by omega : 1 ≤ (Hf i).natDegree) (u : ℚ) y
      dsimp only at hscale
      rw [hi_root', mul_zero] at hscale
      -- Show (monicTransform (Hf i)).map ev_u = ((monicTransform (Hf i)).map (evalRingHom (u : ℤ))).map (Int.castRingHom ℚ)
      let Fint : ℤ[X] := (monicTransform (Hf i)).map (Polynomial.evalRingHom (u : ℤ))
      have hFint_mon : Fint.Monic := (monicTransform_monic (by omega)).1.map _
      have hFint_map : Fint.map (Int.castRingHom ℚ) = (monicTransform (Hf i)).map ev_u := by
        dsimp only [Fint, ev_u]
        rw [Polynomial.map_map]
        congr 1
        apply Polynomial.ringHom_ext <;> simp
      rw [← hFint_map] at hscale
      obtain ⟨w, hw⟩ := rat_root_of_monic_int hFint_mon hscale
      have hw_rootR : evalR (monicTransform (Hf i)) (u : ℝ) (w : ℝ) = 0 := by
        rw [evalR_of_rat_int, hw, ← hFint_map, hscale, Rat.cast_zero]
      exact hu_mem.2 (Finset.mem_biUnion.mpr ⟨i, hi_hi, Finset.mem_filter.mpr ⟨hu_mem.1, ⟨w, hw_rootR⟩⟩⟩)
  -- Convert hgood_inf to ¬ Finite
  intro hfin
  have hfin' : {t : ℚ | ∀ y : ℚ, (R.map (Polynomial.evalRingHom t)).eval y = 0 →
      ∃ j : Fin linIdx.card, y = (p j).eval t / (q j).eval t}.Finite := by
    simpa only [not_not] using hfin
  let Sfin : Finset ℚ := hfin'.toFinset
  let N : ℕ := Sfin.sup (fun t => Nat.ceil t) + 1
  obtain ⟨u, hu_ge, hu_good⟩ := hgood_inf N
  have hu_mem : (u : ℚ) ∈ Sfin := hfin'.mem_toFinset.mpr hu_good
  have hle : Nat.ceil (u : ℚ) ≤ Sfin.sup (fun t => Nat.ceil t) := Finset.le_sup hu_mem
  have hceil : Nat.ceil (u : ℚ) = u := Nat.ceil_natCast u
  omega

end OMA.P_mo_358187_R1_H3

theorem OMA.solution : OMA.R_mo_358187_R1.H3 := OMA.P_mo_358187_R1_H3.H3_proof

