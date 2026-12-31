import FormalConjectures.Paper.CasasAlvero

/- Based on #137588 by @prestoncoleman96, #25838 by @rodolfoquint and
#1128 by @nitdaman. The valuation and normalization follow #407284
and @Vigants (#193612). One descending induction skips the middle degree. -/
open Polynomial CasasAlvero

theorem OMA.solution : type_of% @CasasAlvero.casas_alvero.double_prime_power := by
  classical
  intro K _ _ P hP p k hp hd hP'
  let L := AlgebraicClosure K
  let PL := P.map (algebraMap K L)
  have hPLm : PL.Monic := hP.map _
  have hPLd : PL.natDegree = 2 * p ^ k := by rw [natDegree_map, hd]
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hpos : 0 < P.natDegree := by rw [hd]; positivity
  have hexL : ∃ α : L, PL = (X - C α) ^ PL.natDegree := by
    by_contra hnot
    have hca : HasCasasAlveroPropᵣ PL := hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hP')
    have hsp : PL.Splits := IsAlgClosed.splits PL
    have hcard : PL.roots.card = PL.natDegree := hsp.natDegree_eq_card_roots.symm
    have hprod : PL = (PL.roots.map fun r => X - C r).prod := by
      simpa [Multiset.map_id'] using hsp.eq_prod_roots_of_monic hPLm
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (s := PL.roots) fun h0 => by rw [h0, Multiset.card_zero] at hcard; omega
    have hdiff : ∃ b ∈ PL.roots, b ≠ a := by
      by_contra hall; push Not at hall
      refine hnot ⟨a, ?_⟩
      have hrep : PL.roots = Multiset.replicate PL.natDegree a := by rw [← hcard]; exact Multiset.eq_replicate_card.mpr hall
      conv_lhs => rw [hprod, hrep, Multiset.map_replicate, Multiset.prod_replicate]
    obtain ⟨b1, hb1, hb1ne⟩ := hdiff
    obtain ⟨V, -, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (.span {(p : (⊥ : Subring L))}) fun h => by
      obtain ⟨⟨_, m, rfl⟩, h⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp h)
      have := Int.eq_one_or_neg_one_of_mul_eq_one (Int.cast_injective (α := L) (a₁ := p * m) (a₂ := 1) (by rw [Int.cast_mul, Int.cast_natCast, Int.cast_one]; exact congrArg Subtype.val h))
      have := hp.two_le; omega
    have hp0 : (p : IsLocalRing.ResidueField V) = 0 := by
      rw [← map_natCast (IsLocalRing.residue V)]; exact (IsLocalRing.residue_eq_zero_iff _).mpr (V.coe_mem_nonunits_iff.mp (hV ⟨p, Ideal.subset_span rfl, rfl⟩))
    have : CharP (IsLocalRing.ResidueField V) p := ringChar.of_eq <|
      (hp.eq_one_or_self_of_dvd _ (ringChar.dvd hp0)).resolve_left CharP.ringChar_ne_one
    obtain ⟨b, hb, hmax⟩ := PL.roots.toFinset.exists_max_image (fun r => V.valuation (r - a))
      ⟨a, Multiset.mem_toFinset.mpr ha⟩
    simp only [Multiset.mem_toFinset] at hb hmax
    let c := b - a
    have factor (r) (hr : r ∈ PL.roots) := (V.valuation_le_iff _ _).mp (hmax r hr)
    have hc0 : c ≠ 0 := by
      intro h
      obtain ⟨u, hu⟩ := factor b1 hb1
      rw [show b - a = 0 from h, mul_zero] at hu
      exact hb1ne (sub_eq_zero.mp hu.symm)
    have hrmV (r : L) (hr : r ∈ PL.roots) : (r - a) / c ∈ V := by
      obtain ⟨u, hu⟩ := factor r hr
      rw [← hu, mul_div_cancel_right₀ _ hc0]
      exact u.2
    let root (r : L) (hr : r ∈ PL.roots) : V := ⟨(r - a) / c, hrmV r hr⟩
    let rV := PL.roots.attach.map fun r => root r.1 r.2
    let QV : V[X] := (rV.map fun x => X - C x).prod
    have hQVm : QV.Monic := monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x
    have hQVd : QV.natDegree = PL.natDegree := by
      rw [natDegree_multiset_prod_X_sub_C_eq_card]; simp [rV, hcard]
    have hQVr (r) (hr : r ∈ PL.roots) : QV.IsRoot (root r hr) := by
      apply isRoot_of_mem_roots
      rw [roots_multiset_prod_X_sub_C]
      exact Multiset.mem_map.mpr ⟨⟨r, hr⟩, Multiset.mem_attach _ _, rfl⟩
    have hQLeq : C (c ^ PL.natDegree) * QV.map V.subtype = PL.comp (C c * X + C a) := by
      have hmap : QV.map V.subtype = (PL.roots.map fun r => X - C ((r - a) / c)).prod := by
        simp only [QV, rV, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
          Polynomial.map_sub, map_X, map_C]
        congr 1; exact Multiset.attach_map_val' _ fun r => X - C ((r - a) / c)
      rw [hmap]; conv_rhs => rw [hprod]
      rw [multiset_prod_comp]
      have ht (r : L) : (X - C r).comp (C c * X + C a) = C c * (X - C ((r - a) / c)) := by
        simp only [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, mul_div_cancel₀ _ hc0, map_sub]; ring
      simp only [Multiset.map_map, Function.comp_def, ht]
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← C_pow, hcard]
    let π := IsLocalRing.residue V
    let kF := IsLocalRing.ResidueField V
    let Q : kF[X] := QV.map π
    have hQm : Q.Monic := hQVm.map π
    have hQd : Q.natDegree = 2 * p ^ k := by rw [hQVm.natDegree_map π, hQVd, hPLd]
    have hQ0 : Q.IsRoot 0 := by
      rw [← map_zero π, ← show root a ha = 0 by ext; simp [root]]
      exact (hQVr a ha).map
    have hQ1 : Q.IsRoot 1 := by
      rw [← map_one π, ← show root b hb = 1 by ext; exact div_self hc0]
      exact (hQVr b hb).map
    have hQca : HasCasasAlveroPropᵣ Q := fun i hi => by
      rw [hQVm.natDegree_map π, hQVd] at hi
      obtain ⟨r, hrP, hrd⟩ := hca i hi
      have hrr : r ∈ PL.roots := (mem_roots (hP.map _).ne_zero).mpr hrP
      let x := root r hrr
      have hdm : (hasseDeriv i (QV.map V.subtype)).eval (x : L) = 0 := by
        have h1 := congrArg (fun g => (hasseDeriv i g).eval (x : L)) hQLeq
        have hlin : (C c * X + C a).comp (X + C (x : L)) = (X + C r).comp (C c * X) := by
          simp [add_comp, mul_comp, C_comp, X_comp, mul_add, add_assoc, x, root,
            ← map_mul, mul_div_cancel₀ _ hc0]
        rw [← smul_eq_C_mul (c ^ PL.natDegree), map_smul, eval_smul, smul_eq_mul,
          ← taylor_coeff _ (PL.comp _) i, taylor_apply, comp_assoc, hlin, ← comp_assoc,
          ← taylor_apply r PL, Polynomial.comp_C_mul_X_coeff, taylor_coeff,
          IsRoot.def.mp hrd, zero_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hc0)
      have hxi : (QV.hasseDeriv i).IsRoot x := by
        rw [IsRoot.def]; apply V.subtype_injective; rw [map_zero, ← eval_map_apply, ← hasseDeriv_map]; exact hdm
      exact ⟨π x, (hQVr r hrr).map, by rw [hasseDeriv_map]; exact hxi.map⟩
    have hch (j : ℕ) : (((2 * p ^ k).choose j : ℕ) : kF) =
        (if j = 2 * p ^ k then 1 else 0) + (if j = p ^ k then (2 : kF) else 0) + (if j = 0 then 1 else 0) := by
      have : Fact p.Prime := ⟨hp⟩
      have hpoly : (X + 1 : kF[X]) ^ (2 * p ^ k) = X ^ (2 * p ^ k) + C (2 : kF) * X ^ (p ^ k) + 1 := by
        rw [mul_comm 2 (p ^ k), pow_mul, add_pow_char_pow, one_pow, show C (2 : kF) = (2 : kF[X]) from map_ofNat C 2, pow_mul]; ring
      rw [← coeff_X_add_one_pow, hpoly]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_one]
      split_ifs <;> ring
    have hch0 (j : ℕ) (h1 : 1 ≤ j) (h2 : j < 2 * p ^ k) (h3 : j ≠ p ^ k) : (((2 * p ^ k).choose j : ℕ) : kF) = 0 := by
      rw [hch]; simp [show j ≠ 2 * p ^ k by omega, h3, show j ≠ 0 by omega]
    have vanish (d j : ℕ) (he : d = 2 * p ^ k - j) (hj : 1 ≤ j)
        (hl : j < 2 * p ^ k) (hne : j ≠ p ^ k) : Q.coeff j = 0 := by
      induction d using Nat.strong_induction_on generalizing j with
      | _ d ih =>
        have hh : Q.hasseDeriv j = C (Q.coeff j) := by
          ext m
          rw [hasseDeriv_coeff, coeff_C]
          by_cases hm : m = 0
          · subst hm; simp
          rw [if_neg hm]
          by_cases hmid : m + j = p ^ k
          · rw [hmid, (CharP.cast_eq_zero_iff kF p _).mpr (hp.dvd_choose_pow (by omega) hne), zero_mul]
          rcases lt_trichotomy (m + j) (2 * p ^ k) with hlt | heq | hgt
          · rw [ih (2 * p ^ k - (m + j)) (by omega) (m + j) rfl (by omega) hlt hmid, mul_zero]
          · rw [heq, hch0 j hj hl hne, zero_mul]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m + j), mul_zero]
        obtain ⟨α, _, hα⟩ := hQca j (Finset.mem_range.mpr (by omega))
        simpa [IsRoot.def, hh] using hα
    have hQf : Q = X ^ (2 * p ^ k) + C (Q.coeff (p ^ k)) * X ^ (p ^ k) := by
      ext j; simp only [coeff_add, coeff_X_pow, coeff_C_mul]
      by_cases h2 : j = 2 * p ^ k
      · subst h2; rw [if_pos rfl, if_neg (by omega), mul_zero, add_zero, ← hQd, coeff_natDegree, hQm.leadingCoeff]
      · by_cases h1p : j = p ^ k
        · subst h1p; simp [h2]
        · simp only [if_neg h2, if_neg h1p, mul_zero, add_zero]
          by_cases hj0 : j = 0
          · subst hj0; rw [coeff_zero_eq_eval_zero]; exact hQ0
          · by_cases hl : j < 2 * p ^ k
            · exact vanish _ j rfl (by omega) hl h1p
            · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hcp : Q.coeff (p ^ k) = -1 := eq_neg_of_add_eq_zero_right <| by
      have := hQ1; rw [IsRoot.def, hQf] at this; simpa using this
    have hQe : Q = X ^ (2 * p ^ k) - X ^ (p ^ k) := by rw [hQf, hcp, map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg]
    have hmid : Q.hasseDeriv (p ^ k) = C (2 : kF) * X ^ (p ^ k) - 1 := by
      rw [hQe, map_sub, ← monomial_one_right_eq_X_pow, ← monomial_one_right_eq_X_pow,
        hasseDeriv_monomial, hasseDeriv_monomial, hch, if_neg (by omega), if_pos rfl,
        if_neg (by omega), show 2 * p ^ k - p ^ k = p ^ k by omega]
      simp [← C_mul_X_pow_eq_monomial]
    obtain ⟨α, hαQ, hαD⟩ := hQca (p ^ k) (Finset.mem_range.mpr (by omega))
    rw [IsRoot.def, hQe] at hαQ; rw [IsRoot.def, hmid] at hαD
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one] at hαQ hαD
    rw [show α ^ (2 * p ^ k) = (α ^ (p ^ k)) ^ 2 by rw [mul_comm, pow_mul]] at hαQ
    apply one_ne_zero (α := kF)
    linear_combination (2 * α ^ (p ^ k) - 1) * hαD - 4 * hαQ
  obtain ⟨α, eq⟩ := hexL
  dsimp only [PL] at eq
  let α' : K := - P.nextCoeff / P.natDegree
  have hα' : algebraMap K L α' = α := by
    simp_rw [α', div_eq_inv_mul, map_mul, map_neg, ← nextCoeff_map (algebraMap K L).injective,
      congr_arg nextCoeff eq, (monic_X_sub_C α).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul,
      mul_neg _ α, neg_neg, ← mul_assoc, natDegree_map, map_inv₀, map_natCast]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]
  exact ⟨α', map_injective _ (algebraMap K L).injective (by simpa [hα'] using eq)⟩
