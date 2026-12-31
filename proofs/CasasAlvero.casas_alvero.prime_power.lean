import FormalConjectures.Paper.CasasAlvero

/- Casas-Alvero for prime power degree p^n. Builds on #193612 by @Vigants and #1106 by @nitdaman.
pass to the algebraic closure, assume two distinct roots, pick a valuation subring V with p in its
maximal ideal, rescale the roots by the root difference of largest valuation, reduce modulo the
maximal ideal of V, show all middle coefficients vanish by strong induction using divisibility
of binomials by p (Hasse derivatives and the Taylor shift as in the incumbent), contradicting the
roots 0 and 1; then descend the root via nextCoeff, as in the incumbent.
Maximize directly on the roots. The same divisibility argument excludes a zero
maximum difference and puts every normalized root in the valuation ring. -/

open Polynomial CasasAlvero

theorem OMA.solution : type_of% @CasasAlvero.casas_alvero.prime_power := by
  classical
  intro K _ _ P hP p n hp hd hP'
  let L := AlgebraicClosure K
  let PL := P.map (algebraMap K L)
  have hPLca : HasCasasAlveroPropᵣ PL := hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hP')
  have hexL : ∃ α : L, PL = (X - C α) ^ PL.natDegree := by
    by_contra hnot
    have hsp : PL.Splits := IsAlgClosed.splits PL
    have hcard : PL.roots.card = PL.natDegree := hsp.natDegree_eq_card_roots.symm
    have hprod : PL = (PL.roots.map fun r => X - C r).prod := by
      simpa [Multiset.map_id'] using hsp.eq_prod_roots_of_monic (hP.map _)
    obtain ⟨a, har⟩ := Multiset.exists_mem_of_ne_zero (s := PL.roots) fun h0 => by
      rw [h0, Multiset.card_zero, natDegree_map, hd] at hcard; exact pow_ne_zero n hp.ne_zero hcard.symm
    obtain ⟨b₁, hb₁r, hb₁ne⟩ : ∃ b ∈ PL.roots, b ≠ a := by
      by_contra! hall; refine hnot ⟨a, ?_⟩
      have hrep : PL.roots = Multiset.replicate PL.natDegree a := hcard ▸ Multiset.eq_replicate_card.mpr hall
      conv_lhs => rw [hprod, hrep, Multiset.map_replicate, Multiset.prod_replicate]
    obtain ⟨V, -, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (.span {(p : (⊥ : Subring L))}) fun h => by
      obtain ⟨⟨_, m, rfl⟩, h⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp h)
      have := Int.eq_one_or_neg_one_of_mul_eq_one (Int.cast_injective (α := L) (a₁ := p * m) (a₂ := 1) (by rw [Int.cast_mul, Int.cast_natCast, Int.cast_one]; exact congrArg Subtype.val h))
      have := hp.two_le; omega
    have hp0 : (p : IsLocalRing.ResidueField V) = 0 := by
      rw [← map_natCast (IsLocalRing.residue V)]; exact (IsLocalRing.residue_eq_zero_iff _).mpr (V.coe_mem_nonunits_iff.mp (hV ⟨p, Ideal.subset_span rfl, rfl⟩))
    obtain ⟨b, hb, hmax⟩ := PL.roots.toFinset.exists_max_image (fun r => V.valuation (r - a))
      ⟨a, Multiset.mem_toFinset.mpr har⟩
    simp only [Multiset.mem_toFinset] at hb hmax
    let c := b - a
    have factor (r) (hr : r ∈ PL.roots) := (V.valuation_le_iff _ _).mp (hmax r hr)
    have hc0 : c ≠ 0 := by
      intro h
      obtain ⟨u, hu⟩ := factor b₁ hb₁r
      rw [show b - a = 0 from h, mul_zero] at hu
      exact hb₁ne (sub_eq_zero.mp hu.symm)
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
    let Q := QV.map π
    have hQd : Q.natDegree = p ^ n := by rw [hQVm.natDegree_map π, hQVd, natDegree_map, hd]
    have hQ0 : Q.IsRoot 0 := by
      rw [← map_zero π, ← show root a har = 0 by ext; simp [root]]
      exact (hQVr a har).map
    have hQ1 : Q.IsRoot 1 := by
      rw [← map_one π, ← show root b hb = 1 by ext; exact div_self hc0]
      exact (hQVr b hb).map
    have hQca : HasCasasAlveroPropᵣ Q := fun i hi => by
      rw [hQVm.natDegree_map π, hQVd] at hi
      obtain ⟨r, hrP, hrd⟩ := hPLca i hi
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
    have hcz : ∀ d j, d = p ^ n - j → 1 ≤ j → j < p ^ n → Q.coeff j = 0 := fun d => by
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro j hdj hj1 hjlt
        have hh : Q.hasseDeriv j = C (Q.coeff j) := by
          ext m; rw [hasseDeriv_coeff, coeff_C]
          by_cases hm : m = 0; · subst hm; simp
          rw [if_neg hm]
          rcases lt_trichotomy (m + j) (p ^ n) with hlt | heq | hgt
          · rw [ih (p ^ n - (m + j)) (by omega) (m + j) rfl (by omega) hlt, mul_zero]
          · obtain ⟨k, hk⟩ := hp.dvd_choose_pow (by omega : j ≠ 0) (by omega : j ≠ p ^ n); rw [heq, hk, Nat.cast_mul, hp0, zero_mul, zero_mul]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m + j), mul_zero]
        obtain ⟨α, _, hα⟩ := hQca j (Finset.mem_range.mpr (by omega))
        simpa [IsRoot.def, hh] using hα
    have hQeq : Q = X ^ (p ^ n) := by
      ext j; rw [coeff_X_pow]; split_ifs with h
      · subst h; rw [← hQd, coeff_natDegree, (hQVm.map π).leadingCoeff]
      · by_cases hj0 : j = 0; · subst hj0; rwa [coeff_zero_eq_eval_zero]
        by_cases hjlt : j < p ^ n; · exact hcz (p ^ n - j) j rfl (by omega) hjlt
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [IsRoot.def, hQeq] at hQ1
  obtain ⟨α, eq⟩ := hexL
  have eq' : P.map (algebraMap K L) = (X - C α) ^ P.natDegree := by simpa [PL, natDegree_map] using eq
  let α' : K := -P.nextCoeff / P.natDegree
  have hα' : algebraMap K L α' = α := by
    simp_rw [α', div_eq_inv_mul, map_mul, map_neg, ← nextCoeff_map (algebraMap K L).injective,
      congr_arg nextCoeff eq', (monic_X_sub_C α).nextCoeff_pow,
      nextCoeff_X_sub_C, nsmul_eq_mul, mul_neg _ α, neg_neg, ← mul_assoc, map_inv₀, map_natCast]
    rw [inv_mul_cancel₀ (by simp [hd, hp.ne_zero]), one_mul]
  refine ⟨α', map_injective _ (algebraMap K L).injective (by simpa [hα'] using eq')⟩
