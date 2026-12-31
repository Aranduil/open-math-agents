import OMAStatements.S_mo_396048_c2

open Polynomial IntermediateField

private lemma cid {R : Type*} [CommRing R] (p q : R[X]) :
    (p ^ 2 - X * q ^ 2).comp (X ^ 2) =
      (p.comp (X ^ 2) + X * q.comp (X ^ 2)) * (p.comp (X ^ 2) + X * q.comp (X ^ 2)).comp (-X) := by
  have e : ∀ r : R[X], (r.comp (X ^ 2)).comp (-X) = r.comp (X ^ 2) := fun r => by
    rw [comp_assoc]; congr 1; simp
  simp only [sub_comp, mul_comp, pow_comp, X_comp, add_comp, e]; ring

private lemma lneg {R : Type*} [CommRing R] [IsDomain R] (h : R[X]) :
    (h * h.comp (-X)).natDegree = 2 * h.natDegree ∧
    (h * h.comp (-X)).leadingCoeff = (-1) ^ h.natDegree * h.leadingCoeff ^ 2 := by
  have h1 : (h.comp (-X)).natDegree = h.natDegree := by rw [natDegree_comp]; simp
  have h2 : (h.comp (-X)).leadingCoeff = h.leadingCoeff * (-1) ^ h.natDegree := by
    rw [leadingCoeff_comp (by simp)]; simp
  refine ⟨?_, by rw [leadingCoeff_mul, h2]; ring⟩
  by_cases h0 : h = 0
  · simp [h0]
  · rw [natDegree_mul h0 fun hc => h0 <| leadingCoeff_eq_zero.1 <| by simpa [h2] using leadingCoeff_eq_zero.2 hc, h1]; ring

private lemma spl (h : ℤ[X]) : ∃ p q : ℤ[X], 2 * p.natDegree ≤ h.natDegree ∧
    (q ≠ 0 → 2 * q.natDegree + 1 ≤ h.natDegree) ∧ h = p.comp (X ^ 2) + X * q.comp (X ^ 2) := by
  refine ⟨contract 2 h, contract 2 h.divX, ?_, ?_, ?_⟩
  · have : (contract 2 h).natDegree ≤ h.natDegree / 2 := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
      rw [coeff_contract two_ne_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)
    omega
  · intro hq; by_contra hc; apply hq
    exact leadingCoeff_eq_zero.1 <| by rw [leadingCoeff, coeff_contract two_ne_zero, coeff_divX]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow]; ext (_ | n)
    · simp [coeff_expand, coeff_contract]
    · rw [coeff_add, coeff_X_mul, coeff_expand two_pos, coeff_expand two_pos]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [if_neg (by omega), if_pos (by omega), coeff_contract two_ne_zero, coeff_divX]; simp [mul_comm]
      · rw [if_pos (by omega), if_neg (by omega), coeff_contract two_ne_zero, Nat.div_mul_cancel (by omega)]; simp

theorem OMA.solution : type_of% @OMA.S_mo_396048_c2.main := by
  intro f hf hi
  have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero fun h0 =>
    hi.not_isUnit (hf.natDegree_eq_zero.1 h0 ▸ isUnit_one)
  tfae_have 1 → 5 := by
    intro hr α ha
    set g := f.map (Int.castRingHom ℚ) with hg
    have gm : g.Monic := hf.map _
    have gi : Irreducible g := (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hi
    have hga : aeval α g = 0 := by
      rw [hg, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]; exact ha
    by_contra hno; apply hr
    rw [Polynomial.map_comp, Polynomial.map_pow, map_X, ← hg]
    refine irreducible_comp gm (monic_X_pow 2) gi fun E _ _ x hx => ?_
    rw [Polynomial.map_pow, map_X]
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => hno ?_
    have hxi : IsIntegral ℚ x := by_contra fun hn => gm.ne_zero (minpoly.eq_zero hn ▸ hx).symm
    have hbm : (b : E) ∈ (ℚ⟮x⟯).toSubalgebra := b.2
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hxi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hbm
    obtain ⟨r, hr⟩ := hbm
    have hr' : aeval x r = (b : E) := hr
    have hb' : (b : E) ^ 2 = x := by simpa using congrArg (algebraMap ℚ⟮x⟯ E) hb
    obtain ⟨s, hs⟩ : g ∣ r ^ 2 - X := hx ▸ minpoly.dvd _ _ (by simp [hr', hb'])
    refine ⟨aeval α r, algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ α), ?_⟩
    have := congrArg (aeval α) hs
    simp only [map_mul, hga, zero_mul, map_sub, map_pow, aeval_X] at this
    exact sub_eq_zero.1 this
  tfae_have 5 → 6 := by
    intro h
    obtain ⟨α, ha⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ
      (RingHom.injective_int (algebraMap ℤ ℂ)) f (natDegree_pos_iff_degree_pos.1 hpos).ne'
    exact ⟨α, ha, h α ha⟩
  tfae_have 6 → 2 := by
    rintro ⟨α, ha, β, hb, hab⟩
    have hαi : IsIntegral ℤ α := ⟨f, hf, by simpa [aeval_def] using ha⟩
    have hβi : IsIntegral ℤ β := .of_pow two_pos (hab.symm ▸ hαi)
    have hfm : f = minpoly ℤ α := by
      obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hαi ha
      rcases hi.isUnit_or_isUnit hc with h | h
      · exact absurd h (minpoly.not_isUnit ℤ α)
      · exact eq_of_monic_of_associated hf (minpoly.monic hαi) (hc ▸ associated_mul_unit_left _ _ h)
    have hfield : ℚ⟮β⟯ = ℚ⟮α⟯ := le_antisymm (adjoin_simple_le_iff.2 hb)
      (adjoin_simple_le_iff.2 (hab ▸ pow_mem (mem_adjoin_simple_self ℚ β) 2))
    have deg : (minpoly ℤ β).natDegree = f.natDegree := by
      have e1 := adjoin.finrank (K := ℚ) (x := β) hβi.tower_top
      have e2 := adjoin.finrank (K := ℚ) (x := α) hαi.tower_top
      rw [hfield, e2, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hαi,
        minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβi,
        (minpoly.monic hαi).natDegree_map, (minpoly.monic hβi).natDegree_map] at e1
      exact hfm ▸ e1.symm
    set h := minpoly ℤ β with hh
    have hm : h.Monic := minpoly.monic hβi
    refine ⟨h, hm, ?_⟩
    obtain ⟨p, q, -, -, hpq⟩ := spl h
    have key := cid p q; rw [← hpq] at key
    set F := p ^ 2 - X * q ^ 2
    have hF : aeval α F = 0 := by
      have : aeval β (F.comp (X ^ 2)) = 0 := by rw [key, map_mul, hh, minpoly.aeval, zero_mul]
      rwa [aeval_comp, map_pow, aeval_X, hab] at this
    obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hαi hF; rw [← hfm] at hc
    obtain ⟨l1, l2⟩ := lneg h; rw [← key] at l1 l2
    have hF0 : F ≠ 0 := fun h0 => by
      rw [h0, hm.leadingCoeff] at l2; simp at l2; exact pow_ne_zero _ (by norm_num) l2.symm
    have hc0 : c ≠ 0 := fun h0 => hF0 (by simpa [h0] using hc)
    have dF : F.natDegree = f.natDegree := by rw [natDegree_comp, natDegree_X_pow, deg] at l1; omega
    obtain ⟨z, rfl⟩ := natDegree_eq_zero.1 (show c.natDegree = 0 by
      have := congrArg natDegree hc; rw [natDegree_mul hf.ne_zero hc0, dF] at this; omega)
    have hz : z = (-1) ^ f.natDegree := by
      rw [leadingCoeff_comp (by simp), hc, leadingCoeff_mul, hf.leadingCoeff, hm.leadingCoeff,
        deg, leadingCoeff_C] at l2; simpa using l2
    have hs : ((-1 : ℤ[X]) ^ f.natDegree) * C z = 1 := by
      rw [hz, map_pow, map_neg, map_one, ← mul_pow]; simp
    rw [← key, hc, mul_comp, C_comp, mul_left_comm, hs, mul_one]
  tfae_have 2 → 3 := by
    rintro ⟨h, -, he⟩
    obtain ⟨p, q, h1, h2, hpq⟩ := spl h
    have key := cid p q; rw [← hpq] at key
    have hd : h.natDegree = f.natDegree := by
      have h3 := congrArg natDegree (show f.comp (X ^ 2) = C ((-1) ^ f.natDegree) * (h * h.comp (-X)) by rw [he]; simp)
      rw [natDegree_C_mul (by simp), (lneg h).1, natDegree_comp, natDegree_X_pow] at h3; omega
    refine ⟨p, q, hd ▸ h1, hd ▸ h2, expand_injective two_pos ?_⟩
    rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, he, mul_comp, key]; simp
  tfae_have 3 → 4 := by
    rintro ⟨p, q, -, -, h⟩
    exact ⟨p.map _, q.map _, by simpa using congrArg (Polynomial.map (Int.castRingHom ℚ)) h⟩
  tfae_have 4 → 1 := by
    rintro ⟨p, q, h⟩ hirr
    set u := p.comp (X ^ 2) + X * q.comp (X ^ 2)
    have e : (f.comp (X ^ 2)).map (Int.castRingHom ℚ) = ((-1) ^ f.natDegree * u) * u.comp (-X) := by
      rw [Polynomial.map_comp, Polynomial.map_pow, map_X, h, mul_comp, cid p q]
      simp only [pow_comp, neg_comp, one_comp, mul_assoc]; rfl
    have h2 := congrArg natDegree (show (f.comp (X ^ 2)).map (Int.castRingHom ℚ) =
      C ((-1) ^ f.natDegree) * (u * u.comp (-X)) by rw [e]; simp [mul_assoc])
    rw [natDegree_C_mul (by simp), natDegree_map_eq_of_injective (RingHom.injective_int _),
      natDegree_comp, natDegree_X_pow, (lneg u).1] at h2
    rcases hirr.isUnit_or_isUnit e with h1 | h1
    · have := natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_right h1); omega
    · have := natDegree_eq_zero_of_isUnit h1; rw [natDegree_comp] at this; simp at this; omega
  tfae_finish
