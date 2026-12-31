import OMAStatements.S_mo_354079
import Mathlib
-- Credit: @pankajarm

open Polynomial IntermediateField

namespace OMA.X354079

lemma cubic_no_rat_root (q : ℚ) : q^3 + 7*q^2 - 66*q - 219 ≠ 0 := by
  intro h
  have hd : (q.den : ℚ) ≠ 0 := by positivity
  have hq : q = q.num / q.den := (Rat.num_div_den q).symm
  have key : (q.num : ℚ)^3 + 7*q.num^2*q.den - 66*q.num*q.den^2 - 219*q.den^3 = 0 := by
    rw [hq] at h; field_simp at h; linear_combination h
  have key' : (q.num)^3 + 7*q.num^2*(q.den:ℤ) - 66*q.num*(q.den:ℤ)^2 - 219*(q.den:ℤ)^3 = 0 := by
    exact_mod_cast key
  have hcop := q.reduced
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) key'
  push_cast at h2
  have hnot : ¬ ((q.num : ZMod 2) = 0 ∧ ((q.den : ℤ) : ZMod 2) = 0) := by
    rintro ⟨h1, h3⟩
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h3
    have h1' : 2 ∣ q.num.natAbs := Int.natCast_dvd.mp h1
    have h3' : 2 ∣ q.den := by exact_mod_cast h3
    have := Nat.dvd_gcd h1' h3'
    rw [hcop] at this
    norm_num at this
  push_cast at hnot
  generalize (q.num : ZMod 2) = x at h2 hnot
  generalize (q.den : ZMod 2) = y at h2 hnot
  revert x y; decide

lemma no_rat_sqrt (q : ℚ) : q^2 ≠ 2190153 := by
  intro h
  have : IsSquare ((2190153 : ℕ) : ℚ) := ⟨q, by push_cast; rw [← h]; ring⟩
  rw [Rat.isSquare_natCast_iff] at this
  obtain ⟨r, hr⟩ := this
  rcases le_or_gt r 1479 with h1 | h1
  · have : r * r ≤ 1479 * 1479 := Nat.mul_le_mul h1 h1
    omega
  · have : 1480 * 1480 ≤ r * r := Nat.mul_le_mul h1 h1
    omega

theorem mainThm : type_of% @OMA.S_mo_354079.main := by
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α^3 + 7*α^2 - 66*α - 219 = 0 := by
    have hdeg : (X^3 + 7 * X^2 - 66 * X - 219 : ℂ[X]).degree = 3 := by compute_degree!
    obtain ⟨z, hz⟩ := Complex.exists_root (f := (X^3 + 7 * X^2 - 66 * X - 219 : ℂ[X]))
      (by rw [hdeg]; norm_num)
    exact ⟨z, by simpa [IsRoot] using hz⟩
  refine ⟨α, ⟨![α^2 - 9*α - 73, 3*(α^2 - 9*α - 73), 3*(α^2 - 9*α - 73), 4*(α^2 - 9*α - 73),
      5*(α^2 - 9*α - 73), α*(α^2 - 9*α - 73), 3*α^2 + 87*α, 10*α^2 - 53*α], ?_, ?_⟩, ?_⟩
  · intro hv
    have h0 := congrFun hv 0
    have h6 := congrFun hv 6
    simp at h0 h6
    have : α * (3 * α + 87) = 0 := by linear_combination h6
    rcases mul_eq_zero.mp this with h | h
    · rw [h] at h0; norm_num at h0
    · have : α = -29 := by linear_combination h / 3
      rw [this] at h0; norm_num at h0
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;>
      first | ring1 | linear_combination (20 - α) * hα
  · intro n _ L hL hαL
    have hAL : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {n} ℚ L
    have hKL : ℚ⟮α⟯ ≤ L := IntermediateField.adjoin_simple_le_iff.mpr hαL
    have : IsAbelianGalois ℚ ℚ⟮α⟯ := by
      have := @IsAbelianGalois.of_algHom ℚ ℚ⟮α⟯ L _ _ _ _ _ (IntermediateField.inclusion hKL)
      exact this
    have : Normal ℚ ℚ⟮α⟯ := inferInstance
    set p : ℚ[X] := X^3 + 7 * X^2 - 66 * X - 219 with hpdef
    have hpdeg : p.natDegree = 3 := by rw [hpdef]; compute_degree!
    have hp_irr : Irreducible p := by
      apply irreducible_of_degree_le_three_of_not_isRoot
      · rw [hpdeg]; decide
      · intro x hx
        exact cubic_no_rat_root x (by simpa [hpdef, IsRoot] using hx)
    have hp_monic : p.Monic := by rw [hpdef]; monicity!
    have hpα : aeval α p = 0 := by
      rw [hpdef]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
      linear_combination hα
    have hαint : IsIntegral ℚ α := ⟨p, hp_monic, by rw [← aeval_def]; exact hpα⟩
    have hmin : minpoly ℚ α = p := (minpoly.eq_of_irreducible_of_monic hp_irr hpα hp_monic).symm
    have : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hαint
    have hfin : Module.finrank ℚ ℚ⟮α⟯ = 3 := by
      rw [IntermediateField.adjoin.finrank hαint, hmin, hpdeg]
    obtain ⟨a, ha_def⟩ : ∃ a : ℚ⟮α⟯, a = IntermediateField.AdjoinSimple.gen ℚ α := ⟨_, rfl⟩
    have hmina : minpoly ℚ a = p := by rw [← minpoly.algebraMap_eq (algebraMap ℚ⟮α⟯ ℂ).injective, ha_def,
      AdjoinSimple.algebraMap_gen, hmin]
    have ha : a^3 + 7*a^2 - 66*a - 219 = 0 := by
      have h := minpoly.aeval ℚ a
      rw [hmina, hpdef] at h
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat] at h
      exact h
    have hsplit := Normal.splits (inferInstance : Normal ℚ ℚ⟮α⟯) a
    rw [hmina] at hsplit
    set q : (ℚ⟮α⟯)[X] := X^2 + (7 + C a) * X + (C a^2 + 7 * C a - 66) with hqdef
    have hC : (C a)^3 + 7 * (C a)^2 - 66 * C a - 219 = (0 : (ℚ⟮α⟯)[X]) := by
      have := congrArg (C : ℚ⟮α⟯ → (ℚ⟮α⟯)[X]) ha
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, C_0] at this
      exact this
    have hmap : p.map (algebraMap ℚ ℚ⟮α⟯) = q * (X - C a) := by
      rw [hpdef, hqdef]; simp
      linear_combination hC
    have hq0 : p.map (algebraMap ℚ ℚ⟮α⟯) ≠ 0 := by
      rw [Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ⟮α⟯).injective]
      exact hp_monic.ne_zero
    have hqs : Splits q := hsplit.of_dvd hq0 ⟨X - C a, hmap⟩
    have hqdeg : q.degree = 2 := by rw [hqdef]; compute_degree!
    obtain ⟨r, hr⟩ := hqs.exists_eval_eq_zero (by rw [hqdeg]; norm_num)
    have hr' : r^2 + (7 + a) * r + (a^2 + 7*a - 66) = 0 := by
      rw [hqdef] at hr; simpa using hr
    set γ : ℚ⟮α⟯ := (2*r + 7 + a) * (3*a^2 + 14*a - 66) with hγdef
    have hγ : γ^2 = 2190153 := by
      rw [hγdef]
      linear_combination (36*a^4 + 336*a^3 - 800*a^2 - 7392*a + 17424) * hr' +
        (-27*a^3 - 189*a^2 + 1782*a + 3775) * ha
    have hγint : IsIntegral ℚ γ := .of_finite ℚ γ
    have hdvd3 : (minpoly ℚ γ).natDegree ∣ 3 := hfin ▸ minpoly.degree_dvd hγint
    have hdvd2 : minpoly ℚ γ ∣ (X^2 - 2190153 : ℚ[X]) :=
      minpoly.dvd ℚ γ (by simp only [map_sub, map_pow, aeval_X, map_ofNat, hγ, sub_self])
    have hle : (minpoly ℚ γ).natDegree ≤ 2 := by
      have h1 := Polynomial.natDegree_le_of_dvd hdvd2 (by
        intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
      have h2 : (X^2 - 2190153 : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
    have h1 : (minpoly ℚ γ).natDegree = 1 := by
      have hpos := minpoly.natDegree_pos hγint
      have := Nat.le_of_dvd (by norm_num) hdvd3
      interval_cases h : (minpoly ℚ γ).natDegree <;> simp_all
    obtain ⟨q0, hq0⟩ := minpoly.natDegree_eq_one_iff.mp h1
    apply no_rat_sqrt q0
    apply (algebraMap ℚ ℚ⟮α⟯).injective
    rw [map_pow, hq0, hγ, map_ofNat]

end OMA.X354079

theorem OMA.solution : type_of% @OMA.S_mo_354079.main := OMA.X354079.mainThm
