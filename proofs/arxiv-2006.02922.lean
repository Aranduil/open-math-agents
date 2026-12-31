import OMAStatements.S_arxiv_2006_02922

namespace OMA.S_arxiv_2006_02922
open Polynomial

lemma three_eq : (3 : Plane) = 0 := by
  have : ((3:ℕ) : Plane) = 0 := CharP.cast_eq_zero _ 3
  exact_mod_cast this

lemma orbit_shift : orbit.comp shift = orbit := by
  unfold orbit shift
  simp only [sub_comp, pow_comp, X_comp, mul_comp, C_comp, map_pow]
  linear_combination (X ^ 2 * C (X : Coeff) + X * C (X : Coeff) ^ 2) * three_eq

lemma orbit_lt : (C ((X : Coeff) ^ 2) * X : Plane).degree < ((X : Plane) ^ 3).degree := by
  rw [degree_X_pow]
  exact lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)

lemma orbit_monic : orbit.Monic := by
  unfold orbit; exact (monic_X_pow 3).sub_of_left orbit_lt

lemma orbit_degree : orbit.degree = 3 := by
  unfold orbit; rw [degree_sub_eq_left_of_degree_lt orbit_lt, degree_X_pow]; rfl

lemma shift_natDegree : shift.natDegree = 1 := by
  unfold shift; exact natDegree_X_add_C _

lemma comp_orbit_inv (q : Plane) : (q.comp orbit).comp shift = q.comp orbit := by
  rw [comp_assoc, orbit_shift]

lemma rem_inv (b : Plane) (hb : b.degree < 3) (h : b.comp shift = b) :
    b = C (b.coeff 0) := by
  have hb' : b = C (b.coeff 0) + C (b.coeff 1) * X + C (b.coeff 2) * X ^ 2 := by
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
      rw [coeff_eq_zero_of_degree_lt (n := n+3)]
      · simp
      · refine lt_of_lt_of_le hb ?_
        exact_mod_cast (by omega : 3 ≤ n + 3)
  set b0 := b.coeff 0
  set b1 := b.coeff 1
  set b2 := b.coeff 2
  rw [hb'] at h
  simp only [shift, add_comp, mul_comp, C_comp, X_comp, pow_comp] at h
  have h1 := congrArg (fun p => p.coeff 1) h
  have h0 := congrArg (fun p => p.coeff 0) h
  simp [add_sq, coeff_X, coeff_C, mul_add, coeff_C_mul, coeff_mul_C] at h1 h0
  rw [← C_pow, coeff_C] at h1; rw [← C_pow, coeff_C] at h0
  simp at h1 h0
  have h2 : (2 : Coeff) ≠ 0 := by
    intro h
    have := congrArg (fun p : Coeff => p.coeff 0) h
    simp at this
    exact absurd this (by decide)
  have e2 : b2 = 0 := by simpa [h2] using h1
  rw [e2] at h0
  have e1 : b1 = 0 := by simpa [X_ne_zero] using h0
  rw [hb', e1, e2]; simp

lemma inv_part (n : ℕ) : ∀ p : Plane, p.natDegree < n → p.comp shift = p →
    ∃ q : Plane, p = q.comp orbit := by
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    intro p hp hinv
    have hdec := modByMonic_add_div p orbit
    set a := p /ₘ orbit with ha_def
    set b := p %ₘ orbit with hb_def
    have hbdeg : b.degree < 3 := by
      rw [← orbit_degree]; exact degree_modByMonic_lt _ orbit_monic
    have hbnat : b.natDegree < 3 := by
      by_cases hb0 : b = 0
      · simp [hb0]
      · exact (natDegree_lt_iff_degree_lt hb0).mpr hbdeg
    have hbs : (b.comp shift).degree < orbit.degree := by
      rw [orbit_degree]
      refine lt_of_le_of_lt (degree_le_natDegree) ?_
      rw [natDegree_comp, shift_natDegree]
      exact_mod_cast (by omega : b.natDegree * 1 < 3)
    have hdec' : b.comp shift + orbit * a.comp shift = p := by
      have := congrArg (fun f => f.comp shift) hdec
      simp only [add_comp, mul_comp, orbit_shift, hinv] at this
      exact this
    obtain ⟨h1, h2⟩ := div_modByMonic_unique _ _ orbit_monic ⟨hdec', hbs⟩
    rw [← ha_def] at h1
    rw [← hb_def] at h2
    have hb := rem_inv b hbdeg h2.symm
    by_cases ha0 : a = 0
    · refine ⟨C (b.coeff 0), ?_⟩
      rw [← hdec, ha0, hb]; simp
    · have hp3 : 3 ≤ p.natDegree := by
        by_contra hlt
        apply ha0
        rw [ha_def, divByMonic_eq_zero_iff orbit_monic, orbit_degree]
        exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : p.natDegree < 3))
      have hanat : a.natDegree < n := by
        have horb : orbit.natDegree = 3 := natDegree_eq_of_degree_eq_some orbit_degree
        have hlt : p.natDegree - 3 < n := by omega
        rw [ha_def, natDegree_divByMonic _ orbit_monic, horb]
        exact hlt
      obtain ⟨qa, hqa⟩ := ih a hanat h1.symm
      refine ⟨C (b.coeff 0) + X * qa, ?_⟩
      rw [← hdec, hqa]
      conv_lhs => rw [hb]
      simp [add_comp, mul_comp]

end OMA.S_arxiv_2006_02922

open OMA.S_arxiv_2006_02922 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_02922.main := by
  refine ⟨fun p => ⟨fun h => inv_part _ p (Nat.lt_succ_self _) h, ?_⟩, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨q, rfl⟩; exact comp_orbit_inv q
  · intro h
    have h1 : p.fst.comp shift = p.fst := congrArg TrivSqZeroExt.fst h
    have h2 : p.snd.comp shift = p.snd := congrArg TrivSqZeroExt.snd h
    obtain ⟨q, hq⟩ := inv_part _ _ (Nat.lt_succ_self _) h1
    obtain ⟨r, hr⟩ := inv_part _ _ (Nat.lt_succ_self _) h2
    exact ⟨q, r, TrivSqZeroExt.ext hq hr⟩
  · rintro ⟨q, r, rfl⟩
    exact TrivSqZeroExt.ext (comp_orbit_inv q) (comp_orbit_inv r)
