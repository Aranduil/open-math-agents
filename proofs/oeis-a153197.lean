import OMAStatements.S_oeis_a153197
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a153197 PowerSeries Finset
open scoped PowerSeries

noncomputable section

lemma geom_eq : geom = (mk 1 : S) := by
  unfold geom
  rw [eq_comm, PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  exact mk_one_mul_one_sub_eq_one ℚ

lemma one_sub_mul_geom : (1 - X) * geom = (1 : S) := by
  rw [geom_eq, mul_comm]; exact mk_one_mul_one_sub_eq_one ℚ

lemma hY : HasSubst (X * geom : S) := HasSubst.of_constantCoeff_zero' (by simp)

lemma subA (f : S) : subst (X * geom : S) f = substAlgHom hY f := by
  rw [coe_substAlgHom]

lemma subst_inv (g : S) (hg : constantCoeff g ≠ 0) :
    subst (X * geom : S) g⁻¹ = (subst (X * geom : S) g)⁻¹ := by
  rw [subA, subA]
  set A := substAlgHom (R := ℚ) hY
  have h1 : A g * A g⁻¹ = 1 := by rw [← map_mul, PowerSeries.mul_inv_cancel g hg, map_one]
  have hc : constantCoeff (A g) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  exact (PowerSeries.eq_inv_iff_mul_eq_one hc).mpr (by rw [mul_comm]; exact h1)

lemma strip_cc (b : ℕ) (f : S) : constantCoeff (1 - (b : S) * X - X ^ 2 * f) ≠ 0 := by simp

/-! ### Agreement -/

lemma strip_agree (b m : ℕ) (f g : S) (h : X ^ m ∣ f - g) :
    X ^ (m + 2) ∣ strip b f - strip b g := by
  unfold strip
  set P : S := 1 - (b : S) * X - X ^ 2 * f
  set Q : S := 1 - (b : S) * X - X ^ 2 * g
  have hP := PowerSeries.mul_inv_cancel P (strip_cc b f)
  have hQ := PowerSeries.mul_inv_cancel Q (strip_cc b g)
  obtain ⟨c, hc⟩ := h
  have e1 : P⁻¹ - Q⁻¹ = P⁻¹ * Q⁻¹ * (Q - P) := by linear_combination Q⁻¹ * hP - P⁻¹ * hQ
  have e2 : Q - P = X ^ 2 * (f - g) := by simp only [P, Q]; ring
  refine ⟨P⁻¹ * Q⁻¹ * c, ?_⟩
  rw [e1, e2, hc]
  ring

lemma binom_agree (m : ℕ) (f g : S) (h : X ^ m ∣ f - g) : X ^ m ∣ binom f - binom g := by
  obtain ⟨c, hc⟩ := h
  unfold binom
  refine ⟨geom * geom ^ m * subst (X * geom : S) c, ?_⟩
  rw [← mul_sub, ← subst_sub hY, hc, subst_mul hY, subst_pow hY, subst_X hY]
  ring

lemma atCoeff {m n : ℕ} {f g : S} (h : X ^ m ∣ f - g) (hn : n < m) : coeff n f = coeff n g := by
  have := (X_pow_dvd_iff.mp h) n hn
  rwa [map_sub, sub_eq_zero] at this

lemma binom_strip (b : ℕ) (g : S) : binom (strip b g) = strip (b + 1) (binom g) := by
  unfold binom strip
  rw [subst_inv _ (strip_cc b g)]
  have e : subst (X * geom : S) (1 - (b : S) * X - X ^ 2 * g) =
      1 - (b : S) * (X * geom) - (X * geom) ^ 2 * subst (X * geom : S) g := by
    rw [subA, subA, map_sub, map_sub, map_mul, map_mul, map_pow, map_one, map_natCast,
      ← subA, subst_X hY]
  rw [e]
  set G := subst (X * geom : S) g
  set Q : S := 1 - (b : S) * (X * geom) - (X * geom) ^ 2 * G
  have hg := one_sub_mul_geom
  have hR : (1 - ((b + 1 : ℕ) : S) * X - X ^ 2 * (geom * G)) = (1 - X) * Q := by
    simp only [Q]
    push_cast
    linear_combination ((b : S) * X + X ^ 2 * geom * G) * hg
  rw [hR, PowerSeries.mul_inv_rev, show (1 - X : S)⁻¹ = geom from rfl]
  ring

-- Any longer truncation shares the first d strips. Each common
-- strip adds two to the order of agreement.
lemma stable (d b k : ℕ) (h : d ≤ k) : X^(2*d) ∣ truncation b k - truncation b d := by
  induction d generalizing b k with
  | zero => simp
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [truncation,truncation,show 2*(d+1)=2*d+2 by omega]
      exact strip_agree b _ _ _ (ih _ _ (by omega))

lemma J (d b : ℕ) : X^d ∣ jacobi b - truncation b d := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub,sub_eq_zero,jacobi,coeff_mk]
  exact (atCoeff (stable (n+1) b d hn) (by omega)).symm

lemma J_strip (b : ℕ) : jacobi b = strip b (jacobi (b+1)) := by
  ext n
  rw [jacobi,coeff_mk,truncation]
  exact (atCoeff (strip_agree b _ _ _ (J n (b+1))) (by omega)).symm

lemma shift (b d : ℕ) : binom (truncation b d) = truncation (b+1) d := by
  induction d generalizing b with
  | zero => rw [truncation,truncation,binom,subA,map_zero,mul_zero]
  | succ d ih => rw [truncation,truncation,binom_strip,ih]

lemma binom_J (b : ℕ) : binom (jacobi b) = jacobi (b+1) := by
  ext n
  rw [atCoeff (binom_agree _ _ _ (J (n+1) b)) (Nat.lt_succ_self n),shift]
  simp [jacobi]

lemma cyclePair (r : ℕ) (f : S) :
    X^(2*r) ∣ firstBinom^[r] f - jacobi 1 ∧ X^(2*r) ∣ firstInvert^[r] f - jacobi 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',show 2*(r+1)=2*r+2 by omega]
    have p := binom_agree _ _ _ ih.1
    have q := strip_agree 1 _ _ _ ih.2
    rw [binom_J] at p
    rw [← J_strip 1] at q
    have u := strip_agree 1 _ _ _ p
    have v := binom_agree _ _ _ q
    rw [← J_strip 1] at u
    rw [binom_J] at v
    exact ⟨u,v⟩

lemma binom_monomial (j n : ℕ) (hj : j ≤ n) :
    coeff n (geom * (X * geom : S) ^ j) = (n.choose j : ℚ) := by
  rw [show geom * (X * geom : S) ^ j = X ^ j * geom ^ (j + 1) by ring, coeff_X_pow_mul', if_pos hj,
    geom_eq, mk_one_pow_eq_mk_choose_add, coeff_mk, show j + (n - j) = n by omega]

lemma binom_coeff (f : S) (n : ℕ) :
    coeff n (binom f) = ∑ j ∈ range (n + 1), (n.choose j : ℚ) * coeff j f := by
  set p : S := ∑ j ∈ range (n + 1), coeff j f • (X : S) ^ j
  have hp : X ^ (n + 1) ∣ f - p := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp only [p, map_sub, map_sum, coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, if_pos hm, sub_self]
  rw [atCoeff (binom_agree _ _ _ hp) (Nat.lt_succ_self n)]
  have hb : binom p = ∑ j ∈ range (n + 1), coeff j f • (geom * (X * geom : S) ^ j) := by
    unfold binom
    rw [subA, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_pow, ← subA, subst_X hY, mul_smul_comm]
  rw [hb, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_smul, smul_eq_mul, binom_monomial j n (by simp at hj; omega), mul_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a153197.main := by
  refine ⟨binom_coeff, ⟨binom_J 1, (J_strip 1).symm⟩, fun f r n hn => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact atCoeff ((cyclePair r f).1) hn
  · have h := binom_agree _ _ _ ((cyclePair r f).1)
    rw [binom_J] at h
    exact atCoeff h hn
  · exact atCoeff ((cyclePair r f).2) hn
  · have h := strip_agree 1 _ _ _ ((cyclePair r f).2)
    rw [← J_strip 1] at h
    exact atCoeff h (by omega)

end
