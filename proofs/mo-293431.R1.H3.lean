import OMAReductions.R_mo_293431_R1
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/604132617e032befc1b9a7001303dba270606fce/proofs/mo-293431.lean (via LTS Wiki)
-- Credit: @pankajarm

namespace OMA.X293431

open OMA.S_mo_293431 MvPowerSeries

noncomputable section

lemma X0 {V : Type} (i : V) : (X i : PS V) ≠ 0 :=
  nonZeroDivisors.ne_zero X_mem_nonzeroDivisors

lemma dvd_iff {V : Type} [DecidableEq V] (v : V) (u : PS V) :
    X v ∣ u ↔ rescale (Function.update 1 v 0) u = 0 := by
  rw [X_dvd_iff, MvPowerSeries.ext_iff]
  refine forall_congr' fun m => ?_
  rw [coeff_rescale, Finsupp.prod_eq_single v (fun s _ hs => by simp [hs]) (by simp),
    Function.update_self, map_zero]
  cases m v <;> simp

-- The substitution x = t(t-y).
def a (k : ℕ) (c : Coeff k) : PS (Ambient k) :=
  c.elim ((t - X (some (some none))) * t) fun d => X (some (some d))

lemma ha (k : ℕ) : HasSubst (a k) :=
  hasSubst_of_constantCoeff_zero fun c => by cases c <;> simp [a]

lemma sub_incl {k : ℕ} {W : Type} {b : Ambient k → PS W} (hb : HasSubst b) (h : PS (Coeff k)) :
    subst b (includeCoeff k h) = subst (fun c => b (some c)) h := by
  rw [includeCoeff, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hb]
  exact congrArg (subst · h) (funext fun c => subst_X hb _)

lemma tpow (k n : ℕ) : ∀ (m : ℕ) (u : PS (Coeff k)),
    (t - X (some (some none)) : PS (Ambient k)) ^ n ∣ t ^ m * subst (a k) u → X none ^ n ∣ u := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro m u h
    have hb : HasSubst fun v : Ambient k => v.elim (X (some none)) (X : Coeff k → PS (Coeff k)) :=
      hasSubst_of_constantCoeff_zero fun v => by cases v <;> simp
    have h1 := map_dvd (substAlgHom (R := ℚ) hb) ((dvd_pow_self _ n.succ_ne_zero).trans h)
    simp only [map_sub, map_mul, map_pow, substAlgHom_X, Option.elim_none, Option.elim_some,
      sub_self, zero_dvd_iff] at h1
    obtain ⟨u, rfl⟩ : X none ∣ u := by
      rw [dvd_iff, rescale_eq_subst, ← (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (X0 _)),
        coe_substAlgHom, subst_comp_subst_apply (ha k) hb]
      congr 1
      funext c
      rcases c with _ | d <;> simp [a, subst_mul hb, subst_sub hb, subst_X hb]
    rw [subst_mul (ha k), subst_X (ha k)] at h
    have hne : (t - X (some (some none)) : PS (Ambient k)) ≠ 0 :=
      sub_ne_zero.2 (X_inj.not.2 (by simp))
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih (m + 1) u ((mul_dvd_mul_iff_left hne).1 ?_))
    rw [← pow_succ']
    convert h using 1
    simp only [a, Option.elim]
    ring

end

end OMA.X293431

open OMA.X293431 OMA.S_mo_293431 MvPowerSeries in
theorem OMA.solution : OMA.R_mo_293431_R1.H3 := by
  intro k n Y I
  have hY : Y = X (some (some none)) := rename_X _ _
  have hx : includeCoeff k x = X (some none) := rename_X _ _
  have hf : fSeries k = (t - Y) * t - X (some none) := by
    rw [← hx]
    simp [fSeries, f, Y]
    ring
  ext h
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  constructor
  · intro hi
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 (show includeCoeff k h ∈ I from hi)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hp
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.mul_le_left hq)
    rw [hf, hY] at e
    have hb : HasSubst fun v : Ambient k => v.elim (X none : PS (Coeff k)) fun c =>
        Function.update (1 : Coeff k → ℚ) (some none) 0 c • X c ^ 2 :=
      hasSubst_of_constantCoeff_zero fun v => by cases v <;> simp
    have h1 := congrArg (substAlgHom (R := ℚ) hb) e
    simp only [map_add, map_mul, map_sub, map_pow, substAlgHom_X, Option.elim_none,
      Option.elim_some] at h1
    rw [coe_substAlgHom, sub_incl hb] at h1
    simp [← sq] at h1
    obtain ⟨h, rfl⟩ : X (some none) ∣ h := by
      rw [dvd_iff, rescale_eq_subst]
      ext m
      rw [← coeff_expand_smul 2 two_ne_zero, expand_subst _ _ (HasSubst.smul_X _)]
      simp [← h1]
    have hc : HasSubst fun v : Ambient k => v.elim t (a k) :=
      hasSubst_of_constantCoeff_zero fun v => by rcases v with _ | _ | _ <;> simp [a]
    have h2 := congrArg (substAlgHom (R := ℚ) hc) e
    rw [substAlgHom_apply hc (includeCoeff k _), sub_incl hc] at h2
    simp only [map_add, map_mul, map_sub, map_pow, substAlgHom_X, Option.elim_none,
      Option.elim_some] at h2
    change _ = subst (a k) (X (some none) * h) at h2
    rw [subst_mul (ha k), subst_X (ha k)] at h2
    simp [a, mul_assoc] at h2
    refine mul_dvd_mul_left _ (tpow k n 0 h (Dvd.intro (substAlgHom hc d) ?_))
    simpa using h2.resolve_right (X0 _)
  · rintro ⟨q, rfl⟩
    rw [map_mul]
    apply Ideal.mul_mem_right
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow ((t - Y) * t) (X (some none)) n
    rw [mul_pow] at hc
    have e : includeCoeff k (y * x ^ n) = Y * (t - Y) ^ n * t ^ n - fSeries k * (Y * c) := by
      rw [map_mul, map_pow, hx, hf]
      change Y * _ = _
      linear_combination -Y * hc
    change includeCoeff k (y * x ^ n) ∈ I
    rw [e]
    exact Ideal.sub_mem _
      (Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n)))
      (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
