import OMAStatements.S_oeis_a393856
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring

open OMA.S_oeis_a393856 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a393856.main := by
  have pow_ps : ∀ {R : Type} [CommRing R] (g : ℕ → R) k n, powSeq g k n = coeff n ((mk g) ^ k) := fun g k => by
    induction k with
    | zero => intro n; rw [pow_zero, coeff_one]; rfl
    | succ k ih =>
      intro n; rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact sum_congr rfl fun i _ => by simp only [coeff_mk, ih]
  intro a z hc n hn
  have inv : subst (mk a) (mk (innerSeq a)) = X := by
    let G := mk (innerSeq a)
    have zg : constantCoeff G = 0 := rfl
    have t := HasSubst.of_constantCoeff_zero' zg
    have e : subst G (mk a) = X := by
      ext m; rw [coeff_subst' t, finsum_eq_sum_of_support_subset _ (s := range (m + 1))]
      · rw [coeff_X, ← hc]; simp only [comp, ← pow_ps, G, coeff_mk, smul_eq_mul]
      · intro k h; apply mem_range.2; by_contra! d
        exact h (by dsimp only; rw [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 zg) k) m (by omega), smul_zero])
    have o : IsUnit (coeff 1 G) := by simp [G, innerSeq]
    let H := G.substInvOfIsUnit o
    have u : HasSubst H := .substInvOfIsUnit G o
    have r : subst H G = X := subst_substInvOfIsUnit_right _ zg _
    have eq := congrArg (subst H) e; rw [subst_comp_subst_apply t u, r, X_subst, subst_X u] at eq
    exact eq ▸ r
  let B (p : ℕ) := mk fun j => (a j : ZMod p)
  let G (p : ℕ) := mk fun j => (innerSeq a j : ZMod p)
  have bz (p) : constantCoeff (B p) = 0 := by simp [B, z]
  have t (p) := HasSubst.of_constantCoeff_zero' (bz p)
  have eq (p) : subst (B p) (G p) = X := by
    let f := Int.castRingHom (ZMod p)
    have h := congrArg (PowerSeries.map f) inv; rw [map_X] at h
    have r : PowerSeries.map f (subst (mk a) (mk (innerSeq a))) = subst (B p) (G p) :=
      map_subst (.of_constantCoeff_zero' (by simp [z])) (h := f) _
    exact r.symm.trans h
  constructor
  · let F := B 5
    have e : F + F * subst (-F) F = X := by
      have g : G 5 = X + X * rescale (-1) F := by
        ext j; rcases j with _ | _ | j
        · simp [G, innerSeq, coeff_zero_eq_constantCoeff_apply]
        · simp [G, innerSeq, coeff_succ_X_mul, F, B, z]
        · simp [G, F, B, innerSeq, coeff_succ_X_mul, coeff_X, pow_succ, show (4 : ZMod 5) = -1 by decide]
      have u : HasSubst (-X : PowerSeries (ZMod 5)) := .of_constantCoeff_zero' (by simp)
      have b := eq 5
      rwa [g, subst_add (t 5), subst_mul (t 5), subst_X (t 5), rescale_eq_subst, neg_one_smul,
        subst_comp_subst_apply u (t 5), ← coe_substAlgHom (t 5), map_neg, substAlgHom_X] at b
    have h (k : ℕ) : X ^ k ∣ F - X - X * F := by
      induction k with
      | zero => simp
      | succ k ih =>
        have m : constantCoeff (-F) = 0 := by simp [F, bz]
        let φ := substAlgHom (R := ZMod 5) (HasSubst.of_constantCoeff_zero' m)
        have x : φ X = -F := substAlgHom_X _
        have d := map_dvd φ ih; rw [map_pow, x] at d
        have ha : X ∣ -F := X_dvd_iff.2 m
        rw [pow_succ', show F - X - X * F = -F * φ (F - X - X * F) by
          rw [map_sub, map_sub, map_mul, x, ← e]; simp only [φ, coe_substAlgHom]; ring]
        exact mul_dvd_mul ha ((pow_dvd_pow_of_dvd ha k).trans d)
    have diff (i : ℕ) : coeff (i + 1) F - (if i + 1 = 1 then 1 else 0) - coeff i F = 0 := by
      have d := X_pow_dvd_iff.1 (h (i + 2)) (i + 1) (by omega)
      rwa [map_sub, map_sub, coeff_succ_X_mul, coeff_X] at d
    have one (i : ℕ) : coeff (i + 1) F = 1 := by
      induction i with
      | zero => simpa [F, B, z, sub_eq_zero] using diff 0
      | succ i ih => simpa [ih, sub_eq_zero] using diff (i + 1)
    have b : (a n : ZMod 5) = ↑(1 : ℤ) := by
      obtain _ | j := n
      · omega
      · rw [Int.cast_one]; simpa only [F, B, coeff_mk] using one j
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (a n) 1 5).1 b
  · have c : a 1 = 1 := by simpa [comp, sum_range_succ, powSeq, z, innerSeq] using hc 1
    have g : G 2 = X - X ^ 2 := by
      ext j; rcases j with _ | _ | _ | j <;> simp [G, innerSeq, coeff_X, coeff_X_pow, c, show (4 : ZMod 2) = 0 by decide]
    have d := eq 2; rw [g, subst_sub (t 2), subst_pow (t 2), subst_X (t 2)] at d
    rw [← ZMod.intCast_eq_one_iff_odd]
    have t₂ : B 2 ^ 2 = B 2 - X := by rw [← d]; ring
    have sq : expand 2 (by decide) (B 2) = B 2 ^ 2 := by
      simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply, expand] using
        MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := B 2)
    have teq : B 2 = expand 2 (by decide) (B 2) + X := sub_eq_iff_eq_add.1 (sq.trans t₂).symm
    rw [show (a n : ZMod 2) = coeff n (B 2) by simp [B]]
    induction n using Nat.strongRecOn with
    | ind m ih =>
      have e := congrArg (coeff m) teq; rw [map_add, coeff_expand, coeff_X] at e
      by_cases l : m = 1
      · subst m; exact iff_of_true (by simpa using e) ⟨0, rfl⟩
      rw [if_neg l, add_zero] at e
      by_cases dv : 2 ∣ m
      · rw [if_pos dv] at e; rw [e]
        refine (ih (m / 2) (by omega) (by omega)).trans ⟨fun ⟨k, w⟩ => ⟨k + 1, by rw [pow_succ]; omega⟩, ?_⟩
        rintro ⟨_ | k, w⟩
        · simp [l] at w
        · rw [pow_succ] at w; exact ⟨k, by omega⟩
      · rw [if_neg dv] at e; rw [e]
        refine ⟨fun z => by contradiction, ?_⟩
        rintro ⟨_ | k, w⟩
        · simp [l] at w
        · rw [pow_succ] at w; omega
