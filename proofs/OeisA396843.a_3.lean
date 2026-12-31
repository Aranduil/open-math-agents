import FormalConjectures.OEIS.«396843»

open PowerSeries OeisA396843

noncomputable section

def u (f : ℤ⟦X⟧) := X * f - 3 * X * f ^ 2
def o (f : ℤ⟦X⟧) := f.subst (u f)
lemma hs f : HasSubst (u f) := .of_constantCoeff_zero' (by simp [u])

lemma L (f g : ℤ⟦X⟧) (k m : ℕ) (a : constantCoeff g = 0) (b : coeff 1 g = 1)
    (H : ∀ i < k + 2, coeff i f = coeff i g) (N : m < k + 4) :
    coeff m (o f) - coeff m (o g) = coeff m (X * (f - g)) := by
  have c : constantCoeff f = 0 := by simpa [a] using H 0 (by omega)
  have e : X ^ (k + 2) ∣ f - g := X_pow_dvd_iff.2 fun i j => by simp [H i j]
  have v (h : ℤ⟦X⟧) : u h = X * (h - 3 * h ^ 2) := by unfold u; ring
  have z {h : ℤ⟦X⟧} (w : constantCoeff h = 0) {i} (j : m < 2 * i) : coeff m (u h ^ i) = 0 := by
    have r : X ^ 2 ∣ u h := by rw [sq, v]; exact mul_dvd_mul_left X (X_dvd_iff.2 (by simp [w]))
    exact X_pow_dvd_iff.1 (by simpa [← pow_mul] using pow_dvd_pow_of_dvd r i) m j
  have q : X ^ (k + 4) ∣ u f - u g - X * (f - g) := by
    rw [show u f - u g - X * (f - g) = (f - g) * (X * (f + g)) * (-3) by unfold u; ring,
      pow_add X (k + 2) 2, sq]
    exact (mul_dvd_mul e (mul_dvd_mul_left X (X_dvd_iff.2 (by simp [c, a])))).mul_right _
  have r : coeff m ((f - X).subst (u f) - (g - X).subst (u g)) = 0 := by
    rw [map_sub, coeff_subst' (hs f), coeff_subst' (hs g), sub_eq_zero]
    refine finsum_congr fun i => ?_
    rcases i with _ | _ | i
    · simp [c, a]
    · simp [H 1 (by omega), b]
    · by_cases j : m < 2 * (i + 2)
      · simp [z c j, z a j]
      · have p : X ^ (k + 4) ∣ u f ^ (i + 2) - u g ^ (i + 2) := by
          rw [v, v, mul_pow, mul_pow, ← mul_sub, mul_comm (X ^ (i + 2)), pow_add X (k + 2) 2]
          exact mul_dvd_mul ((e.trans ⟨1 - 3 * (f + g), by ring⟩).trans (sub_dvd_pow_sub_pow _ _ _))
            (pow_dvd_pow X (by omega))
        have := X_pow_dvd_iff.1 p m N
        simp_all [H (i + 2) (by omega), sub_eq_zero]
  have h := congrArg (coeff m) (show o f - o g - X * (f - g) =
      ((f - X).subst (u f) - (g - X).subst (u g)) + (u f - u g - X * (f - g)) by
    simp only [o, subst_sub (hs _), subst_X (hs _)]; ring)
  simp [r, X_pow_dvd_iff.1 q m N] at h; linarith

def f : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => -coeff (n + 3) (o (mk fun i => if _ : i < n + 2 then f i else 0))

lemma hX : o X = X ^ 2 - 3 * X ^ 3 := by rw [o, subst_X (hs _)]; unfold u; ring

lemma seo : o (mk f) = X ^ 2 := by
  ext m
  by_cases N : m < 3
  · have h := L (mk f) X 0 m (by simp) (by simp)
      (fun i j => by interval_cases i <;> simp [f]) (by omega)
    interval_cases m <;> simp [hX, f, coeff_X_pow, coeff_succ_X_mul, coeff_mul_X_pow'] at h ⊢ <;> linarith
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    have h := L (mk f) (mk fun i => if _ : i < n + 2 then f i else 0) n (n + 3)
      (by simp [f]) (by simp [f]) (fun i j => by simp [j]) (by omega)
    simp [coeff_X_pow, coeff_succ_X_mul, f] at h ⊢; linarith

end

theorem OMA.solution : type_of% @OeisA396843.a_3 := by
  have S : SourceEquation series := Classical.epsilon_spec ⟨mk f, by simp [f], by simp [f], seo⟩
  have x : o series = X ^ 2 := S.2.2
  have r := L series X 0 3 (by simp) (by simp)
    (fun i j => by interval_cases i <;> simp [S.1, S.2.1]) (by omega)
  simp [x, hX, coeff_succ_X_mul, coeff_X_pow, coeff_mul_X_pow', coeff_X, map_ofNat] at r
  have s := L series (X + 3 * X ^ 2) 1 4 (by simp) (by simp [coeff_mul_X_pow'])
    (fun i j => by interval_cases i <;> simp [S.1, S.2.1, coeff_mul_X_pow', coeff_X, map_ofNat]; linarith)
    (by omega)
  have t : coeff 4 (o (X + 3 * X ^ 2)) = -15 := by
    rw [o, ← coe_substAlgHom (hs _)]
    simp only [map_add, map_mul, map_pow, map_ofNat, coe_substAlgHom, subst_X (hs _)]
    unfold u; ring_nf; simp [coeff_X_pow, coeff_X_pow_mul', map_ofNat]
  have y : coeff 1 (3 : ℤ⟦X⟧) = 0 := by rw [← map_ofNat C 3, coeff_C]; simp
  simp [x, t, a, coeff_succ_X_mul, coeff_X_pow, coeff_mul_X_pow', coeff_X, y] at s ⊢; linarith
