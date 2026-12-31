import OMAReductions.R_g_ip_proximity_delta_minus_1_R3
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Two coordinates in a tableau with a nearly full basic row.

namespace OMA.R_g_ip_proximity_delta_minus_1_R3_H2_R1

open Finset Matrix

-- Insert two columns and use det(I+UV) = det(I+VU) to read the planar minors.
private theorem plane_minors {m d D : ℕ} (X : Matrix (Fin m) (Fin 2) ℤ)
    (hd : 0 < (d : ℤ)) (hm : 1 ≤ m)
    (minors : ∀ g : Fin m → Fin m ⊕ Fin 2, ∃ t : ℤ, |t| ≤ (D : ℤ) ∧
      |((Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) X).submatrix id g).det| =
        (d : ℤ) ^ (m - 1) * |t|) (h i : Fin m) :
    ∃ t : ℤ, X h 0 * X i 1 - X h 1 * X i 0 = (d : ℤ) * t ∧ |t| ≤ D := by
  by_cases eq : h = i
  · subst i
    exact ⟨0, by ring, by simp⟩
  let f (j : Fin m) : Fin m ⊕ Fin 2 :=
    if j = h then Sum.inr 0 else if j = i then Sum.inr 1 else Sum.inl j
  let M := (Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) X).submatrix id f
  let s (j : Fin m) := (if j = h then -(d : ℤ) else 1) * (if j = i then -(d : ℤ) else 1)
  let e : Fin 2 → Fin m := ![h,i]
  let U : Matrix (Fin m) (Fin 2) ℤ := Matrix.of fun r j => X r j - if r = e j then 1 else 0
  let V : Matrix (Fin 2) (Fin m) ℤ := Matrix.of fun j r => if e j = r then 1 else 0
  have E : Matrix.of (fun r j => s j * M r j) = (-(d : ℤ)) • (1 + U * V) := by
    ext r j
    by_cases hj : j = h
    · subst j
      simp [s, M, f, U, V, e, eq, Ne.symm eq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply]
      left
      omega
    by_cases hj' : j = i
    · subst j
      simp [s, M, f, U, V, e, eq, Ne.symm eq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply]
    simp only [s, M, f, Matrix.of_apply, Matrix.submatrix_apply, id_eq, if_neg hj, if_neg hj',
      one_mul, Matrix.fromCols_apply_inl, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, V]
    simp [e, Ne.symm hj, Ne.symm hj']
  have F : (1 + V * U : Matrix (Fin 2) (Fin 2) ℤ) = X.submatrix e id := by
    ext r j
    have vu : (V * U) r j = U (e r) j := by
      rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (e r) (Finset.mem_univ _)]
      · simp [V]
      · intro k _ hne
        simp [V,Ne.symm hne]
    rw [Matrix.add_apply,vu]
    fin_cases r <;> fin_cases j <;> simp [U,e,eq,Ne.symm eq]
  have E' := congrArg Matrix.det E
  have pr : ∏ j, s j = (-(d : ℤ)) * (-d) := by
    unfold s
    rw [Finset.prod_mul_distrib]
    simp
  rw [Matrix.det_mul_row, pr, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one_add_mul_comm, F, Matrix.det_fin_two] at E'
  obtain ⟨t,ht,he⟩ := minors f
  change |M.det| = _ at he
  have ab := congrArg abs E'
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hd, he, abs_mul, abs_pow, abs_neg, abs_of_pos hd] at ab
  have eq' : |X h 0 * X i 1 - X h 1 * X i 0| = (d : ℤ) * |t| := by
    apply mul_left_cancel₀ (pow_ne_zero m hd.ne')
    change (d : ℤ) ^ m * |(X.submatrix e id) 0 0 * (X.submatrix e id) 1 1 -
      (X.submatrix e id) 0 1 * (X.submatrix e id) 1 0| = _
    rw [← ab]
    have w : (d : ℤ) ^ (m-1) * d = (d : ℤ) ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    linear_combination ((d : ℤ) * |t|) * w
  rcases (abs_eq (by positivity : 0 ≤ (d : ℤ) * |t|)).mp eq' with h|h
  · exact ⟨|t|,h, by simpa using ht⟩
  · exact ⟨-|t|, by rw [mul_neg,h], by simpa using ht⟩

private theorem first_height {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℤ)
    (u : Fin k → ℤ) (d : ℤ) (h : Fin m) (pos : 0 < X.mulVec u h) :
    ∃ (g : ℤ) (v : Fin k → ℤ), 0 < g ∧ (∀ i, d ∣ X.mulVec v i) ∧ X.mulVec v h = d*g ∧
      ∀ (z : Fin k → ℤ) (l : ℤ), (∀ i, d ∣ X.mulVec z i) → X.mulVec z h = d*l → g ∣ l := by
  let P (l : ℤ) := 0 < l ∧ ∃ v, (∀ i, d ∣ X.mulVec v i) ∧ X.mulVec v h = d*l
  have some : ∃ l, P l := by
    refine ⟨X.mulVec u h,pos,d • u,?_,?_⟩
    · intro i
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨g,⟨hg,v,dv,hv⟩,least⟩ :=
    Int.exists_least_of_bdd (P := P) ⟨0,fun _ p => p.1.le⟩ some
  refine ⟨g,v,hg,dv,hv,?_⟩
  intro z l dz hz
  rw [Int.dvd_iff_emod_eq_zero]
  by_contra hn
  have hp : P (l % g) := by
    have := Int.emod_nonneg l hg.ne'
    refine ⟨by omega,z - (l/g) • v,?_,?_⟩
    · intro i
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      exact dvd_sub (dz i) (dvd_mul_of_dvd_right (dv i) _)
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hz,hv]
      linear_combination -d * (Int.emod_add_mul_ediv l g)
  exact (Int.emod_lt_of_pos l hg).not_ge (least _ hp)

private theorem full_step {d D S g T : ℤ} (hd : 0 < d) (hdD : d ≤ D)
    (high : d * (D-1) < S) (upper : S ≤ d * D) (div : g ∣ S)
    (jv jw ju : ℤ) (bound : g * |jw| ≤ D) (nz : jw ≠ 0)
    (eq : S * jv = d*g*ju + T*jw) (edge : g = D) : S ∣ T := by
  subst g
  have dp : 0 < D := by omega
  obtain ⟨q,hq⟩ := div
  have eqd : S = d*D := by
    by_contra ne
    have lt : D*q < D*d := by rw [← hq, mul_comm D]; omega
    have qlt := Int.lt_of_mul_lt_mul_left lt dp.le
    have := mul_le_mul_of_nonneg_left (show q ≤ d-1 by omega) dp.le
    nlinarith only [hq, high, hdD, this]
  have hw : |jw| = 1 := by
    have := (mul_le_mul_iff_right₀ dp).mp (show D * |jw| ≤ D * 1 by simpa using bound)
    have := abs_pos.mpr nz
    omega
  rw [← eqd] at eq
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hw with e|e
  · rw [e,mul_one] at eq
    exact ⟨jv-ju,by linarith only [eq]⟩
  · rw [e,mul_neg_one] at eq
    exact ⟨ju-jv,by linarith only [eq]⟩

set_option maxHeartbeats 920000 in
private theorem plane {m d D : ℕ} (X : Matrix (Fin m) (Fin 2) ℤ)
    (u : Fin 2 → ℤ) (h : Fin m) (hm : 1 ≤ m) (hd : 0 < (d : ℤ)) (hdD : (d : ℤ) ≤ D)
    (entry : ∀ i j, |X i j| ≤ (D : ℤ))
    (minors : ∀ g : Fin m → Fin m ⊕ Fin 2, ∃ t : ℤ, |t| ≤ (D : ℤ) ∧
      |((Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) X).submatrix id g).det| =
        (d : ℤ) ^ (m - 1) * |t|)
    (high : (d : ℤ) * ((D : ℤ) - 1) < X.mulVec u h)
    (upper : X.mulVec u h ≤ (d : ℤ)*D) :
    ∃ (g T : ℤ) (v w : Fin 2 → ℤ), 0 < g ∧ g ≤ D ∧ (g = D → X.mulVec u h ∣ T) ∧
      (∀ i, (d : ℤ) ∣ X.mulVec v i ∧ (d : ℤ) ∣ X.mulVec w i) ∧
      X.mulVec v h = (d : ℤ) * g ∧ X.mulVec w h = 0 ∧
      (∀ j, g * |w j| ≤ D) ∧ (∀ i, g * |X.mulVec w i| ≤ (d : ℤ) * D) ∧
      X.mulVec u h • v = ((d : ℤ) * g) • u + T • w := by
  let S := X.mulVec u h
  have pos : 0 < S := lt_of_le_of_lt (mul_nonneg hd.le (by omega)) high
  obtain ⟨g,v,hg,dv,hv,step⟩ := first_height X u (d : ℤ) h pos
  have div (j : Fin 2) : g ∣ X h j := by
    let e : Fin 2 → ℤ := Pi.single j 1
    apply step ((d : ℤ) • e)
    · intro i
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      unfold e
      rw [Matrix.mulVec_single]
      simp [Matrix.col]
  obtain ⟨a,ha⟩ := div 0
  obtain ⟨b,hb⟩ := div 1
  let w : Fin 2 → ℤ := ![-b,a]
  have hw (i : Fin m) : (d : ℤ) ∣ X.mulVec w i ∧ g * |X.mulVec w i| ≤ (d : ℤ) * D := by
    obtain ⟨t,ht,bt⟩ := plane_minors X hd hm minors h i
    have dt : g ∣ t := by
      apply step ![X i 1,-X i 0]
      · intro j
        obtain ⟨s,hs,_⟩ := plane_minors X hd hm minors j i
        refine ⟨s,?_⟩
        simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,
          Matrix.cons_val_one,mul_neg,← sub_eq_add_neg]
        exact hs
      · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg] using ht
    have E : g * X.mulVec w i = (d : ℤ) * t := by
      rw [← ht,ha,hb]
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,w]
      ring
    constructor
    · obtain ⟨l,hl⟩ := dt
      refine ⟨l,mul_left_cancel₀ hg.ne' ?_⟩
      rw [E,hl]
      ring
    · have be := congrArg abs E
      rw [abs_mul,abs_mul,abs_of_pos hg,abs_of_pos hd] at be
      rw [be]
      exact mul_le_mul_of_nonneg_left bt hd.le
  have wzero : X.mulVec w h = 0 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,w,ha,hb]
    ring
  have size (j : Fin 2) : g * |w j| ≤ D := by
    fin_cases j
    · have h' := entry h 1
      rw [hb,abs_mul,abs_of_pos hg] at h'
      simpa [w] using h'
    · have h' := entry h 0
      rw [ha,abs_mul,abs_of_pos hg] at h'
      simpa [w] using h'
  have nz : ∃ j, w j ≠ 0 := by
    by_contra! e
    have A : a = 0 := e 1
    have B : b = 0 := by simpa [w] using e 0
    simp [S,Matrix.mulVec,dotProduct,Fin.sum_univ_two,ha,hb,A,B] at pos
  obtain ⟨j,hj⟩ := nz
  have le : g ≤ D := by
    have e := mul_le_mul_of_nonneg_left (show 1 ≤ |w j| from Int.le_of_dvd
      (abs_pos.mpr hj) (one_dvd _)) hg.le
    rw [mul_one] at e
    exact e.trans (size j)
  let T := g * (v 1 * u 0 - v 0 * u 1)
  have E : S • v = ((d : ℤ)*g) • u + T • w := by
    rw [← hv]
    funext j
    fin_cases j <;> simp [S,w,T,Matrix.mulVec,dotProduct,Fin.sum_univ_two,ha,hb] <;> ring
  refine ⟨g,T,v,w,hg,le,?_,fun i => ⟨dv i,(hw i).1⟩,hv,wzero,size,fun i => (hw i).2,E⟩
  have gs : g ∣ S := by
    simp only [S,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left (div 0) _) (dvd_mul_of_dvd_left (div 1) _)
  exact full_step hd hdD high upper gs (v j) (w j) (u j) (size j) hj (congrFun E j)

-- Interval argument as in our capped branch (#404669).
private theorem bands {D t r v u M : ℤ} (hD : 0 < D) (ht : 0 ≤ t) (htD : t ≤ D)
    (hu : 0 ≤ u) (hd : M ∣ v) (small : |r| < M * D)
    (eq : D * v = t * u + r) : 0 ≤ v ∧ v < u + M := by
  obtain ⟨hl,hh⟩ := abs_lt.mp small
  have lo : -M < v := by
    apply Int.lt_of_mul_lt_mul_left _ hD.le
    linarith only [eq, hl, mul_nonneg ht hu]
  constructor
  · by_contra! h
    have := Int.le_of_dvd (by omega : 0 < -v) (dvd_neg.mpr hd)
    omega
  · apply Int.lt_of_mul_lt_mul_left _ hD.le
    linarith only [eq, hh, mul_le_mul_of_nonneg_right htD hu]

private theorem small_error {g D S T a M : ℤ} (hg : 0 < g)
    (hm : 0 < M) (small : D * |T| < g * S) (size : g * |a| ≤ M * D) :
    |T * a| < M * S := by
  apply Int.lt_of_mul_lt_mul_left _ hg.le
  rw [abs_mul]
  have h₁ := mul_le_mul_of_nonneg_right size (abs_nonneg T)
  have h₂ := mul_lt_mul_of_pos_left small hm
  linarith only [h₁,h₂]

private theorem at_end {S u v d D : ℤ} (hd : 0 < d)
    (high : d*(D-1) < S) (upper : S ≤ d*D) (hu : 0 < u ∧ u < D)
    (eq : S*v = d*D*u) : v = u := by
  have pos : 0 < S := lt_of_le_of_lt (mul_nonneg hd.le (by omega)) high
  have lower : S*u ≤ S*v := by rw [eq]; exact mul_le_mul_of_nonneg_right upper hu.1.le
  have higher : S*v < S*(u+1) := by
    have hu' : u ≤ D-1 := by omega
    have le := mul_le_mul_of_nonneg_right (show d*D-S ≤ d-1 by linarith only [high])
      hu.1.le
    have le' := mul_le_mul_of_nonneg_left hu' (show 0 ≤ d-1 by omega)
    linarith only [eq,le,le',high,show 1 ≤ D by omega]
  have := (mul_le_mul_iff_right₀ pos).mp lower
  have := Int.lt_of_mul_lt_mul_left higher pos.le
  omega


set_option maxHeartbeats 1100000 in
private theorem extract_vector (approx : ∀ D g S T : ℤ, 0 < g → g < D → 0 < S →
    ∃ t c : ℤ, 0 < t ∧
      ((t * g < D ∧ D * |t * T - c * S| < g * S) ∨ (t * g = D ∧ t * T = c * S))) {m k d D : ℕ}
    (X : Matrix (Fin m) (Fin k) ℤ) (u : Fin k → ℤ)
    (hd : 0 < (d:ℤ)) (hD : 1 < (D:ℤ))
    (hu : ∀ j, 0 < u j ∧ u j < D)
    (hs : ∀ i, 0 ≤ X.mulVec u i ∧ X.mulVec u i ≤ (d:ℤ) * D)
    (frac : ∃ i, ¬ (d:ℤ) ∣ X.mulVec u i)
    (h : Fin m) (high : (d:ℤ) * ((D:ℤ)-1) < X.mulVec u h)
    (dir : ∃ (g T : ℤ) (v w : Fin k → ℤ), 0 < g ∧ g ≤ D ∧ (g = D → X.mulVec u h ∣ T) ∧
      (∀ i, (d : ℤ) ∣ X.mulVec v i ∧ (d : ℤ) ∣ X.mulVec w i) ∧
      X.mulVec v h = (d : ℤ) * g ∧ X.mulVec w h = 0 ∧
      (∀ j, g * |w j| ≤ D) ∧ (∀ i, g * |X.mulVec w i| ≤ (d : ℤ) * D) ∧
      X.mulVec u h • v = ((d : ℤ) * g) • u + T • w) :
    ∃ v : Fin k → ℤ, v ≠ 0 ∧ (∀ j, 0 ≤ v j ∧ v j ≤ u j) ∧
      ∀ i, (d : ℤ) ∣ X.mulVec v i ∧ 0 ≤ X.mulVec v i ∧ X.mulVec v i < X.mulVec u i + d := by
  obtain ⟨g,T,v,w,hg,le,edge,dvw,vh,wh,sw,sx,eq⟩ := dir
  let S := X.mulVec u h
  have pos : 0 < S := lt_of_le_of_lt (mul_nonneg hd.le (by omega)) high
  obtain ⟨t,c,ht,choice⟩ : ∃ t c : ℤ, 0 < t ∧
      ((t*g < (D:ℤ) ∧ (D:ℤ)*|t*T-c*S| < g*S) ∨ (t*g = D ∧ t*T = c*S)) := by
    rcases le.eq_or_lt with he|hl
    · obtain ⟨l,hl⟩ := edge he
      exact ⟨1,l,by decide,Or.inr ⟨by simpa using he, by rw [one_mul,hl,mul_comm]⟩⟩
    · exact approx D g S T hg hl pos
  let z := t • v - c • w
  have dz (i : Fin m) : (d:ℤ) ∣ X.mulVec z i := by
    simp only [z,Matrix.mulVec_sub,Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact dvd_sub (dvd_mul_of_dvd_right (dvw i).1 _) (dvd_mul_of_dvd_right (dvw i).2 _)
  have nz : z ≠ 0 := by
    have e : X.mulVec z h = t*((d:ℤ)*g) := by
      simp only [z,Matrix.mulVec_sub,Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul,vh,wh,mul_zero,sub_zero]
    intro he
    have hh := mul_pos ht (mul_pos hd hg)
    rw [he, Matrix.mulVec_zero,Pi.zero_apply] at e
    exact hh.ne' e.symm
  have line : S • z = ((d:ℤ)*(t*g)) • u + (t*T-c*S) • w := by
    funext j
    have E := congrFun eq j
    change S * v j = (d:ℤ)*g*u j + T*w j at E
    simp only [z,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
    linear_combination t * E
  rcases choice with ⟨short,err⟩|⟨exactD,exactT⟩
  · have lo := mul_nonneg hd.le (mul_pos ht hg).le
    have up : (d:ℤ)*(t*g) ≤ S := le_trans
      (mul_le_mul_of_nonneg_left (show t*g ≤ (D:ℤ)-1 by omega) hd.le) high.le
    refine ⟨z,nz,?_,?_⟩
    · intro j
      have tiny := small_error hg (show (0:ℤ)<1 by decide) err
        (show g*|w j| ≤ 1*(D:ℤ) by simpa using sw j)
      have good := bands pos lo up (hu j).1.le (one_dvd (z j)) tiny
        (show S*z j = (d:ℤ)*(t*g)*u j + (t*T-c*S)*w j from congrFun line j)
      omega
    · intro i
      have er := small_error hg hd err (sx i)
      have row := congrArg (fun y => X.mulVec y i) line
      simp only [Matrix.mulVec_smul,Matrix.mulVec_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at row
      exact ⟨dz i,bands pos lo up (hs i).1 (dz i) er row⟩
  · rw [exactD,exactT,sub_self,zero_smul,add_zero] at line
    have he : z = u := by
      funext j
      exact at_end hd high (hs h).2 (hu j) (congrFun line j)
    obtain ⟨i,hi⟩ := frac
    rw [← he] at hi
    exact False.elim (hi (dz i))

-- Circular approximation with an exact alternative at the endpoint.
def H1 : Prop :=
  ∀ D g S T : ℤ, 0 < g → g < D → 0 < S →
    ∃ t c : ℤ, 0 < t ∧
      ((t * g < D ∧ D * |t * T - c * S| < g * S) ∨ (t * g = D ∧ t * T = c * S))

-- At least three columns and no bounded pair of directions through a high row.
def H2 : Prop :=
  ∀ (m k d D : ℕ) (X : Matrix (Fin m) (Fin k) ℤ) (u : Fin k → ℤ),
    3 ≤ m → 3 ≤ D → 3 ≤ k → k ≤ (2 * D + 1) ^ m → 2 ≤ d → d ≤ D →
    Function.Injective (fun j i => X i j) → (∀ i j, |X i j| ≤ (D : ℤ)) →
    (∀ g : Fin m → Fin m ⊕ Fin k, ∃ t : ℤ, |t| ≤ (D : ℤ) ∧
      |((Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) X).submatrix id g).det| =
        (d : ℤ) ^ (m - 1) * |t|) →
    (∀ j, 0 < u j ∧ u j < D) → (d : ℤ) ≤ ∑ j, u j →
    (∀ i, 0 ≤ X.mulVec u i ∧ X.mulVec u i ≤ (d : ℤ) * D) →
    (∃ i, ¬ (d : ℤ) ∣ X.mulVec u i) →
    (∃ i, (d : ℤ) * ((D : ℤ) - 1) < X.mulVec u i) →
    (∃ r q, X r q < 0 ∧ ((∃ i j, i ≠ r ∧ X i j < 0) ∨ ∃ p, (d : ℤ) < X r p - X r q)) →
    (∃ a : Fin k → ℤ, (∀ j, 0 ≤ a j ∧ a j ≤ u j) ∧ (∑ j, a j) < (d : ℤ) ∧
      (∀ i, 0 ≤ X.mulVec a i ∧ (X.mulVec a i < (d : ℤ) ∨ ∀ j, a j < u j → 0 ≤ X i j)) ∧
      ∀ j, a j < u j → ∃ i, X.mulVec a i + X i j < 0 ∨
        ((d : ℤ) ≤ X.mulVec a i + X i j ∧ ∃ q, a q < u q ∧ X i q < 0)) →
    (∀ h, (d : ℤ) * ((D : ℤ) - 1) < X.mulVec u h → ¬
      (∃ (g T : ℤ) (v w : Fin k → ℤ), 0 < g ∧ g ≤ D ∧ (g = D → X.mulVec u h ∣ T) ∧
      (∀ i, (d : ℤ) ∣ X.mulVec v i ∧ (d : ℤ) ∣ X.mulVec w i) ∧
      X.mulVec v h = (d : ℤ) * g ∧ X.mulVec w h = 0 ∧
      (∀ j, g * |w j| ≤ D) ∧ (∀ i, g * |X.mulVec w i| ≤ (d : ℤ) * D) ∧
      X.mulVec u h • v = ((d : ℤ) * g) • u + T • w)) →
    ∃ v : Fin k → ℤ, v ≠ 0 ∧ (∀ j, 0 ≤ v j ∧ v j ≤ u j) ∧
      ∀ i, (d : ℤ) ∣ X.mulVec v i ∧ 0 ≤ X.mulVec v i ∧ X.mulVec v i < X.mulVec u i + d

theorem main : H1 → H2 → OMA.R_g_ip_proximity_delta_minus_1_R3.H2 := by
  intro approx residual m k d D X u hm hD hk hk' hd hdD inj entry minors hu mass hs frac high neg block
  by_contra fail
  have absence : ∀ h, (d:ℤ)*((D:ℤ)-1) < X.mulVec u h → ¬
      (∃ (g T : ℤ) (v w : Fin k → ℤ), 0 < g ∧ g ≤ D ∧ (g = D → X.mulVec u h ∣ T) ∧
      (∀ i, (d : ℤ) ∣ X.mulVec v i ∧ (d : ℤ) ∣ X.mulVec w i) ∧
      X.mulVec v h = (d : ℤ) * g ∧ X.mulVec w h = 0 ∧
      (∀ j, g * |w j| ≤ D) ∧ (∀ i, g * |X.mulVec w i| ≤ (d : ℤ) * D) ∧
      X.mulVec u h • v = ((d : ℤ) * g) • u + T • w) :=
    fun h hh dir => fail (extract_vector approx X u (by omega) (by omega) hu hs frac h hh dir)
  have many : 3 ≤ k := by
    by_contra! h
    have eq : k = 2 := by omega
    subst k
    obtain ⟨i,hi⟩ := high
    exact absence i hi (plane X u i (by omega) (by omega) (by omega) entry minors hi (hs i).2)
  exact fail (residual m k d D X u hm hD many hk' hd hdD inj entry minors hu mass hs frac high neg block absence)
end OMA.R_g_ip_proximity_delta_minus_1_R3_H2_R1
