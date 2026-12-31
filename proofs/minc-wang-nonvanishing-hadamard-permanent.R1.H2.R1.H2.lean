import OMAReductions.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H2

open Matrix hiding IsHadamard
open Finset OMA.S_minc_wang_nonvanishing_hadamard_permanent

private theorem prod_pm_one {α : Type*} [DecidableEq α] (u : α → ℤ) (s : Finset α)
    (hu : ∀ j ∈ s, u j = 1 ∨ u j = -1) :
    (∏ j ∈ s, u j) = 1 ∨ (∏ j ∈ s, u j) = -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have ha1 : u a = 1 ∨ u a = -1 := hu a (mem_insert_self a s)
    have hs1 : (∏ j ∈ s, u j) = 1 ∨ (∏ j ∈ s, u j) = -1 :=
      ih (fun j hj => hu j (mem_insert_of_mem hj))
    rcases ha1 with h1 | h1 <;> rcases hs1 with h2 | h2 <;> simp [h1, h2]

private theorem four_dvd_sum_prod {α : Type*} [DecidableEq α] (u : α → ℤ) (s : Finset α)
    (hu : ∀ j ∈ s, u j = 1 ∨ u j = -1) :
    (4 : ℤ) ∣ (∑ j ∈ s, (1 - u j)) - (1 - ∏ j ∈ s, u j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hd1 : (4 : ℤ) ∣ (∑ j ∈ s, (1 - u j)) - (1 - ∏ j ∈ s, u j) :=
      ih (fun j hj => hu j (mem_insert_of_mem hj))
    have ha1 : u a = 1 ∨ u a = -1 := hu a (mem_insert_self a s)
    have hp1 : (∏ j ∈ s, u j) = 1 ∨ (∏ j ∈ s, u j) = -1 :=
      prod_pm_one u s (fun j hj => hu j (mem_insert_of_mem hj))
    have hd2 : (4 : ℤ) ∣ (1 - u a) * (1 - ∏ j ∈ s, u j) := by
      rcases ha1 with h1 | h1 <;> rcases hp1 with h2 | h2 <;> norm_num [h1, h2]
    have heq : (1 - u a + ∑ j ∈ s, (1 - u j)) - (1 - u a * ∏ j ∈ s, u j) =
        ((∑ j ∈ s, (1 - u j)) - (1 - ∏ j ∈ s, u j)) + (1 - u a) * (1 - ∏ j ∈ s, u j) := by
      ring
    rw [heq]
    exact dvd_add hd1 hd2

private theorem transpose_mul_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hn : (n : ℤ) ≠ 0)
    (hB : B * B.transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    B.transpose * B = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  let Bq : Matrix (Fin n) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hBq : Bq * Bq.transpose = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => (M i j : ℚ)) hB
    simpa [Bq, Matrix.mul_apply, Matrix.one_apply, apply_ite (Int.cast : ℤ → ℚ)] using hij
  have hinv : ((n : ℚ)⁻¹ • Bq) * Bq.transpose = 1 := by
    rw [Matrix.smul_mul, hBq, smul_smul, inv_mul_cancel₀ hnq, one_smul]
  have hcomm : Bq.transpose * ((n : ℚ)⁻¹ • Bq) = 1 := mul_eq_one_comm.mp hinv
  have hBtq : Bq.transpose * Bq = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    calc
      Bq.transpose * Bq = (n : ℚ) • ((n : ℚ)⁻¹ • (Bq.transpose * Bq)) := by
        rw [smul_smul, mul_inv_cancel₀ hnq, one_smul]
      _ = (n : ℚ) • (Bq.transpose * ((n : ℚ)⁻¹ • Bq)) := by rw [Matrix.mul_smul]
      _ = (n : ℚ) • 1 := by rw [hcomm]
  ext i j
  apply Int.cast_injective (α := ℚ)
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) hBtq
  simpa [Bq, Matrix.mul_apply, Matrix.one_apply, apply_ite (Int.cast : ℤ → ℚ)] using hij

theorem prove_h2 : OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1.H2 := by
  intro n k hk hn B z hB hr hc
  dsimp only
  let t : (Fin n → Bool) → (Fin n → ℤ) := fun x i => if x i then (-1 : ℤ) else 1
  let E : Finset (Fin n → Bool) := univ.filter (fun x : Fin n → Bool => t x z = 1 ∧ (∏ j, t x j) = 1)
  let g : (Fin n → Bool) → (Fin n → ℤ) := fun x i => (B *ᵥ t x) i / 4
  have hnz : (n : ℤ) ≠ 0 := by omega
  have hBtB : B.transpose * B = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) :=
    transpose_mul_self B hnz hB.2
  have ht_pm (x : Fin n → Bool) (j : Fin n) : t x j = 1 ∨ t x j = -1 := by
    cases x j <;> simp [t]
  have ht_sq (x : Fin n → Bool) (j : Fin n) : (t x j) ^ 2 = 1 := by
    cases x j <;> simp [t]
  have ht_inj {x y : Fin n → Bool} (hxy : t x = t y) : x = y := by
    ext j
    have hj := congrFun hxy j
    cases hx : x j <;> cases hy : y j <;> simp [t, hx, hy] at hj ⊢
  have hrow_dvd (i : Fin n) : (4 : ℤ) ∣ ∑ j, B i j := by
    have hdot : (∑ j, B i j) = ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) i z := by
      have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i z) hB.2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, hr] using e
    rw [hdot]
    by_cases hiz : i = z
    · subst hiz
      simp [hn]
    · simp [hiz]
  have hg_mul : ∀ x ∈ E, B *ᵥ t x = (4 : ℤ) • g x := by
    intro x hx
    have hxp : (∏ j, t x j) = 1 := (mem_filter.mp hx).2.2
    have htx_dvd : (4 : ℤ) ∣ ∑ j, (1 - t x j) := by
      have hd := four_dvd_sum_prod (t x) univ (fun j _ => ht_pm x j)
      simpa [hxp] using hd
    ext i
    have hpair_dvd : (4 : ℤ) ∣ ∑ j, (1 - B i j) * (1 - t x j) := by
      apply dvd_sum
      intro j _
      rcases hB.1 i j with hb1 | hb1 <;> rcases ht_pm x j with ht1 | ht1 <;> norm_num [hb1, ht1]
    have hdecomp : (B *ᵥ t x) i =
        (∑ j, (1 - B i j) * (1 - t x j)) - (∑ j, (1 - t x j)) + (∑ j, B i j) := by
      simp only [Matrix.mulVec, dotProduct, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    have hdvd_i : (4 : ℤ) ∣ (B *ᵥ t x) i := by
      rw [hdecomp]
      exact dvd_add (dvd_sub hpair_dvd htx_dvd) (hrow_dvd i)
    simp only [g, Pi.smul_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' hdvd_i).symm
  have hg_inj : Set.InjOn g ↑E := by
    intro x hx y hy hxy
    have hBx : B *ᵥ t x = (4 : ℤ) • g x := hg_mul x hx
    have hBy : B *ᵥ t y = (4 : ℤ) • g y := hg_mul y hy
    have hBxy : B *ᵥ t x = B *ᵥ t y := by rw [hBx, hBy, hxy]
    have hBt_xy : (B.transpose * B) *ᵥ t x = (B.transpose * B) *ᵥ t y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBxy]
    rw [hBtB, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at hBt_xy
    apply ht_inj
    ext j
    have hj := congrFun hBt_xy j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    exact mul_left_cancel₀ hnz hj
  refine ⟨g, hg_inj, hg_mul, ?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    have hxz : t x z = 1 := (mem_filter.mp hx).2.1
    have hBv : B *ᵥ t x = (4 : ℤ) • g x := hg_mul x hx
    have hBTg : ∀ j, (B.transpose *ᵥ g x) j = k * t x j := by
      intro j
      have h4 : (B.transpose *ᵥ ((4 : ℤ) • g x)) j = (B.transpose *ᵥ (B *ᵥ t x)) j := by
        rw [hBv]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBtB, Matrix.smul_mulVec, Matrix.one_mulVec] at h4
      simp only [Pi.smul_apply, smul_eq_mul] at h4
      rw [hn] at h4
      linarith
    have hsum : (∑ i, g x i) = k := by
      have hz_eq : (B.transpose *ᵥ g x) z = ∑ i, g x i := by
        simp [Matrix.mulVec, dotProduct, hc]
      have hz_val := hBTg z
      rw [hz_eq, hxz, mul_one] at hz_val
      exact hz_val
    have hsq : (∑ i, (g x i) ^ 2) = k ^ 2 := by
      have hdot := Matrix.dotProduct_transpose_mulVec B (t x) (g x)
      have hlhs : t x ⬝ᵥ (B.transpose *ᵥ g x) = 4 * k ^ 2 := by
        calc
          t x ⬝ᵥ (B.transpose *ᵥ g x) = ∑ j, t x j * (k * t x j) := by
            simp only [dotProduct]
            apply sum_congr rfl
            intro j _
            rw [hBTg j]
          _ = ∑ j : Fin n, k * (t x j) ^ 2 := by
            apply sum_congr rfl
            intro j _
            ring
          _ = ∑ _j : Fin n, k := by
            apply sum_congr rfl
            intro j _
            rw [ht_sq x j, mul_one]
          _ = (n : ℤ) * k := by simp
          _ = 4 * k ^ 2 := by rw [hn]; ring
      have hrhs : g x ⬝ᵥ (B *ᵥ t x) = 4 * ∑ i, (g x i) ^ 2 := by
        rw [hBv]
        calc
          g x ⬝ᵥ ((4 : ℤ) • g x) = ∑ i, g x i * (4 * g x i) := by
            simp [dotProduct]
          _ = ∑ i, 4 * (g x i) ^ 2 := by
            apply sum_congr rfl
            intro i _
            ring
          _ = 4 * ∑ i, (g x i) ^ 2 := by rw [← mul_sum]
      omega
    have hdvd : ∀ j, (2 * k) ∣ (B.transpose *ᵥ g x) j - k := by
      intro j
      rw [hBTg j]
      rcases ht_pm x j with h1 | h1
      · rw [h1]
        exact ⟨0, by ring⟩
      · rw [h1]
        exact ⟨-1, by ring⟩
    exact ⟨hsum, hsq, hdvd⟩
  · rintro ⟨hsum, hsq, hdvd⟩
    let w : Fin n → ℤ := B.transpose *ᵥ v
    have hw_sq_sum : (∑ j, (w j) ^ 2) = 4 * k ^ 3 := by
      have hdot := Matrix.dotProduct_transpose_mulVec B w v
      have hlhs : w ⬝ᵥ (B.transpose *ᵥ v) = ∑ j, (w j) ^ 2 := by
        change w ⬝ᵥ w = ∑ j, (w j) ^ 2
        simp only [dotProduct, sq]
      have hrhs : v ⬝ᵥ (B *ᵥ w) = 4 * k ^ 3 := by
        change v ⬝ᵥ (B *ᵥ (B.transpose *ᵥ v)) = 4 * k ^ 3
        rw [Matrix.mulVec_mulVec, hB.2, Matrix.smul_mulVec, Matrix.one_mulVec]
        calc
          v ⬝ᵥ ((n : ℤ) • v) = ∑ i, v i * ((n : ℤ) * v i) := by simp [dotProduct]
          _ = ∑ i, (n : ℤ) * (v i) ^ 2 := by
            apply sum_congr rfl
            intro i _
            ring
          _ = (n : ℤ) * ∑ i, (v i) ^ 2 := by rw [← mul_sum]
          _ = 4 * k ^ 3 := by rw [hn, hsq]; ring
      omega
    have hw_ge (j : Fin n) : k ^ 2 ≤ (w j) ^ 2 := by
      obtain ⟨q, hq⟩ := hdvd j
      have hodd : 1 ≤ (2 * q + 1) ^ 2 := by
        rcases show q ≤ -1 ∨ 0 ≤ q by omega with hq1 | hq1 <;> nlinarith
      have hwj : w j = k * (2 * q + 1) := by
        change (B.transpose *ᵥ v) j = k * (2 * q + 1)
        linarith
      rw [hwj]
      nlinarith
    have hw_eq (j : Fin n) : (w j) ^ 2 = k ^ 2 := by
      by_contra hne
      have hlt : k ^ 2 < (w j) ^ 2 := lt_of_le_of_ne (hw_ge j) (Ne.symm hne)
      have hsum_lt : (∑ _i : Fin n, k ^ 2) < ∑ i, (w i) ^ 2 :=
        sum_lt_sum (fun i _ => hw_ge i) ⟨j, mem_univ j, hlt⟩
      have hsum_k : (∑ _i : Fin n, k ^ 2) = 4 * k ^ 3 := by
        calc
          (∑ _i : Fin n, k ^ 2) = (n : ℤ) * k ^ 2 := by simp
          _ = 4 * k ^ 3 := by rw [hn]; ring
      omega
    have hw_pm (j : Fin n) : w j = k ∨ w j = -k :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hw_eq j)
    let x : Fin n → Bool := fun j => decide (w j = -k)
    have hw_tx (j : Fin n) : w j = k * t x j := by
      rcases hw_pm j with h1 | h1
      · simp [t, x, h1]
      · simp [t, x, h1]
    have hBv : B *ᵥ t x = (4 : ℤ) • v := by
      have hBw : B *ᵥ w = B *ᵥ (k • t x) := by
        congr 1
        ext j
        simp [Pi.smul_apply, hw_tx j]
      change B *ᵥ (B.transpose *ᵥ v) = B *ᵥ (k • t x) at hBw
      rw [Matrix.mulVec_mulVec, hB.2, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul] at hBw
      ext i
      have hi := congrFun hBw i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [hn] at hi
      have hk0 : k ≠ 0 := by omega
      have h4 : 4 * v i = (B *ᵥ t x) i := by
        apply mul_left_cancel₀ hk0
        linarith
      exact h4.symm
    have hgx : g x = v := by
      ext i
      have hi := congrFun hBv i
      simp only [g, Pi.smul_apply, smul_eq_mul] at hi ⊢
      omega
    have hxz : t x z = 1 := by
      have hwz : w z = k := by
        calc
          w z = ∑ i, B i z * v i := by simp [w, Matrix.mulVec, dotProduct]
          _ = ∑ i, v i := by simp [hc]
          _ = k := hsum
      have htz := hw_tx z
      rw [hwz] at htz
      nlinarith
    have hxp : (∏ j, t x j) = 1 := by
      have hsum_tx : (∑ j, t x j) = 4 * v z := by
        have hBz := congrFun hBv z
        simpa [Matrix.mulVec, dotProduct, hr] using hBz
      have hsum_sub : (∑ j, (1 - t x j)) = 4 * (k - v z) := by
        calc
          (∑ j, (1 - t x j)) = (∑ _j : Fin n, (1 : ℤ)) - ∑ j, t x j := by
            rw [sum_sub_distrib]
          _ = (n : ℤ) - 4 * v z := by simp [hsum_tx]
          _ = 4 * (k - v z) := by rw [hn]; ring
      have hd := four_dvd_sum_prod (t x) univ (fun j _ => ht_pm x j)
      rw [hsum_sub] at hd
      have hd_one : (4 : ℤ) ∣ 1 - ∏ j, t x j := by
        have hd4 : (4 : ℤ) ∣ 4 * (k - v z) := ⟨k - v z, rfl⟩
        have hsub := dvd_sub hd4 hd
        simpa using hsub
      rcases prod_pm_one (t x) univ (fun j _ => ht_pm x j) with hp1 | hp1
      · exact hp1
      · rw [hp1] at hd_one
        omega
    have hxE : x ∈ E := mem_filter.mpr ⟨mem_univ x, hxz, hxp⟩
    exact mem_image.mpr ⟨x, hxE, hgx⟩

end OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H2

theorem OMA.solution : OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1.H2 :=
  OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H2.prove_h2
