import OMAStatements.S_mo_185818_c2

namespace OMA.S_mo_185818_c2.Proof

open scoped BigOperators
open MvPolynomial

/-! ### Part 1: Elementary lower bound via `{1, ..., m}` -/

private lemma sum_Icc_one (m : ℕ) : ∑ x ∈ Finset.Icc 1 m, x = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp), ih]
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    omega

private lemma good_le_maxSize {n : ℕ} {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 n)
    (hgood : Good n A) : A.card ≤ maxSize n := by
  unfold maxSize
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hgood⟩)

private lemma lower_bound (n m : ℕ) (_hn : 2 ≤ n) (hm : m * (m + 1) / 2 < n) : m ≤ maxSize n := by
  have hm_le : m ≤ n := by
    have : m ≤ m * (m + 1) / 2 := by
      cases m with
      | zero => omega
      | succ k =>
        have h : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
        omega
    omega
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hm_le
  have hgood : Good n (Finset.Icc 1 m) := by
    intro S hS hne hdvd
    have hSsub : S ⊆ Finset.Icc 1 m := Finset.mem_powerset.mp hS
    obtain ⟨x, hx⟩ := hne
    have hx_pos : 1 ≤ x := (Finset.mem_Icc.mp (hSsub hx)).1
    have hsum_pos : 0 < ∑ y ∈ S, y := by
      have : x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      omega
    have hsum_lt : ∑ y ∈ S, y < n :=
      lt_of_le_of_lt (Finset.sum_le_sum_of_subset hSsub) (by rw [sum_Icc_one]; exact hm)
    exact absurd (Nat.le_of_dvd hsum_pos hdvd) (not_le.mpr hsum_lt)
  have hcard : (Finset.Icc 1 m).card = m := by simp
  rw [← hcard]
  exact good_le_maxSize hsub hgood

/-! ### Part 2: Elementary upper bound `maxSize n ≤ n / 2` -/

private lemma good_not_mem_self {n : ℕ} {A : Finset ℕ} (hgood : Good n A) : n ∉ A := by
  intro hn
  have := hgood {n} (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hn))
    (Finset.singleton_nonempty n)
  simp at this

private lemma good_pair_not_sum_eq {n a b : ℕ} {A : Finset ℕ} (hgood : Good n A)
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) : a + b ≠ n := by
  intro hsum
  have hsub : ({a, b} : Finset ℕ) ⊆ A := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact (Finset.mem_singleton.mp hx) ▸ hb
  have := hgood {a, b} (Finset.mem_powerset.mpr hsub) (Finset.insert_nonempty _ _)
  rw [Finset.sum_pair hne, hsum] at this
  exact this dvd_rfl

private lemma good_card_le_half {n : ℕ} {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 n)
    (hgood : Good n A) : A.card ≤ n / 2 := by
  let f : ℕ → ℕ := fun a => min a (n - a)
  have hmaps : Set.MapsTo f (A : Set ℕ) (Finset.Icc 1 (n / 2) : Set ℕ) := by
    intro a ha
    have ⟨ha1, han⟩ := Finset.mem_Icc.mp (hsub ha)
    have hane : a ≠ n := fun h => good_not_mem_self hgood (h ▸ ha)
    simp only [Finset.coe_Icc, Set.mem_Icc, f]
    omega
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro a ha b hb hab
    by_contra hne
    have ⟨ha1, han⟩ := Finset.mem_Icc.mp (hsub ha)
    have ⟨hb1, hbn⟩ := Finset.mem_Icc.mp (hsub hb)
    have hane : a ≠ n := fun h => good_not_mem_self hgood (h ▸ ha)
    have hbne : b ≠ n := fun h => good_not_mem_self hgood (h ▸ hb)
    have hsum : a + b = n := by
      simp only [f] at hab
      omega
    exact good_pair_not_sum_eq hgood ha hb hne hsum
  calc A.card ≤ (Finset.Icc 1 (n / 2)).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = n / 2 := by simp

private lemma upper_bound_half (n : ℕ) (_hn : 2 ≤ n) : maxSize n ≤ n / 2 := by
  unfold maxSize
  apply Finset.sup_le
  intro A hA
  exact good_card_le_half (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
    (Finset.mem_filter.mp hA).2

/-! ### Part 3: Prime bound `(maxSize p)^2 < 4 * p` via Combinatorial Nullstellensatz -/

private lemma det_monic_eval_eq_vandermonde {R : Type*} [CommRing R] {h : ℕ}
    (v : Fin h → R) (P : Fin h → Polynomial R)
    (hmon : ∀ j, (P j).Monic) (hdeg : ∀ j, (P j).natDegree = j.val) :
    (Matrix.of fun i j : Fin h => (P j).eval (v i)).det = (Matrix.vandermonde v).det := by
  have step : ∀ k : ℕ, k ≤ h →
      (Matrix.of fun i j : Fin h =>
        if j.val < k then (v i) ^ j.val else (P j).eval (v i)).det =
      (Matrix.of fun i j : Fin h => (P j).eval (v i)).det := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkh : k < h := hk
      rw [← ih (Nat.le_of_lt hkh)]
      let M : Matrix (Fin h) (Fin h) R := Matrix.of fun i j : Fin h =>
        if j.val < k then (v i) ^ j.val else (P j).eval (v i)
      let M' : Matrix (Fin h) (Fin h) R := Matrix.of fun i j : Fin h =>
        if j.val < k + 1 then (v i) ^ j.val else (P j).eval (v i)
      show M'.det = M.det
      let colK : Fin h := ⟨k, hkh⟩
      have hdecomp : ∀ i : Fin h,
          (P colK).eval (v i) = (v i) ^ k +
            ∑ r ∈ Finset.range k, (P colK).coeff r * (v i) ^ r := by
        intro i
        rw [Polynomial.eval_eq_sum_range, hdeg colK, Finset.sum_range_succ,
          show (P colK).coeff k = 1 from by
            have hk_eq : k = (P colK).natDegree := (hdeg colK).symm
            rw [hk_eq]; exact (hmon colK).leadingCoeff,
          one_mul, add_comm]
      -- Subtract one column at a time from M to reach M'
      have hsub_aux : ∀ (s : Finset (Fin k)),
          (M'.updateCol colK (fun i => (v i) ^ k +
            ∑ r ∈ s, (P colK).coeff r.val * (v i) ^ r.val)).det = M'.det := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          have : M'.updateCol colK (fun i => (v i) ^ k +
              ∑ r ∈ (∅ : Finset (Fin k)), (P colK).coeff r.val * (v i) ^ r.val) = M' := by
            ext i j
            by_cases hj : j = colK
            · subst hj; simp [M', colK]
            · simp [Matrix.updateCol_ne hj]
          rw [this]
        | @insert r s hr ihs =>
          let rFin : Fin h := ⟨r.val, lt_trans r.isLt hkh⟩
          have hrne : rFin ≠ colK := fun heq => (ne_of_lt r.isLt) (congrArg Fin.val heq)
          let N := M'.updateCol colK (fun i => (v i) ^ k +
            ∑ t ∈ s, (P colK).coeff t.val * (v i) ^ t.val)
          have hN_eq : M'.updateCol colK (fun i => (v i) ^ k +
              ∑ t ∈ insert r s, (P colK).coeff t.val * (v i) ^ t.val) =
              N.updateCol colK (fun i => N i colK + (P colK).coeff r.val • N i rFin) := by
            ext i j
            by_cases hj : j = colK
            · subst hj
              have hN_col : N i colK = (v i) ^ k + ∑ t ∈ s, (P colK).coeff t.val * (v i) ^ t.val := by
                change (M'.updateCol colK (fun i => (v i) ^ k + ∑ t ∈ s, (P colK).coeff t.val * (v i) ^ t.val)) i colK = _
                rw [Matrix.updateCol_self]
              have hN_r : N i rFin = (v i) ^ r.val := by
                have h1 : N i rFin = M' i rFin := Matrix.updateCol_ne hrne
                rw [h1]
                simp [M', rFin]
              simp only [Matrix.updateCol_self, hN_col, hN_r, smul_eq_mul, Finset.sum_insert hr]
              ring
            · simp [Matrix.updateCol_ne hj, N]
          rw [hN_eq, Matrix.det_updateCol_add_smul_self N hrne.symm ((P colK).coeff r.val), ihs]
      have hM_eq : M'.updateCol colK (fun i => (v i) ^ k +
          ∑ r ∈ (Finset.univ : Finset (Fin k)), (P colK).coeff r.val * (v i) ^ r.val) = M := by
        ext i j
        by_cases hj : j = colK
        · subst hj
          rw [Matrix.updateCol_self]
          change (v i) ^ k + ∑ r : Fin k, (P colK).coeff r.val * (v i) ^ r.val =
            if k < k then (v i) ^ k else (P colK).eval (v i)
          rw [if_neg (lt_irrefl k), hdecomp i]
          congr 1
          exact Finset.sum_bij (fun (r : Fin k) _ => r.val)
            (fun r _ => Finset.mem_range.mpr r.isLt)
            (fun r₁ _ r₂ _ h => Fin.ext h)
            (fun r hr => ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        · have hne : j.val ≠ k := fun heq => hj (Fin.ext heq)
          rw [Matrix.updateCol_ne hj]
          change (if j.val < k + 1 then (v i) ^ j.val else (P j).eval (v i)) =
            (if j.val < k then (v i) ^ j.val else (P j).eval (v i))
          by_cases hlt : j.val < k
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
      rw [← hM_eq, hsub_aux Finset.univ]
  have := step h le_rfl
  rw [← this]
  congr; ext i j
  simp [j.isLt]

private lemma det_descFactorial_eq_vandermonde {R : Type*} [CommRing R] [Nontrivial R] {h : ℕ} (a : Fin h → ℕ) :
    (Matrix.of fun i j : Fin h => ((a i).descFactorial j.val : R)).det =
      (Matrix.vandermonde (fun i : Fin h => (a i : R))).det := by
  let P : Fin h → Polynomial R :=
    fun j => ∏ r ∈ Finset.range j.val, (Polynomial.X - Polynomial.C (r : R))
  have hmon : ∀ j : Fin h, (P j).Monic :=
    fun j => Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hdeg : ∀ j : Fin h, (P j).natDegree = j.val := by
    intro j
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    have : ∀ r ∈ Finset.range j.val, (Polynomial.X - Polynomial.C (r : R)).natDegree = 1 :=
      fun r _ => Polynomial.natDegree_X_sub_C (r : R)
    rw [Finset.sum_congr rfl this]
    simp
  have h1 := det_monic_eval_eq_vandermonde (fun i : Fin h => (a i : R)) P hmon hdeg
  rw [← h1]
  congr; ext i j
  simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]

private lemma coeff_sum_X_pow_mul_factorial {R : Type*} [CommSemiring R] {h : ℕ} :
    ∀ (d : ℕ) (u : Fin h →₀ ℕ),
      u.degree = d →
      ((∑ i : Fin h, (X i : MvPolynomial (Fin h) R)) ^ d).coeff u *
        (∏ i : Fin h, ((u i).factorial : R)) = (d.factorial : R) := by
  intro d
  induction d with
  | zero =>
    intro u hu
    have hu0 : u = 0 := by
      ext i
      have hle : u i ≤ u.degree := by
        unfold Finsupp.degree
        by_cases hi : i ∈ u.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      rw [Finsupp.zero_apply]
      omega
    subst hu0
    simp
  | succ d ih =>
    intro u hu
    have hpow : (∑ i : Fin h, (X i : MvPolynomial (Fin h) R)) ^ (d + 1) =
        ∑ i : Fin h, (∑ j : Fin h, (X j : MvPolynomial (Fin h) R)) ^ d * X i := by
      rw [pow_succ, Finset.mul_sum]
    rw [hpow, coeff_sum]
    have hterm : ∀ i : Fin h,
        ((∑ j : Fin h, (X j : MvPolynomial (Fin h) R)) ^ d * X i).coeff u *
          (∏ j : Fin h, ((u j).factorial : R)) =
        (u i : R) * (d.factorial : R) := by
      intro i
      by_cases hi : u i = 0
      · have hzero : ((∑ j : Fin h, (X j : MvPolynomial (Fin h) R)) ^ d * X i).coeff u = 0 := by
          rw [coeff_mul_X']
          simp [hi]
        simp [hzero, hi]
      · have hle : Finsupp.single i 1 ≤ u := by
          intro j
          by_cases hji : j = i
          · subst hji; simp; omega
          · simp [Finsupp.single_eq_of_ne hji]
        let u' : Fin h →₀ ℕ := u - Finsupp.single i 1
        have hdeg' : u'.degree = d := by
          have : u' + Finsupp.single i 1 = u := tsub_add_cancel_of_le hle
          have h1 : (u' + Finsupp.single i 1).degree = u'.degree + (Finsupp.single i 1).degree :=
            map_add Finsupp.degree _ _
          rw [this, hu, Finsupp.degree_single] at h1
          omega
        have hcoeff : ((∑ j : Fin h, (X j : MvPolynomial (Fin h) R)) ^ d * X i).coeff u =
            ((∑ j : Fin h, (X j : MvPolynomial (Fin h) R)) ^ d).coeff u' := by
          rw [coeff_mul_X', if_pos (Finsupp.mem_support_iff.mpr hi)]
        have hfac : ∏ j : Fin h, ((u j).factorial : R) =
            (u i : R) * ∏ j : Fin h, ((u' j).factorial : R) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ (fun j => ((u' j).factorial : R)) (Finset.mem_univ i)]
          have herase : ∏ j ∈ Finset.univ.erase i, ((u j).factorial : R) =
              ∏ j ∈ Finset.univ.erase i, ((u' j).factorial : R) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [u', Finsupp.single_eq_of_ne hji]
          have hiu : u' i = u i - 1 := by simp [u']
          have hsplit : (u i).factorial = u i * (u' i).factorial := by
            rw [hiu]
            exact (Nat.mul_factorial_pred hi).symm
          rw [herase, hsplit, Nat.cast_mul, mul_assoc]
        rw [hcoeff, hfac, mul_left_comm, ih u' hdeg']
    rw [Finset.sum_mul]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum_u : ∑ i : Fin h, (u i : R) = ((d + 1 : ℕ) : R) := by
      have hnat : ∑ i : Fin h, u i = d + 1 := by
        rw [← hu, Finsupp.degree_eq_sum]
      rw [← Nat.cast_sum, hnat]
    rw [hsum_u, ← Nat.cast_mul, Nat.factorial_succ]

private lemma coeff_sum_X_pow_eq_zero_of_ne {R : Type*} [CommSemiring R] {h : ℕ}
    (d : ℕ) (u : Fin h →₀ ℕ) (hdeg : u.degree ≠ d) :
    ((∑ i : Fin h, (X i : MvPolynomial (Fin h) R)) ^ d).coeff u = 0 := by
  induction d generalizing u with
  | zero =>
    have hu0 : u ≠ 0 := fun h0 => hdeg (by simp [h0])
    simp [coeff_one, hu0.symm]
  | succ d ih =>
    have hpow : (∑ i : Fin h, (X i : MvPolynomial (Fin h) R)) ^ (d + 1) =
        ∑ i : Fin h, (∑ j : Fin h, (X j : MvPolynomial (Fin h) R)) ^ d * X i := by
      rw [pow_succ, Finset.mul_sum]
    rw [hpow, coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_mul_X']
    split_ifs with hmem
    · apply ih
      intro heq
      have hle : Finsupp.single i 1 ≤ u := by
        intro j
        by_cases hji : j = i
        · subst hji; simp; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        · simp [Finsupp.single_eq_of_ne hji]
      have h1 : (u - Finsupp.single i 1 + Finsupp.single i 1).degree =
          (u - Finsupp.single i 1).degree + (Finsupp.single i 1).degree :=
        map_add Finsupp.degree _ _
      rw [tsub_add_cancel_of_le hle, heq, Finsupp.degree_single] at h1
      exact hdeg h1
    · rfl

private lemma coeff_vand_mul_L_pow {R : Type*} [CommRing R] [Nontrivial R] {h : ℕ}
    (d : ℕ) (a : Fin h → ℕ)
    (hdeg : ∑ i : Fin h, a i = h * (h - 1) / 2 + d) :
    let V : MvPolynomial (Fin h) R :=
      (Matrix.vandermonde (fun i : Fin h => (X i : MvPolynomial (Fin h) R))).det
    let L : MvPolynomial (Fin h) R := ∑ i : Fin h, X i
    let t : Fin h →₀ ℕ := Finsupp.equivFunOnFinite.symm a
    (∏ i : Fin h, ((a i).factorial : R)) * (V * L ^ d).coeff t =
      (d.factorial : R) * (Matrix.vandermonde (fun i : Fin h => (a i : R))).det := by
  intro V L t
  have hsum_fin : ∑ i : Fin h, i.val = h * (h - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k)]
    exact Finset.sum_range_id h
  have hV_exp : V = ∑ σ : Equiv.Perm (Fin h),
      (((Equiv.Perm.sign σ : ℤ) : R)) • ∏ i : Fin h, (X i : MvPolynomial (Fin h) R) ^ (σ i).val := by
    change (Matrix.vandermonde (fun i : Fin h => (X i : MvPolynomial (Fin h) R))).det = _
    rw [← Matrix.det_transpose, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Units.smul_def]
    rw [← Int.cast_smul_eq_zsmul R]
  rw [hV_exp, Finset.sum_mul, coeff_sum, Finset.mul_sum]
  rw [← det_descFactorial_eq_vandermonde a, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  let e : Fin h →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (σ i).val)
  have hprod_eq : ∏ i : Fin h, (X i : MvPolynomial (Fin h) R) ^ (σ i).val = monomial e 1 := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (by simp)]
    rfl
  have hcoeff_term : ((((Equiv.Perm.sign σ : ℤ) : R) •
      ∏ i : Fin h, (X i : MvPolynomial (Fin h) R) ^ (σ i).val) * L ^ d).coeff t =
      ((Equiv.Perm.sign σ : ℤ) : R) * (if e ≤ t then (L ^ d).coeff (t - e) else 0) := by
    rw [smul_mul_assoc, coeff_smul, smul_eq_mul, hprod_eq]
    congr 1
    rw [coeff_monomial_mul']
    simp
  rw [hcoeff_term]
  have hrhs_eq : (d.factorial : R) *
      (Equiv.Perm.sign σ • ∏ i : Fin h, (Matrix.of fun i j : Fin h =>
        ((a i).descFactorial j.val : R)).transpose (σ i) i) =
      ((Equiv.Perm.sign σ : ℤ) : R) * ((d.factorial : R) * ∏ i : Fin h, ((a i).descFactorial (σ i).val : R)) := by
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    ring
  rw [hrhs_eq]
  have hlhs_eq : (∏ i : Fin h, ((a i).factorial : R)) *
      (((Equiv.Perm.sign σ : ℤ) : R) * (if e ≤ t then (L ^ d).coeff (t - e) else 0)) =
      ((Equiv.Perm.sign σ : ℤ) : R) * ((∏ i : Fin h, ((a i).factorial : R)) *
        (if e ≤ t then (L ^ d).coeff (t - e) else 0)) := by ring
  rw [hlhs_eq]
  congr 1
  by_cases hle : e ≤ t
  · rw [if_pos hle]
    have hle_i : ∀ i : Fin h, (σ i).val ≤ a i := fun i => by
      have := hle i; simpa [e, t] using this
    have hsum_σ : ∑ i : Fin h, (σ i).val = h * (h - 1) / 2 := by
      rw [Equiv.sum_comp σ (fun j : Fin h => j.val), Fin.sum_univ_eq_sum_range (fun k => k)]
      exact Finset.sum_range_id h
    have hdeg_te : (t - e).degree = d := by
      have heq : (t - e) + e = t := tsub_add_cancel_of_le hle
      have h1 : ((t - e) + e).degree = (t - e).degree + e.degree := map_add Finsupp.degree _ _
      rw [heq] at h1
      have ht_deg : t.degree = h * (h - 1) / 2 + d := by
        rw [← hdeg, Finsupp.degree_eq_sum]
        simp [t]
      have he_deg : e.degree = h * (h - 1) / 2 := by
        rw [← hsum_σ, Finsupp.degree_eq_sum]
        simp [e]
      omega
    have hfac_split : ∏ i : Fin h, ((a i).factorial : R) =
        (∏ i : Fin h, ((a i).descFactorial (σ i).val : R)) *
        (∏ i : Fin h, (((t - e) i).factorial : R)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have : (t - e) i = a i - (σ i).val := by simp [t, e]
      rw [this, ← Nat.cast_mul, Nat.descFactorial_eq_div (hle_i i),
          Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le _ _))]
    rw [hfac_split, mul_assoc, mul_comm (∏ i : Fin h, (((t - e) i).factorial : R)),
        coeff_sum_X_pow_mul_factorial d (t - e) hdeg_te, mul_comm]
  · rw [if_neg hle, mul_zero]
    have hex : ∃ i : Fin h, a i < (σ i).val := by
      by_contra hall
      push Not at hall
      apply hle
      intro i
      simpa [e, t] using hall i
    obtain ⟨i, hi⟩ := hex
    have hz : ((a i).descFactorial (σ i).val : R) = 0 := by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi, Nat.cast_zero]
    have hprod_z : ∏ j : Fin h, ((a j).descFactorial (σ j).val : R) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [hprod_z, mul_zero]

private lemma prod_sub_C_decomp {R : Type*} [CommRing R] [DecidableEq R] {h : ℕ}
    (L : MvPolynomial (Fin h) R) (hL : L.totalDegree ≤ 1) (S : Finset R) :
    ∃ Q : MvPolynomial (Fin h) R,
      (∏ s ∈ S, (L - C s)) = L ^ S.card + Q ∧
      (Q = 0 ∨ Q.totalDegree < S.card) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, Or.inl rfl⟩
  | @insert s S hs ih =>
    obtain ⟨Q, hQeq, hQdeg⟩ := ih
    refine ⟨Q * L - L ^ S.card * C s - Q * C s, ?_, ?_⟩
    · rw [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, hQeq, pow_succ]
      ring
    · right
      rw [Finset.card_insert_of_notMem hs]
      have hLpow : (L ^ S.card).totalDegree ≤ S.card := by
        calc (L ^ S.card).totalDegree ≤ S.card * L.totalDegree := totalDegree_pow L S.card
          _ ≤ S.card * 1 := Nat.mul_le_mul_left _ hL
          _ = S.card := mul_one _
      have h1 : (Q * L).totalDegree < S.card + 1 := by
        rcases hQdeg with rfl | hQlt
        · simp
        · calc (Q * L).totalDegree ≤ Q.totalDegree + L.totalDegree := totalDegree_mul Q L
            _ < S.card + 1 := by omega
      have h2 : (L ^ S.card * C s).totalDegree < S.card + 1 := by
        calc (L ^ S.card * C s).totalDegree ≤ (L ^ S.card).totalDegree + (C s).totalDegree :=
              totalDegree_mul _ _
          _ ≤ S.card + 0 := by rw [totalDegree_C]; omega
          _ < S.card + 1 := by omega
      have h3 : (Q * C s).totalDegree < S.card + 1 := by
        rcases hQdeg with rfl | hQlt
        · simp
        · calc (Q * C s).totalDegree ≤ Q.totalDegree + (C s).totalDegree := totalDegree_mul _ _
            _ = Q.totalDegree := by rw [totalDegree_C, add_zero]
            _ < S.card + 1 := by omega
      calc (Q * L - L ^ S.card * C s - Q * C s).totalDegree
          ≤ max (Q * L - L ^ S.card * C s).totalDegree (Q * C s).totalDegree := totalDegree_sub _ _
        _ ≤ max (max (Q * L).totalDegree (L ^ S.card * C s).totalDegree) (Q * C s).totalDegree :=
            max_le_max_right _ (totalDegree_sub _ _)
        _ < S.card + 1 := max_lt (max_lt h1 h2) h3

private lemma sum_greedy_eq {h w d : ℕ} (hd : d ≤ h * w) :
    ∑ i : Fin h, min w (d - i.val * w) = d := by
  induction h generalizing d with
  | zero =>
    simp at hd
    simp [hd]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_mul, Nat.sub_zero, Fin.val_succ]
    by_cases hdw : d ≤ w
    · rw [min_eq_right hdw]
      have hrest : ∑ i : Fin k, min w (d - (i.val + 1) * w) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have : d ≤ (i.val + 1) * w := le_trans hdw (Nat.le_mul_of_pos_left w (Nat.succ_pos _))
        simp [Nat.sub_eq_zero_of_le this]
      rw [hrest, add_zero]
    · push Not at hdw
      rw [min_eq_left hdw.le]
      have hrem : d - w ≤ k * w := by
        have : (k + 1) * w = w + k * w := by ring
        omega
      have hcongr : ∑ i : Fin k, min w (d - (i.val + 1) * w) =
          ∑ i : Fin k, min w ((d - w) - i.val * w) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        have : (i.val + 1) * w = w + i.val * w := by ring
        omega
      rw [hcongr, ih hrem]
      omega

private lemma prime_sq_bound (p : ℕ) (hp : p.Prime) : (maxSize p) ^ 2 < 4 * p := by
  have : Fact p.Prime := ⟨hp⟩
  suffices hgood_bd : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 p → Good p A → A.card ^ 2 < 4 * p by
    have hmax : maxSize p ^ 2 < 4 * p := by
      unfold maxSize
      have hne : ((Finset.Icc 1 p).powerset.filter (Good p)).Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
          fun S hS hne' => by
            have := Finset.mem_powerset.mp hS
            rw [Finset.subset_empty.mp this] at hne'
            exact absurd hne' Finset.not_nonempty_empty⟩⟩
      obtain ⟨A, hA, hAeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
      rw [hAeq]
      exact hgood_bd A (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
        (Finset.mem_filter.mp hA).2
    exact hmax
  intro A hsub hgood
  set m := A.card with hm_def
  by_cases hm2 : m ≤ 1
  · have := hp.two_le; nlinarith
  push Not at hm2
  have hA_sub : A ⊆ Finset.Icc 1 (p - 1) := by
    intro a ha
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp (hsub ha)
    have hne : a ≠ p := fun heq => good_not_mem_self hgood (heq ▸ ha)
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  have hm_lt_p : m < p := by
    calc m ≤ (Finset.Icc 1 (p - 1)).card := Finset.card_le_card hA_sub
      _ = p - 1 := by simp
      _ < p := Nat.sub_lt hp.pos Nat.one_pos
  have hinj_cast : Set.InjOn (fun x : ℕ => (x : ZMod p)) (A : Set ℕ) := by
    intro x hx y hy hxy
    have ⟨hx1, hx2⟩ := Finset.mem_Icc.mp (hA_sub hx)
    have ⟨hy1, hy2⟩ := Finset.mem_Icc.mp (hA_sub hy)
    have := (ZMod.natCast_eq_natCast_iff x y p).mp hxy
    have : x % p = y % p := this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  let AZ : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
  have hAZ_card : AZ.card = m := Finset.card_image_of_injOn hinj_cast
  set h := m / 2 with hh_def
  have hh_pos : 1 ≤ h := by omega
  have hh_le_m : h ≤ m := by omega
  let S : Finset (ZMod p) := (AZ.powersetCard h).image (fun B => ∑ x ∈ B, x)
  have h0_not_mem : (0 : ZMod p) ∉ S := by
    intro h0
    obtain ⟨B, hB, hBsum⟩ := Finset.mem_image.mp h0
    obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
    let B' : Finset ℕ := A.filter (fun x => (x : ZMod p) ∈ B)
    have hB'sub : B' ⊆ A := Finset.filter_subset _ _
    have hB'img : B'.image (fun x : ℕ => (x : ZMod p)) = B := by
      ext z
      simp only [Finset.mem_image, B', Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxB⟩, rfl⟩; exact hxB
      · intro hz
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp (hBsub hz)
        exact ⟨x, ⟨hxA, hz⟩, rfl⟩
    have hB'card : B'.card = h := by
      rw [← hBcard, ← hB'img]
      exact (Finset.card_image_of_injOn (hinj_cast.mono (by exact_mod_cast hB'sub))).symm
    have hB'ne : B'.Nonempty := Finset.card_pos.mp (by omega)
    have hdvd : p ∣ ∑ x ∈ B', x := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
      have : ∑ x ∈ B', (x : ZMod p) = ∑ z ∈ B, z := by
        rw [← hB'img]
        exact (Finset.sum_image (f := id) (g := fun x : ℕ => (x : ZMod p))
          (fun x hx y hy hxy => hinj_cast (hB'sub hx) (hB'sub hy) hxy)).symm
      rw [this, hBsum]
    exact hgood B' (Finset.mem_powerset.mpr hB'sub) hB'ne hdvd
  have hS_lt_p : S.card < p := by
    have hsub_compl : S ⊆ Finset.univ.erase (0 : ZMod p) := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun h0 => h0_not_mem (h0 ▸ hz), Finset.mem_univ _⟩
    calc S.card ≤ (Finset.univ.erase (0 : ZMod p)).card := Finset.card_le_card hsub_compl
      _ = p - 1 := by simp [ZMod.card p]
      _ < p := Nat.sub_lt hp.pos Nat.one_pos
  have hS_ge : h * (m - h) + 1 ≤ S.card := by
    by_contra hlt
    push Not at hlt
    set d := S.card with hd_def
    have hd_le : d ≤ h * (m - h) := by omega
    let b : Fin h → ℕ := fun i => min (m - h) (d - i.val * (m - h))
    let a : Fin h → ℕ := fun i => b i + (h - 1 - i.val)
    have hb_le : ∀ i : Fin h, b i ≤ m - h := fun i => Nat.min_le_left _ _
    have hb_anti : ∀ i j : Fin h, i < j → b j ≤ b i := by
      intro i j hij
      apply min_le_min_left
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hij.le) d
    have ha_lt_m : ∀ i : Fin h, a i < m := by
      intro i
      have h1 := hb_le i
      have h2 := i.isLt
      change b i + (h - 1 - i.val) < m
      omega
    have ha_strictAnti : ∀ i j : Fin h, i < j → a j < a i := by
      intro i j hij
      have h1 := hb_anti i j hij
      have h2 := j.isLt
      change b j + (h - 1 - j.val) < b i + (h - 1 - i.val)
      omega
    have hsum_b : ∑ i : Fin h, b i = d := sum_greedy_eq hd_le
    have hsum_tri : ∑ i : Fin h, (h - 1 - i.val) = h * (h - 1) / 2 := by
      have hrev : ∑ i : Fin h, (h - 1 - i.val) = ∑ i : Fin h, i.val :=
        Finset.sum_bij (fun i _ => ⟨h - 1 - i.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ heq => Fin.ext (by
            have hval := congrArg Fin.val heq
            have h1 := i₁.isLt; have h2 := i₂.isLt
            change h - 1 - i₁.val = h - 1 - i₂.val at hval
            omega))
          (fun j _ => ⟨⟨h - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by
            have h1 := j.isLt; change h - 1 - (h - 1 - j.val) = j.val; omega)⟩)
          (fun _ _ => rfl)
      rw [hrev, Fin.sum_univ_eq_sum_range (fun k => k)]
      exact Finset.sum_range_id h
    have hsum_a : ∑ i : Fin h, a i = h * (h - 1) / 2 + d := by
      simp only [a, Finset.sum_add_distrib, hsum_b, hsum_tri]
      omega
    have hsets_ex : ∀ i : Fin h, ∃ T : Finset (ZMod p), T ⊆ AZ ∧ T.card = a i + 1 := by
      intro i
      exact Finset.exists_subset_card_eq (by rw [hAZ_card]; exact ha_lt_m i)
    choose sets hsets_sub hsets_card using hsets_ex
    let V : MvPolynomial (Fin h) (ZMod p) :=
      (Matrix.vandermonde (fun i : Fin h => (X i : MvPolynomial (Fin h) (ZMod p)))).det
    let L : MvPolynomial (Fin h) (ZMod p) := ∑ i : Fin h, X i
    let f : MvPolynomial (Fin h) (ZMod p) := V * ∏ s ∈ S, (L - C s)
    let t : Fin h →₀ ℕ := Finsupp.equivFunOnFinite.symm a
    have ht_deg : t.degree = h * (h - 1) / 2 + d := by
      rw [← hsum_a, Finsupp.degree_eq_sum]
      simp [t]
    have hL_deg : L.totalDegree ≤ 1 := by
      apply le_trans (totalDegree_finsetSum _ _)
      apply Finset.sup_le
      intro i _
      exact (totalDegree_X (R := ZMod p) i).le
    have hV_deg : V.totalDegree ≤ h * (h - 1) / 2 := by
      change (Matrix.vandermonde (fun i : Fin h => (X i : MvPolynomial (Fin h) (ZMod p)))).det.totalDegree ≤ _
      rw [Matrix.det_vandermonde]
      calc (∏ i : Fin h, ∏ j ∈ Finset.Ioi i, (X j - X i : MvPolynomial (Fin h) (ZMod p))).totalDegree
          ≤ ∑ i : Fin h, (∏ j ∈ Finset.Ioi i, (X j - X i : MvPolynomial (Fin h) (ZMod p))).totalDegree :=
            totalDegree_finsetProd _ _
        _ ≤ ∑ i : Fin h, ∑ j ∈ Finset.Ioi i, (X j - X i : MvPolynomial (Fin h) (ZMod p)).totalDegree :=
            Finset.sum_le_sum fun i _ => totalDegree_finsetProd _ _
        _ ≤ ∑ i : Fin h, ∑ _j ∈ Finset.Ioi i, 1 := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro j _
            exact le_trans (totalDegree_sub _ _) (max_le (totalDegree_X j).le (totalDegree_X i).le)
        _ = ∑ i : Fin h, (h - 1 - i.val) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_const, smul_eq_mul, mul_one]
            exact Fin.card_Ioi i
        _ = h * (h - 1) / 2 := hsum_tri
    obtain ⟨Q, hQeq, hQdeg⟩ := prod_sub_C_decomp L hL_deg S
    have hVQ_zero : (V * Q).coeff t = 0 := by
      rcases hQdeg with rfl | hQlt
      · simp
      · apply coeff_eq_zero_of_totalDegree_lt
        calc (V * Q).totalDegree ≤ V.totalDegree + Q.totalDegree := totalDegree_mul V Q
          _ < h * (h - 1) / 2 + d := by omega
          _ = t.degree := ht_deg.symm
    have hf_coeff : f.coeff t = (V * L ^ d).coeff t := by
      change (V * ∏ s ∈ S, (L - C s)).coeff t = _
      rw [hQeq, mul_add, coeff_add, hVQ_zero, add_zero]
    have hcoeff_ne : f.coeff t ≠ 0 := by
      rw [hf_coeff]
      intro hzero
      have hmul := coeff_vand_mul_L_pow (R := ZMod p) d a hsum_a
      change (∏ i : Fin h, ((a i).factorial : ZMod p)) * (V * L ^ d).coeff t =
        (d.factorial : ZMod p) * (Matrix.vandermonde (fun i : Fin h => (a i : ZMod p))).det at hmul
      rw [hzero, mul_zero] at hmul
      have hfac_ne : (d.factorial : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hdvd => absurd (Nat.le_of_lt hS_lt_p) (not_le.mpr (by
          have := (hp.dvd_factorial.mp hdvd); omega))
      have hvand_ne : (Matrix.vandermonde (fun i : Fin h => (a i : ZMod p))).det ≠ 0 := by
        rw [Matrix.det_vandermonde]
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        have hij : i < j := Finset.mem_Ioi.mp hj
        have hlt_a : a j < a i := ha_strictAnti i j hij
        have hlt_p : a i < p := lt_trans (ha_lt_m i) hm_lt_p
        intro hsub0
        have heq_z : (a j : ZMod p) = (a i : ZMod p) := sub_eq_zero.mp hsub0
        have hmod : a j % p = a i % p := (ZMod.natCast_eq_natCast_iff (a j) (a i) p).mp heq_z
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt_p] at hmod
        omega
      exact mul_ne_zero hfac_ne hvand_ne hmul.symm
    have hf_deg : f.totalDegree = t.degree := by
      apply le_antisymm
      · calc f.totalDegree ≤ V.totalDegree + (∏ s ∈ S, (L - C s)).totalDegree := totalDegree_mul _ _
          _ ≤ h * (h - 1) / 2 + ∑ s ∈ S, (L - C s).totalDegree :=
              Nat.add_le_add hV_deg (totalDegree_finsetProd _ _)
          _ ≤ h * (h - 1) / 2 + ∑ _s ∈ S, 1 := by
              apply Nat.add_le_add_left
              apply Finset.sum_le_sum; intro s _
              exact le_trans (totalDegree_sub_C_le _ _) hL_deg
          _ = t.degree := by rw [Finset.sum_const, smul_eq_mul, mul_one, ht_deg]
      · exact le_totalDegree (mem_support_iff.mpr hcoeff_ne)
    obtain ⟨x, hx_mem, hx_ne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero f t hcoeff_ne hf_deg
      sets (fun i => by rw [hsets_card i]; simp [t])
    apply hx_ne
    change eval x (V * ∏ s ∈ S, (L - C s)) = 0
    rw [map_mul]
    by_cases hinj : Function.Injective x
    · have hsum_mem : eval x L ∈ S := by
        apply Finset.mem_image.mpr
        refine ⟨Finset.univ.image x, ?_, ?_⟩
        · apply Finset.mem_powersetCard.mpr
          refine ⟨?_, ?_⟩
          · intro z hz
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
            exact hsets_sub i (hx_mem i)
          · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        · rw [Finset.sum_image (fun i _ j _ heq => hinj heq)]
          simp [L]
      have hprod_zero : eval x (∏ s ∈ S, (L - C s)) = 0 := by
        rw [map_prod]
        apply Finset.prod_eq_zero hsum_mem
        simp
      rw [hprod_zero, mul_zero]
    · unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj
      have hV_zero : eval x V = 0 := by
        change eval x (Matrix.vandermonde (fun k : Fin h => (X k : MvPolynomial (Fin h) (ZMod p)))).det = 0
        rw [Matrix.det_vandermonde, map_prod]
        rcases lt_or_gt_of_ne hij_ne with hlt' | hgt'
        · apply Finset.prod_eq_zero (Finset.mem_univ i)
          rw [map_prod]
          apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt')
          simp [hij_eq]
        · apply Finset.prod_eq_zero (Finset.mem_univ j)
          rw [map_prod]
          apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt')
          simp [hij_eq]
      rw [hV_zero, zero_mul]
  have hh_bd : h * (m - h) ≤ p - 2 := by omega
  have hp2 := hp.two_le
  rcases Nat.even_or_odd' m with ⟨k, hmk | hmk⟩
  · have hh_eq : h = k := by omega
    rw [hmk, hh_eq] at hh_bd
    have hsub_k : 2 * k - k = k := by omega
    rw [hsub_k] at hh_bd
    have hk_p : k * k + 2 ≤ p := by omega
    rw [hmk]
    nlinarith
  · have hh_eq : h = k := by omega
    rw [hmk, hh_eq] at hh_bd
    have hsub_k : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub_k] at hh_bd
    have hk_p : k * (k + 1) + 2 ≤ p := by omega
    rw [hmk]
    nlinarith

/-! ### Part 4: Exact values for `2 ≤ n ≤ 9` -/

private lemma witness_6 : maxSize 6 = 3 := by
  apply le_antisymm (by simpa using upper_bound_half 6 (by norm_num))
  have hsub : ({1, 3, 4} : Finset ℕ) ⊆ Finset.Icc 1 6 := by decide
  have hgood : Good 6 {1, 3, 4} := by decide
  have hcard : ({1, 3, 4} : Finset ℕ).card = 3 := by decide
  rw [← hcard]
  exact good_le_maxSize hsub hgood

private lemma witness_9 : maxSize 9 = 4 := by
  apply le_antisymm (by simpa using upper_bound_half 9 (by norm_num))
  have hsub : ({1, 3, 4, 7} : Finset ℕ) ⊆ Finset.Icc 1 9 := by decide
  have hgood : Good 9 {1, 3, 4, 7} := by decide
  have hcard : ({1, 3, 4, 7} : Finset ℕ).card = 4 := by decide
  rw [← hcard]
  exact good_le_maxSize hsub hgood

private lemma witness_8 : maxSize 8 = 3 := by
  apply le_antisymm
  · unfold maxSize
    apply Finset.sup_le
    intro A hA
    have hsub : A ⊆ Finset.Icc 1 8 := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hgood : Good 8 A := (Finset.mem_filter.mp hA).2
    have hle4 : A.card ≤ 4 := good_card_le_half hsub hgood
    by_contra hgt3
    have hcard4 : A.card = 4 := by omega
    have h8 : 8 ∉ A := good_not_mem_self hgood
    have hp17 : ¬ (1 ∈ A ∧ 7 ∈ A) := fun ⟨h1, h7⟩ =>
      good_pair_not_sum_eq hgood h1 h7 (by norm_num) (by norm_num)
    have hp26 : ¬ (2 ∈ A ∧ 6 ∈ A) := fun ⟨h2, h6⟩ =>
      good_pair_not_sum_eq hgood h2 h6 (by norm_num) (by norm_num)
    have hp35 : ¬ (3 ∈ A ∧ 5 ∈ A) := fun ⟨h3, h5⟩ =>
      good_pair_not_sum_eq hgood h3 h5 (by norm_num) (by norm_num)
    have hA_sub7 : A ⊆ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by
      intro x hx
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp (hsub hx)
      have hne : x ≠ 8 := fun h => h8 (h ▸ hx)
      have hcases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have pair_card : ∀ a b : ℕ, a ≠ b → ¬ (a ∈ A ∧ b ∈ A) →
        (A.filter (fun x => x = a ∨ x = b)).card ≤ 1 := by
      intro a b hab hnot
      by_contra hgt1
      have h2 : (A.filter (fun x => x = a ∨ x = b)).card ≤ 2 := by
        calc (A.filter (fun x => x = a ∨ x = b)).card
            ≤ ({a, b} : Finset ℕ).card := Finset.card_le_card (fun x hx => by
              rcases (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp)
          _ = 2 := Finset.card_pair hab
      have heq : A.filter (fun x => x = a ∨ x = b) = {a, b} :=
        Finset.eq_of_subset_of_card_le
          (fun x hx => by rcases (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp)
          (by rw [Finset.card_pair hab]; omega)
      have ha : a ∈ A := (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_self a {b})).1
      have hb : b ∈ A := (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
      exact hnot ⟨ha, hb⟩
    let A1 := A.filter (fun x => x = 1 ∨ x = 7)
    let A2 := A.filter (fun x => x = 2 ∨ x = 6)
    let A3 := A.filter (fun x => x = 3 ∨ x = 5)
    let A4 := A.filter (fun x => x = 4)
    have hle1 : A1.card ≤ 1 := pair_card 1 7 (by norm_num) hp17
    have hle2 : A2.card ≤ 1 := pair_card 2 6 (by norm_num) hp26
    have hle3 : A3.card ≤ 1 := pair_card 3 5 (by norm_num) hp35
    have hle4' : A4.card ≤ 1 :=
      (Finset.card_le_card (fun x hx => by rw [Finset.mem_singleton]; exact (Finset.mem_filter.mp hx).2)).trans_eq
        (Finset.card_singleton 4)
    have hU : A = A1 ∪ A2 ∪ A3 ∪ A4 := by
      ext x
      constructor
      · intro hx
        have h7 := hA_sub7 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at h7
        rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Or.inr rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Or.inr rfl⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, Or.inr rfl⟩)))
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_union.mp hx with hx | hx
            · exact (Finset.mem_filter.mp hx).1
            · exact (Finset.mem_filter.mp hx).1
          · exact (Finset.mem_filter.mp hx).1
        · exact (Finset.mem_filter.mp hx).1
    have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases (Finset.mem_filter.mp h1).2 with rfl | rfl <;>
        rcases (Finset.mem_filter.mp h2).2 with h | h <;> omega
    have hd123 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases (Finset.mem_filter.mp h1).2 with rfl | rfl <;>
          rcases (Finset.mem_filter.mp h2).2 with h | h <;> omega
      · rcases (Finset.mem_filter.mp h1).2 with rfl | rfl <;>
          rcases (Finset.mem_filter.mp h2).2 with h | h <;> omega
    have hd1234 : Disjoint (A1 ∪ A2 ∪ A3) A4 := Finset.disjoint_left.mpr fun x h1 h2 => by
      have hx4 : x = 4 := (Finset.mem_filter.mp h2).2
      subst hx4
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases (Finset.mem_filter.mp h1).2 with h | h <;> omega
        · rcases (Finset.mem_filter.mp h1).2 with h | h <;> omega
      · rcases (Finset.mem_filter.mp h1).2 with h | h <;> omega
    have hsum_card : A1.card + A2.card + A3.card + A4.card = 4 := by
      have := congrArg Finset.card hU
      rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
          Finset.card_union_of_disjoint hd12, hcard4] at this
      exact this.symm
    have m1 : 1 ∈ A ∨ 7 ∈ A := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show A1.card = 1 by omega)
      have hm := Finset.mem_filter.mp (hx ▸ Finset.mem_singleton_self x)
      rcases hm.2 with rfl | rfl
      · exact Or.inl hm.1
      · exact Or.inr hm.1
    have m2 : 2 ∈ A ∨ 6 ∈ A := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show A2.card = 1 by omega)
      have hm := Finset.mem_filter.mp (hx ▸ Finset.mem_singleton_self x)
      rcases hm.2 with rfl | rfl
      · exact Or.inl hm.1
      · exact Or.inr hm.1
    have m3 : 3 ∈ A ∨ 5 ∈ A := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show A3.card = 1 by omega)
      have hm := Finset.mem_filter.mp (hx ▸ Finset.mem_singleton_self x)
      rcases hm.2 with rfl | rfl
      · exact Or.inl hm.1
      · exact Or.inr hm.1
    have m4 : 4 ∈ A := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show A4.card = 1 by omega)
      have hm := Finset.mem_filter.mp (hx ▸ Finset.mem_singleton_self x)
      exact hm.2 ▸ hm.1
    have bad3 : ∀ a b c : ℕ, a ∈ A → b ∈ A → c ∈ A → a ≠ b → a ≠ c → b ≠ c →
        8 ∣ a + b + c → False := by
      intro a b c ha hb hc hab hac hbc hdvd
      have hs : ({a, b, c} : Finset ℕ) ⊆ A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hb
          · exact (Finset.mem_singleton.mp hx) ▸ hc
      have := hgood {a, b, c} (Finset.mem_powerset.mpr hs) (Finset.insert_nonempty _ _)
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc] at this
      exact this hdvd
    have bad4 : ∀ a b c d : ℕ, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → 8 ∣ a + b + c + d → False := by
      intro a b c d ha hb hc hd hab hac had hbc hbd hcd hdvd
      have hs : ({a, b, c, d} : Finset ℕ) ⊆ A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hb
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hc
            · exact (Finset.mem_singleton.mp hx) ▸ hd
      have := hgood {a, b, c, d} (Finset.mem_powerset.mpr hs) (Finset.insert_nonempty _ _)
      rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd] at this
      have heq : a + (b + (c + d)) = a + b + c + d := by omega
      rw [heq] at this
      exact this hdvd
    rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;> rcases m3 with h3 | h3
    · exact bad3 1 3 4 h1 h3 m4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact bad3 1 2 5 h1 h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact bad3 1 3 4 h1 h3 m4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact bad4 1 4 5 6 h1 m4 h3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact bad4 2 3 4 7 h2 h3 m4 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact bad3 4 5 7 m4 h3 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact bad3 3 6 7 h3 h2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact bad3 4 5 7 m4 h3 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_bound 8 3 (by norm_num) (by norm_num)

end OMA.S_mo_185818_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_185818_c2.main := by
  refine ⟨OMA.S_mo_185818_c2.Proof.lower_bound,
          OMA.S_mo_185818_c2.Proof.upper_bound_half,
          OMA.S_mo_185818_c2.Proof.prime_sq_bound, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_antisymm (by simpa using OMA.S_mo_185818_c2.Proof.upper_bound_half 2 (by norm_num))
      (OMA.S_mo_185818_c2.Proof.lower_bound 2 1 (by norm_num) (by norm_num))
  · exact le_antisymm (by simpa using OMA.S_mo_185818_c2.Proof.upper_bound_half 3 (by norm_num))
      (OMA.S_mo_185818_c2.Proof.lower_bound 3 1 (by norm_num) (by norm_num))
  · exact le_antisymm (by simpa using OMA.S_mo_185818_c2.Proof.upper_bound_half 4 (by norm_num))
      (OMA.S_mo_185818_c2.Proof.lower_bound 4 2 (by norm_num) (by norm_num))
  · exact le_antisymm (by simpa using OMA.S_mo_185818_c2.Proof.upper_bound_half 5 (by norm_num))
      (OMA.S_mo_185818_c2.Proof.lower_bound 5 2 (by norm_num) (by norm_num))
  · exact OMA.S_mo_185818_c2.Proof.witness_6
  · exact le_antisymm (by simpa using OMA.S_mo_185818_c2.Proof.upper_bound_half 7 (by norm_num))
      (OMA.S_mo_185818_c2.Proof.lower_bound 7 3 (by norm_num) (by norm_num))
  · exact OMA.S_mo_185818_c2.Proof.witness_8
  · exact OMA.S_mo_185818_c2.Proof.witness_9
