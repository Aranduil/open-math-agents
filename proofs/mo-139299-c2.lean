import OMAStatements.S_mo_139299_c2

open OMA.S_mo_139299_c2

namespace OMA.P_mo_139299_c2

/-! ### Helper lemmas for `exps` and `hPoly` -/

private lemma hPoly_nonneg_of_nonneg (n m : ℕ) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k) :
    hPoly n m x ≤ hPoly n m (fun k => |x k|) := by
  refine Finset.sum_le_sum fun α _ => ?_
  apply Finset.prod_le_prod
  · exact fun _ _ => pow_nonneg (hx _) _
  · intro k _; exact pow_le_pow_left₀ (hx k) (le_abs_self _) _

private lemma hPoly_le_abs (n m : ℕ) (x : Fin n → ℝ) :
    hPoly n m x ≤ hPoly n m (fun k => |x k|) := by
  unfold hPoly
  refine Finset.sum_le_sum fun α _ => ?_
  calc ∏ k : Fin n, (x k) ^ (α k)
      ≤ |∏ k : Fin n, (x k) ^ (α k)| := le_abs_self _
    _ = ∏ k : Fin n, |(x k) ^ (α k)| := Finset.abs_prod _ _
    _ = ∏ k : Fin n, |x k| ^ (α k) := by
        refine Finset.prod_congr rfl fun k _ => abs_pow (x k) (α k)

private lemma hPoly_const (n m : ℕ) (c : ℝ) :
    hPoly n m (fun _ => c) = ((exps n m).card : ℝ) * c ^ m := by
  unfold hPoly
  have hterm : ∀ α ∈ exps n m, (∏ k : Fin n, c ^ (α k)) = c ^ m := by
    intro α hα
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ k : Fin n, α k = m := (Finset.mem_filter.mp hα).2
    rw [hsum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma card_exps_eq_choose (n m : ℕ) (_hn : 1 ≤ n) :
    (exps n m).card = (n + m - 1).choose m := by
  -- Bijection with Sym (Fin n) m via multiplicity count
  have hcard_sym : Fintype.card (Sym (Fin n) m) = (n + m - 1).choose m := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [← hcard_sym]
  classical
  have hbij : (exps n m).card = (Finset.univ : Finset (Sym (Fin n) m)).card := by
    refine Finset.card_bij
      (fun α hα => ⟨Multiset.bind Finset.univ.val (fun k => Multiset.replicate (α k) k), by
        have hsum : ∑ k : Fin n, α k = m := (Finset.mem_filter.mp hα).2
        have hc : (Multiset.bind Finset.univ.val (fun k : Fin n => Multiset.replicate (α k) k)).card =
            ∑ k : Fin n, α k := by simp [Multiset.card_bind, Finset.sum_eq_multiset_sum]
        rw [hc, hsum]⟩)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_
    · intro α₁ _ α₂ _ heq
      ext k
      have hm := congrArg (fun s : Sym (Fin n) m => s.1.count k) heq
      have hcnt : ∀ α : Fin n → ℕ,
          (Multiset.bind Finset.univ.val (fun x : Fin n => Multiset.replicate (α x) x)).count k = α k := by
        intro α
        calc (Multiset.bind Finset.univ.val (fun x : Fin n => Multiset.replicate (α x) x)).count k
            = ∑ x : Fin n, (Multiset.replicate (α x) x).count k := by
                simp [Multiset.count_bind, Finset.sum_eq_multiset_sum]
          _ = ∑ x : Fin n, if x = k then α x else 0 := by
                refine Finset.sum_congr rfl fun x _ => by simp [Multiset.count_replicate]
          _ = α k := by simp
      simpa only [hcnt] using hm
    · intro s _
      let α : Fin n → ℕ := fun k => s.1.count k
      have hsum : ∑ k : Fin n, α k = m := by
        have h1 : (∑ k : Fin n, s.1.count k) = s.1.card := by
          rw [← Multiset.toFinset_sum_count_eq s.1]
          symm
          exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
            simpa [Multiset.mem_toFinset] using hk
        rw [show (∑ k : Fin n, α k) = ∑ k : Fin n, s.1.count k from rfl, h1, s.2]
      refine ⟨α, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, hsum⟩
        rw [Finset.mem_range]
        have hle : α k ≤ ∑ j : Fin n, α j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        omega
      · apply Subtype.ext
        apply Multiset.ext.mpr
        intro k
        have hcnt : (Multiset.bind Finset.univ.val (fun x : Fin n => Multiset.replicate (α x) x)).count k = α k := by
          calc (Multiset.bind Finset.univ.val (fun x : Fin n => Multiset.replicate (α x) x)).count k
              = ∑ x : Fin n, (Multiset.replicate (α x) x).count k := by
                  simp [Multiset.count_bind, Finset.sum_eq_multiset_sum]
            _ = ∑ x : Fin n, if x = k then α x else 0 := by
                  refine Finset.sum_congr rfl fun x _ => by simp [Multiset.count_replicate]
            _ = α k := by simp
        exact hcnt
  simpa using hbij

private lemma hPoly_e0 (n m : ℕ) (hn : 1 ≤ n) :
    hPoly n m (fun k : Fin n => if k.val = 0 then (1 : ℝ) else 0) = 1 := by
  let k0 : Fin n := ⟨0, by omega⟩
  let α0 : Fin n → ℕ := fun k => if k = k0 then m else 0
  have hmem : α0 ∈ exps n m := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
    · rw [Finset.mem_range]; simp only [α0]; split_ifs <;> omega
    · simp [α0]
  unfold hPoly
  rw [Finset.sum_eq_single α0]
  · refine Finset.prod_eq_one fun k _ => ?_
    by_cases hk : k = k0
    · subst hk; simp [α0, k0]
    · simp [α0, hk]
  · intro α hα hne
    have hex : ∃ k : Fin n, k ≠ k0 ∧ α k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext k
      by_cases hk : k = k0
      · subst hk
        have hsum : ∑ j : Fin n, α j = m := (Finset.mem_filter.mp hα).2
        have : ∑ j : Fin n, α j = α k0 :=
          Finset.sum_eq_single k0 (fun j _ hj => hall j hj) (by simp)
        simp [α0, ← this, hsum]
      · simp [α0, hk, hall k hk]
    rcases hex with ⟨k, hk, hαk⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [hk0, hαk]
  · intro h; exact (h hmem).elim

private lemma hPoly_zero_deg (n : ℕ) (x : Fin n → ℝ) : hPoly n 0 x = 1 := by
  unfold hPoly
  have heq : exps n 0 = {fun _ => 0} := by
    ext α
    simp only [exps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, _⟩; ext k; have := h1 k; exact Nat.lt_one_iff.mp this
    · rintro rfl; exact ⟨fun _ => by norm_num, by simp⟩
  rw [heq]; simp

private lemma hPoly_two_vars (m : ℕ) (x y : ℝ) :
    hPoly 2 m ![x, y] = ∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i) := by
  unfold hPoly
  refine Finset.sum_bij (fun α _ => α 0) ?_ ?_ ?_ ?_
  · intro α hα
    rw [Finset.mem_range]
    have hsum : α 0 + α 1 = m := by simpa [Fin.sum_univ_two] using (Finset.mem_filter.mp hα).2
    omega
  · intro α₁ h₁ α₂ h₂ heq
    have hs1 : α₁ 0 + α₁ 1 = m := by simpa [Fin.sum_univ_two] using (Finset.mem_filter.mp h₁).2
    have hs2 : α₂ 0 + α₂ 1 = m := by simpa [Fin.sum_univ_two] using (Finset.mem_filter.mp h₂).2
    ext k; fin_cases k
    · exact heq
    · change α₁ 1 = α₂ 1; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨![i, m - i], ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
    · fin_cases k <;> (rw [Finset.mem_range]; dsimp; omega)
    · simp [Fin.sum_univ_two]; omega
  · intro α hα
    have hsum : α 0 + α 1 = m := by simpa [Fin.sum_univ_two] using (Finset.mem_filter.mp hα).2
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show α 1 = m - α 0 by omega]

/-! ### Newton–Girard formulas for `hPoly` of degrees `1, 2, 3, 4` -/

private lemma hPoly_one_eq (n : ℕ) (x : Fin n → ℝ) :
    hPoly n 1 x = ∑ k : Fin n, x k := by
  unfold hPoly
  have heq : exps n 1 = Finset.univ.image (fun k : Fin n => fun j : Fin n => if j = k then 1 else 0) := by
    ext α
    simp only [exps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hsum⟩
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : Fin n, α k ≠ 0)
      refine ⟨k, funext fun j => ?_⟩
      by_cases hj : j = k
      · subst hj
        have hle : α j ≤ 1 := by
          rw [← hsum]; exact Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp; omega
      · simp [hj]
        by_contra hnz
        have hle2 : α j + α k ≤ ∑ l : Fin n, α l := by
          have := Finset.sum_le_sum_of_subset (s := {j, k}) (t := Finset.univ)
            (f := α) (Finset.subset_univ _)
          rwa [Finset.sum_pair hj] at this
        omega
    · rintro ⟨k, rfl⟩
      refine ⟨fun j => by dsimp; split_ifs <;> omega, by simp⟩
  rw [heq, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro k₁ _ k₂ _ h
    by_contra hne
    have := congrFun h k₁
    simp [hne] at this

private lemma hPoly_rec_eq (n m : ℕ) (x : Fin n → ℝ) :
    (m : ℝ) * hPoly n m x =
      ∑ r ∈ Finset.range m,
        (∑ k : Fin n, (x k) ^ (r + 1)) * hPoly n (m - 1 - r) x := by
  -- Double counting: m * h_m = ∑_α (∑_k α_k) x^α = ∑_k ∑_α α_k x^α
  -- Write α_k = #{r ∈ range m | r < α_k} and substitute β = α - (r + 1) e_k!
  unfold hPoly
  have hlhs : (m : ℝ) * ∑ α ∈ exps n m, ∏ k : Fin n, (x k) ^ (α k) =
      ∑ k : Fin n, ∑ α ∈ exps n m, (α k : ℝ) * ∏ j : Fin n, (x j) ^ (α j) := by
    rw [Finset.mul_sum]
    have h1 : ∀ α ∈ exps n m, (m : ℝ) * ∏ j : Fin n, (x j) ^ (α j) =
        ∑ k : Fin n, (α k : ℝ) * ∏ j : Fin n, (x j) ^ (α j) := by
      intro α hα
      rw [← Finset.sum_mul, ← Nat.cast_sum, (Finset.mem_filter.mp hα).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hlhs]
  have hrhs :
      (∑ r ∈ Finset.range m, (∑ k : Fin n, (x k) ^ (r + 1)) *
        ∑ β ∈ exps n (m - 1 - r), ∏ j : Fin n, (x j) ^ (β j)) =
      ∑ k : Fin n, ∑ r ∈ Finset.range m,
        ∑ β ∈ exps n (m - 1 - r), (x k) ^ (r + 1) * ∏ j : Fin n, (x j) ^ (β j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcount : ∀ α ∈ exps n m,
      (α k : ℝ) * ∏ j : Fin n, (x j) ^ (α j) =
        ∑ r ∈ Finset.range m,
          if r < α k then ∏ j : Fin n, (x j) ^ (α j) else 0 := by
    intro α hα
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hle : α k ≤ m := by
      have h1 := (Finset.mem_filter.mp hα).2
      have h2 := Finset.single_le_sum (s := Finset.univ) (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    have hfilt : (Finset.range m).filter (fun r => r < α k) = Finset.range (α k) := by
      ext r; simp; omega
    rw [hfilt, Finset.card_range]
  rw [Finset.sum_congr rfl hcount, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun α _ j => if j = k then α k - (r + 1) else α j) ?_ ?_ ?_ ?_
  · intro α hα
    have hmem : α ∈ exps n m := (Finset.mem_filter.mp hα).1
    have hlt : r < α k := (Finset.mem_filter.mp hα).2
    have hsum : ∑ j : Fin n, α j = m := (Finset.mem_filter.mp hmem).2
    have hsum' : ∑ j : Fin n, (if j = k then α k - (r + 1) else α j) = m - 1 - r := by
      have hadd := Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)
      have hadd' := Finset.add_sum_erase Finset.univ
        (fun j : Fin n => if j = k then α k - (r + 1) else α j) (Finset.mem_univ k)
      have her : ∑ j ∈ Finset.univ.erase k, (if j = k then α k - (r + 1) else α j) =
          ∑ j ∈ Finset.univ.erase k, α j :=
        Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      simp only [↓reduceIte] at hadd'
      omega
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, hsum'⟩
    rw [Finset.mem_range]
    have hle : (if j = k then α k - (r + 1) else α j) ≤
        ∑ l : Fin n, (if l = k then α k - (r + 1) else α l) :=
      Finset.single_le_sum (f := fun l : Fin n => if l = k then α k - (r + 1) else α l)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · intro α₁ h₁ α₂ h₂ heq
    have hlt1 : r < α₁ k := (Finset.mem_filter.mp h₁).2
    have hlt2 : r < α₂ k := (Finset.mem_filter.mp h₂).2
    ext j
    have hj := congrFun heq j
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte] at hj; omega
    · simpa [hjk] using hj
  · intro β hβ
    let α : Fin n → ℕ := fun j => if j = k then β k + (r + 1) else β j
    have hsumβ : ∑ j : Fin n, β j = m - 1 - r := (Finset.mem_filter.mp hβ).2
    have hsumα : ∑ j : Fin n, α j = m := by
      have hadd := Finset.add_sum_erase Finset.univ β (Finset.mem_univ k)
      have hadd' := Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)
      have her : ∑ j ∈ Finset.univ.erase k, α j = ∑ j ∈ Finset.univ.erase k, β j :=
        Finset.sum_congr rfl fun j hj => by simp [α, (Finset.mem_erase.mp hj).1]
      simp only [α, ↓reduceIte] at hadd'
      have hβk : β k ≤ ∑ j : Fin n, β j :=
        Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hrew : (β k + (r + 1)) + ∑ j ∈ Finset.univ.erase k, β j = ∑ j : Fin n, β j + (r + 1) := by omega
      rw [← hadd', her, hrew, hsumβ]; omega
    refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨
        Fintype.mem_piFinset.mpr fun j => ?_, hsumα⟩, by simp [α]; omega⟩, ?_⟩
    · rw [Finset.mem_range]
      have hle : α j ≤ ∑ l : Fin n, α l :=
        Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    · ext j; by_cases hjk : j = k <;> simp [α, hjk]
  · intro α hα
    have hlt : r < α k := (Finset.mem_filter.mp hα).2
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (x j) ^ (α j)) (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun j => (x j) ^ (if j = k then α k - (r + 1) else α j)) (Finset.mem_univ k)]
    have her : ∏ j ∈ Finset.univ.erase k, (x j) ^ (if j = k then α k - (r + 1) else α j) =
        ∏ j ∈ Finset.univ.erase k, (x j) ^ (α j) :=
      Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    simp only [↓reduceIte, her]
    rw [← mul_assoc, ← pow_add, show r + 1 + (α k - (r + 1)) = α k by omega]

private lemma hPoly_two_eq (n : ℕ) (x : Fin n → ℝ) :
    hPoly n 2 x = ((∑ k : Fin n, x k) ^ 2 + ∑ k : Fin n, (x k) ^ 2) / 2 := by
  have h := hPoly_rec_eq n 2 x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, hPoly_one_eq, hPoly_zero_deg, mul_one] at h
  linarith

private lemma hPoly_three_eq (n : ℕ) (x : Fin n → ℝ) :
    hPoly n 3 x =
      ((∑ k : Fin n, x k) ^ 3 +
        3 * (∑ k : Fin n, x k) * (∑ k : Fin n, (x k) ^ 2) +
        2 * ∑ k : Fin n, (x k) ^ 3) / 6 := by
  have h := hPoly_rec_eq n 3 x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, hPoly_two_eq, hPoly_one_eq, hPoly_zero_deg, mul_one] at h
  linarith

private lemma hPoly_four_eq (n : ℕ) (x : Fin n → ℝ) :
    hPoly n 4 x =
      ((∑ k : Fin n, x k) ^ 4 +
        6 * (∑ k : Fin n, x k) ^ 2 * (∑ k : Fin n, (x k) ^ 2) +
        8 * (∑ k : Fin n, x k) * (∑ k : Fin n, (x k) ^ 3) +
        3 * (∑ k : Fin n, (x k) ^ 2) ^ 2 +
        6 * ∑ k : Fin n, (x k) ^ 4) / 24 := by
  have h := hPoly_rec_eq n 4 x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, hPoly_three_eq, hPoly_two_eq, hPoly_one_eq, hPoly_zero_deg, mul_one] at h
  linarith

/-! ### Part 3: `isEqualMax n m` for all `n ≥ 1`, `m ≤ 4` -/

private lemma sum_le_sqrt_n (n : ℕ) (x : Fin n → ℝ) (hnorm : ∑ k, (x k) ^ 2 = 1) :
    ∑ k, x k ≤ Real.sqrt n := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) x
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    hnorm] at hcs
  have hsq : (∑ k, x k) ^ 2 ≤ (Real.sqrt n) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; exact hcs
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

private lemma sum_ge_one (n : ℕ) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hnorm : ∑ k, (x k) ^ 2 = 1) : 1 ≤ ∑ k, x k := by
  have hle : ∀ k : Fin n, x k ≤ 1 := fun k => by
    have hk : (x k) ^ 2 ≤ 1 := by
      rw [← hnorm]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    nlinarith [hx k]
  calc (1 : ℝ) = ∑ k, (x k) ^ 2 := hnorm.symm
    _ ≤ ∑ k, x k := Finset.sum_le_sum fun k _ => by nlinarith [hx k, hle k]

private lemma p3_bound (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hnorm : ∑ k, (x k) ^ 2 = 1) :
    ∑ k, (x k) ^ 3 - 1 / Real.sqrt n ≤
      (2 / Real.sqrt n + 1 / (n : ℝ)) * (Real.sqrt n - ∑ k, x k) := by
  set s : ℝ := 1 / Real.sqrt n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = 1 / (n : ℝ) := by
    simp only [s, div_pow, one_pow, Real.sq_sqrt hn_pos.le]
  have hns : (n : ℝ) * s = Real.sqrt n := by
    simp only [s]; field_simp [hsqn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]
  have hns2 : (n : ℝ) * s ^ 2 = 1 := by rw [hs_sq]; field_simp [hn_pos.ne']
  have hns3 : (n : ℝ) * s ^ 3 = s := by
    calc (n : ℝ) * s ^ 3 = ((n : ℝ) * s ^ 2) * s := by ring
      _ = s := by rw [hns2, one_mul]
  have hpt : ∀ k : Fin n,
      (x k) ^ 3 - s ^ 3 - (1 + 2 * s) * ((x k) ^ 2 - s ^ 2) +
        (2 * s + s ^ 2) * (x k - s) ≤ 0 := by
    intro k
    have hk1 : x k ≤ 1 := by
      have : (x k) ^ 2 ≤ 1 := by
        rw [← hnorm]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      nlinarith [hx k]
    have hfac : (x k) ^ 3 - s ^ 3 - (1 + 2 * s) * ((x k) ^ 2 - s ^ 2) +
        (2 * s + s ^ 2) * (x k - s) = (x k - s) ^ 2 * (x k - 1) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  have hsum := Finset.sum_nonpos (s := Finset.univ) fun k _ => hpt k
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hnorm, hns, hns2, hns3] at hsum
  rw [← hs_sq, show (2 / Real.sqrt n : ℝ) = 2 * s by simp [s]; ring]
  linarith only [hsum]

private lemma p4_bound (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hnorm : ∑ k, (x k) ^ 2 = 1) :
    ∑ k, (x k) ^ 4 - 1 / (n : ℝ) ≤
      (2 * (1 / Real.sqrt n) * (1 + 1 / Real.sqrt n) ^ 2) * (Real.sqrt n - ∑ k, x k) := by
  set s : ℝ := 1 / Real.sqrt n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 1 / (n : ℝ) := by
    simp only [s, div_pow, one_pow, Real.sq_sqrt hn_pos.le]
  have hns : (n : ℝ) * s = Real.sqrt n := by
    simp only [s]; field_simp [hsqn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]
  have hns2 : (n : ℝ) * s ^ 2 = 1 := by rw [hs_sq]; field_simp [hn_pos.ne']
  have hns4 : (n : ℝ) * s ^ 4 = s ^ 2 := by
    calc (n : ℝ) * s ^ 4 = ((n : ℝ) * s ^ 2) * s ^ 2 := by ring
      _ = s ^ 2 := by rw [hns2, one_mul]
  have hpt : ∀ k : Fin n,
      (x k) ^ 4 - s ^ 4 - (1 + 2 * s + 3 * s ^ 2) * ((x k) ^ 2 - s ^ 2) +
        (2 * s * (1 + s) ^ 2) * (x k - s) ≤ 0 := by
    intro k
    have hk1 : x k ≤ 1 := by
      have : (x k) ^ 2 ≤ 1 := by
        rw [← hnorm]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      nlinarith [hx k]
    have hfac : (x k) ^ 4 - s ^ 4 - (1 + 2 * s + 3 * s ^ 2) * ((x k) ^ 2 - s ^ 2) +
        (2 * s * (1 + s) ^ 2) * (x k - s) =
        (x k - s) ^ 2 * (x k - 1) * (x k + 1 + 2 * s) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
      (by linarith [hx k, hs_pos])
  have hsum := Finset.sum_nonpos (s := Finset.univ) fun k _ => hpt k
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hnorm, hns, hns2, hns4] at hsum
  rw [← hs_sq]
  linarith


private lemma bracket_n3 (p1 : ℝ) (hp : 138 / 100 < p1) :
    0 ≤ (p1 ^ 3 + Real.sqrt 3 * p1 ^ 2 + (3 : ℝ) * p1 + Real.sqrt 3 * (3 : ℝ)) +
      6 * (Real.sqrt 3 + p1) - 16 - 12 * (1 / Real.sqrt 3) * (1 + 1 / Real.sqrt 3) ^ 2 := by
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_lo : (1732 : ℝ) / 1000 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_pos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  have hs_hi : 1 / Real.sqrt 3 < 578 / 1000 := by rw [div_lt_iff₀ hsq3_pos]; linarith only [hsq3_lo]
  have hs1 : 1 + 1 / Real.sqrt 3 < 1578 / 1000 := by linarith only [hs_hi]
  have hs2 : (1 + 1 / Real.sqrt 3) ^ 2 < (1578 / 1000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hs1 (by positivity) (by norm_num)
  have hs_b : 12 * (1 / Real.sqrt 3) * (1 + 1 / Real.sqrt 3) ^ 2 < 173 / 10 := by
    calc 12 * (1 / Real.sqrt 3) * (1 + 1 / Real.sqrt 3) ^ 2
        < (12 * (578 / 1000)) * (1578 / 1000) ^ 2 :=
          mul_lt_mul (by linarith only [hs_hi]) hs2.le (by positivity) (by norm_num)
      _ < 173 / 10 := by norm_num
  have hp3 : (138 / 100 : ℝ) ^ 3 ≤ p1 ^ 3 := pow_le_pow_left₀ (by norm_num) hp.le 3
  have hp2 : (138 / 100 : ℝ) ^ 2 ≤ p1 ^ 2 := pow_le_pow_left₀ (by norm_num) hp.le 2
  have h1 : (1732 / 1000 : ℝ) * (138 / 100) ^ 2 ≤ Real.sqrt 3 * p1 ^ 2 :=
    mul_le_mul hsq3_lo.le hp2 (by norm_num) (Real.sqrt_nonneg 3)
  have hnum : (138 / 100 : ℝ) ^ 3 + (1732 / 1000) * (138 / 100) ^ 2 +
      3 * (138 / 100) + (1732 / 1000) * 3 + 6 * (1732 / 1000 + 138 / 100) ≥ 339 / 10 := by norm_num
  linarith only [hp, hsq3_lo, hs_b, hp3, h1, hnum]

private lemma bracket_ge4 (n : ℕ) (hn : 4 ≤ n) (p1 : ℝ) (hp : 1 ≤ p1) :
    0 ≤ (p1 ^ 3 + Real.sqrt n * p1 ^ 2 + (n : ℝ) * p1 + Real.sqrt n * (n : ℝ)) +
      6 * (Real.sqrt n + p1) - 16 - 12 * (1 / Real.sqrt n) * (1 + 1 / Real.sqrt n) ^ 2 := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqn_ge2 : (2 : ℝ) ≤ Real.sqrt n := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hn4
  have hsqn_pos : (0 : ℝ) < Real.sqrt n := by linarith only [hsqn_ge2]
  have hs_pos : (0 : ℝ) < 1 / Real.sqrt n := by positivity
  have hs_le : 1 / Real.sqrt n ≤ 1 / 2 := by rw [div_le_iff₀ hsqn_pos]; linarith only [hsqn_ge2]
  have hs1 : 1 + 1 / Real.sqrt n ≤ 3 / 2 := by linarith only [hs_le]
  have hs2 : (1 + 1 / Real.sqrt n) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hs1 2
  have hs_b : 12 * (1 / Real.sqrt n) * (1 + 1 / Real.sqrt n) ^ 2 ≤ 27 / 2 := by
    calc 12 * (1 / Real.sqrt n) * (1 + 1 / Real.sqrt n) ^ 2
        ≤ (12 * (1 / 2)) * (3 / 2) ^ 2 :=
          mul_le_mul (by linarith only [hs_le]) hs2 (by positivity) (by norm_num)
      _ = 27 / 2 := by norm_num
  have hp3 : (1 : ℝ) ≤ p1 ^ 3 := one_le_pow₀ hp
  have hp2 : (2 : ℝ) ≤ Real.sqrt n * p1 ^ 2 := by
    have hq : (1 : ℝ) ≤ p1 ^ 2 := one_le_pow₀ hp
    calc (2 : ℝ) = 2 * 1 := by norm_num
      _ ≤ Real.sqrt n * p1 ^ 2 := mul_le_mul hsqn_ge2 hq (by norm_num) hsqn_pos.le
  have hnp : (4 : ℝ) ≤ (n : ℝ) * p1 := by
    calc (4 : ℝ) = 4 * 1 := by norm_num
      _ ≤ (n : ℝ) * p1 := mul_le_mul hn4 hp (by norm_num) (by linarith only [hn4])
  have hsnn : (8 : ℝ) ≤ Real.sqrt n * (n : ℝ) := by
    calc (8 : ℝ) = 2 * 4 := by norm_num
      _ ≤ Real.sqrt n * (n : ℝ) := mul_le_mul hsqn_ge2 hn4 (by norm_num) hsqn_pos.le
  linarith only [hsqn_ge2, hp, hs_b, hp3, hp2, hnp, hsnn]


private lemma m4_combine (sn n s p1 p3 p4 : ℝ)
    (hsn_sq : sn ^ 2 = n) (hns : sn * s = 1) (hp1_ge : 1 ≤ p1) (hp1_le : p1 ≤ sn)
    (hs_pos : 0 < s)
    (h3b : p3 - s ≤ (2 * s + s ^ 2) * (sn - p1))
    (h4b : p4 - s ^ 2 ≤ 2 * s * (1 + s) ^ 2 * (sn - p1))
    (hbr : 0 ≤ (p1 ^ 3 + sn * p1 ^ 2 + n * p1 + sn * n) +
      6 * (sn + p1) - 16 - 12 * s * (1 + s) ^ 2) :
    p1 ^ 4 + 6 * p1 ^ 2 * 1 + 8 * p1 * p3 + 3 * 1 ^ 2 + 6 * p4 ≤
      sn ^ 4 + 6 * sn ^ 2 * 1 + 8 * sn * s + 3 * 1 ^ 2 + 6 * s ^ 2 := by
  set Δ : ℝ := sn - p1
  have hΔ : 0 ≤ Δ := by linarith only [hp1_le]
  have hsn3 : sn ^ 3 = sn * n := by rw [pow_succ', hsn_sq, mul_comm]
  have hdiff : (sn ^ 4 + 6 * sn ^ 2 * 1 + 8 * sn * s + 3 * 1 ^ 2 + 6 * s ^ 2) -
      (p1 ^ 4 + 6 * p1 ^ 2 * 1 + 8 * p1 * p3 + 3 * 1 ^ 2 + 6 * p4) =
      Δ * ((p1 ^ 3 + sn * p1 ^ 2 + n * p1 + sn * n) + 6 * (sn + p1) + 8 * s) -
      8 * p1 * (p3 - s) - 6 * (p4 - s ^ 2) := by
    have hcalc : (sn ^ 4 + 6 * sn ^ 2 * 1 + 8 * sn * s + 3 * 1 ^ 2 + 6 * s ^ 2) -
        (p1 ^ 4 + 6 * p1 ^ 2 * 1 + 8 * p1 * p3 + 3 * 1 ^ 2 + 6 * p4) =
        (sn - p1) * ((p1 ^ 3 + sn * p1 ^ 2 + sn ^ 2 * p1 + sn ^ 3) +
          6 * (sn + p1) + 8 * s) - 8 * p1 * (p3 - s) - 6 * (p4 - s ^ 2) := by ring
    rw [hcalc, hsn_sq, hsn3]
  have hp3_term : 8 * p1 * (p3 - s) ≤ (16 + 8 * s) * Δ := by
    have h1 : 8 * p1 * (p3 - s) ≤ 8 * p1 * ((2 * s + s ^ 2) * Δ) :=
      mul_le_mul_of_nonneg_left h3b (by linarith only [hp1_ge])
    have h2 : 8 * p1 * ((2 * s + s ^ 2) * Δ) ≤ 8 * sn * ((2 * s + s ^ 2) * Δ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hp1_le])
        (mul_nonneg (by linarith only [hs_pos, sq_nonneg s]) hΔ)
    have h3 : 8 * sn * (2 * s + s ^ 2) = 16 + 8 * s := by
      calc 8 * sn * (2 * s + s ^ 2) = (16 + 8 * s) * (sn * s) := by ring
        _ = 16 + 8 * s := by rw [hns, mul_one]
    have h4 : 8 * sn * ((2 * s + s ^ 2) * Δ) = (16 + 8 * s) * Δ := by
      calc 8 * sn * ((2 * s + s ^ 2) * Δ) = (8 * sn * (2 * s + s ^ 2)) * Δ := by ring
        _ = (16 + 8 * s) * Δ := by rw [h3]
    linarith only [h1, h2, h4]
  have hp4_term : 6 * (p4 - s ^ 2) ≤ 12 * s * (1 + s) ^ 2 * Δ := by linarith only [h4b]
  have hmul : 0 ≤ Δ * ((p1 ^ 3 + sn * p1 ^ 2 + n * p1 + sn * n) +
      6 * (sn + p1) - 16 - 12 * s * (1 + s) ^ 2) := mul_nonneg hΔ hbr
  linarith only [hdiff, hp3_term, hp4_term, hmul]

private lemma isEqualMax_le_four (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ 4) : isEqualMax n m := by
  intro x hnorm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  let y : Fin n → ℝ := fun k => |x k|
  have hy0 : ∀ k, 0 ≤ y k := fun k => abs_nonneg _
  have hynorm : ∑ k, (y k) ^ 2 = 1 := by simp only [y, sq_abs]; exact hnorm
  have hle_abs : hPoly n m x ≤ hPoly n m y := hPoly_le_abs n m x
  refine hle_abs.trans ?_
  let u : Fin n → ℝ := fun _ => 1 / Real.sqrt n
  have hu_p1 : ∑ k : Fin n, u k = Real.sqrt n := by
    simp only [u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hsqn_pos.ne']; rw [hsqn_sq]
  have hu_p2 : ∑ k : Fin n, (u k) ^ 2 = 1 := by
    simp [u, hsqn_sq]; field_simp [hn_pos.ne']
  have hu_p3 : ∑ k : Fin n, (u k) ^ 3 = 1 / Real.sqrt n := by
    simp [u]
    have : Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n := by rw [pow_succ', hsqn_sq, mul_comm]
    rw [this]; field_simp [hn_pos.ne', hsqn_pos.ne']
  have hu_p4 : ∑ k : Fin n, (u k) ^ 4 = 1 / (n : ℝ) := by
    simp [u]
    have : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
      calc Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [hsqn_sq]
    rw [this]; field_simp [hn_pos.ne']
  set p1 : ℝ := ∑ k, y k
  set p3 : ℝ := ∑ k, (y k) ^ 3
  set p4 : ℝ := ∑ k, (y k) ^ 4
  have hp1_le : p1 ≤ Real.sqrt n := sum_le_sqrt_n n y hynorm
  have hp1_ge : 1 ≤ p1 := sum_ge_one n y hy0 hynorm
  interval_cases m
  · simp [hPoly_zero_deg]
  · rw [hPoly_one_eq, hPoly_one_eq, hu_p1]; exact hp1_le
  · rw [hPoly_two_eq, hPoly_two_eq, hynorm, hu_p1, hu_p2]
    nlinarith [hp1_le, hp1_ge]
  · rw [hPoly_three_eq, hPoly_three_eq, hynorm, hu_p1, hu_p2, hu_p3]
    by_cases hn1 : n = 1
    · subst hn1
      have hp3_eq : p3 = (y 0) ^ 3 := by simp [p3, Fin.sum_univ_one]
      have hy_sq : (y 0) ^ 2 = 1 := by simpa [Fin.sum_univ_one] using hynorm
      have hy_eq : y 0 = 1 := by nlinarith [hy0 0]
      simp [hy_eq]
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have hp3b := p3_bound n hn y hy0 hynorm
      have hsqn_ge : 1 ≤ Real.sqrt n := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
      have hcoeff : 2 * (2 / Real.sqrt n + 1 / (n : ℝ)) ≤ (n : ℝ) + 3 := by
        have h1 : 2 / Real.sqrt n ≤ 2 := by
          rw [div_le_iff₀ hsqn_pos]; linarith
        have h2 : 1 / (n : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
        linarith
      have hdiff : 0 ≤ Real.sqrt n - p1 := by linarith
      have hstep : 2 * (p3 - 1 / Real.sqrt n) ≤ ((n : ℝ) + 3) * (Real.sqrt n - p1) := by
        calc 2 * (p3 - 1 / Real.sqrt n)
            ≤ 2 * ((2 / Real.sqrt n + 1 / (n : ℝ)) * (Real.sqrt n - p1)) := by linarith
          _ = (2 * (2 / Real.sqrt n + 1 / (n : ℝ))) * (Real.sqrt n - p1) := by ring
          _ ≤ ((n : ℝ) + 3) * (Real.sqrt n - p1) := mul_le_mul_of_nonneg_right hcoeff hdiff
      have hcub : (Real.sqrt n - p1) * (p1 ^ 2 + Real.sqrt n * p1 + (n : ℝ) + 3) =
          (Real.sqrt n) ^ 3 + 3 * Real.sqrt n - (p1 ^ 3 + 3 * p1) := by
        linear_combination (Real.sqrt n - p1) * (-hsqn_sq)
      have hfac_ge : (n : ℝ) + 3 ≤ p1 ^ 2 + Real.sqrt n * p1 + (n : ℝ) + 3 := by
        nlinarith [sq_nonneg p1, hsqn_pos, hp1_ge]
      nlinarith [hstep, hcub, hfac_ge, hdiff]
  · rw [hPoly_four_eq, hPoly_four_eq, hynorm, hu_p1, hu_p2, hu_p3, hu_p4]
    by_cases hn1 : n = 1
    · subst hn1
      have hy_sq : (y 0) ^ 2 = 1 := by simpa [Fin.sum_univ_one] using hynorm
      have hy_eq : y 0 = 1 := by nlinarith [hy0 0]
      simp [hy_eq]
    · by_cases hn2 : n = 2
      · subst hn2
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := by norm_num
        have hy_sq : (y 0) ^ 2 + (y 1) ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hynorm
        have hp_xy : p1 = y 0 + y 1 := by simp [p1, Fin.sum_univ_two]
        have hp3_xy : p3 = (y 0) ^ 3 + (y 1) ^ 3 := by simp [p3, Fin.sum_univ_two]
        have hp4_xy : p4 = (y 0) ^ 4 + (y 1) ^ 4 := by simp [p4, Fin.sum_univ_two]
        rw [show ∑ k : Fin 2, y k = p1 from rfl, show ∑ k : Fin 2, (y k) ^ 3 = p3 from rfl,
            show ∑ k : Fin 2, (y k) ^ 4 = p4 from rfl, hp_xy, hp3_xy, hp4_xy]
        have h1 : (y 0 + y 1) ^ 4 + 6 * (y 0 + y 1) ^ 2 * 1 +
            8 * (y 0 + y 1) * ((y 0) ^ 3 + (y 1) ^ 3) + 3 * 1 ^ 2 +
            6 * ((y 0) ^ 4 + (y 1) ^ 4) = 24 * (1 + y 0 * y 1 - (y 0 * y 1) ^ 2) := by
          have hsq1 : (1 : ℝ) = (y 0) ^ 2 + (y 1) ^ 2 := hy_sq.symm
          calc (y 0 + y 1) ^ 4 + 6 * (y 0 + y 1) ^ 2 * 1 +
                8 * (y 0 + y 1) * ((y 0) ^ 3 + (y 1) ^ 3) + 3 * 1 ^ 2 +
                6 * ((y 0) ^ 4 + (y 1) ^ 4)
              = (y 0 + y 1) ^ 4 + 6 * (y 0 + y 1) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) +
                8 * (y 0 + y 1) * ((y 0) ^ 3 + (y 1) ^ 3) + 3 * ((y 0) ^ 2 + (y 1) ^ 2) ^ 2 +
                6 * ((y 0) ^ 4 + (y 1) ^ 4) := by rw [← hsq1]
            _ = 24 * (((y 0) ^ 2 + (y 1) ^ 2) ^ 2 + ((y 0) ^ 2 + (y 1) ^ 2) * (y 0 * y 1) - (y 0 * y 1) ^ 2) := by ring
            _ = 24 * (1 + y 0 * y 1 - (y 0 * y 1) ^ 2) := by rw [← hsq1]; ring
        have h2 : Real.sqrt 2 ^ 4 + 6 * Real.sqrt 2 ^ 2 * 1 +
            8 * Real.sqrt 2 * (1 / Real.sqrt 2) + 3 * 1 ^ 2 + 6 * (1 / 2) = 30 := by
          have hsne : Real.sqrt 2 ≠ 0 := by positivity
          have hs4 : Real.sqrt 2 ^ 4 = 4 := by
            calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
              _ = 4 := by rw [hsq2]; norm_num
          rw [hs4, hsq2]; field_simp [hsne]; norm_num
        have hxy_le : y 0 * y 1 ≤ 1 / 2 := by nlinarith [sq_nonneg (y 0 - y 1)]
        have hxy_nn : 0 ≤ y 0 * y 1 := mul_nonneg (hy0 0) (hy0 1)
        push_cast; rw [h1, h2]; nlinarith
      · have hn3 : 3 ≤ n := by omega
        set s : ℝ := 1 / Real.sqrt n
        have hs_pos : 0 < s := by positivity
        have hs_sq : s ^ 2 = 1 / (n : ℝ) := by simp only [s, div_pow, one_pow, hsqn_sq]
        have hns : Real.sqrt n * s = 1 := by simp only [s]; field_simp [hsqn_pos.ne']
        have hp3b := p3_bound n hn y hy0 hynorm
        have hp4b := p4_bound n hn y hy0 hynorm
        set Δ : ℝ := Real.sqrt n - p1
        have hΔ : 0 ≤ Δ := by linarith
        have hbr : 0 ≤ (p1 ^ 3 + Real.sqrt n * p1 ^ 2 + (n : ℝ) * p1 + Real.sqrt n * (n : ℝ)) +
            6 * (Real.sqrt n + p1) - 16 - 12 * s * (1 + s) ^ 2 ∨
            (n = 3 ∧ p1 ≤ 138 / 100) := by
          by_cases h3 : n = 3
          · subst h3
            by_cases hp : p1 ≤ 138 / 100
            · exact Or.inr ⟨rfl, hp⟩
            · left; push Not at hp; simpa [s] using bracket_n3 p1 hp
          · left; simpa [s] using bracket_ge4 n (by omega) p1 hp1_ge
        rcases hbr with hbr | ⟨h3, hp⟩
        · have h3b : p3 - s ≤ (2 * s + s ^ 2) * (Real.sqrt n - p1) := by
            rw [show (2 * s + s ^ 2 : ℝ) = 2 / Real.sqrt n + 1 / (n : ℝ) by rw [hs_sq]; simp [s]; ring]
            exact hp3b
          have h4b : p4 - s ^ 2 ≤ 2 * s * (1 + s) ^ 2 * (Real.sqrt n - p1) := by
            rw [hs_sq]; exact hp4b
          simp only [show (1 / (n : ℝ) : ℝ) = s ^ 2 from hs_sq.symm]
          exact div_le_div_of_nonneg_right
            (m4_combine (Real.sqrt n) (n : ℝ) s p1 p3 p4 hsqn_sq hns hp1_ge hp1_le hs_pos h3b h4b hbr)
            (by norm_num)
        · subst h3
          have hsq_le : ∀ k : Fin 3, (y k) ^ 2 ≤ 1 := fun k => by
            rw [← hynorm]
            exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
          have hp3_le : p3 ≤ p1 := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc (y k) ^ 3 = y k * (y k) ^ 2 := by ring
              _ ≤ y k * 1 := mul_le_mul_of_nonneg_left (hsq_le k) (hy0 k)
              _ = y k := mul_one _
          have hp4_le : p4 ≤ 1 := by
            calc p4 ≤ ∑ k : Fin 3, (y k) ^ 2 := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  calc (y k) ^ 4 = (y k) ^ 2 * (y k) ^ 2 := by ring
                    _ ≤ (y k) ^ 2 * 1 := mul_le_mul_of_nonneg_left (hsq_le k) (sq_nonneg _)
                    _ = (y k) ^ 2 := mul_one _
              _ = 1 := hynorm
          have hrhs40 : Real.sqrt 3 ^ 4 + 6 * Real.sqrt 3 ^ 2 * 1 +
              8 * Real.sqrt 3 * (1 / Real.sqrt 3) + 3 * 1 ^ 2 + 6 * (1 / (3 : ℝ)) = 40 := by
            have hsne : Real.sqrt 3 ≠ 0 := by positivity
            have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            have hs4 : Real.sqrt 3 ^ 4 = 9 := by
              calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
                _ = 9 := by rw [hsq3]; norm_num
            rw [hs4, hsq3]; field_simp [hsne]; norm_num
          push_cast
          have hs3 : s = 1 / Real.sqrt 3 := by simp [s]
          rw [hs3, hrhs40]
          have h8 : 8 * p1 * p3 ≤ 8 * p1 * p1 :=
            mul_le_mul_of_nonneg_left hp3_le (by linarith only [hp1_ge])
          have h1 : p1 ^ 4 + 6 * p1 ^ 2 * 1 + 8 * p1 * p3 + 3 * 1 ^ 2 + 6 * p4 ≤
              p1 ^ 4 + 14 * p1 ^ 2 + 9 := by linarith only [h8, hp4_le]
          have hp_pow4 : p1 ^ 4 ≤ (138 / 100 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (by linarith only [hp1_ge]) hp 4
          have hp_pow2 : p1 ^ 2 ≤ (138 / 100 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hp1_ge]) hp 2
          have h2 : p1 ^ 4 + 14 * p1 ^ 2 + 9 ≤ (138 / 100 : ℝ) ^ 4 + 14 * (138 / 100) ^ 2 + 9 := by
            linarith only [hp_pow4, hp_pow2]
          have h2_num : (138 / 100 : ℝ) ^ 4 + 14 * (138 / 100 : ℝ) ^ 2 + 9 ≤ 40 := by norm_num
          have hle40 : p1 ^ 4 + 6 * p1 ^ 2 * 1 + 8 * p1 * p3 + 3 * 1 ^ 2 + 6 * p4 ≤ 40 :=
            h1.trans (h2.trans h2_num)
          exact div_le_div_of_nonneg_right (by simpa only [mul_assoc] using hle40) (by norm_num)

/-! ### Part 4 & 5: Negative threshold and finiteness -/

private lemma not_isEqualMax_of_choose_sq_lt (n m : ℕ) (hn : 2 ≤ n)
    (hlt : (n + m - 1).choose m ^ 2 < n ^ m) : ¬ isEqualMax n m := by
  intro hmax
  let e0 : Fin n → ℝ := fun k => if k.val = 0 then 1 else 0
  have he0_norm : ∑ k : Fin n, (e0 k) ^ 2 = 1 := by
    let k0 : Fin n := ⟨0, by omega⟩
    rw [Finset.sum_eq_single k0]
    · simp [e0, k0]
    · intro k _ hk; have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h); simp [e0, hk0]
    · simp
  have hle := hmax e0 he0_norm
  rw [hPoly_e0 n m (by omega), hPoly_const n m (1 / Real.sqrt n),
      card_exps_eq_choose n m (by omega)] at hle
  have hpos : (0 : ℝ) < (Real.sqrt n) ^ m := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at hle
  have hsq := pow_le_pow_left₀ (pow_nonneg (Real.sqrt_nonneg n) m) hle 2
  rw [show ((Real.sqrt n) ^ m) ^ 2 = ((Real.sqrt n) ^ 2) ^ m by ring,
      Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hltR : (((n + m - 1).choose m : ℝ) ^ 2) < (n : ℝ) ^ m := by exact_mod_cast hlt
  linarith

private lemma choose_sq_lt_pow_of_ge (n m : ℕ) (hn : 2 ≤ n) (hm : 2 * n + 2 ≤ m) :
    (n + m - 1).choose m ^ 2 < n ^ m := by
  have hstep : ∀ k : ℕ, n ≤ k → (n + k - 1).choose k ^ 2 < n ^ k →
      (n + (k + 1) - 1).choose (k + 1) ^ 2 < n ^ (k + 1) := by
    intro k hk hih
    have hbin : (k + 1) * (n + k).choose (k + 1) = (n + k) * (n + k - 1).choose k := by
      have h := Nat.add_one_mul_choose_eq (n + k - 1) k
      have heq : n + k - 1 + 1 = n + k := by omega
      rw [heq] at h
      linarith [h]
    have hfac : (n + k) ^ 2 ≤ (k + 1) ^ 2 * n := by
      have : (n - 1) * n ≤ (n - 1) * k ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      zify [show 1 ≤ n by omega] at this ⊢
      nlinarith
    have hsq1 : (k + 1) ^ 2 * (n + (k + 1) - 1).choose (k + 1) ^ 2 =
        (n + k) ^ 2 * (n + k - 1).choose k ^ 2 := by
      rw [show n + (k + 1) - 1 = n + k by omega]
      calc (k + 1) ^ 2 * (n + k).choose (k + 1) ^ 2
          = ((k + 1) * (n + k).choose (k + 1)) ^ 2 := by ring
        _ = ((n + k) * (n + k - 1).choose k) ^ 2 := by rw [hbin]
        _ = (n + k) ^ 2 * (n + k - 1).choose k ^ 2 := by ring
    have hlt_mul : (k + 1) ^ 2 * (n + (k + 1) - 1).choose (k + 1) ^ 2 <
        (k + 1) ^ 2 * n ^ (k + 1) := by
      calc (k + 1) ^ 2 * (n + (k + 1) - 1).choose (k + 1) ^ 2
          = (n + k) ^ 2 * (n + k - 1).choose k ^ 2 := hsq1
        _ ≤ ((k + 1) ^ 2 * n) * (n + k - 1).choose k ^ 2 := Nat.mul_le_mul_right _ hfac
        _ < ((k + 1) ^ 2 * n) * n ^ k :=
            Nat.mul_lt_mul_of_pos_left hih (by positivity)
        _ = (k + 1) ^ 2 * n ^ (k + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  suffices hbase : (n + (2 * n + 2) - 1).choose (2 * n + 2) ^ 2 < n ^ (2 * n + 2) by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
      have h1 := hstep (2 * n + 2 + d) (by omega) ih
      have heq1 : n + (2 * n + 2 + (d + 1)) - 1 = n + (2 * n + 2 + d + 1) - 1 := by omega
      have heq2 : 2 * n + 2 + (d + 1) = 2 * n + 2 + d + 1 := by omega
      rw [heq1, heq2]; exact h1
  by_cases hsmall : n ≤ 8
  · interval_cases n <;> norm_num [Nat.choose]
  · have hn9 : 9 ≤ n := by omega
    have hc_lt : (n + (2 * n + 2) - 1).choose (2 * n + 2) < 2 ^ (3 * n + 1) := by
      rw [show n + (2 * n + 2) - 1 = 3 * n + 1 by omega]
      have hsum := Nat.sum_range_choose (3 * n + 1)
      have h0 : 0 < (3 * n + 1).choose 0 := by simp
      have hpair : (3 * n + 1).choose 0 + (3 * n + 1).choose (2 * n + 2) ≤
          ∑ k ∈ Finset.range (3 * n + 1 + 1), (3 * n + 1).choose k := by
        have h := Finset.sum_le_sum_of_subset (s := {0, 2 * n + 2})
          (t := Finset.range (3 * n + 1 + 1)) (f := fun k => (3 * n + 1).choose k)
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega)
        rwa [Finset.sum_pair (by omega)] at h
      omega
    have hpow_lt : 2 ^ (3 * n + 1) ≤ n ^ (n + 1) := by
      have h1 : 2 ^ (3 * n + 1) = 2 * 8 ^ n := by
        rw [show 3 * n + 1 = 1 + 3 * n by omega, pow_add, pow_mul]; norm_num
      have h2 : 8 ^ n ≤ n ^ n := Nat.pow_le_pow_left (by omega) n
      calc 2 ^ (3 * n + 1) = 2 * 8 ^ n := h1
        _ ≤ n * n ^ n := Nat.mul_le_mul (by omega) h2
        _ = n ^ (n + 1) := by ring
    calc (n + (2 * n + 2) - 1).choose (2 * n + 2) ^ 2
        < (2 ^ (3 * n + 1)) ^ 2 := Nat.pow_lt_pow_left hc_lt (by norm_num)
      _ ≤ (n ^ (n + 1)) ^ 2 := Nat.pow_le_pow_left hpow_lt 2
      _ = n ^ (2 * n + 2) := by rw [← pow_mul]; congr 1; omega

/-! ### Part 2: Complete classification for `n = 2` -/

private lemma n_two_iff (m : ℕ) : isEqualMax 2 m ↔ m ≤ 4 := by
  constructor
  · intro hmax
    by_contra hgt
    push Not at hgt
    by_cases h5 : m = 5
    · subst h5
      have hnorm : ∑ k : Fin 2, (![(4 / 5 : ℝ), 3 / 5] k) ^ 2 = 1 := by
        simp [Fin.sum_univ_two]; norm_num
      have hle := hmax ![4 / 5, 3 / 5] hnorm
      change hPoly 2 5 ![4 / 5, 3 / 5] ≤ hPoly 2 5 (fun _ => 1 / Real.sqrt (2 : ℕ)) at hle
      rw [hPoly_two_vars 5 (4 / 5) (3 / 5), hPoly_const 2 5 (1 / Real.sqrt (2 : ℕ)),
          card_exps_eq_choose 2 5 (by norm_num)] at hle
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hle
      norm_num [Nat.choose] at hle
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := by norm_num
      have hsq2_pos : 0 < Real.sqrt 2 := by positivity
      have hs5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
        calc Real.sqrt 2 ^ 5 = (Real.sqrt 2 ^ 2) ^ 2 * Real.sqrt 2 := by ring
          _ = 4 * Real.sqrt 2 := by rw [hsq2]; norm_num
      rw [hs5] at hle
      have hsqrt_hi : Real.sqrt 2 < 142 / 100 := by
        nlinarith [hsq2, hsq2_pos]
      have hbad : 6 / (4 * Real.sqrt 2) < 3367 / 3125 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hsq_cmp : (6 * 3125 : ℝ) ^ 2 < (3367 * (4 * Real.sqrt 2)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hsq2]; norm_num
        nlinarith [hsq_cmp, hsq2_pos]
      rw [← div_eq_mul_inv] at hle
      linarith only [hle, hbad]
    · exact not_isEqualMax_of_choose_sq_lt 2 m (by norm_num)
        (choose_sq_lt_pow_of_ge 2 m (by norm_num) (by omega)) hmax
  · exact isEqualMax_le_four 2 m (by norm_num)

/-! ### Part 1: Parent `n = 2, m = 2` statement -/

private lemma parent_case : ∃ t : ℝ, t ^ 2 + t ^ 2 = 1 ∧
    ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      x ^ 2 + x * y + y ^ 2 ≤ t ^ 2 + t * t + t ^ 2 := by
  refine ⟨1 / Real.sqrt 2, by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num, ?_⟩
  intro x y hxy
  rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have : x * y ≤ 1 / 2 := by nlinarith [sq_nonneg (x - y)]
  linarith

end OMA.P_mo_139299_c2

theorem OMA.solution : type_of% @OMA.S_mo_139299_c2.main := by
  refine ⟨OMA.P_mo_139299_c2.parent_case,
    OMA.P_mo_139299_c2.n_two_iff,
    fun n m hn hm => OMA.P_mo_139299_c2.isEqualMax_le_four n m hn hm,
    fun n m hn hlt => OMA.P_mo_139299_c2.not_isEqualMax_of_choose_sq_lt n m hn hlt,
    fun n m hn hm => OMA.P_mo_139299_c2.not_isEqualMax_of_choose_sq_lt n m hn
      (OMA.P_mo_139299_c2.choose_sq_lt_pow_of_ge n m hn hm),
    fun n hn => (Set.finite_Iio (2 * n + 2)).subset fun m hm => by
      by_contra hge
      simp only [Set.mem_Iio, not_lt] at hge
      exact OMA.P_mo_139299_c2.not_isEqualMax_of_choose_sq_lt n m hn
        (OMA.P_mo_139299_c2.choose_sq_lt_pow_of_ge n m hn hge) hm⟩
