import OMAStatements.S_mo_123703_c2
import Mathlib

/-!
Proof of `mo-123703-c2`:
1. **Frobenius hook-length formula:** for any partition `l` of `n` of length `r`, let
   `a i = l.getD i 0 + r - 1 - i` (`a` is strictly decreasing). For each row `i`, the hook lengths
   `h(i, j) = (l[i] - j) + colLen l j - i - 1` (`0 ≤ j < l[i]`) and the differences `a i - a t`
   (`i < t < r`) partition `{1, …, a i}`, giving
   `hookProd l * ∏_{i < j < r} (a i - a j) = ∏_{i < r} (a i)!`.
2. **Branching rule via Lagrange interpolation:** for strictly decreasing `a : Fin r → ℕ` with
   `P(x) = ∏ j, (x - a j)`, the polynomial `Q(x) = x * (P x - P (x - 1)) - r * P x` has degree
   `≤ r - 1` and coefficient `∑ a j - C(r, 2) = n` at `X ^ (r - 1)`. Applying
   `Lagrange.interpolate` on the nodes `a` and taking the coefficient of `X ^ (r - 1)` gives
   `∑ k, a k * ∏_{j ≠ k} (a k - 1 - a j) / (a k - a j) = n`.
   By induction on `n`, this simultaneously proves exact divisibility `hookProd l ∣ n!` and the
   branching rule `dim l = ∑_{μ removable} dim μ` (with no standard Young tableaux needed).
3. **Induction on `n ≥ 9`:**
   * Base case `n = 9`: verified over all 30 partitions of `9`.
   * Step `n - 1 → n` (`n ≥ 10`): we prove the stronger statement that every partition of `n`
     outside the 8 exceptions `{[n], [1^n], [n-1, 1], [2, 1^{n-2}], [n-2, 2], [2, 2, 1^{n-4}],
     [n-2, 1, 1], [3, 1^{n-3}]}` has `dim l > C(n - 1, 2)`.
     - If `l` has `≥ 2` removable corners, one corner lies outside the 8 exceptions of `n - 1`
       (checked directly) and another has dimension `≥ n - 2`, giving
       `dim l ≥ (C(n - 2, 2) + 1) + (n - 2) = C(n - 1, 2) + 1`.
     - If `l` has a unique removable corner, `l` is a rectangle `a × b` (`a, b ≥ 2`, `a * b = n ≥ 10`).
       For `a = 2` or `b = 2`, `dim l = Catalan(n / 2) > C(n - 1, 2)`.
       For `a ≥ 3, b ≥ 3`, we have `n ≥ 12`, and removing the unique corner yields a partition
       of `n - 1` with two removable corners both outside the 8 exceptions of `n - 2`, giving
       `dim l ≥ 2 * (C(n - 3, 2) + 1) > C(n - 1, 2)`.
-/

namespace OMA.P_mo_123703_c2

open Finset OMA.S_mo_123703_c2 Polynomial

/-- Frobenius beta-numbers `a_i = l[i] + r - 1 - i` for a partition `l` of length `r`. -/
private def beta (l : List ℕ) (i : ℕ) : ℕ :=
  l.getD i 0 + l.length - 1 - i

private lemma getD_set_eq (l : List ℕ) (k v i : ℕ) (hi : i < l.length) :
    (l.set k v).getD i 0 = if k = i then v else l.getD i 0 := by
  rw [List.getD_eq_getElem (l.set k v) 0 (by simp [hi]), List.getElem_set]
  split_ifs
  · rfl
  · exact (List.getD_eq_getElem l 0 hi).symm

private lemma getD_dropLast_eq (l : List ℕ) (i : ℕ) (hi : i < l.length - 1) :
    l.dropLast.getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem l.dropLast 0 (by simp [List.length_dropLast]; omega),
    List.getElem_dropLast, List.getD_eq_getElem l 0 (by omega)]

private lemma list_range_map_prod (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).prod = ∏ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      Finset.prod_range_succ, ih]

private lemma sum_set_sub_one : ∀ (l : List ℕ) (k : ℕ), k < l.length → 0 < l.getD k 0 →
    (l.set k (l.getD k 0 - 1)).sum + 1 = l.sum
  | [], _, hk, _ => by simp at hk
  | a :: t, 0, _, hpos => by simp at hpos ⊢; omega
  | a :: t, k + 1, hk, hpos => by
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
    simp only [List.getD_cons_succ, List.set_cons_succ, List.sum_cons] at hpos ⊢
    have := sum_set_sub_one t k hk hpos
    omega

private lemma sum_filter_ne_zero (xs : List ℕ) : (xs.filter (fun x => decide (x ≠ 0))).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    rw [List.filter_cons]
    by_cases h : a = 0
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.sum_cons, zero_add]
      exact ih
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.sum_cons]
      rw [ih]

private lemma choose_two_mul_two (m : ℕ) :
    2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

private lemma getD_antitone {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) {i j : ℕ} (hij : i ≤ j) :
    l.getD j 0 ≤ l.getD i 0 := by
  induction hs generalizing i j with
  | nil => simp
  | @cons a t hrel _ ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        by_cases hj : j' < t.length
        · rw [List.getD_eq_getElem t 0 hj]
          exact hrel _ (List.getElem_mem hj)
        · rw [List.getD_eq_default t 0 (by omega)]; omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD_cons_succ]
        exact ih (by omega)

private lemma getD_pos {l : List ℕ} (hp : ∀ x ∈ l, 0 < x) {i : ℕ} (hi : i < l.length) :
    0 < l.getD i 0 := by
  rw [List.getD_eq_getElem l 0 hi]
  exact hp _ (List.getElem_mem hi)

private lemma beta_strictAnti {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) {i j : ℕ}
    (hij : i < j) (hj : j < l.length) : beta l j < beta l i := by
  have hle := getD_antitone hs hij.le
  unfold beta; omega

private lemma beta_inj {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) :
    Set.InjOn (beta l) (Set.Iio l.length) := by
  intro i hi j hj heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (beta_strictAnti hs h hj).ne heq.symm
  · exact (beta_strictAnti hs h hi).ne heq

private lemma colLen_eq_card (l : List ℕ) (j : ℕ) :
    colLen l j = ((range l.length).filter (fun k => j < l.getD k 0)).card := by
  induction l with
  | nil => simp [colLen]
  | cons a t ih =>
    unfold colLen at ih ⊢
    rw [List.filter_cons]
    have hsplit : (range (a :: t).length).filter (fun k => j < (a :: t).getD k 0) =
        (if j < a then {0} else ∅) ∪
          ((range t.length).filter (fun k => j < t.getD k 0)).image (· + 1) := by
      ext k
      cases k with
      | zero => by_cases hj : j < a <;> simp [hj, List.length_cons]
      | succ k' => by_cases hj : j < a <;> simp [hj, List.length_cons]
    rw [hsplit, Finset.card_union_of_disjoint (by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      simp only [Finset.mem_image] at hx2
      obtain ⟨_, _, rfl⟩ := hx2
      split_ifs at hx1 <;> simp at hx1)]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    by_cases ha : j < a
    · simp only [ha, decide_true, ↓reduceIte, List.length_cons, Finset.card_singleton]; rw [ih]; omega
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.card_empty, zero_add]; exact ih

private lemma colLen_bounds {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) (j : ℕ) :
    (∀ k < l.length, j < l.getD k 0 → k + 1 ≤ colLen l j) ∧
    (∀ k < l.length, l.getD k 0 ≤ j → colLen l j ≤ k) ∧
    colLen l j ≤ l.length := by
  rw [colLen_eq_card]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hj
    have hsub : range (k + 1) ⊆ (range l.length).filter (fun m => j < l.getD m 0) := by
      intro m hm
      simp only [Finset.mem_range, Finset.mem_filter] at hm ⊢
      exact ⟨by omega, lt_of_lt_of_le hj (getD_antitone hs (by omega))⟩
    exact (by simp : k + 1 = (range (k + 1)).card).le.trans (Finset.card_le_card hsub)
  · intro k _ hj
    have hsub : (range l.length).filter (fun m => j < l.getD m 0) ⊆ range k := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      by_contra hge
      have hle := getD_antitone hs (by omega : k ≤ m)
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · exact (Finset.card_filter_le _ _).trans (by simp)

private lemma colLen_antitone (l : List ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    colLen l j₂ ≤ colLen l j₁ := by
  rw [colLen_eq_card, colLen_eq_card]
  exact Finset.card_le_card fun k hk => by
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, lt_of_le_of_lt hj hk.2⟩

/-- **Frobenius hook-length formula:**
    `hookProd l * ∏_{i < j < r} (beta l i - beta l j) = ∏_{i < r} (beta l i)!`. -/
private lemma frobenius_hookProd {l : List ℕ} (hp : ∀ x ∈ l, 0 < x) (hs : l.Pairwise (· ≥ ·)) :
    hookProd l *
      ∏ i ∈ range l.length, ∏ t ∈ Ioo i l.length, (beta l i - beta l t) =
    ∏ i ∈ range l.length, (beta l i).factorial := by
  have hrow : ∀ i ∈ range l.length,
      ((List.range (l.getD i 0)).map (fun j => (l.getD i 0 - j) + colLen l j - i - 1)).prod *
        ∏ t ∈ Ioo i l.length, (beta l i - beta l t) = (beta l i).factorial := by
    intro i hi
    have hi' : i < l.length := Finset.mem_range.mp hi
    let h : ℕ → ℕ := fun j => (l.getD i 0 - j) + colLen l j - i - 1
    let S1 : Finset ℕ := (range (l.getD i 0)).image h
    let S2 : Finset ℕ := (Ioo i l.length).image (fun t => beta l i - beta l t)
    have h1_sub : S1 ⊆ Icc 1 (beta l i) := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hj' : j < l.getD i 0 := Finset.mem_range.mp hj
      obtain ⟨hlb, _, hub⟩ := colLen_bounds hs j
      have hc1 : i + 1 ≤ colLen l j := hlb i hi' hj'
      simp only [Finset.mem_Icc, h, beta]; omega
    have h2_sub : S2 ⊆ Icc 1 (beta l i) := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_Ioo] at ht
      have hlt : beta l t < beta l i := beta_strictAnti hs ht.1 ht.2
      simp only [Finset.mem_Icc]; omega
    have hdisj : Disjoint S1 S2 := by
      refine Finset.disjoint_left.mpr fun y hy1 hy2 => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hy2
      have hj' : j < l.getD i 0 := Finset.mem_range.mp hj
      simp only [Finset.mem_Ioo] at ht
      obtain ⟨hlb, hub_le, _⟩ := colLen_bounds hs j
      have hc_i : i + 1 ≤ colLen l j := hlb i hi' hj'
      have hbt : beta l t < beta l i := beta_strictAnti hs ht.1 ht.2
      have hle_li : l.getD t 0 ≤ l.getD i 0 := getD_antitone hs ht.1.le
      by_cases hjt : j < l.getD t 0
      · have hc_t : t + 1 ≤ colLen l j := hlb t ht.2 hjt
        dsimp [h, beta] at heq; omega
      · have hc_t : colLen l j ≤ t := hub_le t ht.2 (by omega)
        dsimp [h, beta] at heq; omega
    have hh_inj : Set.InjOn h (range (l.getD i 0) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      obtain ⟨hlb₁, _, _⟩ := colLen_bounds hs j₁
      obtain ⟨hlb₂, _, _⟩ := colLen_bounds hs j₂
      have hc₁ := hlb₁ i hi' hj₁
      have hc₂ := hlb₂ i hi' hj₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hca := colLen_antitone l hlt.le
        dsimp [h] at heq; omega
      · have hca := colLen_antitone l hgt.le
        dsimp [h] at heq; omega
    have hb_inj : Set.InjOn (fun t => beta l i - beta l t) (Ioo i l.length : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_Ioo] at ht₁ ht₂
      have hlt₁ := beta_strictAnti hs ht₁.1 ht₁.2
      have hlt₂ := beta_strictAnti hs ht₂.1 ht₂.2
      dsimp only at heq
      exact beta_inj hs ht₁.2 ht₂.2 (by omega)
    have hunion : S1 ∪ S2 = Icc 1 (beta l i) := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset h1_sub h2_sub) ?_
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn hh_inj, Finset.card_image_of_injOn hb_inj,
        Finset.card_range, Nat.card_Ioo, Nat.card_Icc]
      dsimp [beta]; omega
    calc ((List.range (l.getD i 0)).map h).prod * ∏ t ∈ Ioo i l.length, (beta l i - beta l t)
        = (∏ y ∈ S1, y) * (∏ y ∈ S2, y) := by
            congr 1
            · rw [show S1 = (range (l.getD i 0)).image h from rfl, Finset.prod_image hh_inj,
                list_range_map_prod]
            · rw [show S2 = (Ioo i l.length).image (fun t => beta l i - beta l t) from rfl,
                Finset.prod_image hb_inj]
      _ = ∏ y ∈ S1 ∪ S2, y := (Finset.prod_union hdisj).symm
      _ = ∏ y ∈ Icc 1 (beta l i), y := by rw [hunion]
      _ = (beta l i).factorial := by
            clear h1_sub h2_sub hdisj hh_inj hb_inj hunion S1 S2 h
            induction beta l i with
            | zero => simp
            | succ m ih =>
              rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]
  have hhp : hookProd l = ∏ i ∈ range l.length,
      ((List.range (l.getD i 0)).map (fun j => (l.getD i 0 - j) + colLen l j - i - 1)).prod := by
    unfold hookProd
    exact list_range_map_prod _ _
  rw [hhp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl hrow

/-- **Lagrange-interpolation branching identity:** for any injective `a : Fin r → ℚ`,
    `∑ k, a k * ∏_{j ≠ k} (a k - 1 - a j) / (a k - a j) = ∑ k, a k - r * (r - 1) / 2`. -/
private lemma lagrange_branching {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℚ) (hinj : Function.Injective a) :
    ∑ k : Fin r, a k * ∏ j ∈ Finset.univ.erase k, ((a k - 1 - a j) / (a k - a j)) =
      ∑ k : Fin r, a k - (r : ℚ) * ((r : ℚ) - 1) / 2 := by
  let P : ℚ[X] := ∏ j : Fin r, (X - C (a j))
  let Q : ℚ[X] := X * (P - P.comp (X - 1)) - C (r : ℚ) * P
  -- Compute coefficients of `X^r`, `X^(r-1)` in `P` and `P.comp (X - 1)`
  have hP_expand : ∀ (s : Finset (Fin r)) (d : ℚ),
      let Ps : ℚ[X] := ∏ j ∈ s, (X - C (a j + d))
      Ps.natDegree ≤ s.card ∧
      Ps.coeff s.card = 1 ∧
      (1 ≤ s.card → Ps.coeff (s.card - 1) = - ∑ j ∈ s, (a j + d)) := by
    intro s d
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      obtain ⟨hdeg, hlead, hsub⟩ := ih
      simp only [Finset.prod_insert hb, Finset.card_insert_of_notMem hb]
      set Ps := ∏ j ∈ s, (X - C (a j + d))
      have hd1 : (X - C (a b + d)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      refine ⟨(Polynomial.natDegree_mul_le).trans (by omega), ?_, ?_⟩
      · have heq : ((X - C (a b + d)) * Ps).coeff (s.card + 1) =
            (X * Ps).coeff (s.card + 1) - (C (a b + d) * Ps).coeff (s.card + 1) := by
          rw [sub_mul, Polynomial.coeff_sub]
        rw [heq, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hlead,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Ps.natDegree < s.card + 1)]
        ring
      · intro _
        rw [Finset.sum_insert hb, show s.card + 1 - 1 = s.card by omega]
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hlead]
        cases hc : s.card with
        | zero =>
          have he := Finset.card_eq_zero.mp hc
          simp [Ps, he]
        | succ m =>
          have hs' := hsub (by omega)
          rw [show s.card - 1 = m by omega] at hs'
          rw [Polynomial.coeff_X_mul, hs']
          ring
  obtain ⟨hPdeg, hPlead, hPsub⟩ := hP_expand Finset.univ 0
  obtain ⟨hP1deg, hP1lead, hP1sub⟩ := hP_expand Finset.univ 1
  simp only [Finset.card_univ, Fintype.card_fin, add_zero] at hPdeg hPlead hPsub hP1deg hP1lead hP1sub
  have hcomp_eq : P.comp (X - 1) = ∏ j : Fin r, (X - C (a j + 1)) := by
    simp only [P, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_one]
    refine Finset.prod_congr rfl fun j _ => by ring
  have hP2_sub : ∀ (s : Finset (Fin r)),
      let Ps0 := ∏ j ∈ s, (X - C (a j))
      let Ps1 := ∏ j ∈ s, (X - C (a j + 1))
      (X * (Ps0 - Ps1) - C (s.card : ℚ) * Ps0).natDegree ≤ s.card - 1 ∧
      (1 ≤ s.card → (X * (Ps0 - Ps1) - C (s.card : ℚ) * Ps0).coeff (s.card - 1) =
        ∑ j ∈ s, a j - (s.card : ℚ) * ((s.card : ℚ) - 1) / 2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      obtain ⟨hdeg, hcoeff⟩ := ih
      set Ps0 := ∏ j ∈ s, (X - C (a j))
      set Ps1 := ∏ j ∈ s, (X - C (a j + 1))
      set Qs := X * (Ps0 - Ps1) - C (s.card : ℚ) * Ps0
      obtain ⟨h0d, h0l, _⟩ := hP_expand s 0
      obtain ⟨h1d, h1l, _⟩ := hP_expand s 1
      simp only [add_zero] at h0d h0l
      have hQs_step :
          X * ((X - C (a b)) * Ps0 - (X - C (a b + 1)) * Ps1) - C ((s.card + 1 : ℕ) : ℚ) * ((X - C (a b)) * Ps0) =
          (X - C (a b)) * Qs + C (a b) * Ps0 + X * (Ps1 - Ps0) := by
        dsimp [Qs]; push_cast; simp only [map_add, map_one]; ring
      -- Wait: check exact identity!
      -- LHS = X^2(Ps0 - Ps1) - X*a_b*Ps0 + X*(a_b+1)*Ps1 - (c+1)*X*Ps0 + (c+1)*a_b*Ps0
      -- (X - a_b) * (X(Ps0 - Ps1) - c*Ps0) = X^2(Ps0-Ps1) - X*a_b*Ps0 + X*a_b*Ps1 - c*X*Ps0 + c*a_b*Ps0
      -- Diff LHS - RHS = X*Ps1 - X*Ps0 + a_b*Ps0 = X*(Ps1 - Ps0) + a_b*Ps0! EXACT!!
      simp only [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, Finset.sum_insert hb]
      rw [hQs_step]
      have hD_deg : (Ps1 - Ps0).natDegree ≤ s.card - 1 := by
        by_cases hc : s.card = 0
        · have := Finset.card_eq_zero.mp hc
          simp [Ps0, Ps1, this]
        · refine Polynomial.natDegree_le_of_degree_le ?_
          rw [Polynomial.degree_le_iff_coeff_zero]
          intro m hm
          have hmc : s.card ≤ m := by
            have : s.card - 1 < m := by exact_mod_cast hm
            omega
          rw [Polynomial.coeff_sub]
          rcases eq_or_lt_of_le hmc with rfl | hgt
          · rw [h1l, h0l]; ring
          · have h1d' : Ps1.natDegree ≤ s.card := h1d
            have h0d' : Ps0.natDegree ≤ s.card := h0d
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Ps1.natDegree < m),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Ps0.natDegree < m), sub_zero]
      have hX_D_deg : (X * (Ps1 - Ps0)).natDegree ≤ s.card := by
        by_cases hz : Ps1 - Ps0 = 0
        · simp [hz]
        · exact (Polynomial.natDegree_mul_le).trans (by
            have : 1 ≤ s.card := by
              by_contra h0; push Not at h0
              have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
              exact hz (by simp [Ps0, Ps1, he])
            rw [Polynomial.natDegree_X]; omega)
      have hres_deg : ((X - C (a b)) * Qs + C (a b) * Ps0 + X * (Ps1 - Ps0)).natDegree ≤ s.card := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hX_D_deg)
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · by_cases hc : s.card = 0
          · have he : s = ∅ := Finset.card_eq_zero.mp hc
            have hq0 : Qs = 0 := by simp [Qs, Ps0, Ps1, he]
            rw [hq0, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
          · refine (Polynomial.natDegree_mul_le).trans ?_
            have hxb : (X - C (a b)).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
            omega
        · exact (Polynomial.natDegree_C_mul_le _ _).trans h0d
      refine ⟨by simpa using hres_deg, fun _ => ?_⟩
      rw [show s.card + 1 - 1 = s.card by omega]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, h0l]
      cases hc : s.card with
      | zero =>
        have he : s = ∅ := Finset.card_eq_zero.mp hc
        simp [Qs, Ps0, Ps1, he]
      | succ m =>
        have h1_c : ((X - C (a b)) * Qs).coeff (m + 1) = ∑ j ∈ s, a j - ((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) - 1) / 2 := by
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Qs.natDegree < m + 1)]
          have := hcoeff (by omega)
          rw [show s.card - 1 = m by omega, hc] at this
          rw [this]; ring
        have h2_c : (X * (Ps1 - Ps0)).coeff (m + 1) = - ((m + 1 : ℕ) : ℚ) := by
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_sub]
          obtain ⟨_, _, h0s⟩ := hP_expand s 0
          obtain ⟨_, _, h1s⟩ := hP_expand s 1
          simp only [add_zero] at h0s h1s
          rw [show m = s.card - 1 by omega, h1s (by omega), h0s (by omega)]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          simp [hc]
        rw [h1_c, h2_c]; push_cast; ring
  have hQ_eq : Q = X * (P - ∏ j : Fin r, (X - C (a j + 1))) - C (r : ℚ) * P := by
    simp [Q, hcomp_eq]
  obtain ⟨hQdeg, hQcoeff⟩ := hP2_sub Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hQdeg hQcoeff
  rw [← hQ_eq] at hQdeg hQcoeff
  have hQ_deg_lt : Q.degree < (Finset.univ : Finset (Fin r)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    by_cases hz : Q = 0
    · simp [hz]
    · rw [Polynomial.degree_eq_natDegree hz]
      exact_mod_cast (by omega : Q.natDegree < r)
  have hlag := Lagrange.eq_interpolate (s := Finset.univ) (v := a) hinj.injOn hQ_deg_lt
  have hcoeff_lag := congrArg (fun p : ℚ[X] => p.coeff (r - 1)) hlag
  rw [hQcoeff hr] at hcoeff_lag
  rw [hcoeff_lag]
  unfold Lagrange.interpolate
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul]
  unfold Lagrange.basis
  have hbasis_coeff : (∏ j ∈ Finset.univ.erase k, Lagrange.basisDivisor (a k) (a j)).coeff (r - 1) =
      ∏ j ∈ Finset.univ.erase k, (a k - a j)⁻¹ := by
    have hprod_rew : ∏ j ∈ Finset.univ.erase k, Lagrange.basisDivisor (a k) (a j) =
        C (∏ j ∈ Finset.univ.erase k, (a k - a j)⁻¹) * ∏ j ∈ Finset.univ.erase k, (X - C (a j)) := by
      unfold Lagrange.basisDivisor
      rw [map_prod, ← Finset.prod_mul_distrib]
    rw [hprod_rew, Polynomial.coeff_C_mul]
    obtain ⟨_, hlead_e, _⟩ := hP_expand (Finset.univ.erase k) 0
    simp only [add_zero, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at hlead_e
    rw [hlead_e, mul_one]
  rw [hbasis_coeff]
  have hQk : Q.eval (a k) = a k * ∏ j ∈ Finset.univ.erase k, (a k - 1 - a j) := by
    have hPk : P.eval (a k) = 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    have hPk1 : (P.comp (X - 1)).eval (a k) = - ∏ j ∈ Finset.univ.erase k, (a k - 1 - a j) := by
      simp only [P, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_prod, Polynomial.eval_C]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      ring
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      hPk, hPk1]
    ring
  rw [hQk, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1

/-- Exact Frobenius dimension in `ℚ` from a beta-number list `a : List ℕ`. -/
private def frobQ (n : ℕ) (a : List ℕ) : ℚ :=
  (n.factorial : ℚ) *
    (∏ i ∈ range a.length, ∏ t ∈ Ioo i a.length, ((a.getD i 0 : ℚ) - (a.getD t 0 : ℚ))) /
    (∏ i ∈ range a.length, ((a.getD i 0).factorial : ℚ))

private def betaList (l : List ℕ) : List ℕ :=
  (List.range l.length).map (beta l)

private lemma betaList_length (l : List ℕ) : (betaList l).length = l.length := by
  simp [betaList]

private lemma betaList_getD (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (betaList l).getD i 0 = beta l i := by
  simp [betaList, List.getD_eq_getElem, hi]

private lemma frobQ_eq_div {n : ℕ} {l : List ℕ} (hl : IsPart n l) :
    (n.factorial : ℚ) / (hookProd l : ℚ) = frobQ n (betaList l) := by
  obtain ⟨hp, hs, hsum⟩ := hl
  have hf := frobenius_hookProd hp hs
  have hfQ : (hookProd l : ℚ) *
      (∏ i ∈ range l.length, ∏ t ∈ Ioo i l.length, ((beta l i : ℚ) - (beta l t : ℚ))) =
      ∏ i ∈ range l.length, ((beta l i).factorial : ℚ) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) hf
    push_cast at this
    convert this using 2
    refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun t ht => ?_
    simp only [Finset.mem_Ioo] at ht
    have hlt : beta l t ≤ beta l i := (beta_strictAnti hs ht.1 ht.2).le
    exact (Nat.cast_sub hlt (R := ℚ)).symm
  have hhp_pos : 0 < hookProd l := by
    by_contra hz; simp only [not_lt, Nat.le_zero] at hz
    rw [hz, zero_mul] at hf
    have hpos : 0 < ∏ i ∈ range l.length, (beta l i).factorial :=
      Finset.prod_pos fun i _ => Nat.factorial_pos _
    omega
  have hfac_ne : (∏ i ∈ range l.length, ((beta l i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  unfold frobQ
  rw [betaList_length]
  have hnum : (∏ i ∈ range l.length, ∏ t ∈ Ioo i l.length, (((betaList l).getD i 0 : ℚ) - ((betaList l).getD t 0 : ℚ))) =
      ∏ i ∈ range l.length, ∏ t ∈ Ioo i l.length, ((beta l i : ℚ) - (beta l t : ℚ)) := by
    refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun t ht => ?_
    simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ioo] at ht
    rw [betaList_getD l hi, betaList_getD l ht.2]
  have hden : (∏ i ∈ range l.length, (((betaList l).getD i 0).factorial : ℚ)) =
      ∏ i ∈ range l.length, ((beta l i).factorial : ℚ) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [betaList_getD l (Finset.mem_range.mp hi)]
  rw [hnum, hden]
  have hhp_ne : (hookProd l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hhp_pos.ne'
  rw [div_eq_div_iff hhp_ne hfac_ne]
  linear_combination (n.factorial : ℚ) * hfQ.symm

/-- Remove one box from row `k` of a partition `l`, dropping a trailing `0` if `l[k] = 1`. -/
private def remAt (l : List ℕ) (k : ℕ) : List ℕ :=
  (l.set k (l.getD k 0 - 1)).filter (· ≠ 0)

/-- Removable corner row indices of `l`. -/
private def remCorners (l : List ℕ) : Finset ℕ :=
  (range l.length).filter (fun k => k + 1 = l.length ∨ l.getD (k + 1) 0 < l.getD k 0)

private lemma isPart_remAt {n : ℕ} {l : List ℕ} (hl : IsPart n l) {k : ℕ} (hk : k ∈ remCorners l) :
    IsPart (n - 1) (remAt l k) := by
  obtain ⟨hp, hs, hsum⟩ := hl
  simp only [remCorners, Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨hk_lt, hdrop⟩ := hk
  have hset_pw : (l.set k (l.getD k 0 - 1)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem] at hs ⊢
    intro i j hi hj hij
    rw [List.length_set] at hi hj
    rw [List.getElem_set, List.getElem_set]
    by_cases hik : k = i
    · subst hik
      simp only [↓reduceIte, show k ≠ j by omega]
      have h1 : l[j] ≤ l[k + 1] := by
        by_cases hj1 : j = k + 1
        · subst hj1; exact le_rfl
        · exact hs (k + 1) j (by omega) hj (by omega)
      rcases hdrop with hlast | hlt
      · omega
      · have hlk : l.getD k 0 = l[k] := List.getD_eq_getElem l 0 hk_lt
        have hlk1 : l.getD (k + 1) 0 = l[k + 1] := List.getD_eq_getElem l 0 (by omega)
        change l.getD k 0 - 1 ≥ l[j]
        rw [hlk] at hlt ⊢; rw [hlk1] at hlt; omega
    · by_cases hjk : k = j
      · subst hjk
        simp only [hik, ↓reduceIte]
        have := hs i k hi hk_lt hij
        change l[i] ≥ l.getD k 0 - 1
        rw [show l.getD k 0 = l[k] from List.getD_eq_getElem l 0 hk_lt]; omega
      · simp only [hik, hjk, ↓reduceIte]
        exact hs i j hi hj hij
  have hsum_set : (l.set k (l.getD k 0 - 1)).sum = n - 1 := by
    have hadd := sum_set_sub_one l k hk_lt (getD_pos hp hk_lt)
    omega
  refine ⟨fun x hx => by
    simp only [remAt, List.mem_filter, decide_eq_true_eq] at hx; omega, ?_, ?_⟩
  · exact hset_pw.filter _
  · rw [remAt, ← hsum_set, sum_filter_ne_zero]

private lemma frobQ_set_dec (n : ℕ) (hn : 1 ≤ n) (a : List ℕ) (k : ℕ) (hk : k < a.length)
    (hpos : 0 < a.getD k 0) (hinj : Set.InjOn (fun i => a.getD i 0) (Set.Iio a.length)) :
    frobQ (n - 1) (a.set k (a.getD k 0 - 1)) =
      frobQ n a * (1 / (n : ℚ)) * (a.getD k 0 : ℚ) *
        ∏ j ∈ (range a.length).erase k, (((a.getD k 0 : ℚ) - 1 - (a.getD j 0 : ℚ)) / ((a.getD k 0 : ℚ) - (a.getD j 0 : ℚ))) := by
  set a' := a.set k (a.getD k 0 - 1)
  have hlen : a'.length = a.length := List.length_set
  have ha'_eq : ∀ i < a.length, (a'.getD i 0 : ℚ) = if i = k then (a.getD k 0 : ℚ) - 1 else (a.getD i 0 : ℚ) := by
    intro i hi
    rw [show a'.getD i 0 = if k = i then a.getD k 0 - 1 else a.getD i 0 from getD_set_eq a k _ i hi]
    by_cases he : i = k
    · subst he; simp only [↓reduceIte]; exact_mod_cast (Nat.cast_sub hpos (R := ℚ))
    · simp only [Ne.symm he, he, ↓reduceIte]
  -- Compare denominators
  have hden :
      (∏ i ∈ range a.length, ((a'.getD i 0).factorial : ℚ)) * (a.getD k 0 : ℚ) =
      ∏ i ∈ range a.length, ((a.getD i 0).factorial : ℚ) := by
    have h1 := Finset.prod_erase_mul (range a.length) (fun i => ((a'.getD i 0).factorial : ℚ)) (Finset.mem_range.mpr hk)
    have h2 := Finset.prod_erase_mul (range a.length) (fun i => ((a.getD i 0).factorial : ℚ)) (Finset.mem_range.mpr hk)
    have her : ∏ i ∈ (range a.length).erase k, ((a'.getD i 0).factorial : ℚ) =
        ∏ i ∈ (range a.length).erase k, ((a.getD i 0).factorial : ℚ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      rw [show a'.getD i 0 = if k = i then a.getD k 0 - 1 else a.getD i 0 from getD_set_eq a k _ i hi.2,
        if_neg (Ne.symm hi.1)]
    have hkfac : ((a'.getD k 0).factorial : ℚ) * (a.getD k 0 : ℚ) = ((a.getD k 0).factorial : ℚ) := by
      rw [show a'.getD k 0 = if k = k then a.getD k 0 - 1 else a.getD k 0 from getD_set_eq a k _ k hk,
        if_pos rfl]
      have hsub : a.getD k 0 = (a.getD k 0 - 1) + 1 := by omega
      conv_rhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul]
      rw [Nat.sub_add_cancel hpos]; ring
    rw [← h1, mul_assoc, hkfac, her, h2]
  -- Compare Vandermonde products: factor out `j ≠ k` pairs vs pairs involving `k`
  have hvand :
      (∏ i ∈ range a.length, ∏ t ∈ Ioo i a.length, ((a'.getD i 0 : ℚ) - (a'.getD t 0 : ℚ))) =
      (∏ i ∈ range a.length, ∏ t ∈ Ioo i a.length, ((a.getD i 0 : ℚ) - (a.getD t 0 : ℚ))) *
        ∏ j ∈ (range a.length).erase k, (((a.getD k 0 : ℚ) - 1 - (a.getD j 0 : ℚ)) / ((a.getD k 0 : ℚ) - (a.getD j 0 : ℚ))) := by
    let pairs := (range a.length).sigma fun i => Ioo i a.length
    have hrew : ∀ (f : ℕ → ℚ),
        ∏ i ∈ range a.length, ∏ t ∈ Ioo i a.length, (f i - f t) =
        ∏ p ∈ pairs, (f p.1 - f p.2) := fun f => (Finset.prod_sigma (range a.length) (fun i => Ioo i a.length) (fun p => f p.1 - f p.2)).symm
    rw [hrew (fun i => (a'.getD i 0 : ℚ)), hrew (fun i => (a.getD i 0 : ℚ))]
    let hit : Finset (Σ _ : ℕ, ℕ) := pairs.filter (fun p => p.1 = k ∨ p.2 = k)
    let miss : Finset (Σ _ : ℕ, ℕ) := pairs.filter (fun p => ¬ (p.1 = k ∨ p.2 = k))
    have hpart : ∀ (g : (Σ _ : ℕ, ℕ) → ℚ), ∏ p ∈ pairs, g p = (∏ p ∈ miss, g p) * (∏ p ∈ hit, g p) := fun g => by
      rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not pairs (fun p => p.1 = k ∨ p.2 = k) g).symm
    rw [hpart, hpart]
    have hmiss : ∏ p ∈ miss, ((a'.getD p.1 0 : ℚ) - (a'.getD p.2 0 : ℚ)) =
        ∏ p ∈ miss, ((a.getD p.1 0 : ℚ) - (a.getD p.2 0 : ℚ)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      simp only [miss, pairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp
      rw [ha'_eq p.1 hp.1.1, ha'_eq p.2 hp.1.2.2, if_neg (fun h => hp.2 (Or.inl h)), if_neg (fun h => hp.2 (Or.inr h))]
    have hhit_map : ∀ (f : ℕ → ℚ),
        ∏ p ∈ hit, (f p.1 - f p.2) =
        ∏ j ∈ (range a.length).erase k, (if j < k then f j - f k else f k - f j) := by
      intro f
      refine Finset.prod_bij (fun p _ => if p.1 = k then p.2 else p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [hit, pairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp
        simp only [Finset.mem_erase, Finset.mem_range]
        split_ifs with h1 <;> omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [hit, pairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp₁ hp₂
        rcases p₁ with ⟨i₁, t₁⟩; rcases p₂ with ⟨i₂, t₂⟩
        dsimp at heq hp₁ hp₂
        split_ifs at heq <;> first | (congr 1 <;> omega) | omega
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_range] at hj
        by_cases hjk : j < k
        · refine ⟨⟨j, k⟩, ?_, ?_⟩
          · simp only [hit, pairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
            exact ⟨⟨hj.2, hjk, hk⟩, Or.inr trivial⟩
          · simp [show j ≠ k by omega]
        · refine ⟨⟨k, j⟩, ?_, ?_⟩
          · simp only [hit, pairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
            exact ⟨⟨hk, lt_of_le_of_ne (not_lt.mp hjk) (Ne.symm hj.1), hj.2⟩, Or.inl trivial⟩
          · simp
      · intro p hp
        simp only [hit, pairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp
        rcases hp.2 with h1 | h2
        · simp [h1, show ¬ p.2 < k by omega]
        · simp [h2, show p.1 ≠ k by omega, hp.1.2.1.trans_eq h2]
    rw [hmiss, hhit_map (fun i => (a'.getD i 0 : ℚ)), hhit_map (fun i => (a.getD i 0 : ℚ)),
      mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hj
    have hne : (a.getD k 0 : ℚ) - (a.getD j 0 : ℚ) ≠ 0 := by
      intro hz
      exact hj.1 (hinj hj.2 hk (by exact_mod_cast (sub_eq_zero.mp hz).symm))
    have hne' : (a.getD j 0 : ℚ) - (a.getD k 0 : ℚ) ≠ 0 := by
      intro hz; apply hne; linarith
    rw [ha'_eq k hk, ha'_eq j hj.2, if_pos rfl, if_neg hj.1]
    split_ifs <;> field_simp [hne, hne'] <;> ring
  unfold frobQ
  rw [hlen, hvand]
  have hfac_n : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [Nat.sub_add_cancel hn]
  have hden_ne : (∏ i ∈ range a.length, ((a.getD i 0).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden'_ne : (∏ i ∈ range a.length, ((a'.getD i 0).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hak_ne : (a.getD k 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hden_eq : (∏ i ∈ range a.length, ((a'.getD i 0).factorial : ℚ)) =
      (∏ i ∈ range a.length, ((a.getD i 0).factorial : ℚ)) / (a.getD k 0 : ℚ) := by
    rw [eq_div_iff hak_ne]; exact hden
  rw [hden_eq, hfac_n]
  field_simp [hden_ne, hn_ne, hak_ne]

/-- Dropping a trailing `0` from a strictly decreasing beta-list and subtracting `1` from the rest
    preserves `frobQ`. -/
private lemma frobQ_drop_zero (n : ℕ) (a : List ℕ) (hlen : 1 ≤ a.length)
    (hlast : a.getD (a.length - 1) 0 = 0)
    (hpos : ∀ i < a.length - 1, 0 < a.getD i 0) :
    frobQ n a = frobQ n (a.dropLast.map (· - 1)) := by
  set b := a.dropLast.map (· - 1)
  have hblen : b.length = a.length - 1 := by simp [b, List.length_dropLast]
  have hb_get : ∀ i < a.length - 1, b.getD i 0 = a.getD i 0 - 1 := by
    intro i hi
    have h1 : i < a.dropLast.length := by simp [List.length_dropLast]; omega
    rw [List.getD_eq_getElem b 0 (by rw [hblen]; exact hi)]
    simp only [b, List.getElem_map, List.getElem_dropLast]
    rw [List.getD_eq_getElem a 0 (by omega)]
  have hb_cast : ∀ i < a.length - 1, (b.getD i 0 : ℚ) = (a.getD i 0 : ℚ) - 1 := by
    intro i hi
    rw [hb_get i hi]
    exact_mod_cast (Nat.cast_sub (hpos i hi) (R := ℚ))
  have hnum :
      (∏ i ∈ range a.length, ∏ t ∈ Ioo i a.length, ((a.getD i 0 : ℚ) - (a.getD t 0 : ℚ))) =
      (∏ i ∈ range (a.length - 1), ∏ t ∈ Ioo i (a.length - 1), ((b.getD i 0 : ℚ) - (b.getD t 0 : ℚ))) *
        ∏ i ∈ range (a.length - 1), (a.getD i 0 : ℚ) := by
    conv_lhs => rw [show a.length = (a.length - 1) + 1 by omega, Finset.prod_range_succ]
    simp only [show Ioo (a.length - 1) (a.length - 1 + 1) = ∅ by ext x; simp,
      Finset.prod_empty, mul_one]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < a.length - 1 := Finset.mem_range.mp hi
    have hIoo : Ioo i (a.length - 1 + 1) = insert (a.length - 1) (Ioo i (a.length - 1)) := by
      ext t; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hIoo, Finset.prod_insert (by simp), hlast, Nat.cast_zero, sub_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    simp only [Finset.mem_Ioo] at ht
    rw [hb_cast i hi', hb_cast t ht.2]; ring
  have hden :
      (∏ i ∈ range a.length, ((a.getD i 0).factorial : ℚ)) =
      (∏ i ∈ range (a.length - 1), ((b.getD i 0).factorial : ℚ)) *
        ∏ i ∈ range (a.length - 1), (a.getD i 0 : ℚ) := by
    conv_lhs => rw [show a.length = (a.length - 1) + 1 by omega, Finset.prod_range_succ]
    rw [hlast, Nat.factorial_zero, Nat.cast_one, mul_one, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < a.length - 1 := Finset.mem_range.mp hi
    have hsub : a.getD i 0 = (a.getD i 0 - 1) + 1 := by have := hpos i hi'; omega
    rw [hb_get i hi']
    conv_lhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul]
    rw [Nat.sub_add_cancel (hpos i hi')]; ring
  have hpos_ne : (∏ i ∈ range (a.length - 1), (a.getD i 0 : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => Nat.cast_ne_zero.mpr (hpos i (Finset.mem_range.mp hi)).ne'
  unfold frobQ
  rw [hblen, hnum, hden]
  have hbden_ne : (∏ i ∈ range (a.length - 1), ((b.getD i 0).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpos_ne, hbden_ne]

/-- **Branching rule for `hookProd` & exact divisibility:**
    for every partition `l` of `n`, `hookProd l ∣ n!` and
    `dim l = ∑ k ∈ remCorners l, dim (remAt l k)` (when `1 ≤ n`). -/
private lemma hookProd_dvd_and_branch : ∀ (n : ℕ) (l : List ℕ), IsPart n l →
    hookProd l ∣ n.factorial ∧
    (1 ≤ n → dim l = ∑ k ∈ remCorners l, dim (remAt l k))
  | 0, l, hl => by
    have he : l = [] := by
      cases l with
      | nil => rfl
      | cons a t => have := hl.1 a (by simp); have := hl.2.2; simp at this; omega
    subst he; simp [hookProd]
  | n + 1, l, hl => by
    have hr_pos : 1 ≤ l.length := by
      cases l with
      | nil => have := hl.2.2; simp at this
      | cons _ _ => simp
    have hsum_beta : ∑ k : Fin l.length, (beta l k.val : ℚ) - (l.length : ℚ) * ((l.length : ℚ) - 1) / 2 =
        ((n + 1 : ℕ) : ℚ) := by
      have hnat : 2 * (∑ k ∈ range l.length, beta l k) = 2 * (n + 1) + l.length * (l.length - 1) := by
        have h1 : ∑ k ∈ range l.length, beta l k =
            ∑ k ∈ range l.length, (l.getD k 0) + ∑ k ∈ range l.length, (l.length - 1 - k) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => by
            have := Finset.mem_range.mp hk; unfold beta; omega
        have hl_sum : ∑ k ∈ range l.length, l.getD k 0 = n + 1 := by
          have : ∑ k ∈ range l.length, l.getD k 0 = l.sum := by
            clear h1 hl hr_pos
            induction l with
            | nil => simp
            | cons a t ih =>
              rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
              simp only [List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]
          rw [this, hl.2.2]
        have htri : 2 * ∑ k ∈ range l.length, (l.length - 1 - k) = l.length * (l.length - 1) := by
          have hrev : ∑ k ∈ range l.length, (l.length - 1 - k) = ∑ k ∈ range l.length, k := by
            refine Finset.sum_bij (fun k _ => l.length - 1 - k) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
            · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_range] at hk₁ hk₂; omega
            · intro j hj; simp only [Finset.mem_range] at hj; exact ⟨l.length - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
          rw [hrev]
          have := Finset.sum_range_id_mul_two l.length
          linarith
        rw [h1, hl_sum]; linarith
      have hcast : ∑ k : Fin l.length, (beta l k.val : ℚ) = ∑ k ∈ range l.length, (beta l k : ℚ) :=
        Fin.sum_univ_eq_sum_range (fun k => (beta l k : ℚ)) l.length
      rw [hcast]
      have hq : 2 * ∑ k ∈ range l.length, (beta l k : ℚ) =
          2 * ((n + 1 : ℕ) : ℚ) + (l.length : ℚ) * ((l.length : ℚ) - 1) := by
        have := congrArg (fun x : ℕ => (x : ℚ)) hnat
        push_cast [Nat.cast_sub hr_pos] at this ⊢
        linarith
      linarith
    have hinj : Function.Injective (fun k : Fin l.length => (beta l k.val : ℚ)) := by
      intro i j heq
      dsimp only at heq
      have heqN : beta l i.val = beta l j.val := by exact_mod_cast heq
      exact Fin.ext (beta_inj hl.2.1 i.isLt j.isLt heqN)
    have hlag := lagrange_branching hr_pos (fun k : Fin l.length => (beta l k.val : ℚ)) hinj
    rw [hsum_beta] at hlag
    -- Multiply by `frobQ (n+1) (betaList l) / (n+1)`!
    have hstep_sum :
        frobQ (n + 1) (betaList l) =
        ∑ k ∈ range l.length,
          if k ∈ remCorners l then frobQ n (betaList (remAt l k)) else 0 := by
      have hn1_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc frobQ (n + 1) (betaList l)
          = frobQ (n + 1) (betaList l) * (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1 : ℕ) : ℚ) := by
              field_simp [hn1_ne]
        _ = frobQ (n + 1) (betaList l) * (1 / ((n + 1 : ℕ) : ℚ)) *
              ∑ k : Fin l.length, (beta l k.val : ℚ) *
                ∏ j ∈ Finset.univ.erase k, (((beta l k.val : ℚ) - 1 - (beta l j.val : ℚ)) /
                  ((beta l k.val : ℚ) - (beta l j.val : ℚ))) := by rw [hlag]
        _ = ∑ k ∈ range l.length,
              frobQ n ((betaList l).set k ((betaList l).getD k 0 - 1)) := by
              rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk_lt : k.val < (betaList l).length := by rw [betaList_length]; exact k.isLt
              have hbk_pos : 0 < (betaList l).getD k.val 0 := by
                rw [betaList_getD l k.isLt]; unfold beta
                have := getD_pos hl.1 k.isLt; omega
              have hinj' : Set.InjOn (fun i => (betaList l).getD i 0) (Set.Iio (betaList l).length) := by
                intro i hi j hj heq
                dsimp only at heq
                rw [betaList_length] at hi hj
                rw [betaList_getD l hi, betaList_getD l hj] at heq
                exact beta_inj hl.2.1 hi hj heq
              have hdec := frobQ_set_dec (n + 1) (by omega) (betaList l) k.val hk_lt hbk_pos hinj'
              simp only [Nat.add_sub_cancel] at hdec
              rw [hdec, betaList_length, betaList_getD l k.isLt]
              have hpeq :
                  ∏ j ∈ Finset.univ.erase k, (((beta l k.val : ℚ) - 1 - (beta l j.val : ℚ)) /
                    ((beta l k.val : ℚ) - (beta l j.val : ℚ))) =
                  ∏ j ∈ (range l.length).erase k.val, (((beta l k.val : ℚ) - 1 - ((betaList l).getD j 0 : ℚ)) /
                    ((beta l k.val : ℚ) - ((betaList l).getD j 0 : ℚ))) := by
                refine Finset.prod_bij (fun (j : Fin l.length) _ => j.val) ?_ ?_ ?_ ?_
                · intro j hj
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_range] at hj ⊢
                  exact ⟨fun h => hj (Fin.ext h), j.isLt⟩
                · intro j₁ _ j₂ _ h; exact Fin.ext h
                · intro j hj
                  simp only [Finset.mem_erase, Finset.mem_range] at hj
                  exact ⟨⟨j, hj.2⟩, Finset.mem_erase.mpr ⟨fun h => hj.1 (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩
                · intro j _; rw [betaList_getD l j.isLt]
              rw [hpeq]; ring
        _ = _ := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk_lt : k < l.length := Finset.mem_range.mp hk
              by_cases hrem : k ∈ remCorners l
              · rw [if_pos hrem]
                have hpos_lk : 0 < l.getD k 0 := getD_pos hl.1 hk_lt
                by_cases h1 : l.getD k 0 = 1
                · -- Must be the last row!
                  have hlast_idx : k = l.length - 1 := by
                    simp only [remCorners, Finset.mem_filter, Finset.mem_range] at hrem
                    rcases hrem.2 with hlast | hlt
                    · omega
                    · by_cases hlt1 : k + 1 < l.length
                      · have hpos1 := getD_pos hl.1 hlt1; omega
                      · omega
                  subst hlast_idx
                  have hset_last : ((betaList l).set (l.length - 1) ((betaList l).getD (l.length - 1) 0 - 1)).getD (l.length - 1) 0 = 0 := by
                    rw [getD_set_eq (betaList l) _ _ _ (by rw [betaList_length]; exact hk_lt), if_pos rfl,
                      betaList_getD l hk_lt]
                    unfold beta; omega
                  have hset_pos : ∀ i < ((betaList l).set (l.length - 1) ((betaList l).getD (l.length - 1) 0 - 1)).length - 1,
                      0 < ((betaList l).set (l.length - 1) ((betaList l).getD (l.length - 1) 0 - 1)).getD i 0 := by
                    intro i hi
                    rw [List.length_set, betaList_length] at hi
                    rw [getD_set_eq (betaList l) _ _ _ (by rw [betaList_length]; omega),
                      if_neg (show l.length - 1 ≠ i by omega), betaList_getD l (by omega)]
                    unfold beta; have := getD_pos hl.1 (by omega : i < l.length); omega
                  rw [frobQ_drop_zero n _ (by rw [List.length_set, betaList_length]; omega) (by rw [List.length_set, betaList_length]; exact hset_last) hset_pos]
                  congr 1
                  -- Show `remAt l (l.length - 1) = l.dropLast` and `betaList l.dropLast = (a.dropLast).map (· - 1)`!
                  have hrem_eq : remAt l (l.length - 1) = l.dropLast := by
                    have hdrop : l.set (l.length - 1) 0 = l.dropLast ++ [0] := by
                      clear hset_last hset_pos hrem hlag hsum_beta hinj
                      apply List.ext_getElem (by simp; omega)
                      intro i hi1 hi2
                      simp only [List.length_set] at hi1
                      rw [List.getElem_set]
                      by_cases he : i = l.length - 1
                      · subst he
                        rw [if_pos rfl, List.getElem_append_right (by simp)]
                        simp
                      · rw [if_neg (Ne.symm he), List.getElem_append_left (by simp; omega), List.getElem_dropLast]
                    unfold remAt; rw [h1, Nat.sub_self, hdrop, List.filter_append]
                    have hfilt_dl : l.dropLast.filter (fun x => decide (x ≠ 0)) = l.dropLast := by
                      rw [List.filter_eq_self]
                      intro x hx
                      exact decide_eq_true (hl.1 x (List.dropLast_subset l hx)).ne'
                    rw [hfilt_dl]; simp
                  rw [hrem_eq]
                  apply List.ext_getElem
                  · simp [betaList_length, List.length_dropLast]
                  · intro i hi1 hi2
                    simp only [List.length_map, List.length_dropLast, List.length_set, betaList_length] at hi1 hi2
                    rw [List.getElem_map, List.getElem_dropLast, List.getElem_set,
                      if_neg (show l.length - 1 ≠ i by omega)]
                    simp only [betaList, List.getElem_map, List.getElem_range, beta, List.length_dropLast]
                    rw [getD_dropLast_eq l i hi2]
                    have := getD_pos hl.1 (by omega : i < l.length)
                    rw [List.getD_eq_getElem l 0 (by omega : i < l.length)] at this ⊢
                    omega
                · -- `l[k] ≥ 2`, so `remAt l k = l.set k (l[k] - 1)` has the same length!
                  have hrem_eq : remAt l k = l.set k (l.getD k 0 - 1) := by
                    unfold remAt
                    rw [List.filter_eq_self]
                    intro x hx
                    rw [List.mem_iff_getElem] at hx
                    obtain ⟨i, hi, rfl⟩ := hx
                    rw [List.length_set] at hi
                    rw [List.getElem_set]
                    split_ifs with he
                    · exact decide_eq_true (by omega)
                    · exact decide_eq_true (hl.1 _ (List.getElem_mem hi)).ne'
                  rw [hrem_eq]
                  congr 1
                  apply List.ext_getElem
                  · simp [betaList_length, List.length_set]
                  · intro i hi1 hi2
                    simp only [List.length_set, betaList_length] at hi1 hi2
                    simp only [List.getElem_set, betaList, List.getElem_map, List.getElem_range, beta, List.length_set]
                    rw [getD_set_eq l k (l.getD k 0 - 1) i hi1]
                    by_cases hik : k = i
                    · subst hik
                      rw [if_pos rfl, if_pos rfl]
                      have := getD_pos hl.1 hi1
                      have hset_v : (l.set k (l.getD k 0 - 1)).getD k 0 = l.getD k 0 - 1 := by
                        rw [getD_set_eq l k _ k hi1, if_pos rfl]
                      rw [List.getD_eq_getElem _ _ (by simp [hi1]), List.getElem_map, List.getElem_range]
                      simp only [beta, hset_v, List.getD_eq_getElem l 0 hi1] at this ⊢; omega
                    · rw [if_neg hik, if_neg hik]
              · rw [if_neg hrem]
                simp only [remCorners, Finset.mem_filter, Finset.mem_range, not_and, not_or, not_lt] at hrem
                have ⟨hnotlast, hge⟩ := hrem hk_lt
                have hlt1 : k + 1 < l.length := by omega
                have hle1 : l.getD (k + 1) 0 ≤ l.getD k 0 := getD_antitone hl.2.1 (by omega)
                have heq_row : l.getD (k + 1) 0 = l.getD k 0 := by omega
                -- Then `beta' k = beta k - 1 = beta (k + 1) = beta' (k + 1)`, so Vandermonde has a 0 factor!
                unfold frobQ
                have hzero : ∏ i ∈ range ((betaList l).set k ((betaList l).getD k 0 - 1)).length,
                    ∏ t ∈ Ioo i ((betaList l).set k ((betaList l).getD k 0 - 1)).length,
                      ((((betaList l).set k ((betaList l).getD k 0 - 1)).getD i 0 : ℚ) -
                        (((betaList l).set k ((betaList l).getD k 0 - 1)).getD t 0 : ℚ)) = 0 := by
                  rw [List.length_set, betaList_length]
                  refine Finset.prod_eq_zero hk ?_
                  refine Finset.prod_eq_zero (Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self k, hlt1⟩) ?_
                  rw [getD_set_eq (betaList l) _ _ _ (by rw [betaList_length]; exact hk_lt),
                    getD_set_eq (betaList l) _ _ _ (by rw [betaList_length]; exact hlt1),
                    if_pos rfl, if_neg (show k ≠ k + 1 by omega),
                    betaList_getD l hk_lt, betaList_getD l hlt1]
                  unfold beta
                  have hlk : 0 < l.getD k 0 := getD_pos hl.1 hk_lt
                  have heq_b : l.getD k 0 + l.length - 1 - k - 1 = l.getD (k + 1) 0 + l.length - 1 - (k + 1) := by omega
                  show ((l.getD k 0 + l.length - 1 - k - 1 : ℕ) : ℚ) -
                      ((l.getD (k + 1) 0 + l.length - 1 - (k + 1) : ℕ) : ℚ) = 0
                  rw [heq_b, sub_self]
                rw [hzero, mul_zero, zero_div]
    rw [← Finset.sum_filter] at hstep_sum
    have hfilt_eq : (range l.length).filter (· ∈ remCorners l) = remCorners l := by
      ext k; simp only [Finset.mem_filter, remCorners, Finset.mem_range]; tauto
    rw [hfilt_eq] at hstep_sum
    have hih_sum : ∑ k ∈ remCorners l, frobQ n (betaList (remAt l k)) =
        ((∑ k ∈ remCorners l, dim (remAt l k) : ℕ) : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hp_rem := isPart_remAt hl hk
      simp only [Nat.add_sub_cancel] at hp_rem
      obtain ⟨hdvd_rem, _⟩ := hookProd_dvd_and_branch n (remAt l k) hp_rem
      rw [← frobQ_eq_div hp_rem]
      unfold dim
      rw [hp_rem.2.2]
      have hhp_ne : (hookProd (remAt l k) : ℚ) ≠ 0 := by
        intro hz
        have : hookProd (remAt l k) = 0 := by exact_mod_cast hz
        rw [this, zero_dvd_iff] at hdvd_rem
        exact Nat.factorial_ne_zero n hdvd_rem
      rw [Nat.cast_div hdvd_rem hhp_ne]
    rw [hih_sum, ← frobQ_eq_div hl] at hstep_sum
    have hhp_pos : 0 < hookProd l := by
      by_contra hz; simp only [not_lt, Nat.le_zero] at hz
      have := frobenius_hookProd hl.1 hl.2.1
      rw [hz, zero_mul] at this
      have hp' : 0 < ∏ i ∈ range l.length, (beta l i).factorial :=
        Finset.prod_pos fun i _ => Nat.factorial_pos _
      omega
    have hmul_eq : (n + 1).factorial = (∑ k ∈ remCorners l, dim (remAt l k)) * hookProd l := by
      have hhp_ne : (hookProd l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hhp_pos.ne'
      rw [div_eq_iff hhp_ne] at hstep_sum
      exact_mod_cast hstep_sum
    refine ⟨⟨∑ k ∈ remCorners l, dim (remAt l k), by linarith⟩, fun _ => ?_⟩
    conv_lhs => unfold dim
    rw [hl.2.2, hmul_eq, Nat.mul_div_cancel _ hhp_pos]

private lemma dim_eq_of_hookProd {n : ℕ} {l : List ℕ} (hl : IsPart n l) {d : ℕ}
    (h : d * hookProd l = n.factorial) : dim l = d := by
  unfold dim
  rw [hl.2.2, ← h, Nat.mul_div_cancel]
  by_contra hz; simp only [not_lt, Nat.le_zero] at hz
  rw [hz, mul_zero] at h
  exact Nat.factorial_ne_zero n h.symm

private lemma colLen_replicate_one (k j : ℕ) : colLen (List.replicate k 1) j = if j = 0 then k else 0 := by
  induction k with
  | zero => simp [colLen]
  | succ k ih =>
    simp only [List.replicate_succ, colLen, List.filter_cons]
    by_cases hj : j = 0
    · subst hj; simp only [show (0 : ℕ) < 1 by omega, decide_true, ↓reduceIte, List.length_cons]
      simpa [colLen] using congrArg (· + 1) ih
    · simp only [show ¬ (j < 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, hj]
      simpa [colLen, hj] using ih

private lemma colLen_cons (a : ℕ) (t : List ℕ) (j : ℕ) :
    colLen (a :: t) j = (if j < a then 1 else 0) + colLen t j := by
  unfold colLen
  rw [List.filter_cons]
  by_cases hj : j < a
  · simp [hj, Nat.add_comm]
  · simp [hj]

private lemma prod_Icc_eq_fac (m : ℕ) :
    ((List.range m).map (fun j => m - j)).prod = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons]
    simp only [Nat.sub_zero, Function.comp_def, Nat.succ_sub_succ_eq_sub, ih, Nat.factorial_succ]

private lemma dim_row (n : ℕ) (hn : 1 ≤ n) : dim [n] = 1 := by
  have hp : IsPart n [n] := ⟨by simp; omega, by simp, by simp⟩
  apply dim_eq_of_hookProd hp
  have hhp : hookProd [n] = n.factorial := by
    unfold hookProd
    simp only [List.length_singleton, List.range_one, List.map_singleton, List.prod_singleton,
      List.getD_cons_zero]
    have : ∀ j ∈ List.range n, n - j + colLen [n] j - 0 - 1 = n - j := by
      intro j hj; simp only [List.mem_range] at hj
      rw [colLen_cons, if_pos hj]; simp [colLen]
    rw [List.map_congr_left this, prod_Icc_eq_fac]
  rw [hhp, one_mul]

private lemma dim_col (n : ℕ) (hn : 1 ≤ n) : dim (List.replicate n 1) = 1 := by
  have hp : IsPart n (List.replicate n 1) :=
    ⟨fun x hx => by simp only [List.mem_replicate] at hx; omega,
     List.pairwise_replicate.mpr (by omega), by simp⟩
  apply dim_eq_of_hookProd hp
  have hhp : hookProd (List.replicate n 1) = n.factorial := by
    unfold hookProd
    rw [List.length_replicate]
    have : ∀ i ∈ List.range n,
        ((List.range ((List.replicate n 1).getD i 0)).map
          (fun j => ((List.replicate n 1).getD i 0 - j) + colLen (List.replicate n 1) j - i - 1)).prod = n - i := by
      intro i hi; simp only [List.mem_range] at hi
      rw [List.getD_eq_getElem (List.replicate n 1) 0 (by simp [hi]), List.getElem_replicate]
      simp [colLen_replicate_one]; omega
    rw [List.map_congr_left this, prod_Icc_eq_fac]
  rw [hhp, one_mul]

private lemma dim_hook1 (n : ℕ) (hn : 2 ≤ n) : dim [n - 1, 1] = n - 1 := by
  have hp : IsPart n [n - 1, 1] := ⟨by simp; omega, by simp; omega, by simp; omega⟩
  apply dim_eq_of_hookProd hp
  have hhp : hookProd [n - 1, 1] = n * (n - 2).factorial := by
    unfold hookProd
    rw [show [n - 1, 1].length = 2 by rfl, show List.range 2 = [0, 1] by rfl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.getD_cons_zero, List.getD_cons_succ]
    have hr1 : ((List.range 1).map (fun j => 1 - j + colLen [n - 1, 1] j - 1 - 1)).prod = 1 := by
      simp [colLen_cons, colLen_replicate_one, show 0 < n - 1 by omega, colLen]
    have hr0 : ((List.range (n - 1)).map (fun j => n - 1 - j + colLen [n - 1, 1] j - 0 - 1)).prod =
        n * (n - 2).factorial := by
      rw [show n - 1 = (n - 2) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.prod_cons]
      have h0 : (n - 2 + 1) - 0 + colLen [n - 2 + 1, 1] 0 - 0 - 1 = n := by
        rw [colLen_cons, if_pos (by omega), colLen_cons, if_pos (by omega)]; simp [colLen]; omega
      simp only [Function.comp_def]
      have hrest : ∀ j ∈ List.range (n - 2),
          (n - 2 + 1) - (j + 1) + colLen [n - 2 + 1, 1] (j + 1) - 0 - 1 = n - 2 - j := by
        intro j hj; simp only [List.mem_range] at hj
        rw [colLen_cons, if_pos (by omega), colLen_cons, if_neg (by omega)]; simp [colLen]
      rw [show n - 1 = n - 2 + 1 by omega] at *
      rw [h0, List.map_congr_left hrest, prod_Icc_eq_fac]
    rw [hr0, hr1, mul_one]
  rw [hhp]
  have h1 : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have h2 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
    rw [show n - 2 + 1 = n - 1 by omega]
  rw [h1, h2]; ring

private lemma dim_hook1_tr (n : ℕ) (hn : 2 ≤ n) : dim (2 :: List.replicate (n - 2) 1) = n - 1 := by
  have hp : IsPart n (2 :: List.replicate (n - 2) 1) := by
    refine ⟨fun x hx => by simp only [List.mem_cons, List.mem_replicate] at hx; omega, ?_, by simp; omega⟩
    rw [List.pairwise_cons]
    exact ⟨fun y hy => by simp only [List.mem_replicate] at hy; omega, List.pairwise_replicate.mpr (by omega)⟩
  apply dim_eq_of_hookProd hp
  have hhp : hookProd (2 :: List.replicate (n - 2) 1) = n * (n - 2).factorial := by
    unfold hookProd
    rw [List.length_cons, List.length_replicate, show n - 2 + 1 = (n - 2) + 1 by rfl,
      List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons]
    have hr0 : ((List.range 2).map (fun j => 2 - j + colLen (2 :: List.replicate (n - 2) 1) j - 0 - 1)).prod = n := by
      rw [show List.range 2 = [0, 1] by rfl]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        colLen_cons, colLen_replicate_one, show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
        show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      omega
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    have hrest : ∀ i ∈ List.range (n - 2),
        ((List.range ((List.replicate (n - 2) 1).getD i 0)).map
          (fun j => (List.replicate (n - 2) 1).getD i 0 - j + colLen (2 :: List.replicate (n - 2) 1) j - (i + 1) - 1)).prod =
        n - 2 - i := by
      intro i hi; simp only [List.mem_range] at hi
      rw [List.getD_eq_getElem (List.replicate (n - 2) 1) 0 (by simp [hi]), List.getElem_replicate]
      simp [colLen_cons, colLen_replicate_one]; omega
    rw [hr0, List.map_congr_left hrest, prod_Icc_eq_fac]
  rw [hhp]
  have h1 : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have h2 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
    rw [show n - 2 + 1 = n - 1 by omega]
  rw [h1, h2]; ring

private lemma dim_two_row (n : ℕ) (hn : 4 ≤ n) : dim [n - 2, 2] = (n - 1).choose 2 - 1 := by
  have hp : IsPart n [n - 2, 2] := ⟨by simp; omega, by simp; omega, by simp; omega⟩
  apply dim_eq_of_hookProd hp
  have hf := frobenius_hookProd hp.1 hp.2.1
  have hlen : [n - 2, 2].length = 2 := rfl
  rw [hlen] at hf
  have hprod_b : ∏ i ∈ range 2, ∏ t ∈ Ioo i 2, (beta [n - 2, 2] i - beta [n - 2, 2] t) = n - 3 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    simp only [one_mul, show Ioo 0 2 = {1} by decide, show Ioo 1 2 = ∅ by decide,
      Finset.prod_singleton, Finset.prod_empty, mul_one, beta, hlen,
      List.getD_cons_zero, List.getD_cons_succ]
    omega
  have hfac_b : ∏ i ∈ range 2, (beta [n - 2, 2] i).factorial = (n - 1).factorial * 2 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    simp only [one_mul, beta, hlen, List.getD_cons_zero, List.getD_cons_succ]
    rw [show n - 2 + 2 - 1 - 0 = n - 1 by omega, show 2 + 2 - 1 - 1 = 2 by omega]
    norm_num
  rw [hprod_b, hfac_b] at hf
  have hch : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
    simpa [show n - 1 - 1 = n - 2 by omega] using choose_two_mul_two (n - 1)
  have hle : 1 ≤ (n - 1).choose 2 := by
    have : 6 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul (show 3 ≤ n - 1 by omega) (show 2 ≤ n - 2 by omega)
    omega
  have hmul : 2 * ((n - 1).choose 2 - 1) = n * (n - 3) := by
    have : n * (n - 3) + 2 = (n - 1) * (n - 2) := by
      zify [show 3 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
    omega
  have hfn : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hpos3 : 0 < n - 3 := by omega
  refine Nat.eq_of_mul_eq_mul_right hpos3 ?_
  calc ((n - 1).choose 2 - 1) * hookProd [n - 2, 2] * (n - 3)
      = ((n - 1).choose 2 - 1) * (hookProd [n - 2, 2] * (n - 3)) := by ring
    _ = ((n - 1).choose 2 - 1) * ((n - 1).factorial * 2) := by rw [hf]
    _ = (2 * ((n - 1).choose 2 - 1)) * (n - 1).factorial := by ring
    _ = n * (n - 3) * (n - 1).factorial := by rw [hmul]
    _ = (n * (n - 1).factorial) * (n - 3) := by ring
    _ = n.factorial * (n - 3) := by rw [hfn]

private lemma dim_two_col (n : ℕ) (hn : 4 ≤ n) :
    dim (2 :: 2 :: List.replicate (n - 4) 1) = (n - 1).choose 2 - 1 := by
  have hp : IsPart n (2 :: 2 :: List.replicate (n - 4) 1) := by
    refine ⟨fun x hx => by simp only [List.mem_cons, List.mem_replicate] at hx; omega, ?_, by simp; omega⟩
    rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨fun y hy => by simp only [List.mem_cons, List.mem_replicate] at hy; omega,
      fun y hy => by simp only [List.mem_replicate] at hy; omega,
      List.pairwise_replicate.mpr (by omega)⟩
  apply dim_eq_of_hookProd hp
  have hhp : hookProd (2 :: 2 :: List.replicate (n - 4) 1) = hookProd [n - 2, 2] := by
    have hr01 : hookProd (2 :: 2 :: List.replicate (n - 4) 1) =
        ((n - 1) * (n - 2)) * 2 * (n - 4).factorial := by
      unfold hookProd
      rw [show (2 :: 2 :: List.replicate (n - 4) 1).length = (n - 4) + 2 by simp]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons]
      have h0 : ((List.range 2).map (fun j => 2 - j + colLen (2 :: 2 :: List.replicate (n - 4) 1) j - 0 - 1)).prod =
          (n - 1) * 2 := by
        rw [show List.range 2 = [0, 1] by rfl]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          colLen_cons, colLen_replicate_one, show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
          show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        have : 2 - 0 + (1 + (1 + (n - 4))) - 0 - 1 = n - 1 := by omega
        rw [this]
      have h1 : ((List.range 2).map (fun j => 2 - j + colLen (2 :: 2 :: List.replicate (n - 4) 1) j - 1 - 1)).prod =
          (n - 2) * 1 := by
        rw [show List.range 2 = [0, 1] by rfl]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          colLen_cons, colLen_replicate_one, show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
          show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        have : 2 - 0 + (1 + (1 + (n - 4))) - 1 - 1 = n - 2 := by omega
        rw [this]; omega
      have hrest : ∀ i ∈ List.range (n - 4),
          ((List.range ((List.replicate (n - 4) 1).getD i 0)).map
            (fun j => (List.replicate (n - 4) 1).getD i 0 - j +
              colLen (2 :: 2 :: List.replicate (n - 4) 1) j - (i + 1 + 1) - 1)).prod = n - 4 - i := by
        intro i hi; simp only [List.mem_range] at hi
        rw [List.getD_eq_getElem (List.replicate (n - 4) 1) 0 (by simp [hi]), List.getElem_replicate]
        simp [colLen_cons, colLen_replicate_one]; omega
      simp only [List.getD_cons_zero, List.getD_cons_succ, Function.comp_def]
      rw [h0, h1, List.map_congr_left hrest, prod_Icc_eq_fac]; ring
    have hf := frobenius_hookProd (show ∀ x ∈ [n - 2, 2], 0 < x by simp; omega)
      (show [n - 2, 2].Pairwise (· ≥ ·) by simp; omega)
    have hlen : [n - 2, 2].length = 2 := rfl
    rw [hlen] at hf
    have hprod_b : ∏ i ∈ range 2, ∏ t ∈ Ioo i 2, (beta [n - 2, 2] i - beta [n - 2, 2] t) = n - 3 := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
      simp only [one_mul, show Ioo 0 2 = {1} by decide, show Ioo 1 2 = ∅ by decide,
        Finset.prod_singleton, Finset.prod_empty, mul_one, beta, hlen,
        List.getD_cons_zero, List.getD_cons_succ]; omega
    have hfac_b : ∏ i ∈ range 2, (beta [n - 2, 2] i).factorial = (n - 1).factorial * 2 := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
      simp only [one_mul, beta, hlen, List.getD_cons_zero, List.getD_cons_succ]
      rw [show n - 2 + 2 - 1 - 0 = n - 1 by omega, show 2 + 2 - 1 - 1 = 2 by omega]; norm_num
    rw [hprod_b, hfac_b] at hf
    have hfac_eq : (n - 1).factorial = (n - 1) * (n - 2) * (n - 3) * (n - 4).factorial := by
      have ha : n - 1 = (n - 2) + 1 := by omega
      have hb : n - 2 = (n - 3) + 1 := by omega
      have hc : n - 3 = (n - 4) + 1 := by omega
      rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ, hc, Nat.factorial_succ]
      zify [show 4 ≤ n by omega]; ring
    rw [hr01]
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n - 3) (by rw [hf, hfac_eq]; ring)
  rw [hhp]
  have hd := dim_two_row n hn
  have ⟨hdvd, _⟩ := hookProd_dvd_and_branch n [n - 2, 2] ⟨by simp; omega, by simp; omega, by simp; omega⟩
  rw [← hd]
  unfold dim; rw [show [n - 2, 2].sum = n by simp; omega]
  exact Nat.div_mul_cancel hdvd

private lemma dim_hook2 (n : ℕ) (hn : 4 ≤ n) : dim [n - 2, 1, 1] = (n - 1).choose 2 := by
  have hp : IsPart n [n - 2, 1, 1] := ⟨by simp; omega, by simp; omega, by simp; omega⟩
  apply dim_eq_of_hookProd hp
  have hf := frobenius_hookProd hp.1 hp.2.1
  have hlen : [n - 2, 1, 1].length = 3 := rfl
  rw [hlen] at hf
  have hprod_b : ∏ i ∈ range 3, ∏ t ∈ Ioo i 3, (beta [n - 2, 1, 1] i - beta [n - 2, 1, 1] t) =
      (n - 1) * (n - 2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    simp only [one_mul, show Ioo 0 3 = {1, 2} by decide, show Ioo 1 3 = {2} by decide,
      show Ioo 2 3 = ∅ by decide, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.prod_singleton, Finset.prod_empty, mul_one, beta, hlen,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [show n - 2 + 3 - 1 - 0 - (1 + 3 - 1 - 1) = n - 2 by omega,
      show n - 2 + 3 - 1 - 0 - (1 + 3 - 1 - 2) = n - 1 by omega]
    ring
  have hfac_b : ∏ i ∈ range 3, (beta [n - 2, 1, 1] i).factorial = n.factorial * 2 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    simp only [one_mul, beta, hlen, List.getD_cons_zero, List.getD_cons_succ]
    rw [show n - 2 + 3 - 1 - 0 = n by omega, show 1 + 3 - 1 - 1 = 2 by omega,
      show 1 + 3 - 1 - 2 = 1 by omega]; norm_num
  rw [hprod_b, hfac_b] at hf
  have hch : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
    simpa [show n - 1 - 1 = n - 2 by omega] using choose_two_mul_two (n - 1)
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) ?_
  have hpos : 0 < (n - 1) * (n - 2) := Nat.mul_pos (by omega) (by omega)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc (n - 1).choose 2 * hookProd [n - 2, 1, 1] * 2 * ((n - 1) * (n - 2))
      = (2 * (n - 1).choose 2) * (hookProd [n - 2, 1, 1] * ((n - 1) * (n - 2))) := by ring
    _ = ((n - 1) * (n - 2)) * (n.factorial * 2) := by rw [hch, hf]
    _ = n.factorial * 2 * ((n - 1) * (n - 2)) := by ring

private lemma dim_hook2_tr (n : ℕ) (hn : 4 ≤ n) :
    dim (3 :: List.replicate (n - 3) 1) = (n - 1).choose 2 := by
  have hp : IsPart n (3 :: List.replicate (n - 3) 1) := by
    refine ⟨fun x hx => by simp only [List.mem_cons, List.mem_replicate] at hx; omega, ?_, by simp; omega⟩
    rw [List.pairwise_cons]
    exact ⟨fun y hy => by simp only [List.mem_replicate] at hy; omega, List.pairwise_replicate.mpr (by omega)⟩
  apply dim_eq_of_hookProd hp
  have hhp : hookProd (3 :: List.replicate (n - 3) 1) = n * 2 * (n - 3).factorial := by
    unfold hookProd
    rw [List.length_cons, List.length_replicate, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.prod_cons]
    have h0 : ((List.range 3).map (fun j => 3 - j + colLen (3 :: List.replicate (n - 3) 1) j - 0 - 1)).prod = n * 2 := by
      rw [show List.range 3 = [0, 1, 2] by rfl]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        colLen_cons, colLen_replicate_one, show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega,
        show (2 : ℕ) < 3 by omega, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
      have : 3 - 0 + (1 + (n - 3)) - 0 - 1 = n := by omega
      rw [this]
    have hrest : ∀ i ∈ List.range (n - 3),
        ((List.range ((List.replicate (n - 3) 1).getD i 0)).map
          (fun j => (List.replicate (n - 3) 1).getD i 0 - j +
            colLen (3 :: List.replicate (n - 3) 1) j - (i + 1) - 1)).prod = n - 3 - i := by
      intro i hi; simp only [List.mem_range] at hi
      rw [List.getD_eq_getElem (List.replicate (n - 3) 1) 0 (by simp [hi]), List.getElem_replicate]
      simp [colLen_cons, colLen_replicate_one]; omega
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    rw [h0, List.map_congr_left hrest, prod_Icc_eq_fac]
  rw [hhp]
  have hch : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
    simpa [show n - 1 - 1 = n - 2 by omega] using choose_two_mul_two (n - 1)
  have hf : n.factorial = n * (n - 1) * (n - 2) * (n - 3).factorial := by
    have h1 : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have h2 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
      rw [show n - 2 + 1 = n - 1 by omega]
    have h3 : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
      conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]
      rw [show n - 3 + 1 = n - 2 by omega]
    rw [h1, h2, h3]; ring
  rw [hf]
  calc (n - 1).choose 2 * (n * 2 * (n - 3).factorial)
      = n * (2 * (n - 1).choose 2) * (n - 3).factorial := by ring
    _ = n * ((n - 1) * (n - 2)) * (n - 3).factorial := by rw [hch]
    _ = n * (n - 1) * (n - 2) * (n - 3).factorial := by ring

private lemma dim_rect2 (b : ℕ) (hb : 5 ≤ b) :
    dim [b, b] > (2 * b - 1).choose 2 ∧ dim (List.replicate b 2) > (2 * b - 1).choose 2 := by
  have hhp1 : hookProd [b, b] = (b + 1).factorial * b.factorial := by
    unfold hookProd
    rw [show [b, b].length = 2 by rfl, show List.range 2 = [0, 1] by rfl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.getD_cons_zero, List.getD_cons_succ]
    have hr0 : ((List.range b).map (fun j => b - j + colLen [b, b] j - 0 - 1)).prod = (b + 1).factorial := by
      have hcongr : ∀ j ∈ List.range b, b - j + colLen [b, b] j - 0 - 1 = b + 1 - j := by
        intro j hj; simp only [List.mem_range] at hj
        rw [colLen_cons, if_pos hj, colLen_cons, if_pos hj]; simp [colLen]; omega
      rw [List.map_congr_left hcongr]
      have := prod_Icc_eq_fac (b + 1)
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at this
      simpa [show b + 1 - b = 1 by omega] using this
    have hr1 : ((List.range b).map (fun j => b - j + colLen [b, b] j - 1 - 1)).prod = b.factorial := by
      have hcongr : ∀ j ∈ List.range b, b - j + colLen [b, b] j - 1 - 1 = b - j := by
        intro j hj; simp only [List.mem_range] at hj
        rw [colLen_cons, if_pos hj, colLen_cons, if_pos hj]; simp [colLen]
      rw [List.map_congr_left hcongr, prod_Icc_eq_fac]
    rw [hr0, hr1]
  have hhp2 : hookProd (List.replicate b 2) = (b + 1).factorial * b.factorial := by
    unfold hookProd
    rw [List.length_replicate]
    have hcongr : ∀ i ∈ List.range b,
        ((List.range ((List.replicate b 2).getD i 0)).map
          (fun j => (List.replicate b 2).getD i 0 - j + colLen (List.replicate b 2) j - i - 1)).prod =
        (b + 1 - i) * (b - i) := by
      intro i hi; simp only [List.mem_range] at hi
      have hc : ∀ j < 2, colLen (List.replicate b 2) j = b := by
        intro j hj; unfold colLen; rw [List.filter_eq_self.mpr (fun x hx => by
          simp only [List.mem_replicate] at hx; exact decide_eq_true (by omega)), List.length_replicate]
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate, show List.range 2 = [0, 1] by rfl]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hc 0 (by omega), hc 1 (by omega)]
      have h1 : 2 - 0 + b - i - 1 = b + 1 - i := by omega
      have h2 : 2 - 1 + b - i - 1 = b - i := by omega
      rw [h1, h2]
    rw [List.map_congr_left hcongr]
    clear hhp1
    have hprod_mul : ∀ m : ℕ, ((List.range m).map (fun i => (m + 1 - i) * (m - i))).prod =
        (m + 1).factorial * m.factorial := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons]
        simp only [Nat.sub_zero, Function.comp_def, show ∀ i, m + 1 + 1 - (i + 1) = m + 1 - i by omega,
          show ∀ i, m + 1 - (i + 1) = m - i by omega, ih]
        rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring
    exact hprod_mul b
  have hcat_gt : ∀ m : ℕ, 5 ≤ m → (2 * m - 1).choose 2 < (2 * m).factorial / ((m + 1).factorial * m.factorial) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hdvd_m : (m + 1).factorial * m.factorial ∣ (2 * m).factorial := by
        have hp : IsPart (2 * m) [m, m] := ⟨by simp; omega, by simp, by simp; omega⟩
        have ⟨hd, _⟩ := hookProd_dvd_and_branch (2 * m) [m, m] hp
        have heq : hookProd [m, m] = (m + 1).factorial * m.factorial := by
          unfold hookProd
          rw [show [m, m].length = 2 by rfl, show List.range 2 = [0, 1] by rfl]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            List.getD_cons_zero, List.getD_cons_succ]
          have hr0 : ((List.range m).map (fun j => m - j + colLen [m, m] j - 0 - 1)).prod = (m + 1).factorial := by
            have hcongr : ∀ j ∈ List.range m, m - j + colLen [m, m] j - 0 - 1 = m + 1 - j := by
              intro j hj; simp only [List.mem_range] at hj
              rw [colLen_cons, if_pos hj, colLen_cons, if_pos hj]; simp [colLen]; omega
            rw [List.map_congr_left hcongr]
            have := prod_Icc_eq_fac (m + 1)
            rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at this
            simpa [show m + 1 - m = 1 by omega] using this
          have hr1 : ((List.range m).map (fun j => m - j + colLen [m, m] j - 1 - 1)).prod = m.factorial := by
            have hcongr : ∀ j ∈ List.range m, m - j + colLen [m, m] j - 1 - 1 = m - j := by
              intro j hj; simp only [List.mem_range] at hj
              rw [colLen_cons, if_pos hj, colLen_cons, if_pos hj]; simp [colLen]
            rw [List.map_congr_left hcongr, prod_Icc_eq_fac]
          rw [hr0, hr1]
        rwa [← heq]
      have hdvd_m1 : (m + 2).factorial * (m + 1).factorial ∣ (2 * (m + 1)).factorial := by
        have hp : IsPart (2 * (m + 1)) [m + 1, m + 1] := ⟨by simp, by simp, by simp; omega⟩
        have ⟨hd, _⟩ := hookProd_dvd_and_branch (2 * (m + 1)) [m + 1, m + 1] hp
        have heq : hookProd [m + 1, m + 1] = (m + 2).factorial * (m + 1).factorial := by
          unfold hookProd
          rw [show [m + 1, m + 1].length = 2 by rfl, show List.range 2 = [0, 1] by rfl]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            List.getD_cons_zero, List.getD_cons_succ]
          have hr0 : ((List.range (m + 1)).map (fun j => m + 1 - j + colLen [m + 1, m + 1] j - 0 - 1)).prod = (m + 2).factorial := by
            have hcongr : ∀ j ∈ List.range (m + 1), m + 1 - j + colLen [m + 1, m + 1] j - 0 - 1 = m + 2 - j := by
              intro j hj; simp only [List.mem_range] at hj
              rw [colLen_cons, if_pos hj, colLen_cons, if_pos hj]; simp [colLen]; omega
            rw [List.map_congr_left hcongr]
            have := prod_Icc_eq_fac (m + 2)
            rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at this
            simpa [show m + 2 - (m + 1) = 1 by omega] using this
          have hr1 : ((List.range (m + 1)).map (fun j => m + 1 - j + colLen [m + 1, m + 1] j - 1 - 1)).prod = (m + 1).factorial := by
            have hcongr : ∀ j ∈ List.range (m + 1), m + 1 - j + colLen [m + 1, m + 1] j - 1 - 1 = m + 1 - j := by
              intro j hj; simp only [List.mem_range] at hj
              rw [colLen_cons, if_pos hj, colLen_cons, if_pos hj]; simp [colLen]
            rw [List.map_congr_left hcongr, prod_Icc_eq_fac]
          rw [hr0, hr1]
        rwa [← heq]
      set c0 := (2 * m).factorial / ((m + 1).factorial * m.factorial)
      set c1 := (2 * (m + 1)).factorial / ((m + 2).factorial * (m + 1).factorial)
      have hrec : (m + 2) * c1 = (4 * m + 2) * c0 := by
        have hm0 : c0 * ((m + 1).factorial * m.factorial) = (2 * m).factorial := Nat.div_mul_cancel hdvd_m
        have hm1 : c1 * ((m + 2).factorial * (m + 1).factorial) = (2 * (m + 1)).factorial := Nat.div_mul_cancel hdvd_m1
        have hf1 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
            show 2 * m + 1 = (2 * m) + 1 by rfl, Nat.factorial_succ]; ring
        have hf2 : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ _
        have hf3 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ _
        have hpos : 0 < (m + 1).factorial * (m + 1).factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        refine Nat.eq_of_mul_eq_mul_right hpos ?_
        calc (m + 2) * c1 * ((m + 1).factorial * (m + 1).factorial)
            = c1 * (((m + 2) * (m + 1).factorial) * (m + 1).factorial) := by ring
          _ = (2 * (m + 1)).factorial := by rw [← hf2, hm1]
          _ = (4 * m + 2) * (m + 1) * (2 * m).factorial := by rw [hf1]; ring
          _ = (4 * m + 2) * (m + 1) * (c0 * ((m + 1).factorial * m.factorial)) := by rw [← hm0]
          _ = (4 * m + 2) * c0 * ((m + 1).factorial * ((m + 1) * m.factorial)) := by ring
          _ = (4 * m + 2) * c0 * ((m + 1).factorial * (m + 1).factorial) := by rw [← hf3]
      have h3c0 : 3 * c0 ≤ c1 := by nlinarith
      have hch0 : 2 * (2 * m - 1).choose 2 = (2 * m - 1) * (2 * m - 2) := by
        simpa [show 2 * m - 1 - 1 = 2 * m - 2 by omega] using choose_two_mul_two (2 * m - 1)
      have hch1 : 2 * (2 * (m + 1) - 1).choose 2 = (2 * m + 1) * (2 * m) := by
        simpa [show 2 * (m + 1) - 1 - 1 = 2 * m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
          using choose_two_mul_two (2 * (m + 1) - 1)
      have hch_le : (2 * (m + 1) - 1).choose 2 ≤ 2 * (2 * m - 1).choose 2 := by
        zify [show 1 ≤ 2 * m by omega, show 2 ≤ 2 * m by omega] at hch0 hch1 ⊢
        nlinarith
      omega
  have hgt := hcat_gt b hb
  constructor
  · unfold dim; rw [show [b, b].sum = 2 * b by simp; omega, hhp1]; exact hgt
  · unfold dim; rw [show (List.replicate b 2).sum = 2 * b by simp; omega, hhp2]; exact hgt

/-- Predicate for the 8 exceptional small-dimension partitions of `n`. -/
private def IsExc (n : ℕ) (l : List ℕ) : Prop :=
  l = [n] ∨ l = List.replicate n 1 ∨
  l = [n - 1, 1] ∨ l = 2 :: List.replicate (n - 2) 1 ∨
  l = [n - 2, 2] ∨ l = 2 :: 2 :: List.replicate (n - 4) 1 ∨
  l = [n - 2, 1, 1] ∨ l = 3 :: List.replicate (n - 3) 1

private def genPartsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, 0, _ => [[]]
  | f + 1, n + 1, mx =>
      (List.range (min (n + 1) mx)).flatMap fun k =>
        (genPartsAux f (n - k) (k + 1)).map ((k + 1) :: ·)

private lemma mem_genPartsAux : ∀ (f n mx : ℕ) (l : List ℕ),
    n ≤ f → IsPart n l → (∀ x ∈ l, x ≤ mx) → l ∈ genPartsAux f n mx
  | f, 0, mx, l, _, hl, _ => by
    have he : l = [] := by
      cases l with
      | nil => rfl
      | cons a _ => have := hl.1 a (by simp); have := hl.2.2; simp at this; omega
    subst he; cases f <;> simp [genPartsAux]
  | 0, n + 1, _, _, hf, _, _ => by omega
  | f + 1, n + 1, mx, l, hf, hl, hmx => by
    cases l with
    | nil => have := hl.2.2; simp at this
    | cons x t =>
      have hx_pos : 0 < x := hl.1 x (by simp)
      have hx_le_n : x ≤ n + 1 := by have := hl.2.2; simp at this; omega
      have hx_le_mx : x ≤ mx := hmx x (by simp)
      have hpw := List.pairwise_cons.mp hl.2.1
      have ht_part : IsPart (n - (x - 1)) t :=
        ⟨fun y hy => hl.1 y (by simp [hy]), hpw.2, by have := hl.2.2; simp at this; omega⟩
      have ht_mx : ∀ y ∈ t, y ≤ (x - 1) + 1 := fun y hy => by have := hpw.1 y hy; omega
      have hmem_t := mem_genPartsAux f (n - (x - 1)) ((x - 1) + 1) t (by omega) ht_part ht_mx
      simp only [genPartsAux, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨x - 1, by omega, t, hmem_t, by congr 1; omega⟩

private lemma base_nine : ∀ l : List ℕ, IsPart 9 l →
    ¬ IsExc 9 l → (9 - 1).choose 2 < dim l := by
  letI : ∀ l : List ℕ, Decidable (IsExc 9 l) := fun l => by unfold IsExc; infer_instance
  have hall : (genPartsAux 9 9 9).all (fun l =>
      decide (IsExc 9 l) || decide (28 < 362880 / hookProd l)) = true := by decide
  have hfac9 : Nat.factorial 9 = 362880 := by norm_num
  intro l hl hne
  have hmem := mem_genPartsAux 9 9 9 l le_rfl hl (fun x hx => by
    have := List.le_sum_of_mem hx; rw [hl.2.2] at this; exact this)
  have hrow := List.all_eq_true.mp hall l hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hrow
  rcases hrow with he | hgt
  · exact absurd he hne
  · unfold dim; rw [hl.2.2, hfac9]; simpa [show (8 : ℕ).choose 2 = 28 by decide] using hgt

set_option maxHeartbeats 800000 in
private lemma dim_nonexc_gt : ∀ (n : ℕ), 9 ≤ n → ∀ l : List ℕ, IsPart n l →
    ¬ IsExc n l → (n - 1).choose 2 < dim l := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl hne
    by_cases h9 : n = 9
    · subst h9; exact base_nine l hl hne
    have hn10 : 10 ≤ n := by omega
    have hbr : dim l = ∑ k ∈ remCorners l, dim (remAt l k) := (hookProd_dvd_and_branch n l hl).2 (by omega)
    have hcard_pos : 1 ≤ (remCorners l).card := by
      have hr : 1 ≤ l.length := by
        cases l with
        | nil => have := hl.2.2; simp at this; omega
        | cons _ _ => simp
      exact Finset.card_pos.mpr ⟨l.length - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl (by omega)⟩⟩
    have hdim_ge_n1 : ∀ m : ℕ, 9 ≤ m → m < n → ∀ μ : List ℕ, IsPart m μ →
        μ ≠ [m] → μ ≠ List.replicate m 1 → m - 1 ≤ dim μ := by
      intro m hm hmlt μ hμ h1 h2
      by_cases hex : IsExc m μ
      · rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rw [dim_hook1 m (by omega)]
        · rw [dim_hook1_tr m (by omega)]
        · rw [dim_two_row m (by omega)]
          have hch : 2 * (m - 1).choose 2 = (m - 1) * (m - 2) := by
            simpa [show m - 1 - 1 = m - 2 by omega] using choose_two_mul_two (m - 1)
          have : m ≤ (m - 1).choose 2 := by zify [show 1 ≤ m by omega, show 2 ≤ m by omega] at hch ⊢; nlinarith
          omega
        · rw [dim_two_col m (by omega)]
          have hch : 2 * (m - 1).choose 2 = (m - 1) * (m - 2) := by
            simpa [show m - 1 - 1 = m - 2 by omega] using choose_two_mul_two (m - 1)
          have : m ≤ (m - 1).choose 2 := by zify [show 1 ≤ m by omega, show 2 ≤ m by omega] at hch ⊢; nlinarith
          omega
        · rw [dim_hook2 m (by omega)]
          have hch : 2 * (m - 1).choose 2 = (m - 1) * (m - 2) := by
            simpa [show m - 1 - 1 = m - 2 by omega] using choose_two_mul_two (m - 1)
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega] at hch ⊢; nlinarith
        · rw [dim_hook2_tr m (by omega)]
          have hch : 2 * (m - 1).choose 2 = (m - 1) * (m - 2) := by
            simpa [show m - 1 - 1 = m - 2 by omega] using choose_two_mul_two (m - 1)
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega] at hch ⊢; nlinarith
      · have hgt := ih m hmlt hm μ hμ hex
        have hch : 2 * (m - 1).choose 2 = (m - 1) * (m - 2) := by
          simpa [show m - 1 - 1 = m - 2 by omega] using choose_two_mul_two (m - 1)
        have : m - 1 ≤ (m - 1).choose 2 := by zify [show 1 ≤ m by omega, show 2 ≤ m by omega] at hch ⊢; nlinarith
        omega
    have hch_step : (n - 1).choose 2 = (n - 2).choose 2 + (n - 2) := by
      have h : (n - 1).choose 2 = (n - 2).choose 1 + (n - 2).choose 2 := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
        exact Nat.choose_succ_succ (n - 2) 1
      rw [Nat.choose_one_right] at h; omega
    by_cases huniq : (remCorners l).card = 1
    · -- Rectangle `a × b` (`a, b ≥ 2`, `a * b = n ≥ 10`)
      have hall_eq : ∀ i < l.length, l.getD i 0 = l.getD 0 0 := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i ih' =>
          have hlast_mem : l.length - 1 ∈ remCorners l :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl (by omega)⟩
          have hnot_mem : i ∉ remCorners l := by
            intro hm
            have := Finset.card_eq_one.mp huniq
            obtain ⟨c, hc⟩ := this
            have h1 : i = c := by simpa [hc] using hm
            have h2 : l.length - 1 = c := by simpa [hc] using hlast_mem
            omega
          simp only [remCorners, Finset.mem_filter, Finset.mem_range, not_and, not_or, not_lt] at hnot_mem
          have hge := (hnot_mem (by omega)).2
          have hle := getD_antitone hl.2.1 (by omega : i ≤ i + 1)
          rw [← ih' (by omega)]; omega
      set a := l.length
      set b := l.getD 0 0
      have hl_rep : l = List.replicate a b := by
        apply List.ext_getElem (by simp [a])
        intro i hi1 hi2
        rw [← List.getD_eq_getElem l 0 hi1, hall_eq i hi1, List.getElem_replicate]
      have hab : a * b = n := by
        have := hl.2.2; rw [hl_rep, List.sum_replicate, smul_eq_mul] at this; exact this
      have ha2 : 2 ≤ a := by
        by_contra hlt
        have ha1 : a = 1 := by
          by_contra ha0; have : a = 0 := by omega
          rw [this, zero_mul] at hab; omega
        rw [ha1, one_mul] at hab
        exact hne (Or.inl (by rw [hl_rep, ha1, hab]; rfl))
      have hb2 : 2 ≤ b := by
        by_contra hlt
        have hb1 : b = 1 := by
          by_contra hb0; have : b = 0 := by omega
          rw [this, mul_zero] at hab; omega
        rw [hb1, mul_one] at hab
        exact hne (Or.inr (Or.inl (by rw [hl_rep, hab, hb1])))
      by_cases ha_eq : a = 2
      · rw [ha_eq] at hab
        have hb5 : 5 ≤ b := by omega
        have hrect := (dim_rect2 b hb5).1
        rw [hl_rep, ha_eq]
        simpa [hab] using hrect
      by_cases hb_eq : b = 2
      · rw [hb_eq, mul_comm] at hab
        have ha5 : 5 ≤ a := by omega
        have hrect := (dim_rect2 a ha5).2
        rw [hl_rep, hb_eq]
        simpa [hab] using hrect
      have ha3 : 3 ≤ a := by omega
      have hb3 : 3 ≤ b := by omega
      have hn12 : 12 ≤ n := by
        by_cases ha3' : a = 3
        · have hb4 : 4 ≤ b := by
            by_contra hlt; have hb3' : b = 3 := by omega
            rw [ha3', hb3'] at hab; omega
          nlinarith
        · rw [← hab]; exact Nat.mul_le_mul (by omega : 4 ≤ a) (by omega : 3 ≤ b)
      -- Remove the unique corner `a - 1` to get `μ = replicate (a - 1) b ++ [b - 1]` with `dim l = dim μ`.
      have hrc_eq : remCorners l = {a - 1} := by
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp huniq
        have hm : a - 1 ∈ remCorners l := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl (by omega)⟩
        rw [hc] at hm ⊢; simp [Finset.mem_singleton.mp hm]
      rw [hrc_eq, Finset.sum_singleton] at hbr
      set μ := remAt l (a - 1)
      have hμ_part : IsPart (n - 1) μ := isPart_remAt hl (by rw [hrc_eq]; simp)
      have hμ_eq : μ = List.replicate (a - 1) b ++ [b - 1] := by
        have hset : l.set (a - 1) (l.getD (a - 1) 0 - 1) = List.replicate (a - 1) b ++ [b - 1] := by
          apply List.ext_getElem (by simp [a]; omega)
          intro i hi1 hi2
          simp only [List.length_set] at hi1
          rw [List.getElem_set]
          by_cases he : i = a - 1
          · subst he
            rw [if_pos rfl, hall_eq (a - 1) (by omega), List.getElem_append_right (by simp)]
            simp [b]
          · rw [if_neg (Ne.symm he), List.getElem_append_left (by simp; omega), List.getElem_replicate,
              ← List.getD_eq_getElem l 0 hi1, hall_eq i hi1]
        unfold μ remAt
        rw [hset, List.filter_eq_self]
        intro x hx; simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        exact decide_eq_true (by omega)
      have hμ_len : μ.length = a := by rw [hμ_eq]; simp; omega
      have hμ_get : ∀ i < a, μ.getD i 0 = if i < a - 1 then b else b - 1 := by
        intro i hi; rw [hμ_eq]
        split_ifs with hlt
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hlt]),
            List.getElem_replicate]
        · have : i = a - 1 := by omega
          subst this
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
          simp
      have hbr2 : dim μ = ∑ k ∈ remCorners μ, dim (remAt μ k) :=
        (hookProd_dvd_and_branch (n - 1) μ hμ_part).2 (by omega)
      have hc1 : a - 2 ∈ remCorners μ := by
        simp only [remCorners, Finset.mem_filter, Finset.mem_range, hμ_len]
        refine ⟨by omega, Or.inr ?_⟩
        rw [show a - 2 + 1 = a - 1 by omega, hμ_get (a - 1) (by omega), hμ_get (a - 2) (by omega),
          if_neg (by omega), if_pos (by omega)]; omega
      have hc2 : a - 1 ∈ remCorners μ := by
        simp only [remCorners, Finset.mem_filter, Finset.mem_range, hμ_len]
        exact ⟨by omega, Or.inl (by omega)⟩
      have hsub2 : ({a - 2, a - 1} : Finset ℕ) ⊆ remCorners μ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_ge : dim (remAt μ (a - 2)) + dim (remAt μ (a - 1)) ≤ dim μ := by
        rw [hbr2, ← Finset.sum_pair (f := fun k => dim (remAt μ k)) (by omega : a - 2 ≠ a - 1)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => Nat.zero_le _)
      have hnot_exc_pair : ∀ (k : ℕ), k ∈ remCorners μ →
          (remAt μ k).length = a ∧ (remAt μ k).getD 0 0 = b ∧ 2 ≤ (remAt μ k).getD 1 0 →
          ¬ IsExc (n - 2) (remAt μ k) := by
        intro k _ ⟨hlen_k, hg0, hg1⟩ hex
        rcases hex with he | he | he | he | he | he | he | he
        · rw [he] at hlen_k; simp at hlen_k; omega
        · rw [he] at hg0; simp [show 0 < n - 2 by omega] at hg0; omega
        · rw [he] at hlen_k; simp at hlen_k; omega
        · rw [he] at hg1; simp [show 0 < n - 2 - 2 by omega] at hg1
        · rw [he] at hlen_k; simp at hlen_k; omega
        · rw [he] at hg0; simp at hg0; omega
        · rw [he] at hg1; simp at hg1
        · rw [he] at hg1; simp [show 0 < n - 2 - 3 by omega] at hg1
      have hrem1_prop : (remAt μ (a - 2)).length = a ∧ (remAt μ (a - 2)).getD 0 0 = b ∧
          2 ≤ (remAt μ (a - 2)).getD 1 0 := by
        have hμ_set1 : μ.set (a - 2) (μ.getD (a - 2) 0 - 1) =
            List.replicate (a - 2) b ++ [b - 1, b - 1] := by
          apply List.ext_getElem (by simp [hμ_len]; omega)
          intro i hi1 hi2
          simp only [List.length_set, hμ_len] at hi1
          rw [List.getElem_set]
          by_cases he : i = a - 2
          · subst he
            rw [if_pos rfl, hμ_get (a - 2) (by omega), if_pos (by omega),
              List.getElem_append_right (by simp)]
            simp
          · rw [if_neg (Ne.symm he), ← List.getD_eq_getElem μ 0 (by omega), hμ_get i hi1]
            by_cases hlt : i < a - 2
            · rw [if_pos (by omega), List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
            · have hi_eq : i = a - 1 := by omega
              subst hi_eq
              rw [if_neg (by omega), List.getElem_append_right (by simp; omega)]
              simp [show a - 1 - (a - 2) = 1 by omega]
        have hrem_eq : remAt μ (a - 2) = List.replicate (a - 2) b ++ [b - 1, b - 1] := by
          unfold remAt; rw [hμ_set1, List.filter_eq_self]
          intro x hx; simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.mem_singleton] at hx
          exact decide_eq_true (by
            rcases hx with ⟨_, rfl⟩ | rfl | rfl | h
            · omega
            · omega
            · omega
            · exact absurd h (by simp))
        rw [hrem_eq]
        refine ⟨by simp; omega, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · by_cases ha3' : a = 3
          · rw [ha3']; simp; omega
          · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_left (by simp; omega), List.getElem_replicate]; omega
      have hrem2_prop : (remAt μ (a - 1)).length = a ∧ (remAt μ (a - 1)).getD 0 0 = b ∧
          2 ≤ (remAt μ (a - 1)).getD 1 0 := by
        have hμ_set2 : μ.set (a - 1) (μ.getD (a - 1) 0 - 1) =
            List.replicate (a - 1) b ++ [b - 2] := by
          apply List.ext_getElem (by simp [hμ_len]; omega)
          intro i hi1 hi2
          simp only [List.length_set, hμ_len] at hi1
          rw [List.getElem_set]
          by_cases he : i = a - 1
          · subst he
            rw [if_pos rfl, hμ_get (a - 1) (by omega), if_neg (by omega),
              List.getElem_append_right (by simp)]
            simp [show b - 1 - 1 = b - 2 by omega]
          · rw [if_neg (Ne.symm he), ← List.getD_eq_getElem μ 0 (by omega), hμ_get i hi1,
              if_pos (by omega), List.getElem_append_left (by simp; omega), List.getElem_replicate]
        have hrem_eq : remAt μ (a - 1) = List.replicate (a - 1) b ++ [b - 2] := by
          unfold remAt; rw [hμ_set2, List.filter_eq_self]
          intro x hx; simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
          exact decide_eq_true (by omega)
        rw [hrem_eq]
        refine ⟨by simp; omega, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_replicate]; omega
      have hd1 : (n - 3).choose 2 < dim (remAt μ (a - 2)) := by
        have hp' := isPart_remAt hμ_part hc1; rw [show n - 1 - 1 = n - 2 by omega] at hp'
        exact ih (n - 2) (by omega) (by omega) _ hp' (hnot_exc_pair _ hc1 hrem1_prop)
      have hd2 : (n - 3).choose 2 < dim (remAt μ (a - 1)) := by
        have hp' := isPart_remAt hμ_part hc2; rw [show n - 1 - 1 = n - 2 by omega] at hp'
        exact ih (n - 2) (by omega) (by omega) _ hp' (hnot_exc_pair _ hc2 hrem2_prop)
      have hch1 : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
        simpa [show n - 1 - 1 = n - 2 by omega] using choose_two_mul_two (n - 1)
      have hch3 : 2 * (n - 3).choose 2 = (n - 3) * (n - 4) := by
        simpa [show n - 3 - 1 = n - 4 by omega] using choose_two_mul_two (n - 3)
      rw [hbr]
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega] at hch1 hch3 ⊢
      nlinarith
    · -- At least 2 removable corners: pick `k1 ∉ exc (n-1)` and any other `k2 ≠ k1`!
      have hcard2 : 2 ≤ (remCorners l).card := by omega
      have hne_top : ∀ k ∈ remCorners l,
          remAt l k ≠ [n - 1] ∧ remAt l k ≠ List.replicate (n - 1) 1 := by
        intro k hk
        have hp_k := isPart_remAt hl hk
        constructor
        · intro heq
          have hlen_l : l.length ≤ 2 := by
            by_contra h3
            have hl3 : 3 ≤ l.length := by omega
            have hfilt_len : 2 ≤ (remAt l k).length := by
              unfold remAt
              have hle : (l.set k (l.getD k 0 - 1)).length - 1 ≤ ((l.set k (l.getD k 0 - 1)).filter (· ≠ 0)).length := by
                have hzero : ((l.set k (l.getD k 0 - 1)).filter (· = 0)).length ≤ 1 := by
                  have hpw_k : ∀ i < l.length, i ≠ k → l.getD i 0 ≠ 0 := fun i hi _ => (getD_pos hl.1 hi).ne'
                  have : ∀ j < l.length, (l.set k (l.getD k 0 - 1)).getD j 0 = 0 → j = k := by
                    intro j hj hz; by_contra hjk
                    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hj), List.getElem_set, if_neg (Ne.symm hjk),
                      ← List.getD_eq_getElem l 0 hj] at hz
                    exact hpw_k j hj hjk hz
                  clear hp_k heq
                  set xs := l.set k (l.getD k 0 - 1)
                  have hnodup : ((range xs.length).filter (fun j => xs.getD j 0 = 0)).card ≤ 1 := by
                    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
                    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
                    rw [List.length_set] at hj₁ hj₂
                    rw [this j₁ hj₁.1 hj₁.2, this j₂ hj₂.1 hj₂.2]
                  have heq_f : (xs.filter (· = 0)).length = ((range xs.length).filter (fun j => xs.getD j 0 = 0)).card := by
                    clear hnodup this hpw_k
                    induction xs with
                    | nil => simp
                    | cons a t ih' =>
                      rw [List.filter_cons]
                      have hsplit : (range (a :: t).length).filter (fun j => (a :: t).getD j 0 = 0) =
                          (if a = 0 then {0} else ∅) ∪ ((range t.length).filter (fun j => t.getD j 0 = 0)).image (· + 1) := by
                        ext j; cases j with
                        | zero => by_cases ha : a = 0 <;> simp [ha, List.length_cons]
                        | succ j' => by_cases ha : a = 0 <;> simp [ha, List.length_cons]
                      rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx2; split_ifs at hx1 <;> simp at hx1),
                        Finset.card_image_of_injective _ (fun _ _ h => by omega)]
                      by_cases ha : a = 0 <;> simp [ha, ih', add_comm]
                  omega
                have htot : ∀ ys : List ℕ, ys.length =
                    (ys.filter (fun x => decide (x ≠ 0))).length + (ys.filter (fun x => decide (x = 0))).length := by
                  intro ys; induction ys with
                  | nil => rfl
                  | cons y yt ih' => rw [List.filter_cons, List.filter_cons]; by_cases hy : y = 0 <;> simp [hy, ih'] <;> omega
                have := htot (l.set k (l.getD k 0 - 1))
                omega
              rw [List.length_set] at hle; omega
            rw [heq] at hfilt_len; simp at hfilt_len
          cases l with
          | nil => have := hl.2.2; simp at this; omega
          | cons c0 rest =>
            cases rest with
            | nil => exact hne (Or.inl (by have := hl.2.2; simp at this; simp [this]))
            | cons c1 rest2 =>
              have hnil : rest2 = [] := by simp only [List.length_cons] at hlen_l; exact List.eq_nil_of_length_eq_zero (by omega)
              subst hnil
              have hsum : c0 + c1 = n := by have := hl.2.2; simp at this; exact this
              have hc1_pos : 0 < c1 := hl.1 c1 (by simp)
              have hc1_le : c1 ≤ c0 := (List.pairwise_cons.mp hl.2.1).1 c1 (by simp)
              simp only [remCorners, Finset.mem_filter, Finset.mem_range] at hk
              have hk01 : k = 0 ∨ k = 1 := by simp at hk; omega
              rcases hk01 with rfl | rfl
              · have hne0 : c0 - 1 ≠ 0 := by omega
                have hne1 : c1 ≠ 0 := by omega
                have hr : remAt [c0, c1] 0 = [c0 - 1, c1] := by
                  simp [remAt, hne0, hne1]
                rw [hr] at heq; simp at heq
              · by_cases hc11 : c1 = 1
                · exact hne (Or.inr (Or.inr (Or.inl (by simp [hc11, show c0 = n - 1 by omega]))))
                · have hne0 : c0 ≠ 0 := by omega
                  have hne1 : c1 - 1 ≠ 0 := by omega
                  have hr : remAt [c0, c1] 1 = [c0, c1 - 1] := by
                    simp [remAt, hne0, hne1]
                  rw [hr] at heq; simp at heq
        · intro heq
          have hfirst_le2 : l.getD 0 0 ≤ 2 := by
            have h0 : (remAt l k).getD 0 0 = 1 := by
              rw [heq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
            by_cases hk0 : k = 0
            · subst hk0
              have hge : l.getD 0 0 - 1 ≤ (remAt l 0).getD 0 0 := by
                have hl_pos : 0 < l.length := by
                  cases l with
                  | nil => have := hl.2.2; simp at this; omega
                  | cons _ _ => simp
                have hpos0 : 0 < l.getD 0 0 := getD_pos hl.1 hl_pos
                unfold remAt
                by_cases h1 : l.getD 0 0 = 1
                · omega
                · rw [List.filter_eq_self.mpr (fun x hx => by
                    rw [List.mem_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
                    rw [List.length_set] at hi; rw [List.getElem_set]
                    split_ifs with he'
                    · exact decide_eq_true (by omega)
                    · exact decide_eq_true (hl.1 _ (List.getElem_mem hi)).ne')]
                  rw [List.getD_eq_getElem (l.set 0 (l.getD 0 0 - 1)) 0 (by rw [List.length_set]; exact hl_pos), List.getElem_set]
                  simp
              omega
            · have hl_pos : 0 < l.length := by
                cases l with
                | nil => have := hl.2.2; simp at this; omega
                | cons _ _ => simp
              have hpos0 : 0 < l.getD 0 0 := getD_pos hl.1 hl_pos
              have he0 : (remAt l k).getD 0 0 = l.getD 0 0 := by
                unfold remAt
                cases l with
                | nil => have := hl.2.2; simp at this; omega
                | cons c0 rest =>
                  cases k with
                  | zero => exact absurd rfl hk0
                  | succ k' =>
                    simp only [List.set_cons_succ, List.filter_cons,
                      decide_eq_true (show c0 ≠ 0 by simp at hpos0; omega), ↓reduceIte, List.getD_cons_zero]
              omega
          have hno22 : l.getD 1 0 ≤ 1 := by
            by_contra hgt
            have h21 : l.getD 1 0 = 2 := by
              have := getD_antitone hl.2.1 (by omega : 0 ≤ 1); omega
            have h20 : l.getD 0 0 = 2 := by
              have := getD_antitone hl.2.1 (by omega : 0 ≤ 1); omega
            have htwo_le : (remAt l k).getD 0 0 = 2 := by
              unfold remAt
              cases l with
              | nil => have := hl.2.2; simp at this; omega
              | cons c0 rest =>
                cases rest with
                | nil => simp at h21
                | cons c1 rest2 =>
                  simp at h20 h21; subst h20; subst h21
                  cases k with
                  | zero =>
                    exfalso; simp only [remCorners, Finset.mem_filter, Finset.mem_range] at hk
                    rcases hk.2 with h1 | h2
                    · simp at h1
                    · simp at h2
                  | succ k' => simp only [List.set_cons_succ, List.filter_cons]; norm_num
            rw [heq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at htwo_le
            omega
          cases l with
          | nil => have := hl.2.2; simp at this; omega
          | cons c0 rest =>
            simp only [List.getD_cons_zero] at hfirst_le2
            have hc0_pos : 0 < c0 := hl.1 c0 (by simp)
            have hrest_one : ∀ y ∈ rest, y = 1 := fun y hy => by
              rw [List.mem_iff_getElem] at hy; obtain ⟨i, hi, rfl⟩ := hy
              have h1 := getD_antitone hl.2.1 (by omega : 1 ≤ i + 1)
              simp only [List.getD_cons_succ, List.getD_eq_getElem rest 0 hi] at h1 hno22
              have hpos := hl.1 rest[i] (by simp [List.getElem_mem hi])
              omega
            have hrest_eq : rest = List.replicate rest.length 1 :=
              List.eq_replicate_iff.mpr ⟨rfl, hrest_one⟩
            have hlen_r : rest.length = n - c0 := by
              have := hl.2.2; rw [hrest_eq] at this; simp at this; omega
            have hc0_cases : c0 = 1 ∨ c0 = 2 := by omega
            rcases hc0_cases with rfl | rfl
            · exact hne (Or.inr (Or.inl (by rw [hrest_eq, hlen_r, ← List.replicate_succ, show n - 1 + 1 = n by omega])))
            · exact hne (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hrest_eq, hlen_r])))))
      -- Find at least one `k1 ∈ remCorners l` with `¬ IsExc (n - 1) (remAt l k1)`
      have hexists_nonexc : ∃ k1 ∈ remCorners l, ¬ IsExc (n - 1) (remAt l k1) := by
        by_contra hall_exc
        push Not at hall_exc
        have hl_len2 : 2 ≤ l.length := by
          by_contra hlt
          have : (remCorners l).card ≤ l.length := (Finset.card_filter_le _ _).trans (by simp)
          omega
        -- Helper: `remAt l k ∈ exc (n-1)` implies its shape is severely restricted
        have hnot_exc_rem : ∀ k ∈ remCorners l, IsExc (n - 1) (remAt l k) →
            (remAt l k).length ≤ 3 ∨ (remAt l k).getD 0 0 ≤ 3 := by
          intro k _ hex
          rcases hex with he | he | he | he | he | he | he | he
          · left; rw [he]; simp
          · right; rw [he]; simp [show 0 < n - 1 by omega]
          · left; rw [he]; simp
          · right; rw [he]; simp
          · left; rw [he]; simp
          · right; rw [he]; simp
          · left; rw [he]; simp
          · right; rw [he]; simp
        -- Helper for `l[k] ≥ 2` vs `= 1`: `remAt` preserves `getD 0` if `k ≠ 0` and `length` if `l[k] ≥ 2`.
        have hr_cases : l.length = 2 ∨ l.length = 3 ∨ 4 ≤ l.length := by omega
        have hlast_mem : l.length - 1 ∈ remCorners l :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl (by omega)⟩
        rcases hr_cases with hr2 | hr3 | hr4
        · cases l with
          | nil => simp at hr2
          | cons c0 rest =>
            cases rest with
            | nil => simp at hr2
            | cons c1 rest2 =>
              have hnil : rest2 = [] := by cases rest2 <;> simp_all
              subst hnil
              have hsum : c0 + c1 = n := by have := hl.2.2; simp at this; exact this
              have hc1_pos : 0 < c1 := hl.1 c1 (by simp)
              have hc1_le : c1 ≤ c0 := (List.pairwise_cons.mp hl.2.1).1 c1 (by simp)
              have hne1 : c1 ≠ 1 := fun h => hne (Or.inr (Or.inr (Or.inl (by simp [h, show c0 = n - 1 by omega]))))
              have hne2 : c1 ≠ 2 := fun h => hne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h, show c0 = n - 2 by omega]))))))
              have hc1_ge3 : 3 ≤ c1 := by omega
              have hlt01 : c1 < c0 := by
                by_contra hge
                have heq : c0 = c1 := by omega
                have h0n : 0 ∉ remCorners [c0, c1] := by simp [remCorners, heq]
                have hsub : remCorners [c0, c1] ⊆ {1} := by
                  intro k hk
                  simp only [remCorners, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hk ⊢
                  rcases hk with ⟨hk1, hk2⟩
                  simp only [List.length_cons, List.length_nil] at hk1 hk2
                  by_cases hk0 : k = 0
                  · subst hk0; simp [heq] at hk2
                  · omega
                have := Finset.card_le_card hsub; simp at this; omega
              have h0m : 0 ∈ remCorners [c0, c1] := by
                simp only [remCorners, Finset.mem_filter, Finset.mem_range]; exact ⟨by simp, Or.inr (by simp [hlt01])⟩
              have he0 := hall_exc 0 h0m
              have hr0 : remAt [c0, c1] 0 = [c0 - 1, c1] := by simp [remAt, show c0 - 1 ≠ 0 by omega, show c1 ≠ 0 by omega]
              rw [hr0] at he0
              have hshape : ∀ u v : ℕ, 3 ≤ v → v ≤ u → u + v = n - 1 → ¬ IsExc (n - 1) [u, v] := by
                intro u v hv hvu huv hex
                rcases hex with he | he | he | he | he | he | he | he
                · have := congrArg List.length he; simp only [List.length_cons, List.length_nil] at this; omega
                · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 1 < n - 1 by omega] at this; omega
                · have := congrArg (fun xs => xs.getD 1 0) he; simp only [List.getD_cons_succ, List.getD_cons_zero] at this; omega
                · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 0 < n - 1 - 2 by omega] at this; omega
                · have := congrArg (fun xs => xs.getD 1 0) he; simp only [List.getD_cons_succ, List.getD_cons_zero] at this; omega
                · have := congrArg (fun xs => xs.getD 0 0) he; simp only [List.getD_cons_zero] at this; omega
                · have := congrArg List.length he; simp only [List.length_cons, List.length_nil] at this; omega
                · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 0 < n - 1 - 3 by omega] at this; omega
              exact hshape (c0 - 1) c1 hc1_ge3 (by omega) (by omega) he0
        · cases l with
          | nil => simp at hr3
          | cons c0 rest =>
            cases rest with
            | nil => simp at hr3
            | cons c1 rest2 =>
              cases rest2 with
              | nil => simp at hr3
              | cons c2 rest3 =>
                have hnil : rest3 = [] := by simp only [List.length_cons] at hr3; exact List.eq_nil_of_length_eq_zero (by omega)
                subst hnil
                have hsum : c0 + c1 + c2 = n := by have := hl.2.2; simp at this; omega
                have hpw := List.pairwise_cons.mp hl.2.1
                have hpw1 := List.pairwise_cons.mp hpw.2
                have hc2_pos : 0 < c2 := hl.1 c2 (by simp)
                have hc2_le1 : c2 ≤ c1 := hpw1.1 c2 (by simp)
                have hc1_le0 : c1 ≤ c0 := hpw.1 c1 (by simp)
                have h2m : 2 ∈ remCorners [c0, c1, c2] := by
                  simp only [remCorners, Finset.mem_filter, Finset.mem_range]; exact ⟨by simp, Or.inl rfl⟩
                have he2 := hall_exc 2 h2m
                by_cases hc21 : c2 = 1
                · have hne1 : c1 ≠ 1 := fun h => hne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [hc21, h, show c0 = n - 2 by omega]))))))))
                  have hc1_ge2 : 2 ≤ c1 := by omega
                  have hr2 : remAt [c0, c1, c2] 2 = [c0, c1] := by simp [remAt, hc21, show c0 ≠ 0 by omega, show c1 ≠ 0 by omega]
                  rw [hr2] at he2
                  have hc12 : c1 = 2 := by
                    rcases he2 with he | he | he | he | he | he | he | he
                    · have := congrArg List.length he; simp only [List.length_cons, List.length_nil] at this; omega
                    · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 1 < n - 1 by omega] at this; omega
                    · have := congrArg (fun xs => xs.getD 1 0) he; simp only [List.getD_cons_succ, List.getD_cons_zero] at this; omega
                    · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 0 < n - 1 - 2 by omega] at this; omega
                    · have := congrArg (fun xs => xs.getD 1 0) he; simp only [List.getD_cons_succ, List.getD_cons_zero] at this; omega
                    · have := congrArg List.length he; simp only [List.length_cons, List.length_nil, List.length_replicate] at this; omega
                    · have := congrArg List.length he; simp only [List.length_cons, List.length_nil] at this; omega
                    · have := congrArg List.length he; simp only [List.length_cons, List.length_nil, List.length_replicate] at this; omega
                  have h0m : 0 ∈ remCorners [c0, c1, c2] := by
                    simp only [remCorners, Finset.mem_filter, Finset.mem_range]; exact ⟨by simp, Or.inr (by simp; omega)⟩
                  have he0 := hall_exc 0 h0m
                  have hr0 : remAt [c0, c1, c2] 0 = [c0 - 1, 2, 1] := by simp [remAt, hc21, hc12, show c0 - 1 ≠ 0 by omega]
                  rw [hr0] at he0
                  rcases he0 with he | he | he | he | he | he | he | he
                  · have := congrArg List.length he; simp only [List.length_cons, List.length_nil] at this; omega
                  · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 1 < n - 1 by omega] at this
                  · have := congrArg List.length he; simp only [List.length_cons, List.length_nil] at this; omega
                  · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 0 < n - 1 - 2 by omega] at this
                  · have := congrArg (fun xs => xs.getD 2 0) he; simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil] at this; omega
                  · have := congrArg List.length he; simp only [List.length_cons, List.length_nil, List.length_replicate] at this; omega
                  · have := congrArg (fun xs => xs.getD 1 0) he; simp only [List.getD_cons_succ, List.getD_cons_zero] at this; omega
                  · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 0 < n - 1 - 3 by omega] at this
                · have hc2_ge2 : 2 ≤ c2 := by omega
                  have hr2 : remAt [c0, c1, c2] 2 = [c0, c1, c2 - 1] := by
                    simp [remAt, show c0 ≠ 0 by omega, show c1 ≠ 0 by omega, show c2 - 1 ≠ 0 by omega]
                  rw [hr2] at he2
                  rcases he2 with he | he | he | he | he | he | he | he
                  · have := congrArg List.length he; simp only [List.length_cons, List.length_nil] at this; omega
                  · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 1 < n - 1 by omega] at this; omega
                  · have := congrArg List.length he; simp only [List.length_cons, List.length_nil] at this; omega
                  · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 0 < n - 1 - 2 by omega] at this; omega
                  · have := congrArg (fun xs => xs.getD 2 0) he; simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil] at this; omega
                  · have := congrArg List.length he; simp only [List.length_cons, List.length_nil, List.length_replicate] at this; omega
                  · have := congrArg (fun xs => xs.getD 1 0) he; simp only [List.getD_cons_succ, List.getD_cons_zero] at this; omega
                  · have := congrArg (fun xs => xs.getD 1 0) he; simp [show 0 < n - 1 - 3 by omega] at this; omega
        · -- `l.length ≥ 4`
          have he_last := hall_exc (l.length - 1) hlast_mem
          have hpos0 := getD_pos hl.1 (by omega : 0 < l.length)
          have hpos1 := getD_pos hl.1 (by omega : 1 < l.length)
          have hpos2 := getD_pos hl.1 (by omega : 2 < l.length)
          have hge10 := getD_antitone hl.2.1 (by omega : 0 ≤ 1)
          have hge21 := getD_antitone hl.2.1 (by omega : 1 ≤ 2)
          have hpos_last := getD_pos hl.1 (by omega : l.length - 1 < l.length)
          have hrem_shape : remAt l (l.length - 1) = l.dropLast ∨
              remAt l (l.length - 1) = l.set (l.length - 1) (l.getD (l.length - 1) 0 - 1) := by
            unfold remAt
            by_cases h1 : l.getD (l.length - 1) 0 = 1
            · left
              have hlast_eq : l.set (l.length - 1) (l.getD (l.length - 1) 0 - 1) = l.dropLast ++ [0] := by
                rw [h1, Nat.sub_self]
                apply List.ext_getElem (by simp; omega)
                intro i hi1 hi2
                simp only [List.length_set] at hi1
                rw [List.getElem_set]
                by_cases he : i = l.length - 1
                · subst he
                  rw [if_pos rfl, List.getElem_append_right (by simp)]
                  simp
                · rw [if_neg (Ne.symm he), List.getElem_append_left (by simp; omega), List.getElem_dropLast]
              rw [hlast_eq, List.filter_append, List.filter_eq_self.mpr (fun x hx =>
                decide_eq_true (hl.1 x (List.dropLast_subset l hx)).ne')]
              simp
            · right
              exact List.filter_eq_self.mpr (fun x hx => by
                rw [List.mem_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
                rw [List.length_set] at hi; rw [List.getElem_set]
                split_ifs with he'
                · exact decide_eq_true (by omega)
                · exact decide_eq_true (hl.1 _ (List.getElem_mem hi)).ne')
          have hlen_rem : l.length - 1 ≤ (remAt l (l.length - 1)).length := by
            rcases hrem_shape with hs | hs <;> rw [hs]
            · simp
            · rw [List.length_set]; omega
          have hrem_get_lt : ∀ i < l.length - 1, (remAt l (l.length - 1)).getD i 0 = l.getD i 0 := by
            intro i hi
            rcases hrem_shape with hs | hs <;> rw [hs]
            · exact getD_dropLast_eq l i hi
            · rw [getD_set_eq l (l.length - 1) _ i (by omega), if_neg (by omega)]
          have hrem_g0 : (remAt l (l.length - 1)).getD 0 0 = l.getD 0 0 := hrem_get_lt 0 (by omega)
          have hrem_g1 : (remAt l (l.length - 1)).getD 1 0 = l.getD 1 0 := hrem_get_lt 1 (by omega)
          have hrem_g2 : (remAt l (l.length - 1)).getD 2 0 = l.getD 2 0 := hrem_get_lt 2 (by omega)
          rcases he_last with he | he | he | he | he | he | he | he
          · rw [he] at hlen_rem; simp at hlen_rem; omega
          · rw [he] at hrem_g0
            have h0eq : l.getD 0 0 = 1 := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at hrem_g0
              exact hrem_g0.symm
            have hall1 : ∀ x ∈ l, x = 1 := fun x hx => by
              rw [List.mem_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
              have hle := getD_antitone hl.2.1 (Nat.zero_le i)
              have hp := hl.1 _ (List.getElem_mem hi)
              rw [List.getD_eq_getElem l 0 hi] at hle; omega
            exact hne (Or.inr (Or.inl (List.eq_replicate_iff.mpr ⟨by
              have := hl.2.2; rw [List.eq_replicate_iff.mpr ⟨rfl, hall1⟩] at this; simp at this; exact this, hall1⟩)))
          · rw [he] at hlen_rem; simp at hlen_rem; omega
          · rw [he] at hrem_g0 hrem_g1
            have h0eq : l.getD 0 0 = 2 := by
              rw [List.getD_cons_zero] at hrem_g0; exact hrem_g0.symm
            have h1eq : l.getD 1 0 = 1 := by
              rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at hrem_g1
              exact hrem_g1.symm
            have hrest1 : ∀ x ∈ l.drop 1, x = 1 := fun x hx => by
              rw [List.mem_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
              simp only [List.length_drop] at hi
              rw [List.getElem_drop]
              have hle := getD_antitone hl.2.1 (by omega : 1 ≤ 1 + i)
              have hp := hl.1 l[1 + i] (List.getElem_mem (by omega : 1 + i < l.length))
              rw [List.getD_eq_getElem l 0 (by omega : 1 + i < l.length)] at hle; omega
            cases l with
            | nil => simp at hr4
            | cons c0 rest =>
              simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero] at hrest1 h0eq
              have hr_eq := List.eq_replicate_iff.mpr ⟨rfl, hrest1⟩
              have hlen_r : rest.length = n - 2 := by
                have := hl.2.2; rw [hr_eq, h0eq] at this; simp at this; omega
              exact hne (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h0eq, hr_eq, hlen_r])))))
          · rw [he] at hlen_rem; simp at hlen_rem; omega
          · rw [he] at hrem_g0 hrem_g1 hrem_g2
            have h0eq : l.getD 0 0 = 2 := by rw [List.getD_cons_zero] at hrem_g0; exact hrem_g0.symm
            have h1eq : l.getD 1 0 = 2 := by rw [List.getD_cons_succ, List.getD_cons_zero] at hrem_g1; exact hrem_g1.symm
            have h2eq : l.getD 2 0 = 1 := by
              rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega),
                List.getElem_replicate] at hrem_g2
              exact hrem_g2.symm
            have hrest1 : ∀ x ∈ l.drop 2, x = 1 := fun x hx => by
              rw [List.mem_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
              simp only [List.length_drop] at hi
              rw [List.getElem_drop]
              have hle := getD_antitone hl.2.1 (by omega : 2 ≤ 2 + i)
              have hp := hl.1 l[2 + i] (List.getElem_mem (by omega : 2 + i < l.length))
              rw [List.getD_eq_getElem l 0 (by omega : 2 + i < l.length)] at hle; omega
            cases l with
            | nil => simp at hr4
            | cons c0 rest =>
              cases rest with
              | nil => simp at hr4
              | cons c1 rest2 =>
                simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ] at hrest1 h0eq h1eq
                have hr_eq := List.eq_replicate_iff.mpr ⟨rfl, hrest1⟩
                have hlen_r : rest2.length = n - 4 := by
                  have := hl.2.2; rw [hr_eq, h0eq, h1eq] at this; simp at this; omega
                exact hne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h0eq, h1eq, hr_eq, hlen_r])))))))
          · rw [he] at hlen_rem hrem_g0 hrem_g1 hrem_g2
            simp only [List.length_cons, List.length_nil] at hlen_rem
            have h0eq : l.getD 0 0 = n - 3 := by rw [List.getD_cons_zero] at hrem_g0; exact hrem_g0.symm
            have h1eq : l.getD 1 0 = 1 := by rw [List.getD_cons_succ, List.getD_cons_zero] at hrem_g1; exact hrem_g1.symm
            have h2eq : l.getD 2 0 = 1 := by rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero] at hrem_g2; exact hrem_g2.symm
            have hlen4 : l.length = 4 := by omega
            have hg3 : l.getD 3 0 = 1 := by
              have hsum := hl.2.2
              have h4 : l = [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0] := by
                apply List.ext_getElem (by simp [hlen4])
                intro i hi1 hi2; simp only [hlen4] at hi1
                interval_cases i <;> simp [List.getD_eq_getElem, hlen4]
              rw [h4] at hsum; simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; omega
            have hrest_eq : l = [n - 3, 1, 1, 1] := by
              apply List.ext_getElem (by simp [hlen4])
              intro i hi1 hi2; simp only [hlen4] at hi1
              interval_cases i <;> simp [List.getD_eq_getElem, hlen4] at * <;> omega
            have h0m : 0 ∈ remCorners l := by
              rw [hrest_eq]; simp only [remCorners, Finset.mem_filter, Finset.mem_range]; exact ⟨by simp, Or.inr (by simp; omega)⟩
            have he0 := hall_exc 0 h0m
            have hr0 : remAt l 0 = [n - 4, 1, 1, 1] := by
              rw [hrest_eq]; simp [remAt, show n - 3 - 1 = n - 4 by omega, show n - 4 ≠ 0 by omega]
            rw [hr0] at he0
            rcases he0 with he' | he' | he' | he' | he' | he' | he' | he'
            · have := congrArg List.length he'; simp only [List.length_cons, List.length_nil] at this; omega
            · have := congrArg (fun xs => xs.getD 0 0) he'
              rw [List.getD_cons_zero, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at this; omega
            · have := congrArg List.length he'; simp only [List.length_cons, List.length_nil] at this; omega
            · have := congrArg (fun xs => xs.getD 0 0) he'; simp only [List.getD_cons_zero] at this; omega
            · have := congrArg List.length he'; simp only [List.length_cons, List.length_nil] at this; omega
            · have := congrArg (fun xs => xs.getD 1 0) he'; simp only [List.getD_cons_succ, List.getD_cons_zero] at this; omega
            · have := congrArg List.length he'; simp only [List.length_cons, List.length_nil] at this; omega
            · have := congrArg (fun xs => xs.getD 0 0) he'; simp only [List.getD_cons_zero] at this; omega
          · rw [he] at hrem_g0 hrem_g1
            have h0eq : l.getD 0 0 = 3 := by rw [List.getD_cons_zero] at hrem_g0; exact hrem_g0.symm
            have h1eq : l.getD 1 0 = 1 := by
              rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at hrem_g1
              exact hrem_g1.symm
            have hrest1 : ∀ x ∈ l.drop 1, x = 1 := fun x hx => by
              rw [List.mem_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
              simp only [List.length_drop] at hi
              rw [List.getElem_drop]
              have hle := getD_antitone hl.2.1 (by omega : 1 ≤ 1 + i)
              have hp := hl.1 l[1 + i] (List.getElem_mem (by omega : 1 + i < l.length))
              rw [List.getD_eq_getElem l 0 (by omega : 1 + i < l.length)] at hle; omega
            cases l with
            | nil => simp at hr4
            | cons c0 rest =>
              simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero] at hrest1 h0eq
              have hr_eq := List.eq_replicate_iff.mpr ⟨rfl, hrest1⟩
              have hlen_r : rest.length = n - 3 := by
                have := hl.2.2; rw [hr_eq, h0eq] at this; simp at this; omega
              exact hne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h0eq, hr_eq, hlen_r]))))))))
      obtain ⟨k1, hk1, hne1⟩ := hexists_nonexc
      have hother : ((remCorners l).erase k1).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk1]; omega)
      obtain ⟨k2, hk2_e⟩ := hother
      have hk2_ne : k2 ≠ k1 := (Finset.mem_erase.mp hk2_e).1
      have hk2 : k2 ∈ remCorners l := (Finset.mem_erase.mp hk2_e).2
      have hsub : ({k1, k2} : Finset ℕ) ⊆ remCorners l := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_ge : dim (remAt l k1) + dim (remAt l k2) ≤ dim l := by
        rw [hbr, ← Finset.sum_pair (f := fun k => dim (remAt l k)) hk2_ne.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      have hp1 := isPart_remAt hl hk1
      have hp2 := isPart_remAt hl hk2
      have hd1 : (n - 2).choose 2 < dim (remAt l k1) := ih (n - 1) (by omega) (by omega) _ hp1 hne1
      have ⟨hnt1, hnt2⟩ := hne_top k2 hk2
      have hd2 : n - 2 ≤ dim (remAt l k2) := hdim_ge_n1 (n - 1) (by omega) (by omega) _ hp2 hnt1 hnt2
      omega

end OMA.P_mo_123703_c2

theorem OMA.solution : type_of% @OMA.S_mo_123703_c2.main := by
  intro n hn l hl
  open OMA.P_mo_123703_c2 in
  have hch_ge : 28 ≤ (n - 1).choose 2 := by
    have hch : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
      simpa [show n - 1 - 1 = n - 2 by omega] using choose_two_mul_two (n - 1)
    have hnZ : (9 : ℤ) ≤ n := by exact_mod_cast hn
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega] at hch ⊢; nlinarith
  have hnot_eq : ∀ d : ℕ, d = 1 ∨ d = n - 1 → d ≠ (n - 1).choose 2 - 1 ∧ d ≠ (n - 1).choose 2 := by
    intro d hd
    have hch : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
      simpa [show n - 1 - 1 = n - 2 by omega] using choose_two_mul_two (n - 1)
    rcases hd with rfl | rfl <;> (constructor <;> (intro h; zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ (n - 1).choose 2 by omega] at hch h; nlinarith))
  by_cases hex : IsExc n l
  · rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := dim_row n (by omega)
      have ⟨h1, h2⟩ := hnot_eq _ (Or.inl hd)
      refine ⟨⟨fun h => absurd h h1, fun h => ?_⟩, ⟨fun h => absurd h h2, fun h => ?_⟩⟩
      · rcases h with h | h
        · have := congrArg List.length h; simp at this
        · have := congrArg List.length h; simp at this
      · rcases h with h | h
        · have := congrArg List.length h; simp at this
        · have := congrArg List.length h; simp at this; omega
    · have hd := dim_col n (by omega)
      have ⟨h1, h2⟩ := hnot_eq _ (Or.inl hd)
      refine ⟨⟨fun h => absurd h h1, fun h => ?_⟩, ⟨fun h => absurd h h2, fun h => ?_⟩⟩
      · rcases h with h | h
        · have := congrArg List.length h; simp at this; omega
        · have := congrArg (fun xs => xs.getD 0 0) h; simp [show 0 < n by omega] at this
      · rcases h with h | h
        · have := congrArg List.length h; simp at this; omega
        · have := congrArg (fun xs => xs.getD 0 0) h; simp [show 0 < n by omega] at this
    · have hd := dim_hook1 n (by omega)
      have ⟨h1, h2⟩ := hnot_eq _ (Or.inr hd)
      refine ⟨⟨fun h => absurd h h1, fun h => ?_⟩, ⟨fun h => absurd h h2, fun h => ?_⟩⟩
      · rcases h with h | h
        · simp at h
        · have := congrArg List.length h; simp at this; omega
      · rcases h with h | h
        · have := congrArg List.length h; simp at this
        · have := congrArg List.length h; simp at this; omega
    · have hd := dim_hook1_tr n (by omega)
      have ⟨h1, h2⟩ := hnot_eq _ (Or.inr hd)
      refine ⟨⟨fun h => absurd h h1, fun h => ?_⟩, ⟨fun h => absurd h h2, fun h => ?_⟩⟩
      · rcases h with h | h
        · have := congrArg List.length h; simp at this; omega
        · have := congrArg (fun xs => xs.getD 1 0) h; simp [show 0 < n - 2 by omega] at this
      · rcases h with h | h
        · have := congrArg List.length h; simp at this; omega
        · have := congrArg (fun xs => xs.getD 0 0) h; simp at this
    · have hd := dim_two_row n (by omega)
      refine ⟨⟨fun _ => Or.inl rfl, fun _ => hd⟩, ⟨fun h => by omega, fun h => ?_⟩⟩
      rcases h with h | h
      · have := congrArg List.length h; simp at this
      · have := congrArg (fun xs => xs.getD 0 0) h; simp at this; omega
    · have hd := dim_two_col n (by omega)
      refine ⟨⟨fun _ => Or.inr rfl, fun _ => hd⟩, ⟨fun h => by omega, fun h => ?_⟩⟩
      rcases h with h | h
      · have := congrArg List.length h; simp at this; omega
      · have := congrArg (fun xs => xs.getD 0 0) h; simp at this
    · have hd := dim_hook2 n (by omega)
      refine ⟨⟨fun h => by omega, fun h => ?_⟩, ⟨fun _ => Or.inl rfl, fun _ => hd⟩⟩
      rcases h with h | h
      · have := congrArg List.length h; simp at this
      · have := congrArg (fun xs => xs.getD 0 0) h; simp at this; omega
    · have hd := dim_hook2_tr n (by omega)
      refine ⟨⟨fun h => by omega, fun h => ?_⟩, ⟨fun _ => Or.inr rfl, fun _ => hd⟩⟩
      rcases h with h | h
      · have := congrArg List.length h; simp at this; omega
      · have := congrArg (fun xs => xs.getD 0 0) h; simp at this
  · have hgt := dim_nonexc_gt n hn l hl hex
    refine ⟨⟨fun h => by omega, fun h => absurd (Or.inr (Or.inr (Or.inr (Or.inr (h.elim Or.inl (Or.inr ∘ Or.inl)))))) hex⟩,
            ⟨fun h => by omega, fun h => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) hex⟩⟩



