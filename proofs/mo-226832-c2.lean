import OMAStatements.S_mo_226832_c2

namespace OMA.S_mo_226832_c2

open CategoryTheory AlgebraicTopology

-- The map preceding the connecting map in the cohomology sequence is reduction.
set_option maxHeartbeats 400000 in
private lemma rho_beta (X : TopCat.{0}) (i j : ℕ) :
    rho X i ≫ beta X i j = 0 := by
  change HomologicalComplex.homologyMap (coefficientSequence X).g i ≫ beta X i j = 0
  by_cases h : i + 1 = j
  · unfold beta
    erw [dif_pos h]
    erw [ShortComplex.ShortExact.comp_δ (S := coefficientSequence X)]
    rfl
  · unfold beta
    erw [dif_neg h]
    exact Limits.comp_zero

-- Doubling vanishes already on the complex of mod-two cochains.
set_option maxHeartbeats 400000 in
private lemma double_cochains (X : TopCat.{0}) :
    𝟙 (cochains X F2) + 𝟙 (cochains X F2) = 0 := by
  ext n g
  funext x
  change (g x : ZMod 2) + (g x : ZMod 2) = 0
  exact CharTwo.add_self_eq_zero _

private lemma double_cohomology (X : TopCat.{0}) (n : ℕ) :
    𝟙 (H X F2 n) + 𝟙 (H X F2 n) = 0 := by
  have h := HomologicalComplex.homologyMap_add
    (𝟙 (cochains X F2)) (𝟙 (cochains X F2)) n
  rw [double_cochains, HomologicalComplex.homologyMap_zero,
    HomologicalComplex.homologyMap_id] at h
  exact h.symm

private lemma double_map (X : TopCat.{0}) (n : ℕ) {T : AddCommGrpCat.{0}}
    (f : H X F2 n ⟶ T) : (2 : ℕ) • f = 0 := by
  calc
    (2 : ℕ) • f = (𝟙 (H X F2 n) + 𝟙 (H X F2 n)) ≫ f := by
      rw [two_nsmul, Preadditive.add_comp, Category.id_comp]
    _ = 0 := by rw [double_cohomology, Limits.zero_comp]

private lemma smul_after_rho (X : TopCat.{0}) (n : ℕ) {T : AddCommGrpCat.{0}}
    (f : H X F2 n ⟶ T) (r s : ℕ) (h : r % 2 = s % 2) :
    r • (rho X n ≫ f) = s • (rho X n ≫ f) := by
  have hf : (2 : ℕ) • (rho X n ≫ f) = 0 := by
    rw [← Preadditive.comp_nsmul, double_map X n f, Limits.comp_zero]
  rw [nsmul_eq_mod_nsmul r hf, nsmul_eq_mod_nsmul s hf, h]

-- For an odd upper index, the low binary digit of the lower index
-- contributes a factor of one in either case of Lucas's formula.
private lemma choose_parity (m i j : ℕ) (hm : m % 2 = 1) (hi : i % 2 = 0)
    (hj : j % 2 = 1) (hij : i / 2 = j / 2) :
    m.choose i % 2 = m.choose j % 2 := by
  have h₀ := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := m) (k := i)
  have h₁ := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := m) (k := j)
  unfold Nat.ModEq at h₀ h₁
  rw [hm, hi, Nat.choose_zero_right, hij] at h₀
  rw [hm, hj, Nat.choose_one_right] at h₁
  exact h₀.trans h₁.symm

set_option maxHeartbeats 400000 in
private lemma coefficient_parity (a b c : ℕ) (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (hab : a < 2 * b) (hr : c ≤ a / 2) :
    (b - c - 1).choose (a - 1 - 2 * c) % 2 = (b - c - 1).choose (a - 2 * c) % 2 := by
  rw [Nat.odd_iff] at ha hb hc
  apply choose_parity <;> omega

variable {X : TopCat.{0}} {Sq : ∀ _ m n : ℕ, H X F2 m ⟶ H X F2 n}

-- The relation with first exponent one has just the c = 0 term.
private lemma even_then_one (hs : IsSteenrod X Sq) (e m : ℕ) (he : e % 2 = 0) :
    Sq e m (m + e) ≫ Sq 1 (m + e) (m + e + 1) = Sq (e + 1) m (m + e + 1) := by
  by_cases hz : e = 0
  · subst e
    simp only [Nat.add_zero, Nat.zero_add, hs.zero, Category.id_comp]
  have h := hs.adem 1 e m (by omega) (by omega)
  rw [show 1 / 2 + 1 = (1 : ℕ) by omega, Finset.sum_range_one] at h
  simp only [Nat.sub_zero, Nat.add_zero, Nat.mul_zero, Nat.choose_one_right,
    hs.zero, Category.id_comp] at h
  rw [h, Nat.add_comm 1 e,
    nsmul_eq_mod_nsmul (e - 1) (double_map X m (Sq (e + 1) m (m + e + 1))),
    show (e - 1) % 2 = 1 by omega, one_nsmul]

private lemma odd_factor (hs : IsSteenrod X Sq) (d m j : ℕ) (hd : Odd d) (hj : m + d = j) :
    Sq (d - 1) m (j - 1) ≫ beta X (j - 1) j ≫ rho X j = Sq d m j := by
  subst j
  rw [Nat.odd_iff] at hd
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e + 1 := ⟨d - 1, by omega⟩
  rw [← Nat.add_assoc m e 1, Nat.add_one_sub_one e, Nat.add_one_sub_one (m + e), ← hs.one]
  exact even_then_one hs e m (by omega)

private lemma odd_then_beta (hs : IsSteenrod X Sq) (d m j k : ℕ)
    (hd : Odd d) (hj : m + d = j) :
    Sq d m j ≫ beta X j k = 0 := by
  rw [← odd_factor hs d m j hd hj, Category.assoc, Category.assoc,
    rho_beta, Limits.comp_zero, Limits.comp_zero]

private lemma integral_pair (hs : IsSteenrod X Sq) (c n e t : ℕ) (hc : Odd c) :
    SqZ X Sq c n (n + c) ≫ SqZ X Sq e (n + c) t =
      rho X n ≫ Sq c n (n + c) ≫ Sq (e - 1) (n + c) (t - 1) ≫ beta X (t - 1) t := by
  rw [← odd_factor hs c n (n + c) hc rfl]
  simp only [SqZ, Category.assoc]

-- Allow first exponent zero so that a = 1 is covered by the same expansion.
private lemma adem_with_zero (hs : IsSteenrod X Sq) (u b n t : ℕ)
    (hu : u < 2 * b) (ht : n + b + u = t) :
    Sq b n (n + b) ≫ Sq u (n + b) t =
      ∑ c ∈ Finset.range (u / 2 + 1), (b - c - 1).choose (u - 2 * c) •
        (Sq c n (n + c) ≫ Sq (u + b - c) (n + c) t) := by
  subst t
  by_cases h : u = 0
  · subst u
    rw [show 0 / 2 + 1 = (1 : ℕ) by omega, Finset.sum_range_one]
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      Nat.choose_zero_right, one_nsmul, hs.zero, Category.id_comp, Category.comp_id]
  exact hs.adem u b n (by omega) hu

set_option maxHeartbeats 400000 in
private lemma integral_expansion (hs : IsSteenrod X Sq) (a b n : ℕ)
    (ha : Odd a) (hb : Odd b) (hab : a < 2 * b) :
    SqZ X Sq b n (n + b) ≫ SqZ X Sq a (n + b) (n + b + a) =
      ∑ c ∈ Finset.range (a / 2 + 1), (b - c - 1).choose (a - 1 - 2 * c) •
        (rho X n ≫ Sq c n (n + c) ≫ Sq (a - 1 + b - c) (n + c) (n + b + a - 1) ≫
          beta X (n + b + a - 1) (n + b + a)) := by
  rw [Nat.odd_iff] at ha
  rw [integral_pair hs b n a (n + b + a) hb, ← Category.assoc (Sq b n (n + b)),
    adem_with_zero hs (a - 1) b n (n + b + a - 1) (by omega) (by omega),
    Preadditive.sum_comp, Preadditive.comp_sum, show (a - 1) / 2 + 1 = a / 2 + 1 by omega]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.assoc]

private lemma even_index_vanishes (hs : IsSteenrod X Sq) (a b n c : ℕ)
    (ha : Odd a) (hb : Odd b) (hc : ¬Odd c) (hr : c ≤ a / 2) :
    rho X n ≫ Sq c n (n + c) ≫ Sq (a - 1 + b - c) (n + c) (n + b + a - 1) ≫
      beta X (n + b + a - 1) (n + b + a) = 0 := by
  rw [Nat.odd_iff] at ha hb
  rw [Nat.not_odd_iff] at hc
  have hd : Odd (a - 1 + b - c) := Nat.odd_iff.mpr (by omega)
  rw [odd_then_beta hs (a - 1 + b - c) (n + c) (n + b + a - 1) (n + b + a) hd (by omega),
    Limits.comp_zero, Limits.comp_zero]

private lemma odd_index_term (hs : IsSteenrod X Sq) (a b n c : ℕ)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hab : a < 2 * b) (hr : c ≤ a / 2) :
    (b - c - 1).choose (a - 1 - 2 * c) •
        (rho X n ≫ Sq c n (n + c) ≫ Sq (a - 1 + b - c) (n + c) (n + b + a - 1) ≫
          beta X (n + b + a - 1) (n + b + a)) =
      (b - c - 1).choose (a - 2 * c) •
        (SqZ X Sq c n (n + c) ≫ SqZ X Sq (a + b - c) (n + c) (n + b + a)) := by
  have ha' := Nat.odd_iff.mp ha
  rw [integral_pair hs c n (a + b - c) (n + b + a) hc,
    show a + b - c - 1 = a - 1 + b - c by omega]
  exact smul_after_rho X n _ _ _ (coefficient_parity a b c ha hb hc hab hr)

theorem main_proof :
    ∀ (X : TopCat.{0}) (Sq : ∀ _ m n : ℕ, H X F2 m ⟶ H X F2 n), IsSteenrod X Sq →
      ∀ a b n : ℕ, Odd a → Odd b → a < 2 * b →
        SqZ X Sq b n (n + b) ≫ SqZ X Sq a (n + b) (n + b + a) =
          ∑ c ∈ (Finset.range (a / 2 + 1)).filter Odd, (b - c - 1).choose (a - 2 * c) •
            (SqZ X Sq c n (n + c) ≫ SqZ X Sq (a + b - c) (n + c) (n + b + a)) := by
  intro X Sq hs a b n ha hb hab
  rw [integral_expansion hs a b n ha hb hab, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro c hc
  have hr : c ≤ a / 2 := by
    rw [Finset.mem_range] at hc
    omega
  by_cases ho : Odd c
  · rw [if_pos ho]
    exact odd_index_term hs a b n c ha hb ho hab hr
  · rw [if_neg ho, even_index_vanishes hs a b n c ha hb ho hr, nsmul_zero]

end OMA.S_mo_226832_c2

theorem OMA.solution : type_of% @OMA.S_mo_226832_c2.main := OMA.S_mo_226832_c2.main_proof
