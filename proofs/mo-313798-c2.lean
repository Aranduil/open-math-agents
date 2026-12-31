import OMAStatements.S_mo_313798_c2

namespace Mo313798C2

open OMA.S_mo_313798_c2

/-! ### Basic KFoldSidon helpers -/

private lemma kFoldSidon_empty (k : ℕ) : KFoldSidon k ∅ := by
  intro c x _ _ hx _ _
  exact False.elim (Finset.notMem_empty _ (hx 0))

private lemma kFoldSidon_singleton (k a : ℕ) : KFoldSidon k {a} := by
  intro c x _ hsum hx _ t
  have hxa : ∀ i : Fin 4, x i = a := fun i => Finset.mem_singleton.mp (hx i)
  by_cases ht : a = t
  · subst ht
    simpa [hxa] using hsum
  · have hne : ∀ i : Fin 4, x i ≠ t := fun i => by rw [hxa i]; exact ht
    simp [hne]

/-- If `c : Fin 4 -> Z` satisfies `sum c = 0` and `|c i| <= k`, and `0 <= u i <= M`,
then `|sum c_i * u_i| <= 2 * k * M`. -/
private lemma abs_sum_mul_le_two_mul {k M : ℤ} (hM : 0 ≤ M)
    (c u : Fin 4 → ℤ) (hc : ∀ i, |c i| ≤ k) (hsum : (∑ i, c i) = 0)
    (hu0 : ∀ i, 0 ≤ u i) (huM : ∀ i, u i ≤ M) :
    |∑ i, c i * u i| ≤ 2 * k * M := by
  let P : ℤ := ∑ i : Fin 4, max (c i) 0
  let Q : ℤ := ∑ i : Fin 4, max (-c i) 0
  have hPQ_sub : P - Q = 0 := by
    have h1 : P - Q = ∑ i : Fin 4, (max (c i) 0 - max (-c i) 0) := by
      dsimp [P, Q]
      rw [← Finset.sum_sub_distrib]
    rw [h1]
    have h2 : ∀ i : Fin 4, max (c i) 0 - max (-c i) 0 = c i := fun i => by
      rcases le_total 0 (c i) with h | h
      · rw [max_eq_left h, max_eq_right (by omega)]; omega
      · rw [max_eq_right h, max_eq_left (by omega)]; omega
    simp [h2, hsum]
  have hPQ_add : P + Q ≤ 4 * k := by
    have h1 : P + Q = ∑ i : Fin 4, |c i| := by
      dsimp [P, Q]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total 0 (c i) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by omega)]; omega
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by omega)]; omega
    rw [h1]
    calc (∑ i : Fin 4, |c i|) ≤ ∑ _i : Fin 4, k := Finset.sum_le_sum fun i _ => hc i
      _ = 4 * k := by norm_num
  have hP : P ≤ 2 * k := by omega
  have hQ : Q ≤ 2 * k := by omega
  have hsplit : (∑ i : Fin 4, c i * u i) =
      (∑ i : Fin 4, max (c i) 0 * u i) - (∑ i : Fin 4, max (-c i) 0 * u i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (c i) with h | h
    · rw [max_eq_left h, max_eq_right (by omega)]; ring
    · rw [max_eq_right h, max_eq_left (by omega)]; ring
  have hpos_le : (∑ i : Fin 4, max (c i) 0 * u i) ≤ P * M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (huM i) (le_max_right _ _)
  have hpos_ge : 0 ≤ ∑ i : Fin 4, max (c i) 0 * u i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (hu0 i)
  have hneg_le : (∑ i : Fin 4, max (-c i) 0 * u i) ≤ Q * M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (huM i) (le_max_right _ _)
  have hneg_ge : 0 ≤ ∑ i : Fin 4, max (-c i) 0 * u i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (hu0 i)
  rw [abs_le]
  constructor
  · have : -(2 * k * M) ≤ -(Q * M) := by nlinarith
    linarith
  · have : P * M ≤ 2 * k * M := by nlinarith
    linarith

/-! ### Part 1: Cilleruelo-Timmons Upper Bound -/

private def sliceB (A : Finset ℕ) (r i : ℕ) : Finset ℕ :=
  (A.filter (fun a => a % r = i)).image (fun a => a / r)

private lemma sum_card_sliceB (A : Finset ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ i ∈ Finset.range r, (sliceB A r i).card) = A.card := by
  have hcard : ∀ i ∈ Finset.range r,
      (sliceB A r i).card = (A.filter (fun a => a % r = i)).card := by
    intro i _
    apply Finset.card_image_of_injOn
    intro a₁ ha₁ a₂ ha₂ hdiv
    dsimp only at hdiv
    simp only [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
    have h1 := Nat.div_add_mod a₁ r
    have h2 := Nat.div_add_mod a₂ r
    rw [hdiv, ha₁.2, ← ha₂.2] at h1
    omega
  rw [Finset.sum_congr rfl hcard]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun a => a % r)
    (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a (by omega)))).symm

private lemma sliceB_mem_le {A : Finset ℕ} {N r i b : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hb : b ∈ sliceB A r i) : b ≤ N / r := by
  rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
  have haA : a ∈ A := (Finset.mem_filter.mp ha).1
  have haN : a ≤ N := (Finset.mem_Icc.mp (hA haA)).2
  exact Nat.div_le_div_right haN

/-- Key disjointness lemma: distinct differences across slices `(r, i)` are pairwise distinct. -/
private lemma sliceB_diff_inj {k : ℕ} {A : Finset ℕ} (hS : KFoldSidon k A)
    {r r' i i' b₁ b₂ b₁' b₂' : ℕ}
    (hr : r ∈ Finset.Icc 1 k) (hr' : r' ∈ Finset.Icc 1 k)
    (hb₁ : b₁ ∈ sliceB A r i) (hb₂ : b₂ ∈ sliceB A r i) (hne : b₁ ≠ b₂)
    (hb₁' : b₁' ∈ sliceB A r' i') (hb₂' : b₂' ∈ sliceB A r' i') (hne' : b₁' ≠ b₂')
    (hdiff : (b₁ : ℤ) - (b₂ : ℤ) = (b₁' : ℤ) - (b₂' : ℤ)) :
    r = r' ∧ i = i' ∧ b₁ = b₁' ∧ b₂ = b₂' := by
  rcases Finset.mem_image.mp hb₁ with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨a₂, ha₂, rfl⟩
  rcases Finset.mem_image.mp hb₁' with ⟨a₁', ha₁', rfl⟩
  rcases Finset.mem_image.mp hb₂' with ⟨a₂', ha₂', rfl⟩
  rcases Finset.mem_filter.mp ha₁ with ⟨ha₁A, hm₁⟩
  rcases Finset.mem_filter.mp ha₂ with ⟨ha₂A, hm₂⟩
  rcases Finset.mem_filter.mp ha₁' with ⟨ha₁'A, hm₁'⟩
  rcases Finset.mem_filter.mp ha₂' with ⟨ha₂'A, hm₂'⟩
  rcases Finset.mem_Icc.mp hr with ⟨hr1, hrk⟩
  rcases Finset.mem_Icc.mp hr' with ⟨hr'1, hr'k⟩
  have ha12 : a₁ ≠ a₂ := fun h => hne (by rw [h])
  have ha12' : a₁' ≠ a₂' := fun h => hne' (by rw [h])
  have hda : (a₁ : ℤ) - (a₂ : ℤ) = (r : ℤ) * ((a₁ / r : ℕ) - (a₂ / r : ℕ)) := by
    have h1 : (r : ℤ) * (a₁ / r : ℕ) + (i : ℤ) = (a₁ : ℤ) := by
      have := Nat.div_add_mod a₁ r
      rw [hm₁] at this
      exact_mod_cast this
    have h2 : (r : ℤ) * (a₂ / r : ℕ) + (i : ℤ) = (a₂ : ℤ) := by
      have := Nat.div_add_mod a₂ r
      rw [hm₂] at this
      exact_mod_cast this
    linarith
  have hda' : (a₁' : ℤ) - (a₂' : ℤ) = (r' : ℤ) * ((a₁' / r' : ℕ) - (a₂' / r' : ℕ)) := by
    have h1 : (r' : ℤ) * (a₁' / r' : ℕ) + (i' : ℤ) = (a₁' : ℤ) := by
      have := Nat.div_add_mod a₁' r'
      rw [hm₁'] at this
      exact_mod_cast this
    have h2 : (r' : ℤ) * (a₂' / r' : ℕ) + (i' : ℤ) = (a₂' : ℤ) := by
      have := Nat.div_add_mod a₂' r'
      rw [hm₂'] at this
      exact_mod_cast this
    linarith
  let c : Fin 4 → ℤ := ![(r' : ℤ), -(r' : ℤ), -(r : ℤ), (r : ℤ)]
  let x : Fin 4 → ℕ := ![a₁, a₂, a₁', a₂']
  have hc_le : ∀ j : Fin 4, |c j| ≤ (k : ℤ) := by
    intro j
    fin_cases j <;> simp [c] <;> omega
  have hc_sum : (∑ j : Fin 4, c j) = 0 := by
    simp [Fin.sum_univ_four, c]
  have hx_mem : ∀ j : Fin 4, x j ∈ A := by
    intro j
    fin_cases j <;> simp [x, ha₁A, ha₂A, ha₁'A, ha₂'A]
  have hlin : (∑ j : Fin 4, c j * (x j : ℤ)) = 0 := by
    simp only [Fin.sum_univ_four, c, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hmul : (r' : ℤ) * ((a₁ : ℤ) - (a₂ : ℤ)) = (r : ℤ) * ((a₁' : ℤ) - (a₂' : ℤ)) := by
      rw [hda, hda', hdiff]; ring
    linarith
  have htriv := hS c x hc_le hc_sum hx_mem hlin
  have ht1 := htriv a₁
  simp only [Fin.sum_univ_four, c, x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ↓reduceIte] at ht1
  have hneq21 : a₂ ≠ a₁ := ha12.symm
  simp only [hneq21, ↓reduceIte] at ht1
  have ha1eq : a₁' = a₁ := by
    by_contra hne1
    simp only [hne1, ↓reduceIte] at ht1
    split_ifs at ht1 <;> omega
  have hneq2'1 : a₂' ≠ a₁ := by
    rw [← ha1eq]; exact ha12'.symm
  simp only [ha1eq, hneq2'1, ↓reduceIte] at ht1
  have hreq : r = r' := by omega
  have ht2 := htriv a₂
  simp only [Fin.sum_univ_four, c, x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ha12, ha1eq, ↓reduceIte] at ht2
  have ha2eq : a₂' = a₂ := by
    by_contra hne2
    simp only [hne2, ↓reduceIte] at ht2
    omega
  refine ⟨hreq, ?_, ?_, ?_⟩
  · rw [← hm₁, ← hm₁', hreq, ha1eq]
  · rw [hreq, ha1eq]
  · rw [hreq, ha2eq]

private lemma part1_upper_bound (k N : ℕ) (A : Finset ℕ)
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hA : A ⊆ Finset.Icc 1 N) (hS : KFoldSidon k A) :
    (A.card : ℝ) ≤
      Real.sqrt ((N : ℝ) / (k : ℝ)) + 2 * ((k : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 4) + (k : ℝ) + 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let m : ℕ := Nat.ceil (((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4))
  have hm_pos : 1 ≤ m := by
    have h1 : (0 : ℝ) < ((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4) := by positivity
    exact Nat.ceil_pos.mpr h1
  let C : Finset ℕ := Finset.range m
  let rep (r i z : ℕ) : ℕ :=
    ((sliceB A r i ×ˢ C).filter (fun p => p.1 + p.2 = z)).card
  have hrep_sum : ∀ r i, 1 ≤ r →
      (∑ z ∈ Finset.range (N / r + m), rep r i z) = (sliceB A r i).card * m := by
    intro r i _
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := sliceB A r i ×ˢ C) (t := Finset.range (N / r + m)) (f := fun p => p.1 + p.2)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have hb := sliceB_mem_le hA hp1
        have hc := Finset.mem_range.mp hp2
        dsimp only
        exact Finset.mem_range.mpr (by omega))
    rw [← hfib, Finset.card_product, Finset.card_range]
  let off (r i : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((sliceB A r i ×ˢ C) ×ˢ (sliceB A r i ×ˢ C)).filter
      (fun q => q.1.1 ≠ q.2.1 ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2)
  have hrep_sq : ∀ r i, 1 ≤ r →
      (∑ z ∈ Finset.range (N / r + m), (rep r i z) ^ 2) =
        (sliceB A r i).card * m + (off r i).card := by
    intro r i _
    let P := sliceB A r i ×ˢ C
    let EqPairs := (P ×ˢ P).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    have h1 : (∑ z ∈ Finset.range (N / r + m), (rep r i z) ^ 2) = EqPairs.card := by
      have hterm : ∀ z ∈ Finset.range (N / r + m),
          (rep r i z) ^ 2 = (EqPairs.filter (fun q => q.1.1 + q.1.2 = z)).card := by
        intro z _
        rw [sq, ← Finset.card_product]
        congr 1
        ext ⟨p1, p2⟩
        simp only [EqPairs, P, Finset.mem_product, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp1, hz1⟩, ⟨hp2, hz2⟩⟩
          exact ⟨⟨⟨hp1, hp2⟩, by omega⟩, hz1⟩
        · rintro ⟨⟨⟨hp1, hp2⟩, hsum⟩, hz1⟩
          exact ⟨⟨hp1, hz1⟩, ⟨hp2, by omega⟩⟩
      rw [Finset.sum_congr rfl hterm]
      exact (Finset.card_eq_sum_card_fiberwise (s := EqPairs)
        (t := Finset.range (N / r + m)) (f := fun q => q.1.1 + q.1.2)
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqP, _⟩
          rcases Finset.mem_product.mp hqP with ⟨hq1, _⟩
          rcases Finset.mem_product.mp hq1 with ⟨hb1, hc1⟩
          have hb := sliceB_mem_le hA hb1
          have hc := Finset.mem_range.mp hc1
          dsimp only
          exact Finset.mem_range.mpr (by omega))).symm
    rw [h1]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := EqPairs) (p := fun q => q.1.1 = q.2.1)
    rw [← hpart]
    have hdiag : (EqPairs.filter (fun q => q.1.1 = q.2.1)).card = (sliceB A r i).card * m := by
      have hbij : EqPairs.filter (fun q => q.1.1 = q.2.1) = P.image (fun p => (p, p)) := by
        ext ⟨p1, p2⟩
        simp only [EqPairs, P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨hp1, _⟩, hsum⟩, hfst⟩
          refine ⟨p1, hp1, ?_⟩
          rcases p1 with ⟨b1, c1⟩
          rcases p2 with ⟨b2, c2⟩
          simp only [Prod.mk.injEq, true_and] at hfst hsum ⊢
          exact ⟨hfst, by omega⟩
        · rintro ⟨p, hp, hpeq⟩
          rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hp, hp⟩, rfl⟩, rfl⟩
      rw [hbij, Finset.card_image_of_injective _ (fun p1 p2 h => (Prod.mk.inj h).1),
        Finset.card_product, Finset.card_range]
    have hoff : EqPairs.filter (fun q => ¬ q.1.1 = q.2.1) = off r i := by
      ext q
      simp only [EqPairs, off, P, Finset.mem_filter]
      tauto
    rw [hdiag, hoff]
  have hoff_sum :
      (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, (off r i).card) ≤ m ^ 2 := by
    let Big := (Finset.Icc 1 k).sigma (fun r => (Finset.range r).sigma (fun i => off r i))
    have hcard_big : Big.card =
        ∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, (off r i).card := by
      simp [Big, Finset.card_sigma]
    rw [← hcard_big, sq, ← Finset.card_range m, ← Finset.card_product]
    let proj : (Σ _r : ℕ, Σ _i : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ :=
      fun ⟨_, ⟨_, ⟨⟨_, c₁⟩, ⟨_, c₂⟩⟩⟩⟩ => (c₁, c₂)
    refine Finset.card_le_card_of_injOn proj ?_ ?_
    · intro s hs
      rcases s with ⟨r, ⟨i, ⟨⟨b₁, c₁⟩, ⟨b₂, c₂⟩⟩⟩⟩
      simp only [Big, Finset.mem_coe, Finset.mem_sigma, off, Finset.mem_filter,
        Finset.mem_product] at hs
      rcases hs with ⟨_, _, ⟨⟨⟨_, hc₁⟩, ⟨_, hc₂⟩⟩, _, _⟩⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hc₁, hc₂⟩)
    · intro s₁ hs₁ s₂ hs₂ heq
      rcases s₁ with ⟨r₁, ⟨i₁, ⟨⟨b₁, c₁⟩, ⟨b₂, c₂⟩⟩⟩⟩
      rcases s₂ with ⟨r₂, ⟨i₂, ⟨⟨b₁', c₁'⟩, ⟨b₂', c₂'⟩⟩⟩⟩
      simp only [proj, Prod.mk.injEq] at heq
      rcases heq with ⟨hc1, hc2⟩
      subst hc1; subst hc2
      simp only [Big, Finset.mem_coe, Finset.mem_sigma, off, Finset.mem_filter,
        Finset.mem_product] at hs₁ hs₂
      rcases hs₁ with ⟨hr₁, hi₁, ⟨⟨⟨hb₁, _⟩, ⟨hb₂, _⟩⟩, hne₁, hsum₁⟩⟩
      rcases hs₂ with ⟨hr₂, hi₂, ⟨⟨⟨hb₁', _⟩, ⟨hb₂', _⟩⟩, hne₂, hsum₂⟩⟩
      have hdiff : (b₁ : ℤ) - (b₂ : ℤ) = (b₁' : ℤ) - (b₂' : ℤ) := by omega
      rcases sliceB_diff_inj hS hr₁ hr₂ hb₁ hb₂ hne₁ hb₁' hb₂' hne₂ hdiff with
        ⟨rfl, rfl, rfl, rfl⟩
      rfl
  have htriple_upper :
      (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r,
        ∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ) ^ 2) ≤
      (m : ℝ) * (k : ℝ) * (A.card : ℝ) + (m : ℝ) ^ 2 := by
    have hnat : (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r,
        ∑ z ∈ Finset.range (N / r + m), (rep r i z) ^ 2) ≤
        m * k * A.card + m ^ 2 := by
      have hstep1 : (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r,
          ∑ z ∈ Finset.range (N / r + m), (rep r i z) ^ 2) =
          (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, (sliceB A r i).card * m) +
          (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, (off r i).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact hrep_sq r i (Finset.mem_Icc.mp hr).1
      rw [hstep1]
      have hdiag_tot : (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, (sliceB A r i).card * m) =
          m * k * A.card := by
        have hinner : ∀ r ∈ Finset.Icc 1 k,
            (∑ i ∈ Finset.range r, (sliceB A r i).card * m) = A.card * m := by
          intro r hr
          rw [← Finset.sum_mul, sum_card_sliceB A (Finset.mem_Icc.mp hr).1]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have : k + 1 - 1 = k := by omega
        rw [this]; ring
      rw [hdiag_tot]
      exact Nat.add_le_add_left hoff_sum _
    have hcast : ((∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r,
        ∑ z ∈ Finset.range (N / r + m), (rep r i z) ^ 2 : ℕ) : ℝ) ≤
        ((m * k * A.card + m ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have htriple_lower :
      (k : ℝ) * (m : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤
      ((N : ℝ) + (k : ℝ) * (m : ℝ)) *
        (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r,
          ∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ) ^ 2) := by
    have hper_r : ∀ r ∈ Finset.Icc 1 k,
        (m : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤
        ((N : ℝ) + (k : ℝ) * (m : ℝ)) *
          (∑ i ∈ Finset.range r, ∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ) ^ 2) := by
      intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrk⟩
      have hcs_z : ∀ i ∈ Finset.range r,
          ((sliceB A r i).card : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤
          ((N / r + m : ℕ) : ℝ) *
            ∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ) ^ 2 := by
        intro i _
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (N / r + m))
          (f := fun z => (rep r i z : ℝ))
        have hsum_cast : (∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ)) =
            ((sliceB A r i).card : ℝ) * (m : ℝ) := by
          have := hrep_sum r i hr1
          exact_mod_cast this
        rw [hsum_cast, Finset.card_range] at hcs
        linarith [mul_pow ((sliceB A r i).card : ℝ) (m : ℝ) 2]
      have hsum_i :
          (m : ℝ) ^ 2 * (∑ i ∈ Finset.range r, ((sliceB A r i).card : ℝ) ^ 2) ≤
          ((N / r + m : ℕ) : ℝ) *
            (∑ i ∈ Finset.range r, ∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        linarith [hcs_z i hi]
      have hcs_i : (A.card : ℝ) ^ 2 ≤
          (r : ℝ) * (∑ i ∈ Finset.range r, ((sliceB A r i).card : ℝ) ^ 2) := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range r)
          (f := fun i => ((sliceB A r i).card : ℝ))
        have hsum_cast : (∑ i ∈ Finset.range r, ((sliceB A r i).card : ℝ)) = (A.card : ℝ) := by
          exact_mod_cast sum_card_sliceB A hr1
        rw [hsum_cast, Finset.card_range] at hcs
        exact hcs
      have hr_bound : (r : ℝ) * ((N / r + m : ℕ) : ℝ) ≤ (N : ℝ) + (k : ℝ) * (m : ℝ) := by
        have hnat : r * (N / r + m) ≤ N + k * m := by
          have hdiv := Nat.mul_div_le N r
          have hrm : r * m ≤ k * m := Nat.mul_le_mul_right m hrk
          nlinarith
        exact_mod_cast hnat
      have hnn : 0 ≤ ∑ i ∈ Finset.range r,
          ∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (m : ℝ) ^ 2 * (A.card : ℝ) ^ 2
          ≤ (m : ℝ) ^ 2 * ((r : ℝ) * ∑ i ∈ Finset.range r, ((sliceB A r i).card : ℝ) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hcs_i (sq_nonneg _)
        _ = (r : ℝ) * ((m : ℝ) ^ 2 * ∑ i ∈ Finset.range r, ((sliceB A r i).card : ℝ) ^ 2) := by
            ring
        _ ≤ (r : ℝ) * (((N / r + m : ℕ) : ℝ) *
              ∑ i ∈ Finset.range r, ∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hsum_i (Nat.cast_nonneg _)
        _ = ((r : ℝ) * ((N / r + m : ℕ) : ℝ)) *
              ∑ i ∈ Finset.range r, ∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ) ^ 2 := by
            ring
        _ ≤ ((N : ℝ) + (k : ℝ) * (m : ℝ)) *
              ∑ i ∈ Finset.range r, ∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ) ^ 2 := by
            exact mul_le_mul_of_nonneg_right hr_bound hnn
    have hsum_r := Finset.sum_le_sum hper_r
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum] at hsum_r
    have hksub : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by
      have : k + 1 - 1 = k := by omega
      rw [this]
    rw [hksub] at hsum_r
    linarith
  have hcomb : (k : ℝ) * (m : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤
      ((N : ℝ) + (k : ℝ) * (m : ℝ)) * ((m : ℝ) * (k : ℝ) * (A.card : ℝ) + (m : ℝ) ^ 2) := by
    calc (k : ℝ) * (m : ℝ) ^ 2 * (A.card : ℝ) ^ 2
        ≤ ((N : ℝ) + (k : ℝ) * (m : ℝ)) *
            (∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r,
              ∑ z ∈ Finset.range (N / r + m), (rep r i z : ℝ) ^ 2) := htriple_lower
      _ ≤ ((N : ℝ) + (k : ℝ) * (m : ℝ)) * ((m : ℝ) * (k : ℝ) * (A.card : ℝ) + (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left htriple_upper (by positivity)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hquad : (A.card : ℝ) ^ 2 ≤
      ((N : ℝ) / (m : ℝ) + (k : ℝ)) * (A.card : ℝ) + (N : ℝ) / (k : ℝ) + (m : ℝ) := by
    have hkm2 : (0 : ℝ) < (k : ℝ) * (m : ℝ) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hcomb hkm2.le
    have hlhs : (k : ℝ) * (m : ℝ) ^ 2 * (A.card : ℝ) ^ 2 / ((k : ℝ) * (m : ℝ) ^ 2) =
        (A.card : ℝ) ^ 2 := by field_simp
    have hrhs : ((N : ℝ) + (k : ℝ) * (m : ℝ)) * ((m : ℝ) * (k : ℝ) * (A.card : ℝ) + (m : ℝ) ^ 2) /
        ((k : ℝ) * (m : ℝ) ^ 2) =
        ((N : ℝ) / (m : ℝ) + (k : ℝ)) * (A.card : ℝ) + (N : ℝ) / (k : ℝ) + (m : ℝ) := by
      field_simp
      ring
    linarith
  let u : ℝ := Real.sqrt ((N : ℝ) / (k : ℝ))
  let v : ℝ := ((k : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 4)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hv_pos : 0 < v := by positivity
  have hu_sq : u ^ 2 = (N : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)
  have huv : u * v = ((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4) := by
    have h1 : (u * v) ^ 4 = (N : ℝ) ^ 3 / (k : ℝ) := by
      have hv4 : v ^ 4 = (k : ℝ) * (N : ℝ) := by
        dsimp [v]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hu4 : u ^ 4 = ((N : ℝ) / (k : ℝ)) ^ 2 := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ = ((N : ℝ) / (k : ℝ)) ^ 2 := by rw [hu_sq]
      calc (u * v) ^ 4 = u ^ 4 * v ^ 4 := by ring
        _ = ((N : ℝ) / (k : ℝ)) ^ 2 * ((k : ℝ) * (N : ℝ)) := by rw [hu4, hv4]
        _ = (N : ℝ) ^ 3 / (k : ℝ) := by field_simp
    have h2 : (((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 = (N : ℝ) ^ 3 / (k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hnn1 : 0 ≤ u * v := mul_nonneg hu_nn hv_pos.le
    have hnn2 : 0 ≤ ((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4) := by positivity
    exact (pow_left_inj₀ hnn1 hnn2 (by norm_num : (4 : ℕ) ≠ 0)).mp (h1.trans h2.symm)
  have hN_div_m : (N : ℝ) / (m : ℝ) ≤ v := by
    have hm_ge : ((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) := Nat.le_ceil _
    have hprod : ((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4) * v = (N : ℝ) := by
      have h4 : (((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4) * v) ^ 4 = (N : ℝ) ^ 4 := by
        have ha4 : (((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 = (N : ℝ) ^ 3 / (k : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hv4 : v ^ 4 = (k : ℝ) * (N : ℝ) := by
          dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        calc (((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4) * v) ^ 4
            = (((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 * v ^ 4 := by ring
          _ = ((N : ℝ) ^ 3 / (k : ℝ)) * ((k : ℝ) * (N : ℝ)) := by rw [ha4, hv4]
          _ = (N : ℝ) ^ 4 := by field_simp
      have hnn1 : 0 ≤ ((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4) * v := by positivity
      exact (pow_left_inj₀ hnn1 (Nat.cast_nonneg N) (by norm_num : (4 : ℕ) ≠ 0)).mp h4
    rw [div_le_iff₀ hm_real_pos]
    calc (N : ℝ) = ((N : ℝ) ^ 3 / (k : ℝ)) ^ ((1 : ℝ) / 4) * v := hprod.symm
      _ ≤ (m : ℝ) * v := mul_le_mul_of_nonneg_right hm_ge hv_pos.le
      _ = v * (m : ℝ) := mul_comm _ _
  have hm_le : (m : ℝ) ≤ u * v + 1 := by
    rw [huv]
    exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  change (A.card : ℝ) ≤ u + 2 * v + (k : ℝ) + 1
  by_contra hgt
  push Not at hgt
  have h1 : (A.card : ℝ) ^ 2 ≤ (v + (k : ℝ)) * (A.card : ℝ) + u ^ 2 + (u * v + 1) := by
    have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right (add_le_add_right hN_div_m (k : ℝ)) hA_nn
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-! ### Part 2: Twisted Cubic Polynomial Lower Bound -/

private def twistedMap (k p t : ℕ) : ℕ :=
  1 + t + (2 * k * p + 1) * (t ^ 2 % p) + (2 * k * p + 1) ^ 2 * (t ^ 3 % p)

private lemma twistedMap_injOn (k p : ℕ) (hk : 1 ≤ k) :
    Set.InjOn (twistedMap k p) (Finset.range p : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 : t₁ < p := Finset.mem_range.mp ht₁
  have h2 : t₂ < p := Finset.mem_range.mp ht₂
  set B := 2 * k * p + 1
  have hB1 : t₁ < B := by dsimp [B]; nlinarith
  have hB2 : t₂ < B := by dsimp [B]; nlinarith
  have heq' : t₁ + B * (t₁ ^ 2 % p + B * (t₁ ^ 3 % p)) =
      t₂ + B * (t₂ ^ 2 % p + B * (t₂ ^ 3 % p)) := by
    dsimp [twistedMap, B] at heq ⊢; linarith
  have hmod := congrArg (fun n => n % B) heq'
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB1, Nat.mod_eq_of_lt hB2] at hmod
  exact hmod

private lemma twistedCubic_kFoldSidon (k p : ℕ) (hk : 1 ≤ k) (hp : p.Prime) (h4k : 4 * k < p) :
    KFoldSidon k ((Finset.range p).image (twistedMap k p)) := by
  intro c x hc_le hc_sum hx_mem hlin val
  have hp_pos : 0 < p := hp.pos
  have hf_inj := twistedMap_injOn k p hk
  have hex : ∀ i : Fin 4, ∃ t : ℕ, t < p ∧ twistedMap k p t = x i := by
    intro i
    rcases Finset.mem_image.mp (hx_mem i) with ⟨t, ht, hft⟩
    exact ⟨t, Finset.mem_range.mp ht, hft⟩
  choose t ht_lt hft using hex
  set B : ℕ := 2 * k * p + 1
  set D₀ : ℤ := ∑ i : Fin 4, c i * (t i : ℤ)
  set D₁ : ℤ := ∑ i : Fin 4, c i * ((t i ^ 2 % p : ℕ) : ℤ)
  set D₂ : ℤ := ∑ i : Fin 4, c i * ((t i ^ 3 % p : ℕ) : ℤ)
  have hB_eq : D₀ + (B : ℤ) * (D₁ + (B : ℤ) * D₂) = 0 := by
    have h1 : (∑ i : Fin 4, c i * (x i : ℤ)) =
        (∑ i : Fin 4, c i) + D₀ + (B : ℤ) * D₁ + (B : ℤ) ^ 2 * D₂ := by
      simp only [D₀, D₁, D₂, ← hft, twistedMap, B, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [h1, hc_sum] at hlin
    linarith
  have hB_pos : (0 : ℤ) < (B : ℤ) := by positivity
  have hD0_lt : |D₀| < (B : ℤ) := by
    have hle := abs_sum_mul_le_two_mul (k := (k : ℤ)) (M := (p : ℤ) - 1) (by omega)
      c (fun i => (t i : ℤ)) hc_le hc_sum (fun i => by omega)
      (fun i => by have := ht_lt i; omega)
    have hBval : (B : ℤ) = 2 * (k : ℤ) * (p : ℤ) + 1 := by dsimp [B]
    have h2 : 2 * (k : ℤ) * ((p : ℤ) - 1) < (B : ℤ) := by nlinarith
    exact lt_of_le_of_lt hle h2
  have hD1_lt : |D₁| < (B : ℤ) := by
    have hle := abs_sum_mul_le_two_mul (k := (k : ℤ)) (M := (p : ℤ) - 1) (by omega)
      c (fun i => ((t i ^ 2 % p : ℕ) : ℤ)) hc_le hc_sum (fun i => by omega)
      (fun i => by have := Nat.mod_lt (t i ^ 2) hp_pos; omega)
    have hBval : (B : ℤ) = 2 * (k : ℤ) * (p : ℤ) + 1 := by dsimp [B]
    have h2 : 2 * (k : ℤ) * ((p : ℤ) - 1) < (B : ℤ) := by nlinarith
    exact lt_of_le_of_lt hle h2
  have hD12_sum : D₁ + (B : ℤ) * D₂ = 0 := by
    by_contra hne
    have habs : 1 ≤ |D₁ + (B : ℤ) * D₂| := Int.one_le_abs hne
    have hge : (B : ℤ) ≤ |D₀| := by
      have : D₀ = -((B : ℤ) * (D₁ + (B : ℤ) * D₂)) := by linarith
      rw [this, abs_neg, abs_mul, abs_of_pos hB_pos]
      nlinarith
    linarith
  have hD0_zero : D₀ = 0 := by
    rw [hD12_sum, mul_zero, add_zero] at hB_eq
    exact hB_eq
  have hD2_zero : D₂ = 0 := by
    by_contra hne
    have habs : 1 ≤ |D₂| := Int.one_le_abs hne
    have hge : (B : ℤ) ≤ |D₁| := by
      have : D₁ = -((B : ℤ) * D₂) := by linarith
      rw [this, abs_neg, abs_mul, abs_of_pos hB_pos]
      nlinarith
    linarith
  have hD1_zero : D₁ = 0 := by
    rw [hD2_zero, mul_zero, add_zero] at hD12_sum
    exact hD12_sum
  have : Fact p.Prime := ⟨hp⟩
  have hpow_zmod : ∀ m ∈ Finset.range 4,
      (∑ i : Fin 4, (c i : ZMod p) * (t i : ZMod p) ^ m) = 0 := by
    intro m hm
    have hm4 : m < 4 := Finset.mem_range.mp hm
    interval_cases m
    · simp only [pow_zero, mul_one]
      have := congrArg (Int.cast (R := ZMod p)) hc_sum
      simpa using this
    · simp only [pow_one]
      have := congrArg (Int.cast (R := ZMod p)) hD0_zero
      simpa [D₀] using this
    · have := congrArg (Int.cast (R := ZMod p)) hD1_zero
      simp only [D₁, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_mod,
        Nat.cast_pow, Int.cast_zero] at this
      exact this
    · have := congrArg (Int.cast (R := ZMod p)) hD2_zero
      simp only [D₂, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_mod,
        Nat.cast_pow, Int.cast_zero] at this
      exact this
  by_cases hex_val : ∃ i₀ : Fin 4, x i₀ = val
  · rcases hex_val with ⟨i₀, hi₀⟩
    let v : ℕ := t i₀
    have hv_lt : v < p := ht_lt i₀
    have hiff : ∀ i : Fin 4, x i = val ↔ t i = v := by
      intro i
      rw [← hi₀, ← hft i, ← hft i₀]
      constructor
      · intro h
        exact hf_inj (Finset.mem_range.mpr (ht_lt i)) (Finset.mem_range.mpr hv_lt) h
      · intro h
        rw [h]
    have hrewrite : (∑ i : Fin 4, if x i = val then c i else 0) =
        (∑ i : Fin 4, if t i = v then c i else 0) :=
      Finset.sum_congr rfl fun i _ => by simp [hiff i]
    rw [hrewrite]
    let S_v : ℤ := ∑ i : Fin 4, if t i = v then c i else 0
    let U : Finset ℕ := (Finset.univ.image t).erase v
    have hU_card : U.card ≤ 3 := by
      have hv_mem : v ∈ Finset.univ.image t :=
        Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
      have himg : (Finset.univ.image t).card ≤ 4 := by
        calc (Finset.univ.image t).card ≤ (Finset.univ : Finset (Fin 4)).card :=
              Finset.card_image_le
          _ = 4 := by simp
      rw [Finset.card_erase_of_mem hv_mem]
      omega
    let P : Polynomial (ZMod p) :=
      ∏ u ∈ U, (Polynomial.X - Polynomial.C (u : ZMod p))
    have hP_deg : P.natDegree < 4 := by
      have hle : P.natDegree ≤ ∑ u ∈ U, (Polynomial.X - Polynomial.C (u : ZMod p)).natDegree :=
        Polynomial.natDegree_prod_le U _
      have h1 : (∑ u ∈ U, (Polynomial.X - Polynomial.C (u : ZMod p)).natDegree) = U.card := by
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    have hP_sum_zero : (∑ i : Fin 4, (c i : ZMod p) * P.eval (t i : ZMod p)) = 0 := by
      have heval : ∀ i : Fin 4,
          P.eval (t i : ZMod p) = ∑ m ∈ Finset.range 4, P.coeff m * (t i : ZMod p) ^ m :=
        fun i => Polynomial.eval_eq_sum_range' hP_deg (t i : ZMod p)
      simp_rw [heval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hfac : (∑ i : Fin 4, (c i : ZMod p) * (P.coeff m * (t i : ZMod p) ^ m)) =
          P.coeff m * (∑ i : Fin 4, (c i : ZMod p) * (t i : ZMod p) ^ m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfac, hpow_zmod m hm, mul_zero]
    have hP_collapse : (∑ i : Fin 4, (c i : ZMod p) * P.eval (t i : ZMod p)) =
        (S_v : ZMod p) * P.eval (v : ZMod p) := by
      have hterm : ∀ i : Fin 4,
          (c i : ZMod p) * P.eval (t i : ZMod p) =
          (if t i = v then (c i : ZMod p) else 0) * P.eval (v : ZMod p) := by
        intro i
        by_cases hti : t i = v
        · simp [hti]
        · simp only [hti, ↓reduceIte, zero_mul]
          have hmemU : t i ∈ U := Finset.mem_erase.mpr
            ⟨hti, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
          have hev0 : P.eval (t i : ZMod p) = 0 := by
            dsimp [P]
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero hmemU (by simp)
          rw [hev0, mul_zero]
      simp_rw [hterm]
      rw [← Finset.sum_mul]
      congr 1
      dsimp [S_v]
      push_cast
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    have hPv_ne : P.eval (v : ZMod p) ≠ 0 := by
      dsimp [P]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
      rcases Finset.mem_erase.mp hu with ⟨huv, huimg⟩
      rcases Finset.mem_image.mp huimg with ⟨j, _, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      intro hcast
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hv_lt, ZMod.val_natCast_of_lt (ht_lt j)] at hval
      exact huv hval.symm
    have hSv_zmod : (S_v : ZMod p) = 0 := by
      have hprod0 : (S_v : ZMod p) * P.eval (v : ZMod p) = 0 := by
        rw [← hP_collapse, hP_sum_zero]
      exact (mul_eq_zero.mp hprod0).resolve_right hPv_ne
    have hdvd : (p : ℤ) ∣ S_v := (ZMod.intCast_zmod_eq_zero_iff_dvd S_v p).mp hSv_zmod
    have habs : |S_v| < (p : ℤ) := by
      have h1 : |S_v| ≤ ∑ i : Fin 4, |(if t i = v then c i else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : (∑ i : Fin 4, |(if t i = v then c i else 0)|) ≤ ∑ _i : Fin 4, (k : ℤ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact hc_le i
        · simp
      have h3 : (∑ _i : Fin 4, (k : ℤ)) = 4 * (k : ℤ) := by norm_num
      omega
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      have h1 : 1 ≤ |q| := Int.one_le_abs hqne
      have : (p : ℤ) ≤ |S_v| := by
        rw [hq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (p : ℤ))]
        nlinarith
      linarith
    change S_v = 0
    rw [hq, hq0, mul_zero]
  · push Not at hex_val
    simp [hex_val]

private lemma part2_twisted_cubic (k N : ℕ) (hk : 1 ≤ k) (_hN : 1 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ KFoldSidon k A ∧
      ((N : ℝ) / (128 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) - 4 * (k : ℝ) - 1 ≤ (A.card : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  by_cases hsmall : N ≤ 8192 * k ^ 5
  · refine ⟨∅, Finset.empty_subset _, kFoldSidon_empty k, ?_⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    have hNle : (N : ℝ) ≤ 128 * (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ 3 := by
      have hnat : (N : ℝ) ≤ ((8192 * k ^ 5 : ℕ) : ℝ) := Nat.cast_le.mpr hsmall
      push_cast at hnat
      linarith
    have hdiv : (N : ℝ) / (128 * (k : ℝ) ^ 2) ≤ (4 * (k : ℝ)) ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpow : ((N : ℝ) / (128 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) ≤ 4 * (k : ℝ) := by
      calc ((N : ℝ) / (128 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3)
          ≤ ((4 * (k : ℝ)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
        _ = 4 * (k : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    linarith
  · push Not at hsmall
    let M : ℕ := Nat.floor (((N : ℝ) / (16 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3))
    have hM_ge : 8 * k ≤ M := by
      refine Nat.le_floor ?_
      have hNge : (16 * (k : ℝ) ^ 2) * ((8 * k : ℕ) : ℝ) ^ 3 ≤ (N : ℝ) := by
        have hnat : (8192 * k ^ 5 : ℕ) ≤ N := le_of_lt hsmall
        have hcast : ((8192 * k ^ 5 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnat
        push_cast at hcast ⊢
        linarith
      have hdiv : ((8 * k : ℕ) : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) / (16 * (k : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc ((8 * k : ℕ) : ℝ)
          = (((8 * k : ℕ) : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ ((N : ℝ) / (16 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
    have hM2_ne : M / 2 ≠ 0 := by omega
    obtain ⟨p, hp, hM2_lt_p, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 2) hM2_ne
    have hp_gt_4k : 4 * k < p := by omega
    have hp_le_M : p ≤ M := by omega
    have h16_le_N : 16 * k ^ 2 * p ^ 3 ≤ N := by
      have hp_real : (p : ℝ) ≤ ((N : ℝ) / (16 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) :=
        le_trans (Nat.cast_le.mpr hp_le_M) (Nat.floor_le (by positivity))
      have hcube : (p : ℝ) ^ 3 ≤ (N : ℝ) / (16 * (k : ℝ) ^ 2) := by
        calc (p : ℝ) ^ (3 : ℕ)
            ≤ (((N : ℝ) / (16 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hp_real 3
          _ = (N : ℝ) / (16 * (k : ℝ) ^ 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
      have hmul : 16 * (k : ℝ) ^ 2 * (p : ℝ) ^ 3 ≤ (N : ℝ) := by
        rw [le_div_iff₀ (by positivity)] at hcube
        linarith
      exact_mod_cast hmul
    have hp_lower : ((N : ℝ) / (128 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) ≤ (p : ℝ) := by
      have h2p : M + 1 ≤ 2 * p := by omega
      have hM_lt : ((N : ℝ) / (16 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) < (M : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2p_real : ((N : ℝ) / (16 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) ≤ 2 * (p : ℝ) := by
        have : ((M + 1 : ℕ) : ℝ) ≤ ((2 * p : ℕ) : ℝ) := Nat.cast_le.mpr h2p
        push_cast at this
        linarith
      have hscale : ((N : ℝ) / (128 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) * 2 =
          ((N : ℝ) / (16 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) := by
        have h2eq : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
          have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        conv_lhs => rw [h2eq]
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
        ring
      linarith
    let A : Finset ℕ := (Finset.range p).image (twistedMap k p)
    have hA_sub : A ⊆ Finset.Icc 1 N := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have ht_lt : t < p := Finset.mem_range.mp ht
      have hp_pos : 0 < p := hp.pos
      have hm2 : t ^ 2 % p ≤ p := le_of_lt (Nat.mod_lt _ hp_pos)
      have hm3 : t ^ 3 % p ≤ p := le_of_lt (Nat.mod_lt _ hp_pos)
      refine Finset.mem_Icc.mpr ⟨by dsimp [twistedMap]; omega, ?_⟩
      have hft_le : twistedMap k p t ≤ 16 * k ^ 2 * p ^ 3 := by
        dsimp [twistedMap]
        have hk1 : 1 ≤ k ^ 2 := by nlinarith
        have hp1 : 1 ≤ p := by omega
        have hkp : 1 ≤ k * p := by nlinarith
        have hB_le : 2 * k * p + 1 ≤ 3 * k * p := by nlinarith
        have h1 : (2 * k * p + 1) * (t ^ 2 % p) ≤ 3 * k * p ^ 2 := by
          calc (2 * k * p + 1) * (t ^ 2 % p) ≤ (3 * k * p) * p :=
                Nat.mul_le_mul hB_le hm2
            _ = 3 * k * p ^ 2 := by ring
        have h2 : (2 * k * p + 1) ^ 2 * (t ^ 3 % p) ≤ 9 * k ^ 2 * p ^ 3 := by
          have hsq : (2 * k * p + 1) ^ 2 ≤ (3 * k * p) ^ 2 := Nat.pow_le_pow_left hB_le 2
          calc (2 * k * p + 1) ^ 2 * (t ^ 3 % p) ≤ (3 * k * p) ^ 2 * p :=
                Nat.mul_le_mul hsq hm3
            _ = 9 * k ^ 2 * p ^ 3 := by ring
        have h3 : 3 * k * p ^ 2 ≤ 3 * k ^ 2 * p ^ 3 := by
          have : k * p ^ 2 ≤ k ^ 2 * p ^ 3 := by
            calc k * p ^ 2 = k * p ^ 2 * 1 := by ring
              _ ≤ k * p ^ 2 * (k * p) := Nat.mul_le_mul_left _ hkp
              _ = k ^ 2 * p ^ 3 := by ring
          linarith
        have h4 : 1 + t ≤ 4 * k ^ 2 * p ^ 3 := by
          have : p ≤ k ^ 2 * p ^ 3 := by
            calc p = p * 1 := by ring
              _ ≤ p * (k ^ 2 * p ^ 2) := Nat.mul_le_mul_left p (by nlinarith [pow_two k, pow_two p])
              _ = k ^ 2 * p ^ 3 := by ring
          linarith
        linarith
      exact le_trans hft_le h16_le_N
    have hA_card : A.card = p := by
      rw [Finset.card_image_of_injOn (twistedMap_injOn k p hk), Finset.card_range]
    refine ⟨A, hA_sub, twistedCubic_kFoldSidon k p hk hp hp_gt_4k, ?_⟩
    rw [hA_card]
    linarith

/-! ### Part 3: Order-Optimal k = 1 Construction -/

private lemma kFoldSidon_one_of_sidon {A : Finset ℕ}
    (hsid : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    KFoldSidon 1 A := by
  intro c x hc_le hc_sum hx_mem hlin t
  have hc_vals : ∀ i : Fin 4, c i = -1 ∨ c i = 0 ∨ c i = 1 := fun i => by
    have h := abs_le.mp (hc_le i); omega
  let P := Finset.univ.filter (fun i : Fin 4 => c i = 1)
  let Q := Finset.univ.filter (fun i : Fin 4 => c i = -1)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    simp only [P, Q, Finset.mem_filter] at hiP hiQ
    omega
  have hcard_le : P.card + Q.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc (P ∪ Q).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
      _ = 4 := by simp
  have hsum_PQ : ∀ g : Fin 4 → ℤ,
      (∑ i : Fin 4, c i * g i) = (∑ i ∈ P, g i) - (∑ i ∈ Q, g i) := by
    intro g
    have h1 : (∑ i : Fin 4, c i * g i) = ∑ i ∈ P ∪ Q, c i * g i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
      rcases hc_vals i with h | h | h
      · exact False.elim (hi.2 h)
      · simp [h]
      · exact False.elim (hi.1 h)
    rw [h1, Finset.sum_union hdisj]
    have hP : (∑ i ∈ P, c i * g i) = ∑ i ∈ P, g i :=
      Finset.sum_congr rfl fun i hi => by
        rw [(Finset.mem_filter.mp hi).2, one_mul]
    have hQ : (∑ i ∈ Q, c i * g i) = -(∑ i ∈ Q, g i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]; ring
    rw [hP, hQ]; ring
  have hcard_eq : P.card = Q.card := by
    have h := hsum_PQ (fun _ => 1)
    simp only [mul_one, hc_sum, Finset.sum_const, nsmul_eq_mul] at h
    omega
  have htarget : (∑ i : Fin 4, if x i = t then c i else 0) =
      (∑ i ∈ P, if x i = t then (1 : ℤ) else 0) - (∑ i ∈ Q, if x i = t then (1 : ℤ) else 0) := by
    have h := hsum_PQ (fun i => if x i = t then (1 : ℤ) else 0)
    have h2 : (∑ i : Fin 4, if x i = t then c i else 0) =
        ∑ i : Fin 4, c i * (if x i = t then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h2, h]
  rw [htarget]
  have hlin' : (∑ i ∈ P, (x i : ℤ)) = ∑ i ∈ Q, (x i : ℤ) := by
    have h := hsum_PQ (fun i => (x i : ℤ))
    linarith
  have hP_cases : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
  rcases hP_cases with h0 | h1 | h2
  · have hP0 : P = ∅ := Finset.card_eq_zero.mp h0
    have hQ0 : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hP0, hQ0]
  · rcases Finset.card_eq_one.mp h1 with ⟨i₁, hi₁⟩
    rcases Finset.card_eq_one.mp (by omega : Q.card = 1) with ⟨j₁, hj₁⟩
    rw [hi₁, hj₁] at hlin' ⊢
    simp only [Finset.sum_singleton] at hlin' ⊢
    have hx : x i₁ = x j₁ := by omega
    rw [hx]; ring
  · rcases Finset.card_eq_two.mp h2 with ⟨i₁, i₂, hi12, hPeq⟩
    rcases Finset.card_eq_two.mp (by omega : Q.card = 2) with ⟨j₁, j₂, hj12, hQeq⟩
    rw [hPeq, hQeq] at hlin' ⊢
    simp only [Finset.sum_pair hi12, Finset.sum_pair hj12] at hlin' ⊢
    have hnat : x i₁ + x i₂ = x j₁ + x j₂ := by omega
    rcases hsid (x i₁) (hx_mem i₁) (x i₂) (hx_mem i₂) (x j₁) (hx_mem j₁) (x j₂) (hx_mem j₂)
        hnat with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · rw [he1, he2]; ring
    · rw [he1, he2]; ring

/-- For any `t >= 1`, with `q = 2^t` and `M = q^2 - 1`, there exists a Bose-Chowla Sidon set
`B subseteq ZMod M` of cardinality `q` with `0 notin B`, closed under doubling `a |-> 2 * a`. -/
private lemma exists_artin_schreier_bose_chowla (t : ℕ) (ht : 1 ≤ t) :
    ∃ B : Finset (ZMod ((2 ^ t) ^ 2 - 1)),
      B.card = 2 ^ t ∧
      (0 : ZMod ((2 ^ t) ^ 2 - 1)) ∉ B ∧
      (∀ a₁ ∈ B, ∀ a₂ ∈ B, ∀ a₃ ∈ B, ∀ a₄ ∈ B,
        a₁ + a₂ = a₃ + a₄ → (a₁ = a₃ ∧ a₂ = a₄) ∨ (a₁ = a₄ ∧ a₂ = a₃)) ∧
      (∀ a ∈ B, (2 : ZMod ((2 ^ t) ^ 2 - 1)) * a ∈ B) := by
  classical
  set q : ℕ := 2 ^ t
  set M : ℕ := q ^ 2 - 1
  have h2t_ne : 2 * t ≠ 0 := by omega
  have hq_ge : 2 ≤ q := by
    dsimp [q]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hq2_eq : 2 ^ (2 * t) = q ^ 2 := by
    dsimp [q]; rw [pow_mul', Nat.pow_two]
  have hM_pos : 0 < M := by
    have : 4 ≤ q ^ 2 := by nlinarith
    dsimp [M]; omega
  have : NeZero M := ⟨by omega⟩
  have hM_add : M + 1 = q ^ 2 := by dsimp [M]; omega
  let K := GaloisField 2 (2 * t)
  have hcardK_nat : Nat.card K = q ^ 2 := by
    rw [GaloisField.card 2 (2 * t) h2t_ne, hq2_eq]
  have hfinK : Finite K := Nat.finite_of_card_ne_zero (by rw [hcardK_nat]; positivity)
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hcardK_nat]
  have hcardU : Fintype.card Kˣ = M := by
    rw [Fintype.card_units, hcardK]
  have h2_zero : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd_self : ∀ x : K, x + x = 0 := fun x => by
    have : x + x = 2 * x := by ring
    rw [this, h2_zero, zero_mul]
  have hneg_eq : ∀ x : K, -x = x := fun x =>
    neg_eq_of_add_eq_zero_right (hadd_self x)
  have hpow_add : ∀ (x y : K) (n : ℕ), (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) :=
    fun x y n => add_pow_char_pow x y 2 n
  have hpow_full : ∀ x : K, x ^ (2 ^ (2 * t)) = x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      exact zero_pow (by positivity)
    · let u : Kˣ := Units.mk0 x hx
      have huM : u ^ M = 1 := by
        rw [← hcardU]
        exact pow_card_eq_one
      have hxM : x ^ M = 1 := by
        have := congrArg (fun v : Kˣ => (v : K)) huM
        simpa [u] using this
      rw [hq2_eq, ← hM_add, pow_succ, hxM, one_mul]
  -- Pick generator theta of cyclic group Kˣ
  obtain ⟨θ, hθ_gen⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hordθ : orderOf θ = M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hθ_gen, Nat.card_eq_fintype_card, hcardU]
  -- Fixed subfield F = {x : K | x^q = x} as a Finset K
  let F : Finset K := Finset.univ.filter (fun x : K => x ^ q = x)
  have hF_zero : (0 : K) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact zero_pow (by omega)
  have hF_one : (1 : K) ∈ F := by
    simp [F]
  have hF_add : ∀ {x y : K}, x ∈ F → y ∈ F → x + y ∈ F := by
    intro x y hx hy
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    dsimp [q] at hx hy ⊢
    rw [hpow_add, hx, hy]
  have hF_mul : ∀ {x y : K}, x ∈ F → y ∈ F → x * y ∈ F := by
    intro x y hx hy
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    rw [mul_pow, hx, hy]
  have hF_inv : ∀ {x : K}, x ∈ F → x⁻¹ ∈ F := by
    intro x hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [inv_pow, hx]
  -- Compute F.card = q using generator theta
  have hM_fac : M = (q - 1) * (q + 1) := by
    dsimp [M]
    have : q ^ 2 = (q - 1) * (q + 1) + 1 := by
      zify [show 1 ≤ q by omega]
      ring
    omega
  have hF_card : F.card = q := by
    let g : ℕ → K := fun j => ((θ ^ (j * (q + 1)) : Kˣ) : K)
    have hF_eq : F = insert 0 ((Finset.range (q - 1)).image g) := by
      ext x
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, Finset.mem_range]
      constructor
      · intro hxq
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          let u : Kˣ := Units.mk0 x hx0
          have hu_mem : u ∈ Subgroup.zpowers θ := hθ_gen u
          obtain ⟨m, hm⟩ := hu_mem
          dsimp only at hm
          have hm_mod : θ ^ ((m % (M : ℤ)).toNat) = u := by
            have hnn : 0 ≤ m % (M : ℤ) := Int.emod_nonneg m (by omega)
            have h1 : θ ^ (m % (M : ℤ)) = θ ^ m := by
              have hdiv := Int.mul_ediv_add_emod m (M : ℤ)
              have hθM : θ ^ (M : ℤ) = 1 := by
                rw [zpow_natCast, ← hordθ, pow_orderOf_eq_one]
              calc θ ^ (m % (M : ℤ))
                  = (θ ^ (M : ℤ)) ^ (m / (M : ℤ)) * θ ^ (m % (M : ℤ)) := by rw [hθM, one_zpow, one_mul]
                _ = θ ^ ((M : ℤ) * (m / (M : ℤ)) + m % (M : ℤ)) := by rw [← zpow_mul, ← zpow_add]
                _ = θ ^ m := by rw [hdiv]
            rw [← hm, ← h1, ← zpow_natCast, Int.toNat_of_nonneg hnn]
          let k : ℕ := (m % (M : ℤ)).toNat
          have hk_lt : k < M := by
            have hlt := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < (M : ℤ))
            have hnn := Int.emod_nonneg m (by omega : (M : ℤ) ≠ 0)
            omega
          have hu_pow : u ^ (q - 1) = 1 := by
            apply Units.ext
            have h1 : x ^ (q - 1) * x = x := by
              rw [← pow_succ, show q - 1 + 1 = q by omega, hxq]
            have h2 : x ^ (q - 1) * x = 1 * x := by rw [one_mul]; exact h1
            exact mul_right_cancel₀ hx0 h2
          have hθ_pow : θ ^ (k * (q - 1)) = 1 := by
            rw [pow_mul, hm_mod, hu_pow]
          have hdvd : M ∣ k * (q - 1) := by
            rw [← hordθ]
            exact orderOf_dvd_of_pow_eq_one hθ_pow
          have hdvd' : (q + 1) ∣ k := by
            rw [hM_fac] at hdvd
            rcases hdvd with ⟨d, hd⟩
            refine ⟨d, ?_⟩
            have hmul : (q - 1) * k = (q - 1) * ((q + 1) * d) := by linarith
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul
          rcases hdvd' with ⟨j, hj⟩
          refine ⟨j, ?_, ?_⟩
          · rw [hj, hM_fac] at hk_lt
            nlinarith
          · dsimp [g]
            have hjk : j * (q + 1) = k := by linarith
            have huK : ((θ ^ k : Kˣ) : K) = x := by
              have := congrArg (fun v : Kˣ => (v : K)) hm_mod
              simpa [k, u] using this
            rw [hjk]
            simpa using huK
      · rintro (rfl | ⟨j, _, rfl⟩)
        · exact zero_pow (by omega)
        · dsimp [g]
          have hpow1 : (θ ^ (j * (q + 1))) ^ (q - 1) = 1 := by
            rw [← pow_mul, show j * (q + 1) * (q - 1) = M * j by rw [hM_fac]; ring,
              pow_mul, ← hordθ, pow_orderOf_eq_one, one_pow]
          have h1 : (((θ ^ (j * (q + 1)) : Kˣ) : K)) ^ (q - 1) = 1 := by
            have := congrArg (fun v : Kˣ => (v : K)) hpow1
            simpa using this
          calc (((θ ^ (j * (q + 1)) : Kˣ) : K)) ^ q
              = (((θ ^ (j * (q + 1)) : Kˣ) : K)) ^ ((q - 1) + 1) := by
                rw [Nat.sub_add_cancel (by omega)]
            _ = (((θ ^ (j * (q + 1)) : Kˣ) : K)) ^ (q - 1) * ((θ ^ (j * (q + 1)) : Kˣ) : K) := by
                rw [pow_succ]
            _ = ((θ ^ (j * (q + 1)) : Kˣ) : K) := by rw [h1, one_mul]
    rw [hF_eq]
    have h0_not_mem : (0 : K) ∉ (Finset.range (q - 1)).image g := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact Units.ne_zero _ hj
    rw [Finset.card_insert_of_notMem h0_not_mem]
    have hg_inj : Set.InjOn g (Finset.range (q - 1) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < q - 1 := Finset.mem_range.mp hj₁
      have h2 : j₂ < q - 1 := Finset.mem_range.mp hj₂
      have hu : θ ^ (j₁ * (q + 1)) = θ ^ (j₂ * (q + 1)) := Units.ext heq
      have hlt1 : j₁ * (q + 1) < orderOf θ := by rw [hordθ, hM_fac]; nlinarith
      have hlt2 : j₂ * (q + 1) < orderOf θ := by rw [hordθ, hM_fac]; nlinarith
      have hmod := pow_inj_mod.mp hu
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q + 1) hmod
    rw [Finset.card_image_of_injOn hg_inj, Finset.card_range]
    omega
  -- Artin-Schreier element c in F \ {x^2 + x | x in F}
  let ψ : K → K := fun x => x ^ 2 + x
  have hc_exists : ∃ c ∈ F, ∀ x ∈ F, ψ x ≠ c := by
    have hsub : F.image ψ ⊆ F := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hF_add (by rw [sq]; exact hF_mul hx hx) hx
    have hlt : (F.image ψ).card < F.card := by
      have himg_eq : F.image ψ = (F.erase 0).image ψ := by
        ext y
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨x, hx, rfl⟩
          by_cases hx0 : x = 0
          · subst hx0
            refine ⟨1, ⟨one_ne_zero, hF_one⟩, ?_⟩
            dsimp [ψ]
            simp [hadd_self]
          · exact ⟨x, ⟨hx0, hx⟩, rfl⟩
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
      rw [himg_eq]
      calc ((F.erase 0).image ψ).card ≤ (F.erase 0).card := Finset.card_image_le
        _ = F.card - 1 := Finset.card_erase_of_mem hF_zero
        _ < F.card := by rw [hF_card]; omega
    obtain ⟨c, hcF, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨c, hcF, fun x hx hEq => hcnot (Finset.mem_image.mpr ⟨x, hx, hEq⟩)⟩
  rcases hc_exists with ⟨c, hcF, hc_not_img⟩
  -- Trace map Tr(x) = sum_{j < 2t} x^(2^j) and Hilbert 90 in char 2: image ψ = ker Tr
  let Tr : K → K := fun x => ∑ j ∈ Finset.range (2 * t), x ^ (2 ^ j)
  have hTr_ψ : ∀ x : K, Tr (ψ x) = 0 := by
    intro x
    dsimp [Tr, ψ]
    have hterm : ∀ j ∈ Finset.range (2 * t),
        (x ^ 2 + x) ^ (2 ^ j) = x ^ (2 ^ (j + 1)) - x ^ (2 ^ j) := by
      intro j _
      rw [hpow_add, ← pow_mul, show 2 * 2 ^ j = 2 ^ (j + 1) by ring, sub_eq_add_neg, hneg_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => x ^ (2 ^ j)) (2 * t)]
    rw [pow_zero, pow_one, hpow_full, sub_self]
  have hTr_c : Tr c = 0 := by
    dsimp [Tr]
    have hrange : Finset.range (2 * t) = Finset.range (t + t) := by congr 1; omega
    rw [hrange, Finset.sum_range_add]
    have hshift : ∀ j ∈ Finset.range t, c ^ (2 ^ (t + j)) = c ^ (2 ^ j) := by
      intro j _
      have hcq : c ^ (2 ^ t) = c := (Finset.mem_filter.mp hcF).2
      rw [pow_add, pow_mul, hcq]
    rw [Finset.sum_congr rfl hshift]
    exact hadd_self _
  have hα_exists : ∃ α : K, α ^ 2 + α = c := by
    let Img := (Finset.univ : Finset K).image ψ
    let Ker := (Finset.univ : Finset K).filter (fun x : K => Tr x = 0)
    have hImg_sub : Img ⊆ Ker := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTr_ψ x⟩
    have hImg_card : q ^ 2 ≤ 2 * Img.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset K)) (t := Img) (f := ψ)
        (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
      have hle2 : ∀ y ∈ Img, ((Finset.univ : Finset K).filter (fun x => ψ x = y)).card ≤ 2 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩
        have hsub2 : (Finset.univ : Finset K).filter (fun x => ψ x = ψ x₀) ⊆ {x₀, x₀ + 1} := by
          intro x hx
          have heq : x ^ 2 + x = x₀ ^ 2 + x₀ := (Finset.mem_filter.mp hx).2
          have hfac : (x + x₀) * (x + x₀ + 1) = 0 := by
            have hsq : (x + x₀) ^ 2 = x ^ 2 + x₀ ^ 2 := by
              have := hpow_add x x₀ 1; simpa using this
            have hsum0 : (x ^ 2 + x) + (x₀ ^ 2 + x₀) = 0 := by
              rw [heq]; exact hadd_self _
            calc (x + x₀) * (x + x₀ + 1) = (x + x₀) ^ 2 + (x + x₀) := by ring
              _ = (x ^ 2 + x₀ ^ 2) + (x + x₀) := by rw [hsq]
              _ = (x ^ 2 + x) + (x₀ ^ 2 + x₀) := by ring
              _ = 0 := hsum0
          rcases mul_eq_zero.mp hfac with h0 | h1
          · have : x = x₀ := by
              have h' := congrArg (· + x₀) h0
              simp only [zero_add] at h'
              rw [add_assoc, hadd_self, add_zero] at h'
              exact h'
            simp [this]
          · have : x = x₀ + 1 := by
              have h' := congrArg (· + (x₀ + 1)) h1
              simp only [zero_add] at h'
              have hcancel : (x + x₀ + 1) + (x₀ + 1) = x := by
                calc (x + x₀ + 1) + (x₀ + 1) = x + (x₀ + x₀) + (1 + 1) := by ring
                  _ = x + 0 + 0 := by rw [hadd_self, hadd_self]
                  _ = x := by ring
              rw [hcancel] at h'
              exact h'
            simp [this]
        calc ((Finset.univ : Finset K).filter (fun x => ψ x = ψ x₀)).card
            ≤ ({x₀, x₀ + 1} : Finset K).card := Finset.card_le_card hsub2
          _ ≤ 2 := Finset.card_le_two
      calc q ^ 2 = (Finset.univ : Finset K).card := by rw [Finset.card_univ, hcardK]
        _ = ∑ y ∈ Img, ((Finset.univ : Finset K).filter (fun x => ψ x = y)).card := hfib
        _ ≤ ∑ _y ∈ Img, 2 := Finset.sum_le_sum hle2
        _ = 2 * Img.card := by simp [mul_comm]
    have hKer_card : Ker.card ≤ 2 ^ (2 * t - 1) := by
      let P : Polynomial K := ∑ j ∈ Finset.range (2 * t), (Polynomial.X : Polynomial K) ^ (2 ^ j)
      have hP_eval : ∀ x : K, P.eval x = Tr x := by
        intro x
        simp [P, Tr, Polynomial.eval_finsetSum]
      have hP_coeff : P.coeff (2 ^ (2 * t - 1)) = 1 := by
        dsimp [P]
        rw [Polynomial.finsetSum_coeff]
        have hmem : 2 * t - 1 ∈ Finset.range (2 * t) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (2 * t - 1)]
        · rw [Polynomial.coeff_X_pow_self]
        · intro j _ hjne
          rw [Polynomial.coeff_X_pow]
          have hne_pow : 2 ^ (2 * t - 1) ≠ 2 ^ j := fun heq =>
            hjne ((Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq).symm)
          simp [hne_pow]
        · intro hnot; exact False.elim (hnot hmem)
      have hP_ne : P ≠ 0 := by
        intro h0
        rw [h0, Polynomial.coeff_zero] at hP_coeff
        exact zero_ne_one hP_coeff
      have hP_deg : P.natDegree ≤ 2 ^ (2 * t - 1) := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        have hjlt : j ≤ 2 * t - 1 := by have := Finset.mem_range.mp hj; omega
        rw [Polynomial.natDegree_X_pow]
        exact Nat.pow_le_pow_right (by norm_num) hjlt
      have hKer_sub : Ker ⊆ P.roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
        exact (Finset.mem_filter.mp hx).2
      calc Ker.card ≤ P.roots.toFinset.card := Finset.card_le_card hKer_sub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ 2 ^ (2 * t - 1) := hP_deg
    have hcard_eq_le : Ker.card ≤ Img.card := by
      have h2eq : 2 * 2 ^ (2 * t - 1) = q ^ 2 := by
        rw [← pow_succ', show (2 * t - 1) + 1 = 2 * t by omega, hq2_eq]
      omega
    have hEq : Img = Ker := Finset.eq_of_subset_of_card_le hImg_sub hcard_eq_le
    have hcKer : c ∈ Ker := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTr_c⟩
    rw [← hEq] at hcKer
    rcases Finset.mem_image.mp hcKer with ⟨α, _, hα⟩
    exact ⟨α, hα⟩
  rcases hα_exists with ⟨α, hα_eq⟩
  have hα_not_F : α ∉ F := fun hαF => hc_not_img α hαF hα_eq
  -- Bijection e : ZMod M -> Kˣ given by a |-> θ ^ a.val
  let e : ZMod M → Kˣ := fun a => θ ^ a.val
  have he_add : ∀ a b : ZMod M, e (a + b) = e a * e b := by
    intro a b
    dsimp [e]
    rw [ZMod.val_add]
    calc θ ^ ((a.val + b.val) % M) = θ ^ ((a.val + b.val) % orderOf θ) := by rw [hordθ]
      _ = θ ^ (a.val + b.val) := pow_mod_orderOf θ (a.val + b.val)
      _ = θ ^ a.val * θ ^ b.val := pow_add θ a.val b.val
  have he_inj : Function.Injective e := by
    intro a b heq
    dsimp [e] at heq
    have hmod := pow_inj_mod.mp heq
    rw [hordθ, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hmod
    exact ZMod.val_injective M hmod
  have he_surj : Function.Surjective e := by
    have hcard_eq : Fintype.card (ZMod M) = Fintype.card Kˣ := by
      rw [ZMod.card, hcardU]
    have hbij : (Finset.univ.image e) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Finset.card_univ, hcard_eq]
    intro u
    have hu : u ∈ (Finset.univ : Finset (ZMod M)).image e := by rw [hbij]; exact Finset.mem_univ u
    rcases Finset.mem_image.mp hu with ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  -- Define Bose-Chowla set B = {a : ZMod M | (e a : K) + α ∈ F}
  let B : Finset (ZMod M) := Finset.univ.filter (fun a : ZMod M => (e a : K) + α ∈ F)
  have hB_card : B.card = q := by
    have himg : B.image (fun a => (e a : K) + α) = F := by
      ext s
      simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hsF
        have hne0 : α + s ≠ 0 := by
          intro h0
          have : α = s := by
            have h' := congrArg (· + s) h0
            simp only [zero_add] at h'
            rw [add_assoc, hadd_self, add_zero] at h'
            exact h'
          exact hα_not_F (this ▸ hsF)
        obtain ⟨a, ha⟩ := he_surj (Units.mk0 (α + s) hne0)
        have haK : (e a : K) = α + s := congrArg (fun v : Kˣ => (v : K)) ha
        have hsum : (e a : K) + α = s := by
          rw [haK]; calc α + s + α = (α + α) + s := by ring
            _ = 0 + s := by rw [hadd_self]
            _ = s := zero_add s
        exact ⟨a, by rw [hsum]; exact hsF, hsum⟩
    have hinj_map : Set.InjOn (fun a => (e a : K) + α) (B : Set (ZMod M)) := by
      intro a₁ _ a₂ _ heq
      have h1 : (e a₁ : K) = (e a₂ : K) := add_right_cancel heq
      exact he_inj (Units.ext h1)
    rw [← hF_card, ← himg, Finset.card_image_of_injOn hinj_map]
  have hB_zero : (0 : ZMod M) ∉ B := by
    intro h0
    have hmem : (e 0 : K) + α ∈ F := (Finset.mem_filter.mp h0).2
    have he0 : (e 0 : K) = 1 := by dsimp [e]; simp
    rw [he0] at hmem
    have hαF : α ∈ F := by
      have := hF_add hmem hF_one
      have hsimp : (1 + α) + 1 = α := by
        calc (1 + α) + 1 = (1 + 1) + α := by ring
          _ = 0 + α := by rw [hadd_self]
          _ = α := zero_add α
      rwa [hsimp] at this
    exact hα_not_F hαF
  have hB_sidon : ∀ a₁ ∈ B, ∀ a₂ ∈ B, ∀ a₃ ∈ B, ∀ a₄ ∈ B,
      a₁ + a₂ = a₃ + a₄ → (a₁ = a₃ ∧ a₂ = a₄) ∨ (a₁ = a₄ ∧ a₂ = a₃) := by
    intro a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄ heq
    set s₁ : K := (e a₁ : K) + α
    set s₂ : K := (e a₂ : K) + α
    set s₃ : K := (e a₃ : K) + α
    set s₄ : K := (e a₄ : K) + α
    have hs₁ : s₁ ∈ F := (Finset.mem_filter.mp ha₁).2
    have hs₂ : s₂ ∈ F := (Finset.mem_filter.mp ha₂).2
    have hs₃ : s₃ ∈ F := (Finset.mem_filter.mp ha₃).2
    have hs₄ : s₄ ∈ F := (Finset.mem_filter.mp ha₄).2
    have hre : ∀ a : ZMod M, (e a : K) = α + ((e a : K) + α) := fun a => by
      calc (e a : K) = (e a : K) + 0 := (add_zero _).symm
        _ = (e a : K) + (α + α) := by rw [hadd_self]
        _ = α + ((e a : K) + α) := by ring
    have hprod : (α + s₁) * (α + s₂) = (α + s₃) * (α + s₄) := by
      have h1 : e (a₁ + a₂) = e (a₃ + a₄) := congrArg e heq
      rw [he_add, he_add] at h1
      have h2 : (e a₁ : K) * (e a₂ : K) = (e a₃ : K) * (e a₄ : K) :=
        congrArg (fun v : Kˣ => (v : K)) h1
      rw [hre a₁, hre a₂, hre a₃, hre a₄] at h2
      exact h2
    have hlin : (s₁ + s₂ + s₃ + s₄) * α = s₁ * s₂ + s₃ * s₄ := by
      have hsub : (α + s₁) * (α + s₂) + (α + s₃) * (α + s₄) = 0 := by
        rw [hprod]; exact hadd_self _
      have hexp : (α + s₁) * (α + s₂) + (α + s₃) * (α + s₄) =
          (s₁ + s₂ + s₃ + s₄) * α + (s₁ * s₂ + s₃ * s₄) := by
        calc (α + s₁) * (α + s₂) + (α + s₃) * (α + s₄)
            = (α ^ 2 + α ^ 2) + (s₁ + s₂ + s₃ + s₄) * α + (s₁ * s₂ + s₃ * s₄) := by ring
          _ = 0 + (s₁ + s₂ + s₃ + s₄) * α + (s₁ * s₂ + s₃ * s₄) := by rw [hadd_self]
          _ = (s₁ + s₂ + s₃ + s₄) * α + (s₁ * s₂ + s₃ * s₄) := by ring
      rw [hexp] at hsub
      have h' := congrArg (· + (s₁ * s₂ + s₃ * s₄)) hsub
      simp only [zero_add] at h'
      rw [add_assoc, hadd_self, add_zero] at h'
      exact h'
    have hcoeff0 : s₁ + s₂ + s₃ + s₄ = 0 := by
      by_contra hne
      have hnumF : s₁ * s₂ + s₃ * s₄ ∈ F := hF_add (hF_mul hs₁ hs₂) (hF_mul hs₃ hs₄)
      have hdenF : s₁ + s₂ + s₃ + s₄ ∈ F := hF_add (hF_add (hF_add hs₁ hs₂) hs₃) hs₄
      have hα_eq' : α = (s₁ + s₂ + s₃ + s₄)⁻¹ * (s₁ * s₂ + s₃ * s₄) := by
        rw [← hlin, inv_mul_cancel_left₀ hne]
      exact hα_not_F (hα_eq' ▸ hF_mul (hF_inv hdenF) hnumF)
    have hprod_eq : s₁ * s₂ + s₃ * s₄ = 0 := by
      rw [hcoeff0, zero_mul] at hlin
      exact hlin.symm
    have hsum_eq : s₁ + s₂ = s₃ + s₄ := by
      have h' := congrArg (· + (s₃ + s₄)) hcoeff0
      simp only [zero_add] at h'
      have hl : (s₁ + s₂ + s₃ + s₄) + (s₃ + s₄) = s₁ + s₂ := by
        calc (s₁ + s₂ + s₃ + s₄) + (s₃ + s₄) = (s₁ + s₂) + ((s₃ + s₄) + (s₃ + s₄)) := by ring
          _ = (s₁ + s₂) + 0 := by rw [hadd_self]
          _ = s₁ + s₂ := add_zero _
      rwa [hl] at h'
    have hquad0 : (s₁ + s₃) * (s₁ + s₄) = 0 := by
      calc (s₁ + s₃) * (s₁ + s₄) = s₁ ^ 2 + s₁ * (s₃ + s₄) + s₃ * s₄ := by ring
        _ = s₁ ^ 2 + s₁ * (s₁ + s₂) + s₃ * s₄ := by rw [← hsum_eq]
        _ = (s₁ ^ 2 + s₁ ^ 2) + (s₁ * s₂ + s₃ * s₄) := by ring
        _ = 0 + 0 := by rw [hadd_self, hprod_eq]
        _ = 0 := add_zero 0
    have heq_of_s : ∀ {x y : ZMod M}, (e x : K) + α = (e y : K) + α → x = y := fun h =>
      he_inj (Units.ext (add_right_cancel h))
    rcases mul_eq_zero.mp hquad0 with h13 | h14
    · have hs13 : s₁ = s₃ := by
        have h' := congrArg (· + s₃) h13
        simp only [zero_add] at h'
        rw [add_assoc, hadd_self, add_zero] at h'
        exact h'
      have hs24 : s₂ = s₄ := by
        rw [hs13] at hsum_eq
        exact add_left_cancel hsum_eq
      exact Or.inl ⟨heq_of_s hs13, heq_of_s hs24⟩
    · have hs14 : s₁ = s₄ := by
        have h' := congrArg (· + s₄) h14
        simp only [zero_add] at h'
        rw [add_assoc, hadd_self, add_zero] at h'
        exact h'
      have hs23 : s₂ = s₃ := by
        rw [hs14, add_comm s₃ s₄] at hsum_eq
        exact add_left_cancel hsum_eq
      exact Or.inr ⟨heq_of_s hs14, heq_of_s hs23⟩
  have hB_dbl : ∀ a ∈ B, (2 : ZMod M) * a ∈ B := by
    intro a ha
    have hsF : (e a : K) + α ∈ F := (Finset.mem_filter.mp ha).2
    have he2 : (e ((2 : ZMod M) * a) : K) = (e a : K) ^ 2 := by
      have h2a : (2 : ZMod M) * a = a + a := two_mul a
      rw [h2a, he_add]
      push_cast
      ring
    have hre : (e a : K) = α + ((e a : K) + α) := by
      calc (e a : K) = (e a : K) + 0 := (add_zero _).symm
        _ = (e a : K) + (α + α) := by rw [hadd_self]
        _ = α + ((e a : K) + α) := by ring
    have hsq : (e a : K) ^ 2 + α = c + ((e a : K) + α) ^ 2 := by
      conv_lhs => rw [hre]
      have hadd2 : (α + ((e a : K) + α)) ^ 2 = α ^ 2 + ((e a : K) + α) ^ 2 := by
        have := hpow_add α ((e a : K) + α) 1; simpa using this
      rw [hadd2]
      calc α ^ 2 + ((e a : K) + α) ^ 2 + α = (α ^ 2 + α) + ((e a : K) + α) ^ 2 := by ring
        _ = c + ((e a : K) + α) ^ 2 := by rw [hα_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [he2, hsq]
    exact hF_add hcF (by rw [sq]; exact hF_mul hsF hsF)
  exact ⟨B, hB_card, hB_zero, hB_sidon, hB_dbl⟩

/-! ### Unified Cycle-Thinning Lemma on Finite Permutations -/

private lemma perm_cycle_thinning {β : Type*} [Fintype β] [DecidableEq β]
    (σ : Equiv.Perm β) (d : ℕ) (hd : 1 ≤ d) (c : ℝ)
    (P : ℕ → Prop) (hP : ∀ L, P L → c * (L : ℝ) ≤ ((L / d : ℕ) : ℝ))
    (S : Finset β) (hS_inv : ∀ x ∈ S, σ x ∈ S)
    (hS_per : ∀ x ∈ S, P (Function.minimalPeriod σ x)) :
    ∃ A : Finset β, A ⊆ S ∧
      (∀ m, 1 ≤ m → m < d → ∀ x ∈ A, (σ ^ m) x ∉ A) ∧
      c * (S.card : ℝ) ≤ (A.card : ℝ) := by
  suffices h : ∀ n (S : Finset β), S.card = n →
      (∀ x ∈ S, σ x ∈ S) → (∀ x ∈ S, P (Function.minimalPeriod σ x)) →
      ∃ A : Finset β, A ⊆ S ∧
        (∀ m, 1 ≤ m → m < d → ∀ x ∈ A, (σ ^ m) x ∉ A) ∧
        c * (S.card : ℝ) ≤ (A.card : ℝ) from h S.card S rfl hS_inv hS_per
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hinv hper
    by_cases hS : S = ∅
    · subst hS
      exact ⟨∅, Finset.empty_subset _, fun _ _ _ _ hx => False.elim (Finset.notMem_empty _ hx),
        by simp⟩
    · obtain ⟨x, hxS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      let L : ℕ := Function.minimalPeriod σ x
      have hord_pos : 0 < orderOf σ := orderOf_pos σ
      have hx_per : x ∈ Function.periodicPts σ := by
        refine ⟨orderOf σ, hord_pos, ?_⟩
        change (σ^[orderOf σ]) x = x
        rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
        rfl
      have hL_pos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts hx_per
      have hL_per : (σ ^ L) x = x := by
        rw [Equiv.Perm.coe_pow]
        exact Function.iterate_minimalPeriod
      have hpow_S : ∀ j : ℕ, (σ ^ j) x ∈ S := by
        intro j
        induction j with
        | zero => simpa using hxS
        | succ j ihj =>
          rw [Equiv.Perm.coe_pow, Function.iterate_succ_apply', ← Equiv.Perm.coe_pow]
          exact hinv _ ihj
      let O : Finset β := (Finset.range L).image (fun j => (σ ^ j) x)
      have hO_sub : O ⊆ S := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hpow_S j
      have hinj_O : Set.InjOn (fun j => (σ ^ j) x) (Finset.range L : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Equiv.Perm.coe_pow] at heq
        exact Function.iterate_injOn_Iio_minimalPeriod
          (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) heq
      have hO_card : O.card = L := by
        rw [Finset.card_image_of_injOn hinj_O, Finset.card_range]
      have hO_inv : ∀ y ∈ O, σ y ∈ O := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        have hjlt : j < L := Finset.mem_range.mp hj
        have hstep : σ ((σ ^ j) x) = (σ ^ (j + 1)) x := by
          rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Function.iterate_succ_apply']
        rw [hstep]
        by_cases hlast : j + 1 < L
        · exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hlast, rfl⟩
        · have hjL : j + 1 = L := by omega
          rw [hjL, hL_per]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, by simp⟩
      have hO_pow_inv : ∀ m y, y ∈ O → (σ ^ m) y ∈ O := by
        intro m
        induction m with
        | zero => intro y hy; simpa using hy
        | succ m ihm =>
          intro y hy
          rw [Equiv.Perm.coe_pow, Function.iterate_succ_apply', ← Equiv.Perm.coe_pow]
          exact hO_inv _ (ihm y hy)
      let S' : Finset β := S \ O
      have hS'_inv : ∀ y ∈ S', σ y ∈ S' := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyS, hyO⟩
        refine Finset.mem_sdiff.mpr ⟨hinv y hyS, ?_⟩
        intro hσO
        rcases Finset.mem_image.mp hσO with ⟨j, hj, heq⟩
        have hjlt : j < L := Finset.mem_range.mp hj
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : σ y = σ ((σ ^ (L - 1)) x) := by
            have hstep : σ ((σ ^ (L - 1)) x) = (σ ^ ((L - 1) + 1)) x := by
              rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Function.iterate_succ_apply']
            rw [hstep, show (L - 1) + 1 = L by omega, hL_per, ← heq, pow_zero,
              Equiv.Perm.coe_one, id_eq]
          have hy_eq : y = (σ ^ (L - 1)) x := σ.injective h1
          exact hyO (hy_eq ▸ Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩)
        · have h1 : σ y = σ ((σ ^ (j - 1)) x) := by
            have hstep : σ ((σ ^ (j - 1)) x) = (σ ^ ((j - 1) + 1)) x := by
              rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Function.iterate_succ_apply']
            rw [hstep, show (j - 1) + 1 = j by omega, ← heq]
          have hy_eq : y = (σ ^ (j - 1)) x := σ.injective h1
          exact hyO (hy_eq ▸ Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩)
      have hS'_pow_inv : ∀ m y, y ∈ S' → (σ ^ m) y ∈ S' := by
        intro m
        induction m with
        | zero => intro y hy; simpa using hy
        | succ m ihm =>
          intro y hy
          rw [Equiv.Perm.coe_pow, Function.iterate_succ_apply', ← Equiv.Perm.coe_pow]
          exact hS'_inv _ (ihm y hy)
      have hS'_card : S'.card + L = S.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hO_sub
        rw [hO_card] at h1
        exact h1
      have hS'_lt : S'.card < n := by omega
      obtain ⟨A', hA'_sub, hA'_free, hA'_card⟩ :=
        ih S'.card hS'_lt S' rfl hS'_inv (fun y hy => hper y (Finset.mem_sdiff.mp hy).1)
      let T : Finset β := (Finset.range (L / d)).image (fun j => (σ ^ (j * d)) x)
      have hT_sub : T ⊆ O := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        have hjlt : j < L / d := Finset.mem_range.mp hj
        have hmul_lt : j * d < L := by
          calc j * d < (L / d) * d := Nat.mul_lt_mul_of_pos_right hjlt (by omega)
            _ ≤ L := Nat.div_mul_le_self L d
        exact Finset.mem_image.mpr ⟨j * d, Finset.mem_range.mpr hmul_lt, rfl⟩
      have hT_card : T.card = L / d := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ * d < L := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj₁) (by omega))
          (Nat.div_mul_le_self L d)
        have h2 : j₂ * d < L := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj₂) (by omega))
          (Nat.div_mul_le_self L d)
        have hmul := hinj_O (Finset.mem_range.mpr h1) (Finset.mem_range.mpr h2) heq
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hmul
      have hT_free : ∀ m, 1 ≤ m → m < d → ∀ y ∈ T, (σ ^ m) y ∉ T := by
        intro m hm1 hmd y hy hσy
        rcases Finset.mem_image.mp hy with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp hσy with ⟨j₂, hj₂, heq⟩
        have h1 : j₁ < L / d := Finset.mem_range.mp hj₁
        have h2 : j₂ < L / d := Finset.mem_range.mp hj₂
        have hlhs : (σ ^ m) ((σ ^ (j₁ * d)) x) = (σ ^ (j₁ * d + m)) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
        rw [hlhs] at heq
        have hlt1 : j₁ * d + m < L := by
          have : (j₁ + 1) * d ≤ (L / d) * d := Nat.mul_le_mul_right d (by omega)
          have hdiv := Nat.div_mul_le_self L d
          nlinarith
        have hlt2 : j₂ * d < L := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right h2 (by omega)) (Nat.div_mul_le_self L d)
        have heq_idx : j₂ * d = j₁ * d + m :=
          hinj_O (Finset.mem_range.mpr hlt2) (Finset.mem_range.mpr hlt1) heq
        have hmod := congrArg (fun k => k % d) heq_idx
        simp only [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmd] at hmod
        omega
      have hdisj : Disjoint T A' := by
        rw [Finset.disjoint_left]
        intro y hyT hyA'
        exact (Finset.mem_sdiff.mp (hA'_sub hyA')).2 (hT_sub hyT)
      refine ⟨T ∪ A', Finset.union_subset (Finset.Subset.trans hT_sub hO_sub)
        (Finset.Subset.trans hA'_sub Finset.sdiff_subset), ?_, ?_⟩
      · intro m hm1 hmd y hy
        rcases Finset.mem_union.mp hy with hyT | hyA'
        · intro hmem
          rcases Finset.mem_union.mp hmem with hT' | hA''
          · exact hT_free m hm1 hmd y hyT hT'
          · have hO' : (σ ^ m) y ∈ O := hO_pow_inv m y (hT_sub hyT)
            exact (Finset.mem_sdiff.mp (hA'_sub hA'')).2 hO'
        · intro hmem
          rcases Finset.mem_union.mp hmem with hT' | hA''
          · have hS'' : (σ ^ m) y ∈ S' := hS'_pow_inv m y (hA'_sub hyA')
            exact (Finset.mem_sdiff.mp hS'').2 (hT_sub hT')
          · exact hA'_free m hm1 hmd y hyA' hA''
      · rw [Finset.card_union_of_disjoint hdisj, hT_card, Nat.cast_add]
        have hPL : c * (L : ℝ) ≤ ((L / d : ℕ) : ℝ) := hP L (hper x hxS)
        have hS_real : (S.card : ℝ) = (S'.card : ℝ) + (L : ℝ) := by
          exact_mod_cast hS'_card.symm
        rw [hS_real]
        linarith

/-! ### KFoldSidon 2 Reduction for Doubling-Free Subsets of Bose-Chowla Sidon Sets -/

private lemma zmod_mul_two_cancel {M : ℕ} (hodd : Odd M) {x y : ZMod M}
    (h : (2 : ZMod M) * x = (2 : ZMod M) * y) : x = y := by
  rcases hodd with ⟨k, rfl⟩
  have hinv : ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 = 1 := by
    have hnat : ((k + 1) * 2 : ℕ) = (2 * k + 1) + 1 := by omega
    calc ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2
        = (((k + 1) * 2 : ℕ) : ZMod (2 * k + 1)) := by norm_cast
      _ = (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := by rw [hnat]
      _ = ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) + 1 := by rw [Nat.cast_add, Nat.cast_one]
      _ = 1 := by rw [ZMod.natCast_self, zero_add]
  calc x = 1 * x := (one_mul x).symm
    _ = ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 * x := by rw [hinv]
    _ = ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (2 * x) := by rw [mul_assoc]
    _ = ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (2 * y) := by rw [h]
    _ = ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 * y := by rw [← mul_assoc]
    _ = 1 * y := by rw [hinv]
    _ = y := one_mul y

private lemma zmod_mul_two_pow_cancel {M : ℕ} (hodd : Odd M) (n : ℕ) {x y : ZMod M}
    (h : (2 : ZMod M) ^ n * x = (2 : ZMod M) ^ n * y) : x = y := by
  induction n with
  | zero => simpa using h
  | succ n ihn =>
    apply ihn
    apply zmod_mul_two_cancel hodd
    rw [pow_succ] at h
    calc (2 : ZMod M) * ((2 : ZMod M) ^ n * x) = (2 : ZMod M) ^ n * 2 * x := by ring
      _ = (2 : ZMod M) ^ n * 2 * y := h
      _ = (2 : ZMod M) * ((2 : ZMod M) ^ n * y) := by ring

private lemma four_card_cases (p₂ p₁ n₁ n₂ : ℕ)
    (hsum : p₂ + p₁ + n₁ + n₂ ≤ 4) (hbal : 2 * p₂ + p₁ = 2 * n₂ + n₁) :
    (p₂ = 0 ∧ p₁ = 0 ∧ n₁ = 0 ∧ n₂ = 0) ∨
    (p₂ = 0 ∧ p₁ = 1 ∧ n₁ = 1 ∧ n₂ = 0) ∨
    (p₂ = 1 ∧ p₁ = 0 ∧ n₁ = 0 ∧ n₂ = 1) ∨
    (p₂ = 0 ∧ p₁ = 2 ∧ n₁ = 2 ∧ n₂ = 0) ∨
    (p₂ = 2 ∧ p₁ = 0 ∧ n₁ = 0 ∧ n₂ = 2) ∨
    (p₂ = 1 ∧ p₁ = 0 ∧ n₁ = 2 ∧ n₂ = 0) ∨
    (p₂ = 0 ∧ p₁ = 2 ∧ n₁ = 0 ∧ n₂ = 1) ∨
    (p₂ = 1 ∧ p₁ = 1 ∧ n₁ = 1 ∧ n₂ = 1) := by
  have hp2 : p₂ ≤ 2 := by omega
  have hp1 : p₁ ≤ 2 := by omega
  have hn2 : n₂ ≤ 2 := by omega
  interval_cases p₂ <;> interval_cases p₁ <;> interval_cases n₂
  · left; omega
  · omega
  · omega
  · right; left; omega
  · omega
  · omega
  · right; right; right; left; omega
  · right; right; right; right; right; right; left; omega
  · omega
  · right; right; right; right; right; left; omega
  · right; right; left; omega
  · omega
  · omega
  · right; right; right; right; right; right; right; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · right; right; right; right; left; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private lemma kFoldSidon_two_of_doubling_free_sidon {M : ℕ} [NeZero M] (hodd : Odd M)
    {B A₀ : Finset (ZMod M)} (hA₀_sub : A₀ ⊆ B)
    (hB_sid : ∀ a₁ ∈ B, ∀ a₂ ∈ B, ∀ a₃ ∈ B, ∀ a₄ ∈ B,
      a₁ + a₂ = a₃ + a₄ → (a₁ = a₃ ∧ a₂ = a₄) ∨ (a₁ = a₄ ∧ a₂ = a₃))
    (hB_dbl : ∀ a ∈ B, (2 : ZMod M) * a ∈ B)
    (hA₀_free : ∀ a ∈ A₀, (2 : ZMod M) * a ∉ A₀) :
    KFoldSidon 2 (A₀.image ZMod.val) := by
  intro c x hc_le hc_sum hx_mem hlin t
  have hc_vals : ∀ i : Fin 4, c i = -2 ∨ c i = -1 ∨ c i = 0 ∨ c i = 1 ∨ c i = 2 := fun i => by
    have h := abs_le.mp (hc_le i); omega
  have hex_a : ∀ i : Fin 4, ∃ a ∈ A₀, a.val = x i := fun i => by
    rcases Finset.mem_image.mp (hx_mem i) with ⟨a, ha, hval⟩
    exact ⟨a, ha, hval⟩
  choose a ha_mem ha_val using hex_a
  have hlin_zmod : (∑ i : Fin 4, (c i : ZMod M) * a i) = 0 := by
    have h := congrArg (Int.cast (R := ZMod M)) hlin
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ha_val i, ZMod.natCast_zmod_val]
  -- Core modular equations in A₀
  have h_one_one : ∀ {u₁ u₂ v₁ v₂ : ZMod M},
      u₁ ∈ A₀ → u₂ ∈ A₀ → v₁ ∈ A₀ → v₂ ∈ A₀ →
      u₁ + u₂ = v₁ + v₂ → (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁) :=
    fun h1 h2 h3 h4 heq => hB_sid _ (hA₀_sub h1) _ (hA₀_sub h2) _ (hA₀_sub h3) _ (hA₀_sub h4) heq
  have h_two_one_one : ∀ {u v₁ v₂ : ZMod M},
      u ∈ A₀ → v₁ ∈ A₀ → v₂ ∈ A₀ →
      (2 : ZMod M) * u = v₁ + v₂ → u = v₁ ∧ u = v₂ := by
    intro u v₁ v₂ hu hv₁ hv₂ heq
    rw [two_mul] at heq
    rcases h_one_one hu hu hv₁ hv₂ heq with h | h
    · exact h
    · exact ⟨h.2, h.1⟩
  have h_two_one : ∀ {u₁ u₂ v₁ v₂ : ZMod M},
      u₁ ∈ A₀ → u₂ ∈ A₀ → v₁ ∈ A₀ → v₂ ∈ A₀ →
      (2 : ZMod M) * u₁ + u₂ = (2 : ZMod M) * v₁ + v₂ → u₁ = v₁ ∧ u₂ = v₂ := by
    intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ heq
    rcases hB_sid _ (hB_dbl _ (hA₀_sub hu₁)) _ (hA₀_sub hu₂)
        _ (hB_dbl _ (hA₀_sub hv₁)) _ (hA₀_sub hv₂) heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨zmod_mul_two_cancel hodd h1, h2⟩
    · exact False.elim (hA₀_free u₁ hu₁ (h1 ▸ hv₂))
  -- Partition Fin 4 by values of c
  let P₂ := Finset.univ.filter (fun i : Fin 4 => c i = 2)
  let P₁ := Finset.univ.filter (fun i : Fin 4 => c i = 1)
  let N₁ := Finset.univ.filter (fun i : Fin 4 => c i = -1)
  let N₂ := Finset.univ.filter (fun i : Fin 4 => c i = -2)
  have hd_P2P1 : Disjoint P₂ P₁ := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [P₂, P₁, Finset.mem_filter] at h1 h2; omega
  have hd_P2N1 : Disjoint P₂ N₁ := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [P₂, N₁, Finset.mem_filter] at h1 h2; omega
  have hd_P2N2 : Disjoint P₂ N₂ := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [P₂, N₂, Finset.mem_filter] at h1 h2; omega
  have hd_P1N1 : Disjoint P₁ N₁ := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [P₁, N₁, Finset.mem_filter] at h1 h2; omega
  have hd_P1N2 : Disjoint P₁ N₂ := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [P₁, N₂, Finset.mem_filter] at h1 h2; omega
  have hd_N1N2 : Disjoint N₁ N₂ := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [N₁, N₂, Finset.mem_filter] at h1 h2; omega
  have hsum_card : P₂.card + P₁.card + N₁.card + N₂.card ≤ 4 := by
    have hd1 : Disjoint (P₂ ∪ P₁) N₁ := Finset.disjoint_union_left.mpr ⟨hd_P2N1, hd_P1N1⟩
    have hd2 : Disjoint (P₂ ∪ P₁ ∪ N₁) N₂ :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_P2N2, hd_P1N2⟩, hd_N1N2⟩
    have hcard_u : (P₂ ∪ P₁ ∪ N₁ ∪ N₂).card = P₂.card + P₁.card + N₁.card + N₂.card := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd_P2P1]
    rw [← hcard_u]
    calc (P₂ ∪ P₁ ∪ N₁ ∪ N₂).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
      _ = 4 := by simp
  have hsum_split : ∀ {R : Type} [CommRing R] (g : Fin 4 → R),
      (∑ i : Fin 4, (c i : R) * g i) =
        2 * (∑ i ∈ P₂, g i) + (∑ i ∈ P₁, g i) - (∑ i ∈ N₁, g i) - 2 * (∑ i ∈ N₂, g i) := by
    intro R _ g
    have hd1 : Disjoint (P₂ ∪ P₁) N₁ := Finset.disjoint_union_left.mpr ⟨hd_P2N1, hd_P1N1⟩
    have hd2 : Disjoint (P₂ ∪ P₁ ∪ N₁) N₂ :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_P2N2, hd_P1N2⟩, hd_N1N2⟩
    have hsub : (∑ i : Fin 4, (c i : R) * g i) =
        ∑ i ∈ P₂ ∪ P₁ ∪ N₁ ∪ N₂, (c i : R) * g i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [P₂, P₁, N₁, N₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or] at hi
      rcases hc_vals i with h | h | h | h | h
      · exact False.elim (hi.2 h)
      · exact False.elim (hi.1.2 h)
      · simp [h]
      · exact False.elim (hi.1.1.2 h)
      · exact False.elim (hi.1.1.1 h)
    rw [hsub, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_union hd_P2P1]
    have hP2 : (∑ i ∈ P₂, (c i : R) * g i) = 2 * ∑ i ∈ P₂, g i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
    have hP1 : (∑ i ∈ P₁, (c i : R) * g i) = ∑ i ∈ P₁, g i :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
    have hN1 : (∑ i ∈ N₁, (c i : R) * g i) = -(∑ i ∈ N₁, g i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
    have hN2 : (∑ i ∈ N₂, (c i : R) * g i) = -(2 * ∑ i ∈ N₂, g i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]; push_cast; ring
    rw [hP2, hP1, hN1, hN2]; ring
  have hbal : 2 * P₂.card + P₁.card = 2 * N₂.card + N₁.card := by
    have h := hsum_split (R := ℤ) (fun _ => (1 : ℤ))
    simp only [Int.cast_id, mul_one, hc_sum, Finset.sum_const, nsmul_eq_mul] at h
    omega
  have hlin_split :
      (2 : ZMod M) * (∑ i ∈ P₂, a i) + (∑ i ∈ P₁, a i) =
      (∑ i ∈ N₁, a i) + (2 : ZMod M) * (∑ i ∈ N₂, a i) := by
    have h := hsum_split (R := ZMod M) a
    rw [hlin_zmod] at h
    linear_combination -h
  have hgoal_eq : (∑ i : Fin 4, if x i = t then c i else 0) =
      2 * (∑ i ∈ P₂, if x i = t then (1 : ℤ) else 0) +
      (∑ i ∈ P₁, if x i = t then (1 : ℤ) else 0) -
      (∑ i ∈ N₁, if x i = t then (1 : ℤ) else 0) -
      2 * (∑ i ∈ N₂, if x i = t then (1 : ℤ) else 0) := by
    have h := hsum_split (R := ℤ) (fun i => if x i = t then (1 : ℤ) else 0)
    have h2 : (∑ i : Fin 4, if x i = t then c i else 0) =
        ∑ i : Fin 4, c i * (if x i = t then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h2]; simpa using h
  rw [hgoal_eq]
  have hx_eq_of_a : ∀ {i j : Fin 4}, a i = a j → x i = x j := fun {i j} h => by
    rw [← ha_val i, ← ha_val j, h]
  have hcases := four_card_cases P₂.card P₁.card N₁.card N₂.card hsum_card hbal
  rcases hcases with ⟨hp2, hp1, hn1, hn2⟩ | ⟨hp2, hp1, hn1, hn2⟩ | ⟨hp2, hp1, hn1, hn2⟩ |
    ⟨hp2, hp1, hn1, hn2⟩ | ⟨hp2, hp1, hn1, hn2⟩ | ⟨hp2, hp1, hn1, hn2⟩ |
    ⟨hp2, hp1, hn1, hn2⟩ | ⟨hp2, hp1, hn1, hn2⟩
  · simp [Finset.card_eq_zero.mp hp2, Finset.card_eq_zero.mp hp1,
      Finset.card_eq_zero.mp hn1, Finset.card_eq_zero.mp hn2]
  · rcases Finset.card_eq_one.mp hp1 with ⟨i, hi⟩
    rcases Finset.card_eq_one.mp hn1 with ⟨j, hj⟩
    rw [Finset.card_eq_zero.mp hp2, Finset.card_eq_zero.mp hn2, hi, hj] at hlin_split ⊢
    simp only [Finset.sum_empty, mul_zero, zero_add, add_zero, Finset.sum_singleton] at hlin_split ⊢
    rw [hx_eq_of_a hlin_split]; ring
  · rcases Finset.card_eq_one.mp hp2 with ⟨i, hi⟩
    rcases Finset.card_eq_one.mp hn2 with ⟨j, hj⟩
    rw [Finset.card_eq_zero.mp hp1, Finset.card_eq_zero.mp hn1, hi, hj] at hlin_split ⊢
    simp only [Finset.sum_empty, zero_add, add_zero, Finset.sum_singleton] at hlin_split ⊢
    rw [hx_eq_of_a (zmod_mul_two_cancel hodd hlin_split)]; ring
  · rcases Finset.card_eq_two.mp hp1 with ⟨i₁, i₂, hi12, hi⟩
    rcases Finset.card_eq_two.mp hn1 with ⟨j₁, j₂, hj12, hj⟩
    rw [Finset.card_eq_zero.mp hp2, Finset.card_eq_zero.mp hn2, hi, hj] at hlin_split ⊢
    simp only [Finset.sum_empty, mul_zero, zero_add, add_zero, Finset.sum_pair hi12,
      Finset.sum_pair hj12] at hlin_split ⊢
    rcases h_one_one (ha_mem i₁) (ha_mem i₂) (ha_mem j₁) (ha_mem j₂) hlin_split with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hx_eq_of_a h1, hx_eq_of_a h2]; ring
    · rw [hx_eq_of_a h1, hx_eq_of_a h2]; ring
  · rcases Finset.card_eq_two.mp hp2 with ⟨i₁, i₂, hi12, hi⟩
    rcases Finset.card_eq_two.mp hn2 with ⟨j₁, j₂, hj12, hj⟩
    rw [Finset.card_eq_zero.mp hp1, Finset.card_eq_zero.mp hn1, hi, hj] at hlin_split ⊢
    simp only [Finset.sum_empty, zero_add, add_zero, Finset.sum_pair hi12,
      Finset.sum_pair hj12] at hlin_split ⊢
    have hsum := zmod_mul_two_cancel hodd hlin_split
    rcases h_one_one (ha_mem i₁) (ha_mem i₂) (ha_mem j₁) (ha_mem j₂) hsum with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hx_eq_of_a h1, hx_eq_of_a h2]; ring
    · rw [hx_eq_of_a h1, hx_eq_of_a h2]; ring
  · rcases Finset.card_eq_one.mp hp2 with ⟨i, hi⟩
    rcases Finset.card_eq_two.mp hn1 with ⟨j₁, j₂, hj12, hj⟩
    rw [Finset.card_eq_zero.mp hp1, Finset.card_eq_zero.mp hn2, hi, hj] at hlin_split ⊢
    simp only [Finset.sum_empty, mul_zero, add_zero, Finset.sum_singleton,
      Finset.sum_pair hj12] at hlin_split ⊢
    rcases h_two_one_one (ha_mem i) (ha_mem j₁) (ha_mem j₂) hlin_split with ⟨h1, h2⟩
    rw [← hx_eq_of_a h1, ← hx_eq_of_a h2]; ring
  · rcases Finset.card_eq_two.mp hp1 with ⟨i₁, i₂, hi12, hi⟩
    rcases Finset.card_eq_one.mp hn2 with ⟨j, hj⟩
    rw [Finset.card_eq_zero.mp hp2, Finset.card_eq_zero.mp hn1, hi, hj] at hlin_split ⊢
    simp only [Finset.sum_empty, mul_zero, zero_add, Finset.sum_singleton,
      Finset.sum_pair hi12] at hlin_split ⊢
    rcases h_two_one_one (ha_mem j) (ha_mem i₁) (ha_mem i₂) hlin_split.symm with ⟨h1, h2⟩
    rw [← hx_eq_of_a h1, ← hx_eq_of_a h2]; ring
  · rcases Finset.card_eq_one.mp hp2 with ⟨i₁, hi₁⟩
    rcases Finset.card_eq_one.mp hp1 with ⟨i₂, hi₂⟩
    rcases Finset.card_eq_one.mp hn1 with ⟨j₂, hj₂⟩
    rcases Finset.card_eq_one.mp hn2 with ⟨j₁, hj₁⟩
    rw [hi₁, hi₂, hj₁, hj₂] at hlin_split ⊢
    simp only [Finset.sum_singleton] at hlin_split ⊢
    have heq' : (2 : ZMod M) * a i₁ + a i₂ = (2 : ZMod M) * a j₁ + a j₂ := by
      rw [add_comm (a j₂)] at hlin_split; exact hlin_split
    rcases h_two_one (ha_mem i₁) (ha_mem i₂) (ha_mem j₁) (ha_mem j₂) heq' with ⟨h1, h2⟩
    rw [hx_eq_of_a h1, hx_eq_of_a h2]; ring

/-! ### Helper: Doubling Permutation on Bose-Chowla Set `B` -/

private lemma odd_four_pow_sub_one {t : ℕ} (ht : 1 ≤ t) : Odd ((2 ^ t) ^ 2 - 1) := by
  have hev : Even ((2 ^ t) ^ 2) := by
    have h2 : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨m, hm⟩
    exact ⟨2 * m ^ 2, by rw [hm]; ring⟩
  rcases hev with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    have : 4 ≤ (2 ^ t) ^ 2 := by
      have : 2 ≤ 2 ^ t := calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
      nlinarith
    omega
  exact ⟨m - 1, by omega⟩

private noncomputable def doublingPerm {t : ℕ} (ht : 1 ≤ t)
    (B : Finset (ZMod ((2 ^ t) ^ 2 - 1)))
    (hB_dbl : ∀ a ∈ B, (2 : ZMod ((2 ^ t) ^ 2 - 1)) * a ∈ B) :
    Equiv.Perm {a : ZMod ((2 ^ t) ^ 2 - 1) // a ∈ B} :=
  Equiv.ofBijective
    (fun x => ⟨(2 : ZMod ((2 ^ t) ^ 2 - 1)) * x.1, hB_dbl x.1 x.2⟩)
    (by
      have hinj : Function.Injective
          (fun x : {a : ZMod ((2 ^ t) ^ 2 - 1) // a ∈ B} =>
            (⟨(2 : ZMod ((2 ^ t) ^ 2 - 1)) * x.1, hB_dbl x.1 x.2⟩ :
              {a : ZMod ((2 ^ t) ^ 2 - 1) // a ∈ B})) := by
        intro x y h
        apply Subtype.ext
        exact zmod_mul_two_cancel (odd_four_pow_sub_one ht) (congrArg Subtype.val h)
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

private lemma doublingPerm_pow_val {t : ℕ} (ht : 1 ≤ t)
    (B : Finset (ZMod ((2 ^ t) ^ 2 - 1)))
    (hB_dbl : ∀ a ∈ B, (2 : ZMod ((2 ^ t) ^ 2 - 1)) * a ∈ B)
    (m : ℕ) (x : {a : ZMod ((2 ^ t) ^ 2 - 1) // a ∈ B}) :
    ((doublingPerm ht B hB_dbl ^ m) x).1 = (2 : ZMod ((2 ^ t) ^ 2 - 1)) ^ m * x.1 := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Equiv.Perm.coe_pow, Function.iterate_succ_apply', ← Equiv.Perm.coe_pow]
    change (2 : ZMod ((2 ^ t) ^ 2 - 1)) * ((doublingPerm ht B hB_dbl ^ m) x).1 = _
    rw [ihm]
    ring

private lemma doublingPerm_isPeriodicPt {t : ℕ} (ht : 1 ≤ t)
    (B : Finset (ZMod ((2 ^ t) ^ 2 - 1)))
    (hB_dbl : ∀ a ∈ B, (2 : ZMod ((2 ^ t) ^ 2 - 1)) * a ∈ B)
    (x : {a : ZMod ((2 ^ t) ^ 2 - 1) // a ∈ B}) :
    Function.IsPeriodicPt (doublingPerm ht B hB_dbl) (2 * t) x := by
  change ((doublingPerm ht B hB_dbl)^[2 * t]) x = x
  rw [← Equiv.Perm.coe_pow]
  apply Subtype.ext
  rw [doublingPerm_pow_val]
  set M := (2 ^ t) ^ 2 - 1
  have h2pow : (2 : ZMod M) ^ (2 * t) = 1 := by
    have hnat : 2 ^ (2 * t) = M + 1 := by
      have hge1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have hge : 1 ≤ (2 ^ t) ^ 2 := by nlinarith
      have hsq : 2 ^ (2 * t) = (2 ^ t) ^ 2 := by rw [pow_mul', Nat.pow_two]
      omega
    have hcast : ((2 ^ (2 * t) : ℕ) : ZMod M) = ((M + 1 : ℕ) : ZMod M) := congrArg Nat.cast hnat
    push_cast at hcast
    rw [ZMod.natCast_self, zero_add] at hcast
    exact hcast
  rw [h2pow, one_mul]

/-! ### Part 4: Order-Optimal k = 2 Constructions (Lazebnik-Verstraete) -/

private lemma part4a_k2_all_N (N : ℕ) (hN : 1 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ KFoldSidon 2 A ∧
      Real.sqrt (N : ℝ) / 6 ≤ (A.card : ℝ) := by
  by_cases hsmall : N < 36
  · refine ⟨{1}, Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩),
      kFoldSidon_singleton 2 1, ?_⟩
    simp only [Finset.card_singleton, Nat.cast_one]
    have hNle : (N : ℝ) ≤ 36 := by exact_mod_cast (le_of_lt hsmall)
    have hsq : Real.sqrt (N : ℝ) ≤ 6 := by
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt 36 := Real.sqrt_le_sqrt hNle
        _ = 6 := by norm_num
    linarith
  · push Not at hsmall
    let t : ℕ := Nat.log 4 (N + 1)
    have ht : 1 ≤ t := by
      have : 4 ^ 1 ≤ N + 1 := by omega
      exact Nat.le_log_of_pow_le (by norm_num) this
    set M : ℕ := (2 ^ t) ^ 2 - 1
    have h4t : 4 ^ t = (2 ^ t) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have hM_le_N : M ≤ N := by
      have h1 : 4 ^ t ≤ N + 1 := Nat.pow_log_le_self 4 (by omega)
      omega
    have hM_pos : 0 < M := by
      have h2t : 2 ≤ 2 ^ t := calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
      have : 4 ≤ (2 ^ t) ^ 2 := by nlinarith
      dsimp [M]; omega
    have : NeZero M := ⟨by omega⟩
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ 2 * (2 ^ t : ℝ) := by
      have hlt : N + 1 < 4 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N + 1)
      have hNle : N ≤ (2 * 2 ^ t) ^ 2 := by
        have : 4 ^ (t + 1) = (2 * 2 ^ t) ^ 2 := by
          rw [pow_succ, h4t]; ring
        omega
      have hNreal : (N : ℝ) ≤ (2 * (2 ^ t : ℝ)) ^ 2 := by
        have := Nat.cast_le (α := ℝ).mpr hNle
        push_cast at this; exact this
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((2 * (2 ^ t : ℝ)) ^ 2) := Real.sqrt_le_sqrt hNreal
        _ = 2 * (2 ^ t : ℝ) := Real.sqrt_sq (by positivity)
    obtain ⟨B, hB_card, hB_zero, hB_sid, hB_dbl⟩ := exists_artin_schreier_bose_chowla t ht
    let σ := doublingPerm ht B hB_dbl
    have hper_ge2 : ∀ x : {a : ZMod M // a ∈ B}, 2 ≤ Function.minimalPeriod σ x := by
      intro x
      have hx_per : x ∈ Function.periodicPts σ :=
        ⟨2 * t, by omega, doublingPerm_isPeriodicPt ht B hB_dbl x⟩
      have hpos : 0 < Function.minimalPeriod σ x :=
        Function.minimalPeriod_pos_of_mem_periodicPts hx_per
      have hne1 : Function.minimalPeriod σ x ≠ 1 := by
        intro h1
        have hfix : σ x = x := by
          have := Function.iterate_minimalPeriod (f := σ) (x := x)
          simpa [h1] using this
        have hval : (2 : ZMod M) * x.1 = x.1 := congrArg Subtype.val hfix
        have hx0 : x.1 = 0 := by linear_combination hval
        exact hB_zero (hx0 ▸ x.2)
      omega
    obtain ⟨A₁, _, hA₁_free, hA₁_card⟩ :=
      perm_cycle_thinning σ 2 (by omega) ((1 : ℝ) / 3) (fun L => 2 ≤ L)
        (fun L hL => by
          have hnat : L ≤ 3 * (L / 2) := by omega
          have hreal : (L : ℝ) ≤ 3 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith)
        Finset.univ (fun _ _ => Finset.mem_univ _) (fun x _ => hper_ge2 x)
    let A₀ : Finset (ZMod M) := A₁.image Subtype.val
    have hA₀_sub : A₀ ⊆ B := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      exact x.2
    have hA₀_card : A₀.card = A₁.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hA₀_free : ∀ a ∈ A₀, (2 : ZMod M) * a ∉ A₀ := by
      intro a ha h2a
      rcases Finset.mem_image.mp ha with ⟨x, hxA₁, rfl⟩
      rcases Finset.mem_image.mp h2a with ⟨y, hyA₁, hyval⟩
      have hσx : (σ ^ 1) x = y := by
        apply Subtype.ext
        rw [doublingPerm_pow_val, pow_one, hyval]
      exact hA₁_free 1 le_rfl (by omega) x hxA₁ (hσx ▸ hyA₁)
    let A : Finset ℕ := A₀.image ZMod.val
    have hA_sub : A ⊆ Finset.Icc 1 N := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
      have ha_ne : a ≠ 0 := fun h0 => hB_zero (h0 ▸ hA₀_sub ha)
      have hval_pos : 1 ≤ a.val := by
        by_contra h0
        have : a.val = 0 := by omega
        exact ha_ne ((ZMod.val_eq_zero a).mp this)
      exact Finset.mem_Icc.mpr ⟨hval_pos, le_trans (Nat.le_of_lt a.val_lt) hM_le_N⟩
    have hA_card : A.card = A₁.card := by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective M), hA₀_card]
    refine ⟨A, hA_sub,
      kFoldSidon_two_of_doubling_free_sidon (odd_four_pow_sub_one ht) hA₀_sub hB_sid hB_dbl hA₀_free,
      ?_⟩
    have huniv_card : (Finset.univ : Finset {a : ZMod M // a ∈ B}).card = 2 ^ t := by
      rw [Finset.card_univ, Fintype.card_coe, hB_card]
    rw [huniv_card] at hA₁_card
    rw [hA_card]
    push_cast at hA₁_card
    linarith

private lemma part4b_k2_inf_many (M₀ : ℕ) :
    ∃ N : ℕ, M₀ ≤ N ∧
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ KFoldSidon 2 A ∧
        Real.sqrt ((N : ℝ) + 1) / 2 ≤ (A.card : ℝ) := by
  let r : ℕ := M₀
  let t : ℕ := 2 ^ r
  have ht : 1 ≤ t := Nat.one_le_two_pow
  set N : ℕ := (2 ^ t) ^ 2 - 1
  have h2t_ge : 2 ≤ 2 ^ t := calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hN_pos : 0 < N := by
    have : 4 ≤ (2 ^ t) ^ 2 := by nlinarith
    dsimp [N]; omega
  have : NeZero N := ⟨by omega⟩
  have hM₀_le_N : M₀ ≤ N := by
    have h1 : M₀ < 2 ^ M₀ := Nat.lt_two_pow_self
    have h2 : 2 ^ M₀ < 2 ^ (2 ^ M₀) := Nat.lt_two_pow_self
    have h3 : 2 ^ t ≤ (2 ^ t) ^ 2 := by nlinarith
    dsimp [N, t, r] at h3 ⊢
    omega
  obtain ⟨B, hB_card, hB_zero, hB_sid, hB_dbl⟩ := exists_artin_schreier_bose_chowla t ht
  let σ := doublingPerm ht B hB_dbl
  have hper_even : ∀ x : {a : ZMod N // a ∈ B}, Even (Function.minimalPeriod σ x) := by
    intro x
    have hper : Function.IsPeriodicPt σ (2 ^ (r + 1)) x := by
      have h2t : 2 ^ (r + 1) = 2 * t := by dsimp [t]; rw [pow_succ']
      rw [h2t]
      exact doublingPerm_isPeriodicPt ht B hB_dbl x
    have hdvd : Function.minimalPeriod σ x ∣ 2 ^ (r + 1) :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, _, hj⟩
    have hj_ne0 : j ≠ 0 := by
      intro hj0
      rw [hj0, pow_zero] at hj
      have hfix : σ x = x := by
        have := Function.iterate_minimalPeriod (f := σ) (x := x)
        simpa [hj] using this
      have hval : (2 : ZMod N) * x.1 = x.1 := congrArg Subtype.val hfix
      have hx0 : x.1 = 0 := by linear_combination hval
      exact hB_zero (hx0 ▸ x.2)
    rw [hj, show j = (j - 1) + 1 by omega, pow_succ']
    exact ⟨2 ^ (j - 1), by ring⟩
  obtain ⟨A₁, _, hA₁_free, hA₁_card⟩ :=
    perm_cycle_thinning σ 2 (by omega) ((1 : ℝ) / 2) Even
      (fun L hL => by
        rcases hL with ⟨m, rfl⟩
        have hnat : (m + m) / 2 = m := by omega
        rw [hnat]
        push_cast
        linarith)
      Finset.univ (fun _ _ => Finset.mem_univ _) (fun x _ => hper_even x)
  let A₀ : Finset (ZMod N) := A₁.image Subtype.val
  have hA₀_sub : A₀ ⊆ B := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact x.2
  have hA₀_card : A₀.card = A₁.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hA₀_free : ∀ a ∈ A₀, (2 : ZMod N) * a ∉ A₀ := by
    intro a ha h2a
    rcases Finset.mem_image.mp ha with ⟨x, hxA₁, rfl⟩
    rcases Finset.mem_image.mp h2a with ⟨y, hyA₁, hyval⟩
    have hσx : (σ ^ 1) x = y := by
      apply Subtype.ext
      rw [doublingPerm_pow_val, pow_one, hyval]
    exact hA₁_free 1 le_rfl (by omega) x hxA₁ (hσx ▸ hyA₁)
  let A : Finset ℕ := A₀.image ZMod.val
  have hA_sub : A ⊆ Finset.Icc 1 N := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
    have ha_ne : a ≠ 0 := fun h0 => hB_zero (h0 ▸ hA₀_sub ha)
    have hval_pos : 1 ≤ a.val := by
      by_contra h0
      have : a.val = 0 := by omega
      exact ha_ne ((ZMod.val_eq_zero a).mp this)
    exact Finset.mem_Icc.mpr ⟨hval_pos, Nat.le_of_lt a.val_lt⟩
  have hA_card : A.card = A₁.card := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective N), hA₀_card]
  refine ⟨N, hM₀_le_N, A, hA_sub,
    kFoldSidon_two_of_doubling_free_sidon (odd_four_pow_sub_one ht) hA₀_sub hB_sid hB_dbl hA₀_free,
    ?_⟩
  have huniv_card : (Finset.univ : Finset {a : ZMod N // a ∈ B}).card = 2 ^ t := by
    rw [Finset.card_univ, Fintype.card_coe, hB_card]
  rw [huniv_card] at hA₁_card
  have hN1 : (N : ℝ) + 1 = ((2 ^ t : ℕ) : ℝ) ^ 2 := by
    have hnat : N + 1 = (2 ^ t) ^ 2 := by dsimp [N]; omega
    exact_mod_cast hnat
  rw [hN1, Real.sqrt_sq (by positivity), hA_card]
  linarith

/-! ### Part 5: Cilleruelo-Timmons Theorem 1.4 -/

private lemma two_pow_ge_four_mul : ∀ r : ℕ, 4 ≤ r → 4 * r ≤ 2 ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases h4 : 4 ≤ n
    · have := ih h4
      rw [pow_succ']
      omega
    · have hn : n = 3 := by omega
      subst hn; norm_num

private lemma part5_k_multipliers (k : ℕ) (ε : ℝ) (M₀ : ℕ) (hk : 2 ≤ k) (hε : 0 < ε) :
    ∃ (c : Fin k → ℕ) (N : ℕ) (A : Finset ℕ),
      StrictMono c ∧ (∀ i, 0 < c i) ∧ M₀ ≤ N ∧ A ⊆ Finset.Icc 1 N ∧
      ((1 : ℝ) / (k : ℝ) - ε) * Real.sqrt (N : ℝ) ≤ (A.card : ℝ) ∧
      ∀ (i j : Fin k) (x₁ x₂ x₃ x₄ : ℕ),
        x₁ ∈ A → x₂ ∈ A → x₃ ∈ A → x₄ ∈ A →
        (c i : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) = (c j : ℤ) * ((x₃ : ℤ) - (x₄ : ℤ)) →
        x₁ ≠ x₂ → i = j ∧ x₁ = x₃ ∧ x₂ = x₄ := by
  let R₀ : ℕ := max (max M₀ (k + 2)) (Nat.ceil (2 / ε) + 4)
  obtain ⟨r, hr_ge, hr_prime⟩ := Nat.exists_infinite_primes R₀
  have hr_ge_M₀ : M₀ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr_ge
  have hr_ge_k : k + 2 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr_ge
  have hr_ge_ceil : Nat.ceil (2 / ε) + 4 ≤ r := le_trans (le_max_right _ _) hr_ge
  have hr_ge4 : 4 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  set q : ℕ := 2 ^ r
  set N : ℕ := q ^ 2 - 1
  have hq_ge : 4 * r ≤ q := two_pow_ge_four_mul r hr_ge4
  have hN_pos : 0 < N := by
    have : 4 ≤ q ^ 2 := by nlinarith
    dsimp [N]; omega
  have : NeZero N := ⟨by omega⟩
  have hM₀_le_N : M₀ ≤ N := by
    have h4q : 4 ≤ q := by omega
    have hq2 : M₀ + 1 ≤ q ^ 2 := by nlinarith
    dsimp [N]; omega
  obtain ⟨B, hB_card, hB_zero, hB_sid, hB_dbl⟩ := exists_artin_schreier_bose_chowla r hr1
  let σ := doublingPerm hr1 B hB_dbl
  let S : Finset {a : ZMod N // a ∈ B} := Finset.univ.filter (fun x => (σ ^ 2) x ≠ x)
  have hS_inv : ∀ x ∈ S, σ x ∈ S := by
    intro x hx
    have hne : (σ ^ 2) x ≠ x := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heq
    have hcomm : (σ ^ 2) (σ x) = σ ((σ ^ 2) x) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    rw [hcomm] at heq
    exact hne (σ.injective heq)
  have hS_per : ∀ x ∈ S, r ≤ Function.minimalPeriod σ x := by
    intro x hx
    have hne2 : (σ ^ 2) x ≠ x := (Finset.mem_filter.mp hx).2
    have hper2r : Function.IsPeriodicPt σ (2 * r) x := doublingPerm_isPeriodicPt hr1 B hB_dbl x
    have hpos : 0 < Function.minimalPeriod σ x :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨2 * r, by omega, hper2r⟩
    have hdvd : Function.minimalPeriod σ x ∣ 2 * r :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper2r
    by_cases hr_dvd : r ∣ Function.minimalPeriod σ x
    · exact Nat.le_of_dvd hpos hr_dvd
    · have hcop : Nat.Coprime r (Function.minimalPeriod σ x) :=
        hr_prime.coprime_iff_not_dvd.mpr hr_dvd
      have hdvd2 : Function.minimalPeriod σ x ∣ 2 := by
        rw [mul_comm] at hdvd
        exact hcop.symm.dvd_of_dvd_mul_left hdvd
      have hper2 : Function.IsPeriodicPt σ 2 x :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hdvd2
      have hfix2 : (σ ^ 2) x = x := by
        rw [Equiv.Perm.coe_pow]; exact hper2
      exact False.elim (hne2 hfix2)
  have hBad_card : (Finset.univ.filter (fun x : {a : ZMod N // a ∈ B} => (σ ^ 2) x = x)).card ≤ 3 := by
    let Bad := Finset.univ.filter (fun x : {a : ZMod N // a ∈ B} => (σ ^ 2) x = x)
    have h3 : ∀ x ∈ Bad, (3 : ZMod N) * x.1 = 0 := by
      intro x hx
      have hfix : (σ ^ 2) x = x := (Finset.mem_filter.mp hx).2
      have hval := congrArg Subtype.val hfix
      rw [doublingPerm_pow_val] at hval
      linear_combination hval
    have hcard_le : Bad.card ≤ (Finset.range 3).card := by
      refine Finset.card_le_card_of_injOn (fun x => (3 * x.1.val) / N) ?_ ?_
      · intro x _
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.div_lt_of_lt_mul (by have := x.1.val_lt; omega)))
      · intro x hx y hy heq
        dsimp only at heq
        have hx3 : (3 : ZMod N) * x.1 = 0 := h3 x hx
        have hy3 : (3 : ZMod N) * y.1 = 0 := h3 y hy
        have hdvd_x : N ∣ 3 * x.1.val := by
          have : ((3 * x.1.val : ℕ) : ZMod N) = 0 := by push_cast; simpa using hx3
          exact (ZMod.natCast_eq_zero_iff (3 * x.1.val) N).mp this
        have hdvd_y : N ∣ 3 * y.1.val := by
          have : ((3 * y.1.val : ℕ) : ZMod N) = 0 := by push_cast; simpa using hy3
          exact (ZMod.natCast_eq_zero_iff (3 * y.1.val) N).mp this
        have hmul_eq : 3 * x.1.val = 3 * y.1.val := by
          rw [← Nat.mul_div_cancel' hdvd_x, ← Nat.mul_div_cancel' hdvd_y, heq]
        apply Subtype.ext
        exact ZMod.val_injective N (by omega)
    rw [Finset.card_range] at hcard_le
    exact hcard_le
  have hS_card_ge : q - 3 ≤ S.card := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {a : ZMod N // a ∈ B})) (p := fun x => (σ ^ 2) x = x)
    have huniv : (Finset.univ : Finset {a : ZMod N // a ∈ B}).card = q := by
      rw [Finset.card_univ, Fintype.card_coe, hB_card]
    have hS_eq : S = (Finset.univ : Finset {a : ZMod N // a ∈ B}).filter (fun x => ¬ (σ ^ 2) x = x) := rfl
    rw [← hS_eq, huniv] at hpart
    omega
  obtain ⟨A₁, hA₁_sub, hA₁_free, hA₁_card⟩ :=
    perm_cycle_thinning σ k (by omega) ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (r : ℝ)) (fun L => r ≤ L)
      (fun L hL => by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hmod : L % k < k := Nat.mod_lt L (by omega)
        have hdiv_nat : k * (L / k) + L % k = L := Nat.div_add_mod L k
        have hnat_ineq : r * L ≤ k * r * (L / k) + k * L := by
          have h1 : r * (L % k) ≤ k * L := by nlinarith
          have h2 : r * (k * (L / k)) + r * (L % k) = r * L := by
            rw [← mul_add, hdiv_nat]
          nlinarith
        have hreal : (r : ℝ) * (L : ℝ) ≤ (k : ℝ) * (r : ℝ) * ((L / k : ℕ) : ℝ) + (k : ℝ) * (L : ℝ) := by
          exact_mod_cast hnat_ineq
        have hkr : (0 : ℝ) < (k : ℝ) * (r : ℝ) := by positivity
        have hdiv := div_le_div_of_nonneg_right (show (r : ℝ) * (L : ℝ) - (k : ℝ) * (L : ℝ) ≤
            (k : ℝ) * (r : ℝ) * ((L / k : ℕ) : ℝ) by linarith) hkr.le
        have hlhs : ((r : ℝ) * (L : ℝ) - (k : ℝ) * (L : ℝ)) / ((k : ℝ) * (r : ℝ)) =
            ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (r : ℝ)) * (L : ℝ) := by field_simp
        have hrhs : (k : ℝ) * (r : ℝ) * ((L / k : ℕ) : ℝ) / ((k : ℝ) * (r : ℝ)) =
            ((L / k : ℕ) : ℝ) := by field_simp
        linarith)
      S hS_inv hS_per
  let A₀ : Finset (ZMod N) := A₁.image Subtype.val
  have hA₀_sub : A₀ ⊆ B := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact x.2
  have hA₀_card : A₀.card = A₁.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hA₀_free : ∀ m, 1 ≤ m → m < k → ∀ a ∈ A₀, (2 : ZMod N) ^ m * a ∉ A₀ := by
    intro m hm1 hmk a ha hma
    rcases Finset.mem_image.mp ha with ⟨x, hxA₁, rfl⟩
    rcases Finset.mem_image.mp hma with ⟨y, hyA₁, hyval⟩
    have hσx : (σ ^ m) x = y := by
      apply Subtype.ext
      rw [doublingPerm_pow_val, hyval]
    exact hA₁_free m hm1 hmk x hxA₁ (hσx ▸ hyA₁)
  let A : Finset ℕ := A₀.image ZMod.val
  have hA_sub : A ⊆ Finset.Icc 1 N := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
    have ha_ne : a ≠ 0 := fun h0 => hB_zero (h0 ▸ hA₀_sub ha)
    have hval_pos : 1 ≤ a.val := by
      by_contra h0
      have : a.val = 0 := by omega
      exact ha_ne ((ZMod.val_eq_zero a).mp this)
    exact Finset.mem_Icc.mpr ⟨hval_pos, Nat.le_of_lt a.val_lt⟩
  have hA_card : A.card = A₁.card := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective N), hA₀_card]
  have hB_pow2 : ∀ (m : ℕ) (a : ZMod N), a ∈ B → (2 : ZMod N) ^ m * a ∈ B := by
    intro m
    induction m with
    | zero => intro a ha; simpa using ha
    | succ m ihm =>
      intro a ha
      have hpow : (2 : ZMod N) ^ (m + 1) * a = (2 : ZMod N) * ((2 : ZMod N) ^ m * a) := by ring
      rw [hpow]
      exact hB_dbl _ (ihm a ha)
  let c : Fin k → ℕ := fun i => 2 ^ (i : ℕ)
  refine ⟨c, N, A, fun i j hij => Nat.pow_lt_pow_right (by norm_num) hij,
    fun i => by dsimp [c]; positivity, hM₀_le_N, hA_sub, ?_, ?_⟩
  · -- Size lower bound: (1/k - eps) * sqrt(N) <= A.card
    rw [hA_card]
    by_cases hneg : (1 : ℝ) / (k : ℝ) - ε ≤ 0
    · calc ((1 : ℝ) / (k : ℝ) - ε) * Real.sqrt (N : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg _)
        _ ≤ (A₁.card : ℝ) := Nat.cast_nonneg _
    · push Not at hneg
      have hsqrt_le : Real.sqrt (N : ℝ) ≤ (q : ℝ) := by
        have hNle : (N : ℝ) ≤ (q : ℝ) ^ 2 := by
          have : N ≤ q ^ 2 := by dsimp [N]; omega
          exact_mod_cast this
        calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt hNle
          _ = (q : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hkr_nn : 0 ≤ (1 : ℝ) / (k : ℝ) - (1 : ℝ) / (r : ℝ) := by
        have : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : k ≤ r)
        have hdiv : (1 : ℝ) / (r : ℝ) ≤ (1 : ℝ) / (k : ℝ) :=
          one_div_le_one_div_of_le hkpos this
        linarith
      have h2r_le_eps : (2 : ℝ) / (r : ℝ) ≤ ε := by
        have h1 : 2 / ε ≤ (r : ℝ) := by
          have hceil : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
          have hle : (Nat.ceil (2 / ε) : ℝ) ≤ (r : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil (2 / ε) ≤ r)
          linarith
        rw [div_le_iff₀ hrpos]
        rw [div_le_iff₀ hε] at h1
        linarith
      have hq_div_r : (4 : ℝ) ≤ (q : ℝ) / (r : ℝ) := by
        rw [le_div_iff₀ hrpos]
        exact_mod_cast hq_ge
      have h3_bound : 3 * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (r : ℝ)) ≤ 4 := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h1k : (1 : ℝ) / (k : ℝ) ≤ (1 : ℝ) / 2 :=
          one_div_le_one_div_of_le (by norm_num) hk2
        have h1r : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ) := by positivity
        linarith
      have hS_real : (q : ℝ) - 3 ≤ (S.card : ℝ) := by
        have h3q : 3 ≤ q := by omega
        have hcast : ((q - 3 : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hS_card_ge
        rw [Nat.cast_sub h3q] at hcast
        simpa using hcast
      have hstep1 : ((1 : ℝ) / (k : ℝ) - ε) * (q : ℝ) ≤
          ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (r : ℝ)) * ((q : ℝ) - 3) := by
        have hq_eps : (q : ℝ) / (r : ℝ) ≤ (q : ℝ) * (ε - (1 : ℝ) / (r : ℝ)) := by
          have hdiff : (1 : ℝ) / (r : ℝ) ≤ ε - (1 : ℝ) / (r : ℝ) := by
            have : (2 : ℝ) / (r : ℝ) = (1 : ℝ) / (r : ℝ) + (1 : ℝ) / (r : ℝ) := by ring
            linarith
          calc (q : ℝ) / (r : ℝ) = (q : ℝ) * ((1 : ℝ) / (r : ℝ)) := by ring
            _ ≤ (q : ℝ) * (ε - (1 : ℝ) / (r : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
        linarith
      calc ((1 : ℝ) / (k : ℝ) - ε) * Real.sqrt (N : ℝ)
          ≤ ((1 : ℝ) / (k : ℝ) - ε) * (q : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le hneg.le
        _ ≤ ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (r : ℝ)) * ((q : ℝ) - 3) := hstep1
        _ ≤ ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (r : ℝ)) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hS_real hkr_nn
        _ ≤ (A₁.card : ℝ) := hA₁_card
  · -- Only trivial solutions to c_i (x1 - x2) = c_j (x3 - x4)
    intro i j x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄ heq hne12
    rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
    rcases Finset.mem_image.mp hx₃ with ⟨a₃, ha₃, rfl⟩
    rcases Finset.mem_image.mp hx₄ with ⟨a₄, ha₄, rfl⟩
    have ha12 : a₁ ≠ a₂ := fun h => hne12 (by rw [h])
    have ha34 : a₃ ≠ a₄ := by
      intro h
      rw [h, sub_self, mul_zero] at heq
      have hci : (c i : ℤ) ≠ 0 := by dsimp [c]; positivity
      have hdiff0 : (a₁.val : ℤ) - (a₂.val : ℤ) = 0 :=
        (mul_eq_zero.mp heq).resolve_left hci
      exact hne12 (by omega)
    have hmod : (2 : ZMod N) ^ (i : ℕ) * (a₁ - a₂) = (2 : ZMod N) ^ (j : ℕ) * (a₃ - a₄) := by
      have hcast := congrArg (Int.cast (R := ZMod N)) heq
      dsimp [c] at hcast
      push_cast at hcast
      simpa [ZMod.natCast_zmod_val] using hcast
    have hodd := odd_four_pow_sub_one hr1
    have hno_lt : ∀ (i' j' : Fin k) (u₁ u₂ v₁ v₂ : ZMod N),
        u₁ ∈ A₀ → u₂ ∈ A₀ → v₁ ∈ A₀ → v₂ ∈ A₀ → u₁ ≠ u₂ →
        (2 : ZMod N) ^ (i' : ℕ) * (u₁ - u₂) = (2 : ZMod N) ^ (j' : ℕ) * (v₁ - v₂) →
        ¬ (i' < j') := by
      intro i' j' u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu12 heq' hlt
      let d : ℕ := (j' : ℕ) - (i' : ℕ)
      have hd1 : 1 ≤ d := by omega
      have hdk : d < k := by have := j'.isLt; omega
      have hjeq : (j' : ℕ) = (i' : ℕ) + d := by omega
      rw [hjeq, pow_add, mul_assoc] at heq'
      have hcancel := zmod_mul_two_pow_cancel hodd (i' : ℕ) heq'
      have hsid_eq : u₁ + (2 : ZMod N) ^ d * v₂ = u₂ + (2 : ZMod N) ^ d * v₁ := by
        linear_combination hcancel
      rcases hB_sid u₁ (hA₀_sub hu₁) _ (hB_pow2 d v₂ (hA₀_sub hv₂))
          u₂ (hA₀_sub hu₂) _ (hB_pow2 d v₁ (hA₀_sub hv₁)) hsid_eq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hu12 h1
      · exact hA₀_free d hd1 hdk v₁ hv₁ (h1 ▸ hu₁)
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | heqi | hgt
      · exact False.elim (hno_lt i j a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ ha₄ ha12 hmod hlt)
      · exact heqi
      · exact False.elim (hno_lt j i a₃ a₄ a₁ a₂ ha₃ ha₄ ha₁ ha₂ ha34 hmod.symm hgt)
    subst hij
    have hcancel := zmod_mul_two_pow_cancel hodd (i : ℕ) hmod
    have hsid_eq : a₁ + a₄ = a₂ + a₃ := by linear_combination hcancel
    rcases hB_sid a₁ (hA₀_sub ha₁) a₄ (hA₀_sub ha₄)
        a₂ (hA₀_sub ha₂) a₃ (hA₀_sub ha₃) hsid_eq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact False.elim (ha12 h1)
    · exact ⟨rfl, by rw [h1], by rw [h2]⟩

end Mo313798C2

theorem OMA.solution : type_of% @OMA.S_mo_313798_c2.main :=
  ⟨Mo313798C2.part1_upper_bound,
   Mo313798C2.part2_twisted_cubic,
   ⟨Mo313798C2.part4a_k2_all_N, Mo313798C2.part4b_k2_inf_many⟩,
   Mo313798C2.part5_k_multipliers⟩
