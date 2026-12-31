import OMAStatements.S_sundaram_partial_row_sums_character_table_symmetric_group

-- Reduction sundaram-partial-row-sums-character-table-symmetric-group.R1 of Sundaram conjecture on partial row sums of S_n character tables
-- Credit: @para1lel
-- Proves directly from the Frobenius MvPolynomial formula:
--   (1) trivial row chi (indiscrete n) nu = 1 -> partialRowSum >= 0 for all n >= 1,
--   (2) sign row chi (1^n) nu = (-1)^(n - nu.parts.card) via Vandermonde expansion, step-permutation sign induction, and ordered Bell number at -1,
--   (3) complete base cases n = 1 and n = 2.
-- Splits the remaining problem into H1 (purely combinatorial sign row, n >= 3, free of MvPolynomial/chi),
-- H2 (non-trivial, non-sign rows for 3 <= n <= 40, settled finite range), and H3 (non-trivial, non-sign rows for 41 <= n, open core).

namespace OMA.R_sundaram_partial_row_sums_character_table_symmetric_group_R1

open OMA.S_sundaram_partial_row_sums_character_table_symmetric_group
  (key LexLE vandermonde powerSum shiftedExp chi partialRowSum)

open Classical

def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ μ : Nat.Partition n,
    0 ≤ ∑ ν ∈ Finset.univ.filter (fun ν => LexLE ν μ), ((-1 : ℤ) ^ (n - ν.parts.card))

def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → n ≤ 40 → ∀ la μ : Nat.Partition n,
    la ≠ Nat.Partition.indiscrete n → (∃ p ∈ la.parts, p ≠ 1) →
    0 ≤ partialRowSum la μ

def H3 : Prop :=
  ∀ (n : ℕ), 41 ≤ n → ∀ la μ : Nat.Partition n,
    la ≠ Nat.Partition.indiscrete n → (∃ p ∈ la.parts, p ≠ 1) →
    0 ≤ partialRowSum la μ

section Helpers

private lemma list_sum_eq_fin_sum (l : List ℕ) :
    ∑ t : Fin l.length, l.get t = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    change ∑ t : Fin (tl.length + 1), (a :: tl).get t = a + tl.sum
    rw [Fin.sum_univ_succ]
    exact congrArg (a + ·) ih

private lemma list_prod_eq_fin_prod {R : Type*} [CommMonoid R] (l : List R) :
    l.prod = ∏ t : Fin l.length, l.get t := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    change a * tl.prod = ∏ t : Fin (tl.length + 1), (a :: tl).get t
    rw [Fin.prod_univ_succ, ih]
    rfl

private lemma vandermonde_eq_sum_monomial (n : ℕ) :
    vandermonde n =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) •
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin n => (σ.symm i).rev.val) (1 : ℤ) := by
  have hdet := Matrix.det_projVandermonde (fun _ : Fin n => (1 : MvPolynomial (Fin n) ℤ)) (fun i => MvPolynomial.X i)
  have hvand : vandermonde n =
      (Matrix.projVandermonde (fun _ : Fin n => (1 : MvPolynomial (Fin n) ℤ)) (fun i => MvPolynomial.X i)).det := by
    rw [hdet]
    unfold vandermonde
    refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
    simp
  rw [hvand, Matrix.det_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hprod : (∏ i : Fin n, Matrix.projVandermonde (fun _ : Fin n => (1 : MvPolynomial (Fin n) ℤ))
      (fun j => MvPolynomial.X j) (σ i) i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin n => (σ.symm j).rev.val) (1 : ℤ) := by
    simp only [Matrix.projVandermonde_apply, one_pow, one_mul]
    have hreindex : (∏ i : Fin n, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) ℤ) ^ i.rev.val) =
        ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ^ (σ.symm j).rev.val := by
      refine Fintype.prod_equiv σ _ _ (fun i => ?_)
      simp
    rw [hreindex]
    have hmono : ∀ e : Fin n →₀ ℕ,
        MvPolynomial.monomial e (1 : ℤ) = ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ^ e j := by
      intro e
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
      intro j; simp
    rw [hmono]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp
  rw [hprod, Units.smul_def]

private lemma prod_powerSum_eq_sum_monomial (n : ℕ) (l : List ℕ) :
    (l.map (powerSum n)).prod =
      ∑ f : Fin l.length → Fin n,
        MvPolynomial.monomial
          (∑ t : Fin l.length, Finsupp.single (f t) (l.get t)) (1 : ℤ) := by
  rw [list_prod_eq_fin_prod]
  have hlen : (l.map (powerSum n)).length = l.length := List.length_map _
  have hreindex : ∏ t : Fin (l.map (powerSum n)).length, (l.map (powerSum n)).get t =
      ∏ t : Fin l.length, powerSum n (l.get t) := by
    refine Fintype.prod_equiv (finCongr hlen) _ _ (fun t => ?_)
    simp [List.get_eq_getElem]
  rw [hreindex]
  simp only [powerSum]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  have hsingle : ∀ (j : Fin n) (k : ℕ),
      (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ^ k =
      MvPolynomial.monomial (Finsupp.single j k) (1 : ℤ) := by
    intro j k
    rw [MvPolynomial.X_pow_eq_monomial]
  simp_rw [hsingle]
  have hprod_mono : ∀ (s : Finset (Fin l.length)) (g : Fin l.length → Fin n →₀ ℕ),
      ∏ x ∈ s, MvPolynomial.monomial (g x) (1 : ℤ) = MvPolynomial.monomial (∑ x ∈ s, g x) (1 : ℤ) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul, mul_one, Finset.sum_insert ha]
  exact hprod_mono Finset.univ (fun t => Finsupp.single (f t) (l.get t))

private lemma coeff_vandermonde_mul_powerSum (n : ℕ) (E : Fin n →₀ ℕ) (l : List ℕ) :
    MvPolynomial.coeff E (vandermonde n * (l.map (powerSum n)).prod) =
      ∑ σ : Equiv.Perm (Fin n), ∑ f : Fin l.length → Fin n,
        if (∀ i : Fin n, (σ.symm i).rev.val +
            (∑ t ∈ Finset.univ.filter (fun t : Fin l.length => f t = i), l.get t) = E i)
        then (Equiv.Perm.sign σ : ℤ) else 0 := by
  classical
  rw [vandermonde_eq_sum_monomial, prod_powerSum_eq_sum_monomial]
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [smul_mul_assoc, MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_monomial, smul_eq_mul]
  have hiff : ((Finsupp.equivFunOnFinite.symm fun i : Fin n => (σ.symm i).rev.val) +
      ∑ t : Fin l.length, Finsupp.single (f t) (l.get t) = E) ↔
      (∀ i : Fin n, (σ.symm i).rev.val +
        (∑ t ∈ Finset.univ.filter (fun t : Fin l.length => f t = i), l.get t) = E i) := by
    rw [Finsupp.ext_iff]
    refine forall_congr' (fun i => ?_)
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hfin : (Finsupp.equivFunOnFinite.symm fun i : Fin n => (σ.symm i).rev.val) i = (σ.symm i).rev.val := rfl
    rw [hfin, Finset.sum_filter]
  by_cases h2 : ∀ i : Fin n, (σ.symm i).rev.val +
      (∑ t ∈ Finset.univ.filter (fun t : Fin l.length => f t = i), l.get t) = E i
  · rw [if_pos h2, if_pos (hiff.mpr h2), mul_one]
  · rw [if_neg h2, if_neg (fun h => h2 (hiff.mp h)), mul_zero]

private lemma chi_indiscrete_eq_one {n : ℕ} (hn : 1 ≤ n) (ν : Nat.Partition n) :
    chi (Nat.Partition.indiscrete n) ν = 1 := by
  classical
  unfold chi
  obtain ⟨l, hl⟩ := Quotient.exists_rep ν.parts
  have hparts : ν.parts = (l : Multiset ℕ) := hl.symm
  have hl_sum : l.sum = n := by
    have := ν.parts_sum
    rwa [hparts, Multiset.sum_coe] at this
  have hl_pos : ∀ r ∈ l, 0 < r := fun r hr => ν.parts_pos (by rw [hparts]; exact Multiset.mem_coe.mpr hr)
  have hprod : (ν.parts.map (powerSum n)).prod = (l.map (powerSum n)).prod := by
    rw [hparts, Multiset.map_coe, Multiset.prod_coe]
  rw [hprod, coeff_vandermonde_mul_powerSum]
  have hkey : key (Nat.Partition.indiscrete n) = [n] := by
    unfold key
    rw [Nat.Partition.indiscrete_parts (by omega)]
    simp
  let i0 : Fin n := ⟨0, by omega⟩
  have hE : ∀ i : Fin n, shiftedExp (Nat.Partition.indiscrete n) i =
      (if i = i0 then n else 0) + (n - 1 - i.val) := by
    intro i
    change (key (Nat.Partition.indiscrete n)).getD i.val 0 + (n - 1 - i.val) = _
    rw [hkey]
    by_cases hi : i = i0
    · subst hi; simp [i0]
    · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hget : ([n] : List ℕ).getD i.val 0 = 0 := by
        cases hv : i.val with
        | zero => exact absurd hv hne
        | succ m => simp
      rw [hget, if_neg hi]
  have huniq : ∀ (σ : Equiv.Perm (Fin n)) (f : Fin l.length → Fin n),
      (∀ i : Fin n, (σ.symm i).rev.val +
          (∑ t ∈ Finset.univ.filter (fun t : Fin l.length => f t = i), l.get t) =
          shiftedExp (Nat.Partition.indiscrete n) i) ↔
      σ = 1 ∧ f = fun _ => i0 := by
    intro σ f
    constructor
    · intro h
      have h0 := h i0
      rw [hE i0, if_pos rfl] at h0
      have hi0_val : i0.val = 0 := rfl
      rw [hi0_val] at h0
      have hrev_le : (σ.symm i0).rev.val ≤ n - 1 := by
        have := (σ.symm i0).rev.isLt; omega
      have hsum_le : (∑ t ∈ Finset.univ.filter (fun t : Fin l.length => f t = i0), l.get t) ≤ n := by
        calc (∑ t ∈ Finset.univ.filter (fun t : Fin l.length => f t = i0), l.get t)
            ≤ ∑ t : Fin l.length, l.get t :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = l.sum := list_sum_eq_fin_sum l
          _ = n := hl_sum
      have hrev_eq : (σ.symm i0).rev.val = n - 1 := by omega
      have hsum_eq : (∑ t ∈ Finset.univ.filter (fun t : Fin l.length => f t = i0), l.get t) =
          ∑ t : Fin l.length, l.get t := by
        rw [list_sum_eq_fin_sum, hl_sum]; omega
      have hf : f = fun _ => i0 := by
        funext t
        by_contra hne
        have hcomp : ∑ s ∈ Finset.univ.filter (fun s : Fin l.length => ¬ f s = i0), l.get s = 0 := by
          have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin l.length))
            (fun s => f s = i0) (fun s => l.get s)
          omega
        have ht_mem : t ∈ Finset.univ.filter (fun s : Fin l.length => ¬ f s = i0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩
        have ht_zero : l.get t = 0 :=
          (Finset.sum_eq_zero_iff.mp hcomp) t ht_mem
        exact absurd ht_zero (ne_of_gt (hl_pos (l.get t) (List.get_mem l t)))
      have hσ : σ = 1 := by
        rw [← inv_eq_one]
        ext i
        change (σ.symm i).val = i.val
        by_cases hi : i = i0
        · rw [hi, hi0_val]
          have := (σ.symm i0).isLt
          simp only [Fin.val_rev] at hrev_eq
          omega
        · have hi_eq := h i
          rw [hE i, if_neg hi, zero_add] at hi_eq
          have hf_empty : Finset.univ.filter (fun t : Fin l.length => f t = i) = ∅ := by
            ext t; simp [hf, Ne.symm hi]
          rw [hf_empty, Finset.sum_empty, add_zero, Fin.val_rev] at hi_eq
          have := (σ.symm i).isLt
          have := i.isLt
          omega
      exact ⟨hσ, hf⟩
    · rintro ⟨rfl, rfl⟩ i
      rw [hE i]
      by_cases hi : i = i0
      · subst hi
        have hfilt : Finset.univ.filter (fun _ : Fin l.length => i0 = i0) = Finset.univ := by simp
        rw [if_pos rfl, hfilt, list_sum_eq_fin_sum, hl_sum]
        change i0.rev.val + n = n + (n - 1 - i0.val)
        rw [Fin.val_rev]
        have : i0.val = 0 := rfl
        omega
      · have hfilt : Finset.univ.filter (fun _ : Fin l.length => i0 = i) = ∅ := by
          ext t; simp [Ne.symm hi]
        rw [if_neg hi, hfilt, Finset.sum_empty, add_zero, zero_add]
        change i.rev.val = n - 1 - i.val
        rw [Fin.val_rev]
        omega
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [Finset.sum_eq_single (fun _ : Fin l.length => i0)]
    · rw [if_pos ((huniq 1 (fun _ => i0)).mpr ⟨rfl, rfl⟩)]
      simp
    · intro f _ hf
      rw [if_neg (fun h => hf ((huniq 1 f).mp h).2)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro σ _ hσ
    refine Finset.sum_eq_zero (fun f _ => ?_)
    rw [if_neg (fun h => hσ ((huniq σ f).mp h).1)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sign_of_step_perm :
    ∀ (n : ℕ) (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)),
      (∀ j : Fin n, j ∉ S → (π j).val = j.val + 1) →
      (∀ j : Fin n, j ∈ S → π j ≤ j) →
      (Equiv.Perm.sign π : ℤ) = (-1 : ℤ) ^ (n - S.card) := by
  intro n
  induction n with
  | zero =>
    intro S π _ _
    have hπ : π = 1 := Subsingleton.elim _ _
    subst hπ
    simp
  | succ k ih =>
    intro S π hstep hle
    let z : Fin (k + 1) := Fin.last k
    have hzS : z ∈ S := by
      by_contra hnot
      have h1 := hstep z hnot
      have h2 := (π z).isLt
      have h3 : z.val = k := Fin.val_last k
      omega
    by_cases hfix : π z = z
    · let π' : Equiv.Perm (Fin k) :=
        { toFun := fun i => ⟨(π i.castSucc).val, by
            have hne : π i.castSucc ≠ z := by
              rw [← hfix]; exact π.injective.ne (Fin.castSucc_ne_last i)
            have hlt := (π i.castSucc).isLt
            have : (π i.castSucc).val ≠ k := fun h => hne (Fin.ext h)
            omega⟩
          invFun := fun i => ⟨(π.symm i.castSucc).val, by
            have hne : π.symm i.castSucc ≠ z := fun h => by
              have h1 := congrArg π h
              rw [Equiv.apply_symm_apply, hfix] at h1
              exact Fin.castSucc_ne_last i h1
            have hlt := (π.symm i.castSucc).isLt
            have : (π.symm i.castSucc).val ≠ k := fun h => hne (Fin.ext h)
            omega⟩
          left_inv := fun i => by ext; simp
          right_inv := fun i => by ext; simp }
      let S' : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.castSucc ∈ S)
      have hScard : S'.card + 1 = S.card := by
        have himg : S'.image Fin.castSucc = S.erase z := by
          ext j
          simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨Fin.castSucc_ne_last i, hi⟩
          · rintro ⟨hne, hj⟩
            have hlt : j.val < k := by
              have := j.isLt
              have : j.val ≠ k := fun h => hne (Fin.ext h)
              omega
            refine ⟨⟨j.val, hlt⟩, ?_, Fin.ext rfl⟩
            have heq : (⟨j.val, hlt⟩ : Fin k).castSucc = j := Fin.ext rfl
            rwa [heq]
        have hc := Finset.card_image_of_injective S' (Fin.castSucc_injective k)
        rw [himg, Finset.card_erase_of_mem hzS] at hc
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hzS⟩
        omega
      have hsign_eq : Equiv.Perm.sign π = Equiv.Perm.sign π' := by
        symm
        refine Equiv.Perm.sign_bij (fun i _ => i.castSucc) ?_ ?_ ?_
        · intro i _ _
          exact Fin.ext rfl
        · intro i j _ _ h
          exact Fin.castSucc_injective k h
        · intro y hy
          have hyz : y ≠ z := fun h => hy (by rw [h, hfix])
          have hlt : y.val < k := by
            have := y.isLt
            have : y.val ≠ k := fun h => hyz (Fin.ext h)
            omega
          refine ⟨⟨y.val, hlt⟩, ?_, Fin.ext rfl⟩
          intro hfix'
          apply hy
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hfix')
      have hih := ih S' π'
        (fun i hi => by
          have : i.castSucc ∉ S := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact hstep i.castSucc this)
        (fun i hi => by
          have : i.castSucc ∈ S := (Finset.mem_filter.mp hi).2
          exact hle i.castSucc this)
      rw [hsign_eq, hih]
      congr 1
      omega
    · have hkpos : 1 ≤ k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        subst hk'
        exact hfix (Fin.eq_zero (π z) |>.trans (Fin.eq_zero z).symm)
      let y : Fin (k + 1) := ⟨k - 1, by omega⟩
      have hyz : y ≠ z := fun h => by
        have := congrArg Fin.val h; dsimp [y, z] at this; omega
      let u := π.symm z
      have huz : u ≠ z := fun h => hfix (by have := congrArg π h; simpa [u] using this.symm)
      have hu_notS : u ∉ S := by
        intro huS
        have h1 : π u ≤ u := hle u huS
        have h2 : π u = z := Equiv.apply_symm_apply π z
        rw [h2] at h1
        have h3 : u.val < k := by
          have := u.isLt
          have : u.val ≠ k := fun h => huz (Fin.ext h)
          omega
        change k ≤ u.val at h1
        omega
      have huy : u = y := by
        have h1 := hstep u hu_notS
        have h2 : π u = z := Equiv.apply_symm_apply π z
        rw [h2] at h1
        ext; dsimp [y, z] at h1 ⊢; omega
      have hy_notS : y ∉ S := huy ▸ hu_notS
      have hπy : π y = z := by rw [← huy]; exact Equiv.apply_symm_apply π z
      let π₁ : Equiv.Perm (Fin (k + 1)) := π * Equiv.swap y z
      have hπ₁z : π₁ z = z := by simp [π₁, hπy]
      have hπ₁y : π₁ y = π z := by simp [π₁]
      let π' : Equiv.Perm (Fin k) :=
        { toFun := fun i => ⟨(π₁ i.castSucc).val, by
            have hne : π₁ i.castSucc ≠ z := by
              rw [← hπ₁z]; exact π₁.injective.ne (Fin.castSucc_ne_last i)
            have hlt := (π₁ i.castSucc).isLt
            have : (π₁ i.castSucc).val ≠ k := fun h => hne (Fin.ext h)
            omega⟩
          invFun := fun i => ⟨(π₁.symm i.castSucc).val, by
            have hne : π₁.symm i.castSucc ≠ z := fun h => by
              have h1 := congrArg π₁ h
              rw [Equiv.apply_symm_apply, hπ₁z] at h1
              exact Fin.castSucc_ne_last i h1
            have hlt := (π₁.symm i.castSucc).isLt
            have : (π₁.symm i.castSucc).val ≠ k := fun h => hne (Fin.ext h)
            omega⟩
          left_inv := fun i => by ext; simp
          right_inv := fun i => by ext; simp }
      let S₁ : Finset (Fin (k + 1)) := insert y (S.erase z)
      let S' : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.castSucc ∈ S₁)
      have hScard_le : S.card ≤ k := by
        have hsub : S ⊆ Finset.univ.erase y := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => hy_notS (h ▸ hx), Finset.mem_univ x⟩
        have hle' := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_fin] at hle'
        omega
      have hScard : S'.card = S.card := by
        have himg : S'.image Fin.castSucc = S₁ := by
          ext j
          simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hj
            have hne : j ≠ z := by
              intro h; subst h
              simp only [S₁, Finset.mem_insert, Finset.mem_erase] at hj
              rcases hj with h1 | ⟨h2, _⟩
              · exact hyz h1.symm
              · exact h2 rfl
            have hlt : j.val < k := by
              have := j.isLt
              have : j.val ≠ k := fun h => hne (Fin.ext h)
              omega
            refine ⟨⟨j.val, hlt⟩, ?_, Fin.ext rfl⟩
            have heq : (⟨j.val, hlt⟩ : Fin k).castSucc = j := Fin.ext rfl
            rwa [heq]
        have hc := Finset.card_image_of_injective S' (Fin.castSucc_injective k)
        rw [himg] at hc
        have hy_not_er : y ∉ S.erase z := fun h => hy_notS (Finset.mem_of_mem_erase h)
        rw [← hc, Finset.card_insert_of_notMem hy_not_er, Finset.card_erase_of_mem hzS]
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hzS⟩
        omega
      have hsign_eq : Equiv.Perm.sign π₁ = Equiv.Perm.sign π' := by
        symm
        refine Equiv.Perm.sign_bij (fun i _ => i.castSucc) ?_ ?_ ?_
        · intro i _ _
          exact Fin.ext rfl
        · intro i j _ _ h
          exact Fin.castSucc_injective k h
        · intro w hw
          have hwz : w ≠ z := fun h => hw (by rw [h, hπ₁z])
          have hlt : w.val < k := by
            have := w.isLt
            have : w.val ≠ k := fun h => hwz (Fin.ext h)
            omega
          refine ⟨⟨w.val, hlt⟩, ?_, Fin.ext rfl⟩
          intro hfix'
          apply hw
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hfix')
      have hih := ih S' π'
        (fun i hi => by
          have hi1 : i.castSucc ∉ S₁ := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          have hiy : i.castSucc ≠ y := fun h => hi1 (Finset.mem_insert.mpr (Or.inl h))
          have hiz : i.castSucc ≠ z := Fin.castSucc_ne_last i
          have hiS : i.castSucc ∉ S := fun h => hi1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hiz, h⟩)))
          have hπ₁i : π₁ i.castSucc = π i.castSucc := by
            simp [π₁, Equiv.swap_apply_of_ne_of_ne hiy hiz]
          change (π₁ i.castSucc).val = i.val + 1
          rw [hπ₁i]
          exact hstep i.castSucc hiS)
        (fun i hi => by
          have hi1 : i.castSucc ∈ S₁ := (Finset.mem_filter.mp hi).2
          by_cases hiy : i.castSucc = y
          · change (π₁ i.castSucc).val ≤ i.val
            rw [hiy, hπ₁y]
            have hlt : (π z).val < k := by
              have := (π z).isLt
              have : (π z).val ≠ k := fun h => hfix (Fin.ext h)
              omega
            have hival : i.val = k - 1 := by
              have := congrArg Fin.val hiy; dsimp [y] at this; exact this
            omega
          · have hiz : i.castSucc ≠ z := Fin.castSucc_ne_last i
            have hiS : i.castSucc ∈ S := by
              simp only [S₁, Finset.mem_insert, Finset.mem_erase] at hi1
              rcases hi1 with h1 | ⟨_, h2⟩
              · exact absurd h1 hiy
              · exact h2
            have hπ₁i : π₁ i.castSucc = π i.castSucc := by
              simp [π₁, Equiv.swap_apply_of_ne_of_ne hiy hiz]
            change (π₁ i.castSucc).val ≤ i.val
            rw [hπ₁i]
            exact hle i.castSucc hiS)
      have hmul : Equiv.Perm.sign π = - Equiv.Perm.sign π₁ := by
        have h1 : π = π₁ * Equiv.swap y z := by
          simp [π₁, mul_assoc]
        rw [h1, map_mul, Equiv.Perm.sign_swap hyz, mul_neg, mul_one]
      rw [hmul, Units.val_neg, hsign_eq, hih, hScard]
      have hexp : k + 1 - S.card = (k - S.card) + 1 := by omega
      rw [hexp, pow_succ]
      ring

private lemma exists_step_perm_iff {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) (hsum : ∑ j : Fin n, a j = n) :
    (∃ π : Equiv.Perm (Fin n), ∀ j : Fin n, (π j).val + a j = j.val + 1) ↔
    (∀ s : Fin n, 0 < a s → ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ s), a j = s.val + 1) := by
  classical
  constructor
  · rintro ⟨π, hπ⟩ s hs
    let P : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j ≤ s)
    have hmaps : ∀ j ∈ P, π j ∈ P := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := hπ j
      by_cases hjs : j = s
      · subst hjs; change (π j).val ≤ j.val; omega
      · have hlt : j.val < s.val := lt_of_le_of_ne hj.2 (fun h => hjs (Fin.ext h))
        change (π j).val ≤ s.val; omega
    have himg : P.image π = P := Finset.eq_of_subset_of_card_le
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩; exact hmaps j hj)
      (by rw [Finset.card_image_of_injective _ π.injective])
    have hsum_pi : ∑ j ∈ P, (π j).val = ∑ j ∈ P, j.val := by
      conv_rhs => rw [← himg]
      rw [Finset.sum_image (fun _ _ _ _ h => π.injective h)]
    have hsum_eq : ∑ j ∈ P, ((π j).val + a j) = ∑ j ∈ P, (j.val + 1) :=
      Finset.sum_congr rfl (fun j _ => hπ j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_pi, Finset.sum_const, smul_eq_mul, mul_one] at hsum_eq
    have hPcard : P.card = s.val + 1 := by
      have : P = Finset.univ.image (fun t : Fin (s.val + 1) => (⟨t.val, by omega⟩ : Fin n)) := by
        ext j
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.val, by change j.val ≤ s.val at hj; omega⟩, Fin.ext rfl⟩
        · rintro ⟨t, rfl⟩; change t.val ≤ s.val; omega
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro x y h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    change ∑ j ∈ P, a j = s.val + 1
    omega
  · intro hpref
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 0 < a j)
    have hlastS : (⟨n - 1, by omega⟩ : Fin n) ∈ S := by
      by_contra hnot
      have hnot' : (⟨n - 1, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => 0 < a j) := hnot
      rw [Finset.mem_filter] at hnot'
      by_cases hSe : S = ∅
      · have hall0 : ∀ j : Fin n, a j = 0 := by
          intro j
          by_contra hne
          have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne⟩
          rw [hSe] at this
          exact Finset.notMem_empty j this
        have : ∑ j : Fin n, a j = 0 := Finset.sum_eq_zero (fun j _ => hall0 j)
        omega
      · obtain ⟨smax, hsmax_mem, hsmax_ge⟩ := Finset.exists_max_image S id (Finset.nonempty_iff_ne_empty.mpr hSe)
        have hsum_le : ∑ j : Fin n, a j = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ smax), a j := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)
          by_contra hne
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne⟩
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsmax_ge j hjS⟩)
        have hsmax_pos : 0 < a smax := (Finset.mem_filter.mp hsmax_mem).2
        have h1 := hpref smax hsmax_pos
        have hne_last : smax ≠ ⟨n - 1, by omega⟩ := fun h => hnot (h ▸ hsmax_mem)
        have hlt_last : smax.val < n - 1 := by
          have := smax.isLt
          have : smax.val ≠ n - 1 := fun h => hne_last (Fin.ext h)
          omega
        omega
    have hlt_val : ∀ j : Fin n, j.val + 1 - a j < n := by
      intro j
      by_cases hj : 0 < a j
      · have := j.isLt; omega
      · have ha0 : a j = 0 := by omega
        have hne : j ≠ ⟨n - 1, by omega⟩ := fun h => by
          have := (Finset.mem_filter.mp hlastS).2
          rw [← h] at this; omega
        have := j.isLt
        have : j.val ≠ n - 1 := fun h => hne (Fin.ext h)
        omega
    have hval_S : ∀ j : Fin n, 0 < a j →
        j.val + 1 - a j = ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < j), a t := by
      intro j hj
      have h1 := hpref j hj
      have hsplit : Finset.univ.filter (fun t : Fin n => t ≤ j) =
          insert j (Finset.univ.filter (fun t : Fin n => t < j)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      rw [hsplit, Finset.sum_insert (by simp)] at h1
      omega
    let f : Fin n → Fin n := fun j => ⟨j.val + 1 - a j, hlt_val j⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
        · rfl
        · exact (this hij.symm hgt).symm
      have hveq : i.val + 1 - a i = j.val + 1 - a j := congrArg Fin.val hij
      exfalso
      by_cases hj : 0 < a j
      · rw [hval_S j hj] at hveq
        by_cases hi : 0 < a i
        · rw [hval_S i hi] at hveq
          have hsub : insert i (Finset.univ.filter (fun t : Fin n => t < i)) ⊆
              Finset.univ.filter (fun t : Fin n => t < j) := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            rcases ht with rfl | hti
            · exact hlt
            · exact hti.trans hlt
          have hsum_le := Finset.sum_le_sum_of_subset (f := a) hsub
          rw [Finset.sum_insert (by simp)] at hsum_le
          omega
        · have hai : a i = 0 := by omega
          rw [hai, Nat.sub_zero] at hveq
          let T := S.filter (fun s : Fin n => s < j)
          have hTne : T.Nonempty := by
            by_contra hTe
            rw [Finset.not_nonempty_iff_eq_empty] at hTe
            have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < j), a t = 0 := by
              refine Finset.sum_eq_zero (fun t ht => ?_)
              by_contra hne
              have : t ∈ T := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ t, Nat.pos_of_ne_zero hne⟩,
                 (Finset.mem_filter.mp ht).2⟩
              rw [hTe] at this
              exact Finset.notMem_empty t this
            omega
          obtain ⟨smax, hsmax_mem, hsmax_ge⟩ := Finset.exists_max_image T id hTne
          have hsmax_S : 0 < a smax := (Finset.mem_filter.mp (Finset.mem_filter.mp hsmax_mem).1).2
          have hsum_eq : ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < j), a t =
              ∑ t ∈ Finset.univ.filter (fun t : Fin n => t ≤ smax), a t := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro t ht
              rw [Finset.mem_filter] at ht ⊢
              exact ⟨Finset.mem_univ t, lt_of_le_of_lt ht.2 (Finset.mem_filter.mp hsmax_mem).2⟩
            · intro t ht htnot
              by_contra hne
              have htT : t ∈ T := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ t, Nat.pos_of_ne_zero hne⟩,
                 (Finset.mem_filter.mp ht).2⟩
              exact htnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hsmax_ge t htT⟩)
          rw [hsum_eq, hpref smax hsmax_S] at hveq
          have his : i = smax := Fin.ext (by omega)
          rw [his] at hi
          exact hi hsmax_S
      · have haj : a j = 0 := by omega
        rw [haj, Nat.sub_zero] at hveq
        have : i.val < j.val := hlt
        omega
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun j => ?_⟩
    change (j.val + 1 - a j) + a j = j.val + 1
    by_cases hj : 0 < a j
    · have h1 := hpref j hj
      have hjmem : j ∈ Finset.univ.filter (fun t : Fin n => t ≤ j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_refl j⟩
      have hale : a j ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n => t ≤ j), a t :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hjmem
      omega
    · omega

private lemma sum_surj_sign :
    ∀ m : ℕ,
      ∑ r ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ r * ((Finset.univ.filter (fun q : Fin m → Fin r => Function.Surjective q)).card : ℤ) =
      (-1 : ℤ) ^ m := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst hm
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
      have hcard : (Finset.univ.filter (fun q : Fin 0 → Fin 0 => Function.Surjective q)).card = 1 := by
        have : Finset.univ.filter (fun q : Fin 0 → Fin 0 => Function.Surjective q) = {Fin.elim0} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro _; funext x; exact Fin.elim0 x
          · rintro rfl y; exact Fin.elim0 y
        rw [this, Finset.card_singleton]
      rw [hcard]; norm_num
    · have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm
      have h0 : (Finset.univ.filter (fun q : Fin m → Fin 0 => Function.Surjective q)).card = 0 := by
        rw [Finset.card_eq_zero]
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro _
        exact Fin.elim0 (q ⟨0, hmpos⟩)
      have hsplit : ∑ r ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ r * ((Finset.univ.filter (fun q : Fin m → Fin r => Function.Surjective q)).card : ℤ) =
          ∑ r ∈ Finset.range m,
            (-1 : ℤ) ^ (r + 1) * ((Finset.univ.filter (fun q : Fin m → Fin (r + 1) => Function.Surjective q)).card : ℤ) := by
        rw [Finset.sum_range_succ', h0, Nat.cast_zero, mul_zero, add_zero]
      rw [hsplit]
      have hfiber : ∀ r : ℕ,
          ((Finset.univ.filter (fun q : Fin m → Fin (r + 1) => Function.Surjective q)).card : ℤ) =
          ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
            ((Finset.univ.filter (fun q : Fin (m - B.card) → Fin r => Function.Surjective q)).card : ℤ) := by
        intro r
        rw [← Nat.cast_sum]
        congr 1
        let Q := Finset.univ.filter (fun q : Fin m → Fin (r + 1) => Function.Surjective q)
        have hpart : Q.card = ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
            (Q.filter (fun q => Finset.univ.filter (fun t => q t = 0) = B)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext q
            simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ,
              and_true, Finset.mem_filter]
            constructor
            · intro hq
              have hsurj := (Finset.mem_filter.mp hq).2
              obtain ⟨t0, ht0⟩ := hsurj 0
              refine ⟨Finset.univ.filter (fun t => q t = 0), ?_, hq, rfl⟩
              intro hemp
              have : t0 ∈ Finset.univ.filter (fun t => q t = 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ t0, ht0⟩
              rw [hemp] at this
              exact Finset.notMem_empty t0 this
            · rintro ⟨_, _, hq, _⟩; exact hq
          · intro B₁ _ B₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro q h1 h2
            rw [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        rw [hpart]
        refine Finset.sum_congr rfl (fun B hB => ?_)
        have hcard_compl : Fintype.card {t : Fin m // t ∉ B} = m - B.card := by
          rw [Fintype.card_of_subtype (Finset.univ \ B) (by simp)]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
        let e : {t : Fin m // t ∉ B} ≃ Fin (m - B.card) := Fintype.equivFinOfCardEq hcard_compl
        have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1
        symm
        refine Finset.card_bij
          (fun (q' : Fin (m - B.card) → Fin r) _ => fun t : Fin m =>
            if ht : t ∈ B then 0 else (q' (e ⟨t, ht⟩)).succ)
          ?_ ?_ ?_
        · intro q' hq'
          rw [Finset.mem_filter] at hq' ⊢
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro y
            refine Fin.cases ?_ (fun y' => ?_) y
            · obtain ⟨t0, ht0⟩ := hBne
              exact ⟨t0, by simp [ht0]⟩
            · obtain ⟨i, hi⟩ := hq'.2 y'
              refine ⟨(e.symm i).val, ?_⟩
              simp [(e.symm i).property, hi]
          · ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with ht
            · simp [ht]
            · simp [ht]
        · intro q₁ _ q₂ _ heq
          funext i
          have h := congrFun heq (e.symm i).val
          simp only [(e.symm i).property, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] at h
          exact Fin.succ_injective _ h
        · intro q hq
          have hq_mem := Finset.mem_filter.mp hq
          have hsurj := (Finset.mem_filter.mp hq_mem.1).2
          have hq_eq : Finset.univ.filter (fun t => q t = 0) = B := hq_mem.2
          have hne0 : ∀ i : Fin (m - B.card), q (e.symm i).val ≠ 0 := by
            intro i h0'
            have hmem : (e.symm i).val ∈ Finset.univ.filter (fun t => q t = 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩
            rw [hq_eq] at hmem
            exact (e.symm i).property hmem
          let q' : Fin (m - B.card) → Fin r := fun i => (q (e.symm i).val).pred (hne0 i)
          refine ⟨q', ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ q', ?_⟩
            intro y
            obtain ⟨t, ht⟩ := hsurj y.succ
            have htnotB : t ∉ B := by
              intro htB
              have hmem : t ∈ Finset.univ.filter (fun s => q s = 0) := by rwa [hq_eq]
              have h0' := (Finset.mem_filter.mp hmem).2
              rw [ht] at h0'
              exact Fin.succ_ne_zero y h0'
            refine ⟨e ⟨t, htnotB⟩, ?_⟩
            apply Fin.succ_injective
            dsimp only [q']
            rw [Fin.succ_pred]
            simp only [Equiv.symm_apply_apply]
            exact ht
          · funext t
            by_cases htB : t ∈ B
            · rw [dif_pos htB]
              have hmem : t ∈ Finset.univ.filter (fun s => q s = 0) := by rwa [hq_eq]
              exact (Finset.mem_filter.mp hmem).2.symm
            · rw [dif_neg htB]
              dsimp only [q']
              rw [Fin.succ_pred]
              simp only [Equiv.symm_apply_apply]
      simp_rw [hfiber, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hB_eval : ∀ B ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
          ∑ r ∈ Finset.range m,
            (-1 : ℤ) ^ (r + 1) * ((Finset.univ.filter (fun q : Fin (m - B.card) → Fin r => Function.Surjective q)).card : ℤ) =
          - ((-1 : ℤ) ^ (m - B.card)) := by
        intro B hB
        have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1
        have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
        have hBle : B.card ≤ m := by
          have := Finset.card_le_univ B; rwa [Fintype.card_fin] at this
        have hsub : Finset.range (m - B.card + 1) ⊆ Finset.range m :=
          Finset.range_mono (by omega)
        have hshrink : ∑ r ∈ Finset.range m,
            (-1 : ℤ) ^ (r + 1) * ((Finset.univ.filter (fun q : Fin (m - B.card) → Fin r => Function.Surjective q)).card : ℤ) =
            ∑ r ∈ Finset.range (m - B.card + 1),
              (-1 : ℤ) ^ (r + 1) * ((Finset.univ.filter (fun q : Fin (m - B.card) → Fin r => Function.Surjective q)).card : ℤ) := by
          symm
          refine Finset.sum_subset hsub (fun r _ hr => ?_)
          have hrgt : m - B.card < r := by
            simp only [Finset.mem_range] at hr; omega
          have hzero : (Finset.univ.filter (fun q : Fin (m - B.card) → Fin r => Function.Surjective q)).card = 0 := by
            rw [Finset.card_eq_zero]
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hsurj
            have hle := Fintype.card_le_of_surjective q hsurj
            simp only [Fintype.card_fin] at hle
            omega
          rw [hzero, Nat.cast_zero, mul_zero]
        rw [hshrink]
        have hpull : ∀ r : ℕ,
            (-1 : ℤ) ^ (r + 1) * ((Finset.univ.filter (fun q : Fin (m - B.card) → Fin r => Function.Surjective q)).card : ℤ) =
            - ((-1 : ℤ) ^ r * ((Finset.univ.filter (fun q : Fin (m - B.card) → Fin r => Function.Surjective q)).card : ℤ)) := by
          intro r; rw [pow_succ]; ring
        simp_rw [hpull, Finset.sum_neg_distrib]
        rw [ih (m - B.card) (by omega)]
      rw [Finset.sum_congr rfl hB_eval, Finset.sum_neg_distrib]
      have htot : ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset, (-1 : ℤ) ^ (m - B.card) = 0 := by
        have h1 : ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset, (-1 : ℤ) ^ (m - B.card) =
            ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset, (1 : ℤ) ^ B.card * (-1 : ℤ) ^ (m - B.card) := by
          refine Finset.sum_congr rfl (fun _ _ => by simp)
        rw [h1]
        have hbin : ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset,
            (1 : ℤ) ^ B.card * (-1 : ℤ) ^ (m - B.card) = ((1 : ℤ) + (-1 : ℤ)) ^ m := by
          rw [add_pow]
          have hpart : ∀ k ∈ Finset.range (m + 1),
              (1 : ℤ) ^ k * (-1 : ℤ) ^ (m - k) * (m.choose k : ℤ) =
              ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (1 : ℤ) ^ B.card * (-1 : ℤ) ^ (m - B.card) := by
            intro k _
            rw [Finset.sum_congr rfl (fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2])]
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul, mul_comm]
          rw [Finset.sum_congr rfl hpart]
          symm
          rw [← Finset.sum_biUnion]
          · congr 1
            ext B
            simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
              Finset.mem_powersetCard, true_and]
            exact ⟨fun _ => trivial,
              fun _ => ⟨B.card, by have := Finset.card_le_univ B; rw [Fintype.card_fin] at this; omega, rfl⟩⟩
          · intro k₁ _ k₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro B h1 h2
            exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
        rw [hbin]
        simp [hm]
      have her := Finset.add_sum_erase (Finset.univ : Finset (Fin m)).powerset
        (fun B => (-1 : ℤ) ^ (m - B.card)) (Finset.empty_mem_powerset _)
      simp only [Finset.card_empty, Nat.sub_zero] at her
      omega

private lemma chi_sign_eq {n : ℕ} (hn : 1 ≤ n) (la ν : Nat.Partition n)
    (hla : ∀ p ∈ la.parts, p = 1) :
    chi la ν = (-1 : ℤ) ^ (n - ν.parts.card) := by
  classical
  unfold chi
  obtain ⟨l, hl⟩ := Quotient.exists_rep ν.parts
  have hparts : ν.parts = (l : Multiset ℕ) := hl.symm
  have hl_sum : l.sum = n := by
    have := ν.parts_sum
    rwa [hparts, Multiset.sum_coe] at this
  have hl_pos : ∀ r ∈ l, 0 < r := fun r hr => ν.parts_pos (by rw [hparts]; exact Multiset.mem_coe.mpr hr)
  have hcard : ν.parts.card = l.length := by rw [hparts, Multiset.coe_card]
  have hprod : (ν.parts.map (powerSum n)).prod = (l.map (powerSum n)).prod := by
    rw [hparts, Multiset.map_coe, Multiset.prod_coe]
  rw [hprod, hcard, coeff_vandermonde_mul_powerSum]
  have hla_parts : la.parts = Multiset.replicate n 1 := by
    have h1 : la.parts = Multiset.replicate la.parts.card 1 :=
      Multiset.eq_replicate_card.mpr hla
    have h2 : la.parts.card = n := by
      have hs := la.parts_sum
      rw [h1, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      exact hs
    rw [h1, h2]
  have hkey : key la = List.replicate n 1 := by
    unfold key
    rw [hla_parts]
    have hsort : (Multiset.replicate n 1).sort (· ≤ ·) = List.replicate n 1 := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx => ?_⟩
      have : x ∈ Multiset.replicate n 1 := (Multiset.mem_sort _).mp hx
      exact (Multiset.mem_replicate.mp this).2
    rw [hsort, List.reverse_replicate]
  have hE : ∀ i : Fin n, shiftedExp la i = i.rev.val + 1 := by
    intro i
    change (key la).getD i.val 0 + (n - 1 - i.val) = i.rev.val + 1
    rw [hkey]
    have hget : (List.replicate n 1).getD i.val 0 = 1 := by
      simp [List.getD_eq_getElem?_getD, i.isLt]
    rw [hget, Fin.val_rev]
    have := i.isLt
    omega
  have hrev2 : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin l.length → Fin n,
      (∑ σ : Equiv.Perm (Fin n),
        if (∀ i : Fin n, (σ.symm i).rev.val +
            (∑ t ∈ Finset.univ.filter (fun t : Fin l.length => f t = i), l.get t) = shiftedExp la i)
        then (Equiv.Perm.sign σ : ℤ) else 0) =
      (if (∀ s ∈ Finset.univ.image (fun t : Fin l.length => (f t).rev),
            ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => (f t).rev ≤ s), l.get t = s.val + 1)
       then (-1 : ℤ) ^ (n - (Finset.univ.image (fun t : Fin l.length => (f t).rev)).card)
       else 0) := by
    intro f
    let g : Fin l.length → Fin n := fun t => (f t).rev
    let a_f : Fin n → ℕ := fun j => ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => g t = j), l.get t
    have ha_sum : ∑ j : Fin n, a_f j = n := by
      dsimp only [a_f]
      rw [Finset.sum_fiberwise_of_maps_to (fun t _ => Finset.mem_univ (g t))]
      rw [list_sum_eq_fin_sum, hl_sum]
    have hcond_eq : ∀ σ : Equiv.Perm (Fin n),
        (∀ i : Fin n, (σ.symm i).rev.val +
            (∑ t ∈ Finset.univ.filter (fun t : Fin l.length => f t = i), l.get t) = shiftedExp la i) ↔
        (∀ j : Fin n, (((Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹ * (Fin.revPerm : Equiv.Perm (Fin n))) j).val + a_f j = j.val + 1) := by
      intro σ
      constructor
      · intro h j
        have hj := h j.rev
        rw [hE j.rev, Fin.rev_rev] at hj
        have hfilt : Finset.univ.filter (fun t : Fin l.length => f t = j.rev) =
            Finset.univ.filter (fun t : Fin l.length => g t = j) := by
          ext t; simp [g, Fin.rev_eq_iff]
        rw [hfilt] at hj
        simpa [Equiv.Perm.mul_apply, Fin.revPerm_apply, a_f] using hj
      · intro h i
        have hi := h i.rev
        rw [hE i]
        have hfilt : Finset.univ.filter (fun t : Fin l.length => f t = i) =
            Finset.univ.filter (fun t : Fin l.length => g t = i.rev) := by
          ext t; simp [g, Fin.rev_eq_iff]
        rw [hfilt]
        simpa [Equiv.Perm.mul_apply, Fin.revPerm_apply, a_f] using hi
    have hpref_iff : (∀ s ∈ Finset.univ.image g,
          ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => g t ≤ s), l.get t = s.val + 1) ↔
        (∀ s : Fin n, 0 < a_f s →
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ s), a_f j = s.val + 1) := by
      have ha_pos_iff : ∀ s : Fin n, 0 < a_f s ↔ s ∈ Finset.univ.image g := by
        intro s
        constructor
        · intro hpos
          obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
          exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, (Finset.mem_filter.mp ht).2⟩
        · intro hs
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
          exact lt_of_lt_of_le (hl_pos (l.get t) (List.get_mem l t))
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩))
      have hsum_pref : ∀ s : Fin n,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ s), a_f j =
          ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => g t ≤ s), l.get t := by
        intro s
        dsimp only [a_f]
        have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ s),
            Finset.univ.filter (fun t : Fin l.length => g t = j) =
            (Finset.univ.filter (fun t : Fin l.length => g t ≤ s)).filter (fun t => g t = j) := by
          intro j hj
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨fun h => ⟨h ▸ hj, h⟩, And.right⟩
        rw [Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
        exact Finset.sum_fiberwise_of_maps_to (g := g) (fun t ht =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩) (fun t => l.get t)
      constructor
      · intro h s hs
        rw [hsum_pref s]
        exact h s ((ha_pos_iff s).mp hs)
      · intro h s hs
        rw [← hsum_pref s]
        exact h s ((ha_pos_iff s).mpr hs)
    by_cases hgood : ∀ s ∈ Finset.univ.image g,
        ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => g t ≤ s), l.get t = s.val + 1
    · rw [if_pos hgood]
      obtain ⟨π, hπ⟩ := (exists_step_perm_iff hn a_f ha_sum).mpr (hpref_iff.mp hgood)
      let σ₀ : Equiv.Perm (Fin n) := ((Fin.revPerm : Equiv.Perm (Fin n)) * π * (Fin.revPerm : Equiv.Perm (Fin n)))⁻¹
      have hσ₀_cond : ∀ j : Fin n, (((Fin.revPerm : Equiv.Perm (Fin n)) * σ₀⁻¹ * (Fin.revPerm : Equiv.Perm (Fin n))) j).val + a_f j = j.val + 1 := by
        intro j
        have heq : Fin.revPerm * σ₀⁻¹ * Fin.revPerm = π := by
          dsimp only [σ₀]
          rw [inv_inv]
          calc Fin.revPerm * (Fin.revPerm * π * Fin.revPerm) * Fin.revPerm
              = (Fin.revPerm * Fin.revPerm) * π * (Fin.revPerm * Fin.revPerm) := by group
            _ = π := by rw [hrev2, one_mul, mul_one]
        rw [heq]
        exact hπ j
      rw [Finset.sum_eq_single σ₀]
      · rw [if_pos ((hcond_eq σ₀).mpr hσ₀_cond)]
        have hsign_eq : Equiv.Perm.sign σ₀ = Equiv.Perm.sign π := by
          dsimp only [σ₀]
          rw [map_inv, map_mul, map_mul]
          have : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) *
              Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by
            rw [← map_mul, hrev2, map_one]
          rw [mul_comm (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))), mul_assoc, this, mul_one]
          exact Int.units_inv_eq_self _
        rw [hsign_eq]
        refine sign_of_step_perm n (Finset.univ.image g) π ?_ ?_
        · intro j hj
          have ha0 : a_f j = 0 := by
            refine Finset.sum_eq_zero (fun t ht => ?_)
            exfalso
            exact hj (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, (Finset.mem_filter.mp ht).2⟩)
          have := hπ j
          omega
        · intro j hj
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
          have hapos : 0 < a_f (g t) := lt_of_lt_of_le (hl_pos (l.get t) (List.get_mem l t))
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩))
          have := hπ (g t)
          change (π (g t)).val ≤ (g t).val
          omega
      · intro σ _ hσne
        rw [if_neg]
        intro hσ
        apply hσne
        have hσ' := (hcond_eq σ).mp hσ
        have hπ_eq : Fin.revPerm * σ⁻¹ * Fin.revPerm = π := by
          ext j
          have h1 := hσ' j
          have h2 := hπ j
          omega
        have hinv : σ⁻¹ = Fin.revPerm * π * Fin.revPerm := by
          calc σ⁻¹ = (Fin.revPerm * Fin.revPerm) * σ⁻¹ * (Fin.revPerm * Fin.revPerm) := by
                rw [hrev2, one_mul, mul_one]
            _ = Fin.revPerm * (Fin.revPerm * σ⁻¹ * Fin.revPerm) * Fin.revPerm := by group
            _ = Fin.revPerm * π * Fin.revPerm := by rw [hπ_eq]
        calc σ = (σ⁻¹)⁻¹ := (inv_inv σ).symm
          _ = σ₀ := by rw [hinv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hgood]
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      rw [if_neg]
      intro hσ
      apply hgood
      exact hpref_iff.mpr ((exists_step_perm_iff hn a_f ha_sum).mp
        ⟨Fin.revPerm * σ⁻¹ * Fin.revPerm, (hcond_eq σ).mp hσ⟩)
  simp_rw [hinner]
  have hrev_sum : (∑ f : Fin l.length → Fin n,
      if (∀ s ∈ Finset.univ.image (fun t : Fin l.length => (f t).rev),
            ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => (f t).rev ≤ s), l.get t = s.val + 1)
      then (-1 : ℤ) ^ (n - (Finset.univ.image (fun t : Fin l.length => (f t).rev)).card)
      else 0) =
      ∑ g : Fin l.length → Fin n,
        if (∀ s ∈ Finset.univ.image g,
              ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => g t ≤ s), l.get t = s.val + 1)
        then (-1 : ℤ) ^ (n - (Finset.univ.image g).card)
        else 0 := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) Fin.revPerm) _ _ (fun f => by rfl)
  rw [hrev_sum]
  let valid := Finset.univ.filter (fun g : Fin l.length → Fin n =>
    ∀ s ∈ Finset.univ.image g, ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => g t ≤ s), l.get t = s.val + 1)
  rw [← Finset.sum_filter]
  have hpart : ∑ g ∈ valid, (-1 : ℤ) ^ (n - (Finset.univ.image g).card) =
      ∑ r ∈ Finset.range (l.length + 1),
        (-1 : ℤ) ^ (n - r) * ((valid.filter (fun g => (Finset.univ.image g).card = r)).card : ℤ) := by
    have h1 : ∀ r ∈ Finset.range (l.length + 1),
        (-1 : ℤ) ^ (n - r) * ((valid.filter (fun g => (Finset.univ.image g).card = r)).card : ℤ) =
        ∑ g ∈ valid.filter (fun g => (Finset.univ.image g).card = r), (-1 : ℤ) ^ (n - (Finset.univ.image g).card) := by
      intro r _
      rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2])]
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl h1]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hg
        have hle : (Finset.univ.image g).card ≤ l.length := by
          calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (Fin l.length)).card := Finset.card_image_le
            _ = l.length := Finset.card_fin _
        exact ⟨(Finset.univ.image g).card, by omega, hg, rfl⟩
      · rintro ⟨_, _, hg, _⟩; exact hg
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  have hbij_r : ∀ r ∈ Finset.range (l.length + 1),
      (valid.filter (fun g => (Finset.univ.image g).card = r)).card =
      (Finset.univ.filter (fun q : Fin l.length → Fin r => Function.Surjective q)).card := by
    intro r _
    refine Finset.card_bij
      (fun g hg => fun t : Fin l.length =>
        let e : Fin r ≃o (Finset.univ.image g) := (Finset.univ.image g).orderIsoOfFin (Finset.mem_filter.mp hg).2
        e.symm ⟨g t, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩)
      ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro u
      let e : Fin r ≃o (Finset.univ.image g) := (Finset.univ.image g).orderIsoOfFin (Finset.mem_filter.mp hg).2
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (e u).property
      refine ⟨t, ?_⟩
      have : (⟨g t, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩ : Finset.univ.image g) = e u :=
        Subtype.ext ht
      change e.symm ⟨g t, _⟩ = u
      rw [this, e.symm_apply_apply]
    · intro g₁ hg₁ g₂ hg₂ heq
      have hv₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).2
      have hv₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₂).1).2
      let e₁ : Fin r ≃o (Finset.univ.image g₁) := (Finset.univ.image g₁).orderIsoOfFin (Finset.mem_filter.mp hg₁).2
      let e₂ : Fin r ≃o (Finset.univ.image g₂) := (Finset.univ.image g₂).orderIsoOfFin (Finset.mem_filter.mp hg₂).2
      have hord : ∀ s t : Fin l.length, g₁ t ≤ g₁ s ↔ g₂ t ≤ g₂ s := by
        intro s t
        have ht₁ : g₁ t ∈ Finset.univ.image g₁ := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
        have hs₁ : g₁ s ∈ Finset.univ.image g₁ := Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
        have ht₂ : g₂ t ∈ Finset.univ.image g₂ := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
        have hs₂ : g₂ s ∈ Finset.univ.image g₂ := Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
        have h1 : g₁ t ≤ g₁ s ↔ e₁.symm ⟨g₁ t, ht₁⟩ ≤ e₁.symm ⟨g₁ s, hs₁⟩ := by
          change (⟨g₁ t, ht₁⟩ : Finset.univ.image g₁) ≤ ⟨g₁ s, hs₁⟩ ↔ _
          exact e₁.symm.le_iff_le.symm
        have h2 : g₂ t ≤ g₂ s ↔ e₂.symm ⟨g₂ t, ht₂⟩ ≤ e₂.symm ⟨g₂ s, hs₂⟩ := by
          change (⟨g₂ t, ht₂⟩ : Finset.univ.image g₂) ≤ ⟨g₂ s, hs₂⟩ ↔ _
          exact e₂.symm.le_iff_le.symm
        have hqt : e₁.symm ⟨g₁ t, ht₁⟩ = e₂.symm ⟨g₂ t, ht₂⟩ := congrFun heq t
        have hqs : e₁.symm ⟨g₁ s, hs₁⟩ = e₂.symm ⟨g₂ s, hs₂⟩ := congrFun heq s
        rw [h1, h2, hqt, hqs]
      funext s
      have h1 := hv₁ (g₁ s) (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
      have h2 := hv₂ (g₂ s) (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
      have hfilt : Finset.univ.filter (fun t : Fin l.length => g₁ t ≤ g₁ s) =
          Finset.univ.filter (fun t : Fin l.length => g₂ t ≤ g₂ s) := by
        ext t; simp [hord s t]
      rw [hfilt] at h1
      exact Fin.ext (by omega)
    · intro q hq
      have hqsurj := (Finset.mem_filter.mp hq).2
      let val : Fin r → ℕ := fun u =>
        (∑ t ∈ Finset.univ.filter (fun t : Fin l.length => q t ≤ u), l.get t) - 1
      have hval_pos : ∀ u : Fin r, 1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => q t ≤ u), l.get t := by
        intro u
        obtain ⟨t, ht⟩ := hqsurj u
        exact le_trans (hl_pos (l.get t) (List.get_mem l t))
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_of_eq ht⟩))
      have hval_le : ∀ u : Fin r, ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => q t ≤ u), l.get t ≤ n := by
        intro u
        calc ∑ t ∈ Finset.univ.filter (fun t : Fin l.length => q t ≤ u), l.get t
            ≤ ∑ t : Fin l.length, l.get t := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = l.sum := list_sum_eq_fin_sum l
          _ = n := hl_sum
      have hval_lt : ∀ u : Fin r, val u < n := fun u => by
        dsimp only [val]; have := hval_pos u; have := hval_le u; omega
      have hval_mono : StrictMono (fun u : Fin r => (⟨val u, hval_lt u⟩ : Fin n)) := by
        intro u₁ u₂ hu
        obtain ⟨t₂, ht₂⟩ := hqsurj u₂
        have hsub : insert t₂ (Finset.univ.filter (fun t : Fin l.length => q t ≤ u₁)) ⊆
            Finset.univ.filter (fun t : Fin l.length => q t ≤ u₂) := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rcases ht with rfl | ht1
          · exact le_of_eq ht₂
          · exact ht1.trans (le_of_lt hu)
        have ht₂_not : t₂ ∉ Finset.univ.filter (fun t : Fin l.length => q t ≤ u₁) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht₂]
          exact not_le_of_gt hu
        have hle := Finset.sum_le_sum_of_subset (f := fun t => l.get t) hsub
        rw [Finset.sum_insert ht₂_not] at hle
        have hpos2 := hl_pos (l.get t₂) (List.get_mem l t₂)
        have hp1 := hval_pos u₁
        change val u₁ < val u₂
        dsimp only [val]
        omega
      let g : Fin l.length → Fin n := fun t => ⟨val (q t), hval_lt (q t)⟩
      have himg_eq : Finset.univ.image g = Finset.univ.image (fun u : Fin r => (⟨val u, hval_lt u⟩ : Fin n)) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨q t, rfl⟩
        · rintro ⟨u, rfl⟩; obtain ⟨t, ht⟩ := hqsurj u; exact ⟨t, by rw [ht]⟩
      have himg_card : (Finset.univ.image g).card = r := by
        rw [himg_eq, Finset.card_image_of_injective _ hval_mono.injective, Finset.card_fin]
      refine ⟨g, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩, himg_card⟩
        intro s hs
        rw [himg_eq, Finset.mem_image] at hs
        obtain ⟨u, _, rfl⟩ := hs
        have hfilt : Finset.univ.filter (fun t : Fin l.length => g t ≤ ⟨val u, hval_lt u⟩) =
            Finset.univ.filter (fun t : Fin l.length => q t ≤ u) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
          exact hval_mono.le_iff_le
        rw [hfilt]
        have := hval_pos u
        dsimp only [val]
        omega
      · funext t
        let e : Fin r ≃o (Finset.univ.image g) := (Finset.univ.image g).orderIsoOfFin himg_card
        let e' : Fin r ≃o (Finset.univ.image g) :=
          { toEquiv := Equiv.ofBijective
              (fun u : Fin r => (⟨⟨val u, hval_lt u⟩, by rw [himg_eq]; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩ : Finset.univ.image g))
              ⟨fun u₁ u₂ h => hval_mono.injective (Subtype.ext_iff.mp h),
               fun ⟨x, hx⟩ => by
                 rw [himg_eq, Finset.mem_image] at hx
                 obtain ⟨u, _, rfl⟩ := hx
                 exact ⟨u, rfl⟩⟩
            map_rel_iff' := fun {u₁ u₂} => hval_mono.le_iff_le }
        have hee' : e = e' := Subsingleton.elim e e'
        change e.symm ⟨g t, _⟩ = q t
        rw [hee']
        exact e'.symm_apply_apply (q t)
  have hle_n : l.length ≤ n := by
    calc l.length = ∑ _t : Fin l.length, 1 := by simp
      _ ≤ ∑ t : Fin l.length, l.get t := Finset.sum_le_sum (fun t _ => hl_pos (l.get t) (List.get_mem l t))
      _ = l.sum := list_sum_eq_fin_sum l
      _ = n := hl_sum
  have hpow : ∀ r ∈ Finset.range (l.length + 1),
      (-1 : ℤ) ^ (n - r) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ r := by
    intro r hr
    have hrle : r ≤ n := by simp only [Finset.mem_range] at hr; omega
    have h1 : (-1 : ℤ) ^ (n - r) * (-1 : ℤ) ^ r = (-1 : ℤ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hrle]
    have h2 : (-1 : ℤ) ^ r * (-1 : ℤ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℤ) ^ (n - r) = (-1 : ℤ) ^ (n - r) * ((-1 : ℤ) ^ r * (-1 : ℤ) ^ r) := by rw [h2, mul_one]
      _ = ((-1 : ℤ) ^ (n - r) * (-1 : ℤ) ^ r) * (-1 : ℤ) ^ r := by ring
      _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ r := by rw [h1]
  have hrew : ∑ r ∈ Finset.range (l.length + 1),
      (-1 : ℤ) ^ (n - r) * ((valid.filter (fun g => (Finset.univ.image g).card = r)).card : ℤ) =
      (-1 : ℤ) ^ n * ∑ r ∈ Finset.range (l.length + 1),
        (-1 : ℤ) ^ r * ((Finset.univ.filter (fun q : Fin l.length → Fin r => Function.Surjective q)).card : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [hbij_r r hr, hpow r hr, mul_assoc]
  rw [hrew, sum_surj_sign l.length]
  exact (hpow l.length (Finset.mem_range.mpr (Nat.lt_succ_self _))).symm

private lemma case_n_le_2 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) (la μ : Nat.Partition n) :
    0 ≤ partialRowSum la μ := by
  classical
  by_cases h1 : n = 1
  · subst h1
    have hla : la = Nat.Partition.indiscrete 1 := Subsingleton.elim _ _
    rw [hla]
    unfold partialRowSum
    refine Finset.sum_nonneg (fun ν _ => ?_)
    rw [chi_indiscrete_eq_one (by omega) ν]
    norm_num
  · have h2 : n = 2 := by omega
    subst h2
    by_cases hla : la = Nat.Partition.indiscrete 2
    · rw [hla]
      unfold partialRowSum
      refine Finset.sum_nonneg (fun ν _ => ?_)
      rw [chi_indiscrete_eq_one (by omega) ν]
      norm_num
    · have hla_sign : ∀ p ∈ la.parts, p = 1 := by
        intro p hp
        have hp_pos : 0 < p := la.parts_pos hp
        have hp_le : p ≤ 2 := la.le_of_mem_parts hp
        by_contra hp1
        have hp2 : p = 2 := by omega
        subst hp2
        apply hla
        ext
        rw [Nat.Partition.indiscrete_parts (by omega)]
        have hcons := Multiset.cons_erase hp
        have her : (la.parts.erase 2).sum = 0 := by
          have := congrArg Multiset.sum hcons
          rw [Multiset.sum_cons, la.parts_sum] at this
          omega
        have her0 : la.parts.erase 2 = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro q hq
          have hqpos := la.parts_pos (Multiset.erase_subset 2 la.parts hq)
          have hqle := Multiset.le_sum_of_mem hq
          omega
        rw [← hcons, her0]
        rfl
      unfold partialRowSum
      have hchi : ∀ ν : Nat.Partition 2, chi la ν = (-1 : ℤ) ^ (2 - ν.parts.card) :=
        fun ν => chi_sign_eq (by omega) la ν hla_sign
      simp_rw [hchi]
      let p2 : Nat.Partition 2 := Nat.Partition.indiscrete 2
      let p11 : Nat.Partition 2 := ⟨Multiset.replicate 2 1,
        by intro i hi; rw [(Multiset.mem_replicate.mp hi).2]; omega, by simp⟩
      have hall : ∀ ν : Nat.Partition 2, ν = p11 ∨ ν = p2 := by
        intro ν
        by_cases h2m : 2 ∈ ν.parts
        · right
          ext
          rw [Nat.Partition.indiscrete_parts (by omega)]
          have hcons := Multiset.cons_erase h2m
          have her : (ν.parts.erase 2).sum = 0 := by
            have := congrArg Multiset.sum hcons
            rw [Multiset.sum_cons, ν.parts_sum] at this
            omega
          have her0 : ν.parts.erase 2 = 0 := by
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro q hq
            have hqpos := ν.parts_pos (Multiset.erase_subset 2 ν.parts hq)
            have hqle := Multiset.le_sum_of_mem hq
            omega
          rw [← hcons, her0]; rfl
        · left
          have hones : ∀ q ∈ ν.parts, q = 1 := by
            intro q hq
            have := ν.parts_pos hq
            have := ν.le_of_mem_parts hq
            by_contra hq1
            exact h2m ((show q = 2 by omega) ▸ hq)
          have hrep := Multiset.eq_replicate_card.mpr hones
          have hcard : ν.parts.card = 2 := by
            have hs := ν.parts_sum
            rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
            exact hs
          exact Nat.Partition.ext (by rw [hrep, hcard])
      have hne : p11 ≠ p2 := by
        intro h
        have := congrArg (fun p : Nat.Partition 2 => p.parts.card) h
        have h1 : p11.parts.card = 2 := by simp [p11]
        have h2 : p2.parts.card = 1 := by simp [p2]
        omega
      have hkey11 : key p11 = [1, 1] := by
        unfold key
        have hsort : (Multiset.replicate 2 1).sort (· ≤ ·) = List.replicate 2 1 := by
          refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx => ?_⟩
          have : x ∈ Multiset.replicate 2 1 := (Multiset.mem_sort _).mp hx
          exact (Multiset.mem_replicate.mp this).2
        change ((Multiset.replicate 2 1).sort (· ≤ ·)).reverse = [1, 1]
        rw [hsort]
        rfl
      have hkey2 : key p2 = [2] := by
        unfold key; rw [Nat.Partition.indiscrete_parts (by omega)]; simp
      have hnot_le : ¬ LexLE p2 p11 := by
        rintro (heq | hlex)
        · exact hne heq.symm
        · rw [hkey2, hkey11] at hlex
          cases hlex with
          | rel h => omega
      have hle12 : LexLE p11 p2 := Or.inr (by rw [hkey11, hkey2]; exact List.Lex.rel (by omega))
      rcases hall μ with rfl | rfl
      · have hfilt : Finset.univ.filter (fun ν : Nat.Partition 2 => LexLE ν p11) = {p11} := by
          ext ν
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rcases hall ν with rfl | rfl
          · exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
          · exact ⟨fun h => absurd h hnot_le, fun h => absurd h.symm hne⟩
        rw [hfilt, Finset.sum_singleton]
        have : p11.parts.card = 2 := by simp [p11]
        rw [this]; norm_num
      · have hfilt : Finset.univ.filter (fun ν : Nat.Partition 2 => LexLE ν p2) = {p11, p2} := by
          ext ν
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rcases hall ν with rfl | rfl
          · exact ⟨fun _ => Or.inl rfl, fun _ => hle12⟩
          · exact ⟨fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩
        rw [hfilt, Finset.sum_pair hne]
        have h1 : p11.parts.card = 2 := by simp [p11]
        have h2 : p2.parts.card = 1 := by simp [p2]
        rw [h1, h2]; norm_num

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_sundaram_partial_row_sums_character_table_symmetric_group.main := by
  intro h1 h2 h3 n hn la μ
  by_cases hn2 : n ≤ 2
  · exact case_n_le_2 hn hn2 la μ
  by_cases htriv : la = Nat.Partition.indiscrete n
  · rw [htriv]
    unfold partialRowSum
    refine Finset.sum_nonneg (fun ν _ => ?_)
    rw [chi_indiscrete_eq_one hn ν]
    norm_num
  by_cases hsign : ∀ p ∈ la.parts, p = 1
  · unfold partialRowSum
    have hchi : ∀ ν : Nat.Partition n, chi la ν = (-1 : ℤ) ^ (n - ν.parts.card) :=
      fun ν => chi_sign_eq hn la ν hsign
    simp_rw [hchi]
    have := h1 n (by omega) μ
    convert this using 2
  · push Not at hsign
    by_cases hn40 : n ≤ 40
    · exact h2 n (by omega) hn40 la μ htriv hsign
    · exact h3 n (by omega) la μ htriv hsign

end OMA.R_sundaram_partial_row_sums_character_table_symmetric_group_R1
