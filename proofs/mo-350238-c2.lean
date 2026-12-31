import OMAStatements.S_mo_350238_c2

namespace OMA_mo_350238_c2

open Polynomial OMA.S_mo_350238_c2

/-! ## Section 1: Permutation signs for the dihedral group on `ZMod n` -/

private lemma charZero_of_rat_alg (L : Type) [Field L] [Algebra ℚ L] : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℚ L).injective

private lemma two_ne_zero_of_rat_alg (L : Type) [Field L] [Algebra ℚ L] : (2 : L) ≠ 0 := by
  have : CharZero L := charZero_of_rat_alg L
  norm_num

private lemma one_ne_neg_one_zmod (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (1 : ZMod n) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_ofNat]
    linear_combination h
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma sign_addRight_one (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = (-1 : ℤˣ) ^ (n - 1) := by
  let r : Equiv.Perm (ZMod n) := Equiv.addRight (1 : ZMod n)
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    intro h1
    have := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this
    have : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  have hsupp : r.support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true, r, Equiv.coe_addRight]
    intro h
    exact h1ne0 (by linear_combination h)
  have hcyc : r.IsCycle := by
    refine ⟨0, ?_, fun y _ => ?_⟩
    · simpa [r] using h1ne0
    · refine ⟨(y.val : ℤ), ?_⟩
      rw [zpow_natCast]
      have hiter : ∀ k : ℕ, (r ^ k) 0 = (k : ZMod n) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          simp [r]
      rw [hiter, ZMod.natCast_zmod_val]
  rw [hcyc.sign, hsupp, Finset.card_univ, ZMod.card]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub, pow_succ]
  simp

private def prodSwaps (n : ℕ) : ℕ → Equiv.Perm (ZMod n)
  | 0 => 1
  | k + 1 => Equiv.swap ((k + 1 : ℕ) : ZMod n) (-((k + 1 : ℕ) : ZMod n)) * prodSwaps n k

private lemma sign_neg (n : ℕ) [NeZero n] :
    Equiv.Perm.sign (Equiv.neg (ZMod n)) = (-1 : ℤˣ) ^ ((n - 1) / 2) := by
  have hn_pos : 0 < n := NeZero.pos n
  let m : ℕ := (n - 1) / 2
  have hm_bound : 2 * m < n := by omega
  have hsign_prod : ∀ k ≤ m, Equiv.Perm.sign (prodSwaps n k) = (-1 : ℤˣ) ^ k := by
    intro k hk
    induction k with
    | zero => simp [prodSwaps]
    | succ k ih =>
      simp only [prodSwaps, map_mul, ih (by omega), pow_succ']
      congr 1
      apply Equiv.Perm.sign_swap
      intro heq
      have h2 : ((2 * (k + 1) : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linear_combination heq
      have hdvd : n ∣ 2 * (k + 1) := (ZMod.natCast_eq_zero_iff _ _).mp h2
      have hpos : 0 < 2 * (k + 1) := by omega
      have hle : n ≤ 2 * (k + 1) := Nat.le_of_dvd hpos hdvd
      omega
  have happly : ∀ k ≤ m, ∀ x : ZMod n,
      (prodSwaps n k) x = if (1 ≤ x.val ∧ x.val ≤ k) ∨ (n - k ≤ x.val) then -x else x := by
    intro k hk
    induction k with
    | zero =>
      intro x
      have hxlt : x.val < n := x.val_lt
      simp only [prodSwaps, Equiv.Perm.one_apply, Nat.sub_zero]
      rw [if_neg (by omega)]
    | succ k ih =>
      intro x
      simp only [prodSwaps, Equiv.Perm.mul_apply, ih (by omega)]
      set a : ZMod n := ((k + 1 : ℕ) : ZMod n)
      have ha_val : a.val = k + 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hna_val : (-a).val = n - (k + 1) := by
        rw [ZMod.neg_val]
        have ha0 : a ≠ 0 := by
          intro h0
          have := congrArg ZMod.val h0
          rw [ha_val, ZMod.val_zero] at this
          omega
        rw [if_neg ha0, ha_val]
      have hxlt : x.val < n := x.val_lt
      by_cases h1 : (1 ≤ x.val ∧ x.val ≤ k) ∨ n - k ≤ x.val
      · rw [if_pos h1, if_pos (by omega)]
        have hnx_val : (-x).val = n - x.val := by
          rw [ZMod.neg_val]
          have hx0 : x ≠ 0 := by
            intro h0
            have := congrArg ZMod.val h0
            rw [ZMod.val_zero] at this
            omega
          rw [if_neg hx0]
        have hne1 : -x ≠ a := fun h => by
          have := congrArg ZMod.val h
          rw [hnx_val, ha_val] at this
          omega
        have hne2 : -x ≠ -a := fun h => by
          have := congrArg ZMod.val h
          rw [hnx_val, hna_val] at this
          omega
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      · rw [if_neg h1]
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_left, if_pos (by rw [ha_val]; omega)]
        · by_cases hxna : x = -a
          · subst hxna
            rw [Equiv.swap_apply_right, if_pos (by rw [hna_val]; omega), neg_neg]
          · have hxv1 : x.val ≠ k + 1 :=
              fun h => hxa (ZMod.val_injective n (by rw [h, ha_val]))
            have hxv2 : x.val ≠ n - (k + 1) :=
              fun h => hxna (ZMod.val_injective n (by rw [h, hna_val]))
            rw [Equiv.swap_apply_of_ne_of_ne hxa hxna, if_neg (by omega)]
  have hs_eq : Equiv.neg (ZMod n) = prodSwaps n m := by
    ext x
    rw [happly m le_rfl x]
    have hxlt : x.val < n := x.val_lt
    by_cases hx0 : x.val = 0
    · rw [if_neg (by omega)]
      have : x = 0 := ZMod.val_injective n (by simpa using hx0)
      subst this
      simp
    · by_cases hhalf : 2 * x.val = n
      · rw [if_neg (by omega)]
        have h2x : x + x = 0 := by
          have hcast : ((2 * x.val : ℕ) : ZMod n) = 0 := by
            rw [hhalf, ZMod.natCast_self]
          rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at hcast
          linear_combination hcast
        change -x = x
        linear_combination -h2x
      · rw [if_pos (by omega)]
        rfl
  rw [hs_eq, hsign_prod m le_rfl]

private lemma neg_one_units_pow_eq_one_iff (k : ℕ) :
    ((-1 : ℤˣ) ^ k = 1) ↔ k % 2 = 0 := by
  have hcast : ((-1 : ℤˣ) ^ k = 1) ↔ ((-1 : ℤ) ^ k = 1) := by
    constructor
    · intro h
      simpa using congrArg Units.val h
    · intro h
      apply Units.ext
      simpa using h
  rw [hcast, neg_one_pow_eq_one_iff_even (by norm_num), Nat.even_iff]

private lemma clause1_parity (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Subgroup.closure ({Equiv.addRight (1 : ZMod n), Equiv.neg (ZMod n)} :
      Set (Equiv.Perm (ZMod n))) ≤ alternatingGroup (ZMod n) ↔ n % 4 = 1 := by
  rw [Subgroup.closure_le]
  simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe,
    Equiv.Perm.mem_alternatingGroup]
  have hiff : (∀ x, (x = Equiv.addRight (1 : ZMod n) ∨ x = Equiv.neg (ZMod n)) →
      Equiv.Perm.sign x = 1) ↔
      (Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = 1 ∧
        Equiv.Perm.sign (Equiv.neg (ZMod n)) = 1) := by
    constructor
    · intro h
      exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ x (rfl | rfl) <;> assumption
  rw [hiff, sign_addRight_one n hn, sign_neg n,
    neg_one_units_pow_eq_one_iff, neg_one_units_pow_eq_one_iff]
  omega

/-! ## Section 2: Shared splitting-field and dihedral Galois lemmas -/

private lemma f_map_eq_prod_of_roots {n : ℕ} [NeZero n] {f : Polynomial ℚ}
    {L : Type} [Field L] [Algebra ℚ L]
    (hmonic : f.Monic) (hdeg : f.natDegree = n)
    (roots : ZMod n → L) (hr_inj : Function.Injective roots)
    (hr_spec : ∀ k : ZMod n, Polynomial.aeval (roots k) f = 0) :
    f.map (algebraMap ℚ L) = ∏ k : ZMod n, (X - C (roots k)) := by
  let g : Polynomial L := ∏ k : ZMod n, (X - C (roots k))
  have hg_monic : g.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)
  have hf_monic : (f.map (algebraMap ℚ L)).Monic := hmonic.map _
  have hdvd : g ∣ f.map (algebraMap ℚ L) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hr_inj h)))
    · intro k _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
        ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact hr_spec k
  rcases hdvd with ⟨q, hq⟩
  have hdeg_f : (f.map (algebraMap ℚ L)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective, hdeg]
  have hdeg_g : g.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)]
    simp [ZMod.card]
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hf_monic.ne_zero hq
  have hdeg_q : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hg_monic.ne_zero hq_ne
    rw [← hq, hdeg_f, hdeg_g] at hmul
    omega
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic.def]
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hf_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hg_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hdeg_q
  rw [hq, hq_one, mul_one]

private lemma rootSet_eq_range_of_roots {n : ℕ} [NeZero n] {f : Polynomial ℚ}
    {L : Type} [Field L] [Algebra ℚ L]
    (hmonic : f.Monic) (hdeg : f.natDegree = n)
    (roots : ZMod n → L) (hr_inj : Function.Injective roots)
    (hr_spec : ∀ k : ZMod n, Polynomial.aeval (roots k) f = 0) :
    f.rootSet L = Set.range roots := by
  have hprod := f_map_eq_prod_of_roots hmonic hdeg roots hr_inj hr_spec
  ext x
  rw [Polynomial.mem_rootSet_of_ne hmonic.ne_zero, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, hprod, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.symm⟩

private lemma adjoin_range_roots_eq_top {n : ℕ} [NeZero n] {f : Polynomial ℚ}
    {L : Type} [Field L] [Algebra ℚ L]
    (hmonic : f.Monic) (hdeg : f.natDegree = n)
    (hsplit : f.IsSplittingField ℚ L)
    (roots : ZMod n → L) (hr_inj : Function.Injective roots)
    (hr_spec : ∀ k : ZMod n, Polynomial.aeval (roots k) f = 0) :
    Algebra.adjoin ℚ (Set.range roots) = ⊤ := by
  have : f.IsSplittingField ℚ L := hsplit
  rw [← rootSet_eq_range_of_roots hmonic hdeg roots hr_inj hr_spec]
  exact Polynomial.IsSplittingField.adjoin_rootSet L f

section DihedralCore

variable {n : ℕ} [NeZero n] {f : Polynomial ℚ} {L : Type} [Field L] [Algebra ℚ L]

private lemma f_map_eq_prod (d : DihedralRootData n f L) :
    f.map (algebraMap ℚ L) = ∏ k : ZMod n, (X - C (d.roots k)) :=
  f_map_eq_prod_of_roots d.monic d.deg d.roots d.roots_inj d.roots_spec

private lemma adjoin_roots_top (d : DihedralRootData n f L) :
    Algebra.adjoin ℚ (Set.range d.roots) = ⊤ :=
  adjoin_range_roots_eq_top d.monic d.deg d.isSplitting d.roots d.roots_inj d.roots_spec

private lemma algEquiv_ext (d : DihedralRootData n f L) {σ τ : L ≃ₐ[ℚ] L}
    (h : ∀ k : ZMod n, σ (d.roots k) = τ (d.roots k)) : σ = τ := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_roots_top d)
  rintro x ⟨k, rfl⟩
  exact h k

private lemma rot_pow_roots (d : DihedralRootData n f L) (m : ℕ) (k : ZMod n) :
    (d.rot ^ m) (d.roots k) = d.roots (k + (m : ZMod n)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, d.rot_roots, Nat.cast_succ, add_assoc]

private lemma rot_pow_n (d : DihedralRootData n f L) : d.rot ^ n = 1 := by
  apply algEquiv_ext d
  intro k
  rw [rot_pow_roots, ZMod.natCast_self, add_zero, AlgEquiv.one_apply]

private lemma rot_pow_mod (d : DihedralRootData n f L) (m : ℕ) :
    d.rot ^ m = d.rot ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, rot_pow_n, one_pow, one_mul]

private lemma refl_mul_refl (d : DihedralRootData n f L) : d.refl * d.refl = 1 := by
  apply algEquiv_ext d
  intro k
  rw [AlgEquiv.mul_apply, d.refl_roots, d.refl_roots, neg_neg, AlgEquiv.one_apply]

private lemma refl_mul_rot_pow (d : DihedralRootData n f L) (m : ℕ) :
    d.refl * (d.rot ^ m) = d.rot ^ (n - m % n) * d.refl := by
  apply algEquiv_ext d
  intro k
  rw [AlgEquiv.mul_apply, rot_pow_roots, d.refl_roots,
    AlgEquiv.mul_apply, d.refl_roots, rot_pow_roots]
  congr 1
  have hlt : m % n < n := Nat.mod_lt m (NeZero.pos n)
  have hsum : ((n - m % n : ℕ) : ZMod n) + ((m % n : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hlt), ZMod.natCast_self]
  have hmod : ((m % n : ℕ) : ZMod n) = (m : ZMod n) := ZMod.natCast_mod m n
  rw [hmod] at hsum
  linear_combination -hsum

private lemma gal_elem_form (d : DihedralRootData n f L) (σ : L ≃ₐ[ℚ] L) :
    ∃ (m : Fin n) (b : Bool), σ = d.rot ^ m.val * (if b then d.refl else 1) := by
  have hn_pos : 0 < n := NeZero.pos n
  let H : Subgroup (L ≃ₐ[ℚ] L) :=
    { carrier := {τ | ∃ (m : Fin n) (b : Bool), τ = d.rot ^ m.val * (if b then d.refl else 1)}
      one_mem' := ⟨⟨0, hn_pos⟩, false, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨m₁, b₁, rfl⟩ ⟨m₂, b₂, rfl⟩
        cases b₁ <;> cases b₂
        · refine ⟨⟨(m₁.val + m₂.val) % n, Nat.mod_lt _ hn_pos⟩, false, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one, ← pow_add, ← rot_pow_mod d]
        · refine ⟨⟨(m₁.val + m₂.val) % n, Nat.mod_lt _ hn_pos⟩, true, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one, ← mul_assoc, ← pow_add,
            ← rot_pow_mod d]
        · refine ⟨⟨(m₁.val + (n - m₂.val % n)) % n, Nat.mod_lt _ hn_pos⟩, true, ?_⟩
          simp only [↓reduceIte, Bool.false_eq_true, mul_one]
          calc
            d.rot ^ m₁.val * d.refl * d.rot ^ m₂.val
                = d.rot ^ m₁.val * (d.refl * d.rot ^ m₂.val) := by rw [mul_assoc]
            _ = d.rot ^ m₁.val * (d.rot ^ (n - m₂.val % n) * d.refl) := by
                rw [refl_mul_rot_pow d]
            _ = d.rot ^ (m₁.val + (n - m₂.val % n)) * d.refl := by
                rw [← mul_assoc, ← pow_add]
            _ = d.rot ^ ((m₁.val + (n - m₂.val % n)) % n) * d.refl := by
                rw [← rot_pow_mod d]
        · refine ⟨⟨(m₁.val + (n - m₂.val % n)) % n, Nat.mod_lt _ hn_pos⟩, false, ?_⟩
          simp only [↓reduceIte, Bool.false_eq_true, mul_one]
          calc
            d.rot ^ m₁.val * d.refl * (d.rot ^ m₂.val * d.refl)
                = d.rot ^ m₁.val * (d.refl * d.rot ^ m₂.val) * d.refl := by
                simp only [mul_assoc]
            _ = d.rot ^ m₁.val * (d.rot ^ (n - m₂.val % n) * d.refl) * d.refl := by
                rw [refl_mul_rot_pow d]
            _ = d.rot ^ (m₁.val + (n - m₂.val % n)) * (d.refl * d.refl) := by
                simp only [mul_assoc, pow_add]
            _ = d.rot ^ ((m₁.val + (n - m₂.val % n)) % n) := by
                rw [refl_mul_refl d, mul_one, ← rot_pow_mod d]
      inv_mem' := by
        rintro _ ⟨m, b, rfl⟩
        cases b
        · refine ⟨⟨(n - m.val % n) % n, Nat.mod_lt _ hn_pos⟩, false, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          apply inv_eq_of_mul_eq_one_right
          rw [← rot_pow_mod d, ← pow_add]
          have hlt : m.val < n := m.isLt
          rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' (le_of_lt hlt), rot_pow_n d]
        · refine ⟨m, true, ?_⟩
          simp only [↓reduceIte]
          apply inv_eq_of_mul_eq_one_right
          calc
            d.rot ^ m.val * d.refl * (d.rot ^ m.val * d.refl)
                = d.rot ^ m.val * (d.refl * d.rot ^ m.val) * d.refl := by
                simp only [mul_assoc]
            _ = d.rot ^ m.val * (d.rot ^ (n - m.val % n) * d.refl) * d.refl := by
                rw [refl_mul_rot_pow d]
            _ = d.rot ^ (m.val + (n - m.val % n)) * (d.refl * d.refl) := by
                simp only [mul_assoc, pow_add]
            _ = 1 := by
                have hlt : m.val < n := m.isLt
                rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' (le_of_lt hlt),
                  rot_pow_n d, refl_mul_refl d, mul_one] }
  have hle : Subgroup.closure ({d.rot, d.refl} : Set (L ≃ₐ[ℚ] L)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro τ (rfl | rfl)
    · refine ⟨⟨1, by have := d.hn; omega⟩, false, by simp⟩
    · refine ⟨⟨0, hn_pos⟩, true, by simp⟩
  rw [d.gal_gen, top_le_iff] at hle
  have hmem : σ ∈ H := by rw [hle]; trivial
  exact hmem

private lemma isGalois_of_data (d : DihedralRootData n f L) : IsGalois ℚ L := by
  have : f.IsSplittingField ℚ L := d.isSplitting
  exact IsGalois.of_separable_splitting_field d.irred.separable

private lemma finiteDimensional_of_data (d : DihedralRootData n f L) : FiniteDimensional ℚ L := by
  have : f.IsSplittingField ℚ L := d.isSplitting
  exact Polynomial.IsSplittingField.finiteDimensional L f

private lemma mem_rat_iff (d : DihedralRootData n f L) (x : L) :
    (∃ q : ℚ, algebraMap ℚ L q = x) ↔ d.rot x = x ∧ d.refl x = x := by
  have : FiniteDimensional ℚ L := finiteDimensional_of_data d
  have : IsGalois ℚ L := isGalois_of_data d
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨d.rot.commutes q, d.refl.commutes q⟩
  · rintro ⟨hrot, hrefl⟩
    have hfix : ∀ σ : L ≃ₐ[ℚ] L, σ x = x := by
      intro σ
      rcases gal_elem_form d σ with ⟨m, b, rfl⟩
      have hpow : ∀ k : ℕ, (d.rot ^ k) x = x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hrot]
      rw [AlgEquiv.mul_apply]
      cases b
      · simp [hpow]
      · simp [hrefl, hpow]
    have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) := by
      intro ⟨σ, _⟩
      exact hfix σ
    rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup,
      IntermediateField.mem_bot] at hmem
    exact hmem

private lemma fixingSubgroup_stemField_iff (d : DihedralRootData n f L) (σ : L ≃ₐ[ℚ] L) :
    σ ∈ (stemField d).fixingSubgroup ↔ σ = 1 ∨ σ = d.refl := by
  constructor
  · intro hσ
    have h0 : σ (d.roots 0) = d.roots 0 := by
      exact hσ ⟨d.roots 0, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    rcases gal_elem_form d σ with ⟨m, b, rfl⟩
    have hm : (m.val : ZMod n) = 0 := by
      apply d.roots_inj
      cases b
      · simpa [rot_pow_roots] using h0
      · simpa [AlgEquiv.mul_apply, d.refl_roots, rot_pow_roots] using h0
    have hm0 : m.val = 0 := by
      have := congrArg ZMod.val hm
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt m.isLt, ZMod.val_zero] at this
      exact this
    cases b
    · left; simp [hm0]
    · right; simp [hm0]
  · rintro (rfl | rfl)
    · exact one_mem _
    · rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have hle : stemField d ≤
          IntermediateField.fixedField (Subgroup.closure ({d.refl} : Set (L ≃ₐ[ℚ] L))) := by
        rw [stemField, IntermediateField.adjoin_le_iff]
        rintro _ rfl
        intro ⟨τ, hτ⟩
        have hstab : Subgroup.closure ({d.refl} : Set (L ≃ₐ[ℚ] L)) ≤
            MulAction.stabilizer (L ≃ₐ[ℚ] L) (d.roots 0) := by
          rw [Subgroup.closure_le]
          rintro _ rfl
          change d.refl (d.roots 0) = d.roots 0
          rw [d.refl_roots, neg_zero]
        exact hstab hτ
      exact hle hy ⟨d.refl, Subgroup.subset_closure (Set.mem_singleton _)⟩

private lemma mem_stemField_iff (d : DihedralRootData n f L) (x : L) :
    x ∈ stemField d ↔ d.refl x = x := by
  have : FiniteDimensional ℚ L := finiteDimensional_of_data d
  have : IsGalois ℚ L := isGalois_of_data d
  rw [← IsGalois.fixedField_fixingSubgroup (stemField d)]
  constructor
  · intro hx
    exact hx ⟨d.refl, (fixingSubgroup_stemField_iff d d.refl).mpr (Or.inr rfl)⟩
  · intro hx ⟨σ, hσ⟩
    rcases (fixingSubgroup_stemField_iff d σ).mp hσ with rfl | rfl
    · simp
    · exact hx

private lemma adjoin_eq_top_iff_not_mem_stemField (d : DihedralRootData n f L) (x : L) :
    IntermediateField.adjoin ℚ ({d.roots 0, x} : Set L) = ⊤ ↔ x ∉ stemField d := by
  have : FiniteDimensional ℚ L := finiteDimensional_of_data d
  have : IsGalois ℚ L := isGalois_of_data d
  constructor
  · intro htop hx
    have hle : IntermediateField.adjoin ℚ ({d.roots 0, x} : Set L) ≤ stemField d := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y (rfl | rfl)
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · exact hx
    rw [htop, top_le_iff] at hle
    have h1 : d.roots 1 ∈ stemField d := by rw [hle]; trivial
    rw [mem_stemField_iff, d.refl_roots] at h1
    exact one_ne_neg_one_zmod n d.hn (d.roots_inj h1).symm
  · intro hnot
    set E := IntermediateField.adjoin ℚ ({d.roots 0, x} : Set L)
    have hfix_bot : E.fixingSubgroup = ⊥ := by
      rw [eq_bot_iff]
      intro σ hσ
      have hσ0 : σ ∈ (stemField d).fixingSubgroup := by
        have hle : stemField d ≤ E := IntermediateField.adjoin.mono _ _ _ (by simp)
        intro y
        exact hσ ⟨y.val, hle y.prop⟩
      rcases (fixingSubgroup_stemField_iff d σ).mp hσ0 with rfl | rfl
      · exact Subgroup.mem_bot.mpr rfl
      · exfalso
        have hx : d.refl x = x :=
          hσ ⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
        exact hnot ((mem_stemField_iff d x).mpr hx)
    rw [← IsGalois.fixedField_fixingSubgroup E, hfix_bot, IntermediateField.fixedField_bot]

/-! ## Section 3: Clause 1 (Discriminant dichotomy via Vandermonde determinant) -/

private def finZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
  right_inv x := ZMod.natCast_zmod_val x

private def pairEmb {n : ℕ} (i : Fin n) : Fin n ↪ Fin n × Fin n where
  toFun j := (i, j)
  inj' _ _ h := (Prod.mk.inj h).2

private lemma discSqrt_ne_zero (d : DihedralRootData n f L) : discSqrt d ≠ 0 := by
  rw [discSqrt, Finset.prod_ne_zero_iff]
  intro p hp
  rw [Finset.mem_filter] at hp
  apply sub_ne_zero.mpr
  intro heq
  have hval := d.roots_inj heq
  have h1 := congrArg ZMod.val hval
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt p.2.isLt] at h1
  exact ne_of_lt hp.2 (Fin.ext h1)

private lemma discSqrt_eq_sign_mul_vandermonde (d : DihedralRootData n f L) :
    discSqrt d =
      (∏ i : Fin n, (-1 : L) ^ (Finset.Ioi i).card) *
        (Matrix.vandermonde (fun i : Fin n => d.roots (finZModEquiv n i))).det := by
  let v : Fin n → L := fun i => d.roots (finZModEquiv n i)
  rw [discSqrt, Matrix.det_vandermonde]
  have hfilt : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) =
      Finset.univ.biUnion (fun i : Fin n => (Finset.Ioi i).map (pairEmb i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_Ioi]
    constructor
    · intro h
      exact ⟨i, j, h, rfl⟩
    · rintro ⟨a, b, hab, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hab
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i : Fin n => (Finset.Ioi i).map (pairEmb i)) := by
    intro i₁ _ i₂ _ hne
    change Disjoint ((Finset.Ioi i₁).map (pairEmb i₁)) ((Finset.Ioi i₂).map (pairEmb i₂))
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, rfl⟩
    rcases hp₂ with ⟨j₂, _, h⟩
    exact hne (congrArg Prod.fst h).symm
  rw [hfilt, Finset.prod_biUnion hdisj]
  simp only [Finset.prod_map]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hneg : ∀ j ∈ Finset.Ioi i,
      d.roots ((pairEmb i j).1.val : ZMod n) - d.roots ((pairEmb i j).2.val : ZMod n) =
        (-1 : L) * (v j - v i) := by
    intro j _
    change v i - v j = (-1 : L) * (v j - v i)
    ring
  rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]

private lemma discSqrt_action (d : DihedralRootData n f L) (σ : L ≃ₐ[ℚ] L)
    (τ : Equiv.Perm (ZMod n)) (hστ : ∀ k : ZMod n, σ (d.roots k) = d.roots (τ k)) :
    σ (discSqrt d) = ((Equiv.Perm.sign τ : ℤ) : L) * discSqrt d := by
  let e := finZModEquiv n
  let v : Fin n → L := fun i => d.roots (e i)
  let c : L := ∏ i : Fin n, (-1 : L) ^ (Finset.Ioi i).card
  let τ' : Equiv.Perm (Fin n) := e.symm.permCongr τ
  have hdisc : discSqrt d = c * (Matrix.vandermonde v).det :=
    discSqrt_eq_sign_mul_vandermonde d
  have hc : σ c = c := by
    simp only [c, map_prod, map_pow, map_neg, map_one]
  have hmap : σ.toRingHom.mapMatrix (Matrix.vandermonde v) =
      (Matrix.vandermonde v).submatrix τ' id := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply,
      Matrix.submatrix_apply, id_eq, map_pow]
    congr 1
    change σ (d.roots (e i)) = d.roots (e (e.symm (τ (e i))))
    rw [hστ, e.apply_symm_apply]
  have hsign : Equiv.Perm.sign τ' = Equiv.Perm.sign τ := by
    simp [τ']
  rw [hdisc, map_mul, hc, show σ (Matrix.vandermonde v).det =
      σ.toRingHom (Matrix.vandermonde v).det from rfl,
    RingHom.map_det, hmap, Matrix.det_permute, hsign]
  ring

private lemma sign_cast_eq_one_iff (u : ℤˣ) :
    ((u : ℤ) : L) = 1 ↔ u = 1 := by
  have : CharZero L := charZero_of_rat_alg L
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · norm_num

private lemma clause1_disc (d : DihedralRootData n f L) :
    (∃ Δ : ℚ, Δ ≠ 0 ∧ algebraMap ℚ L Δ = discSqrt d ^ 2) ∧
    ((∃ q : ℚ, algebraMap ℚ L q = discSqrt d) ↔ n % 4 = 1) ∧
    (discSqrt d ∈ stemField d ↔ n % 4 = 1 ∨ n % 4 = 2) ∧
    (IntermediateField.adjoin ℚ ({d.roots 0, discSqrt d} : Set L) = ⊤ ↔
      n % 4 = 0 ∨ n % 4 = 3) := by
  have hn : 3 ≤ n := d.hn
  have hrot : d.rot (discSqrt d) =
      ((Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) : ℤ) : L) * discSqrt d :=
    discSqrt_action d d.rot (Equiv.addRight (1 : ZMod n)) d.rot_roots
  have hrefl : d.refl (discSqrt d) =
      ((Equiv.Perm.sign (Equiv.neg (ZMod n)) : ℤ) : L) * discSqrt d :=
    discSqrt_action d d.refl (Equiv.neg (ZMod n)) d.refl_roots
  have hne : discSqrt d ≠ 0 := discSqrt_ne_zero d
  have hu_sq : ∀ u : ℤˣ, ((u : ℤ) : L) ^ 2 = 1 := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have hΔ : ∃ Δ : ℚ, Δ ≠ 0 ∧ algebraMap ℚ L Δ = discSqrt d ^ 2 := by
    have hrat : ∃ Δ : ℚ, algebraMap ℚ L Δ = discSqrt d ^ 2 := by
      rw [mem_rat_iff d]
      constructor
      · rw [map_pow, hrot, mul_pow, hu_sq, one_mul]
      · rw [map_pow, hrefl, mul_pow, hu_sq, one_mul]
    rcases hrat with ⟨Δ, hΔ⟩
    refine ⟨Δ, ?_, hΔ⟩
    intro h0
    rw [h0, map_zero] at hΔ
    exact hne (sq_eq_zero_iff.mp hΔ.symm)
  have hrat_iff : (∃ q : ℚ, algebraMap ℚ L q = discSqrt d) ↔ n % 4 = 1 := by
    rw [mem_rat_iff d, hrot, hrefl]
    have hcancel : ∀ u : ℤˣ, (((u : ℤ) : L) * discSqrt d = discSqrt d) ↔ u = 1 := by
      intro u
      rw [← sign_cast_eq_one_iff (L := L) u]
      constructor
      · intro h
        exact mul_right_cancel₀ hne (by simpa using h)
      · intro h
        rw [h, one_mul]
    rw [hcancel, hcancel, sign_addRight_one n hn, sign_neg n,
      neg_one_units_pow_eq_one_iff, neg_one_units_pow_eq_one_iff]
    omega
  have hstem_iff : discSqrt d ∈ stemField d ↔ n % 4 = 1 ∨ n % 4 = 2 := by
    rw [mem_stemField_iff d, hrefl]
    have hcancel : (((Equiv.Perm.sign (Equiv.neg (ZMod n)) : ℤ) : L) * discSqrt d = discSqrt d) ↔
        Equiv.Perm.sign (Equiv.neg (ZMod n)) = 1 := by
      rw [← sign_cast_eq_one_iff (L := L)]
      constructor
      · intro h
        exact mul_right_cancel₀ hne (by simpa using h)
      · intro h
        rw [h, one_mul]
    rw [hcancel, sign_neg n, neg_one_units_pow_eq_one_iff]
    omega
  have hadj_iff : IntermediateField.adjoin ℚ ({d.roots 0, discSqrt d} : Set L) = ⊤ ↔
      n % 4 = 0 ∨ n % 4 = 3 := by
    rw [adjoin_eq_top_iff_not_mem_stemField d, hstem_iff]
    omega
  exact ⟨hΔ, hrat_iff, hstem_iff, hadj_iff⟩

/-! ## Section 4: Clause 2 (Explicit generators in `K` and irreducible quadratic factors) -/

private lemma quad_deg_lt {K : Type*} [Field K] (u v : K) :
    (C u * X + C v : Polynomial K).degree < (X ^ 2 : Polynomial K).degree := by
  calc (C u * X + C v : Polynomial K).degree
      ≤ max (C u * X : Polynomial K).degree (C v : Polynomial K).degree :=
        Polynomial.degree_add_le _ _
    _ ≤ max 1 0 := max_le_max
        (calc (C u * X : Polynomial K).degree
            ≤ (C u : Polynomial K).degree + (X : Polynomial K).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ = 1 := by norm_num)
        Polynomial.degree_C_le
    _ < 2 := by norm_num
    _ = (X ^ 2 : Polynomial K).degree := by simp

private lemma quad_monic {K : Type*} [Field K] (u v : K) :
    (X ^ 2 + C u * X + C v : Polynomial K).Monic := by
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 2).add_of_left (quad_deg_lt u v)

private lemma quad_natDegree {K : Type*} [Field K] (u v : K) :
    (X ^ 2 + C u * X + C v : Polynomial K).natDegree = 2 := by
  rw [add_assoc, Polynomial.natDegree_eq_of_degree_eq_some]
  rw [Polynomial.degree_add_eq_left_of_degree_lt (quad_deg_lt u v)]
  simp

private lemma clause2 (d : DihedralRootData n f L) :
    let γ : L := d.roots 1 - d.roots (-1)
    (γ ≠ 0 ∧ γ ^ 2 ∈ stemField d ∧ γ ∉ stemField d ∧
      IntermediateField.adjoin ℚ ({d.roots 0, γ} : Set L) = ⊤) ∧
    (∃ u v : stemField d,
      Irreducible (X ^ 2 + C u * X + C v : Polynomial (stemField d)) ∧
      (X ^ 2 + C u * X + C v : Polynomial (stemField d)) ∣
        f.map (algebraMap ℚ (stemField d))) ∧
    (∀ u v : stemField d,
      Irreducible (X ^ 2 + C u * X + C v : Polynomial (stemField d)) →
      (X ^ 2 + C u * X + C v : Polynomial (stemField d)) ∣
        f.map (algebraMap ℚ (stemField d)) →
      ∃ γ' : L, γ' ^ 2 = ((u ^ 2 - 4 * v : stemField d) : L) ∧
        γ' ∉ stemField d ∧
        IntermediateField.adjoin ℚ ({d.roots 0, γ'} : Set L) = ⊤) := by
  have h2ne : (2 : L) ≠ 0 := two_ne_zero_of_rat_alg L
  have h1ne : (1 : ZMod n) ≠ -1 := one_ne_neg_one_zmod n d.hn
  have hr1ne : d.roots 1 ≠ d.roots (-1) := fun h => h1ne (d.roots_inj h)
  -- (2a)
  have h2a :
      let γ : L := d.roots 1 - d.roots (-1)
      γ ≠ 0 ∧ γ ^ 2 ∈ stemField d ∧ γ ∉ stemField d ∧
        IntermediateField.adjoin ℚ ({d.roots 0, γ} : Set L) = ⊤ := by
    intro γ
    have hγne : γ ≠ 0 := sub_ne_zero.mpr hr1ne
    have hrefl_γ : d.refl γ = -γ := by
      simp only [γ, map_sub, d.refl_roots, neg_neg]
      ring
    have hγsq : γ ^ 2 ∈ stemField d := by
      rw [mem_stemField_iff d, map_pow, hrefl_γ, neg_sq]
    have hγnot : γ ∉ stemField d := by
      rw [mem_stemField_iff d, hrefl_γ]
      intro h
      have h2γ : (2 : L) * γ = 0 := by linear_combination -h
      exact hγne ((mul_eq_zero.mp h2γ).resolve_left h2ne)
    exact ⟨hγne, hγsq, hγnot, (adjoin_eq_top_iff_not_mem_stemField d γ).mpr hγnot⟩
  -- (2b)
  have h2b : ∃ u v : stemField d,
      Irreducible (X ^ 2 + C u * X + C v : Polynomial (stemField d)) ∧
      (X ^ 2 + C u * X + C v : Polynomial (stemField d)) ∣
        f.map (algebraMap ℚ (stemField d)) := by
    have hu_mem : -(d.roots 1 + d.roots (-1)) ∈ stemField d := by
      rw [mem_stemField_iff d, map_neg, map_add, d.refl_roots, d.refl_roots, neg_neg, add_comm]
    have hv_mem : d.roots 1 * d.roots (-1) ∈ stemField d := by
      rw [mem_stemField_iff d, map_mul, d.refl_roots, d.refl_roots, neg_neg, mul_comm]
    let u : stemField d := ⟨-(d.roots 1 + d.roots (-1)), hu_mem⟩
    let v : stemField d := ⟨d.roots 1 * d.roots (-1), hv_mem⟩
    let q : Polynomial (stemField d) := X ^ 2 + C u * X + C v
    let ι : stemField d →+* L := (stemField d).toSubfield.subtype
    have hι_inj : Function.Injective ι := Subtype.val_injective
    have hcomp : ι.comp (algebraMap ℚ (stemField d)) = algebraMap ℚ L := Subsingleton.elim _ _
    have hq_map : q.map ι = (X - C (d.roots 1)) * (X - C (d.roots (-1))) := by
      simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C]
      change X ^ 2 + C (-(d.roots 1 + d.roots (-1))) * X + C (d.roots 1 * d.roots (-1)) =
        (X - C (d.roots 1)) * (X - C (d.roots (-1)))
      simp only [map_neg, map_add, map_mul]
      ring
    have hq_monic : q.Monic := quad_monic u v
    have hq_deg : q.natDegree = 2 := quad_natDegree u v
    have hq_irred : Irreducible q := by
      rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro a ha
      have hroot : q.IsRoot a := (Polynomial.mem_roots hq_monic.ne_zero).mp ha
      have hrootL : (q.map ι).IsRoot (ι a) := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map,
          show Polynomial.eval₂ ι (ι a) q = ι (q.eval a) from
            (Polynomial.hom_eval₂ q (RingHom.id _) ι a).symm]
        simp [Polynomial.IsRoot.def.mp hroot]
      rw [hq_map, Polynomial.IsRoot.def, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero, sub_eq_zero] at hrootL
      rcases hrootL with h1 | h2
      · have hm : d.roots 1 ∈ stemField d := h1 ▸ a.prop
        rw [mem_stemField_iff d, d.refl_roots] at hm
        exact hr1ne hm.symm
      · have hm : d.roots (-1) ∈ stemField d := h2 ▸ a.prop
        rw [mem_stemField_iff d, d.refl_roots, neg_neg] at hm
        exact hr1ne hm
    have hq_dvd : q ∣ f.map (algebraMap ℚ (stemField d)) := by
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hq_monic]
      apply Polynomial.map_injective ι hι_inj
      rw [Polynomial.map_zero, Polynomial.map_modByMonic ι hq_monic,
        Polynomial.map_map, Polynomial.modByMonic_eq_zero_iff_dvd (hq_monic.map ι)]
      rw [hcomp, f_map_eq_prod d, hq_map]
      have hsub : ({(1 : ZMod n), -1} : Finset (ZMod n)) ⊆ Finset.univ := Finset.subset_univ _
      have hdvd' := Finset.prod_dvd_prod_of_subset _ _ (fun k : ZMod n => X - C (d.roots k)) hsub
      rwa [Finset.prod_pair h1ne] at hdvd'
    exact ⟨u, v, hq_irred, hq_dvd⟩
  -- (2c)
  have h2c : ∀ u v : stemField d,
      Irreducible (X ^ 2 + C u * X + C v : Polynomial (stemField d)) →
      (X ^ 2 + C u * X + C v : Polynomial (stemField d)) ∣
        f.map (algebraMap ℚ (stemField d)) →
      ∃ γ' : L, γ' ^ 2 = ((u ^ 2 - 4 * v : stemField d) : L) ∧
        γ' ∉ stemField d ∧
        IntermediateField.adjoin ℚ ({d.roots 0, γ'} : Set L) = ⊤ := by
    intro u v hirr hdvd
    let q : Polynomial (stemField d) := X ^ 2 + C u * X + C v
    let ι : stemField d →+* L := (stemField d).toSubfield.subtype
    have hι_inj : Function.Injective ι := Subtype.val_injective
    have hcomp : ι.comp (algebraMap ℚ (stemField d)) = algebraMap ℚ L := Subsingleton.elim _ _
    have hq_monic : q.Monic := quad_monic u v
    have hq_deg : q.natDegree = 2 := quad_natDegree u v
    have hqL_monic : (q.map ι).Monic := hq_monic.map ι
    have hqL_deg : (q.map ι).natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hq_deg]
    have hdvdL : q.map ι ∣ f.map (algebraMap ℚ L) := by
      rw [← hcomp, ← Polynomial.map_map]
      exact Polynomial.map_dvd ι hdvd
    have : f.IsSplittingField ℚ L := d.isSplitting
    have hsplits_f : (f.map (algebraMap ℚ L)).Splits := Polynomial.IsSplittingField.splits L f
    have hsplits_q : (q.map ι).Splits :=
      hsplits_f.of_dvd (d.monic.map _).ne_zero hdvdL
    have hcard : (q.map ι).roots.card = 2 := by
      rw [← hsplits_q.natDegree_eq_card_roots, hqL_deg]
    rcases Multiset.card_eq_two.mp hcard with ⟨r₁, r₂, hroots⟩
    have hfac : q.map ι = (X - C r₁) * (X - C r₂) := by
      have hprod := hsplits_q.eq_prod_roots
      rw [hqL_monic.leadingCoeff, map_one, one_mul, hroots] at hprod
      simpa [mul_comm] using hprod
    have hqL_expr : q.map ι = X ^ 2 + C (ι u) * X + C (ι v) := by
      simp [q]
    have hpoly_eq : X ^ 2 + C (ι u) * X + C (ι v) =
        X ^ 2 + C (-(r₁ + r₂)) * X + C (r₁ * r₂) := by
      rw [← hqL_expr, hfac]
      simp only [map_neg, map_add, map_mul]
      ring
    have hu_eq : ι u = -(r₁ + r₂) := by
      have h := congrArg (fun p => p.coeff 1) hpoly_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      linear_combination h
    have hv_eq : ι v = r₁ * r₂ := by
      have h := congrArg (fun p => p.coeff 0) hpoly_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      exact h
    let γ' : L := r₁ - r₂
    have hγ'_sq : γ' ^ 2 = ((u ^ 2 - 4 * v : stemField d) : L) := by
      change (r₁ - r₂) ^ 2 = ι (u ^ 2 - 4 * v)
      rw [map_sub, map_pow, map_mul, map_ofNat, hu_eq, hv_eq]
      ring
    have hγ'_not : γ' ∉ stemField d := by
      intro hmem
      have h2r1_mem : (2 : L) * r₁ ∈ stemField d := by
        have hsum : -(ι u) + γ' ∈ stemField d := add_mem (neg_mem u.prop) hmem
        have heq : -(ι u) + γ' = (2 : L) * r₁ := by
          rw [hu_eq]
          ring
        rwa [heq] at hsum
      have hr1_mem : r₁ ∈ stemField d := by
        have h2_mem : (2 : L) ∈ stemField d := by
          have h := (stemField d).algebraMap_mem 2
          rwa [map_ofNat] at h
        have hhalf : (2 : L)⁻¹ ∈ stemField d := inv_mem h2_mem
        have hmul := mul_mem hhalf h2r1_mem
        have heq : (2 : L)⁻¹ * ((2 : L) * r₁) = r₁ := by
          rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
        rwa [heq] at hmul
      let a : stemField d := ⟨r₁, hr1_mem⟩
      have hrootL : (q.map ι).eval (ι a) = 0 := by
        rw [hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        change (r₁ - r₁) * _ = 0
        rw [sub_self, zero_mul]
      have hroot : q.eval a = 0 := by
        apply hι_inj
        rw [map_zero, ← hrootL, Polynomial.eval_map]
        change ι (Polynomial.eval₂ (RingHom.id _) a q) = Polynomial.eval₂ ι (ι a) q
        simpa only [RingHom.comp_id] using Polynomial.hom_eval₂ q (RingHom.id _) ι a
      have hzero_roots : q.roots = 0 :=
        (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
          (by omega) (by omega)).mp hirr
      have hmem_roots : a ∈ q.roots :=
        (Polynomial.mem_roots hq_monic.ne_zero).mpr hroot
      rw [hzero_roots] at hmem_roots
      exact Multiset.notMem_zero a hmem_roots
    exact ⟨γ', hγ'_sq, hγ'_not, (adjoin_eq_top_iff_not_mem_stemField d γ').mpr hγ'_not⟩
  exact ⟨h2a, h2b, h2c⟩

/-! ## Section 5: Clause 3 (Cyclic Vandermonde resolvent) -/

private lemma rot_cyclicResolvent (d : DihedralRootData n f L) (j : ℕ) :
    d.rot (cyclicResolvent d j) = cyclicResolvent d j := by
  rw [cyclicResolvent, map_sum]
  simp only [map_mul, map_pow, map_sub, d.rot_roots]
  have hrew : ∀ k : ZMod n,
      d.roots (k + 1) ^ j * (d.roots (k + 1 + 1) - d.roots (k - 1 + 1)) =
      d.roots (k + 1) ^ j * (d.roots ((k + 1) + 1) - d.roots ((k + 1) - 1)) := by
    intro k
    congr 2
    ring_nf
  simp_rw [hrew]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
    (fun k : ZMod n => d.roots k ^ j * (d.roots (k + 1) - d.roots (k - 1)))

private lemma refl_cyclicResolvent (d : DihedralRootData n f L) (j : ℕ) :
    d.refl (cyclicResolvent d j) = -cyclicResolvent d j := by
  rw [cyclicResolvent, map_sum]
  simp only [map_mul, map_pow, map_sub, d.refl_roots]
  have hrew : ∀ k : ZMod n,
      d.roots (-k) ^ j * (d.roots (-(k + 1)) - d.roots (-(k - 1))) =
      -(d.roots (-k) ^ j * (d.roots ((-k) + 1) - d.roots ((-k) - 1))) := by
    intro k
    have h1 : -(k + 1) = (-k) - 1 := by ring
    have h2 : -(k - 1) = (-k) + 1 := by ring
    rw [h1, h2]
    ring
  simp_rw [hrew, Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp (Equiv.neg (ZMod n))
    (fun k : ZMod n => d.roots k ^ j * (d.roots (k + 1) - d.roots (k - 1)))

private lemma cyclicResolvent_zero (d : DihedralRootData n f L) :
    cyclicResolvent d 0 = 0 := by
  simp only [cyclicResolvent, pow_zero, one_mul, Finset.sum_sub_distrib]
  have h1 : ∑ k : ZMod n, d.roots (k + 1) = ∑ k : ZMod n, d.roots k :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) d.roots
  have h2 : ∑ k : ZMod n, d.roots (k - 1) = ∑ k : ZMod n, d.roots k :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) d.roots
  rw [h1, h2, sub_self]

private lemma clause3 (d : DihedralRootData n f L) :
    (∀ j : ℕ, ∃ q : ℚ, algebraMap ℚ L q = cyclicResolvent d j ^ 2) ∧
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧
      ∃ r : ℚ, r ≠ 0 ∧
        algebraMap ℚ L r = cyclicResolvent d j ^ 2 ∧
        cyclicResolvent d j ∉ stemField d ∧
        IntermediateField.adjoin ℚ ({d.roots 0, cyclicResolvent d j} : Set L) = ⊤ := by
  have h2ne : (2 : L) ≠ 0 := two_ne_zero_of_rat_alg L
  have hrat : ∀ j : ℕ, ∃ q : ℚ, algebraMap ℚ L q = cyclicResolvent d j ^ 2 := by
    intro j
    rw [mem_rat_iff d]
    constructor
    · rw [map_pow, rot_cyclicResolvent d]
    · rw [map_pow, refl_cyclicResolvent d, neg_sq]
  have hex : ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ cyclicResolvent d j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hall_fin : ∀ j : Fin n, cyclicResolvent d j.val = 0 := by
      intro j
      by_cases hj : j.val = 0
      · rw [hj, cyclicResolvent_zero d]
      · exact hall j.val (by omega) j.isLt
    let e := finZModEquiv n
    let v : Fin n → L := fun i => d.roots (e i)
    let w : Fin n → L := fun i => d.roots (e i + 1) - d.roots (e i - 1)
    let M : Matrix (Fin n) (Fin n) L := (Matrix.vandermonde v).transpose
    have hMw : M.mulVec w = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.transpose_apply,
        Matrix.vandermonde_apply]
      have hsum : ∑ i : Fin n, v i ^ j.val * w i = cyclicResolvent d j.val :=
        Equiv.sum_comp e (fun k : ZMod n => d.roots k ^ j.val * (d.roots (k + 1) - d.roots (k - 1)))
      rw [hsum, hall_fin j]
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun heq => ?_
      have hij : j = i := e.injective (d.roots_inj heq)
      exact ne_of_gt (Finset.mem_Ioi.mp hj) hij
    have hw0 : w = 0 := by
      have hinv := congrArg (fun u => M⁻¹.mulVec u) hMw
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    have h0 := congrFun hw0 ⟨0, NeZero.pos n⟩
    simp only [w, e, finZModEquiv, Equiv.coe_fn_mk, Nat.cast_zero, zero_add, zero_sub,
      Pi.zero_apply, sub_eq_zero] at h0
    exact one_ne_neg_one_zmod n d.hn (d.roots_inj h0)
  rcases hex with ⟨j, hj1, hjn, hne⟩
  rcases hrat j with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hr
    exact hne (sq_eq_zero_iff.mp hr.symm)
  have hnot : cyclicResolvent d j ∉ stemField d := by
    rw [mem_stemField_iff d, refl_cyclicResolvent d]
    intro h
    have h2 : (2 : L) * cyclicResolvent d j = 0 := by linear_combination -h
    exact hne ((mul_eq_zero.mp h2).resolve_left h2ne)
  exact ⟨hrat, j, hj1, hjn, r, hr_ne, hr, hnot,
    (adjoin_eq_top_iff_not_mem_stemField d _).mpr hnot⟩

/-! ## Section 6: Clauses 4a (cubic) and 4b (biquadratic) -/

private lemma clause4a (a b c : ℚ) {L : Type} [Field L] [Algebra ℚ L]
    (d : DihedralRootData 3 (X ^ 3 + C a * X ^ 2 + C b * X + C c) L) :
    let β : L := -3 * d.roots 0 ^ 2 - 2 * algebraMap ℚ L a * d.roots 0 +
      algebraMap ℚ L (a ^ 2 - 4 * b)
    let γ : L := d.roots 1 - d.roots 2
    β ∈ stemField d ∧ γ ^ 2 = β ∧ γ ∉ stemField d ∧
      IntermediateField.adjoin ℚ ({d.roots 0, γ} : Set L) = ⊤ := by
  intro β γ
  have hβ_mem : β ∈ stemField d := by
    rw [mem_stemField_iff d]
    simp only [β, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
      AlgEquiv.commutes, d.refl_roots, neg_zero]
  have hprod := f_map_eq_prod d
  have hfin3 : (∏ k : ZMod 3, (X - C (d.roots k))) =
      (X - C (d.roots 0)) * (X - C (d.roots 1)) * (X - C (d.roots 2)) := by
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, ← mul_assoc]
  rw [hfin3] at hprod
  have hLHS : (X ^ 3 + C a * X ^ 2 + C b * X + C c : Polynomial ℚ).map (algebraMap ℚ L) =
      X ^ 3 + C (algebraMap ℚ L a) * X ^ 2 + C (algebraMap ℚ L b) * X + C (algebraMap ℚ L c) := by
    simp
  rw [hLHS] at hprod
  have hRHS : (X - C (d.roots 0)) * (X - C (d.roots 1)) * (X - C (d.roots 2)) =
      X ^ 3 + C (-(d.roots 0 + d.roots 1 + d.roots 2)) * X ^ 2 +
        C (d.roots 0 * d.roots 1 + d.roots 0 * d.roots 2 + d.roots 1 * d.roots 2) * X +
        C (-(d.roots 0 * d.roots 1 * d.roots 2)) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [hRHS] at hprod
  have ha_eq : algebraMap ℚ L a = -(d.roots 0 + d.roots 1 + d.roots 2) := by
    have h := congrArg (fun p => p.coeff 2) hprod
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h ⊢
    linear_combination h
  have hb_eq : algebraMap ℚ L b =
      d.roots 0 * d.roots 1 + d.roots 0 * d.roots 2 + d.roots 1 * d.roots 2 := by
    have h := congrArg (fun p => p.coeff 1) hprod
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h ⊢
    exact h
  have hγsq : γ ^ 2 = β := by
    simp only [γ, β, map_sub, map_pow, map_mul, map_ofNat]
    rw [ha_eq, hb_eq]
    ring
  have h2eq : (2 : ZMod 3) = -1 := by decide
  have hγ_eq : γ = d.roots 1 - d.roots (-1) := by rw [← h2eq]
  rcases (clause2 d).1 with ⟨_, _, hγnot, hγtop⟩
  rw [← hγ_eq] at hγnot hγtop
  exact ⟨hβ_mem, hγsq, hγnot, hγtop⟩

private lemma clause4b (p q : ℚ) {L : Type} [Field L] [Algebra ℚ L]
    (d : DihedralRootData 4 (X ^ 4 + C p * X ^ 2 + C q) L) :
    let β : L := -algebraMap ℚ L p - d.roots 0 ^ 2
    let γ : L := d.roots 1
    β ∈ stemField d ∧ γ ^ 2 = β ∧ γ ∉ stemField d ∧
      IntermediateField.adjoin ℚ ({d.roots 0, γ} : Set L) = ⊤ := by
  intro β γ
  have h2ne : (2 : L) ≠ 0 := two_ne_zero_of_rat_alg L
  have hβ_mem : β ∈ stemField d := by
    rw [mem_stemField_iff d]
    simp only [β, map_sub, map_neg, map_pow, AlgEquiv.commutes, d.refl_roots, neg_zero]
  have hγ_not : γ ∉ stemField d := by
    rw [mem_stemField_iff d]
    intro h
    rw [d.refl_roots] at h
    exact one_ne_neg_one_zmod 4 d.hn (d.roots_inj h).symm
  have hneg0_root :
      Polynomial.aeval (-d.roots 0) (X ^ 4 + C p * X ^ 2 + C q : Polynomial ℚ) = 0 := by
    have h0 := d.roots_spec 0
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0 ⊢
    linear_combination h0
  have hneg0_mem : -d.roots 0 ∈ Set.range d.roots := by
    rw [← rootSet_eq_range_of_roots d.monic d.deg d.roots d.roots_inj d.roots_spec,
      Polynomial.mem_rootSet_of_ne d.monic.ne_zero]
    exact hneg0_root
  rcases hneg0_mem with ⟨k, hk⟩
  have hr0_ne : d.roots 0 ≠ 0 := by
    intro h0
    have h1 : d.roots 1 = 0 := by
      have := congrArg d.rot h0
      rw [d.rot_roots, zero_add, map_zero] at this
      exact this
    have heq : (1 : ZMod 4) = 0 := d.roots_inj (h1.trans h0.symm)
    revert heq; decide
  have hk_neg : -k = k := by
    apply d.roots_inj
    rw [← d.refl_roots, hk, map_neg, d.refl_roots, neg_zero, ← hk]
  have hz4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
    intro z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hk_eq2 : k = 2 := by
    rcases hz4 k with rfl | rfl | rfl | rfl
    · exfalso
      have h20 : (2 : L) * d.roots 0 = 0 := by linear_combination hk
      exact hr0_ne ((mul_eq_zero.mp h20).resolve_left h2ne)
    · revert hk_neg; decide
    · rfl
    · revert hk_neg; decide
  have hr2 : d.roots 2 = -d.roots 0 := by rwa [hk_eq2] at hk
  have hr3 : d.roots 3 = -d.roots 1 := by
    have := congrArg d.rot hr2
    rw [d.rot_roots, map_neg, d.rot_roots, zero_add] at this
    have h21 : (2 : ZMod 4) + 1 = 3 := by decide
    rwa [h21] at this
  have hprod := f_map_eq_prod d
  have hfin4 : (∏ j : ZMod 4, (X - C (d.roots j))) =
      (X - C (d.roots 0)) * (X - C (d.roots 1)) * (X - C (d.roots 2)) * (X - C (d.roots 3)) := by
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  rw [hfin4, hr2, hr3] at hprod
  have hLHS : (X ^ 4 + C p * X ^ 2 + C q : Polynomial ℚ).map (algebraMap ℚ L) =
      X ^ 4 + C (algebraMap ℚ L p) * X ^ 2 + C (algebraMap ℚ L q) := by
    simp
  rw [hLHS] at hprod
  have hRHS : (X - C (d.roots 0)) * (X - C (d.roots 1)) *
      (X - C (-d.roots 0)) * (X - C (-d.roots 1)) =
      X ^ 4 + C (-(d.roots 0 ^ 2 + d.roots 1 ^ 2)) * X ^ 2 +
        C (d.roots 0 ^ 2 * d.roots 1 ^ 2) := by
    simp only [map_neg, map_add, map_mul, map_pow]
    ring
  rw [hRHS] at hprod
  have hp_eq : algebraMap ℚ L p = -(d.roots 0 ^ 2 + d.roots 1 ^ 2) := by
    have h := congrArg (fun r => r.coeff 2) hprod
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C] at h
    norm_num at h ⊢
    linear_combination h
  have hγsq : γ ^ 2 = β := by
    simp only [γ, β]
    rw [hp_eq]
    ring
  exact ⟨hβ_mem, hγsq, hγ_not, (adjoin_eq_top_iff_not_mem_stemField d γ).mpr hγ_not⟩

/-! ## Section 7: Clause 5 (Non-vacuity witness for `X^3 - 2`) -/

private lemma irred_X_cube_sub_two : Irreducible (X ^ 3 - C (2 : ℚ)) := by
  have hdeg : (X ^ 3 - C (2 : ℚ)).natDegree = 3 := Polynomial.natDegree_X_pow_sub_C
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro q hq
  have hmon : (X ^ 3 - C (2 : ℚ)).Monic := Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hroot : (X ^ 3 - C (2 : ℚ)).IsRoot q := (Polynomial.mem_roots hmon.ne_zero).mp hq
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hnum_eq : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hnd : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    rw [← hnd, div_pow, div_eq_iff (pow_ne_zero 3 hden_ne)] at hroot
    exact hroot
  have hint : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hnum_eq
  have hnat : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have h2num : 2 ∣ q.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 3, hnat⟩
  rcases h2num with ⟨k, hk⟩
  have hden3 : q.den ^ 3 = 4 * k ^ 3 := by
    rw [hk] at hnat
    linarith
  have h2den3 : 2 ∣ q.den ^ 3 := ⟨2 * k ^ 3, by linarith⟩
  have h2den : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2den3
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2den
  rw [q.reduced] at hgcd
  omega

private lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma perm_zmod3_closure :
    Subgroup.closure ({Equiv.addRight (1 : ZMod 3), Equiv.neg (ZMod 3)} :
      Set (Equiv.Perm (ZMod 3))) = ⊤ := by
  let r : Equiv.Perm (ZMod 3) := Equiv.addRight (1 : ZMod 3)
  let s : Equiv.Perm (ZMod 3) := Equiv.neg (ZMod 3)
  let G := Subgroup.closure ({r, s} : Set (Equiv.Perm (ZMod 3)))
  have hr : r ∈ G := Subgroup.subset_closure (Set.mem_insert _ _)
  have hs : s ∈ G := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [eq_top_iff]
  intro π _
  have hne01 : π 0 ≠ π 1 := fun h => by
    have := π.injective h; revert this; decide
  have hmem_case : ∀ (a b : ZMod 3), a ≠ b → π 0 = a → π 1 = b → π ∈ G := by
    intro a b hab h0 h1
    have h2 : ∀ (τ : Equiv.Perm (ZMod 3)), τ 0 = a → τ 1 = b → π = τ := by
      intro τ hτ0 hτ1
      ext x
      have h2_eq : π 2 = τ 2 := by
        have hπ20 : π 2 ≠ a := fun h => by
          have := π.injective (h.trans h0.symm); revert this; decide
        have hπ21 : π 2 ≠ b := fun h => by
          have := π.injective (h.trans h1.symm); revert this; decide
        have hτ20 : τ 2 ≠ a := fun h => by
          have := τ.injective (h.trans hτ0.symm); revert this; decide
        have hτ21 : τ 2 ≠ b := fun h => by
          have := τ.injective (h.trans hτ1.symm); revert this; decide
        rcases zmod3_cases a with rfl | rfl | rfl <;>
          rcases zmod3_cases b with rfl | rfl | rfl <;>
          rcases zmod3_cases (π 2) with hp | hp | hp <;>
          rcases zmod3_cases (τ 2) with ht | ht | ht <;>
          simp_all
      rcases zmod3_cases x with rfl | rfl | rfl
      · exact h0.trans hτ0.symm
      · exact h1.trans hτ1.symm
      · exact h2_eq
    rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
    · exact absurd rfl hab
    · rw [h2 1 rfl rfl]; exact one_mem G
    · rw [h2 s (by decide) (by decide)]; exact hs
    · rw [h2 (r * s) (by decide) (by decide)]; exact mul_mem hr hs
    · exact absurd rfl hab
    · rw [h2 r (by decide) (by decide)]; exact hr
    · rw [h2 (r * r) (by decide) (by decide)]; exact mul_mem hr hr
    · rw [h2 (r * r * s) (by decide) (by decide)]; exact mul_mem (mul_mem hr hr) hs
    · exact absurd rfl hab
  exact hmem_case (π 0) (π 1) hne01 rfl rfl

private lemma clause5 :
    Nonempty (DihedralRootData 3 (X ^ 3 - C (2 : ℚ))
      (X ^ 3 - C (2 : ℚ)).SplittingField) := by
  classical
  let f : Polynomial ℚ := X ^ 3 - C (2 : ℚ)
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hf_deg : f.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C
  have hf_irred : Irreducible f := irred_X_cube_sub_two
  have hf_split : f.IsSplittingField ℚ f.SplittingField :=
    Polynomial.IsSplittingField.splittingField f
  have : FiniteDimensional ℚ f.SplittingField :=
    Polynomial.IsSplittingField.finiteDimensional f.SplittingField f
  have : IsGalois ℚ f.SplittingField :=
    IsGalois.of_separable_splitting_field hf_irred.separable
  have hsplits : (f.map (algebraMap ℚ f.SplittingField)).Splits :=
    Polynomial.SplittingField.splits f
  have hnodup : (f.map (algebraMap ℚ f.SplittingField)).roots.Nodup :=
    Polynomial.nodup_roots hf_irred.separable.map
  have hcard_roots : (f.map (algebraMap ℚ f.SplittingField)).roots.card = 3 := by
    rw [← hsplits.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ f.SplittingField).injective, hf_deg]
  let S : Finset f.SplittingField := (f.map (algebraMap ℚ f.SplittingField)).roots.toFinset
  have hcard_S : S.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  let eS : ZMod 3 ≃ S := Fintype.equivOfCardEq (by simp [ZMod.card, hcard_S])
  let roots : ZMod 3 → f.SplittingField := fun k => (eS k).val
  have hr_inj : Function.Injective roots := Subtype.val_injective.comp eS.injective
  have hr_spec : ∀ k : ZMod 3, Polynomial.aeval (roots k) f = 0 := by
    intro k
    have hmem : roots k ∈ (f.map (algebraMap ℚ f.SplittingField)).roots :=
      Multiset.mem_toFinset.mp (eS k).prop
    have hroot := (Polynomial.mem_roots (hf_monic.map _).ne_zero).mp hmem
    rwa [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hroot
  have hrange : f.rootSet f.SplittingField = Set.range roots :=
    rootSet_eq_range_of_roots hf_monic hf_deg roots hr_inj hr_spec
  have hadj_top : Algebra.adjoin ℚ (Set.range roots) = ⊤ :=
    adjoin_range_roots_eq_top hf_monic hf_deg hf_split roots hr_inj hr_spec
  -- Action of Gal(L/Q) on ZMod 3
  have hex_root : ∀ (σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField) (k : ZMod 3),
      ∃ j : ZMod 3, roots j = σ (roots k) := by
    intro σ k
    have hroot : Polynomial.aeval (σ (roots k)) f = 0 := by
      have h1 := Polynomial.aeval_algHom_apply σ.toAlgHom (roots k) f
      change Polynomial.aeval (σ (roots k)) f = σ (Polynomial.aeval (roots k) f) at h1
      rw [h1, hr_spec k, map_zero]
    have hmem : σ (roots k) ∈ Set.range roots := by
      rw [← hrange, Polynomial.mem_rootSet_of_ne hf_monic.ne_zero]
      exact hroot
    exact hmem
  let actFun : (f.SplittingField ≃ₐ[ℚ] f.SplittingField) → ZMod 3 → ZMod 3 :=
    fun σ k => Classical.choose (hex_root σ k)
  have hact_spec : ∀ (σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField) (k : ZMod 3),
      roots (actFun σ k) = σ (roots k) :=
    fun σ k => Classical.choose_spec (hex_root σ k)
  have hact_mul : ∀ (σ τ : f.SplittingField ≃ₐ[ℚ] f.SplittingField) (k : ZMod 3),
      actFun (σ * τ) k = actFun σ (actFun τ k) := by
    intro σ τ k
    apply hr_inj
    rw [hact_spec, hact_spec, hact_spec, AlgEquiv.mul_apply]
  have hact_one : ∀ k : ZMod 3, actFun 1 k = k := by
    intro k
    apply hr_inj
    rw [hact_spec, AlgEquiv.one_apply]
  let φ : (f.SplittingField ≃ₐ[ℚ] f.SplittingField) →* Equiv.Perm (ZMod 3) :=
    { toFun := fun σ =>
        { toFun := actFun σ
          invFun := actFun σ⁻¹
          left_inv := fun k => by rw [← hact_mul, inv_mul_cancel, hact_one]
          right_inv := fun k => by rw [← hact_mul, mul_inv_cancel, hact_one] }
      map_one' := by ext k; exact hact_one k
      map_mul' := fun σ τ => by ext k; exact hact_mul σ τ k }
  have hφ_inj : Function.Injective φ := by
    intro σ τ h
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hadj_top
    rintro x ⟨k, rfl⟩
    have hk : actFun σ k = actFun τ k := congrFun (congrArg DFunLike.coe h) k
    change σ (roots k) = τ (roots k)
    rw [← hact_spec σ k, ← hact_spec τ k, hk]
  -- Show Nat.card (L ≃ₐ[ℚ] L) = 6
  have hcard_le : Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) ≤ 6 := by
    have hle := Nat.card_le_card_of_injective φ hφ_inj
    have hp : Nat.card (Equiv.Perm (ZMod 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ZMod.card]
      decide
    omega
  let K : IntermediateField ℚ f.SplittingField :=
    IntermediateField.adjoin ℚ ({roots 0} : Set f.SplittingField)
  have hint0 : IsIntegral ℚ (roots 0) := Algebra.IsIntegral.isIntegral (roots 0)
  have hmin0 : minpoly ℚ (roots 0) = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irred (hr_spec 0) hf_monic).symm
  have hfin_K : Module.finrank ℚ K = 3 := by
    rw [IntermediateField.adjoin.finrank hint0, hmin0, hf_deg]
  have htower : 3 * Module.finrank K f.SplittingField = Module.finrank ℚ f.SplittingField := by
    rw [← hfin_K]
    exact Module.finrank_mul_finrank ℚ K f.SplittingField
  have hKL_ne_one : Module.finrank K f.SplittingField ≠ 1 := by
    intro h1
    have hfin_eq : Module.finrank ℚ K.toSubmodule = Module.finrank ℚ f.SplittingField := by
      change Module.finrank ℚ K = Module.finrank ℚ f.SplittingField
      rw [← htower, h1, mul_one, hfin_K]
    have hKtop : K.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq hfin_eq
    have hr1_mem : roots 1 ∈ K := by
      change roots 1 ∈ K.toSubmodule
      rw [hKtop]
      trivial
    have hr0_mem : roots 0 ∈ K :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    let pb := IntermediateField.adjoin.powerBasis hint0
    have hpb_min : minpoly ℚ pb.gen = f := by
      apply (minpoly.eq_of_irreducible_of_monic hf_irred _ hf_monic).symm
      have hval : K.val pb.gen = roots 0 := by
        simp [pb]
      have h0_eq : K.val (Polynomial.aeval pb.gen f) = 0 := by
        rw [← Polynomial.aeval_algHom_apply K.val pb.gen f, hval, hr_spec 0]
      exact K.val.injective (h0_eq.trans (map_zero K.val).symm)
    let c : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹)
    have hc3 : c ^ 3 = 2 := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hfc : Polynomial.aeval c (minpoly ℚ pb.gen) = 0 := by
      rw [hpb_min]
      simp [f, hc3]
    let ψ : K →ₐ[ℚ] ℝ := pb.lift c hfc
    have hcube : ∀ (k : ZMod 3) (hk : roots k ∈ K), (ψ ⟨roots k, hk⟩) ^ 3 = 2 := by
      intro k hk
      have hrk3 : roots k ^ 3 = 2 := by
        have h := hr_spec k
        simp only [f, map_sub, map_pow, Polynomial.aeval_X, map_ofNat, sub_eq_zero] at h
        exact h
      have hK3 : (⟨roots k, hk⟩ : K) ^ 3 = (2 : K) := by
        apply Subtype.ext
        push_cast
        exact hrk3
      have hψ := congrArg ψ hK3
      simpa only [map_pow, map_ofNat] using hψ
    have hψ0 := hcube 0 hr0_mem
    have hψ1 := hcube 1 hr1_mem
    have heq_real : ψ ⟨roots 0, hr0_mem⟩ = ψ ⟨roots 1, hr1_mem⟩ := by
      set x := ψ ⟨roots 0, hr0_mem⟩
      set y := ψ ⟨roots 1, hr1_mem⟩
      have hfac : (x - y) * ((2 * x + y) ^ 2 + 3 * y ^ 2) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with hxy | hpos
      · linarith
      · have hy0 : y = 0 := by nlinarith
        rw [hy0] at hψ1
        norm_num at hψ1
    have hKeq : (⟨roots 0, hr0_mem⟩ : K) = ⟨roots 1, hr1_mem⟩ :=
      ψ.toRingHom.injective heq_real
    have hr01 : roots 0 = roots 1 := congrArg (fun z : K => (z : f.SplittingField)) hKeq
    have h01 : (0 : ZMod 3) = 1 := hr_inj hr01
    revert h01; decide
  have hKL_pos : 0 < Module.finrank K f.SplittingField := Module.finrank_pos
  have hcard_gal : Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) = 6 := by
    have hgal := IsGalois.card_aut_eq_finrank ℚ f.SplittingField
    omega
  have hφ_bij : Function.Bijective φ := by
    have : Fintype (f.SplittingField ≃ₐ[ℚ] f.SplittingField) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hφ_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_gal]
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ZMod.card]
    decide
  rcases hφ_bij.2 (Equiv.addRight (1 : ZMod 3)) with ⟨rot, hrot⟩
  rcases hφ_bij.2 (Equiv.neg (ZMod 3)) with ⟨refl, hrefl⟩
  have hrot_roots : ∀ k : ZMod 3, rot (roots k) = roots (k + 1) := by
    intro k
    rw [← hact_spec rot k]
    congr 1
    exact congrFun (congrArg DFunLike.coe hrot) k
  have hrefl_roots : ∀ k : ZMod 3, refl (roots k) = roots (-k) := by
    intro k
    rw [← hact_spec refl k]
    congr 1
    exact congrFun (congrArg DFunLike.coe hrefl) k
  have hgal_gen : Subgroup.closure ({rot, refl} :
      Set (f.SplittingField ≃ₐ[ℚ] f.SplittingField)) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    have hmem_im : φ σ ∈ Subgroup.closure
        ({Equiv.addRight (1 : ZMod 3), Equiv.neg (ZMod 3)} : Set (Equiv.Perm (ZMod 3))) := by
      rw [perm_zmod3_closure]
      trivial
    have him_eq : Subgroup.map φ (Subgroup.closure ({rot, refl} :
        Set (f.SplittingField ≃ₐ[ℚ] f.SplittingField))) =
        Subgroup.closure ({Equiv.addRight (1 : ZMod 3), Equiv.neg (ZMod 3)} :
          Set (Equiv.Perm (ZMod 3))) := by
      rw [MonoidHom.map_closure, Set.image_pair, hrot, hrefl]
    rw [← him_eq, Subgroup.mem_map] at hmem_im
    rcases hmem_im with ⟨τ, hτ, hφeq⟩
    rw [hφ_inj hφeq] at hτ
    exact hτ
  exact ⟨{
    hn := le_rfl
    monic := hf_monic
    irred := hf_irred
    deg := hf_deg
    isSplitting := hf_split
    roots := roots
    roots_inj := hr_inj
    roots_spec := hr_spec
    rot := rot
    refl := refl
    rot_roots := hrot_roots
    refl_roots := hrefl_roots
    gal_gen := hgal_gen
  }⟩

end DihedralCore

end OMA_mo_350238_c2

theorem OMA.solution : type_of% @OMA.S_mo_350238_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ hn
    exact OMA_mo_350238_c2.clause1_parity n hn
  · intro n _ f L _ _ d
    exact OMA_mo_350238_c2.clause1_disc d
  · intro n _ f L _ _ d
    exact OMA_mo_350238_c2.clause2 d
  · intro n _ f L _ _ d
    exact OMA_mo_350238_c2.clause3 d
  · intro a b c L _ _ d
    exact OMA_mo_350238_c2.clause4a a b c d
  · intro p q L _ _ d
    exact OMA_mo_350238_c2.clause4b p q d
  · exact OMA_mo_350238_c2.clause5
