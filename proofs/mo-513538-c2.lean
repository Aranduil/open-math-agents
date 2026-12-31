import OMAStatements.S_mo_513538_c2

namespace OMA.Mo513538C2Proof

open OMA.S_mo_513538_c2

/-! ### Section 1: Blocks `[s * s, (s + 1) * (s + 1))` and the cut `cut n` -/

private lemma mem_rule {E : ℕ → Finset (Finset ℕ)} {S : Finset ℕ} :
    S ∈ ruleFamily E ↔ ∀ n ∈ S,
      (S.filter (· < cut n)).card = cut n ∨
        ((∀ X ∈ E (Nat.sqrt n), ∀ Y ∈ E (Nat.sqrt n), X ∩ Y ∈ E (Nat.sqrt n)) ∧
          S.filter (· < cut n) ∈ E (Nat.sqrt n)) :=
  Iff.rfl

private lemma filter_lt_subset_range (S : Finset ℕ) (t : ℕ) :
    S.filter (· < t) ⊆ Finset.range t := by
  intro x hx
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2

private lemma filter_lt_eq_range_of_card {S : Finset ℕ} {t : ℕ}
    (h : (S.filter (· < t)).card = t) : S.filter (· < t) = Finset.range t :=
  Finset.eq_of_subset_of_card_le (filter_lt_subset_range S t) (by rw [Finset.card_range, h])

private lemma lt_cut (n : ℕ) : n < cut n := by
  unfold cut
  exact Nat.lt_succ_sqrt n

private lemma cut_le_cut_of_lt {n m : ℕ} (h : n < cut m) : cut n ≤ cut m := by
  unfold cut at h ⊢
  have h1 : Nat.sqrt n < Nat.sqrt m + 1 := Nat.sqrt_lt.mpr h
  exact Nat.mul_self_le_mul_self (by omega)

private lemma cut_le_of_lt_sq {n s : ℕ} (h : n < s * s) : cut n ≤ s * s := by
  unfold cut
  have h1 : Nat.sqrt n < s := Nat.sqrt_lt.mpr h
  exact Nat.mul_self_le_mul_self (by omega)

private lemma sqrt_eq_of_block {s n : ℕ} (h1 : s * s ≤ n) (h2 : n < s * s + (2 * s + 1)) :
    Nat.sqrt n = s := by
  have h3 : n < (s + 1) * (s + 1) := by
    have : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by ring
    omega
  exact (Nat.eq_sqrt.mpr ⟨h1, h3⟩).symm

/-! ### Section 2: `∅`, intersections and covering for any rule family -/

private lemma empty_mem_rule (E : ℕ → Finset (Finset ℕ)) : ∅ ∈ ruleFamily E := by
  rw [mem_rule]
  intro n hn
  simp at hn

private lemma inter_mem_rule (E : ℕ → Finset (Finset ℕ)) {S T : Finset ℕ}
    (hS : S ∈ ruleFamily E) (hT : T ∈ ruleFamily E) : S ∩ T ∈ ruleFamily E := by
  rw [mem_rule] at hS hT ⊢
  intro n hn
  rw [Finset.mem_inter] at hn
  have hfilt : (S ∩ T).filter (· < cut n) = S.filter (· < cut n) ∩ T.filter (· < cut n) :=
    Finset.filter_inter_distrib _ _ _
  rw [hfilt]
  rcases hS n hn.1 with hSf | ⟨hcl, hSE⟩ <;> rcases hT n hn.2 with hTf | ⟨hcl', hTE⟩
  · left
    rw [filter_lt_eq_range_of_card hSf, filter_lt_eq_range_of_card hTf, Finset.inter_self,
      Finset.card_range]
  · right
    refine ⟨hcl', ?_⟩
    rw [filter_lt_eq_range_of_card hSf, Finset.inter_eq_right.mpr (filter_lt_subset_range _ _)]
    exact hTE
  · right
    refine ⟨hcl, ?_⟩
    rw [filter_lt_eq_range_of_card hTf, Finset.inter_eq_left.mpr (filter_lt_subset_range _ _)]
    exact hSE
  · right
    exact ⟨hcl, hcl _ hSE _ hTE⟩

private lemma range_cut_mem_rule (E : ℕ → Finset (Finset ℕ)) (m : ℕ) :
    Finset.range (cut m) ∈ ruleFamily E := by
  rw [mem_rule]
  intro n hn
  left
  have hle := cut_le_cut_of_lt (Finset.mem_range.mp hn)
  have hf : (Finset.range (cut m)).filter (· < cut n) = Finset.range (cut n) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

private lemma cover_rule (E : ℕ → Finset (Finset ℕ)) (A : Finset ℕ) :
    ∃ C ∈ ruleFamily E, A ⊆ C :=
  ⟨Finset.range (cut (A.sup id)), range_cut_mem_rule E _, fun _ hx =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) (lt_cut _))⟩

/-! ### Section 3: Binary encoding of finite sets (from the parent pair's proof) -/

private def encodeFinset (B : Finset ℕ) : ℕ :=
  ∑ x ∈ B, 2 ^ x

private lemma testBit_two_pow_add_of_false {a b : ℕ} (hb : b.testBit a = false) (i : ℕ) :
    (2 ^ a + b).testBit i = (decide (a = i) || b.testBit i) := by
  induction a generalizing b i with
  | zero =>
    have hb0 : b % 2 = 0 := by
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hb
      omega
    cases i with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or, decide_eq_true_eq]
      omega
    | succ j =>
      simp only [pow_zero, Nat.testBit_succ, Nat.zero_ne_add_one, decide_false, Bool.false_or]
      have hdiv : (1 + b) / 2 = b / 2 := by omega
      rw [hdiv]
  | succ a' ih =>
    have hb' : (b / 2).testBit a' = false := by
      rwa [← Nat.testBit_succ]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.succ_ne_zero, decide_false, Bool.false_or]
      have hmod : (2 ^ (a' + 1) + b) % 2 = b % 2 := by
        rw [pow_succ]
        omega
      rw [hmod]
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (2 ^ (a' + 1) + b) / 2 = 2 ^ a' + b / 2 := by
        rw [pow_succ]
        omega
      rw [hdiv, ih hb' j]
      simp only [Nat.add_right_cancel_iff]

private lemma testBit_encodeFinset (B : Finset ℕ) (i : ℕ) :
    (encodeFinset B).testBit i = decide (i ∈ B) := by
  classical
  induction B using Finset.induction_on generalizing i with
  | empty =>
    simp [encodeFinset]
  | @insert a s has ih =>
    have hsum : encodeFinset (insert a s) = 2 ^ a + encodeFinset s := by
      simp [encodeFinset, Finset.sum_insert has]
    rw [hsum]
    have hfa : (encodeFinset s).testBit a = false := by
      rw [ih a]
      simp [has]
    rw [testBit_two_pow_add_of_false hfa i, ih i]
    by_cases hia : i = a
    · subst hia
      simp
    · have hai : a ≠ i := Ne.symm hia
      simp [hia, hai]

private lemma decodeFinset_encodeFinset (B : Finset ℕ) :
    decodeFinset (encodeFinset B) = B := by
  ext i
  simp only [decodeFinset, Finset.mem_filter, Finset.mem_range, testBit_encodeFinset,
    decide_eq_true_eq, and_iff_right_iff_imp]
  intro hi
  have h1 : i < 2 ^ i := Nat.lt_two_pow_self
  have h2 : 2 ^ i ≤ encodeFinset B :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  omega

private lemma sum_range_two_pow_lt (N : ℕ) : ∑ i ∈ Finset.range N, 2 ^ i < 2 ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma encodeFinset_lt_two_pow {I : Finset ℕ} {N : ℕ} (hI : I ⊆ Finset.range N) :
    encodeFinset I < 2 ^ N := by
  calc
    encodeFinset I = ∑ i ∈ I, 2 ^ i := rfl
    _ ≤ ∑ i ∈ Finset.range N, 2 ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => Nat.zero_le _)
    _ < 2 ^ N := sum_range_two_pow_lt N

private lemma getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]


private lemma getD_append_range'' {l₁ : List ℕ} {m k r : ℕ} (hr : r < k) :
    (l₁ ++ List.range' m k).getD (l₁.length + r) 0 = m + r := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_add_right l₁.length r)]
  simp only [Nat.add_sub_cancel_left]
  have hlen : r < (List.range' m k).length := by simpa using hr
  rw [List.getElem?_eq_getElem hlen, List.getElem_range']
  simp

/-! ### Section 4: Placing the new points (from the parent pair's proof) -/

private noncomputable def extMap (A S : Finset ℕ) (f : ℕ → ℕ) {k : ℕ}
    (e : {x // x ∈ A \ S} ≃ Fin (k + 1)) (m : ℕ) (x : ℕ) : ℕ :=
  open Classical in
  if x ∈ S then f x
  else if h : x ∈ A \ S then m + (e ⟨x, h⟩).val
  else x

private lemma extMap_eq_on_S {A S : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (e : {x // x ∈ A \ S} ≃ Fin (k + 1)) (m : ℕ) :
    Set.EqOn (extMap A S f e m) f (S : Set ℕ) := by
  intro x hx
  have hx' : x ∈ S := hx
  simp only [extMap, if_pos hx']

private lemma extMap_of_sdiff {A S : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (e : {x // x ∈ A \ S} ≃ Fin (k + 1)) (m : ℕ) {x : ℕ} (hx : x ∈ A \ S) :
    extMap A S f e m x = m + (e ⟨x, hx⟩).val := by
  have hxnotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
  simp only [extMap, if_neg hxnotS, dif_pos hx]

private lemma extMap_bijOn {A S B : Finset ℕ} {f : ℕ → ℕ} {k m : ℕ}
    (hSA : S ⊆ A)
    (hf : Set.BijOn f (S : Set ℕ) (B : Set ℕ))
    (hBm : B ⊆ Finset.range m)
    (e : {x // x ∈ A \ S} ≃ Fin (k + 1)) :
    Set.BijOn (extMap A S f e m) (A : Set ℕ)
      (((B ∪ Finset.Ico m (m + k + 1) : Finset ℕ) : Set ℕ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hxA : x ∈ A := hx
    by_cases hxS : x ∈ S
    · rw [extMap_eq_on_S e m hxS]
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hf.mapsTo hxS))
    · have hxs : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hxA, hxS⟩
      rw [extMap_of_sdiff e m hxs]
      have hlt : (e ⟨x, hxs⟩).val < k + 1 := (e ⟨x, hxs⟩).isLt
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx₁A : x₁ ∈ A := hx₁
    have hx₂A : x₂ ∈ A := hx₂
    by_cases h1 : x₁ ∈ S
    · by_cases h2 : x₂ ∈ S
      · rw [extMap_eq_on_S e m h1, extMap_eq_on_S e m h2] at heq
        exact hf.injOn h1 h2 heq
      · exfalso
        have h2s : x₂ ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx₂A, h2⟩
        rw [extMap_eq_on_S e m h1, extMap_of_sdiff e m h2s] at heq
        have hlt := Finset.mem_range.mp (hBm (hf.mapsTo h1))
        omega
    · by_cases h2 : x₂ ∈ S
      · exfalso
        have h1s : x₁ ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx₁A, h1⟩
        rw [extMap_of_sdiff e m h1s, extMap_eq_on_S e m h2] at heq
        have hlt := Finset.mem_range.mp (hBm (hf.mapsTo h2))
        omega
      · have h1s : x₁ ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx₁A, h1⟩
        have h2s : x₂ ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx₂A, h2⟩
        rw [extMap_of_sdiff e m h1s, extMap_of_sdiff e m h2s] at heq
        have hval : (e ⟨x₁, h1s⟩).val = (e ⟨x₂, h2s⟩).val := by omega
        have he_eq : e ⟨x₁, h1s⟩ = e ⟨x₂, h2s⟩ := Fin.ext hval
        have hsub_eq := e.injective he_eq
        exact congrArg Subtype.val hsub_eq
  · intro y hy
    have hy' : y ∈ B ∪ Finset.Ico m (m + k + 1) := hy
    rw [Finset.mem_union] at hy'
    rcases hy' with hyB | hyF
    · rcases hf.surjOn hyB with ⟨x, hxS, rfl⟩
      refine ⟨x, Finset.mem_coe.mpr (hSA hxS), ?_⟩
      exact extMap_eq_on_S e m hxS
    · rw [Finset.mem_Ico] at hyF
      have hr : y - m < k + 1 := by omega
      let a := e.symm ⟨y - m, hr⟩
      have haA : a.val ∈ A := (Finset.mem_sdiff.mp a.property).1
      refine ⟨a.val, Finset.mem_coe.mpr haA, ?_⟩
      rw [extMap_of_sdiff e m a.property]
      have hea : e ⟨a.val, a.property⟩ = ⟨y - m, hr⟩ := by
        simp [a]
      rw [hea]
      dsimp only
      omega


private lemma image_inter_of_injOn {A R₁ R₂ : Finset ℕ} {g : ℕ → ℕ}
    (h1 : R₁ ⊆ A) (h2 : R₂ ⊆ A) (hinj : Set.InjOn g (A : Set ℕ)) :
    (R₁ ∩ R₂).image g = R₁.image g ∩ R₂.image g := by
  ext y
  simp only [Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
    exact ⟨⟨a, ha1, rfl⟩, ⟨a, ha2, rfl⟩⟩
  · rintro ⟨⟨a₁, ha1, rfl⟩, ⟨a₂, ha2, heq⟩⟩
    have haeq : a₂ = a₁ := hinj (h2 ha2) (h1 ha1) heq
    subst haeq
    exact ⟨a₂, ⟨ha1, ha2⟩, rfl⟩

private lemma image_eq_of_bijOn {A C : Finset ℕ} {g : ℕ → ℕ}
    (hbij : Set.BijOn g (A : Set ℕ) (C : Set ℕ)) :
    A.image g = C := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact hbij.mapsTo ha
  · intro hy
    rcases hbij.surjOn hy with ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

private lemma eq_of_image_eq_of_injOn {A R₁ R₂ : Finset ℕ} {g : ℕ → ℕ}
    (h1 : R₁ ⊆ A) (h2 : R₂ ⊆ A) (hinj : Set.InjOn g (A : Set ℕ))
    (heq : R₁.image g = R₂.image g) :
    R₁ = R₂ := by
  ext a
  constructor
  · intro ha1
    have hmem : g a ∈ R₂.image g := by
      rw [← heq]
      exact Finset.mem_image_of_mem g ha1
    rcases Finset.mem_image.mp hmem with ⟨a', ha2, hg⟩
    have haeq : a' = a := hinj (h2 ha2) (h1 ha1) hg
    rwa [← haeq]
  · intro ha2
    have hmem : g a ∈ R₁.image g := by
      rw [heq]
      exact Finset.mem_image_of_mem g ha2
    rcases Finset.mem_image.mp hmem with ⟨a', ha1, hg⟩
    have haeq : a' = a := hinj (h1 ha1) (h2 ha2) hg
    rwa [← haeq]

/-! ### Section 5: The extension property for any coding -/

private lemma extension_rule {base : ℕ → Finset ℕ} {size : ℕ → ℕ} {fam : ℕ → Finset (Finset ℕ)}
    (hc : IsCoding base size fam) :
    ∀ (A : Finset ℕ) (F : Family A) (S : Finset ℕ), S ∈ F.members →
      ∀ B ∈ ruleFamily fam, ∀ f : LocalIso (F.members : Set (Finset ℕ)) (ruleFamily fam) S B,
        ∃ C ∈ ruleFamily fam, ∃ g : LocalIso (F.members : Set (Finset ℕ)) (ruleFamily fam) A C,
          Set.EqOn g.pointMap f.pointMap (S : Set ℕ) := by
  classical
  obtain ⟨hbase, hsize, -, hocc⟩ := hc
  intro A F S hSF B hBU f
  by_cases hSA_eq : S = A
  · subst hSA_eq
    exact ⟨B, hBU, f, Set.eqOn_refl _ _⟩
  have hSA : S ⊆ A := F.subset_ground hSF
  have hne : (A \ S).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun hAS => hSA_eq (Finset.Subset.antisymm hSA hAS))
  have hcard_pos : 0 < (A \ S).card := Finset.card_pos.mpr hne
  set k := (A \ S).card - 1
  have hk : (A \ S).card = k + 1 := by omega
  have hcard_sub : Fintype.card {x // x ∈ A \ S} = k + 1 := by
    rw [Fintype.card_coe]
    exact hk
  let e : {x // x ∈ A \ S} ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hcard_sub
  -- the template: old part through `f`, new part by the offsets `e`; it does not depend on `s`
  let off : ℕ → ℕ := extMap A S f.pointMap e 0
  let T : Finset (Finset ℕ × Finset ℕ) :=
    F.members.image (fun X => ((X ∩ S).image f.pointMap, (X \ S).image off))
  have hT : ∀ p ∈ T, p.1 ⊆ B ∧ p.2 ⊆ Finset.range (k + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨X, hXF, rfl⟩
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact f.bijOn.mapsTo (Finset.mem_inter.mp hx).2
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxs : x ∈ A \ S :=
        Finset.mem_sdiff.mpr ⟨F.subset_ground hXF (Finset.mem_sdiff.mp hx).1,
          (Finset.mem_sdiff.mp hx).2⟩
      rw [Finset.mem_range]
      change extMap A S f.pointMap e 0 x < k + 1
      rw [extMap_of_sdiff e 0 hxs]
      have := (e ⟨x, hxs⟩).isLt
      omega
  obtain ⟨s, hBs, hks, hfs⟩ := hocc B (k + 1) T (by omega) hT
  set m := s * s with hm
  have hBm : B ⊆ Finset.range m := hBs ▸ hbase s
  have hk2 : k + 1 ≤ 2 * s + 1 := hks ▸ (hsize s).2
  set g := extMap A S f.pointMap e m with hg
  have hbij : Set.BijOn g (A : Set ℕ) (((B ∪ Finset.Ico m (m + k + 1) : Finset ℕ) : Set ℕ)) :=
    extMap_bijOn hSA f.bijOn hBm e
  set C := B ∪ Finset.Ico m (m + k + 1) with hC
  have hAg : A.image g = C := image_eq_of_bijOn hbij
  have hplace : ∀ X ⊆ A,
      (X ∩ S).image f.pointMap ∪ ((X \ S).image off).image (m + ·) = X.image g := by
    intro X hXA
    rw [Finset.image_image]
    ext y
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, Finset.mem_sdiff,
      Function.comp]
    constructor
    · rintro (⟨x, ⟨hxX, hxS⟩, rfl⟩ | ⟨x, ⟨hxX, hxS⟩, rfl⟩)
      · exact ⟨x, hxX, extMap_eq_on_S e m hxS⟩
      · have hxs : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hXA hxX, hxS⟩
        refine ⟨x, hxX, ?_⟩
        change extMap A S f.pointMap e m x = m + extMap A S f.pointMap e 0 x
        rw [extMap_of_sdiff e m hxs, extMap_of_sdiff e 0 hxs]
        omega
    · rintro ⟨x, hxX, rfl⟩
      by_cases hxS : x ∈ S
      · left
        exact ⟨x, ⟨hxX, hxS⟩, (extMap_eq_on_S e m hxS).symm⟩
      · right
        have hxs : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hXA hxX, hxS⟩
        refine ⟨x, ⟨hxX, hxS⟩, ?_⟩
        change m + extMap A S f.pointMap e 0 x = extMap A S f.pointMap e m x
        rw [extMap_of_sdiff e m hxs, extMap_of_sdiff e 0 hxs]
        omega
  have hfam : fam s = F.members.image (fun X => X.image g) := by
    rw [hfs]
    unfold place
    rw [Finset.image_image]
    apply Finset.image_congr
    intro X hX
    exact hplace X (F.subset_ground hX)
  have hcl : ∀ X ∈ fam s, ∀ Y ∈ fam s, X ∩ Y ∈ fam s := by
    intro X hX Y hY
    rw [hfam] at hX hY ⊢
    rcases Finset.mem_image.mp hX with ⟨R₁, hR1, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨R₂, hR2, rfl⟩
    exact Finset.mem_image.mpr ⟨R₁ ∩ R₂, F.inter_mem hR1 hR2,
      image_inter_of_injOn (F.subset_ground hR1) (F.subset_ground hR2) hbij.injOn⟩
  have hsq_id : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by ring
  have hC_lt : ∀ y ∈ C, y < (s + 1) * (s + 1) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hyB | hyI
    · have := Finset.mem_range.mp (hBm hyB)
      omega
    · have := Finset.mem_Ico.mp hyI
      omega
  -- the new points lie in block `s`
  have hnew : ∀ x ∈ A \ S, m ≤ g x ∧ g x < m + k + 1 := by
    intro x hxs
    rw [hg, extMap_of_sdiff e m hxs]
    have := (e ⟨x, hxs⟩).isLt
    omega
  have hsqrt_new : ∀ x ∈ A \ S, Nat.sqrt (g x) = s := by
    intro x hxs
    obtain ⟨h1, h2⟩ := hnew x hxs
    exact sqrt_eq_of_block (by omega) (by omega)
  have hcut_new : ∀ x ∈ A \ S, cut (g x) = (s + 1) * (s + 1) := by
    intro x hxs
    unfold cut
    rw [hsqrt_new x hxs]
  have hmem : ∀ R : Finset ℕ, R ⊆ A → (R ∈ F.members ↔ R.image g ∈ ruleFamily fam) := by
    intro R hRA
    have hYC : R.image g ⊆ C := hAg ▸ Finset.image_subset_image hRA
    have hfilt_top : ∀ x ∈ A \ S,
        (R.image g).filter (· < cut (g x)) = R.image g := by
      intro x hxs
      apply Finset.filter_true_of_mem
      intro y hy
      rw [hcut_new x hxs]
      exact hC_lt y (hYC hy)
    constructor
    · intro hRF
      rw [mem_rule]
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hxR, rfl⟩
      by_cases hxS : x ∈ S
      · -- an old point: the rule at `g x` only sees the old part `f (R ∩ S)`
        have hR0F : R ∩ S ∈ F.members := F.inter_mem hRF hSF
        have hY0 : (R ∩ S).image f.pointMap ∈ ruleFamily fam :=
          (f.mem_iff (R ∩ S) Finset.inter_subset_right).mp hR0F
        have hgx : g x = f.pointMap x := extMap_eq_on_S e m hxS
        have hxB : f.pointMap x ∈ B := f.bijOn.mapsTo hxS
        have hcutm : cut (g x) ≤ m := by
          rw [hgx]
          exact cut_le_of_lt_sq (Finset.mem_range.mp (hBm hxB))
        have hfilt : (R.image g).filter (· < cut (g x)) =
            ((R ∩ S).image f.pointMap).filter (· < cut (g x)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
          constructor
          · rintro ⟨⟨x', hx'R, rfl⟩, hlt⟩
            by_cases hx'S : x' ∈ S
            · exact ⟨⟨x', ⟨hx'R, hx'S⟩, (extMap_eq_on_S e m hx'S).symm⟩, hlt⟩
            · exfalso
              have hx's : x' ∈ A \ S := Finset.mem_sdiff.mpr ⟨hRA hx'R, hx'S⟩
              have := (hnew x' hx's).1
              omega
          · rintro ⟨⟨x', ⟨hx'R, hx'S⟩, rfl⟩, hlt⟩
            exact ⟨⟨x', hx'R, extMap_eq_on_S e m hx'S⟩, hlt⟩
        have hn0 : g x ∈ (R ∩ S).image f.pointMap := by
          rw [hgx]
          exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hxR, hxS⟩)
        rw [hfilt]
        exact (mem_rule.mp hY0) (g x) hn0
      · -- a new point: the part below the cut is all of `R.image g`, a member of `fam s`
        have hxs : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hRA hxR, hxS⟩
        right
        rw [hfilt_top x hxs, hsqrt_new x hxs]
        refine ⟨hcl, ?_⟩
        rw [hfam]
        exact Finset.mem_image_of_mem _ hRF
    · intro hY
      by_cases hRS : R ⊆ S
      · have himg : R.image g = R.image f.pointMap :=
          Finset.image_congr (fun x hx => extMap_eq_on_S e m (hRS hx))
        rw [himg] at hY
        exact (f.mem_iff R hRS).mpr hY
      · obtain ⟨x, hxR, hxS⟩ := Finset.not_subset.mp hRS
        have hxs : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hRA hxR, hxS⟩
        rcases (mem_rule.mp hY) (g x) (Finset.mem_image_of_mem g hxR) with hfull | ⟨_, hE⟩
        · rw [hfilt_top x hxs, hcut_new x hxs] at hfull
          have hCcard : C.card ≤ (s + 1) * (s + 1) := by
            calc C.card ≤ (Finset.range ((s + 1) * (s + 1))).card :=
                  Finset.card_le_card (fun y hy => Finset.mem_range.mpr (hC_lt y hy))
              _ = (s + 1) * (s + 1) := Finset.card_range _
          have hYeq : R.image g = C :=
            Finset.eq_of_subset_of_card_le hYC (by rw [hfull]; exact hCcard)
          have hRA_eq : R = A :=
            eq_of_image_eq_of_injOn hRA (Finset.Subset.refl A) hbij.injOn (hYeq.trans hAg.symm)
          rw [hRA_eq]
          exact F.ground_mem
        · rw [hfilt_top x hxs, hsqrt_new x hxs, hfam] at hE
          rcases Finset.mem_image.mp hE with ⟨R', hR'F, hR'eq⟩
          have hReq : R = R' :=
            eq_of_image_eq_of_injOn hRA (F.subset_ground hR'F) hbij.injOn hR'eq.symm
          rw [hReq]
          exact hR'F
  have hCU : C ∈ ruleFamily fam := by
    rw [← hAg]
    exact (hmem A (Finset.Subset.refl A)).mp F.ground_mem
  exact ⟨C, hCU, ⟨g, hbij, hmem⟩, extMap_eq_on_S e m⟩

/-! ### Section 6: The binary coding is a coding -/

private lemma base_binary (s : ℕ) : blockBase s ⊆ Finset.range (s * s) := by
  intro x hx
  simp only [blockBase, decodeFinset, Finset.mem_filter, Finset.mem_range] at hx ⊢
  have h1 : x < s := lt_of_lt_of_le hx.1 (Nat.unpair_left_le s)
  exact lt_of_lt_of_le h1 (Nat.le_mul_self s)

private lemma size_binary (s : ℕ) : 1 ≤ blockSize s ∧ blockSize s ≤ 2 * s + 1 := by
  have h1 := Nat.unpair_left_le (Nat.unpair s).2
  have h2 := Nat.unpair_right_le s
  unfold blockSize
  omega

private lemma mem_of_mem_subsetOfMask {l : List ℕ} {j x : ℕ} (hx : x ∈ subsetOfMask l j) :
    x ∈ l := by
  simp only [subsetOfMask, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
  rcases hx with ⟨i, ⟨hi, _⟩, rfl⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma fam_sub_binary (s : ℕ) : ∀ X ∈ blockFamily s,
    X ⊆ blockBase s ∪ Finset.Ico (s * s) (s * s + blockSize s) := by
  intro X hX x hx
  simp only [blockFamily, decodeFamily, Finset.mem_image] at hX
  rcases hX with ⟨j, _, rfl⟩
  have hxl := mem_of_mem_subsetOfMask hx
  simp only [blockElems, List.mem_append, Finset.mem_sort, List.mem_range'_1] at hxl
  rcases hxl with hxB | hxN
  · exact Finset.mem_union_left _ hxB
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr hxN)

/-- Positions, in the list `B` (increasing) followed by the new points, of the set `p.1 ∪ (new
points with offsets p.2)`. They depend on `B` and `p` only, not on the block. -/
private def idxSet (B : Finset ℕ) (p : Finset ℕ × Finset ℕ) : Finset ℕ :=
  ((Finset.range B.card).filter (fun i => (B.sort (· ≤ ·)).getD i 0 ∈ p.1)) ∪
    p.2.image (B.card + ·)

private lemma idxSet_subset_range {B : Finset ℕ} {k : ℕ} {p : Finset ℕ × Finset ℕ}
    (h2 : p.2 ⊆ Finset.range k) : idxSet B p ⊆ Finset.range (B.card + k) := by
  intro i hi
  simp only [idxSet, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
    Finset.mem_image] at hi ⊢
  rcases hi with ⟨hi, _⟩ | ⟨r, hr, rfl⟩
  · omega
  · have := Finset.mem_range.mp (h2 hr)
    omega

private lemma subsetOfMask_idxSet {B : Finset ℕ} {k m : ℕ} {p : Finset ℕ × Finset ℕ}
    (h1 : p.1 ⊆ B) (h2 : p.2 ⊆ Finset.range k) :
    subsetOfMask (B.sort (· ≤ ·) ++ List.range' m k) (encodeFinset (idxSet B p)) =
      p.1 ∪ p.2.image (m + ·) := by
  have hlB : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort (· ≤ ·)
  have hlen : (B.sort (· ≤ ·) ++ List.range' m k).length = B.card + k := by
    simp [hlB]
  ext x
  simp only [subsetOfMask, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    testBit_encodeFinset, decide_eq_true_eq, hlen, Finset.mem_union]
  constructor
  · rintro ⟨i, ⟨hi, hiI⟩, rfl⟩
    simp only [idxSet, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image] at hiI
    rcases hiI with ⟨hiB, hmem⟩ | ⟨r, hr, rfl⟩
    · left
      rw [getD_append_left (by omega : i < (B.sort (· ≤ ·)).length)]
      exact hmem
    · right
      have hrk := Finset.mem_range.mp (h2 hr)
      refine ⟨r, hr, ?_⟩
      rw [← hlB, getD_append_range'' hrk]
  · rintro (hx1 | ⟨r, hr, rfl⟩)
    · have hmemlB : x ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (h1 hx1)
      rcases List.mem_iff_getElem.mp hmemlB with ⟨i, hiL, hgeti⟩
      have hgetD : (B.sort (· ≤ ·)).getD i 0 = x := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some,
          hgeti]
      refine ⟨i, ⟨by omega, ?_⟩, ?_⟩
      · simp only [idxSet, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        left
        exact ⟨by omega, by rw [hgetD]; exact hx1⟩
      · rw [getD_append_left hiL, hgetD]
    · have hrk := Finset.mem_range.mp (h2 hr)
      refine ⟨B.card + r, ⟨by omega, ?_⟩, ?_⟩
      · simp only [idxSet, Finset.mem_union, Finset.mem_image]
        right
        exact ⟨r, hr, rfl⟩
      · rw [← hlB, getD_append_range'' hrk]

private lemma occurs_binary : ∀ (B : Finset ℕ) (k : ℕ) (T : Finset (Finset ℕ × Finset ℕ)),
    1 ≤ k → (∀ p ∈ T, p.1 ⊆ B ∧ p.2 ⊆ Finset.range k) →
      ∃ s, blockBase s = B ∧ blockSize s = k ∧ blockFamily s = place s T := by
  intro B k T hk hT
  let μ := encodeFinset (T.image (fun p => encodeFinset (idxSet B p)))
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.pair (encodeFinset B) (Nat.pair (k - 1) μ) := ⟨_, rfl⟩
  have hu1 : (Nat.unpair s).1 = encodeFinset B := by rw [hs, Nat.unpair_pair]
  have hu2 : (Nat.unpair s).2 = Nat.pair (k - 1) μ := by rw [hs, Nat.unpair_pair]
  have hbase : blockBase s = B := by
    rw [blockBase, hu1, decodeFinset_encodeFinset]
  have hsize : blockSize s = k := by
    rw [blockSize, hu2, Nat.unpair_pair]
    omega
  refine ⟨s, hbase, hsize, ?_⟩
  have helems : blockElems s = B.sort (· ≤ ·) ++ List.range' (s * s) k := by
    rw [blockElems, hbase, hsize]
  have hμ : (Nat.unpair (Nat.unpair s).2).2 = μ := by rw [hu2, Nat.unpair_pair]
  have hlen : (B.sort (· ≤ ·) ++ List.range' (s * s) k).length = B.card + k := by
    simp [Finset.length_sort]
  unfold blockFamily decodeFamily
  rw [helems, hμ]
  have hfilt : (Finset.range (2 ^ (B.sort (· ≤ ·) ++ List.range' (s * s) k).length)).filter
      (fun j => μ.testBit j) = T.image (fun p => encodeFinset (idxSet B p)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, μ, testBit_encodeFinset, decide_eq_true_eq,
      and_iff_right_iff_imp, Finset.mem_image]
    rintro ⟨p, hp, rfl⟩
    rw [hlen]
    exact encodeFinset_lt_two_pow (idxSet_subset_range (hT p hp).2)
  rw [hfilt, Finset.image_image]
  unfold place
  apply Finset.image_congr
  intro p hp
  exact subsetOfMask_idxSet (hT p hp).1 (hT p hp).2

private lemma isCoding_binary : IsCoding blockBase blockSize blockFamily :=
  ⟨base_binary, size_binary, fam_sub_binary, occurs_binary⟩

private lemma mem_universal_iff (S : Finset ℕ) : S ∈ universalFamily ↔
    ∀ n ∈ S,
      (S.filter (· < cut n)).card = cut n ∨
        ((∀ X ∈ blockFamily (Nat.sqrt n), ∀ Y ∈ blockFamily (Nat.sqrt n),
            X ∩ Y ∈ blockFamily (Nat.sqrt n)) ∧
          S.filter (· < cut n) ∈ blockFamily (Nat.sqrt n)) := by
  change memUniversal S = true ↔ _
  unfold memUniversal
  exact decide_eq_true_iff

private lemma universal_eq_rule : universalFamily = ruleFamily blockFamily := by
  ext S
  rw [mem_universal_iff, mem_rule]

/-! ### Section 7: Back-and-forth engine (from the parent pair's proof) -/

private def emptyLocalIso (F G : Set (Finset ℕ)) (hF0 : ∅ ∈ F) (hG0 : ∅ ∈ G) :
    LocalIso F G ∅ ∅ where
  pointMap := id
  bijOn := Set.bijOn_id _
  mem_iff := by
    intro S hS
    have hSe : S = ∅ := Finset.subset_empty.mp hS
    subst hSe
    simp [hF0, hG0]


private noncomputable def principalFamily (U : Set (Finset ℕ))
    (hU0 : ∅ ∈ U) (hUinter : ∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U)
    (A : Finset ℕ) (hA : A ∈ U) : Family A :=
  open Classical in
  { members := A.powerset.filter (fun S => S ∈ U)
    empty_mem := by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.empty_subset A, hU0⟩
    ground_mem := by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.refl A, hA⟩
    subset_ground := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      exact hS.1
    inter_mem := by
      intro S T hS hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS hT ⊢
      exact ⟨Finset.Subset.trans Finset.inter_subset_left hS.1, hUinter S hS.2 T hT.2⟩ }

private lemma mem_principalFamily_iff {U : Set (Finset ℕ)}
    {hU0 : ∅ ∈ U} {hUinter : ∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U}
    {A : Finset ℕ} {hA : A ∈ U} {S : Finset ℕ} :
    S ∈ (principalFamily U hU0 hUinter A hA).members ↔ S ⊆ A ∧ S ∈ U := by
  classical
  simp only [principalFamily, Finset.mem_filter, Finset.mem_powerset]

private noncomputable def localIsoInv {U₁ U₂ : Set (Finset ℕ)} {A B : Finset ℕ}
    (f : LocalIso U₁ U₂ A B) (y : ℕ) : ℕ :=
  open Classical in
  if h : ∃ x ∈ A, f.pointMap x = y then Classical.choose h else 0

private lemma localIsoInv_mem {U₁ U₂ : Set (Finset ℕ)} {A B : Finset ℕ}
    (f : LocalIso U₁ U₂ A B) {y : ℕ} (hy : y ∈ B) :
    localIsoInv f y ∈ A := by
  classical
  have hex : ∃ x ∈ A, f.pointMap x = y := by
    rcases f.bijOn.surjOn hy with ⟨x, hx, hfx⟩
    exact ⟨x, hx, hfx⟩
  simp only [localIsoInv, dif_pos hex]
  exact (Classical.choose_spec hex).1

private lemma pointMap_localIsoInv {U₁ U₂ : Set (Finset ℕ)} {A B : Finset ℕ}
    (f : LocalIso U₁ U₂ A B) {y : ℕ} (hy : y ∈ B) :
    f.pointMap (localIsoInv f y) = y := by
  classical
  have hex : ∃ x ∈ A, f.pointMap x = y := by
    rcases f.bijOn.surjOn hy with ⟨x, hx, hfx⟩
    exact ⟨x, hx, hfx⟩
  simp only [localIsoInv, dif_pos hex]
  exact (Classical.choose_spec hex).2

private lemma localIsoInv_pointMap {U₁ U₂ : Set (Finset ℕ)} {A B : Finset ℕ}
    (f : LocalIso U₁ U₂ A B) {x : ℕ} (hx : x ∈ A) :
    localIsoInv f (f.pointMap x) = x := by
  classical
  have hex : ∃ x' ∈ A, f.pointMap x' = f.pointMap x := ⟨x, hx, rfl⟩
  simp only [localIsoInv, dif_pos hex]
  have hspec := Classical.choose_spec hex
  exact f.bijOn.injOn hspec.1 hx hspec.2

private noncomputable def localIsoSymm {U₁ U₂ : Set (Finset ℕ)} {A B : Finset ℕ}
    (f : LocalIso U₁ U₂ A B) : LocalIso U₂ U₁ B A where
  pointMap := localIsoInv f
  bijOn := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      exact localIsoInv_mem f hy
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := pointMap_localIsoInv f hy₁
      have h2 := pointMap_localIsoInv f hy₂
      rw [← h1, heq, h2]
    · intro x hx
      exact ⟨f.pointMap x, f.bijOn.mapsTo hx, localIsoInv_pointMap f hx⟩
  mem_iff := by
    intro T hTB
    have hSA : T.image (localIsoInv f) ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hyT, rfl⟩
      exact localIsoInv_mem f (hTB hyT)
    have hback : (T.image (localIsoInv f)).image f.pointMap = T := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨y', hy'T, rfl⟩, rfl⟩
        rw [pointMap_localIsoInv f (hTB hy'T)]
        exact hy'T
      · intro hyT
        exact ⟨localIsoInv f y, ⟨y, hyT, rfl⟩, pointMap_localIsoInv f (hTB hyT)⟩
    have hiff := f.mem_iff (T.image (localIsoInv f)) hSA
    rw [hback] at hiff
    exact hiff.symm

private structure BFState (U₁ U₂ : Set (Finset ℕ)) where
  A : Finset ℕ
  B : Finset ℕ
  hA : A ∈ U₁
  hB : B ∈ U₂
  iso : LocalIso U₁ U₂ A B

private lemma bf_step_forward {U₁ U₂ : Set (Finset ℕ)}
    (hU₁ : FraisseAxioms U₁) (hU₂ : FraisseAxioms U₂)
    (st : BFState U₁ U₂) (r : ℕ) :
    ∃ st' : BFState U₁ U₂,
      st.A ⊆ st'.A ∧ r ∈ st'.A ∧ st.B ⊆ st'.B ∧
      Set.EqOn st'.iso.pointMap st.iso.pointMap (st.A : Set ℕ) := by
  rcases hU₁ with ⟨hU10, hU1inter, hU1dir, _⟩
  rcases hU₂ with ⟨_, _, _, hU2ext⟩
  rcases hU1dir (insert r st.A) with ⟨A', hA', hsub_ins⟩
  have hAA' : st.A ⊆ A' := Finset.Subset.trans (Finset.subset_insert r st.A) hsub_ins
  have hrA' : r ∈ A' := hsub_ins (Finset.mem_insert_self r st.A)
  let F := principalFamily U₁ hU10 hU1inter A' hA'
  have hAF : st.A ∈ F.members := mem_principalFamily_iff.mpr ⟨hAA', st.hA⟩
  let fF : LocalIso (F.members : Set (Finset ℕ)) U₂ st.A st.B := {
    pointMap := st.iso.pointMap
    bijOn := st.iso.bijOn
    mem_iff := by
      intro S hS
      have hmem : S ∈ (F.members : Set (Finset ℕ)) ↔ S ∈ U₁ := by
        simp only [Finset.mem_coe, F, mem_principalFamily_iff]
        exact and_iff_right (Finset.Subset.trans hS hAA')
      rw [hmem]
      exact st.iso.mem_iff S hS
  }
  rcases hU2ext A' F st.A hAF st.B st.hB fF with ⟨B', hB', gF, heq⟩
  let g : LocalIso U₁ U₂ A' B' := {
    pointMap := gF.pointMap
    bijOn := gF.bijOn
    mem_iff := by
      intro S hS
      have hmem : S ∈ (F.members : Set (Finset ℕ)) ↔ S ∈ U₁ := by
        simp only [Finset.mem_coe, F, mem_principalFamily_iff]
        exact and_iff_right hS
      rw [← hmem]
      exact gF.mem_iff S hS
  }
  have hBB' : st.B ⊆ B' := by
    intro y hyB
    rcases st.iso.bijOn.surjOn hyB with ⟨x, hxA, rfl⟩
    have hxA' : x ∈ A' := hAA' hxA
    have hgx : g.pointMap x = st.iso.pointMap x := heq hxA
    rw [← hgx]
    exact g.bijOn.mapsTo hxA'
  exact ⟨⟨A', B', hA', hB', g⟩, hAA', hrA', hBB', heq⟩

private lemma bf_step_backward {U₁ U₂ : Set (Finset ℕ)}
    (hU₁ : FraisseAxioms U₁) (hU₂ : FraisseAxioms U₂)
    (st : BFState U₁ U₂) (r : ℕ) :
    ∃ st' : BFState U₁ U₂,
      st.A ⊆ st'.A ∧ st.B ⊆ st'.B ∧ r ∈ st'.B ∧
      Set.EqOn st'.iso.pointMap st.iso.pointMap (st.A : Set ℕ) := by
  let rev : BFState U₂ U₁ := ⟨st.B, st.A, st.hB, st.hA, localIsoSymm st.iso⟩
  rcases bf_step_forward hU₂ hU₁ rev r with ⟨rev', hBB', hrB', hAA', heq_inv⟩
  let st' : BFState U₁ U₂ := ⟨rev'.B, rev'.A, rev'.hB, rev'.hA, localIsoSymm rev'.iso⟩
  have heq : Set.EqOn st'.iso.pointMap st.iso.pointMap (st.A : Set ℕ) := by
    intro x hxA
    have hyB : st.iso.pointMap x ∈ st.B := st.iso.bijOn.mapsTo hxA
    have hyB' : st.iso.pointMap x ∈ rev'.A := hBB' hyB
    have hrev_y : rev'.iso.pointMap (st.iso.pointMap x) = x := by
      have h1 : rev'.iso.pointMap (st.iso.pointMap x) = localIsoInv st.iso (st.iso.pointMap x) :=
        heq_inv hyB
      rw [h1, localIsoInv_pointMap st.iso hxA]
    change localIsoInv rev'.iso x = st.iso.pointMap x
    calc
      localIsoInv rev'.iso x
          = localIsoInv rev'.iso (rev'.iso.pointMap (st.iso.pointMap x)) := by rw [hrev_y]
      _ = st.iso.pointMap x := localIsoInv_pointMap rev'.iso hyB'
  exact ⟨st', hAA', hBB', hrB', heq⟩

private lemma back_and_forth {U₁ U₂ : Set (Finset ℕ)}
    (hU₁ : FraisseAxioms U₁) (hU₂ : FraisseAxioms U₂)
    {A₀ B₀ : Finset ℕ} (hA₀ : A₀ ∈ U₁) (hB₀ : B₀ ∈ U₂)
    (f₀ : LocalIso U₁ U₂ A₀ B₀) :
    ∃ σ : Equiv.Perm ℕ,
      Set.EqOn σ f₀.pointMap (A₀ : Set ℕ) ∧
      ∀ S : Finset ℕ, S ∈ U₁ ↔ S.image σ ∈ U₂ := by
  let stepEven : BFState U₁ U₂ → ℕ → BFState U₁ U₂ :=
    fun st r => Classical.choose (bf_step_forward hU₁ hU₂ st r)
  let stepOdd : BFState U₁ U₂ → ℕ → BFState U₁ U₂ :=
    fun st r => Classical.choose (bf_step_backward hU₁ hU₂ st r)
  let seq : ℕ → BFState U₁ U₂ := fun t =>
    Nat.rec ⟨A₀, B₀, hA₀, hB₀, f₀⟩
      (fun k cur => if k % 2 = 0 then stepEven cur (k / 2) else stepOdd cur (k / 2)) t
  have hstep_one : ∀ k : ℕ,
      (seq k).A ⊆ (seq (k + 1)).A ∧
      (seq k).B ⊆ (seq (k + 1)).B ∧
      Set.EqOn (seq (k + 1)).iso.pointMap (seq k).iso.pointMap ((seq k).A : Set ℕ) := by
    intro k
    have hnext : seq (k + 1) =
        if k % 2 = 0 then stepEven (seq k) (k / 2) else stepOdd (seq k) (k / 2) := rfl
    rw [hnext]
    by_cases hk : k % 2 = 0
    · rw [if_pos hk]
      rcases Classical.choose_spec (bf_step_forward hU₁ hU₂ (seq k) (k / 2)) with
        ⟨hAsub, _, hBsub, heq⟩
      exact ⟨hAsub, hBsub, heq⟩
    · rw [if_neg hk]
      rcases Classical.choose_spec (bf_step_backward hU₁ hU₂ (seq k) (k / 2)) with
        ⟨hAsub, hBsub, _, heq⟩
      exact ⟨hAsub, hBsub, heq⟩
  have heven_mem : ∀ r : ℕ, r ∈ (seq (2 * r + 1)).A := by
    intro r
    have hmod : (2 * r) % 2 = 0 := by omega
    have hdiv : (2 * r) / 2 = r := by omega
    rcases Classical.choose_spec (bf_step_forward hU₁ hU₂ (seq (2 * r)) r) with
      ⟨_, hrA, _, _⟩
    change r ∈ (if (2 * r) % 2 = 0 then stepEven (seq (2 * r)) ((2 * r) / 2)
      else stepOdd (seq (2 * r)) ((2 * r) / 2)).A
    rw [if_pos hmod, hdiv]
    exact hrA
  have hodd_mem : ∀ r : ℕ, r ∈ (seq (2 * r + 2)).B := by
    intro r
    have hmod : ¬ (2 * r + 1) % 2 = 0 := by omega
    have hdiv : (2 * r + 1) / 2 = r := by omega
    rcases Classical.choose_spec (bf_step_backward hU₁ hU₂ (seq (2 * r + 1)) r) with
      ⟨_, _, hrB, _⟩
    change r ∈ (if (2 * r + 1) % 2 = 0 then stepEven (seq (2 * r + 1)) ((2 * r + 1) / 2)
      else stepOdd (seq (2 * r + 1)) ((2 * r + 1) / 2)).B
    rw [if_neg hmod, hdiv]
    exact hrB
  have hmono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      (seq t₁).A ⊆ (seq t₂).A ∧
      (seq t₁).B ⊆ (seq t₂).B ∧
      Set.EqOn (seq t₂).iso.pointMap (seq t₁).iso.pointMap ((seq t₁).A : Set ℕ) := by
    intro t₁ t₂ hle
    induction hle with
    | refl =>
      exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, Set.eqOn_refl _ _⟩
    | @step k htk ih =>
      rcases ih with ⟨hAsub, hBsub, heq⟩
      rcases hstep_one k with ⟨hAsub', hBsub', heq'⟩
      refine ⟨Finset.Subset.trans hAsub hAsub', Finset.Subset.trans hBsub hBsub', ?_⟩
      intro x hx
      have hx' : x ∈ (seq k).A := hAsub hx
      rw [heq' hx', heq hx]
  have hmono_inv : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      Set.EqOn (localIsoInv (seq t₂).iso) (localIsoInv (seq t₁).iso) ((seq t₁).B : Set ℕ) := by
    intro t₁ t₂ hle y hy
    rcases hmono hle with ⟨hAsub, _, heq⟩
    let x := localIsoInv (seq t₁).iso y
    have hx1 : x ∈ (seq t₁).A := localIsoInv_mem (seq t₁).iso hy
    have hx2 : x ∈ (seq t₂).A := hAsub hx1
    have hfx : (seq t₂).iso.pointMap x = y := by
      rw [heq hx1]
      exact pointMap_localIsoInv (seq t₁).iso hy
    calc
      localIsoInv (seq t₂).iso y
          = localIsoInv (seq t₂).iso ((seq t₂).iso.pointMap x) := by rw [hfx]
      _ = x := localIsoInv_pointMap (seq t₂).iso hx2
  let toFun : ℕ → ℕ := fun x => (seq (2 * x + 1)).iso.pointMap x
  let invFun : ℕ → ℕ := fun y => localIsoInv (seq (2 * y + 2)).iso y
  have hcoh_to : ∀ (t : ℕ) {x : ℕ}, x ∈ (seq t).A → toFun x = (seq t).iso.pointMap x := by
    intro t x hxt
    let T := max t (2 * x + 1)
    have h1 := (hmono (le_max_left t (2 * x + 1))).2.2 hxt
    have h2 := (hmono (le_max_right t (2 * x + 1))).2.2 (heven_mem x)
    exact h2.symm.trans h1
  have hcoh_inv : ∀ (t : ℕ) {y : ℕ}, y ∈ (seq t).B → invFun y = localIsoInv (seq t).iso y := by
    intro t y hyt
    let T := max t (2 * y + 2)
    have h1 := hmono_inv (le_max_left t (2 * y + 2)) hyt
    have h2 := hmono_inv (le_max_right t (2 * y + 2)) (hodd_mem y)
    exact h2.symm.trans h1
  let σ : Equiv.Perm ℕ := {
    toFun := toFun
    invFun := invFun
    left_inv := by
      intro x
      have hxA : x ∈ (seq (2 * x + 1)).A := heven_mem x
      have hyB : toFun x ∈ (seq (2 * x + 1)).B := (seq (2 * x + 1)).iso.bijOn.mapsTo hxA
      rw [hcoh_inv (2 * x + 1) hyB]
      exact localIsoInv_pointMap (seq (2 * x + 1)).iso hxA
    right_inv := by
      intro y
      have hyB : y ∈ (seq (2 * y + 2)).B := hodd_mem y
      have hxA : invFun y ∈ (seq (2 * y + 2)).A := localIsoInv_mem (seq (2 * y + 2)).iso hyB
      rw [hcoh_to (2 * y + 2) hxA]
      exact pointMap_localIsoInv (seq (2 * y + 2)).iso hyB
  }
  refine ⟨σ, ?_, ?_⟩
  · intro x hx0
    exact hcoh_to 0 hx0
  · intro S
    let t := 2 * S.sup id + 1
    have hSt : S ⊆ (seq t).A := by
      intro x hxS
      have hxle : x ≤ S.sup id := Finset.le_sup (f := id) hxS
      have hle : 2 * x + 1 ≤ t := by omega
      exact (hmono hle).1 (heven_mem x)
    have himg : S.image σ = S.image (seq t).iso.pointMap := by
      apply Finset.image_congr
      intro x hxS
      exact hcoh_to t (hSt hxS)
    rw [himg]
    exact (seq t).iso.mem_iff S hSt

/-! ### Section 8: Assemble `main_proof` -/

private lemma limitProps_of_axioms {U : Set (Finset ℕ)} (hU : FraisseAxioms U) :
    FraisseLimitProps U := by
  refine ⟨hU, ?_, ?_⟩
  · intro A F
    rcases hU.2.2.2 A F ∅ F.empty_mem ∅ hU.1
        (emptyLocalIso (F.members : Set (Finset ℕ)) U F.empty_mem hU.1) with ⟨B, hB, g, _⟩
    exact ⟨B, hB, ⟨g⟩⟩
  · intro A hA B hB f
    exact back_and_forth hU hU hA hB f

private lemma limit_rule {base : ℕ → Finset ℕ} {size : ℕ → ℕ} {fam : ℕ → Finset (Finset ℕ)}
    (hc : IsCoding base size fam) : FraisseLimitProps (ruleFamily fam) :=
  limitProps_of_axioms ⟨empty_mem_rule fam, fun _ hS _ hT => inter_mem_rule fam hS hT,
    cover_rule fam, extension_rule hc⟩

theorem main_proof :
    (∀ (base : ℕ → Finset ℕ) (size : ℕ → ℕ) (fam : ℕ → Finset (Finset ℕ)),
      IsCoding base size fam → FraisseLimitProps (ruleFamily fam)) ∧
    (IsCoding blockBase blockSize blockFamily ∧
      universalFamily = ruleFamily blockFamily ∧
      ∀ S : Finset ℕ, S ∈ universalFamily ↔
        ∀ n ∈ S,
          (S.filter (· < cut n)).card = cut n ∨
            ((∀ X ∈ blockFamily (Nat.sqrt n), ∀ Y ∈ blockFamily (Nat.sqrt n),
                X ∩ Y ∈ blockFamily (Nat.sqrt n)) ∧
              S.filter (· < cut n) ∈ blockFamily (Nat.sqrt n))) ∧
    FraisseLimitProps universalFamily ∧
    (∀ U₁ U₂ : Set (Finset ℕ), FraisseAxioms U₁ → FraisseAxioms U₂ →
      ∃ σ : Equiv.Perm ℕ, ∀ S : Finset ℕ, S ∈ U₁ ↔ S.image σ ∈ U₂) := by
  refine ⟨fun _ _ _ hc => limit_rule hc, ⟨isCoding_binary, universal_eq_rule, mem_universal_iff⟩,
    ?_, ?_⟩
  · rw [universal_eq_rule]
    exact limit_rule isCoding_binary
  · intro U₁ U₂ hU₁ hU₂
    rcases back_and_forth hU₁ hU₂ hU₁.1 hU₂.1 (emptyLocalIso U₁ U₂ hU₁.1 hU₂.1) with ⟨σ, _, hσ⟩
    exact ⟨σ, hσ⟩

end OMA.Mo513538C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_513538_c2.main :=
  OMA.Mo513538C2Proof.main_proof
