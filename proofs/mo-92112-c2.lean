import OMAStatements.S_mo_92112_c2

open OMA.S_mo_92112_c2
open scoped BigOperators

private theorem small {F : Type*} [Field F] {k n : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) (s : Finset (Fin n)) (hs : s.card ≤ k) :
    Module.finrank F (vSpan a k s) = s.card := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let b : Fin s.card → F := fun i => a (e i)
  let L : (Fin k → F) →ₗ[F] (Fin s.card → F) :=
    LinearMap.funLeft F F (Fin.castLE hs)
  have hdet : (Matrix.vandermonde b).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (ha.comp (Subtype.val_injective.comp e.injective))
  have hi : LinearIndependent F (fun i : Fin s.card => vCol k (b i)) := by
    apply LinearIndependent.of_comp L
    exact Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have he : Set.range (fun i : Fin s.card => vCol k (b i)) =
      (fun j => vCol k (a j)) '' (s : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, (e i).property, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, he⟩ := e.surjective ⟨j, hj⟩
      exact ⟨i, congrArg (fun q : s => vCol k (a q)) he⟩
  rw [vSpan, ← he, finrank_span_eq_card hi, Fintype.card_fin]

private theorem spark {F : Type*} [Field F] {k n : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) (s : Finset (Fin n)) :
    Module.finrank F (vSpan a k s) = min k s.card := by
  rcases le_total s.card k with h | h
  · rw [min_eq_right h, small ha s h]
  · obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h
    rw [min_eq_left h]
    apply le_antisymm
    · simpa using Submodule.finrank_le (vSpan a k s)
    · have hle : vSpan a k t ≤ vSpan a k s :=
        Submodule.span_mono (Set.image_mono hts)
      calc
        k = t.card := ht.symm
        _ = Module.finrank F (vSpan a k t) := (small ha t ht.le).symm
        _ ≤ Module.finrank F (vSpan a k s) := Submodule.finrank_mono hle

private theorem grass {F : Type*} [Field F] {k n : ℕ} (f : Fin n → Fin k → F)
    (s t : Finset (Fin n)) :
    Module.finrank F ((Submodule.span F (f '' (s : Set (Fin n))) ⊓
      Submodule.span F (f '' (t : Set (Fin n))) : Submodule F (Fin k → F))) =
    Module.finrank F (Submodule.span F (f '' (s : Set (Fin n)))) +
    Module.finrank F (Submodule.span F (f '' (t : Set (Fin n)))) -
    Module.finrank F (Submodule.span F (f '' (↑(s ∪ t) : Set (Fin n)))) := by
  rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span F (f '' (s : Set (Fin n)))) (Submodule.span F (f '' (t : Set (Fin n))))
  omega

private theorem two {F : Type*} [Field F] {k n : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) (s t : Finset (Fin n)) :
    Module.finrank F ((vSpan a k s ⊓ vSpan a k t : Submodule F (Fin k → F))) =
      min k s.card + min k t.card - min k (s ∪ t).card := by
  have hg := grass (fun j => vCol k (a j)) s t
  change Module.finrank F ((vSpan a k s ⊓ vSpan a k t : Submodule F (Fin k → F))) =
    Module.finrank F (vSpan a k s) + Module.finrank F (vSpan a k t) -
      Module.finrank F (vSpan a k (s ∪ t)) at hg
  rwa [spark ha, spark ha, spark ha] at hg

private theorem pairMem {F : Type*} [Field F] (a : Fin 6 → F) (i j : Fin 6) (u v : F) :
    u • vCol 3 (a i) + v • vCol 3 (a j) ∈ vSpan a 3 {i, j} :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp, rfl⟩))

private def goodNodes {F : Type*} [Field F] : Fin 6 → F := ![0, 5, 10, 15, 20, 9]
private def badNodes {F : Type*} [Field F] : Fin 6 → F := ![0, 1, 2, 3, 4, 5]

private theorem goodRank {F : Type*} [Field F] (h : (22 : F) ≠ 0) :
    1 ≤ Module.finrank F ((vSpan goodNodes 3 {0, 1} ⊓ vSpan goodNodes 3 {2, 3} ⊓
      vSpan goodNodes 3 {4, 5} : Submodule F (Fin 3 → F))) := by
  let w : Fin 3 → F := ![22, 165, 825]
  have h₁ := pairMem (goodNodes : Fin 6 → F) 0 1 (-11) 33
  have h₂ := pairMem (goodNodes : Fin 6 → F) 2 3 33 (-11)
  have h₃ := pairMem (goodNodes : Fin 6 → F) 4 5 (-3) 25
  have e₁ : (-11 : F) • vCol 3 (goodNodes 0) + (33 : F) • vCol 3 (goodNodes 1) = w := by
    ext r
    fin_cases r <;> norm_num [goodNodes, w, vCol, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Fin.val_mk] <;> ring
  have e₂ : (33 : F) • vCol 3 (goodNodes 2) + (-11 : F) • vCol 3 (goodNodes 3) = w := by
    ext r
    fin_cases r <;> norm_num [goodNodes, w, vCol, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Fin.val_mk] <;> ring
  have e₃ : (-3 : F) • vCol 3 (goodNodes 4) + (25 : F) • vCol 3 (goodNodes 5) = w := by
    have h5 : goodNodes (F := F) 5 = 9 := rfl
    rw [h5]
    ext r
    fin_cases r <;> norm_num [goodNodes, w, vCol, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Fin.val_mk] <;> ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [e₃] at h₃
  have hw : w ≠ 0 := fun he => h (congrFun he 0)
  apply Nat.succ_le_of_lt
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨w, ⟨⟨h₁, h₂⟩, h₃⟩⟩, fun he => hw (congrArg Subtype.val he)⟩

private theorem plane {F : Type*} [Field F] (a : Fin 6 → F) (i j : Fin 6)
    (w : Fin 3 → F) (hw : w ∈ vSpan a 3 {i, j}) :
    a i * a j * w 0 - (a i + a j) * w 1 + w 2 = 0 := by
  let L : (Fin 3 → F) →ₗ[F] F :=
    (a i * a j) • LinearMap.proj 0 - (a i + a j) • LinearMap.proj 1 + LinearMap.proj 2
  have hh : vSpan a 3 {i, j} ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl <;> simp [L, vCol] <;> ring
  exact hh hw

private theorem badRank {F : Type*} [Field F] (h : (2 : F) ≠ 0) :
    (vSpan badNodes 3 {0, 1} ⊓ vSpan badNodes 3 {2, 3} ⊓ vSpan badNodes 3 {4, 5} : Submodule F (Fin 3 → F)) = ⊥ := by
  apply bot_unique
  intro w hw
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hw
  have a := plane (badNodes : Fin 6 → F) 0 1 w h₁
  have b := plane (badNodes : Fin 6 → F) 2 3 w h₂
  have c := plane (badNodes : Fin 6 → F) 4 5 w h₃
  have h5 : badNodes (F := F) 5 = 5 := rfl
  rw [h5] at c
  norm_num [badNodes, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Fin.val_mk] at a b c
  have x : w 0 = 0 := by
    apply (mul_eq_zero.mp (_ : (2 : F)^3 * w 0 = 0)).resolve_left (pow_ne_zero _ h)
    linear_combination c - 2 * b + a
  have y : w 1 = 0 := by
    apply (mul_eq_zero.mp (_ : (2 : F)^2 * w 1 = 0)).resolve_left (pow_ne_zero _ h)
    linear_combination a - b + 6 * x
  have z : w 2 = 0 := by linear_combination a + y
  have hw0 : w = 0 := funext fun r => by fin_cases r <;> assumption
  simpa [hw0]

private theorem nodesInj {F : Type*} [Field F] (a : Fin 6 → ℕ)
    (ha : ∀ i j, i ≠ j → a j ≤ a i → 0 < a i - a j ∧
      (a i - a j ≤ 11 ∨ a i - a j = 15 ∨ a i - a j = 20))
    (h : ∀ d : ℕ, 0 < d → d ≤ 11 → (d : F) ≠ 0) :
    Function.Injective (fun i => (a i : F)) := by
  have h15 : (15 : F) ≠ 0 := by
    convert mul_ne_zero (h 3 (by decide) (by decide)) (h 5 (by decide) (by decide)) using 1 <;> norm_num
  have h20 : (20 : F) ≠ 0 := by
    convert mul_ne_zero (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) using 1 <;> norm_num
  have step (i j : Fin 6) (hne : i ≠ j) (hle : a j ≤ a i) (he : (a i : F) = (a j : F)) : False := by
    have hz : ((a i - a j : ℕ) : F) = 0 := by rw [Nat.cast_sub hle, he, sub_self]
    obtain ⟨hp, hb | hb | hb⟩ := ha i j hne hle
    · exact h _ hp hb hz
    · rw [hb] at hz
      exact h15 hz
    · rw [hb] at hz
      exact h20 hz
  intro i j he
  by_contra hne
  rcases le_total (a j) (a i) with hl | hl
  · exact step i j hne hl he
  · exact step j i (fun hji => hne hji.symm) hl he.symm

private theorem goodInj {F : Type*} [Field F]
    (h : ∀ d : ℕ, 0 < d → d ≤ 11 → (d : F) ≠ 0) :
    Function.Injective (goodNodes : Fin 6 → F) := by
  let a : Fin 6 → ℕ := ![0, 5, 10, 15, 20, 9]
  have he : goodNodes (F := F) = fun i => (a i : F) := by
    funext i
    fin_cases i <;> norm_num [goodNodes, badNodes, a, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one]
  rw [he]
  exact nodesInj a (by decide) h

private theorem badInj {F : Type*} [Field F]
    (h : ∀ d : ℕ, 0 < d → d ≤ 11 → (d : F) ≠ 0) :
    Function.Injective (badNodes : Fin 6 → F) := by
  let a : Fin 6 → ℕ := ![0, 1, 2, 3, 4, 5]
  have he : badNodes (F := F) = fun i => (a i : F) := by
    funext i
    fin_cases i <;> norm_num [goodNodes, badNodes, a, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one]
  rw [he]
  exact nodesInj a (by decide) h

theorem OMA.solution : type_of% @OMA.S_mo_92112_c2.main := by
  refine ⟨fun F _ k n a ha s => spark ha s, fun F _ k n a ha s t => two ha s t, ?_, ?_, ?_, ?_⟩
  · intro F _ k n a ha M hM s t
    rw [two ha]
    have hg := grass (fun j r => M r j) s t
    change Module.finrank F ((colSpan M s ⊓ colSpan M t : Submodule F (Fin k → F))) =
      Module.finrank F (colSpan M s) + Module.finrank F (colSpan M t) -
        Module.finrank F (colSpan M (s ∪ t)) at hg
    rw [hM, hM, hM] at hg
    exact hg.symm
  · intro F _ k n a ha s t h
    have hi : vSpan a k (s ∩ t) ≤ vSpan a k s ⊓ vSpan a k t :=
      le_inf (Submodule.span_mono (Set.image_mono Finset.inter_subset_left))
        (Submodule.span_mono (Set.image_mono Finset.inter_subset_right))
    symm
    apply Submodule.eq_of_le_of_finrank_le hi
    have hst := Finset.card_union_add_card_inter s t
    have hs := Finset.card_le_card (Finset.subset_union_left (s₂ := t) (s₁ := s))
    have ht := Finset.card_le_card (Finset.subset_union_right (s₁ := s) (s₂ := t))
    have hz := Finset.card_le_card (Finset.inter_subset_left (s₁ := s) (s₂ := t))
    rw [two ha, spark ha, min_eq_right h, min_eq_right (hs.trans h),
      min_eq_right (ht.trans h), min_eq_right (hz.trans (hs.trans h))]
    omega
  · dsimp only
    constructor
    · exact ⟨goodNodes, goodInj (fun d hd _ => Nat.cast_ne_zero.mpr (by omega)), goodRank (by decide : (22 : ℚ) ≠ 0)⟩
    · intro p hp hp'
      letI : Fact (Nat.Prime p) := ⟨hp⟩
      have hn (d : ℕ) (hd : 0 < d) (hu : d ≤ 11) : (d : ZMod p) ≠ 0 := by
        intro hz
        have hh := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d p).mp hz)
        omega
      exact ⟨⟨goodNodes, goodInj hn, goodRank (by
        convert mul_ne_zero (hn 2 (by decide) (by decide)) (hn 11 (by decide) (by decide)) using 1 <;> norm_num)⟩,
        ⟨badNodes, badInj hn, badRank (hn 2 (by decide) (by decide))⟩⟩
  · intro p hp x y s t hxy he hm
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    subst t
    have hz : s * (x - y) = 0 := by rw [mul_sub, hm, sub_self]
    have hs := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hxy)
    exact ⟨hs, hs⟩
