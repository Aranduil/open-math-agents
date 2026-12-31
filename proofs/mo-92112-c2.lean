import OMAStatements.S_mo_92112_c2

namespace OMA
open OMA.S_mo_92112_c2 Finset

section spark
variable {F : Type*} [Field F] {k n : ℕ}

lemma v_eq (α : Fin n → F) (S : Finset (Fin n)) :
    vSpan α k S = colSpan (Matrix.of fun (r : Fin k) j => α j ^ (r : ℕ)) S := rfl

lemma indep (α : Fin n → F) (hα : Function.Injective α) (S : Finset (Fin n)) (hS : S.card ≤ k) :
    LinearIndependent F (fun j : S => vCol k (α j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have key : ∀ P : Polynomial F, P.natDegree < k → ∑ j : S, g j * P.eval (α j) = 0 := by
    intro P hP
    have e : ∀ j : S, g j * P.eval (α j) = ∑ r ∈ range k, P.coeff r * (g j * α j ^ r) := fun j => by
      rw [Polynomial.eval_eq_sum_range' hP, mul_sum]
      exact sum_congr rfl fun r _ => by ring
    rw [sum_congr rfl fun j _ => e j, sum_comm]
    refine sum_eq_zero fun r hr => ?_
    have := congrFun hg ⟨r, mem_range.1 hr⟩
    simp only [Finset.sum_apply, Pi.smul_apply, vCol, smul_eq_mul, Pi.zero_apply] at this
    rw [← mul_sum, this, mul_zero]
  have hinj : Set.InjOn α (S : Set (Fin n)) := hα.injOn
  have hc : 0 < S.card := card_pos.2 ⟨i, i.2⟩
  have h := key (Lagrange.basis S α i) (by
    have := Lagrange.degree_basis hinj i.2
    rw [Polynomial.natDegree_eq_of_degree_eq_some this]; omega)
  rw [sum_eq_single i] at h
  · rwa [Lagrange.eval_basis_self hinj i.2, mul_one] at h
  · intro j _ hj
    rw [Lagrange.eval_basis_of_ne (fun e => hj (Subtype.ext e.symm)) j.2, mul_zero]
  · intro h; exact absurd (mem_univ _) h

lemma rank_small (α : Fin n → F) (hα : Function.Injective α) (S : Finset (Fin n)) (hS : S.card ≤ k) :
    Module.finrank F (vSpan α k S) = S.card := by
  have h := finrank_span_eq_card (indep α hα S hS)
  rw [Fintype.card_coe] at h
  rw [← h, vSpan, Set.image_eq_range]
  rfl

lemma spark (α : Fin n → F) (hα : Function.Injective α) (S : Finset (Fin n)) :
    Module.finrank F (vSpan α k S) = min k S.card := by
  rcases le_total S.card k with h | h
  · rw [rank_small α hα S h, min_eq_right h]
  · obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h
    rw [min_eq_left h]
    refine le_antisymm ?_ ?_
    · have := Submodule.finrank_le (vSpan α k S)
      rwa [Module.finrank_fin_fun] at this
    · have hle : vSpan α k T ≤ vSpan α k S :=
        Submodule.span_mono (Set.image_mono (coe_subset.2 hT))
      calc k = T.card := hc.symm
        _ = Module.finrank F (vSpan α k T) := (rank_small α hα T hc.le).symm
        _ ≤ _ := Submodule.finrank_mono hle

lemma grass (M : Matrix (Fin k) (Fin n) F)
    (h : ∀ S : Finset (Fin n), Module.finrank F (colSpan M S) = min k S.card) (S₁ S₂ : Finset (Fin n)) :
    Module.finrank F ((colSpan M S₁ ⊓ colSpan M S₂ : Submodule F (Fin k → F)))
      = min k S₁.card + min k S₂.card - min k (S₁ ∪ S₂).card := by
  classical
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (colSpan M S₁) (colSpan M S₂)
  have h2 : colSpan M S₁ ⊔ colSpan M S₂ = colSpan M (S₁ ∪ S₂) := by
    simp only [colSpan, coe_union, Set.image_union, Submodule.span_union]
  rw [h2, h, h, h] at h1
  omega

lemma inter (α : Fin n → F) (hα : Function.Injective α) (S₁ S₂ : Finset (Fin n))
    (h : (S₁ ∪ S₂).card ≤ k) : vSpan α k S₁ ⊓ vSpan α k S₂ = vSpan α k (S₁ ∩ S₂) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (le_inf ?_ ?_) ?_
  · exact Submodule.span_mono (Set.image_mono (coe_subset.2 inter_subset_left))
  · exact Submodule.span_mono (Set.image_mono (coe_subset.2 inter_subset_right))
  · have h1 := grass _ (fun S => spark (k := k) α hα S) S₁ S₂
    rw [spark α hα]
    refine Eq.trans ?_ h1.symm
    have h2 := card_union_add_card_inter S₁ S₂
    have h3 := card_le_card (subset_union_left (s₁ := S₁) (s₂ := S₂))
    have h4 := card_le_card (subset_union_right (s₁ := S₁) (s₂ := S₂))
    have h5 := card_le_card (inter_subset_left (s₁ := S₁) (s₂ := S₂))
    omega

lemma pair (α : Fin 6 → F) (i j : Fin 6) (v : Fin 3 → F) :
    v ∈ vSpan α 3 {i, j} ↔ ∃ a b : F, ∀ r : Fin 3, a * α i ^ (r : ℕ) + b * α j ^ (r : ℕ) = v r := by
  rw [vSpan, coe_pair, Set.image_pair, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨a, b, fun r => rfl⟩
  · rintro ⟨a, b, h⟩; exact ⟨a, b, funext h⟩

lemma bad (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h5 : (5 : F) ≠ 0) (h11 : (11 : F) ≠ 0) :
    ∃ α : Fin 6 → F, Function.Injective α ∧
      1 ≤ Module.finrank F ((vSpan α 3 {0, 1} ⊓ vSpan α 3 {2, 3} ⊓ vSpan α 3 {4, 5} :
        Submodule F (Fin 3 → F))) := by
  have h4 : (4 : F) ≠ 0 := by
    have := mul_ne_zero h2 h2; norm_num at this; exact this
  have h6 : (6 : F) ≠ 0 := by
    have := mul_ne_zero h2 h3; norm_num at this; exact this
  have h9 : (9 : F) ≠ 0 := by
    have := mul_ne_zero h3 h3; norm_num at this; exact this
  refine ⟨![0, 1, 2, 3, 4, 9 / 5], ?_, ?_⟩
  · have d : ∀ a b c : F, c ≠ 0 → c = a - b → a ≠ b := fun a b c hc e hab => hc (by rw [e, hab, sub_self])
    have n1 : (1 : F) ≠ 0 := one_ne_zero
    have m : ∀ c : F, c ≠ 0 → c / 5 ≠ 0 := fun c hc => div_ne_zero hc h5
    have e1 : (9 / 5 : F) ≠ 0 := m 9 h9
    have e2 : (9 / 5 : F) ≠ 1 := d _ _ (4 / 5) (m 4 h4) (by field_simp; norm_num)
    have e3 : (2 : F) ≠ 9 / 5 := d _ _ (1 / 5) (m 1 n1) (by field_simp; norm_num)
    have e4 : (3 : F) ≠ 9 / 5 := d _ _ (6 / 5) (m 6 h6) (by field_simp; norm_num)
    have e5 : (4 : F) ≠ 9 / 5 := d _ _ (11 / 5) (m 11 h11) (by field_simp; norm_num)
    have f1 : (2 : F) ≠ 1 := d _ _ 1 n1 (by norm_num)
    have f2 : (3 : F) ≠ 1 := d _ _ 2 h2 (by norm_num)
    have f3 : (4 : F) ≠ 1 := d _ _ 3 h3 (by norm_num)
    have f4 : (3 : F) ≠ 2 := d _ _ 1 n1 (by norm_num)
    have f5 : (4 : F) ≠ 2 := d _ _ 2 h2 (by norm_num)
    have f6 : (4 : F) ≠ 3 := d _ _ 1 n1 (by norm_num)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; revert hij; simp [h2, h3, h4, h2.symm, h3.symm, h4.symm, e1, e1.symm, e2, e2.symm, e3,
          e3.symm, e4, e4.symm, e5, e5.symm, f1, f1.symm, f2, f2.symm, f3, f3.symm, f4, f4.symm, f5,
          f5.symm, f6, f6.symm])
  · rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
    refine ⟨![2, 3, 3], ⟨⟨?_, ?_⟩, ?_⟩, fun h => h2 (congrFun h 0)⟩
    · refine (pair _ _ _ _).2 ⟨-1, 3, fun r => ?_⟩
      fin_cases r <;> simp <;> norm_num
    · refine (pair _ _ _ _).2 ⟨3, -1, fun r => ?_⟩
      fin_cases r <;> simp <;> norm_num
    · refine (pair _ _ _ _).2 ⟨-3 / 11, 25 / 11, fun r => ?_⟩
      fin_cases r <;> simp <;> field_simp <;> norm_num

lemma good (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h5 : (5 : F) ≠ 0) :
    ∃ β : Fin 6 → F, Function.Injective β ∧
      vSpan β 3 {0, 1} ⊓ vSpan β 3 {2, 3} ⊓ vSpan β 3 {4, 5} = ⊥ := by
  have h4 : (4 : F) ≠ 0 := by
    have := mul_ne_zero h2 h2; norm_num at this; exact this
  refine ⟨![0, 1, 2, 3, 4, 5], ?_, ?_⟩
  · have d : ∀ a b c : F, c ≠ 0 → c = a - b → a ≠ b := fun a b c hc e hab => hc (by rw [e, hab, sub_self])
    have n1 : (1 : F) ≠ 0 := one_ne_zero
    have f1 : (2 : F) ≠ 1 := d _ _ 1 n1 (by norm_num)
    have f2 : (3 : F) ≠ 1 := d _ _ 2 h2 (by norm_num)
    have f3 : (4 : F) ≠ 1 := d _ _ 3 h3 (by norm_num)
    have f4 : (3 : F) ≠ 2 := d _ _ 1 n1 (by norm_num)
    have f5 : (4 : F) ≠ 2 := d _ _ 2 h2 (by norm_num)
    have f6 : (4 : F) ≠ 3 := d _ _ 1 n1 (by norm_num)
    have g1 : (5 : F) ≠ 1 := d _ _ 4 h4 (by norm_num)
    have g2 : (5 : F) ≠ 2 := d _ _ 3 h3 (by norm_num)
    have g3 : (5 : F) ≠ 3 := d _ _ 2 h2 (by norm_num)
    have g4 : (5 : F) ≠ 4 := d _ _ 1 n1 (by norm_num)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; revert hij; simp [h2, h3, h4, h5, h2.symm, h3.symm, h4.symm, h5.symm, f1, f1.symm, f2,
          f2.symm, f3, f3.symm, f4, f4.symm, f5, f5.symm, f6, f6.symm, g1, g1.symm, g2, g2.symm, g3,
          g3.symm, g4, g4.symm])
  · rw [Submodule.eq_bot_iff]
    rintro v ⟨⟨hv1, hv2⟩, hv3⟩
    obtain ⟨a, b, e⟩ := (pair _ _ _ _).1 hv1
    obtain ⟨a', b', e'⟩ := (pair _ _ _ _).1 hv2
    obtain ⟨a'', b'', e''⟩ := (pair _ _ _ _).1 hv3
    have e0 := e 0; have e1 := e 1; have e2 := e 2
    have e0' := e' 0; have e1' := e' 1; have e2' := e' 2
    have e0'' := e'' 0; have e1'' := e'' 1; have e2'' := e'' 2
    simp at e0 e1 e2 e0' e1' e2' e0'' e1'' e2''
    have h8 : (8 : F) ≠ 0 := by
      have := mul_ne_zero h2 h4; norm_num at this; exact this
    have q1 : v 1 = v 2 := by rw [← e1, ← e2]
    have q2 : 6 * v 0 - 5 * v 1 + v 2 = 0 := by rw [← e0', ← e1', ← e2']; ring
    have q3 : 20 * v 0 - 9 * v 1 + v 2 = 0 := by rw [← e0'', ← e1'', ← e2'']; ring
    have z0 : v 0 = 0 := by
      have : 8 * v 0 = 0 := by linear_combination q3 - 2 * q2 - q1
      exact (mul_eq_zero.1 this).resolve_left h8
    have z1 : v 1 = 0 := by
      have : 4 * v 1 = 0 := by linear_combination 6 * z0 - q2 - q1
      exact (mul_eq_zero.1 this).resolve_left h4
    funext r
    fin_cases r
    exacts [z0, z1, q1.symm.trans z1]
end spark

lemma ne_small (p : ℕ) (hp : 13 ≤ p) (m : ℕ) (h0 : 0 < m) (h : m < 13) : (m : ZMod p) ≠ 0 := by
  intro e
  have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m p).1 e)
  omega

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_92112_c2.main := by
  refine ⟨fun F _ k n α hα S => OMA.spark α hα S,
    fun F _ k n α hα S₁ S₂ => OMA.grass _ (fun S => OMA.spark (k := k) α hα S) S₁ S₂,
    fun F _ k n α hα M hM S₁ S₂ =>
      (OMA.grass _ (fun S => OMA.spark (k := k) α hα S) S₁ S₂).trans (OMA.grass M hM S₁ S₂).symm,
    fun F _ k n α hα S₁ S₂ h => OMA.inter α hα S₁ S₂ h,
    ⟨OMA.bad (by norm_num) (by norm_num) (by norm_num) (by norm_num), fun p hp h13 => ?_⟩, ?_⟩
  · have := Fact.mk hp
    have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast OMA.ne_small p h13 2 (by norm_num) (by norm_num)
    have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast OMA.ne_small p h13 3 (by norm_num) (by norm_num)
    have h5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast OMA.ne_small p h13 5 (by norm_num) (by norm_num)
    have h11 : (11 : ZMod p) ≠ 0 := by exact_mod_cast OMA.ne_small p h13 11 (by norm_num) (by norm_num)
    exact ⟨OMA.bad h2 h3 h5 h11, OMA.good h2 h3 h5⟩
  · intro p hp x y s t hxy hst h
    have := Fact.mk hp
    subst hst
    have : s * (x - y) = 0 := by rw [mul_sub, h, sub_self]
    have := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hxy)
    exact ⟨this, this⟩
