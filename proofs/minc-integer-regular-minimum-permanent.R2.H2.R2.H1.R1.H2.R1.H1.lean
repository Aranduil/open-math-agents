import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1_H2_R1

section

open Finset

/-- On the points moved by `σ`, together with `j`, the map sending a column to the row it
is paired with stays inside the set. The acyclic support then forces a fixed point of that
map, and it can only be `j`. -/
private lemma fixed_of_dag {α : Type*} [DecidableEq α] (s : Finset α) (E : α → α → ℤ)
    (hdag : ∀ X ⊆ s, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0)
    (σ : Equiv.Perm α) (hσ : ∀ c, σ c ∈ s → c ∈ s) (j k : α) (hj : j ∈ s)
    (hk : σ k = j → σ j = j)
    (h : E (σ k) j * ∏ c ∈ s.erase k, E (σ c) c ≠ 0) : σ j = j := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  obtain ⟨a, ha, hout⟩ := hdag (s.filter fun b => σ b = b → b = j) (filter_subset _ _)
    ⟨j, by simp [hj]⟩
  obtain ⟨b, rfl⟩ := σ.surjective a
  simp only [mem_filter] at ha hout
  have hb := hσ b ha.1
  by_cases hbk : b = k
  · subst hbk
    exact hk (by_contra fun ne => h1 (hout j ⟨hj, fun _ => rfl⟩ (Ne.symm ne)))
  · have e : σ b = b := by_contra fun ne => prod_ne_zero_iff.1 h2 b (mem_erase.2 ⟨hbk, hb⟩)
      (hout b ⟨hb, fun e => by simpa [e] using ha.2⟩ (Ne.symm ne))
    simp [e] at ha
    exact ha.2 ▸ e

theorem OMA.solution :
    OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro n D x v h i _ _ p px pv s _ hdag P F
  let E : Fin n → Fin n → ℤ := fun a b => D a (p b)
  let T := univ.filter fun σ : Equiv.Perm (Fin n) => σ h = h ∧ σ i = i
  let W (σ : Equiv.Perm (Fin n)) (j k : Fin n) := E (σ k) j * ∏ c ∈ s.erase k, E (σ c) c
  have dag : ∀ X ⊆ s, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0 := by
    simpa [E] using hdag
  have mem : ∀ σ ∈ T, ∀ c, σ c ∈ s ↔ c ∈ s := by
    intro σ hσ c
    obtain ⟨-, a, b⟩ := mem_filter.1 hσ
    simp [s, σ.injective.eq_iff' a, σ.injective.eq_iff' b]
  have hF : ∀ j k, F j k = ∑ σ ∈ T, if σ k = j then ∏ c ∈ s.erase k, E (σ c) c else 0 := by
    intro j k
    have : ((univ.erase x).erase (p k)).erase v = (s.erase k).map p.toEmbedding := by
      ext
      simp [s, px, pv]
      tauto
    simp only [F, T, E, this, prod_map, sum_filter, ← ite_and, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_prod, Nat.cast_zero]
    rw [← Equiv.sum_comp (Equiv.mulRight p.symm)]
    simp [← px, ← pv, and_assoc, and_comm]
  have mul : ∀ j k, E j j * F j k = ∑ σ ∈ T, if σ k = j then W σ j k else 0 := by
    intro j k
    rw [hF, mul_sum]
    exact sum_congr rfl fun σ _ => by split_ifs with e <;> simp [W, e]
  have Wd : ∀ σ, ∀ j ∈ s, W σ j j = ∏ c ∈ s, E (σ c) c :=
    fun σ j hj => mul_prod_erase s (fun c => E (σ c) c) hj
  have hz : ∀ σ ∈ T, σ ≠ 1 → ∀ j ∈ s, W σ j j = 0 := by
    intro σ hσ ne j hj
    by_contra h0
    refine ne (Equiv.ext fun c => ?_)
    by_cases hc : c ∈ s
    · exact fixed_of_dag s E dag σ (fun b => (mem σ hσ b).1) c c hc id
        (show W σ c c ≠ 0 by rwa [Wd σ c hc, ← Wd σ j hj])
    · obtain ⟨-, a, b⟩ := mem_filter.1 hσ
      simp [s] at hc
      by_cases e : c = i
      exacts [e ▸ b, hc e ▸ a]
  have hP : ∀ j ∈ s, E j j * F j j = P := by
    intro j hj
    rw [mul, sum_eq_single_of_mem 1 (by simp [T]) fun σ hσ ne => by rw [hz σ hσ ne j hj, ite_self]]
    exact (if_pos rfl).trans (Wd 1 j hj)
  refine ⟨hP, fun j hj k hk => ?_⟩
  have sum : ∑ t ∈ s, E t j * F t k = ∑ σ ∈ T, W σ j k := by
    simp only [hF, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun σ hσ => by simp [W, (mem σ hσ k).2 hk]
  change 2 * E j j * F j k - ∑ t ∈ s, E t j * F t k = _
  rw [sum, mul_assoc, two_mul]
  split_ifs with hjk
  · subst hjk
    have : ∑ σ ∈ T, W σ j j = E j j * F j j := by
      rw [mul]
      refine sum_congr rfl fun σ hσ => ?_
      by_cases e : σ = 1
      · simp [e]
      · rw [hz σ hσ e j hj, ite_self]
    rw [this, add_sub_cancel_right, hP j hj]
  · have sw : ∑ σ ∈ T, (if σ j = j then W σ j k else 0) = E j j * F j k := by
      rw [mul]
      have hj' : j ∈ s.erase k := mem_erase.2 ⟨hjk, hj⟩
      simp only [s, mem_erase, mem_univ, and_true] at hj hk
      refine sum_equiv (Equiv.mulRight (Equiv.swap j k)) (fun σ => by
        simp [T, Equiv.swap_apply_of_ne_of_ne hj.2.symm hk.2.symm,
          Equiv.swap_apply_of_ne_of_ne hj.1.symm hk.1.symm]) fun σ _ => ?_
      have e : ∏ c ∈ (s.erase k).erase j, E (σ (Equiv.swap j k c)) c =
          ∏ c ∈ (s.erase k).erase j, E (σ c) c := prod_congr rfl fun c hc => by
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase hc) (ne_of_mem_erase (mem_of_mem_erase hc))]
      simp [W, ← mul_prod_erase _ _ hj', e, mul_left_comm]
    rw [sub_eq_zero]
    nth_rw 2 [← sw]
    rw [mul, ← sum_add_distrib]
    refine sum_congr rfl fun σ hσ => ?_
    by_cases e : σ k = j
    · have : σ j ≠ j := fun f => hjk (σ.injective (f.trans e.symm))
      simp [e, this]
    · rw [if_neg e, zero_add, ite_eq_left_iff]
      exact fun f => by_contra fun h0 =>
        f (fixed_of_dag s E dag σ (fun b => (mem σ hσ b).1) j k hj (absurd · e) (Ne.symm h0))

end
