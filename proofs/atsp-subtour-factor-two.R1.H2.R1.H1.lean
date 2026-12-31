import OMAReductions.R_atsp_subtour_factor_two_R1_H2_R1

/-!
# Proof of `atsp-subtour-factor-two.R1.H2.R1.H1`

Contract the unit arc `a → b` of an extreme feasible subtour-LP flow `x`.
`E` sends `none` to `b` and `some r` to `a`; `F` is `E` after swapping `none` and `some r`.
The contracted flow is `x (F (some i)) (E (some j))`.

* `hcut` identifies a cut of a flow with no other arc out of `a` or into `b` with a cut of
  its contraction.
* `L z` lifts a flow `z` on `Fin n` back to `Fin (n + 1)`, putting one unit on `a → b`.
  It is affine and `L y = x`, so extremality of `x` passes to the contraction `y`.
* Entries of `x` outside the contracted block are `0` or `1`, so a non half-integral entry
  survives.
-/

open OMA.S_atsp_subtour_factor_two OMA.R_atsp_subtour_factor_two_R1_H2_R1 Set in
theorem OMA.solution : OMA.R_atsp_subtour_factor_two_R1_H2_R1.H1 :=
  by
  intro n hn x hx hfrac a b hab
  have hfeas : feasibleFlow x := hx.1
  have hne : a ≠ b := by
    rintro rfl
    linarith [hfeas.2.1 a]
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
  let E : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv' b).symm
  let F : Option (Fin n) ≃ Fin (n + 1) := (Equiv.swap none (some r)).trans E
  have hEb : E none = b := finSuccEquiv'_symm_none _
  have hEa : E (some r) = a := by simpa [E] using hr
  have hFa : F none = E (some r) := by simp [F]
  have hFb : F (some r) = E none := by simp [F]
  have hoff : ∀ i, i ≠ r → F (some i) = E (some i) := fun i h => by
    simp [F, Equiv.swap_apply_of_ne_of_ne, h]
  have hab' : x (F none) (E none) = 1 := by rwa [hFa, hEa, hEb]
  have ho : ∀ j, x (F none) (E (some j)) = 0 := fun j =>
    only_unit _ (hfeas.1 _) (hfeas.2.2.1 _) _ hab' _ (by simp)
  have hi : ∀ i, x (F (some i)) (E none) = 0 := fun i =>
    only_unit (x · (E none)) (fun _ => hfeas.1 _ _) (hfeas.2.2.2.1 _) _ hab' _ (by simp)
  have hba : x b a = 0 := by
    have hcut := hfeas.2.2.2.2 {a, b} (Finset.insert_nonempty _ _) fun h => by
      have := h ▸ Finset.card_le_two (a := a) (b := b)
      simp at this
      omega
    have ha : ∑ v ∈ Finset.univ \ {a, b}, x a v = 0 := Finset.sum_eq_zero fun v hv =>
      only_unit (x a) (hfeas.1 a) (hfeas.2.2.1 a) b hab v (by simp_all)
    have htot := hfeas.2.2.1 b
    rw [← Finset.sum_sdiff (Finset.subset_univ {a, b}), Finset.sum_pair hne] at htot
    rw [Finset.sum_pair hne, ha, zero_add] at hcut
    linarith [hfeas.1 b a, hfeas.2.1 b]
  have hcut : ∀ w : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ j, w (F none) (E (some j)) = 0) →
      (∀ i, w (F (some i)) (E none) = 0) → ∀ T S, (F none ∈ T ↔ E none ∈ T) →
      (∀ j, E (some j) ∈ T ↔ j ∈ S) → ∑ u ∈ T, ∑ v ∈ Finset.univ \ T, w u v =
        ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, w (F (some i)) (E (some j)) := by
    intro w ho hi T S hab hTE
    have hTF : ∀ i, F (some i) ∈ T ↔ i ∈ S := fun i => by
      by_cases h : i = r
      · rw [h, hFb, ← hab, hFa, hTE]
      · rw [hoff i h, hTE]
    have h (u) : ∑ v ∈ Finset.univ \ T, w u v = ∑ p, if E p ∈ T then 0 else w u (E p) := by
      rw [E.sum_comp fun v => if v ∈ T then 0 else w u v]
      simp [Finset.sum_ite, Finset.sdiff_eq_filter]
    have h' : (if F none ∈ T then ∑ v ∈ Finset.univ \ T, w (F none) v else 0) = 0 := by
      by_cases ha : F none ∈ T <;> simp [h, ha, ← hab, ho]
    rw [← Finset.sum_ite_mem_eq T, split_sum F, h', zero_add, ← Finset.sum_ite_mem_eq S]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h, hTF]
    simp [hTE, hi, Finset.sdiff_eq_filter, Finset.sum_filter]
  let L : (Fin n → Fin n → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ := fun z u v =>
    match F.symm u, E.symm v with
    | none, none => 1
    | some i, some j => z i j
    | _, _ => 0
  have hL : ∀ z, feasibleFlow z → feasibleFlow (L z) := by
    intro z hz
    have h0 : ∀ u v, 0 ≤ L z u v := fun u v => by
      simp only [L]
      split <;> simp [hz.1]
    have hout : ∀ u, ∑ v, L z u v = 1 := fun u => by
      obtain ⟨o, rfl⟩ := F.surjective u
      rw [split_sum E]
      cases o <;> simp [L, hz.2.2.1]
    have hin : ∀ v, ∑ u, L z u v = 1 := fun v => by
      obtain ⟨p, rfl⟩ := E.surjective v
      rw [split_sum F]
      cases p <;> simp [L, hz.2.2.2.1]
    refine ⟨h0, fun u => ?_, hout, hin, fun T hT hT' => ?_⟩
    · have e : ∀ p, F.symm (E p) = Equiv.swap none (some r) p := by simp [F]
      obtain ⟨_ | i, rfl⟩ := E.surjective u
      · simp [L, e]
      · by_cases h : i = r <;> simp [L, e, h, Equiv.swap_apply_of_ne_of_ne, hz.2.1]
    · by_cases h : F none ∈ T ↔ E none ∈ T
      · let S := Finset.univ.filter fun i => E (some i) ∈ T
        have hTE : ∀ j, E (some j) ∈ T ↔ j ∈ S := by simp [S]
        rw [hcut (L z) (by simp [L]) (by simp [L]) T S h hTE]
        have e : ∀ i j, L z (F (some i)) (E (some j)) = z i j := by simp [L]
        simp only [e]
        refine hz.2.2.2.2 S ?_ fun hS => hT' (Finset.eq_univ_iff_forall.2 fun u => ?_)
        · obtain ⟨u, hu⟩ := hT
          obtain ⟨_ | i, rfl⟩ := E.surjective u
          · exact ⟨r, (hTE r).1 (hFa ▸ h.2 hu)⟩
          · exact ⟨i, (hTE i).1 hu⟩
        · obtain ⟨_ | i, rfl⟩ := E.surjective u
          · exact h.1 (hFa ▸ (hTE r).2 (hS ▸ Finset.mem_univ r))
          · exact (hTE i).2 (hS ▸ Finset.mem_univ i)
      · have key : ∀ U, F none ∈ U → E none ∉ U → 1 ≤ ∑ u ∈ U, ∑ v ∈ Finset.univ \ U, L z u v := by
          intro U ha hb
          refine le_trans ?_ (Finset.single_le_sum
            (fun u _ => Finset.sum_nonneg fun v _ => h0 u v) ha)
          refine le_trans ?_ (Finset.single_le_sum (fun v _ => h0 _ v)
            (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hb⟩))
          simp [L]
        by_cases ha : F none ∈ T
        · exact key T ha fun hb => h (iff_of_true ha hb)
        · simp [ha] at h
          have := key (Finset.univ \ T) (by simp [ha]) (by simp [h])
          rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)] at this
          have e : ∑ u ∈ T, ∑ v, L z u v = ∑ u, ∑ v ∈ T, L z u v := by
            rw [Finset.sum_comm (s := Finset.univ)]
            simp only [hout, hin]
          simp only [← Finset.sum_sdiff (Finset.subset_univ T), Finset.sum_add_distrib] at e
          linarith
  have hy : feasibleFlow fun i j => x (F (some i)) (E (some j)) := by
    refine ⟨fun _ _ => hfeas.1 _ _, fun i => ?_,
      fun i => by simpa [split_sum E, hi] using hfeas.2.2.1 (F (some i)),
      fun j => by simpa [split_sum F, ho] using hfeas.2.2.2.1 (E (some j)),
      fun S hS hS' => ?_⟩
    · by_cases h : i = r
      · simpa only [h, hFb, hEb, hEa] using hba
      · simp only [hoff i h, hfeas.2.1]
    · let T := Finset.univ.filter fun v => (E.symm v).getD r ∈ S
      have hTE : ∀ j, E (some j) ∈ T ↔ j ∈ S := by simp [T]
      rw [← hcut x ho hi T S (by simp [T, hFa]) hTE]
      obtain ⟨i, h⟩ := hS
      exact hfeas.2.2.2.2 T ⟨_, (hTE i).2 h⟩ fun h =>
        hS' (Finset.eq_univ_iff_forall.2 fun j => (hTE j).1 (h ▸ Finset.mem_univ _))
  have hLy : L (fun i j => x (F (some i)) (E (some j))) = x := by
    funext u v
    obtain ⟨o, rfl⟩ := F.surjective u
    obtain ⟨p, rfl⟩ := E.surjective v
    cases o <;> cases p <;> simp [L, hab', ho, hi]
  refine ⟨E, F, r, hFa.trans hEa, hEb, hEa, hFb.trans hEb, hoff,
    ⟨hy, fun z1 h1 z2 h2 ⟨s, t, hs, ht, hst, hc⟩ => ?_⟩, ?_⟩
  · have he : L z1 = x := hx.2 (hL z1 h1) (hL z2 h2) ⟨s, t, hs, ht, hst, by
      rw [← hLy, ← hc]
      funext u v
      obtain ⟨o, rfl⟩ := F.surjective u
      obtain ⟨p, rfl⟩ := E.surjective v
      cases o <;> cases p <;> simp [L, hst]⟩
    funext i j
    simpa [L] using congrFun₂ he (F (some i)) (E (some j))
  · obtain ⟨u, v, huv⟩ := hfrac
    obtain ⟨_ | i, rfl⟩ := F.surjective u <;> obtain ⟨_ | j, rfl⟩ := E.surjective v
    · exact (huv 2 (by simp [hab'])).elim
    · exact (huv 0 (by simp [ho])).elim
    · exact (huv 0 (by simp [hi])).elim
    · exact ⟨i, j, huv⟩
