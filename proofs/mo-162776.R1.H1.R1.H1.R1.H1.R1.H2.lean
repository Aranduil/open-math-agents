import OMAReductions.R_mo_162776_R1_H1_R1_H1_R1_H1_R1

-- Credit: @brownjasonlee
/-! Repeat a finite trajectory by restarting at its return point.
    The vector field need not have unique trajectories. -/

open Set Function in
theorem OMA.solution : OMA.R_mo_162776_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d w U T ψ hT hU hz hr hc ho hd
  let g := fun x => ψ x T
  have hi : MapsTo g (closure U) (closure U) := hr.mono_right subset_closure
  let P := fun x (s : ℝ) => ψ (g^[⌊s / T⌋₊] x) (s - ⌊s / T⌋₊ * T)
  have seg : ∀ x ∈ closure U, ∀ n : ℕ, ∀ s ∈ Icc (n * T) (n * T + T), P x s = ψ (g^[n] x) (s - n * T) := by
    intro x hx n s hs
    have half : ∀ n : ℕ, n * T ≤ s → s < n * T + T → P x s = ψ (g^[n] x) (s - n * T) := by
      intro n h₁ h₂
      simp only [P, Nat.floor_eq_on_Ico n (s / T) ⟨(le_div_iff₀ hT).2 h₁, (div_lt_iff₀ hT).2 (by linarith)⟩]
    obtain h | rfl := hs.2.lt_or_eq
    · exact half n hs.1 h
    rw [half (n+1) (by push_cast; linarith) (by push_cast; linarith), iterate_succ_apply']
    simpa [add_mul] using hz _ (hi (hi.iterate n hx))
  have mem : ∀ V, MapsTo g V V → ∀ x ∈ V, ∀ s, 0 ≤ s → P x s ∈ image2 ψ V (Icc 0 T) := by
    intro V h x hx s hs
    have h₁ := (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg hs hT.le))
    have h₂ := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one (s / T))
    exact mem_image2_of_mem (h.iterate _ hx) ⟨by linarith, by linarith⟩
  have der : ∀ x ∈ closure U, ∀ s, 0 ≤ s → HasDerivWithinAt (P x) (w (P x s)) (Ici 0) s := by
    intro x hx s hs
    have key : ∀ n : ℕ, HasDerivWithinAt (P x) (w (P x s)) (Icc 0 (n * T)) s := by
      intro n
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_mul, Icc_self]
        exact HasFDerivWithinAt.singleton
      | succ n ih =>
        rw [Nat.cast_succ, add_one_mul, ← Icc_union_Icc_eq_Icc (b := n * T) (by positivity) (by linarith)]
        refine ih.union ?_
        by_cases h : s ∈ Icc (n * T) (n * T + T)
        · rw [seg x hx n s h]
          simpa using ((hd _ (hi.iterate n hx) (s - n * T) ⟨sub_nonneg.2 h.1, by linarith [h.2]⟩).scomp s
            ((hasDerivAt_id' s).sub_const _).hasDerivWithinAt fun y (hy : y ∈ Icc (n * T) (n * T + T)) =>
            ⟨sub_nonneg.2 hy.1, by linarith [hy.2]⟩).congr (seg x hx n) (seg x hx n s h)
        · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Icc])
    obtain ⟨n, hn⟩ := exists_nat_gt (s / T)
    refine (key n).mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds ((div_lt_iff₀ hT).1 hn))
  have hret : g '' closure U ⊆ U := hr.image_subset
  have cpt : ∀ A ⊆ closure U, IsCompact A → IsCompact (image2 ψ A (Icc 0 T)) := fun A h hA =>
    image_uncurry_prod ψ A _ ▸ (hA.prod isCompact_Icc).image_of_continuousOn (hc.mono (prod_mono_left h))
  let W := image2 ψ U (Icc 0 T)
  have hC := cpt _ subset_rfl hU
  have hCW : closure W ⊆ image2 ψ (closure U) (Icc 0 T) :=
    closure_minimal (image2_subset_right subset_closure) hC.isClosed
  have hWC : image2 ψ (closure U) (Icc 0 T) ⊆ closure W := image2_subset_iff.2 fun x hx t ht =>
    MapsTo.closure_of_continuousOn (fun y hy => mem_image2_of_mem hy ht) (hc.uncurry_right t ht) hx
  have lift : ∀ y ∈ closure W, ∃ x ∈ closure U, ∃ s ∈ Icc 0 T, ψ x s = y ∧ (y ∈ W → x ∈ U) := by
    intro y hy
    by_cases h : y ∈ W
    · obtain ⟨x, hx, t, ht, he⟩ := h
      exact ⟨x, subset_closure hx, t, ht, he, fun _ => hx⟩
    · obtain ⟨x, hx, t, ht, he⟩ := hCW hy
      exact ⟨x, hx, t, ht, he, (h · |>.elim)⟩
  choose! X hX S hS he hin using lift
  have h0 : ∀ y ∈ closure W, ∀ t, 0 ≤ t → 0 ≤ S y + t := fun y hy t ht => add_nonneg (hS y hy).1 ht
  refine ⟨W, fun y t => P (X y) (S y + t), show IsOpen (image2 _ _ _) from iUnion_image_right ψ ▸ isOpen_biUnion ho,
    fun x hx => ⟨x, hx, 0, left_mem_Icc.2 hT.le, hz x (subset_closure hx)⟩,
    hC.of_isClosed_subset isClosed_closure hCW,
    fun y hy => ⟨?_, fun t ht => ⟨?_, hWC (mem _ hi _ (hX y hy) _ (h0 y hy t ht))⟩⟩,
    fun y hy t ht => mem U (hr.mono_left subset_closure) _ (hin y (subset_closure hy) hy) _ (h0 y (subset_closure hy) t ht), ?_⟩
  · simpa [he y hy] using seg _ (hX y hy) 0 (S y) (by simpa using hS y hy)
  · simpa [Function.comp_def] using (der _ (hX y hy) _ (h0 y hy t ht)).scomp t
      ((hasDerivAt_id' t).const_add _).hasDerivWithinAt (s := Ici 0) fun r => h0 y hy r
  · refine (closure_minimal ?_ (cpt _ (hret.trans subset_closure) (hU.image_of_continuousOn
      (hc.uncurry_right T (right_mem_Icc.2 hT.le)))).isClosed).trans (image2_subset_right hret)
    rintro _ ⟨y, hy, rfl⟩
    have h := seg _ (hX y hy) 1 (S y + T) ⟨by simpa using (hS y hy).1, by simpa using (hS y hy).2⟩
    exact ⟨_, mem_image_of_mem g (hX y hy), _, hS y hy, by simpa using h.symm⟩
