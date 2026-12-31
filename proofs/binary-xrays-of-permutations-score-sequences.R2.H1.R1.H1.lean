import OMAReductions.R_binary_xrays_of_permutations_score_sequences_R2_H1_R1

-- Step: binary-xrays-of-permutations-score-sequences.R2.H1.R1.H1
-- Credit: @CainMinami

namespace OMA.H1Proof

open Finset

-- Helper 1: Any partial injective step function on a finite type starting from a source
-- outside its image terminates at a none-point along an injective path.
lemma partial_orbit_terminates {α : Type*} [Fintype α] [DecidableEq α]
    (step : α → Option α)
    (hinj : ∀ a b z : α, step a = some z → step b = some z → a = b)
    (s : α) (hsrc : ∀ a : α, step a ≠ some s) :
    ∃ (m : ℕ) (p : Fin (m + 1) → α),
      Function.Injective p ∧
      p 0 = s ∧
      (∀ t : Fin m, step (p t.castSucc) = some (p t.succ)) ∧
      step (p (Fin.last m)) = none := by
  classical
  let g : α → α := fun a => (step a).getD a
  have hex_none : ∃ t : ℕ, step (g^[t] s) = none := by
    by_contra hall
    push Not at hall
    have hsome : ∀ t : ℕ, step (g^[t] s) = some (g^[t + 1] s) := by
      intro t
      have hne := hall t
      cases hst : step (g^[t] s) with
      | none => exact absurd hst hne
      | some z =>
        have hstep : g^[t + 1] s = z := by
          rw [Function.iterate_succ_apply']
          simp [g, hst]
        rw [hstep]
    have hnot_inj : ¬ Function.Injective (fun t : Fin (Fintype.card α + 1) => g^[t.val] s) := by
      intro hi
      have hle := Fintype.card_le_of_injective _ hi
      simp at hle
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨t₁, t₂, heq, hne⟩ := hnot_inj
    have hex_rep : ∃ b : ℕ, ∃ a < b, g^[a] s = g^[b] s := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact ⟨t₂.val, t₁.val, hlt, heq⟩
      · exact ⟨t₁.val, t₂.val, hgt, heq.symm⟩
    let b := Nat.find hex_rep
    obtain ⟨a, hab, hge⟩ := Nat.find_spec hex_rep
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = (b - 1) + 1 := by omega
      have hs1 := hsome (b - 1)
      rw [← hb1, ← hge] at hs1
      exact hsrc (g^[b - 1] s) hs1
    · have ha1 : a = (a - 1) + 1 := by omega
      have hb1 : b = (b - 1) + 1 := by omega
      have hsa := hsome (a - 1)
      have hsb := hsome (b - 1)
      rw [← ha1] at hsa
      rw [← hb1, ← hge] at hsb
      have hprev : g^[a - 1] s = g^[b - 1] s := hinj _ _ _ hsa hsb
      exact Nat.find_min hex_rep (by omega : b - 1 < b) ⟨a - 1, by omega, hprev⟩
  let m := Nat.find hex_none
  have hm_none : step (g^[m] s) = none := Nat.find_spec hex_none
  have hlt_some : ∀ k : ℕ, k < m → step (g^[k] s) = some (g^[k + 1] s) := by
    intro k hk
    have hne : step (g^[k] s) ≠ none := Nat.find_min hex_none hk
    cases hst : step (g^[k] s) with
    | none => exact absurd hst hne
    | some z =>
      have hstep : g^[k + 1] s = z := by
        rw [Function.iterate_succ_apply']
        simp [g, hst]
      rw [hstep]
  have hp_inj : Function.Injective (fun t : Fin (m + 1) => g^[t.val] s) := by
    intro t₁ t₂ heq
    by_contra hne
    have hex_pair : ∃ a : ℕ, ∃ b : ℕ, a < b ∧ b ≤ m ∧ g^[a] s = g^[b] s := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact ⟨t₁.val, t₂.val, hlt, Nat.le_of_lt_succ t₂.isLt, heq⟩
      · exact ⟨t₂.val, t₁.val, hgt, Nat.le_of_lt_succ t₁.isLt, heq.symm⟩
    let a := Nat.find hex_pair
    obtain ⟨b, hab, hbm, hge⟩ := Nat.find_spec hex_pair
    by_cases ha0 : a = 0
    · have hge0 : s = g^[b] s := by change g^[a] s = g^[b] s at hge; simpa [ha0] using hge
      have hs1 := hlt_some (b - 1) (by omega)
      have hb1 : (b - 1) + 1 = b := by omega
      rw [hb1, ← hge0] at hs1
      exact hsrc (g^[b - 1] s) hs1
    · have hsa := hlt_some (a - 1) (by omega)
      have hsb := hlt_some (b - 1) (by omega)
      have ha1 : (a - 1) + 1 = a := by omega
      have hb1 : (b - 1) + 1 = b := by omega
      rw [ha1] at hsa
      rw [hb1, ← hge] at hsb
      have hprev := hinj _ _ _ hsa hsb
      exact Nat.find_min hex_pair (by omega : a - 1 < a) ⟨b - 1, by omega, by omega, hprev⟩
  refine ⟨m, fun t => g^[t.val] s, hp_inj, rfl, ?_, hm_none⟩
  intro t
  exact hlt_some t.val t.isLt

-- Helper 2: Two terminating paths from distinct sources outside the image have distinct endpoints.
lemma partial_orbit_disjoint_ends {α : Type*}
    (step : α → Option α)
    (hinj : ∀ a b z : α, step a = some z → step b = some z → a = b)
    (s₁ s₂ : α) (hsne : s₁ ≠ s₂)
    (hsrc₁ : ∀ a : α, step a ≠ some s₁) (hsrc₂ : ∀ a : α, step a ≠ some s₂)
    (m₁ m₂ : ℕ) (p₁ : Fin (m₁ + 1) → α) (p₂ : Fin (m₂ + 1) → α)
    (hp₁0 : p₁ 0 = s₁) (hp₂0 : p₂ 0 = s₂)
    (hp₁s : ∀ t : Fin m₁, step (p₁ t.castSucc) = some (p₁ t.succ))
    (hp₂s : ∀ t : Fin m₂, step (p₂ t.castSucc) = some (p₂ t.succ)) :
    p₁ (Fin.last m₁) ≠ p₂ (Fin.last m₂) := by
  intro hend
  have hback : ∀ j : ℕ, (h₁ : j ≤ m₁) → (h₂ : j ≤ m₂) →
      p₁ ⟨m₁ - j, by omega⟩ = p₂ ⟨m₂ - j, by omega⟩ := by
    intro j
    induction j with
    | zero =>
      intro _ _
      simpa [Fin.last] using hend
    | succ j ih =>
      intro h₁ h₂
      have hcur := ih (by omega) (by omega)
      have hs₁ := hp₁s ⟨m₁ - (j + 1), by omega⟩
      have hs₂ := hp₂s ⟨m₂ - (j + 1), by omega⟩
      have he1 : (⟨m₁ - (j + 1), by omega⟩ : Fin m₁).succ = ⟨m₁ - j, by omega⟩ := by
        ext; dsimp; omega
      have he2 : (⟨m₂ - (j + 1), by omega⟩ : Fin m₂).succ = ⟨m₂ - j, by omega⟩ := by
        ext; dsimp; omega
      rw [he1] at hs₁
      rw [he2, ← hcur] at hs₂
      have heq := hinj _ _ _ hs₁ hs₂
      simpa [Fin.castSucc] using heq
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · have h0 := hback m₁ (le_refl m₁) (le_of_lt hlt)
    have hp1z : (⟨m₁ - m₁, by omega⟩ : Fin (m₁ + 1)) = 0 := by ext; dsimp; omega
    rw [hp1z, hp₁0] at h0
    have hs := hp₂s ⟨m₂ - m₁ - 1, by omega⟩
    have hes : (⟨m₂ - m₁ - 1, by omega⟩ : Fin m₂).succ = ⟨m₂ - m₁, by omega⟩ := by
      ext; dsimp; omega
    rw [hes, ← h0] at hs
    exact hsrc₁ _ hs
  · subst heq
    have h0 := hback m₁ (le_refl m₁) (le_refl m₁)
    have hpz : (⟨m₁ - m₁, by omega⟩ : Fin (m₁ + 1)) = 0 := by ext; dsimp; omega
    rw [hpz, hp₁0, hp₂0] at h0
    exact hsne h0
  · have h0 := hback m₂ (le_of_lt hgt) (le_refl m₂)
    have hp2z : (⟨m₂ - m₂, by omega⟩ : Fin (m₂ + 1)) = 0 := by ext; dsimp; omega
    rw [hp2z, hp₂0] at h0
    have hs := hp₁s ⟨m₁ - m₂ - 1, by omega⟩
    have hes : (⟨m₁ - m₂ - 1, by omega⟩ : Fin m₁).succ = ⟨m₁ - m₂, by omega⟩ := by
      ext; dsimp; omega
    rw [hes, h0] at hs
    exact hsrc₂ _ hs

end OMA.H1Proof

theorem OMA.solution : OMA.R_binary_xrays_of_permutations_score_sequences_R2_H1_R1.H1 := by
  classical
  intro n f u hu0 hun _hsum_inj hmiss_lo hmiss_hi hsurj_rest hu_uniq _ _ _ _ _
  let u_lo : Fin n := ⟨u.val - 1, by omega⟩
  let u_hi : Fin n := ⟨u.val + 1, hun⟩
  have hulo_val : u_lo.val + 1 = u.val := by dsimp [u_lo]; omega
  have huhi_val : u_hi.val = u.val + 1 := rfl
  have hulo_ne_u : u_lo ≠ u := fun h => by have := congrArg Fin.val h; omega
  have huhi_ne_u : u_hi ≠ u := fun h => by have := congrArg Fin.val h; omega
  have hulo_ne_uhi : u_lo ≠ u_hi := fun h => by have := congrArg Fin.val h; omega
  have hmiss_ulo : ∀ k : Fin n, f k ≠ u_lo := fun k hk => hmiss_lo k (by rw [hk]; exact hulo_val)
  have hmiss_uhi : ∀ k : Fin n, f k ≠ u_hi := fun k hk => hmiss_hi k (by rw [hk])

  -- Step 1: Reflect the path u_lo -> ... -> u across the main diagonal.
  obtain ⟨r, x, hr_pos, hx_inj, hx_step, hx0, hxr⟩ :=
    OMA.R_binary_xrays_of_permutations_score_sequences_R2_H1_R1.missing_reaches_u
      f u u_lo hu_uniq hmiss_ulo hulo_ne_u
  let S₁ : Finset (Fin n) := Finset.univ.image (fun t : Fin r => x t.castSucc)
  let r₁ : Fin n → Fin n := fun i => if i ∈ S₁ then f i else i
  let c₁ : Fin n → Fin n := fun i => if i ∈ S₁ then i else f i

  have hu_not_S₁ : u ∉ S₁ := by
    intro huS
    simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at huS
    obtain ⟨t, ht⟩ := huS
    have heq : t.castSucc = Fin.last r := hx_inj (ht.trans hxr.symm)
    have hval := congrArg Fin.val heq
    simp [Fin.castSucc, Fin.last] at hval
    omega

  have hulo_mem_S₁ : u_lo ∈ S₁ := by
    simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨0, hr_pos⟩, by simpa [Fin.castSucc] using hx0⟩

  have hsum₁ : ∀ i : Fin n, (r₁ i).val + (c₁ i).val = (f i).val + i.val := by
    intro i
    by_cases hi : i ∈ S₁ <;> simp [r₁, c₁, hi, add_comm]

  -- Properties of r₁:
  let i₁ : Fin n := u
  let i₂ : Fin n := x (⟨r - 1, by omega⟩ : Fin r).castSucc
  have hi₂_mem : i₂ ∈ S₁ := by
    simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨r - 1, by omega⟩, rfl⟩
  have hi₁_ne_i₂ : i₁ ≠ i₂ := fun h => hu_not_S₁ (by change i₁ ∈ S₁; rw [h]; exact hi₂_mem)
  have hr₁_i₁ : r₁ i₁ = u := by simp [r₁, i₁, hu_not_S₁]
  have hr₁_i₂ : r₁ i₂ = u := by
    simp only [r₁, hi₂_mem, ↓reduceIte, i₂]
    rw [hx_step ⟨r - 1, by omega⟩]
    have hlast : (⟨r - 1, by omega⟩ : Fin r).succ = Fin.last r := by ext; dsimp; omega
    rw [hlast, hxr]

  have hr₁_miss : ∀ i : Fin n, r₁ i ≠ u_lo := by
    intro i hi
    by_cases hS : i ∈ S₁
    · simp only [r₁, hS, ↓reduceIte] at hi
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hS
      obtain ⟨t, rfl⟩ := hS
      rw [hx_step t] at hi
      have h0 : t.succ = 0 := hx_inj (hi.trans hx0.symm)
      exact Fin.succ_ne_zero t h0
    · simp only [r₁, hS, ↓reduceIte] at hi
      exact hS (hi.symm ▸ hulo_mem_S₁)

  have hr₁_uniq : ∀ v : Fin n, v ≠ u → ∀ a b : Fin n, r₁ a = v → r₁ b = v → a = b := by
    intro v hvu a b ha hb
    by_cases haS : a ∈ S₁ <;> by_cases hbS : b ∈ S₁
    · simp only [r₁, haS, hbS, ↓reduceIte] at ha hb
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at haS hbS
      obtain ⟨t₁, rfl⟩ := haS
      obtain ⟨t₂, rfl⟩ := hbS
      rw [hx_step t₁] at ha
      rw [hx_step t₂] at hb
      have ht : t₁.succ = t₂.succ := hx_inj (ha.trans hb.symm)
      have ht' : t₁ = t₂ := Fin.succ_injective _ ht
      rw [ht']
    · simp only [r₁, haS, hbS, ↓reduceIte] at ha hb
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at haS
      obtain ⟨t, rfl⟩ := haS
      rw [hx_step t] at ha
      have hne_last : t.succ ≠ Fin.last r := fun h => hvu (ha.symm.trans (by rw [h, hxr]))
      have htlt : t.val + 1 < r := by
        have hlt := t.isLt
        have hne : t.val + 1 ≠ r := fun h => hne_last (Fin.ext (by simpa [Fin.last] using h))
        omega
      have hb_in : b ∈ S₁ := by
        simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨t.val + 1, htlt⟩, ?_⟩
        rw [hb, ← ha]
        rfl
      exact absurd hb_in hbS
    · simp only [r₁, haS, hbS, ↓reduceIte] at ha hb
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hbS
      obtain ⟨t, rfl⟩ := hbS
      rw [hx_step t] at hb
      have hne_last : t.succ ≠ Fin.last r := fun h => hvu (hb.symm.trans (by rw [h, hxr]))
      have htlt : t.val + 1 < r := by
        have hlt := t.isLt
        have hne : t.val + 1 ≠ r := fun h => hne_last (Fin.ext (by simpa [Fin.last] using h))
        omega
      have ha_in : a ∈ S₁ := by
        simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨t.val + 1, htlt⟩, ?_⟩
        rw [ha, ← hb]
        rfl
      exact absurd ha_in haS
    · simp only [r₁, haS, hbS, ↓reduceIte] at ha hb
      exact ha.trans hb.symm

  have hr₁_surj : ∀ v : Fin n, v ≠ u_lo → ∃ i : Fin n, r₁ i = v := by
    intro v hv
    by_cases hvS : v ∈ S₁
    · simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hvS
      obtain ⟨t, rfl⟩ := hvS
      have ht0 : 0 < t.val := by
        by_contra h0
        have ht : t.castSucc = 0 := Fin.ext (by dsimp [Fin.castSucc]; omega)
        exact hv (by rw [ht, hx0])
      let t' : Fin r := ⟨t.val - 1, by omega⟩
      refine ⟨x t'.castSucc, ?_⟩
      have hmem : x t'.castSucc ∈ S₁ := by
        simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨t', rfl⟩
      simp only [r₁, hmem, ↓reduceIte]
      rw [hx_step t']
      congr 1
      ext; dsimp [t']; omega
    · exact ⟨v, by simp [r₁, hvS]⟩

  have hr₁_u_cases : ∀ i : Fin n, r₁ i = u → i = i₁ ∨ i = i₂ := by
    intro i hi
    by_cases hS : i ∈ S₁
    · right
      simp only [r₁, hS, ↓reduceIte] at hi
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hS
      obtain ⟨t, rfl⟩ := hS
      rw [hx_step t] at hi
      have hlast : t.succ = Fin.last r := hx_inj (hi.trans hxr.symm)
      have htv : t.val = r - 1 := by
        have := congrArg Fin.val hlast
        simp [Fin.last] at this
        omega
      dsimp [i₂]
      congr 1
      ext; exact htv
    · left
      simp only [r₁, hS, ↓reduceIte] at hi
      exact hi

  -- Properties of c₁:
  have hc₁_miss : ∀ i : Fin n, c₁ i ≠ u_hi := by
    intro i hi
    by_cases hS : i ∈ S₁
    · simp only [c₁, hS, ↓reduceIte] at hi
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hS
      obtain ⟨t, rfl⟩ := hS
      by_cases ht0 : t.val = 0
      · have ht : t.castSucc = 0 := Fin.ext (by simpa [Fin.castSucc] using ht0)
        rw [ht, hx0] at hi
        exact hulo_ne_uhi hi
      · let t' : Fin r := ⟨t.val - 1, by omega⟩
        have hstep := hx_step t'
        have hts : t'.succ = t.castSucc := by ext; dsimp [t', Fin.castSucc]; omega
        rw [hts, hi] at hstep
        exact hmiss_uhi _ hstep
    · simp only [c₁, hS, ↓reduceIte] at hi
      exact hmiss_uhi i hi

  have hc₁_uniq : ∀ v : Fin n, v ≠ u → ∀ a b : Fin n, c₁ a = v → c₁ b = v → a = b := by
    intro v hvu a b ha hb
    by_cases haS : a ∈ S₁ <;> by_cases hbS : b ∈ S₁
    · simp only [c₁, haS, hbS, ↓reduceIte] at ha hb
      exact ha.trans hb.symm
    · simp only [c₁, haS, hbS, ↓reduceIte] at ha hb
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at haS
      obtain ⟨t, rfl⟩ := haS
      by_cases ht0 : t.val = 0
      · have ht : t.castSucc = 0 := Fin.ext (by simpa [Fin.castSucc] using ht0)
        rw [ht, hx0] at ha
        exact absurd (hb.trans ha.symm) (hmiss_ulo b)
      · let t' : Fin r := ⟨t.val - 1, by omega⟩
        have hstep := hx_step t'
        have hts : t'.succ = t.castSucc := by ext; dsimp [t', Fin.castSucc]; omega
        rw [hts, ha] at hstep
        have hbj : b = x t'.castSucc := hu_uniq v hvu b (x t'.castSucc) hb hstep
        have hb_in : b ∈ S₁ := by
          simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨t', hbj.symm⟩
        exact absurd hb_in hbS
    · simp only [c₁, haS, hbS, ↓reduceIte] at ha hb
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hbS
      obtain ⟨t, rfl⟩ := hbS
      by_cases ht0 : t.val = 0
      · have ht : t.castSucc = 0 := Fin.ext (by simpa [Fin.castSucc] using ht0)
        rw [ht, hx0] at hb
        exact absurd (ha.trans hb.symm) (hmiss_ulo a)
      · let t' : Fin r := ⟨t.val - 1, by omega⟩
        have hstep := hx_step t'
        have hts : t'.succ = t.castSucc := by ext; dsimp [t', Fin.castSucc]; omega
        rw [hts, hb] at hstep
        have haj : a = x t'.castSucc := hu_uniq v hvu a (x t'.castSucc) ha hstep
        have ha_in : a ∈ S₁ := by
          simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨t', haj.symm⟩
        exact absurd ha_in haS
    · simp only [c₁, haS, hbS, ↓reduceIte] at ha hb
      exact hu_uniq v hvu a b ha hb

  have hc₁_surj_ne : ∀ v : Fin n, v ≠ u → v ≠ u_hi → ∃ i : Fin n, c₁ i = v := by
    intro v hvu hvhi
    by_cases hvS : v ∈ S₁
    · exact ⟨v, by simp [c₁, hvS]⟩
    · have hvlo : v ≠ u_lo := fun h => hvS (h ▸ hulo_mem_S₁)
      have hv1 : v.val + 1 ≠ u.val := fun h => hvlo (Fin.ext (by omega))
      have hv2 : v.val ≠ u.val + 1 := fun h => hvhi (Fin.ext h)
      obtain ⟨k, hk⟩ := hsurj_rest v hv1 hv2
      by_cases hkS : k ∈ S₁
      · simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hkS
        obtain ⟨t, rfl⟩ := hkS
        rw [hx_step t] at hk
        have hne_last : t.succ ≠ Fin.last r := fun h => hvu (hk.symm.trans (by rw [h, hxr]))
        have htlt : t.val + 1 < r := by
          have hlt := t.isLt
          have hne : t.val + 1 ≠ r := fun h => hne_last (Fin.ext (by simpa [Fin.last] using h))
          omega
        have hv_in : v ∈ S₁ := by
          simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨⟨t.val + 1, htlt⟩, ?_⟩
          rw [← hk]; rfl
        exact absurd hv_in hvS
      · exact ⟨k, by simp [c₁, hkS, hk]⟩

  have hc₁_u_card : (Finset.univ.filter (fun k : Fin n => c₁ k = u)).card = 2 := by
    have hpart : (Finset.univ : Finset (Fin n)).card =
        ∑ v : Fin n, (Finset.univ.filter (fun k : Fin n => c₁ k = v)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := c₁) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hpart
    have huhi_mem : u_hi ∈ Finset.univ.erase u :=
      Finset.mem_erase.mpr ⟨huhi_ne_u, Finset.mem_univ u_hi⟩
    rw [← Finset.add_sum_erase _ _ huhi_mem] at hpart
    have hzero : (Finset.univ.filter (fun k : Fin n => c₁ k = u_hi)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun k _ => hc₁_miss k
    have hone : ∑ v ∈ (Finset.univ.erase u).erase u_hi,
        (Finset.univ.filter (fun k : Fin n => c₁ k = v)).card = n - 2 := by
      have hcongr : ∑ v ∈ (Finset.univ.erase u).erase u_hi,
          (Finset.univ.filter (fun k : Fin n => c₁ k = v)).card =
          ∑ _v ∈ (Finset.univ.erase u).erase u_hi, 1 := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        have hvhi : v ≠ u_hi := (Finset.mem_erase.mp hv).1
        have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        obtain ⟨k, hk⟩ := hc₁_surj_ne v hvu hvhi
        have hsing : Finset.univ.filter (fun j : Fin n => c₁ j = v) = {k} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj => hc₁_uniq v hvu j k hj hk, fun hj => hj ▸ hk⟩
        rw [hsing, Finset.card_singleton]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem huhi_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [hzero, hone] at hpart
    omega

  -- Step 2: Build the shifted transition function on edge indices Fin n.
  let step : Fin n → Option (Fin n) := fun k =>
    if h : (c₁ k).val = 0 ∨ c₁ k = u then none
    else
      let v : Fin n := ⟨(c₁ k).val - 1, by omega⟩
      have hvlo : v ≠ u_lo := by
        intro hveq
        have hvv : (c₁ k).val - 1 = u.val - 1 := by
          simpa [v, u_lo] using congrArg Fin.val hveq
        have hcne0 : (c₁ k).val ≠ 0 := fun h0 => h (Or.inl h0)
        exact h (Or.inr (Fin.ext (by omega)))
      some (hr₁_surj v hvlo).choose

  have hstep_none_iff : ∀ k : Fin n, step k = none ↔ (c₁ k).val = 0 ∨ c₁ k = u := by
    intro k
    dsimp [step]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨False.elim, fun hc => absurd hc h⟩

  have hstep_some_spec : ∀ k k' : Fin n, step k = some k' →
      0 < (c₁ k).val ∧ c₁ k ≠ u ∧ (r₁ k').val + 1 = (c₁ k).val ∧ r₁ k' ≠ u := by
    intro k k' hk
    dsimp [step] at hk
    split_ifs at hk with h
    push Not at h
    have hvlo : (⟨(c₁ k).val - 1, by have := (c₁ k).isLt; omega⟩ : Fin n) ≠ u_lo := by
      intro he
      have hvv := congrArg Fin.val he
      dsimp [u_lo] at hvv
      exact h.2 (Fin.ext (by omega))
    have hch := (hr₁_surj ⟨(c₁ k).val - 1, by have := (c₁ k).isLt; omega⟩ hvlo).choose_spec
    have hk'eq : k' = (hr₁_surj ⟨(c₁ k).val - 1, by have := (c₁ k).isLt; omega⟩ hvlo).choose :=
      (Option.some.inj hk).symm
    rw [← hk'eq] at hch
    have hrv : (r₁ k').val = (c₁ k).val - 1 := congrArg Fin.val hch
    have hne_uhi : c₁ k ≠ u_hi := hc₁_miss k
    have hrne_u : r₁ k' ≠ u := by
      intro hru
      apply hne_uhi
      apply Fin.ext
      have : (r₁ k').val = u.val := congrArg Fin.val hru
      dsimp [u_hi]; omega
    exact ⟨by omega, h.2, by omega, hrne_u⟩

  have hstep_inj : ∀ a b z : Fin n, step a = some z → step b = some z → a = b := by
    intro a b z ha hb
    obtain ⟨ha0, hau, har, _⟩ := hstep_some_spec a z ha
    obtain ⟨hb0, _, hbr, _⟩ := hstep_some_spec b z hb
    have hc_eq : c₁ a = c₁ b := Fin.ext (by omega)
    exact hc₁_uniq (c₁ a) hau a b rfl hc_eq.symm

  have hsrc₁ : ∀ a : Fin n, step a ≠ some i₁ := by
    intro a ha
    have hspec := hstep_some_spec a i₁ ha
    exact hspec.2.2.2 hr₁_i₁

  have hsrc₂ : ∀ a : Fin n, step a ≠ some i₂ := by
    intro a ha
    have hspec := hstep_some_spec a i₂ ha
    exact hspec.2.2.2 hr₁_i₂

  obtain ⟨m₁, p₁, hp₁_inj, hp₁0, hp₁_step, hp₁_end⟩ :=
    OMA.H1Proof.partial_orbit_terminates step hstep_inj i₁ hsrc₁
  obtain ⟨m₂, p₂, hp₂_inj, hp₂0, hp₂_step, hp₂_end⟩ :=
    OMA.H1Proof.partial_orbit_terminates step hstep_inj i₂ hsrc₂
  have hend_ne : p₁ (Fin.last m₁) ≠ p₂ (Fin.last m₂) :=
    OMA.H1Proof.partial_orbit_disjoint_ends step hstep_inj i₁ i₂ hi₁_ne_i₂ hsrc₁ hsrc₂
      m₁ m₂ p₁ p₂ hp₁0 hp₂0 hp₁_step hp₂_step

  have hex_win : ∃ (m : ℕ) (p : Fin (m + 1) → Fin n),
      Function.Injective p ∧
      (p 0 = i₁ ∨ p 0 = i₂) ∧
      (∀ t : Fin m, step (p t.castSucc) = some (p t.succ)) ∧
      c₁ (p (Fin.last m)) = u := by
    rcases (hstep_none_iff _).mp hp₁_end with h1z | h1u
    · rcases (hstep_none_iff _).mp hp₂_end with h2z | h2u
      · exfalso
        have hceq : c₁ (p₁ (Fin.last m₁)) = c₁ (p₂ (Fin.last m₂)) := Fin.ext (h1z.trans h2z.symm)
        have hne_u : c₁ (p₁ (Fin.last m₁)) ≠ u := fun h => by
          have := congrArg Fin.val h; omega
        exact hend_ne (hc₁_uniq _ hne_u _ _ rfl hceq.symm)
      · exact ⟨m₂, p₂, hp₂_inj, Or.inr hp₂0, hp₂_step, h2u⟩
    · exact ⟨m₁, p₁, hp₁_inj, Or.inl hp₁0, hp₁_step, h1u⟩

  -- Step 3: Reflect the winning path across col - row = 1.
  obtain ⟨m, p, hp_inj, hp0, hp_step, hp_end⟩ := hex_win
  let S₂ : Finset (Fin n) := Finset.univ.image p

  have hp_r0 : r₁ (p 0) = u := by
    rcases hp0 with h | h <;> rw [h]
    · exact hr₁_i₁
    · exact hr₁_i₂

  have hp_c_pos : ∀ i ∈ S₂, 0 < (c₁ i).val := by
    intro i hi
    simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hi
    obtain ⟨t, rfl⟩ := hi
    by_cases hlast : t = Fin.last m
    · rw [hlast, hp_end]; exact hu0
    · have htlt : t.val < m := by
        have hle := Nat.le_of_lt_succ t.isLt
        have hne : t.val ≠ m := fun h => hlast (Fin.ext (by simpa [Fin.last] using h))
        omega
      let t' : Fin m := ⟨t.val, htlt⟩
      have htc : t'.castSucc = t := Fin.ext rfl
      rw [← htc]
      exact (hstep_some_spec _ _ (hp_step t')).1

  have hp_r_lt : ∀ i ∈ S₂, (r₁ i).val + 1 < n := by
    intro i hi
    simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hi
    obtain ⟨t, rfl⟩ := hi
    by_cases ht0 : t = 0
    · rw [ht0, hp_r0]; exact hun
    · have htpos : 0 < t.val := by
        have : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
        omega
      let t' : Fin m := ⟨t.val - 1, by omega⟩
      have hts : t'.succ = t := Fin.ext (by dsimp [t']; omega)
      rw [← hts]
      have hsp := (hstep_some_spec _ _ (hp_step t')).2.2.1
      have hclt := (c₁ (p t'.castSucc)).isLt
      omega

  let r₂ : Fin n → Fin n := fun i =>
    if hi : i ∈ S₂ then ⟨(c₁ i).val - 1, by have := (c₁ i).isLt; omega⟩ else r₁ i
  let c₂ : Fin n → Fin n := fun i =>
    if hi : i ∈ S₂ then ⟨(r₁ i).val + 1, hp_r_lt i hi⟩ else c₁ i

  have hsum₂ : ∀ i : Fin n, (r₂ i).val + (c₂ i).val = (f i).val + i.val := by
    intro i
    by_cases hi : i ∈ S₂
    · have hpos := hp_c_pos i hi
      have h1 := hsum₁ i
      simp only [r₂, c₂, hi, ↓reduceDIte]
      omega
    · simp only [r₂, c₂, hi, ↓reduceDIte]
      exact hsum₁ i

  have hp_c_u_only_last : ∀ t : Fin (m + 1), c₁ (p t) = u → t = Fin.last m := by
    intro t ht
    by_contra hne
    have htlt : t.val < m := by
      have hle := Nat.le_of_lt_succ t.isLt
      have hnev : t.val ≠ m := fun h => hne (Fin.ext (by simpa [Fin.last] using h))
      omega
    let t' : Fin m := ⟨t.val, htlt⟩
    have htc : t'.castSucc = t := Fin.ext rfl
    rw [← htc] at ht
    exact (hstep_some_spec _ _ (hp_step t')).2.1 ht

  have hp_r_u_only_zero : ∀ t : Fin (m + 1), r₁ (p t) = u → t = 0 := by
    intro t ht
    by_contra hne
    have htpos : 0 < t.val := by
      have : t.val ≠ 0 := fun h => hne (Fin.ext h)
      omega
    let t' : Fin m := ⟨t.val - 1, by omega⟩
    have hts : t'.succ = t := Fin.ext (by dsimp [t']; omega)
    rw [← hts] at ht
    exact (hstep_some_spec _ _ (hp_step t')).2.2.2 ht

  have hr₂_cross : ∀ a b : Fin n, a ∈ S₂ → b ∉ S₂ → r₂ a ≠ r₂ b := by
    intro a b ha hb heq
    simp only [r₂, ha, hb, ↓reduceDIte] at heq
    have ha' := ha
    simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at ha'
    obtain ⟨t, rfl⟩ := ha'
    have hv : (c₁ (p t)).val - 1 = (r₁ b).val := congrArg Fin.val heq
    by_cases hlast : t = Fin.last m
    · rw [hlast, hp_end] at hv
      have hrb : r₁ b = u_lo := Fin.ext (by dsimp [u_lo]; omega)
      exact hr₁_miss b hrb
    · have htlt : t.val < m := by
        have hle := Nat.le_of_lt_succ t.isLt
        have hnev : t.val ≠ m := fun h => hlast (Fin.ext (by simpa [Fin.last] using h))
        omega
      let t' : Fin m := ⟨t.val, htlt⟩
      have htc : t'.castSucc = t := Fin.ext rfl
      rw [← htc] at hv
      obtain ⟨_, _, hstep_eq, hrne⟩ := hstep_some_spec _ _ (hp_step t')
      have hrb_eq : r₁ b = r₁ (p t'.succ) := Fin.ext (by omega)
      have hb_eq : b = p t'.succ := hr₁_uniq _ hrne b (p t'.succ) hrb_eq rfl
      exact hb (by simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨t'.succ, hb_eq.symm⟩)

  have hr₂_inj : Function.Injective r₂ := by
    intro a b hab
    by_cases ha : a ∈ S₂ <;> by_cases hb : b ∈ S₂
    · have hpa := hp_c_pos a ha
      have hpb := hp_c_pos b hb
      simp only [r₂, ha, hb, ↓reduceDIte] at hab
      have hceq : c₁ a = c₁ b := Fin.ext (by
        have hv := congrArg Fin.val hab; dsimp at hv; omega)
      by_cases hau : c₁ a = u
      · simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
        obtain ⟨t₁, rfl⟩ := ha
        obtain ⟨t₂, rfl⟩ := hb
        have ht₁ := hp_c_u_only_last t₁ hau
        have ht₂ := hp_c_u_only_last t₂ (hceq.symm.trans hau)
        rw [ht₁, ht₂]
      · exact hc₁_uniq (c₁ a) hau a b rfl hceq.symm
    · exact absurd hab (hr₂_cross a b ha hb)
    · exact absurd hab.symm (hr₂_cross b a hb ha)
    · simp only [r₂, ha, hb, ↓reduceDIte] at hab
      by_cases hau : r₁ a = u
      · have hbu : r₁ b = u := hab.symm.trans hau
        have ha_mem : a = i₁ ∨ a = i₂ := hr₁_u_cases a hau
        have hb_mem : b = i₁ ∨ b = i₂ := hr₁_u_cases b hbu
        have hp0_mem : p 0 ∈ S₂ := by
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨0, rfl⟩
        rcases hp0 with h0 | h0
        · have ha1 : a ≠ i₁ := fun h => ha (h ▸ h0 ▸ hp0_mem)
          have hb1 : b ≠ i₁ := fun h => hb (h ▸ h0 ▸ hp0_mem)
          rcases ha_mem with rfl | rfl
          · exact absurd rfl ha1
          · rcases hb_mem with rfl | rfl
            · exact absurd rfl hb1
            · rfl
        · have ha2 : a ≠ i₂ := fun h => ha (h ▸ h0 ▸ hp0_mem)
          have hb2 : b ≠ i₂ := fun h => hb (h ▸ h0 ▸ hp0_mem)
          rcases ha_mem with rfl | rfl
          · rcases hb_mem with rfl | rfl
            · rfl
            · exact absurd rfl hb2
          · exact absurd rfl ha2
      · exact hr₁_uniq (r₁ a) hau a b rfl hab.symm

  have hc₂_cross : ∀ a b : Fin n, a ∈ S₂ → b ∉ S₂ → c₂ a ≠ c₂ b := by
    intro a b ha hb heq
    simp only [c₂, ha, hb, ↓reduceDIte] at heq
    have ha' := ha
    simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at ha'
    obtain ⟨t, rfl⟩ := ha'
    have hv : (r₁ (p t)).val + 1 = (c₁ b).val := congrArg Fin.val heq
    by_cases ht0 : t = 0
    · rw [ht0, hp_r0] at hv
      have hcb : c₁ b = u_hi := Fin.ext (by dsimp [u_hi]; omega)
      exact hc₁_miss b hcb
    · have htpos : 0 < t.val := by
        have : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
        omega
      let t' : Fin m := ⟨t.val - 1, by omega⟩
      have hts : t'.succ = t := Fin.ext (by dsimp [t']; omega)
      rw [← hts] at hv
      obtain ⟨_, hcne, hstep_eq, _⟩ := hstep_some_spec _ _ (hp_step t')
      have hcb_eq : c₁ b = c₁ (p t'.castSucc) := Fin.ext (by omega)
      have hb_eq : b = p t'.castSucc := hc₁_uniq _ hcne b (p t'.castSucc) hcb_eq rfl
      exact hb (by simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨t'.castSucc, hb_eq.symm⟩)

  have hc₂_inj : Function.Injective c₂ := by
    intro a b hab
    by_cases ha : a ∈ S₂ <;> by_cases hb : b ∈ S₂
    · simp only [c₂, ha, hb, ↓reduceDIte] at hab
      have hreq : r₁ a = r₁ b := Fin.ext (by
        have hv := congrArg Fin.val hab; dsimp at hv; omega)
      by_cases hau : r₁ a = u
      · simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
        obtain ⟨t₁, rfl⟩ := ha
        obtain ⟨t₂, rfl⟩ := hb
        have ht₁ := hp_r_u_only_zero t₁ hau
        have ht₂ := hp_r_u_only_zero t₂ (hreq.symm.trans hau)
        rw [ht₁, ht₂]
      · exact hr₁_uniq (r₁ a) hau a b rfl hreq.symm
    · exact absurd hab (hc₂_cross a b ha hb)
    · exact absurd hab.symm (hc₂_cross b a hb ha)
    · simp only [c₂, ha, hb, ↓reduceDIte] at hab
      by_cases hau : c₁ a = u
      · have hbu : c₁ b = u := hab.symm.trans hau
        by_contra hne
        let e : Fin n := p (Fin.last m)
        have he_mem : e ∈ S₂ := by
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨Fin.last m, rfl⟩
        have hea : e ≠ a := fun h => ha (h ▸ he_mem)
        have heb : e ≠ b := fun h => hb (h ▸ he_mem)
        have hsub : ({e, a, b} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k : Fin n => c₁ k = u) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hk with rfl | rfl | rfl
          · exact hp_end
          · exact hau
          · exact hbu
        have hcard3 : ({e, a, b} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
          simp [hea, heb]
        have hle := Finset.card_le_card hsub
        omega
      · exact hc₁_uniq (c₁ a) hau a b rfl hab.symm

  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective r₂ ⟨hr₂_inj, Finite.surjective_of_injective hr₂_inj⟩
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective c₂ ⟨hc₂_inj, Finite.surjective_of_injective hc₂_inj⟩
  let ρ : Equiv.Perm (Fin n) := σ.symm
  let w : Equiv.Perm (Fin n) := ρ.trans τ
  refine ⟨w, ρ, fun k => ?_⟩
  have hrk : r₂ (ρ k) = k := σ.apply_symm_apply k
  have hwk : w k = c₂ (ρ k) := rfl
  have h2 := hsum₂ (ρ k)
  rw [hrk] at h2
  rw [hwk, add_comm]
  exact h2
