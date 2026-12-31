import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R2_H2_R1_H2_R1

/-!
Proof of `Rule30.centerColumn_not_eventually_periodic.R2.H2.R1.H2.R1.H2`:
if `X` is a finitely supported half-line Rule 30 evolution that is not injective, then its
rightmost `true` cell cannot exist at the earlier repeated row (since the rightmost `true` cell
drifts strictly right by `+1` at every step), forcing the repeated row and all subsequent rows
to be identically `false`, which yields arbitrarily large `c` with `X c 0 = false` in any
residue class modulo `p`.
-/

theorem OMA.solution :
    OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H2_R1_H2_R1.H2 := by
  intro X hninj ⟨K, hK⟩ hstep0 hstep p hp a b _ _
  have hfin : ∀ t j, K + t ≤ j → X t j = false := by
    intro t
    induction t with
    | zero =>
      intro j hj
      exact hK j (by omega)
    | succ t ih =>
      intro j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [hstep, ih (j + 2) (by omega), ih (j + 1) (by omega), ih j (by omega)]
        rfl
  have hpair : ∃ t₁ t₂, t₁ < t₂ ∧ X t₁ = X t₂ := by
    by_contra h
    push Not at h
    apply hninj
    intro x y hxy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact (h x y hlt hxy).elim
    · rfl
    · exact (h y x hgt hxy.symm).elim
  obtain ⟨t₁, t₂, hlt, heq⟩ := hpair
  have hall : ∀ j, X t₁ j = false := by
    by_contra hne
    push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    have hj₀_true : X t₁ j₀ = true := by
      cases h : X t₁ j₀ <;> simp_all
    let S : Finset ℕ := (Finset.range (K + t₁)).filter (fun j => X t₁ j = true)
    have hj₀_lt : j₀ < K + t₁ := by
      by_contra hge
      have := hfin t₁ j₀ (by omega)
      rw [this] at hj₀_true
      exact Bool.false_ne_true hj₀_true
    have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀_lt, hj₀_true⟩⟩
    let M : ℕ := S.max' hS_ne
    have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
    have hM_true : X t₁ M = true := (Finset.mem_filter.mp hM_mem).2
    have hM_max : ∀ j, M < j → X t₁ j = false := by
      intro j hj
      by_cases hjk : j < K + t₁
      · by_contra hnt
        have hjt : X t₁ j = true := by cases h : X t₁ j <;> simp_all
        have hle : j ≤ M :=
          Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hjt⟩)
        omega
      · exact hfin t₁ j (by omega)
    have hdrift : ∀ d, X (t₁ + d) (M + d) = true ∧ ∀ j, M + d < j → X (t₁ + d) j = false := by
      intro d
      induction d with
      | zero => exact ⟨hM_true, hM_max⟩
      | succ d ih =>
        refine ⟨?_, ?_⟩
        · rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega,
              show M + (d + 1) = (M + d) + 1 by omega,
              hstep, ih.2 (M + d + 2) (by omega), ih.2 (M + d + 1) (by omega), ih.1]
          rfl
        · intro j hj
          cases j with
          | zero => omega
          | succ j =>
            rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega,
                hstep, ih.2 (j + 2) (by omega), ih.2 (j + 1) (by omega), ih.2 j (by omega)]
            rfl
    have h1 := (hdrift (t₂ - t₁)).1
    rw [show t₁ + (t₂ - t₁) = t₂ by omega, ← heq] at h1
    have h2 := hM_max (M + (t₂ - t₁)) (by omega)
    rw [h2] at h1
    exact Bool.false_ne_true h1
  have hzero : ∀ d j, X (t₁ + d) j = false := by
    intro d
    induction d with
    | zero => exact hall
    | succ d ih =>
      intro j
      cases j with
      | zero =>
        rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega, hstep0, ih 1, ih 0]
        rfl
      | succ j =>
        rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega, hstep, ih (j + 2), ih (j + 1), ih j]
        rfl
  let c : ℕ := (t₁ + a) * p + (b + b) - a
  have hge : t₁ + a ≤ (t₁ + a) * p := Nat.le_mul_of_pos_right (t₁ + a) hp
  refine ⟨c, ?_, ?_⟩
  · have hc_eq : c = t₁ + (c - t₁) := by omega
    rw [hc_eq]
    exact hzero (c - t₁) 0
  · have hac : a + c = (b + b) + p * (t₁ + a) := by
      dsimp only [c]
      rw [mul_comm p (t₁ + a)]
      omega
    rw [hac, Nat.add_mul_mod_self_left]
