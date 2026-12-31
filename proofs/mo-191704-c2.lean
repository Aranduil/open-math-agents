import OMAStatements.S_mo_191704_c2

/-!
The derivative of the Wronskian.

By the product rule `W' = y₁' y₂' + y₁ y₂'' - y₁'' y₂ - y₁' y₂'`, and with
`y_i'' = q y_i - l_i y_i` this is `(l₁ - l₂) y₁ y₂`. The counterexample is `q = 0` on `(-1, 1)`,
`y₁ = 1` (`l₁ = 0`), `y₂ = cosh` (`l₂ = -1`), `x₀ = 0`: the Wronskian is `sinh`, zero at `0`
with derivative `cosh 0 = 1`. The first-zero step (`first_zero`): the Wronskian has one sign
on the connected set `0 ≤ α < αs`, hence a weak sign at `αs`, so its zero there is an extremum.
-/

namespace OMA.P_mo_191704_c2
open OMA.S_mo_191704_c2 Set

lemma wronskian_hasDerivAt (a b : ℝ) (q : ℝ → ℝ) (l₁ l₂ : ℝ) (y₁ y₂ : ℝ → ℝ)
    (h1 : IsSolution a b q l₁ y₁) (h2 : IsSolution a b q l₂ y₂) (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (wronskian y₁ y₂) ((l₁ - l₂) * y₁ x * y₂ x) x := by
  obtain ⟨a1, a2⟩ := h1 x hx
  obtain ⟨b1, b2⟩ := h2 x hx
  have h := (a1.mul b2).sub (a2.mul b1)
  have e : wronskian y₁ y₂ = (fun t => y₁ t * deriv y₂ t) - fun t => deriv y₁ t * y₂ t := by
    funext t; rfl
  rw [e]
  exact h.congr_deriv (by ring)

lemma sol_one : IsSolution (-1) 1 (fun _ => (0 : ℝ)) 0 (fun _ => (1 : ℝ)) := by
  intro x _
  have hd : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := by
    funext t; simp
  refine ⟨?_, ?_⟩
  · rw [hd]; exact hasDerivAt_const x 1
  · rw [hd]
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by ring)

lemma sol_cosh : IsSolution (-1) 1 (fun _ => (0 : ℝ)) (-1) Real.cosh := by
  intro x _
  refine ⟨?_, ?_⟩
  · rw [Real.deriv_cosh]; exact Real.hasDerivAt_cosh x
  · rw [Real.deriv_cosh]
    exact (Real.hasDerivAt_sinh x).congr_deriv (by ring)

/-- The first-zero step: a jointly continuous family of Wronskians with no zero for
`0 ≤ α < αs` keeps one sign there, so a zero at `αs` is an extremum. -/
lemma first_zero (y₁ y₂ : ℝ → ℝ → ℝ) (αs x₀ : ℝ)
    (hc : Continuous (fun p : ℝ × ℝ => wronskian (y₁ p.1) (y₂ p.1) p.2)) (hpos : 0 < αs)
    (hnz : ∀ α, 0 ≤ α → α < αs → ∀ x, wronskian (y₁ α) (y₂ α) x ≠ 0)
    (h0 : wronskian (y₁ αs) (y₂ αs) x₀ = 0) :
    deriv (wronskian (y₁ αs) (y₂ αs)) x₀ = 0 := by
  have hS : IsPreconnected (Ico 0 αs ×ˢ (univ : Set ℝ)) :=
    ((convex_Ico 0 αs).prod convex_univ).isPreconnected
  have hcl : ∀ x : ℝ, (αs, x) ∈ closure (Ico 0 αs ×ˢ (univ : Set ℝ)) := by
    intro x
    rw [closure_prod_eq, closure_Ico hpos.ne, closure_univ]
    exact ⟨⟨hpos.le, le_rfl⟩, trivial⟩
  have hsign : (∀ p ∈ Ico 0 αs ×ˢ (univ : Set ℝ), 0 < wronskian (y₁ p.1) (y₂ p.1) p.2) ∨
      (∀ p ∈ Ico 0 αs ×ˢ (univ : Set ℝ), wronskian (y₁ p.1) (y₂ p.1) p.2 < 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨p, hp, hp'⟩, ⟨r, hr, hr'⟩⟩ := hcon
    have hp0 := hnz p.1 hp.1.1 hp.1.2 p.2
    have hr0 := hnz r.1 hr.1.1 hr.1.2 r.2
    obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hp hr hc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hp', hr'⟩)
    exact hnz z.1 hz.1.1 hz.1.2 z.2 hz0
  rcases hsign with h | h
  · have hsub : closure (Ico 0 αs ×ˢ (univ : Set ℝ)) ⊆
        {p : ℝ × ℝ | 0 ≤ wronskian (y₁ p.1) (y₂ p.1) p.2} :=
      closure_minimal (fun p hp => (h p hp).le) (isClosed_le continuous_const hc)
    have hmin : IsLocalMin (wronskian (y₁ αs) (y₂ αs)) x₀ :=
      Filter.Eventually.of_forall fun x => by rw [h0]; exact hsub (hcl x)
    exact hmin.deriv_eq_zero
  · have hsub : closure (Ico 0 αs ×ˢ (univ : Set ℝ)) ⊆
        {p : ℝ × ℝ | wronskian (y₁ p.1) (y₂ p.1) p.2 ≤ 0} :=
      closure_minimal (fun p hp => (h p hp).le) (isClosed_le hc continuous_const)
    have hmax : IsLocalMax (wronskian (y₁ αs) (y₂ αs)) x₀ :=
      Filter.Eventually.of_forall fun x => by rw [h0]; exact hsub (hcl x)
    exact hmax.deriv_eq_zero

theorem result :
    (∀ (a b : ℝ) (q : ℝ → ℝ) (l₁ l₂ : ℝ) (y₁ y₂ : ℝ → ℝ),
      IsSolution a b q l₁ y₁ → IsSolution a b q l₂ y₂ →
      ∀ x ∈ Ioo a b, HasDerivAt (wronskian y₁ y₂) ((l₁ - l₂) * y₁ x * y₂ x) x) ∧
    (∀ (a b : ℝ) (q : ℝ → ℝ) (l₁ l₂ : ℝ) (y₁ y₂ : ℝ → ℝ) (x₀ : ℝ),
      l₁ ≠ l₂ → IsSolution a b q l₁ y₁ → IsSolution a b q l₂ y₂ → x₀ ∈ Ioo a b →
      (deriv (wronskian y₁ y₂) x₀ = 0 ↔ y₁ x₀ = 0 ∨ y₂ x₀ = 0)) ∧
    (∃ (a b : ℝ) (q : ℝ → ℝ) (l₁ l₂ : ℝ) (y₁ y₂ : ℝ → ℝ) (x₀ : ℝ),
      ContinuousOn q (Ioo a b) ∧ l₁ ≠ l₂ ∧
      IsSolution a b q l₁ y₁ ∧ IsSolution a b q l₂ y₂ ∧
      x₀ ∈ Ioo a b ∧ wronskian y₁ y₂ x₀ = 0 ∧ deriv (wronskian y₁ y₂) x₀ ≠ 0) ∧
    (∀ (y₁ y₂ : ℝ → ℝ → ℝ) (αs x₀ : ℝ),
      Continuous (fun p : ℝ × ℝ => wronskian (y₁ p.1) (y₂ p.1) p.2) → 0 < αs →
      (∀ α, 0 ≤ α → α < αs → ∀ x, wronskian (y₁ α) (y₂ α) x ≠ 0) →
      wronskian (y₁ αs) (y₂ αs) x₀ = 0 →
      deriv (wronskian (y₁ αs) (y₂ αs)) x₀ = 0) := by
  refine ⟨?_, ?_, ?_, first_zero⟩
  · intro a b q l₁ l₂ y₁ y₂ h1 h2 x hx
    exact wronskian_hasDerivAt a b q l₁ l₂ y₁ y₂ h1 h2 x hx
  · intro a b q l₁ l₂ y₁ y₂ x₀ hl h1 h2 hx
    rw [(wronskian_hasDerivAt a b q l₁ l₂ y₁ y₂ h1 h2 x₀ hx).deriv]
    have hne : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hl
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' hne
        · exact Or.inl h''
      · exact Or.inr h'
    · rintro (h | h) <;> simp [h]
  · have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨-1, 1, fun _ => 0, 0, -1, fun _ => 1, Real.cosh, 0, continuousOn_const, by norm_num,
      sol_one, sol_cosh, h0, ?_, ?_⟩
    · simp [wronskian, Real.deriv_cosh]
    · rw [(wronskian_hasDerivAt _ _ _ _ _ _ _ sol_one sol_cosh 0 h0).deriv]
      simp

end OMA.P_mo_191704_c2

theorem OMA.solution : type_of% @OMA.S_mo_191704_c2.main := OMA.P_mo_191704_c2.result
