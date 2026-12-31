import OMAReductions.R_Erdos422_erdos_422_R2_H2_R2

-- Reduction Erdos422.erdos_422.R2.H2.R2.H1.R1 of step Erdos422.erdos_422.R2.H2.R2.H1
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R2.H2.R2.H1 (sparse late returns `20 * S.length ≤ t`)
via an eventual linear lower envelope `x ≤ 3 * f x` and a finite-window dip count on
`(2 * t, 3 * t]` (fully constructive: axioms `[propext, Quot.sound]`).

- H1 (Eventual 1/3 lower envelope): for all large `x`, `x ≤ 3 * f x`. Any late hit
  `x > 2 * t` with `f x ≤ t` is then trapped inside the exact length-`t` window
  `x ∈ (2 * t, 3 * t]`. Empirically on classical Q up to 5,000,000, `min Q(x)/x = 0.35065`
  (global) and `≥ 0.449` on `[2^21, 2^22)`, well above `1/3 ≈ 0.33333`.
- H2 (Near-boundary dip sparsity): eventually for all `t ≥ B`, at most `t / 20` indices
  in `(2 * t, 3 * t]` satisfy `f x ≤ t`. Empirically `|{x > 2t : Q(x) ≤ t}| / t` drops
  from `0.0297` at `t = 24576` to `0.0187` at `t = 1,000,000` (vs limit `0.0500`).

Taking `S` to be the filtered list of `f x` over `x ∈ (2 * t, 3 * t]` with `f x ≤ t`
gives `20 * S.length ≤ t` directly from H2 and membership of every late hit from H1.
-/

namespace OMA.R_Erdos422_erdos_422_R2_H2_R2_H1_R1

/-- Eventual one-third lower envelope `x ≤ 3 * f x`, trapping all late returns
`x > 2 * t` with `f x ≤ t` inside the length-`t` window `(2 * t, 3 * t]`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ B : ℕ, ∀ x : ℕ+, B ≤ (x : ℕ) → (x : ℕ) ≤ 3 * (f x : ℕ)

/-- Near-boundary dip sparsity: eventually for all `t ≥ B`, at most `t / 20` indices
in `(2 * t, 3 * t]` satisfy `f x ≤ t`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ B : ℕ, ∀ t : ℕ, B ≤ t →
      let q := fun i : ℕ => (f ⟨2 * t + i + 1, Nat.succ_pos _⟩ : ℕ)
      20 * (((List.range t).map q).filter (· ≤ t)).length ≤ t

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R2_H2_R2.H1 := by
  intro h₁ h₂ f hf
  obtain ⟨a, ha⟩ := h₁ f hf
  obtain ⟨b, hb⟩ := h₂ f hf
  refine ⟨max a b, fun t ht => ?_⟩
  let q := fun i : ℕ => (f ⟨2 * t + i + 1, Nat.succ_pos _⟩ : ℕ)
  refine ⟨((List.range t).map q).filter (· ≤ t), hb t (by omega), ?_⟩
  intro x hx hy
  have h := ha x (by omega)
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(x : ℕ) - (2 * t + 1),
    List.mem_range.mpr (by omega), ?_⟩, by simpa using hy⟩
  have e : (⟨2 * t + ((x : ℕ) - (2 * t + 1)) + 1, Nat.succ_pos _⟩ : ℕ+) = x :=
    Subtype.ext (by change 2 * t + ((x : ℕ) - (2 * t + 1)) + 1 = (x : ℕ); omega)
  unfold q
  rw [e]

end OMA.R_Erdos422_erdos_422_R2_H2_R2_H1_R1
