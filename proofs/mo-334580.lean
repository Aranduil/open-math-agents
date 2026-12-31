import OMAStatements.S_mo_334580
import Mathlib

open OMA.S_mo_334580

def f1Normal : Fin 4 → Fin 2 → ℤ :=
  ![![0, 1], ![1, 0], ![-1, -1], ![1, 1]]

def f1Rhs : Fin 4 → ℝ :=
  ![0, 0, -2, 1]

def f1Polytope : Set (Fin 2 → ℝ) :=
  halfSpacePolytope f1Normal f1Rhs

lemma mem_f1Polytope (x : Fin 2 → ℝ) :
    x ∈ f1Polytope ↔ 0 ≤ x 1 ∧ 0 ≤ x 0 ∧ x 0 + x 1 ≤ 2 ∧ 1 ≤ x 0 + x 1 := by
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    simp [Fin.sum_univ_two, f1Normal, f1Rhs] at h0 h1 h2 h3
    exact ⟨h0, h1, by linarith, h3⟩
  · intro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs] <;> linarith

lemma f1Compact : IsCompact f1Polytope := by
  refine isCompact_Icc.of_isClosed_subset (s := Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 2)) ?_ ?_
  · have heq : f1Polytope =
        ⋂ i : Fin 4, { x : Fin 2 → ℝ | f1Rhs i ≤ ∑ j : Fin 2, (f1Normal i j : ℝ) * x j } := by
      ext x
      simp [f1Polytope, halfSpacePolytope]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_le continuous_const ?_
    fun_prop
  · intro x hx
    rw [mem_f1Polytope] at hx
    constructor <;> intro j <;> fin_cases j <;> dsimp <;> linarith

lemma f1NonemptyInterior :
    ∃ x : Fin 2 → ℝ, ∀ i : Fin 4, f1Rhs i < ∑ j : Fin 2, (f1Normal i j : ℝ) * x j := by
  refine ⟨![3 / 4, 3 / 4], fun i => ?_⟩
  fin_cases i <;>
    simp [Fin.sum_univ_two, f1Normal, f1Rhs] <;>
    norm_num

lemma f1Irredundant :
    ∀ i : Fin 4, ∃ x : Fin 2 → ℝ,
      (∑ j : Fin 2, (f1Normal i j : ℝ) * x j = f1Rhs i) ∧
      (∀ k : Fin 4, k ≠ i → f1Rhs k < ∑ j : Fin 2, (f1Normal k j : ℝ) * x j) := by
  intro i
  fin_cases i
  · exact ⟨![3 / 2, 0], by simp [Fin.sum_univ_two, f1Normal, f1Rhs],
      fun k hk => by fin_cases k <;> simp_all [Fin.sum_univ_two, f1Normal, f1Rhs] <;> norm_num⟩
  · exact ⟨![0, 3 / 2], by simp [Fin.sum_univ_two, f1Normal, f1Rhs],
      fun k hk => by fin_cases k <;> simp_all [Fin.sum_univ_two, f1Normal, f1Rhs] <;> norm_num⟩
  · exact ⟨![1, 1], by simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num,
      fun k hk => by fin_cases k <;> simp_all [Fin.sum_univ_two, f1Normal, f1Rhs]⟩
  · exact ⟨![1 / 2, 1 / 2], by simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num,
      fun k hk => by fin_cases k <;> simp_all [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num⟩

lemma f1Extreme_cases {p : Fin 2 → ℝ} (hp : p ∈ f1Polytope.extremePoints ℝ) :
    p = ![1, 0] ∨ p = ![2, 0] ∨ p = ![0, 2] ∨ p = ![0, 1] := by
  have ⟨hmem, hext⟩ := mem_extremePoints_iff_left.mp hp
  have ⟨hy0, hx0, hsum2, hsum1⟩ := (mem_f1Polytope p).mp hmem
  by_cases hpos : 0 < p 0 ∧ 0 < p 1
  · exfalso
    set ε := min (p 0) (p 1) / 2 with hε_def
    have hε_pos : 0 < ε := div_pos (lt_min hpos.1 hpos.2) (by norm_num)
    have hm0 := min_le_left (p 0) (p 1)
    have hm1 := min_le_right (p 0) (p 1)
    let p₁ := ![p 0 + ε, p 1 - ε]
    let p₂ := ![p 0 - ε, p 1 + ε]
    have hp₁ : p₁ ∈ f1Polytope := by
      refine (mem_f1Polytope p₁).mpr ⟨?_, ?_, ?_, ?_⟩ <;> simp [p₁] <;> linarith
    have hp₂ : p₂ ∈ f1Polytope := by
      refine (mem_f1Polytope p₂).mpr ⟨?_, ?_, ?_, ?_⟩ <;> simp [p₂] <;> linarith
    have heq := hext p₁ hp₁ p₂ hp₂ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by ext j; fin_cases j <;> simp [p₁, p₂] <;> ring⟩
    have h0 := congrFun heq 0
    simp [p₁] at h0
    linarith
  · have hzero : p 0 = 0 ∨ p 1 = 0 := by
      by_contra h
      push Not at h
      exact hpos ⟨lt_of_le_of_ne' hx0 h.1, lt_of_le_of_ne' hy0 h.2⟩
    rcases hzero with hx | hy
    · by_cases hy1 : p 1 = 1
      · right; right; right
        ext j; fin_cases j <;> simp_all
      · by_cases hy2 : p 1 = 2
        · right; right; left
          ext j; fin_cases j <;> simp_all
        · exfalso
          have h1lt : 1 < p 1 := lt_of_le_of_ne (by linarith) (Ne.symm hy1)
          have hlt2 : p 1 < 2 := lt_of_le_of_ne (by linarith) hy2
          set ε := min (p 1 - 1) (2 - p 1) / 2 with hε_def
          have hε_pos : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
          have hm0 := min_le_left (p 1 - 1) (2 - p 1)
          have hm1 := min_le_right (p 1 - 1) (2 - p 1)
          let p₁ := ![0, p 1 + ε]
          let p₂ := ![0, p 1 - ε]
          have hp₁ : p₁ ∈ f1Polytope := by
            refine (mem_f1Polytope p₁).mpr ⟨?_, ?_, ?_, ?_⟩ <;> simp [p₁] <;> linarith
          have hp₂ : p₂ ∈ f1Polytope := by
            refine (mem_f1Polytope p₂).mpr ⟨?_, ?_, ?_, ?_⟩ <;> simp [p₂] <;> linarith
          have heq := hext p₁ hp₁ p₂ hp₂ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
            by ext j; fin_cases j <;> (simp [p₁, p₂, hx]; try ring)⟩
          have h1 := congrFun heq 1
          simp [p₁] at h1
          linarith
    · by_cases hx1 : p 0 = 1
      · left
        ext j; fin_cases j <;> simp_all
      · by_cases hx2 : p 0 = 2
        · right; left
          ext j; fin_cases j <;> simp_all
        · exfalso
          have h1lt : 1 < p 0 := lt_of_le_of_ne (by linarith) (Ne.symm hx1)
          have hlt2 : p 0 < 2 := lt_of_le_of_ne (by linarith) hx2
          set ε := min (p 0 - 1) (2 - p 0) / 2 with hε_def
          have hε_pos : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
          have hm0 := min_le_left (p 0 - 1) (2 - p 0)
          have hm1 := min_le_right (p 0 - 1) (2 - p 0)
          let p₁ := ![p 0 + ε, 0]
          let p₂ := ![p 0 - ε, 0]
          have hp₁ : p₁ ∈ f1Polytope := by
            refine (mem_f1Polytope p₁).mpr ⟨?_, ?_, ?_, ?_⟩ <;> simp [p₁] <;> linarith
          have hp₂ : p₂ ∈ f1Polytope := by
            refine (mem_f1Polytope p₂).mpr ⟨?_, ?_, ?_, ?_⟩ <;> simp [p₂] <;> linarith
          have heq := hext p₁ hp₁ p₂ hp₂ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
            by ext j; fin_cases j <;> (simp [p₁, p₂, hy]; try ring)⟩
          have h0 := congrFun heq 0
          simp [p₁] at h0
          linarith

lemma f1DelzantCond :
    ∀ p ∈ f1Polytope.extremePoints ℝ,
      ∃ idx : Fin 2 ↪ Fin 4,
        (∀ i : Fin 4,
          (∑ j : Fin 2, (f1Normal i j : ℝ) * p j = f1Rhs i) ↔ i ∈ Set.range idx) ∧
        IsUnit (Matrix.of (fun k j : Fin 2 => f1Normal (idx k) j)).det := by
  intro p hp
  rcases f1Extreme_cases hp with rfl | rfl | rfl | rfl
  · refine ⟨⟨![0, 3], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · decide
  · refine ⟨⟨![0, 2], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · decide
  · refine ⟨⟨![1, 2], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · decide
  · refine ⟨⟨![1, 3], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · decide

def f1Delzant : DelzantPolytope 2 4 where
  dim_pos := by norm_num
  normal := f1Normal
  rhs := f1Rhs
  compact := f1Compact
  nonempty_interior := f1NonemptyInterior
  irredundant := f1Irredundant
  delzant := f1DelzantCond

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334580.main) := by
  intro h
  have h2 := h 2 4 f1Delzant
  have h1 : 1 ∈ positiveChernValues f1Delzant :=
    ⟨by norm_num, ![1, 1, 0, -1], by decide, by decide⟩
  have hle : minimalChernNumber f1Delzant ≤ 1 := Nat.sInf_le h1
  omega
