import OMAStatements.S_mo_102644

open OMA.S_mo_102644

private theorem difference (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (k : ℤ) (h : u-v = 2*k) : u=v := by
  have h₁ : (-1:ℝ) < k := by linarith [hu.1,hv.2]
  have h₂ : (k:ℝ) < 1 := by linarith [hu.2,hv.1]
  have h₁' : (-1:ℤ) < k := by exact_mod_cast h₁
  have h₂' : k < 1 := by exact_mod_cast h₂
  have he : k=0 := by omega
  rw [he] at h
  norm_num at h
  linarith

private theorem sum (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (k : ℤ) (h : u+v = 2*k) : u=v := by
  have h₁ : (0:ℝ) ≤ k := by linarith [hu.1,hv.1]
  have h₂ : (k:ℝ) ≤ 1 := by linarith [hu.2,hv.2]
  have h₁' : (0:ℤ) ≤ k := by exact_mod_cast h₁
  have h₂' : k ≤ 1 := by exact_mod_cast h₂
  interval_cases k <;> norm_num at h <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨by intro x; simp [reflectZero],by intro x; dsimp [reflectOne]; ring,?_,?_⟩
  · intro x
    dsimp [reflectZero,reflectOne]
    ring
  · intro x
    let k := ⌊x/2⌋
    let r := x-2*(k:ℝ)
    have hlo : (k:ℝ) ≤ x/2 := Int.floor_le _
    have hhi : x/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    have hr : 0 ≤ r ∧ r < 2 := by dsimp [r]; constructor <;> linarith
    have hex : ∃ y : ℝ, (0 ≤ y ∧ y ≤ 1) ∧ orbit x y := by
      by_cases h : r ≤ 1
      · exact ⟨r,⟨hr.1,h⟩,k,Or.inl (by dsimp [r]; ring)⟩
      · refine ⟨2-r,⟨by linarith [hr.2],by linarith⟩,k+1,Or.inr ?_⟩
        push_cast
        dsimp [r]
        ring
    obtain ⟨y,hy,⟨a,ha⟩⟩ := hex
    refine ⟨y,⟨hy,a,ha⟩,?_⟩
    rintro z ⟨hz,b,hb⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · apply difference z y hz hy (a-b)
      push_cast
      linarith only [ha,hb]
    · apply sum z y hz hy (b-a)
      push_cast
      linarith only [ha,hb]
    · apply sum z y hz hy (a-b)
      push_cast
      linarith only [ha,hb]
    · apply difference z y hz hy (b-a)
      push_cast
      linarith only [ha,hb]