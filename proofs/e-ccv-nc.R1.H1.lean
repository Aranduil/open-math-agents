import OMAReductions.R_e_ccv_nc_R1

/-!
Proof of `e-ccv-nc.R1.H1`.

We split the wire sum into the gate endpoints `{g.1, g.2}` and the untouched wires. On every
untouched wire `i ∉ {g.1, g.2}`, `compareWires b g i = b i` and `y i = x i ≥ 0`, so its
contribution is at most twice the previous contribution. On `{g.1, g.2}`, case-splitting on
`g.1 = g.2` and the Boolean values of `b g.1`, `b g.2` closes the inequality linearly from
`0 ≤ x, y ≤ 1` and `y g.1 + y g.2 = x g.1 + x g.2`.
-/

open OMA.S_e_ccv_nc Finset

theorem OMA.solution : OMA.R_e_ccv_nc_R1.H1 := by
  intro n b g x y hx hy hmass hidle
  rcases g with ⟨u, v⟩
  let fY : Fin n → ℝ := fun i => if compareWires b (u, v) i then 0 else y i
  let fX : Fin n → ℝ := fun i => if b i then 0 else x i
  have hrest : ∀ i : Fin n, i ≠ u → i ≠ v → fY i ≤ 2 * fX i := by
    intro i hiu hiv
    have hbi : compareWires b (u, v) i = b i := by
      simp [compareWires, hiu, hiv]
    have hxi : 0 ≤ x i := (hx i).1
    simp only [fY, fX, hbi, hidle i hiu hiv]
    cases b i <;> simp <;> linarith
  by_cases huv : u = v
  · subst huv
    have hyu : y u = x u := by linarith
    have hsum_y : ∑ i : Fin n, fY i = fY u + ∑ i ∈ univ.erase u, fY i := by
      rw [add_sum_erase univ fY (mem_univ u)]
    have hsum_x : ∑ i : Fin n, fX i = fX u + ∑ i ∈ univ.erase u, fX i := by
      rw [add_sum_erase univ fX (mem_univ u)]
    have herase : ∑ i ∈ univ.erase u, fY i ≤ 2 * ∑ i ∈ univ.erase u, fX i := by
      rw [mul_sum]
      exact sum_le_sum fun i hi =>
        hrest i (mem_erase.mp hi).1 (mem_erase.mp hi).1
    have hbu : compareWires b (u, u) u = b u := by
      simp [compareWires]
    have hpair : fY u + y u ≤ 2 * fX u + (if compareWires b (u, u) u then (1 : ℝ) else 0) := by
      have hxu0 := (hx u).1
      have hxu1 := (hx u).2
      simp only [fY, fX, hbu, hyu]
      cases b u <;> simp <;> linarith
    change (∑ i, fY i) + y u ≤ 2 * (∑ i, fX i) + (if compareWires b (u, u) u then 1 else 0)
    rw [hsum_y, hsum_x]
    linarith
  · have hv_mem : v ∈ univ.erase u := mem_erase.mpr ⟨Ne.symm huv, mem_univ v⟩
    have hsum_y : ∑ i : Fin n, fY i = fY u + fY v + ∑ i ∈ (univ.erase u).erase v, fY i := by
      rw [add_assoc, add_sum_erase (univ.erase u) fY hv_mem, add_sum_erase univ fY (mem_univ u)]
    have hsum_x : ∑ i : Fin n, fX i = fX u + fX v + ∑ i ∈ (univ.erase u).erase v, fX i := by
      rw [add_assoc, add_sum_erase (univ.erase u) fX hv_mem, add_sum_erase univ fX (mem_univ u)]
    have herase : ∑ i ∈ (univ.erase u).erase v, fY i ≤
        2 * ∑ i ∈ (univ.erase u).erase v, fX i := by
      rw [mul_sum]
      exact sum_le_sum fun i hi =>
        hrest i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
    have hbu : compareWires b (u, v) u = (b u && b v) := by
      simp [compareWires, huv]
    have hbv : compareWires b (u, v) v = (b u || b v) := by
      simp [compareWires]
    have hpair : fY u + fY v + y v ≤
        2 * (fX u + fX v) + (if compareWires b (u, v) v then (1 : ℝ) else 0) := by
      have hxu0 := (hx u).1; have hxu1 := (hx u).2
      have hxv0 := (hx v).1; have hxv1 := (hx v).2
      have hyu0 := (hy u).1; have hyv1 := (hy v).2
      simp only [fY, fX, hbu, hbv]
      cases b u <;> cases b v <;> simp <;> linarith
    change (∑ i, fY i) + y v ≤ 2 * (∑ i, fX i) + (if compareWires b (u, v) v then 1 else 0)
    rw [hsum_y, hsum_x]
    linarith
