import OMAReductions.R_maximum_clique_disk_graphs_complexity_R1

/-!
# Minimum-Radius Pivot Intersection Shortcut for Disk Graphs

Proves that for three disks `(o, t)`, `(p, r)`, `(q, s)` in `ℚ × ℚ` with `0 ≤ t ≤ min(r, s)`
such that `(o, t)` meets both `(p, r)` and `(q, s)`:
- If `o` lies inside both disks `(p, r)` and `(q, s)` (central disks), then `(p, r)` and
  `(q, s)` meet by the rational Cauchy-Schwarz / triangle inequality.
- Otherwise, if `‖p - q‖² ≤ max(‖o - p‖², ‖o - q‖²)`, then `(p, r)` and `(q, s)` meet
  because `t + r ≤ r + s` and `t + s ≤ r + s`.
-/

theorem OMA.solution : OMA.R_maximum_clique_disk_graphs_complexity_R1.H1 := by
  intro o p q t r s ht htr hts hop hoq hcase
  dsimp only [OMA.S_maximum_clique_disk_graphs_complexity.Meets] at hop hoq hcase ⊢
  have hr : 0 ≤ r := le_trans ht htr
  have hs : 0 ≤ s := le_trans ht hts
  rcases hcase with ⟨hp0, hq0⟩ | hfar
  · let ux : ℚ := p.1 - o.1
    let uy : ℚ := p.2 - o.2
    let vx : ℚ := o.1 - q.1
    let vy : ℚ := o.2 - q.2
    have hu : ux ^ 2 + uy ^ 2 ≤ r ^ 2 := by
      dsimp only [ux, uy]; linarith
    have hv : vx ^ 2 + vy ^ 2 ≤ s ^ 2 := by
      dsimp only [vx, vy]; linarith
    have hcs_id : (ux * vx + uy * vy) ^ 2 + (ux * vy - uy * vx) ^ 2 =
        (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := by ring
    have hcs_sq : (ux * vx + uy * vy) ^ 2 ≤ (r * s) ^ 2 := by
      have h1 : (ux * vx + uy * vy) ^ 2 ≤ (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := by
        nlinarith [sq_nonneg (ux * vy - uy * vx)]
      have h2 : (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) ≤ r ^ 2 * s ^ 2 :=
        mul_le_mul hu hv (by positivity) (by positivity)
      nlinarith
    have hdot : ux * vx + uy * vy ≤ r * s := by
      nlinarith [mul_nonneg hr hs]
    have hsum : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 =
        (ux ^ 2 + uy ^ 2) + (vx ^ 2 + vy ^ 2) + 2 * (ux * vx + uy * vy) := by
      dsimp only [ux, uy, vx, vy]; ring
    nlinarith
  · rcases le_max_iff.mp hfar with hp | hq
    · have h1 : (t + r) ^ 2 ≤ (r + s) ^ 2 := by nlinarith
      linarith
    · have h2 : (t + s) ^ 2 ≤ (r + s) ^ 2 := by nlinarith
      linarith
