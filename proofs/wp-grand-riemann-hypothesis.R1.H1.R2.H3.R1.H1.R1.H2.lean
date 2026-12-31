import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1_H1_R1

-- Step wp-grand-riemann-hypothesis.R1.H1.R2.H3.R1.H1.R1.H2
-- Credit: @kimihiro64
/-!
The two integer multiplicities are ceil (r*n) and n. Keep the
subtraction of one on both sheets until passing to the limit.
After GaussianModel/AbcAndZeta/Zeta/ExplicitFormula/Defs.lean
in constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451.
-/

namespace WindowLimit
open Filter

theorem rounded (r : Real) (hr : 0 < r) :
    Tendsto (fun n : Nat => (Nat.ceil (r*n) : Real) / n) atTop (nhds r) := by
  exact (tendsto_nat_ceil_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop

theorem normalized (x y R X Y c A : Real) (hy : 0 < y)
    (le : ((x-1)^2+R*(y-1)^2)*X + (x-1)*(y-1)*Y <=
      c*(x+R*y)*(x+y)+A*(x^2+R*y^2)) :
    ((x/y-1/y)^2+R*(1-1/y)^2)*X + (x/y-1/y)*(1-1/y)*Y <=
      c*(x/y+R)*(x/y+1)+A*((x/y)^2+R) := by
  field_simp
  linarith only [le]

theorem passage : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1_H1_R1.H2 := by
  intro r c R X Y A hr eq eventually
  let S : Set (Prod Real Real) := {p |
    ((p.1-p.2)^2+R*(1-p.2)^2)*X+(p.1-p.2)*(1-p.2)*Y <=
      c*(p.1+R)*(p.1+1)+A*(p.1^2+R)}
  have closed : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have small : Tendsto (fun n : Nat => 1 / (n : Real)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have inside : Membership.mem S (r,0) := by
    refine closed.mem_of_tendsto ((rounded r hr).prodMk_nhds small) ?_
    filter_upwards [eventually_ge_atTop eventually.choose, eventually_gt_atTop (0 : Nat)]
      with n hn pos
    have yp : 0 < (n : Real) := by exact_mod_cast pos
    exact normalized _ _ _ _ _ _ _ yp (eventually.choose_spec n hn)
  change ((r-0)^2+R*(1-0)^2)*X + (r-0)*(1-0)*Y <=
    c*(r+R)*(r+1)+A*(r^2+R) at inside
  rw [eq] at inside
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  calc
    r^2 * (2*X+Y/r) = ((r-0)^2+r^2*(1-0)^2)*X + (r-0)*(1-0)*Y := by
      field_simp
      ring
    _ <= c*(r+r^2)*(r+1)+A*(r^2+r^2) := inside
    _ = r^2 * (c*(1+r)*(1+1/r)+2*A) := by
      field_simp
      ring

end WindowLimit

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1_H1_R1.H2 := by
  exact WindowLimit.passage
