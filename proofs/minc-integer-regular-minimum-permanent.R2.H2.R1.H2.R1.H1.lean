import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H2_R1

-- Step minc-integer-regular-minimum-permanent.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction minc-integer-regular-minimum-permanent.R2.H2.R1.H2.R1
-- Credit: @ordinarybob
-- Credit: @Cube-Oakley
-- Original note from @Cube-Oakley's independent shortening in PR #400129
-- The first merged proof is due to @ordinarybob. This shorter proof is independent.
-- This revision builds on @Cube-Oakley's proof and shares the permutation sums
-- between the gain argument and the final construction of the witness.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400129
-- H1 := ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℕ) (i x y j : Fin n),     2 ≤ X i x → X i y = 0 → X j x < X j y →     let Y : Matrix (Fin n) (Fin n) ℕ := fun r c =>       if r = i then (if c = x then X r c - 1 else if c = y then X r c + 1 else X r c)       else if r = j then (if c = x then X r c + 1 else if c = y then X r c - 1 else X r c)       else X r c     X.permanent < Y.permanent →     ∃ (u z : Fin n) (p : Equiv.Perm (Fin n)), u ≠ i ∧ u ≠ j ∧ z ≠ x ∧ z ≠ y ∧       p x = i ∧ p y = u ∧ p z = j ∧ (∀ c, c ≠ x → c ≠ y → c ≠ z → 0 < X (p c) c) ∧       ((X u x < X u y ∧ X j z < X i z) ∨ (X u y < X u x ∧ X i z < X j z))

open Finset

/-- Add the two orders of the chosen columns. The complementary
product is computed in X for either matrix. -/
private theorem sum_pairs {n : ℕ} (X M : Matrix (Fin n) (Fin n) ℕ)
    (x y : Fin n) (xy : x ≠ y)
    (same : ∀ r c, c ≠ x → c ≠ y → M r c = X r c) :
    let S := (univ.erase x).erase y
    let w := fun p : Equiv.Perm (Fin n) => ∏ c ∈ S, X (p c) c
    (∑ p : Equiv.Perm (Fin n),
      (M (p x) x * M (p y) y + M (p y) x * M (p x) y) * w p) =
      M.permanent + M.permanent := by
  intro S w
  let t := fun p : Equiv.Perm (Fin n) => ∏ c, M (p c) c
  let D : Equiv.Perm (Fin n) := Equiv.swap x y
  have eq (p : Equiv.Perm (Fin n)) :
      t p = M (p x) x * M (p y) y * w p := by
    have rest : w p = ∏ c ∈ S, M (p c) c := by
      refine prod_congr rfl fun c h => ?_
      exact (same _ _ (mem_erase.mp (mem_erase.mp h).2).1 (mem_erase.mp h).1).symm
    rw [rest,mul_assoc]
    unfold S
    rw [mul_prod_erase _ (fun c => M (p c) c) (mem_erase.mpr ⟨xy.symm,mem_univ y⟩),
      mul_prod_erase _ (fun c => M (p c) c) (mem_univ x)]
  have right : (∑ p, t (p * D)) = M.permanent :=
    Equiv.sum_comp (Equiv.mulRight D) t
  have left : (∑ p, t p) = M.permanent := rfl
  calc
    _ = ∑ p, (t p + t (p * D)) := by
      refine sum_congr rfl fun p _ => ?_
      have er : w (p * D) = w p := by
        refine prod_congr rfl fun c hc => ?_
        have cy := (mem_erase.mp hc).1
        have cx := (mem_erase.mp (mem_erase.mp hc).2).1
        rw [Equiv.Perm.mul_apply,show D c = c from Equiv.swap_apply_of_ne_of_ne cx cy]
      rw [eq,eq,er,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
        show D x = y from Equiv.swap_apply_left x y,
        show D y = x from Equiv.swap_apply_right x y,add_mul]
    _ = _ := by rw [sum_add_distrib,left,right]

/-- If both selected columns use the two selected rows, their
combined coefficient can only fall. -/
private theorem both_rows (a c d : ℕ) (ha : 2 ≤ a) (hcd : c < d) :
    (a-1) * (d-1) + (c+1) * 1 ≤ a*d + c*0 := by
  have ha' : 1 ≤ a := by omega
  have hd : 1 ≤ d := by omega
  zify [ha',hd] at ha hcd ⊢
  linarith

/-- In a group using precisely one selected row, the gain factors
as two entry differences times the product on the remaining columns. -/
private theorem cross_sign (a c d r s l t w : ℕ) (ha : 2 ≤ a) (hcd : c < d)
    (h : (a*s + r*0)*(t*w) + (c*s + r*d)*(l*w) <
      ((a-1)*s + r*1)*(t*w) + ((c+1)*s + r*(d-1))*(l*w)) :
    0 < w ∧ ((r < s ∧ t < l) ∨ (s < r ∧ l < t)) := by
  have pos : 0 < w := by
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at h
  refine ⟨pos,?_⟩
  have g : (a*s + r*0)*t + (c*s + r*d)*l <
      ((a-1)*s + r*1)*t + ((c+1)*s + r*(d-1))*l := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le w)
    simpa only [add_mul,mul_assoc] using h
  have ha' : 1 ≤ a := by omega
  have hd : 1 ≤ d := by omega
  zify [ha',hd] at g
  have e : 0 < ((r:ℤ)-s) * ((t:ℤ)-l) := by linarith only [g]
  rcases mul_pos_iff.mp e with h|h
  · right
    omega
  · left
    omega

/-- Add the two row orders as well. Some four-term sum grows, and we
can orient it so the first selected column lands on the first row. -/
theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H2_R1.H1 := by

  intro n X i x y j ha hz hcd Y inc
  have xy : x ≠ y := by
    rintro rfl
    omega
  have ij : i ≠ j := by
    rintro rfl
    omega
  have cols (r c : Fin n) (a : c ≠ x) (b : c ≠ y) : Y r c = X r c := by
    simp [Y,a,b]
  have rows (r c : Fin n) (a : r ≠ i) (b : r ≠ j) : Y r c = X r c := by
    simp [Y,a,b]
  have ix : Y i x = X i x - 1 := by simp [Y]
  have iy : Y i y = 1 := by simp [Y,xy.symm,hz]
  have jx : Y j x = X j x + 1 := by simp [Y,ij.symm]
  have jy : Y j y = X j y - 1 := by simp [Y,ij.symm,xy.symm]
  let S := (univ.erase x).erase y
  let w := fun p : Equiv.Perm (Fin n) => ∏ c ∈ S, X (p c) c
  let B := fun (M : Matrix (Fin n) (Fin n) ℕ) (p : Equiv.Perm (Fin n)) =>
    (M (p x) x * M (p y) y + M (p y) x * M (p x) y) * w p
  let R : Equiv.Perm (Fin n) := Equiv.swap i j
  have g : ∃ p : Equiv.Perm (Fin n), p x = i ∧ B X p + B X (R*p) < B Y p + B Y (R*p) := by
    let D : Equiv.Perm (Fin n) := Equiv.swap x y
    let F := fun M (p : Equiv.Perm (Fin n)) => B M p + B M (R*p)
    have four (M : Matrix (Fin n) (Fin n) ℕ) (same : ∀ r c, c ≠ x → c ≠ y → M r c = X r c) :
        (∑ p, F M p) = M.permanent + M.permanent + (M.permanent + M.permanent) := by
      have l : (∑ p, B M p) = M.permanent + M.permanent := sum_pairs X M x y xy same
      have r : (∑ p, B M (R*p)) = ∑ p, B M p := Equiv.sum_comp (Equiv.mulLeft R) (B M)
      unfold F
      rw [sum_add_distrib,r,l]
    have s : (∑ p, F X p) < ∑ p, F Y p := by
      rw [four X (fun _ _ _ _ => rfl),four Y cols]
      omega
    have rev (M p) : F M (R*p) = F M p := by
      unfold F
      rw [← mul_assoc,show R*R = 1 from Equiv.swap_mul_self i j,one_mul,add_comm]
    have changeCol (M p) : B M (p*D) = B M p := by
      have er : w (p * D) = w p := by
        refine prod_congr rfl fun c hc => ?_
        have cy := (mem_erase.mp hc).1
        have cx := (mem_erase.mp (mem_erase.mp hc).2).1
        rw [Equiv.Perm.mul_apply,show D c = c from Equiv.swap_apply_of_ne_of_ne cx cy]
      unfold B
      rw [er,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
        show D x = y from Equiv.swap_apply_left x y,
        show D y = x from Equiv.swap_apply_right x y,add_comm]
    have flip (M p) : F M (p*D) = F M p := by
      unfold F
      rw [← mul_assoc,changeCol,changeCol]
    have orient (p : Equiv.Perm (Fin n)) (h : F X p < F Y p) (e : p x = i ∨ p x = j) :
        ∃ q : Equiv.Perm (Fin n), q x = i ∧ F X q < F Y q := by
      rcases e with a|a
      · exact ⟨p,a,h⟩
      · exact ⟨R*p,by rw [Equiv.Perm.mul_apply,a]; exact Equiv.swap_apply_right i j,
          by rw [rev,rev]; exact h⟩
    obtain ⟨p,_,h⟩ := exists_lt_of_sum_lt s
    by_cases xhit : p x = i ∨ p x = j
    · exact orient p h xhit
    by_cases yhit : p y = i ∨ p y = j
    · apply orient (p*D)
      · rwa [flip,flip]
      · rwa [Equiv.Perm.mul_apply,show D x = y from Equiv.swap_apply_left x y]
    obtain ⟨xi,xj⟩ := not_or.mp xhit
    obtain ⟨yi,yj⟩ := not_or.mp yhit
    have miss (q : Equiv.Perm (Fin n)) (a : q x = p x) (b : q y = p y) : B Y q = B X q := by
      unfold B
      rw [a,b,rows _ _ xi xj,rows _ _ yi yj,rows _ _ yi yj,rows _ _ xi xj]
    unfold F at h
    rw [miss p rfl rfl,miss (R*p) (Equiv.swap_apply_of_ne_of_ne xi xj)
      (Equiv.swap_apply_of_ne_of_ne yi yj)] at h
    exact (lt_irrefl _ h).elim
  obtain ⟨p,hx,h⟩ := g
  have rx : (R*p) x = j := by
    rw [Equiv.Perm.mul_apply,hx]
    exact Equiv.swap_apply_left i j
  have ui : p y ≠ i := fun e => xy (p.injective (hx.trans e.symm))
  by_cases uj : p y = j
  · have ry : (R*p) y = i := by
      rw [Equiv.Perm.mul_apply,uj]
      exact Equiv.swap_apply_right i j
    have a := both_rows _ _ _ ha hcd
    have b : (X j x + 1)*1 + (X i x - 1)*(X j y - 1) ≤ X j x*0 + X i x*X j y := by
      rw [add_comm,add_comm (X j x * 0)]
      exact a
    simp only [B,hx,uj,rx,ry,ix,iy,jx,jy,hz] at h
    exact (h.not_ge (Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ b))).elim
  have ry : (R*p) y = p y := Equiv.swap_apply_of_ne_of_ne ui uj
  obtain ⟨z,ez⟩ := p.surjective j
  have zx : z ≠ x := fun e => ij (hx.symm.trans ((congrArg p e.symm).trans ez))
  have zy : z ≠ y := fun e => uj ((congrArg p e.symm).trans ez)
  have zs : z ∈ S := mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,mem_univ _⟩⟩
  let L := ∏ c ∈ S.erase z, X (p c) c
  have wp : w p = X j z * L := by
    rw [← ez]
    exact (mul_prod_erase S (fun c => X (p c) c) zs).symm
  have wr : w (R*p) = X i z * L := by
    have r : (R*p) z = i := by
      rw [Equiv.Perm.mul_apply,ez]
      exact Equiv.swap_apply_right i j
    have same : (∏ c ∈ S.erase z, X ((R*p) c) c) = L := by
      refine prod_congr rfl fun c hc => ?_
      have nz := (mem_erase.mp hc).1
      have nx := (mem_erase.mp (mem_erase.mp (mem_erase.mp hc).2).2).1
      have ci : p c ≠ i := fun e => nx (p.injective (e.trans hx.symm))
      have cj : p c ≠ j := fun e => nz (p.injective (e.trans ez.symm))
      rw [Equiv.Perm.mul_apply,show R (p c) = p c from Equiv.swap_apply_of_ne_of_ne ci cj]
    unfold w
    rw [← mul_prod_erase S (fun c => X ((R*p) c) c) zs,r,same]
  simp only [B,hx,rx,ry,ix,iy,jx,jy,hz,rows _ x ui uj,rows _ y ui uj,wp,wr] at h
  obtain ⟨pos,sign⟩ := cross_sign _ _ _ _ _ _ _ _ ha hcd h
  refine ⟨p y,z,p,ui,uj,zx,zy,hx,rfl,ez,?_,sign⟩
  intro c cx cy cz
  have hc : c ∈ S.erase z :=
    mem_erase.mpr ⟨cz,mem_erase.mpr ⟨cy,mem_erase.mpr ⟨cx,mem_univ _⟩⟩⟩
  by_contra! zero
  have eq : L = 0 := prod_eq_zero hc (Nat.eq_zero_of_le_zero zero)
  exact pos.ne' eq
