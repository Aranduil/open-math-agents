import OMAStatements.S_oeis_a078098
import Mathlib.Tactic.Ring

open OMA.S_oeis_a078098

def W (n k) :=
  let (x,y,z) := window n k
  x+2*y+z

theorem mono (n i j) (h : i≤j) : W n i ≤ W n j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply ih.trans
    simp only [W,window,Nat.dist]
    omega

-- As long as the middle entry is at least d, two steps subtract d
-- from it and add d to each outer entry.
theorem pairs {n k b d q r : ℕ} (l : q*d+r≤b)
    (h : window n k = (b-(q*d+r),q*d+r,b+d-(q*d+r))) :
    window n (k+2*q) = (b-r,r,b+d-r) := by
  induction q generalizing k with
  | zero => simpa using h
  | succ q ih =>
    rw [Nat.succ_mul] at h l
    rw [show k+2*(q+1)=k+2+2*q by omega]
    apply ih (by omega)
    simp only [window,h,Nat.dist,Prod.mk.injEq]
    omega

-- Each exceptional step increases W by at least 2L. For any prescribed
-- number of such steps a sufficiently large initial gap suffices.
theorem gains (m q r y : ℕ) : ∃ T : ℕ, ∀ n k x z d L,
    T+L≤d → window n k=(x,y,z) → z=q*d+r → z=x+2*y+d →
    ∃ j, W n k+m*(2*L) ≤ W n j := by
  induction m generalizing q r y with
  | zero => exact ⟨0,fun _ k _ _ _ _ _ _ _ _ => ⟨k,by simp⟩⟩
  | succ m ih =>
    obtain ⟨T,f⟩ := ih (q+1) (2*(q+1)*r+y) r
    refine ⟨T+2*r,?_⟩
    intro n k x z d L l h a b
    have p := pairs (n:=n) (k:=k+1) (b:=z+y) (q:=q) (r:=r) (d:=d) (by omega)
      (by simp only [window,h,Nat.dist,Prod.mk.injEq]; omega)
    have e : z+y+d-r = (q+1)*(d-2*r)+(2*(q+1)*r+y) := by
      have c : d-2*r+2*r=d := by omega
      calc
        _ = (q+1)*d+y := by rw [Nat.add_mul,Nat.one_mul];omega
        _ = (q+1)*(d-2*r+2*r)+y := by rw [c]
        _ = _ := by ring
    obtain ⟨j,g⟩ := f _ _ _ _ (d-2*r) L (by omega) p e (by omega)
    refine ⟨j,?_⟩
    rw [Nat.succ_mul]
    simp only [W,p,h] at *
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078098.main) := by
  rintro ⟨C,h⟩
  obtain ⟨T,f⟩ := gains (2*C+1) 1 3 1
  let n := T+2
  obtain ⟨j,g⟩ := f n 0 1 (2*n+1) (2*n-2) n (by omega) rfl (by omega) (by omega)
  obtain ⟨t,l⟩ := h n (by omega)
  let i := j+t
  have b := g.trans (mono n j i (by omega))
  rw [show (2*C+1)*(2*n)=4*(C*n)+2*n by ring] at b
  have a := (l i (by omega)).2
  have d := (l (i+1) (by omega)).2
  have e := (l (i+2) (by omega)).2
  simp only [W,u,window] at a d e b
  omega
