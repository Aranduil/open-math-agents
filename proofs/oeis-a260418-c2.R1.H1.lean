import OMAReductions.R_oeis_a260418_c2_R1

/-
# Ten exact fibres of A260418

Credit: @retiredrats
Source: https://oeis.org/A260418
For each candidate x,y at most one positive z is possible.
Use an integer square root test after discarding the given pair.
-/
namespace Singleton260418
open OMA.S_oeis_a260418_c2

def row (n u v x : ℕ) : ℕ → Bool :=
  Nat.rec true (fun j acc =>
    let r := 12*n+5-4*x^4-4*(j+1)^2
    acc && decide ((x=u ∧ j+1=v) ∨ r=0 ∨ r.sqrt^2 ≠ r))

def table (n u v Y : ℕ) : ℕ → Bool :=
  Nat.rec true (fun x acc => acc && row n u v x Y)

theorem unique_pair {n u v X Y x y z : ℕ} (h : table n u v Y X = true)
    (hx : x < X) (hy : 0 < y) (hy' : y ≤ Y) (hz : 0 < z)
    (e : 12*n+5=4*x^4+4*y^2+z^2) : x=u ∧ y=v := by
  have rowok : row n u v x Y = true := by
    induction X with
    | zero => omega
    | succ X ih =>
      change (table n u v Y X && row n u v X Y) = true at h
      rw [Bool.and_eq_true] at h
      by_cases k : x=X
      · exact k.symm ▸ h.2
      · exact ih h.1 (by omega)
  clear h
  induction Y with
  | zero => omega
  | succ Y ih =>
    let r := 12*n+5-4*x^4-4*(Y+1)^2
    change (row n u v x Y && decide ((x=u ∧ Y+1=v) ∨ r=0 ∨ r.sqrt^2 ≠ r)) = true at rowok
    rw [Bool.and_eq_true,decide_eq_true_eq] at rowok
    by_cases k : y=Y+1
    · subst y
      have ez : r=z^2 := by unfold r;omega
      have nz : r ≠ 0 := by rw [ez];positivity
      have sq : r.sqrt^2=r := by rw [ez,pow_two z,Nat.sqrt_eq,pow_two]
      exact rowok.2.resolve_right (not_or.mpr ⟨nz,not_not.mpr sq⟩)
    · exact ih (by omega) rowok.1

theorem fibre (n u v w X Y : ℕ)
    (h : 0 < v ∧ 0 < w ∧ 12*n+5=4*u^4+4*v^2+w^2 ∧
      12*n+5 < 4*X^4 ∧ 12*n+5 < 4*(Y+1)^2)
    (ok : table n u v Y X = true) : a n=1 := by
  obtain ⟨hv,hw,eq,bx,byy⟩ := h
  unfold a
  apply Finset.card_eq_one.mpr
  refine ⟨(u,v,w),?_⟩
  ext ⟨x,y,z⟩
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_singleton]
  constructor
  · rintro ⟨_,hy,hz,e⟩
    have i : x < X := by
      by_contra! he
      have := Nat.pow_le_pow_left he 4
      omega
    have j : y ≤ Y := by
      by_contra! he
      have : (Y+1)^2 ≤ y^2 := Nat.pow_le_pow_left he 2
      omega
    obtain ⟨rfl,rfl⟩ := unique_pair ok i hy j hz e
    have zw : z*z=w*w := by rw [← pow_two,← pow_two];omega
    have same := congrArg Nat.sqrt zw
    rw [Nat.sqrt_eq,Nat.sqrt_eq] at same
    rw [same]
  · intro p
    simp only [Prod.mk.injEq] at p
    obtain ⟨rfl,rfl,rfl⟩ := p
    have := Nat.le_self_pow (by decide : 4 ≠ 0) x
    have := Nat.le_self_pow (by decide : 2 ≠ 0) y
    have := Nat.le_self_pow (by decide : 2 ≠ 0) z
    exact ⟨by omega,hv,hw,eq⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem ten : ∀ n : ℕ, n ∈ ([0,4,54,159,289,999,1175,1404,16391,39688] : List ℕ) → a n=1 := by
  intro n h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fibre 0 0 1 1 2 1 (by decide) (by decide +kernel)
  · exact fibre 4 0 1 7 2 3 (by decide) (by decide +kernel)
  · exact fibre 54 0 11 13 4 12 (by decide) (by decide +kernel)
  · exact fibre 159 0 4 43 5 21 (by decide) (by decide +kernel)
  · exact fibre 289 1 19 45 6 29 (by decide) (by decide +kernel)
  · exact fibre 999 7 21 25 8 54 (by decide) (by decide +kernel)
  · exact fibre 1175 3 55 41 8 59 (by decide) (by decide +kernel)
  · exact fibre 1404 3 10 127 9 64 (by decide) (by decide +kernel)
  · exact fibre 16391 5 207 151 15 221 (by decide) (by decide +kernel)
  · exact fibre 39688 5 50 681 19 345 (by decide) (by decide +kernel)

end Singleton260418

theorem OMA.solution : OMA.R_oeis_a260418_c2_R1.H1 := Singleton260418.ten
