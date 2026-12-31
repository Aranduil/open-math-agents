import OMAReductions.R_mo_460928_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @retiredrats
-- Source: https://mathoverflow.net/questions/460928

/- The loops count down over positive integers. Check the cheaper congruences first.
The surviving two squares are checked by kernel evaluation of integer arithmetic. -/
namespace SidonGap5

def allPos (p : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true (fun j prev => p (j+1) && prev)

theorem extract (p : ℕ → Bool) (n : ℕ) (h : allPos p n = true)
    (j : ℕ) (hj : 0 < j) (le : j ≤ n) : p j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (p (n+1) && allPos p n) = true at h
    obtain ⟨hi,ht⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : j = n+1
    · rw [e]; exact hi
    · exact ih ht (by omega)

-- The bits are the quadratic residues modulo 64*63.
-- Only the inclusion of all squares is needed, checked below.
def possibleSquare (h : ℕ) : Bool :=
  (0x2000200000000000002000002000002000010000002000000001000000202000002010002000000000002000000000201000002000012000202000000000002010210000000000002000002000012000000000002000000010000000202000002000002000010000002010000000200010002000002000203000000000002000200010000001002000012000002000000000002000010000000010202000002010012000000000002000000000200000002000002000202000010000002000200000000000002000002010002001000000003000000000000000202000012000002000000000002010010000200000002001002000212000000000002000200010000000002000002000002000010000002010000001000010202000002000002000000000002000000010200000002000012000202000000000002000210000000010002000002010012000000000003000000000000000202000002000002000011000002000000000200000002000002010202000000000002000200000000001002000012000002000000000002010010000000000202000002000012000000000002000000010201000002000002000202000010000002010200000000010002000002000002001000000002000000010000000202000012000002000001000002000010000200010002001002010213 : ℕ).testBit (h % 4032)

set_option maxRecDepth 12000 in
theorem possible_square (z : ℕ) : possibleSquare (z^2) = true := by
  have all : allPos (fun i => possibleSquare ((i-1)^2)) 4032 = true := by decide +kernel
  have ok := extract _ _ all (z%4032+1) (Nat.succ_pos _)
    (Nat.mod_lt _ (by decide : 0 < 4032))
  change possibleSquare ((z%4032+1-1)^2) = true at ok
  rw [Nat.add_sub_cancel] at ok
  unfold possibleSquare at *
  rwa [Nat.pow_mod z 2 4032]

def test (a q y : ℕ) : Bool :=
  let m := a + 30*q
  if m^5 % y != a^5 % y then true else
  let v := 4*((m+y)^5-a^5)+y^5
  if v % (5*y) != 0 then true else
  if !possibleSquare (v/(5*y)) then true else
  let z := (v / (5*y)).sqrt
  if v != 5*y*z^2 then true else
  let s := (2*z-y^2).sqrt
  2*z != s^2 + y^2

def one (q : ℕ) : Bool :=
  allPos (fun a => allPos (test a q) (148699 * (a+30*q) / 851301)) 300

-- Keep the eight kernel computations independent so each has a small working set.
theorem joinPos (p : ℕ → Bool) (i : ℕ) (h : p (i+1) = true)
    (prev : allPos p i = true) : allPos p (i+1) = true :=
  Bool.and_eq_true_iff.mpr ⟨h,prev⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem check1 : one 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem check2 : one 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem check3 : one 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem check4 : one 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem check5 : one 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem check6 : one 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem check7 : one 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem check8 : one 8 = true := by decide +kernel

theorem trials : allPos one 8 = true := by
  apply joinPos one 7 check8
  apply joinPos one 6 check7
  apply joinPos one 5 check6
  apply joinPos one 4 check5
  apply joinPos one 3 check4
  apply joinPos one 2 check3
  apply joinPos one 1 check2
  apply joinPos one 0 check1
  rfl

end SidonGap5

open SidonGap5

theorem OMA.solution : OMA.R_mo_460928_R1_H2_R1_H1_R2.H3 := by
  intro a q y ha ha' hq hq' hy hsize hmod v z s hv hs
  have t := extract one 8 trials q hq hq'
  unfold one at t
  have h := extract _ _ (extract _ _ t a ha ha') y hy
    ((Nat.le_div_iff_mul_le (by decide : 0 < 851301)).mpr (by omega))
  have hd : v % (5*y) = 0 := Nat.mod_eq_zero_of_dvd ⟨z^2,hv⟩
  have sw : possibleSquare (v/(5*y)) = true := by
    rw [hv,Nat.mul_div_cancel_left _ (by omega),possible_square]
  have ht : (if (a+30*q)^5 % y != a^5 % y then true else
      if v % (5*y) != 0 then true else if !possibleSquare (v/(5*y)) then true else
      if v != 5*y*z^2 then true else
      (2*z != s^2+y^2)) = true := h
  simp only [hmod,hd,sw,Bool.not_true,bne_self_eq_false,Bool.false_eq_true,if_false] at ht
  simp [hv,hs] at ht
