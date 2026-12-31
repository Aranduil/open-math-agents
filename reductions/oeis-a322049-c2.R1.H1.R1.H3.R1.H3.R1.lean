import OMAReductions.R_oeis_a322049_c2_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction oeis-a322049-c2.R1.H1.R1.H3.R1.H3.R1
of step oeis-a322049-c2.R1.H1.R1.H3.R1.H3.
Credit: @Zihanbubu
The board and its exchange symmetry come from @GuillaumeBAUD-coder
(#399975) and @Valdemar1703 (#406273), with the prior credits there.
The comparison on a wedge is inspired by the half-plane method of
#414198 and the boundary question of @PythonProgrammer77 (#421313).
For m=2q the initial task compares two differently oriented fronts.
The diagonal square instead compares the same orientation by shifting
both coordinates by 3q. This preserves the distances to the diagonal
corner, including all its exceptional cells, across the induction.
-/

namespace OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1

open OMA.S_oeis_a322049_c2
open OMA.R_oeis_a322049_c2_R1.Corner

/-- No birth in the deep triangular gap between the two sloping rays. -/
def H1 : Prop :=
  ∀ k : ℕ,
    let m := (2:ℕ)^k
    128 ≤ m → ∀ x y : ℤ, (m:ℤ) ≤ y → y ≤ x → x-y < (m:ℤ) →
      (m:ℤ) ≤ 2*(3*(m:ℤ)-y) → 3*(m:ℤ)-y < 2*(3*(m:ℤ)-x) →
      (x,y) ∉ gen (2*m-1) \ gen (2*m-2)

/-- A purely diagonal translation on the northeast square. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let q := (2:ℕ)^k
    64 ≤ q → ∀ a b : ℤ, 2*(q:ℤ) ≤ a → 2*(q:ℤ) ≤ b →
      (a+3*(q:ℤ),b+3*(q:ℤ)) ∈ gen (4*q-1) \ gen (4*q-2) →
      (a,b) ∈ gen (2*q-1) \ gen (2*q-2)

/-- A two-way comparison on a wedge. The shoulder stops short
of the top edge except where the other source is out of range. -/
def H3 : Prop :=
  ∀ k : ℕ,
    let m := (2:ℕ)^k
    64 ≤ m → ∀ u v : ℤ, 0 ≤ v → v ≤ 2*u →
      ((m:ℤ)-1 ≤ u ∨ v ≤ 2*(m:ℤ)-48) →
      ((u+2*(m:ℤ),v+(m:ℤ)) ∈ gen (2*m-1) \ gen (2*m-2) ↔
        (u,v) ∈ gen (m-1) \ gen (m-2))

/-- A finite calibration at the seven smallest scales. -/
def H4 : Prop :=
  let Front : ℕ → ℤ → ℤ → Prop := fun i a b =>
    0 ≤ b ∧ b ≤ a ∧ (a,b) ∈ gen (i-1) ∧ (i = 1 ∨ (a,b) ∉ gen (i-2))
  ∀ k : ℕ,
    let m := (2:ℕ)^k
    m ≤ 64 → ∀ x y : ℤ, Front (2*m) x y → (m:ℤ) ≤ y → x-y < (m:ℤ) →
      Front m (y-(m:ℤ)) (x-2*(m:ℤ)) ∨
        (3*(m:ℤ)-x,3*(m:ℤ)-y) ∈ ({(4,5),(3,4),(2,3)} : Finset (ℤ × ℤ))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1.H3 := by
  intro gap diag wedge base
  unfold H1 at gap
  unfold H2 at diag
  unfold H3 at wedge
  unfold H4 at base
  unfold OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1.H3
  intro Front k
  induction k with
  | zero => exact base 0 (by decide)
  | succ k ih =>
    intro m x y f hy hd
    let q := (2:ℕ)^k
    have hm : m = 2*q := pow_succ' _ _
    have hyx := f.2.1
    by_cases hq : 64 ≤ q
    · have hlarge : 128 ≤ m := by omega
      have born : (x,y) ∈ gen (2*m-1) \ gen (2*m-2) :=
        Finset.mem_sdiff.mpr ⟨f.2.2.1,f.2.2.2.resolve_left (by omega)⟩
      by_cases inside : y-(m:ℤ) ≤ 2*(x-2*(m:ℤ)) ∧
          ((m:ℤ)-1 ≤ x-2*(m:ℤ) ∨ y-(m:ℤ) ≤ 2*(m:ℤ)-48)
      · have w := wedge (k+1) (by change 64 ≤ m; omega)
          (x-2*(m:ℤ)) (y-(m:ℤ)) (by omega) inside.1 inside.2
        change ((x-2*(m:ℤ)+2*(m:ℤ),y-(m:ℤ)+(m:ℤ)) ∈ gen (2*m-1) \ gen (2*m-2) ↔
          (x-2*(m:ℤ),y-(m:ℤ)) ∈ gen (m-1) \ gen (m-2)) at w
        rw [sub_add_cancel,sub_add_cancel] at w
        obtain ⟨on,prev⟩ := Finset.mem_sdiff.mp (w.mp born)
        exact Or.inl ⟨by omega,by omega,(gen_sw _ _ _).mpr on,
          Or.inr (fun h => prev ((gen_sw _ _ _).mp h))⟩
      have top : 3*(m:ℤ)-y < (q:ℤ) := by
        by_contra! hn
        exact gap (k+1) hlarge x y hy hyx hd
          (by change (m:ℤ) ≤ 2*(3*(m:ℤ)-y); omega)
          (by change 3*(m:ℤ)-y < 2*(3*(m:ℤ)-x); omega) born
      have narrow : x-y < (q:ℤ) := by omega
      let a := x-3*(q:ℤ)
      let b := y-3*(q:ℤ)
      have ha : 2*(q:ℤ) ≤ a := by unfold a; omega
      have hb : 2*(q:ℤ) ≤ b := by unfold b; omega
      have db := diag k hq a b ha hb (by
        change (x-3*(q:ℤ)+3*(q:ℤ),y-3*(q:ℤ)+3*(q:ℤ)) ∈ gen (4*q-1) \ gen (4*q-2)
        rw [sub_add_cancel,sub_add_cancel,show 4*q = 2*m by omega]
        exact born)
      obtain ⟨on,prev⟩ := Finset.mem_sdiff.mp db
      have old : Front (2*q) a b := ⟨by omega,by unfold a b; omega,on,Or.inr prev⟩
      have ba : (q:ℤ) ≤ b := by omega
      have ab : a-b < (q:ℤ) := by unfold a b; omega
      rcases ih a b old ba ab with h | h
      · obtain ⟨hu,hv,hon,hnew⟩ := h
        have oldbirth : (b-(q:ℤ),a-2*(q:ℤ)) ∈ gen (q-1) \ gen (q-2) :=
          Finset.mem_sdiff.mpr ⟨hon,hnew.resolve_left (by omega)⟩
        have newbirth := (wedge k hq (b-(q:ℤ)) (a-2*(q:ℤ)) hu
          (by change a-2*(q:ℤ) ≤ 2*(b-(q:ℤ)); omega) (Or.inl (by omega))).mpr oldbirth
        change (b-(q:ℤ)+2*(q:ℤ),a-2*(q:ℤ)+(q:ℤ)) ∈ gen (2*q-1) \ gen (2*q-2) at newbirth
        rw [show b-(q:ℤ)+2*(q:ℤ) = y-(m:ℤ) by unfold b; omega,
          show a-2*(q:ℤ)+(q:ℤ) = x-2*(m:ℤ) by unfold a; omega,← hm] at newbirth
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp newbirth
        exact Or.inl ⟨by omega,by omega,h1,Or.inr h2⟩
      · right
        rw [show 3*(m:ℤ)-x = 3*(q:ℤ)-a by unfold a; omega,
          show 3*(m:ℤ)-y = 3*(q:ℤ)-b by unfold b; omega]
        exact h
    · have hsmall : q ≤ 32 := by
        by_cases h : 6 ≤ k
        · have hq' : 64 ≤ q := le_trans (by decide : 64 ≤ 2^6) (Nat.pow_le_pow_right (by decide) h)
          contradiction
        · have h6 : k < 6 := by omega
          unfold q; interval_cases k <;> decide
      exact base (k+1) (by change m ≤ 64; omega) x y f hy hd

end OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1

