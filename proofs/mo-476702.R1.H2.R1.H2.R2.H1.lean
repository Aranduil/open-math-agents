import OMAReductions.R_mo_476702_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @retiredrats
-- Source: https://mathoverflow.net/questions/476702

-- The proof uses only natural-number arithmetic on exact quantities.
namespace FactorialBand

open Finset

def A (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, k.factorial

lemma A_zero : A 0 = 0 := by simp [A]

lemma A_succ (n : ℕ) : A (n+1) = A n + (n+1).factorial := by
  have hi : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  unfold A
  rw [hi,sum_insert (by simp),Nat.add_comm]
-- A binary product tree. Its two entries describe the action of a whole block:
-- (f,s) is sent to (f * u, s + f * v).
def tile : ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun x => (x+1,x+1)) fun j prev x =>
    let a := prev x
    let b := prev (x+2^j)
    (a.1*b.1,a.2+a.1*b.2)

theorem tile_spec (j x : ℕ) :
    (x+2^j).factorial = x.factorial*(tile j x).1 ∧
    A (x+2^j) = A x + x.factorial*(tile j x).2 := by
  induction j generalizing x with
  | zero =>
    change (x+1).factorial = x.factorial*(x+1) ∧ A (x+1) = A x+x.factorial*(x+1)
    rw [A_succ,Nat.factorial_succ,Nat.mul_comm (x+1)]
    exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨f,g⟩ := ih x
    obtain ⟨h,i⟩ := ih (x+2^j)
    rw [Nat.pow_succ,Nat.mul_two,← Nat.add_assoc,h,i,f,g]
    change x.factorial * (tile j x).1 * (tile j (x+2^j)).1 =
      x.factorial * ((tile j x).1 * (tile j (x+2^j)).1) ∧
      A x + x.factorial*(tile j x).2 + x.factorial*(tile j x).1*(tile j (x+2^j)).2 =
      A x + x.factorial*((tile j x).2 + (tile j x).1*(tile j (x+2^j)).2)
    rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

lemma stable (k n : ℕ) (h : k ≤ n) : A n ≡ A k [MOD k.factorial] := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.ModEq.rfl
  | succ n hn ih =>
    rw [A_succ]
    have hz := Nat.modEq_zero_iff_dvd.mpr (Nat.factorial_dvd_factorial (show k ≤ n+1 by omega))
    exact (ih.add hz).trans (by rw [Nat.add_zero])

lemma grows {k n : ℕ} (h : k ≤ n) :
    Nat.gcd (A k) k.factorial ∣ Nat.gcd (A n) n.factorial := by
  rw [← (stable k n h).gcd_eq]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right _ _).trans (Nat.factorial_dvd_factorial h))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem top : Nat.gcd (A 65536) (Nat.factorial 65536) = 99 := by
  have e : Nat.gcd (tile 16 0).2 (tile 16 0).1 = 99 := by decide +kernel
  obtain ⟨f,g⟩ := tile_spec 16 0
  rw [Nat.zero_add,Nat.factorial_zero,Nat.one_mul] at f
  rw [Nat.zero_add,A_zero,Nat.zero_add,Nat.factorial_zero,Nat.one_mul] at g
  rw [← f,← g, show (2 : ℕ)^16 = 65536 by decide] at e
  exact e

theorem plateau (k n : ℕ) (hk : 11 ≤ k) (hm : k ≤ 65536) (hn : k ≤ n) :
    Nat.gcd (A n) k.factorial = 99 := by
  have low : Nat.gcd (A 11) (Nat.factorial 11) = 99 := by decide +kernel
  rw [(stable k n hn).gcd_eq]
  have lo := grows hk
  have hi := grows hm
  rw [low] at lo
  rw [top] at hi
  exact Nat.dvd_antisymm hi lo

end FactorialBand

theorem OMA.solution : OMA.R_mo_476702_R1_H2_R1_H2_R2.H1 := by
  exact FactorialBand.plateau
