import OMAReductions.R_oeis_a230596_R2_H2_R1

/-
# A230596: congruence tables for seven h, with modulus less than 2h+1

Credit: @retiredrats
Source: https://oeis.org/A230596
Only the two residues a and b are needed. Each table is checked
in the kernel, including nonsquarefree k. The lift is over Z.
-/
namespace SevenTables

def row (h k : ℕ) : Bool :=
  (List.range k).all fun a =>
    (List.range k).all fun b =>
      decide ((a^2+h*(h+1)*b^2)%k ≠ 0 ∨ ((2*a^2)%k=0 ∧ (2*a*b)%k=0))

def table (h : ℕ) : Bool :=
  (List.range (2*h)).all (fun i => row h (i+1))

theorem residue (k : ℕ) (hk : 0 < k) (a : ℤ) :
    ∃ i : ℕ, i < k ∧ (i:ℤ) ≡ a [ZMOD k] := by
  have hp : 0 < (k:ℤ) := by omega
  refine ⟨(a%k).toNat,by have := Int.emod_lt_of_pos a hp;omega,?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
  exact Int.mod_modEq _ _

theorem use_table {h : ℕ} (ok : table h = true) (k : ℕ) (lo : 0 < k)
    (hi : k < 2*h+1) (a b : ℤ) (dv : (k:ℤ) ∣ a^2+(h:ℤ)*(h+1)*b^2) :
    (k:ℤ) ∣ 2*a^2 ∧ (k:ℤ) ∣ 2*a*b := by
  obtain ⟨i,il,ia⟩ := residue k lo a
  obtain ⟨j,jl,jb⟩ := residue k lo b
  unfold table at ok
  have t := List.all_eq_true.mp ok (k-1) (List.mem_range.mpr (by omega))
  change row h (k-1+1)=true at t
  rw [Nat.sub_add_cancel lo] at t
  simp only [row,List.all_eq_true,List.mem_range,decide_eq_true_eq] at t
  have g : (k:ℤ) ∣ (i:ℤ)^2+(h:ℤ)*(h+1)*(j:ℤ)^2 :=
    ((ia.pow 2).add ((jb.pow 2).mul_left _)).dvd_iff.mpr dv
  have m : k ∣ i^2+h*(h+1)*j^2 := by exact_mod_cast g
  obtain ⟨c,d⟩ := (t i il j jl).resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd m))
  refine ⟨((ia.pow 2).mul_left 2).dvd_iff.mp ?_,((ia.mul_left 2).mul jb).dvd_iff.mp ?_⟩
  · exact_mod_cast (Nat.dvd_of_mod_eq_zero c)
  · exact_mod_cast (Nat.dvd_of_mod_eq_zero d)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem checks (h : ℕ) (mem : h ∈ ([1,2,3,5,6,14,21] : List ℕ)) : table h=true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

open OMA.R_oeis_a230596_R2_H2_R1

theorem all_tables : H1 :=
  fun h m => use_table (checks h m)

theorem seven_criteria {h x D : ℕ} (mem : h ∈ ([1,2,3,5,6,14,21] : List ℕ))
    (eq : 2*x=h*(h+1)) (pos : 0 < D) :
    (∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=D ∧ x*y*z=t*(t+1)/2) ↔
      ¬ (1+2*x*D^2).Prime :=
  criterion all_tables mem eq pos

end SevenTables

theorem OMA.solution : OMA.R_oeis_a230596_R2_H2_R1.H1 := SevenTables.all_tables
