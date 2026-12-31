import OMAReductions.R_Erdos124_erdos124_ne_zero_R3_H1_R1
import Mathlib

/-! A bitset certificate for all integers from 77614 to 6153362.
At each step retain each old sum and add a single shifted copy.
Both the bit computation and the label checks are kernel reductions. -/

open Finset Filter
open scoped Pointwise
namespace PowerSeed
def mask (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun p t => t ||| (t <<< (p.1 ^ p.2))) 1

def block (a b : ℕ) : ℕ := ((1 <<< (b+1-a)) - 1) <<< a

theorem extract (l : List (ℕ × ℕ)) (a b : ℕ)
    (cert : mask l &&& block a b = block a b)
    (n : ℕ) (ha : a ≤ n) (hb : n ≤ b) : (mask l).testBit n = true := by
  have inside : (block a b).testBit n = true := by
    rw [block,Nat.testBit_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  have hx := congrArg (fun z : ℕ => z.testBit n) cert
  change (mask l &&& block a b).testBit n = (block a b).testBit n at hx
  simpa only [Nat.testBit_and,inside,Bool.and_true] using hx

theorem sound (D : Finset ℕ) (l : List (ℕ × ℕ)) (distinct : l.Nodup)
    (valid : ∀ p ∈ l, p.1 ∈ D) (n : ℕ) (hit : (mask l).testBit n = true) :
    ∃ s : ℕ → Finset ℕ, (∀ e : ℕ, ∀ j ∈ s e, (e,j) ∈ l) ∧
      (∑ e ∈ D, ∑ j ∈ s e, e ^ j) = n := by
  induction l generalizing n with
  | nil =>
    change Nat.testBit 1 n = true at hit
    have eq : n = 0 := by
      have m := Nat.testBit_two_pow_sub_one 1 n
      change Nat.testBit 1 n = _ at m
      rw [hit] at m
      have : n < 1 := of_decide_eq_true m.symm
      omega
    exact ⟨fun _ => ∅,by simp,by simp [eq]⟩
  | cons p l ih =>
    obtain ⟨d,i⟩ := p
    have hd := valid (d,i) (List.mem_cons_self ..)
    obtain ⟨no,nd⟩ := List.nodup_cons.mp distinct
    have prev := ih nd (fun p hp => valid p (List.mem_cons_of_mem _ hp))
    change (mask l ||| mask l <<< (d ^ i)).testBit n = true at hit
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
    rcases hit with hit | ⟨le,hit⟩
    · obtain ⟨s,hs,eq⟩ := prev _ hit
      exact ⟨s,fun e j hj => List.mem_cons_of_mem _ (hs e j hj),eq⟩
    obtain ⟨s,hs,eq⟩ := prev _ hit
    have miss : i ∉ s d := fun hi => no (hs d i hi)
    let t := Function.update s d (insert i (s d))
    refine ⟨t,?_,?_⟩
    · intro e j hj
      by_cases he : e = d
      · subst e
        simp only [t,Function.update_self,mem_insert] at hj
        rcases hj with rfl | hj
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hs d j hj)
      · exact List.mem_cons_of_mem _ (hs e j (by simpa [t,he] using hj))
    · have gain : (∑ e ∈ D, ∑ j ∈ t e, e ^ j) =
          ∑ e ∈ D, ((∑ j ∈ s e, e ^ j) + if e = d then e ^ i else 0) := by
        apply sum_congr rfl
        intro e _
        by_cases he : e = d
        · subst e
          simp [t,sum_insert miss,add_comm]
        · simp [t,he]
      rw [gain,sum_add_distrib,eq,sum_ite_eq',if_pos hd]
      omega

def digits : List (ℕ × ℕ) := [(5,9),(3,13),(4,10),(3,12),(5,8),(4,9),(3,11),(5,7),(4,8),(3,10),(3,9),(4,7),(5,6),(3,8),(4,6),(5,5),(3,7),(4,5),(3,6),(5,4),(4,4),(3,5),(5,3),(3,4),(4,3),(3,3),(5,2),(4,2),(3,2)]

set_option maxHeartbeats 1200000 in
theorem interval : (mask digits &&& block 77614 6153362) = block 77614 6153362 := by
  decide +kernel

theorem admissible : ∀ p ∈ digits, p.1 ∈ ({3,4,5} : Finset ℕ) ∧ 2 ≤ p.2 ∧
    p.2 < (if p.1 = 3 then 14 else if p.1 = 4 then 11 else 10) := by
  decide +kernel

theorem distinct : digits.Nodup := by decide +kernel

theorem seed : ∀ n : ℕ, 77614 ≤ n → n ≤ 6153362 → ∃ s : ℕ → Finset ℕ,
    (∀ e ∈ ({3,4,5} : Finset ℕ), ∀ j ∈ s e, 2 ≤ j ∧
      j < (if e = 3 then 14 else if e = 4 then 11 else 10)) ∧
    (∑ e ∈ ({3,4,5} : Finset ℕ), ∑ j ∈ s e, e ^ j) = n := by
  intro n ha hb
  obtain ⟨s,hs,he⟩ := sound {3,4,5} digits distinct (fun p hp => (admissible p hp).1)
    n (extract digits _ _ interval n ha hb)
  exact ⟨s,fun e _ j hj => (admissible (e,j) (hs e j hj)).2,he⟩
end PowerSeed

theorem OMA.solution : OMA.R_Erdos124_erdos124_ne_zero_R3_H1_R1.H1 := PowerSeed.seed

