import OMAStatements.S_oeis_a026018
import Mathlib

-- Credit: @hermitokatt (Lean proof with Claude Code)

-- Count unrestricted walks from 2 and subtract the reflected walks from -4.
-- The last-step decomposition also uses the approach of the A026086 proof.
namespace OMA.S_oeis_a026018

def T : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | m+1, k => T m (k-1) + T m (k+1)

lemma T_symm : ∀ m k, T m (-k) = T m k
  | 0, k => by simp [T]
  | m+1, k => by simp only [T, show -k-1 = -(k+1) by ring, show -k+1 = -(k-1) by ring, T_symm]; ring

lemma R : ∀ m (k : ℤ), (k-1-m) * T m (k-1) + (k+1+m) * T m (k+1) = 0
  | 0, k => by simp [T]; split_ifs <;> omega
  | m+1, k => by
    simp only [T]
    push_cast
    linear_combination (norm := (simp; ring)) R m (k-1) + R m (k+1)

open Fin Set

def W (n y : ℕ) : Set (Fin (n+1) → ℕ) :=
  {s | s 0 = 2 ∧ s (last _) = y ∧ ∀ i : Fin n, |(s i.succ : ℤ) - s i.castSucc| = 1}

lemma W_succ (n y : ℕ) :
    W (n+1) y = (fun t : Fin (n+1) → ℕ => (snoc t y : Fin (n+2) → ℕ)) ''
      (W n (y+1) ∪ (if 0 < y then W n (y-1) else ∅)) := by
  ext s
  obtain ⟨⟨v,t⟩,rfl⟩ := (snocEquiv (fun _ : Fin (n+2) => ℕ)).surjective s
  change snoc t v ∈ W _ _ ↔ ∃ u ∈ _, snoc u y = (snoc t v : Fin (n+2) → ℕ)
  simp only [snoc_inj, ← and_assoc, exists_and_right, exists_eq_right]
  split <;> simp only [W, mem_ofPred_eq, forall_fin_succ',
    show (0 : Fin (n+2)) = castSucc (0 : Fin (n+1)) from rfl, succ_castSucc, snoc_castSucc,
    succ_last, snoc_last, val_last, val_castSucc, mem_union, abs_eq (by norm_num : (0:ℤ) ≤ 1), abs_le]
  all_goals grind

lemma C : ∀ n y, (W n y).Finite ∧ ((W n y).ncard : ℤ) = T n (y-2) - T n (y+4)
  | 0, y => by
    have e : W 0 y = if y = 2 then {fun _ => 2} else ∅ := by
      ext s; split <;> simp [W,funext_iff,Fin.forall_fin_one] <;> grind
    rw [e]
    split <;> simp [T] <;> split_ifs <;> omega
  | n+1, y => by
    obtain ⟨f,c⟩ := C n (y+1)
    rw [W_succ,ncard_image_of_injective _ (snoc_left_injective (α:=fun _ : Fin (n+2) => ℕ) y)]
    cases y with
    | zero =>
      rw [if_neg (by omega),union_empty,c]
      refine ⟨f.image _,?_⟩
      norm_num [T,T_symm]
    | succ y =>
      obtain ⟨g,d⟩ := C n y
      have z : Disjoint (W n (y+1+1)) (W n y) := by
        simp only [disjoint_left,W,mem_ofPred_eq]; grind
      rw [if_pos (by omega),Nat.add_sub_cancel,ncard_union_eq z f g,Nat.cast_add,c,d]
      refine ⟨(f.union g).image _,?_⟩
      simp only [T,Nat.cast_add,Nat.cast_one]
      ring_nf

lemma count_eq (m : ℕ) : a (m+1) = T (2*m+1) 5 - T (2*m+1) 11 := by
  have e (n : ℕ) (h : 2*(m+1)=n+1) : walks (m+1) = h.symm ▸ W n 7 := by
    unfold walks
    generalize 2*(m+1) = k at *
    subst k
    ext s
    refine ⟨fun ⟨u,v,w⟩ => ⟨u 0 rfl,v _ rfl,fun i => w _ _ rfl⟩,
      fun ⟨u,v,w⟩ => ⟨fun i hi => ?_,fun i hi => ?_,fun i j hj => ?_⟩⟩
    · obtain rfl : i = 0 := Fin.ext hi; exact u
    · obtain rfl : i = last n := Fin.ext hi; exact v
    · obtain ⟨t,rfl,rfl⟩ : ∃ t : Fin n, t.castSucc = i ∧ t.succ = j :=
        ⟨⟨i,by omega⟩,rfl,Fin.ext hj.symm⟩
      exact w t
  rw [a,e (2*m+1) (by ring)]
  simpa using (C (2*m+1) 7).2

end OMA.S_oeis_a026018

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a026018 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026018.main := by
  intro n hn
  obtain ⟨q,rfl⟩ : ∃ q, n=q+4 := ⟨n-4,by omega⟩
  simp
  rw [count_eq (q+3),count_eq (q+2),count_eq (q+1),count_eq q]
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination (norm := (norm_num [mul_add,Nat.add_assoc,T,T_symm]; ring))
    (3*(q:ℤ)-25) * R (2*q+1) 16 + (24*(q:ℤ)+50) * R (2*q+1) 14 +
    (17*(q:ℤ)-181) * R (2*q+1) 12 - (20*(q:ℤ)+168) * R (2*q+1) 10 -
    (48*(q:ℤ)+104) * R (2*q+1) 8 + (376-20*(q:ℤ)) * R (2*q+1) 6 +
    (17*(q:ℤ)+387) * R (2*q+1) 4 + (24*(q:ℤ)+290) * R (2*q+1) 2
