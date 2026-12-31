import OMAStatements.S_oeis_a026085

/-! After the three compulsory moves, the displacements have multiplicities
1, 3, 3, 1. The remaining moves are counted by trinomial coefficients.
The walk-counting and trinomial lemmas are adapted from mbilenko03's
A026083 proof in this repository and the existing A026086 proof. -/

namespace OMA.S_oeis_a026085

def T : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | m+1, k => T m (k-1) + T m k + T m (k+1)

lemma T_symm : ∀ m k, T m (-k) = T m k
  | 0, k => by simp [T]
  | m+1, k => by simp only [T, show -k-1 = -(k+1) by ring, show -k+1 = -(k-1) by ring, T_symm]; ring

lemma R : ∀ m (k : ℤ), (k-1-m) * T m (k-1) + k * T m k + (k+1+m) * T m (k+1) = 0
  | 0, k => by simp [T]; split_ifs <;> omega
  | m+1, k => by
    simp only [T]
    simp only [sub_add_cancel,add_sub_cancel_right,Nat.cast_add,Nat.cast_one]
    linear_combination (norm := (simp; ring)) R m (k-1) + R m k + R m (k+1)

open Fin Set

def W (n : ℕ) (y : ℤ) : Set (Fin (n+1) → ℤ) :=
  {s | s 0 = 0 ∧ s (last _) = y ∧ ∀ i : Fin n,
    (i.val < 3 → |s i.succ - s i.castSucc| = 1) ∧ (3 ≤ i.val → |s i.succ - s i.castSucc| ≤ 1)}

lemma W_succ (n : ℕ) (y : ℤ) :
    W (n+1) y = (fun t : Fin (n+1) → ℤ => (snoc t y : Fin (n+2) → ℤ)) ''
      (W n (y-1) ∪ W n (y+1) ∪ (if 3 ≤ n then W n y else ∅)) := by
  ext s
  obtain ⟨⟨v,t⟩,rfl⟩ := (snocEquiv (fun _ : Fin (n+2) => ℤ)).surjective s
  change snoc t v ∈ W _ _ ↔ ∃ u ∈ _, snoc u y = (snoc t v : Fin (n+2) → ℤ)
  simp only [snoc_inj, ← and_assoc, exists_and_right, exists_eq_right]
  split <;> simp only [W, mem_ofPred_eq, forall_fin_succ',
    show (0 : Fin (n+2)) = castSucc (0 : Fin (n+1)) from rfl, succ_castSucc, snoc_castSucc,
    succ_last, snoc_last, val_last, val_castSucc, mem_union, abs_eq (by norm_num : (0:ℤ) ≤ 1), abs_le]
  all_goals grind

lemma W_zero (y : ℤ) : W 0 y = if y = 0 then {0} else ∅ := by
  ext s; split_ifs with h <;> simp [W, h, funext_iff, Fin.forall_fin_one, eq_comm]
  omega

def D : ℕ → ℤ → ℕ
  | 0, y => if y = 0 then 1 else 0
  | n+1, y => D n (y-1) + D n (y+1) + (if 3 ≤ n then D n y else 0)

lemma W_count : ∀ n y, (W n y).Finite ∧ (W n y).ncard = D n y
  | 0, y => by rw [W_zero]; split_ifs with h <;> simp [D,h]
  | n+1, y => by
    obtain ⟨f,c⟩ := W_count n (y-1)
    obtain ⟨g,d⟩ := W_count n (y+1)
    obtain ⟨h,e⟩ := W_count n y
    have z : Disjoint (W n (y-1)) (W n (y+1)) := by
      simp only [disjoint_left,W,mem_ofPred_eq]; grind
    have w : Disjoint (W n (y-1) ∪ W n (y+1)) (W n y) := by
      simp only [disjoint_left,W,mem_ofPred_eq,mem_union]; grind
    rw [W_succ,ncard_image_of_injective _ (snoc_left_injective (α:=fun _ : Fin (n+2) => ℤ) y),D]
    split
    · exact ⟨((f.union g).union h).image _, by rw [ncard_union_eq w (f.union g) h,ncard_union_eq z f g,c,d,e]⟩
    · rw [union_empty,ncard_union_eq z f g,c,d,add_zero]
      exact ⟨(f.union g).image _,rfl⟩

lemma D_T : ∀ (m : ℕ) (y : ℤ),
    (D (m+3) y : ℤ) = T m (y-3) + 3 * T m (y-1) + 3 * T m (y+1) + T m (y+3)
  | 0, y => by
    simp [D, T, add_eq_zero_iff_eq_neg, sub_eq_iff_eq_add]
    split_ifs <;> omega
  | m+1, y => by
    rw [show m+1+3 = m+3+1 from rfl, D, if_pos (by omega)]; push_cast
    rw [D_T m (y-1), D_T m (y+1), D_T m y]
    simp only [T]
    ring_nf

/-- Rewrite the index conditions in the statement using consecutive indices. -/
lemma walks_eq (n : ℕ) : walks n = W n 2 := by
  ext s
  refine ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0 0 rfl, h1 _ rfl, fun i =>
    ⟨fun _ => h2 _ _ rfl (by simp; omega), fun _ => h3 _ _ rfl (by simp; omega)⟩⟩,
    fun ⟨h0, h1, h2⟩ => ⟨fun i hi => ?_, fun i hi => ?_, fun i j hj _ => ?_, fun i j hj _ => ?_⟩⟩
  · obtain rfl : i = 0 := Fin.ext hi; exact h0
  · obtain rfl : i = Fin.last n := Fin.ext hi; exact h1
  all_goals
    obtain ⟨t, rfl, rfl⟩ : ∃ t : Fin n, t.castSucc = i ∧ t.succ = j := ⟨⟨i, by omega⟩, rfl, Fin.ext hj.symm⟩
    simp at hj
  · exact (h2 t).1 (by simp at *; omega)
  · exact (h2 t).2 (by simp at *; omega)

lemma count_eq (m : ℕ) : a (m+3) = T m 1 + 3 * T m 1 + 3 * T m 3 + T m 5 := by
  rw [a,walks_eq,(W_count _ _).2,D_T]
  norm_num [T_symm]

end OMA.S_oeis_a026085

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a026085 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026085.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+8 := ⟨n-8,by omega⟩
  simp
  rw [count_eq (m+5),count_eq (m+4),count_eq (m+3),count_eq (m+2),count_eq (m+1),count_eq m]
  norm_num [T,T_symm]
  linear_combination (norm := (norm_num; ring)) R m 9 + 3*R m 7 + 4*R m 5 + 4*R m 3 + 2*R m 1
