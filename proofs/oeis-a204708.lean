import OMAStatements.S_oeis_a204708
-- Credit: @LordMike. Shortened from the proof by @ivillar.

-- Adapted from the existing column-weight proof.
open OMA.S_oeis_a204708 Finset PowerSeries
abbrev R := Fin 4 → Fin 2
instance (k : ℕ) (u v : R) : Decidable (BlockP k u v) := by unfold BlockP; infer_instance
abbrev Edge (u v : R) := BlockP 1 u v
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) :=
  ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def P (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

-- Removing the first row transfers its weight to the next.
lemma step (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e,iff_true_intro h,and_true,if_true,P]
  · simp only [e,h,and_false,if_false,sum_const_zero]

lemma single (f : R → ℕ) : count 0 f = ∑ s, f s := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp [Walk]

theorem C2 (m : ℕ) : Nat.card {x : Fin (m + 2) → Fin 4 → Fin 2 // ∀ i : Fin (m + 1), BlockP 2 (x i.castSucc) (x i.succ)} = 1 := by
  have k : ∀ u v : Fin 4 → Fin 2, BlockP 2 u v → u = 1 ∧ v = 1 := by decide +kernel
  have e : ∀ x : Fin (m + 2) → Fin 4 → Fin 2, (∀ i : Fin (m + 1), BlockP 2 (x i.castSucc) (x i.succ)) → ∀ i, x i = 1 := fun x h i => by
    induction i using Fin.lastCases with
    | last => exact (k _ _ (h (Fin.last m))).2
    | cast j => exact (k _ _ (h j)).1
  exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (funext fun i => (e _ a.2 i).trans (e _ b.2 i).symm)⟩, ⟨⟨fun _ => 1, fun _ _ => rfl⟩⟩⟩

theorem perm_le : ∀ p q r s : Fin 2, perm p q r s ≤ 2 := by decide

theorem good_iff (m : ℕ) (x : Fin (m + 2) → Fin 4 → Fin 2) :
    Good x ↔ (∀ i : Fin (m + 1), BlockP 1 (x i.castSucc) (x i.succ)) ∨
      (∀ i : Fin (m + 1), BlockP 2 (x i.castSucc) (x i.succ)) := by
  constructor
  · rintro ⟨k, hk, h⟩
    have : k ≤ 2 := by rw [← h 0 0]; apply perm_le
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨1, one_ne_zero, h⟩
    · exact ⟨2, two_ne_zero, h⟩

theorem a_eq (m : ℕ) : a (m+1) = count (m+1) 1 + 1 := by
  unfold a
  rw [Nat.card_congr (Equiv.subtypeEquivRight (good_iff m)), Nat.card_eq_fintype_card,
    Fintype.card_subtype_or_disjoint]
  · rw [← Nat.card_eq_fintype_card (α := {x : Fin (m+2) → R //
        ∀ i : Fin (m+1), BlockP 2 (x i.castSucc) (x i.succ)}),C2,Fintype.card_subtype]
    unfold count
    rw [card_filter]
    rfl
  · rw [Pi.disjoint_iff]
    intro x
    simp only [Prop.disjoint_iff]
    rintro ⟨h1, h2⟩
    have := (h1 0 0).symm.trans (h2 0 0)
    omega

lemma a_rec2 (m : ℕ) : a (m+3) + 5 = 2*a (m+2) + 4*a (m+1) := by
  have h : ∀ r, P (P (P 1)) r = 2*P (P 1) r + 4*P 1 r := by decide +kernel
  have e : count m (P (P (P 1))) = 2*count m (P (P 1)) + 4*count m (P 1) := by
    unfold count
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split <;> simp [h]
  simp only [a_eq,step]
  omega

lemma recA (m : ℕ) : (a (m+4) : ℤ) = 3*a (m+3) + 2*a (m+2) - 4*a (m+1) := by
  have h := a_rec2 (m+1)
  have g := a_rec2 m
  simp [Nat.add_assoc] at h
  omega

lemma a1 : a 1 = 25 := by simp only [a_eq,step,single]; decide +kernel
lemma a2 : a 2 = 81 := by simp only [a_eq,step,single]; decide +kernel
lemma a3 : a 3 = 257 := by simp only [a_eq,step,single]; decide +kernel

theorem closedT (k : ℕ) :
    5 * ((a (k + 1) : ℝ) - 1) = (20 - 8 * Real.sqrt 5) * (1 - Real.sqrt 5) ^ (k + 1) +
      4 * (1 + Real.sqrt 5) ^ (k + 1) * (5 + 2 * Real.sqrt 5) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  induction k using Nat.twoStepInduction with
  | zero => rw [a1]; push_cast; grind
  | one => rw [a2]; push_cast; grind
  | more k h g =>
    have r := a_rec2 k
    rify at r
    simp only [← Nat.add_assoc,pow_succ] at h g ⊢
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a204708.main := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|_|k) h <;> try omega
    simpa using recA k
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ext (_|_|_|_|m) <;>
      simp [a1,a2,a3,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,coeff_succ_mul_X,
        coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
    have h := recA m
    qify at h
    linear_combination h
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    linear_combination (1 / 5 : ℝ) * closedT k
