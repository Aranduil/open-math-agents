import OMAStatements.S_oeis_a208378

-- Adapted from the antitone row proofs of A207064 and A207165.
open OMA.S_oeis_a208378 Finset PowerSeries

abbrev Row := Fin 7 → Fin 2

def legal (r : Row) : Prop := ∀ j : Fin 5,
  let t := ((r ⟨j, by omega⟩).val, (r ⟨j+1, by omega⟩).val, (r ⟨j+2, by omega⟩).val)
  t ≠ (0,0,0) ∧ t ≠ (1,1,1)

instance (r : Row) : Decidable (legal r) := by unfold legal; infer_instance

def good {n : ℕ} (u : Row) (x : Fin n → Row) : Prop :=
  (∀ i, legal (x i)) ∧ (∀ i, x i ≤ u) ∧ Antitone x

def high : Row := fun _ => 1

theorem le_high (r : Row) : r ≤ high := fun j => by
  change r j ≤ (1 : Fin 2)
  omega

theorem bits (a b c : Fin 2) :
    (((a.val,b.val,c.val) ≠ (0,0,1) ∧ (a.val,b.val,c.val) ≠ (1,0,1)) ↔ c ≤ b) := by
  revert a b c; decide

theorem horizontal {n : ℕ} (x : Fin n → Row) :
    (∀ i < n, ∀ j < 7-2,
      (get x i j, get x i (j+1), get x i (j+2)) ≠ (0,0,0) ∧
      (get x i j, get x i (j+1), get x i (j+2)) ≠ (1,1,1)) ↔ ∀ i, legal (x i) := by
  constructor
  · intro h i j
    simpa [OMA.S_oeis_a208378.get, i.isLt, show j.val < 7 by omega, show j.val+1 < 7 by omega,
      show j.val+2 < 7 by omega] using h i i.isLt j j.isLt
  · intro h i hi j hj
    simpa [OMA.S_oeis_a208378.get, hi, show j < 7 by omega, show j+1 < 7 by omega, show j+2 < 7 by omega]
      using h ⟨i,hi⟩ ⟨j,hj⟩

theorem vertical {n : ℕ} (x : Fin (n+1) → Row) :
    (∀ i < n+1-2, ∀ j < 7,
      (get x i j, get x (i+1) j, get x (i+2) j) ≠ (0,0,1) ∧
      (get x i j, get x (i+1) j, get x (i+2) j) ≠ (1,0,1)) ↔
    Antitone (fun i : Fin n => x i.succ) := by
  cases n with
  | zero => simp [Antitone]
  | succ n =>
    rw [Fin.antitone_iff_succ_le]
    constructor
    · intro h i j
      change x ⟨i.val+2,by omega⟩ j ≤ x ⟨i.val+1,by omega⟩ j
      apply (bits (x ⟨i,by omega⟩ j) _ _).mp
      simpa [OMA.S_oeis_a208378.get, j.isLt, show i.val < n+1+1 by omega,
        show i.val+1 < n+1+1 by omega, show i.val+2 < n+1+1 by omega]
        using h i (by omega) j j.isLt
    · intro h i hi j hj
      have hh := (bits (x ⟨i,by omega⟩ ⟨j,hj⟩) _ _).mpr (h ⟨i,by omega⟩ ⟨j,hj⟩)
      simpa [OMA.S_oeis_a208378.get, hj, show i < n+1+1 by omega, show i+1 < n+1+1 by omega,
        show i+2 < n+1+1 by omega] using hh

theorem array_iff {n : ℕ} (x : Fin (n+1) → Row) :
    avoids x = true ↔ legal (x 0) ∧ good high (fun i => x i.succ) := by
  simp only [avoids, decide_eq_true_eq, horizontal, vertical, good, Fin.forall_fin_succ]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,fun i => le_high _,c⟩, fun ⟨a,b,_,c⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem split_good {n : ℕ} (u : Row) (x : Fin (n+1) → Row) :
    good u x ↔ (legal (x 0) ∧ x 0 ≤ u) ∧ good (x 0) (fun i => x i.succ) := by
  constructor
  · intro ⟨hl,hb,ha⟩
    exact ⟨⟨hl 0,hb 0⟩,fun i => hl _,fun i => ha (Fin.zero_le _),
      fun i j hij => ha (Fin.succ_le_succ_iff.mpr hij)⟩
  · intro ⟨⟨h0,hu⟩,hl,hb,ha⟩
    refine ⟨Fin.forall_fin_succ.mpr ⟨h0,hl⟩, Fin.forall_fin_succ.mpr
      ⟨hu,fun i => (hb i).trans hu⟩,?_⟩
    rw [Fin.antitone_iff_succ_le]
    intro i
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => exact Fin.cases (hb 0) (fun j => ha (Fin.castSucc_le_succ j)) i


-- The tail is an antitone sequence of legal rows. Its allowable
-- first rows are exactly the legal rows below the preceding row.
instance (r s : Row) : Decidable (r ≤ s) := inferInstanceAs (Decidable (∀ j, r j ≤ s j))

-- The set of active columns determines the allowable next masks.
def L : List ℕ := [18, 19, 20, 21, 22, 25, 26, 27, 36, 37, 38, 41, 42, 43, 44, 45, 50, 51, 52, 53, 54, 73, 74, 75, 76, 77, 82, 83, 84, 85, 86, 89, 90, 91, 100, 101, 102, 105, 106, 107, 108, 109]
def mask (r : Row) := Nat.ofBits fun j => r j = 1

lemma rows (g : ℕ → ℤ) : (∑ r : Row, if legal r then g (mask r) else 0) = (L.map g).sum := by
  rw [← sum_filter, ← List.sum_toFinset g (by decide)]
  refine sum_bij' (fun r _ => mask r) (fun u _ j => if u.testBit j then 1 else 0) ?_ ?_ ?_ ?_ fun _ _ => rfl
  all_goals simp only [mem_filter,mem_univ,true_and,List.mem_toFinset]; decide +kernel

lemma le_mask (r u : Row) : r ≤ u ↔ mask r &&& mask u = mask r := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and]
    by_cases g : j < 7
    · have := h ⟨j,g⟩
      simp [mask,Nat.testBit_ofBits_lt _ _ g]
      grind
    · simp [mask,Nat.testBit_ofBits,g]
  · intro h j
    have := congrArg (Nat.testBit · j.val) h
    simp [mask,Nat.testBit_ofBits_lt _ _ j.2] at this
    grind

noncomputable def A (n : ℕ) : ℕ → ℤ :=
  n.rec (fun _ => 1) fun _ f u => (L.map fun r => if r &&& u = r then f r else 0).sum

noncomputable def v (n : ℕ) (u : Row) := A n (mask u)

theorem step (n : ℕ) (u) : v (n+1) u =
    ∑ r : Row, if legal r ∧ r ≤ u then v n r else 0 := by
  change (L.map fun r => if r &&& mask u = r then A n r else 0).sum = _
  rw [← rows]
  simp only [v,ite_and,le_mask]

open scoped Classical in
theorem count (n : ℕ) (u) :
    (∑ x : Fin n → Row, if good u x then (1:ℤ) else 0) = v n u := by
  induction n generalizing u with
  | zero => simp [good,Antitone,v,A]
  | succ n ih =>
    rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,step]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : legal r ∧ r ≤ u <;>
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,split_good,Fin.cons_zero,Fin.cons_succ,h,
        true_and,false_and,ite_true,ite_false,ih,sum_const_zero]

theorem value (n : ℕ) : a (n+1) = 42 * v n high := by
  classical
  have c : (∑ r : Row, if legal r then (1:ℤ) else 0) = 42 := by decide +kernel
  rw [a,card_filter,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,← c,sum_mul]
  push_cast
  refine sum_congr rfl fun r _ => ?_
  by_cases h : legal r <;>
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,array_iff,Fin.cons_zero,Fin.cons_succ,
      h,true_and,false_and,ite_true,ite_false,count,sum_const_zero,one_mul,zero_mul]

set_option maxHeartbeats 850000 in
theorem recurrence (n : ℕ) : ∀ u : Row, v (n+5) u = 4*v (n+4) u - 6*v (n+3) u + 4*v (n+2) u - v (n+1) u := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro u
    simp only [add_right_comm n 1,step _ u,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    split
    · rename_i h
      exact ih _
    · simp

theorem recA (n : ℕ) : a (n+6) = 4*a (n+5) - 6*a (n+4) + 4*a (n+3) - a (n+2) := by
  simp only [value]
  linear_combination 42 * recurrence n high

set_option maxHeartbeats 2100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208378.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|n) <;>
      simp [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_X, recA] <;>
        first | ((repeat rw [value]); decide +kernel) | ring
  · intro n h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    exact_mod_cast recA m
