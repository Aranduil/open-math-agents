import OMAStatements.S_oeis_a189450

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

-- Source: https://oeis.org/A189450
-- Credit: @bmendonca3
-- R. H. Hardin, Apr 22 2011. Conjectures from Colin Barker, May 02 2018.
-- Shortening of the existing column-transfer proof. We recover the inverse
-- permutation directly by choosing one preimage of each cell, and remove
-- the two-periodic term before solving the remaining quadratic recurrence.

open OMA.S_oeis_a189450 PowerSeries

namespace A189450Proof

-- A column letter: the move code of the element in each of the two rows.
-- Code 0 stays, 1 moves left, 2 moves right, 3 moves along the main diagonal.
abbrev L := Fin 2 → Fin 4

-- The target, in row and integer column, of an element in row r, column i with code k.
def tgt (r : Fin 2) (i : ℤ) (k : Fin 4) : Fin 2 × ℤ :=
  if k.val = 0 then (r, i) else if k.val = 1 then (r, i - 1) else if k.val = 2 then (r, i + 1)
  else if r.val = 0 then (1, i + 1) else (0, i - 1)

theorem tgt_snd (r : Fin 2) (i : ℤ) (k : Fin 4) :
    (tgt r i k).2 = i ∨ (tgt r i k).2 = i - 1 ∨ (tgt r i k).2 = i + 1 := by
  unfold tgt; split_ifs <;> simp

theorem tgt_add_one (r : Fin 2) (i : ℤ) (k : Fin 4) :
    tgt r (i + 1) k = ((tgt r i k).1, (tgt r i k).2 + 1) := by
  unfold tgt; split_ifs <;> simp

-- The number of elements of a block of columns hitting the cell q.
def hits {n : ℕ} (B : Fin n → L) (q : Fin 2 × ℤ) : ℕ :=
  ∑ i : Fin n, ∑ r : Fin 2, if tgt r (i.val : ℤ) (B i r) = q then 1 else 0

-- Hits of a single column at relative position 0.
def col0 (x : L) (q : Fin 2 × ℤ) : ℕ := ∑ r : Fin 2, if tgt r 0 (x r) = q then 1 else 0

def lft (x : L) (r : Fin 2) : ℕ := col0 x (r, -1)
def st (x : L) (r : Fin 2) : ℕ := col0 x (r, 0)
def rt (x : L) (r : Fin 2) : ℕ := col0 x (r, 1)

theorem col0_eq (x : L) (r : Fin 2) (c : ℤ) :
    col0 x (r, c) = (if c = -1 then lft x r else 0) + (if c = 0 then st x r else 0) +
      (if c = 1 then rt x r else 0) := by
  by_cases h1 : c = -1
  · subst h1; simp [lft]
  by_cases h2 : c = 0
  · subst h2; simp [st]
  by_cases h3 : c = 1
  · subst h3; simp [rt]
  rw [if_neg h1, if_neg h2, if_neg h3]
  refine Finset.sum_eq_zero fun r' _ => if_neg fun h => ?_
  have := tgt_snd r' 0 (x r')
  rw [h] at this
  simp at this
  omega

theorem hits_low {n : ℕ} (B : Fin n → L) (r : Fin 2) (c : ℤ) (hc : c < -1) :
    hits B (r, c) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r' _ => if_neg fun h => ?_
  have := tgt_snd r' (i.val : ℤ) (B i r')
  rw [h] at this
  simp at this
  omega

theorem hits_cons {n : ℕ} (x : L) (B : Fin n → L) (r : Fin 2) (c : ℤ) :
    hits (Fin.cons x B : Fin (n + 1) → L) (r, c) = col0 x (r, c) + hits B (r, c - 1) := by
  unfold hits col0
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.cast_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r' _ => ?_
  push_cast
  rw [tgt_add_one]
  congr 1
  apply propext
  simp only [Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

-- Pre-hits a and b of the column before the block and of its first column.
def pre (a b : Fin 2 → ℕ) (r : Fin 2) (c : ℤ) : ℕ :=
  (if c = -1 then a r else 0) + (if c = 0 then b r else 0)

-- Every cell of the column before the block and of the block is hit exactly once, no other
-- cell is hit.
def ExtOK (a b : Fin 2 → ℕ) {n : ℕ} (B : Fin n → L) : Prop :=
  ∀ r : Fin 2, ∀ c : ℤ, pre a b r c + hits B (r, c) = if -1 ≤ c ∧ c < (n : ℤ) then 1 else 0

def rowOK (a b : Fin 2 → ℕ) (x : L) : Prop :=
  (∀ r, a r + lft x r = 1) ∧ (∀ r, b r + st x r ≤ 1) ∧ (∀ r, rt x r ≤ 1)

instance (a b : Fin 2 → ℕ) (x : L) : Decidable (rowOK a b x) := by
  unfold rowOK; infer_instance

theorem ext_cons (a b : Fin 2 → ℕ) {n : ℕ} (x : L) (B : Fin n → L) :
    ExtOK a b (Fin.cons x B : Fin (n + 1) → L) ↔
      rowOK a b x ∧ ExtOK (fun r => b r + st x r) (rt x) B := by
  unfold ExtOK rowOK
  constructor
  · intro H
    have H' : ∀ r d, pre (fun r => b r + st x r) (rt x) r d + hits B (r, d) =
        if -1 ≤ d ∧ d < (n : ℤ) then 1 else 0 := by
      intro r d
      by_cases hd : d < -1
      · rw [hits_low B r d hd]; unfold pre; beta_reduce; split_ifs <;> omega
      · have h1 := H r (d + 1)
        rw [hits_cons, col0_eq, add_sub_cancel_right] at h1
        unfold pre at h1 ⊢
        beta_reduce
        push_cast at h1
        split_ifs at h1 ⊢ <;> omega
    refine ⟨⟨fun r => ?_, fun r => ?_, fun r => ?_⟩, H'⟩
    · have h1 := H r (-1)
      rw [hits_cons, col0_eq, hits_low B r _ (by norm_num)] at h1
      have hp : (-1 : ℤ) ≤ -1 ∧ -1 < ((n + 1 : ℕ) : ℤ) := by omega
      simpa only [pre, if_pos hp, if_true,
        if_neg (by decide : (-1 : ℤ) ≠ 0), if_neg (by decide : (-1 : ℤ) ≠ 1),
        add_zero] using h1
    · have h1 := H' r (-1)
      unfold pre at h1
      simp at h1
      split_ifs at h1 <;> omega
    · have h1 := H' r 0
      unfold pre at h1
      simp at h1
      split_ifs at h1 <;> omega
  · rintro ⟨⟨hl, -, -⟩, H'⟩ r c
    have h1 := H' r (c - 1)
    have h2 := hl r
    rw [hits_cons, col0_eq]
    unfold pre at h1 ⊢
    beta_reduce at h1
    push_cast
    split_ifs at h1 ⊢ <;> omega

open Classical in
noncomputable def F (a b : Fin 2 → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun B : Fin n → L => ExtOK a b B).card

theorem F_succ (a b : Fin 2 → ℕ) (n : ℕ) :
    F a b (n + 1) = ∑ x : L, if rowOK a b x then F (fun r => b r + st x r) (rt x) n else 0 := by
  classical
  rw [F, Finset.card_filter, ← (Fin.consEquiv fun _ => L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, ext_cons]
  by_cases h : rowOK a b x
  · rw [if_pos h, F, Finset.card_filter]
    exact Finset.sum_congr rfl fun B _ => by simp [h]
  · simp [h]

def cnt : ℕ → (Fin 2 → ℕ) → (Fin 2 → ℕ) → ℕ
  | 0, a, b => if ∀ r, a r = 1 ∧ b r = 0 then 1 else 0
  | n + 1, a, b => ∑ x : L, if rowOK a b x then cnt n (fun r => b r + st x r) (rt x) else 0

theorem cnt_succ (n : ℕ) (a b : Fin 2 → ℕ) :
    cnt (n + 1) a b = ∑ x : L, if rowOK a b x then cnt n (fun r => b r + st x r) (rt x) else 0 := by
  rw [cnt]

theorem F_zero (a b : Fin 2 → ℕ) : F a b 0 = cnt 0 a b := by
  classical
  have h : ∀ B : Fin 0 → L, ExtOK a b B ↔ ∀ r, a r = 1 ∧ b r = 0 := by
    intro B
    have hz : ∀ q, hits B q = 0 := fun q => by simp [hits]
    unfold ExtOK
    simp only [hz, add_zero, Nat.cast_zero]
    constructor
    · intro H r
      have h1 := H r (-1)
      have h2 := H r 0
      unfold pre at h1 h2
      simp at h1 h2
      exact ⟨h1, h2⟩
    · intro H r c
      obtain ⟨h1, h2⟩ := H r
      unfold pre
      split_ifs <;> omega
  rw [F, Finset.card_filter, cnt]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    pow_zero, one_smul]

theorem F_eq (n : ℕ) : ∀ a b, F a b n = cnt n a b := by
  induction n with
  | zero => exact F_zero
  | succ n ih =>
    intro a b
    rw [F_succ, cnt_succ]
    simp only [ih]

def W (n : ℕ) (a b : Fin 2 → ℕ) : ℤ :=
  (cnt (n + 4) a b : ℤ) - 4 * cnt (n + 3) a b + 4 * cnt (n + 1) a b - cnt n a b

theorem W_succ (n : ℕ) (a b : Fin 2 → ℕ) :
    W (n + 1) a b = ∑ x : L, if rowOK a b x then W n (fun r => b r + st x r) (rt x) else 0 := by
  simp only [W, show n + 1 + 4 = n + 4 + 1 by ring, show n + 1 + 3 = n + 3 + 1 by ring]
  rw [cnt_succ (n + 4), cnt_succ (n + 3), cnt_succ (n + 1), cnt_succ n]
  push_cast [Nat.cast_sum, Nat.cast_ite]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem W_base : ∀ a b : Fin 2 → Fin 2,
    W 0 (fun r => (a r).val) (fun r => (b r).val) = 0 := by
  decide +kernel

theorem W_zero (n : ℕ) : ∀ a b : Fin 2 → ℕ, (∀ r, a r ≤ 1) → (∀ r, b r ≤ 1) → W n a b = 0 := by
  induction n with
  | zero =>
    intro a b ha hb
    have := W_base (fun r => ⟨a r, by have := ha r; omega⟩) (fun r => ⟨b r, by have := hb r; omega⟩)
    exact this
  | succ n ih =>
    intro a b ha hb
    rw [W_succ]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h : rowOK a b x
    · rw [if_pos h]; exact ih _ _ h.2.1 h.2.2
    · rw [if_neg h]

-- The bridge between permutations and code arrays.
def e {n : ℕ} (p : Fin 2 × Fin n) : Fin 2 × ℤ := (p.1, (p.2.val : ℤ))

theorem e_inj {n : ℕ} {p q : Fin 2 × Fin n} (h : e p = e q) : p = q := by
  simp only [e, Prod.ext_iff, Nat.cast_inj] at h
  exact Prod.ext h.1 (Fin.ext h.2)

def g {n : ℕ} (B : Fin n → L) (p : Fin 2 × Fin n) : Fin 2 × ℤ := tgt p.1 (p.2.val : ℤ) (B p.2 p.1)

def codeOf {n : ℕ} (p q : Fin 2 × Fin n) : Fin 4 :=
  if q.1 = p.1 then (if q.2.val = p.2.val then 0 else if q.2.val + 1 = p.2.val then 1 else 2)
  else 3

/-- Each legal move has exactly one code. -/
theorem move_iff {n : ℕ} (p q : Fin 2 × Fin n) (k : Fin 4) :
    tgt p.1 (p.2.val : ℤ) k = e q ↔ codeOf p q = k ∧ Step p q := by
  obtain ⟨r, i⟩ := p
  obtain ⟨s, j⟩ := q
  simp only [tgt, e, codeOf, Step, Prod.mk.injEq]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem hits_eq_card {n : ℕ} (B : Fin n → L) (q : Fin 2 × ℤ) :
    hits B q = (Finset.univ.filter fun p => g B p = q).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  rfl

theorem valid_iff {n : ℕ} (B : Fin n → L) : ExtOK (fun _ => 1) 0 B ↔
    ∀ q : Fin 2 × ℤ, (Finset.univ.filter fun p => g B p = q).card =
      if 0 ≤ q.2 ∧ q.2 < (n : ℤ) then 1 else 0 := by
  unfold ExtOK pre
  simp only [hits_eq_card, Pi.zero_apply, ite_self, add_zero]
  constructor
  · rintro H ⟨r, c⟩
    have := H r c
    split_ifs at this ⊢ <;> omega
  · intro H r c
    have := H (r, c)
    split_ifs at this ⊢ <;> omega

def toB {n : ℕ} (σ : Equiv.Perm (Fin 2 × Fin n)) : Fin n → L :=
  fun i r => codeOf (r, i) (σ (r, i))

theorem g_toB {n : ℕ} (σ : Equiv.Perm (Fin 2 × Fin n)) (h : ∀ p, Step p (σ p)) (p) :
    g (toB σ) p = e (σ p) := (move_iff p (σ p) _).mpr ⟨rfl, h p⟩

theorem toB_valid {n : ℕ} (σ : Equiv.Perm (Fin 2 × Fin n)) (h : ∀ p, Step p (σ p)) :
    ExtOK (fun _ => 1) 0 (toB σ) := by
  rw [valid_iff]
  intro q
  simp only [g_toB σ h]
  by_cases hq : 0 ≤ q.2 ∧ q.2 < (n : ℤ)
  · rw [if_pos hq, Finset.card_eq_one]
    let q0 : Fin 2 × Fin n := (q.1, ⟨q.2.toNat, by omega⟩)
    have he : e q0 = q := Prod.ext rfl (by show ((q.2.toNat : ℕ) : ℤ) = q.2; omega)
    refine ⟨σ.symm q0, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      rw [← he] at hp
      rw [← e_inj hp, Equiv.symm_apply_apply]
    · rintro rfl
      rw [Equiv.apply_symm_apply, he]
  · rw [if_neg hq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    apply hq
    rw [← hp]
    simp only [e]
    omega

/-- Each target cell has a preimage. Choosing one gives an injection from
cells to cells, hence a permutation. Its inverse realizes the code array. -/
theorem a_eq (n : ℕ) : a n = cnt n (fun _ => 1) 0 := by
  classical
  rw [← F_eq, a, F]
  refine Finset.card_bij (fun σ _ => toB σ) ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, toB_valid σ (Finset.mem_filter.mp hσ).2⟩
  · intro σ hσ τ hτ eq
    apply Equiv.ext
    intro p
    apply e_inj
    rw [← g_toB σ (Finset.mem_filter.mp hσ).2, ← g_toB τ (Finset.mem_filter.mp hτ).2, eq]
  · intro B hB
    have hitsB := (valid_iff B).mp (Finset.mem_filter.mp hB).2
    have hit (q : Fin 2 × Fin n) : ∃ p, g B p = e q := by
      have one := hitsB (e q)
      rw [if_pos (by simp only [e]; omega)] at one
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_lt_of_eq Nat.zero_lt_one one.symm)
      exact ⟨p, (Finset.mem_filter.mp hp).2⟩
    choose f hf using hit
    have inj : Function.Injective f := by
      intro p q he
      exact e_inj (by rw [← hf, ← hf, he])
    let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    have step (p : Fin 2 × Fin n) :
        codeOf p (τ.symm p) = B p.2 p.1 ∧ Step p (τ.symm p) := by
      have he : g B (τ (τ.symm p)) = e (τ.symm p) := hf _
      rw [τ.apply_symm_apply] at he
      exact (move_iff p _ _).mp he
    refine ⟨τ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p => (step p).2⟩, ?_⟩
    exact funext fun i => funext fun r => (step (r, i)).1

theorem a_rec (n : ℕ) : (a (n + 4) : ℤ) = 4 * a (n + 3) - 4 * a (n + 1) + a n := by
  have z := W_zero n (fun _ => 1) 0 (fun _ => le_refl 1) (fun _ => Nat.zero_le 1)
  unfold W at z
  simp only [a_eq]
  omega

theorem initial : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 16 := by
  simp only [a_eq]
  decide +kernel

/-- The second-order residual of a is two-periodic. Removing this part
leaves a sequence with characteristic polynomial X² - 4X + 1. -/
noncomputable def b (n : ℕ) : ℝ := 12 * a n - 3 - 5 * (-1) ^ n

theorem b_rec (n : ℕ) : b (n + 2) = 4 * b (n + 1) - b n := by
  obtain ⟨a0, a1, a2, a3⟩ := initial
  induction n using Nat.twoStepInduction with
  | zero => norm_num [b, a0, a1, a2]
  | one => norm_num [b, a1, a2, a3]
  | more k ih _ =>
    have hr : (a (k + 4) : ℝ) = 4 * a (k + 3) - 4 * a (k + 1) + a k := by
      exact_mod_cast a_rec k
    simp only [b, Nat.add_assoc, Nat.reduceAdd, pow_add] at ih ⊢
    linear_combination 12 * hr + ih

theorem closed (n : ℕ) :
    b n = (2 - Real.sqrt 3) ^ (n + 1) + (2 + Real.sqrt 3) ^ (n + 1) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨a0, a1, _⟩ := initial
  induction n using Nat.twoStepInduction with
  | zero => norm_num [b, a0]
  | one => norm_num [b, a1]; linear_combination -2 * hs
  | more k ih ih' =>
    rw [b_rec, ih, ih']
    simp only [Nat.add_assoc, Nat.reduceAdd, pow_add]
    linear_combination -((2 - Real.sqrt 3) ^ k * (2 - Real.sqrt 3) +
      (2 + Real.sqrt 3) ^ k * (2 + Real.sqrt 3)) * hs

end A189450Proof

open A189450Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a189450.main := by
  refine ⟨?_, fun n _ hn => ?_, fun n _ hn => ?_⟩
  · obtain ⟨a0,a1,a2,a3⟩ := initial
    have a4 := a_rec 0
    norm_num [a0,a1,a3] at a4
    have v : a 4=61 := by omega
    ring_nf
    ext (_|_|_|_|_|k) <;> simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X] <;>
      try norm_num [a1,a2,a3,v]
    have h := a_rec (k+1)
    qify at h
    linear_combination h
  · have h := closed n
    rw [b, hn.neg_one_pow] at h
    linear_combination h / 12
  · have h := closed n
    rw [b, hn.neg_one_pow] at h
    rw [add_comm 1 n]
    linear_combination h / 12
