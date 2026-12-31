import OMAStatements.S_oeis_a208393

open OMA.S_oeis_a208393 PowerSeries

-- Keep the existing relabeling argument and transfer the recurrence
-- directly through the sum over columns.
open Finset

abbrev Arr (n : ℕ) := Fin 2 → Fin n → Fin 3

-- The neighbour condition alone.
def NB {n : ℕ} (A : Arr n) : Prop := ∀ i j, numEqNeighbors A i j ≤ 2

instance {n : ℕ} (A : Arr n) : Decidable (NB A) := by unfold NB; infer_instance

def N3 (n : ℕ) : ℕ := (univ.filter fun A : Arr n => NB A).card

def relab (σ : Equiv.Perm (Fin 3)) {n : ℕ} (A : Arr n) : Arr n := fun i j => σ (A i j)

theorem nb_relab (σ : Equiv.Perm (Fin 3)) {n : ℕ} (A : Arr n) : NB (relab σ A) ↔ NB A := by
  simp only [NB, numEqNeighbors, LeftEq, UpEq, UpRightEq, relab, EmbeddingLike.apply_eq_iff_eq]

-- Restricted growth along a linear order.
def RG {L : Type} [LT L] (f : L → Fin 3) : Prop := ∀ p, ∀ v < f p, ∃ q < p, f q = v

theorem perm_cases : ∀ (σ : Equiv.Perm (Fin 3)) (x v : Fin 3), v < σ.symm x →
    (v = 0 ∧ x ≠ σ 0) ∨ (v = 1 ∧ x ≠ σ 0 ∧ x ≠ σ 1) := by
  decide +kernel

theorem fin3_one : ∀ x : Fin 3, x ≠ 0 → x ≠ 2 → x = 1 := by decide

theorem rg_iff {L : Type} [LinearOrder L] (f : L → Fin 3) (m0 m1 : L) (h0 : ∀ p, m0 ≤ p)
    (h1 : f m1 ≠ f m0) (h1m : ∀ p, f p ≠ f m0 → m1 ≤ p) (σ : Equiv.Perm (Fin 3)) :
    RG (fun p => σ.symm (f p)) ↔ σ 0 = f m0 ∧ σ 1 = f m1 := by
  constructor
  · intro H
    have hA : σ.symm (f m0) = 0 := by
      by_contra h
      obtain ⟨q, hq, _⟩ := H m0 0 (by
        rcases Fin.pos_iff_ne_zero.2 h with h'; exact h')
      exact absurd (h0 q) (not_le.2 hq)
    have e0 : σ 0 = f m0 := by rw [← hA]; simp
    refine ⟨e0, ?_⟩
    have hn0 : σ.symm (f m1) ≠ 0 := by
      intro h; apply h1; rw [← e0, ← h]; simp
    have hn2 : σ.symm (f m1) ≠ 2 := by
      intro h
      obtain ⟨q, hq, hq1⟩ := H m1 1 (by show 1 < σ.symm (f m1); rw [h]; decide)
      have : f q = σ 1 := by rw [← hq1]; simp
      have hne : f q ≠ f m0 := by
        rw [this, ← e0]; intro h'; exact absurd (σ.injective h') (by decide)
      exact absurd (h1m q hne) (not_le.2 hq)
    have := fin3_one _ hn0 hn2
    rw [← this]; simp
  · rintro ⟨e0, e1⟩ p v hv
    rcases perm_cases σ (f p) v hv with ⟨rfl, hp⟩ | ⟨rfl, hp0, hp1⟩
    · refine ⟨m0, lt_of_le_of_ne (h0 p) ?_, by show σ.symm (f m0) = 0; rw [← e0]; simp⟩
      rintro rfl; exact hp e0.symm
    · refine ⟨m1, lt_of_le_of_ne (h1m p (by rw [← e0]; exact hp0)) ?_, by show σ.symm (f m1) = 1; rw [← e1]; simp⟩
      rintro rfl; exact hp1 e1.symm

theorem card_perm01 : ∀ x y : Fin 3, x ≠ y →
    (univ.filter fun σ : Equiv.Perm (Fin 3) => σ 0 = x ∧ σ 1 = y).card = 1 := by
  decide +kernel

def lin {n : ℕ} (A : Arr n) (p : Lex (Fin 2 × Fin n)) : Fin 3 := A (ofLex p).1 (ofLex p).2

theorem nv_iff {n : ℕ} (A : Arr n) : NewValuesInOrder A ↔ RG (lin A) := by
  constructor
  · intro h p v hv
    obtain ⟨i', j', hb, he⟩ := h (ofLex p).1 (ofLex p).2 v hv
    refine ⟨toLex (i', j'), ?_, he⟩
    have : p = toLex (ofLex p) := rfl
    rw [this, Prod.Lex.lt_iff]; exact hb
  · intro h i j v hv
    obtain ⟨q, hq, he⟩ := h (toLex (i, j)) v hv
    refine ⟨(ofLex q).1, (ofLex q).2, ?_, he⟩
    have : q = toLex (ofLex q) := rfl
    rw [this, Prod.Lex.lt_iff] at hq; exact hq

theorem relab_lin (σ : Equiv.Perm (Fin 3)) {n : ℕ} (A : Arr n) :
    lin (relab σ A) = fun p => σ (lin A p) := rfl

-- A neighbour-valid array with at least 3 columns is not constant.
theorem nonconst {n : ℕ} (hn : 3 ≤ n) (A : Arr n) (h : NB A) (c : Fin 3) :
    ∃ p, lin A p ≠ c := by
  by_contra hc
  push Not at hc
  have hA : ∀ i j, A i j = c := fun i j => hc (toLex (i, j))
  have := h 1 ⟨1, by omega⟩
  have h1 : LeftEq A 1 ⟨1, by omega⟩ := ⟨⟨0, by omega⟩, rfl, by rw [hA, hA]⟩
  have h2 : UpEq A 1 ⟨1, by omega⟩ := ⟨0, rfl, by rw [hA, hA]⟩
  have h3 : UpRightEq A 1 ⟨1, by omega⟩ := ⟨0, ⟨2, by omega⟩, rfl, rfl, by rw [hA, hA]⟩
  simp [numEqNeighbors, h1, h2, h3] at this

theorem one_relab {n : ℕ} (hn : 3 ≤ n) (B : Arr n) (h : NB B) :
    (univ.filter fun σ : Equiv.Perm (Fin 3) =>
      NewValuesInOrder (relab σ.symm B)).card = 1 := by
  have hne : (univ : Finset (Lex (Fin 2 × Fin n))).Nonempty :=
    ⟨toLex (0, ⟨0, by omega⟩), mem_univ _⟩
  set m0 := univ.min' hne
  have h0 : ∀ p, m0 ≤ p := fun p => min'_le _ _ (mem_univ p)
  have hne1 : (univ.filter fun p => lin B p ≠ lin B m0).Nonempty := by
    obtain ⟨p, hp⟩ := nonconst hn B h (lin B m0)
    exact ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩⟩
  set m1 := (univ.filter fun p => lin B p ≠ lin B m0).min' hne1
  have h1 : lin B m1 ≠ lin B m0 := (mem_filter.1 (min'_mem _ hne1)).2
  have h1m : ∀ p, lin B p ≠ lin B m0 → m1 ≤ p :=
    fun p hp => min'_le (univ.filter fun q => lin B q ≠ lin B m0) p
      (mem_filter.2 ⟨mem_univ _, hp⟩)
  rw [← card_perm01 (lin B m0) (lin B m1) h1.symm]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and, nv_iff, relab_lin]
  exact rg_iff (lin B) m0 m1 h0 h1 h1m σ

def relabE (σ : Equiv.Perm (Fin 3)) (n : ℕ) : Arr n ≃ Arr n :=
  Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => σ

theorem N3_eq {n : ℕ} (hn : 3 ≤ n) : N3 n = 6 * a n := by
  have step1 : N3 n = ∑ B : Arr n, ∑ σ : Equiv.Perm (Fin 3),
      if NB B ∧ NewValuesInOrder (relab σ.symm B) then 1 else 0 := by
    rw [N3, card_filter]
    refine sum_congr rfl fun B _ => ?_
    by_cases hB : NB B
    · have := one_relab hn B hB
      rw [card_filter] at this
      simp only [hB, true_and, if_true]
      exact this.symm
    · simp [hB]
  rw [step1, sum_comm]
  have step2 : ∀ σ : Equiv.Perm (Fin 3), (∑ B : Arr n,
      if NB B ∧ NewValuesInOrder (relab σ.symm B) then 1 else 0) = a n := by
    intro σ
    rw [← (relabE σ n).sum_comp, a, card_filter]
    refine sum_congr rfl fun A _ => ?_
    have e : relab σ.symm ((relabE σ n) A) = A := by
      funext i j; simp [relab, relabE]
    have e2 : (relabE σ n) A = relab σ A := rfl
    have h3 := nb_relab σ A
    rw [e, e2]
    by_cases h1 : NB A <;> by_cases h2 : NewValuesInOrder A <;> simp_all [Valid, NB]
  simp only [step2, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

abbrev Col := Fin 3 × Fin 3

-- Column scan: pb is the bottom entry of the previous column, pend is the value that the next
-- top entry must avoid.
def NBc (pb pend : Option (Fin 3)) {n : ℕ} (C : Fin n → Col) : Prop :=
  (∀ k : Fin n, k.val = 0 → pend ≠ some (C k).1) ∧
  ∀ j : Fin n, ¬ ((((j.val = 0 ∧ pb = some (C j).2) ∨
      ∃ j' : Fin n, j'.val + 1 = j.val ∧ (C j').2 = (C j).2) ∧ (C j).1 = (C j).2) ∧
    ∃ k : Fin n, k.val = j.val + 1 ∧ (C k).1 = (C j).2)

instance (pb pend : Option (Fin 3)) {n : ℕ} (C : Fin n → Col) : Decidable (NBc pb pend C) := by
  unfold NBc; infer_instance

def cols {n : ℕ} (A : Arr n) : Fin n → Col := fun j => (A 0 j, A 1 j)

theorem ite3 (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    ((if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) ≤ 2) ↔
      ¬ (p ∧ q ∧ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

theorem nb_iff {n : ℕ} (A : Arr n) : NB A ↔ NBc none none (cols A) := by
  have h0 : ∀ j, numEqNeighbors A 0 j ≤ 2 := by
    intro j
    have u1 : ¬ UpEq A 0 j := by rintro ⟨i', h, _⟩; simp at h
    have u2 : ¬ UpRightEq A 0 j := by rintro ⟨i', j', h, _⟩; simp at h
    unfold numEqNeighbors
    simp only [u1, u2, if_false]
    split_ifs <;> omega
  have h1 : ∀ j, numEqNeighbors A 1 j ≤ 2 ↔
      ¬ (LeftEq A 1 j ∧ A 0 j = A 1 j ∧ ∃ k : Fin n, k.val = j.val + 1 ∧ A 0 k = A 1 j) := by
    intro j
    have u1 : UpEq A 1 j ↔ A 0 j = A 1 j := by
      constructor
      · rintro ⟨i', h, e⟩
        have : i' = 0 := Fin.ext (by simp at h; omega)
        subst this; exact e
      · intro e; exact ⟨0, rfl, e⟩
    have u2 : UpRightEq A 1 j ↔ ∃ k : Fin n, k.val = j.val + 1 ∧ A 0 k = A 1 j := by
      constructor
      · rintro ⟨i', k, h, hk, e⟩
        have : i' = 0 := Fin.ext (by simp at h; omega)
        subst this; exact ⟨k, hk, e⟩
      · rintro ⟨k, hk, e⟩; exact ⟨0, k, rfl, hk, e⟩
    unfold numEqNeighbors
    rw [ite3, u1, u2]
  unfold NB NBc
  rw [Fin.forall_fin_two]
  simp only [h0, implies_true, true_and, h1, cols, LeftEq]
  simp

def np (pb : Option (Fin 3)) (c : Col) : Option (Fin 3) :=
  if pb = some c.2 ∧ c.1 = c.2 then some c.2 else none

theorem nbc_cons (pb pend : Option (Fin 3)) {n : ℕ} (c : Col) (B : Fin n → Col) :
    NBc pb pend (Fin.cons c B : Fin (n + 1) → Col) ↔
      pend ≠ some c.1 ∧ NBc (some c.2) (np pb c) B := by
  unfold NBc np
  simp only [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ]
  by_cases h : pb = some c.2 ∧ c.1 = c.2
  · simp only [h, and_self, if_true]
    simp
    tauto
  · simp only [h, if_false]
    simp
    tauto

def cnt : ℕ → Option (Fin 3) → Option (Fin 3) → ℕ
  | 0, _, _ => 1
  | n + 1, pb, pend => ∑ c : Col, if pend ≠ some c.1 then cnt n (some c.2) (np pb c) else 0

theorem cnt_succ (n : ℕ) (pb pend : Option (Fin 3)) :
    cnt (n + 1) pb pend = ∑ c : Col, if pend ≠ some c.1 then cnt n (some c.2) (np pb c) else 0 := by
  rw [cnt]


lemma cnt_eq (n : ℕ) : ∀ p q, (univ.filter fun C : Fin n → Col => NBc p q C).card = cnt n p q := by
  induction n with
  | zero => intro p q; simp [cnt,NBc]
  | succ n ih =>
    intro p q
    rw [card_filter,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,cnt_succ]
    refine sum_congr rfl fun c _ => ?_
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,nbc_cons]
    by_cases h : q ≠ some c.1
    · rw [if_pos h,← ih,card_filter]
      exact sum_congr rfl fun _ _ => by simp [h]
    · simp [h]

def colsE (n : ℕ) : Arr n ≃ (Fin n → Col) where
  toFun := cols
  invFun C := fun i j => if i = 0 then (C j).1 else (C j).2
  left_inv A := by
    funext i j
    fin_cases i <;> rfl
  right_inv C := by
    funext j
    rfl

theorem N3_cnt (n : ℕ) : N3 n = cnt n none none := by
  rw [← cnt_eq, N3]
  refine card_equiv (colsE n) fun A => ?_
  simp only [mem_filter, mem_univ, true_and]
  exact nb_iff A

def W (n : ℕ) (pb pend : Option (Fin 3)) : ℤ :=
  (cnt (n + 2) pb pend : ℤ) - 8 * cnt (n + 1) pb pend - 6 * cnt n pb pend

theorem recN (n : ℕ) : N3 (n+3) = 8*N3 (n+2) + 6*N3 (n+1) := by
  have h : ∀ p q, W (n+1) p q = 0 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      intro p q
      simp only [W,add_right_comm (n+1) 1,cnt_succ _ p q,Nat.cast_sum,Nat.cast_ite,
        mul_sum,← sum_sub_distrib]
      refine sum_eq_zero fun c _ => ?_
      split
      · exact ih _ _
      · simp
  specialize h none none
  simp only [N3_cnt]
  simp only [W,Nat.add_assoc,Nat.reduceAdd] at h
  omega

lemma vals : a 1 = 2 ∧ a 2 = 14 ∧ a 3 = 117 ∧ a 4 = 1017 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  have h : N3 3 = 702 ∧ N3 4 = 6102 := by simp only [N3_cnt]; decide +kernel
  rw [N3_eq (by omega : 3 ≤ 3),N3_eq (by omega : 3 ≤ 4)] at h
  omega

lemma recA (n : ℕ) : a (n+5) = 8*a (n+4)+6*a (n+3) := by
  have h := recN (n+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  simp (disch := omega) only [N3_eq] at h
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a208393.main := by
  obtain ⟨v1,v2,v3,v4⟩ := vals
  constructor
  · rw [mul_comm]
    ring_nf
    ext (_|_|_|_|_|n) <;> simp [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3,v4] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℤ) (recA n)
    push_cast at e
    linarith
  · rintro (_|_|_|n) h <;> try omega
    clear h
    rw [eq_div_iff (by positivity)]
    have hs : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
    induction n using Nat.twoStepInduction with
    | zero => rw [v3]; push_cast; grind
    | one => rw [v4]; push_cast; grind
    | more n h j =>
      have e := congrArg (Nat.cast : ℕ → ℝ) (recA n)
      push_cast at e
      simp only [Nat.add_assoc,Nat.reduceAdd,pow_add] at h j ⊢
      grind
