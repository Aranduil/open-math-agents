import OMAStatements.S_oeis_a198474

-- Source: https://oeis.org/A198474
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/24755

namespace OMA.S_oeis_a198474

open PowerSeries Finset

instance {R C K : ℕ} : DecidablePred (@RowMajorNew R C K) := fun x => by
  unfold RowMajorNew; infer_instance

instance {R C K : ℕ} : DecidablePred (@Cond R C K) := fun x => by
  unfold Cond; infer_instance

/-! ## Rows -/

/-- The number of horizontal neighbors of entry j of the row r with an equal value. -/
def horizontal (r : Fin 2 → Fin 3) (j : Fin 2) : ℕ :=
  ((univ : Finset (Fin 2)).filter
    (fun j' => (j'.val + 1 = j.val ∨ j.val + 1 = j'.val) ∧ r j' = r j)).card

/-- 1 when the row q exists and its entry j is equal to r j. -/
def vEq (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (j : Fin 2) : ℕ :=
  match q with
  | none => 0
  | some p => if p j = r j then 1 else 0

/-- The condition on the row r with the row q above it and the row s below it. -/
def rowCond (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Prop :=
  ∀ j, (horizontal r j + vEq q r j + vEq s r j) % 2 = 1

instance (q : Option (Fin 2 → Fin 3)) (s : Option (Fin 2 → Fin 3)) : DecidablePred (fun r => rowCond q r s) :=
  fun r => by unfold rowCond; infer_instance

instance (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Decidable (rowCond q r s) := by
  unfold rowCond; infer_instance

/-! ## Values introduced in row major order, after the values below c -/

/-- The values below c count as introduced before the array; every other value below an entry
occurs at an earlier position in row major order. -/
def RGSfrom {R C K : ℕ} (c : ℕ) (x : Fin R → Fin C → Fin K) : Prop :=
  ∀ i j, ∀ u : Fin K, u < x i j → u.val < c ∨ ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ x i' j' = u

instance {R C K : ℕ} (c : ℕ) : DecidablePred (@RGSfrom R C K c) := fun x => by
  unfold RGSfrom; infer_instance

/-- The same for one row. -/
def rowRgs {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : Prop :=
  ∀ j, ∀ u : Fin K, u < r j → u.val < c ∨ ∃ j', j' < j ∧ r j' = u

instance {C K : ℕ} (c : ℕ) : DecidablePred (@rowRgs C K c) := fun r => by
  unfold rowRgs; infer_instance

/-- The number of values introduced after the row r, when c were introduced before it. -/
def newc {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : ℕ := max c (univ.sup fun j => (r j).val + 1)

lemma lt_newc {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (u : ℕ) :
    u < newc c r ↔ u < c ∨ ∃ j, u ≤ (r j).val := by
  unfold newc
  rw [lt_max_iff, Finset.lt_sup_iff]
  simp

lemma newc_le {C K : ℕ} (c : ℕ) (hc : c ≤ K) (r : Fin C → Fin K) : newc c r ≤ K :=
  max_le hc (Finset.sup_le fun j _ => (r j).isLt)

lemma rmn_iff {R C K : ℕ} (x : Fin R → Fin C → Fin K) : RowMajorNew x ↔ RGSfrom 0 x := by
  unfold RowMajorNew RGSfrom
  simp only [Nat.not_lt_zero, false_or]

lemma RGSfrom_one {C K : ℕ} (c : ℕ) (f : Fin 1 → Fin C → Fin K) : RGSfrom c f ↔ rowRgs c (f 0) := by
  constructor
  · intro H j u hu
    rcases H 0 j u hu with h | ⟨i', j', hb, he⟩
    · exact Or.inl h
    · right
      have hi : i' = 0 := Fin.fin_one_eq_zero i'
      subst hi
      rcases hb with hb | ⟨_, hj⟩
      · exact absurd hb (lt_irrefl _)
      · exact ⟨j', hj, he⟩
  · intro H i j u hu
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rcases H j u hu with h | ⟨j', hj, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨0, j', Or.inr ⟨rfl, hj⟩, he⟩

lemma RGSfrom_cons {n C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (h : Fin (n + 1) → Fin C → Fin K) :
    RGSfrom c (Fin.cons r h : Fin (n + 2) → Fin C → Fin K) ↔
      rowRgs c r ∧ RGSfrom (newc c r) h := by
  rw [RGSfrom, Fin.forall_fin_succ]
  simp [Fin.exists_fin_succ (n := n+1), rowRgs, RGSfrom]
  intro H
  have prior (u : Fin K) : u.val < newc c r ↔ u.val < c ∨ ∃ j, r j = u := by
    rw [lt_newc]
    refine ⟨?_, ?_⟩
    · rintro (h|⟨j,h⟩)
      · exact Or.inl h
      rcases Nat.lt_or_eq_of_le h with lt|eq
      · rcases H j u lt with h|⟨i,_,hi⟩
        · exact Or.inl h
        · exact Or.inr ⟨i,hi⟩
      · exact Or.inr ⟨j,(Fin.ext eq).symm⟩
    · rintro (h|⟨j,rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j,le_rfl⟩
  simp only [prior,or_assoc]

/-! ## Rows with the row above and the row below -/

/-- The row above row i of g: q for the first row, g (i - 1) otherwise. -/
def prevRow {n : ℕ} (q : Option (Fin 2 → Fin 3)) (g : Fin n → Fin 2 → Fin 3) (i : Fin n) : Option (Fin 2 → Fin 3) :=
  match i with
  | ⟨0, _⟩ => q
  | ⟨k + 1, h⟩ => some (g ⟨k, Nat.lt_of_succ_lt h⟩)

/-- The row below row i of g, none for the last row. -/
def nextRow {n : ℕ} (g : Fin n → Fin 2 → Fin 3) (i : Fin n) : Option (Fin 2 → Fin 3) :=
  if h : i.val + 1 < n then some (g ⟨i.val + 1, h⟩) else none

/-- Every row of g satisfies the condition with the rows above and below it; q is the row above
the first row. -/
def ValidFrom {n : ℕ} (q : Option (Fin 2 → Fin 3)) (g : Fin n → Fin 2 → Fin 3) : Prop :=
  ∀ i, rowCond (prevRow q g i) (g i) (nextRow g i)

instance {n : ℕ} (q : Option (Fin 2 → Fin 3)) : DecidablePred (@ValidFrom n q) := fun g => by
  unfold ValidFrom; infer_instance

lemma validFrom_one (q : Option (Fin 2 → Fin 3)) (g : Fin 1 → Fin 2 → Fin 3) :
    ValidFrom q g ↔ rowCond q (g 0) none := by
  constructor
  · intro h
    exact h 0
  · intro h i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    exact h

lemma prevRow_cons_zero {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    prevRow q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) 0 = q := rfl

lemma prevRow_cons_succ {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3)
    (k : Fin (n + 1)) :
    prevRow q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) k.succ = prevRow (some r) h k := by
  rcases k with ⟨_ | j, hk⟩ <;> rfl

lemma nextRow_cons_zero {n : ℕ} (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    nextRow (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) 0 = some (h 0) := by
  unfold nextRow
  rw [dif_pos (by simp)]
  rfl

lemma nextRow_cons_succ {n : ℕ} (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) (k : Fin (n + 1)) :
    nextRow (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) k.succ = nextRow h k := by
  unfold nextRow
  by_cases hk : k.val + 1 < n + 1
  · rw [dif_pos (by simp; omega), dif_pos hk]
    rfl
  · rw [dif_neg (by simp; omega), dif_neg hk]

lemma validFrom_cons {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    ValidFrom q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) ↔
      rowCond q r (some (h 0)) ∧ ValidFrom (some r) h := by
  unfold ValidFrom
  rw [Fin.forall_fin_succ]
  simp only [prevRow_cons_zero, prevRow_cons_succ, nextRow_cons_zero, nextRow_cons_succ,
    Fin.cons_zero, Fin.cons_succ]

/-! ## Counting by the first row -/

/-- Partition a sum over all arrays into contributions from each first row. -/
lemma splitRows {m : ℕ} {α : Type} [Fintype α] (f : (Fin (m + 1) → α) → ℕ) :
    ∑ s : Fin (m + 1) → α, f s = ∑ x : α, ∑ t : Fin m → α, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => α).symm _ _
    (fun s => by simp [Fin.consEquiv, Fin.cons_self_tail])

/-- The first row is a parameter. Thus we only sum over the suffix,
without filtering all arrays for equality of their first row. -/
def W (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  ∑ g : Fin n → Fin 2 → Fin 3,
    if ValidFrom q (Fin.cons r g) ∧ RGSfrom c (Fin.cons r g) then 1 else 0

lemma W_zero (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) :
    W 0 q r c = if rowCond q r none ∧ rowRgs c r then 1 else 0 := by
  unfold W
  rw [Fintype.sum_unique]
  simp only [validFrom_one, RGSfrom_one, Fin.cons_zero]

lemma W_succ (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) :
    W (n + 1) q r c = if rowRgs c r then
      ∑ s : Fin 2 → Fin 3, (if rowCond q r (some s) then W n (some r) s (newc c r) else 0) else 0 := by
  unfold W
  rw [splitRows]
  simp only [validFrom_cons, RGSfrom_cons, Fin.cons_zero]
  by_cases h : rowRgs c r
  · rw [if_pos h]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : rowCond q r (some s) <;> simp [h, hs]
  · simp [h]

lemma vcard {R : ℕ} (x : Fin R → Fin 2 → Fin 3) (i : Fin R) (j : Fin 2) :
    ((univ : Finset (Fin R)).filter
      (fun i' => (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ x i' j = x i j)).card =
      vEq (prevRow none x i) (x i) j + vEq (nextRow x i) (x i) j := by
  rw [Finset.card_filter]
  have split : ∀ i' : Fin R,
      (if (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ x i' j = x i j then 1 else 0) =
      (if i'.val + 1 = i.val ∧ x i' j = x i j then 1 else 0) +
        (if i.val + 1 = i'.val ∧ x i' j = x i j then 1 else 0) := by
    intro i'
    by_cases h1 : i'.val + 1 = i.val <;> by_cases h2 : i.val + 1 = i'.val <;>
      by_cases h3 : x i' j = x i j <;> simp [h1, h2, h3]; omega
  rw [Finset.sum_congr rfl (fun i' _ => split i'), Finset.sum_add_distrib]
  congr 1
  · rcases i with ⟨_ | k, hi⟩
    · refine Finset.sum_eq_zero (fun i' _ => ?_)
      rw [if_neg]
      rintro ⟨h1, _⟩
      simp at h1
    · rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin R)]
      · simp [prevRow, vEq]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hb (Fin.ext (by simp at h1 ⊢; omega))
      · intro h
        exact absurd (Finset.mem_univ _) h
  · by_cases hlt : i.val + 1 < R
    · rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin R)]
      · simp [nextRow, hlt, vEq]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hb (Fin.ext (by simp; omega))
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [nextRow, hlt, vEq]
      · intro b _
        rw [if_neg]
        rintro ⟨h1, _⟩
        have := b.isLt
        omega

lemma cond_iff {R : ℕ} (x : Fin R → Fin 2 → Fin 3) : Cond x ↔ ValidFrom none x := by
  unfold Cond ValidFrom rowCond eqNbrs
  simp only [vcard, horizontal, Nat.add_assoc]

/-! ## Kernel form of the transfer -/

lemma sum_row (f : (Fin 2 → Fin 3) → ℕ) :
    ∑ s : Fin 2 → Fin 3, f s = ∑ x : Fin 3, ∑ y : Fin 3, f ![x, y] := by
  rw [splitRows]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [splitRows]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_unique]
  exact congrArg f (by funext j; fin_cases j <;> rfl)

lemma row_eta (r : Fin 2 → Fin 3) : r = ![r 0, r 1] := by
  funext j
  fin_cases j <;> rfl

/-- One step of the transfer, the rows below r enumerated entry by entry. -/
def T (g : Option (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → ℕ → ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  if rowRgs c r then
    ∑ x : Fin 3, ∑ y : Fin 3, (if rowCond q r (some ![x, y]) then g (some r) ![x, y] (newc c r) else 0)
  else 0

lemma W_succT (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) :
    W (n + 1) q r c = T (W n) q r c := by
  rw [W_succ, T, sum_row]

def W0f (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ := if rowCond q r none ∧ rowRgs c r then 1 else 0

lemma W_zero_fun : W 0 = W0f := by
  funext q r c
  exact W_zero q r c

/-- Iterate the row transition up to depth four. -/
abbrev tab1 := T W0f
abbrev tab2 := T tab1
abbrev tab3 := T tab2
abbrev tab4 := T tab3

lemma checkN_rel : ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T tab4 none ![y1, y2] c.val + 16 * tab1 none ![y1, y2] c.val =
      9 * tab3 none ![y1, y2] c.val := by
  decide +kernel

lemma checkS_rel : ∀ p1 p2 : Fin 3, ∀ y1 y2 : Fin 3, ∀ c : Fin 4,
    T tab4 (some ![p1, p2]) ![y1, y2] c.val + 16 * tab1 (some ![p1, p2]) ![y1, y2] c.val =
      9 * tab3 (some ![p1, p2]) ![y1, y2] c.val := by
  decide +kernel

/-- Equality of transfer functions, so no bounds on the colour count
are needed when unrolling the first few rows. -/
lemma iterate_transfer (k : ℕ) : W k = T^[k] W0f := by
  induction k with
  | zero => exact W_zero_fun
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext q r c
    exact W_succT k q r c

lemma W_1 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) (_hc : c ≤ 3) :
    W 1 q r c = tab1 q r c := by rw [iterate_transfer]; rfl
lemma W_3 (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) (_hc : c ≤ 3) :
    W 3 q r c = tab3 q r c := by rw [iterate_transfer]; rfl

lemma W_rec (n : ℕ) : ∀ (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ), c ≤ 3 →
    W (n + 5) q r c + 16 * W (n + 1) q r c = 9 * W (n + 3) q r c := by
  induction n with
  | zero =>
    intro q r c hc
    simp only [iterate_transfer]
    rcases q with _ | p
    · rw [row_eta r]
      exact checkN_rel (r 0) (r 1) ⟨c, by omega⟩
    · rw [row_eta p, row_eta r]
      exact checkS_rel (p 0) (p 1) (r 0) (r 1) ⟨c, by omega⟩
  | succ n ih =>
    intro q r c hc
    rw [W_succT (n + 5), W_succT (n + 3), W_succT (n + 1)]
    unfold T
    split_ifs with h
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs
      · exact ih _ _ _ (newc_le c hc r)
      · simp
    · simp

lemma a_eq (n : ℕ) : a (n + 1) = ∑ r : Fin 2 → Fin 3, W (2 * n + 1) none r 0 := by
  unfold a W
  rw [Finset.card_filter, Nat.mul_succ, splitRows (m := 2*n+1) (α := Fin 2 → Fin 3)]
  simp only [cond_iff, rmn_iff]

lemma a_rec (n : ℕ) : a (n + 3) + 16 * a (n + 1) = 9 * a (n + 2) := by
  rw [a_eq (n + 2), a_eq (n + 1), a_eq n, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [show 2 * (n + 2) + 1 = 2 * n + 5 by ring, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
  exact W_rec (2 * n) none r 0 (by norm_num)

lemma a_one : a 1 = 2 := by
  have h : ∀ r, W 1 none r 0 = tab1 none r 0 := fun r => W_1 none r 0 (by norm_num)
  rw [a_eq 0, sum_row]
  simp only [h]
  decide +kernel

lemma a_two : a 2 = 12 := by
  have h : ∀ r, W 3 none r 0 = tab3 none r 0 := fun r => W_3 none r 0 (by norm_num)
  rw [a_eq 1, sum_row]
  simp only [h]
  decide +kernel

theorem cf (b : ℕ → ℕ) (h1 : b 1 = 2) (h2 : b 2 = 12)
    (hr : ∀ n, b (n + 3) + 16 * b (n + 1) = 9 * b (n + 2)) :
    ∀ n : ℕ, 1 ≤ n → (b n : ℝ) =
      (2 ^ (-4 - (n : ℤ)) * ((9 - Real.sqrt 17) ^ n * (-5 + 3 * Real.sqrt 17) +
        (9 + Real.sqrt 17) ^ n * (5 + 3 * Real.sqrt 17))) / Real.sqrt 17 := by
  have s2 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  set s := Real.sqrt 17 with hsdef
  set G : ℕ → ℝ := fun n => (9 - s) ^ n * (-5 + 3 * s) + (9 + s) ^ n * (5 + 3 * s) with hG
  have Grec : ∀ n, G (n + 2) = 18 * G (n + 1) - 64 * G n := by
    intro n
    simp only [hG]
    have e1 : (9 - s) ^ 2 = 18 * (9 - s) - 64 := by linear_combination s2
    have e2 : (9 + s) ^ 2 = 18 * (9 + s) - 64 := by linear_combination s2
    rw [show (9 - s) ^ (n + 2) = (9 - s) ^ n * (9 - s) ^ 2 by ring,
      show (9 + s) ^ (n + 2) = (9 + s) ^ n * (9 + s) ^ 2 by ring, e1, e2]
    ring
  have G0 : G 0 = 6 * s := by simp only [hG]; ring
  have G1 : G 1 = 64 * s := by simp only [hG]; linear_combination 0 * s2
  have key : ∀ k, (b (k + 1) : ℝ) * 2 ^ (k + 5) * s = G (k + 1) ∧
      (b (k + 2) : ℝ) * 2 ^ (k + 6) * s = G (k + 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h1, G1]; push_cast; ring
      · rw [h2, Grec, G1, G0]; push_cast; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h := hr k
      have hq : ((b (k + 3) : ℕ) : ℝ) + 16 * b (k + 1) = 9 * b (k + 2) := by exact_mod_cast h
      have hg := Grec (k + 1)
      rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl] at hg
      rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 6 = k + 7 from rfl, hg]
      linear_combination (2 ^ (k + 7) * s) * hq + 18 * ih.2 - 64 * ih.1
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk := (key k).1
  have hz : (2 : ℝ) ^ (-4 - ((k + 1 : ℕ) : ℤ)) = 1 / 2 ^ (k + 5) := by
    rw [show -4 - ((k + 1 : ℕ) : ℤ) = -((k + 5 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, one_div]
  show (b (k + 1) : ℝ) = (2 ^ (-4 - ((k + 1 : ℕ) : ℤ)) * G (k + 1)) / s
  rw [hz, ← hk]
  field_simp

end OMA.S_oeis_a198474

open PowerSeries OMA.S_oeis_a198474 in
theorem OMA.solution : type_of% @OMA.S_oeis_a198474.main := by
  refine ⟨?_, cf a a_one a_two a_rec⟩
  ring_nf
  ext (_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_one,a_two] <;> try norm_num
  have h := a_rec m
  qify at h
  linear_combination h
