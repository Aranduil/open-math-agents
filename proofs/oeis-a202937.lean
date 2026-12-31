import OMAStatements.S_oeis_a202937
/-!
Proof of Barker's two conjectures for A202937. Using the original row argument, a column (or row) is good exactly when,
read downwards, a 1 at some position forces 1s at the next 4 positions (when there are 4 of them).
So in an array with t + 4 rows, the bottom 4 rows are good rows lying above (entrywise) the row
just over them, and every other row lies below the next one. This gives a transfer over the 21 good
rows whose matrix is unipotent, hence the order-10 recurrence. The g.f. step follows the pattern of
the merged proof of oeis-a202456 by @jleguina.
-/

namespace OMA.S_oeis_a202937

open PowerSeries

theorem wOK_short : ∀ l : List Bool, l.length ≤ 4 → windowsOK l = true
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

theorem wOK_cons (b : Bool) (l : List Bool) (hl : 4 ≤ l.length) :
    windowsOK (b :: l) = true ↔ windowsOK l = true ∧ (b = true → ∀ x ∈ l.take 4, x = true) := by
  match l, hl with
  | c0 :: c1 :: c2 :: c3 :: rest, _ =>
    show (decide (win b c0 c1 c2 ≤ win c0 c1 c2 c3) && windowsOK (c0 :: c1 :: c2 :: c3 :: rest)) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, and_comm]
    apply and_congr_right
    intro _
    simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false]
    cases b <;> cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp [win]
  | [], h => simp at h
  | [_], h => simp at h
  | [_, _], h => simp at h
  | [_, _, _], h => simp at h

abbrev Row := Fin 9 → Bool

/-- s lies entrywise below r. -/
def sub (s r : Row) : Prop := ∀ j, s j = true → r j = true

instance (s r : Row) : Decidable (sub s r) := by unfold sub; infer_instance

/-- In every column j where s has a 1, the first 4 entries of y are 1. -/
def Above (s : Row) {m : ℕ} (y : Fin m → Row) : Prop :=
  ∀ j, s j = true → ∀ x ∈ (List.ofFn fun i => y i j).take 4, x = true

instance (s : Row) {m : ℕ} (y : Fin m → Row) : Decidable (Above s y) := by unfold Above; infer_instance

theorem good_iff {m : ℕ} (x : Fin m → Row) :
    good x = true ↔ (∀ i, windowsOK (List.ofFn (x i)) = true) ∧ ∀ j, windowsOK (List.ofFn fun i => x i j) = true := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq]

theorem col_cons {m : ℕ} (r : Row) (y : Fin m → Row) (j : Fin 9) :
    (List.ofFn fun i : Fin (m + 1) => (Fin.cons r y : Fin (m + 1) → Row) i j) = r j :: List.ofFn fun i => y i j := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem good_cons {t : ℕ} (r : Row) (y : Fin (t + 4) → Row) :
    good (Fin.cons r y : Fin (t + 4 + 1) → Row) = true ↔
      windowsOK (List.ofFn r) = true ∧ good y = true ∧ Above r y := by
  rw [good_iff, good_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, col_cons]
  have hc : ∀ j, windowsOK (r j :: List.ofFn fun i => y i j) = true ↔
      windowsOK (List.ofFn fun i => y i j) = true ∧ (r j = true → ∀ x ∈ (List.ofFn fun i => y i j).take 4, x = true) :=
    fun j => wOK_cons _ _ (by simp)
  simp only [hc, forall_and, Above]
  tauto

theorem Above_cons {t : ℕ} (s r : Row) (y : Fin (t + 4) → Row) (h : Above r y) :
    Above s (Fin.cons r y : Fin (t + 4 + 1) → Row) ↔ sub s r := by
  unfold Above sub
  simp only [col_cons, List.take_succ_cons, List.mem_cons, forall_eq_or_imp]
  constructor
  · intro hs j hj
    exact (hs j hj).1
  · intro hs j hj
    refine ⟨hs j hj, fun x hx => h j (hs j hj) x ?_⟩
    have : (List.ofFn fun i => y i j).take 3 = ((List.ofFn fun i => y i j).take 4).take 3 := by
      rw [List.take_take]; rfl
    rw [this] at hx
    exact List.mem_of_mem_take hx

/-- H t s: good arrays with t + 4 rows whose first 4 rows lie above s. -/
def H (t : ℕ) (s : Row) : ℕ :=
  (Finset.univ.filter fun y : Fin (t + 4) → Row => good y = true ∧ Above s y).card

theorem H_succ (t : ℕ) (s : Row) :
    H (t + 1) s = ∑ r : Row, if windowsOK (List.ofFn r) = true ∧ sub s r then H t r else 0 := by
  unfold H
  rw [Finset.card_filter]
  rw [show (∑ x : Fin (t + 1 + 4) → Row, if good x = true ∧ Above s x then 1 else 0) =
      ∑ x : Fin (t + 4 + 1) → Row, if good x = true ∧ Above s x then 1 else 0 from rfl]
  rw [← (Fin.consEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.card_filter]
  split_ifs with hr
  · refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : good y = true ∧ Above r y
    · rw [if_pos hy, if_pos]
      exact ⟨(good_cons r y).2 ⟨hr.1, hy⟩, (Above_cons s r y hy.2).2 hr.2⟩
    · rw [if_neg hy, if_neg]
      rintro ⟨h1, _⟩
      exact hy ((good_cons r y).1 h1).2
  · refine Finset.sum_eq_zero (fun y _ => ?_)
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have h1' := (good_cons r y).1 h1
    exact hr ⟨h1'.1, (Above_cons s r y h1'.2.2).1 h2⟩

theorem H_zero (s : Row) :
    H 0 s = ((Finset.univ.filter fun r : Row => windowsOK (List.ofFn r) = true ∧ sub s r).card) ^ 4 := by
  unfold H
  rw [show (Finset.univ.filter fun y : Fin (0 + 4) → Row => good y = true ∧ Above s y) =
      Fintype.piFinset fun _ => Finset.univ.filter fun r : Row => windowsOK (List.ofFn r) = true ∧ sub s r from ?_]
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ext y
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_univ, true_and]
  have hm : ∀ i, y i ∈ (Finset.univ.filter fun r : Row => windowsOK (List.ofFn r) = true ∧ sub s r) ↔
      windowsOK (List.ofFn (y i)) = true ∧ sub s (y i) := fun i => by
    rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)
  simp only [hm]
  rw [good_iff]
  unfold Above sub
  have hcol : ∀ j, windowsOK (List.ofFn fun i => y i j) = true := fun j => wOK_short _ (by simp)
  have htake : ∀ j, (List.ofFn fun i => y i j).take 4 = List.ofFn fun i => y i j :=
    fun j => List.take_of_length_le (by simp)
  simp only [hcol, htake, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, implies_true, and_true]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨h1 i, fun j hj => h2 j hj i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun j hj i => (h i).2 j hj⟩

/-- The 21 good rows. -/
def vr (i : Fin 21) (j : Fin 9) : Bool :=
  (![0,256,128,384,64,320,192,448,32,288,160,416,96,352,224,480,496,504,508,510,511] i : ℕ).testBit j

theorem rowE : ∀ r : Row, windowsOK (List.ofFn r) = true ↔ ∃ i, vr i = r := by
  decide +kernel

theorem vr_inj : Function.Injective vr := by
  decide +kernel

theorem sum_rows (f : Row → ℕ) (P : Row → Prop) [DecidablePred P] :
    (∑ r : Row, if windowsOK (List.ofFn r) = true ∧ P r then f r else 0) =
      ∑ i : Fin 21, if P (vr i) then f (vr i) else 0 := by
  rw [← Finset.sum_image (f := fun r => if P r then f r else 0) (fun i _ j _ h => vr_inj h)]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, rowE]

/-- h t i = H t (vr i). -/
def h (t : ℕ) (i : Fin 21) : ℕ := H t (vr i)

theorem h_succ (t : ℕ) (i : Fin 21) :
    h (t + 1) i = ∑ i' : Fin 21, if sub (vr i) (vr i') then h t i' else 0 := by
  unfold h
  rw [H_succ, sum_rows (fun r => H t r) (sub (vr i))]

theorem h_zero (i : Fin 21) :
    h 0 i = (∑ i' : Fin 21, if sub (vr i) (vr i') then 1 else 0) ^ 4 := by
  unfold h
  rw [H_zero, Finset.card_filter, sum_rows (fun _ => 1) (sub (vr i))]

theorem a_h (t : ℕ) : a (t + 1) = h t 0 := by
  unfold a h H
  show (Finset.univ.filter fun x : Fin (t + 4) → Row => good x = true).card = _
  congr 1
  apply Finset.filter_congr
  intro y _
  have hz : ∀ j, vr 0 j = false := by decide
  simp [Above, hz]

-- Cache successive row counts as lists, so the kernel only has to
-- compute each layer once when checking the initial relation.
def step (f : Fin 21 → ℕ) (i : Fin 21) :=
  ∑ j : Fin 21, if sub (vr i) (vr j) then f j else 0

def rows : ℕ → List ℕ
  | 0 => List.ofFn fun i => (step 1 i)^4
  | k+1 => List.ofFn (step fun j => (rows k).getD j 0)

lemma get (k) (i : Fin 21) : h k i = (rows k).getD i 0 := by
  have hg (i : Fin 21) (f : Fin 21 → ℕ) : (List.ofFn f).getD i 0 = f i := by
    simp only [List.getD,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
  induction k generalizing i with
  | zero => rw [rows,hg,h_zero]; rfl
  | succ k ih => rw [rows,hg,h_succ];unfold step;simp only [ih]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2200000 in
theorem h_rec (t : ℕ) : ∀ i, (h (t + 10) i : ℤ) = 10 * (h (t + 9) i : ℤ) - 45 * (h (t + 8) i : ℤ) + 120 * (h (t + 7) i : ℤ) - 210 * (h (t + 6) i : ℤ) + 252 * (h (t + 5) i : ℤ) - 210 * (h (t + 4) i : ℤ) + 120 * (h (t + 3) i : ℤ) - 45 * (h (t + 2) i : ℤ) + 10 * (h (t + 1) i : ℤ) - (h (t) i : ℤ) := by
  induction t with
  | zero =>
    intro i
    simp only [Nat.zero_add]
    simp only [get]
    revert i
    decide +kernel
  | succ t ih =>
    intro i
    have e (k : ℕ) : h (t+1+k) i = ∑ j, if sub (vr i) (vr j) then h (t+k) j else 0 := by
      rw [Nat.add_right_comm]; exact h_succ _ _
    simp only [e,h_succ t i]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs
    · exact ih i'
    · simp

theorem recurrence (n : ℕ) (hn : 10 < n) : (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) - 210 * a (n - 4) + 252 * a (n - 5) - 210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) + 10 * a (n - 9) - a (n - 10) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  change (a (k+10+1) : ℤ) = 10 * (a (k+9+1) : ℤ) - 45 * (a (k+8+1) : ℤ) + 120 * (a (k+7+1) : ℤ) - 210 * (a (k+6+1) : ℤ) + 252 * (a (k+5+1) : ℤ) - 210 * (a (k+4+1) : ℤ) + 120 * (a (k+3+1) : ℤ) - 45 * (a (k+2+1) : ℤ) + 10 * (a (k+1+1) : ℤ) - (a (k+1) : ℤ)
  simp only [a_h]
  exact h_rec k 0

set_option maxRecDepth 20000 in
theorem values : a 1 = 194481 ∧ a 2 = 359970 ∧ a 3 = 695114 ∧ a 4 = 1360328 ∧ a 5 = 2631416 ∧ a 6 = 4958318 ∧ a 7 = 9044252 ∧ a 8 = 15949741 ∧ a 9 = 27226555 ∧ a 10 = 45087162 := by
  simp only [a_h,get]
  decide +kernel
end OMA.S_oeis_a202937

open OMA.S_oeis_a202937 PowerSeries in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202937.main := by
  refine ⟨?_,recurrence⟩
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := values
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|_|_|n) <;>
    simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_C_mul,coeff_mul_C,
      coeff_X_pow_mul',coeff_mul_X_pow',coeff_succ_X_mul,coeff_succ_mul_X,coeff_X_pow,coeff_X,coeff_mk] <;>
    simp [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,Nat.add_assoc] <;> try norm_num
  have e := recurrence (n+11) (by omega)
  simp only [Nat.reduceSubDiff] at e
  linear_combination e
