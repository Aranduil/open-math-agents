import OMAStatements.S_oeis_a253029

open OMA.S_oeis_a253029 PowerSeries

private abbrev Row := Fin 3 → Fin 3

private def two (x y z : Fin 3) : Prop := ¬ (x = y ∧ y = z) ∧ ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z)

private instance (x y z : Fin 3) : Decidable (two x y z) := by unfold two; infer_instance

private theorem card_two : ∀ x y z : Fin 3, ({x, y, z} : Finset (Fin 3)).card = 2 ↔ two x y z := by
  decide

private def rowOK (r : Row) : Prop := two (r 0) (r 1) (r 2)

private def colOK (a b c : Row) : Prop := ∀ j, two (a j) (b j) (c j)

private instance (r : Row) : Decidable (rowOK r) := by unfold rowOK; infer_instance

private instance (a b c : Row) : Decidable (colOK a b c) := by unfold colOK; infer_instance

private def VV (n : ℕ) (A : Fin (n + 2) → Row) : Prop :=
  (∀ i, rowOK (A i)) ∧ ∀ i : Fin n,
    colOK (A ⟨i.val, by omega⟩) (A ⟨i.val + 1, by omega⟩) (A ⟨i.val + 2, by omega⟩)

private instance (n : ℕ) : DecidablePred (VV n) := fun A => by unfold VV; infer_instance

-- A permitted first row already contains both 0 and 1, so later rows
-- need no further test on the order in which new values appear.
private abbrev start (x : Row) := ∀ j, 1 ≤ (x j).val →
    ∃ k : Fin 3, k.val < j.val ∧ (x k).val + 1 = (x j).val

private theorem valid_iff (n : ℕ) (A : Fin (n+2) → Row) :
    valid n A ↔ VV n A ∧ start (A 0) := by
  unfold valid VV rowOK colOK
  simp only [card_two]
  constructor
  · rintro ⟨hr,hc,h⟩
    refine ⟨⟨hr,hc⟩,fun j e => ?_⟩
    obtain ⟨i,k,hi,p⟩ := h 0 j e
    simp only [Fin.val_zero,Nat.not_lt_zero,false_or] at hi
    exact ⟨k,hi.2,hi.1 ▸ p⟩
  · rintro ⟨⟨hr,hc⟩,h⟩
    refine ⟨hr,hc,fun i j g => ?_⟩
    by_cases p : i=0
    · subst i; obtain ⟨k,l,e⟩ := h j g; exact ⟨0,k,Or.inr ⟨rfl,l⟩,e⟩
    have r : ∀ x ∈ (Finset.univ : Finset Row), rowOK x → start x →
        ∀ y : Fin 3, 1 ≤ y.val → ∃ k, (x k).val+1=y.val := by decide +kernel
    obtain ⟨k,e⟩ := r _ (Finset.mem_univ _) (hr 0) h _ g
    exact ⟨0,k,Or.inl (Nat.pos_of_ne_zero (fun u => p (Fin.ext u))),e⟩

private theorem VV_cons (m : ℕ) (a b c : Row) (z : Fin m → Row) :
    VV (m + 1) (Fin.cons a (Fin.cons b (Fin.cons c z))) ↔
      rowOK a ∧ colOK a b c ∧ VV m (Fin.cons b (Fin.cons c z)) := by
  unfold VV
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨hr 0, hc 0, fun i => hr i.succ, fun i => hc i.succ⟩
  · rintro ⟨h1, h2, hr, hc⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · cases i using Fin.cases with
      | zero => exact h1
      | succ i => exact hr i
    · cases i using Fin.cases with
      | zero => exact h2
      | succ i => exact hc i

private theorem VV_two (a b : Row) (z : Fin 0 → Row) :
    VV 0 (Fin.cons a (Fin.cons b z)) ↔ rowOK a ∧ rowOK b := by
  unfold VV
  constructor
  · rintro ⟨hr, -⟩
    exact ⟨hr 0, hr 1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => i.elim0⟩
    fin_cases i
    · exact h1
    · exact h2

private theorem splitRows {α : Type} [Fintype α] [DecidableEq α] (n : ℕ)
    (P : (Fin (n + 1) → α) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ c : α, (Finset.univ.filter fun y : Fin n → α => P (Fin.cons c y)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]
  simp only [Finset.card_filter]
  congr! 3

open Finset

private def F : ℕ → Row → Row → ℕ
  | 0,x,y => if rowOK x ∧ rowOK y then 1 else 0
  | n+1,x,y => ∑ z : Row, if rowOK x ∧ colOK x y z then F n y z else 0

private lemma total (n : ℕ) : a n = ∑ x : Row, ∑ y : Row, if start x then F n x y else 0 := by
  have h (m : ℕ) (x y : Row) : (univ.filter fun z : Fin m → Row =>
      VV m (Fin.cons x (Fin.cons y z))).card = F m x y := by
    induction m generalizing x y with
    | zero => simp only [VV_two,F]; split <;> simp_all
    | succ m ih =>
      rw [splitRows,F]
      refine sum_congr rfl fun z _ => ?_
      simp only [VV_cons,←and_assoc]
      split <;> simp_all
  rw [a,filter_congr (fun A _ => valid_iff n A),splitRows]
  refine sum_congr rfl fun x _ => ?_
  rw [splitRows]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fin.cons_zero]
  by_cases g : start x
  · rw [if_pos g,← h n x y]
    exact congrArg Finset.card (filter_congr fun _ _ => and_iff_left g)
  rw [if_neg g]
  exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun z _ e => g e.2)

set_option maxHeartbeats 2600000 in
private lemma recA (n : ℕ) : a (n+2) = 5*a (n+1)+3*a n := by
  have step (m : ℕ) : ∀ x ∈ (univ : Finset Row), ∀ y ∈ (univ : Finset Row),
      F (m+2) x y = 5*F (m+1) x y + 3*F m x y := by
    induction m with
    | zero => decide +kernel
    | succ m ih =>
      intro x _ y _
      simp only [add_right_comm m 1,F.eq_2 x y,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      split
      · exact ih _ (mem_univ _) _ (mem_univ _)
      · simp
  simp only [total,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  split
  · exact step n x hx y hy
  · simp

set_option maxHeartbeats 1800000 in
private theorem a1 : a 1=297 := by rw [total]; decide +kernel
set_option maxHeartbeats 1800000 in
private theorem a2 : a 2=1647 := by rw [total]; decide +kernel

private theorem gf :
    (1 - 5 * X - 3 * X ^ 2) * PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      (27 * X * (11 + 6 * X) : PowerSeries ℤ) := by
  rw [mul_comm]
  ring_nf
  ext (_|_|_|k) <;>
    simp [← map_ofNat C, -eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_X, a1, a2]
  have := recA (k + 1)
  simp [Nat.add_assoc] at *
  omega

private noncomputable def R (n : ℕ) : ℝ :=
  27 / Real.sqrt 37 * (((5 - Real.sqrt 37) / 2) ^ n * (-6 + Real.sqrt 37) +
    ((5 + Real.sqrt 37) / 2) ^ n * (6 + Real.sqrt 37))

private theorem R_rec (j : ℕ) : R (j + 2) = 5 * R (j + 1) + 3 * R j := by
  unfold R
  linear_combination (27 / √37 * (((5 - √37) / 2) ^ j * (-6 + √37) + ((5 + √37) / 2) ^ j * (6 + √37)) / 4) * Real.sq_sqrt (show (0:ℝ) ≤ 37 by norm_num)

private theorem closed (m : ℕ) : (a (m + 1) : ℝ) = R (m + 1) := by
  have hne : Real.sqrt 37 ≠ 0 := by positivity
  induction m using Nat.twoStepInduction with
  | zero => rw [a1, R]; field_simp; ring
  | one =>
    rw [a2, R]
    field_simp
    linear_combination (-27 / 2 * √37) * Real.sq_sqrt (show (0:ℝ) ≤ 37 by norm_num)
  | more m h₁ h₂ =>
    rw [R_rec (m + 1), ← h₁, ← h₂]
    exact_mod_cast recA (m + 1)

theorem OMA.solution : type_of% @OMA.S_oeis_a253029.main := by
  refine ⟨gf, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hne : Real.sqrt 37 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  rw [closed m, R, zpow_neg, zpow_natCast, div_pow, div_pow]
  field_simp

