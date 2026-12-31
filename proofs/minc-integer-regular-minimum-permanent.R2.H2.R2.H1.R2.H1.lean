import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2

-- Credit: @qwe75983 with OpenAI Codex
-- Source: the alternating-cycle hint in the R2.H2.R2.H1.R2 reduction by @minimumnz

/- For a pair of permutations, exchange the choices on the alternating
cycle containing row h. If row j is on that cycle too, first reindex
the second product by swapping h and j. This splits their cycle and
permits the other exchange. Both changes of variables are bijective. -/

open Finset Equiv Equiv.Perm

namespace FourMinors

variable {α : Type} [Fintype α] [DecidableEq α]

/- Swapping the two targets splits their cycle. Follow the segment up to
the first visit to j. Its last edge now returns to h. -/
private lemma split_cycle (f : Perm α) (h j : α) (ne : j ≠ h)
    (hc : f.SameCycle h j) : ¬ (swap h j * f).SameCycle h j := by
  classical
  have hit := hc.exists_nat_pow_eq
  let n := Nat.find hit
  have endpt : (f ^ n) h = j := Nat.find_spec hit
  have before (i : ℕ) (hi : i < n) : (f ^ i) h ≠ j := Nat.find_min hit hi
  have pos : 0 < n := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero, one_apply] at endpt
    exact ne endpt.symm
  have track (k : ℕ) : ∃ i < n, ((swap h j * f) ^ k) h = (f ^ i) h := by
    induction k with
    | zero => exact ⟨0,pos,by simp⟩
    | succ k ih =>
      obtain ⟨i,hi,he⟩ := ih
      rw [pow_succ', mul_apply, he, mul_apply]
      have e : f ((f ^ i) h) = (f ^ (i+1)) h := by rw [pow_succ', mul_apply]
      rw [e]
      by_cases last : i + 1 = n
      · exact ⟨0, pos, by simp [last, endpt]⟩
      have lt : i+1 < n := by omega
      have diff : (f ^ (i+1)) h ≠ h := by
        intro e
        apply before (n-(i+1)) (by omega)
        calc
          _ = (f ^ (n-(i+1))) ((f ^ (i+1)) h) := by rw [e]
          _ = (f ^ n) h := by rw [← mul_apply, ← pow_add, Nat.sub_add_cancel lt.le]
          _ = j := endpt
      exact ⟨i+1,lt,swap_apply_of_ne_of_ne diff (before _ lt)⟩
  intro bad
  obtain ⟨k,hk⟩ := bad.exists_nat_pow_eq
  obtain ⟨i,hi,he⟩ := track k
  exact before i hi (he.symm.trans hk)

private def rel (t : Perm α × Perm α) : Perm α := t.2⁻¹ * t.1

omit [Fintype α] [DecidableEq α] in
private lemma edge (t : Perm α × Perm α) (i : α) : t.2 (rel t i) = t.1 i := by
  simp [rel]

open scoped Classical in
private noncomputable def flipAt (h : α) (t : Perm α × Perm α) : Perm α × Perm α :=
  (t.1 * ((rel t)⁻¹).cycleOf h, t.2 * (rel t).cycleOf h)

private lemma inside {t : Perm α × Perm α} {h i : α} (hi : (rel t).SameCycle h i) :
    (flipAt h t).1 i = t.2 i ∧ (flipAt h t).2 i = t.1 i := by
  have hi' : ((rel t)⁻¹).SameCycle h i := sameCycle_inv.mpr hi
  simp only [flipAt, mul_apply, hi.cycleOf_apply, hi'.cycleOf_apply]
  simp [rel]

private lemma outside {t : Perm α × Perm α} {h i : α} (hi : ¬ (rel t).SameCycle h i) :
    (flipAt h t).1 i = t.1 i ∧ (flipAt h t).2 i = t.2 i := by
  have hi' : ¬ ((rel t)⁻¹).SameCycle h i := mt sameCycle_inv.mp hi
  simp only [flipAt, mul_apply, cycleOf_apply_of_not_sameCycle hi,
    cycleOf_apply_of_not_sameCycle hi', and_self]

private lemma orbit_flip (h : α) (t : Perm α × Perm α) (i : α) :
    (rel (flipAt h t)).SameCycle h i ↔ (rel t).SameCycle h i := by
  have eq (k : ℕ) : (rel (flipAt h t) ^ k) h = ((rel t)⁻¹ ^ k) h := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply, mul_apply, ih]
      let j := ((rel t)⁻¹ ^ k) h
      have hj : (rel t).SameCycle h j :=
        sameCycle_inv.mp (sameCycle_pow_right.mpr SameCycle.rfl)
      have hl : (rel t).SameCycle h ((rel t)⁻¹ j) := sameCycle_symm_apply_right.mpr hj
      apply (flipAt h t).2.injective
      change (flipAt h t).2 (rel (flipAt h t) j) = (flipAt h t).2 ((rel t)⁻¹ j)
      rw [edge, (inside hj).1, (inside hl).2]
      simp [rel]
  constructor
  · intro hi
    obtain ⟨k, rfl⟩ := hi.exists_nat_pow_eq
    rw [eq]
    exact sameCycle_inv.mp (sameCycle_pow_right.mpr SameCycle.rfl)
  · intro hi
    obtain ⟨k, rfl⟩ := (sameCycle_inv.mpr hi).exists_nat_pow_eq
    rw [← eq]
    exact sameCycle_pow_right.mpr SameCycle.rfl

private lemma flip_twice (h : α) : Function.Involutive (flipAt h) := by
  intro t
  have val (i : α) :
      (flipAt h (flipAt h t)).1 i = t.1 i ∧ (flipAt h (flipAt h t)).2 i = t.2 i := by
    by_cases hi : (rel t).SameCycle h i
    · obtain ⟨a,b⟩ := inside ((orbit_flip h t i).mpr hi)
      exact ⟨a.trans (inside hi).2, b.trans (inside hi).1⟩
    · obtain ⟨a,b⟩ := outside (mt (orbit_flip h t i).mp hi)
      exact ⟨a.trans (outside hi).1, b.trans (outside hi).2⟩
  exact Prod.ext (Equiv.ext fun i => (val i).1) (Equiv.ext fun i => (val i).2)

private def turn (h j : α) (t : Perm α × Perm α) : Perm α × Perm α :=
  (t.1, t.2 * swap h j)

omit [Fintype α] in
private lemma turn_twice (h j : α) : Function.Involutive (turn h j) := by
  intro t
  simp [turn, mul_assoc]

private def score (A B : Matrix α α ℕ) (s : Perm α) (t : Perm α × Perm α) :=
  ∏ i, A i (t.1 i) * B (s i) (t.2 i)

private lemma score_sum (A B : Matrix α α ℕ) (s : Perm α) :
    ∑ t, score A B s t = A.permanent * B.permanent := by
  rw [← Matrix.permanent_permute_cols s B, ← Matrix.permanent_transpose A,
    ← Matrix.permanent_transpose (B.submatrix s id)]
  simp only [Matrix.permanent, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Fintype.sum_prod_type, score, prod_mul_distrib, sum_mul, mul_sum]
  exact Finset.sum_comm

private lemma score_turn (A B : Matrix α α ℕ) (h j : α) (t : Perm α × Perm α) :
    score A B 1 t = score A B (swap h j) (turn h j t) := by
  simp only [score, prod_mul_distrib, turn, mul_apply, one_apply]
  rw [Equiv.prod_comp (swap h j) (fun i => B i (t.2 i))]

private lemma score_flip (A B U V : Matrix α α ℕ) (s : Perm α)
    {h j : α} {t : Perm α × Perm α} (hc : ¬(rel t).SameCycle h j)
    (atH : A h = V (s h) ∧ B (s h) = U h)
    (atJ : A j = U j ∧ B (s j) = V (s j))
    (rest : ∀ i, i ≠ h → i ≠ j → A i = U i ∧ B (s i) = V (s i) ∧ A i = B (s i)) :
    score A B s t = score U V s (flipAt h t) := by
  apply prod_congr rfl
  intro i _
  by_cases hi : i = h
  · subst i
    obtain ⟨a,b⟩ := inside (SameCycle.refl (rel t) h)
    rw [a,b,atH.1,atH.2,mul_comm]
  by_cases ji : i = j
  · subst i
    rw [(outside hc).1, (outside hc).2, atJ.1, atJ.2]
  obtain ⟨a,b,c⟩ := rest i hi ji
  rw [← a, ← b, c]
  by_cases hmem : (rel t).SameCycle h i
  · rw [(inside hmem).1, (inside hmem).2, mul_comm]
  · rw [(outside hmem).1, (outside hmem).2]

private lemma compare (M : Matrix α α ℕ) (h j : α) (u v : α → ℕ) (ne : j ≠ h) :
    (M.updateRow h u).permanent * (M.updateRow j v).permanent ≤
      M.permanent * ((M.updateRow h u).updateRow j v).permanent +
      (M.updateRow h v).permanent * (M.updateRow j u).permanent := by
  classical
  let a := Function.Involutive.toPerm _ (flip_twice h)
  let b := Function.Involutive.toPerm _ (turn_twice h j)
  let B := (M.updateRow h u).updateRow j v
  let L := score (M.updateRow h u) (M.updateRow j v) 1
  let R := score M B 1
  let S := score (M.updateRow h v) (M.updateRow j u) (swap h j)
  have le : ∀ t, L t ≤ R (a t) + S (a (b t)) := by
    intro t
    by_cases hc : (rel t).SameCycle h j
    · apply le_add_left
      apply le_of_eq
      unfold L
      rw [score_turn _ _ h j]
      have hn : ¬(rel (turn h j t)).SameCycle h j := by
        simpa only [turn, rel, mul_inv_rev, swap_inv, mul_assoc] using split_cycle (rel t) h j ne hc
      apply score_flip _ _ _ _ _ hn
      · simp
      · simp [Matrix.updateRow_ne ne, Matrix.updateRow_ne ne.symm]
      · intro i hi ji
        simp [swap_apply_of_ne_of_ne hi ji, Matrix.updateRow_ne hi, Matrix.updateRow_ne ji]
    · apply le_add_right
      apply le_of_eq
      apply score_flip _ _ _ _ _ hc
      · simp [B, Matrix.updateRow_ne ne.symm]
      · simp [B, Matrix.updateRow_ne ne]
      · intro i hi ji
        simp [B, Matrix.updateRow_ne hi, Matrix.updateRow_ne ji]
  have bound := Finset.sum_le_sum (s := univ) (fun t _ => le t)
  rw [sum_add_distrib, Equiv.sum_comp a R, Equiv.sum_comp b (fun t => S (a t)), Equiv.sum_comp a S] at bound
  simpa only [L, R, S, B, score_sum] using bound

private lemma both (M : Matrix α α ℕ) (h j : α) (u v : α → ℕ) (ne : j ≠ h) :
    (M.updateRow h v).permanent * (M.updateRow j u).permanent ≤
      M.permanent * ((M.updateRow h u).updateRow j v).permanent +
      (M.updateRow j v).permanent * (M.updateRow h u).permanent := by
  have eq : ((M.updateRow h u).updateRow j v).submatrix (swap h j) id =
      (M.updateRow h v).updateRow j u := by
    ext i k
    by_cases hi : i = h
    · subst i
      simp [Matrix.updateRow_ne ne.symm]
    by_cases ji : i = j
    · subst i
      simp [Matrix.updateRow_ne ne.symm]
    simp [swap_apply_of_ne_of_ne hi ji, Matrix.updateRow_ne hi, Matrix.updateRow_ne ji]
  have bound := compare M h j v u ne
  rw [← eq, Matrix.permanent_permute_cols, mul_comm (M.updateRow h u).permanent] at bound
  exact bound

end FourMinors

theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2.H1 := by
  intro n M h x j y ne unitAt co F
  refine ⟨FourMinors.both M h j (unitAt x) (unitAt y) ne, ?_⟩
  have bound := FourMinors.compare M h j (unitAt x) (unitAt y) ne
  rw [mul_comm (M.updateRow h (unitAt y)).permanent] at bound
  exact bound
