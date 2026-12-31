import OMAStatements.S_oeis_a271035

-- Adapted from the pattern decomposition in the previous proof.
-- Pascal's identity gives the finite differences directly.
open OMA.S_oeis_a271035 PowerSeries Finset

section Patterns

variable {k : ℕ} (P : (Fin k → ℕ) → Prop) [DecidablePred P]

/-- The number of surjective patterns g : Fin k → Fin j with the property. -/
def pc (j : ℕ) : ℕ :=
  (univ.filter (fun g : Fin k → Fin j => Function.Surjective g ∧ P (fun i => (g i : ℕ)))).card

variable {P}

open Function in
/-- The arrays with image S correspond to the surjective patterns onto Fin S.card. -/
theorem fiber_card (hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin k → Fin m),
      P (fun i => e₁ (g i)) ↔ P (fun i => e₂ (g i)))
    {n : ℕ} (S : Finset (Fin (n + 1))) :
    ((univ.filter (fun x : Fin k → Fin (n + 1) => P (fun i => (x i : ℕ)))).filter
      (fun x => univ.image x = S)).card = pc P S.card := by
  classical
  let e := S.orderEmbOfFin rfl
  have image_iff (g : Fin k → Fin S.card) : univ.image (e ∘ g) = S ↔ Surjective g := by
    rw [← image_image]
    constructor
    · intro h j
      have himg := (image_inj e.injective).mp (h.trans (image_orderEmbOfFin_univ S rfl).symm)
      obtain ⟨i, _, hi⟩ := mem_image.mp (himg ▸ (mem_univ j))
      exact ⟨i, hi⟩
    · intro hg
      rw [image_univ_of_surjective hg]
      exact image_orderEmbOfFin_univ S rfl
  have pat (g : Fin k → Fin S.card) :
      P (fun i => ((e (g i)) : ℕ)) ↔ P (fun i => (g i : ℕ)) :=
    hP _ (e.trans (Fin.valOrderEmb _)) (Fin.valOrderEmb _) g
  symm
  unfold pc
  refine card_bij (fun g _ => e ∘ g) ?_ ?_ ?_
  · simpa only [mem_filter, mem_univ, true_and, image_iff, comp_apply, pat] using
      fun _ h => h.symm
  · intro g _ g' _ h
    exact funext fun i => e.injective (congrFun h i)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    let g (i : Fin k) := (S.orderIsoOfFin rfl).symm ⟨x i, hx.2 ▸ mem_image_of_mem x (mem_univ i)⟩
    have hg : e ∘ g = x := by
      funext i
      simp [e, g, ← coe_orderIsoOfFin_apply]
    refine ⟨g, ?_, hg⟩
    simp only [mem_filter, mem_univ, true_and, ← image_iff, ← pat]
    exact ⟨hg ▸ hx.2, by simpa [← hg, Function.comp_def] using hx.1⟩

/-- The count of arrays as a sum over pattern sizes. -/
theorem count_eq (hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin k → Fin m),
      P (fun i => e₁ (g i)) ↔ P (fun i => e₂ (g i))) (n : ℕ) :
    (univ.filter (fun x : Fin k → Fin (n + 1) => P (fun i => (x i : ℕ)))).card =
      ∑ j ∈ range (k + 1), (n + 1).choose j * pc P j := by
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin k → Fin (n + 1) => univ.image x)
    (t := univ) (by intro x _; simp)]
  refine (sum_congr rfl (fun S _ => fiber_card hP S)).trans ?_
  rw [← powerset_univ, sum_powerset_apply_card (f := pc P)]
  simp only [card_univ, Fintype.card_fin, smul_eq_mul]
  have hz : ∀ j, k < j → pc P j = 0 := by
    intro j hj
    unfold pc
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro g - ⟨hs, -⟩
    have := Fintype.card_le_of_surjective g hs
    simp only [Fintype.card_fin] at this
    omega
  rcases le_total (n+1) k with h|h
  · refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega),zero_mul]
  · symm
    refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_
    rw [mem_range] at hj
    rw [hz j (by omega),mul_zero]
end Patterns

def P (y : Fin 6 → ℕ) : Prop := (nbrs.filter (fun p => y p.1 < y p.2)).length = 1

instance instP : DecidablePred P := fun y => by unfold P; infer_instance

lemma hP : ∀ (m : ℕ) (e f : Fin m ↪o ℕ) (g : Fin 6 → Fin m),
    P (fun i => e (g i)) ↔ P (fun i => f (g i)) := by
  intro m e f g
  simp only [P,OrderEmbedding.lt_iff_lt]

/-- The pairs among the top two rows (cells 0, 1, 2) with the element below its neighbor. -/
def cA (x0 x1 x2 : ℕ) : ℕ :=
  (if x1 < x0 then 1 else 0) + (if x2 < x1 then 1 else 0) + (if x2 < x0 then 1 else 0)

/-- The pairs that involve the bottom row (cells 3, 4, 5). -/
def cB (x1 x2 x3 x4 x5 : ℕ) : ℕ :=
  (if x3 < x1 then 1 else 0) + (if x4 < x3 then 1 else 0) + (if x4 < x1 then 1 else 0) +
    (if x4 < x2 then 1 else 0) + (if x5 < x4 then 1 else 0) + (if x5 < x2 then 1 else 0)

lemma P_count (y : Fin 6 → ℕ) :
    P y ↔ cA (y 0) (y 1) (y 2) + cB (y 1) (y 2) (y 3) (y 4) (y 5) = 1 := by
  unfold P cA cB nbrs
  rw [← List.countP_eq_length_filter]
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  omega

/-- Top-part weights. -/
def wa0 (x0 x1 x2 : ℕ) : ℕ := if cA x0 x1 x2 = 0 then 1 else 0
/-- Top-part weights. -/
def wa1 (x0 x1 x2 : ℕ) : ℕ := if cA x0 x1 x2 = 1 then 1 else 0
/-- Bottom-part weights. -/
def wb0 (x1 x2 x3 x4 x5 : ℕ) : ℕ := if cB x1 x2 x3 x4 x5 = 0 then 1 else 0
/-- Bottom-part weights. -/
def wb1 (x1 x2 x3 x4 x5 : ℕ) : ℕ := if cB x1 x2 x3 x4 x5 = 1 then 1 else 0

lemma ind_P (y : Fin 6 → ℕ) : (if P y then 1 else 0) =
    wa0 (y 0) (y 1) (y 2) * wb1 (y 1) (y 2) (y 3) (y 4) (y 5) +
      wa1 (y 0) (y 1) (y 2) * wb0 (y 1) (y 2) (y 3) (y 4) (y 5) := by
  have hc := P_count y
  unfold wa0 wa1 wb0 wb1
  generalize cA (y 0) (y 1) (y 2) = A at hc ⊢
  generalize cB (y 1) (y 2) (y 3) (y 4) (y 5) = B at hc ⊢
  by_cases h : P y
  · rw [if_pos h]
    have h1 := hc.mp h
    split_ifs <;> omega
  · rw [if_neg h]
    have h1 : ¬ (A + B = 1) := fun h2 => h (hc.mpr h2)
    split_ifs <;> omega

/-- The tuple view of an array of six cells. -/
def tup (q : ℕ) : Fin q × Fin q × Fin q × Fin q × Fin q × Fin q ≃ (Fin 6 → Fin q) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3, x 4, x 5)
  left_inv p := rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

/-- Summing a weight that factors through the middle row (cells 1, 2): the top cell and the
bottom row are then summed independently. -/
lemma sum_split (q : ℕ) (fa : ℕ → ℕ → ℕ → ℕ) (fb : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ x : Fin 6 → Fin q, fa (x 0) (x 1) (x 2) * fb (x 1) (x 2) (x 3) (x 4) (x 5) =
      ∑ u : Fin q, ∑ v : Fin q, (∑ w : Fin q, fa w u v) *
        ∑ p : Fin q × Fin q × Fin q, fb u v p.1 p.2.1 p.2.2 := by
  rw [← (tup q).sum_comp]
  simp only [Fintype.sum_prod_type]
  show ∑ a0 : Fin q, ∑ a1 : Fin q, ∑ a2 : Fin q, ∑ a3 : Fin q, ∑ a4 : Fin q, ∑ a5 : Fin q,
      fa a0 a1 a2 * fb a1 a2 a3 a4 a5 = _
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_mul]
  refine sum_congr rfl (fun w _ => ?_)
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun t _ => ?_)
  rw [Finset.mul_sum]

/-- The count over Fin q. -/
def bc (q : ℕ) : ℕ := ((univ : Finset (Fin 6 → Fin q)).filter (fun x => P (fun i => (x i : ℕ)))).card

lemma b_split (q : ℕ) : bc q =
    (∑ u : Fin q, ∑ v : Fin q, (∑ w : Fin q, wa0 w u v) *
        ∑ p : Fin q × Fin q × Fin q, wb1 u v p.1 p.2.1 p.2.2) +
      (∑ u : Fin q, ∑ v : Fin q, (∑ w : Fin q, wa1 w u v) *
        ∑ p : Fin q × Fin q × Fin q, wb0 u v p.1 p.2.1 p.2.2) := by
  rw [bc, card_filter]
  simp only [ind_P, Finset.sum_add_distrib]
  rw [sum_split q wa0 wb1, sum_split q wa1 wb0]

def bt : Fin 6 → ℕ := ![0,10,72,294,896,2268]

lemma bv (j : Fin 6) : a j = bt j := by
  change bc (j.val+1) = _
  rw [b_split]
  fin_cases j <;> decide +kernel


lemma form (n) : a n = ∑ j ∈ range 7, (n+1).choose j * pc P j := count_eq hP n

set_option maxHeartbeats 2200000 in
lemma samples (p u : ℕ → ℕ) (p0 : p 0 = 0)
    (exp : ∀ n, u n = ∑ j ∈ range 7, (n+1).choose j * p j)
    (h : ∀ i : Fin 6, u i = bt i) : u 1 = 10 ∧ u 2 = 72 ∧ u 3 = 294 ∧ u 4 = 896 ∧ u 5 = 2268 ∧ u 6 = 5040 ∧ u 7 = 10164 := by
  have h0 : u 0 = 0 := h 0
  have h1 : u 1 = 10 := h 1
  have h2 : u 2 = 72 := h 2
  have h3 : u 3 = 294 := h 3
  have h4 : u 4 = 896 := h 4
  have h5 : u 5 = 2268 := h 5
  simp only [exp,sum_range_succ,sum_range_zero] at h0 h1 h2 h3 h4 h5 ⊢
  norm_num [Nat.choose] at h0 h1 h2 h3 h4 h5 ⊢
  omega

set_option maxHeartbeats 4200000 in
lemma rel (k : ℕ) : (a (k+8) : ℤ) = 7*a (k+7) - 21*a (k+6) + 35*a (k+5) - 35*a (k+4) + 21*a (k+3) - 7*a (k+2) + a (k+1) := by
  simp only [form,sum_range_succ,sum_range_zero,Nat.choose_succ_succ,Nat.choose_zero_right]
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a271035.main := by
  constructor; swap
  · intro n h
    obtain ⟨k,rfl⟩ : ∃ k, n = k+8 := ⟨n-8,by omega⟩
    exact rel k
  · obtain ⟨v1,v2,v3,v4,v5,v6,v7⟩ := samples (pc P) a (by decide +kernel) form bv
    ring_nf
    ext (_|_|_|_|_|_|_|_|k) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3,v4,v5,v6,v7] <;> try norm_num
    have h := congrArg (Int.cast : ℤ → ℚ) (rel k)
    push_cast at h
    linear_combination h
