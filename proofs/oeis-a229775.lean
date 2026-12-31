import OMAStatements.S_oeis_a229775

-- Adapted from the pattern decomposition in the previous proof.
-- Pascal's identity gives the finite differences directly.
open OMA.S_oeis_a229775 PowerSeries Finset

/-- Comparing two consecutive rows via the first column. Once
    they differ there, the remaining lower bound becomes (0,0). -/
def pair (b c e f : ℕ) := b < e ∨ b = e ∧ c ≤ f
instance (b c e f : ℕ) : Decidable (pair b c e f) := by unfold pair; infer_instance

lemma row (a b c d e f : ℕ) :
    lexLE a b c d e f ↔ a ≤ d ∧ pair (if a=d then b else 0) (if a=d then c else 0) e f := by
  unfold lexLE pair
  split <;> omega

lemma col (a b c d e f : ℕ) :
    lexLE a b c d e f ↔ a ≤ d ∧ (a=d → b ≤ e) ∧ (a=d ∧ b=e → c ≤ f) := by
  unfold lexLE
  omega

def S : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => S n f + f n

lemma S_eq (n : ℕ) (f : ℕ → ℕ) : S n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => rfl
  | succ n ih => rw [S,ih,sum_range_succ]

def keep (p : Bool) (f : Bool → ℕ) := match p with
  | true => f true
  | false => f false

def bounds (p : Bool) (x y : ℕ) (f : ℕ → ℕ → ℕ) := match p with
  | true => f x y
  | false => f 0 0

lemma keep_eq (p : Bool) (f : Bool → ℕ) : keep p f = f p := by cases p <;> rfl
lemma bounds_eq (p : Bool) (x y : ℕ) (f : ℕ → ℕ → ℕ) :
    bounds p x y f = f (if p then x else 0) (if p then y else 0) := by cases p <;> rfl

/-- Only columns tied on earlier rows constrain later rows. -/
def lastTwo (N g e f : ℕ) (p q : Bool) : ℕ :=
  S N fun h => S N fun i =>
    if pair e f h i ∧ (p → h ≤ g) ∧ (q → i ≤ h) then 1 else 0

def lastRow (N d e f : ℕ) (p q : Bool) : ℕ :=
  S N fun g => if d ≤ g then
    bounds (decide (d=g)) e f fun r s => lastTwo N g r s p q else 0

def middle (N d b c : ℕ) (p q : Bool) : ℕ :=
  S N fun e => S N fun f =>
    if pair b c e f ∧ (p → e ≤ d) ∧ (q → f ≤ e) then
      keep (p && decide (d=e)) fun u => keep (q && decide (e=f)) fun v => lastRow N d e f u v else 0

def total (N : ℕ) : ℕ :=
  S N fun a => S N fun b => S N fun c => S N fun d =>
    if b ≤ a ∧ c ≤ b ∧ a ≤ d then
      bounds (decide (a=d)) b c fun r s =>
        keep (decide (a=b)) fun p => keep (decide (b=c)) fun q => middle N d r s p q else 0

set_option maxHeartbeats 1800000 in
lemma total_eq (n : ℕ) : a n = total (n+1) := by
  have r (P : Prop) [Decidable P] (f : Fin (n+1) → ℕ) :
      (if P then ∑ i, f i else 0) = ∑ i, if P then f i else 0 := by
    by_cases h : P <;> simp [h]
  rw [a,card_filter,total]
  simp only [S_eq,middle,lastRow,lastTwo,keep_eq,bounds_eq,decide_eq_true_eq,r]
  iterate 9
    rw [← (Fin.consEquiv fun _ => Fin (n+1)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun _ _ => ?_
  simp only [Fintype.sum_unique,← ite_and]
  rename_i a _ b _ c _ d _ e _ f _ g _ h _ i _
  refine if_congr ?_ rfl rfl
  change good ![a.val,b.val,c.val,d.val,e.val,f.val,g.val,h.val,i.val] ↔ _
  simp only [good,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  rw [row,row,col,col]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  simp only [eq_comm (a:=b.val) (b:=a.val),eq_comm (a:=c.val) (b:=b.val),eq_comm (a:=e.val) (b:=d.val),eq_comm (a:=f.val) (b:=e.val)]
  tauto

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

lemma hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin 9 → Fin m),
    good (fun i => e₁ (g i)) ↔ good (fun i => e₂ (g i)) := by
  intro m e₁ e₂ g
  simp only [good, lexLE, OrderEmbedding.lt_iff_lt, OrderEmbedding.le_iff_le,
    EmbeddingLike.apply_eq_iff_eq]

def bt : Fin 9 → ℕ := ![1,20,322,3232,21331,103222,397460,1287672,3647349]

set_option maxHeartbeats 2500000 in
lemma bv (i : Fin 9) : a i = bt i := by
  rw [total_eq]
  fin_cases i <;> decide +kernel


lemma form (n) : a n = ∑ j ∈ range 10, (n+1).choose j * pc good j := count_eq hP n

set_option maxHeartbeats 2200000 in
lemma samples (p u : ℕ → ℕ) (p0 : p 0 = 0)
    (exp : ∀ n, u n = ∑ j ∈ range 10, (n+1).choose j * p j)
    (h : ∀ i : Fin 9, u i = bt i) : u 1 = 20 ∧ u 2 = 322 ∧ u 3 = 3232 ∧ u 4 = 21331 ∧ u 5 = 103222 ∧ u 6 = 397460 ∧ u 7 = 1287672 ∧ u 8 = 3647349 ∧ u 9 = 9281272 ∧ u 10 = 21642038 := by
  have h0 : u 0 = 1 := h 0
  have h1 : u 1 = 20 := h 1
  have h2 : u 2 = 322 := h 2
  have h3 : u 3 = 3232 := h 3
  have h4 : u 4 = 21331 := h 4
  have h5 : u 5 = 103222 := h 5
  have h6 : u 6 = 397460 := h 6
  have h7 : u 7 = 1287672 := h 7
  have h8 : u 8 = 3647349 := h 8
  simp only [exp,sum_range_succ,sum_range_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  norm_num [Nat.choose] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  omega

set_option maxHeartbeats 4200000 in
lemma rel (k : ℕ) : (a (k+11) : ℤ) = 10*a (k+10) - 45*a (k+9) + 120*a (k+8) - 210*a (k+7) + 252*a (k+6) - 210*a (k+5) + 120*a (k+4) - 45*a (k+3) + 10*a (k+2) - a (k+1) := by
  simp only [form,sum_range_succ,sum_range_zero,Nat.choose_succ_succ,Nat.choose_zero_right]
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229775.main := by
  constructor
  · intro n h
    obtain ⟨k,rfl⟩ : ∃ k, n = k+11 := ⟨n-11,by omega⟩
    exact rel k
  · obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := samples (pc good) a (by decide +kernel) form bv
    ring_nf
    ext (_|_|_|_|_|_|_|_|_|_|_|k) <;>
      simp [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10] <;> try norm_num
    linear_combination rel k
