import OMAStatements.S_oeis_a249845

-- Credit: @yongukpark
-- Adapted from the pattern decomposition in the previous proof.
-- Pascal's identity gives the finite differences directly.
open OMA.S_oeis_a249845 PowerSeries Finset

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

lemma hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin 5 → Fin m),
    good (fun i => e₁ (g i)) ↔ good (fun i => e₂ (g i)) := by
  intro m e₁ e₂ g
  simp only [good, someSplit, splitAt, ← e₁.monotone.map_max, ← e₂.monotone.map_max,
    OrderEmbedding.le_iff_le, EmbeddingLike.apply_eq_iff_eq]

def one (j : Fin 5) := ∑ g : Fin 4 → Fin 5,
  let x : Fin 5 → Fin 5 := Fin.cons j g
  if Function.Surjective x ∧ good (fun i => (x i : ℕ)) then (1 : ℕ) else 0

lemma last : pc good 5 = 120 := by
  rw [pc,card_filter,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
  change (∑ j, one j) = _
  have e (j : Fin 5) : one j = 24 := by fin_cases j <;> decide +kernel
  simp [e]

lemma vals : pc good 0 = 0 ∧ pc good 1 = 0 ∧ pc good 2 = 10 ∧ pc good 3 = 80 ∧ pc good 4 = 180 ∧ pc good 5 = 120 := by rw [last]; decide +kernel

lemma form (n : ℕ) : a n = (n+1).choose 2*10 + (n+1).choose 3*80 + (n+1).choose 4*180 + (n+1).choose 5*120 := by
  obtain ⟨p0,p1,p2,p3,p4,p5⟩ := vals
  rw [a,count_eq hP]
  simp only [sum_range_succ,sum_range_zero,p0,p1,p2,p3,p4,p5,zero_add,mul_zero,add_zero]

set_option maxHeartbeats 1500000 in
lemma rel (k : ℕ) : (a (k+7) : ℤ) = 6 * a (k+6) - 15 * a (k+5) + 20 * a (k+4) - 15 * a (k+3) + 6 * a (k+2) - a (k+1) := by
  simp only [form,Nat.choose_succ_succ',Nat.choose_zero_right]
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a249845.main := by
  constructor
  · intro n h
    obtain ⟨k,rfl⟩ : ∃ k, n = k+7 := ⟨n-7,by omega⟩
    exact rel k
  · ring_nf
    ext (_|_|_|_|_|_|_|k) <;> simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_mul_C,coeff_C_mul,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_mk] <;> simp
    rotate_right
    · linear_combination rel k
    all_goals norm_num [form,Nat.choose]
