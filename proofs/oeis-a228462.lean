import OMAStatements.S_oeis_a228462

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d7b7f485cf0b725ef6cbcabfb7b3f26f43e2b8fe/proofs/oeis-a228462.lean (via LTS Wiki)
-- Adapted from the pattern decomposition in the previous proof.
-- Pascal's identity gives the finite differences directly.
open OMA.S_oeis_a228462 PowerSeries Finset

/-- The largest array whose maxima of three adjacent elements are at most Y: entry j is the
minimum of the Y i over the windows i that contain j. -/
def XS (Y : Fin 5 → ℕ) : Fin 7 → ℕ := ![Y 0, min (Y 0) (Y 1), min (Y 0) (min (Y 1) (Y 2)), min (Y 1) (min (Y 2) (Y 3)), min (Y 2) (min (Y 3) (Y 4)), min (Y 3) (Y 4), Y 4]

def good (y : Fin 5 → ℕ) : Prop :=
  let x := XS y
  max (x 0) (max (x 1) (x 2)) = y 0 ∧ max (x 1) (max (x 2) (x 3)) = y 1 ∧
  max (x 2) (max (x 3) (x 4)) = y 2 ∧ max (x 3) (max (x 4) (x 5)) = y 3 ∧
  max (x 4) (max (x 5) (x 6)) = y 4

instance : DecidablePred good := fun x => by unfold good; infer_instance

set_option maxHeartbeats 1200000 in
lemma core (x0 x1 x2 x3 x4 x5 x6 : ℕ) :
    good ![max x0 (max x1 x2),max x1 (max x2 x3),max x2 (max x3 x4),max x3 (max x4 x5),max x4 (max x5 x6)] := by
  simp [good,XS]
  repeat' apply And.intro
  all_goals omega

lemma XS_lt {N : ℕ} (Y : Fin 5 → ℕ) (h : ∀ i, Y i < N) (j : Fin 7) : XS Y j < N := by
  have := h 0
  fin_cases j <;> simp [XS, h]

/-- y is a maxima array iff it satisfies `good`. -/
lemma mem_iff {n : ℕ} (y : Fin 5 → Fin (n + 1)) :
    (∃ x : Fin 7 → Fin (n + 1), maxima x = y) ↔ good (fun i => (y i : ℕ)) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact core (x 0 : ℕ) (x 1 : ℕ) (x 2 : ℕ) (x 3 : ℕ) (x 4 : ℕ) (x 5 : ℕ) (x 6 : ℕ)
  · intro hg
    refine ⟨fun j => ⟨XS (fun i => (y i : ℕ)) j, XS_lt _ (fun i => (y i).isLt) j⟩, ?_⟩
    funext i
    apply Fin.ext
    fin_cases i
    · exact hg.1
    · exact hg.2.1
    · exact hg.2.2.1
    · exact hg.2.2.2.1
    · exact hg.2.2.2.2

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
  simp [good,XS]
  simp only [← e₁.monotone.map_max, ← e₁.monotone.map_min, ← e₂.monotone.map_max,
    ← e₂.monotone.map_min, EmbeddingLike.apply_eq_iff_eq]

set_option maxHeartbeats 4000000 in
lemma pcv : pc good 0 = 0 ∧ pc good 1 = 1 ∧ pc good 2 = 15 ∧ pc good 3 = 43 ∧ pc good 4 = 44 ∧ pc good 5 = 16 :=
  by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

lemma form (n : ℕ) : a n = (n+1).choose 1*1 + (n+1).choose 2*15 + (n+1).choose 3*43 + (n+1).choose 4*44 + (n+1).choose 5*16 := by
  obtain ⟨p0,p1,p2,p3,p4,p5⟩ := pcv
  rw [a,filter_congr (fun y _ => mem_iff y),count_eq hP]
  simp only [sum_range_succ,sum_range_zero,p0,p1,p2,p3,p4,p5,zero_add,mul_zero,add_zero]

set_option maxHeartbeats 1500000 in
lemma rel (k : ℕ) : (a (k+7) : ℤ) = 6 * a (k+6) - 15 * a (k+5) + 20 * a (k+4) - 15 * a (k+3) + 6 * a (k+2) - a (k+1) := by
  simp only [form,Nat.choose_succ_succ',Nat.choose_zero_right]
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228462.main := by
  constructor
  · intro n h
    obtain ⟨k,rfl⟩ : ∃ k, n = k+7 := ⟨n-7,by omega⟩
    exact rel k
  · ring_nf
    ext (_|_|_|_|_|_|_|k) <;> simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_mul_C,coeff_C_mul,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_mk] <;> simp
    rotate_right
    · linear_combination rel k
    all_goals norm_num [form,Nat.choose]
