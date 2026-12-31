import OMAStatements.S_oeis_a235880

/-! The row-transfer counting framework is from @jleguina, PR #29537. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/oeis-a235882.lean (row transfer and palette counts)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/53687102d008eb8f2daece0879e575511c801475/proofs/oeis-a235879.lean (edge characterization)

open OMA.S_oeis_a235880 PowerSeries Finset

abbrev Row := Fin 5 → Fin 3

instance : DecidableRel BlockOK := fun u v => by unfold BlockOK Med4; infer_instance

def valid {n : ℕ} (x : Fin (n+1) → Row) := ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)
instance {n : ℕ} : DecidablePred (@valid n) := fun x => by unfold valid; infer_instance

def ways (n : ℕ) (r : Row) := ∑ y : Fin n → Row, if valid (Fin.cons r y) then 1 else 0

lemma valid_cons {n : ℕ} (r : Row) (g : Fin (n+1) → Row) :
    valid (Fin.cons r g) ↔ BlockOK r (g 0) ∧ valid g := by
  rw [valid,Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_zero,Fin.cons_succ]
  rfl

lemma count (n : ℕ) : a n = ∑ r : Row, ways n r := by
  rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,
    ← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type]
  rfl

lemma ways_zero (r : Row) : ways 0 r = 1 := by
  simp [ways, valid]

lemma ways_succ (n : ℕ) (r : Row) :
    ways (n + 1) r = ∑ s : Row, if BlockOK r s then ways n s else 0 := by
  unfold ways
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  change (∑ y : Fin n → Row, if valid (Fin.cons r (Fin.cons s y)) then 1 else 0) = _
  simp only [valid_cons, Fin.cons_zero]
  by_cases hr : BlockOK r s <;> simp [hr]

def edge (x y : Fin 3) : Finset (Fin 3) := if x = y then ∅ else {x,y}

lemma block_iff : ∀ p q r s, Med4 p q r s ↔ edge p r = edge q s := by
  unfold Med4; decide +kernel

lemma follows_iff (r s : Row) : BlockOK r s ↔
    ∀ j, edge (r j) (s j) = edge (r 0) (s 0) := by
  constructor
  · intro h j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact ((block_iff _ _ _ _).1 (h i)).symm.trans ih
  · intro h j
    exact (block_iff _ _ _ _).2 ((h _).trans (h _).symm)

-- A successor exchanges two colors everywhere or leaves the row fixed.
-- Group rows by whether they contain one, two or more than two colors.
def allowed (r : Row) := univ.filter fun t => ∀ j, t = r 0 ∨ r j = r 0 ∨ r j = t
def exchange (r : Row) (t : Fin 3) := Equiv.swap (r 0) t ∘ r
def tag (r : Row) : Fin 3 :=
  if (univ.image r).card = 1 then 0 else if (univ.image r).card = 2 then 1 else 2
def choices : Fin 3 → ℕ := ![3,2,1]

lemma successors (r : Row) :
    univ.filter (BlockOK r) = (allowed r).image (exchange r) := by
  have e : ∀ x y p t : Fin 3, edge x y = edge p t ↔
      (t = p ∨ x = p ∨ x = t) ∧ Equiv.swap p t x = y := by decide
  ext s
  simp only [mem_filter,mem_univ,true_and,follows_iff,e,mem_image,allowed,forall_and]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨s 0,h,funext g⟩
  · rintro ⟨t,h,rfl⟩
    simpa [exchange] using h

lemma ways_eq (n : ℕ) (r : Row) : ways n r = choices (tag r) ^ n := by
  induction n generalizing r with
  | zero => simp [ways_zero]
  | succ n ih =>
    have size : ∀ r : Row, (allowed r).card = choices (tag r) := by decide +kernel
    rw [ways_succ, ← sum_filter, successors, sum_image]
    · have h (t) : tag (exchange r t) = tag r := by
        unfold tag exchange
        rw [← image_image,card_image_of_injective _ (Equiv.swap _ _).injective]
      simp only [ih,h,sum_const,smul_eq_mul,size,pow_succ']
    · intro t _ u _ h
      simpa [exchange] using congrFun h 0

lemma formula (n : ℕ) : a n = 150 + 90 * 2 ^ n + 3 * 3 ^ n := by
  have freq : ∀ i : Fin 3, (univ.filter fun r => tag r = i).card =
      ![3,90,150] i := by decide +kernel
  rw [count]
  simp only [ways_eq]
  rw [← sum_fiberwise_of_maps_to' (g := tag) (t := univ) (fun _ _ => mem_univ _)
    (fun i => choices i ^ n)]
  simp only [sum_const,smul_eq_mul,freq]
  norm_num [Fin.sum_univ_succ,choices]
  ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a235880.main := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
    norm_num [formula,Nat.add_sub_assoc,pow_add]
    ring
  · let D : ℚ⟦X⟧ := ((1-X)*(1-2*X)*(1-3*X))
    have h : constantCoeff D ≠ 0 := by simp [D]
    apply mul_right_cancel₀ (show D ≠ 0 from fun e => h (by rw [e,map_zero]))
    unfold G
    rw [mul_assoc,PowerSeries.inv_mul_cancel D h,mul_one]
    unfold D
    ring_nf
    ext (_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,formula,pow_add] <;>
      norm_num; ring
  · intro n _
    rw [formula]
    simp only [pow_add]
    ring
