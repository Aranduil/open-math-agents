import OMAStatements.S_oeis_a200888

open OMA.S_oeis_a200888 Finset PowerSeries

private def good {m : ℕ} (x : Fin 5 → Fin m) :=
  ¬ (x 1>x 0 ∧ x 1>x 2) ∧ ¬ (x 2>x 1 ∧ x 2>x 3) ∧ ¬ (x 3>x 2 ∧ x 3>x 4)
private instance {m : ℕ} : DecidablePred (@good m) := fun _ => by unfold good;infer_instance

private def b (m : ℕ) := #{x : Fin 5 → Fin m | good x}
private def ranks (j : ℕ) := #{x : Fin 5 → Fin j | good x ∧ Function.Surjective x}

-- Sorting the image gives a unique surjective word on its ranks.
private lemma byImage (m : ℕ) (s : Finset (Fin m)) :
    #{x ∈ {x : Fin 5 → Fin m | good x} | univ.image x = s} = ranks #s := by
  let e := s.orderIsoOfFin rfl
  let f : Fin #s → Fin m := fun i => e i
  have hf : StrictMono f := fun _ _ h => e.strictMono h
  symm
  refine card_bij (fun x _ => f ∘ x) ?_ (fun x _ y _ h => funext fun i =>
    hf.injective (congrFun h i)) ?_
  · intro x hx
    simp only [mem_filter,mem_univ,true_and,good,Function.comp_apply,hf.lt_iff_lt,gt_iff_lt] at hx ⊢
    refine ⟨hx.1,?_⟩
    ext y
    simp only [mem_image,mem_univ,true_and]
    refine ⟨by rintro ⟨i,rfl⟩; exact (e (x i)).property, fun h => ?_⟩
    obtain ⟨i,hi⟩ := hx.2 (e.symm ⟨y,h⟩)
    exact ⟨i,by simp [f,hi]⟩
  intro x hx
  simp only [mem_filter,mem_univ,true_and] at hx
  let g (i) : s := ⟨x i, hx.2 ▸ mem_image_of_mem x (mem_univ i)⟩
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨i,_,h⟩ := mem_image.mp (hx.2.symm ▸ y.property : y.val ∈ univ.image x)
    exact ⟨i,Subtype.ext h⟩
  have h : f ∘ (e.symm ∘ g) = x := by ext i; simp [f,g]
  refine ⟨_,mem_filter.mpr ⟨mem_univ _,?_,e.symm.surjective.comp sur⟩,h⟩
  have h' : good (f ∘ (e.symm ∘ g)) := h.symm ▸ hx.1
  simpa only [good,Function.comp_apply,gt_iff_lt,hf.lt_iff_lt] using h'

private lemma decomp (m : ℕ) : b m = ∑ j ∈ range 6, m.choose j * ranks j := by
  let T : Finset (Finset (Fin m)) := {s : Finset (Fin m) | #s < 6}
  have h : ∀ s ∈ T, #s ∈ range 6 := fun s hs => by simpa [T] using hs
  rw [b,card_eq_sum_card_fiberwise (t:=T) (f:=fun x => univ.image x)]
  · simp_rw [byImage]
    rw [← sum_fiberwise_of_maps_to h (fun s => ranks #s)]
    refine sum_congr rfl fun j hj => ?_
    have e : {s ∈ T | #s = j} = powersetCard j univ := by
      ext s
      simp [T]
      grind
    rw [sum_congr rfl (g:=fun _ => ranks j) (fun s hs => congrArg ranks (mem_filter.mp hs).2),
      sum_const,smul_eq_mul,e,card_powersetCard,card_univ,Fintype.card_fin]
  intro x _
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt card_image_le (by simp)⟩

open fwdDiff Function
private lemma vanish (u : ℕ) : Δ_[1] ^[6] (fun n => (b n:ℤ)) u=0 := by
  have eq : (fun n => (b n:ℤ))=∑ j ∈ range 6,
      (ranks j:ℤ) • (fun n => (n.choose j:ℤ)) := by
    funext n
    rw [decomp,Nat.cast_sum,Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [Nat.cast_mul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [eq,fwdDiff_iter_finsetSum,Finset.sum_apply]
  refine sum_eq_zero fun j hj => ?_
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (mem_range.mp hj)
  rw [fwdDiff_iter_const_smul,show 6=k+1+j by omega,iterate_add_apply,
    show Δ_[1] ^[j] (fun n => (n.choose j:ℤ))=(fun _ => 1) by
      simpa using fwdDiff_iter_choose 0 j,iterate_succ_apply,fwdDiff_const]
  simp [fwdDiff_iter_eq_sum_shift]


private def W {m : ℕ} : ℕ → Fin m → Fin m → ℕ
  | 0,_,_ => 1
  | n+1,x,y => ∑ z, if ¬(y>x ∧ y>z) then W n y z else 0

private lemma countW (m : ℕ) : b m = ∑ x : Fin m,∑ y,W 3 x y := by
  have step {n : ℕ} (f : (Fin (n+1) → Fin m) → ℕ) :
      ∑ x,f x=∑ i,∑ w,f (Fin.cons i w) := by
    rw [← (Fin.consEquiv (fun _ => Fin m)).sum_comp,Fintype.sum_prod_type]
    rfl
  rw [b,card_filter]
  simp only [step,Fintype.sum_unique,good,W]
  have e (P : Prop) [Decidable P] (g : Fin m → ℕ) :
      (if P then ∑ i,g i else 0)=∑ i,if P then g i else 0 := by by_cases h : P <;> simp [h]
  simp only [e,ite_and]
  rfl

private lemma fromB (n : ℕ) : a n=b (n+1) := rfl
private lemma recA : ∀ n : ℕ, 6 < n → (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) -
      15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+7 := ⟨n-7,by omega⟩
  have z := vanish (m+2)
  rw [fwdDiff_iter_eq_sum_shift] at z
  norm_num [sum_range_succ,Nat.choose,smul_eq_mul] at z
  simp (disch:=omega) [fromB,Nat.add_sub_assoc]
  linear_combination z

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200888.main := by
  refine ⟨?_,recA⟩
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
      coeff n (φ*ofNat(k))=coeff n φ*ofNat(k) := by rw [← map_ofNat C,coeff_mul_C]
  have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (φ*X)=if 1 ≤ n then coeff (n-1) φ else 0 := by
    simpa using coeff_mul_X_pow' φ 1 n
  ring_nf
  ext n
  simp only [map_sub,map_add,e,x,coeff_mul_X_pow',coeff_mk,coeff_X_pow,coeff_X]
  by_cases h : n ≤ 6
  · simp only [fromB,countW]
    revert n
    decide +kernel
  simp (disch:=omega) only [if_pos,if_neg]
  have r := recA n (by omega)
  qify at r
  linarith only [r]
