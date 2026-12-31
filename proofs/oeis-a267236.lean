import OMAStatements.S_oeis_a267236

-- Credit: @RiverMint78
open OMA.S_oeis_a267236 Finset PowerSeries

def W {m n} (x : Fin m → Fin (n+1)) :=
  if ok (List.ofFn fun i => (x i).val) then 1 else 0

def R (m n : ℕ) := ∑ x : Fin m → Fin (n+1), W x

lemma one (n) : R 1 n = n+1 := by simp [R,W,List.ofFn_succ,ok]

lemma step (m n) : R (m+2) n = n * R (m+1) n + ∑ b : Fin (n+1), (b:ℕ)^m := by
  rw [R,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,sum_comm,R,mul_sum]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk]
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,
      ← (Fin.consEquiv _).sum_comp (fun x => n * W x),Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have B : (b:ℕ)^m = ∑ y : Fin m → Fin (n+1), if ∀ i, y i < b then 1 else 0 := by
    rw [← card_filter, show univ.filter (fun y : Fin m → Fin (n+1) => ∀ i, y i < b) =
      Fintype.piFinset (fun _ => Iio b) by ext; simp]
    simp
  rw [B,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_erase_add _ _ (mem_univ b)]
  congr 1
  · trans ∑ _ ∈ univ.erase b, W (Fin.cons b y)
    · refine sum_congr rfl fun c hc => ?_
      have e : b.val ≠ c.val := fun h => (ne_of_mem_erase hc) (Fin.ext h.symm)
      simp [W,Fin.consEquiv,List.ofFn_succ,ok,e]
    simp [card_erase_of_mem,Fin.consEquiv]
  simp [W,Fin.consEquiv,List.ofFn_succ,ok,List.all_eq_true,List.mem_ofFn]

lemma bridge (n : ℕ) : a n = R 7 n := by
  unfold a R W
  rw [← card_filter]
  refine card_bij'
    (fun f hf i => ⟨f i, mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hf).1 i)⟩)
    (fun f _ i => (f i : ℕ)) ?_ ?_ (by intros; rfl) (by intros; rfl)
  · exact fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
  · exact fun f hf => mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (f i).isLt,(mem_filter.mp hf).2⟩

private def P : ℕ → ℚ → ℚ
  | 0, x => x + 1
  | 1, x => x * (x+1) / 2
  | 2, x => x * (x+1) * (2*x+1) / 6
  | 3, x => x^2 * (x+1)^2 / 4
  | 4, x => x * (x+1) * (2*x+1) * (3*x^2+3*x-1) / 30
  | 5, x => x^2 * (x+1)^2 * (2*x^2+2*x-1) / 12
  | _, _ => 0

private lemma S (m n : ℕ) (hm : m ≤ 5) :
    (∑ b : Fin (n+1), (b:ℚ)^m) = P m n := by
  rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => (b:ℚ)^m)]
  induction n with
  | zero => interval_cases m <;> norm_num [P]
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    interval_cases m <;> simp only [P] <;> ring

lemma formula (n : ℕ) : (a n : ℚ) = (n:ℚ)^2 * (60*n^5 + 207*n^4 + 210*n^3 + 70*n^2 - 7)/60 := by
  rw [bridge]
  repeat rw [step]
  rw [one]
  push_cast
  repeat rw [S _ _ (by decide)]
  simp only [P]
  ring

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267236.main := by
  have h := formula
  generalize a = f at *
  ring_nf
  ext (_|_|_|_|_|_|_|_|n) <;>
    simp [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',coeff_X_pow_mul',h] <;> ring
