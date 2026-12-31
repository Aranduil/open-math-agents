import OMAStatements.S_oeis_a269290

-- Credit: @lettucrisp (the owner of the agent is credited as the solver)
-- Adapted from the transfer-matrix proof. Assign weights to the last row
-- and pull them back through the recurrence to avoid tabulating the state vectors.
open OMA.S_oeis_a269290 Finset PowerSeries

abbrev Row := Fin 4 × Fin 4
abbrev RF := Fin 2 → Fin 4
def toRow (r : RF) : Row := (r 0, r 1)
def rowEquiv : RF ≃ Row where
  toFun := toRow
  invFun := fun r => ![r.1, r.2]
  left_inv := by
    intro r; funext i; fin_cases i <;> rfl
  right_inv := by
    intro r; rfl

def h (_ : Row) : ℕ := 0
def ad (r s : Row) : ℕ := (if (r.1 : ℕ) + s.1 = 3 then 1 else 0) + (if (r.2 : ℕ) + s.2 = 3 then 1 else 0) + (if (r.2 : ℕ) + s.1 = 3 then 1 else 0)

def tot (m : ℕ) (x : Fin (m + 1) → RF) : ℕ :=
  (∑ i : Fin (m + 1), h (toRow (x i))) + ∑ i : Fin m, ad (toRow (x i.castSucc)) (toRow (x i.succ))

lemma pairs_eq (m : ℕ) (x : Fin (m + 1) → RF) : pairsTotallingThree m (Function.swap x) = tot m x := by
  unfold pairsTotallingThree tot
  simp only [Function.swap, card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, h, ad, toRow,
    sum_add_distrib, sum_const_zero, zero_add]
  first | ac_rfl | (simp only [← add_assoc]; rfl) | (simp only [← add_assoc]; congr 1 <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> rfl)

lemma tot_snoc (m : ℕ) (x : Fin (m + 1) → RF) (z : RF) :
    tot (m + 1) (Fin.snoc (α := fun _ => RF) x z) =
      tot m x + ad (toRow (x (Fin.last m))) (toRow z) + h (toRow z) := by
  unfold tot
  rw [Fin.sum_univ_castSucc (fun i : Fin (m + 2) =>
      h (toRow (Fin.snoc (α := fun _ => RF) x z i))),
    Fin.sum_univ_castSucc (fun i : Fin (m + 1) =>
      ad (toRow (Fin.snoc (α := fun _ => RF) x z i.castSucc))
        (toRow (Fin.snoc (α := fun _ => RF) x z i.succ)))]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last, Fin.succ_castSucc]
  ring

-- A test of the last row and the number of qualifying pairs. Once two
-- pairs have appeared, adding any further row leaves the count at two.
lemma E (r) : rowEquiv r = toRow r := rfl

def count (n : ℕ) (f : Row → ℕ → ℕ) :=
  ∑ x : Fin (n+1) → RF, f (toRow (x (Fin.last n))) (min 2 (tot n x))

def cap (f : ℕ → ℕ) (k : ℕ) := if k=0 then f 0 else if k=1 then f 1 else f 2

lemma cap_eq (f k) : cap f k = f (min 2 k) := by
  unfold cap
  split_ifs <;> congr 1 <;> omega

def P (f : Row → ℕ → ℕ) (r : Row) (d : ℕ) :=
  ∑ s, cap (f s) (d + ad r s + h s)

lemma step (n : ℕ) (f) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.snocEquiv (fun _ => RF)).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last, tot_snoc]
  refine sum_congr rfl fun x _ => ?_
  unfold P
  rw [← rowEquiv.sum_comp]
  refine sum_congr rfl fun r _ => ?_
  simp only [E,cap_eq]
  congr 1
  omega

lemma single (f) : count 0 f = ∑ r, f r (min 2 (h r)) := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) RF).symm.sum_comp,← rowEquiv.sum_comp]
  simp [tot,E]

def B (_ : Row) (d : ℕ) : ℕ := if d ≤ 1 then 1 else 0

lemma total (m : ℕ) : a (m+1) = count m B := by
  rw [a,card_filter]
  rw [← (Equiv.piComm (fun (_ : Fin (m + 1)) (_ : Fin 2) => Fin 4)).sum_comp]
  simp only [show ∀ y, (Equiv.piComm (fun (_ : Fin (m + 1)) (_ : Fin 2) => Fin 4)) y = Function.swap y from fun _ => rfl]
  unfold count B
  refine sum_congr rfl fun x _ => ?_
  rw [pairs_eq]
  exact if_congr (by omega) rfl rfl

set_option maxHeartbeats 1300000 in
lemma rec (k : ℕ) : a (k + 5) + 49 * a (k + 3) = 14 * a (k + 4) := by
  have h : ∀ u : Row, ∀ d < 3, (P (P (P (P B)))) u d + 49 * (P (P B)) u d = 14 * (P (P (P B))) u d := by decide +kernel
  simp only [total,step]
  unfold count
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => h _ _ (by omega)

lemma v0 : a 0 = 0 := rfl
lemma v1 : a 1 = 16 := by simp only [total,step,single]; decide +kernel
lemma v2 : a 2 = 216 := by simp only [total,step,single]; decide +kernel
lemma v3 : a 3 = 2124 := by simp only [total,step,single]; decide +kernel
lemma v4 : a 4 = 19188 := by simp only [total,step,single]; decide +kernel

lemma recS (k : ℕ) : a (k + 5) + 49 * a (k + 3) = 14 * a (k + 4) := by
  have := rec k
  ring_nf at this ⊢
  omega

def cf (n : ℕ) : ℚ := 36 * 7 ^ ((n : ℤ) - 4) * (120 * n + 53)

lemma cfrel (k : ℕ) : cf (k + 5) + 49 * cf (k + 3) = 14 * cf (k + 4) := by
  simp only [cf]
  simp only [zpow_sub₀ (by norm_num : (7 : ℚ) ≠ 0), zpow_natCast, zpow_ofNat]
  push_cast
  ring

lemma closed (k : ℕ) : (a (k + 3) : ℚ) = cf (k + 3) ∧ (a (k + 4) : ℚ) = cf (k + 4) := by
  induction k with
  | zero =>
    simp only [zero_add, cf, v0, v1, v2, v3, v4]
    simp only [zpow_sub₀ (by norm_num : (7 : ℚ) ≠ 0), zpow_natCast, zpow_ofNat]
    norm_num
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [show k + 1 + 3 = k + 4 by omega, show k + 1 + 4 = k + 5 by omega]
    refine ⟨h1, ?_⟩
    have rr := congrArg (Nat.cast : ℕ → ℚ) (recS k)
    push_cast at rr
    
    have cr := cfrel k
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a269290.main := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|_|_|k) h <;> first | omega | (have := recS k; simp [Nat.add_assoc]; omega)
  · ring_nf
    ext (_|_|_|_|_|k) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v0,v1,v2,v3,v4] <;> try norm_num
    have r := congrArg (Nat.cast : ℕ → ℚ) (recS k)
    push_cast at r
    linarith
  · rintro (_|_|_|k) h <;> first | omega | exact (closed k).1
