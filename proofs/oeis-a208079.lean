import OMAStatements.S_oeis_a208079

open OMA.S_oeis_a208079 PowerSeries Finset

abbrev Col := Fin 4 → Fin 2

def rowOK (l : List (Fin 2)) : Prop := ¬ [0, 0, 0] <:+: l ∧ ¬ [0, 0, 1] <:+: l

def colOK (c : Col) : Prop :=
  ¬ [0, 0, 0] <:+: List.ofFn c ∧ ¬ [0, 1, 0] <:+: List.ofFn c

instance : DecidablePred colOK := fun c => by unfold colOK; infer_instance

-- Two neighbouring columns are compatible when no row has two zeros there.
def E (p c : Col) : Prop := ∀ i, ¬ (p i = 0 ∧ c i = 0)

instance (p c : Col) : Decidable (E p c) := by unfold E; infer_instance

-- Column-major validity.
def V (n : ℕ) (x : Fin n → Col) : Prop :=
  (∀ i : Fin 4, rowOK (List.ofFn fun j => x j i)) ∧ ∀ j, colOK (x j)

instance (n : ℕ) : DecidablePred (V n) := fun x => by
  unfold V rowOK; infer_instance

theorem a_eq_V (n : ℕ) : a n = (univ.filter (V n)).card := by
  rw [a]
  refine card_equiv (Equiv.piComm fun _ _ => Fin 2) fun A => ?_
  simp only [mem_filter, mem_univ, true_and, valid, V, rowOK, colOK]
  rfl

theorem inf3 (x y z a b e : Fin 2) (r : List (Fin 2)) :
    [x, y, z] <:+: a :: b :: e :: r ↔ (x = a ∧ y = b ∧ z = e) ∨ [x, y, z] <:+: b :: e :: r := by
  rw [List.infix_cons_iff]
  simp [List.cons_prefix_cons]

theorem rowOK_cons3 (a b e : Fin 2) (r : List (Fin 2)) :
    rowOK (a :: b :: e :: r) ↔ ¬ (a = 0 ∧ b = 0) ∧ rowOK (b :: e :: r) := by
  unfold rowOK
  rw [inf3, inf3]
  have he : e = 0 ∨ e = 1 := by fin_cases e <;> simp
  simp only [@eq_comm _ (0 : Fin 2) a, @eq_comm _ (0 : Fin 2) b]
  rcases he with rfl | rfl <;> simp <;> tauto

theorem rowOK_two (a b : Fin 2) : rowOK [a, b] := by
  unfold rowOK
  constructor <;> intro h <;> have := h.length_le <;> simp at this

theorem V_cons (m : ℕ) (c : Col) (y : Fin (m + 2) → Col) :
    V (m + 3) (Fin.cons c y) ↔ colOK c ∧ E c (y 0) ∧ V (m + 2) y := by
  simp only [V,List.ofFn_succ, Fin.cons_zero,Fin.cons_succ,rowOK_cons3,
    E,Fin.forall_fin_succ (P := fun j => colOK _),forall_and]
  tauto

-- Use the same column relation as the original proof. Pull weights
-- through the column sum to check the recurrence on individual columns.
def count (n : ℕ) (f : Col → ℕ) :=
  ∑ x : Fin (n+2) → Col, if V (n+2) x then f (x 0) else 0

def P (f : Col → ℕ) (c : Col) := ∑ d, if colOK d ∧ E d c then f d else 0

lemma total (n) : a (n+2) = count n 1 := by rw [a_eq_V,card_filter]; rfl

lemma step (n : ℕ) (f) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change (∑ r, if V (n+3) (Fin.cons r x) then f r else 0) = _
  by_cases h : V (n+2) x
  · simp only [V_cons,iff_true_intro h,and_true,if_true,P]
  · simp only [V_cons,h,and_false,if_false,sum_const_zero]

lemma v1 : a 1 = 9 := by rw [a_eq_V]; decide +kernel
lemma v2 : a 2 = 81 := by rw [total]; decide +kernel
lemma v3 : a 3 = 441 := by simp only [total,step]; decide +kernel
lemma v4 : a 4 = 2601 := by simp only [total,step]; decide +kernel

lemma recA (n : ℕ) : a (n+4)+a (n+1) = 5*a (n+3)+5*a (n+2) := by
  rcases n with _|n
  · norm_num [v1,v2,v3,v4]
  have h : ∀ r ∈ (univ : Finset Col), colOK r → P (P (P 1)) r + 1 = 5*P (P 1) r + 5*P 1 r := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i hx
    exact h _ (mem_univ _) (hx.2 0)
  · simp

set_option maxHeartbeats 950000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208079.main := by
  constructor
  · rw [mul_comm]
    ring_nf
    ext (_|_|_|_|n) <;> simp [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3] <;> try norm_num
    have h := congrArg (Nat.cast : ℕ → ℤ) (recA n)
    push_cast at h
    linarith
  · rintro (_|n) h
    · omega
    clear h
    field_simp
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _|_|_|k
      · rw [v1]; push_cast; grind
      · rw [v2]; push_cast; grind
      · rw [v3]; push_cast; grind
      have e := congrArg (Nat.cast : ℕ → ℝ) (recA k)
      push_cast at e
      have j := ih k (by omega)
      have h := ih (k+1) (by omega)
      have t := ih (k+2) (by omega)
      simp only [Nat.add_assoc,Nat.reduceAdd,pow_add] at j h t ⊢
      grind
