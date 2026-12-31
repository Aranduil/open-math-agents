import OMAStatements.S_oeis_a224410
import Mathlib

open OMA.S_oeis_a224410 PowerSeries Finset Matrix

def Z {n m : ℕ} (a : Fin m) (f : Fin n → Fin m) := ∀ b c, b < c → ¬(f b < a ∧ f b < f c)

def U {n m : ℕ} (f : Fin n → Fin m) := ∀ a b c, a < b → b < c → ¬(f b < f a ∧ f b < f c)

theorem Z1 {n m : ℕ} (a l : Fin m) (f : Fin n → Fin m) : Z a (vecCons l f) ↔ (l < a → ∀ c, f c ≤ l) ∧ Z a f := by
  simp [Z, Fin.forall_fin_succ]
  grind

theorem U1 {n m : ℕ} (a : Fin m) (f : Fin n → Fin m) : U (vecCons a f) ↔ Z a f ∧ U f := by
  simp [Z, U, Fin.forall_fin_succ]

theorem U2 {n m : ℕ} (a b l : Fin m) (f : Fin n → Fin m) : U (vecCons a (vecCons b (vecCons l f))) ↔ ¬(b < a ∧ b < l) ∧ U (vecCons (a ⊔ b) (vecCons l f)) := by
  have : Z (a ⊔ b) f ↔ Z a f ∧ Z b f := by
    simp [Z]
    grind
  simp only [U1, Z1, this, Fin.forall_fin_succ (n := n), cons_val_zero, cons_val_succ, lt_sup_iff]
  grind

abbrev P := Fin 3 → Fin 2

def M : Matrix (P × P) (P × P) ℕ := .of fun s t => if t.1 = s.1 ⊔ s.2 ∧ (∀ i, ¬(s.2 i < s.1 i ∧ s.2 i < t.2 i)) ∧ t.2 0 ≤ s.2 1 ∧ t.2 1 ≤ s.2 2 then 1 else 0

def v (n : ℕ) : P × P → ℕ := n.rec 1 fun _ f => M *ᵥ f

def V {n : ℕ} (s : P × P) (y : Fin n → P) : Prop := (∀ i, U (vecCons (s.1 i) (vecCons (s.2 i) fun j => y j i))) ∧ AntidiagsNondecreasing fun i j => (vecCons s.2 y : Fin (n + 1) → P) j i

theorem C1 {n : ℕ} (l : P) (y : Fin n → P) (i) : (fun j => (vecCons l y : Fin (n + 1) → P) j i) = vecCons (l i) fun j => y j i := by
  ext j
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem A1 {n : ℕ} (r l : P) (y : Fin n → P) : (AntidiagsNondecreasing fun i j => (vecCons r (vecCons l y) : Fin (n + 2) → P) j i) ↔ (l 0 ≤ r 1 ∧ l 1 ≤ r 2) ∧ AntidiagsNondecreasing fun i j => (vecCons l y : Fin (n + 1) → P) j i := by
  simp [AntidiagsNondecreasing, Fin.forall_fin_succ]
  tauto

theorem V1 {n : ℕ} (s : P × P) (l : P) (y : Fin n → P) : V s (vecCons l y : Fin (n + 1) → P) ↔ ((∀ i, ¬(s.2 i < s.1 i ∧ s.2 i < l i)) ∧ l 0 ≤ s.2 1 ∧ l 1 ≤ s.2 2) ∧ V (s.1 ⊔ s.2, l) y := by
  simp only [V, C1, U2, A1, forall_and, Pi.sup_apply]
  grind

open Classical in
theorem K : ∀ n s, #{y : Fin n → P | V s y} = v n s
  | 0, s => by simp [v, V, U, AntidiagsNondecreasing, Fin.forall_fin_succ]
  | n + 1, s => by
    rw [card_filter, ← (Fin.consEquiv fun _ => P).sum_comp, Fintype.sum_prod_type, show v (n + 1) s = ∑ t, M s t * v n t from rfl, Fintype.sum_prod_type_right]
    congr with l
    rw [sum_eq_single (s.1 ⊔ s.2) (by simp +contextual [M]) (by simp), ← K n, card_filter, mul_sum]
    congr with y
    show (if V s (vecCons l y : Fin (n + 1) → P) then 1 else 0) = _
    simp only [V1, M, of_apply]
    split_ifs <;> simp_all

theorem H : ∀ n, v (n + 8) + 21 • v (n + 6) + 35 • v (n + 4) + 7 • v (n + 2) = 7 • v (n + 7) + 35 • v (n + 5) + 21 • v (n + 3) + v (n + 1)
  | 0 => by decide +kernel
  | n + 1 => by
    have := congrArg (M *ᵥ ·) (H n)
    simp only [mulVec_add, mulVec_smul] at this
    exact this

theorem A (n) : a (n + 1) = (fun s => if s.1 = s.2 then 1 else 0) ⬝ᵥ v n := by
  classical
  rw [a, dotProduct, Fintype.sum_prod_type_right, card_filter, ← (Equiv.piComm fun _ _ => Fin 2).sum_comp, ← (Fin.consEquiv fun _ => P).sum_comp, Fintype.sum_prod_type]
  congr with l
  rw [sum_eq_single l (by simp +contextual) (by simp), if_pos rfl, one_mul, ← K, card_filter]
  congr with y
  have e (i) : U (vecCons (l i) fun j => y j i) ↔ U (vecCons (l i) (vecCons (l i) fun j => y j i)) := by simp [U1, Z1]
  refine if_congr ?_ rfl rfl
  simp only [V, ← e]
  simp only [← C1]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a224410.main := by
  have h (m : ℕ) := congrArg ((fun s => if s.1 = s.2 then 1 else 0) ⬝ᵥ ·) (H m)
  simp only [dotProduct_add, dotProduct_smul, ← A] at h
  have k' : a 1 = 8 ∧ a 2 = 36 ∧ a 3 = 100 ∧ a 4 = 228 ∧ a 5 = 465 ∧ a 6 = 879 ∧ a 7 = 1568 ∧ a 8 = 2668 := by
    simp only [A]
    decide +kernel
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C, k'] <;> try norm_num
    all_goals
      have := h n
      qify at this
      simp at this
      grind
  · intro n k
    obtain ⟨_ | n, rfl⟩ := Nat.exists_eq_add_of_le' k
    · simp [k']
    have := h n
    simp at this
    grind
