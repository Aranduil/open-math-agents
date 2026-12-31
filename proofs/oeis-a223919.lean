import OMAStatements.S_oeis_a223919
import Mathlib

open OMA.S_oeis_a223919 PowerSeries Finset Matrix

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

abbrev P := Fin 2 → Fin 3

def M : Matrix (P × P) (P × P) ℕ := .of fun s t => if t.2 0 ≤ t.2 1 ∧ t.1 = s.1 ⊔ s.2 ∧ ∀ i, ¬(s.2 i < s.1 i ∧ s.2 i < t.2 i) then 1 else 0

def v (n : ℕ) : P × P → ℕ := n.rec 1 fun _ f => M *ᵥ f

def V {n : ℕ} (s : P × P) (y : Fin n → P) : Prop := (∀ i, U (vecCons (s.1 i) (vecCons (s.2 i) fun j => y j i))) ∧ ∀ j, y j 0 ≤ y j 1

theorem C1 {n : ℕ} (l : P) (y : Fin n → P) (i) : (fun j => (vecCons l y : Fin (n + 1) → P) j i) = vecCons (l i) fun j => y j i := by
  ext j
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem V1 {n : ℕ} (s : P × P) (l : P) (y : Fin n → P) : V s (vecCons l y : Fin (n + 1) → P) ↔ ((∀ i, ¬(s.2 i < s.1 i ∧ s.2 i < l i)) ∧ l 0 ≤ l 1) ∧ V (s.1 ⊔ s.2, l) y := by
  simp only [V, C1, U2, forall_and, Pi.sup_apply, Fin.forall_fin_succ (n := n), cons_val_zero, cons_val_succ]
  grind

open Classical in
theorem K : ∀ n s, #{y : Fin n → P | V s y} = v n s
  | 0, s => by simp [v, V, U, Fin.forall_fin_succ]
  | n + 1, s => by
    rw [card_filter, ← (Fin.consEquiv fun _ => P).sum_comp, Fintype.sum_prod_type, show v (n + 1) s = ∑ t, M s t * v n t from rfl, Fintype.sum_prod_type_right]
    congr with l
    rw [sum_eq_single (s.1 ⊔ s.2) (by simp +contextual [M]) (by simp), ← K n, card_filter, mul_sum]
    congr with y
    show (if V s (vecCons l y : Fin (n + 1) → P) then 1 else 0) = _
    simp only [V1, M, of_apply]
    split_ifs <;> simp_all

theorem H : ∀ n, v (n + 9) + 36 • v (n + 7) + 126 • v (n + 5) + 84 • v (n + 3) + 9 • v (n + 1) = 9 • v (n + 8) + 84 • v (n + 6) + 126 • v (n + 4) + 36 • v (n + 2) + v n
  | 0 => by decide +kernel
  | n + 1 => by
    have := congrArg (M *ᵥ ·) (H n)
    simp only [mulVec_add, mulVec_smul] at this
    exact this

theorem A (n) : a n = v n 0 := by
  classical
  rw [← K, a, card_filter, card_filter, ← (Equiv.piComm fun _ _ => Fin 3).sum_comp]
  congr with y
  refine if_congr ?_ rfl rfl
  have e (f : Fin n → Fin 3) : U (vecCons 0 (vecCons 0 f)) ↔ U f := by simp [U1, Z1, Z]
  simp only [V, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, e]
  refine and_congr Iff.rfl ⟨fun h j => h.2 j (Fin.zero_le _), fun h => ⟨?_, fun j => ?_⟩⟩
  · intro i j k _ _ _
    lia
  · intro i k _
    have := h j
    fin_cases i <;> fin_cases k <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a223919.main := by
  have h (m : ℕ) := congrFun (H m) 0
  simp only [Pi.add_apply, Pi.smul_apply, ← A] at h
  have k : a 1 = 6 ∧ a 2 = 36 ∧ a 3 = 158 ∧ a 4 = 548 ∧ a 5 = 1600 ∧ a 6 = 4102 ∧ a 7 = 9503 ∧ a 8 = 20299 ∧ a 9 = 40570 := by
    simp only [A]
    decide +kernel
  refine ⟨fun n i => ?_, ?_, fun n i => ?_⟩
  · induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · simp at i
    iterate 9 norm_num [k]
    have := h (n + 1)
    qify at this
    simp [ih] at this ⊢
    linarith
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C, k] <;> try norm_num
    all_goals
      have := h (n + 1)
      qify at this
      simp at this
      grind
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' i
    have := h (n + 1)
    simp at this
    grind
