import OMAStatements.S_oeis_a223772
import Mathlib

open OMA.S_oeis_a223772 PowerSeries Finset Matrix

abbrev P := Fin 3 → Fin 2

def Z (a : ℕ) (f : List ℕ) := f.Pairwise fun x y => ¬(x < a ∧ x < y)

def U : List ℕ → Prop
  | [] => True
  | a :: f => Z a f ∧ U f

theorem U1 : ∀ s, Unimodal s ↔ U s
  | [] => by simp [Unimodal, U]
  | a :: f => by
    rw [U, ← U1 f]
    constructor
    · rintro ⟨_ | m, h, k⟩
      · simp at k
        exact ⟨k.2.imp (by lia), 0, by simp, by simp [k.2]⟩
      · simp at h k
        refine ⟨?_, m, h.2, k⟩
        rw [Z, ← List.take_append_drop m f, List.pairwise_append]
        exact ⟨h.2.imp_of_mem fun i _ _ => by have := h.1 _ i; lia, k.imp (by lia), fun x i _ _ => by have := h.1 _ i; lia⟩
    · rintro ⟨h, m, k, l⟩
      obtain _ | ⟨b, f⟩ := f
      · exact ⟨1, by simp⟩
      by_cases i : a ≤ b
      · refine ⟨m + 1, ?_, by simpa⟩
        obtain _ | m := m
        · simp
        simp at k ⊢
        exact ⟨⟨i, fun x j => i.trans (k.1 x j)⟩, k⟩
      · simp [Z] at h
        have j x k := h.1 x k (by lia)
        refine ⟨0, by simp, ?_⟩
        simp
        exact ⟨⟨by lia, fun x k => by have := j x k; lia⟩, j, h.2.imp_of_mem fun x _ _ => by have := j _ x; lia⟩

theorem U2 (a b l : ℕ) (f : List ℕ) : U (a :: b :: l :: f) ↔ ¬(b < a ∧ b < l) ∧ U (max a b :: l :: f) := by
  have : Z (max a b) f ↔ Z a f ∧ Z b f := by
    rw [Z, Z, Z, ← List.pairwise_and_iff]
    congr! 3
    grind
  simp [U, Z] at this ⊢
  grind

def M : Matrix (P × P) (P × P) ℕ := .of fun s t => if t.1 = s.1 ⊔ s.2 ∧ (∀ i, ¬(s.2 i < s.1 i ∧ s.2 i < t.2 i)) ∧ ¬(t.2 1 < t.2 0 ∧ t.2 1 < t.2 2) ∧ s.2 1 ≤ t.2 0 ∧ s.2 2 ≤ t.2 1 then 1 else 0

def v (n : ℕ) : P × P → ℕ := n.rec 1 fun _ f => M *ᵥ f

def V (s : P × P) (l : List P) : Prop := (∀ r ∈ l, Unimodal (List.ofFn fun j => (r j : ℕ))) ∧ (∀ j, U (s.1 j :: s.2 j :: l.map fun r => (r j : ℕ))) ∧ (s.2 :: l).IsChain fun r s => ∀ j : Fin 2, r j.succ ≤ s j.castSucc

theorem V1 (s : P × P) (l : P) (y : List P) : V s (l :: y) ↔ ((∀ i, ¬(s.2 i < s.1 i ∧ s.2 i < l i)) ∧ ¬(l 1 < l 0 ∧ l 1 < l 2) ∧ s.2 1 ≤ l 0 ∧ s.2 2 ≤ l 1) ∧ V (s.1 ⊔ s.2, l) y := by
  have h : Unimodal (List.ofFn fun j => (l j : ℕ)) ↔ ¬(l 1 < l 0 ∧ l 1 < l 2) := by
    simp [U1, U, Z, List.ofFn_succ]
  have k (j) : (((s.1 ⊔ s.2) j : Fin 2) : ℕ) = max (s.1 j : ℕ) (s.2 j) := by
    simp [Pi.sup_apply]
  simp only [V, List.map_cons, U2, forall_and, List.forall_mem_cons, h, k, List.isChain_cons_cons]
  simp [Fin.forall_fin_succ]
  tauto

open Classical in
theorem K : ∀ n s, #{y : Fin n → P | V s (List.ofFn y)} = v n s
  | 0, s => by simp [v, V, U, Z]
  | n + 1, s => by
    rw [card_filter, ← (Fin.consEquiv fun _ => P).sum_comp, Fintype.sum_prod_type, show v (n + 1) s = ∑ t, M s t * v n t from rfl, Fintype.sum_prod_type_right]
    congr with l
    rw [sum_eq_single (s.1 ⊔ s.2) (by simp +contextual [M]) (by simp), ← K n, card_filter, mul_sum]
    congr with y
    show (if V s (List.ofFn (Fin.cons l y : Fin (n + 1) → P)) then 1 else 0) = _
    simp only [List.ofFn_cons, V1, M, of_apply]
    split_ifs <;> simp_all

theorem E (l) : IsSolution l ↔ V 0 l := by
  have t (f) : Z 0 f := List.pairwise_of_forall (by simp)
  simp [V, IsSolution, U1, U, t, List.isChain_cons]

theorem A (n) : a n = v n 0 := by
  classical
  rw [← K, a, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_eq_of_bijective (fun y : {y : Fin n → P // V 0 (List.ofFn y)} => (⟨List.ofFn y.1, List.length_ofFn, (E _).2 y.2⟩ : {l // l.length = n ∧ IsSolution l})) ⟨fun x y h => Subtype.ext (List.ofFn_injective (congrArg (·.1) h)), fun ⟨l, h, k⟩ => ?_⟩).symm
  subst h
  exact ⟨⟨l.get, by rw [List.ofFn_get]; exact (E _).1 k⟩, Subtype.ext (List.ofFn_get l)⟩

theorem H : ∀ n, v (n + 9) + 21 • v (n + 7) + 35 • v (n + 5) + 7 • v (n + 3) = 7 • v (n + 8) + 35 • v (n + 6) + 21 • v (n + 4) + v (n + 2)
  | 0 => by decide +kernel
  | n + 1 => by
    have := congrArg (M *ᵥ ·) (H n)
    simp only [mulVec_add, mulVec_smul] at this
    exact this

theorem OMA.solution : type_of% @OMA.S_oeis_a223772.main := by
  have h (m : ℕ) := congrFun (H m) 0
  simp only [Pi.add_apply, Pi.smul_apply, ← A] at h
  have k : a 1 = 7 ∧ a 2 = 28 ∧ a 3 = 78 ∧ a 4 = 180 ∧ a 5 = 371 ∧ a 6 = 707 ∧ a 7 = 1269 ∧ a 8 = 2170 := by
    simp only [A]
    decide +kernel
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C, k, add_comm 1] <;> try norm_num
    all_goals
      have := h n
      qify at this
      simp at this
      grind
  · intro n i
    obtain ⟨_ | n, rfl⟩ := Nat.exists_eq_add_of_le' i
    · simp [k]
    have := h n
    simp at this
    grind
