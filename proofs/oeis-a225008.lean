import OMAStatements.S_oeis_a225008
import Mathlib

namespace OMA.S_oeis_a225008

section generic
variable {S : Type} [Fintype S] [DecidableEq S] (R : S → S → Prop) [DecidableRel R]

def Chain (n : ℕ) := {y : Fin (n + 1) → S // ∀ i : Fin n, R (y i.castSucc) (y i.succ)}

instance (n : ℕ) : Fintype (Chain R n) := by unfold Chain; infer_instance

def V : ℕ → S → ℕ
  | 0, _ => 1
  | n + 1, s => ∑ t, if R s t then V n t else 0

theorem cardStart (n : ℕ) (s : S) :
    Fintype.card {y : Chain R n // y.1 0 = s} = V R n s := by
  induction n generalizing s with
  | zero =>
    simp only [V]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨fun _ => s, fun i => i.elim0⟩, rfl⟩, ?_⟩
    rintro ⟨⟨y, hy⟩, h0⟩
    apply Subtype.ext; apply Subtype.ext
    funext j
    have : j = 0 := Fin.ext (by have := j.2; omega)
    subst this; exact h0
  | succ n ih =>
    have e : {y : Chain R (n + 1) // y.1 0 = s} ≃
        Σ t : S, {z : Chain R n // z.1 0 = t ∧ R s t} :=
      { toFun := fun y => ⟨y.1.1 1, ⟨⟨fun j => y.1.1 j.succ, fun i => y.1.2 i.succ⟩, rfl, by
          have h := y.1.2 0
          have h0 : y.1.1 (Fin.castSucc 0) = s := y.2
          rw [h0] at h
          exact h⟩⟩
        invFun := fun p => ⟨⟨Fin.cons s p.2.1.1, by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · have h2 := p.2.2.2
            rw [← p.2.2.1] at h2
            simpa using h2
          · simpa using p.2.1.2 j⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨y, hy⟩, h0⟩
          apply Subtype.ext; apply Subtype.ext
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simpa using h0.symm
          · simp
        right_inv := by
          rintro ⟨t, ⟨⟨z, hz⟩, h1, h2⟩⟩
          simp only [Fin.cons_succ]
          have : (Fin.cons s z : Fin (n + 2) → S) 1 = t := by
            have : (1 : Fin (n + 2)) = Fin.succ 0 := rfl
            rw [this, Fin.cons_succ]; exact h1
          subst this
          rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [V]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : R s t
    · simp only [h, if_true, and_true]
      exact ih t
    · simp only [h, if_false, and_false]
      simp [Fintype.card_eq_zero_iff]

theorem cardChain (n : ℕ) : Fintype.card (Chain R n) = ∑ s, V R n s := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun y : Chain R n => y.1 0)), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  exact cardStart R n s

theorem rec_gen (m : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ s, ∑ j ∈ Finset.range (m + 1), c j * (V R j s : ℤ) = 0) :
    ∀ n s, ∑ j ∈ Finset.range (m + 1), c j * (V R (n + j) s : ℤ) = 0 := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro s
    have : ∀ j, (V R (n + 1 + j) s : ℤ) = ∑ t, if R s t then (V R (n + j) t : ℤ) else 0 := by
      intro j
      rw [show n + 1 + j = (n + j) + 1 by omega]
      simp [V]
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    by_cases h : R s t
    · have := ih t
      simp only [h, if_true]
      simpa [← Finset.mul_sum] using this
    · simp [h]

theorem rec_total (m : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ s, ∑ j ∈ Finset.range (m + 1), c j * (V R j s : ℤ) = 0) (n : ℕ) :
    ∑ j ∈ Finset.range (m + 1), c j * (∑ s, (V R (n + j) s : ℤ)) = 0 := by
  have h := Finset.sum_eq_zero (s := (Finset.univ : Finset S)) (fun s _ => rec_gen R m c h0 n s)
  rw [Finset.sum_comm] at h
  simpa [Finset.mul_sum] using h
end generic

def RowsOK (u : Fin 6 → Fin 2) : Prop :=
  ∀ (j₁ j₂ j₃ : Fin 6), j₁ < j₂ → j₂ < j₃ → ¬ (u j₂ < u j₁ ∧ u j₂ < u j₃)

instance (u : Fin 6 → Fin 2) : Decidable (RowsOK u) := by unfold RowsOK; infer_instance

abbrev St := {u : Fin 6 → Fin 2 // RowsOK u}

def Rel : St → St → Prop := fun u v => ∀ j, u.1 j ≤ v.1 j

instance : DecidableRel Rel := fun u v => by unfold Rel; infer_instance

def eqv (n : ℕ) : {x : Fin (n + 1) → Fin 6 → Fin 2 // good x} ≃ Chain Rel n where
  toFun x := ⟨fun i => ⟨x.1 i, x.2.1 i⟩, fun i j => x.2.2 i.castSucc i.succ j (by simp)⟩
  invFun y := ⟨fun i j => (y.1 i).1 j, ⟨fun i => (y.1 i).2, fun i i' j h => by
    have := y.2 ⟨i.val, by omega⟩ j
    have e1 : (Fin.castSucc ⟨i.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
    have e2 : (Fin.succ ⟨i.val, by omega⟩ : Fin (n + 1)) = i' := Fin.ext (by simp [h])
    rw [e1, e2] at this
    exact this⟩⟩
  left_inv x := rfl
  right_inv y := rfl

theorem a_eq (n : ℕ) : a (n + 1) = ∑ s, V Rel n s := by
  unfold a
  rw [← Fintype.card_subtype, Fintype.card_congr (eqv n), cardChain]

def cc : ℕ → ℤ := fun j => [(-1 : ℤ), 7, -21, 35, -35, 21, -7, 1].getD j 0

theorem hrec (k : ℕ) : (a (k + 8) : ℤ) = 7 * a (k + 7) - 21 * a (k + 6) + 35 * a (k + 5)
    - 35 * a (k + 4) + 21 * a (k + 3) - 7 * a (k + 2) + a (k + 1) := by
  have h := rec_total Rel 7 cc (by decide +kernel) k
  have e0 : cc 0 = -1 := rfl
  have e1 : cc 1 = 7 := rfl
  have e2 : cc 2 = -21 := rfl
  have e3 : cc 3 = 35 := rfl
  have e4 : cc 4 = -35 := rfl
  have e5 : cc 5 = 21 := rfl
  have e6 : cc 6 = -7 := rfl
  have e7 : cc 7 = 1 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7] at h
  simp only [Nat.add_zero] at h
  rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
  push_cast
  linarith

theorem v1 : a 1 = 22 := by rw [a_eq]; decide +kernel
theorem v2 : a 2 = 148 := by rw [a_eq]; decide +kernel
theorem v3 : a 3 = 610 := by rw [a_eq]; decide +kernel
theorem v4 : a 4 = 1897 := by rw [a_eq]; decide +kernel
theorem v5 : a 5 = 4900 := by rw [a_eq]; decide +kernel
theorem v6 : a 6 = 11088 := by rw [a_eq]; decide +kernel
theorem v7 : a 7 = 22716 := by rw [a_eq]; decide +kernel

end OMA.S_oeis_a225008

open PowerSeries OMA.S_oeis_a225008 in
theorem OMA.solution : type_of% @OMA.S_oeis_a225008.main := by
  have hQ : ∀ k : ℕ, (a (k + 8) : ℚ) = 7 * a (k + 7) - 21 * a (k + 6) + 35 * a (k + 5)
      - 35 * a (k + 4) + 21 * a (k + 3) - 7 * a (k + 2) + a (k + 1) := by
    intro k
    have := hrec k
    exact_mod_cast this
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|k) <;>
      simp [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_X, v1, v2, v3, v4, v5, v6, v7] <;>
      norm_num
    linarith [hQ k]
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    simpa using hrec k
