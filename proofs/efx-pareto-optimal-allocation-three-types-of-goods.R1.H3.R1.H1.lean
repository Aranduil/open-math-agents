import OMAReductions.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1
import Mathlib

-- Credit: @xiao212o
-- Source: the potential suggestion of @iKzN in the parent reduction.
-- Use ALL rows with singleton output, including many-to-one rows.
-- Every input type of such a row has an arc to its unique output type.
-- A cycle on three types would pay for itself using at most three rows.
-- With heights 0..2, each row satisfies a linear accounting inequality.

namespace ThreeTypeTrade
open Finset

lemma heights (R : Fin 3 → Fin 3 → Prop)
    (one : ∀ a, ¬ R a a)
    (two : ∀ a b, R a b → R b a → False)
    (three : ∀ a b c, R a b → R b c → R c a → False) :
    ∃ w : Fin 3 → ℕ, (∀ c, w c ≤ 2) ∧ ∀ a b, R a b → w a < w b := by
  classical
  have no_path (a b c d : Fin 3) (ab : R a b) (bc : R b c) (cd : R c d) : False := by
    have distinct : ∀ a b c d : Fin 3,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
      intro u v w z uv uw uz vw vz wz
      omega
    apply distinct a b c d
    · rintro rfl; exact one _ ab
    · rintro rfl; exact two _ _ ab bc
    · rintro rfl; exact three _ _ _ ab bc cd
    · rintro rfl; exact one _ bc
    · rintro rfl; exact two _ _ bc cd
    · rintro rfl; exact one _ cd
  let w (b : Fin 3) : ℕ :=
    if ∃ u v, R u v ∧ R v b then 2 else if ∃ v, R v b then 1 else 0
  refine ⟨w, ?_, ?_⟩
  · intro c
    unfold w
    split_ifs <;> omega
  · intro a b ab
    have stop : ¬ ∃ u v, R u v ∧ R v a := by
      rintro ⟨u,v,h,g⟩
      exact no_path u v a b h g ab
    unfold w
    rw [if_neg stop]
    by_cases ha : ∃ v, R v a
    · obtain ⟨v,h⟩ := ha
      have ha' : ∃ v, R v a := ⟨v,h⟩
      have hb : ∃ u v, R u v ∧ R v b := ⟨v,a,h,ab⟩
      rw [if_pos ha', if_pos hb]
      decide
    · have hb : ∃ v, R v b := ⟨a,ab⟩
      rw [if_neg ha]
      split_ifs <;> omega

lemma unique_type (y : Fin 3 → ℕ) (h : ∑ c, y c = 1) :
    ∃ b : Fin 3, ∀ c, y c = if c = b then 1 else 0 := by
  rw [Fin.sum_univ_three] at h
  by_cases h0 : y 0 = 1
  · refine ⟨0, ?_⟩
    intro c
    fin_cases c <;> simp <;> omega
  by_cases h1 : y 1 = 1
  · refine ⟨1, ?_⟩
    intro c
    fin_cases c <;> simp <;> omega
  refine ⟨2, ?_⟩
  intro c
  fin_cases c <;> simp <;> omega

lemma row_bound (x y w : Fin 3 → ℕ)
    (hx : 1 ≤ ∑ c, x c) (hy : 1 ≤ ∑ c, y c)
    (cap : ∀ c, w c ≤ 2)
    (rise : ∀ b, (∀ c, y c = if c = b then 1 else 0) →
      ∀ a, 0 < x a → w a < w b) :
    (∑ c, x c * w c) + 6 ≤
      (∑ c, y c * w c) + 2 * (∑ c, x c) + 3 * (∑ c, y c) := by
  by_cases single : ∑ c, y c = 1
  · obtain ⟨b,hb⟩ := unique_type y single
    have out : (∑ c, y c * w c) = w b := by simp [hb]
    have inp : (∑ c, x c * w c) + (∑ c, x c) ≤ (∑ c, x c) * w b := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro a _
      by_cases hz : x a = 0
      · simp [hz]
      simpa only [Nat.mul_add, Nat.mul_one] using
        Nat.mul_le_mul_left (x a) (show w a + 1 ≤ w b from rise b hb a (by omega))
    have bound : (∑ c, x c) * w b + 2 ≤ 2 * (∑ c, x c) + w b := by
      have top := cap b
      have casesB : w b = 0 ∨ w b = 1 ∨ w b = 2 := by omega
      rcases casesB with e|e|e <;> rw [e] <;> omega
    omega
  · have inp : (∑ c, x c * w c) ≤ (∑ c, x c) * 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left (x c) (cap c)
    omega

lemma potential {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → Fin 3 → ℕ)
    (tiny : ∀ U ⊆ A, U.Nonempty → U.card ≤ 3 →
      ¬ (∀ c, ∑ i ∈ U, y i c ≤ ∑ i ∈ U, x i c)) :
    ∃ w : Fin 3 → ℕ, (∀ c, w c ≤ 2) ∧ ∀ i ∈ A,
      ∀ b, (∀ c, y i c = if c = b then 1 else 0) →
        ∀ a, 0 < x i a → w a < w b := by
  let R (a b : Fin 3) := ∃ i ∈ A, 0 < x i a ∧ ∀ c, y i c = if c = b then 1 else 0
  have one (a) : ¬ R a a := by
    rintro ⟨i,hi,xi,yi⟩
    apply tiny {i} (by simpa using hi) (by simp) (by simp)
    intro c
    simp only [sum_singleton, yi]
    split
    · subst c; exact xi
    · exact Nat.zero_le _
  have two (a b) (ab : R a b) (ba : R b a) : False := by
    have ne : a ≠ b := by rintro rfl; exact one _ ab
    obtain ⟨i,hi,xi,yi⟩ := ab
    obtain ⟨j,hj,xj,yj⟩ := ba
    have ij : i ≠ j := by
      rintro rfl
      have h := yi a
      rw [yj, if_pos rfl, if_neg ne] at h
      omega
    have sub : ({i,j} : Finset (Fin n)) ⊆ A := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl <;> assumption
    apply tiny {i,j} sub (by simp) (by simp [ij])
    intro c
    rw [sum_insert (by simp [ij]), sum_singleton, sum_insert (by simp [ij]), sum_singleton]
    rw [yi,yj]
    by_cases ea : c = a
    · subst c; simp [ne] <;> omega
    by_cases eb : c = b
    · subst c; simp [Ne.symm ne] <;> omega
    simp [ea,eb]
  have three (a b c) (ab : R a b) (bc : R b c) (ca : R c a) : False := by
    have ab' : a ≠ b := by rintro rfl; exact one _ ab
    have bc' : b ≠ c := by rintro rfl; exact one _ bc
    have ca' : c ≠ a := by rintro rfl; exact one _ ca
    obtain ⟨i,hi,xi,yi⟩ := ab
    obtain ⟨j,hj,xj,yj⟩ := bc
    obtain ⟨k,hk,xk,yk⟩ := ca
    have ij : i ≠ j := by
      rintro rfl
      have h := yi b
      rw [yj, if_neg bc', if_pos rfl] at h
      omega
    have ik : i ≠ k := by
      rintro rfl
      have h := yi a
      rw [yk, if_pos rfl, if_neg ab'] at h
      omega
    have jk : j ≠ k := by
      rintro rfl
      have h := yj c
      rw [yk, if_neg ca', if_pos rfl] at h
      omega
    have sub : ({i,j,k} : Finset (Fin n)) ⊆ A := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    apply tiny {i,j,k} sub (by simp) (by simp [ij,ik,jk])
    intro t
    simp only [sum_insert (show i ∉ ({j,k} : Finset (Fin n)) by simp [ij,ik]),
      sum_insert (show j ∉ ({k} : Finset (Fin n)) by simp [jk]), sum_singleton, yi, yj, yk]
    by_cases ea : t = a
    · subst t; simp [ab', Ne.symm ca'] <;> omega
    by_cases eb : t = b
    · subst t; simp [bc', Ne.symm ab'] <;> omega
    by_cases ec : t = c
    · subst t; simp [ca', Ne.symm bc'] <;> omega
    simp [ea,eb,ec]
  obtain ⟨w,cap,rise⟩ := heights R one two three
  exact ⟨w,cap,fun i hi b h a pos => rise a b ⟨i,hi,pos,h⟩⟩

end ThreeTypeTrade

open Finset

theorem OMA.solution : OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1.H1 := by
  intro n A x y positive balance tiny
  obtain ⟨w,cap,rise⟩ := ThreeTypeTrade.potential A x y tiny
  have h := Finset.sum_le_sum (s := A) (fun i hi =>
    ThreeTypeTrade.row_bound (x i) (y i) w (positive i hi).1 (positive i hi).2 cap (rise i hi))
  have total : (∑ i ∈ A, ∑ c, x i c) = ∑ i ∈ A, ∑ c, y i c := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => balance c
  have weighted : (∑ i ∈ A, ∑ c, x i c * w c) = ∑ i ∈ A, ∑ c, y i c * w c := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_mul, ← Finset.sum_mul, balance c]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h
  rw [← weighted, ← total] at h
  omega
