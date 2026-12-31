import OMAReductions.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

open Equiv Equiv.Perm Finset

private lemma permMatrix_entry_nonneg {n : ℕ} (σ : Perm (Fin n)) (i j : Fin n) :
    (0 : ℚ) ≤ σ.permMatrix ℚ i j := by
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  split_ifs <;> norm_num

private lemma permMatrix_entry_self {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    σ.permMatrix ℚ i (σ i) = 1 := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma sum_cost_permMatrix {n : ℕ} (c : Fin n → Fin n → ℕ) (σ : Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, (c i j : ℚ) * (σ.permMatrix ℚ i j) = (c i (σ i) : ℚ) := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma exists_supported_cheap {n d b : ℕ} (x c : Fin n → Fin n → ℕ)
    (hout : ∀ i, (∑ j, x i j) = d) (hinc : ∀ j, (∑ i, x i j) = d)
    (hcost : 2 * (∑ i, ∑ j, c i j * x i j) < d * b) :
    ∃ p : Perm (Fin n), (∀ i, x i (p i) ≠ 0) ∧ 2 * (∑ i, c i (p i)) < b := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hcost
    · exact h
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  let M' : Matrix (Fin n) (Fin n) ℚ := fun i j => (x i j : ℚ) / (d : ℚ)
  have hM' : M' ∈ doublyStochastic ℚ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun i => ?_, fun j => ?_⟩
    · simp only [M', ← Finset.sum_div, ← Nat.cast_sum, hout i]
      exact div_self hdq.ne'
    · simp only [M', ← Finset.sum_div, ← Nat.cast_sum, hinc j]
      exact div_self hdq.ne'
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM'
  have hentry (i j : Fin n) : ∑ σ : Perm (Fin n), w σ * (σ.permMatrix ℚ i j) = M' i j := by
    have h := congrFun (congrFun hw_eq i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  have havg : ∑ σ : Perm (Fin n), w σ * (2 * ∑ i : Fin n, (c i (σ i) : ℚ)) < (b : ℚ) := by
    have h1 : ∑ σ : Perm (Fin n), w σ * (∑ i : Fin n, (c i (σ i) : ℚ)) =
        ∑ i : Fin n, ∑ j : Fin n, (c i j : ℚ) * M' i j := by
      calc
        ∑ σ : Perm (Fin n), w σ * (∑ i : Fin n, (c i (σ i) : ℚ))
          = ∑ σ : Perm (Fin n), ∑ i : Fin n, w σ * (∑ j : Fin n, (c i j : ℚ) * (σ.permMatrix ℚ i j)) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sum_cost_permMatrix]
        _ = ∑ i : Fin n, ∑ σ : Perm (Fin n), ∑ j : Fin n, w σ * ((c i j : ℚ) * (σ.permMatrix ℚ i j)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ j : Fin n, (c i j : ℚ) * (∑ σ : Perm (Fin n), w σ * (σ.permMatrix ℚ i j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin n, (c i j : ℚ) * M' i j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hentry]
    have h2 : (2 : ℚ) * (∑ i : Fin n, ∑ j : Fin n, (c i j : ℚ) * M' i j) < (b : ℚ) := by
      have hcast : (2 : ℚ) * (∑ i : Fin n, ∑ j : Fin n, (c i j : ℚ) * (x i j : ℚ)) <
          (d : ℚ) * (b : ℚ) := by
        exact_mod_cast hcost
      have hprod : (d : ℚ) * ((2 : ℚ) * (∑ i : Fin n, ∑ j : Fin n, (c i j : ℚ) * M' i j)) =
          (2 : ℚ) * (∑ i : Fin n, ∑ j : Fin n, (c i j : ℚ) * (x i j : ℚ)) := by
        rw [← mul_assoc, mul_comm (d : ℚ) 2, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [M']
        rw [← mul_assoc, mul_comm (d : ℚ) (c i j : ℚ), mul_assoc, mul_div_cancel₀ _ hdq.ne']
      exact lt_of_mul_lt_mul_left (hprod.trans_lt hcast) hdq.le
    have h3 : ∑ σ : Perm (Fin n), w σ * (2 * ∑ i : Fin n, (c i (σ i) : ℚ)) =
        2 * ∑ σ : Perm (Fin n), w σ * (∑ i : Fin n, (c i (σ i) : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    linarith
  have hex : ∃ σ : Perm (Fin n), 0 < w σ ∧ 2 * ∑ i : Fin n, (c i (σ i) : ℚ) < (b : ℚ) := by
    by_contra! hall
    have hge : (b : ℚ) ≤ ∑ σ : Perm (Fin n), w σ * (2 * ∑ i : Fin n, (c i (σ i) : ℚ)) := by
      calc
        (b : ℚ) = (∑ σ : Perm (Fin n), w σ) * (b : ℚ) := by rw [hw_sum, one_mul]
        _ = ∑ σ : Perm (Fin n), w σ * (b : ℚ) := Finset.sum_mul _ _ _
        _ ≤ ∑ σ : Perm (Fin n), w σ * (2 * ∑ i : Fin n, (c i (σ i) : ℚ)) := by
              refine Finset.sum_le_sum fun σ _ => ?_
              rcases (hw_nn σ).eq_or_lt with h0 | hpos
              · simp [← h0]
              · exact mul_le_mul_of_nonneg_left (hall σ hpos) hpos.le
    linarith
  obtain ⟨p, hwp, hcp⟩ := hex
  refine ⟨p, fun i => ?_, by exact_mod_cast hcp⟩
  intro hzero
  have hle : w p ≤ M' i (p i) := by
    rw [← hentry i (p i)]
    have hterm : w p = w p * (p.permMatrix ℚ i (p i)) := by
      rw [permMatrix_entry_self, mul_one]
    rw [hterm]
    exact Finset.single_le_sum (fun σ _ => mul_nonneg (hw_nn σ) (permMatrix_entry_nonneg σ i (p i)))
      (Finset.mem_univ p)
  have hm0 : M' i (p i) = 0 := by simp [M', hzero]
  linarith

private lemma walk_moved {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Perm V)
    (hsep : ∀ i j, q i ≠ i → q j ≠ j → p.SameCycle i j → i = j)
    {u i : V} (hu : q u ≠ u) (hi : p.SameCycle u i) :
    (q * p).SameCycle u i := by
  obtain ⟨k, rfl⟩ := hi.exists_nat_pow_eq
  clear hi
  induction k with
  | zero => simp [SameCycle.refl]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    by_cases hw : q (p ((p ^ k) u)) = p ((p ^ k) u)
    · have e := sameCycle_apply_right.mpr ih
      rwa [Perm.mul_apply, hw] at e
    · have hsc : p.SameCycle u (p ((p ^ k) u)) :=
        sameCycle_apply_right.mpr (sameCycle_pow_right.mpr (SameCycle.refl p u))
      have heq := hsep u (p ((p ^ k) u)) hu hw hsc
      rw [← heq]

private lemma sameCycle_mono {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Perm V)
    (hsep : ∀ i j, q i ≠ i → q j ≠ j → p.SameCycle i j → i = j)
    {x y : V} (hxy : p.SameCycle x y) :
    (q * p).SameCycle x y := by
  by_cases hex : ∃ u, p.SameCycle x u ∧ q u ≠ u
  · obtain ⟨u, hxu, hu⟩ := hex
    have h1 := walk_moved p q hsep hu hxu.symm
    have h2 := walk_moved p q hsep hu (hxu.symm.trans hxy)
    exact h1.symm.trans h2
  · obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction k with
    | zero => simp [SameCycle.refl]
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      have hsc : p.SameCycle x (p ((p ^ k) x)) :=
        sameCycle_apply_right.mpr (sameCycle_pow_right.mpr (SameCycle.refl p x))
      have hfix : q (p ((p ^ k) x)) = p ((p ^ k) x) :=
        by_contra fun hne => hex ⟨_, hsc, hne⟩
      have e := sameCycle_apply_right.mpr ih
      rwa [Perm.mul_apply, hfix] at e

private lemma qp_derangement {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Perm V) (hfree : ∀ i, p i ≠ i)
    (hsep : ∀ i j, q i ≠ i → q j ≠ j → p.SameCycle i j → i = j) :
    ∀ i, (q * p) i ≠ i := by
  intro i hfix
  rw [Perm.mul_apply] at hfix
  have hpi : p i ≠ i := hfree i
  have hqpi : q (p i) ≠ p i := by rw [hfix]; exact hpi.symm
  have hqi : q i ≠ i := by
    intro hqi0
    apply hpi
    exact q.injective (hfix.trans hqi0.symm)
  have hsc : p.SameCycle (p i) i :=
    (sameCycle_apply_right.mpr (SameCycle.refl p i)).symm
  exact hpi (hsep (p i) i hqpi hqi hsc)

private noncomputable def relCard {V : Type*} [Fintype V] [DecidableEq V] (p : Perm V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : V × V => p.SameCycle e.1 e.2)).card

private lemma relCard_lt {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Perm V) (hq : q ≠ 1)
    (hsep : ∀ i j, q i ≠ i → q j ≠ j → p.SameCycle i j → i = j) :
    relCard p < relCard (q * p) := by
  classical
  have hex : ∃ a : V, q a ≠ a := by
    by_contra! hall
    apply hq
    ext x
    exact hall x
  obtain ⟨a, ha⟩ := hex
  have hqqa : q (q a) ≠ q a := fun h => ha (q.injective h)
  have hnot : ¬ p.SameCycle a (q a) := fun h => ha.symm (hsep a (q a) ha hqqa h)
  have hqp : (q * p).SameCycle a (q a) := by
    have hsym : p.SameCycle a (p.symm a) :=
      sameCycle_symm_apply_right.mpr (SameCycle.refl p a)
    have h1 : (q * p).SameCycle a (p.symm a) := sameCycle_mono p q hsep hsym
    have h2 : (q * p).SameCycle a ((q * p) (p.symm a)) := sameCycle_apply_right.mpr h1
    simpa [Perm.mul_apply] using h2
  unfold relCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨(a, q a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩,
      fun hm => hnot (Finset.mem_filter.mp hm).2⟩
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      sameCycle_mono p q hsep (Finset.mem_filter.mp he).2⟩

theorem prove_H1 : OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n d b x c hout hinc hdiag hcost
  obtain ⟨p₀, hp₀_supp, hp₀_cost⟩ := exists_supported_cheap x c hout hinc hcost
  refine ⟨⟨p₀, hp₀_supp, hp₀_cost⟩, ?_⟩
  have hp₀_free : ∀ i, p₀ i ≠ i := by
    intro i heq
    apply hp₀_supp i
    rw [heq, hdiag i]
  classical
  let good : Finset (Perm (Fin n)) :=
    Finset.univ.filter (fun p => (∀ i, p i ≠ i) ∧ 2 * (∑ i, c i (p i)) < b)
  have hp₀_mem : p₀ ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_free, hp₀_cost⟩
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image good relCard ⟨p₀, hp₀_mem⟩
  obtain ⟨_, hp_free, hp_cost⟩ := Finset.mem_filter.mp hp_mem
  refine ⟨p, hp_free, hp_cost, ?_⟩
  intro q hq hsep
  by_contra! hlt
  have hqp_free : ∀ i, (q * p) i ≠ i := qp_derangement p q hp_free hsep
  have hqp_cost : 2 * (∑ i, c i ((q * p) i)) < b := by
    simpa [Perm.mul_apply] using hlt
  have hqp_mem : q * p ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp_free, hqp_cost⟩
  have hle : relCard (q * p) ≤ relCard p := hp_max (q * p) hqp_mem
  have hgt : relCard p < relCard (q * p) := relCard_lt p q hq hsep
  omega

end OMA.P_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.prove_H1
