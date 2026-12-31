import OMAStatements.S_oeis_a207642_c2
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a207642_c2.main := by
  intro n hn
  have key : ∀ m, ∀ v ∈ (Finset.Ico (m + 1) (m + 1 + (m + 1))).powerset.filter
        (fun v => n + 1 = m + 1 + ∑ j ∈ v, j),
      m ∉ v ∧ ∑ j ∈ insert m v, j = n ∧ ∀ z ∈ insert m v, 0 < z ∧ m ≤ z ∧ z ≤ 2 * m + 1 := by
    intro m v hv
    rw [Finset.mem_filter, Finset.mem_powerset] at hv
    have h0 : m = 0 → ∑ j ∈ v, j ≤ 1 := by
      rintro rfl
      exact Finset.sum_le_sum_of_subset hv.1
    have hm : m ∉ v := fun h => by have := Finset.mem_Ico.mp (hv.1 h); omega
    rw [Finset.sum_insert hm, Finset.forall_mem_insert]
    refine ⟨hm, by omega, by omega, fun z hz => ?_⟩
    have := Finset.mem_Ico.mp (hv.1 hz)
    omega
  rw [S_oeis_a207642_c2.a, Finset.sum_range_succ']
  simp only [Finset.range_eq_Ico, Finset.prod_Ico_add (fun i => 1 + X ^ i : ℕ → ℕ[X])]
  simp [Finset.prod_one_add, Finset.prod_pow_eq_pow_sum _ (fun i => i) (X : ℕ[X]), Finset.mul_sum, ← pow_add,
    finsetSum_coeff, coeff_X_pow, coeff_one, ← Finset.card_sigma]
  refine Finset.card_bij (fun x hx => ⟨(insert x.1 x.2).1,
    fun hi => ((key _ _ (Finset.mem_sigma.1 hx).2).2.2 _ hi).1,
    (Finset.sum_val _).trans (key _ _ (Finset.mem_sigma.1 hx).2).2.1⟩)
    (fun x hx => ?_) (fun x hx y hy e => ?_) (fun p hp => ?_)
  · have K := (key _ _ (Finset.mem_sigma.1 hx).2).2.2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (insert x.1 x.2).nodup, fun c hc d hd => ?_⟩
    have := K c hc
    have := K d hd
    omega
  · injection e with e
    rw [Finset.val_inj] at e
    have A := key _ _ (Finset.mem_sigma.1 hx).2
    have B := key _ _ (Finset.mem_sigma.1 hy).2
    have h1 : x.1 = y.1 := le_antisymm (A.2.2 y.1 (e ▸ Finset.mem_insert_self _ _)).2.1
      (B.2.2 x.1 (e ▸ Finset.mem_insert_self _ _)).2.1
    refine Sigma.ext h1 (heq_of_eq ?_)
    rw [← Finset.erase_insert A.1, e, h1, Finset.erase_insert B.1]
  · obtain ⟨-, hN, hK⟩ := Finset.mem_filter.mp hp
    let t : Finset ℕ := ⟨p.parts, hN⟩
    have hs : ∑ j ∈ t, j = n := (Finset.sum_val t).symm.trans p.parts_sum
    obtain ⟨m, hm, hmin⟩ := t.exists_min_image id
      (Finset.nonempty_of_sum_ne_zero (hs.trans_ne (by omega)))
    have h1 := Finset.add_sum_erase t (fun x => x) hm
    refine ⟨⟨m, t.erase m⟩, Finset.mem_sigma.2 ?_,
      Nat.Partition.ext (congrArg Finset.val (Finset.insert_erase hm))⟩
    simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨by omega, fun x hx => ?_, by omega⟩
    have hx' := Finset.mem_erase.mp hx
    have : m ≤ x := hmin x hx'.2
    have := hK x hx'.2 m hm
    rw [Finset.mem_Ico]
    omega
