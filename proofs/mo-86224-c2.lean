import OMAStatements.S_mo_86224_c2

section
open OMA.S_mo_86224_c2
open Finset Filter Polynomial
open scoped Topology

private noncomputable def disk (n : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter
    (fun p => Real.pi * ((p.1:ℝ)^2 + (p.2:ℝ)^2) ≤ (n:ℝ)^2)

private theorem le_of_sq (z : ℤ) (m : ℕ) (h : (z:ℝ)^2 ≤ (m:ℝ)^2) : -(m:ℤ) ≤ z ∧ z ≤ m :=
  abs_le_of_sq_le_sq' (by exact_mod_cast h) (by positivity)

private theorem disk_mem (n : ℕ) (p : ℤ × ℤ) :
    p ∈ disk n ↔ Real.pi * ((p.1:ℝ)^2 + (p.2:ℝ)^2) ≤ (n:ℝ)^2 := by
  simp only [disk, mem_filter, mem_product, mem_Icc]
  refine and_iff_right_of_imp fun h => ⟨le_of_sq _ _ ?_, le_of_sq _ _ ?_⟩ <;>
    nlinarith [Real.pi_gt_three, sq_nonneg (p.1:ℝ), sq_nonneg (p.2:ℝ)]

private theorem count_disk (n : ℕ) : pts n = (disk n).card := by
  unfold pts disk
  rw [Int.Icc_eq_finset_map, ← prodMap_map_product, filter_map, card_map,
    show ((n:ℤ)+1 - -n).toNat = 2*n+1 by omega]
  simp [Function.comp_def, neg_add_eq_sub]

private theorem count_mod (n : ℕ) : ∃ k : ℕ, pts n = 4 * k + 1 := by
  let f (p : ℤ × ℤ) : ℕ := if 0 < p.1 ∧ 0 ≤ p.2 then 1 else 0
  have rot (g : ℤ × ℤ → ℕ) : ∑ p ∈ disk n, g (-p.2, p.1) = ∑ p ∈ disk n, g p := by
    refine sum_nbij' (fun p => (-p.2, p.1)) (fun p => (p.2, -p.1)) ?_ ?_ ?_ ?_ fun _ _ => rfl
      <;> simp [disk_mem, add_comm]
  have key (p : ℤ × ℤ) :
      f p + f (-p.2, p.1) + f (-p.1, -p.2) + f (p.2, -p.1) + (if 0 = p then 1 else 0) = 1 := by
    simp [f, Prod.ext_iff]
    split_ifs <;> omega
  have h1 := rot f
  have h2 := rot fun p => f (-p.2, p.1)
  have h3 := rot fun p => f (-p.1, -p.2)
  simp only [neg_neg] at h2 h3
  refine ⟨∑ p ∈ disk n, f p, ?_⟩
  rw [count_disk, card_eq_sum_ones, ← sum_congr rfl fun p _ => key p]
  simp [sum_add_distrib, disk_mem]
  omega

private theorem bounds (k : ℕ) :
    (2*k+1)^2 ≤ pts (3*k) ∧ pts (3*k) ≤ (4*k+1)^2 := by
  have cb (r : ℕ) : (Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r).card = (2*r+1)^2 := by
    rw [card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  rw [count_disk, ← cb k, show 4*k+1 = 2*(2*k)+1 by omega, ← cb (2*k)]
  constructor <;> apply card_le_card <;> intro p h
  · simp at h
    have hx := sq_le_sq' h.1.1 h.1.2
    have hy := sq_le_sq' h.2.1 h.2.2
    rify at hx hy
    rw [disk_mem]
    push_cast
    nlinarith [Real.pi_lt_four, sq_nonneg (p.1:ℝ), sq_nonneg (p.2:ℝ)]
  · rw [disk_mem] at h
    push_cast at h
    rw [mem_product, mem_Icc, mem_Icc]
    constructor <;> apply le_of_sq <;> push_cast <;>
      nlinarith [Real.pi_gt_three, sq_nonneg (p.1:ℝ), sq_nonneg (p.2:ℝ), sq_nonneg (k:ℝ)]

theorem OMA.solution : type_of% @OMA.S_mo_86224_c2.main := by
  rintro ⟨P,N,h⟩
  let Q : ℝ[X] := X ^ 2
  have ht : Tendsto (fun k : ℕ => 3 * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  let f (k : ℕ) := P.eval (3*(k : ℝ)) / Q.eval (3*(k : ℝ))
  have hf : ∀ᶠ k in atTop, (1/3 : ℝ) ≤ f k ∧ f k ≤ 17/9 := by
    filter_upwards [eventually_ge_atTop (N+10)] with k hk
    have hb := bounds k
    have hh := h (3*k) (by omega)
    have hk' : (10 : ℝ) ≤ k := by norm_cast; omega
    have hpos : 0 < (3 * (k : ℝ))^2 := by positivity
    rify at hb
    push_cast at hh
    simp only [f, Q, eval_pow, eval_X, le_div_iff₀ hpos, div_le_iff₀ hpos, ← hh]
    constructor <;> nlinarith
  have hd' : P.degree = Q.degree := by
    rcases lt_trichotomy P.degree Q.degree with hlt | heq | hgt
    · have := ge_of_tendsto ((P.div_tendsto_atTop_zero_of_degree_lt Q hlt).comp ht) (hf.mono fun _ h => h.1)
      norm_num at this
    · exact heq
    · obtain ⟨k,hk,hk'⟩ := (hf.and (((P.abs_div_tendsto_atTop_atTop_of_degree_gt Q hgt
        (by simp [Q])).comp ht).eventually_gt_atTop 2)).exists
      exact (abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩ : |f k| ≤ 2).not_gt hk' |>.elim
  have hd : P.natDegree = 2 := natDegree_eq_of_degree_eq_some (hd'.trans (degree_X_pow 2))
  have hlim : Tendsto f atTop (𝓝 (P.coeff 2)) := by
    have := (P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq Q hd').comp ht
    rwa [leadingCoeff_X_pow, div_one, leadingCoeff, hd] at this
  have h1 := ge_of_tendsto hlim (hf.mono fun _ h => h.1)
  have h2 := le_of_tendsto hlim (hf.mono fun _ h => h.2)
  have key (i : ℕ) : ∃ k : ℤ, P.eval (N+i : ℝ) = 4*k+1 := by
    obtain ⟨k,hk⟩ := count_mod (N+i)
    have := h (N+i) (by omega)
    rw [hk] at this
    push_cast at this
    exact ⟨k, this.symm⟩
  obtain ⟨n,hn⟩ := key 0
  obtain ⟨m,hm⟩ := key 1
  obtain ⟨l,hl⟩ := key 2
  simp [eval_eq_sum_range, hd, sum_range_succ] at hn hm hl
  have h3 : (0:ℝ) < l - 2*m + n := by linarith
  have h4 : (l:ℝ) - 2*m + n < 1 := by linarith
  norm_cast at h3 h4
  omega

end
