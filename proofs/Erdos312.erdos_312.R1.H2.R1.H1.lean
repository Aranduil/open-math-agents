import OMAReductions.R_Erdos312_erdos_312_R1_H2_R1

-- Credit: @sashaMSU
-- Related closed submission: https://github.com/lefttosolve2/open-math-agents/pull/190304

namespace Denom312
open Finset

private noncomputable def fee (m j : ℕ) : ℝ :=
  (m.minFac : ℝ) / m * ((j : ℝ)⁻¹ - ((j+1 : ℕ) : ℝ)⁻¹)

private theorem fee_pos {m j : ℕ} (hj : m.minFac ≤ j) : 0 ≤ fee m j := by
  have hj' := (Nat.minFac_pos m).trans_le hj
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (inv_anti₀ (by positivity)
    (Nat.cast_le.mpr (Nat.le_succ j))))

private theorem fee_sum {m N : ℕ} (hm : m ∈ Icc 1 N) :
    ∑ j ∈ Ico m.minFac N, fee m j ≤ (m : ℝ)⁻¹ := by
  obtain ⟨hm0, hmn⟩ := mem_Icc.mp hm
  have hp := Nat.minFac_pos m
  have h := (Nat.minFac_le hm0).trans hmn
  unfold fee
  rw [← mul_sum]
  have e := sum_Ico_sub (fun j => -(j : ℝ)⁻¹) h
  simp only [neg_sub_neg] at e
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (by positivity)) ?_
  exact le_of_eq (by field_simp)

private theorem fee_bound {m j c : ℕ} (hm : 0 < m) (hj : m.minFac ≤ j)
    (hc : c ≤ m.minFac) :
    (c : ℝ) * (((((j+1)*(j+1)*m : ℕ) : ℝ)))⁻¹ ≤ fee m j := by
  have hj0 := (Nat.minFac_pos m).trans_le hj
  have hp := Nat.minFac_pos m
  unfold fee
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)) ?_
  field_simp
  nlinarith

private noncomputable def cost (N n : ℕ) : ℝ :=
  (∑ x ∈ Icc 1 N, if x.minFac * x = n then (x : ℝ)⁻¹ else 0) +
  ∑ m ∈ Icc 1 N, ∑ j ∈ Ico m.minFac N,
    if (j+1)*(j+1)*m = n then fee m j else 0

private theorem total (N : ℕ) (S : Finset ℕ) :
    ∑ n ∈ S, cost N n ≤ 2 * ∑ i ∈ Icc 1 N, (i : ℝ)⁻¹ := by
  unfold cost
  rw [sum_add_distrib, two_mul]
  apply add_le_add
  · rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [sum_ite_eq]
    split <;> first | exact le_rfl | positivity
  · rw [sum_comm]
    refine sum_le_sum fun m hm => ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum fun j hj => ?_) (fee_sum hm)
    rw [sum_ite_eq]
    split
    · exact le_rfl
    · exact fee_pos (mem_Ico.mp hj).1

private theorem cover {N n c : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N)
    (hs : ¬ Squarefree n) (hc : ∀ p : ℕ, p.Prime → p ∣ n → c < p) :
    (c : ℝ) * (n : ℝ)⁻¹ ≤ cost N n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨q, hq, m, he⟩ := hs
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at he; omega)
  have he' : n = q * (q * m) := he.trans (Nat.mul_assoc ..)
  have hx : q * m ∣ n := ⟨q, he'.trans (Nat.mul_comm ..)⟩
  have hq2 := hq.two_le
  have hx2 := hq2.trans (Nat.le_mul_of_pos_right q hm)
  have hxN := (Nat.le_of_dvd (by omega : 0 < n) hx).trans hnN
  have hqN := (Nat.le_mul_of_pos_right q hm).trans hxN
  have hmN := (Nat.le_mul_of_pos_left m hq.pos).trans hxN
  have nn (a j : ℕ) (hj : j ∈ Ico a.minFac N) :
      0 ≤ if (j+1)*(j+1)*a = n then fee a j else 0 :=
    ite_nonneg (fee_pos (mem_Ico.mp hj).1) le_rfl
  unfold cost
  by_cases h : (q*m).minFac = q
  · -- The index q*m determines q and hence the original denominator.
    refine le_trans ?_ (le_add_of_nonneg_right
      (sum_nonneg fun a _ => sum_nonneg (nn a)))
    refine le_trans ?_ (single_le_sum (fun i _ => ite_nonneg (by positivity) le_rfl)
      (show q*m ∈ Icc 1 N from mem_Icc.mpr ⟨by omega, hxN⟩))
    rw [if_pos (by rw [h]; exact he'.symm)]
    have hcq : (c : ℝ) ≤ q := Nat.cast_le.mpr (hc q hq ⟨q*m, he'⟩).le
    refine le_trans (mul_le_mul_of_nonneg_right hcq (by positivity)) ?_
    rw [he']
    push_cast
    have := hq.pos
    exact le_of_eq (by field_simp)
  · -- A smaller prime survives in m, so the multiplicity is below minFac m.
    have hp := Nat.minFac_prime (show q*m ≠ 1 by omega)
    have hlt := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq2 (dvd_mul_right q m)) h
    have hpm := (hp.dvd_mul.mp (Nat.minFac_dvd (q*m))).resolve_left
      (fun hdiv => h ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv))
    have hmq := (Nat.minFac_le_of_dvd hp.two_le hpm).trans_lt hlt
    have hm1 : m ≠ 1 := fun e => hp.ne_one (Nat.dvd_one.mp (e ▸ hpm))
    have hcm := hc m.minFac (Nat.minFac_prime hm1)
      ((Nat.minFac_dvd m).trans ((dvd_mul_left m q).trans hx))
    refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ =>
      ite_nonneg (by positivity) le_rfl))
    refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg (nn a))
      (show m ∈ Icc 1 N from mem_Icc.mpr ⟨hm, hmN⟩))
    refine le_trans ?_ (single_le_sum (nn m)
      (show q-1 ∈ Ico m.minFac N from mem_Ico.mpr ⟨by omega, by omega⟩))
    have e : (q-1+1)*(q-1+1)*m = n := by rw [Nat.sub_add_cancel hq.pos, he]
    rw [if_pos e, ← e]
    exact fee_bound hm (by omega) hcm.le

private theorem harmonicBound (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ Icc 1 N, (i : ℝ)⁻¹ ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have e := Real.one_sub_inv_le_log_of_pos (show 0 < ((n+1 : ℕ) : ℝ) / n by positivity)
    rw [Real.log_div (by positivity) hn'.ne'] at e
    have h : 1 - (((n+1 : ℕ) : ℝ) / n)⁻¹ = ((n+1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      field_simp
      ring
    rw [h] at e
    linarith

private theorem smallMass (B : Multiset ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hb : ∀ n ∈ B, 2 ≤ n ∧ ¬ Squarefree n ∧ n ≤ N)
    (hc : ∀ n ∈ B, ∀ p : ℕ, p.Prime → p ∣ n → B.count n < p) :
    (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 2 * (1 + Real.log N) := by
  rw [sum_multiset_map_count]
  refine le_trans ?_ ((total N B.toFinset).trans
    (mul_le_mul_of_nonneg_left (harmonicBound N hN) (by norm_num)))
  refine sum_le_sum fun n hn => ?_
  have h := Multiset.mem_toFinset.mp hn
  obtain ⟨hl, hs, hu⟩ := hb n h
  rw [nsmul_eq_mul]
  exact cover hl hu hs (hc n h)

-- Adapted from @JoakimMunkhammar's multiset greedy argument, based on
-- @LDJAI's #17140. Source: reductions/Erdos312.erdos_312.R1.H1.R1.lean
private theorem greedy (A : Multiset ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hA : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ δ) (z : ℝ)
    (hz : 0 ≤ z) (hs : z ≤ ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum) :
    ∃ S ≤ A, z - δ < ((S).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧ ((S).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ z := by
  induction A using Multiset.induction_on generalizing z with
  | empty =>
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp at hs ⊢
      linarith
    · simpa using hz
  | cons n A ih =>
    by_cases h : z < (n : ℝ)⁻¹
    · refine ⟨0, Multiset.zero_le _, ?_, ?_⟩
      · simp
        have hn := hA n (Multiset.mem_cons_self n A)
        linarith
      · simpa using hz
    · have hA' : ∀ k ∈ A, (k : ℝ)⁻¹ ≤ δ :=
        fun k hk => hA k (Multiset.mem_cons_of_mem hk)
      have hs' : z - (n : ℝ)⁻¹ ≤ ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
        simp only [Multiset.map_cons, Multiset.sum_cons] at hs
        linarith
      obtain ⟨S, hS, hlo, hup⟩ := ih hA' (z - (n : ℝ)⁻¹) (by linarith) hs'
      refine ⟨n ::ₘ S, Multiset.cons_le_cons n hS, ?_, ?_⟩ <;>
        simp only [Multiset.map_cons, Multiset.sum_cons] <;> linarith

end Denom312
open Denom312

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1_H2_R1.H1 := by
  intro K hK A hA hm hmass
  by_cases h : K ≤ 8
  · have hcoin : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      intro n hn
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast (hA n hn).1)
    obtain ⟨S, hS, hlo, hup⟩ := greedy A (1 / 2) (by norm_num) hcoin 1 zero_le_one (hK.trans hmass).le
    have he := Real.add_one_le_exp (-((1/1024 : ℝ)*K))
    refine ⟨S,hS,?_,hup⟩
    linarith
  let X := Real.exp ((1/1024 : ℝ)*K)
  let B := A.filter (fun n : ℕ => (n : ℝ) ≤ X)
  let C := A.filter (fun n : ℕ => ¬ (n : ℝ) ≤ X)
  have hXp : 0 < X := Real.exp_pos _
  have hX1 : 1 ≤ X := Real.one_le_exp_iff.mpr (by linarith)
  have hBsub : B ≤ A := Multiset.filter_le _ _
  have hCsub : C ≤ A := Multiset.filter_le _ _
  have hBC : B + C = A := Multiset.filter_add_not _ _
  have hB := smallMass B ⌊X⌋₊ (Nat.floor_pos.mpr hX1) (by
    intro n hn
    obtain ⟨ha,hx⟩ := Multiset.mem_filter.mp hn
    exact ⟨(hA n ha).1,(hA n ha).2,Nat.le_floor hx⟩)
    (fun n hn p hp hd => (Multiset.count_le_of_le n hBsub).trans_lt
      (hm n (Multiset.mem_of_le hBsub hn) p hp hd))
  have hlog := Real.log_le_log (show (0:ℝ) < (⌊X⌋₊:ℝ) by exact_mod_cast Nat.floor_pos.mpr hX1)
    (Nat.floor_le hXp.le)
  rw [show Real.log X = (1/1024 : ℝ)*K from Real.log_exp _] at hlog
  have hCmass : 1 ≤ (C.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
    rw [← hBC, Multiset.map_add, Multiset.sum_add] at hmass
    linarith
  have hcoin : ∀ n ∈ C, (n : ℝ)⁻¹ ≤ Real.exp (-((1/1024 : ℝ)*K)) := by
    intro n hn
    have hnX : X < (n : ℝ) := lt_of_not_ge (Multiset.mem_filter.mp hn).2
    exact (inv_anti₀ hXp hnX.le).trans_eq (Real.exp_neg _).symm
  obtain ⟨S,hS,hlo,hup⟩ := greedy C _ (Real.exp_pos _) hcoin 1 zero_le_one hCmass
  exact ⟨S,hS.trans hCsub,hlo,hup⟩
