import OMAReductions.R_Erdos312_erdos_312_R1_H2_R2

-- Credit: @grosslynne397-ai
-- Source: https://www.erdosproblems.com/312
-- Step of @DanieleCorso's bounded denominator reduction (receipt 106728).

/-!
A harmonic bound for stable multisets of nonsquarefree numbers.

Write n = q²m with q prime. If q is the least prime factor of qm,
charge n to d = qm, which determines n = d * minFac(d). Otherwise
charge it to d = m. In this case q > minFac(d), so the sum of the
weights in one box is bounded by a telescoping inverse-square tail.
Both charges cost at most 1/d, and both have d ≥ 2. This gives
2(H_N - 1) ≤ 2 log N without any prime-distribution estimates.
-/

open Finset

private lemma cover_sum (L : Finset ℕ) (B : ℕ → Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ i, 0 ≤ f i) :
    (∑ n ∈ L.biUnion B, f n) ≤ ∑ m ∈ L, ∑ n ∈ B m, f n := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert a L ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have nonneg : 0 ≤ ∑ n ∈ B a ∩ L.biUnion B, f n := sum_nonneg fun i _ => h i
    have u : (∑ n ∈ B a ∪ L.biUnion B, f n) + (∑ n ∈ B a ∩ L.biUnion B, f n) =
        (∑ n ∈ B a, f n) + ∑ n ∈ L.biUnion B, f n := sum_union_inter
    exact (le_add_of_nonneg_right nonneg).trans (u.le.trans (add_le_add le_rfl ih))

private lemma peel {N n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ N) (hs : ¬ Squarefree n) :
    ∃ d ∈ Icc 2 N, n = d.minFac * d ∨
      ∃ i ∈ Ico d.minFac N, (i+1)*(i+1)*d = n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨q,hq,m,eq⟩ := hs
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at eq; omega)
  have qm : 2 ≤ q*m := hq.two_le.trans (Nat.le_mul_of_pos_right q mp)
  have qmn : q*m ≤ n := by rw [eq,mul_assoc]; exact Nat.le_mul_of_pos_left _ hq.pos
  let p := (q*m).minFac
  by_cases ex : p = q
  · refine ⟨q*m,mem_Icc.mpr ⟨qm,qmn.trans hn'⟩,Or.inl ?_⟩
    change n = p * (q*m)
    rw [ex,eq,mul_assoc]
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ m := ((pp.dvd_mul).mp (Nat.minFac_dvd (q*m))).resolve_left
    (fun h => ex ((Nat.prime_dvd_prime_iff_eq pp hq).mp h))
  have pm := Nat.le_of_dvd mp pd
  have low := Nat.minFac_le_of_dvd pp.two_le pd
  have hi : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q m)
  have upper := (Nat.le_mul_of_pos_right q mp).trans (qmn.trans hn')
  refine ⟨m,mem_Icc.mpr ⟨pp.two_le.trans pm,(Nat.le_mul_of_pos_left m hq.pos).trans
    (qmn.trans hn')⟩,Or.inr ⟨q-1,mem_Ico.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel hq.pos,eq]

private lemma tail_step {i d p : ℕ} (hd : 0 < d) (hi : 0 < i) (a : ℝ) (ha : a ≤ p) :
    a * ((((i+1)*(i+1)*d : ℕ) : ℝ))⁻¹ ≤
      -(p:ℝ) / (d * (↑(i+1 : ℕ) : ℝ)) - (-(p:ℝ) / (d * (i:ℝ))) := by
  push_cast
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤
    ((((i:ℝ)+1)*(i+1)*d))⁻¹)).trans ?_
  field_simp
  nlinarith [show 0 ≤ (p:ℝ) by positivity]

private lemma mass_bound (A : Multiset ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hs : ∀ n ∈ A, 2 ≤ n ∧ n ≤ N ∧ ¬ Squarefree n)
    (hm : ∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → A.count n < p) :
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 2 * ((harmonic N : ℝ) - 1) := by
  let f (n : ℕ) := (A.count n : ℝ) * (n:ℝ)⁻¹
  let T (d : ℕ) := (Ico d.minFac N).image fun i => (i+1)*(i+1)*d
  let B (d : ℕ) := insert (d.minFac*d) (T d)
  have nn (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have sub : A.toFinset ⊆ (Icc 2 N).biUnion B := by
    intro n h
    obtain ⟨hn,hn',sn⟩ := hs n (Multiset.mem_toFinset.mp h)
    obtain ⟨d,hd,e⟩ := peel hn hn' sn
    exact mem_biUnion.mpr ⟨d,hd,mem_insert.mpr (e.imp_right mem_image.mpr)⟩
  have ct (n p : ℕ) (pr : p.Prime) (dv : p ∣ n) : (A.count n:ℝ) ≤ p := by
    by_cases h : n ∈ A
    · exact Nat.cast_le.mpr (hm n h p pr dv).le
    · simp [Multiset.count_eq_zero.mpr h]
  have box (d : ℕ) (hd : d ∈ Icc 2 N) : ∑ n ∈ B d, f n ≤ 2 * (d:ℝ)⁻¹ := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hd
    have dp : 0 < d := by omega
    let p := d.minFac
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have pp' := pp.pos
    have upper : p ≤ N := (Nat.minFac_le dp).trans hi
    have first : f (p*d) ≤ (d:ℝ)⁻¹ := by
      unfold f
      refine (mul_le_mul_of_nonneg_right (ct (p*d) p pp (dvd_mul_right p d))
        (by positivity : 0 ≤ ((↑(p*d : ℕ) : ℝ))⁻¹)).trans ?_
      push_cast
      field_simp
      exact le_rfl
    let g (i : ℕ) := -(p:ℝ) / (d * (i:ℝ))
    have rest : ∑ n ∈ T d, f n ≤ (d:ℝ)⁻¹ := by
      unfold T
      refine (sum_image_le_of_nonneg (s := Ico p N) (g := fun i => (i+1)*(i+1)*d)
        (f := f) (fun n _ => nn n)).trans ?_
      calc
        _ ≤ ∑ i ∈ Ico p N, (g (i+1) - g i) := by
          refine sum_le_sum fun i h => ?_
          exact tail_step (i := i) (p := p) dp (pp'.trans_le (mem_Ico.mp h).1) _
            (ct ((i+1)*(i+1)*d) p pp (dvd_mul_of_dvd_right (Nat.minFac_dvd d) _))
        _ ≤ (d:ℝ)⁻¹ := by
          rw [sum_Ico_sub g upper]
          have g0 : g N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
          have eq : g p = -(d:ℝ)⁻¹ := by unfold g; field_simp
          rw [eq]; linarith
    by_cases h : p*d ∈ T d
    · change ∑ n ∈ insert (p*d) (T d), f n ≤ _
      rw [insert_eq_of_mem h]
      linarith [nn (p*d)]
    · change ∑ n ∈ insert (p*d) (T d), f n ≤ _
      rw [sum_insert h]
      linarith
  rw [sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  refine (sum_le_sum_of_subset_of_nonneg (f := f) sub (fun n _ _ => nn n)).trans ?_
  refine (cover_sum _ B f nn).trans ((sum_le_sum box).trans ?_)
  rw [← mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  have e : Icc 1 N = insert 1 (Icc 2 N) := by ext n; simp only [mem_Icc,mem_insert]; omega
  rw [e,sum_insert (by simp)]
  simp

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1_H2_R2.H2 := by
  refine ⟨1/2,by norm_num,?_⟩
  intro K hk A hs _ hm mass
  let X := Real.exp (1/2 * K)
  have ex : 1 ≤ X := Real.one_le_exp_iff.mpr (by linarith)
  have b := mass_bound A ⌊X⌋₊ (Nat.floor_pos.mpr ex) (fun n hn => by
    obtain ⟨lo,_,_,sf,_,hi⟩ := hs n hn
    exact ⟨lo,Nat.le_floor hi.le,sf⟩) hm
  have h := harmonic_floor_le_one_add_log X ex
  unfold X at b h
  rw [Real.log_exp] at h
  exfalso
  linarith
