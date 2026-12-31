import OMAReductions.R_oeis_a377027_c2_R2

/-!
# A quantitative prime support bound for A377027

We strengthen the target from 2k to 3k. Pay for a short run of doublings
at each first occurrence or at each return to one. For the upper bound
on distinct values, cover them by square multiples of squarefree kernels.

This follows the approach of @retiredrats and uses the recurrence facts
in the reduction.
Source: https://oeis.org/A377027
Source: https://github.com/lefttosolve2/open-math-agents/blob/0a5807bc3f8a83a21118356ba8c69f8ea12bef08/reductions/oeis-a377027-c2.R2.lean
-/

namespace PrimeSupport
open Finset OMA.S_oeis_a377027_c2 OMA.R_oeis_a377027_c2_R2

private lemma log_bound {a : ℕ → ℕ} (ha : IsA377027 a) {L n : ℕ}
    (hn : 1 ≤ n) (hN : n ≤ 2^L) : Nat.log 2 (a n) ≤ L := by
  have h := Nat.log_mono_right (b := 2) ((basic ha n hn).2.1.trans hN)
  rwa [Nat.log_pow (by decide : 1 < 2)] at h

-- Unless the count of events increases, the next value at least doubles.
private lemma potential {a : ℕ → ℕ} (ha : IsA377027 a) (L n : ℕ)
    (hn : 1 ≤ n) (hN : n ≤ 2^L) :
    n ≤ Nat.log 2 (a n) + (L+1) * (((Icc 1 (n-1)).image a).card + count a n 1) := by
  induction n with
  | zero => omega
  | succ i ih =>
    by_cases hzero : i = 0
    · subst i
      have h1 := count_pos (a := a) (show 1 ≤ 1 from le_rfl)
      rw [ha.1] at h1
      exact le_trans (Nat.mul_pos (Nat.succ_pos L) (lt_of_lt_of_le h1 (Nat.le_add_left _ _))) (Nat.le_add_left _ _)
    have hi : 1 ≤ i := by omega
    have il : i ≤ 2^L := by omega
    have prev := ih hi il
    have hlog := log_bound ha hi il
    let z := ((Icc 1 (i-1)).image a).card + count a i 1
    let y := ((Icc 1 i).image a).card + count a (i+1) 1
    change i ≤ Nat.log 2 (a i) + (L+1) * z at prev
    rw [Nat.add_sub_cancel]
    change i+1 ≤ Nat.log 2 (a (i+1)) + (L+1) * y
    have sub : (Icc 1 (i-1)).image a ⊆ (Icc 1 i).image a :=
      image_mono a (Icc_subset_Icc_right (by omega))
    have mono := card_le_card sub
    by_cases gain : z < y
    · have g := Nat.mul_le_mul_left (L+1) (show z+1 ≤ y from gain)
      rw [Nat.mul_add, mul_one] at g
      omega
    have ne : a (i+1) ≠ 1 := by
      intro e
      unfold z y at gain
      rw [count_next, if_pos e] at gain
      omega
    have cnt : 2 ≤ count a i (a i) := by
      by_contra! h
      have fresh : a i ∉ (Icc 1 (i-1)).image a := by
        intro mem
        obtain ⟨j,hj,ej⟩ := mem_image.mp mem
        obtain ⟨lo,up⟩ := mem_Icc.mp hj
        have hc : 1 < count a i (a i) := one_lt_card.mpr
          ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, le_rfl⟩, rfl⟩,
           j, mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, by omega⟩, ej⟩, by omega⟩
        omega
      have strict := card_lt_card (show (Icc 1 (i-1)).image a ⊂ (Icc 1 i).image a from
        ⟨sub,fun back => fresh (back (mem_image_of_mem a (mem_Icc.mpr ⟨hi,le_rfl⟩)))⟩)
      unfold z y at gain
      rw [count_next, if_neg ne] at gain
      omega
    have r := step ha i hi
    have le : count a i (a i) * a i ≤ i := le_of_not_gt (fun h => ne (r.2.2 cnt h))
    have doub : a i * 2 ≤ a (i+1) := by
      rw [r.2.1 cnt le, Nat.mul_comm (a i) 2]
      exact Nat.mul_le_mul_right _ cnt
    have log2 := Nat.log_mono_right (b := 2) doub
    rw [Nat.log_mul_base (by decide : 1 < 2) (Nat.ne_of_gt (basic ha i hi).1)] at log2
    have mo : z ≤ y := by
      unfold z y
      rw [count_next, if_neg ne]
      omega
    have := Nat.mul_le_mul_left (L+1) mo
    omega

private lemma distinct {a : ℕ → ℕ} (ha : IsA377027 a) (L N : ℕ)
    (hn : 1 ≤ N) (hN : N ≤ 2^L) :
    N ≤ L + (L+1) * (2 * ((Icc 1 N).image a).card + 1) := by
  have incl : Icc 1 (count a (N-1) 1) ⊆ (Icc 1 N).image a := by
    intro m hm
    obtain ⟨lo,up⟩ := mem_Icc.mp hm
    obtain ⟨j,jl,ju,eq⟩ := seen ha (N-1) m lo up
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨jl,by omega⟩,eq⟩
  have ones := card_le_card incl
  rw [Nat.card_Icc, Nat.add_sub_cancel] at ones
  have last := count_next a (N-1) 1
  rw [Nat.sub_add_cancel hn] at last
  have extra : (if a N = 1 then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  have sub : (Icc 1 (N-1)).image a ⊆ (Icc 1 N).image a :=
    image_mono a (Icc_subset_Icc_right (by omega))
  have := card_le_card sub
  exact (potential ha L N hn hN).trans
    (Nat.add_le_add (log_bound ha hn hN) (Nat.mul_le_mul_left _ (by omega)))

-- Fixing the squarefree part leaves at most B / √d choices for the square root.
private lemma cover (S : Finset ℕ) (B : ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ B^2) :
    (S.card : ℝ) ≤ B * Real.exp (∑ p ∈ S.biUnion Nat.primeFactors, (Real.sqrt p)⁻¹) := by
  let P := S.biUnion Nat.primeFactors
  let W := fun t : Finset ℕ => (B:ℝ) * ∏ p ∈ t, (Real.sqrt p)⁻¹
  let f := fun t : Finset ℕ => (Icc 1 ⌊W t⌋₊).image (fun b : ℕ => b^2 * ∏ p ∈ t, p)
  have sub : S ⊆ P.powerset.biUnion f := by
    intro n hn
    obtain ⟨pos,le⟩ := hs n hn
    obtain ⟨a,b,pa,pb,eq,sq⟩ := Nat.sq_mul_squarefree_of_pos pos
    have mem : a.primeFactors ⊆ P :=
      (Nat.primeFactors_mono (show a ∣ n by rw [← eq]; exact dvd_mul_left _ _) pos.ne').trans
        (fun p hp => mem_biUnion.mpr ⟨n,hn,hp⟩)
    refine mem_biUnion.mpr ⟨a.primeFactors, mem_powerset.mpr mem, mem_image.mpr
      ⟨b, mem_Icc.mpr ⟨pb,Nat.le_floor ?_⟩, by rw [Nat.prod_primeFactors_of_squarefree sq, eq]⟩⟩
    dsimp [W]
    rw [Finset.prod_inv_distrib, ← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree sq, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    have hsq : ((b:ℝ) * Real.sqrt a)^2 ≤ (B:ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact_mod_cast (eq.trans_le le)
    exact le_of_sq_le_sq hsq (by positivity)
  calc
    _ ≤ ((∑ t ∈ P.powerset, (f t).card : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ t ∈ P.powerset, W t := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro t ht
      have h : (f t).card ≤ ⌊W t⌋₊ := card_image_le.trans (by simp)
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by unfold W; positivity))
    _ = (B:ℝ) * ∏ p ∈ P, (1+(Real.sqrt p)⁻¹) := by rw [prod_one_add, mul_sum]
    _ ≤ _ := by
      rw [Real.exp_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply prod_le_prod (by intros; positivity)
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _

private lemma exp_bound (k : ℕ) : Real.exp (3*(k:ℝ)) ≤ ((2:ℝ)^5)^k := by
  rw [mul_comm, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  calc
    Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (3:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

private lemma slack (k : ℕ) : 4*(16*(k+1)+1) < 2^(3*k+8) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3*(k+1)+8 = 3*k+8+3 by omega, pow_add]
    norm_num
    omega

private lemma too_small {L U N D : ℕ} (u : 1 ≤ U) (ub : D ≤ U)
    (many : N ≤ L + (L+1) * (2 * D + 1)) : N ≤ U * (4*(L+1)) := by
  calc
    N ≤ L + (L+1) * (2 * D + 1) := many
    _ ≤ L + (L+1) * (2 * U + 1) := by gcongr
    _ ≤ U * (4*(L+1)) := by nlinarith [Nat.mul_le_mul_left L u]

private lemma powers (k : ℕ) :
    (2:ℕ)^(16*(k+1)) = 2^(8*(k+1)) * (2^5)^k * 2^(3*k+8) := by
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

theorem weight (a : ℕ → ℕ) (ha : IsA377027 a) (k : ℕ) :
    let S := (Icc 1 (2^(16*(k+1)))).image a
    3*(k:ℝ) ≤ ∑ p ∈ S.biUnion Nat.primeFactors, (Real.sqrt p)⁻¹ := by
  let L := 16*(k+1)
  let N := 2^L
  let S := (Icc 1 N).image a
  let B := 2^(8*(k+1))
  let U := B * (2^5)^k
  change 3*(k:ℝ) ≤ ∑ p ∈ S.biUnion Nat.primeFactors, (Real.sqrt p)⁻¹
  by_contra! small
  have sq : N = B^2 := by
    dsimp [N,L,B]
    rw [← pow_mul]
    congr 1
    omega
  have hs : ∀ n ∈ S, 0 < n ∧ n ≤ B^2 := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    obtain ⟨jl,ju⟩ := mem_Icc.mp hj
    have h := basic ha j jl
    exact ⟨h.1,h.2.1.trans (ju.trans_eq sq)⟩
  have ub : S.card ≤ U := by
    have h : (S.card:ℝ) ≤ (B:ℝ) * ((2:ℝ)^5)^k :=
      (cover S B hs).trans (mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr small.le).trans (exp_bound k)) (by positivity))
    unfold U
    exact_mod_cast h
  have u : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr (by unfold U B; positivity)
  have n : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by unfold N; positivity)
  have h : N ≤ U * (4*(L+1)) := too_small u ub (distinct ha L N n le_rfl)
  have less := Nat.mul_lt_mul_of_pos_left (slack k) u
  exact h.not_gt (less.trans_eq (powers k).symm)

end PrimeSupport

theorem OMA.solution : OMA.R_oeis_a377027_c2_R2.H1 := by
  intro a ha k
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k] : 2*(k:ℝ) ≤ 3*(k:ℝ)) (PrimeSupport.weight a ha k)
