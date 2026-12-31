import OMAStatements.S_oeis_a273310

-- Credit: @yongukpark
-- Based on @VestigeClub's proof and the finite pattern method of A273848.
open OMA.S_oeis_a273310
open Finset PowerSeries

-- Store the 5 by 5 square as a 25-bit integer. Outside it all
-- cells have the same background b.
private def pic (b : Bool) (m : ℕ) (i j : ℤ) :=
  if i.natAbs ≤ 2 ∧ j.natAbs ≤ 2 then
    m.testBit (5*(i+2).toNat + (j+2).toNat) else b

private def advance (c : ℕ) (f : ℤ → ℤ → Bool) (i j : ℤ) :=
  c.testBit ((f i j).toNat + 2*((f (i+1) j).toNat + (f (i-1) j).toNat +
    (f i (j+1)).toNat + (f i (j-1)).toNat))

private lemma seed (c : ℕ) : cell c 0 = pic false 4096 := by
  funext i j
  by_cases h : i.natAbs ≤ 2 ∧ j.natAbs ≤ 2
  · have v : ∀ x ∈ Icc (-2:ℤ) 2, ∀ y ∈ Icc (-2:ℤ) 2,
        cell 0 0 x y = pic false 4096 x y := by decide +kernel
    exact v i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
  · simp [cell,pic,h]; omega

-- Only the enlarged square can see a non-background neighbour.
private lemma step {c t m k : ℕ} {b d : Bool} (h : cell c t = pic b m)
    (bg : c.testBit (9*b.toNat) = d)
    (check : ∀ i ∈ Icc (-3:ℤ) 3, ∀ j ∈ Icc (-3:ℤ) 3,
      advance c (pic b m) i j = pic d k i j) : cell c (t+1) = pic d k := by
  change advance c (cell c t) = _
  rw [h]
  funext i j
  by_cases e : i.natAbs ≤ 3 ∧ j.natAbs ≤ 3
  · exact check i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
  · simp (disch := omega) only [advance,pic,if_neg]
    cases b <;> exact bg

private noncomputable def excess (b : Bool) (m : ℕ) : ℤ :=
  ∑ p ∈ (Icc (-2:ℤ) 2) ×ˢ (Icc (-2:ℤ) 2), ((pic b m p.1 p.2).toNat - (b.toNat:ℤ))

private lemma total {c t m : ℕ} {b : Bool} (h : cell c t = pic b m) (ht : 2 ≤ t)
    (v : ℤ) (hv : excess b m = v) :
    (onCount c t : ℤ) = v + b.toNat * (2*(t:ℤ)+1)^2 := by
  let I := Icc (-(t:ℤ)) t
  let f (p : ℤ × ℤ) := ((pic b m p.1 p.2).toNat : ℤ)
  have reindex : (onCount c t : ℤ) = ∑ p ∈ I ×ˢ I, f p := by
    unfold onCount
    rw [h]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [← sum_product']
    apply sum_nbij' (fun p : ℕ × ℕ => ((p.1:ℤ)-t,(p.2:ℤ)-t))
      (fun p : ℤ × ℤ => ((p.1+t).toNat,(p.2+t).toNat))
    all_goals
      rintro ⟨i,j⟩ h
      simp only [I,mem_product,mem_range,mem_Icc,Prod.mk.injEq] at *
    all_goals first | omega | (cases e : pic b m ((i:ℤ)-t) ((j:ℤ)-t) <;> simp [f,e])
  have sub : Icc (-2:ℤ) 2 ⊆ I := Icc_subset_Icc (by omega) (by omega)
  have e : v = ∑ p ∈ I ×ˢ I, (f p - (b.toNat:ℤ)) := by
    rw [← hv]
    apply sum_subset (product_subset_product sub sub)
    rintro ⟨i,j⟩ _ hn
    simp only [mem_product,mem_Icc] at hn
    simp [pic,show ¬(i.natAbs ≤ 2 ∧ j.natAbs ≤ 2) by omega]
  rw [reindex,e,sum_sub_distrib,sum_const,card_product,nsmul_eq_mul]
  have hI : (#I:ℤ) = 2*(t:ℤ)+1 := by simp only [I,Int.card_Icc]; omega
  rw [Nat.cast_mul,hI]
  ring

-- All these rules have the same count at odd stages from 3 onward.
-- Check both transitions of each eventual cycle on one finite square.
private def rules (c : ℕ) := c=641 ∨ c=649 ∨ c=897 ∨ c=905 ∨ c=275

set_option maxHeartbeats 1200000 in
private lemma oddStage (c : ℕ) (hc : rules c) (k : ℕ) :
    cell c (2*k+3) = pic true (if c=275 then 29197179 else 33080895) := by
  unfold rules at hc
  induction k with
  | zero =>
    have a1 : cell c 1 = pic true (if c=275 then 33412991 else 33408895) := by
      refine step (seed c) ?_ ?_ <;> rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have a2 : cell c 2 = pic (if c=275 then false else true) (if c=275 then 145536 else 33084991) := by
      refine step a1 ?_ ?_ <;> rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    refine step a2 ?_ ?_ <;> rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  | succ k ih =>
    have a4 : cell c (2*k+3+1) = pic (if c=275 then false else true) (if c=275 then 145536 else 33084991) := by
      refine step ih ?_ ?_ <;> rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    rw [show 2*k.succ+3=2*k+3+1+1 by omega]
    refine step a4 ?_ ?_ <;> rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private lemma formula (c : ℕ) (hc : rules c) (n : ℕ) (h : 1 < n) :
    (aOf c n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n - 8 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  have hm : 0 < 2^m := by positivity
  obtain ⟨k,hk⟩ : ∃ k, 2^(m+2)-1 = 2*k+3 := by
    refine ⟨2*2^m-2,?_⟩
    rw [pow_add]; norm_num; omega
  have e := total (oddStage c hc k) (by omega) (-9) (by unfold rules at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide +kernel)
  rw [← hk] at e
  unfold aOf
  rw [e,Nat.cast_sub (by rw [pow_add]; norm_num; omega)]
  push_cast
  have pow4 (r : ℕ) : (4:ℤ)^r = (2^r)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [pow4]
  norm_num [pow_add,Bool.toNat]
  ring

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273310.main := by
  have closed : ∀ n, 1 < n → (a n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n - 8 := formula 641 (by unfold rules; decide)
  have agree (c : ℕ) (hc : rules c) (n : ℕ) (h : 1 < n) : aOf c n = a n := by
    exact_mod_cast (formula c hc n h).trans (closed n h).symm
  have recu (n : ℕ) (h : 4 < n) : (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 14 * (a (n - 2) : ℤ) + 8 * (a (n - 3) : ℤ) := by
    obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
    simp (disch := omega) only [closed,Nat.add_sub_assoc,Nat.reduceSub,pow_add]
    ring
  refine ⟨?_, ?_, ?_, ?_, closed, recu, ?_⟩
  · intro n
    by_cases h : 1 < n
    · exact agree 649 (by unfold rules; decide) n h
    · interval_cases n <;> decide +kernel
  · intro n
    by_cases h : 1 < n
    · exact agree 897 (by unfold rules; decide) n h
    · interval_cases n <;> decide +kernel
  · intro n
    by_cases h : 1 < n
    · exact agree 905 (by unfold rules; decide) n h
    · interval_cases n <;> decide +kernel
  · intro n
    by_cases h : 1 < n
    · simp [agree 275 (by unfold rules; decide) n h, show n ≠ 1 by omega]
    · interval_cases n <;> decide +kernel
  · have D (F : ℚ⟦X⟧) : F * ((1-X)*(1-2*X)*(1-4*X)) =
        F - C 7*(F*X^1) + C 14*(F*X^2) - C 8*(F*X^3) := by simp only [map_ofNat]; ring
    have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k : ℚ) :=
      (map_ofNat C k).symm
    have key : A * ((1-X)*(1-2*X)*(1-4*X)) = 1 - 3 * X + 26 * X ^ 2 - 16 * X ^ 3 - 32 * X ^ 4 := by
      rw [D]
      ext n
      simp only [A,nc,map_sub,map_add,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_X_pow,coeff_C]
      by_cases h : 4 < n
      · simp (disch := omega) only [if_pos,if_neg]
        have r := congrArg (fun x : ℤ => (x:ℚ)) (recu n h)
        push_cast at r
        linarith
      · have a0 : a 0 = 1 := by decide +kernel
        have a1 : a 1 = 4 := by decide +kernel
        have cl (j : ℕ) (hj : 1 < j) : (a j : ℚ) = 4 * 4 ^ j - 4 * 2 ^ j - 8 := by
          exact_mod_cast closed j hj
        interval_cases n <;> simp (disch := decide) only [a0,a1,cl] <;> norm_num
    rw [← key,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp),mul_one]
