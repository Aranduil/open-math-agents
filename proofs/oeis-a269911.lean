import OMAStatements.S_oeis_a269911

-- Based on @marcusbuffett's proof and the finite pattern method of A273848.
open OMA.S_oeis_a269911
open Finset PowerSeries

-- Store the 3 by 3 square as a nine-bit integer. Outside it all
-- cells have the same background b.
private def pic (b : Bool) (m : ℕ) (i j : ℤ) :=
  if i.natAbs ≤ 1 ∧ j.natAbs ≤ 1 then
    m.testBit (3*(i+1).toNat + (j+1).toNat) else b

private def advance (c : ℕ) (f : ℤ → ℤ → Bool) (i j : ℤ) :=
  c.testBit ((f i j).toNat + 2*((f (i+1) j).toNat + (f (i-1) j).toNat +
    (f i (j+1)).toNat + (f i (j-1)).toNat))

private lemma seed (c : ℕ) : cell c 0 = pic false 16 := by
  funext i j
  by_cases h : i.natAbs ≤ 1 ∧ j.natAbs ≤ 1
  · have v : ∀ x ∈ Icc (-1:ℤ) 1, ∀ y ∈ Icc (-1:ℤ) 1,
        cell 0 0 x y = pic false 16 x y := by decide +kernel
    exact v i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
  · simp [cell,pic,h]; omega

-- Only the enlarged square can see a non-background neighbour.
private lemma step {c t m k : ℕ} {b d : Bool} (h : cell c t = pic b m)
    (bg : c.testBit (9*b.toNat) = d)
    (check : ∀ i ∈ Icc (-2:ℤ) 2, ∀ j ∈ Icc (-2:ℤ) 2,
      advance c (pic b m) i j = pic d k i j) : cell c (t+1) = pic d k := by
  change advance c (cell c t) = _
  rw [h]
  funext i j
  by_cases e : i.natAbs ≤ 2 ∧ j.natAbs ≤ 2
  · exact check i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
  · simp (disch := omega) only [advance,pic,if_neg]
    cases b <;> exact bg

private noncomputable def excess (b : Bool) (m : ℕ) : ℤ :=
  ∑ p ∈ (Icc (-1:ℤ) 1) ×ˢ (Icc (-1:ℤ) 1), ((pic b m p.1 p.2).toNat - (b.toNat:ℤ))

private lemma total {c t m : ℕ} {b : Bool} (h : cell c t = pic b m) (ht : 1 ≤ t)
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
  have sub : Icc (-1:ℤ) 1 ⊆ I := Icc_subset_Icc (by omega) (by omega)
  have e : v = ∑ p ∈ I ×ˢ I, (f p - (b.toNat:ℤ)) := by
    rw [← hv]
    apply sum_subset (product_subset_product sub sub)
    rintro ⟨i,j⟩ _ hn
    simp only [mem_product,mem_Icc] at hn
    simp [pic,show ¬(i.natAbs ≤ 1 ∧ j.natAbs ≤ 1) by omega]
  rw [reindex,e,sum_sub_distrib,sum_const,card_product,nsmul_eq_mul]
  have hI : (#I:ℤ) = 2*(t:ℤ)+1 := by simp only [I,Int.card_Icc]; omega
  rw [Nat.cast_mul,hI]
  ring

private lemma periodic (t : ℕ) (h : 1 ≤ t) :
    cell 3 t = if t%2=0 then pic false 16 else pic true 341 := by
  induction t,h using Nat.le_induction with
  | base =>
    have s0 := seed 3
    have s1 : cell 3 1 = pic true 341 := step s0 (by decide) (by decide +kernel)
    exact s1
  | succ t h ih =>
    split at ih
    · rw [if_neg (by omega)]
      exact step ih (by decide) (by decide +kernel)
    · rw [if_pos (by omega)]
      exact step ih (by decide) (by decide +kernel)

private lemma closed (n : ℕ) (h : 1 ≤ n) :
    (a n : ℚ) = 4 ^ (1+n) - 2 ^ (2+n) - 3 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  have hk : 0 < 2^k := by positivity
  have ht : 1 ≤ 2^(k+1)-1 := by rw [pow_succ]; omega
  have e := periodic _ ht
  rw [if_neg (by rw [pow_succ]; omega)] at e
  rw [a,total e ht (-4) (by decide +kernel),Nat.cast_sub (by omega)]
  push_cast
  have p4 (r : ℕ) : (4:ℚ)^r = (2^r)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [p4,pow_add _ 1 (k+1),pow_add _ 2 (k+1)]
  norm_num [Bool.toNat]
  ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269911.main := by
  have recu (n : ℕ) (h : 4 ≤ n) : (a n : ℚ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
    simp (disch := omega) only [closed,Nat.add_sub_assoc,Nat.reduceSub,pow_add]
    ring
  refine ⟨closed,recu,?_⟩
  have D (F : ℚ⟦X⟧) : F * ((1-X)*(1-2*X)*(1-4*X)) =
      F - C 7*(F*X^1) + C 14*(F*X^2) - C 8*(F*X^3) := by simp only [map_ofNat]; ring
  have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k : ℚ) :=
    (map_ofNat C k).symm
  rw [D]
  ext n
  simp only [nc,map_sub,map_add,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_X_pow,coeff_C]
  by_cases h : 4 ≤ n
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [recu n h]
  · have a0 : a 0 = 1 := by decide +kernel
    interval_cases n <;> norm_num [a0,closed]
