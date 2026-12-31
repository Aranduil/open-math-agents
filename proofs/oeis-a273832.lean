import OMAStatements.S_oeis_a273832

-- Based on @jatin6's proof and the finite pattern method of A273848.
open OMA.S_oeis_a273832
open Finset

-- Store the 3 by 3 square as a nine-bit integer. Outside it all
-- cells have the same background b.
private def pic (b : Bool) (m : ℕ) (i j : ℤ) :=
  if i.natAbs ≤ 1 ∧ j.natAbs ≤ 1 then
    m.testBit (3*(i+1).toNat + (j+1).toNat) else b

private def cell (c t : ℕ) (x y : ℤ) := stateOf c t (x,y)

private def tick (c : ℕ) (f : ℤ → ℤ → Bool) (x y : ℤ) :=
  ruleOf c (f x y) ((nbrs (x,y)).countP fun p => f p.1 p.2)

private lemma seed (c : ℕ) : cell c 0 = pic false 16 := by
  funext i j
  by_cases h : i.natAbs ≤ 1 ∧ j.natAbs ≤ 1
  · have v : ∀ x ∈ Icc (-1:ℤ) 1, ∀ y ∈ Icc (-1:ℤ) 1,
        cell 0 0 x y = pic false 16 x y := by decide +kernel
    exact v i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
  · simp [cell,stateOf,pic,h]; omega

-- Only the enlarged square can see a non-background neighbour.
private lemma step {c t m k : ℕ} {b d : Bool} (h : cell c t = pic b m)
    (bg : ruleOf c b (4*b.toNat) = d)
    (check : ∀ i ∈ Icc (-2:ℤ) 2, ∀ j ∈ Icc (-2:ℤ) 2,
      tick c (pic b m) i j = pic d k i j) : cell c (t+1) = pic d k := by
  change tick c (cell c t) = _
  rw [h]
  funext i j
  by_cases e : i.natAbs ≤ 2 ∧ j.natAbs ≤ 2
  · exact check i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
  · simp (disch := omega) only [tick,nbrs,List.countP_cons,List.countP_nil,pic,if_neg]
    cases b <;> exact bg

private noncomputable def excess (b : Bool) (m : ℕ) : ℤ :=
  ∑ p ∈ (Icc (-1:ℤ) 1) ×ˢ (Icc (-1:ℤ) 1), ((pic b m p.1 p.2).toNat - (b.toNat:ℤ))

private lemma total {c t m : ℕ} {b : Bool} (h : cell c t = pic b m) (ht : 1 ≤ t)
    (v : ℤ) (hv : excess b m = v) (n : ℕ) (hn : t = 2^n-1) :
    (aOf c n : ℤ) = v + b.toNat * (2*(t:ℤ)+1)^2 := by
  let I := Icc (-(t:ℤ)) t
  let f (p : ℤ × ℤ) := ((pic b m p.1 p.2).toNat : ℤ)
  have reindex : (aOf c n : ℤ) = ∑ p ∈ I ×ˢ I, f p := by
    unfold aOf
    rw [← hn]
    have hc (x y : ℤ) : stateOf c t (x,y) = pic b m x y := congrFun (congrFun h x) y
    simp only [hc]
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

set_option maxHeartbeats 900000 in
private lemma pattern (c : ℕ) (hc : c=961 ∨ c=977 ∨ c=3) (k : ℕ) :
    cell c (2*k+3) = pic true 341 := by
  induction k with
  | zero =>
    have a1 : cell c 1 = pic true (if c=3 then 341 else 325) := by
      refine step (seed c) ?_ ?_ <;> rcases hc with rfl|rfl|rfl <;> decide +kernel
    have a2 : cell c 2 = pic (if c=3 then false else true) (if c=3 then 16 else 186) := by
      refine step a1 ?_ ?_ <;> rcases hc with rfl|rfl|rfl <;> decide +kernel
    refine step a2 ?_ ?_ <;> rcases hc with rfl|rfl|rfl <;> decide +kernel
  | succ k ih =>
    have a4 : cell c (2*k+3+1) = pic (if c=3 then false else true) (if c=3 then 16 else 170) := by
      refine step ih ?_ ?_ <;> rcases hc with rfl|rfl|rfl <;> decide +kernel
    rw [show 2*k.succ+3=2*k+3+1+1 by omega]
    refine step a4 ?_ ?_ <;> rcases hc with rfl|rfl|rfl <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a273832.main := by
  have st (t : ℕ) : state t = stateOf 961 t := by
    induction t with
    | zero => rfl
    | succ t ih => funext p; simp only [state,stateOf,ih]; rfl
  have eq (n : ℕ) : a n = aOf 961 n := by simp only [a,aOf,st]
  have cl (c : ℕ) (hc : c=961 ∨ c=977 ∨ c=3) (n : ℕ) (h : 1 < n) :
      (aOf c n : ℤ) = 4*4^n - 4*2^n - 3 := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    have hm : 0 < 2^m := by positivity
    obtain ⟨k,hk⟩ : ∃ k, 2*k+3=2^(m+2)-1 := by
      refine ⟨2*2^m-2,?_⟩
      rw [pow_add]; norm_num; omega
    rw [total (pattern c hc k) (by omega) (-4) (by decide +kernel) _ hk,hk,
      Nat.cast_sub (by rw [pow_add]; norm_num; omega)]
    have p4 (j : ℕ) : (4:ℤ)^j = (2^j)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    rw [p4]
    push_cast
    norm_num [Bool.toNat]; ring
  refine ⟨fun n => ?_,fun n h => ?_,fun n h => ?_⟩
  · by_cases h : 1 < n
    · rw [eq]
      exact_mod_cast (cl 977 (by decide) n h).trans (cl 961 (by decide) n h).symm
    · interval_cases n <;> decide +kernel
  · rw [eq]
    exact_mod_cast (cl 961 (by decide) n h).trans (cl 3 (by decide) n h).symm
  · rw [eq]
    exact_mod_cast cl 961 (by decide) n h
