import OMAStatements.S_oeis_a269644

/-!
OEIS A269644 (R. H. Hardin, Mar 02 2016): Number of length-7 0..n arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.
Conjectures from Colin Barker, Jan 25 2019: G.f.: x*(20 + 809*x + 2736*x^2 + 1813*x^3 - 152*x^4 - 31*x^5 - 240*x^6 + 123*x^7 - 44*x^8 + 6*x^9) / (1 - x)^8. a(n) = 8*a(n-1) - 28*a(n-2) + 56*a(n-3) - 70*a(n-4) + 56*a(n-5) - 28*a(n-6) + 8*a(n-7) - a(n-8) for n>10.

Proof. The repeated values are the values of the adjacent equal pairs, in order (`reps`), and
consecutive repeated values p, c must satisfy (c : ℕ) = (p : ℕ) + 2 ∨ (p : ℕ) = (c : ℕ) + 1 (`R`). Reading the array from the left
with state (last value v, last repeated value r), G(m, v, r) counts the valid continuations by m
entries, and G(m + 1, v, r) = [R r v] G(m, v, v) + sum over a != v of G(m, a, r) (`G_succ`).
Write H(m,w) for G(m,w,some w), and U(m,r) for the sum over v of G(m,v,r).
Eliminating U(m,some w) gives a two-step recurrence on H. For the required
short lengths, only walks of at most two steps enter the sum over w.
-/

namespace OMA.S_oeis_a269644

open PowerSeries Finset


/-- The relation between consecutive repeated values. -/
def R {n : ℕ} (p c : Fin (n + 1)) : Prop := (c : ℕ) = (p : ℕ) + 2 ∨ (p : ℕ) = (c : ℕ) + 1

instance {n : ℕ} : DecidableRel (@R n) := fun p c => by unfold R; infer_instance

lemma reps_cons {m N : ℕ} (v : Fin N) (t : Fin (m + 1) → Fin N) :
    reps (Fin.cons v t : Fin (m + 2) → Fin N) = (if v = t 0 then [v] else []) ++ reps t := by
  unfold reps
  rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
  simp only [Function.comp_def,← Fin.succ_castSucc,Fin.cons_succ,Fin.castSucc_zero,Fin.cons_zero]
  by_cases h : v = t 0 <;> simp [h]

/-- The arrays continuing from last value v with last repeated value r (none: no repeat yet). -/
def Vd {m n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) (t : Fin m → Fin (n + 1)) : Prop :=
  (r.toList ++ reps (Fin.cons v t : Fin (m + 1) → Fin (n + 1))).IsChain R

instance {m n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) :
    DecidablePred (@Vd m n r v) := fun t => by unfold Vd; infer_instance

lemma chain_opt {n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) (l : List (Fin (n + 1))) :
    (r.toList ++ v :: l).IsChain R ↔ (∀ p ∈ r, R p v) ∧ (v :: l).IsChain R := by
  rcases r with _ | p
  · simp
  · simp [List.isChain_cons_cons]

lemma Vd_zero {n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) (t : Fin 0 → Fin (n + 1)) :
    Vd r v t := by
  rcases r with _ | p <;> simp [Vd, reps]

lemma Vd_cons {m n : ℕ} (r : Option (Fin (n + 1))) (v a : Fin (n + 1)) (s : Fin m → Fin (n + 1)) :
    Vd r v (Fin.cons a s : Fin (m + 1) → Fin (n + 1)) ↔
      if v = a then (∀ p ∈ r, R p v) ∧ Vd (some v) a s else Vd r a s := by
  unfold Vd
  rw [reps_cons, Fin.cons_zero]
  split_ifs with h
  · subst h
    rw [List.singleton_append, chain_opt]
    simp
  · rw [List.nil_append]

/-- G m v r: the valid continuations by m entries. -/
def G {n : ℕ} (m : ℕ) (v : Fin (n + 1)) (r : Option (Fin (n + 1))) : ℕ :=
  ((univ : Finset (Fin m → Fin (n + 1))).filter (Vd r v)).card

lemma G_zero {n : ℕ} (v : Fin (n + 1)) (r : Option (Fin (n + 1))) : G 0 v r = 1 := by
  simp [G,Vd_zero]

lemma split_sum {q : ℕ} (v : Fin q) (P : ℕ) (Q : Fin q → ℕ) :
    ∑ b : Fin q, (if b = v then P else Q b) = P + ∑ b : Fin q, (if b = v then 0 else Q b) := by
  rw [← Finset.add_sum_erase univ _ (mem_univ v),
    ← Finset.add_sum_erase univ (fun b => if b = v then 0 else Q b) (mem_univ v)]
  simp only [if_true, zero_add]
  congr 1
  refine sum_congr rfl (fun b hb => ?_)
  rw [if_neg (ne_of_mem_erase hb), if_neg (ne_of_mem_erase hb)]

lemma G_succ {n : ℕ} (m : ℕ) (v : Fin (n + 1)) (r : Option (Fin (n + 1))) :
    G (m + 1) v r = (if ∀ p ∈ r, R p v then G m v (some v) else 0) +
      ∑ a : Fin (n + 1), if a = v then 0 else G m a r := by
  rw [← split_sum]
  simp only [G,card_filter]
  rw [← (Fin.consEquiv fun _ => Fin (n+1)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  change (∑ t : Fin m → Fin (n+1), if Vd r v (Fin.cons a t) then 1 else 0) = _
  by_cases h : v = a
  · subst a
    by_cases hr : ∀ p ∈ r, R p v
    · simp only [Vd_cons,if_true,iff_true_intro hr,true_and]
    · simp only [Vd_cons,hr,if_true,if_false,false_and,sum_const_zero]
  · simp [Vd_cons,h,Ne.symm h]

lemma a_eq (n : ℕ) : a n = ∑ v : Fin (n + 1), G 6 v none := by
  simp only [a,G,card_filter]
  rw [← (Fin.consEquiv fun _ => Fin (n+1)).sum_comp,Fintype.sum_prod_type]
  rfl

lemma sum_ne (n : ℕ) (v : Fin (n + 1)) (F : Fin (n + 1) → ℤ) :
    ∑ a : Fin (n + 1), (if a = v then 0 else F a) = (∑ a : Fin (n + 1), F a) - F v := by
  rw [← Finset.add_sum_erase univ F (mem_univ v),
    ← Finset.add_sum_erase univ (fun a => if a = v then (0 : ℤ) else F a) (mem_univ v)]
  rw [if_pos rfl, zero_add, add_sub_cancel_left]
  refine sum_congr rfl (fun a ha => ?_)
  rw [if_neg (ne_of_mem_erase ha)]

def H (n m : ℕ) (w : Fin (n + 1)) : ℤ := G m w (some w)

def Kf (n : ℕ) (g : Fin (n + 1) → ℤ) (w : Fin (n + 1)) : ℤ :=
  ∑ w' : Fin (n + 1), if w' = w then 0 else if R w w' then g w' else 0

lemma Kf_add (n : ℕ) (f g : Fin (n + 1) → ℤ) (w : Fin (n + 1)) :
    Kf n (fun w' => f w' + g w') w = Kf n f w + Kf n g w := by
  unfold Kf
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl (fun w' _ => ?_)
  split_ifs <;> ring

lemma Kf_smul (n : ℕ) (c : ℤ) (f : Fin (n + 1) → ℤ) (w : Fin (n + 1)) :
    Kf n (fun w' => c * f w') w = c * Kf n f w := by
  unfold Kf
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun w' _ => ?_)
  split_ifs <;> ring

lemma H_zero (n : ℕ) (w : Fin (n + 1)) : H n 0 w = 1 := by
  simp [H, G_zero]

lemma a0_eq {n : ℕ} (w : Fin (n + 1)) (x : ℤ) : (if R w w then x else 0) = 0 := by
  simp [R]


def U (n m : ℕ) (r : Option (Fin (n+1))) : ℤ := ∑ v, (G m v r : ℤ)

lemma U_zero (n : ℕ) (r : Option (Fin (n+1))) : U n 0 r = n + 1 := by
  simp [U,G_zero]

lemma grow (n m : ℕ) (v : Fin (n+1)) (r : Option (Fin (n+1))) :
    (G (m+1) v r : ℤ) = (if ∀ p ∈ r, R p v then H n m v else 0) +
      (U n m r - G m v r) := by
  rw [G_succ]
  simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_sum,H]
  rw [sum_ne n v (fun x => (G m x r : ℤ))]
  rfl

lemma U_step (n m : ℕ) (r : Option (Fin (n+1))) :
    U n (m+1) r = (n : ℤ)*U n m r + ∑ v, if ∀ p ∈ r, R p v then H n m v else 0 := by
  unfold U
  simp only [grow,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold U
  ring

lemma H_step (n m : ℕ) (v : Fin (n+1)) :
    H n (m+1) v = U n m (some v) - H n m v := by
  unfold H
  rw [grow]
  simp only [Option.mem_def,Option.some.injEq,forall_eq',a0_eq,H]
  ring

lemma H_two (n m : ℕ) (v : Fin (n+1)) :
    H n (m+2) v = ((n : ℤ) - 1) * H n (m+1) v + (n : ℤ) * H n m v + Kf n (H n m) v := by
  have e : (∑ w, if ∀ p ∈ some v, R p w then H n m w else 0) =
      0 + Kf n (H n m) v := by
    simp only [Option.mem_def,Option.some.injEq,forall_eq']
    unfold Kf
    rw [sum_ne n v (fun w => if R v w then H n m w else 0),a0_eq]
    ring
  rw [H_step n (m+1),U_step,e,H_step n m]
  ring

lemma total (n m : ℕ) :
    U n (m+1) none = (n : ℤ)*U n m none + ∑ v, H n m v := by
  simp [U_step]


-- The two allowed displacements determine a small adjacency matrix.
def D {n : ℕ} (v w : Fin (n+1)) : ℤ :=
  (if w.val = v.val+2 then 1 else 0) + if v.val = w.val+1 then 1 else 0

def E (n : ℕ) : ℕ → Fin (n+1) → ℤ
  | 0,_ => 1
  | k+1,v => ∑ w, D v w * E n k w

lemma E_zero (n : ℕ) (v : Fin (n+1)) : E n 0 v = 1 := rfl

lemma Kf_E (n k : ℕ) (w : Fin (n+1)) :
    Kf n (E n k) w = E n (k+1) w := by
  rw [E.eq_2]
  unfold Kf
  refine sum_congr rfl fun v _ => ?_
  by_cases h : R w v <;> simp only [h,D,if_true,if_false] <;>
    unfold R at h <;> split_ifs <;> omega

def hit {n : ℕ} (v : Fin (n+1)) (l r : ℕ) : ℤ :=
  if l ≤ v.val ∧ v.val+r ≤ n then 1 else 0

lemma jump (n k b : ℕ) : (∑ w : Fin (n+1), if w.val+b = k then (1 : ℤ) else 0) =
    if b ≤ k ∧ k ≤ n+b then 1 else 0 := by
  by_cases h : b ≤ k ∧ k ≤ n+b
  · rw [if_pos h,sum_eq_single_of_mem (⟨k-b,by omega⟩ : Fin (n+1)) (mem_univ _)]
    · simp [Nat.sub_add_cancel h.1]
    · intro w _ hw
      rw [if_neg]
      exact fun e => hw (Fin.ext (by simp; omega))
  · rw [if_neg h]
    exact sum_eq_zero fun w _ => if_neg (by omega)

lemma jump0 (n k : ℕ) : (∑ w : Fin (n+1), if w.val = k then (1 : ℤ) else 0) =
    if k ≤ n then 1 else 0 := by simpa using jump n k 0

lemma row (n : ℕ) (v : Fin (n+1)) :
    (∑ w, D v w) = hit v 0 2 + hit v 1 0 := by
  unfold D hit
  rw [sum_add_distrib]
  simp_rw [show ∀ w : Fin (n+1), v.val = w.val+1 ↔ w.val+1 = v.val from fun _ => eq_comm]
  rw [jump0 n (v.val+2), jump n v.val 1]
  split_ifs <;> omega

lemma colsum (n : ℕ) (v : Fin (n+1)) :
    (∑ w, D w v) = hit v 2 0 + hit v 0 1 := by
  unfold D hit
  rw [sum_add_distrib]
  simp_rw [show ∀ w : Fin (n+1), v.val = w.val+2 ↔ w.val+2 = v.val from fun _ => eq_comm]
  rw [jump n v.val 2, jump0 n (v.val+1)]
  split_ifs <;> omega

lemma hit_mul {n : ℕ} (v : Fin (n+1)) (a b c d : ℕ) :
    hit v a b * hit v c d = hit v (max a c) (max b d) := by
  unfold hit
  split_ifs <;> omega

def cnt (n : ℕ) (s : ℤ) : ℤ := (((n : ℤ) + 1 - s).toNat : ℤ)

lemma cnt_of (n : ℕ) (s : ℤ) (h : s ≤ (n : ℤ) + 1) : cnt n s = (n : ℤ) + 1 - s := by
  unfold cnt
  exact Int.toNat_of_nonneg (by omega)


lemma hits (n l r : ℕ) : (∑ v : Fin (n+1), hit v l r) = cnt n (l+r) := by
  have h : (univ.filter (fun v : Fin (n+1) => l ≤ v.val ∧ v.val+r ≤ n)).card =
      (range (n+1-(l+r))).card := by
    apply card_bij (fun v _ => v.val-l)
    · intro v hv
      simp only [mem_filter,mem_range] at hv ⊢
      omega
    · intro v hv w hw e
      simp only [mem_filter] at hv hw
      exact Fin.ext (by omega)
    · intro k hk
      rw [mem_range] at hk
      exact ⟨⟨k+l,by omega⟩,by simp; omega,by simp⟩
  rw [card_range] at h
  simp [hit,h,cnt]
  omega

lemma W0 (n : ℕ) : (∑ w, E n 0 w) = cnt n 0 := by simp [E_zero,cnt]

lemma W1 (n : ℕ) : ∑ w : Fin (n + 1), E n 1 w = cnt n 1 + cnt n 2 := by
  simp only [E,mul_one,row,sum_add_distrib,hits]
  norm_num
  ring

lemma W2 (n : ℕ) : ∑ w : Fin (n + 1), E n 2 w = 3 * cnt n 2 + cnt n 4 := by
  simp only [E,mul_one,row]
  rw [sum_comm]
  simp only [← sum_mul,colsum,add_mul,mul_add,hit_mul,sum_add_distrib,hits]
  norm_num
  ring

lemma z0 (n : ℕ) : H n 0 = E n 0 := by
  ext w
  simp [H_zero,E_zero]

lemma z1 (n : ℕ) : H n 1 = fun w => (n : ℤ) * E n 0 w := by
  ext w
  rw [H_step,U_zero]
  simp [H_zero,E_zero]

lemma z2 (n m : ℕ) : H n (m+2) = fun v => ((n : ℤ) - 1) * H n (m+1) v +
    (n : ℤ) * H n m v + Kf n (H n m) v := funext (H_two n m)

lemma a_form (n : ℕ) : (a n : ℤ) = ((n : ℤ) + 1) * (n : ℤ) ^ 6 + (n : ℤ) ^ 0 * (((n : ℤ) ^ 5) * (∑ w : Fin (n + 1), E n 0 w) + (-1 + 2 * (n : ℤ) - 3 * (n : ℤ) ^ 2 + 4 * (n : ℤ) ^ 3) * (∑ w : Fin (n + 1), E n 1 w) + (-2 + 3 * (n : ℤ)) * (∑ w : Fin (n + 1), E n 2 w)) + (n : ℤ) ^ 1 * (((n : ℤ) ^ 4) * (∑ w : Fin (n + 1), E n 0 w) + (1 - 2 * (n : ℤ) + 3 * (n : ℤ) ^ 2) * (∑ w : Fin (n + 1), E n 1 w) + (1) * (∑ w : Fin (n + 1), E n 2 w)) + (n : ℤ) ^ 2 * (((n : ℤ) ^ 3) * (∑ w : Fin (n + 1), E n 0 w) + (-1 + 2 * (n : ℤ)) * (∑ w : Fin (n + 1), E n 1 w)) + (n : ℤ) ^ 3 * (((n : ℤ) ^ 2) * (∑ w : Fin (n + 1), E n 0 w) + (1) * (∑ w : Fin (n + 1), E n 1 w)) + (n : ℤ) ^ 4 * (((n : ℤ)) * (∑ w : Fin (n + 1), E n 0 w)) + (n : ℤ) ^ 5 * ((1) * (∑ w : Fin (n + 1), E n 0 w)) := by
  rw [a_eq,Nat.cast_sum]
  change U n 6 none = _
  rw [total n 5,total n 4,total n 3,total n 2,total n 1,total n 0,U_zero]
  simp only [Nat.reduceAdd, z0,z1,z2 n 0,z2 n 1,z2 n 2,z2 n 3, Kf_add,Kf_smul,Kf_E,sum_add_distrib,← mul_sum]
  ring

lemma a_poly (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = 13 - 37 * (n : ℚ) + 28 * (n : ℚ) ^ 2 - 22 * (n : ℚ) ^ 3 + 20 * (n : ℚ) ^ 4 + 6 * (n : ℚ) ^ 5 + 7 * (n : ℚ) ^ 6 + (n : ℚ) ^ 7 := by
  have h : (a n : ℤ) = 13 - 37 * (n : ℤ) + 28 * (n : ℤ) ^ 2 - 22 * (n : ℤ) ^ 3 + 20 * (n : ℤ) ^ 4 + 6 * (n : ℤ) ^ 5 + 7 * (n : ℤ) ^ 6 + (n : ℤ) ^ 7 := by
    rw [a_form]
    simp only [W0, W1, W2]
    rcases Nat.lt_or_ge n 3 with hs | hb
    · omega
    · simp only [cnt_of n 0 (by omega), cnt_of n 1 (by omega), cnt_of n 2 (by omega), cnt_of n 4 (by omega)]
      ring
  exact_mod_cast h

/-- Barker's g.f. -/
theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 8 =
      X * (20 + 809 * X + 2736 * X ^ 2 + 1813 * X ^ 3 - 152 * X ^ 4 - 31 * X ^ 5 - 240 * X ^ 6 + 123 * X ^ 7 - 44 * X ^ 8 + 6 * X ^ 9) := by
  have v1 : (a 1 : ℚ) = 20 := by
    have h := a_form 1
    simp only [W0, W1, W2, cnt] at h
    norm_num at h
    exact_mod_cast h
  have v2 : (a 2 : ℚ) = 969 := by
    have h := a_form 2
    simp only [W0, W1, W2, cnt] at h
    norm_num at h
    exact_mod_cast h
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 8 = A - C (8 : ℚ) * (A * X ^ 1) + C (28 : ℚ) * (A * X ^ 2) - C (56 : ℚ) * (A * X ^ 3) + C (70 : ℚ) * (A * X ^ 4) - C (56 : ℚ) * (A * X ^ 5) + C (28 : ℚ) * (A * X ^ 6) - C (8 : ℚ) * (A * X ^ 7) + A * X ^ 8 := by
    simp only [map_ofNat]
    ring
  have e2 : (X * (20 + 809 * X + 2736 * X ^ 2 + 1813 * X ^ 3 - 152 * X ^ 4 - 31 * X ^ 5 - 240 * X ^ 6 + 123 * X ^ 7 - 44 * X ^ 8 + 6 * X ^ 9) : ℚ⟦X⟧) = X ^ 1 * C (20 : ℚ) + X ^ 2 * C (809 : ℚ) + X ^ 3 * C (2736 : ℚ) + X ^ 4 * C (1813 : ℚ) - X ^ 5 * C (152 : ℚ) - X ^ 6 * C (31 : ℚ) - X ^ 7 * C (240 : ℚ) + X ^ 8 * C (123 : ℚ) - X ^ 9 * C (44 : ℚ) + X ^ 10 * C (6 : ℚ) := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk,
    coeff_C_mul]
  rcases Nat.lt_or_ge n 12 with hn|hn
  · interval_cases n <;> simp (disch := decide) only [Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true, if_false, v1, v2, a_poly] <;> norm_num
  · simp (disch := omega) only [if_pos,if_neg,a_poly]
    simp (disch := omega) only [Nat.cast_sub, Nat.cast_ofNat]
    ring

/-- Barker's recurrence. -/
theorem recur : ∀ n : ℕ, 10 < n → (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  intro n hn
  qify
  simp (disch := omega) only [a_poly]
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_ofNat]
  ring

end OMA.S_oeis_a269644

open OMA.S_oeis_a269644 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269644.main :=
  ⟨gf, recur⟩
