import OMAStatements.S_oeis_a309518

-- Adapted from @Genbox's proof. One relation for all partition lengths
-- suffices to eliminate the auxiliary generating functions.
open OMA.S_oeis_a309518
open PowerSeries Finset

-- Weighted partitions with m parts, lower bound c, and total n.
private def N : ℕ → ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | 0,n,_,w => if n=0 then w [] else 0
  | m+1,n,c,w => ∑ j ∈ Icc c (n/(m+1)), N m (n-j) j (fun l => w (j::l))

-- Add a column of height m to the diagram.
private lemma shift (m n c : ℕ) (w : List ℕ → ℤ) :
    N m (n+m) (c+1) w = N m n c (fun l => w (l.map Nat.succ)) := by
  induction m generalizing n c w with
  | zero => simp [N]
  | succ m ih =>
    rw [N,N,Nat.add_div_right _ (by omega)]
    apply sum_nbij' (fun j => j-1) (fun j => j+1)
    · intro j h; simp only [mem_Icc] at *; omega
    · intro j h; simp only [mem_Icc] at *; omega
    · intro j h; simp only [mem_Icc] at *; omega
    · simp
    · intro j h
      rw [mem_Icc] at h
      have := Nat.div_le_self n (m+1)
      rw [show n+(m+1)-j=n-(j-1)+m by omega, ← Nat.sub_add_cancel (show 1 ≤ j by omega)]
      simp only [Nat.add_sub_cancel]
      rw [ih]
      rfl

private noncomputable def F (m : ℕ) (w : List ℕ → ℤ) : ℤ⟦X⟧ :=
  mk fun n => N m n 1 w

-- Separate the diagrams beginning with a one. In the other class
-- subtract a full column, preserving the number of parts.
private lemma splitF (m : ℕ) (w : List ℕ → ℤ) :
    F (m+1) w = X^(m+1) * F (m+1) (fun l => w (l.map Nat.succ)) +
                  X * F m (fun l => w (1::l)) := by
  ext n
  unfold F
  rw [coeff_mk,map_add,coeff_X_pow_mul',coeff_mk]
  cases n with
  | zero => simp [N]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_mk]
    by_cases h : m ≤ n
    · rw [if_pos (by omega), ← shift, Nat.sub_add_cancel (by omega)]
      have e : Icc 1 ((n+1)/(m+1)) = insert 1 (Icc 2 ((n+1)/(m+1))) := by
        have g : 1 ≤ (n+1)/(m+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        ext; simp; omega
      rw [N, N,e,sum_insert (by simp),add_comm]
      rfl
    · rw [if_neg (by omega),zero_add]
      have van (k j : ℕ) (v : List ℕ → ℤ) (hj : j < k) : N k j 1 v = 0 := by
        cases k with
        | zero => omega
        | succ k => simp [N,Nat.div_eq_of_lt hj]
      rw [van _ _ _ (by omega),van _ _ _ (by omega)]

private lemma linearF (m : ℕ) (w u v : List ℕ → ℤ) (a b : ℤ)
    (h : ∀ l, l.length=m → w l = a*u l + b*v l) :
    F m w = C a * F m u + C b * F m v := by
  ext n
  simp only [F,map_add,coeff_C_mul,coeff_mk]
  generalize (1:ℕ) = c
  induction m generalizing n c w u v with
  | zero => simp [N]; split <;> simp [h [] rfl]
  | succ m ih =>
    simp only [N,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    apply ih
    intro l hl
    exact h (j::l) (by simp [hl])

private noncomputable def P (m : ℕ) := F m (fun _ => 1)

private lemma start : P 0 = 1 := by
  ext n; simp only [P,F,coeff_mk,N,coeff_one]

private lemma parts (m : ℕ) : P (m+1) = X^(m+1)*P (m+1) + X*P m := splitF m _

private lemma lastPart (n c : ℕ) (w : List ℕ → ℤ) :
    N 1 n c w = if c ≤ n then w [n] else 0 := by
  simp only [N]
  by_cases h : c ≤ n
  · rw [sum_eq_single n]
    · simp [h]
    · intro b hb hne
      simp only [mem_Icc] at hb
      simp [show n-b ≠ 0 by omega]
    · simp [h]
  · simp [Icc_eq_empty_of_lt (by omega : n<c),h]

private lemma nextPart (m n c : ℕ) (w : List ℕ → ℤ) :
    N (m+2) n c w = ∑ j ∈ Icc c (n/(m+2)), N (m+1) (n-j) j (fun l => w (j::l)) := rfl

private def wt (l : List ℕ) : ℤ := (l.map (fun x => ((x%2:ℕ) : ℤ))).sum
private noncomputable def W (m : ℕ) := F m wt

private lemma emptyWeight : W 0 = 0 := by
  ext n; simp [W,F,N,wt]

private lemma weighted (m : ℕ) :
    W (m+1) = X^(m+1) * ((m+1 : ℤ⟦X⟧)*P (m+1) - W (m+1)) + X*(P m + W m) := by
  have hw (l : List ℕ) : wt (l.map Nat.succ) = (l.length:ℤ) - wt l := by
    induction l with
    | nil => simp [wt]
    | cons x l ih =>
      simp only [wt,List.map_cons,List.sum_cons,List.length_cons] at *
      omega
  have u := linearF (m+1) (fun l => wt (l.map Nat.succ)) (fun _ => 1) wt (m+1) (-1)
    (by intro l h; rw [hw,h]; push_cast; ring)
  have v := linearF m (fun l => wt (1::l)) (fun _ => 1) wt 1 1 (by intro l _; simp [wt])
  unfold W P
  conv_lhs => rw [splitF m wt,u,v]
  simp only [map_one,map_neg,map_add,map_natCast]
  ring

set_option maxHeartbeats 1500000 in
private lemma weightCoeff (n : ℕ) : coeff n (4*P 4 - W 4) = (a n : ℤ) := by
  have h := linearF 4 (fun l => 4-wt l) (fun _ => 1) wt 4 (-1)
    (by intro l _; ring)
  unfold P W
  simp only [map_ofNat,map_neg,map_one,neg_one_mul,← sub_eq_add_neg] at h
  rw [← h]
  simp only [F,coeff_mk,a,nextPart,lastPart,Nat.cast_sum,Nat.reduceAdd]
  iterate 3
    refine sum_congr (by ext; simp only [mem_Icc] <;> omega) (fun j hj => ?_)
  simp only [mem_Icc] at *
  rw [if_pos (by omega)]
  have cp (j : ℕ) (hj : 0 < j) : (((j-1)%2 : ℕ) : ℤ) = 1 - ((j%2:ℕ) : ℤ) := by omega
  simp (disch := omega) only [Nat.cast_add,cp,wt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

-- Clear the denominator and read off coefficient n.
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a309518.main := by
  intro n hn
  have e : (1-3*X+4*X^2-4*X^3+4*X^4-4*X^5+3*X^6-X^7-X^8+3*X^9-4*X^10+4*X^11-4*X^12+4*X^13-3*X^14+X^15) * (4*P 4 - W 4) = X^5-X^6+3*X^7-3*X^8+2*X^9 := by
    apply mul_left_cancel₀ (show (X+1 : ℤ⟦X⟧) ≠ 0 by
      intro h; simpa using congrArg constantCoeff h)
    linear_combination
      (-(X-1)^4*(X+1)^2*(X^2+1)*(X^2-X+1)*(X^2+X+1)) * weighted 3 +
      (4-8*X+4*X^2-4*X^6+8*X^7-4*X^8) * parts 3 +
      (-X*(X-1)^4*(X+1)*(X^2+1)*(X^2+X+1)) * weighted 2 +
      (3*X-6*X^2+3*X^3+X^5-2*X^6+X^7+4*X^8-8*X^9+4*X^10) * parts 2 +
      (-X^2*(X-1)^4*(X+1)*(X^2+X+1)) * weighted 1 +
      (-X^2*(X-1)*(X^6-X^5+3*X^4+X^3-2*X+2)) * parts 1 +
      (-X^3*(X-1)^4*(X^2+X+1)) * weighted 0 +
      (X^3-2*X^4+3*X^5+3*X^7-4*X^8+3*X^9) * parts 0 +
      (X^5+2*X^7-X^9+2*X^10) * start +
      (-X^4*(X-1)^4*(X^2+X+1)) * emptyWeight
  generalize hu : 4*P 4 - W 4 = U at e
  have f (j : ℕ) : coeff j U = (a j : ℤ) := hu ▸ weightCoeff j
  have h := congrArg (coeff n) e
  have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℤ⟦X⟧) = C (OfNat.ofNat k : ℤ) :=
    (map_ofNat C k).symm
  have xCoeff (G : ℤ⟦X⟧) : coeff n (X * G) = coeff (n-1) G := by
    simpa only [pow_one,if_pos (show 1 ≤ n by omega)] using coeff_X_pow_mul' G 1 n
  simp (disch := omega) only [add_mul,sub_mul,mul_assoc,one_mul,nc,map_add,map_sub,
    coeff_C_mul,coeff_X_pow_mul',xCoeff,coeff_X_pow,
    if_neg,if_pos,f] at h
  linarith
