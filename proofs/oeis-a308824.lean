import OMAStatements.S_oeis_a308824

-- Adapted from @Genbox's proof. One relation for all partition lengths
-- suffices to eliminate the auxiliary generating functions.
open OMA.S_oeis_a308824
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

private def minW (l : List ℕ) : ℤ := ((l.headD 0 : ℕ):ℤ)
private def nextW (l : List ℕ) : ℤ := ((l.getD 1 0 : ℕ):ℤ)

private lemma firstPart :
    F 4 minW = X^4 * (P 4 + F 4 minW) + X * P 3 := by
  have u := linearF 4 (fun l => minW (l.map Nat.succ)) (fun _ => 1) minW 1 1 (by
    intro l hl
    match l,hl with
    | x::l,_ => simp [minW]; omega)
  unfold P
  conv_lhs => rw [splitF 3 minW,u]
  simp [minW, add_comm]

private lemma second :
    F 5 nextW = X^5 * (P 5 + F 5 nextW) + X * F 4 minW := by
  have u := linearF 5 (fun l => nextW (l.map Nat.succ)) (fun _ => 1) nextW 1 1 (by
    intro l hl
    match l,hl with
    | x::y::l,_ => simp [nextW]; omega)
  have v : (fun l => nextW (1::l)) = minW := by funext l; cases l <;> simp [nextW,minW]
  unfold P
  conv_lhs => rw [splitF 4 nextW,u,v]
  simp only [map_one]
  ring

private lemma weightCoeff (n : ℕ) : coeff n (F 5 nextW) = (a n : ℤ) := by
  simp only [F,coeff_mk,a,nextPart,lastPart,Nat.cast_sum,Nat.reduceAdd]
  iterate 4
    refine sum_congr (by ext; simp only [mem_Icc] <;> omega) (fun j hj => ?_)
  simp only [mem_Icc] at *
  rw [if_pos (by omega)]
  simp [nextW] <;> omega

-- Clear the denominator and read off coefficient n.
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308824.main := by
  intro n hn
  have e : (1-X-X^2+X^3-2*X^4+4*X^6-X^8+3*X^9-4*X^10-4*X^11+3*X^12-X^13+4*X^15-2*X^17+X^18-X^19-X^20+X^21) * (F 5 nextW) = X^5+X^8+X^11 := by
    linear_combination
      (-(X-1)^5*(X+1)^3*(X^2+1)^2*(X^4+X^3+X^2+X+1)) * second +
      (X^5*(X-1)^4*(X+1)^3*(X^2+1)^2) * parts 4 +
      (X*(X-1)^4*(X+1)^2*(X^2+1)*(X^4+X^3+X^2+X+1)) * firstPart +
      (X^5-2*X^7+X^9-2*X^10+2*X^11+2*X^12-2*X^13) * parts 3 +
      (X^2*(X-1)^2*(X+1)*(X^6+X^3+1)) * parts 2 +
      (-X^3*(X-1)*(X^6+X^3+1)) * parts 1 +
      (X^4+X^7+X^10) * parts 0 +
      (X^5+X^8+X^11) * start
  have h := congrArg (coeff n) e
  have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℤ⟦X⟧) = C (OfNat.ofNat k : ℤ) :=
    (map_ofNat C k).symm
  have xCoeff (G : ℤ⟦X⟧) : coeff n (X * G) = coeff (n-1) G := by
    simpa only [pow_one,if_pos (show 1 ≤ n by omega)] using coeff_X_pow_mul' G 1 n
  simp (disch := omega) only [add_mul,sub_mul,mul_assoc,one_mul,nc,map_add,map_sub,
    coeff_C_mul,coeff_X_pow_mul',xCoeff,coeff_X_pow,
    if_neg,if_pos,weightCoeff] at h
  linarith
