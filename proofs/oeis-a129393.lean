import OMAStatements.S_oeis_a129393

open OMA.S_oeis_a129393 PowerSeries Finset

-- Uniqueness follows from the six possible pairs of consecutive differences.
private theorem uniqueRows {T U : ℕ → ℕ → ℤ}
    (ht : IsA129392 T) (hu : IsA129392 U) : T = U := by
  obtain ⟨toff, te, ts, tr⟩ := ht
  obtain ⟨uoff, ue, us, ur⟩ := hu
  funext r
  induction r with
  | zero =>
    funext c
    cases c with
    | zero => rw [(te 0).1, (ue 0).1]
    | succ c => rw [toff _ _ (by omega), uoff _ _ (by omega)]
  | succ r ih =>
    let d (c : ℕ) := T (r+1) c - U (r+1) c
    have d0 : d 0 = 0 := by simp [d, (te _).1, (ue _).1]
    have step (i : ℕ) (hi : i < 2*r+1) : d (i+1+1) = d (i+1)-d i := by
      have t := tr (r+1) (i+1) (by omega) (by omega) (by omega)
      have u := ur (r+1) (i+1) (by omega) (by omega) (by omega)
      simp [ih] at t u
      unfold d
      omega
    have mid : d (r+1) = 2*d r := by
      have e : d (r+1+1) = d r := by
        unfold d
        rw [show r+1+1 = 2*(r+1)-r by omega, ts _ _ (by omega), us _ _ (by omega)]
      have := step r (by omega)
      omega
    have orbit (i : ℕ) (hi : i ≤ 2*r+1) :
        (d i = 0 ∧ (d (i+1) = d 1 ∨ d (i+1) = -d 1)) ∨
        ((d i = d 1 ∨ d i = -d 1) ∧ (d (i+1) = d i ∨ d (i+1) = 0)) := by
      induction i with
      | zero => exact Or.inl ⟨d0, Or.inl rfl⟩
      | succ i hyp =>
        have := step i (by omega)
        specialize hyp (by omega)
        omega
    have d1 : d 1 = 0 := by have := orbit r (by omega); omega
    funext c
    by_cases hc : c ≤ 2*r+1
    · apply sub_eq_zero.mp
      change d c = 0
      have := orbit c hc
      omega
    · by_cases eq : c = 2*(r+1)
      · rw [eq, (te _).2, (ue _).2]
      · rw [toff _ _ (by omega), uoff _ _ (by omega)]

-- Coordinates of t^i in the basis (1,t), with t² = -3t-4.
private def v : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | i+1 => (-4*(v i).2, (v i).1-3*(v i).2)

-- Twice the entry at column 2i of row i+j, in symmetric form.
private def B (i j : ℕ) : ℤ :=
  2*(v i).1-3*(v i).2 + (2*(v j).1-3*(v j).2) -
  (2*(v i).1*(v j).1 - 3*((v i).1*(v j).2+(v j).1*(v i).2) + 8*(v i).2*(v j).2)

private def E (i j : ℕ) := B i j / 2
private def O (i j : ℕ) := E i (j+1) + E (i+1) j + E i j

private theorem doubleE (i j : ℕ) : 2*E i j = B i j := by
  have parity (m : ℕ) : ∃ a b : ℤ, (v (m+1)).1 = 2*a ∧ (v (m+1)).2 = 2*b+1 := by
    induction m with
    | zero => exact ⟨0,0,rfl,rfl⟩
    | succ m ih =>
      obtain ⟨a,b,ha,hb⟩ := ih
      refine ⟨-2*(v (m+1)).2, a-3*b-2, ?_, ?_⟩
      · change -4*(v (m+1)).2 = _; ring
      change (v (m+1)).1-3*(v (m+1)).2 = _
      omega
  unfold E B
  cases i with
  | zero => simp only [v]; ring_nf; omega
  | succ i =>
    cases j with
    | zero => simp only [v]; ring_nf; omega
    | succ j =>
      obtain ⟨_,_,a,b⟩ := parity i
      obtain ⟨_,_,c,d⟩ := parity j
      rw [a,b,c,d]
      ring_nf
      omega

private theorem symE (i j : ℕ) : E i j = E j i := by
  unfold E
  congr 1
  unfold B
  ring

private theorem nextE (i j : ℕ) :
    E (i+1) (j+1) = O i (j+1) + O (i+1) j + O i j := by
  apply mul_left_cancel₀ (a := (2 : ℤ)) (by norm_num)
  simp only [O, mul_add, doubleE, B, v]
  ring

private def T (r c : ℕ) : ℤ :=
  if 2*r < c then 0 else
    if c%2 = 0 then E (c/2) (r-c/2) else O (c/2) (r-c/2-1)

private theorem evenT (r c i j : ℕ) (h : c = 2*i) (s : r = i+j) :
    T r c = E i j := by
  simp only [T, if_neg (by omega : ¬2*r < c), if_pos (by omega : c%2 = 0)]
  congr 1 <;> omega

private theorem oddT (r c i j : ℕ) (h : c = 2*i+1) (s : r = i+j+1) :
    T r c = O i j := by
  simp only [T, if_neg (by omega : ¬2*r < c), if_neg (by omega : c%2 ≠ 0)]
  congr 1 <;> omega

private theorem valid : IsA129392 T := by
  refine ⟨fun r c h => by simp [T,h], ?_, ?_, ?_⟩
  · intro r
    rw [evenT r 0 0 r rfl (by omega), evenT r (2*r) r 0 rfl rfl, symE r]
    have h := doubleE 0 r
    simp only [B, v] at h
    omega
  · intro r c hc
    let i := c/2
    let j := (2*r-c)/2
    by_cases h : c%2 = 0
    · rw [evenT r c i j (by omega) (by omega), evenT r (2*r-c) j i (by omega) (by omega), symE]
    · rw [oddT r c i j (by omega) (by omega), oddT r (2*r-c) j i (by omega) (by omega)]
      unfold O
      rw [symE j, symE (j+1), symE j]
      ring
  · intro r c hr hc hb
    let i := (c-1)/2
    let j := (2*r-c-1)/2
    by_cases h : c%2 = 0
    · rw [evenT r c (i+1) (j+1) (by omega) (by omega),
        oddT r (c-1) i (j+1) (by omega) (by omega),
        oddT r (c+1) (i+1) j (by omega) (by omega),
        oddT (r-1) (c-1) i j (by omega) (by omega), nextE]
    · rw [oddT r c i j (by omega) (by omega),
        evenT r (c-1) i (j+1) (by omega) (by omega),
        evenT r (c+1) (i+1) j (by omega) (by omega),
        evenT (r-1) (c-1) i j (by omega) (by omega)]
      rfl

-- Summing the interior recurrence leaves only the first non-edge column.
private theorem rowStep (n : ℕ) :
    rowSum T (n+1) + rowSum T n = 2*O 0 n := by
  let f := T (n+1)
  let m := 2*n+1
  have b : f 1 = O 0 n := oddT (n+1) 1 0 n rfl (by omega)
  have e : f m = f 1 := by
    unfold f
    rw [show m = 2*(n+1)-1 by omega, valid.2.2.1 _ _ (by omega)]
  have sum : (∑ i ∈ range m, f (i+1)) =
      (∑ i ∈ range m, f i) + (∑ i ∈ range m, f (i+2)) + rowSum T n := by
    unfold rowSum
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simpa [f] using valid.2.2.2 (n+1) (i+1) (by omega) (by omega) (by omega)
  have all : rowSum T (n+1) = ∑ i ∈ range (m+2), f i := by
    unfold rowSum f
    rw [show 2*(n+1)+1 = m+2 by omega]
  have first := sum_range_succ' f (m+1)
  have second := sum_range_succ' (fun i => f (i+1)) m
  have last := sum_range_succ (fun i => f (i+1)) m
  have final := sum_range_succ f (m+1)
  have penult := sum_range_succ f m
  have edge : f 0 = f (m+1) := by
    unfold f
    rw [show m+1 = 2*(n+1) by omega, (valid.2.1 _).1, (valid.2.1 _).2]
  linarith

private theorem rows (n : ℕ) : 2*rowSum T n = 1+(v n).1+9*(v n).2 := by
  induction n with
  | zero => norm_num [rowSum, T, E, B, v]
  | succ n ih =>
    have h := rowStep n
    simp only [O, mul_add, doubleE, B, v] at h
    rw [v]
    dsimp
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a129393.main := by
  refine ⟨⟨T,valid,fun U h => uniqueRows h valid⟩, ?_⟩
  intro U h
  rw [uniqueRows h valid]
  have recu (n : ℕ) : rowSum T (n+3) = -2*rowSum T (n+2)-rowSum T (n+1)+4*rowSum T n := by
    have a := rows (n+3)
    have b := rows (n+2)
    have c := rows (n+1)
    simp only [v] at a b c
    linarith [rows n]
  refine ⟨recu, ?_⟩
  rw [show (X-1)*(4*X^2+3*X+1 : ℤ⟦X⟧) = 4*X^3-X^2-2*X-1 by ring]
  have a0 := rows 0
  have a1 := rows 1
  have a2 := rows 2
  norm_num [v] at a0 a1 a2
  ext n
  rcases n with _|_|_|n <;>
    simp [← map_ofNat C, -eq_intCast, sub_mul, mul_assoc, pow_succ, coeff_X, recu] <;> linarith
