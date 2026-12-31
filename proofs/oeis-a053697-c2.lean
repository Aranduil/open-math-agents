import OMAStatements.S_oeis_a053697_c2

open OMA.S_oeis_a053697_c2
open PowerSeries

private def grow (k : ℕ) (ds : List ℕ) : List ℕ :=
  match k with
  | 0 => ds
  | k + 1 => 4 :: 8 :: grow k ds

private def flipDigit (d : ℕ) := d ^ 9 % 11

private theorem grow_digits (k : ℕ) (ds : List ℕ)
    (h : ∀ d ∈ ds, 0 < d ∧ d < 11) :
    ∀ d ∈ grow k ds, 0 < d ∧ d < 11 := by
  induction k with
  | zero => exact h
  | succ k ih => simpa [grow, or_imp, forall_and] using ih

private theorem oddStep (k : ℕ) (s t : List ℕ)
    (h : 15 + 11 * (Nat.ofDigits 11 s + Nat.ofDigits 11 (s.map flipDigit)) =
      Nat.ofDigits 11 t) :
    15 + 11 * (Nat.ofDigits 11 (grow k s) +
      Nat.ofDigits 11 ((grow k s).map flipDigit)) = Nat.ofDigits 11 (grow k t) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [grow, List.map_cons, Nat.ofDigits_cons]
    change 15 + 11 * ((4 + 11 * (8 + 11 * _)) + (3 + 11 * (7 + 11 * _))) =
      4 + 11 * (8 + 11 * _)
    omega

private theorem evenStep (k : ℕ) (s t : List ℕ)
    (h : Nat.ofDigits 11 s + Nat.ofDigits 11 (s.map flipDigit) =
      7 + 11 * Nat.ofDigits 11 t) :
    Nat.ofDigits 11 (grow k s) + Nat.ofDigits 11 ((grow k s).map flipDigit) =
      7 + 11 * Nat.ofDigits 11 (grow k t) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [grow, List.map_cons, Nat.ofDigits_cons]
    change (4 + 11 * (8 + 11 * _)) + (3 + 11 * (7 + 11 * _)) =
      7 + 11 * (4 + 11 * (8 + 11 * _))
    omega

private theorem grow_comm (k : ℕ) (s : List ℕ) :
    grow k (4 :: 8 :: s) = grow (k + 1) s := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [grow] at ih ⊢; rw [ih]

private theorem valid_odd {s : List ℕ} (h : ∀ d ∈ s, 0 < d ∧ d < 11) :
    ∀ d ∈ (7 :: s : List ℕ), 0 < d ∧ d < 11 := by
  simpa [or_imp, forall_and] using h

private theorem nextDigits {n : ℕ} {s t : List ℕ} (hn : 0 < n)
    (hs : Nat.digits 11 (v n) = s)
    (hvalid : ∀ d ∈ s, 0 < d ∧ d < 11)
    (hvalid' : ∀ d ∈ t, 0 < d ∧ d < 11)
    (ht : Nat.ofDigits 11 s + Nat.ofDigits 11 (s.map flipDigit) = Nat.ofDigits 11 t) :
    Nat.digits 11 (v (n + 1)) = t := by
  have hv : v n = Nat.ofDigits 11 s := by rw [← hs, Nat.ofDigits_digits]
  have hf : s.filter (fun d => decide (d ≠ 0)) = s :=
    List.filter_eq_self.mpr fun d hd => by simp [(hvalid d hd).1.ne']
  have hstep : v (n + 1) = v n + inv (v n) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rfl
  rw [hstep, inv, hs, hf, hv]
  change Nat.digits 11 (Nat.ofDigits 11 s + Nat.ofDigits 11 (s.map flipDigit)) = t
  rw [ht]
  exact Nat.digits_ofDigits 11 (by decide) t (fun d hd => (hvalid' d hd).2)
    (fun he => (hvalid' _ (List.getLast_mem he)).1.ne')

private theorem fromEven {n k : ℕ} {s t : List ℕ} (hn : 0 < n)
    (hs : Nat.digits 11 (v n) = grow k s)
    (vs : ∀ d ∈ s, 0 < d ∧ d < 11) (vt : ∀ d ∈ t, 0 < d ∧ d < 11)
    (ht : Nat.ofDigits 11 s + Nat.ofDigits 11 (s.map flipDigit) =
      7 + 11 * Nat.ofDigits 11 t) :
    Nat.digits 11 (v (n + 1)) = 7 :: grow k t :=
  nextDigits hn hs (grow_digits k s vs) (valid_odd (grow_digits k t vt)) (evenStep k s t ht)

private theorem fromOdd {n k : ℕ} {s t : List ℕ} (hn : 0 < n)
    (hs : Nat.digits 11 (v n) = 7 :: grow k s)
    (vs : ∀ d ∈ s, 0 < d ∧ d < 11) (vt : ∀ d ∈ t, 0 < d ∧ d < 11)
    (ht : 15 + 11 * (Nat.ofDigits 11 s + Nat.ofDigits 11 (s.map flipDigit)) =
      Nat.ofDigits 11 t) :
    Nat.digits 11 (v (n + 1)) = grow k t := by
  apply nextDigits hn hs (valid_odd (grow_digits k s vs)) (grow_digits k t vt)
  simp only [List.map_cons, Nat.ofDigits_cons]
  change 7 + 11 * Nat.ofDigits 11 (grow k s) +
    (8 + 11 * Nat.ofDigits 11 ((grow k s).map flipDigit)) = Nat.ofDigits 11 (grow k t)
  exact
    (show  (7 + 11 * Nat.ofDigits 11 (grow k s)) +
        (8 + 11 * Nat.ofDigits 11 ((grow k s).map flipDigit)) =
          Nat.ofDigits 11 (grow k t) from by have := oddStep k s t ht; omega)

private theorem block (k : ℕ) :
    Nat.digits 11 (v (8 + 6*k)) = grow k [4,8,2] ∧
    Nat.digits 11 (v (8 + 6*k + 1)) = 7 :: grow k [4,9] ∧
    Nat.digits 11 (v (8 + 6*k + 2)) = grow k [4,8,3,1] ∧
    Nat.digits 11 (v (8 + 6*k + 3)) = 7 :: grow k [4,8,2] ∧
    Nat.digits 11 (v (8 + 6*k + 4)) = grow k [4,8,4,9] ∧
    Nat.digits 11 (v (8 + 6*k + 5)) = 7 :: grow k [4,8,3,1] := by
  suffices start : ∀ k, Nat.digits 11 (v (8 + 6*k)) = grow k [4,8,2] by
    have h0 := start k
    have h1 := fromEven (by omega) h0 (by simp) (t := [4,9]) (by simp) (by decide)
    have h2 := fromOdd (by omega) h1 (by simp) (t := [4,8,3,1]) (by simp) (by decide)
    have h3 := fromEven (by omega) h2 (by simp) (t := [4,8,2]) (by simp) (by decide)
    have h4 := fromOdd (by omega) h3 (by simp) (t := [4,8,4,9]) (by simp) (by decide)
    have h5 := fromEven (by omega) h4 (by simp) (t := [4,8,3,1]) (by simp) (by decide)
    exact ⟨h0,h1,h2,h3,h4,h5⟩
  intro k
  induction k with
  | zero => decide
  | succ k h0 =>
    have h1 := fromEven (by omega) h0 (by simp) (t := [4,9]) (by simp) (by decide)
    have h2 := fromOdd (by omega) h1 (by simp) (t := [4,8,3,1]) (by simp) (by decide)
    have h3 := fromEven (by omega) h2 (by simp) (t := [4,8,2]) (by simp) (by decide)
    have h4 := fromOdd (by omega) h3 (by simp) (t := [4,8,4,9]) (by simp) (by decide)
    have h5 := fromEven (by omega) h4 (by simp) (t := [4,8,3,1]) (by simp) (by decide)
    have h6 := fromOdd (by omega) h5 (by simp) (t := [4,8,4,8,2]) (by simp) (by decide)
    rw [grow_comm] at h6
    convert h6 using 3 <;> omega

private theorem stepThree (n : ℕ) (hn : 8 ≤ n) :
    a (n+3) = 10 * a n + if n % 2 = 0 then 7 else 14 := by
  let k := (n - 8) / 6
  have hk : n = 8 + 6*k + (n - 8) % 6 := by dsimp [k]; omega
  have hr : (n-8)%6 < 6 := Nat.mod_lt _ (by decide)
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := block k
  obtain ⟨g0,g1,g2,_,_,_⟩ := block (k+1)
  have r0 : n = 8+6*k ∨ n = 8+6*k+1 ∨ n = 8+6*k+2 ∨
      n = 8+6*k+3 ∨ n = 8+6*k+4 ∨ n = 8+6*k+5 := by omega
  rcases r0 with r|r|r|r|r|r <;> rw [r] <;> unfold a
  · rw [h0, show 8+6*k+3 = 8+6*k+2+1 by omega, h3]
    rw [if_pos (by omega), Nat.ofDigits_cons, add_comm]
  · rw [h1, show 8+6*k+1+3 = 8+6*k+4 by omega, h4, grow_comm, if_neg (by omega)]
    simp only [grow, Nat.ofDigits_cons]
    omega
  · rw [h2, show 8+6*k+2+3 = 8+6*k+5 by omega, h5, if_pos (by omega)]
    rw [Nat.ofDigits_cons, add_comm]
  · rw [h3, show 8+6*k+3+3 = 8+6*(k+1) by omega, g0, if_neg (by omega)]
    simp only [grow, Nat.ofDigits_cons]
    omega
  · rw [h4, grow_comm, show 8+6*k+4+3 = 8+6*(k+1)+1 by omega, g1, if_pos (by omega)]
    rw [Nat.ofDigits_cons, add_comm]
  · rw [h5, show 8+6*k+5+3 = 8+6*(k+1)+2 by omega, g2, if_neg (by omega)]
    simp only [grow, Nat.ofDigits_cons]
    omega

private theorem recurrence (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = a (n - 2) + 10 * a (n - 3) - 10 * a (n - 5) := by
  by_cases h : 13 ≤ n
  · have h1 := stepThree (n-3) (by omega)
    have h2 := stepThree (n-5) (by omega)
    rw [show n-3+3 = n by omega] at h1
    rw [show n-5+3 = n-2 by omega, show (n-5)%2 = (n-3)%2 by omega] at h2
    omega
  · have : n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases this with rfl|rfl|rfl <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a053697_c2.main := by
  refine ⟨recurrence, ?_⟩
  let F : PowerSeries ℤ := mk (fun n => (a n : ℤ))
  change F * ((1 - X) * (1 + X) * (1 - 10 * X ^ 3)) = _
  have c2 : C (2 : ℤ) = 2 := by norm_num
  have c7 : C (7 : ℤ) = 7 := by norm_num
  have c10 : C (10 : ℤ) = 10 := by norm_num
  rw [show F * ((1-X)*(1+X)*(1-10*X^3)) =
      F - F*X^2 - (F*X^3)*C 10 + (F*X^5)*C 10 by rw [c10]; ring,
    show (X * (1+2*X+7*X^2+2*X^3-X^4+10*X^5-10*X^6+10*X^8) : PowerSeries ℤ) =
      X + C 2*X^2 + C 7*X^3 + C 2*X^4 - X^5 + C 10*X^6 - C 10*X^7 + C 10*X^9 by
        rw [c2,c7,c10]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow,
    coeff_X_pow, coeff_X]
  simp only [coeff_mul_C, coeff_mul_X_pow', F, coeff_mk]
  by_cases h : 9 < n
  · simp only [if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
      if_pos (show 5 ≤ n by omega)]
    have hn : ∀ j < 10, n ≠ j := by omega
    simp [hn _ (by decide : 1 < 10), hn _ (by decide : 2 < 10),
      hn _ (by decide : 3 < 10), hn _ (by decide : 4 < 10), hn _ (by decide : 5 < 10),
      hn _ (by decide : 6 < 10), hn _ (by decide : 7 < 10), hn _ (by decide : 9 < 10)]
    have hr := recurrence n h
    omega
  · interval_cases n <;> decide
