import OMAStatements.S_oeis_a280399

namespace OMA.S_oeis_a280399

open PowerSeries







/-- Number of rows of length m that pass the scan from the state (q, p, k, e). -/
def N (q : Option (Fin 3)) (p : Fin 3) (k e m : ℕ) : ℕ :=
  ∑ y : Fin m → Fin 3, if ok q p k e (List.ofFn y) = true then 1 else 0

theorem sum_cons (m : ℕ) (f : List (Fin 3) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 3, f (List.ofFn x) =
      ∑ c : Fin 3, ∑ y : Fin m → Fin 3, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

theorem N_zero (q : Option (Fin 3)) (p : Fin 3) (k e : ℕ) :
    N q p k e 0 = if e + lastBad q p = 1 then 1 else 0 := by
  by_cases h : e + lastBad q p = 1 <;> simp [N, ok, h]

theorem N_succ (q : Option (Fin 3)) (p : Fin 3) (k e m : ℕ) :
    N q p k e (m + 1) = ∑ c : Fin 3, if c.val ≤ k ∧ e + bad q p c ≤ 1 then
      N (some p) c (max k (c.val + 1)) (e + bad q p c) m else 0 := by
  have h := sum_cons m (fun l => if ok q p k e l = true then 1 else 0)
  unfold N
  rw [h]
  apply Finset.sum_congr rfl
  intro c _
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, ← and_assoc]
  split <;> simp [*]

/-- Counts by class: s0 from (none, 0, 1, 0), s7 from (some 0, 0, 1, 0), s9 and s10 from
(some v, v, k, e) with k >= 2 and e = 0, 1, s12 and s13 from (some q, p, k, e) with p ≠ q,
k >= 2 and e = 1, 0. -/
structure S where
  s0 : ℕ
  s7 : ℕ
  s9 : ℕ
  s10 : ℕ
  s12 : ℕ
  s13 : ℕ

def st : ℕ → S
  | 0 => ⟨0, 0, 0, 1, 0, 1⟩
  | m + 1 =>
    let s := st m
    ⟨s.s7 + s.s12, s.s7 + s.s13, s.s9 + 2 * s.s13, s.s10 + 2 * s.s12, s.s10, s.s9 + 2 * s.s12⟩

set_option maxHeartbeats 950000 in
theorem N_eq (m : ℕ) :
    N none 0 1 0 m = (st m).s0 ∧ N (some 0) 0 1 0 m = (st m).s7 ∧
      (∀ (v : Fin 3) (k : ℕ), 2 ≤ k → N (some v) v k 0 m = (st m).s9) ∧
      (∀ (v : Fin 3) (k : ℕ), 2 ≤ k → N (some v) v k 1 m = (st m).s10) ∧
      (∀ (q p : Fin 3) (k : ℕ), 2 ≤ k → p ≠ q → N (some q) p k 1 m = (st m).s12) ∧
      (∀ (q p : Fin 3) (k : ℕ), 2 ≤ k → p ≠ q → N (some q) p k 0 m = (st m).s13) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, fun v k _ => ?_, fun v k _ => ?_, fun q p k _ hpq => ?_,
      fun q p k _ hpq => ?_⟩
    all_goals try simp [N_zero,lastBad,st,Ne.symm hpq]
    all_goals simp [N_zero,lastBad,st]
  | succ m ih =>
    obtain ⟨h0, h7, h9, h10, h12, h13⟩ := ih
    refine ⟨?_, ?_, fun v k hk => ?_, fun v k hk => ?_, fun q p k hk hpq => ?_,
      fun q p k hk hpq => ?_⟩
    all_goals rw [N_succ]
    all_goals try fin_cases v
    all_goals try fin_cases q <;> fin_cases p <;> simp at hpq
    all_goals simp (disch:=first | decide | omega) [Fin.sum_univ_three,bad,h7,h9,h10,h12,h13,st] <;> (try split_ifs) <;> omega

theorem a_succ (n : ℕ) : a (n + 1) = (st n).s0 := by
  have h := sum_cons n (fun l => if valid l = true then 1 else 0)
  unfold a
  rw [Finset.card_filter, h, Fin.sum_univ_three]
  simp only [valid]
  simp
  rw [← (N_eq n).1, N, Finset.card_filter]

/-- The defect of Barker's recurrence, in terms of the counts s0 = a(. + 1). -/
def B (j : ℕ) : ℚ :=
  (st (j + 4)).s0 - 2 * (st (j + 3)).s0 - 3 * (st (j + 2)).s0 + 4 * (st (j + 1)).s0 +
    4 * (st j).s0

theorem B_step (j : ℕ) : B (j + 2) = B (j + 1) := by
  simp only [B, st]
  push_cast
  ring

theorem B_zero (j : ℕ) : B (j + 1) = 0 := by
  induction j with
  | zero => norm_num [B,st]
  | succ j ih => rw [B_step, ih]

theorem recurrence (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℚ) = 2 * a (n - 1) + 3 * a (n - 2) - 4 * a (n - 3) - 4 * a (n - 4) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  have h := B_zero j
  rw [show j + 6 - 1 = j + 4 + 1 by omega, show j + 6 - 2 = j + 3 + 1 by omega,
    show j + 6 - 3 = j + 2 + 1 by omega, show j + 6 - 4 = j + 1 + 1 by omega,
    show j + 6 = j + 5 + 1 by omega]
  simp only [a_succ]
  simp only [B] at h
  rw [show j + 1 + 4 = j + 5 by ring, show j + 1 + 3 = j + 4 by ring,
    show j + 1 + 2 = j + 3 by ring] at h
  linarith

theorem a_vals : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 2 ∧ a 4 = 2 ∧ a 5 = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [a_succ] <;> rfl

lemma coeff_gf (n : ℕ) : coeff n gf = if n = 0 then 0 else (a n : ℚ) := by simp [gf]

/-- Barker's g.f.: 2x^3(1 - x - x^2)/((1 + x)^2(1 - 2x)^2), in Q[[x]]. -/
theorem gf_eq : gf = 2 * X ^ 3 * (1 - X - X ^ 2) * ((1 + X) ^ 2 * (1 - 2 * X) ^ 2)⁻¹ := by
  set D : ℚ⟦X⟧ := (1 + X) ^ 2 * (1 - 2 * X) ^ 2 with hD
  have hden : constantCoeff D ≠ 0 := by rw [hD]; simp
  obtain ⟨v1, v2, v3, v4, v5⟩ := a_vals
  have key : gf * D = 2 * X ^ 3 * (1 - X - X ^ 2) := by
    have e : gf * D = gf - C 2 * (gf * X ^ 1) - C 3 * (gf * X ^ 2) + C 4 * (gf * X ^ 3) +
        C 4 * (gf * X ^ 4) := by
      rw [hD]; simp only [map_ofNat]; ring
    have en : (2 : ℚ⟦X⟧) * X ^ 3 * (1 - X - X ^ 2) = C 2 * X ^ 3 - C 2 * X ^ 4 - C 2 * X ^ 5 := by
      simp only [map_ofNat]; ring
    rw [e, en]
    ext n
    simp only [map_sub, map_add, coeff_mul_X_pow', coeff_gf, coeff_C_mul]
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> simp [v1, v2, v3, v4, v5] <;> norm_num
    · have hr := recurrence n hn
      simp (disch:=omega) only [if_pos,if_neg,coeff_C]
      linarith
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ hden, mul_one]

def F (n : ℕ) : ℚ := 8 * ((-1) ^ (1 + n) + 2 ^ n) + 3 * (-8 * (-1) ^ n + 2 ^ n) * n

theorem F_rec (j : ℕ) :
    F (j + 6) = 2 * F (j + 5) + 3 * F (j + 4) - 4 * F (j + 3) - 4 * F (j + 2) := by
  simp only [F]
  push_cast
  ring

theorem closed_int (j : ℕ) :
    108 * (a (j + 2) : ℚ) = F (j + 2) ∧ 108 * (a (j + 3) : ℚ) = F (j + 3) ∧
      108 * (a (j + 4) : ℚ) = F (j + 4) ∧ 108 * (a (j + 5) : ℚ) = F (j + 5) := by
  induction j with
  | zero =>
    obtain ⟨-, v2, v3, v4, v5⟩ := a_vals
    simp only [zero_add, v2, v3, v4, v5, F]
    norm_num
  | succ j ih =>
    obtain ⟨h2, h3, h4, h5⟩ := ih
    refine ⟨h3, h4, h5, ?_⟩
    have hr := recurrence (j + 6) (by omega)
    change (a (j+6):ℚ) = 2*a (j+5)+3*a (j+4)-4*a (j+3)-4*a (j+2) at hr
    show 108 * (a (j + 6) : ℚ) = F (j + 6)
    rw [hr, F_rec]
    linear_combination 2 * h5 + 3 * h4 - 4 * h3 - 4 * h2

/-- Barker's closed form, for n > 1. -/
theorem closed_form (n : ℕ) (hn : 1 < n) :
    (a n : ℚ) = (8 * ((-1) ^ (1 + n) + 2 ^ n) + 3 * (-8 * (-1) ^ n + 2 ^ n) * n) / 108 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have h := (closed_int j).1
  unfold F at h
  linear_combination h / 108

end OMA.S_oeis_a280399

open OMA.S_oeis_a280399 in
theorem OMA.solution : type_of% @OMA.S_oeis_a280399.main :=
  ⟨gf_eq, closed_form⟩
