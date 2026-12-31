import OMAStatements.S_oeis_a286494

namespace OMA.S_oeis_a286494

open Filter Topology





/-! ### Thue-Morse -/

lemma tm_even (m : ℕ) : tm (2 * m) = tm m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp

lemma tm_odd (m : ℕ) : tm (2 * m + 1) = 1 - tm m := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2, List.count_cons_self]
  omega

lemma tm_le (n : ℕ) : tm n ≤ 1 := by
  unfold tm
  omega

/-! ### Letter changes and factors of length 2 -/

/-- The number of j < n with t(j) ≠ t(j+1). -/
def ch (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j ≠ tm (j + 1) then 1 else 0

lemma ch_succ (n : ℕ) : ch (n + 1) = ch n + if tm n ≠ tm (n + 1) then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma ch_le (n : ℕ) : ch n ≤ n := by
  induction n with
  | zero => simp [ch]
  | succ n ih => rw [ch_succ]; split_ifs <;> omega

lemma ch_two_mul (m : ℕ) : (ch (2 * m) : ℤ) = 2 * m - ch m := by
  induction m with
  | zero => simp [ch]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ch_succ, ch_succ, ch_succ m]
    rw [tm_even,tm_odd,show 2*m+1+1 = 2*(m+1) by omega,tm_even]
    have := tm_le m
    have := tm_le (m + 1)
    push_cast
    split_ifs <;> omega

lemma ch_two_mul_add_one (m : ℕ) : (ch (2 * m + 1) : ℤ) = 2 * m + 1 - ch m := by
  rw [ch_succ, tm_even, tm_odd]
  have := tm_le m
  push_cast
  rw [ch_two_mul]
  split_ifs <;> omega

/-- E(n) = 3 ch(n) - 2n. -/
def E (n : ℕ) : ℤ := 3 * (ch n : ℤ) - 2 * n

lemma E_bound (n : ℕ) : |E n| ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 2
    · interval_cases n <;> simp [E,ch,tm]
    have v := ih (n/2) (by omega)
    rw [Nat.log_of_one_lt_of_le (by decide) (by omega)]
    unfold E at v ⊢
    rw [abs_le] at v ⊢
    have a := ch_two_mul (n/2)
    have b := ch_two_mul_add_one (n/2)
    rcases (by omega : n=2*(n/2) ∨ n=2*(n/2)+1) with e|e
    · rw [← e] at a; constructor <;> omega
    · rw [← e] at b; constructor <;> omega

def c10 (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j = 1 ∧ tm (j + 1) = 0 then 1 else 0

lemma c10_succ (n : ℕ) : c10 (n + 1) = c10 n + if tm n = 1 ∧ tm (n + 1) = 0 then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma changes (n : ℕ) : 2 * c10 n + tm n = ch n := by
  induction n with
  | zero => simp [c10, ch, tm]
  | succ n ih =>
    rw [c10_succ,ch_succ]
    have := tm_le n
    have := tm_le (n+1)
    split_ifs <;> omega

/-! ### Generic limit lemma -/

lemma tendsto_log_div (K C : ℝ) :
    Tendsto (fun n : ℕ => (K * Real.logb 2 (8 * n + 8) + C) / (n : ℝ)) atTop (𝓝 0) := by
  have u : Tendsto (fun n : ℕ => 8 * (n : ℝ) + 8) atTop atTop :=
    tendsto_atTop_add_const_right _ 8 (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) (1/8) (-1) 1 (by norm_num)).comp u
  have t := (h.const_mul K).add (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [mul_zero,add_zero] at t
  apply t.congr
  intro n
  simp only [Function.comp_apply,pow_one,show (1:ℝ)/8*(8*n+8)+ -1 = n by ring]
  ring

lemma lim_of_bound {f : ℕ → ℕ} {p q K C : ℝ} (hq : 0 < q)
    (h : ∀ n : ℕ, 1 ≤ n → |q * (f n : ℝ) - p * n| ≤ K * Real.logb 2 (8 * n + 8) + C) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (p / q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ n : ℕ in atTop, ‖(f n : ℝ) / n - p / q‖ ≤
      (1 / q) * ((K * Real.logb 2 (8 * n + 8) + C) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, show (f n : ℝ) / n - p / q = (q * f n - p * n) / (q * n) by
      field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * n),
      div_le_iff₀ (by positivity)]
    have := h n hn
    calc |q * (f n : ℝ) - p * n| ≤ K * Real.logb 2 (8 * n + 8) + C := this
      _ = 1 / q * ((K * Real.logb 2 (8 * n + 8) + C) / n) * (q * n) := by field_simp
  have hlim := (tendsto_log_div K C).const_mul (1 / q)
  rw [mul_zero] at hlim
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hb hlim

/-! ### Occurrences of 001 in x -/

/-- The number of j < n with x_j x_{j+1} x_{j+2} = 001. -/
def occ (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if tm j = 0 ∧ tm (j + 1) = 0 ∧ tm (j + 2) = 1 then 1 else 0

lemma occ_succ (n : ℕ) :
    occ (n + 1) = occ n + if tm n = 0 ∧ tm (n + 1) = 0 ∧ tm (n + 2) = 1 then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma occ_two_mul (m : ℕ) : occ (2 * m) = c10 m := by
  induction m with
  | zero => simp [occ, c10]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, occ_succ, occ_succ, ih, c10_succ]
    simp only [tm_even,tm_odd,show 2*m+1+1=2*(m+1) by omega,
      show 2*m+1+2=2*(m+1)+1 by omega]
    have := tm_le m
    have := tm_le (m + 1)
    split_ifs <;> omega

lemma occ_two_mul_bound (m : ℕ) : |6 * (occ (2 * m) : ℤ) - 2 * m| ≤ 3 * Nat.log 2 m + 6 ∧
    occ (2 * m) ≤ m := by
  rw [occ_two_mul]
  have h2 := changes m
  have := tm_le m
  have hE := E_bound m
  have := ch_le m
  unfold E at hE
  rw [abs_le] at hE ⊢
  refine ⟨⟨by omega, by omega⟩, by omega⟩

/-- |6 occ(i) - i| <= 3 log2 i + 12 and 2 occ(i) <= i + 2. -/
lemma occ_bound (i : ℕ) : |6 * (occ i : ℤ) - i| ≤ 3 * Nat.log 2 i + 12 ∧ 2 * occ i ≤ i + 2 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, i = 2 * m ∨ i = 2 * m + 1 := ⟨i / 2, by omega⟩
  · obtain ⟨hb, hle⟩ := occ_two_mul_bound m
    have hlog : Nat.log 2 m ≤ Nat.log 2 (2 * m) := Nat.log_mono_right (by omega)
    rw [abs_le] at hb ⊢
    push_cast at hb ⊢
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  · obtain ⟨hb, hle⟩ := occ_two_mul_bound m
    have hs := occ_succ (2 * m)
    have hlog : Nat.log 2 m ≤ Nat.log 2 (2 * m + 1) := Nat.log_mono_right (by omega)
    rw [abs_le] at hb ⊢
    push_cast at hb ⊢
    split_ifs at hs <;> refine ⟨⟨by omega, by omega⟩, by omega⟩

/-! ### The scan -/

lemma match_odd (i : ℕ) :
    (tm (2 * i + 1) = 1 ∧ tm (2 * i + 1 + 1) = 0 ∧ tm (2 * i + 1 + 2) = 1 ∧
      tm (2 * i + 1 + 3) = 1) ↔ (tm i = 0 ∧ tm (i + 1) = 0 ∧ tm (i + 2) = 1) := by
  rw [tm_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, tm_even,
    show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, tm_odd,
    show 2 * i + 1 + 3 = 2 * (i + 2) by ring, tm_even]
  have := tm_le i
  have := tm_le (i + 1)
  have := tm_le (i + 2)
  omega

lemma no_match_even (i : ℕ) :
    ¬ (tm (2 * i) = 1 ∧ tm (2 * i + 1) = 0 ∧ tm (2 * i + 2) = 1 ∧
      tm (2 * i + 3) = 1) := by
  rw [tm_even, tm_odd, show 2 * i + 2 = 2 * (i + 1) by ring, tm_even,
    show 2 * i + 3 = 2 * (i + 1) + 1 by ring, tm_odd]
  have := tm_le i
  have := tm_le (i + 1)
  omega

lemma pos_succ (k : ℕ) : pos (k + 1) =
    if tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 1 ∧ tm (pos k + 3) = 1
      then pos k + 4 else pos k + 1 := rfl

lemma no_double (i : ℕ) (hP : tm i = 0 ∧ tm (i + 1) = 0 ∧ tm (i + 2) = 1) :
    ¬ (tm (i + 1) = 0 ∧ tm (i + 1 + 1) = 0 ∧ tm (i + 1 + 2) = 1) := by
  rw [show i + 1 + 1 = i + 2 by ring, show i + 1 + 2 = i + 3 by ring]
  omega

/-- Z(k): the number of letters 0 among the first k output letters. -/
noncomputable def Z (k : ℕ) : ℕ := Nat.count (fun j => w j = 0) k

lemma Z_succ (k : ℕ) : Z (k + 1) = Z k + if w k = 0 then 1 else 0 := by
  unfold Z
  rw [Nat.count_succ]

lemma ind_le (n : ℕ) : (if tm n = 0 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega

/-- The scan invariant. -/
lemma inv (k : ℕ) : ∃ i,
    (pos k = 2 * i ∧ (k : ℤ) = 2 * i - 3 * occ i ∧ (Z k : ℤ) = i - 0 * occ i) ∨
    (pos k = 2 * i + 1 ∧ (k : ℤ) = 2 * i + 1 - 3 * occ i ∧
      (Z k : ℤ) = i + ((if tm i = 0 then 1 else 0 : ℕ) : ℤ) - 0 * occ i) := by
  induction k with
  | zero => exact ⟨0, Or.inl ⟨rfl, by simp [occ], by simp [Z, occ]⟩⟩
  | succ k ih =>
    obtain ⟨i, ⟨hp, hk, hz⟩ | ⟨hp, hk, hz⟩⟩ := ih
    · have hm : ¬ (tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 1 ∧ tm (pos k + 3) = 1) := by rw [hp]; exact no_match_even i
      refine ⟨i, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rw [pos_succ, if_neg hm, hp]
      · push_cast; linarith
      · have hw : w k = tm i := by unfold w; rw [if_neg hm, hp, tm_even]
        rw [Z_succ, hw]
        push_cast
        linarith
    · by_cases hP : tm i = 0 ∧ tm (i + 1) = 0 ∧ tm (i + 2) = 1
      · have hm : tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 1 ∧ tm (pos k + 3) = 1 := by rw [hp]; exact (match_odd i).mpr hP
        have hc : occ (i + 2) = occ i + 1 := by
          rw [occ_succ, occ_succ, if_pos hP, if_neg (no_double i hP)]
        refine ⟨i + 2, Or.inr ⟨?_, ?_, ?_⟩⟩
        · rw [pos_succ, if_pos hm, hp]; ring
        · rw [hc]; push_cast; linarith
        · have hw : w k = 0 := by unfold w; rw [if_pos hm]
          rw [Z_succ, hw, hc, hP.2.2]
          rw [hP.1] at hz
          norm_num at hz ⊢; linarith
      · have hm : ¬ (tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 1 ∧ tm (pos k + 3) = 1) := by rw [hp]; exact fun h => hP ((match_odd i).mp h)
        have hc : occ (i + 1) = occ i := by rw [occ_succ, if_neg hP, add_zero]
        refine ⟨i + 1, Or.inl ⟨?_, ?_, ?_⟩⟩
        · rw [pos_succ, if_neg hm, hp]; ring
        · rw [hc]; push_cast; linarith
        · have hw : w k = 1 - tm i := by unfold w; rw [if_neg hm, hp, tm_odd]
          rw [Z_succ, hw, hc]
          have := tm_le i
          rcases (show tm i = 0 ∨ tm i = 1 by omega) with h | h <;> rw [h] at hz ⊢ <;>
            norm_num at hz ⊢ <;> linarith

/-- |9 Z(k) - 6 k| <= 9 log2(2k + 8) + 45. -/
lemma Z_bound (k : ℕ) : |9 * (Z k : ℤ) - 6 * k| ≤ 9 * Nat.log 2 (2 * k + 8) + 45 := by
  obtain ⟨i, ⟨hp, hk, hz⟩ | ⟨hp, hk, hz⟩⟩ := inv k
  · obtain ⟨hb, h2⟩ := occ_bound i
    have hi : i ≤ 2 * k + 8 := by omega
    have hlog : Nat.log 2 i ≤ Nat.log 2 (2 * k + 8) := Nat.log_mono_right hi
    rw [abs_le] at hb ⊢
    constructor <;> omega
  · obtain ⟨hb, h2⟩ := occ_bound i
    have hi : i ≤ 2 * k + 8 := by omega
    have hlog : Nat.log 2 i ≤ Nat.log 2 (2 * k + 8) := Nat.log_mono_right hi
    have hind := ind_le i
    generalize (if tm i = 0 then 1 else 0 : ℕ) = e at hz hind
    rw [abs_le] at hb ⊢
    constructor <;> omega

-- Every three consecutive input symbols contain both digits.
lemma triple (i : ℕ) : tm i ≠ tm (i+1) ∨ tm (i+1) ≠ tm (i+2) := by
  obtain ⟨m,rfl|rfl⟩ := i.even_or_odd'
  · rw [tm_even,tm_odd]; omega
  · rw [show 2*m+1+1=2*(m+1) by omega,show 2*m+1+2=2*(m+1)+1 by omega,tm_even,tm_odd (m+1)]
    omega

lemma gap (k : ℕ) : ∃ d, 1 ≤ d ∧ d ≤ 3 ∧ w (k + d) = 0 := by
  have miss (i : ℕ) (h : w i ≠ 0) : tm (pos i) = 1 := by
    have := tm_le (pos i)
    unfold w at h
    split at h <;> omega
  have step (i : ℕ) (h : w i ≠ 0) (_j : w (i+1) ≠ 0) :
      pos (i+1) = pos i+1 := by
    unfold w at h
    rw [pos]
    split
    next e => simp [e] at h
    next => rfl
  by_cases h1 : w (k+1)=0
  · exact ⟨1,by decide,by decide,h1⟩
  by_cases h2 : w (k+2)=0
  · exact ⟨2,by decide,by decide,h2⟩
  refine ⟨3,by decide,by decide,?_⟩
  by_contra h3
  have a := miss _ h1
  have b := miss _ h2
  have c := miss _ h3
  rw [step (k+2) h2 h3,step (k+1) h1 h2] at c
  rw [step (k+1) h1 h2] at b
  exact (triple (pos (k+1))).elim (· (a.trans b.symm)) (· (b.trans c.symm))

lemma first_letter : w 0 = 0 := by decide

lemma zeros_infinite : (Set.ofPred (fun k => w k = 0)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨d,hd,-,h⟩ := gap B
  have := hB h
  omega

lemma next_lt (k1 : ℕ) (hp1 : w k1 = 0) {m : ℕ}
    (hc1 : Nat.count (fun k => w k = 0) k1 = m) :
    Nat.nth (fun k => w k = 0) (m + 1) < k1 + 4 := by
  obtain ⟨d, hd1, hd2, hpd⟩ := gap k1
  apply Nat.nth_lt_of_lt_count
  have e1 : Nat.count (fun k => w k = 0) (k1 + 1) = m + 1 := by
    rw [Nat.count_succ, hc1, if_pos hp1]
  have e2 : Nat.count (fun k => w k = 0) (k1 + d + 1) =
      Nat.count (fun k => w k = 0) (k1 + d) + 1 := by
    rw [Nat.count_succ, if_pos hpd]
  have e3 := Nat.count_monotone (fun k => w k = 0) (show k1 + 1 ≤ k1 + d by omega)
  have e4 := Nat.count_monotone (fun k => w k = 0) (show k1 + d + 1 ≤ k1 + 4 by omega)
  omega

lemma nth_le (m : ℕ) : Nat.nth (fun k => w k = 0) m ≤ 0 + 3 * m := by
  induction m with
  | zero =>
    rw [Nat.nth_zero]
    exact Nat.sInf_le first_letter
  | succ m ih =>
    have hp1 := Nat.nth_mem_of_infinite zeros_infinite m
    have hc1 := Nat.count_nth_of_infinite zeros_infinite m
    have := next_lt _ hp1 hc1
    omega

lemma a_bound {n : ℕ} (hn : 1 ≤ n) :
    |6 * (a n : ℝ) - 9 * n| ≤ 9 * Real.logb 2 (8 * n + 8) + 63 := by
  set k := Nat.nth (fun k => w k = 0) (n - 1) with hk
  have hZ : Z k = n - 1 := Nat.count_nth_of_infinite zeros_infinite (n - 1)
  have h1 := Z_bound k
  rw [hZ] at h1
  have ha : a n = k + 1 := rfl
  have hlog : (Nat.log 2 (2*k+8) : ℝ) ≤ Real.logb 2 (8*n+8) := by
    refine (Real.natLog_le_logb _ _).trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_)
    exact_mod_cast (show 2*k+8 ≤ 8*n+8 by have := nth_le (n-1); omega)
  rw [abs_le] at h1
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [hn1] at h1
  rw [abs_le, ha]
  push_cast
  obtain ⟨hl, hu⟩ := h1
  rify at hl hu
  constructor <;> linarith

/-- Kimberling's statements: the gaps and the limit. -/
theorem conjecture : (∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2 ∨ a n - a (n - 1) = 3) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (3 / 2)) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · classical
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    set p := fun k => w k = 0 with hpdef
    have hinf := zeros_infinite
    set k1 := Nat.nth p m with hk1
    set k2 := Nat.nth p (m + 1) with hk2def
    have hp1 : p k1 := Nat.nth_mem_of_infinite hinf m
    have hc1 : Nat.count p k1 = m := Nat.count_nth_of_infinite hinf m
    have hlt : k1 < k2 := Nat.nth_strictMono hinf (by omega)
    have hk2lt : k2 < k1 + 4 := next_lt k1 hp1 (m := m) hc1
    rw [show a (m + 2 - 1) = k1 + 1 from rfl, show a (m + 2) = k2 + 1 from rfl]
    omega
  · have := lim_of_bound (f := a) (p := 9) (q := 6) (K := 9) (C := 63) (by norm_num)
      fun n hn => a_bound hn
    rw [show ((9 : ℝ) / 6) = (3 / 2) by norm_num] at this
    exact this

end OMA.S_oeis_a286494

theorem OMA.solution : type_of% @OMA.S_oeis_a286494.main :=
  OMA.S_oeis_a286494.conjecture
