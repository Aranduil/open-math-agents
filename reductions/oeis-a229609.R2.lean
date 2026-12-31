import OMAStatements.S_oeis_a229609

namespace OMA.R_oeis_a229609_R2
open OMA.S_oeis_a229609 Filter Set
open Real (exp log)
open scoped Topology

private noncomputable def floorVal (i : Fin 4) : ℝ :=
  ![0.431270, 0.636059, 3.229697, 5.015914] i

private theorem ratio_antitone (r : ℕ) : Antitone (fun k : ℕ => (T r k : ℝ) / 3^(k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have base : T r (k+1) ≤ 3 * T r k := by
    change step^[k+1] (start r) ≤ 3 * step^[k] (start r)
    rw [Function.iterate_succ_apply']
    exact (Nat.findGreatest_le (P := Nat.Prime) _).trans (Nat.sub_le _ _)
  have bc : (T r (k+1) : ℝ) ≤ 3 * (T r k : ℝ) := by exact_mod_cast base
  change (T r (k+1) : ℝ) / 3^(k+1+1) ≤ (T r k : ℝ) / 3^(k+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (3 : ℝ) (k+1)]
  nlinarith [mul_le_mul_of_nonneg_right bc (show 0 ≤ (3:ℝ)^(k+1) by positivity)]

private theorem ratio_bddBelow (r : ℕ) :
    BddBelow (range (fun k : ℕ => (T r k : ℝ) / 3^(k+1))) := by
  refine ⟨0, ?_⟩
  rintro y ⟨k, rfl⟩
  positivity

private theorem row_limit (r : ℕ) : RowLimit r (⨅ k : ℕ, (T r k : ℝ) / 3^(k+1)) :=
  tendsto_atTop_ciInf (ratio_antitone r) (ratio_bddBelow r)

private theorem forward (n : ℕ) : n ≤ step n := by
  by_cases hn : n = 0
  · exact hn ▸ Nat.zero_le _
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  exact hnp.le.trans (Nat.le_findGreatest (by omega) hp)

private theorem beyond {s p : ℕ} (h : p < s) (k : ℕ) : p ≠ step^[k] s := by
  suffices s ≤ step^[k] s from (h.trans_le this).ne
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (forward _)

private theorem least_start (L : List ℕ) (a : ℕ) (ha : a.Prime)
    (fresh : ∀ s ∈ L, ∀ k : ℕ, a ≠ step^[k] s)
    (used : ∀ p : ℕ, p < a → p.Prime → ∃ s ∈ L, ∃ k : ℕ, p = step^[k] s) :
    sInf {p : ℕ | p.Prime ∧ ∀ s ∈ L, ∀ k : ℕ, p ≠ step^[k] s} = a := by
  apply IsLeast.csInf_eq
  refine ⟨⟨ha, fresh⟩, ?_⟩
  intro p hp
  by_contra! h
  obtain ⟨s, hs, k, hk⟩ := used p h hp.1
  exact hp.2 s hs k hk

private theorem s2 : step 2 = 5 := by decide
private theorem s3 : step 3 = 7 := by decide
private theorem s5 : step 5 = 13 := by decide
private theorem s7 : step 7 = 19 := by decide
private theorem s11 : step 11 = 31 := by decide
private theorem s13 : step 13 = 37 := by decide

private theorem L1 : starts 1 = [2] := by
  rw [starts, starts, least_start [] 2 (by decide) (by simp) (by
    intro p h hp
    exact (hp.two_le.not_gt h).elim)]
  rfl

private theorem L2 : starts 2 = [2, 3] := by
  rw [starts, L1, least_start [2] 3 (by decide) (by
    simp only [List.mem_singleton, forall_eq]
    rintro (_ | k)
    · decide
    · rw [Function.iterate_succ_apply, s2]
      exact beyond (by decide) k) (by
    intro p h hp
    have : p = 2 := by have := hp.two_le; omega
    exact ⟨2, by simp, 0, this⟩)]
  rfl

private theorem L3 : starts 3 = [2, 3, 11] := by
  rw [starts, L2]
  suffices h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ [2, 3], ∀ k : ℕ, p ≠ step^[k] s} = 11 by
    rw [h]; rfl
  apply least_start _ _ (by decide)
  · intro s hs k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · match k with
      | 0 | 1 => decide
      | k + 2 =>
        rw [Function.iterate_succ_apply, s2, Function.iterate_succ_apply, s5]
        exact beyond (by decide) k
    · match k with
      | 0 | 1 => decide
      | k + 2 =>
        rw [Function.iterate_succ_apply, s3, Function.iterate_succ_apply, s7]
        exact beyond (by decide) k
  · intro p h hp
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      revert hp
      interval_cases p <;> decide
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨2, by simp, 0, rfl⟩
    · exact ⟨3, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 1, s2.symm⟩
    · exact ⟨3, by simp, 1, s3.symm⟩

private theorem L4 : starts 4 = [2, 3, 11, 17] := by
  rw [starts, L3]
  suffices h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ [2, 3, 11], ∀ k : ℕ, p ≠ step^[k] s} = 17 by
    rw [h]; rfl
  apply least_start _ _ (by decide)
  · intro s hs k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · match k with
      | 0 | 1 | 2 => decide
      | k + 3 =>
        rw [Function.iterate_succ_apply, s2, Function.iterate_succ_apply, s5,
          Function.iterate_succ_apply, s13]
        exact beyond (by decide) k
    · match k with
      | 0 | 1 => decide
      | k + 2 =>
        rw [Function.iterate_succ_apply, s3, Function.iterate_succ_apply, s7]
        exact beyond (by decide) k
    · match k with
      | 0 => decide
      | k + 1 =>
        rw [Function.iterate_succ_apply, s11]
        exact beyond (by decide) k
  · intro p h hp
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      revert hp
      interval_cases p <;> decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by simp, 0, rfl⟩
    · exact ⟨3, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 1, s2.symm⟩
    · exact ⟨3, by simp, 1, s3.symm⟩
    · exact ⟨11, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 2, s5.symm.trans (congrArg step s2.symm)⟩

private theorem row0 : T 0 0 = 2 := by
  change (starts 1).getD 0 0 = _
  rw [L1]; rfl
private theorem row1 : T 1 0 = 3 := by
  change (starts 2).getD 1 0 = _
  rw [L2]; rfl
private theorem row2 : T 2 0 = 11 := by
  change (starts 3).getD 2 0 = _
  rw [L3]; rfl
private theorem row3 : T 3 0 = 17 := by
  change (starts 4).getD 3 0 = _
  rw [L4]; rfl


private theorem stepMono : Monotone step := fun _ _ h ↦
  Nat.findGreatest_mono_right Nat.Prime (by omega)

private def divisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 101, 103, 109, 139, 251, 269, 271, 293, 311, 337, 373, 421, 449, 523, 599, 683, 727, 1109, 2687, 4751]

private def composite (n : ℕ) : Bool :=
  divisors.any fun d ↦ decide (2 ≤ d ∧ d < n ∧ n % d = 0)

private theorem composite_sound {n : ℕ} (h : composite n = true) : ¬ n.Prime := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  obtain ⟨hlo, hhi, hmod⟩ := of_decide_eq_true hd
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) hlo hhi

-- Checking the open gap above q suffices to certify an upper bound on step p.
private def gap (p q : ℕ) : Bool :=
  (List.range (3 * p - 1 - q)).all fun j ↦ composite (q + 1 + j)

private theorem gap_sound {p q : ℕ} (h : gap p q = true) : step p ≤ q := by
  by_contra! hlt
  have hu : step p ≤ 3 * p - 1 := Nat.findGreatest_le _
  have hp : (step p).Prime := Nat.findGreatest_of_ne_zero
    (P := Nat.Prime) (n := 3 * p - 1) rfl (by omega)
  have hm : step p - q - 1 ∈ List.range (3 * p - 1 - q) := List.mem_range.mpr (by omega)
  have hc : composite (q + 1 + (step p - q - 1)) = true := List.all_eq_true.mp h _ hm
  rw [show q + 1 + (step p - q - 1) = step p by omega] at hc
  exact composite_sound hc hp

private def pathOK (p b : ℕ) : List ℕ → Bool
  | [] => decide (p ≤ b)
  | q :: qs => gap p q && pathOK q b qs

private theorem path_bound {p b : ℕ} (qs : List ℕ) (h : pathOK p b qs = true) :
    step^[qs.length] p ≤ b := by
  induction qs generalizing p with
  | nil => exact of_decide_eq_true h
  | cons q qs ih =>
    obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ((stepMono.iterate _) (gap_sound hg)).trans (ih ht)

set_option maxRecDepth 10000 in
private theorem hi0 : T 0 14 ≤ 6188263 := by
  change step^[14] (T 0 0) ≤ _
  rw [row0]
  exact path_bound [5, 13, 37, 109, 317, 947, 2837, 8501, 25471, 76403, 229199, 687593, 2062759, 6188263] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem hi1 : T 1 14 ≤ 9126757 := by
  change step^[14] (T 1 0) ≤ _
  rw [row1]
  exact path_bound [7, 19, 53, 157, 467, 1399, 4177, 12527, 37579, 112691, 338033, 1014089, 3042257, 9126757] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem hi2 : T 2 14 ≤ 46342633 := by
  change step^[14] (T 2 0) ≤ _
  rw [row2]
  exact path_bound [31, 89, 263, 787, 2357, 7069, 21193, 63577, 190717, 572137, 1716401, 5149189, 15447547, 46342633] (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem hi3 : T 3 14 ≤ 71972891 := by
  change step^[14] (T 3 0) ≤ _
  rw [row3]
  exact path_bound [47, 139, 409, 1223, 3659, 10973, 32917, 98737, 296201, 888557, 2665669, 7996997, 23990969, 71972891] (by decide +kernel)

private theorem finite_upper : ∀ i : Fin 4, (T i.val 14 : ℝ) / 3^15 <
    (![0.431271, 0.636060, 3.229698, 5.015915] : Fin 4 → ℝ) i := by
  intro i
  fin_cases i
  · change (T 0 14 : ℝ) / 3^15 < 0.431271
    exact (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi0) (by positivity)).trans_lt
      (by norm_num)
  · change (T 1 14 : ℝ) / 3^15 < 0.636060
    exact (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi1) (by positivity)).trans_lt
      (by norm_num)
  · change (T 2 14 : ℝ) / 3^15 < 3.229698
    exact (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi2) (by positivity)).trans_lt
      (by norm_num)
  · change (T 3 14 : ℝ) / 3^15 < 5.015915
    exact (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi3) (by positivity)).trans_lt
      (by norm_num)


private noncomputable def threshold (i : Fin 4) (j : ℕ) : ℝ :=
  floorVal i * (1 + 199/10000000000*750/(750+j))

private lemma range_start {j : ℕ} {t : ℝ} (ht : 0 ≤ t) (he : exp t = 1+(j:ℝ)/750) :
    exp (4.7*(26+2*t)^2) ≤ 2^(4590+j) := by
  have e : (t/2 + 1)^2 ≤ 1 + (j:ℝ)/750 := by
    rw [← he, show exp t = (exp (t/2))^2 by rw [sq,← Real.exp_add]; ring_nf]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have h : 4.7*(26+2*t)^2 ≤ ((4590+j:ℕ):ℝ) * log 2 := by
    push_cast
    linarith only [e, ht, sq_nonneg t, Real.log_two_gt_d9,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)]
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

private lemma range_width {w j : ℝ} (hw : 0 < w) (hj : 0 ≤ j) :
    let x := w*(1 + 199/10000000000*750/(750+(j+1)))
    let y := w*(1 + 199/10000000000*750/(750+j))
    5*y ≤ (y-x)*(exp 26 * (1+j/750)^2) ∧ x ≤ y := by
  intro x y
  have e : 190000000000 ≤ exp 26 := by
    rw [show (26:ℝ) = (26:ℕ)*1 by norm_num,Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show 2.718 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 26
    exact le_trans (by norm_num) h
  have eq : y-x = w*(199/10000000000*750) / ((750+j)*(750+(j+1))) := by
    dsimp only [y,x]
    field_simp
    ring
  have hxy : 0 ≤ y-x := by rw [eq]; positivity
  refine ⟨?_,sub_nonneg.mp hxy⟩
  refine le_trans (b := (y-x)*(190000000000 * (1+j/750)^2)) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (sq_nonneg _)) hxy)
  rw [eq]
  dsimp only [y]
  field_simp
  nlinarith [mul_nonneg hw.le hj, mul_nonneg hw.le (sq_nonneg j)]

/-- 每个目标区间都足够靠右且足够宽，可以应用无条件短区间估计。 -/

def H1 : Prop :=
  ∀ i : Fin 4, (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i ≤
    (OMA.S_oeis_a229609.T i.val 2900 : ℝ) / 3 ^ 2901 * (1 - 20 / 1000000000)

def H2 : Prop :=
  ∀ {x y L : ℝ}, 26 ≤ L → Real.exp (4.7 * L ^ 2) ≤ x →
    5 * y ≤ (y - x) * Real.exp L → x ≤ y →
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229609.main := by
  intro finite_lower interval_prime
  have intervals : ∀ (i : Fin 4) (j : ℕ), ∃ p : ℕ, p.Prime ∧
      threshold i (j+1) * 3^(2900+j+2) < (p:ℝ) ∧
      (p:ℝ) ≤ threshold i j * 3^(2900+j+2) := by
    intro i j
    have hl : 3/10 ≤ floorVal i := by fin_cases i <;> norm_num [floorVal]
    let w := floorVal i * (3:ℝ)^(2900+j+2)
    have hw : 2^(4590+j) ≤ w := by
      dsimp only [w]
      rw [pow_add (3:ℝ) (2900+j) 2, mul_left_comm]
      refine le_trans (b := (3:ℝ)^(2900+j)) ?_ ?_
      · rw [pow_add, pow_add (3:ℝ)]
        exact mul_le_mul (by exact_mod_cast (show 2^4590 ≤ (3:ℕ)^2900 by decide +kernel))
          (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity) (by positivity)
      apply le_mul_of_one_le_right (by positivity)
      linarith
    have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
    let t := log (1+(j:ℝ)/750)
    have ht : 0 ≤ t := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have he : exp t = 1+(j:ℝ)/750 := Real.exp_log (by positivity)
    let x := threshold i (j+1) * 3^(2900+j+2)
    let y := threshold i j * 3^(2900+j+2)
    have ex : x = w*(1+199/10000000000*750/(750+((j:ℝ)+1))) := by
      dsimp only [x,w,threshold]
      rw [Nat.cast_add, Nat.cast_one, mul_right_comm]
    have ey : y = w*(1+199/10000000000*750/(750+j)) := by
      dsimp only [y,w,threshold]
      rw [mul_right_comm]
    have hx : w ≤ x := by
      rw [ex]
      exact le_mul_of_one_le_right hw0.le (le_add_of_nonneg_right (by positivity))
    have hu : exp (26+2*t) = exp 26 * (1+(j:ℝ)/750)^2 := by
      rw [Real.exp_add,two_mul,Real.exp_add,he,sq]
    have hh := range_width hw0 (Nat.cast_nonneg j)
    apply interval_prime (x := x) (y := y) (L := 26+2*t)
      (by linarith) ((range_start ht he).trans (hw.trans hx))
    · rw [hu,ex,ey]
      exact hh.1
    · rw [ex,ey]
      exact hh.2
  have lower_of_intervals (i : Fin 4) (k : ℕ) :
      floorVal i ≤ (T i.val k : ℝ) / 3^(k+1) := by
    have hp : 0 < floorVal i := by fin_cases i <;> norm_num [floorVal]
    have base : threshold i 0 < (T i.val 2900 : ℝ) / 3^2901 := by
      have hl : floorVal i ≤ (T i.val 2900 : ℝ) / 3^2901 * (1-20/1000000000) :=
        finite_lower i
      rw [threshold, Nat.cast_zero]
      generalize (T i.val 2900 : ℝ) / 3^2901 = a at hl ⊢
      linarith only [hl,hp]
    have stepBound (j : ℕ) :
        threshold i j < (T i.val (2900+j) : ℝ) / 3^(2900+j+1) := by
      induction j with
      | zero => exact base
      | succ j ih =>
        obtain ⟨p, hprime, hlo, hhi⟩ := intervals i j
        have h2 : (p:ℝ) < 3 * (T i.val (2900+j) : ℝ) := by
          refine hhi.trans_lt ?_
          rw [pow_succ (3:ℝ) (2900+j+1), ← mul_assoc, mul_comm (3:ℝ) (T i.val (2900+j) : ℝ)]
          exact mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp ih) (by norm_num)
        have hnat : p < 3*T i.val (2900+j) := by exact_mod_cast h2
        have hstep : p ≤ step (T i.val (2900+j)) :=
          Nat.le_findGreatest (by omega : p ≤ 3*T i.val (2900+j)-1) hprime
        have he : T i.val (2900+j.succ) = step (T i.val (2900+j)) :=
          Function.iterate_succ_apply' step (2900+j) (start i.val)
        rw [he]
        exact (lt_div_iff₀ (by positivity)).mpr (hlo.trans_le (Nat.cast_le.mpr hstep))
    exact le_trans (b := threshold i k)
      (le_mul_of_one_le_right hp.le (by exact le_add_of_nonneg_right (by positivity)))
      ((stepBound k).le.trans (ratio_antitone i.val (by omega : k ≤ 2900+k)))
  have band (i : Fin 4) : ∃ c : ℝ, RowLimit i.val c ∧ floorVal i ≤ c ∧
      c < (![0.431271, 0.636060, 3.229698, 5.015915] : Fin 4 → ℝ) i :=
    ⟨_, row_limit i.val, le_ciInf (lower_of_intervals i),
      (ciInf_le (ratio_bddBelow i.val) 14).trans_lt (finite_upper i)⟩
  exact ⟨fun r => ⟨_, row_limit r⟩, band 0, band 1, band 2, band 3⟩

end OMA.R_oeis_a229609_R2
