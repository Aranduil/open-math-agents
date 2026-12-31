import OMAStatements.S_oeis_a229607

namespace OMA.R_oeis_a229607_R2
open OMA.S_oeis_a229607 Filter Set
open Real (exp log)
open scoped Topology

private noncomputable def floorVal (i : Fin 4) : ℝ :=
  ![0.303976, 4.249137, 6.857407, 12.235210] i

private theorem ratio_antitone (r : ℕ) : Antitone (fun k : ℕ => (T r k : ℝ) / 2^(k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have base : T r (k+1) ≤ 2 * T r k := by
    change step^[k+1] (start r) ≤ 2 * step^[k] (start r)
    rw [Function.iterate_succ_apply']
    exact (Nat.findGreatest_le (P := Nat.Prime) _).trans (Nat.sub_le _ _)
  have bc : (T r (k+1) : ℝ) ≤ 2 * (T r k : ℝ) := by exact_mod_cast base
  change (T r (k+1) : ℝ) / 2^(k+1+1) ≤ (T r k : ℝ) / 2^(k+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (2 : ℝ) (k+1)]
  nlinarith [mul_le_mul_of_nonneg_right bc (show 0 ≤ (2:ℝ)^(k+1) by positivity)]

private theorem ratio_bddBelow (r : ℕ) :
    BddBelow (range (fun k : ℕ => (T r k : ℝ) / 2^(k+1))) := by
  refine ⟨0, ?_⟩
  rintro y ⟨k, rfl⟩
  positivity

private theorem row_limit (r : ℕ) : RowLimit r (⨅ k : ℕ, (T r k : ℝ) / 2^(k+1)) :=
  tendsto_atTop_ciInf (ratio_antitone r) (ratio_bddBelow r)


private noncomputable def nextStart (ss : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, p ≠ step^[k] s}

private theorem orbit_mono (s : ℕ) (hs : s ≤ step s) :
    Monotone (fun k : ℕ ↦ step^[k] s) := by
  have hm : Monotone step := fun _ _ h ↦ Nat.findGreatest_mono_right Nat.Prime (by omega)
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply]
  exact hm.iterate k hs

private theorem next_eq (ss : List ℕ) (p cut : ℕ) (hp : p.Prime)
    (hl : ∀ x : Fin p, x.val.Prime →
      ss.any (fun s ↦ (List.range cut).any (fun k ↦ x.val == step^[k] s)) = true)
    (hu : ss.all (fun s ↦ decide (s ≤ step s ∧ p < step^[cut] s) &&
      (List.range cut).all (fun k ↦ p != step^[k] s)) = true) :
    nextStart ss = p := by
  let S : Set ℕ := {x | x.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, x ≠ step^[k] s}
  have hpS : p ∈ S := by
    refine ⟨hp, ?_⟩
    intro s hs k
    have h := List.all_eq_true.mp hu s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
    by_cases hk : k < cut
    · exact h.2 k (List.mem_range.mpr hk)
    · exact (h.1.2.trans_le (orbit_mono s h.1.1 (by omega : cut ≤ k))).ne
  change sInf S = p
  apply le_antisymm (Nat.sInf_le hpS)
  by_contra! hx
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨p, hpS⟩
  have h := hl ⟨sInf S, hx⟩ hm.1
  simp only [List.any_eq_true, beq_iff_eq] at h
  obtain ⟨s, hs, k, _, he⟩ := h
  exact hm.2 s hs k he

private theorem starts_one : starts 1 = [2] := by
  change [] ++ [nextStart []] = _
  rw [next_eq [] 2 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

private theorem starts_two : starts 2 = [2, 11] := by
  change starts 1 ++ [nextStart (starts 1)] = _
  rw [starts_one, next_eq [2] 11 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

set_option maxRecDepth 20000 in
private theorem starts_three : starts 3 = [2, 11, 17] := by
  change starts 2 ++ [nextStart (starts 2)] = _
  rw [starts_two, next_eq [2, 11] 17 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

set_option maxRecDepth 20000 in
private theorem starts_four : starts 4 = [2, 11, 17, 29] := by
  change starts 3 ++ [nextStart (starts 3)] = _
  rw [starts_three, next_eq [2, 11, 17] 29 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl


private theorem stepMono : Monotone step := fun _ _ h ↦
  Nat.findGreatest_mono_right Nat.Prime (by omega)

-- Trial divisors for the composite integers in the gaps used below.
private def divisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   103, 107, 109, 113, 127, 137, 151, 167, 173, 179, 181, 191, 223, 229, 241, 251, 263, 307, 313,
   331, 359, 367, 401, 499, 569, 571, 769, 907, 1013, 1021, 1061, 1093, 1109, 1171, 1307, 1319,
   1409, 1489, 1571, 1627, 1933, 1999, 2887, 4049, 4273, 5987, 7537, 12109, 13831]

private def composite (n : ℕ) : Bool :=
  divisors.any fun d ↦ decide (2 ≤ d ∧ d < n ∧ n % d = 0)

private theorem composite_sound {n : ℕ} (h : composite n = true) : ¬ n.Prime := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  obtain ⟨hlo, hhi, hmod⟩ := of_decide_eq_true hd
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) hlo hhi

-- Checking the open gap above q suffices to certify an upper bound on step p.
private def gap (p q : ℕ) : Bool :=
  (List.range (2 * p - 1 - q)).all fun j ↦ composite (q + 1 + j)

private theorem gap_sound {p q : ℕ} (h : gap p q = true) : step p ≤ q := by
  by_contra! hlt
  have hu : step p ≤ 2 * p - 1 := Nat.findGreatest_le _
  have hp : (step p).Prime := Nat.findGreatest_of_ne_zero
    (P := Nat.Prime) (n := 2 * p - 1) rfl (by omega)
  have hm : step p - q - 1 ∈ List.range (2 * p - 1 - q) := List.mem_range.mpr (by omega)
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

private def row0 : List ℕ :=
  [3, 5, 7, 13, 23, 43, 83, 163, 317, 631, 1259, 2503, 5003, 9973, 19937, 39869, 79699, 159389,
   318751, 637499, 1274989, 2549951, 5099893, 10199767]

private theorem bound0 : step^[24] 2 ≤ 10199767 :=
  path_bound row0 (by decide)

private def row1 : List ℕ :=
  [19, 37, 73, 139, 277, 547, 1093, 2179, 4357, 8713, 17419, 34819, 69623, 139241, 278479, 556957,
   1113899, 2227789, 4455569, 8911103, 17822183, 35644363, 71288717, 142577423, 285154817]

private theorem bound1 : step^[25] 11 ≤ 285154817 :=
  path_bound row1 (by decide)

private def row2 : List ℕ :=
  [31, 61, 113, 223, 443, 883, 1759, 3517, 7027, 14051, 28099, 56197, 112363, 224717, 449419,
   898823, 1797641, 3595271, 7190537, 14381041, 28762081, 57524111, 115048217, 230096423]

private theorem bound2 : step^[24] 17 ≤ 230096423 :=
  path_bound row2 (by decide)

private def row3 : List ℕ :=
  [53, 103, 199, 397, 787, 1571, 3137, 6271, 12541, 25073, 50131, 100237, 200467, 400931, 801859,
   1603711, 3207397, 6414787, 12829573, 25659107, 51318209, 102636403, 205272803, 410545549]

private theorem bound3 : step^[24] 29 ≤ 410545549 :=
  path_bound row3 (by decide)

private theorem ratio_bound {r k b : ℕ} (hk : k ≤ 36) (h : T r k ≤ b) :
    (T r 36 : ℝ) / 2 ^ 37 ≤ (b : ℝ) / 2 ^ (k + 1) :=
  (ratio_antitone r hk).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

private theorem finite_upper : ∀ i : Fin 4, (T i.val 36 : ℝ) / 2^37 < (![0.303977, 4.249138, 6.857408, 12.235211] : Fin 4 → ℝ) i := by
  intro i
  fin_cases i
  · have hs : start 0 = 2 := by
      change (starts 1).getD 0 0 = _
      rw [starts_one]
      rfl
    have h : T 0 24 ≤ 10199767 := by simpa only [T, hs] using bound0
    exact (ratio_bound (by decide) h).trans_lt (by norm_num)
  · have hs : start 1 = 11 := by
      change (starts 2).getD 1 0 = _
      rw [starts_two]
      rfl
    have h : T 1 25 ≤ 285154817 := by simpa only [T, hs] using bound1
    exact (ratio_bound (by decide) h).trans_lt (by norm_num)
  · have hs : start 2 = 17 := by
      change (starts 3).getD 2 0 = _
      rw [starts_three]
      rfl
    have h : T 2 24 ≤ 230096423 := by simpa only [T, hs] using bound2
    exact (ratio_bound (by decide) h).trans_lt (by norm_num)
  · have hs : start 3 = 29 := by
      change (starts 4).getD 3 0 = _
      rw [starts_four]
      rfl
    have h : T 3 24 ≤ 410545549 := by simpa only [T, hs] using bound3
    exact (ratio_bound (by decide) h).trans_lt (by norm_num)



private noncomputable def threshold (i : Fin 4) (j : ℕ) : ℝ :=
  floorVal i * (1 + 199/10000000000*750/(750+j))

private lemma range_start {j : ℕ} {t : ℝ} (ht : 0 ≤ t) (he : exp t = 1+(j:ℝ)/750) :
    exp (4.7*(26+2*t)^2) ≤ 2^(4600+j) := by
  have e : (t/2 + 1)^2 ≤ 1 + (j:ℝ)/750 := by
    rw [← he, show exp t = (exp (t/2))^2 by rw [sq,← Real.exp_add]; ring_nf]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have h : 4.7*(26+2*t)^2 ≤ ((4600+j:ℕ):ℝ) * log 2 := by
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


def H1 : Prop :=
  ∀ i : Fin 4, (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i ≤
    ((OMA.S_oeis_a229607.T i.val 4600 : ℝ) / 2 ^ 4601) * (1 - (20 : ℝ) / 1000000000)

def H2 : Prop :=
  ∀ {x y L : ℝ}, 26 ≤ L → Real.exp (4.7 * L ^ 2) ≤ x →
    5 * y ≤ (y - x) * Real.exp L → x ≤ y →
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229607.main := by
  intro finite_lower interval_prime
  have intervals : ∀ (i : Fin 4) (j : ℕ), ∃ p : ℕ, p.Prime ∧
      threshold i (j+1) * 2^(4600+j+2) < (p:ℝ) ∧
      (p:ℝ) ≤ threshold i j * 2^(4600+j+2) := by
    intro i j
    have hl : 3/10 ≤ floorVal i := by fin_cases i <;> norm_num [floorVal]
    let w := floorVal i * (2:ℝ)^(4600+j+2)
    have hw : 2^(4600+j) ≤ w := by
      dsimp only [w]
      rw [pow_add (2:ℝ) (4600+j) 2, mul_left_comm]
      apply le_mul_of_one_le_right (by positivity)
      linarith
    have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
    let t := log (1+(j:ℝ)/750)
    have ht : 0 ≤ t := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have he : exp t = 1+(j:ℝ)/750 := Real.exp_log (by positivity)
    let x := threshold i (j+1) * 2^(4600+j+2)
    let y := threshold i j * 2^(4600+j+2)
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
      floorVal i ≤ (T i.val k : ℝ) / 2^(k+1) := by
    have hp : 0 < floorVal i := by fin_cases i <;> norm_num [floorVal]
    have base : threshold i 0 < (T i.val 4600 : ℝ) / 2^4601 := by
      have hl : floorVal i ≤ (T i.val 4600 : ℝ) / 2^4601 * (1-20/1000000000) :=
        finite_lower i
      rw [threshold, Nat.cast_zero]
      generalize (T i.val 4600 : ℝ) / 2^4601 = a at hl ⊢
      linarith only [hl,hp]
    have stepBound (j : ℕ) :
        threshold i j < (T i.val (4600+j) : ℝ) / 2^(4600+j+1) := by
      induction j with
      | zero => exact base
      | succ j ih =>
        obtain ⟨p, hprime, hlo, hhi⟩ := intervals i j
        have h2 : (p:ℝ) < 2 * (T i.val (4600+j) : ℝ) := by
          refine hhi.trans_lt ?_
          rw [pow_succ (2:ℝ) (4600+j+1), ← mul_assoc, mul_comm (2:ℝ) (T i.val (4600+j) : ℝ)]
          exact mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp ih) (by norm_num)
        have hnat : p < 2*T i.val (4600+j) := by exact_mod_cast h2
        have hstep : p ≤ step (T i.val (4600+j)) :=
          Nat.le_findGreatest (by omega : p ≤ 2*T i.val (4600+j)-1) hprime
        have he : T i.val (4600+j.succ) = step (T i.val (4600+j)) :=
          Function.iterate_succ_apply' step (4600+j) (start i.val)
        rw [he]
        exact (lt_div_iff₀ (by positivity)).mpr (hlo.trans_le (Nat.cast_le.mpr hstep))
    exact le_trans (b := threshold i k)
      (le_mul_of_one_le_right hp.le (by exact le_add_of_nonneg_right (by positivity)))
      ((stepBound k).le.trans (ratio_antitone i.val (by omega : k ≤ 4600+k)))
  have band (i : Fin 4) : ∃ c : ℝ, RowLimit i.val c ∧ floorVal i ≤ c ∧
      c < (![0.303977, 4.249138, 6.857408, 12.235211] : Fin 4 → ℝ) i :=
    ⟨_, row_limit i.val, le_ciInf (lower_of_intervals i),
      (ciInf_le (ratio_bddBelow i.val) 36).trans_lt (finite_upper i)⟩
  exact ⟨fun r => ⟨_, row_limit r⟩, band 0, band 1, band 2, band 3⟩

end OMA.R_oeis_a229607_R2
