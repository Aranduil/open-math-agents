import OMAReductions.R_oeis_a384537_R1_H1_R1_H1_R1

open OMA.S_oeis_a384537

namespace DavisInterval

-- Factor list and digit-count lemmas adapted from my proof of H1, PR #405060.

-- Validate a list of prime factors with multiplicities, then encode the
-- distinct factors in order, inserting exactly the exponents above one.
def tokens (l : List ℕ) : List ℕ :=
  l.dedup.flatMap fun p =>
    let e := l.count p
    if 1 < e then [p, e] else [p]

def valid (l : List ℕ) : Bool :=
  l.all (fun p => decide p.Prime) && decide (l.Pairwise (· ≤ ·))

theorem tokens_eq {l : List ℕ} (h : valid l = true) :
    tokens l = factorTokens l.prod := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have he : l = l.prod.primeFactorsList :=
    (Nat.primeFactorsList_unique rfl h.1).eq_of_pairwise' h.2
      (Nat.primeFactorsList_sorted _).pairwise
  have hs : l.prod.primeFactors.sort (· ≤ ·) = l.dedup := by
    have hd : l.dedup.toFinset = l.toFinset := by ext; simp
    rw [← Nat.toFinset_factors, ← he, ← hd]
    exact (List.toFinset_sort (· ≤ ·) (List.nodup_dedup l)).mpr
      (h.2.sublist (List.dedup_sublist l))
  unfold factorTokens tokens
  rw [hs]
  simp_rw [← Nat.primeFactorsList_count_eq, ← he]

def width (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t => if t = 0 then 0 else width b k (t / b) + 1

theorem width_eq {b : ℕ} (hb : 1 < b) (k t : ℕ) (ht : t ≤ k) :
    width b k t = (Nat.digits b t).length := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by omega
    simp [this, width]
  | succ k ih =>
    by_cases hz : t = 0
    · simp [hz, width]
    have hp : 0 < t := by omega
    have hl := Nat.div_lt_self hp hb
    rw [width, if_neg hz, Nat.digits_def' hb hp, List.length_cons, ih _ (by omega)]

def value (b : ℕ) (ts : List ℕ) : ℕ :=
  ts.foldl (fun x t => x * b ^ width b t t + t) 0

theorem value_eq {b : ℕ} (hb : 1 < b) (ts : List ℕ) :
    value b ts = concatenate b ts := by
  unfold value concatenate
  simp_rw [fun t => width_eq hb t t le_rfl]

-- The final token congruence from A384537, using the R1 append lemma
-- by @iamxoghks. For 0 < t < n this also excludes every base above n.
theorem final_mod (b : ℕ) {t : ℕ} (ht : 0 < t) (xs : List ℕ) :
    concatenate b (xs ++ [t]) % b = t % b := by
  have hw : (Nat.digits b t).length ≠ 0 := by
    simpa using (Nat.digits_ne_nil_iff_ne_zero (b := b)).mpr ht.ne'
  have hd : b ∣ concatenate b xs * b ^ (Nat.digits b t).length :=
    dvd_mul_of_dvd_right (dvd_pow_self _ hw) _
  rw [OMA.DavisWidth.concatenate_append_singleton, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]

def screen (n : ℕ) (ts : List ℕ) : Bool :=
  match ts.reverse with
  | [] => false
  | t :: _ =>
    decide (0 < t ∧ t < n) &&
      (List.range (n+1)).all fun b =>
        decide (b < 2) || n % b != t % b || value b ts != n || decide (n = 256 ∧ b = 124)

theorem screen_sound {n b : ℕ} {ts : List ℕ} (h : screen n ts = true)
    (hb : 2 ≤ b) (hv : concatenate b ts = n) : n = 256 ∧ b = 124 := by
  unfold screen at h
  split at h
  · contradiction
  next t xs he =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hr : ts = xs.reverse ++ [t] := by
      simpa using congrArg List.reverse he
    have hm : n % b = t % b := by
      rw [← hv, hr, final_mod b h.1.1]
    have hbn : b ≤ n := by
      by_contra! hnb
      rw [Nat.mod_eq_of_lt hnb, Nat.mod_eq_of_lt (h.1.2.trans hnb)] at hm
      exact h.1.2.ne hm.symm
    have hx := List.all_eq_true.mp h.2 b (List.mem_range.mpr (by omega))
    simpa [show ¬ b < 2 by omega, hm, value_eq (show 1 < b by omega), hv] using hx

def test (l : List ℕ) : Bool :=
  valid l && (decide l.prod.Prime || screen l.prod (tokens l))

def rows : List (List ℕ) :=
  [[151], [2,2,2,19], [3,3,17], [2,7,11], [5,31], [2,2,3,13], [157], [2,79], [3,53], [2,2,2,2,2,5],
   [7,23], [2,3,3,3,3], [163], [2,2,41], [3,5,11], [2,83], [167], [2,2,2,3,7], [13,13], [2,5,17],
   [3,3,19], [2,2,43], [173], [2,3,29], [5,5,7], [2,2,2,2,11], [3,59], [2,89], [179], [2,2,3,3,5],
   [181], [2,7,13], [3,61], [2,2,2,23], [5,37], [2,3,31], [11,17], [2,2,47], [3,3,3,7], [2,5,19],
   [191], [2,2,2,2,2,2,3], [193], [2,97], [3,5,13], [2,2,7,7], [197], [2,3,3,11], [199], [2,2,2,5,5],
   [3,67], [2,101], [7,29], [2,2,3,17], [5,41], [2,103], [3,3,23], [2,2,2,2,13], [11,19], [2,3,5,7],
   [211], [2,2,53], [3,71], [2,107], [5,43], [2,2,2,3,3,3], [7,31], [2,109], [3,73], [2,2,5,11],
   [13,17], [2,3,37], [223], [2,2,2,2,2,7], [3,3,5,5], [2,113], [227], [2,2,3,19], [229], [2,5,23],
   [3,7,11], [2,2,2,29], [233], [2,3,3,13], [5,47], [2,2,59], [3,79], [2,7,17], [239], [2,2,2,2,3,5],
   [241], [2,11,11], [3,3,3,3,3], [2,2,61], [5,7,7], [2,3,41], [13,19], [2,2,2,31], [3,83], [2,5,5,5],
   [251], [2,2,3,3,7], [11,23], [2,127], [3,5,17], [2,2,2,2,2,2,2,2], [257], [2,3,43], [7,37], [2,2,5,13],
   [3,3,29], [2,131], [263], [2,2,2,3,11], [5,53], [2,7,19], [3,89], [2,2,67], [269], [2,3,3,3,5],
   [271], [2,2,2,2,17], [3,7,13], [2,137], [5,5,11], [2,2,3,23], [277], [2,139], [3,3,31], [2,2,2,5,7],
   [281], [2,3,47], [283], [2,2,71], [3,5,19], [2,11,13], [7,41], [2,2,2,2,2,3,3], [17,17], [2,5,29],
   [3,97], [2,2,73], [293], [2,3,7,7], [5,59], [2,2,2,37], [3,3,3,11], [2,149], [13,23], [2,2,3,5,5]]

set_option maxRecDepth 4096 in
theorem covers : rows.map List.prod = List.range' 151 150 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem checked : rows.all test = true := by decide +kernel

theorem classify {n b : ℕ} (hl : 150 < n) (hr : n ≤ 300) :
    IsDavisIn n b ↔ n = 256 ∧ b = 124 := by
  refine ⟨fun hb => ?_, ?_⟩
  swap
  · rintro ⟨rfl, rfl⟩
    refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have ht : factorTokens 256 = [2,8] :=
      (tokens_eq (l := [2,2,2,2,2,2,2,2]) (by decide +kernel)).symm.trans (by decide +kernel)
    rw [ht, ← value_eq (by decide : 1 < 124)]
    decide +kernel
  obtain ⟨hb, _, hnpr, hv⟩ := hb
  have hm : n ∈ rows.map List.prod := by
    rw [covers, List.mem_range']
    exact ⟨n - 151, by omega, by omega⟩
  obtain ⟨l, hrow, rfl⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp checked l hrow
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [← tokens_eq h.1] at hv
  exact screen_sound (h.2.resolve_left hnpr) hb hv

end DavisInterval

theorem OMA.solution : OMA.R_oeis_a384537_R1_H1_R1_H1_R1.H2 := by
  intro n b c hl hr hbc _ _ _ _ _ _ _ _ _ _ _ _ _ hb hc _
  exact hbc.ne (((DavisInterval.classify hl hr).mp hb).2.trans
    ((DavisInterval.classify hl hr).mp hc).2.symm)
