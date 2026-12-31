import OMAReductions.R_oeis_a000959_R5_H1_R1_H2_R1_H2_R1

-- Source: OEIS A000959, Eric Desbiaux's comment of March 25, 2010.
-- Credit: @dotneet, PR 385704, for the pivot and backwards-window machinery.
-- In 500..998 the sharp uniform prefix length is 17.
namespace LuckyEdge17
open OMA.S_oeis_a000959 OMA.R_oeis_a000959_R5_H1_R1 Finset

-- Undo deletions in reverse chronological order. When every p-th
-- position is removed, index i came from i + i / (p - 1).
private def entry : List ℕ → ℕ → ℕ
  | [], i => 2*i+1
  | p::ps, i => entry ps (i + i/(p-1))

private def valid : List ℕ → Bool
  | [] => true
  | p::ps => (p == entry ps (ps.length+1)) && valid ps

private lemma correct (ps : List ℕ) (ok : valid ps = true) (i : ℕ) :
    s ps.length i = entry ps i := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    rw [valid, Bool.and_eq_true, beq_iff_eq] at ok
    rw [List.length_cons, s, ih ok.2 (ps.length+1), ← ok.1, ih ok.2, entry]


-- Reverse order of the first 152 sieving numbers; the next one is 1009.
private def pivots : List ℕ :=
  [997,993,991,981,979,975,961,957,937,933,931,927,925,903,897,895,
   885,883,873,867,855,841,831,823,819,805,801,787,781,777,769,745,
   741,739,735,729,727,723,717,699,693,685,679,673,655,651,645,643,
   639,631,621,619,615,613,601,591,583,579,577,559,553,541,537,535,
   529,519,517,511,495,489,487,483,477,475,463,451,433,429,427,421,
   415,409,399,393,391,385,367,361,357,349,339,331,327,321,319,307,
   303,297,289,285,283,273,267,261,259,241,237,235,231,223,219,211,
   205,201,195,193,189,171,169,163,159,151,141,135,133,129,127,115,
   111,105,99,93,87,79,75,73,69,67,63,51,49,43,37,33,
   31,25,21,15,13,9,7,3]

private def value (i : ℕ) : ℤ := entry pivots i

private lemma value_eq (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 1000) : value i = b 2 i := by
  have ok : valid pivots = true := by decide +kernel
  have next : entry pivots (pivots.length + 1) = 1009 := by decide +kernel
  have stable : i < s pivots.length (pivots.length + 1) - 1 := by
    rw [correct _ ok, next]
    omega
  rw [b, if_neg (by omega), if_neg (by omega), lucky_eq_s_of_lt _ _ stable, correct _ ok]
  rfl

-- Read a window from right to left. The head of every successive
-- difference row then lies on the same antidiagonal.
private def window (f : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | i, 0 => [f i]
  | i, h+1 => f i :: window f (i-1) h

private def diff : List ℤ → List ℤ
  | x::y::ys => |x-y| :: diff (y::ys)
  | _ => []

private def total : ℕ → List ℤ → ℤ
  | 0, _ => 0
  | h+1, xs => let ys := diff xs; ys.headD 0 + total h ys

private lemma first (f : ℕ → ℤ) (i h : ℕ) :
    (window f i h).headD 0 = f i := by cases h <;> rfl

private lemma step (t h i : ℕ) (hi : h ≤ i) :
    diff (window (gilbreath (b 2) t) (i+1) (h+1)) =
      window (gilbreath (b 2) (t+1)) i h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    cases i with
    | zero => omega
    | succ i =>
      change gilbreath (b 2) (t+1) (i+1) ::
        diff (window (gilbreath (b 2) t) (i+1) (h+1)) = _
      rw [ih i (by omega)]
      rfl

private lemma total_eq (h t i : ℕ) (hi : h ≤ i) :
    total h (window (gilbreath (b 2) t) (i+1) h) =
      ∑ j ∈ range h, gilbreath (b 2) (t+1+j) (i-j) := by
  induction h generalizing i t with
  | zero => simp [total]
  | succ h ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [total]
      rw [step t h (i+1) (by omega), first, ih (t+1) i (by omega), sum_range_succ']
      rw [add_comm]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.add_zero]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show t+1+1+j = t+1+(j+1) by omega]

private lemma agrees (h i : ℕ) (lo : h + 3 ≤ i) (hi : i ≤ 1000) :
    window value i h = window (gilbreath (b 2) 0) i h := by
  induction h generalizing i with
  | zero =>
    rw [window, window, value_eq i (by omega) hi, gilbreath]
  | succ h ih =>
    rw [window, window, value_eq i (by omega) hi, ih (i-1) (by omega) (by omega)]
    rfl


-- Five bits per index, least significant first. Every entry is checked.
private def depth (i : ℕ) : ℕ :=
  let code : ℕ := 0x1c22088210ac26084210202108c220100208501104011046208ca00844128824084240840402001084420880408802090400c001184211042200822284221802108c24084400b0210942400422088020202008c2408801184230880508021088215844100c25004230042208c2408424004240844118c2018423088220b4014802110021084a109001010210b02108c210882f0042228022084a108401104211046201c21084212004110462088230848108826080200b4600844108443084210ac01084e1084221006108824090210042110481088220842408424100260042a08041104a0088221002210040088310880108840084011040109c21104420802408441204221882209821108031004011c200842400442024211002210c2109021090050880110521004220882402c01088280880108c21
  min 17 (code / 32^(i-500) % 32)

private def check (i : ℕ) : Bool :=
  decide (|value (i+2) - value (i+1)| ≤ 2 + total (depth i) (window value (i+1) (depth i)))


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma claim (i : ℕ) (lo : 500 ≤ i) (hi : i ≤ 998) : check i = true := by
  by_cases h500 : i < 550
  · have p : ∀ u : Fin 50, check (500 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 500 ≤ i by omega)] using p ⟨i-500, by omega⟩
  by_cases h550 : i < 600
  · have p : ∀ u : Fin 50, check (550 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 550 ≤ i by omega)] using p ⟨i-550, by omega⟩
  by_cases h600 : i < 650
  · have p : ∀ u : Fin 50, check (600 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 600 ≤ i by omega)] using p ⟨i-600, by omega⟩
  by_cases h650 : i < 700
  · have p : ∀ u : Fin 50, check (650 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 650 ≤ i by omega)] using p ⟨i-650, by omega⟩
  by_cases h700 : i < 750
  · have p : ∀ u : Fin 50, check (700 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 700 ≤ i by omega)] using p ⟨i-700, by omega⟩
  by_cases h750 : i < 800
  · have p : ∀ u : Fin 50, check (750 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 750 ≤ i by omega)] using p ⟨i-750, by omega⟩
  by_cases h800 : i < 850
  · have p : ∀ u : Fin 50, check (800 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 800 ≤ i by omega)] using p ⟨i-800, by omega⟩
  by_cases h850 : i < 900
  · have p : ∀ u : Fin 50, check (850 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 850 ≤ i by omega)] using p ⟨i-850, by omega⟩
  by_cases h900 : i < 950
  · have p : ∀ u : Fin 50, check (900 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 900 ≤ i by omega)] using p ⟨i-900, by omega⟩
  have p : ∀ u : Fin 49, check (950 + u.val) = true := by decide +kernel
  simpa only [Nat.add_sub_of_le (show 950 ≤ i by omega)] using p ⟨i-950, by omega⟩

theorem seventeen (i : ℕ) (lo : 499 < i) (hi : i ≤ 998) :
    gilbreath (b 2) 1 (i+1) ≤ 2 + ∑ j ∈ range 17, gilbreath (b 2) (1+j) (i-j) := by
  have hc := claim i lo hi
  unfold check at hc
  have ok := of_decide_eq_true hc
  have h : depth i ≤ 17 := min_le_left _ _
  rw [value_eq (i+2) (by omega) (by omega), value_eq (i+1) (by omega) (by omega),
    agrees _ _ (by omega) (by omega), total_eq (depth i) 0 i (by omega)] at ok
  refine le_trans ok (add_le_add_right ?_ _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun j _ _ => row_nonneg _ _ (by omega))

theorem sixteen_fails :
    2 + ∑ j ∈ range 16, gilbreath (b 2) (1+j) (616-j) < gilbreath (b 2) 1 (616+1) := by
  have bad : 2 + total 16 (window value (616+1) 16) < |value (616+2) - value (616+1)| := by
    decide +kernel
  rw [value_eq (616+2) (by decide) (by decide),value_eq (616+1) (by decide) (by decide),
    agrees 16 (616+1) (by decide) (by decide),total_eq 16 0 616 (by decide)] at bad
  exact bad

end LuckyEdge17

open OMA.R_oeis_a000959_R5_H1_R1 Finset in
theorem OMA.solution : OMA.R_oeis_a000959_R5_H1_R1_H2_R1_H2_R1.H1 := by
  intro i lo hi
  refine le_trans (LuckyEdge17.seventeen i lo hi) (add_le_add_right ?_ _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun j _ _ => row_nonneg _ _ (by omega))
