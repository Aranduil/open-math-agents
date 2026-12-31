import OMAReductions.R_oeis_a000959_R5_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a000959.R5.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: @Dugongue (statement), @joe-salamy-2 (R5), Eric Desbiaux (OEIS comment of March 25, 2010)
-- Credit: @kumoricc1222 (sieve and nonnegativity lemmas), @charlesbreeze (earlier diagonal bound)
-- Credit: @PythonProgrammer77 (500–998) and @dotneet (pivots and backwards windows)
-- Source: https://oeis.org/A000959
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/410525
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403497
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385704
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/reductions/oeis-a000959.R5.H1.R1.lean
-- Source: https://lefttosolve.com/r/157989
-- Source: https://lefttosolve.com/r/176899
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/reductions/oeis-a000959.R5.H1.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/proofs/oeis-a000959.R5.H1.R1.H2.R1.H2.R1.H1.lean

namespace LuckyEdge27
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


-- Reverse the first 275 sieve pivots. The next pivot is 2001, so every
-- entry through index 1998 has stabilized.
private def pivots : List ℕ :=
  [1995,1987,1983,1977,1965,1963,1959,1945,1941,1933,1923,1921,1915,1899,1893,1879,
   1869,1857,1839,1833,1831,1827,1819,1809,1801,1797,1777,1773,1771,1767,1765,1749,
   1737,1731,1723,1711,1705,1701,1693,1675,1663,1659,1645,1641,1639,1611,1599,1597,
   1587,1585,1579,1575,1567,1563,1545,1543,1533,1519,1503,1501,1497,1495,1491,1485,
   1473,1471,1459,1455,1441,1435,1419,1417,1401,1395,1389,1387,1369,1365,1357,1339,
   1329,1323,1309,1303,1291,1285,1281,1275,1263,1261,1251,1249,1245,1233,1231,1219,
   1209,1203,1201,1197,1189,1183,1179,1167,1155,1147,1123,1117,1107,1105,1101,1095,
   1093,1087,1057,1053,1041,1039,1029,1023,1021,1011,1009,997,993,991,981,979,
   975,961,957,937,933,931,927,925,903,897,895,885,883,873,867,855,
   841,831,823,819,805,801,787,781,777,769,745,741,739,735,729,727,
   723,717,699,693,685,679,673,655,651,645,643,639,631,621,619,615,
   613,601,591,583,579,577,559,553,541,537,535,529,519,517,511,495,
   489,487,483,477,475,463,451,433,429,427,421,415,409,399,393,391,
   385,367,361,357,349,339,331,327,321,319,307,303,297,289,285,283,
   273,267,261,259,241,237,235,231,223,219,211,205,201,195,193,189,
   171,169,163,159,151,141,135,133,129,127,115,111,105,99,93,87,
   79,75,73,69,67,63,51,49,43,37,33,31,25,21,15,13,
   9,7,3]

private def value (i : ℕ) : ℤ := entry pivots i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma value_eq (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 1998) : value i = b 2 i := by
  have ok : valid pivots = true := by decide +kernel
  have next : entry pivots (pivots.length + 1) = 2001 := by decide +kernel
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

private lemma agrees (h i : ℕ) (lo : h + 3 ≤ i) (hi : i ≤ 1998) :
    window value i h = window (gilbreath (b 2) 0) i h := by
  induction h generalizing i with
  | zero =>
    rw [window, window, value_eq i (by omega) hi, gilbreath]
  | succ h ih =>
    rw [window, window, value_eq i (by omega) hi, ih (i-1) (by omega) (by omega)]
    rfl


-- Each 5-bit digit gives the length of a sufficient prefix along a diagonal.
-- At index 1392 the first 26 terms fall short, while 27 work everywhere.
private def depth (i : ℕ) : ℕ :=
  let code : ℕ := 0x402044200880080810842308c012882200c210944018422101c11004200803100412046118023102410844201c210842130420105a210460088215044200421200201048010c2120481084212842108c2108842204220088108421088240902200c010846118421100811008208c2110441200c2004202844150021088050842700441108060042108c2008c2110081280211082310481204010842110443084401804150020090211082608441084210884200461404412044010c211842110822084413882118021088230882300821604420848110821400220042210c2008461088a00848008081094200842140821104c20842110480084417044110441180231142108461010420080208ca2004212804010802184210802108463080230846109440108400846100443080a11048108820088213842120461100800880320022008401042130481084270802208081104400946208801104211882008440204212002708422004c11842b00440084a2084211048110761100811046109c0110520088220102118422204210b822088220882409c01084211006108c21c0021180220882318421284220d0010882138422100600844108441504215802118061084600980108481106e018021184030806008c411842500461088411044108862008230846109c01105001802108441608410902008c4050442005e11004018421380230048200c0110421100240802210441084e00852100481084820044008426084201802208c2110481a0021088011804120821100411842148422004401942008461088401842109421184611042209021100614042120020504401006011001100a1088210880510020
  min 27 ((code >>> (5 * (i-999))) % 32)

private def check (i : ℕ) : Bool :=
  decide (|value (i+2) - value (i+1)| ≤ 2 + total (depth i) (window value (i+1) (depth i)))


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem blocks (j : Fin 20) : ∀ k : Fin 50,
    let i := 999+50*j.val+k.val
    i ≤ 1996 → check i = true := by
  fin_cases j <;> decide +kernel

private lemma claim (i : ℕ) (lo : 998 < i) (hi : i ≤ 1996) : check i = true := by
  let j : Fin 20 := ⟨(i-999)/50, by omega⟩
  let k : Fin 50 := ⟨(i-999)%50, by omega⟩
  have eq : 999+50*j.val+k.val=i := by dsimp [j,k]; omega
  have h := blocks j k
  dsimp only at h
  rw [eq] at h
  exact h hi

theorem twentySeven (i : ℕ) (lo : 998 < i) (hi : i ≤ 1996) :
    gilbreath (b 2) 1 (i+1) ≤ 2 + ∑ j ∈ range 27, gilbreath (b 2) (1+j) (i-j) := by
  have hc := claim i lo hi
  unfold check at hc
  have ok := of_decide_eq_true hc
  have h : depth i ≤ 27 := min_le_left _ _
  rw [value_eq (i+2) (by omega) (by omega), value_eq (i+1) (by omega) (by omega),
    agrees _ _ (by omega) (by omega), total_eq (depth i) 0 i (by omega)] at ok
  refine le_trans ok (add_le_add_right ?_ _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun j _ _ => row_nonneg _ _ (by omega))

set_option maxRecDepth 12000 in
theorem twentySix_fails :
    2 + ∑ j ∈ range 26, gilbreath (b 2) (1+j) (1392-j) < gilbreath (b 2) 1 (1392+1) := by
  have bad : 2 + total 26 (window value (1392+1) 26) < |value (1392+2) - value (1392+1)| := by
    decide +kernel
  rw [value_eq (1392+2) (by decide) (by decide),value_eq (1392+1) (by decide) (by decide),
    agrees 26 (1392+1) (by decide) (by decide),total_eq 26 0 1392 (by decide)] at bad
  exact bad

end LuckyEdge27

open OMA.R_oeis_a000959_R5_H1_R1 Finset in
theorem OMA.solution : OMA.R_oeis_a000959_R5_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro i lo hi
  refine le_trans (LuckyEdge27.twentySeven i lo hi) (add_le_add_right ?_ _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun j _ _ => row_nonneg _ _ (by omega))
