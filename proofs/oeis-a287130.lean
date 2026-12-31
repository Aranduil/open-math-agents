import OMAStatements.S_oeis_a287130

-- Problem: A287130, decimal readout of the Rule 245 diagonal.
-- Source: https://oeis.org/A287130
-- Statement credit: @clementtrecourt
-- Canonical diagonal bridge and readout algebra: @CubeJerry.
-- Published geometry: Alexander R. Cohen and Other Mindset Lab, Certified Digit
-- Automata for Nonlinear Two-Dimensional Cellular Automata, doi:10.5281/zenodo.24384895.
-- Generic definitions and full-plane Rule 245 geometry are adapted from:
-- https://github.com/OtherMindset/congress-lean/tree/ca6b7eef533a5a8a0f1bb02780c1793b0f3568a4/lake/LT2D
-- Source license: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
-- This version checks the local rule on bounded coordinate representatives,
-- then reads the diagonal directly in the original recursion.
open OMA.S_oeis_a287130 Finset PowerSeries

-- Outside the light cone only the alternating background is visible.
private lemma far (t : ℕ) : ∀ i j : ℤ, t < i.natAbs ∨ t < j.natAbs →
    cell 245 t i j = decide (t % 2 = 1) := by
  induction t with
  | zero =>
    intro i j h
    simp only [cell]
    simp
    omega
  | succ t ih =>
    intro i j h
    simp only [cell]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e|e
    · rw [e,show (t+1)%2=1 by omega]; decide
    · rw [e,show (t+1)%2=0 by omega]; decide


-- At even times a cross is lit. At odd times only its axes and four
-- diagonal neighbors of the origin are dark.
private def E (h : ℕ) (i j : ℤ) := decide
  ((i=0 ∧ j.natAbs ≤ h) ∨ (j=0 ∧ i.natAbs ≤ h) ∨
   (i.natAbs=1 ∧ j.natAbs < h) ∨ (j.natAbs=1 ∧ i.natAbs < h))
private def O (h : ℕ) (i j : ℤ) := !decide
  ((i=0 ∧ j.natAbs ≤ h) ∨ (j=0 ∧ i.natAbs ≤ h) ∨ (i.natAbs=1 ∧ j.natAbs=1))

private def update (s : ℤ → ℤ → Bool) (i j : ℤ) :=
  (245 : ℕ).testBit ((s i j).toNat + 2*((s (i+1) j).toNat +
    (s (i-1) j).toNat + (s i (j+1)).toNat + (s i (j-1)).toNat))

private def same (h k : ℕ) (i x : ℤ) :=
  (i = 0 ↔ x = 0) ∧ (i.natAbs = 1 ↔ x.natAbs = 1) ∧
  (i.natAbs < h ↔ x.natAbs < k) ∧ (i.natAbs ≤ h ↔ x.natAbs ≤ k) ∧
  (i.natAbs ≤ h+1 ↔ x.natAbs ≤ k+1)

-- Compress only the intervals away from the origin and the two ends.
set_option maxHeartbeats 950000 in
private lemma rep (h : ℕ) (i : ℤ) :
    ∃ x ∈ Icc (-8:ℤ) 8, ∀ d : ℤ, -1 ≤ d → d ≤ 1 →
      same h (min h 5) (i+d) (x+d) := by
  let y := if h ≤ 5 ∨ i.natAbs ≤ 2 then i else
    if i < 0 then min (-3) (i+h-5) else max 3 (i-h+5)
  refine ⟨max (-8) (min 8 y), mem_Icc.mpr (by omega), ?_⟩
  intro d hd he
  unfold same y
  split_ifs <;> omega

private lemma move {h : ℕ} (hh : 3 ≤ h) :
    update (E h) = O h ∧ update (O h) = E (h+1) := by
  have chk : ∀ k ∈ Icc 3 5, ∀ i ∈ Icc (-8:ℤ) 8, ∀ j ∈ Icc (-8:ℤ) 8,
      update (E k) i j = O k i j ∧ update (O k) i j = E (k+1) i j := by decide +kernel
  have m (i j : ℤ) : update (E h) i j = O h i j ∧ update (O h) i j = E (h+1) i j := by
    let k := min h 5
    obtain ⟨x,hx,u⟩ := rep h i
    obtain ⟨y,hy,v⟩ := rep h j
    have eq (a b : ℤ) (ha : -1 ≤ a) (ha' : a ≤ 1) (hb : -1 ≤ b) (hb' : b ≤ 1) :
        E h (i+a) (j+b) = E k (x+a) (y+b) ∧ O h (i+a) (j+b) = O k (x+a) (y+b) ∧
        E (h+1) (i+a) (j+b) = E (k+1) (x+a) (y+b) := by
      obtain ⟨p,q,r,s,t⟩ := u a ha ha'
      obtain ⟨P,Q,R,S,T⟩ := v b hb hb'
      simp only [E,O,Nat.lt_succ_iff,p,q,r,s,t,P,Q,R,S,T,k,and_self]
    have z := eq 0 0 (by decide) (by decide) (by decide) (by decide)
    have l := eq (-1) 0 (by decide) (by decide) (by decide) (by decide)
    have r := eq 1 0 (by decide) (by decide) (by decide) (by decide)
    have a := eq 0 (-1) (by decide) (by decide) (by decide) (by decide)
    have b := eq 0 1 (by decide) (by decide) (by decide) (by decide)
    simp only [add_zero,← sub_eq_add_neg] at z l r a b
    simp only [update,z.1,z.2.1,z.2.2,l.1,r.1,a.1,b.1,l.2.1,r.2.1,a.2.1,b.2.1]
    exact chk k (mem_Icc.mpr (by unfold k; omega)) x hx y hy
  exact ⟨funext fun i => funext fun j => (m i j).1,funext fun i => funext fun j => (m i j).2⟩

private lemma shape (h : ℕ) (hh : 3 ≤ h) :
    cell 245 (2*h) = E h ∧ cell 245 (2*h+1) = O h := by
  have step (n) : cell 245 (n+1) = update (cell 245 n) := by funext i j; rw [cell]; rfl
  have even : cell 245 (2*h) = E h := by
    induction h,hh using Nat.le_induction with
    | base =>
      have chk : ∀ i ∈ Icc (-6:ℤ) 6, ∀ j ∈ Icc (-6:ℤ) 6, cell 245 6 i j = E 3 i j := by decide +kernel
      funext i j
      by_cases p : 6 < i.natAbs ∨ 6 < j.natAbs
      · rw [show 2*3=6 by decide,far _ _ _ p,E]
        congr 1
        apply propext
        omega
      · exact chk i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
    | succ n hn ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega,step,step,ih,(move hn).1,(move hn).2]
  exact ⟨even,by rw [step,even,(move hh).1]⟩

private lemma diagonal (n k : ℕ) (hn : 6 ≤ n) :
    cell 245 n k k = if n%2 = 0 then decide (k ≤ 1) else decide (2 ≤ k) := by
  have h := shape (n/2) (by omega)
  split
  · have u := h.1
    rw [show 2*(n/2) = n by omega] at u
    rw [u]
    apply Bool.eq_iff_iff.mpr
    simp [E]
    omega
  · have u := h.2
    rw [show 2*(n/2)+1 = n by omega] at u
    rw [u]
    apply Bool.eq_iff_iff.mpr
    simp [O]
    omega

private lemma digits (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℚ) = if n%2=0 then 11*10^(n-1) else (10^n-10)/90 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  rw [a,sum_range_succ',sum_range_succ']
  by_cases h : (m+2)%2=0
  · simp only [diagonal _ _ hn,if_pos h]
    simp
    ring
  · simp only [diagonal _ _ hn,if_neg h]
    simp (disch := omega) [show ∀ i, m+2-(i+1+1)=m-i by intro i; omega]
    have e := geom_sum_mul (10:ℚ) (m+1)
    rw [← sum_range_reflect] at e
    simp only [Nat.add_sub_cancel] at e
    linear_combination e / 9

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a287130.main := by
  refine ⟨?_,fun n hn e => by rw [digits n hn,if_pos (Nat.even_iff.mp e)],
    fun n hn e => by rw [digits n hn,if_neg (by have := Nat.odd_iff.mp e; omega)]⟩
  have ini : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 0 ∧ a 3 = 111 ∧
      a 4 = 11000 ∧ a 5 = 11111 := by decide +kernel
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := ini
  ring_nf
  ext n
  simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_one,coeff_C]
  by_cases hn : n < 10
  · interval_cases n <;> norm_num [e0,e1,e2,e3,e4,e5,digits]
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+10 := ⟨n-10,by omega⟩
    simp (disch := omega) [digits,show ∀ k, (m+2*k)%2=m%2 by intro k; omega]
    split_ifs <;> first | omega | ring
