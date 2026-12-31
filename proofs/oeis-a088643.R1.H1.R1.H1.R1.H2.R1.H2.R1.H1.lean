import OMAReductions.R_oeis_a088643_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a088643.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: @Dugongue with Claude Code (statement)
-- Credit: @Falcury (factorial sieve, binary search, walk invariant and earlier 1–604 proof)
-- Credit: @chuyeow (R1 reduction)
-- Credit: @theopavlove (R1.H1.R1, build_replay and next_eq_of_best)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/21825
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/119278
-- Source: https://oeis.org/A088643
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b577068c0f5e9629dae9e00d740751e6629bf5a/reductions/oeis-a088643.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbe25efc2d6ce1d8e062cab06c38679cb580268d/proofs/oeis-a088643.R1.H1.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b577068c0f5e9629dae9e00d740751e6629bf5a/proofs/oeis-a088643.R1.H2.R1.H1.R1.H1.lean
-- Source: https://lefttosolve.com/r/178611
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b577068c0f5e9629dae9e00d740751e6629bf5a/reductions/oeis-a088643.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b577068c0f5e9629dae9e00d740751e6629bf5a/proofs/oeis-a088643.R1.H1.R1.H1.R1.H2.R1.H1.lean


/-!
Use the induction hypothesis as soon as the walk reaches a lower even
label x with composite predecessor sum and leaves precisely [1,x) unused.
This shortens 302 checks to 39,810 moves altogether. A successful cut
also requires exactly x units of fuel and no previous occurrence of x.
The parent replay lemma then identifies the tail with row x.
-/

open Finset (Icc)

namespace ReplayRows1208

open OMA.S_oeis_a088643 (next build row)
open OMA.R_oeis_a088643_R1_H1_R1 (next_eq_of_best build_replay)

private def primes : ℕ := 607333621113291626226191579396494593337564086751708066018089187968265161711805134820505394365856656523537749429312343178806535603772066434910821065405543758349508928205143447635126065455900084466983545428777543684200798719201730483312830118947390847970093361688145723458347023232577380380354337770806982332532527993843107342175997281656999891771055504595780808409638217578470022515635831698004200058211412709758096167516709035527673717066304964193076552143735455619659938933934210505461719194592845331833950104378719283202880325466338174180563851996757308135317593831132533078735659438697266757116858161895548400668091396948880765870025699345931027856587681599966410707329360550861770375788029351640249301797474497216746498220

/-- Above 49, every composite through 2416 shares a divisor with 49 factorial. -/
private theorem prime_bit (i : ℕ) (hi : i ≤ 2416) :
    primes.testBit i = true ↔ i.Prime := by
  have cert : ∀ j : Fin 2417, primes.testBit j.val = true ↔
      if j.val ≤ 49 then j.val.Prime else j.val.Coprime (Nat.factorial 49) := by
    decide +kernel
  have h := cert ⟨i, by omega⟩
  dsimp only at h
  rw [h]
  split_ifs with small
  · rfl
  · refine ⟨fun hc => Nat.prime_def_le_sqrt.2 ⟨by omega, ?_⟩,
        fun hp => hp.coprime_factorial_of_lt (by omega)⟩
    intro d hd hle hdvd
    have hs : i.sqrt < 50 := Nat.sqrt_lt.2 (by omega)
    have hfac : d ∣ Nat.factorial 49 := Nat.dvd_factorial (by omega) (by omega)
    have := Nat.eq_one_of_dvd_coprimes hc hdvd hfac
    omega

/-- Binary search among the low 2^k positions, inspecting the upper half first. -/
private def high (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun j prev u =>
      let t := 1 <<< j
      let v := u >>> t
      if v = 0 then prev u else t + prev v) k

private theorem high_eq (k u : ℕ) (hu : u ≠ 0) (h : u.log2 < 2 ^ k) :
    high k u = u.log2 := by
  induction k generalizing u with
  | zero =>
    change 0 = u.log2
    rw [Nat.pow_zero] at h
    omega
  | succ k ih =>
    let t := 1 <<< k
    let v := u >>> t
    have ht : t = 2 ^ k := by simp [t, Nat.shiftLeft_eq]
    have hv : v = u / 2 ^ t := Nat.shiftRight_eq_div_pow _ _
    change (if v = 0 then high k u else t + high k v) = u.log2
    split_ifs with e
    · apply ih u hu
      rw [← ht, Nat.log2_lt hu]
      exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos t) (hv.symm.trans e)
    · have shift : t + v.log2 = u.log2 := by
        apply le_antisymm
        · rw [Nat.le_log2 hu, Nat.pow_add, Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mp
            ((Nat.le_log2 e).mp le_rfl |>.trans_eq hv : 2 ^ v.log2 ≤ u / 2 ^ t)
        · apply Nat.le_of_lt_succ
          rw [Nat.log2_lt hu, Nat.succ_eq_add_one, Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mp
            (by rw [← hv]; exact Nat.lt_log2_self)
      rw [Nat.pow_succ] at h
      rw [ih v e (by omega), shift]

private def initial (n : ℕ) : ℕ := ((1 <<< n) - 1) ^^^ 1

private def Available (n a : ℕ) (r : List ℕ) : Prop :=
  ∀ i : ℕ, a.testBit i = true ↔ 1 ≤ i ∧ i < n ∧ i ∉ r

private theorem ready_bits {n : ℕ} (pos : 0 < n) (i : ℕ) : (initial n).testBit i = true ↔ 1 ≤ i ∧ i < n := by
  rw [initial, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have bit : (1 : ℕ).testBit i = decide (0 = i) := by
    simpa using (Nat.testBit_two_pow (n := 0) (m := i))
  rw [bit]
  by_cases he : i = 0
  · subst i
    simp [pos]
  · simp [Ne.symm he]
    omega

-- At a cut the unused labels are precisely 1,...,x-1. The remaining
-- fuel equals x, so the suffix can literally be evaluated as row x.
private def cut (n f a x : ℕ) : Bool :=
  decide (f = x) && decide (2 ≤ x) && decide (x < n) &&
  decide (x % 2 = 0) && !(primes.testBit (2*x-1)) && decide (a = initial x)

private def walk (n fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun k prev a x =>
      if cut n (k+1) a x then true else
      let choices := a &&& (primes >>> x)
      if choices = 0 then false
      else let y := high 11 choices
           prev (a ^^^ (1 <<< y)) y) fuel

private theorem walk_succ (n k a x : ℕ) :
    walk n (k+1) a x =
      if cut n (k+1) a x then true else
      if (a &&& (primes >>> x)) = 0 then false
      else let y := high 11 (a &&& (primes >>> x))
           walk n k (a ^^^ (1 <<< y)) y := by rfl

private def Smaller (n : ℕ) : Prop := ∀ c : ℕ, 2 ≤ c → c < n → Even c →
    ¬ (2*c-1).Prime → (row c).toFinset = Icc 1 c

private theorem sound {n : ℕ} (hn : n ≤ 1208) (lower : Smaller n)
    (fuel a x : ℕ) (r : List ℕ) (hx : x ≤ n) (last : r.getLast! = x) (top : n ∈ r)
    (snoc : ∃ l, r = l ++ [x] ∧ x ∉ l)
    (inside : ∀ i ∈ r, 1 ≤ i ∧ i ≤ n) (free : Available n a r)
    (ok : walk n fuel a x = true) :
    (build n fuel r).toFinset = Icc 1 n := by
  induction fuel generalizing a x r with
  | zero => exact Bool.noConfusion (show false = true from ok)
  | succ k ih =>
    by_cases done : cut n (k+1) a x = true
    · simp only [cut, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at done
      obtain ⟨⟨⟨⟨⟨hf, hx2⟩, hxn⟩, hpar⟩, hnp⟩, ha⟩ := done
      have hc : ¬(2*x-1).Prime := by
        rw [← prime_bit _ (by omega), hnp]
        decide
      have small := lower x hx2 hxn (Nat.even_iff.mpr hpar) hc
      obtain ⟨l, rfl, new⟩ := snoc
      have hmem (i : ℕ) : i ∈ l ↔ x < i ∧ i ≤ n := by
        have h := free i
        rw [ha, ready_bits (by omega : 0 < x)] at h
        simp only [List.mem_append, List.mem_singleton] at h
        constructor
        · intro hi
          have hi' := inside i (List.mem_append.mpr (Or.inl hi))
          have ne : i ≠ x := by rintro rfl; contradiction
          have hge : ¬ i < x := fun lt => (h.mp ⟨hi'.1,lt⟩).2.2 (Or.inl hi)
          omega
        · rintro ⟨lt,le⟩
          by_cases eq : i = n
          · subst i
            simp only [List.mem_append, List.mem_singleton] at top
            exact top.resolve_right (by omega)
          by_contra bad
          have := (h.mpr ⟨by omega, by omega, not_or.mpr ⟨bad, by omega⟩⟩).2
          omega
      rw [hf, build_replay hx
        (fun i h₁ h₂ => (hmem i).mpr ⟨h₁, h₂.le⟩)
        (fun i hi => ((hmem i).mp hi).1) (by simp : x ∈ [x]) x]
      change (l ++ row x).toFinset = _
      rw [List.toFinset_append, small]
      ext i
      simp only [Finset.mem_union, List.mem_toFinset, hmem, Finset.mem_Icc]
      omega
    rw [walk_succ, if_neg done] at ok
    let b := a &&& (primes >>> x)
    have good (i : ℕ) :
        b.testBit i = true ↔ 1 ≤ i ∧ i < n ∧ i ∉ r ∧ (i + r.getLast!).Prime := by
      unfold b
      rw [Nat.testBit_and, Bool.and_eq_true, free i, Nat.testBit_shiftRight, last]
      by_cases hi : i < n
      · rw [prime_bit (x + i) (by omega), Nat.add_comm x i]
        tauto
      · simp [hi]
    have empty : b ≠ 0 := by
      intro he
      rw [if_pos he] at ok
      contradiction
    let y := b.log2
    obtain ⟨yp, yn, fresh, prime⟩ := (good y).1 (Nat.testBit_log2 empty)
    have step : next n r = some y := by
      apply next_eq_of_best yp yn fresh prime
      intro z hz zn zu zp
      have setBit := (good z).2 ⟨by omega, zn, zu, zp⟩
      have high : b < 2 ^ z := lt_of_not_ge (fun he => hz.not_ge ((Nat.le_log2 empty).2 he))
      rw [Nat.testBit_lt_two_pow high] at setBit
      contradiction
    have bound : b.log2 < 2 ^ 11 := by change y < 2048; omega
    rw [if_neg empty, high_eq 11 b empty bound] at ok
    rw [build, step]
    refine ih (a ^^^ (1 <<< y)) y (r ++ [y]) yn.le (by simp) (by simp [top]) ⟨r, rfl, fresh⟩ ?_ ?_ ok
    · intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with old | rfl
      · exact inside i old
      · exact ⟨yp, yn.le⟩
    · intro i
      rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases eq : y = i
      · subst i
        simp [free y, yp, yn, fresh]
      · simp [free i, eq, Ne.symm eq]


-- The 302 even starts are grouped to limit peak reduction memory.
private def checkBlock (j : ℕ) : Prop :=
  ∀ i : Fin 8, let n := 606 + 2*(8*j+i.val)
    n ≤ 1208 → walk n n (initial n) n = true

private theorem checked (j : ℕ) (h : checkBlock j := by unfold checkBlock; decide +kernel) :
    checkBlock j := h

private theorem done0 : checkBlock 0 := checked 0
private theorem done1 : checkBlock 1 := checked 1
private theorem done2 : checkBlock 2 := checked 2
private theorem done3 : checkBlock 3 := checked 3
private theorem done4 : checkBlock 4 := checked 4
private theorem done5 : checkBlock 5 := checked 5
private theorem done6 : checkBlock 6 := checked 6
private theorem done7 : checkBlock 7 := checked 7
private theorem done8 : checkBlock 8 := checked 8
private theorem done9 : checkBlock 9 := checked 9
private theorem done10 : checkBlock 10 := checked 10
private theorem done11 : checkBlock 11 := checked 11
private theorem done12 : checkBlock 12 := checked 12
private theorem done13 : checkBlock 13 := checked 13
private theorem done14 : checkBlock 14 := checked 14
private theorem done15 : checkBlock 15 := checked 15
private theorem done16 : checkBlock 16 := checked 16
private theorem done17 : checkBlock 17 := checked 17
private theorem done18 : checkBlock 18 := checked 18
private theorem done19 : checkBlock 19 := checked 19
private theorem done20 : checkBlock 20 := checked 20
private theorem done21 : checkBlock 21 := checked 21
private theorem done22 : checkBlock 22 := checked 22
private theorem done23 : checkBlock 23 := checked 23
private theorem done24 : checkBlock 24 := checked 24
private theorem done25 : checkBlock 25 := checked 25
private theorem done26 : checkBlock 26 := checked 26
private theorem done27 : checkBlock 27 := checked 27
private theorem done28 : checkBlock 28 := checked 28
private theorem done29 : checkBlock 29 := checked 29
private theorem done30 : checkBlock 30 := checked 30
private theorem done31 : checkBlock 31 := checked 31
private theorem done32 : checkBlock 32 := checked 32
private theorem done33 : checkBlock 33 := checked 33
private theorem done34 : checkBlock 34 := checked 34
private theorem done35 : checkBlock 35 := checked 35
private theorem done36 : checkBlock 36 := checked 36
private theorem done37 : checkBlock 37 := checked 37

set_option maxHeartbeats 600000 in
private theorem block (j : ℕ) (hj : j < 38) : checkBlock j := by
  interval_cases j
  exacts [done0, done1, done2, done3, done4, done5, done6, done7, done8, done9, done10, done11, done12, done13, done14, done15, done16, done17, done18, done19, done20, done21, done22, done23, done24, done25, done26, done27, done28, done29, done30, done31, done32, done33, done34, done35, done36, done37]

theorem covered (m : ℕ) (lo : 604 < m) (hi : m ≤ 1208) (ev : Even m) (lower : Smaller m) :
    (row m).toFinset = Icc 1 m := by
  have me := Nat.even_iff.mp ev
  let j := (m-606) / 2
  have ok := block (j / 8) (by unfold j; omega) ⟨j % 8, by omega⟩
  dsimp only at ok
  rw [show 606 + 2 * (8 * (j / 8) + j % 8) = m by unfold j; omega] at ok
  refine sound hi lower m (initial m) m [m] le_rfl (by simp) (by simp)
    ⟨[], rfl, by simp⟩ (by simp; omega) ?_ (ok hi)
  intro i
  rw [ready_bits (by omega : 0 < m)]
  simp only [List.mem_singleton]
  omega

end ReplayRows1208

theorem OMA.solution : OMA.R_oeis_a088643_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi ev _ _ lower
  exact ReplayRows1208.covered m lo hi ev lower
