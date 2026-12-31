import OMAReductions.R_oeis_a036840_R1_H1_R1_H2_R1

/-!
A sharp support threshold for the phi/sigma tug-of-war. Starting with
any n from 1 through 2310, no odd term has more than four distinct
prime factors, and the whole sequence has period 24 from time 15.
For n = 2311 the very first totient is 2310 = 2*3*5*7*11.

We use the two-step map on odd terms from R1 and the idea of certifying
prime powers in the previous finite window:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a036840.R1.H1.R1.H1.lean
-/

namespace Tug
open OMA.S_oeis_a036840 OMA.R_oeis_a036840_R1

-- One pass over a prime-power decomposition computes the divisor sum,
-- the totient and the number of distinct primes. A failed coprimality
-- test or an incomplete decomposition makes the step return zero.
private structure Stats where
  value : ℕ
  total : ℕ
  phi : ℕ
  width : ℕ
  ok : Bool

private def empty : Stats := ⟨1,1,1,0,true⟩

private def geom (p : ℕ) : ℕ → ℕ :=
  Nat.rec 1 (fun i u => u + p^(i+1))

private def push (p e : ℕ) (s : Stats) : Stats :=
  ⟨p^(e+1)*s.value, geom p (e+1)*s.total, p^e*(p-1)*s.phi, 1+s.width,
    s.ok && (p.gcd s.value == 1)⟩

private def repeatCount (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n % p = 0 then repeatCount p k (n/p) + 1 else 0

private def stats : ℕ → ℕ → Stats
  | 0, _ => empty
  | k+1, n =>
    if n < 2 then empty else
      let p := n.minFac
      let e := repeatCount p 15 (n/p)
      push p e (stats k (n / p^(e+1)))

private def exactAt (s : Stats) (n : ℕ) := s.ok && (s.value == n)

private def first (n : ℕ) : ℕ :=
  let a := stats 7 n
  if exactAt a n then a.phi else 0

private def jump (m : ℕ) : ℕ :=
  let a := stats 7 m
  if exactAt a m && decide (a.width ≤ 4) then first a.total else 0

private def walk (x : ℕ) : ℕ → ℕ := Nat.rec x (fun _ y => jump y)

private def Sound (s : Stats) : Prop :=
  0 < s.value ∧ sigma s.value = s.total ∧ s.value.totient = s.phi ∧
    s.value.primeFactors.card = s.width

private lemma geom_sum (p e : ℕ) : geom p e = ∑ j ∈ Finset.range (e+1), p^j := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    change geom p e + p^(e+1) = _
    rw [ih, Finset.sum_range_succ _ (e+1)]

private lemma push_sound (p e : ℕ) (s : Stats) (hp : p.Prime)
    (ih : s.ok = true → Sound s) (ok : (push p e s).ok = true) :
    Sound (push p e s) := by
  simp only [push, Bool.and_eq_true, beq_iff_eq] at ok
  have hc : Nat.Coprime (p^(e+1)) s.value := Nat.Coprime.pow_left _ ok.2
  obtain ⟨h,hs,ht,hw⟩ := ih ok.1
  have hpow : 0 < p^(e+1) := Nat.pow_pos hp.pos
  have hg : sigma (p^(e+1)) = geom p (e+1) := by
    simpa [sigma, ArithmeticFunction.sigma_apply, geom_sum] using
      (ArithmeticFunction.sigma_apply_prime_pow (k:=1) (i:=e+1) hp)
  simp only [Sound, push]
  refine ⟨Nat.mul_pos hpow h, ?_, ?_, ?_⟩
  · rw [sigmaMul hc, hg, hs]
  · rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ hp, ht]
  · rw [Nat.primeFactors_mul hpow.ne' h.ne',
        Finset.card_union_of_disjoint hc.disjoint_primeFactors,
        Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp, Finset.card_singleton, hw]

private lemma init : Sound empty := by simp [Sound, empty, sigma]

private lemma calc_sound (k n : ℕ) : (stats k n).ok = true → Sound (stats k n) := by
  induction k generalizing n with
  | zero => exact fun _ => init
  | succ k ih =>
    rw [stats]
    split
    · exact fun _ => init
    · exact push_sound _ _ _ (Nat.minFac_prime (by omega)) (ih _)

private lemma spec {n : ℕ} (h : exactAt (stats 7 n) n = true) :
    0 < n ∧ sigma n = (stats 7 n).total ∧ n.totient = (stats 7 n).phi ∧
      n.primeFactors.card = (stats 7 n).width := by
  simp only [exactAt, Bool.and_eq_true, beq_iff_eq] at h
  have t := calc_sound 7 n h.1
  unfold Sound at t
  rwa [h.2] at t

private lemma first_spec {n : ℕ} (h : first n ≠ 0) : first n = n.totient := by
  unfold first at h ⊢
  dsimp only at h ⊢
  split
  next a => exact (spec a).2.2.1.symm
  next a => exact False.elim (h (if_neg a))

private lemma next_spec {m : ℕ} (h : jump m ≠ 0) :
    m ≠ 0 ∧ jump m = (sigma m).totient ∧ m.primeFactors.card ≤ 4 := by
  unfold jump at h ⊢
  dsimp only at h ⊢
  split
  next a =>
    rw [if_pos a] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at a
    obtain ⟨hm,he,_,hw⟩ := spec a.1
    exact ⟨hm.ne', by rw [he, first_spec h], hw.trans_le a.2⟩
  next a => exact False.elim (h (if_neg a))

-- Index zero is reserved for 1. Index i > 0 stands for 2*i.
-- A nonzero hex digit is one plus the remaining number of two-step
-- moves before entry into a cycle. Only 574 digits are nonzero.
private def slot (i : ℕ) : ℕ := if i = 0 then 1 else 2*i

private def labels : ℕ := 0x3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000040000000000000001000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000003000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000500000302002003000403300000005000702400000002000200304000000002004000000033000800002405002300000002700002200005703200000305600003000000300005300001002000303203005002700200000400005503000402300002000704300502000200007204403001000002200503005003200000202601000207304204000204046003006003000401003703000500003703000003000703708603000000020704006704400306200702000005207007307003200405006301004300470001200003200703223206004007003502203004220203303007000303072007000303000707430802050002000004002003230400456403027302312202000703400006000303072402200603400001030303540202032800220002200203020003052203020307200303242007000702002402007202023005200502440205050203002002240406503006040200200202023203022007202204040002254202000001222202050003340402403502043400080202002803030202040203002004202202002001330404050202032302400202000302440203302402052002044402004002300502430301004304620304004404030002023300030434533003403001530005524305050502533001200504540003000403020603553004022003550505345002033503040505505004055502005505065505330203500001500305355504035605025504200205230302236303003304022202212002020322522601020202322001202301244501224202031201222101211111

private def ht (x : ℕ) : ℕ :=
  if x = slot (x/2) ∧ x/2 < 2310 then (labels >>> (4*(x/2))) % 16 else 0

-- Every initial value has height from 1 to 8. Each marked vertex
-- passes the support test, has a marked successor and either drops
-- in height or returns to itself after twelve two-step moves.
private abbrev test (i : ℕ) : Prop :=
  let a := ht (first (i+1))
  let x := slot i
  let b := ht x
  let c := ht (jump x)
  (0 < a ∧ a ≤ 8) ∧
  (0 < b → 0 < c ∧ c ≤ max 1 (b-1) ∧ (b = 1 → walk x 12 = x))

private def state (n : ℕ) := walk (first n)

private lemma succ (n i : ℕ) : state n (i+1) = jump (state n i) := rfl

private lemma nz {x : ℕ} (h : 0 < ht x) : x ≠ 0 := by
  rintro rfl
  exact (Nat.lt_irrefl 0) h

private lemma marked (all : ∀ i < 2310, test i) (x : ℕ) (h : 0 < ht x) :
    0 < ht (jump x) ∧ ht (jump x) ≤ max 1 (ht x-1) ∧
      (ht x = 1 → walk x 12 = x) := by
  have k := h
  unfold ht at k
  split at k
  next e =>
    have g := (all (x/2) e.2).2
    rw [← e.1] at g
    exact g h
  next => omega

private lemma path (all : ∀ i < 2310, test i) {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 2310)
    (i : ℕ) : 0 < ht (state n i) ∧ ht (state n i) ≤ max 1 (8-i) := by
  induction i with
  | zero =>
    have e := (all (n-1) (by omega)).1
    rw [Nat.sub_add_cancel lo] at e
    exact e
  | succ i ih =>
    obtain ⟨hp,hu,_⟩ := marked all _ ih.1
    rw [succ]
    exact ⟨hp,hu.trans (by omega)⟩

private lemma agree {n : ℕ} (nz : ∀ i, state n i ≠ 0) (i : ℕ) :
    T n (2*i+1) = state n i := by
  induction i with
  | zero =>
    have eq : first n = n.totient := first_spec (nz 0)
    exact eq.symm
  | succ i ih =>
    have h := next_spec (m := state n i) (nz (i+1))
    rw [show 2*(i+1)+1 = 2*i+1+1+1 by omega, T, if_pos (by rw [Nat.even_iff]; omega),
        T, if_neg (by rw [Nat.even_iff]; omega), ih]
    exact h.2.1.symm

private lemma periodic (all : ∀ i < 2310, test i) {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 2310)
    (i : ℕ) (h : 15 ≤ i) : T n (i+24) = T n i := by
  have pos := path all lo hi
  have ne : ∀ j, state n j ≠ 0 := fun j => nz (pos j).1
  induction i, h using Nat.le_induction with
  | base =>
    change T n (2*(7+12)+1) = T n (2*7+1)
    rw [agree ne, agree ne]
    have h7 := pos 7
    exact (marked all _ h7.1).2.2 (by omega)
  | succ i _ ih =>
    rw [show i+1+24 = i+24+1 by omega]
    rw [T]
    conv_rhs => rw [T]
    rw [ih]
    simp only [Nat.even_iff]
    rw [show (i+24)%2 = i%2 by omega]

private lemma support (all : ∀ i < 2310, test i) {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 2310)
    (i : ℕ) : (T n (2*i+1)).primeFactors.card ≤ 4 := by
  have ne : ∀ j, state n j ≠ 0 := fun j => nz (path all lo hi j).1
  rw [agree ne]
  exact (next_spec (m := state n i) (ne (i+1))).2.2

-- Failure of the four-prime bound at the next seed.
set_option maxRecDepth 8192 in
theorem sharp : (T 2311 1).primeFactors.card = 5 := by
  have p : Nat.Prime 2311 := by decide +kernel
  have e : T 2311 1 = 2310 := by
    rw [T, if_pos Even.zero, T, Nat.totient_prime p]
  rw [e]
  have hs := spec (n := 2310) (by decide +kernel)
  exact hs.2.2.2.trans (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private lemma verified (i : ℕ) (hi : i < 2310) : test i := by
  have blocks : ∀ b : Fin 11, ∀ j : Fin 210, test (b.val*210 + j.val) := by
    intro b
    fin_cases b <;> decide +kernel
  have z := blocks ⟨i/210, by omega⟩ ⟨i%210, by omega⟩
  dsimp only at z
  rwa [show i/210*210+i%210 = i by omega] at z

theorem eventual {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 2310) (i : ℕ) (h : 15 ≤ i) :
    T n (i+24) = T n i := periodic verified lo hi i h

theorem bounded {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 2310) (i : ℕ) :
    (T n (2*i+1)).primeFactors.card ≤ 4 := support verified lo hi i

end Tug

theorem OMA.solution : OMA.R_oeis_a036840_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi
  exact ⟨4,Tug.bounded (n := n) (by omega) (by omega)⟩
