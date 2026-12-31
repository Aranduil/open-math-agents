import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-!
# When is 14306 the first common point?

Label each positive start below 14306 by the last value of its
orbit strictly below 14306 if it hits 14306, and by zero if it
skips that value. Only the last 318 labels require a table.
A local check of the successor rule certifies the entire labeling.

The divisor evaluator adapts the preceding interval check.
-- Credit: @KoaOkano, PR #359189
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/40d58d82744a76337a1b1a636e2289348ba52a5a/proofs/Erdos414.erdos_414.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1.lean
-/

namespace LastEntry
open Erdos414

-- Remove a power of p, with enough fuel to cover the interval we need.
private def peel (p n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,n)
  | t+1 =>
    if n % p = 0 then
      let a := peel p (n/p) t
      (a.1+1, a.2)
    else (0,n)

private theorem factor (p n t : ℕ) :
    p^(peel p n t).1 * (peel p n t).2 = n := by
  induction t generalizing n with
  | zero => simp [peel]
  | succ t ih =>
    rw [peel]
    split
    · rename_i h
      dsimp only
      rw [pow_succ', mul_assoc, ih, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
    · simp

private def smallPrime (m : ℕ) : Bool :=
  Nat.ble 2 m && Nat.ble m 14400 && Nat.beq (Nat.gcd m (Nat.factorial 120)) 1

private theorem smallPrime_ok {m : ℕ} (h : smallPrime m = true) : m.Prime := by
  rw [smallPrime, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.beq_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro k hk hs hd
  have hs' : m.sqrt ≤ 120 := (Nat.sqrt_le_sqrt h.1.2).trans (by decide +kernel)
  have div := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (hs.trans hs'))
  rw [h.2, Nat.dvd_one] at div
  omega

-- Zero means that the computation failed to certify the divisor count.
private def count : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k+1, n =>
    if n = 1 then 1 else if smallPrime n then 2 else
    let p := n.minFac
    let a := peel p n 14
    if a.2 % p = 0 then 0 else (a.1+1) * count k a.2

private theorem count_eq (k n : ℕ) (hc : 0 < count k n) :
    count k n = n.divisors.card := by
  induction k generalizing n with
  | zero =>
    by_cases h : n = 1
    · simp [count,h]
    · simp [count,h] at hc
  | succ k ih =>
    by_cases h : n = 1
    · simp [count,h]
    by_cases prime : smallPrime n = true
    · have hp := smallPrime_ok prime
      rw [count, if_neg h, if_pos prime]
      simpa using (congrArg Finset.card (Nat.divisors_prime_pow hp 1)).symm
    let p := n.minFac
    let a := peel p n 14
    have hp : p.Prime := Nat.minFac_prime h
    have eq : count (k+1) n =
        if a.2 % p = 0 then 0 else (a.1+1) * count k a.2 := by
      rw [count, if_neg h, if_neg prime]
    rw [eq] at hc ⊢
    split at hc
    · omega
    · rename_i hd
      have cp : p.Coprime a.2 := hp.coprime_iff_not_dvd.mpr (fun h => hd (Nat.mod_eq_zero_of_dvd h))
      have hx : 0 < count k a.2 := Nat.pos_of_mul_pos_left hc
      rw [if_neg hd, ih _ hx]
      have e : p^a.1 * a.2 = n := factor p n 14
      conv => rhs; rw [← e, (cp.pow_left a.1).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp

private def gate (x : ℕ) : ℕ :=
  if x < 13988 then 14298 else
  if 14306 ≤ x then 0 else
  let i := x - 13988
  if (0x3bbbbabbabaaaaaaaaaaaaaaaaaaaaaaaaaa82a08000000000000000000000000000000000000000 : ℕ).testBit i then 0 else
  if (0x10010000111001100000001010100010001000110110000000000010000000001001 : ℕ).testBit i then 14256 else
  if (0x4040400101001101010000010010010010000011000010000000000000000000000000000000000 : ℕ).testBit i then 14302 else 14298

private abbrev valid (x : ℕ) :=
  let c := count 6 x
  let y := x+c
  0 < c ∧ gate x = (if y = 14306 then x else gate y) ∧
    (x ≤ 14146 → gate x ≠ 0)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6500000 in
private theorem table : ∀ i : Fin 15, ∀ j : Fin 960,
    let n := 1 + 960*i.val + j.val
    n < 14306 → valid n := by
  intro i
  fin_cases i <;> decide +kernel

private lemma step {x : ℕ} (hx : 0 < x) (lt : x < 14306) :
    x < h x ∧ gate x = (if h x = 14306 then x else gate (h x)) ∧
      (x ≤ 14146 → gate x ≠ 0) := by
  have a := table ⟨(x-1)/960, by omega⟩ ⟨(x-1)%960, by omega⟩
  dsimp only at a
  rw [show 1 + 960*((x-1)/960) + (x-1)%960 = x by omega] at a
  have q := a lt
  have eq : h x = x + count 6 x := by rw [h, count_eq 6 x q.1]
  rw [eq]
  exact ⟨Nat.lt_add_of_pos_right q.1, q.2⟩

private lemma before {x : ℕ} (hg : gate x ≠ 0) : x < 14306 := by
  by_contra! hx
  exact hg (by rw [gate, if_neg (by omega), if_pos hx])

def Hits (x y : ℕ) := ∃ i : ℕ, h^[i] x = y

private lemma liftHit {x y : ℕ} (hy : Hits (h x) y) : Hits x y := by
  obtain ⟨i,hi⟩ := hy
  exact ⟨i+1, by rw [Function.iterate_succ_apply, hi]⟩

private theorem path (x : ℕ) (hx : 0 < x) (hg : gate x ≠ 0) :
    Hits x (gate x) ∧ Hits x 14306 := by
  obtain ⟨inc,e,_⟩ := step hx (before hg)
  by_cases z : h x = 14306
  · rw [if_pos z] at e
    rw [e]
    exact ⟨⟨0,rfl⟩,⟨1,z⟩⟩
  rw [if_neg z] at e
  rw [e] at hg ⊢
  have sub := path (h x) (hx.trans inc) hg
  exact ⟨liftHit sub.1, liftHit sub.2⟩
termination_by 14306 - x
decreasing_by have := before hg; omega

private lemma nondec (x i : ℕ) : x ≤ h^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (Nat.le_add_right _ _)

private lemma same {x y : ℕ} (hx : 0 < x) (hy : y < 14306) (p : Hits x y) :
    gate x = gate y := by
  obtain ⟨i, rfl⟩ := p
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply] at hy ⊢
    have l := (nondec (h x) i).trans_lt hy
    have le : x ≤ h x := Nat.le_add_right _ _
    rw [(step hx (le.trans_lt l)).2.1, if_neg l.ne]
    exact ih (hx.trans_le le) hy

private lemma hit_ne_zero {x : ℕ} (hx : 0 < x) (lt : x < 14306) (p : Hits x 14306) :
    gate x ≠ 0 := by
  obtain ⟨i,hi⟩ := p
  induction i generalizing x with
  | zero => exact (lt.ne hi).elim
  | succ i ih =>
    rw [Function.iterate_succ_apply] at hi
    obtain ⟨inc,e,_⟩ := step hx lt
    rw [e]
    by_cases z : h x = 14306
    · rw [if_pos z]; exact hx.ne'
    rw [if_neg z]
    have le := nondec (h x) i
    rw [hi] at le
    exact ih (hx.trans inc) (lt_of_le_of_ne le z) hi

def Common (N y : ℕ) := ∀ x : ℕ, 0 < x → x ≤ N → Hits x y

theorem shared : Common 14146 14306 := by
  intro x hx hu
  exact (path x hx ((step hx (by omega)).2.2 hu)).2

theorem earliest (N : ℕ) :
    (Common N 14306 ∧ ∀ y, Common N y → 14306 ≤ y) ↔ 13988 ≤ N ∧ N ≤ 14146 := by
  constructor
  · rintro ⟨hc,hm⟩
    constructor
    · by_contra! small
      have c : Common N 14298 := by
        intro x hx hu
        have e : gate x = 14298 := by rw [gate,if_pos (show x < 13988 by omega)]
        have p := (path x hx (by rw [e]; decide)).1
        rwa [e] at p
      have := hm _ c
      omega
    · by_contra! big
      exact hit_ne_zero (x:=14147) (by decide) (by decide)
        (hc _ (by decide) (by omega)) (by decide +kernel)
  · rintro ⟨hl,hu⟩
    refine ⟨fun x hx hle => shared x hx (hle.trans hu), ?_⟩
    intro y c
    by_contra! small
    have a := same (x:=1) (by decide) small (c 1 (by decide) (by omega))
    have b := same (x:=13988) (by decide) small (c _ (by decide) hl)
    exact (by decide +kernel : gate 1 ≠ gate 13988) (a.trans b.symm)

end LastEntry

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  obtain ⟨i,hi⟩ := LastEntry.shared n (by omega) (by omega)
  obtain ⟨j,hj⟩ := LastEntry.shared 1 (by decide) (by decide)
  exact ⟨1,by decide,by omega,i,j,hi.trans hj.symm⟩
