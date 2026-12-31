import OMAStatements.S_mo_51408_c2
import Mathlib

/-!
Proof for mo-51408-c2.

The density. With `S = Real.smoothTransition`, `x ↦ S (k x)` has mass `1 - 1/(2k)` on `[0, 1]`
and `x ↦ S (k x - (k - 1))` has mass `1/(2k)`, because `S t + S (1 - t) = 1` gives
`∫ S = 1/2` on `[0, 1]`. So the formula has mass `1` exactly, is nonnegative when `c ≥ 0`, is
constant `a` on `(-∞, 0]` and `b` on `[1, ∞)`, and hence all its derivatives vanish at `0` and
`1` (they vanish on the open half-lines and are continuous).

Computability. The evaluator works with nonnegative fractions in `ℕ × ℕ`. From a code of `q` it
reads the nonnegative part of `q` and rounds it down to the grid `2^(-M)`. It approximates
`e^(-1/x)` at `x = T / 2^M` as `(1 / P)^(2^M)`, where `P` is the partial sum of `e^(1/T)` with `L`
terms; by Mathlib's `Real.exp_bound` and `|u^K - v^K| ≤ K |u - v|` on `[0, 1]` the error is at most
`2^M · 2 / L!`. It then forms `S` as a quotient whose denominator is at least `e^(-2) ≥ 1/8`, the
density from approximations of `a` and `b` read from their codes, and finally rounds to an odd
multiple of `2^(-(n+5))`, whose code as a rational is computed exactly. Every step is primitive
recursive. The modulus is `n + E`, with `2^E` above a Lipschitz constant of the density (a bound for
its continuous derivative on `[0, 1]`).

The converse: `p 0 = a` and `p 1 = b`, a density is nonnegative, and the program of `Effective p`
run at `q = 0` and `q = 1` computes `a` and `b`.
-/

open scoped ContDiff

namespace OMA.P51408c2


/-! Exact arithmetic with nonnegative fractions `(numerator, denominator)` in `ℕ × ℕ`. -/

def fadd (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
def fmul (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.1, x.2 * y.2)
def fsub (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.2 - y.1 * x.2, x.2 * y.2)

/-- `∑ i < L, 1 / (T ^ i * i!)`. -/
def expSum (T L : ℕ) : ℕ × ℕ :=
  Nat.rec (1, 1) (fun i acc => fadd acc (1, T ^ (i + 1) * (i + 1).factorial)) (L - 1)

/-- Approximation of `exp (-2^M / T)` (and `0` for `T = 0`). -/
def eAt (T M L : ℕ) : ℕ × ℕ :=
  if T = 0 then (0, 1) else ((expSum T L).2 ^ (2 ^ M), (expSum T L).1 ^ (2 ^ M))

/-- Approximation of `smoothTransition (T / 2^M)` for `T ≤ 2^M`. -/
def sAt (T M L : ℕ) : ℕ × ℕ :=
  ((eAt T M L).1 * (eAt (2 ^ M - T) M L).2,
    (eAt T M L).1 * (eAt (2 ^ M - T) M L).2 + (eAt (2 ^ M - T) M L).1 * (eAt T M L).2)

/-- Approximation of the density at `T / 2^M` from approximations `α, β` of `a, b`. -/
def pAt (k T M L : ℕ) (α β : ℕ × ℕ) : ℕ × ℕ :=
  fadd (fadd (fmul α (fsub (1, 1) (sAt (min (k * T) (2 ^ M)) M L)))
      (fmul β (sAt (min (k * T - (k - 1) * 2 ^ M) (2 ^ M)) M L)))
    (fmul (2 * k * α.2 * β.2 - α.1 * β.2 - β.1 * α.2, 2 * (k - 1) * α.2 * β.2)
      (fsub (sAt (min (k * T) (2 ^ M)) M L) (sAt (min (k * T - (k - 1) * 2 ^ M) (2 ^ M)) M L)))

/-- The nonnegative part of a rational, read off its code. -/
def decodeFrac (e : ℕ) : ℕ × ℕ :=
  (if (Nat.unpair e).1 % 2 = 0 then (Nat.unpair e).1 / 2 else 0, (Nat.unpair e).2)

/-- The whole evaluator, given the codes of `q`, of the approximations of `a` and `b`, the
precision `n` and the constants `k, D, E`. -/
def out (k D E : ℕ) (eq n ea eb : ℕ) : ℕ :=
  let M := n + E
  let N := n + D
  let L := M + N + 6
  let T := min (2 ^ M) ((decodeFrac eq).1 * 2 ^ M / (decodeFrac eq).2)
  let V := pAt k T M L (decodeFrac ea) (decodeFrac eb)
  Nat.pair (2 * (2 * (V.1 * 2 ^ (n + 4) / V.2) + 1)) (2 ^ (n + 5))

section prim
open Primrec

theorem prim_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  refine (Primrec.nat_rec (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only at ih ⊢; rw [ih, pow_succ]

theorem prim_fact : Primrec Nat.factorial := by
  refine ((Primrec.nat_rec (f := fun _ : ℕ => 1) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).to₂).comp Primrec.id Primrec.id).of_eq
    fun b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [id] at ih ⊢; rw [ih, Nat.factorial_succ, mul_comm]

theorem prim_fadd : Primrec₂ fadd := by
  unfold fadd
  exact (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (fst.comp fst) (snd.comp snd))
      (Primrec.nat_mul.comp (fst.comp snd) (snd.comp fst)))
    (Primrec.nat_mul.comp (snd.comp fst) (snd.comp snd))).to₂

theorem prim_fmul : Primrec₂ fmul := by
  unfold fmul
  exact (Primrec.pair (Primrec.nat_mul.comp (fst.comp fst) (fst.comp snd))
    (Primrec.nat_mul.comp (snd.comp fst) (snd.comp snd))).to₂

theorem prim_fsub : Primrec₂ fsub := by
  unfold fsub
  exact (Primrec.pair
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (fst.comp fst) (snd.comp snd))
      (Primrec.nat_mul.comp (fst.comp snd) (snd.comp fst)))
    (Primrec.nat_mul.comp (snd.comp fst) (snd.comp snd))).to₂

theorem prim_expSum : Primrec₂ expSum := by
  unfold expSum
  have hg : Primrec₂ (fun (T : ℕ) (p : ℕ × (ℕ × ℕ)) =>
      fadd p.2 (1, T ^ (p.1 + 1) * (p.1 + 1).factorial)) :=
    (prim_fadd.comp (snd.comp snd) (Primrec.pair (Primrec.const 1)
      (Primrec.nat_mul.comp (prim_pow.comp fst (succ.comp (fst.comp snd)))
        (prim_fact.comp (succ.comp (fst.comp snd)))))).to₂
  exact (Primrec.nat_rec' (Primrec.nat_sub.comp snd (Primrec.const 1)) (Primrec.const (1, 1))
    (hg.comp (fst.comp fst) snd).to₂).to₂

theorem prim_eAt : Primrec (fun p : ℕ × ℕ × ℕ => eAt p.1 p.2.1 p.2.2) := by
  unfold eAt
  refine Primrec.ite (Primrec.eq.comp fst (Primrec.const 0)) (Primrec.const (0, 1)) ?_
  have hs : Primrec (fun p : ℕ × ℕ × ℕ => expSum p.1 p.2.2) := prim_expSum.comp fst (snd.comp snd)
  have hm : Primrec (fun p : ℕ × ℕ × ℕ => 2 ^ p.2.1) :=
    prim_pow.comp (Primrec.const 2) (fst.comp snd)
  exact Primrec.pair (prim_pow.comp (snd.comp hs) hm) (prim_pow.comp (fst.comp hs) hm)

theorem prim_sAt : Primrec (fun p : ℕ × ℕ × ℕ => sAt p.1 p.2.1 p.2.2) := by
  unfold sAt
  have hm : Primrec (fun p : ℕ × ℕ × ℕ => 2 ^ p.2.1) :=
    prim_pow.comp (Primrec.const 2) (fst.comp snd)
  have hu : Primrec (fun p : ℕ × ℕ × ℕ => eAt p.1 p.2.1 p.2.2) := prim_eAt
  have hv : Primrec (fun p : ℕ × ℕ × ℕ => eAt (2 ^ p.2.1 - p.1) p.2.1 p.2.2) :=
    prim_eAt.comp (Primrec.pair (Primrec.nat_sub.comp hm fst) snd)
  exact Primrec.pair (Primrec.nat_mul.comp (fst.comp hu) (snd.comp hv))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (fst.comp hu) (snd.comp hv))
      (Primrec.nat_mul.comp (fst.comp hv) (snd.comp hu)))

theorem prim_decodeFrac : Primrec decodeFrac := by
  unfold decodeFrac
  exact Primrec.pair
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (fst.comp Primrec.unpair) (Primrec.const 2))
        (Primrec.const 0))
      (Primrec.nat_div.comp (fst.comp Primrec.unpair) (Primrec.const 2)) (Primrec.const 0))
    (snd.comp Primrec.unpair)

theorem prim_pAt (k : ℕ) : Primrec (fun x : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
    pAt k x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) := by
  unfold pAt
  have hT : Primrec (fun x : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.1) := fst.comp fst
  have hM : Primrec (fun x : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.2.1) :=
    fst.comp (snd.comp fst)
  have hL : Primrec (fun x : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.2.2) :=
    snd.comp (snd.comp fst)
  have ha : Primrec (fun x : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.1) := fst.comp snd
  have hb : Primrec (fun x : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.2) := snd.comp snd
  have h2M := prim_pow.comp (Primrec.const 2) hM
  have hX1 := Primrec.nat_min.comp (Primrec.nat_mul.comp (Primrec.const k) hT) h2M
  have hX2 := Primrec.nat_min.comp (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const k) hT)
    (Primrec.nat_mul.comp (Primrec.const (k - 1)) h2M)) h2M
  have hs1 := prim_sAt.comp (Primrec.pair hX1 (Primrec.pair hM hL))
  have hs2 := prim_sAt.comp (Primrec.pair hX2 (Primrec.pair hM hL))
  have hg := Primrec.pair
    (Primrec.nat_sub.comp (Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const (2 * k)) (snd.comp ha))
        (snd.comp hb))
      (Primrec.nat_mul.comp (fst.comp ha) (snd.comp hb)))
      (Primrec.nat_mul.comp (fst.comp hb) (snd.comp ha)))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const (2 * (k - 1))) (snd.comp ha))
      (snd.comp hb))
  exact prim_fadd.comp (prim_fadd.comp (prim_fmul.comp ha (prim_fsub.comp (Primrec.const (1, 1)) hs1))
    (prim_fmul.comp hb hs2)) (prim_fmul.comp hg (prim_fsub.comp hs1 hs2))

theorem prim_out (k D E : ℕ) : Primrec (fun p : ℕ × ℕ × ℕ =>
    out k D E (Nat.unpair p.1).1 (Nat.unpair p.1).2 p.2.1 p.2.2) := by
  unfold out
  dsimp only
  have hn : Primrec (fun p : ℕ × ℕ × ℕ => (Nat.unpair p.1).2) := snd.comp (Primrec.unpair.comp fst)
  have he : Primrec (fun p : ℕ × ℕ × ℕ => (Nat.unpair p.1).1) := fst.comp (Primrec.unpair.comp fst)
  have hM := Primrec.nat_add.comp hn (Primrec.const E)
  have hN := Primrec.nat_add.comp hn (Primrec.const D)
  have hL := Primrec.nat_add.comp (Primrec.nat_add.comp hM hN) (Primrec.const 6)
  have hq := prim_decodeFrac.comp he
  have h2M := prim_pow.comp (Primrec.const 2) hM
  have hT := Primrec.nat_min.comp h2M
    (Primrec.nat_div.comp (Primrec.nat_mul.comp (fst.comp hq) h2M) (snd.comp hq))
  have hV := (prim_pAt k).comp (Primrec.pair (Primrec.pair hT (Primrec.pair hM hL))
    (Primrec.pair (prim_decodeFrac.comp (fst.comp snd)) (prim_decodeFrac.comp (snd.comp snd))))
  have h4 := prim_pow.comp (Primrec.const 2) (Primrec.nat_add.comp hn (Primrec.const 4))
  have h5 := prim_pow.comp (Primrec.const 2) (Primrec.nat_add.comp hn (Primrec.const 5))
  exact Primrec₂.natPair.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp
      (Primrec.const 2) (Primrec.nat_div.comp (Primrec.nat_mul.comp (fst.comp hV) h4)
        (snd.comp hV))))) h5

end prim


/-! Values of fractions. -/

/-- The value of a fraction. -/
noncomputable def fv (x : ℕ × ℕ) : ℝ := (x.1 : ℝ) / x.2

theorem fv_nonneg (x : ℕ × ℕ) : 0 ≤ fv x := by unfold fv; positivity

theorem fv_fadd {x y : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) : fv (fadd x y) = fv x + fv y := by
  unfold fv fadd
  have : (x.2 : ℝ) ≠ 0 := by positivity
  have : (y.2 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem fv_fmul (x y : ℕ × ℕ) : fv (fmul x y) = fv x * fv y := by
  unfold fv fmul
  push_cast
  rw [mul_div_mul_comm]

theorem fv_fsub {x y : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) :
    fv (fsub x y) = max 0 (fv x - fv y) := by
  unfold fv fsub
  have h1 : (0 : ℝ) < x.2 := by exact_mod_cast hx
  have h2 : (0 : ℝ) < y.2 := by exact_mod_cast hy
  simp only
  rcases le_total (y.1 * x.2) (x.1 * y.2) with h | h
  · rw [Nat.cast_sub h]
    have : (y.1 : ℝ) * x.2 ≤ x.1 * y.2 := by exact_mod_cast h
    rw [max_eq_right]
    · push_cast; field_simp
    · rw [sub_nonneg, div_le_div_iff₀ h2 h1]; linarith
  · rw [Nat.sub_eq_zero_of_le h]
    have : (x.1 : ℝ) * y.2 ≤ y.1 * x.2 := by exact_mod_cast h
    rw [max_eq_left]
    · simp
    · rw [sub_nonpos, div_le_div_iff₀ h1 h2]; linarith

/-! The exponential series. -/

theorem expSum_rec (T j : ℕ) : expSum T (j + 2) =
    fadd (expSum T (j + 1)) (1, T ^ (j + 1) * (j + 1).factorial) := by
  simp [expSum]

theorem expSum_pos {T : ℕ} (hT : 0 < T) (L : ℕ) : 0 < (expSum T L).1 ∧ 0 < (expSum T L).2 := by
  rcases L with _ | L
  · simp [expSum]
  induction L with
  | zero => simp [expSum]
  | succ j ih =>
    rw [expSum_rec]
    have hd : 0 < T ^ (j + 1) * (j + 1).factorial := by positivity
    simp only [fadd]
    constructor
    · have := ih.1; positivity
    · have := ih.2; positivity

theorem fv_expSum {T : ℕ} (hT : 0 < T) (L : ℕ) (hL : 0 < L) :
    fv (expSum T L) = ∑ i ∈ Finset.range L, (1 / (T : ℝ)) ^ i / i.factorial := by
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
  induction j with
  | zero => simp [expSum, fv]
  | succ j ih =>
    rw [expSum_rec, fv_fadd (expSum_pos hT _).2
      (by show 0 < T ^ (j + 1) * (j + 1).factorial; positivity), ih (by omega),
      Finset.sum_range_succ _ (j + 1)]
    congr 1
    unfold fv
    push_cast
    rw [div_pow, one_pow]
    field_simp

theorem fv_expSum_ge_one {T : ℕ} (hT : 0 < T) {L : ℕ} (hL : 0 < L) : 1 ≤ fv (expSum T L) := by
  rw [fv_expSum hT L hL]
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have : 0 ≤ ∑ i ∈ Finset.range j, (1 / (T : ℝ)) ^ (i + 1) / ((i + 1).factorial : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem two_pow_le_factorial (L : ℕ) : 2 ^ (L - 1) ≤ L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rcases L with _ | L
    · simp
    · rw [Nat.factorial_succ]
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [pow_succ]
      nlinarith [Nat.factorial_pos (L + 1)]

theorem exp_err {T : ℕ} (hT : 0 < T) {L : ℕ} (hL : 0 < L) :
    |Real.exp (1 / T) - fv (expSum T L)| ≤ 2 / L.factorial := by
  rw [fv_expSum hT L hL]
  have hx : |(1 / (T : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    rw [div_le_one (by exact_mod_cast hT)]; exact_mod_cast hT
  refine (Real.exp_bound hx hL).trans ?_
  have h1 : |(1 / (T : ℝ))| ^ L ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hf : (0 : ℝ) < L.factorial := by exact_mod_cast Nat.factorial_pos L
  calc |(1 / (T : ℝ))| ^ L * (((L.succ : ℕ) : ℝ) / (L.factorial * L))
      ≤ 1 * (((L.succ : ℕ) : ℝ) / (L.factorial * L)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ 2 / L.factorial := by
        rw [one_mul, div_le_div_iff₀ (by positivity) hf]
        push_cast
        nlinarith

theorem pow_sub_pow_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (K : ℕ) :
    |u ^ K - v ^ K| ≤ K * |u - v| := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : u ^ (K + 1) - v ^ (K + 1) = u * (u ^ K - v ^ K) + v ^ K * (u - v) := by ring
    rw [e]
    have hvK : v ^ K ≤ 1 := pow_le_one₀ hv0 hv1
    have hvK0 : 0 ≤ v ^ K := pow_nonneg hv0 K
    calc |u * (u ^ K - v ^ K) + v ^ K * (u - v)|
        ≤ |u * (u ^ K - v ^ K)| + |v ^ K * (u - v)| := abs_add_le _ _
      _ = u * |u ^ K - v ^ K| + v ^ K * |u - v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg hvK0]
      _ ≤ 1 * (K * |u - v|) + 1 * |u - v| := by
        gcongr
      _ = ((K + 1 : ℕ) : ℝ) * |u - v| := by push_cast; ring

theorem eAt_pos {T : ℕ} (M L : ℕ) : 0 < (eAt T M L).2 := by
  unfold eAt
  split_ifs with h
  · simp
  · exact pow_pos (expSum_pos (Nat.pos_of_ne_zero h) L).1 _

theorem eAt_num_pos {T : ℕ} (hT : T ≠ 0) (M L : ℕ) : 0 < (eAt T M L).1 := by
  unfold eAt
  rw [if_neg hT]
  exact pow_pos (expSum_pos (Nat.pos_of_ne_zero hT) L).2 _

theorem glue_pos {x : ℝ} (hx : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
  simp [expNegInvGlue, not_le.2 hx]

theorem eAt_err (T M : ℕ) {L : ℕ} (hL : 0 < L) :
    |expNegInvGlue (T / 2 ^ M) - fv (eAt T M L)| ≤ 2 ^ M * (2 / L.factorial) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [eAt, fv, expNegInvGlue]; positivity
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set P := fv (expSum T L) with hP
  have hP1 : 1 ≤ P := fv_expSum_ge_one hT hL
  have hv : fv (eAt T M L) = (1 / P) ^ (2 ^ M) := by
    unfold eAt fv
    rw [if_neg hT.ne']
    have := (expSum_pos hT L)
    simp only [hP, fv]
    push_cast
    rw [one_div_div, div_pow]
  have hg : expNegInvGlue (T / 2 ^ M) = Real.exp (-(1 / T)) ^ (2 ^ M) := by
    rw [glue_pos (by positivity), ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hv, hg]
  have he1 : 1 ≤ Real.exp (1 / T) := Real.one_le_exp (by positivity)
  have hu0 : 0 ≤ Real.exp (-(1 / T)) := (Real.exp_pos _).le
  have hu1 : Real.exp (-(1 / T)) ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
  have hv0 : 0 ≤ 1 / P := by positivity
  have hv1 : 1 / P ≤ 1 := by rw [div_le_one (by linarith)]; exact hP1
  refine (pow_sub_pow_le hu0 hu1 hv0 hv1 _).trans ?_
  push_cast
  gcongr
  rw [Real.exp_neg, ← one_div]
  have hd : |1 / Real.exp (1 / T) - 1 / P| = |Real.exp (1 / T) - P| / (Real.exp (1 / T) * P) := by
    have hP0 : (0 : ℝ) < P := by linarith
    have he0 := Real.exp_pos (1 / (T : ℝ))
    rw [show 1 / Real.exp (1 / T) - 1 / P = (P - Real.exp (1 / T)) / (Real.exp (1 / T) * P) by
      field_simp, abs_div, abs_of_pos (mul_pos he0 hP0), abs_sub_comm]
  rw [hd, div_le_iff₀ (mul_pos (Real.exp_pos _) (by linarith))]
  have := exp_err hT hL
  rw [← hP] at this
  have h2 : 1 ≤ Real.exp (1 / T) * P := one_le_mul_of_one_le_of_one_le he1 hP1
  have h3 : 0 ≤ 2 / (L.factorial : ℝ) := by positivity
  nlinarith [abs_nonneg (Real.exp (1 / T) - P)]

theorem glue_sum_ge (x : ℝ) :
    1 / 8 ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
  have hh : expNegInvGlue (1 / 2) = Real.exp (-2) := by
    rw [glue_pos (by norm_num)]; norm_num
  have he : 1 / 8 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div, one_div_le_one_div (by norm_num) (Real.exp_pos _)]
    have := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have n1 := expNegInvGlue.nonneg x
  have n2 := expNegInvGlue.nonneg (1 - x)
  rcases le_total (1 / 2) x with h | h
  · have := expNegInvGlue.monotone h
    linarith
  · have := expNegInvGlue.monotone (show (1 : ℝ) / 2 ≤ 1 - x by linarith)
    linarith

theorem quot_err {U V u v ε : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 1 / 8 ≤ U + V) (hε : ε ≤ 1 / 32) (h1 : |u - U| ≤ ε) (h2 : |v - V| ≤ ε) :
    |u / (u + v) - U / (U + V)| ≤ 16 * ε := by
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have huv : 1 / 16 ≤ u + v := by linarith
  have hUV : 0 < U + V := by linarith
  have huv0 : 0 < u + v := by linarith
  have key : u / (u + v) - U / (U + V) = ((u - U) * V - U * (v - V)) / ((u + v) * (U + V)) := by
    field_simp; ring
  rw [key, abs_div, abs_of_pos (mul_pos huv0 hUV), div_le_iff₀ (mul_pos huv0 hUV)]
  have hn : |(u - U) * V - U * (v - V)| ≤ ε * (U + V) := by
    rw [abs_le]; constructor <;> nlinarith
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) h1
  have := mul_le_mul_of_nonneg_left (show 1 ≤ 16 * (u + v) by linarith) (mul_nonneg hε0 hUV.le)
  nlinarith

theorem sAt_pos (T M L : ℕ) : 0 < (sAt T M L).2 := by
  unfold sAt
  simp only
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have : 2 ^ M - 0 ≠ 0 := by simp
    have := eAt_num_pos this M L
    have := eAt_pos (T := 0) M L
    positivity
  · have := eAt_num_pos hT.ne' M L
    have := eAt_pos (T := 2 ^ M - T) M L
    positivity

theorem fv_sAt (T M L : ℕ) : fv (sAt T M L) =
    fv (eAt T M L) / (fv (eAt T M L) + fv (eAt (2 ^ M - T) M L)) := by
  have hp := sAt_pos T M L
  have h1 : (0 : ℝ) < (eAt T M L).2 := by exact_mod_cast eAt_pos M L
  have h2 : (0 : ℝ) < (eAt (2 ^ M - T) M L).2 := by exact_mod_cast eAt_pos M L
  unfold sAt at hp ⊢
  unfold fv
  simp only at hp ⊢
  have h3 : (0 : ℝ) < ((eAt T M L).1 * (eAt (2 ^ M - T) M L).2 +
      (eAt (2 ^ M - T) M L).1 * (eAt T M L).2 : ℕ) := by exact_mod_cast hp
  push_cast at h3 ⊢
  rw [div_add_div _ _ h1.ne' h2.ne', div_div_div_eq]
  have h4 : (0 : ℝ) < (eAt T M L).2 * ((eAt T M L).1 * (eAt (2 ^ M - T) M L).2 +
      (eAt T M L).2 * (eAt (2 ^ M - T) M L).1) := by
    refine mul_pos h1 ?_
    rw [mul_comm ((eAt T M L).2 : ℝ)]; exact h3
  rw [div_eq_div_iff h3.ne' h4.ne']
  ring

theorem S_eq (y : ℝ) : Real.smoothTransition y =
    expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)) := rfl

theorem sAt_err {T M L : ℕ} (hT : T ≤ 2 ^ M) (hL : 0 < L)
    (hε : (2 : ℝ) ^ M * (2 / L.factorial) ≤ 1 / 32) :
    |Real.smoothTransition (T / 2 ^ M) - fv (sAt T M L)| ≤ 16 * (2 ^ M * (2 / L.factorial)) ∧
      0 ≤ fv (sAt T M L) ∧ fv (sAt T M L) ≤ 1 := by
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  have hx0 : (0 : ℝ) ≤ T / 2 ^ M := by positivity
  have hx1 : (T : ℝ) / 2 ^ M ≤ 1 := by
    rw [div_le_one hM]; exact_mod_cast hT
  have h1m : 1 - (T : ℝ) / 2 ^ M = ((2 ^ M - T : ℕ) : ℝ) / 2 ^ M := by
    rw [Nat.cast_sub hT]; push_cast; field_simp
  have e1 := eAt_err T M hL (L := L)
  have e2 := eAt_err (2 ^ M - T) M hL (L := L)
  rw [← h1m] at e2
  have hu := fv_nonneg (eAt T M L)
  have hv := fv_nonneg (eAt (2 ^ M - T) M L)
  rw [fv_sAt, S_eq]
  refine ⟨?_, by positivity, ?_⟩
  · rw [abs_sub_comm]
    exact quot_err (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _) hu hv (glue_sum_ge _) hε
      (by rw [abs_sub_comm]; exact e1) (by rw [abs_sub_comm]; exact e2)
  · rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]; linarith



open OMA.S_mo_51408_c2 Real


theorem S_add_S_one_sub (x : ℝ) : Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  have h := smoothTransition.pos_denom x
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, div_self h.ne']

theorem S_cont : Continuous Real.smoothTransition := smoothTransition.contDiff (n := 0).continuous

theorem integral_S : ∫ x in (0 : ℝ)..1, Real.smoothTransition x = 1 / 2 := by
  have h1 : ∫ x in (0 : ℝ)..1, Real.smoothTransition (1 - x) = ∫ x in (0 : ℝ)..1, Real.smoothTransition x := by
    rw [intervalIntegral.integral_comp_sub_left]; norm_num
  have h2 : ∫ x in (0 : ℝ)..1, (Real.smoothTransition x + Real.smoothTransition (1 - x)) = 1 := by
    simp [S_add_S_one_sub]
  have c1 : Continuous fun x : ℝ => Real.smoothTransition (1 - x) := S_cont.comp (by fun_prop)
  rw [intervalIntegral.integral_add (f := fun x => Real.smoothTransition x) (g := fun x => Real.smoothTransition (1 - x))
    (S_cont.intervalIntegrable _ _) (c1.intervalIntegrable _ _), h1] at h2
  linarith

theorem integral_S_mul {k : ℝ} (hk : 1 ≤ k) : ∫ x in (0 : ℝ)..1, Real.smoothTransition (k * x) = 1 - 1 / (2 * k) := by
  have hk0 : k ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left _ hk0, mul_zero, mul_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1) (S_cont.intervalIntegrable _ _)
      (S_cont.intervalIntegrable _ _), integral_S]
  have : ∫ x in (1 : ℝ)..k, Real.smoothTransition x = ∫ x in (1 : ℝ)..k, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hk] at hx
    exact smoothTransition.one_of_one_le hx.1
  rw [this, intervalIntegral.integral_const, smul_eq_mul]
  simp only [smul_eq_mul, mul_one]
  field_simp
  ring

theorem integral_S_mul_sub {k : ℝ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, Real.smoothTransition (k * x - (k - 1)) = 1 / (2 * k) := by
  have hk0 : k ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_sub _ hk0, mul_zero, mul_one, zero_sub, sub_sub_cancel,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (S_cont.intervalIntegrable _ _)
      (S_cont.intervalIntegrable _ _), integral_S]
  have : ∫ x in -(k - 1)..(0 : ℝ), Real.smoothTransition x = ∫ x in -(k - 1)..(0 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact smoothTransition.zero_of_nonpos hx.2
  rw [this, intervalIntegral.integral_zero, zero_add, smul_eq_mul]
  field_simp

variable {a b : ℝ} {k : ℕ}

theorem density_contDiff : ContDiff ℝ ∞ (density a b k) := by
  unfold density
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (k * x)) :=
    smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (k * x - (k - 1))) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.mul (contDiff_const.sub h1)).add (contDiff_const.mul h2)).add
    (contDiff_const.mul (h1.sub h2))

theorem density_left (hk : 2 ≤ k) {x : ℝ} (hx : x ≤ 0) : density a b k x = a := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : Real.smoothTransition (k * x) = 0 := smoothTransition.zero_of_nonpos (by nlinarith)
  have e2 : Real.smoothTransition (k * x - (k - 1)) = 0 := smoothTransition.zero_of_nonpos (by nlinarith)
  simp [density, e1, e2]

theorem density_right (hk : 2 ≤ k) {x : ℝ} (hx : 1 ≤ x) : density a b k x = b := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : Real.smoothTransition (k * x) = 1 := smoothTransition.one_of_one_le (by nlinarith)
  have e2 : Real.smoothTransition (k * x - (k - 1)) = 1 := smoothTransition.one_of_one_le (by nlinarith)
  simp [density, e1, e2]

theorem coef_nonneg (hk : 2 ≤ k) (hab : a + b ≤ 2 * k) : 0 ≤ (2 * k - a - b) / (2 * (k - 1)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply div_nonneg <;> linarith

theorem density_nonneg (hk : 2 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2 * k) (x : ℝ) :
    0 ≤ density a b k x := by
  unfold density
  have h1 := smoothTransition.le_one (k * x)
  have h2 := smoothTransition.nonneg (k * x - (k - 1))
  have h3 : Real.smoothTransition (k * x - (k - 1)) ≤ Real.smoothTransition (k * x) := smoothTransition.monotone (by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith)
  have hc := coef_nonneg hk hab
  have := mul_nonneg ha (sub_nonneg.2 h1)
  have := mul_nonneg hb h2
  have := mul_nonneg hc (sub_nonneg.2 h3)
  linarith

theorem density_integral (hk : 2 ≤ k) : ∫ x in (0 : ℝ)..1, density a b k x = 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have c1 : Continuous fun x : ℝ => Real.smoothTransition (k * x) := S_cont.comp (continuous_const.mul continuous_id)
  have c2 : Continuous fun x : ℝ => Real.smoothTransition (k * x - (k - 1)) :=
    S_cont.comp ((continuous_const.mul continuous_id).sub continuous_const)
  unfold density
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub, intervalIntegral.integral_sub, integral_S_mul hk1,
    integral_S_mul_sub hk1]
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  all_goals first
    | exact intervalIntegrable_const
    | exact c1.intervalIntegrable _ _
    | exact c2.intervalIntegrable _ _
    | exact (continuous_const.sub c1).intervalIntegrable _ _
    | exact (continuous_const.mul (continuous_const.sub c1)).intervalIntegrable _ _
    | exact (continuous_const.mul c2).intervalIntegrable _ _
    | exact (continuous_const.mul (c1.sub c2)).intervalIntegrable _ _
    | exact ((continuous_const.mul (continuous_const.sub c1)).add
        (continuous_const.mul c2)).intervalIntegrable _ _

/-- A smooth function that is constant on a closed half-line has all derivatives zero at its
end point. -/
theorem flat_of_const {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {x₀ : ℝ} (s : Set ℝ)
    (hs : s = Set.Iic x₀ ∨ s = Set.Ici x₀) (hc : ∀ x ∈ s, g x = g x₀) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n g x₀ = 0 := by
  have hcont : Continuous (iteratedDeriv n g) :=
    hg.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  have hzero : ∀ y ∈ interior s, iteratedDeriv n g y = 0 := by
    intro y hy
    have hev : g =ᶠ[nhds y] fun _ => g x₀ :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hy) hc
    rw [hev.iteratedDeriv_eq]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [iteratedDeriv_succ', deriv_const']
    simp
  have hcl : x₀ ∈ closure (interior s) := by
    rcases hs with rfl | rfl
    · rw [interior_Iic, closure_Iio]; simp
    · rw [interior_Ici, closure_Ioi]; simp
  exact (isClosed_eq hcont continuous_const).closure_subset_iff.2 hzero hcl

theorem density_flat (hk : 2 ≤ k) {n : ℕ} (hn : 0 < n) :
    iteratedDerivWithin n (density a b k) (Set.Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin n (density a b k) (Set.Icc 0 1) 1 = 0 := by
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hd := density_contDiff (a := a) (b := b) (k := k)
  constructor
  · rw [iteratedDerivWithin_eq_iteratedDeriv hu (hd.of_le (by exact_mod_cast le_top)).contDiffAt
      (by simp)]
    exact flat_of_const hd _ (Or.inl rfl) (fun x hx => by
      rw [density_left hk hx, density_left hk le_rfl]) hn
  · rw [iteratedDerivWithin_eq_iteratedDeriv hu (hd.of_le (by exact_mod_cast le_top)).contDiffAt
      (by simp)]
    exact flat_of_const hd _ (Or.inr rfl) (fun x hx => by
      rw [density_right hk hx, density_right hk le_rfl]) hn

theorem density_lipschitz : ∃ C : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    |density a b k x - density a b k y| ≤ C * |x - y| := by
  have hd := density_contDiff (a := a) (b := b) (k := k)
  have hc : Continuous (deriv (density a b k)) := hd.continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨C, hC⟩ := exists_nat_ge B
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (by simp))
  have hL : LipschitzOnWith (C : NNReal) (density a b k) (Set.Icc 0 1) := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ => (hd.differentiable (by simp)).differentiableAt) (fun x hx => ?_) (convex_Icc 0 1)
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_natCast]
    exact (hB x hx).trans hC
  refine ⟨C, fun x hx y hy => ?_⟩
  have := hL.dist_le_mul x hx y hy
  simpa [Real.dist_eq, NNReal.coe_natCast] using this



theorem mul_err (x y X Y : ℝ) : |x * y - X * Y| ≤ |x - X| * |y| + |X| * |y - Y| := by
  have : x * y - X * Y = (x - X) * y + X * (y - Y) := by ring
  rw [this, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

theorem max_err {t U : ℝ} (hU : 0 ≤ U) : |max 0 t - U| ≤ |t - U| := by
  have := abs_max_sub_max_le_abs t U 0
  rwa [max_comm t 0, max_eq_left hU] at this

theorem cast_sub_sub (x y z : ℕ) : ((x - y - z : ℕ) : ℝ) = max 0 ((x : ℝ) - y - z) := by
  rw [Nat.sub_sub]
  rcases le_total (y + z) x with h | h
  · rw [Nat.cast_sub h, max_eq_right] <;> push_cast
    · ring
    · have : ((y + z : ℕ) : ℝ) ≤ x := by exact_mod_cast h
      push_cast at this; linarith
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left]
    · simp
    · have : (x : ℝ) ≤ ((y + z : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith

theorem grid_S {k T M : ℕ} (hk : 1 ≤ k) (hT : T ≤ 2 ^ M) :
    Real.smoothTransition (k * ((T : ℝ) / 2 ^ M)) = Real.smoothTransition ((min (k * T) (2 ^ M) : ℕ) / 2 ^ M) ∧
    Real.smoothTransition (k * ((T : ℝ) / 2 ^ M) - (k - 1)) =
      Real.smoothTransition ((min (k * T - (k - 1) * 2 ^ M) (2 ^ M) : ℕ) / 2 ^ M) := by
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  have hTr : (T : ℝ) ≤ 2 ^ M := by exact_mod_cast hT
  constructor
  · rcases le_total (k * T) (2 ^ M) with h | h
    · rw [min_eq_left h]; push_cast; ring_nf
    · rw [min_eq_right h]
      have h' : (2 : ℝ) ^ M ≤ k * T := by exact_mod_cast h
      rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le]
      · push_cast; rw [div_self hM.ne']
      · rw [mul_div_assoc', le_div_iff₀ hM]; linarith
  · rcases le_total (k * T) ((k - 1) * 2 ^ M) with h | h
    · rw [Nat.sub_eq_zero_of_le h, min_eq_left (Nat.zero_le _)]
      have h' : (k : ℝ) * T ≤ (k - 1) * 2 ^ M := by
        have := (Nat.cast_le (α := ℝ)).2 h
        push_cast [Nat.cast_sub hk] at this; linarith
      rw [smoothTransition.zero_of_nonpos, smoothTransition.zero_of_nonpos] <;> simp
      rw [mul_div_assoc', div_le_iff₀ hM]; linarith
    · have hle : k * T - (k - 1) * 2 ^ M ≤ 2 ^ M := by
        have : k * T ≤ k * 2 ^ M := Nat.mul_le_mul_left k hT
        have e : k * 2 ^ M = (k - 1) * 2 ^ M + 2 ^ M := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
        omega
      rw [min_eq_left hle, Nat.cast_sub h]
      push_cast [Nat.cast_sub hk]
      congr 1
      field_simp

theorem gamma_val (k : ℕ) (α β : ℕ × ℕ) (hα : 0 < α.2) (hβ : 0 < β.2) (hk : 2 ≤ k) :
    fv (2 * k * α.2 * β.2 - α.1 * β.2 - β.1 * α.2, 2 * (k - 1) * α.2 * β.2) =
      max 0 (2 * k - fv α - fv β) / (2 * (k - 1)) := by
  unfold fv
  simp only
  rw [cast_sub_sub]
  have h1 : (0 : ℝ) < α.2 := by exact_mod_cast hα
  have h2 : (0 : ℝ) < β.2 := by exact_mod_cast hβ
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have e : (2 * k * α.2 * β.2 : ℕ) - (α.1 * β.2 : ℕ) - (β.1 * α.2 : ℕ) =
      ((α.2 : ℝ) * β.2) * (2 * k - α.1 / α.2 - β.1 / β.2) := by
    push_cast; field_simp
  have hP : (0 : ℝ) ≤ α.2 * β.2 := by positivity
  have hPne : (α.2 : ℝ) * β.2 ≠ 0 := by positivity
  rw [e, show max (0 : ℝ) (((α.2 : ℝ) * β.2) * (2 * (k : ℝ) - (α.1 : ℝ) / α.2 - (β.1 : ℝ) / β.2)) =
      ((α.2 : ℝ) * β.2) * max (0 : ℝ) (2 * (k : ℝ) - (α.1 : ℝ) / α.2 - (β.1 : ℝ) / β.2) by
    rw [mul_max_of_nonneg _ _ hP, mul_zero]]
  rw [show ((2 * (k - 1) * α.2 * β.2 : ℕ) : ℝ) = ((α.2 : ℝ) * β.2) * (2 * ((k : ℝ) - 1)) by
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring, mul_div_mul_left _ _ hPne]

theorem pAt_err {k T M L : ℕ} {α β : ℕ × ℕ} (hk : 2 ≤ k) (hT : T ≤ 2 ^ M) (hL : 0 < L)
    (hε : (2 : ℝ) ^ M * (2 / L.factorial) ≤ 1 / 32) (hα : 0 < α.2) (hβ : 0 < β.2)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2 * k)
    (hda : |fv α - a| ≤ δ) (hdb : |fv β - b| ≤ δ) :
    |density a b k (T / 2 ^ M) - fv (pAt k T M L α β)| ≤
      4 * δ + (a + b + 2 * ((2 * k - a - b) / (2 * (k - 1)))) *
        (16 * ((2 : ℝ) ^ M * (2 / L.factorial))) ∧ 0 < (pAt k T M L α β).2 := by
  set X1 := min (k * T) (2 ^ M)
  set X2 := min (k * T - (k - 1) * 2 ^ M) (2 ^ M)
  set e := 16 * ((2 : ℝ) ^ M * (2 / L.factorial))
  set c := (2 * k - a - b) / (2 * (k - 1)) with hc
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc0 : 0 ≤ c := coef_nonneg hk hab
  obtain ⟨g1, g2⟩ := grid_S (k := k) (by omega) hT
  obtain ⟨s1e, s10, s11⟩ := sAt_err (min_le_right (k * T) (2 ^ M)) hL hε
  obtain ⟨s2e, s20, s21⟩ := sAt_err (min_le_right (k * T - (k - 1) * 2 ^ M) (2 ^ M)) hL hε
  set s1 := sAt X1 M L
  set s2 := sAt X2 M L
  set S1 := Real.smoothTransition ((X1 : ℝ) / 2 ^ M)
  set S2 := Real.smoothTransition ((X2 : ℝ) / 2 ^ M)
  have hS12 : S2 ≤ S1 := by
    rw [← g1, ← g2]; exact smoothTransition.monotone (by linarith)
  have hS1 := smoothTransition.le_one ((X1 : ℝ) / 2 ^ M)
  have hS2 := smoothTransition.nonneg ((X2 : ℝ) / 2 ^ M)
  have p1 : 0 < s1.2 := sAt_pos _ _ _
  have p2 : 0 < s2.2 := sAt_pos _ _ _
  have p11 : 0 < (1, 1).2 := Nat.one_pos
  have pg : 0 < (2 * (k - 1) * α.2 * β.2) := by
    have : 0 < k - 1 := by omega
    positivity
  have hval : fv (pAt k T M L α β) = fv α * max 0 (1 - fv s1) + fv β * fv s2 +
      (max 0 (2 * k - fv α - fv β) / (2 * (k - 1))) * max 0 (fv s1 - fv s2) := by
    unfold pAt
    rw [fv_fadd, fv_fadd, fv_fmul, fv_fmul, fv_fmul, fv_fsub p11 p1, fv_fsub p1 p2,
      gamma_val k α β hα hβ hk]
    · (simp only [fv, Nat.cast_one, div_one]) <;> rfl
    all_goals simp only [fmul, fsub, fadd]; positivity
  have hpos : 0 < (pAt k T M L α β).2 := by
    unfold pAt; simp only [fmul, fsub, fadd]; positivity
  refine ⟨?_, hpos⟩
  rw [hval]
  have hd : density a b k (T / 2 ^ M) = a * (1 - S1) + b * S2 + c * (S1 - S2) := by
    unfold density; rw [g1, g2]
  rw [hd]
  have e1 : |S1 - fv s1| ≤ e := s1e
  have e2 : |S2 - fv s2| ≤ e := s2e
  have m1 : max 0 (1 - fv s1) = 1 - fv s1 := max_eq_right (by linarith)
  have hm2 : |max 0 (fv s1 - fv s2) - (S1 - S2)| ≤ 2 * e := by
    refine (max_err (by linarith)).trans ?_
    rw [abs_sub_comm] at e1 e2
    calc |fv s1 - fv s2 - (S1 - S2)| = |(fv s1 - S1) - (fv s2 - S2)| := by ring_nf
      _ ≤ |fv s1 - S1| + |fv s2 - S2| := abs_sub _ _
      _ ≤ 2 * e := by linarith
  have hg : |max 0 (2 * k - fv α - fv β) / (2 * (k - 1)) - c| ≤ 2 * δ := by
    have hden : (0 : ℝ) < 2 * (k - 1) := by linarith
    rw [hc, ← sub_div, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have := max_err (t := 2 * k - fv α - fv β) (U := 2 * k - a - b) (by linarith)
    have h3 : |2 * k - fv α - fv β - (2 * k - a - b)| ≤ 2 * δ := by
      calc |2 * k - fv α - fv β - (2 * k - a - b)| = |(a - fv α) + (b - fv β)| := by ring_nf
        _ ≤ |a - fv α| + |b - fv β| := abs_add_le _ _
        _ ≤ 2 * δ := by rw [abs_sub_comm a, abs_sub_comm b]; linarith
    have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hda
    nlinarith
  have hm2a : max 0 (fv s1 - fv s2) ≤ 1 := max_le (by norm_num) (by linarith)
  have hm2b : 0 ≤ max 0 (fv s1 - fv s2) := le_max_left _ _
  have t1 := mul_err (fv α) (1 - fv s1) a (1 - S1)
  have t2 := mul_err (fv β) (fv s2) b S2
  have t3 := mul_err (max 0 (2 * k - fv α - fv β) / (2 * (k - 1))) (max 0 (fv s1 - fv s2)) c (S1 - S2)
  rw [m1]
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - fv s1), abs_of_nonneg ha] at t1
  rw [abs_of_nonneg s20, abs_of_nonneg hb] at t2
  rw [abs_of_nonneg hm2b, abs_of_nonneg hc0] at t3
  have u1 : |1 - fv s1 - (1 - S1)| ≤ e := by
    rw [show 1 - fv s1 - (1 - S1) = S1 - fv s1 by ring]; exact e1
  have u2 : |fv s2 - S2| ≤ e := by rw [abs_sub_comm]; exact e2
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hda
  have he : 0 ≤ e := le_trans (abs_nonneg _) e1
  calc |a * (1 - S1) + b * S2 + c * (S1 - S2) -
        (fv α * (1 - fv s1) + fv β * fv s2 +
          max 0 (2 * k - fv α - fv β) / (2 * (k - 1)) * max 0 (fv s1 - fv s2))|
      = |(fv α * (1 - fv s1) - a * (1 - S1)) + (fv β * fv s2 - b * S2) +
          (max 0 (2 * k - fv α - fv β) / (2 * (k - 1)) * max 0 (fv s1 - fv s2) - c * (S1 - S2))| := by
        rw [abs_sub_comm]; ring_nf
    _ ≤ |fv α * (1 - fv s1) - a * (1 - S1)| + |fv β * fv s2 - b * S2| +
          |max 0 (2 * k - fv α - fv β) / (2 * (k - 1)) * max 0 (fv s1 - fv s2) - c * (S1 - S2)| :=
        abs_add_three _ _ _
    _ ≤ (δ * 1 + a * e) + (δ * 1 + b * e) + (2 * δ * 1 + c * (2 * e)) := by
        gcongr
        · exact t1.trans (by gcongr <;> linarith)
        · exact t2.trans (by gcongr <;> linarith)
        · exact t3.trans (by gcongr)
    _ = 4 * δ + (a + b + 2 * c) * e := by ring


theorem decodeFrac_encode (r : ℚ) : 0 < (decodeFrac (Encodable.encode r)).2 ∧
    fv (decodeFrac (Encodable.encode r)) = max 0 (r : ℝ) := by
  have he : Encodable.encode r = Nat.pair (Encodable.encode r.num) r.den := rfl
  unfold decodeFrac
  rw [he, Nat.unpair_pair]
  simp only
  refine ⟨r.den_pos, ?_⟩
  have hr : (r : ℝ) = r.num / r.den := Rat.cast_def r
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  rcases h : r.num with n | n
  · have e : Encodable.encode (Int.ofNat n) = 2 * n := rfl
    rw [e, if_pos (by omega), show 2 * n / 2 = n by omega]
    rw [h] at hr
    unfold fv
    simp only
    rw [max_eq_right (by rw [hr]; apply div_nonneg _ hd.le; simp), hr]
    simp
  · have e : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
    rw [e, if_neg (by omega)]
    rw [h] at hr
    unfold fv
    simp only [Nat.cast_zero, zero_div]
    rw [max_eq_left]
    rw [hr]
    apply div_nonpos_of_nonpos_of_nonneg _ hd.le
    simp only [Int.cast_negSucc]
    push_cast
    linarith

theorem grid_T (q : ℚ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (M : ℕ) :
    min (2 ^ M) ((decodeFrac (Encodable.encode q)).1 * 2 ^ M / (decodeFrac (Encodable.encode q)).2)
      ≤ 2 ^ M ∧
    |x - (min (2 ^ M) ((decodeFrac (Encodable.encode q)).1 * 2 ^ M /
      (decodeFrac (Encodable.encode q)).2) : ℕ) / 2 ^ M| ≤ |x - q| + 1 / 2 ^ M := by
  obtain ⟨hpos, hval⟩ := decodeFrac_encode q
  set d := decodeFrac (Encodable.encode q)
  refine ⟨min_le_left _ _, ?_⟩
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  have hd : (0 : ℝ) < d.2 := by exact_mod_cast hpos
  set w := d.1 * 2 ^ M / d.2 with hw
  have hw1 : (w : ℝ) ≤ d.1 * 2 ^ M / d.2 := by
    rw [hw]; exact_mod_cast (Nat.cast_div_le (α := ℝ))
  have hw2 : (d.1 : ℝ) * 2 ^ M < (w + 1) * d.2 := by
    have h1 := Nat.div_add_mod (d.1 * 2 ^ M) d.2
    have h2 := Nat.mod_lt (d.1 * 2 ^ M) hpos
    have : d.1 * 2 ^ M < (w + 1) * d.2 := by rw [hw]; nlinarith
    exact_mod_cast this
  have hQ : fv d = max 0 (q : ℝ) := hval
  unfold fv at hQ
  have hxQ : |x - max 0 (q : ℝ)| ≤ |x - q| := by
    have := abs_max_sub_max_le_abs x (q : ℝ) 0
    rwa [max_eq_left hx.1, max_comm] at this
  rcases le_total (2 ^ M) w with h | h
  · rw [min_eq_left h]
    push_cast
    rw [div_self hM.ne']
    have hw' : (2 : ℝ) ^ M ≤ w := by exact_mod_cast h
    have hQ1 : 1 ≤ max 0 (q : ℝ) := by
      rw [← hQ, le_div_iff₀ hd]
      rw [le_div_iff₀ hd] at hw1
      nlinarith
    have hq1 : 1 ≤ (q : ℝ) := by
      rcases le_total 0 (q : ℝ) with h0 | h0
      · rwa [max_eq_right h0] at hQ1
      · rw [max_eq_left h0] at hQ1; linarith
    rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith [hx.2])]
    have : (0 : ℝ) ≤ 1 / 2 ^ M := by positivity
    linarith
  · rw [min_eq_right h]
    have e1 : |max 0 (q : ℝ) - w / 2 ^ M| ≤ 1 / 2 ^ M := by
      rw [← hQ, abs_le]
      constructor
      · rw [neg_le_sub_iff_le_add]
        have h3 : (w : ℝ) / 2 ^ M ≤ d.1 / d.2 := by
          have hw1' := hw1
          rw [le_div_iff₀ hd] at hw1'
          rw [div_le_div_iff₀ hM hd]; linarith
        have : (0 : ℝ) ≤ 1 / 2 ^ M := by positivity
        linarith
      · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hd hM]
        nlinarith
    calc |x - w / 2 ^ M| = |(x - max 0 (q : ℝ)) + (max 0 (q : ℝ) - w / 2 ^ M)| := by ring_nf
      _ ≤ |x - max 0 (q : ℝ)| + |max 0 (q : ℝ) - w / 2 ^ M| := abs_add_le _ _
      _ ≤ |x - q| + 1 / 2 ^ M := add_le_add hxQ e1

theorem output_val (V : ℕ × ℕ) (hV : 0 < V.2) (n : ℕ) :
    Encodable.encode ((((2 * (V.1 * 2 ^ (n + 4) / V.2) + 1 : ℕ) : ℤ) : ℚ) / (((2 ^ (n + 5) : ℕ) : ℤ) : ℚ)) =
      Nat.pair (2 * (2 * (V.1 * 2 ^ (n + 4) / V.2) + 1)) (2 ^ (n + 5)) ∧
    |fv V - ((((((2 * (V.1 * 2 ^ (n + 4) / V.2) + 1 : ℕ) : ℤ) : ℚ) /
      (((2 ^ (n + 5) : ℕ) : ℤ) : ℚ)) : ℚ) : ℝ)| ≤ 1 / 2 ^ (n + 5) := by
  set K := V.1 * 2 ^ (n + 4) / V.2 with hK
  have hcop : ((2 * K + 1 : ℕ) : ℤ).natAbs.Coprime ((2 ^ (n + 5) : ℕ) : ℤ).natAbs := by
    simp only [Int.natAbs_natCast]
    exact Nat.Coprime.pow_right _
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)))
  have hb : (0 : ℤ) < ((2 ^ (n + 5) : ℕ) : ℤ) := by positivity
  refine ⟨?_, ?_⟩
  · have hn := Rat.num_div_eq_of_coprime hb hcop
    have hd := Rat.den_div_eq_of_coprime hb hcop
    set r := (((2 * K + 1 : ℕ) : ℤ) : ℚ) / (((2 ^ (n + 5) : ℕ) : ℤ) : ℚ)
    have he : Encodable.encode r = Nat.pair (Encodable.encode r.num) r.den := rfl
    rw [he, hn]
    have hd' : r.den = 2 ^ (n + 5) := by exact_mod_cast hd
    rw [hd']
    rfl
  · have hV' : (0 : ℝ) < V.2 := by exact_mod_cast hV
    have h1 : (K : ℝ) ≤ V.1 * 2 ^ (n + 4) / V.2 := by rw [hK]; exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := V.1 * 2 ^ (n + 4)) (n := V.2))
    have h2 : (V.1 : ℝ) * 2 ^ (n + 4) < (K + 1) * V.2 := by
      have a1 := Nat.div_add_mod (V.1 * 2 ^ (n + 4)) V.2
      have a2 := Nat.mod_lt (V.1 * 2 ^ (n + 4)) hV
      have : V.1 * 2 ^ (n + 4) < (K + 1) * V.2 := by rw [hK]; nlinarith
      exact_mod_cast this
    unfold fv
    push_cast
    rw [le_div_iff₀ hV'] at h1
    have hP : (0 : ℝ) < 2 ^ (n + 4) := by positivity
    rw [abs_le]
    have e5 : (2 : ℝ) ^ (n + 5) = 2 * 2 ^ (n + 4) := by rw [pow_succ]; ring
    rw [e5]
    have hX : (0 : ℝ) < 2 * 2 ^ (n + 4) := by positivity
    constructor
    · rw [neg_le_sub_iff_le_add, div_add_div _ _ hV'.ne' hX.ne', div_le_div_iff₀ hX (mul_pos hV' hX)]
      nlinarith
    · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hV' hX]
      nlinarith


theorem factorial_bound (M N : ℕ) :
    (2 : ℝ) ^ M * (2 / (M + N + 6).factorial) ≤ (1 / 2) ^ (N + 4) := by
  have hf : (2 : ℝ) ^ (M + N + 5) ≤ (M + N + 6).factorial := by
    have := two_pow_le_factorial (M + N + 6)
    simp only [show M + N + 6 - 1 = M + N + 5 by omega] at this
    exact_mod_cast this
  have hp : (0 : ℝ) < 2 ^ (M + N + 5) := by positivity
  calc (2 : ℝ) ^ M * (2 / (M + N + 6).factorial) ≤ 2 ^ M * (2 / 2 ^ (M + N + 5)) := by
        gcongr
    _ = (1 / 2) ^ (N + 4) := by
        rw [one_div_pow, show M + N + 5 = M + (N + 4) + 1 by omega, pow_succ, pow_add]
        field_simp

theorem density_effective {a b : ℝ} {k : ℕ} (hk : 2 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 2 * k) (hca : ComputableReal a) (hcb : ComputableReal b) :
    Effective (density a b k) := by
  obtain ⟨ca, hca⟩ := hca
  obtain ⟨cb, hcb⟩ := hcb
  obtain ⟨C, hC⟩ := density_lipschitz (a := a) (b := b) (k := k)
  set c := (2 * k - a - b) / (2 * (k - 1)) with hc
  obtain ⟨R, hR⟩ := exists_nat_ge (a + b + 2 * c + 4)
  obtain ⟨D0, hD0⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (8 * (R + 1)) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨D, hD, hD1⟩ : ∃ D : ℕ, (1 / 2 : ℝ) ^ D < 1 / (8 * (R + 1)) ∧ 1 ≤ D :=
    ⟨D0 + 1, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hD0,
      by omega⟩
  obtain ⟨E, hE⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (16 * (C + 1)) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  -- the program
  let F : ℕ →. ℕ := fun k0 => (ca.eval ((Nat.unpair k0).2 + D)).bind fun ea =>
    (cb.eval ((Nat.unpair k0).2 + D)).map fun eb =>
      out k D E (Nat.unpair k0).1 (Nat.unpair k0).2 ea eb
  have hN : Computable (fun k0 : ℕ => (Nat.unpair k0).2 + D) :=
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const D)).to_comp
  have hF : Partrec F := by
    refine Partrec.bind (Nat.Partrec.Code.eval_part.comp (Computable.const ca) hN) ?_
    refine Partrec.map (Nat.Partrec.Code.eval_part.comp (Computable.const cb) (hN.comp Computable.fst)) ?_
    exact ((prim_out k D E).to_comp.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))).to₂
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hF)
  refine ⟨fun n => n + E, (Primrec.nat_add.comp Primrec.id (Primrec.const E)).to_comp, code,
    fun n q x hx hxq => ?_⟩
  set M := n + E
  set N := n + D
  set L := M + N + 6
  obtain ⟨ra, hra, hra'⟩ := hca N
  obtain ⟨rb, hrb, hrb'⟩ := hcb N
  obtain ⟨hαp, hαv⟩ := decodeFrac_encode ra
  obtain ⟨hβp, hβv⟩ := decodeFrac_encode rb
  set α := decodeFrac (Encodable.encode ra)
  set β := decodeFrac (Encodable.encode rb)
  obtain ⟨hT, hTx⟩ := grid_T q hx M
  set T := min (2 ^ M) ((decodeFrac (Encodable.encode q)).1 * 2 ^ M /
    (decodeFrac (Encodable.encode q)).2)
  have hfb := factorial_bound M N
  have hε : (2 : ℝ) ^ M * (2 / L.factorial) ≤ 1 / 32 := by
    refine hfb.trans ?_
    calc (1 / 2 : ℝ) ^ (N + 4) ≤ (1 / 2) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega)
      _ ≤ 1 / 32 := by norm_num
  have hda : |fv α - a| ≤ (1 / 2) ^ N := by
    rw [hαv]; refine (max_err ha).trans ?_; rw [abs_sub_comm]; exact hra'
  have hdb : |fv β - b| ≤ (1 / 2) ^ N := by
    rw [hβv]; refine (max_err hb).trans ?_; rw [abs_sub_comm]; exact hrb'
  obtain ⟨hp, hVpos⟩ := pAt_err hk hT (by omega) hε hαp hβp ha hb hab hda hdb
  set V := pAt k T M L α β
  obtain ⟨henc, hout⟩ := output_val V hVpos n
  set r : ℚ := (((2 * (V.1 * 2 ^ (n + 4) / V.2) + 1 : ℕ) : ℤ) : ℚ) / (((2 ^ (n + 5) : ℕ) : ℤ) : ℚ)
    with hrdef
  refine ⟨r, ?_, ?_⟩
  · rw [hcode]
    show _ ∈ F (Nat.pair (Encodable.encode q) n)
    simp only [F, Nat.unpair_pair]
    rw [Part.mem_bind_iff]
    refine ⟨Encodable.encode ra, hra, ?_⟩
    rw [Part.mem_map_iff]
    refine ⟨Encodable.encode rb, hrb, ?_⟩
    rw [henc]
    rfl
  · -- error budget
    have hM0 : (0 : ℝ) < 2 ^ M := by positivity
    have hy : (T : ℝ) / 2 ^ M ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hM0]; exact_mod_cast hT⟩
    have hc0 : 0 ≤ c := coef_nonneg hk hab
    have hRr : a + b + 2 * c + 4 ≤ (R : ℝ) := hR
    -- Lipschitz part
    have hL1 : |density a b k x - density a b k (T / 2 ^ M)| ≤ (1 / 8) * (1 / 2) ^ n := by
      refine (hC x hx _ hy).trans ?_
      have h1 : |x - (T : ℝ) / 2 ^ M| ≤ 2 * (1 / 2) ^ M := by
        refine hTx.trans ?_
        have : (1 : ℝ) / 2 ^ M = (1 / 2) ^ M := by rw [one_div_pow]
        rw [this]; linarith
      have hEM : (1 / 2 : ℝ) ^ M = (1 / 2) ^ n * (1 / 2) ^ E := pow_add _ _ _
      have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      have hE' : (C : ℝ) * (1 / 2) ^ E ≤ 1 / 16 := by
        have : (1 / 2 : ℝ) ^ E * (16 * (C + 1)) ≤ 1 := by
          rw [lt_div_iff₀ (by positivity)] at hE; linarith
        nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) E]
      calc (C : ℝ) * |x - (T : ℝ) / 2 ^ M| ≤ C * (2 * (1 / 2) ^ M) := by gcongr
        _ = 2 * (C * (1 / 2) ^ E) * (1 / 2) ^ n := by rw [hEM]; ring
        _ ≤ 2 * (1 / 16) * (1 / 2) ^ n := by gcongr
        _ = (1 / 8) * (1 / 2) ^ n := by ring
    -- approximation part
    have hA : |density a b k (T / 2 ^ M) - fv V| ≤ (1 / 8) * (1 / 2) ^ n := by
      refine hp.trans ?_
      have he : 16 * ((2 : ℝ) ^ M * (2 / L.factorial)) ≤ (1 / 2) ^ N := by
        have : (16 : ℝ) * (1 / 2) ^ (N + 4) = (1 / 2) ^ N := by rw [pow_add]; ring
        linarith
      have hND : (1 / 2 : ℝ) ^ N = (1 / 2) ^ n * (1 / 2) ^ D := pow_add _ _ _
      have hD' : (R : ℝ) * (1 / 2) ^ D ≤ 1 / 8 := by
        have h8 : (1 / 2 : ℝ) ^ D * (8 * (R + 1)) ≤ 1 := by
          rw [lt_div_iff₀ (by positivity)] at hD; exact hD.le
        have hpD := pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) D
        calc (R : ℝ) * (1 / 2) ^ D ≤ (R + 1) * (1 / 2) ^ D :=
              mul_le_mul_of_nonneg_right (by linarith) hpD.le
          _ = ((1 / 2) ^ D * (8 * (R + 1))) / 8 := by ring
          _ ≤ 1 / 8 := by gcongr
      have hab0 : 0 ≤ a + b + 2 * c := by linarith
      calc 4 * (1 / 2 : ℝ) ^ N + (a + b + 2 * c) * (16 * (2 ^ M * (2 / L.factorial)))
          ≤ 4 * (1 / 2) ^ N + (a + b + 2 * c) * (1 / 2) ^ N := by gcongr
        _ = (a + b + 2 * c + 4) * (1 / 2) ^ N := by ring
        _ ≤ R * (1 / 2) ^ N := by gcongr
        _ = (R * (1 / 2) ^ D) * (1 / 2) ^ n := by rw [hND]; ring
        _ ≤ (1 / 8) * (1 / 2) ^ n := by gcongr
    have hO : |fv V - (r : ℝ)| ≤ 1 / 2 ^ (n + 5) := hout
    have h5 : (1 : ℝ) / 2 ^ (n + 5) ≤ (1 / 8) * (1 / 2) ^ n := by
      rw [one_div_pow, pow_add]; norm_num
    have hpn : (0 : ℝ) < (1 / 2) ^ n := by positivity
    calc |density a b k x - (r : ℝ)| = |(density a b k x - density a b k (T / 2 ^ M)) +
          (density a b k (T / 2 ^ M) - fv V) + (fv V - r)| := by ring_nf
      _ ≤ |density a b k x - density a b k (T / 2 ^ M)| + |density a b k (T / 2 ^ M) - fv V| +
          |fv V - r| := abs_add_three _ _ _
      _ ≤ (1 / 8) * (1 / 2) ^ n + (1 / 8) * (1 / 2) ^ n + (1 / 8) * (1 / 2) ^ n := by
          gcongr; exact hO.trans h5
      _ ≤ (1 / 2) ^ n := by linarith

theorem computable_of_effective {p : ℝ → ℝ} (hp : Effective p) {y : ℚ}
    (hy : (y : ℝ) ∈ Set.Icc (0 : ℝ) 1) : ComputableReal (p y) := by
  obtain ⟨m, -, c, hc⟩ := hp
  have hf : Partrec (fun n : ℕ => c.eval (Nat.pair (Encodable.encode y) n)) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const c)
      ((Primrec₂.natPair.comp (Primrec.const _) Primrec.id).to_comp)
  obtain ⟨c', hc'⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf)
  refine ⟨c', fun n => ?_⟩
  obtain ⟨r, hr, hr'⟩ := hc n y y hy (by simp)
  exact ⟨r, by rw [hc']; exact hr, hr'⟩

theorem final :
    (∀ a b : ℝ, (∃ p, IsGood a b p) ↔
      0 ≤ a ∧ 0 ≤ b ∧ ComputableReal a ∧ ComputableReal b) ∧
    (∀ (a b : ℝ) (k : ℕ), 0 ≤ a → 0 ≤ b → ComputableReal a → ComputableReal b →
      2 ≤ k → a + b ≤ 2 * k → IsGood a b (density a b k)) := by
  have good : ∀ (a b : ℝ) (k : ℕ), 0 ≤ a → 0 ≤ b → ComputableReal a → ComputableReal b →
      2 ≤ k → a + b ≤ 2 * k → IsGood a b (density a b k) := by
    intro a b k ha hb hca hcb hk hab
    refine ⟨fun x _ => density_nonneg hk ha hb hab x, density_integral hk,
      density_contDiff.contDiffOn, density_left hk le_rfl, density_right hk le_rfl,
      fun n hn => density_flat hk hn, density_effective hk ha hb hab hca hcb⟩
  refine ⟨fun a b => ⟨?_, ?_⟩, good⟩
  · rintro ⟨p, hnn, -, -, h0, h1, -, heff⟩
    refine ⟨h0 ▸ hnn 0 (by simp), h1 ▸ hnn 1 (by simp), ?_, ?_⟩
    · have := computable_of_effective heff (y := 0) (by simp)
      simpa [h0] using this
    · have := computable_of_effective heff (y := 1) (by simp)
      simpa [h1] using this
  · rintro ⟨ha, hb, hca, hcb⟩
    obtain ⟨k, hk⟩ := exists_nat_ge (a + b)
    refine ⟨density a b (max 2 k), good a b _ ha hb hca hcb (le_max_left _ _) ?_⟩
    have : (k : ℝ) ≤ (max 2 k : ℕ) := by exact_mod_cast le_max_right 2 k
    linarith

end OMA.P51408c2

theorem OMA.solution : type_of% @OMA.S_mo_51408_c2.main := OMA.P51408c2.final
