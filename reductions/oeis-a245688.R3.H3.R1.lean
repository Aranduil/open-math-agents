import OMAReductions.R_oeis_a245688_R3
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Int.Fib.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# A245688: Exclusion of two even indices alongside a factor 5

This reduction eliminates the entire even-even branch (`j % 2 = 0`, `k % 2 = 0`,
`3 * j < k`) of `OMA.R_oeis_a245688_R3.H3`, leaving only the odd-odd branch split
by `j % 4 = 1` (`H1`) and `j % 4 = 3` (`H2`).

Proof credit: @cngilliland (writeup `EvenEven.md` and reusable quadratic-character,
sieve, and Lucas-identity helpers adapted from `MixedParity.lean`).
-/

open OMA.S_oeis_a245688

namespace OMA.R_oeis_a245688_R3_H3_R1

open Int (fib)

/-! ## Quadratic character test -/

private def js : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n + 1, a, b =>
    if b = 1 then 1
    else if a = 0 then 0
    else if a % 2 = 0 then
      if b % 8 = 3 ∨ b % 8 = 5 then -js n (a / 2) b else js n (a / 2) b
    else
      if a % 4 = 3 ∧ b % 4 = 3 then -js n (b % a) a else js n (b % a) a

private theorem js_ok (n a b : ℕ) (hb : b % 2 = 1) (h : js n a b ≠ 0) :
    jacobiSym a b = js n a b := by
  induction n generalizing a b with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    rw [js] at h ⊢
    split_ifs at h ⊢ with hb1 ha0 ha2 hsgn hsgn'
    · subst b
      exact jacobiSym.one_right _
    · contradiction
    · rw [← jacobiSym.even_odd (a := (a : ℤ)) (by omega) hb, if_pos hsgn,
          show (a : ℤ) / 2 = ↑(a / 2) by omega, ih _ _ hb (by simpa using h)]
    · rw [← jacobiSym.even_odd (a := (a : ℤ)) (by omega) hb, if_neg hsgn,
          show (a : ℤ) / 2 = ↑(a / 2) by omega, ih _ _ hb h]
    · have ha : a % 2 = 1 := by omega
      rw [← jacobiSym.quadratic_reciprocity_if ha hb, if_pos hsgn',
          jacobiSym.mod_left, ← Int.natCast_emod, ih _ _ ha (by simpa using h)]
    · have ha : a % 2 = 1 := by omega
      rw [← jacobiSym.quadratic_reciprocity_if ha hb, if_neg hsgn',
          jacobiSym.mod_left, ← Int.natCast_emod, ih _ _ ha h]

private def sym (a : ℤ) (b : ℕ) : ℤ := js 44 (a % b).toNat b

private theorem sym_ok (a : ℤ) (b : ℕ) (hb : b % 2 = 1) (h : sym a b ≠ 0) :
    jacobiSym a b = sym a b := by
  unfold sym at *
  rw [jacobiSym.mod_left, ← js_ok 44 _ b hb h]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (b : ℤ) ≠ 0))]

private def symL (a : ℤ) (b : ℕ) : ℤ := js 80 (a % b).toNat b

private theorem symL_ok (a : ℤ) (b : ℕ) (hb : b % 2 = 1) (h : symL a b ≠ 0) :
    jacobiSym a b = symL a b := by
  unfold symL at *
  rw [jacobiSym.mod_left, ← js_ok 80 _ b hb h]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (b : ℤ) ≠ 0))]

private theorem square_sym {a y : ℤ} {b : ℕ} (h : a ≡ y * y [ZMOD (b : ℤ)]) :
    jacobiSym a b ≠ -1 := by
  rw [jacobiSym.mod_left' h.eq, jacobiSym.mul_left]
  nlinarith [sq_nonneg (jacobiSym y b)]

/-! ## Periodic sieve certificates (even-even) -/

private def qr (p x y : ℕ) : Bool :=
  decide (js 44 ((5 * x * y + p - 1) % p) p ≠ -1)

private def test (ps : List ℕ) (v : ℕ × ℕ) : Bool :=
  ps.all fun p => qr p (Nat.fastFib v.1) (Nat.fastFib v.2)

private def checks (t : ℕ) (ps : List ℕ) : Bool :=
  ps.all fun p => decide (p % 2 = 1 ∧ Nat.fastFib t % p = 0 ∧ Nat.fastFib (t + 1) % p = 1)

private def lift (t r : ℕ) (ps : List ℕ) (vs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (vs.flatMap fun v => (List.range r).flatMap fun i =>
    (List.range r).map fun j => (v.1 + t * i, v.2 + t * j)).filter (test ps)

private def goodEE (j k : ℕ) : Bool :=
  decide (j % 840 = k % 840 ∧ (j % 420 = 2 ∨ j % 420 = 418))

private def p1 : List ℕ := [19]
private def p2 : List ℕ := [17]
private def p3 : List ℕ := [3, 107]
private def p4 : List ℕ := [11, 31, 41, 61, 181, 541, 2521, 109441]
private def p5 : List ℕ := [7, 23, 241, 20641]
private def p6 : List ℕ := [13, 29, 71, 83, 167, 211, 281, 421, 503, 631, 911, 1009, 45361]

private theorem lift_append (t r : ℕ) (p : List ℕ) (a b : List (ℕ × ℕ)) :
    lift t r p (a ++ b) = lift t r p a ++ lift t r p b := by
  simp only [lift, List.flatMap_append, List.filter_append]

private def V0 : List (ℕ × ℕ) := [(0, 0)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem chk1_0 : lift 2 9 p1 [(0,0)] = [(2,2),(2,6),(2,8),(2,12),(4,4),(4,6),(4,10),(4,14),(6,2),(6,4),(6,16),(8,2),(8,8),(8,10),(8,14),(10,4),(10,8),(10,10),(10,16),(12,2),(12,14),(12,16),(14,4),(14,8),(14,12),(14,14),(16,6),(16,10),(16,12),(16,16)] := by decide +kernel

private def V1 : List (ℕ × ℕ) := [(2,2),(2,6),(2,8),(2,12),(4,4),(4,6),(4,10),(4,14),(6,2),(6,4),(6,16),(8,2),(8,8),(8,10),(8,14),(10,4),(10,8),(10,10),(10,16),(12,2),(12,14),(12,16),(14,4),(14,8),(14,12),(14,14),(16,6),(16,10),(16,12),(16,16)]
private theorem stage1 : lift 2 9 p1 V0 = V1 := chk1_0

set_option maxHeartbeats 2000000 in
private theorem periods1 : checks 18 p1 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem chk2_0 : lift 18 2 p2 [(2,2),(2,6),(2,8),(2,12),(4,4),(4,6),(4,10),(4,14),(6,2),(6,4),(6,16),(8,2),(8,8),(8,10),(8,14),(10,4),(10,8),(10,10)] = [(2,2),(20,20),(2,8),(2,26),(20,8),(20,26),(4,6),(4,24),(22,6),(22,24),(4,10),(22,28),(6,4),(6,22),(24,4),(24,22),(8,2),(8,20),(26,2),(26,20),(8,26),(26,8),(8,28),(26,10),(8,14),(26,32),(10,4),(28,22),(10,26),(28,8),(10,28),(28,10)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem chk2_1 : lift 18 2 p2 [(10,16),(12,2),(12,14),(12,16),(14,4),(14,8),(14,12),(14,14),(16,6),(16,10),(16,12),(16,16)] = [(10,16),(10,34),(28,16),(28,34),(12,14),(12,32),(30,14),(30,32),(14,8),(32,26),(14,12),(14,30),(32,12),(32,30),(16,10),(16,28),(34,10),(34,28),(16,16),(34,34)] := by decide +kernel

private def V2 : List (ℕ × ℕ) := [(2,2),(20,20),(2,8),(2,26),(20,8),(20,26),(4,6),(4,24),(22,6),(22,24),(4,10),(22,28),(6,4),(6,22),(24,4),(24,22),(8,2),(8,20),(26,2),(26,20),(8,26),(26,8),(8,28),(26,10),(8,14),(26,32),(10,4),(28,22),(10,26),(28,8),(10,28),(28,10),(10,16),(10,34),(28,16),(28,34),(12,14),(12,32),(30,14),(30,32),(14,8),(32,26),(14,12),(14,30),(32,12),(32,30),(16,10),(16,28),(34,10),(34,28),(16,16),(34,34)]
private theorem stage2 : lift 18 2 p2 V1 = V2 := by
  change lift 18 2 p2 ([(2,2),(2,6),(2,8),(2,12),(4,4),(4,6),(4,10),(4,14),(6,2),(6,4),(6,16),(8,2),(8,8),(8,10),(8,14),(10,4),(10,8),(10,10)] ++ [(10,16),(12,2),(12,14),(12,16),(14,4),(14,8),(14,12),(14,14),(16,6),(16,10),(16,12),(16,16)]) = _
  simp only [lift_append, chk2_0, chk2_1]
  rfl

set_option maxHeartbeats 2000000 in
private theorem periods2 : checks 36 p2 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem chk3_0 : lift 36 2 p3 [(2,2),(20,20),(2,8),(2,26),(20,8),(20,26),(4,6),(4,24),(22,6),(22,24),(4,10),(22,28),(6,4),(6,22),(24,4),(24,22),(8,2),(8,20)] = [(2,2),(2,38),(38,2),(38,38),(22,6),(58,42),(6,22),(42,58)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem chk3_1 : lift 36 2 p3 [(26,2),(26,20),(8,26),(26,8),(8,28),(26,10),(8,14),(26,32),(10,4),(28,22),(10,26),(28,8),(10,28),(28,10),(10,16),(10,34),(28,16),(28,34)] = [(26,10),(62,46),(10,26),(46,62)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem chk3_2 : lift 36 2 p3 [(12,14),(12,32),(30,14),(30,32),(14,8),(32,26),(14,12),(14,30),(32,12),(32,30),(16,10),(16,28),(34,10),(34,28),(16,16),(34,34)] = [(30,14),(66,50),(14,30),(50,66),(34,34),(34,70),(70,34),(70,70)] := by decide +kernel

private def V3 : List (ℕ × ℕ) := [(2,2),(2,38),(38,2),(38,38),(22,6),(58,42),(6,22),(42,58),(26,10),(62,46),(10,26),(46,62),(30,14),(66,50),(14,30),(50,66),(34,34),(34,70),(70,34),(70,70)]
private theorem stage3 : lift 36 2 p3 V2 = V3 := by
  change lift 36 2 p3 ([(2,2),(20,20),(2,8),(2,26),(20,8),(20,26),(4,6),(4,24),(22,6),(22,24),(4,10),(22,28),(6,4),(6,22),(24,4),(24,22),(8,2),(8,20)] ++ [(26,2),(26,20),(8,26),(26,8),(8,28),(26,10),(8,14),(26,32),(10,4),(28,22),(10,26),(28,8),(10,28),(28,10),(10,16),(10,34),(28,16),(28,34)] ++ [(12,14),(12,32),(30,14),(30,32),(14,8),(32,26),(14,12),(14,30),(32,12),(32,30),(16,10),(16,28),(34,10),(34,28),(16,16),(34,34)]) = _
  simp only [lift_append, chk3_0, chk3_1, chk3_2]
  rfl

set_option maxHeartbeats 2000000 in
private theorem periods3 : checks 72 p3 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem chk4_0 : lift 72 5 p4 [(2,2),(2,38),(38,2),(38,38),(22,6),(58,42),(6,22),(42,58),(26,10),(62,46),(10,26),(46,62),(30,14),(66,50),(14,30),(50,66),(34,34),(34,70),(70,34),(70,70)] = [(2,2),(182,182),(178,178),(358,358)] := by decide +kernel

private def V4 : List (ℕ × ℕ) := [(2,2),(182,182),(178,178),(358,358)]
private theorem stage4 : lift 72 5 p4 V3 = V4 := chk4_0

set_option maxHeartbeats 2000000 in
private theorem periods4 : checks 360 p4 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem chk5_0 : lift 360 2 p5 [(2,2),(182,182),(178,178),(358,358)] = [(2,2),(362,362),(182,182),(182,542),(542,182),(542,542),(178,178),(178,538),(538,178),(538,538),(358,358),(718,718)] := by decide +kernel

private def V5 : List (ℕ × ℕ) := [(2,2),(362,362),(182,182),(182,542),(542,182),(542,542),(178,178),(178,538),(538,178),(538,538),(358,358),(718,718)]
private theorem stage5 : lift 360 2 p5 V4 = V5 := chk5_0

set_option maxHeartbeats 2000000 in
private theorem periods5 : checks 720 p5 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem chk6_0 : lift 720 7 p6 [(2,2),(362,362),(182,182),(182,542),(542,182),(542,542),(178,178),(178,538),(538,178),(538,538),(358,358),(718,718)] = [(2,2),(2522,2522),(3782,3782),(3782,1262),(1262,3782),(1262,1262),(3778,3778),(3778,1258),(1258,3778),(1258,1258),(2518,2518),(5038,5038)] := by decide +kernel

private def V6 : List (ℕ × ℕ) := [(2,2),(2522,2522),(3782,3782),(3782,1262),(1262,3782),(1262,1262),(3778,3778),(3778,1258),(1258,3778),(1258,1258),(2518,2518),(5038,5038)]
private theorem stage6 : lift 720 7 p6 V5 = V6 := chk6_0

set_option maxHeartbeats 2000000 in
private theorem periods6 : checks 5040 p6 = true := by decide +kernel

private theorem initial : V6.all (fun v => goodEE v.1 v.2) = true := by decide +kernel

/-! ## Soundness of the sieve -/

private theorem fib_period {p t : ℕ} (h0 : Nat.fib t % p = 0) (h1 : Nat.fib (t + 1) % p = 1)
    (n : ℕ) : Nat.fib (n % t) ≡ Nat.fib n [MOD p] := by
  have h (x : ℕ) : Nat.fib (x + t) ≡ Nat.fib x [MOD p] := by
    cases x with
    | zero => simpa [Nat.ModEq] using h0
    | succ x =>
      rw [show x + 1 + t = x + t + 1 by omega, Nat.fib_add]
      unfold Nat.ModEq
      rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod (Nat.fib (x + 1)), h0, h1]
      simp
  have step (i : ℕ) : Nat.fib (n % t) ≡ Nat.fib (n % t + t * i) [MOD p] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      rw [Nat.mul_succ, ← add_assoc]
      exact ih.trans (h _).symm
  simpa only [Nat.mod_add_div] using step (n / t)

private theorem pass {t j k n : ℕ} {ps : List ℕ} (ht : checks t ps = true)
    (eqn : n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k) : test ps (j % t, k % t) = true := by
  rw [test, List.all_eq_true]
  intro p hp
  have E := List.all_eq_true.mp ht p hp
  simp only [decide_eq_true_eq, Nat.fastFib_eq] at E
  obtain ⟨ho, h0, h1⟩ := E
  have h := ((fib_period h0 h1 j).mul_left 5).mul (fib_period h0 h1 k)
  have he : 5 * Nat.fib (j % t) * Nat.fib (k % t) + p - 1 ≡ n * n [MOD p] := by
    rw [← eqn] at h
    have H := h.add_right (p - 1)
    rw [show 5 * Nat.fib (j % t) * Nat.fib (k % t) + p - 1 =
          5 * Nat.fib (j % t) * Nat.fib (k % t) + (p - 1) by omega]
    refine H.trans ?_
    rw [show n ^ 2 + 1 + (p - 1) = n * n + p by rw [sq]; omega]
    simp [Nat.ModEq]
  simp only [qr, decide_eq_true_eq, Nat.fastFib_eq]
  rw [show (5 * Nat.fib (j % t) * Nat.fib (k % t) + p - 1) % p = n * n % p from he]
  intro hj
  have hjs := js_ok 44 ((n * n) % p) p ho (by rw [hj]; decide)
  rw [hj, Int.natCast_emod, Int.natCast_mul, ← jacobiSym.mod_left] at hjs
  exact square_sym (a := (n : ℤ) * n) (y := n) (b := p) (Int.ModEq.refl _) hjs

private theorem decomp {t r : ℕ} (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    ∃ i < r, n % (t * r) = n % t + t * i := by
  have h : n % (t * r) % t = n % t := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have h' := Nat.mod_add_div (n % (t * r)) t
  exact ⟨n % (t * r) / t, (Nat.div_lt_iff_lt_mul ht).mpr
    (by rw [mul_comm]; exact Nat.mod_lt _ (by positivity)), by omega⟩

private theorem advance {j k n t r : ℕ} {ps : List ℕ} {v : List (ℕ × ℕ)}
    (eqn : n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k) (ht : 0 < t) (hr : 0 < r)
    (hc : checks (t * r) ps = true) (hv : (j % t, k % t) ∈ v) :
    (j % (t * r), k % (t * r)) ∈ lift t r ps v := by
  refine List.mem_filter.mpr ⟨?_, pass hc eqn⟩
  obtain ⟨i, hi, hj⟩ := decomp ht hr j
  obtain ⟨l, hl, hk⟩ := decomp ht hr k
  refine List.mem_flatMap.mpr ⟨_, hv, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩⟩
  exact List.mem_map.mpr ⟨l, List.mem_range.mpr hl, by simp only [hj, hk]⟩

private theorem base_filter_ee {j k n : ℕ} (hj : j % 2 = 0) (hk : k % 2 = 0)
    (he : n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k) : goodEE j k = true := by
  have h0 : (j % 2, k % 2) ∈ V0 := by simp [hj, hk, V0]
  have h1 := advance (t := 2) (r := 9) he (by decide) (by decide) periods1 h0
  rw [stage1] at h1
  have h2 := advance (t := 18) (r := 2) he (by decide) (by decide) periods2 h1
  rw [stage2] at h2
  have h3 := advance (t := 36) (r := 2) he (by decide) (by decide) periods3 h2
  rw [stage3] at h3
  have h4 := advance (t := 72) (r := 5) he (by decide) (by decide) periods4 h3
  rw [stage4] at h4
  have h5 := advance (t := 360) (r := 2) he (by decide) (by decide) periods5 h4
  rw [stage5] at h5
  have h6 := advance (t := 720) (r := 7) he (by decide) (by decide) periods6 h5
  rw [stage6] at h6
  have h := List.all_eq_true.mp initial _ h6
  change goodEE (j % 5040) (k % 5040) = true at h
  simpa only [goodEE, Nat.mod_mod_of_dvd _ (by decide : 840 ∣ 5040),
    Nat.mod_mod_of_dvd _ (by decide : 420 ∣ 5040)] using h

/-! ## Lucas & Fibonacci identities and shift rules -/

private def L (s : ℤ) : ℤ := 2 * fib (s + 1) - fib s

private theorem before (s : ℤ) : fib (s - 1) = fib (s + 1) - fib s := by
  have h := Int.fib_add_two (s - 1)
  rw [show s - 1 + 2 = s + 1 by omega, show s - 1 + 1 = s by omega] at h
  omega

private theorem ladder (s : ℤ) : L (s + 2) = L s + L (s + 1) := by
  unfold L
  rw [show s + 2 + 1 = s + 1 + 2 by omega, Int.fib_add_two (s + 1),
      show s + 1 + 1 = s + 2 by omega, Int.fib_add_two s]
  ring

private theorem Ladd (s t : ℤ) :
    L (s + t) = (3 * fib s - fib (s + 1)) * fib t + L s * fib (t + 1) := by
  unfold L
  rw [show s + t + 1 = s + 1 + t by omega, Int.fib_add (s + 1) t, Int.fib_add s t,
      before s, show s + 1 - 1 = s by omega]
  ring

private theorem twin (s t : ℤ) (h : Even t) :
    L (s + t) + L (s - t) = L s * L t ∧
    L (s + t) - L (s - t) = 5 * fib s * fib t := by
  have hn : ¬ Even (t - 1) := by rw [Int.even_iff] at *; omega
  rw [sub_eq_add_neg, Ladd s t, Ladd s (-t), Int.fib_neg t, if_pos h,
      show -t + 1 = -(t - 1) by omega, Int.fib_neg (t - 1), if_neg hn, before t]
  unfold L
  constructor <;> ring

private theorem fib_twin (s t : ℤ) (h : Even t) :
    fib (s + t) + fib (s - t) = fib s * L t ∧
    fib (s + t) - fib (s - t) = L s * fib t := by
  have hn : ¬ Even (t - 1) := by rw [Int.even_iff] at *; omega
  rw [sub_eq_add_neg, Int.fib_add s t, Int.fib_add s (-t), Int.fib_neg t, if_pos h,
      show -t + 1 = -(t - 1) by omega, Int.fib_neg (t - 1), if_neg hn, before s, before t]
  unfold L
  constructor <;> ring

private theorem fib_triple (v : ℤ) (hv : Even v) :
    fib (3 * v) = fib v * (L (2 * v) + 1) := by
  have h1 := (fib_twin (2 * v) v hv).1
  rw [show 2 * v + v = 3 * v by ring, show 2 * v - v = v by ring] at h1
  have h2 : fib (2 * v) = fib v * L v := by
    have e := (fib_twin v v hv).1
    rw [← two_mul, sub_self, show fib 0 = 0 by decide, add_zero] at e
    exact e
  have h3 : L (2 * v) = L v ^ 2 - 2 := by
    have e := (twin v v hv).1
    rw [sub_self, show L 0 = 2 by decide, ← two_mul] at e
    linear_combination e
  rw [h2] at h1
  rw [h3]
  linear_combination h1

private theorem Ldouble (t : ℤ) (h : Even t) : L (2 * t) = L t ^ 2 - 2 := by
  have e := (twin t t h).1
  rw [sub_self, show L 0 = 2 by decide, ← two_mul] at e
  linear_combination e

private theorem Lneg (t : ℤ) (h : Even t) : L (-t) = L t := by
  have e := (twin 0 t h).1
  rw [zero_add, zero_sub, show L 0 = 2 by decide] at e
  linarith

private theorem jump {m : ℤ} {b : ℕ} (hm : Even m) (hb : (b : ℤ) ∣ L m) (x : ℤ) :
    L (x + 2 * m) ≡ -L x [ZMOD (b : ℤ)] := by
  have e := (twin (x + m) m hm).1
  rw [show x + m + m = x + 2 * m by ring, add_sub_cancel_right] at e
  rw [Int.modEq_iff_dvd, show -L x - L (x + 2 * m) = -(L (x + 2 * m) + L x) by ring, e]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right hb _)

private theorem cycle {m : ℤ} {b : ℕ} (hm : Even m) (hb : (b : ℤ) ∣ L m) (x q : ℤ) :
    L (x + 4 * m * q) ≡ L x [ZMOD (b : ℤ)] := by
  have p (y : ℤ) : L (y + 4 * m) ≡ L y [ZMOD (b : ℤ)] := by
    rw [show y + 4 * m = y + 2 * m + 2 * m by ring]
    exact (jump hm hb _).trans (by simpa only [neg_neg] using (jump hm hb y).neg)
  induction q using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show x + 4 * m * (↑i + 1) = x + 4 * m * ↑i + 4 * m by ring]
    exact (p _).trans ih
  | pred i ih =>
    have e := p (x + 4 * m * (-↑i - 1))
    rw [show x + 4 * m * (-↑i - 1) + 4 * m = x + 4 * m * (-↑i) by ring] at e
    exact e.symm.trans ih

private def phase (q : ℤ) := if q % 2 = 0 then (1 : ℤ) else -1

private theorem rotation {m : ℤ} {b : ℕ} (hm : Even m) (hb : (b : ℤ) ∣ L m) (x q : ℤ) :
    L (x + 2 * m * q) ≡ phase q * L x [ZMOD (b : ℤ)] := by
  unfold phase
  split
  · rename_i h
    rw [one_mul, show x + 2 * m * q = x + 4 * m * (q / 2) by
      have h' : q = 2 * (q / 2) := by omega
      linear_combination 2 * m * h']
    exact cycle hm hb _ _
  · rename_i h
    rw [neg_one_mul, show x + 2 * m * q = x + 2 * m + 4 * m * (q / 2) by
      have h' : q = 2 * (q / 2) + 1 := by omega
      linear_combination 2 * m * h']
    exact (cycle hm hb _ _).trans (jump hm hb _)

private theorem L_mod_F {m : ℤ} {b : ℕ} (hm : Even m) (hb : (b : ℤ) ∣ fib m) (x : ℤ) :
    L (x + 2 * m) ≡ L x [ZMOD (b : ℤ)] := by
  have e := (twin (x + m) m hm).2
  rw [show x + m + m = x + 2 * m by ring, add_sub_cancel_right] at e
  rw [Int.modEq_iff_dvd, show L x - L (x + 2 * m) = -(L (x + 2 * m) - L x) by ring, e]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right hb _)

private theorem fib_jump_L {m : ℤ} {b : ℕ} (hm : Even m) (hb : (b : ℤ) ∣ L m) (x : ℤ) :
    fib (x + 2 * m) ≡ -fib x [ZMOD (b : ℤ)] := by
  have e := (fib_twin (x + m) m hm).1
  rw [show x + m + m = x + 2 * m by ring, add_sub_cancel_right] at e
  rw [Int.modEq_iff_dvd, show -fib x - fib (x + 2 * m) = -(fib (x + 2 * m) + fib x) by ring, e]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right hb _)

private theorem fib_pos_int {t : ℤ} (ht : 0 < t) : 0 < fib t := by
  have h1 : 1 ≤ t.toNat := by omega
  rw [Int.fib_of_nonneg ht.le]
  exact_mod_cast Nat.fib_pos.mpr h1

private theorem Lpos {t : ℤ} (ht : 0 ≤ t) : 0 ≤ L t := by
  have hh := @Nat.fib_le_fib_succ t.toNat
  unfold L
  rw [Int.fib_of_nonneg ht, Int.fib_of_nonneg (by omega),
      show (t + 1).toNat = t.toNat + 1 by omega]
  omega

private theorem L_pos_int {t : ℤ} (ht : 0 ≤ t) : 0 < L t := by
  have h := Lpos ht
  cases ht0 : t.toNat with
  | zero =>
    have : t = 0 := by omega
    rw [this]; decide
  | succ k =>
    unfold L
    rw [Int.fib_of_nonneg ht, Int.fib_of_nonneg (by omega),
        show (t + 1).toNat = t.toNat + 1 by omega, ht0]
    have h1 : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    have h2 : Nat.fib (k + 1) ≤ Nat.fib (k + 1 + 1) := Nat.fib_le_fib_succ
    omega

/-! ## Odd parts, reduced Jacobi test, and reciprocity -/

private def half (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else x

private theorem half_dvd {x : ℤ} (hx : 0 ≤ x) : (half x.toNat : ℤ) ∣ x := by
  unfold half
  split
  · exact ⟨2, by omega⟩
  · rw [Int.toNat_of_nonneg hx]

private def oddPart : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => if x = 0 then 0 else if x % 2 = 0 then oddPart k (x / 2) else x

private theorem oddPart_dvd (k : ℕ) {x : ℕ} : oddPart k x ∣ x := by
  induction k generalizing x with
  | zero => exact dvd_refl _
  | succ k ih =>
    unfold oddPart
    split_ifs with hz he
    · subst x; exact dvd_refl _
    · exact ih.trans ⟨2, by omega⟩
    · exact dvd_refl _

private theorem oddPart_eq_div (k x : ℕ) :
    ∃ r : ℕ, x = 2 ^ r * oddPart k x := by
  induction k generalizing x with
  | zero => exact ⟨0, by simp [oddPart]⟩
  | succ k ih =>
    unfold oddPart
    split_ifs with hz he
    · exact ⟨0, by simp [hz]⟩
    · obtain ⟨r, hr⟩ := ih (x / 2)
      refine ⟨r + 1, ?_⟩
      rw [pow_succ]
      have hx2 : x = 2 * (x / 2) := by omega
      calc x = 2 * (x / 2) := hx2
        _ = 2 * (2 ^ r * oddPart k (x / 2)) := by conv_lhs => rw [hr]
        _ = 2 ^ r * 2 * oddPart k (x / 2) := by ring
    · exact ⟨0, by simp⟩

private theorem oddPart_odd {k x : ℕ} (hx : 0 < x) (h : x % (2 ^ (k + 1)) ≠ 0) :
    Odd (oddPart k x) := by
  induction k generalizing x with
  | zero =>
    unfold oddPart
    exact Nat.odd_iff.mpr (by omega)
  | succ k ih =>
    unfold oddPart
    rw [if_neg (by omega)]
    split_ifs with he
    · apply ih (by omega)
      intro hd
      apply h
      have hdv : 2 ^ (k + 1) ∣ x / 2 := Nat.dvd_of_mod_eq_zero hd
      obtain ⟨q, hq⟩ := hdv
      refine Nat.mod_eq_zero_of_dvd ⟨q, ?_⟩
      rw [pow_succ]
      calc x = 2 * (x / 2) := by omega
        _ = 2 * (2 ^ (k + 1) * q) := by rw [hq]
        _ = 2 ^ (k + 1) * 2 * q := by ring
    · exact Nat.odd_iff.mpr (by omega)

private theorem oddPart_mod' (k : ℕ) {x m : ℕ} (hm : 0 < m)
    (h : x % (2 ^ (k + 1)) ≠ 0) :
    oddPart k (x % (2 ^ (k + 1) * m)) % m = oddPart k x % m := by
  induction k generalizing x with
  | zero =>
    simp only [oddPart, pow_one]
    exact Nat.mod_mod_of_dvd x (dvd_mul_left m 2)
  | succ k ih =>
    have h2 : x % (2 ^ (k + 2) * m) % 2 = x % 2 :=
      Nat.mod_mod_of_dvd x ⟨2 ^ (k + 1) * m, by rw [pow_succ]; ring⟩
    have hx0 : x ≠ 0 := by intro e; subst e; simp at h
    have hxm0 : x % (2 ^ (k + 2) * m) ≠ 0 := by
      intro e
      have hd : 2 ^ (k + 2) ∣ x := dvd_trans ⟨m, rfl⟩ (Nat.dvd_of_mod_eq_zero e)
      exact h (Nat.mod_eq_zero_of_dvd hd)
    unfold oddPart
    rw [if_neg hx0, if_neg hxm0]
    by_cases he : x % 2 = 0
    · rw [if_pos he, if_pos (h2.trans he)]
      have hd : x % (2 ^ (k + 2) * m) / 2 = (x / 2) % (2 ^ (k + 1) * m) := by
        rw [show 2 ^ (k + 2) * m = 2 * (2 ^ (k + 1) * m) by rw [pow_succ]; ring,
            Nat.mod_mul_right_div_self]
      rw [hd]
      apply ih
      intro h0
      apply h
      have hdv : 2 ^ (k + 1) ∣ x / 2 := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨q, hq⟩ := hdv
      refine Nat.mod_eq_zero_of_dvd ⟨q, ?_⟩
      rw [pow_succ]
      calc x = 2 * (x / 2) := by omega
        _ = 2 * (2 ^ (k + 1) * q) := by rw [hq]
        _ = 2 ^ (k + 1) * 2 * q := by ring
    · rw [if_neg he, if_neg (by rw [h2]; exact he)]
      exact Nat.mod_mod_of_dvd x (dvd_mul_left m (2 ^ (k + 2)))

private def red (c x : ℤ) : ℤ :=
  let b := half (x % (8 * (c.natAbs : ℤ))).toNat
  if b % 2 = 1 then sym c b else 0

private theorem red_ok {c x : ℤ} (hx : 0 ≤ x) (h : red c x ≠ 0) :
    Odd (half x.toNat) ∧ jacobiSym c (half x.toNat) = red c x := by
  let z := x.toNat
  let m := 4 * c.natAbs
  have he : (x % (8 * (c.natAbs : ℤ))).toNat = z % (2 * m) := by
    rw [show x % (8 * (c.natAbs : ℤ)) = (↑z : ℤ) % ↑(2 * m) by
      dsimp [z, m]; rw [Int.toNat_of_nonneg hx]; push_cast; ring_nf, ← Int.natCast_emod]
    exact Int.toNat_natCast _
  let b := half (z % (2 * m))
  have hb : b % m = half z % m := by
    have h2 := Nat.mod_mod_of_dvd z (dvd_mul_right 2 m)
    dsimp [b, half]
    rw [h2]
    split
    · rw [Nat.mod_mul_right_div_self, Nat.mod_mod]
    · exact Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  have h2m : 2 ∣ m := ⟨2 * c.natAbs, by dsimp [m]; ring⟩
  have hpar : b % 2 = half z % 2 := by
    rw [← Nat.mod_mod_of_dvd b h2m, hb, Nat.mod_mod_of_dvd _ h2m]
  unfold red at h ⊢
  rw [he] at h ⊢
  change (if b % 2 = 1 then sym c b else 0) ≠ 0 at h
  have ho : b % 2 = 1 := by by_contra hn; simp [hn] at h
  rw [if_pos ho] at h
  have ho' : Odd (half z) := Nat.odd_iff.mpr (hpar.symm.trans ho)
  refine ⟨ho', ?_⟩
  change jacobiSym c (half z) = if b % 2 = 1 then sym c b else 0
  rw [if_pos ho, ← sym_ok c b ho h, jacobiSym.mod_right c ho',
    jacobiSym.mod_right c (Nat.odd_iff.mpr ho), hb]

private theorem red_congr {c x y : ℤ} (h : x ≡ y [ZMOD 8 * (c.natAbs : ℤ)]) :
    red c x = red c y := by unfold red; rw [h.eq]

private theorem red_odd {c x : ℤ} (hx : 0 ≤ x) (hx' : x % 2 = 1) (h : red c x ≠ 0) :
    jacobiSym c x.toNat = red c x := by
  have hh : half x.toNat = x.toNat := if_neg (by omega)
  rw [← (red_ok hx h).2, hh]

private theorem drop_two (m : ℤ) {b : ℕ} (hb : b % 8 = 7) :
    jacobiSym (2 * m) b = jacobiSym m b := by
  rw [← jacobiSym.even_odd (a := 2 * m) (by omega) (by omega : b % 2 = 1), if_neg (by omega),
      show 2 * m / 2 = m by omega]

private theorem drop_pow_two (m : ℤ) (r : ℕ) {b : ℕ} (hb : b % 8 = 7) :
    jacobiSym (2 ^ r * m) b = jacobiSym m b := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, show 2 ^ r * 2 * m = 2 * (2 ^ r * m) by ring, drop_two _ hb, ih]

private theorem negsym (m : ℤ) {a : ℕ} (ha : Odd a) :
    jacobiSym (-m) a = if a % 4 = 3 then -jacobiSym m a else jacobiSym m a := by
  rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.mod_right (-1) ha]
  change jacobiSym (-1) (a % 4) * _ = _
  have := Nat.odd_iff.mp ha
  rcases (show a % 4 = 1 ∨ a % 4 = 3 by omega) with h | h
  · rw [h, jacobiSym.one_right]; simp
  · rw [h, show jacobiSym (-1) 3 = -1 by norm_num]; simp

private theorem flip_even_val {M : ℤ} {b : ℕ} (hM : 0 < M) (hb : b % 8 = 7)
    (k : ℕ) (hodd : Odd (oddPart k M.toNat)) :
    jacobiSym M b = jacobiSym (-(b : ℤ)) (oddPart k M.toNat) := by
  obtain ⟨r, hr⟩ := oddPart_eq_div k M.toNat
  have hcast : M = (2 : ℤ) ^ r * (oddPart k M.toNat : ℤ) := by
    have h0 : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hM.le
    calc M = (M.toNat : ℤ) := h0.symm
      _ = ((2 ^ r * oddPart k M.toNat : ℕ) : ℤ) := by rw [← hr]
      _ = (2 : ℤ) ^ r * (oddPart k M.toNat : ℤ) := by push_cast; rfl
  have hstep : jacobiSym (oddPart k M.toNat : ℤ) b = jacobiSym (-(b : ℤ)) (oddPart k M.toNat) := by
    rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hodd) (by omega : b % 2 = 1),
        negsym (b : ℤ) hodd]
    simp only [show b % 4 = 3 by omega, and_true]
  conv_lhs => rw [hcast]
  rw [drop_pow_two _ r hb, hstep]

private theorem jac_shift {u A D : ℤ} {b : ℕ}
    (hu : jacobiSym u b = 1) (he : u * A ≡ D [ZMOD (b : ℤ)]) :
    jacobiSym A b = jacobiSym D b := by
  have h := jacobiSym.mod_left' he.eq
  rwa [jacobiSym.mul_left, hu, one_mul] at h

private theorem recurrent {α : Type} (seq : ℕ → α) (P : α → Bool)
    (step : ∀ i j, seq i = seq j → seq (i + 1) = seq (j + 1))
    {l r : ℕ} (hlt : l < r) (he : seq r = seq l)
    (hc : (List.range r).all (fun n => P (seq n)) = true)
    (i : ℕ) : P (seq i) = true := by
  have hs (k : ℕ) : seq (r + k) = seq (l + k) := by
    induction k with
    | zero => exact he
    | succ k ih => exact step _ _ ih
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < r
    · exact List.all_eq_true.mp hc i (List.mem_range.mpr h)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ i)
    rw [hs]
    exact ih _ (by omega)

/-! ## Lucas residues modulo 48, 8, and 4216 -/

private def W (e : ℕ) : ℤ := 4 * 2 ^ e

private theorem Wsucc (e : ℕ) : W (e + 1) = 2 * W e := by unfold W; rw [pow_succ]; ring
private theorem Wpos (e : ℕ) : 4 ≤ W e := by
  induction e with
  | zero => decide
  | succ e ih => rw [Wsucc]; omega
private theorem Weven (e : ℕ) (d : ℤ) : Even (W e * d) := ⟨2 * 2 ^ e * d, by unfold W; ring⟩

private theorem L_mod_48_double {x : ℤ} (hx : Even x) :
    L (2 * x) % 48 = (L x ^ 2 - 2) % 48 := by
  rw [Ldouble x hx]

private theorem L_u_mod_48 {a : ℕ} (ha : 3 ≤ a) :
    (a = 3 → L (2 ^ (a - 1)) % 48 = 7 ∧ L (2 ^ (a - 1) * 3) % 48 = 34) ∧
    (4 ≤ a → L (2 ^ (a - 1)) % 48 = 47 ∧ L (2 ^ (a - 1) * 3) % 48 = 2) := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst k
      refine ⟨fun _ => ?_, by omega⟩
      decide
    · have hk3 : 3 ≤ k := by omega
      constructor
      · omega
      · intro _
        have h1 : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        have h3 : (2 : ℤ) ^ k * 3 = 2 * ((2 : ℤ) ^ (k - 1) * 3) := by
          rw [h1]; ring
        have he1 : Even ((2 : ℤ) ^ (k - 1)) := ⟨2 ^ (k - 2), by
          conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
          ring⟩
        have he3 : Even ((2 : ℤ) ^ (k - 1) * 3) := he1.mul_right 3
        rw [show (k + 1) - 1 = k by omega, h3, h1, Ldouble _ he1, Ldouble _ he3]
        by_cases hke : k = 3
        · subst k
          obtain ⟨p1, p3⟩ := (ih hk3).1 rfl
          have m1 : L (2 ^ 2) ≡ 7 [ZMOD 48] := by simpa [Int.ModEq] using p1
          have m3 : L (2 ^ 2 * 3) ≡ 34 [ZMOD 48] := by simpa [Int.ModEq] using p3
          constructor
          · exact ((m1.pow 2).sub (Int.ModEq.refl 2)).eq
          · exact ((m3.pow 2).sub (Int.ModEq.refl 2)).eq
        · obtain ⟨p1, p3⟩ := (ih hk3).2 (by omega)
          have m1 : L (2 ^ (k - 1)) ≡ 47 [ZMOD 48] := by simpa [Int.ModEq] using p1
          have m3 : L (2 ^ (k - 1) * 3) ≡ 2 [ZMOD 48] := by simpa [Int.ModEq] using p3
          constructor
          · exact ((m1.pow 2).sub (Int.ModEq.refl 2)).eq
          · exact ((m3.pow 2).sub (Int.ModEq.refl 2)).eq

private theorem unequal_ee {n : ℤ} {a : ℕ} {h' g' : ℤ}
    (ha : 3 ≤ a) (hpar : (h' % 2 = 1 ∧ g' % 2 = 0) ∨ (h' % 2 = 0 ∧ g' % 2 = 1))
    (hn : n * n = L (4 + 2 ^ a * 105 * (h' + g')) - L (2 ^ a * 105 * (h' - g')) - 1) :
    False := by
  have hodd_sum : (h' + g') % 2 = 1 := by rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hodd_diff : (h' - g') % 2 = 1 := by rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨d, hd, hsym⟩ : ∃ d : ℤ, (d = 1 ∨ d = 3) ∧ red (-6) (L (2 ^ (a - 1) * d)) = -1 := by
    have h48 := L_u_mod_48 ha
    by_cases ha3 : a = 3
    · subst a
      obtain ⟨_, h3⟩ := h48.1 rfl
      refine ⟨3, Or.inr rfl, ?_⟩
      rw [red_congr (c := -6) (by simpa [Int.ModEq] using h3 : L (2 ^ 2 * 3) ≡ 34 [ZMOD 8 * ((-6 : ℤ).natAbs : ℤ)])]
      decide +kernel
    · obtain ⟨h1, _⟩ := h48.2 (by omega)
      refine ⟨1, Or.inl rfl, ?_⟩
      rw [mul_one, red_congr (c := -6) (by simpa [Int.ModEq] using h1 : L (2 ^ (a - 1)) ≡ 47 [ZMOD 8 * ((-6 : ℤ).natAbs : ℤ)])]
      decide +kernel
  have hdvd : d ∣ 105 := by rcases hd with rfl | rfl <;> decide
  obtain ⟨q, hq⟩ := hdvd
  have hqodd : q % 2 = 1 := by
    have := congrArg (fun x : ℤ => x % 2) hq
    rcases hd with rfl | rfl <;> omega
  let m : ℤ := 2 ^ (a - 1) * d
  have hm_even : Even m := ⟨2 ^ (a - 2) * d, by
    dsimp [m]
    conv_lhs => rw [show a - 1 = (a - 2) + 1 by omega, pow_succ]
    ring⟩
  have hm_pos : 0 ≤ m := by
    dsimp [m]; have : 0 ≤ (2 : ℤ) ^ (a - 1) := by positivity
    rcases hd with rfl | rfl <;> omega
  have hLp : 0 ≤ L m := Lpos hm_pos
  have hred := red_ok hLp (by rw [hsym]; decide)
  have hdiv : (half (L m).toNat : ℤ) ∣ L m := half_dvd hLp
  have h2m : 2 ^ a * 105 = 2 * m * q := by
    dsimp [m]
    rw [hq]
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    ring
  have hrot1 : L (4 + 2 ^ a * 105 * (h' + g')) ≡ -L 4 [ZMOD (half (L m).toNat : ℤ)] := by
    rw [h2m, show 4 + 2 * m * q * (h' + g') = 4 + 2 * m * (q * (h' + g')) by ring]
    have hp : phase (q * (h' + g')) = -1 := by
      unfold phase; rw [Int.mul_emod, hqodd, hodd_sum]; decide
    simpa [hp] using rotation hm_even hdiv 4 (q * (h' + g'))
  have hrot2 : L (2 ^ a * 105 * (h' - g')) ≡ -L 0 [ZMOD (half (L m).toNat : ℤ)] := by
    rw [h2m, show 2 * m * q * (h' - g') = 0 + 2 * m * (q * (h' - g')) by ring]
    have hp : phase (q * (h' - g')) = -1 := by
      unfold phase; rw [Int.mul_emod, hqodd, hodd_diff]; decide
    simpa [hp] using rotation hm_even hdiv 0 (q * (h' - g'))
  have heq : (-6 : ℤ) ≡ n * n [ZMOD (half (L m).toNat : ℤ)] := by
    rw [hn]
    have hh := (hrot1.sub hrot2).sub (Int.ModEq.refl 1)
    rw [show L 4 = 7 by decide, show L 0 = 2 by decide] at hh
    simpa using hh.symm
  exact square_sym heq (hred.2.trans hsym)

/-! ## Small exponents `a = 2, 3, 4` -/

private def fastLNat (n : ℕ) : ℕ :=
  2 * Nat.fastFib (n + 1) - Nat.fastFib n

private theorem fastLNat_eq (n : ℕ) : (fastLNat n : ℤ) = L n := by
  unfold fastLNat L
  rw [Nat.fastFib_eq, Nat.fastFib_eq]
  have hle : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
  have hle2 : Nat.fib n ≤ 2 * Nat.fib (n + 1) := by omega
  rw [Nat.cast_sub hle2, Nat.cast_mul, Nat.cast_ofNat]
  rw [← Int.fib_natCast, ← Int.fib_natCast]
  rfl

private def checkSmallEntry (a s t d ell : ℕ) : Bool :=
  let u := 2 ^ a * d
  let m := ell * u
  let Lm := fastLNat m
  let b := half Lm
  let q := 105 / d
  let sd := (s * q) % (4 * ell)
  let td := (t * q) % (4 * ell)
  let val : ℤ := (fastLNat (4 + u * sd) : ℤ) - (fastLNat (u * td) : ℤ) - 1
  decide (b % 2 = 1 ∧ symL val b = -1)

private def checkSmallPair (a s t : ℕ) : Bool :=
  [1, 3, 5].any fun d => [2, 4].any fun ell => checkSmallEntry a s t d ell

private def evenRange16 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14]

private def checkSmallA (a : ℕ) : Bool :=
  evenRange16.all fun s => evenRange16.all fun t =>
    if (s + t) % 4 = 2 then checkSmallPair a s t else true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem small_a2 : checkSmallA 2 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem small_a3 : checkSmallA 3 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem small_a4 : checkSmallA 4 = true := by decide +kernel

private theorem small_ee {n : ℤ} {a : ℕ} {h g : ℤ}
    (ha : a = 2 ∨ a = 3 ∨ a = 4) (hh : h % 2 = 1) (hg : g % 2 = 1)
    (hn : n * n = L (4 + 2 ^ a * 105 * (h + g)) - L (2 ^ a * 105 * (h - g)) - 1) :
    False := by
  let s : ℕ := ((h + g) % 16).toNat
  let t : ℕ := ((h - g) % 16).toNat
  have hs_mem : s ∈ evenRange16 := by
    have : (h + g) % 2 = 0 := by omega
    have h0 : 0 ≤ (h + g) % 16 := Int.emod_nonneg _ (by decide)
    have h1 : (h + g) % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
    have h2 : s % 2 = 0 := by omega
    have h3 : s < 16 := by omega
    simp only [evenRange16, List.mem_cons, List.not_mem_nil, or_false]; omega
  have ht_mem : t ∈ evenRange16 := by
    have : (h - g) % 2 = 0 := by omega
    have h0 : 0 ≤ (h - g) % 16 := Int.emod_nonneg _ (by decide)
    have h1 : (h - g) % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
    have h2 : t % 2 = 0 := by omega
    have h3 : t < 16 := by omega
    simp only [evenRange16, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hst : (s + t) % 4 = 2 := by
    have : ((h + g) + (h - g)) % 4 = 2 := by omega
    omega
  have hchk : checkSmallA a = true := by
    rcases ha with rfl | rfl | rfl
    · exact small_a2
    · exact small_a3
    · exact small_a4
  have hpair : checkSmallPair a s t = true := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hchk s hs_mem) t ht_mem
    rwa [if_pos hst] at this
  obtain ⟨d, hd_mem, hd_any⟩ := List.any_eq_true.mp hpair
  obtain ⟨ell, hell_mem, hentry⟩ := List.any_eq_true.mp hd_any
  have hd_cases : d = 1 ∨ d = 3 ∨ d = 5 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hd_mem
  have hell_cases : ell = 2 ∨ ell = 4 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hell_mem
  have hentry' := of_decide_eq_true hentry
  set u : ℕ := 2 ^ a * d
  set m : ℕ := ell * u
  set Lm : ℕ := fastLNat m
  set b : ℕ := half Lm
  set q : ℕ := 105 / d
  set sd : ℕ := (s * q) % (4 * ell)
  set td : ℕ := (t * q) % (4 * ell)
  have hLm : (Lm : ℤ) = L m := fastLNat_eq m
  have hb_odd : b % 2 = 1 := hentry'.1
  have hsym : symL ((fastLNat (4 + u * sd) : ℤ) - (fastLNat (u * td) : ℤ) - 1) b = -1 := hentry'.2
  have hb_dvd : (b : ℤ) ∣ L m := by
    rw [← hLm]
    have hnn : 0 ≤ (Lm : ℤ) := Int.natCast_nonneg Lm
    simpa only [Int.toNat_natCast] using half_dvd hnn
  have hq_mul : d * q = 105 := by
    rcases hd_cases with rfl | rfl | rfl <;> decide
  have hm_even : Even (m : ℤ) := by
    refine ⟨(ell * 2 ^ (a - 1) * d : ℕ), ?_⟩
    dsimp [m, u]
    have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> decide
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
    have : ell * (2 ^ a * d) = ell * 2 ^ (a - 1) * d + ell * 2 ^ (a - 1) * d := by
      rw [hpow]; ring
    exact_mod_cast this
  have hcyc (x coeff : ℤ) (c0 : ℕ) (hc0 : coeff ≡ (c0 : ℤ) [ZMOD (4 * ell : ℤ)]) :
      L (x + (u : ℤ) * coeff) ≡ L (x + (u : ℤ) * c0) [ZMOD (b : ℤ)] := by
    have hdiff : (4 * ell : ℤ) ∣ coeff - c0 := Int.modEq_iff_dvd.mp hc0.symm
    obtain ⟨r, hr⟩ := hdiff
    have heq : x + (u : ℤ) * coeff = x + (u : ℤ) * c0 + 4 * (m : ℤ) * r := by
      dsimp [m]
      have : coeff = c0 + 4 * ell * r := by linarith
      rw [this]; push_cast; ring
    rw [heq]
    exact cycle hm_even hb_dvd _ _
  have h4ell_dvd_16 : (4 * ell : ℤ) ∣ 16 := by rcases hell_cases with rfl | rfl <;> decide
  have hsd : (q : ℤ) * (h + g) ≡ (sd : ℤ) [ZMOD (4 * ell : ℤ)] := by
    have hs_eq : (h + g) ≡ (s : ℤ) [ZMOD (4 * ell : ℤ)] := by
      have h1 : (h + g) ≡ (s : ℤ) [ZMOD 16] := by
        dsimp [s]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; simp [Int.ModEq]
      exact h1.of_dvd h4ell_dvd_16
    have hsd_eq : (s : ℤ) * (q : ℤ) ≡ (sd : ℤ) [ZMOD (4 * ell : ℤ)] := by
      dsimp [sd]; rw [Int.ModEq]
      have := Int.natCast_emod (s * q) (4 * ell)
      push_cast at this; rw [← this]; simp
    exact ((Int.ModEq.refl (q : ℤ)).mul hs_eq).trans (by rw [mul_comm (q : ℤ)]; exact hsd_eq)
  have htd : (q : ℤ) * (h - g) ≡ (td : ℤ) [ZMOD (4 * ell : ℤ)] := by
    have ht_eq : (h - g) ≡ (t : ℤ) [ZMOD (4 * ell : ℤ)] := by
      have h1 : (h - g) ≡ (t : ℤ) [ZMOD 16] := by
        dsimp [t]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; simp [Int.ModEq]
      exact h1.of_dvd h4ell_dvd_16
    have htd_eq : (t : ℤ) * (q : ℤ) ≡ (td : ℤ) [ZMOD (4 * ell : ℤ)] := by
      dsimp [td]; rw [Int.ModEq]
      have := Int.natCast_emod (t * q) (4 * ell)
      push_cast at this; rw [← this]; simp
    exact ((Int.ModEq.refl (q : ℤ)).mul ht_eq).trans (by rw [mul_comm (q : ℤ)]; exact htd_eq)
  have h1 := hcyc 4 ((q : ℤ) * (h + g)) sd hsd
  have h2 := hcyc 0 ((q : ℤ) * (h - g)) td htd
  have hpow_eq : (2 : ℤ) ^ a * 105 = (u : ℤ) * (q : ℤ) := by
    dsimp [u]
    have hq_int : (d : ℤ) * (q : ℤ) = 105 := by exact_mod_cast hq_mul
    calc (2 : ℤ) ^ a * 105 = (2 : ℤ) ^ a * ((d : ℤ) * (q : ℤ)) := by rw [hq_int]
      _ = ((2 ^ a * d : ℕ) : ℤ) * (q : ℤ) := by push_cast; ring
  have hmod : (fastLNat (4 + u * sd) : ℤ) - (fastLNat (u * td) : ℤ) - 1 ≡ n * n [ZMOD (b : ℤ)] := by
    rw [hn, hpow_eq, mul_assoc (u : ℤ) (q : ℤ) (h + g), mul_assoc (u : ℤ) (q : ℤ) (h - g)]
    rw [fastLNat_eq, fastLNat_eq]
    have hx := (h1.sub h2).sub (Int.ModEq.refl 1)
    rw [show (4 : ℤ) + (u : ℤ) * sd = ↑(4 + u * sd) by push_cast; rfl,
        show (0 : ℤ) + (u : ℤ) * td = ↑(u * td) by push_cast; ring] at hx
    rw [zero_add] at hx
    exact hx.symm
  exact square_sym hmod ((symL_ok _ b hb_odd (by rw [hsym]; decide)).trans hsym)

/-! ## Case 1, 2, 3, 4 for equal valuations, `a ≥ 5` -/

private theorem L_mod_8_even_ge_32 {a : ℕ} {d : ℤ} (ha : 5 ≤ a) (hd : d = 1 ∨ d = 5 ∨ d = 7) :
    L (2 ^ a * d) % 8 = 7 ∧ L (2 * (2 ^ a * d)) % 8 = 7 ∧ L (4 * (2 ^ a * d)) % 8 = 7 := by
  have hL4 : L (4 * d) % 8 = 7 := by
    rcases hd with rfl | rfl | rfl
    · rw [show (4 : ℤ) * 1 = ↑(4 : ℕ) by decide, ← fastLNat_eq]; decide +kernel
    · rw [show (4 : ℤ) * 5 = ↑(20 : ℕ) by decide, ← fastLNat_eq]; decide +kernel
    · rw [show (4 : ℤ) * 7 = ↑(28 : ℕ) by decide, ← fastLNat_eq]; decide +kernel
  have step (m : ℤ) (hm : Even m) (h : L m % 8 = 7) : L (2 * m) % 8 = 7 := by
    rw [Ldouble m hm]
    have : L m ≡ 7 [ZMOD 8] := by simpa [Int.ModEq] using h
    exact ((this.pow 2).sub (Int.ModEq.refl 2)).eq
  have base (k : ℕ) (hk : 2 ≤ k) : L (2 ^ k * d) % 8 = 7 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k = 1
      · subst k; simpa [show (2 : ℤ) ^ 2 = 4 by decide] using hL4
      · have h1 : (2 : ℤ) ^ (k + 1) * d = 2 * (2 ^ k * d) := by rw [pow_succ]; ring
        have he : Even ((2 : ℤ) ^ k * d) := ⟨2 ^ (k - 1) * d, by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring⟩
        rw [h1]
        exact step _ he (ih (by omega))
  refine ⟨base a (by omega), ?_, ?_⟩
  · have : 2 * ((2 : ℤ) ^ a * d) = 2 ^ (a + 1) * d := by rw [pow_succ]; ring
    rw [this]; exact base (a + 1) (by omega)
  · have : 4 * ((2 : ℤ) ^ a * d) = 2 ^ (a + 2) * d := by rw [pow_succ, pow_succ]; ring
    rw [this]; exact base (a + 2) (by omega)

private theorem u_mod_96 {a : ℕ} {d : ℤ} (ha : 5 ≤ a) (hd : d = 1 ∨ d = 5 ∨ d = 7) :
    (2 ^ a * d) % 96 = 32 ∨ (2 ^ a * d) % 96 = 64 := by
  have h2 : (2 : ℤ) ^ a % 96 = 32 ∨ (2 : ℤ) ^ a % 96 = 64 := by
    induction a with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 4
      · subst k; left; decide
      · rcases ih (by omega) with h | h
        · right; rw [pow_succ]; omega
        · left; rw [pow_succ]; omega
  rcases h2 with h | h <;> rcases hd with rfl | rfl | rfl <;> omega

private theorem L_mod_48_cycle {u : ℤ} (hu0 : 0 ≤ u) (hu : u % 96 = 32 ∨ u % 96 = 64) :
    (u % 96 = 32 → L (u - 1) % 48 = 29 ∧ L (u + 1) % 48 = 28) ∧
    (u % 96 = 64 → L (u - 1) % 48 = 20 ∧ L (u + 1) % 48 = 19) := by
  have h2u : 2 ≤ u := by omega
  have hmod (k : ℕ) : L k % 48 = ((2 * Nat.fib ((k + 1) % 24) : ℤ) - (Nat.fib (k % 24) : ℤ)) % 48 := by
    have hp0 : Nat.fib 24 % 48 = 0 := by decide
    have hp1 : Nat.fib 25 % 48 = 1 := by decide
    have e0 : (Nat.fib k : ℤ) ≡ (Nat.fib (k % 24) : ℤ) [ZMOD 48] := by
      exact_mod_cast (fib_period hp0 hp1 k).symm
    have e1 : (Nat.fib (k + 1) : ℤ) ≡ (Nat.fib ((k + 1) % 24) : ℤ) [ZMOD 48] := by
      exact_mod_cast (fib_period hp0 hp1 (k + 1)).symm
    unfold L
    rw [Int.fib_natCast, show (k : ℤ) + 1 = ↑(k + 1) by push_cast; rfl, Int.fib_natCast]
    exact ((e1.mul_left 2).sub e0).eq
  have hm1 := hmod (u - 1).toNat
  have hp1 := hmod (u + 1).toNat
  have cm1 : ((u - 1).toNat : ℤ) = u - 1 := by omega
  have cp1 : ((u + 1).toNat : ℤ) = u + 1 := by omega
  rw [cm1] at hm1
  rw [cp1] at hp1
  constructor
  · intro h32
    have r1 : (u - 1).toNat % 24 = 7 := by omega
    have r2 : ((u - 1).toNat + 1) % 24 = 8 := by omega
    have r3 : (u + 1).toNat % 24 = 9 := by omega
    have r4 : ((u + 1).toNat + 1) % 24 = 10 := by omega
    rw [r1, r2] at hm1
    rw [r3, r4] at hp1
    exact ⟨by rw [hm1]; decide, by rw [hp1]; decide⟩
  · intro h64
    have r1 : (u - 1).toNat % 24 = 15 := by omega
    have r2 : ((u - 1).toNat + 1) % 24 = 16 := by omega
    have r3 : (u + 1).toNat % 24 = 17 := by omega
    have r4 : ((u + 1).toNat + 1) % 24 = 18 := by omega
    rw [r1, r2] at hm1
    rw [r3, r4] at hp1
    exact ⟨by rw [hm1]; decide, by rw [hp1]; decide⟩

/-! ### Case 1: `s % 8 = 4` -/

private theorem case1_ee {n : ℤ} {a : ℕ} {s t : ℤ}
    (ha : 5 ≤ a) (hs : s % 8 = 4) (ht : t % 4 = 2)
    (hn : n * n = L (4 + 2 ^ a * 105 * s) - L (2 ^ a * 105 * t) - 1) : False := by
  let u : ℤ := 2 ^ a
  let X : ℤ := L (2 * u)
  have hu_pos : 0 ≤ u := by dsimp [u]; positivity
  have hX_pos : 0 ≤ X := Lpos (by omega)
  have hX_dvd : (X.toNat : ℤ) ∣ L (2 * u) := ⟨1, by rw [mul_one, Int.toNat_of_nonneg hX_pos]⟩
  have hX8 : X % 8 = 7 := by
    have := (L_mod_8_even_ge_32 ha (Or.inl rfl)).2.1
    simpa [u, X] using this
  have h2u_even : Even (2 * u) := ⟨u, by ring⟩
  have hrot_s : L (4 + 2 ^ a * 105 * s) ≡ -L 4 [ZMOD (X.toNat : ℤ)] := by
    have heq : 4 + 2 ^ a * 105 * s = 4 + 2 * (2 * u) * (105 * (s / 4)) := by
      dsimp [u]
      have : s = 4 * (s / 4) := by omega
      linear_combination 2 ^ a * 105 * this
    rw [heq]
    have hp : phase (105 * (s / 4)) = -1 := by
      unfold phase
      have hs4 : (s / 4) % 2 = 1 := by omega
      rw [Int.mul_emod, hs4]; decide
    have hm := rotation h2u_even hX_dvd 4 (105 * (s / 4))
    rwa [hp, neg_one_mul] at hm
  have hrot_t : L (2 ^ a * 105 * t) ≡ 0 [ZMOD (X.toNat : ℤ)] := by
    have heq : 2 ^ a * 105 * t = 2 * u + 2 * (2 * u) * ((105 * (t / 2) - 1) / 2) := by
      dsimp [u]
      have ht2 : t = 2 * (t / 2) := by omega
      have hodd : (105 * (t / 2) - 1) % 2 = 0 := by omega
      have hd : 105 * (t / 2) - 1 = 2 * ((105 * (t / 2) - 1) / 2) := by omega
      linear_combination 2 ^ a * 105 * ht2 + 2 ^ a * 2 * hd
    rw [heq]
    have hm := rotation h2u_even hX_dvd (2 * u) ((105 * (t / 2) - 1) / 2)
    change L (2 * u + 2 * (2 * u) * ((105 * (t / 2) - 1) / 2)) ≡
        phase ((105 * (t / 2) - 1) / 2) * X [ZMOD (X.toNat : ℤ)] at hm
    exact hm.trans (by
      rw [Int.modEq_iff_dvd]
      refine ⟨-phase ((105 * (t / 2) - 1) / 2), ?_⟩
      rw [Int.toNat_of_nonneg hX_pos]; ring)
  have hcongr : (-8 : ℤ) ≡ n * n [ZMOD (X.toNat : ℤ)] := by
    rw [hn]
    have h := (hrot_s.sub hrot_t).sub (Int.ModEq.refl 1)
    rw [show L 4 = 7 by decide] at h
    simpa using h.symm
  have hj : jacobiSym (-8) X.toNat = -1 := by
    have hX7 : X.toNat % 8 = 7 := by omega
    rw [show (-8 : ℤ) = 2 ^ 3 * (-1) by decide, drop_pow_two (-1) 3 hX7,
        negsym 1 (Nat.odd_iff.mpr (by omega)), if_pos (by omega), jacobiSym.one_left]
  exact square_sym hcongr hj

/-! ### Case 2: `s % 8 = 0` -/

private def mod4216 : ℤ := 4216

private def Tstep (x : ℤ) : ℤ := (x ^ 2 - 2) % mod4216

private def Tvec : ℕ → ℤ × ℤ × ℤ
  | 0 => ((fastLNat 64 : ℤ) % mod4216, (fastLNat 320 : ℤ) % mod4216, (fastLNat 448 : ℤ) % mod4216)
  | k + 1 => let (x1, x5, x7) := Tvec k; (Tstep x1, Tstep x5, Tstep x7)

private theorem Tvec_step (i j : ℕ) (h : Tvec i = Tvec j) : Tvec (i + 1) = Tvec (j + 1) := by
  simp only [Tvec, h]

private theorem Tvec_ok (k : ℕ) :
    L (2 * (2 ^ (k + 5) * 1)) ≡ (Tvec k).1 [ZMOD mod4216] ∧
    L (2 * (2 ^ (k + 5) * 5)) ≡ (Tvec k).2.1 [ZMOD mod4216] ∧
    L (2 * (2 ^ (k + 5) * 7)) ≡ (Tvec k).2.2 [ZMOD mod4216] := by
  induction k with
  | zero =>
    have e1 := fastLNat_eq 64
    have e5 := fastLNat_eq 320
    have e7 := fastLNat_eq 448
    exact ⟨by rw [show (2 : ℤ) * (2 ^ (0 + 5) * 1) = ↑(64 : ℕ) by norm_num, ← e1]; simp [Tvec, Int.ModEq],
      by rw [show (2 : ℤ) * (2 ^ (0 + 5) * 5) = ↑(320 : ℕ) by norm_num, ← e5]; simp [Tvec, Int.ModEq],
      by rw [show (2 : ℤ) * (2 ^ (0 + 5) * 7) = ↑(448 : ℕ) by norm_num, ← e7]; simp [Tvec, Int.ModEq]⟩
  | succ k ih =>
    have dbl (d : ℤ) (x : ℤ) (h : L (2 * (2 ^ (k + 5) * d)) ≡ x [ZMOD mod4216]) :
        L (2 * (2 ^ (k + 1 + 5) * d)) ≡ Tstep x [ZMOD mod4216] := by
      have he : Even (2 * ((2 : ℤ) ^ (k + 5) * d)) := ⟨2 ^ (k + 5) * d, by ring⟩
      rw [show 2 * ((2 : ℤ) ^ (k + 1 + 5) * d) = 2 * (2 * (2 ^ (k + 5) * d)) by
            rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ]; ring,
          Ldouble _ he]
      exact ((h.pow 2).sub (Int.ModEq.refl 2)).trans (by simp [Tstep, Int.ModEq])
    exact ⟨dbl 1 _ ih.1, dbl 5 _ ih.2.1, dbl 7 _ ih.2.2⟩

private def case2CheckAt (s t T d : ℤ) : Bool :=
  let q : ℤ := if d = 1 then 105 else if d = 5 then 21 else 15
  let sd := (s * q) % 16
  let td := (t * q) % 16
  let c : ℤ := if sd = 0 then 6 else -8
  let eta : ℤ := if td = 2 ∨ td = 14 then -1 else 1
  let cc : ℤ := 2 - c * c
  let den : ℕ := ((T + eta * c) % (4 * cc.natAbs)).toNat
  decide (den % 2 = 1 ∧ eta * js 44 (cc % den).toNat den = -1)

private def case2Hit (v : ℤ × ℤ × ℤ) : Bool :=
  ([0, 8] : List ℤ).all fun s =>
    ([2, 6, 10, 14] : List ℤ).all fun t =>
      case2CheckAt s t v.1 1 || case2CheckAt s t v.2.1 5 || case2CheckAt s t v.2.2 7

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem case2_table (k : ℕ) : case2Hit (Tvec k) = true := by
  exact recurrent Tvec case2Hit Tvec_step (show 0 < 12 by decide) (by decide +kernel)
    (by decide +kernel) k

private theorem L_ge_10_of_ge_64 {n : ℕ} (hn : 64 ≤ n) : (10 : ℤ) ≤ L n := by
  have hL_ge : ∀ m : ℕ, 5 ≤ m → (10 : ℤ) ≤ L m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 4
      · subst k; decide
      · have hk5 : 5 ≤ k := by omega
        have hpos : 0 ≤ L (k - 1 : ℤ) := Lpos (by omega)
        have hprev := ih hk5
        have hstep : L (k + 1 : ℤ) = L (k - 1 : ℤ) + L k := by
          have := ladder (k - 1 : ℤ)
          rw [show (k : ℤ) - 1 + 2 = (k : ℤ) + 1 by ring, show (k : ℤ) - 1 + 1 = (k : ℤ) by ring] at this
          exact this
        rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl, hstep]
        linarith
  exact hL_ge n (by omega)

private theorem case2_flip {c eta T X : ℤ} (hT10 : 10 ≤ T) (hX : 0 ≤ X)
    (hXeq : X = T ^ 2 - 2) (hT8 : T % 8 = 7) (hX8 : X % 8 = 7)
    (hc : c = 6 ∨ c = -8) (heta : eta = 1 ∨ eta = -1) :
    jacobiSym (c + eta * T) X.toNat =
      eta * jacobiSym (2 - c * c) (((T + eta * c) % (4 * (2 - c * c).natAbs)).toNat) := by
  have hpos : 0 < T + eta * c := by rcases hc with rfl | rfl <;> rcases heta with rfl | rfl <;> omega
  have hodd : (T + eta * c) % 2 = 1 := by rcases hc with rfl | rfl <;> rcases heta with rfl | rfl <;> omega
  have hXodd : X.toNat % 2 = 1 := by omega
  have hcastX : (X.toNat : ℤ) = X := Int.toNat_of_nonneg hX
  have hmul : jacobiSym (c + eta * T) X.toNat = jacobiSym eta X.toNat * jacobiSym (T + eta * c) X.toNat := by
    have : c + eta * T = eta * (T + eta * c) := by rcases heta with rfl | rfl <;> ring
    rw [this, jacobiSym.mul_left]
  have heta_sym : jacobiSym eta X.toNat = eta := by
    rcases heta with rfl | rfl
    · exact jacobiSym.one_left _
    · rw [show (-1 : ℤ) = -1 from rfl, negsym 1 (Nat.odd_iff.mpr hXodd),
          if_pos (by omega), jacobiSym.one_left]
  rw [hmul, heta_sym]
  congr 1
  rw [show T + eta * c = ((T + eta * c).toNat : ℤ) from (Int.toNat_of_nonneg hpos.le).symm,
      ← jacobiSym.quadratic_reciprocity_if (by omega : (T + eta * c).toNat % 2 = 1) hXodd]
  have hmod : -(X.toNat : ℤ) ≡ 2 - c * c [ZMOD ((T + eta * c).toNat : ℤ)] := by
    rw [Int.toNat_of_nonneg hpos.le, hcastX, hXeq, Int.modEq_iff_dvd]
    refine ⟨T - eta * c, ?_⟩
    rcases heta with rfl | rfl <;> ring
  have hneg : jacobiSym (X.toNat : ℤ) (T + eta * c).toNat =
      if (T + eta * c).toNat % 4 = 3 then -jacobiSym (-(X.toNat : ℤ)) (T + eta * c).toNat
      else jacobiSym (-(X.toNat : ℤ)) (T + eta * c).toNat := by
    have hnn := negsym (X.toNat : ℤ) (Nat.odd_iff.mpr (by omega : (T + eta * c).toNat % 2 = 1))
    split_ifs at hnn ⊢ <;> linarith
  have h4 : ((T + eta * c).toNat % 4 = 3 ∧ X.toNat % 4 = 3) ↔ (T + eta * c).toNat % 4 = 3 := by
    simp [show X.toNat % 4 = 3 by omega]
  simp only [h4]
  have hres : (if (T + eta * c).toNat % 4 = 3 then -jacobiSym (X.toNat : ℤ) (T + eta * c).toNat
      else jacobiSym (X.toNat : ℤ) (T + eta * c).toNat) =
      jacobiSym (2 - c * c) (T + eta * c).toNat := by
    rw [hneg]
    split_ifs with h3
    · rw [neg_neg, jacobiSym.mod_left' hmod.eq]
    · rw [jacobiSym.mod_left' hmod.eq]
  rw [hres, jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega))]
  congr 1

private theorem case2_ee {n : ℤ} {a : ℕ} {s t : ℤ}
    (ha : 5 ≤ a) (hs : s % 8 = 0) (ht : t % 4 = 2)
    (hn : n * n = L (4 + 2 ^ a * 105 * s) - L (2 ^ a * 105 * t) - 1) : False := by
  let k := a - 5
  have ha_eq : a = k + 5 := by omega
  have hhit := case2_table k
  have hs_mem : (s % 16) ∈ ([0, 8] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have ht_mem : (t % 16) ∈ ([2, 6, 10, 14] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hor := List.all_eq_true.mp (List.all_eq_true.mp hhit (s % 16) hs_mem) (t % 16) ht_mem
  have htv := Tvec_ok k
  obtain ⟨d, Tmod, hd, hTmod, hchk⟩ :
      ∃ d Tmod : ℤ, (d = 1 ∨ d = 5 ∨ d = 7) ∧
        L (2 * (2 ^ a * d)) ≡ Tmod [ZMOD mod4216] ∧
        case2CheckAt (s % 16) (t % 16) Tmod d = true := by
    rw [ha_eq]
    rcases Bool.or_eq_true_iff.mp hor with h15 | h7
    · rcases Bool.or_eq_true_iff.mp h15 with h1 | h5
      · exact ⟨1, (Tvec k).1, Or.inl rfl, htv.1, h1⟩
      · exact ⟨5, (Tvec k).2.1, Or.inr (Or.inl rfl), htv.2.1, h5⟩
    · exact ⟨7, (Tvec k).2.2, Or.inr (Or.inr rfl), htv.2.2, h7⟩
  let u : ℤ := 2 ^ a * d
  let T : ℤ := L (2 * u)
  let X : ℤ := L (4 * u)
  have hu_pos : 32 ≤ u := by
    have h2 : (32 : ℤ) ≤ 2 ^ a := by
      have : (2 : ℤ) ^ 5 ≤ 2 ^ a := pow_le_pow_right₀ (by decide) ha
      simpa using this
    rcases hd with rfl | rfl | rfl <;> omega
  have hT_pos : 10 ≤ T := by
    have h1 := L_ge_10_of_ge_64 (n := (2 * u).toNat) (by omega)
    simpa [T, Int.toNat_of_nonneg (by omega : 0 ≤ 2 * u)] using h1
  have hXeq : X = T ^ 2 - 2 := by
    dsimp [X, T]; rw [show 4 * u = 2 * (2 * u) by ring, Ldouble _ ⟨u, by ring⟩]
  have hL8 := L_mod_8_even_ge_32 ha hd
  have hT8 : T % 8 = 7 := hL8.2.1
  have hX8 : X % 8 = 7 := hL8.2.2
  have hX_pos : 0 ≤ X := Lpos (by omega)
  have hX_dvd : (X.toNat : ℤ) ∣ L (4 * u) := ⟨1, by rw [mul_one, Int.toNat_of_nonneg hX_pos]⟩
  let q : ℤ := if d = 1 then 105 else if d = 5 then 21 else 15
  let sd : ℤ := ((s % 16) * q) % 16
  let td : ℤ := ((t % 16) * q) % 16
  let c : ℤ := if sd = 0 then 6 else -8
  let eta : ℤ := if td = 2 ∨ td = 14 then -1 else 1
  have hq : d * q = 105 := by rcases hd with rfl | rfl | rfl <;> decide
  have hsd_mod : (q * s) % 16 = sd := by
    dsimp [sd]; rw [mul_comm q s, Int.mul_emod, Int.mul_emod (s % 16) q, Int.emod_emod]
  have htd_mod : (q * t) % 16 = td := by
    dsimp [td]; rw [mul_comm q t, Int.mul_emod, Int.mul_emod (t % 16) q, Int.emod_emod]
  have hsd_cases : sd = 0 ∨ sd = 8 := by
    have : (q * s) % 8 = 0 := by rw [Int.mul_emod, hs]; simp
    omega
  have htd_cases : td = 2 ∨ td = 6 ∨ td = 10 ∨ td = 14 := by
    have : (q * t) % 4 = 2 := by
      rw [Int.mul_emod, ht]
      rcases hd with rfl | rfl | rfl <;> decide
    omega
  have h4u_even : Even (4 * u) := ⟨2 * u, by ring⟩
  have hrot_s : L (4 + 2 ^ a * 105 * s) ≡ (if sd = 0 then 7 else -7) [ZMOD (X.toNat : ℤ)] := by
    have heq : 4 + 2 ^ a * 105 * s = 4 + u * (q * s) := by dsimp [u]; rw [← hq]; ring
    rw [heq]
    have hmul_eq : u * (q * s) = u * sd + 4 * (4 * u) * ((q * s - sd) / 16) := by
      have : q * s - sd = 16 * ((q * s - sd) / 16) := by omega
      linear_combination u * this
    rw [hmul_eq, ← add_assoc]
    have hc := cycle h4u_even hX_dvd (4 + u * sd) ((q * s - sd) / 16)
    refine hc.trans ?_
    rcases hsd_cases with hs0 | hs8
    · rw [hs0, if_pos rfl, mul_zero, add_zero, show L 4 = 7 by decide]
    · rw [hs8, if_neg (by decide), show 4 + u * 8 = 4 + 2 * (4 * u) by ring]
      simpa [show L 4 = 7 by decide] using jump h4u_even hX_dvd 4
  have hrot_t : L (2 ^ a * 105 * t) ≡ -eta * T [ZMOD (X.toNat : ℤ)] := by
    have heq : 2 ^ a * 105 * t = 0 + u * (q * t) := by dsimp [u]; rw [← hq]; ring
    rw [heq]
    have hmul_eq : u * (q * t) = u * td + 4 * (4 * u) * ((q * t - td) / 16) := by
      have : q * t - td = 16 * ((q * t - td) / 16) := by omega
      linear_combination u * this
    rw [hmul_eq, ← add_assoc]
    refine (cycle h4u_even hX_dvd (0 + u * td) ((q * t - td) / 16)).trans ?_
    rw [zero_add]
    rcases htd_cases with h2 | h6 | h10 | h14
    · rw [h2]; simp only [eta, h2, true_or, ↓reduceIte, neg_neg, one_mul, T,
        show u * 2 = 2 * u by ring]; rfl
    · rw [h6]; simp only [eta, h6, show ¬((6 : ℤ) = 2 ∨ (6 : ℤ) = 14) by decide, ↓reduceIte, neg_neg,
        neg_one_mul, T, show u * 6 = 2 * u + 4 * u by ring]
      rw [show 2 * u + 4 * u = -(2 * u) + 2 * (4 * u) by ring]
      have hj := jump h4u_even hX_dvd (-(2 * u))
      rw [Lneg (2 * u) ⟨u, by ring⟩] at hj
      exact hj
    · rw [h10]; simp only [eta, h10, show ¬((10 : ℤ) = 2 ∨ (10 : ℤ) = 14) by decide, ↓reduceIte, neg_neg,
        neg_one_mul, T, show u * 10 = 2 * u + 2 * (4 * u) by ring]
      exact jump h4u_even hX_dvd (2 * u)
    · rw [h14]; simp only [eta, h14, or_true, ↓reduceIte, neg_neg, one_mul, T,
        show u * 14 = -(2 * u) + 4 * (4 * u) * 1 by ring]
      have hc := cycle h4u_even hX_dvd (-(2 * u)) 1
      rw [Lneg (2 * u) ⟨u, by ring⟩] at hc
      exact hc
  have hcongr : c + eta * T ≡ n * n [ZMOD (X.toNat : ℤ)] := by
    rw [hn]
    have h := (hrot_s.sub hrot_t).sub (Int.ModEq.refl 1)
    have hce : (if sd = 0 then (7 : ℤ) else -7) - (-eta * T) - 1 = c + eta * T := by
      dsimp [c]; split_ifs <;> ring
    rw [hce] at h
    exact h.symm
  have hc_cases : c = 6 ∨ c = -8 := by dsimp [c]; split_ifs <;> simp
  have heta_cases : eta = 1 ∨ eta = -1 := by dsimp [eta]; split_ifs <;> simp
  have hflip := case2_flip hT_pos hX_pos hXeq hT8 hX8 hc_cases heta_cases
  have hcc_dvd : (4 * (2 - c * c).natAbs : ℤ) ∣ mod4216 := by
    rcases hc_cases with hc | hc <;> rw [hc] <;> decide
  have hT_mod_cc : T + eta * c ≡ Tmod + eta * c [ZMOD (4 * (2 - c * c).natAbs : ℤ)] :=
    (hTmod.of_dvd hcc_dvd).add (Int.ModEq.refl _)
  have hchk' := of_decide_eq_true hchk
  let den : ℕ := ((Tmod + eta * c) % (4 * (2 - c * c).natAbs)).toNat
  have hden_eq : ((T + eta * c) % (4 * (2 - c * c).natAbs)).toNat = den := by
    dsimp [den]; rw [hT_mod_cc.eq]
  rw [hden_eq] at hflip
  have hjs : jacobiSym (2 - c * c) den = js 44 ((2 - c * c) % den).toNat den := by
    have hnn : 0 ≤ (2 - c * c) % den := Int.emod_nonneg _ (by
      have : den % 2 = 1 := hchk'.1; omega)
    rw [jacobiSym.mod_left, ← js_ok 44 _ den hchk'.1 (by
      have hne : eta * js 44 ((2 - c * c) % den).toNat den = -1 := hchk'.2
      rcases heta_cases with he | he <;> rw [he] at hne <;> omega), Int.toNat_of_nonneg hnn]
  rw [hjs] at hflip
  exact square_sym hcongr (hflip.trans hchk'.2)

/-! ### Case 3: `s % 4 = 2`, `t % 8 = 0` -/

private theorem case3_ee {n : ℤ} {a : ℕ} {s t : ℤ}
    (ha : 5 ≤ a) (hs : s % 4 = 2) (ht : t % 8 = 0)
    (hn : n * n = L (4 + 2 ^ a * 105 * s) - L (2 ^ a * 105 * t) - 1) : False := by
  let u : ℤ := 2 ^ a
  let U : ℤ := L u
  let X : ℤ := L (2 * u)
  let Y : ℤ := L (2 * u + 1)
  have hu_even : Even u := ⟨2 ^ (a - 1), by
    dsimp [u]
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    ring⟩
  have h2u_even : Even (2 * u) := ⟨u, by ring⟩
  have hu_pos : 32 ≤ u := by
    have : (2 : ℤ) ^ 5 ≤ 2 ^ a := pow_le_pow_right₀ (by decide) ha
    simpa [u] using this
  have hL8 := L_mod_8_even_ge_32 ha (Or.inl rfl)
  have hU8 : U % 8 = 7 := by simpa [U, u] using hL8.1
  have hX8 : X % 8 = 7 := by simpa [X, u] using hL8.2.1
  have hX_pos : 0 ≤ X := Lpos (by omega)
  have hX_dvd : (X.toNat : ℤ) ∣ L (2 * u) := ⟨1, by rw [mul_one, Int.toNat_of_nonneg hX_pos]⟩
  have hU_pos : 0 ≤ U := Lpos (by omega)
  have hX_eq_U : X = U ^ 2 - 2 := Ldouble u hu_even
  have hX_mod_12 : X % 12 = 11 := by
    have hU3 : U % 3 = 2 := by
      have hp0 : Nat.fib 8 % 3 = 0 := by decide
      have hp1 : Nat.fib 9 % 3 = 1 := by decide
      have hu8 : u.toNat % 8 = 0 := by
        have h2a : (2 : ℕ) ^ a % 8 = 0 := by
          have : 8 ∣ 2 ^ a := by
            refine ⟨2 ^ (a - 3), ?_⟩
            calc (2 : ℕ) ^ a = 2 ^ (3 + (a - 3)) := by conv_lhs => rw [show a = 3 + (a - 3) by omega]
              _ = 2 ^ 3 * 2 ^ (a - 3) := pow_add 2 3 (a - 3)
              _ = 8 * 2 ^ (a - 3) := by norm_num
          exact Nat.mod_eq_zero_of_dvd this
        have hcast : u.toNat = 2 ^ a := by
          dsimp [u]
          have : (2 : ℤ) ^ a = ((2 ^ a : ℕ) : ℤ) := by push_cast; rfl
          rw [this, Int.toNat_natCast]
        rw [hcast, h2a]
      have e0 : (Nat.fib u.toNat : ℤ) ≡ (Nat.fib (u.toNat % 8) : ℤ) [ZMOD 3] := by
        exact_mod_cast (fib_period hp0 hp1 u.toNat).symm
      have e1 : (Nat.fib (u.toNat + 1) : ℤ) ≡ (Nat.fib ((u.toNat + 1) % 8) : ℤ) [ZMOD 3] := by
        exact_mod_cast (fib_period hp0 hp1 (u.toNat + 1)).symm
      have hUeq : U = 2 * (Nat.fib (u.toNat + 1) : ℤ) - (Nat.fib u.toNat : ℤ) := by
        dsimp only [U]; unfold L
        have h1 : (u : ℤ) = (u.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        conv_lhs => rw [h1]
        rw [show (u.toNat : ℤ) + 1 = ↑(u.toNat + 1) by push_cast; rfl,
            Int.fib_natCast, Int.fib_natCast]
      have hm : U % 3 = (2 * (Nat.fib ((u.toNat + 1) % 8) : ℤ) - (Nat.fib (u.toNat % 8) : ℤ)) % 3 := by
        rw [hUeq]; exact ((e1.mul_left 2).sub e0).eq
      rw [hm, hu8, show (u.toNat + 1) % 8 = 1 by omega]; decide
    have hX3 : X % 3 = 2 := by
      rw [hX_eq_U]
      have : (U ^ 2 - 2) % 3 = ((U % 3) ^ 2 - 2) % 3 := by
        rw [Int.sub_emod, pow_two, Int.mul_emod, ← pow_two]
        simp [hU3]
      rw [this, hU3]; decide
    omega
  let eta : ℤ := if (105 * s) % 8 = 2 then 1 else -1
  have heta : eta = 1 ∨ eta = -1 := by dsimp [eta]; split_ifs <;> simp
  have hL4p : L (2 * u + 4) = 3 * Y + 2 * X := by
    have h1 := ladder (2 * u + 2)
    have h2 := ladder (2 * u + 1)
    have h3 := ladder (2 * u)
    rw [show 2 * u + 2 + 2 = 2 * u + 4 by ring, show 2 * u + 2 + 1 = 2 * u + 3 by ring] at h1
    rw [show 2 * u + 1 + 2 = 2 * u + 3 by ring, show 2 * u + 1 + 1 = 2 * u + 2 by ring] at h2
    dsimp [X, Y]; omega
  have hL4m : L (4 - 2 * u) = -3 * Y + 5 * X := by
    have hev : Even (4 - 2 * u) := ⟨2 - u, by ring⟩
    rw [← Lneg _ hev, show -(4 - 2 * u) = 2 * u - 4 by ring]
    have h1 := ladder (2 * u - 4)
    have h2 := ladder (2 * u - 3)
    have h3 := ladder (2 * u - 2)
    have h4 := ladder (2 * u - 1)
    rw [show 2 * u - 4 + 2 = 2 * u - 2 by ring, show 2 * u - 4 + 1 = 2 * u - 3 by ring] at h1
    rw [show 2 * u - 3 + 2 = 2 * u - 1 by ring, show 2 * u - 3 + 1 = 2 * u - 2 by ring] at h2
    rw [show 2 * u - 2 + 2 = 2 * u by ring, show 2 * u - 2 + 1 = 2 * u - 1 by ring] at h3
    rw [show 2 * u - 1 + 2 = 2 * u + 1 by ring, show 2 * u - 1 + 1 = 2 * u by ring] at h4
    dsimp [X, Y]
    change L (2 * u - 4) = -3 * L (2 * u + 1) + 5 * L (2 * u)
    have e1 : L (2 * u - 1) = L (2 * u + 1) - L (2 * u) := by linarith
    have e2 : L (2 * u - 2) = L (2 * u) - L (2 * u - 1) := by linarith
    have e3 : L (2 * u - 3) = L (2 * u - 1) - L (2 * u - 2) := by linarith
    have e4 : L (2 * u - 4) = L (2 * u - 2) - L (2 * u - 3) := by linarith
    linarith
  have hrot_s : L (4 + 2 ^ a * 105 * s) ≡ 3 * eta * Y [ZMOD (X.toNat : ℤ)] := by
    have hss : (105 * s) % 8 = 2 ∨ (105 * s) % 8 = 6 := by omega
    rcases hss with h2 | h6
    · rw [show eta = 1 from if_pos h2, mul_one]
      have heq : 4 + 2 ^ a * 105 * s = (2 * u + 4) + 4 * (2 * u) * ((105 * s - 2) / 8) := by
        dsimp [u]
        have : 105 * s - 2 = 8 * ((105 * s - 2) / 8) := by omega
        linear_combination 2 ^ a * this
      rw [heq]
      refine (cycle h2u_even hX_dvd _ _).trans ?_
      rw [hL4p, Int.modEq_iff_dvd]
      refine ⟨-2, ?_⟩; rw [Int.toNat_of_nonneg hX_pos]; ring
    · rw [show eta = -1 from if_neg (by omega), show 3 * (-1) * Y = -3 * Y by ring]
      have heq : 4 + 2 ^ a * 105 * s = (4 - 2 * u) + 4 * (2 * u) * ((105 * s + 2) / 8) := by
        dsimp [u]
        have : 105 * s + 2 = 8 * ((105 * s + 2) / 8) := by omega
        linear_combination 2 ^ a * this
      rw [heq]
      refine (cycle h2u_even hX_dvd _ _).trans ?_
      rw [hL4m, Int.modEq_iff_dvd]
      refine ⟨-5, ?_⟩; rw [Int.toNat_of_nonneg hX_pos]; ring
  have hrot_t : L (2 ^ a * 105 * t) ≡ 2 [ZMOD (X.toNat : ℤ)] := by
    have heq : 2 ^ a * 105 * t = 0 + 4 * (2 * u) * (105 * (t / 8)) := by
      dsimp [u]
      have : t = 8 * (t / 8) := by omega
      linear_combination 2 ^ a * 105 * this
    rw [heq]
    have hc := cycle h2u_even hX_dvd 0 (105 * (t / 8))
    rwa [show L 0 = 2 by decide] at hc
  have hcongr : 3 * (eta * Y - 1) ≡ n * n [ZMOD (X.toNat : ℤ)] := by
    rw [hn]
    have h := (hrot_s.sub hrot_t).sub (Int.ModEq.refl 1)
    rw [show 3 * eta * Y - 2 - 1 = 3 * (eta * Y - 1) by ring] at h
    exact h.symm
  have hUY : U * Y = 5 * fib u + X * L (u + 1) := by
    have h1 := (twin (u + 1) u hu_even).1
    rw [show u + 1 + u = 2 * u + 1 by ring, show u + 1 - u = 1 by ring, show L 1 = 1 by decide] at h1
    have h2 : L (u + 1) * U - 1 = Y := by linarith
    rw [← h2, hX_eq_U]
    unfold U L
    rw [show u + 1 + 1 = u + 2 by ring, Int.fib_add_two]
    ring
  have hshift_eq : U * (eta * Y - 1) ≡ 2 * eta * L (u - eta) [ZMOD (X.toNat : ℤ)] := by
    rw [Int.toNat_of_nonneg hX_pos, Int.modEq_iff_dvd]
    refine ⟨-eta * L (u + 1), ?_⟩
    rcases heta with h1 | h1
    · rw [h1]; simp only [one_mul, mul_one]
      have : U * Y - U - 2 * L (u - 1) = X * L (u + 1) := by
        have h := hUY
        have : 5 * fib u - U = 2 * L (u - 1) := by
          dsimp [U]; unfold L; rw [before u]; ring
        linarith
      linarith
    · rw [h1]; simp only [neg_one_mul, sub_neg_eq_add]
      have : -U * Y - U + 2 * L (u + 1) = -X * L (u + 1) := by
        have h := hUY
        have : -5 * fib u - U = -2 * L (u + 1) := by
          dsimp [U]; unfold L; rw [show u + 1 + 1 = u + 2 by ring, Int.fib_add_two]; ring
        linarith
      linarith
  have hJ3 : jacobiSym 3 X.toNat = 1 := by
    rw [show (3 : ℤ) = ↑(3 : ℕ) from rfl,
        ← jacobiSym.quadratic_reciprocity_if (by decide : 3 % 2 = 1) (by omega : X.toNat % 2 = 1),
        if_pos (by omega), jacobiSym.mod_right _ (by decide : Odd 3),
        show 3 % (4 * (X.toNat : ℤ).natAbs) = 3 by
          simp only [Int.natAbs_natCast]; exact Nat.mod_eq_of_lt (by omega),
        jacobiSym.mod_left, show (X.toNat : ℤ) % ↑(3 : ℕ) = 2 by omega]
    norm_num
  have hJU : jacobiSym U X.toNat = 1 := by
    have hUodd : Odd U.toNat := Nat.odd_iff.mpr (by omega)
    have hU7 : U.toNat % 8 = 7 := by omega
    rw [show U = (U.toNat : ℤ) from (Int.toNat_of_nonneg hU_pos).symm,
        ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hUodd) (by omega : X.toNat % 2 = 1),
        if_pos (by omega)]
    have hmod : -(X.toNat : ℤ) ≡ 2 [ZMOD (U.toNat : ℤ)] := by
      rw [Int.toNat_of_nonneg hX_pos, hX_eq_U, Int.modEq_iff_dvd]
      refine ⟨U, ?_⟩
      rw [Int.toNat_of_nonneg hU_pos]; ring
    have hneg := negsym (X.toNat : ℤ) hUodd
    rw [if_pos (by omega)] at hneg
    rw [← hneg, jacobiSym.mod_left' hmod.eq,
        ← jacobiSym.even_odd (a := 2) (by decide) (by omega : U.toNat % 2 = 1),
        if_neg (by omega), show (2 : ℤ) / 2 = 1 by decide, jacobiSym.one_left]
  have hprod_L : L (u - 1) * L (u + 1) = X - 3 := by
    rw [show X = U ^ 2 - 2 from hX_eq_U]
    dsimp [U]; unfold L
    rw [show u - 1 + 1 = u by ring, show u + 1 + 1 = u + 2 by ring, Int.fib_add_two, before u]
    have hcas : fib (u + 1) ^ 2 - fib u * fib (u + 1) - fib u ^ 2 = 1 := by
      have hu0 : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
      rw [← hu0, Int.fib_natCast, show (u.toNat : ℤ) + 1 = ↑(u.toNat + 1) by push_cast; rfl,
          Int.fib_natCast]
      have hcn (k : ℕ) : (Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib k : ℤ) * (Nat.fib (k + 1) : ℤ) -
          (Nat.fib k : ℤ) ^ 2 = (-1 : ℤ) ^ k := by
        induction k with
        | zero => decide
        | succ k ih =>
          rw [pow_succ, Nat.fib_add_two, Nat.cast_add]; linear_combination -ih
      rw [hcn u.toNat]
      have : Even u.toNat := by
        rcases hu_even with ⟨r, hr⟩
        refine ⟨r.toNat, ?_⟩
        omega
      obtain ⟨r, hr⟩ := this
      rw [hr, show r + r = 2 * r by ring, pow_mul]; norm_num
    linear_combination -5 * hcas
  have hX7 : X.toNat % 8 = 7 := by omega
  have hu_mod96 : u % 96 = 32 ∨ u % 96 = 64 := by
    simpa [u] using u_mod_96 ha (Or.inl rfl)
  have hJ_main : jacobiSym (3 * (eta * Y - 1)) X.toNat =
      eta * jacobiSym (-3) (oddPart 2 (L (u - eta)).toNat) := by
    rw [jacobiSym.mul_left, hJ3, one_mul, jac_shift hJU hshift_eq]
    have hdrop2 : jacobiSym (2 * eta * L (u - eta)) X.toNat =
        eta * jacobiSym (L (u - eta)) X.toNat := by
      rw [show 2 * eta * L (u - eta) = eta * (2 * L (u - eta)) by ring,
          jacobiSym.mul_left, drop_two _ hX7]
      rcases heta with h1 | h1
      · rw [h1, jacobiSym.one_left]
      · rw [h1, negsym 1 (Nat.odd_iff.mpr (by omega)), if_pos (by omega), jacobiSym.one_left]
    rw [hdrop2]
    congr 1
    have hLp : 0 < L (u - eta) := L_pos_int (by rcases heta with h1 | h1 <;> rw [h1] <;> omega)
    have h48 := L_mod_48_cycle (by omega) hu_mod96
    have hL48 : (L (u - eta)) % 48 = 29 ∨ (L (u - eta)) % 48 = 28 ∨
        (L (u - eta)) % 48 = 20 ∨ (L (u - eta)) % 48 = 19 := by
      rcases hu_mod96 with h32 | h64 <;> rcases heta with h1 | h1
      · left; rw [h1]; exact (h48.1 h32).1
      · right; left; rw [h1, sub_neg_eq_add]; exact (h48.1 h32).2
      · right; right; left; rw [h1]; exact (h48.2 h64).1
      · right; right; right; rw [h1, sub_neg_eq_add]; exact (h48.2 h64).2
    have hndvd8 : (L (u - eta)).toNat % 8 ≠ 0 := by omega
    have hodd : Odd (oddPart 2 (L (u - eta)).toNat) := oddPart_odd (by omega) hndvd8
    rw [flip_even_val hLp hX7 2 hodd]
    have hdvd : (oddPart 2 (L (u - eta)).toNat : ℤ) ∣ L (u - eta) := by
      rw [show L (u - eta) = ((L (u - eta)).toNat : ℤ) from (Int.toNat_of_nonneg hLp.le).symm]
      exact_mod_cast oddPart_dvd 2
    have hmod3 : -(X.toNat : ℤ) ≡ -3 [ZMOD (oddPart 2 (L (u - eta)).toNat : ℤ)] := by
      rw [Int.toNat_of_nonneg hX_pos, Int.modEq_iff_dvd]
      have hdvX : L (u - eta) ∣ X - 3 := by
        rw [← hprod_L]
        rcases heta with h1 | h1
        · rw [h1]; exact dvd_mul_right _ _
        · rw [h1, sub_neg_eq_add]; exact dvd_mul_left _ _
      exact hdvd.trans (by
        rw [show (-3 : ℤ) - (-X) = X - 3 by ring]
        exact hdvX)
    exact jacobiSym.mod_left' hmod3.eq
  have hneg1 : eta * jacobiSym (-3) (oddPart 2 (L (u - eta)).toNat) = -1 := by
    have h48 := L_mod_48_cycle (by omega) hu_mod96
    rcases hu_mod96 with h32 | h64 <;> rcases heta with h1 | h1
    · rw [h1, one_mul]
      have hl := (h48.1 h32).1
      have hLp : 0 < L (u - 1) := L_pos_int (by omega)
      have ho : (L (u - 1)).toNat % 12 = 5 := by omega
      have hne0 : (L (u - 1)).toNat ≠ 0 := by omega
      have hodd1 : (L (u - 1)).toNat % 2 ≠ 0 := by omega
      have hop : oddPart 2 (L (u - 1)).toNat = (L (u - 1)).toNat := by
        unfold oddPart; rw [if_neg hne0, if_neg hodd1]
      rw [hop, jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega)),
          show (4 * (-3 : ℤ).natAbs) = 12 by decide, ho]; norm_num
    · rw [h1, sub_neg_eq_add, neg_one_mul]
      have hl := (h48.1 h32).2
      have hLp : 0 < L (u + 1) := L_pos_int (by omega)
      have hop : oddPart 2 (L (u + 1)).toNat = (L (u + 1)).toNat / 2 / 2 := by
        have hne1 : (L (u + 1)).toNat ≠ 0 := by omega
        have he1 : (L (u + 1)).toNat % 2 = 0 := by omega
        have hne2 : (L (u + 1)).toNat / 2 ≠ 0 := by omega
        have he2 : (L (u + 1)).toNat / 2 % 2 = 0 := by omega
        simp only [oddPart, hne1, he1, hne2, he2, ↓reduceIte]
      have h12 : (L (u + 1)).toNat / 2 / 2 % 12 = 7 := by omega
      have hodd : Odd ((L (u + 1)).toNat / 2 / 2) := Nat.odd_iff.mpr (by omega)
      rw [hop, jacobiSym.mod_right _ hodd,
          show (4 * (-3 : ℤ).natAbs) = 12 by decide, h12]; norm_num
    · rw [h1, one_mul]
      have hl := (h48.2 h64).1
      have hLp : 0 < L (u - 1) := L_pos_int (by omega)
      have hop : oddPart 2 (L (u - 1)).toNat = (L (u - 1)).toNat / 2 / 2 := by
        have hne1 : (L (u - 1)).toNat ≠ 0 := by omega
        have he1 : (L (u - 1)).toNat % 2 = 0 := by omega
        have hne2 : (L (u - 1)).toNat / 2 ≠ 0 := by omega
        have he2 : (L (u - 1)).toNat / 2 % 2 = 0 := by omega
        simp only [oddPart, hne1, he1, hne2, he2, ↓reduceIte]
      have h12 : (L (u - 1)).toNat / 2 / 2 % 12 = 5 := by omega
      have hodd : Odd ((L (u - 1)).toNat / 2 / 2) := Nat.odd_iff.mpr (by omega)
      rw [hop, jacobiSym.mod_right _ hodd,
          show (4 * (-3 : ℤ).natAbs) = 12 by decide, h12]; norm_num
    · rw [h1, sub_neg_eq_add, neg_one_mul]
      have hl := (h48.2 h64).2
      have hLp : 0 < L (u + 1) := L_pos_int (by omega)
      have ho : (L (u + 1)).toNat % 12 = 7 := by omega
      have hne0 : (L (u + 1)).toNat ≠ 0 := by omega
      have hodd1 : (L (u + 1)).toNat % 2 ≠ 0 := by omega
      have hop : oddPart 2 (L (u + 1)).toNat = (L (u + 1)).toNat := by
        unfold oddPart; rw [if_neg hne0, if_neg hodd1]
      rw [hop, jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega)),
          show (4 * (-3 : ℤ).natAbs) = 12 by decide, ho]; norm_num
  exact square_sym hcongr (hJ_main.trans hneg1)

/-! ### Case 4: `s % 4 = 2`, `t % 8 = 4` -/

private theorem fib_mod_96_table {u w : ℤ} (hu0 : 0 ≤ u) (hu : u % 96 = 32 ∨ u % 96 = 64)
    (hw : w = -2 ∨ w = 2) :
    (u % 96 = 32 → w = -2 → (fib (u + w)) % (32 * 47) = 328 ∧ (fib (u + 9 * w)) % (4 * 103682) = 377) ∧
    (u % 96 = 32 → w = 2 → (fib (u + w)) % (32 * 47) = 1223 ∧ (fib (u + 9 * w)) % (4 * 103682) = 103681) ∧
    (u % 96 = 64 → w = -2 → (fib (u + w)) % (32 * 47) = 281 ∧ (fib (u + 9 * w)) % (4 * 103682) = 311047) ∧
    (u % 96 = 64 → w = 2 → (fib (u + w)) % (32 * 47) = 1176 ∧ (fib (u + 9 * w)) % (4 * 103682) = 414351) := by
  have hu32 : 32 ≤ u := by omega
  have hpv0 : Nat.fib 96 % (32 * 47) = 0 := by
    rw [← Nat.fastFib_eq]; decide +kernel
  have hpv1 : Nat.fib 97 % (32 * 47) = 1 := by
    rw [← Nat.fastFib_eq]; decide +kernel
  have hpc0 : Nat.fib 96 % (4 * 103682) = 0 := by
    rw [← Nat.fastFib_eq]; decide +kernel
  have hpc1 : Nat.fib 97 % (4 * 103682) = 1 := by
    rw [← Nat.fastFib_eq]; decide +kernel
  have hv_ok (x : ℤ) (hx : 0 ≤ x) :
      fib x % (32 * 47) = (Nat.fastFib (x.toNat % 96) : ℤ) % (32 * 47) := by
    have e := fib_period hpv0 hpv1 x.toNat
    rw [show x = (x.toNat : ℤ) from (Int.toNat_of_nonneg hx).symm, Int.fib_natCast,
        Nat.fastFib_eq]
    exact_mod_cast e.symm
  have hc_ok (x : ℤ) (hx : 0 ≤ x) :
      fib x % (4 * 103682) = (Nat.fastFib (x.toNat % 96) : ℤ) % (4 * 103682) := by
    have e := fib_period hpc0 hpc1 x.toNat
    rw [show x = (x.toNat : ℤ) from (Int.toNat_of_nonneg hx).symm, Int.fib_natCast,
        Nat.fastFib_eq]
    exact_mod_cast e.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h32 hw2; subst w
    rw [hv_ok _ (by omega), hc_ok _ (by omega),
        show (u + -2).toNat % 96 = 30 by omega, show (u + 9 * -2).toNat % 96 = 14 by omega]
    decide +kernel
  · intro h32 hw2; subst w
    rw [hv_ok _ (by omega), hc_ok _ (by omega),
        show (u + 2).toNat % 96 = 34 by omega, show (u + 9 * 2).toNat % 96 = 50 by omega]
    decide +kernel
  · intro h64 hw2; subst w
    rw [hv_ok _ (by omega), hc_ok _ (by omega),
        show (u + -2).toNat % 96 = 62 by omega, show (u + 9 * -2).toNat % 96 = 46 by omega]
    decide +kernel
  · intro h64 hw2; subst w
    rw [hv_ok _ (by omega), hc_ok _ (by omega),
        show (u + 2).toNat % 96 = 66 by omega, show (u + 9 * 2).toNat % 96 = 82 by omega]
    decide +kernel

private theorem case4_ee {n : ℤ} {a : ℕ} {s t : ℤ}
    (ha : 5 ≤ a) (hs : s % 4 = 2) (ht : t % 8 = 4)
    (hn : n * n = L (4 + 2 ^ a * 105 * s) - L (2 ^ a * 105 * t) - 1) : False := by
  obtain ⟨d, hd, w, hw, hsd⟩ :
      ∃ d : ℤ, (d = 1 ∨ d = 5) ∧ ∃ w : ℤ, (w = -2 ∨ w = 2) ∧
        ((105 / d) * s) % 16 = if w = -2 then 6 else 10 := by
    have h16 : s % 16 = 2 ∨ s % 16 = 6 ∨ s % 16 = 10 ∨ s % 16 = 14 := by omega
    rcases h16 with h | h | h | h
    · exact ⟨5, Or.inr rfl, 2, Or.inr rfl, by omega⟩
    · exact ⟨1, Or.inl rfl, -2, Or.inl rfl, by norm_num; omega⟩
    · exact ⟨1, Or.inl rfl, 2, Or.inr rfl, by norm_num; omega⟩
    · exact ⟨5, Or.inr rfl, -2, Or.inl rfl, by omega⟩
  let u : ℤ := 2 ^ a * d
  let X : ℤ := L (4 * u)
  let v : ℤ := u + w
  let B : ℤ := 2 * u + 6 * w
  let C : ℤ := u + 9 * w
  have hu32 : 32 ≤ u := by
    have : (2 : ℤ) ^ 5 ≤ 2 ^ a := pow_le_pow_right₀ (by decide) ha
    rcases hd with rfl | rfl <;> omega
  have hu_mod : u % 96 = 32 ∨ u % 96 = 64 :=
    u_mod_96 ha (by rcases hd with rfl | rfl <;> simp)
  have hv_even : Even v := by
    rcases hd with rfl | rfl <;> rcases hw with rfl | rfl
    · refine ⟨2 ^ (a - 1) - 1, ?_⟩
      dsimp [v, u]; conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
    · refine ⟨2 ^ (a - 1) + 1, ?_⟩
      dsimp [v, u]; conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
    · refine ⟨2 ^ (a - 1) * 5 - 1, ?_⟩
      dsimp [v, u]; conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
    · refine ⟨2 ^ (a - 1) * 5 + 1, ?_⟩
      dsimp [v, u]; conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
  have h4u_even : Even (4 * u) := ⟨2 * u, by ring⟩
  have hv_pos : 0 < v := by rcases hw with rfl | rfl <;> omega
  have hC_pos : 0 < C := by rcases hw with rfl | rfl <;> omega
  have hB_even : Even B := ⟨u + 3 * w, by dsimp [B]; ring⟩
  have hB_pos : 0 ≤ B := by rcases hw with rfl | rfl <;> omega
  have hd3 : d = 1 ∨ d = 5 ∨ d = 7 := by rcases hd with rfl | rfl <;> simp
  have hL8 := L_mod_8_even_ge_32 ha hd3
  have hX8 : X % 8 = 7 := by simpa [X, u] using hL8.2.2
  have hX_pos : 0 ≤ X := Lpos (by omega)
  have hX_dvd : (X.toNat : ℤ) ∣ L (4 * u) := ⟨1, by rw [mul_one, Int.toNat_of_nonneg hX_pos]⟩
  have hX7 : X.toNat % 8 = 7 := by omega
  have hd_dvd : d ∣ 105 := by rcases hd with rfl | rfl <;> decide
  obtain ⟨q, hq⟩ := hd_dvd
  have hq_eq : q = 105 / d := by rcases hd with rfl | rfl <;> omega
  rw [← hq_eq] at hsd
  have hrot_s : L (4 + 2 ^ a * 105 * s) ≡ -L (2 * v) [ZMOD (X.toNat : ℤ)] := by
    have heq : 4 + 2 ^ a * 105 * s = 4 + u * (q * s) := by dsimp [u]; rw [hq]; ring
    rw [heq]
    have hmul_eq : u * (q * s) = u * ((if w = -2 then 6 else 10) : ℤ) +
        4 * (4 * u) * ((q * s - (if w = -2 then 6 else 10)) / 16) := by
      have : q * s - (if w = -2 then 6 else 10) =
          16 * ((q * s - (if w = -2 then 6 else 10)) / 16) := by omega
      linear_combination u * this
    rw [hmul_eq, ← add_assoc]
    refine (cycle h4u_even hX_dvd _ _).trans ?_
    rcases hw with rfl | rfl
    · simp only [↓reduceIte]
      rw [show 4 + u * 6 = -(2 * v) + 2 * (4 * u) by dsimp [v]; ring]
      have hj := jump h4u_even hX_dvd (-(2 * v))
      rwa [Lneg (2 * v) ⟨v, by ring⟩] at hj
    · simp only [show (2 : ℤ) ≠ -2 by decide, ↓reduceIte]
      rw [show 4 + u * 10 = 2 * v + 2 * (4 * u) by dsimp [v]; ring]
      exact jump h4u_even hX_dvd (2 * v)
  have hrot_t : L (2 ^ a * 105 * t) ≡ 0 [ZMOD (X.toNat : ℤ)] := by
    have hqt : (q * t) % 8 = 4 := by
      rw [Int.mul_emod, ht]
      rcases hd with rfl | rfl
      · have : q = 105 := by omega
        rw [this]; decide
      · have : q = 21 := by omega
        rw [this]; decide
    have heq : 2 ^ a * 105 * t = 4 * u + 2 * (4 * u) * ((q * t - 4) / 8) := by
      dsimp [u]
      have : q * t - 4 = 8 * ((q * t - 4) / 8) := by omega
      rw [hq]; linear_combination 2 ^ a * d * this
    rw [heq]
    have hj := rotation h4u_even hX_dvd (4 * u) ((q * t - 4) / 8)
    change L (4 * u + 2 * (4 * u) * ((q * t - 4) / 8)) ≡
        phase ((q * t - 4) / 8) * X [ZMOD (X.toNat : ℤ)] at hj
    exact hj.trans (by
      rw [Int.modEq_iff_dvd]
      refine ⟨-phase ((q * t - 4) / 8), ?_⟩
      rw [Int.toNat_of_nonneg hX_pos]; ring)
  have hcongr : -(L (2 * v) + 1) ≡ n * n [ZMOD (X.toNat : ℤ)] := by
    rw [hn]
    have h := (hrot_s.sub hrot_t).sub (Int.ModEq.refl 1)
    rw [show -L (2 * v) - 0 - 1 = -(L (2 * v) + 1) by ring] at h
    exact h.symm
  have hfv_pos : 0 < fib v := fib_pos_int hv_pos
  have hf3v_pos : 0 < fib (3 * v) := fib_pos_int (by omega)
  have hfC_pos : 0 < fib C := fib_pos_int hC_pos
  have htab := fib_mod_96_table (by omega) hu_mod hw
  have hfv_mod : (fib v) % (32 * 47) = 328 ∨ (fib v) % (32 * 47) = 1223 ∨
      (fib v) % (32 * 47) = 281 ∨ (fib v) % (32 * 47) = 1176 := by
    rcases hu_mod with h32 | h64 <;> rcases hw with rfl | rfl
    · exact Or.inl (htab.1 h32 rfl).1
    · exact Or.inr (Or.inl (htab.2.1 h32 rfl).1)
    · exact Or.inr (Or.inr (Or.inl (htab.2.2.1 h64 rfl).1))
    · exact Or.inr (Or.inr (Or.inr (htab.2.2.2 h64 rfl).1))
  have hfC_mod : (fib C) % (4 * 103682) = 377 ∨ (fib C) % (4 * 103682) = 103681 ∨
      (fib C) % (4 * 103682) = 311047 ∨ (fib C) % (4 * 103682) = 414351 := by
    rcases hu_mod with h32 | h64 <;> rcases hw with rfl | rfl
    · exact Or.inl (htab.1 h32 rfl).2
    · exact Or.inr (Or.inl (htab.2.1 h32 rfl).2)
    · exact Or.inr (Or.inr (Or.inl (htab.2.2.1 h64 rfl).2))
    · exact Or.inr (Or.inr (Or.inr (htab.2.2.2 h64 rfl).2))
  have hJ_fv : jacobiSym (fib v) X.toNat =
      jacobiSym (-47) (oddPart 3 (fib v).toNat) := by
    have hndvd : (fib v).toNat % 16 ≠ 0 := by omega
    have hodd : Odd (oddPart 3 (fib v).toNat) := oddPart_odd (by omega) hndvd
    rw [flip_even_val hfv_pos hX7 3 hodd]
    have hX_mod_L8 : X ≡ 47 [ZMOD (fib v)] := by
      have h4u : 4 * u = -4 * w + 2 * (2 * v) := by dsimp [v]; ring
      rw [show X = L (4 * u) from rfl, h4u]
      have hfv_dvd : ((fib v).toNat : ℤ) ∣ fib (2 * v) := by
        have h2 := (fib_twin v v hv_even).1
        rw [← two_mul, sub_self, show fib 0 = 0 by decide, add_zero] at h2
        rw [Int.toNat_of_nonneg hfv_pos.le]
        exact ⟨L v, h2⟩
      have h1 := L_mod_F (show Even (2 * v) by exact ⟨v, by ring⟩) hfv_dvd (-4 * w)
      rw [Int.toNat_of_nonneg hfv_pos.le] at h1
      have hLw : L (-4 * w) = 47 := by rcases hw with rfl | rfl <;> decide
      rwa [hLw] at h1
    have hdvd : (oddPart 3 (fib v).toNat : ℤ) ∣ fib v := by
      rw [show fib v = ((fib v).toNat : ℤ) from (Int.toNat_of_nonneg hfv_pos.le).symm]
      exact_mod_cast oddPart_dvd 3
    have hneg_mod : -(X.toNat : ℤ) ≡ -47 [ZMOD (oddPart 3 (fib v).toNat : ℤ)] := by
      rw [Int.toNat_of_nonneg hX_pos]
      exact (hX_mod_L8.of_dvd hdvd).neg
    exact jacobiSym.mod_left' hneg_mod.eq
  have hLB_8 : L B % 8 = 7 := by
    have hB_mod : B % 24 = 4 ∨ B % 24 = 20 := by
      rcases hu_mod with h32 | h64 <;> rcases hw with rfl | rfl <;> omega
    have hF_mod : (fib B.toNat : ℤ) % 8 = (Nat.fib (B.toNat % 12) : ℤ) % 8 ∧
        (fib (B.toNat + 1 : ℕ) : ℤ) % 8 = (Nat.fib ((B.toNat + 1) % 12) : ℤ) % 8 := by
      have hp0 : Nat.fib 12 % 8 = 0 := by decide
      have hp1 : Nat.fib 13 % 8 = 1 := by decide
      exact ⟨by rw [Int.fib_natCast]; exact_mod_cast (fib_period hp0 hp1 B.toNat).symm,
        by rw [Int.fib_natCast]; exact_mod_cast (fib_period hp0 hp1 (B.toNat + 1)).symm⟩
    have hm12 : B.toNat % 12 = 4 ∨ B.toNat % 12 = 8 := by omega
    unfold L
    rw [show B = (B.toNat : ℤ) from (Int.toNat_of_nonneg hB_pos).symm,
        show (B.toNat : ℤ) + 1 = ↑(B.toNat + 1) by push_cast; rfl]
    rcases hm12 with h4 | h8
    · rw [Int.sub_emod, Int.mul_emod, hF_mod.1, hF_mod.2, h4,
          show (B.toNat + 1) % 12 = 5 by omega]; decide
    · rw [Int.sub_emod, Int.mul_emod, hF_mod.1, hF_mod.2, h8,
          show (B.toNat + 1) % 12 = 9 by omega]; decide
  have hLB_pos : 0 ≤ L B := Lpos hB_pos
  have hLB7 : (L B).toNat % 8 = 7 := by omega
  have hJ_f3v : jacobiSym (fib (3 * v)) X.toNat =
      jacobiSym (-103682) (fib C).toNat := by
    have h4u : 4 * u = -B + 2 * (3 * v) := by dsimp [B, v]; ring
    have hX_mod_LB : X ≡ L B [ZMOD (fib (3 * v))] := by
      rw [show X = L (4 * u) from rfl, h4u]
      have h3v_even : Even (3 * v) := hv_even.mul_left 3
      have hf3v_dvd : ((fib (3 * v)).toNat : ℤ) ∣ fib (3 * v) :=
        ⟨1, by rw [mul_one, Int.toNat_of_nonneg hf3v_pos.le]⟩
      have h1 := L_mod_F h3v_even hf3v_dvd (-B)
      rw [Int.toNat_of_nonneg hf3v_pos.le] at h1
      rwa [Lneg B hB_even] at h1
    have hLB_odd : (L B).toNat % 2 = 1 := by omega
    have h_step1 : jacobiSym (fib (3 * v)) X.toNat = jacobiSym (fib (3 * v)) (L B).toNat := by
      have ex_odd (n : ℕ) (hn : n ≠ 0) : ∃ r m : ℕ, Odd m ∧ n = 2 ^ r * m := by
        induction n using Nat.strong_induction_on with
        | h n ih =>
          by_cases h2 : n % 2 = 0
          · obtain ⟨r, m, hm, he⟩ := ih (n / 2) (by omega) (by omega)
            exact ⟨r + 1, m, hm, by calc n = 2 * (n / 2) := by omega
              _ = 2 * (2 ^ r * m) := by rw [he]
              _ = 2 ^ (r + 1) * m := by rw [pow_succ]; ring⟩
          · exact ⟨0, n, Nat.odd_iff.mpr (by omega), by simp⟩
      obtain ⟨r, m, hm_odd, hm_eq⟩ := ex_odd (fib (3 * v)).toNat (by omega)
      have hcast : fib (3 * v) = (2 : ℤ) ^ r * (m : ℤ) := by
        calc fib (3 * v) = ((fib (3 * v)).toNat : ℤ) := (Int.toNat_of_nonneg hf3v_pos.le).symm
          _ = ((2 ^ r * m : ℕ) : ℤ) := by rw [← hm_eq]
          _ = (2 : ℤ) ^ r * (m : ℤ) := by push_cast; rfl
      rw [hcast, drop_pow_two _ r hX7, drop_pow_two _ r hLB7]
      rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hm_odd) (by omega : X.toNat % 2 = 1),
          show (if m % 4 = 3 ∧ X.toNat % 4 = 3 then -jacobiSym (X.toNat : ℤ) m
                else jacobiSym (X.toNat : ℤ) m) = jacobiSym (-(X.toNat : ℤ)) m by
            rw [negsym (X.toNat : ℤ) hm_odd]
            simp only [show X.toNat % 4 = 3 by omega, and_true]]
      have hdvd : (m : ℤ) ∣ fib (3 * v) := by rw [hcast]; exact dvd_mul_left _ _
      have hmod : -(X.toNat : ℤ) ≡ -(L B) [ZMOD (m : ℤ)] := by
        rw [Int.toNat_of_nonneg hX_pos]; exact (hX_mod_LB.of_dvd hdvd).neg
      rw [jacobiSym.mod_left' hmod.eq,
          show -(L B) = -((L B).toNat : ℤ) by rw [Int.toNat_of_nonneg hLB_pos],
          negsym _ hm_odd,
          ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hm_odd) hLB_odd]
      simp only [show (L B).toNat % 4 = 3 by omega, and_true]
    have hf3v_mod_fC : fib (3 * v) ≡ fib C [ZMOD (L B)] := by
      have h3v : 3 * v = -C + 2 * B := by dsimp [C, B, v]; ring
      rw [h3v]
      have hLB_dvd : ((L B).toNat : ℤ) ∣ L B :=
        ⟨1, by rw [mul_one, Int.toNat_of_nonneg hLB_pos]⟩
      have h1 := fib_jump_L hB_even hLB_dvd (-C)
      rw [Int.toNat_of_nonneg hLB_pos] at h1
      have hC_even : Even C := by
        rcases hv_even with ⟨r, hr⟩
        exact ⟨r + 4 * w, by dsimp [C, v]; omega⟩
      rwa [Int.fib_neg C, if_pos hC_even, neg_neg] at h1
    have h_step2 : jacobiSym (fib (3 * v)) (L B).toNat = jacobiSym (fib C) (L B).toNat := by
      have hmod : fib (3 * v) ≡ fib C [ZMOD ((L B).toNat : ℤ)] := by
        rwa [Int.toNat_of_nonneg hLB_pos]
      exact jacobiSym.mod_left' hmod.eq
    have hC_odd : (fib C).toNat % 2 = 1 := by omega
    have h_step3 : jacobiSym (fib C) (L B).toNat = jacobiSym (-103682) (fib C).toNat := by
      rw [show fib C = ((fib C).toNat : ℤ) from (Int.toNat_of_nonneg hfC_pos.le).symm,
          ← jacobiSym.quadratic_reciprocity_if (by omega : (fib C).toNat % 2 = 1) hLB_odd,
          show (if (fib C).toNat % 4 = 3 ∧ (L B).toNat % 4 = 3 then -jacobiSym (L B).toNat (fib C).toNat
                else jacobiSym (L B).toNat (fib C).toNat) = jacobiSym (-(L B)) (fib C).toNat by
            rw [show L B = ((L B).toNat : ℤ) from (Int.toNat_of_nonneg hLB_pos).symm,
                negsym _ (Nat.odd_iff.mpr hC_odd)]
            simp only [Int.toNat_natCast, show (L B).toNat % 4 = 3 by omega, and_true]]
      have hB_eq : B = -12 * w + 2 * C := by dsimp [B, C, v]; ring
      have hLB_mod : L B ≡ 103682 [ZMOD (fib C)] := by
        rw [show L B = L (-12 * w + 2 * C) by rw [hB_eq]]
        have hC_even : Even C := by
          rcases hv_even with ⟨r, hr⟩
          exact ⟨r + 4 * w, by dsimp [C, v]; omega⟩
        have hfC_dvd : ((fib C).toNat : ℤ) ∣ fib C :=
          ⟨1, by rw [mul_one, Int.toNat_of_nonneg hfC_pos.le]⟩
        have h1 := L_mod_F hC_even hfC_dvd (-12 * w)
        rw [Int.toNat_of_nonneg hfC_pos.le] at h1
        have hL24 : L (-12 * w) = 103682 := by
          rcases hw with rfl | rfl
          · rw [show (-12 : ℤ) * -2 = ↑(24 : ℕ) by decide, ← fastLNat_eq]; decide +kernel
          · rw [show (-12 : ℤ) * 2 = -↑(24 : ℕ) by decide, Lneg _ (by decide), ← fastLNat_eq]; decide +kernel
        rwa [hL24] at h1
      have hmod : -(L B) ≡ -103682 [ZMOD ((fib C).toNat : ℤ)] := by
        rw [Int.toNat_of_nonneg hfC_pos.le]; exact hLB_mod.neg
      exact jacobiSym.mod_left' hmod.eq
    rw [h_step1, h_step2, h_step3]
  have hsame : jacobiSym (fib v) X.toNat = jacobiSym (fib (3 * v)) X.toNat ∧
      jacobiSym (fib v) X.toNat ≠ 0 := by
    rw [hJ_fv, hJ_f3v]
    have hfv_sym_eq : jacobiSym (-47) (oddPart 3 (fib v).toNat) =
        jacobiSym (-47) (oddPart 3 ((fib v) % (32 * 47)).toNat) := by
      have hodd1 : Odd (oddPart 3 (fib v).toNat) := oddPart_odd (by omega) (by omega)
      have hodd2 : Odd (oddPart 3 ((fib v) % (32 * 47)).toNat) := oddPart_odd (by omega) (by omega)
      rw [jacobiSym.mod_right (-47) hodd1, jacobiSym.mod_right (-47) hodd2]
      have hdiv_mod : oddPart 3 (fib v).toNat % (4 * 47) = oddPart 3 ((fib v) % (32 * 47)).toNat % (4 * 47) := by
        have hnat : ((fib v) % (32 * 47)).toNat = (fib v).toNat % (32 * 47) := by omega
        rw [hnat]
        rcases hfv_mod with h | h | h | h
        · have hr : (fib v).toNat % (32 * 47) = 328 := by omega
          rw [hr]
          have h0 : (fib v).toNat ≠ 0 := by omega
          have he1 : (fib v).toNat % 2 = 0 := by omega
          have he2 : (fib v).toNat / 2 % 2 = 0 := by omega
          have he3 : (fib v).toNat / 2 / 2 % 2 = 0 := by omega
          have hne1 : (fib v).toNat / 2 ≠ 0 := by omega
          have hne2 : (fib v).toNat / 2 / 2 ≠ 0 := by omega
          simp only [oddPart, h0, he1, hne1, he2, hne2, he3, ↓reduceIte]
          change (fib v).toNat / 2 / 2 / 2 % (4 * 47) = 41 % (4 * 47)
          omega
        · have hr : (fib v).toNat % (32 * 47) = 1223 := by omega
          rw [hr]
          have h0 : (fib v).toNat ≠ 0 := by omega
          have ho1 : (fib v).toNat % 2 ≠ 0 := by omega
          unfold oddPart
          rw [if_neg h0, if_neg ho1]
          change (fib v).toNat % (4 * 47) = 1223 % (4 * 47)
          omega
        · have hr : (fib v).toNat % (32 * 47) = 281 := by omega
          rw [hr]
          have h0 : (fib v).toNat ≠ 0 := by omega
          have ho1 : (fib v).toNat % 2 ≠ 0 := by omega
          unfold oddPart
          rw [if_neg h0, if_neg ho1]
          change (fib v).toNat % (4 * 47) = 281 % (4 * 47)
          omega
        · have hr : (fib v).toNat % (32 * 47) = 1176 := by omega
          rw [hr]
          have h0 : (fib v).toNat ≠ 0 := by omega
          have he1 : (fib v).toNat % 2 = 0 := by omega
          have he2 : (fib v).toNat / 2 % 2 = 0 := by omega
          have he3 : (fib v).toNat / 2 / 2 % 2 = 0 := by omega
          have hne1 : (fib v).toNat / 2 ≠ 0 := by omega
          have hne2 : (fib v).toNat / 2 / 2 ≠ 0 := by omega
          simp only [oddPart, h0, he1, hne1, he2, hne2, he3, ↓reduceIte]
          change (fib v).toNat / 2 / 2 / 2 % (4 * 47) = 147 % (4 * 47)
          omega
      exact congrArg (jacobiSym (-47)) hdiv_mod
    have hfC_sym_eq : jacobiSym (-103682) (fib C).toNat =
        jacobiSym (-103682) ((fib C) % (4 * 103682)).toNat := by
      have hC_nat : ((fib C) % (4 * 103682)).toNat = (fib C).toNat % (4 * 103682) := by
        have h1 := Int.natCast_emod (fib C).toNat (4 * 103682)
        rw [Int.toNat_of_nonneg hfC_pos.le] at h1
        rw [show (4 * 103682 : ℤ) = ↑(4 * 103682 : ℕ) from rfl, ← h1, Int.toNat_natCast]
      rw [jacobiSym.mod_right (-103682) (Nat.odd_iff.mpr (by omega)), hC_nat,
          jacobiSym.mod_right (-103682) (Nat.odd_iff.mpr (by
            have : (fib C).toNat % (4 * (-103682 : ℤ).natAbs) % 2 = (fib C).toNat % 2 := Nat.mod_mod_of_dvd _ (by decide)
            rw [this]; rcases hfC_mod with h | h | h | h <;> omega))]
      congr 1; norm_num
    rw [hfv_sym_eq, hfC_sym_eq]
    rcases hu_mod with h32 | h64 <;> rcases hw with rfl | rfl
    · rw [(htab.1 h32 rfl).1, (htab.1 h32 rfl).2]
      rw [show oddPart 3 (Int.toNat 328) = 41 by decide,
          show jacobiSym (-47) 41 = -1 by
            rw [jacobiSym.mod_left, show (-47 : ℤ) % (41 : ℕ) = ((35 : ℕ) : ℤ) by decide,
                js_ok 40 35 41 (by decide) (by decide)]; decide +kernel,
          show jacobiSym (-103682) (Int.toNat 377) = -1 by
            rw [jacobiSym.mod_left, show (-103682 : ℤ) % (Int.toNat 377 : ℕ) = ((370 : ℕ) : ℤ) by decide,
                js_ok 40 370 (Int.toNat 377) (by decide) (by decide)]; decide +kernel]
      exact ⟨rfl, by decide⟩
    · rw [(htab.2.1 h32 rfl).1, (htab.2.1 h32 rfl).2]
      rw [show oddPart 3 (Int.toNat 1223) = 1223 by decide,
          show jacobiSym (-47) 1223 = 1 by
            rw [jacobiSym.mod_left, show (-47 : ℤ) % (1223 : ℕ) = ((1176 : ℕ) : ℤ) by decide,
                js_ok 40 1176 1223 (by decide) (by decide)]; decide +kernel,
          show jacobiSym (-103682) (Int.toNat 103681) = 1 by
            rw [jacobiSym.mod_left, show (-103682 : ℤ) % (Int.toNat 103681 : ℕ) = ((103680 : ℕ) : ℤ) by decide,
                js_ok 40 103680 (Int.toNat 103681) (by decide) (by decide)]; decide +kernel]
      exact ⟨rfl, by decide⟩
    · rw [(htab.2.2.1 h64 rfl).1, (htab.2.2.1 h64 rfl).2]
      rw [show oddPart 3 (Int.toNat 281) = 281 by decide,
          show jacobiSym (-47) 281 = -1 by
            rw [jacobiSym.mod_left, show (-47 : ℤ) % (281 : ℕ) = ((234 : ℕ) : ℤ) by decide,
                js_ok 40 234 281 (by decide) (by decide)]; decide +kernel,
          show jacobiSym (-103682) (Int.toNat 311047) = -1 by
            rw [jacobiSym.mod_left, show (-103682 : ℤ) % (Int.toNat 311047 : ℕ) = ((207365 : ℕ) : ℤ) by decide,
                js_ok 40 207365 (Int.toNat 311047) (by decide) (by decide)]; decide +kernel]
      exact ⟨rfl, by decide⟩
    · rw [(htab.2.2.2 h64 rfl).1, (htab.2.2.2 h64 rfl).2]
      rw [show oddPart 3 (Int.toNat 1176) = 147 by decide,
          show jacobiSym (-47) 147 = 1 by
            rw [jacobiSym.mod_left, show (-47 : ℤ) % (147 : ℕ) = ((100 : ℕ) : ℤ) by decide,
                js_ok 40 100 147 (by decide) (by decide)]; decide +kernel,
          show jacobiSym (-103682) (Int.toNat 414351) = 1 by
            rw [jacobiSym.mod_left, show (-103682 : ℤ) % (Int.toNat 414351 : ℕ) = ((310669 : ℕ) : ℤ) by decide,
                js_ok 40 310669 (Int.toNat 414351) (by decide) (by decide)]; decide +kernel]
      exact ⟨rfl, by decide⟩
  -- Multiplicativity: fib(3v) = fib(v) * (L(2v) + 1)
  have htrip := fib_triple v hv_even
  have hmult : jacobiSym (fib (3 * v)) X.toNat =
      jacobiSym (fib v) X.toNat * jacobiSym (L (2 * v) + 1) X.toNat := by
    rw [htrip, jacobiSym.mul_left]
  have hJ_q : jacobiSym (L (2 * v) + 1) X.toNat = 1 := by
    have h1 : jacobiSym (fib v) X.toNat * jacobiSym (L (2 * v) + 1) X.toNat =
        jacobiSym (fib v) X.toNat := by
      rw [← hmult, hsame.1]
    exact mul_left_cancel₀ hsame.2 (by rw [mul_one]; exact h1)
  have hJ_neg : jacobiSym (-(L (2 * v) + 1)) X.toNat = -1 := by
    rw [negsym _ (Nat.odd_iff.mpr (by omega)), if_pos (by omega), hJ_q]
  exact square_sym hcongr hJ_neg

/-! ## Descent for the even-even branch -/

private theorem descent_ee {n J K : ℤ} (hJ0 : J ≠ 2) (hK0 : K ≠ 2)
    (hJ : J ≡ 2 [ZMOD 420]) (hK : K ≡ 2 [ZMOD 420]) (hJK : J ≡ K [ZMOD 840])
    (hn : n * n = L (J + K) - L (J - K) - 1) : False := by
  let x := J - 2
  let y := K - 2
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hxd : (420 : ℤ) ∣ x := Int.modEq_iff_dvd.mp hJ.symm
  have hyd : (420 : ℤ) ∣ y := Int.modEq_iff_dvd.mp hK.symm
  obtain ⟨h0, hh0⟩ := hxd
  obtain ⟨g0, hg0⟩ := hyd
  have hpar : h0 % 2 = g0 % 2 := by
    have : (840 : ℤ) ∣ y - x := by
      have h := Int.modEq_iff_dvd.mp hJK
      simpa [x, y] using h
    omega
  -- Pull out the largest common power of 2 from h0 and g0
  have extract' (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) :
      ∃ e : ℕ, ∃ h g : ℤ, u = 2 ^ e * h ∧ v = 2 ^ e * g ∧ (h % 2 = 1 ∨ g % 2 = 1) := by
    have go (m : ℕ) (u v : ℤ) (hm : u.natAbs = m) (hu : u ≠ 0) (hv : v ≠ 0) :
        ∃ e : ℕ, ∃ h g : ℤ, u = 2 ^ e * h ∧ v = 2 ^ e * g ∧ (h % 2 = 1 ∨ g % 2 = 1) := by
      induction m using Nat.strong_induction_on generalizing u v with
      | h m ih =>
        by_cases h1 : u % 2 = 0 ∧ v % 2 = 0
        · obtain ⟨u', hu'⟩ := Int.dvd_of_emod_eq_zero h1.1
          obtain ⟨v', hv'⟩ := Int.dvd_of_emod_eq_zero h1.2
          obtain ⟨e, h, g, he1, he2, hodd⟩ := ih u'.natAbs (by omega) u' v' rfl (by omega) (by omega)
          exact ⟨e + 1, h, g, by rw [hu', he1, pow_succ]; ring,
            by rw [hv', he2, pow_succ]; ring, hodd⟩
        · exact ⟨0, u, v, by simp, by simp, by omega⟩
    exact go u.natAbs u v rfl hu hv
  obtain ⟨e, h, g, hh, hg, hodd⟩ := extract' h0 g0 (by omega) (by omega)
  let a := e + 2
  have ha2 : 2 ≤ a := by omega
  have hJK_eq : J + K = 4 + 2 ^ a * 105 * (h + g) ∧ J - K = 2 ^ a * 105 * (h - g) := by
    have hx' : x = 2 ^ a * 105 * h := by
      dsimp [a]; rw [hh0, hh, pow_add]; ring
    have hy' : y = 2 ^ a * 105 * g := by
      dsimp [a]; rw [hg0, hg, pow_add]; ring
    dsimp only [x, y] at hx' hy'
    constructor <;> linarith
  rw [hJK_eq.1, hJK_eq.2] at hn
  by_cases heq : h % 2 = g % 2
  · have hh1 : h % 2 = 1 := by omega
    have hg1 : g % 2 = 1 := by omega
    by_cases ha5 : 5 ≤ a
    · let s := h + g
      let t := h - g
      have hst : (s + t) % 4 = 2 := by dsimp [s, t]; omega
      have hs2 : s % 2 = 0 := by dsimp [s]; omega
      have ht2 : t % 2 = 0 := by dsimp [t]; omega
      have hs4 : s % 4 = 0 ∨ s % 4 = 2 := by omega
      rcases hs4 with hs0 | hs2'
      · have ht4 : t % 4 = 2 := by omega
        have hs8 : s % 8 = 0 ∨ s % 8 = 4 := by omega
        rcases hs8 with hs80 | hs84
        · exact case2_ee ha5 hs80 ht4 hn
        · exact case1_ee ha5 hs84 ht4 hn
      · have ht4 : t % 4 = 0 := by omega
        have ht8 : t % 8 = 0 ∨ t % 8 = 4 := by omega
        rcases ht8 with ht80 | ht84
        · exact case3_ee ha5 hs2' ht80 hn
        · exact case4_ee ha5 hs2' ht84 hn
    · have ha_small : a = 2 ∨ a = 3 ∨ a = 4 := by omega
      exact small_ee ha_small hh1 hg1 hn
  · -- Unequal valuations: since h0 % 2 = g0 % 2, we must have e ≥ 1, hence a ≥ 3!
    have he1 : 1 ≤ e := by
      by_contra h0e
      have : e = 0 := by omega
      rw [this] at hh hg
      simp at hh hg
      omega
    have ha3 : 3 ≤ a := by omega
    have hpar' : (h % 2 = 1 ∧ g % 2 = 0) ∨ (h % 2 = 0 ∧ g % 2 = 1) := by omega
    exact unequal_ee ha3 hpar' hn

private theorem centres_ee {j k : ℕ} (hv : goodEE j k = true) :
    ∃ J K : ℤ, ((J = j ∧ K = k) ∨ (J = -(j : ℤ) ∧ K = -(k : ℤ))) ∧
      J ≡ 2 [ZMOD 420] ∧ K ≡ 2 [ZMOD 420] ∧ J ≡ K [ZMOD 840] := by
  unfold goodEE at hv
  have ⟨hjk, h2⟩ := of_decide_eq_true hv
  rcases h2 with h2 | h418
  · refine ⟨j, k, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · rw [Int.modEq_iff_dvd]; omega
    · rw [Int.modEq_iff_dvd]; omega
    · rw [Int.modEq_iff_dvd]; omega
  · refine ⟨-(j : ℤ), -(k : ℤ), Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · rw [Int.modEq_iff_dvd]; omega
    · rw [Int.modEq_iff_dvd]; omega
    · rw [Int.modEq_iff_dvd]; omega

private theorem even_even_false {n j k : ℕ} (hj : 5 < Nat.fib j) (hk : Nat.fib j < Nat.fib k)
    (he : j % 2 = 0) (ke : k % 2 = 0) (hn : n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k) : False := by
  have hj2 : 2 < j := by
    by_contra! h
    have hf := Nat.fib_mono h
    have : Nat.fib 2 = 1 := by decide
    omega
  have hk2 : 2 < k := by
    by_contra! h
    have hf := Nat.fib_mono h
    have : Nat.fib 2 = 1 := by decide
    omega
  obtain ⟨J, K, hJKsign, hJ, hK, hJK⟩ := centres_ee (base_filter_ee he ke hn)
  have hfJK : fib J * fib K = (Nat.fib j : ℤ) * (Nat.fib k : ℤ) := by
    rcases hJKsign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Int.fib_natCast, Int.fib_natCast]
    · rw [Int.fib_neg, Int.fib_neg,
          if_pos (by rw [Int.even_iff]; omega), if_pos (by rw [Int.even_iff]; omega),
          Int.fib_natCast, Int.fib_natCast, neg_mul_neg]
  have hKeven : Even K := by
    rcases hJKsign with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rw [Int.even_iff] <;> omega
  have ht := (twin J K hKeven).2
  rw [show 5 * fib J * fib K = 5 * (fib J * fib K) by ring, hfJK, ← mul_assoc] at ht
  have hcast : (n : ℤ) ^ 2 + 1 = 5 * (Nat.fib j : ℤ) * (Nat.fib k : ℤ) := by exact_mod_cast hn
  have hn_eq : (n : ℤ) * n = L (J + K) - L (J - K) - 1 := by
    rw [ht, ← hcast, pow_two]; omega
  have hJ2 : J ≠ 2 := by rcases hJKsign with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hK2 : K ≠ 2 := by rcases hJKsign with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  exact descent_ee hJ2 hK2 hJ hK hJK hn_eq

/-- Odd-odd triples with smallest factor 5, `j ≡ 1 (mod 4)`, and `3 * j < k`. -/
def H1 : Prop :=
  ∀ n j k : ℕ, 0 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → j % 4 = 1 → k % 2 = 1 → 3 * j < k →
    n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

/-- Odd-odd triples with smallest factor 5, `j ≡ 3 (mod 4)`, and `3 * j < k`. -/
def H2 : Prop :=
  ∀ n j k : ℕ, 0 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → j % 4 = 3 → k % 2 = 1 → 3 * j < k →
    n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

theorem main : H1 → H2 → OMA.R_oeis_a245688_R3.H3 := by
  intro h1 h2 n j k hn hj hk hprod hgap h3j h99 h15075
  by_cases he : j % 2 = 0
  · exact (even_even_false hj hk he (by omega) hprod).elim
  · have hj4 : j % 4 = 1 ∨ j % 4 = 3 := by omega
    have hk1 : k % 2 = 1 := by omega
    rcases hj4 with h | h
    · exact h1 n j k hn hj hk hprod h hk1 h3j h99 h15075
    · exact h2 n j k hn hj hk hprod h hk1 h3j h99 h15075

end OMA.R_oeis_a245688_R3_H3_R1
