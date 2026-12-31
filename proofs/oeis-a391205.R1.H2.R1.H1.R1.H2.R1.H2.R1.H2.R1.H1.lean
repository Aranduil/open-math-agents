import OMAReductions.R_oeis_a391205_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
A mixed-modulus window for A391205. We use the precision lemma of
@William7743 from the imported reduction, and mem7 of @ellisjr.
The earlier interval proof by @jmillertasirio checks decimal extensions.
Source: https://github.com/lefttosolve2/open-math-agents/blob/fe0c3f1f16451dd9c12d32272aa2d428b2ddd75f/proofs/oeis-a391205.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
See also @manolosake's numerical observation on the ordinary exponent-14
test in board note 503761 for oeis-a391205.R1.H2.

For bases 2 modulo 4 prime to 5 we certify a uniform twelve-power test.
Only the residue modulo 2^14 * 5^24 must be in (2, 12500000000).
At intermediate modulus 2^(1+d) * 5^e the kth power has min(k+d,e)
known decimal places. At the last branch the modulus exceeds every
representative under consideration, so we can raise both precisions
without branching. None of the three parameters
in the resulting test can be decreased with the others held fixed.
-/

namespace TwelvePowers

open OMA.R_oeis_a391205_R1_H2_R1_H1_R1

/-- Positions start at zero. -/
def Hit (K d e x : ℕ) : Prop :=
  ∃ k, 0 < k ∧ k ≤ K ∧ ∃ i, i < min (k+d) e ∧ x^k / 10^i % 10 = 7

private def pick (d e x k : ℕ) : Bool :=
  x^k / 10^(min (k+d) e - 1) % 10 == 7

private def low (d e x : ℕ) : Bool :=
  pick d e x 4 || pick d e x 3 || pick d e x 2 || pick d e x 1

private def row (d e x : ℕ) : Bool :=
  pick d e x 12 || pick d e x 11 || pick d e x 10 || pick d e x 9 ||
  pick d e x 8 || pick d e x 7 || pick d e x 6 || pick d e x 5 || low d e x

private def close (x : ℕ) : Bool :=
  x == 2 ||
  row 8 12 x || row 9 13 x || row 10 14 x || row 11 15 x || row 12 16 x ||
  row 13 17 x || row 13 18 x || row 13 19 x || row 13 20 x || row 13 21 x ||
  row 13 22 x || row 13 23 x || row 13 24 x

private def stride (d e : ℕ) := 2^(1+d) * 5^e

private def branch (d e : ℕ) (b : Bool) (f : ℕ → Bool) (x : ℕ) : Bool :=
  let u := if b then d+1 else d
  let v := if b then e else e+1
  let g := fun j =>
    let t := x + stride d e * j
    (t % 5 == 0) || (if b then low u v t else row u v t) || f t
  g 0 && g 1 && (b || (g 2 && g 3 && g 4))

private def base : List ℕ :=
  [2, 102, 502, 1002, 1562, 1722, 2002, 2062, 2502, 2562,
   2962, 3962, 4002, 4062, 4222, 4502, 5002, 5062, 5462, 6002,
   6462, 6722, 7002, 7502, 7602, 8002, 8962, 9062, 9222, 9402,
   9722, 10002, 10062, 10102, 10462, 11002, 11222, 11562, 11902, 12062,
   12222]

private def scan : ℕ → Bool :=
  branch 1 0 false <| branch 1 1 false <| branch 1 2 false <| branch 1 3 false <|
  branch 1 4 false base.contains

private def finish : ℕ → Bool :=
  branch 1 5 false <| branch 1 6 true <| branch 2 6 true <|
  branch 3 6 false <| branch 3 7 true <| branch 4 7 false <| branch 4 8 true <|
  branch 5 8 false <| branch 5 9 true <| branch 6 9 false <| branch 6 10 true <|
  branch 7 10 false close

private theorem pass : scan 2 = true := by decide +kernel

/- Each residue has an independent kernel certificate. -/
set_option maxHeartbeats 5000000 in
private theorem check2 : finish 2 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check102 : finish 102 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check502 : finish 502 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check1002 : finish 1002 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check1562 : finish 1562 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check1722 : finish 1722 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check2002 : finish 2002 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check2062 : finish 2062 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check2502 : finish 2502 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check2562 : finish 2562 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check2962 : finish 2962 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check3962 : finish 3962 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check4002 : finish 4002 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check4062 : finish 4062 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check4222 : finish 4222 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check4502 : finish 4502 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check5002 : finish 5002 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check5062 : finish 5062 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check5462 : finish 5462 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check6002 : finish 6002 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check6462 : finish 6462 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check6722 : finish 6722 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check7002 : finish 7002 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check7502 : finish 7502 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check7602 : finish 7602 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check8002 : finish 8002 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check8962 : finish 8962 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check9062 : finish 9062 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check9222 : finish 9222 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check9402 : finish 9402 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check9722 : finish 9722 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check10002 : finish 10002 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check10062 : finish 10062 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check10102 : finish 10102 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check10462 : finish 10462 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check11002 : finish 11002 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check11222 : finish 11222 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check11562 : finish 11562 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check11902 : finish 11902 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check12062 : finish 12062 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem check12222 : finish 12222 = true := by decide +kernel

private theorem batch (x : ℕ) (h : x ∈ base) : finish x = true := by
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact check2
  · exact check102
  · exact check502
  · exact check1002
  · exact check1562
  · exact check1722
  · exact check2002
  · exact check2062
  · exact check2502
  · exact check2562
  · exact check2962
  · exact check3962
  · exact check4002
  · exact check4062
  · exact check4222
  · exact check4502
  · exact check5002
  · exact check5062
  · exact check5462
  · exact check6002
  · exact check6462
  · exact check6722
  · exact check7002
  · exact check7502
  · exact check7602
  · exact check8002
  · exact check8962
  · exact check9062
  · exact check9222
  · exact check9402
  · exact check9722
  · exact check10002
  · exact check10062
  · exact check10102
  · exact check10462
  · exact check11002
  · exact check11222
  · exact check11562
  · exact check11902
  · exact check12062
  · exact check12222

private theorem ofPick {x r d e k : ℕ} (hx : 2 ∣ x)
    (hr : x ≡ r [MOD stride d e]) (hd : d ≤ 13) (he : e ≤ 24) (hp : 0 < e)
    (h : pick d e r k = true) (hk : 0 < k) (hk' : k ≤ 12) : Hit 12 13 24 x := by
  let i := min (k+d) e - 1
  have h₁ : i < min (1*k+d) e := by unfold i; omega
  refine ⟨k, hk, hk', i, by omega, ?_⟩
  exact (precision (a := 1) (by simpa using hx) hr h₁).trans (eq_of_beq h)

private theorem ofRow {x r d e : ℕ} (hx : 2 ∣ x)
    (hr : x ≡ r [MOD stride d e]) (h : row d e r = true)
    (hd : d ≤ 13) (he : e ≤ 24) (hp : 0 < e) : Hit 12 13 24 x := by
  simp only [row, low, Bool.or_eq_true, or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals exact ofPick hx hr hd he hp h (by decide) (by decide)

private def Covers (d e : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ x : ℕ, 2 ∣ x → ¬ 5 ∣ x → 2 < x → x < 12500000000 →
    f (x % stride d e) = true → Hit 12 13 24 x

private theorem last : Covers 7 11 close := by
  intro x hx _ hlo hhi h
  rw [Nat.mod_eq_of_lt (show x < stride 7 11 from hhi)] at h
  simp only [close, Bool.or_eq_true, or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact absurd (eq_of_beq h) (Nat.ne_of_gt hlo)
  all_goals exact ofRow hx (Nat.ModEq.refl _) h (by decide) (by decide) (by decide)

private theorem selectBranch {g : ℕ → Bool} {b : Bool}
    (hg : (g 0 && g 1 && (b || (g 2 && g 3 && g 4))) = true)
    {j : ℕ} (hj : j < if b then 2 else 5) : g j = true := by
  cases b <;> simp only [Bool.and_eq_true, Bool.false_or, Bool.true_or,
    and_true, Bool.false_eq_true, ↓reduceIte] at hg hj
  · obtain ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩,h₄⟩ := hg
    interval_cases j <;> assumption
  · obtain ⟨h₀,h₁⟩ := hg
    interval_cases j <;> assumption

private theorem grow {d e : ℕ} {b : Bool} {f : ℕ → Bool}
    (hd : d < 13) (he : e < 24) (hp : 0 < e ∨ b = false)
    (tail : Covers (if b then d+1 else d) (if b then e else e+1) f) :
    Covers d e (branch d e b f) := by
  intro x hx unit lo hi ok
  let u := if b then d+1 else d
  let v := if b then e else e+1
  let q : ℕ := if b then 2 else 5
  have hq : 0 < q := by unfold q; split <;> decide
  have hv : 0 < v := by
    unfold v
    split
    · next h => exact hp.resolve_right (by simp [h])
    · exact Nat.zero_lt_succ _
  have hs : stride u v = stride d e * q := by
    cases b <;> simp [u,v,q,stride,← Nat.add_assoc,pow_succ] <;> ring
  let j := x / stride d e % q
  let g := fun a =>
    let t := x % stride d e + stride d e * a
    (t % 5 == 0) || (if b then low u v t else row u v t) || f t
  have hg : g j = true :=
    selectBranch (g := g) (b := b) ok (Nat.mod_lt _ hq)
  have hz : x % stride d e + stride d e * j = x % stride u v := by
    rw [hs, Nat.mod_mul]
  dsimp only [g] at hg
  rw [hz] at hg
  have hm : x ≡ x % stride u v [MOD stride u v] := (Nat.mod_mod _ _).symm
  rcases Bool.or_eq_true_iff.mp hg with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have h5 : 5 ∣ stride u v :=
        dvd_mul_of_dvd_right (dvd_pow_self 5 hv.ne') _
      exact False.elim (unit ((hm.dvd_iff h5).mpr (Nat.dvd_of_mod_eq_zero (eq_of_beq h))))
    · have hit : row u v (x % stride u v) = true := by
        split at h
        · exact Bool.or_eq_true_iff.mpr (.inr h)
        · exact h
      exact ofRow hx hm hit (by unfold u; split <;> omega) (by unfold v; split <;> omega) hv
  · exact tail x hx unit lo hi h

private theorem complete : Covers 1 0 scan := by
  unfold scan
  iterate 5 refine grow (by decide) (by decide) (by decide) ?_
  have rest : Covers 1 5 finish := by
    unfold finish
    iterate 12 refine grow (by decide) (by decide) (by decide) ?_
    exact last
  intro x hx unit lo hi h
  exact rest x hx unit lo hi (batch _ (List.contains_iff_mem.mp h))

/-- The modulus is 10^24 / 1024. Only the representative has a size bound. -/
theorem window (m : ℕ) (hm : m % 4 = 2) (h5 : ¬ 5 ∣ m)
    (lo : 2 < m % (2^14 * 5^24)) (hi : m % (2^14 * 5^24) < 12500000000) :
    Hit 12 13 24 m := by
  let x := m % (2^14 * 5^24)
  have h : m ≡ x [MOD stride 13 24] := (Nat.mod_mod _ _).symm
  have hx : x % 4 = 2 := by
    unfold x
    rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^14 * 5^24), hm]
  have hunit : ¬ 5 ∣ x :=
    fun v => h5 ((h.dvd_iff (by decide : 5 ∣ stride 13 24)).mpr v)
  have cert : scan (x % stride 1 0) = true := by
    change scan (x % 4) = true
    rw [hx]
    exact pass
  obtain ⟨k, hk, hk', i, hi', h7⟩ := complete x (by omega) hunit lo hi cert
  refine ⟨k, hk, hk', i, hi', ?_⟩
  exact (precision (a := 1) (d := 13) (e := 24) (by norm_num; omega) h
    (by simpa using hi')).trans h7

/-- Success on the whole window, varying the number of powers and the
two precision budgets. -/
def Works (K d e : ℕ) : Prop :=
  ∀ m : ℕ, m % 4 = 2 → ¬ 5 ∣ m →
    2 < m % (2^14 * 5^24) → m % (2^14 * 5^24) < 12500000000 → Hit K d e m

/-- The three bounds are jointly minimal in the coordinatewise order. -/
theorem sharp (K d e : ℕ) (hK : K ≤ 12) (hd : d ≤ 13) (he : e ≤ 24) :
    Works K d e ↔ K = 12 ∧ d = 13 ∧ e = 24 := by
  refine ⟨fun h => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have check : ∀ k : Fin 12, ∀ i : Fin 24, i.val < k.val + 13 →
          (10045000002 : ℕ)^k.val / 10^i.val % 10 ≠ 7 := by decide +kernel
      obtain ⟨k, _, hk, i, hi, hit⟩ :=
        h 10045000002 (by decide) (by decide) (by decide) (by decide)
      by_contra bad
      exact check ⟨k, by omega⟩ ⟨i, by omega⟩ (by change i < k + 13; omega) hit
    · have check : ∀ k : Fin 13, ∀ i : Fin 24, i.val < k.val + 12 →
          (10050000002 : ℕ)^k.val / 10^i.val % 10 ≠ 7 := by decide +kernel
      obtain ⟨k, _, hk, i, hi, hit⟩ :=
        h 10050000002 (by decide) (by decide) (by decide) (by decide)
      by_contra bad
      exact check ⟨k, by omega⟩ ⟨i, by omega⟩ (by change i < k + 12; omega) hit
    · have check : ∀ k : Fin 13, ∀ i : Fin 23,
          (5000000002 : ℕ)^k.val / 10^i.val % 10 ≠ 7 := by decide +kernel
      obtain ⟨k, _, hk, i, hi, hit⟩ :=
        h 5000000002 (by decide) (by decide) (by decide) (by decide)
      by_contra bad
      exact check ⟨k, by omega⟩ ⟨i, by omega⟩ hit
  · rintro ⟨rfl, rfl, rfl⟩
    exact window

end TwelvePowers

theorem OMA.solution : OMA.R_oeis_a391205_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hs _ _
  have small : m % (2^14 * 5^24) = m :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt hi (by decide))
  have hd : m % 4 = 2 ∧ ¬ 5 ∣ m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    omega
  obtain ⟨k, _, hk, i, _, h⟩ :=
    TwelvePowers.window m hd.1 hd.2 (by rw [small]; omega) (by rw [small]; omega)
  exact ⟨k, by omega, OMA.R_oeis_a391205_R1.mem7 i _ h⟩
