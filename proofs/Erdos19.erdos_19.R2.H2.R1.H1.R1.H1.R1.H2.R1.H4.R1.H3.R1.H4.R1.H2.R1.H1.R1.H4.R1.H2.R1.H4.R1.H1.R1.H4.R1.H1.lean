import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1

/-! Proof of H4.R1.H1 (B0): rdeg(x) = 6, ac(x) = 2, td(x) = 0 is impossible. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace B0Decide

private def get12 (i a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : Nat :=
  match i with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11
  | _ => 999


private def c2 (n : Nat) : Nat := n * (n - 1) / 2
private def b2n (b : Bool) : Nat := if b then 1 else 0
private def bit (m k : Nat) : Bool := (m / (2 ^ k)) % 2 == 1
private def pop5 (m : Nat) : Nat :=
  b2n (bit m 0) + b2n (bit m 1) + b2n (bit m 2) + b2n (bit m 3) + b2n (bit m 4)

private def minC2 (k s : Nat) : Nat :=
  if k == 0 || 4 * k < s then 999
  else
    let q := s / k
    let r := s % k
    r * c2 (q + 1) + (k - r) * c2 q

private def colCost (p k : Nat) : Nat :=
  if 5 < p || k == 0 || 3 < k || 11 < 2 * p + 3 * k then 999
  else minC2 k (6 - p)

private def dp0 : Nat → Nat → Nat
  | 0, R => get12 R 0 999 999 999 999 999 999 999 999 999 999 999
  | _, _ => 999

private def dp1 : Nat → Nat → Nat
  | 0, R => get12 R 999 999 6 3 999 999 999 999 999 999 999 999
  | 1, R => get12 R 999 999 4 2 999 999 999 999 999 999 999 999
  | 2, R => get12 R 999 6 2 999 999 999 999 999 999 999 999 999
  | 3, R => get12 R 999 3 999 999 999 999 999 999 999 999 999 999
  | 4, R => get12 R 999 1 999 999 999 999 999 999 999 999 999 999
  | _, _ => 999

private def dp2 : Nat → Nat → Nat
  | 0, R => get12 R 999 999 999 999 12 9 6 999 999 999 999 999
  | 1, R => get12 R 999 999 999 999 10 7 5 999 999 999 999 999
  | 2, R => get12 R 999 999 999 12 8 5 4 999 999 999 999 999
  | 3, R => get12 R 999 999 999 9 6 4 999 999 999 999 999 999
  | 4, R => get12 R 999 999 12 7 4 999 999 999 999 999 999 999
  | 5, R => get12 R 999 999 9 5 3 999 999 999 999 999 999 999
  | 6, R => get12 R 999 999 6 3 999 999 999 999 999 999 999 999
  | 7, R => get12 R 999 999 4 999 999 999 999 999 999 999 999 999
  | 8, R => get12 R 999 999 2 999 999 999 999 999 999 999 999 999
  | _, _ => 999

private def dp3 : Nat → Nat → Nat
  | 0, R => get12 R 999 999 999 999 999 999 18 15 12 9 999 999
  | 1, R => get12 R 999 999 999 999 999 999 16 13 10 8 999 999
  | 2, R => get12 R 999 999 999 999 999 18 14 11 8 7 999 999
  | 3, R => get12 R 999 999 999 999 999 15 12 9 7 6 999 999
  | 4, R => get12 R 999 999 999 999 18 13 10 7 6 999 999 999
  | 5, R => get12 R 999 999 999 999 15 11 8 6 999 999 999 999
  | 6, R => get12 R 999 999 999 18 12 9 6 5 999 999 999 999
  | 7, R => get12 R 999 999 999 15 10 7 5 999 999 999 999 999
  | 8, R => get12 R 999 999 999 12 8 5 999 999 999 999 999 999
  | 9, R => get12 R 999 999 999 9 6 4 999 999 999 999 999 999
  | 10, R => get12 R 999 999 999 7 4 999 999 999 999 999 999 999
  | 11, R => get12 R 999 999 999 5 999 999 999 999 999 999 999 999
  | 12, R => get12 R 999 999 999 3 999 999 999 999 999 999 999 999
  | _, _ => 999

private def dp4 : Nat → Nat → Nat
  | 0, R => get12 R 999 999 999 999 999 999 999 999 24 21 18 15
  | 1, R => get12 R 999 999 999 999 999 999 999 999 22 19 16 13
  | 2, R => get12 R 999 999 999 999 999 999 999 24 20 17 14 11
  | 3, R => get12 R 999 999 999 999 999 999 999 21 18 15 12 10
  | 4, R => get12 R 999 999 999 999 999 999 24 19 16 13 10 9
  | 5, R => get12 R 999 999 999 999 999 999 21 17 14 11 9 8
  | 6, R => get12 R 999 999 999 999 999 24 18 15 12 9 8 999
  | 7, R => get12 R 999 999 999 999 999 21 16 13 10 8 7 999
  | 8, R => get12 R 999 999 999 999 24 18 14 11 8 7 999 999
  | 9, R => get12 R 999 999 999 999 21 15 12 9 7 999 999 999
  | 10, R => get12 R 999 999 999 999 18 13 10 7 6 999 999 999
  | 11, R => get12 R 999 999 999 999 15 11 8 6 999 999 999 999
  | 12, R => get12 R 999 999 999 999 12 9 6 999 999 999 999 999
  | 13, R => get12 R 999 999 999 999 10 7 5 999 999 999 999 999
  | _, _ => 999

private def dp5 : Nat → Nat → Nat
  | 0, R => get12 R 999 999 999 999 999 999 999 999 999 999 30 27
  | 1, R => get12 R 999 999 999 999 999 999 999 999 999 999 28 25
  | 2, R => get12 R 999 999 999 999 999 999 999 999 999 30 26 23
  | 3, R => get12 R 999 999 999 999 999 999 999 999 999 27 24 21
  | 4, R => get12 R 999 999 999 999 999 999 999 999 30 25 22 19
  | 5, R => get12 R 999 999 999 999 999 999 999 999 27 23 20 17
  | 6, R => get12 R 999 999 999 999 999 999 999 30 24 21 18 15
  | 7, R => get12 R 999 999 999 999 999 999 999 27 22 19 16 13
  | 8, R => get12 R 999 999 999 999 999 999 30 24 20 17 14 11
  | 9, R => get12 R 999 999 999 999 999 999 27 21 18 15 12 10
  | 10, R => get12 R 999 999 999 999 999 30 24 19 16 13 10 9
  | 11, R => get12 R 999 999 999 999 999 27 21 17 14 11 9 8
  | 12, R => get12 R 999 999 999 999 999 24 18 15 12 9 8 999
  | 13, R => get12 R 999 999 999 999 999 21 16 13 10 8 999 999
  | _, _ => 999

private def stepCheck (f g : Nat → Nat → Nat) : Bool :=
  (List.range 14).all fun P =>
    (List.range 12).all fun R =>
      (List.range 6).all fun p =>
        (List.range 4).all fun k =>
          if P + p ≤ 13 && R + k ≤ 11 && f P R < 999 && colCost p k < 999 then
            Nat.ble (g (P + p) (R + k)) (f P R + colCost p k)
          else true

private lemma step01_ok : stepCheck dp0 dp1 = true := by decide +kernel
private lemma step12_ok : stepCheck dp1 dp2 = true := by decide +kernel
private lemma step23_ok : stepCheck dp2 dp3 = true := by decide +kernel
private lemma step34_ok : stepCheck dp3 dp4 = true := by decide +kernel
private lemma step45_ok : stepCheck dp4 dp5 = true := by decide +kernel

private lemma stepCheck_elim {f g : Nat → Nat → Nat} (h : stepCheck f g = true)
    {P R p k : Nat} (hP : P ≤ 13) (hR : R ≤ 11) (hp : p ≤ 5) (hk : k ≤ 3)
    (hPp : P + p ≤ 13) (hRk : R + k ≤ 11) (hf : f P R < 999) (hc : colCost p k < 999) :
    g (P + p) (R + k) ≤ f P R + colCost p k := by
  unfold stepCheck at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h1 := h P (by omega) R (by omega) p (by omega) k (by omega)
  have hcond : (P + p ≤ 13 && R + k ≤ 11 && f P R < 999 && colCost p k < 999) = true := by
    simp [hPp, hRk, hf, hc]
  rw [if_pos hcond, Nat.ble_eq] at h1
  exact h1

private lemma dp5_le_sum5 {p1 p2 p3 p4 p5 k1 k2 k3 k4 k5 : Nat}
    (hp1 : p1 ≤ 5) (hp2 : p2 ≤ 5) (hp3 : p3 ≤ 5) (hp4 : p4 ≤ 5) (hp5 : p5 ≤ 5)
    (hk1 : 1 ≤ k1 ∧ k1 ≤ 3) (hk2 : 1 ≤ k2 ∧ k2 ≤ 3) (hk3 : 1 ≤ k3 ∧ k3 ≤ 3)
    (hk4 : 1 ≤ k4 ∧ k4 ≤ 3) (hk5 : 1 ≤ k5 ∧ k5 ≤ 3)
    (hb1 : 2 * p1 + 3 * k1 ≤ 11) (hb2 : 2 * p2 + 3 * k2 ≤ 11)
    (hb3 : 2 * p3 + 3 * k3 ≤ 11) (hb4 : 2 * p4 + 3 * k4 ≤ 11) (hb5 : 2 * p5 + 3 * k5 ≤ 11)
    (hs1 : 6 - p1 ≤ 4 * k1) (hs2 : 6 - p2 ≤ 4 * k2) (hs3 : 6 - p3 ≤ 4 * k3)
    (hs4 : 6 - p4 ≤ 4 * k4) (hs5 : 6 - p5 ≤ 4 * k5)
    (hP : p1 + p2 + p3 + p4 + p5 ≤ 13) (hR : k1 + k2 + k3 + k4 + k5 ≤ 11) :
    dp5 (p1 + p2 + p3 + p4 + p5) (k1 + k2 + k3 + k4 + k5) ≤
      colCost p1 k1 + colCost p2 k2 + colCost p3 k3 + colCost p4 k4 + colCost p5 k5 := by
  have hcc : ∀ p k, p ≤ 5 → 1 ≤ k → k ≤ 3 → 2 * p + 3 * k ≤ 11 → 6 - p ≤ 4 * k → colCost p k ≤ 6 := by
    intro p k hp hk1 hk3 hb hs
    unfold colCost minC2
    have h1 : (5 < p || k == 0 || 3 < k || 11 < 2 * p + 3 * k) = false := by
      cases k with
      | zero => omega
      | succ k' => simp; omega
    have h2 : (k == 0 || 4 * k < 6 - p) = false := by
      cases k with
      | zero => omega
      | succ k' => simp; omega
    rw [if_neg (by simp [h1]), if_neg (by simp [h2])]
    interval_cases p <;> interval_cases k <;> (try omega) <;> decide
  have hc1 := hcc p1 k1 hp1 hk1.1 hk1.2 hb1 hs1
  have hc2 := hcc p2 k2 hp2 hk2.1 hk2.2 hb2 hs2
  have hc3 := hcc p3 k3 hp3 hk3.1 hk3.2 hb3 hs3
  have hc4 := hcc p4 k4 hp4 hk4.1 hk4.2 hb4 hs4
  have hc5 := hcc p5 k5 hp5 hk5.1 hk5.2 hb5 hs5
  have hd0 : dp0 0 0 = 0 := rfl
  have h1 := stepCheck_elim step01_ok (P := 0) (R := 0) (by omega) (by omega) hp1 hk1.2 (by omega) (by omega) (by rw [hd0]; omega) (by omega)
  simp only [Nat.zero_add, hd0] at h1
  have h2 := stepCheck_elim step12_ok (P := p1) (R := k1) (by omega) (by omega) hp2 hk2.2 (by omega) (by omega) (by omega) (by omega)
  have h3 := stepCheck_elim step23_ok (P := p1 + p2) (R := k1 + k2) (by omega) (by omega) hp3 hk3.2 (by omega) (by omega) (by omega) (by omega)
  have h4 := stepCheck_elim step34_ok (P := p1 + p2 + p3) (R := k1 + k2 + k3) (by omega) (by omega) hp4 hk4.2 (by omega) (by omega) (by omega) (by omega)
  have h5 := stepCheck_elim step45_ok (P := p1 + p2 + p3 + p4) (R := k1 + k2 + k3 + k4) (by omega) (by omega) hp5 hk5.2 (by omega) (by omega) (by omega) (by omega)
  omega

private def minR : Nat → Nat → Nat
  | 0, 6 => 11 | 0, 7 => 11 | 0, 8 => 10 | 0, 9 => 9 | 0, 10 => 9 | 0, 11 => 8 | 0, 12 => 7 | 0, 13 => 7
  | 1, 7 => 11 | 1, 8 => 10 | 1, 9 => 10 | 1, 10 => 9 | 1, 11 => 8 | 1, 12 => 8 | 1, 13 => 7
  | 2, 7 => 11 | 2, 8 => 11 | 2, 9 => 10 | 2, 10 => 9 | 2, 11 => 9 | 2, 12 => 8 | 2, 13 => 7
  | 3, 8 => 11 | 3, 9 => 10 | 3, 10 => 10 | 3, 11 => 9 | 3, 12 => 8 | 3, 13 => 8
  | 4, 8 => 11 | 4, 9 => 11 | 4, 10 => 10 | 4, 11 => 9 | 4, 12 => 9 | 4, 13 => 8
  | 5, 9 => 11 | 5, 10 => 10 | 5, 11 => 10 | 5, 12 => 9 | 5, 13 => 8
  | 6, 10 => 11 | 6, 11 => 10 | 6, 12 => 9 | 6, 13 => 9
  | 7, 11 => 11 | 7, 12 => 10 | 7, 13 => 9
  | _, _ => 99

private def minRCheck : Bool :=
  (List.range 16).all fun c2B =>
    (List.range 14).all fun P =>
      (List.range 7).all fun d =>
        let R := d + 5
        if c2B + dp5 P R ≤ 15 then Nat.ble (minR c2B P) R else true

private lemma minR_ok : minRCheck = true := by decide +kernel

private lemma minR_le_R {c2B P R : Nat} (hc2 : c2B ≤ 15) (hP : P ≤ 13)
    (hRlo : 5 ≤ R) (hRhi : R ≤ 11) (h : c2B + dp5 P R ≤ 15) : minR c2B P ≤ R := by
  have hm := minR_ok
  unfold minRCheck at hm
  simp only [List.all_eq_true, List.mem_range] at hm
  have h1 := hm c2B (by omega) P (by omega) (R - 5) (by omega)
  have hRe : R - 5 + 5 = R := by omega
  rw [hRe, if_pos h, Nat.ble_eq] at h1
  exact h1

private def eA : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 2 | 8 => 2 | _ => 3

private def eB : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 3 | 8 => 4 | _ => 4

private def maskForb (m : Nat) : Nat :=
  b2n (bit m 0 && bit m 1) +
  2 * b2n (bit m 0 && bit m 2) +
  4 * b2n (bit m 0 && bit m 3) +
  8 * b2n (bit m 0 && bit m 4) +
  16 * b2n (bit m 1 && bit m 2) +
  32 * b2n (bit m 1 && bit m 3) +
  64 * b2n (bit m 1 && bit m 4) +
  128 * b2n (bit m 2 && bit m 3) +
  256 * b2n (bit m 2 && bit m 4) +
  512 * b2n (bit m 3 && bit m 4)

private def or10 (a b : Nat) : Nat :=
  b2n (bit a 0 || bit b 0) +
  2 * b2n (bit a 1 || bit b 1) +
  4 * b2n (bit a 2 || bit b 2) +
  8 * b2n (bit a 3 || bit b 3) +
  16 * b2n (bit a 4 || bit b 4) +
  32 * b2n (bit a 5 || bit b 5) +
  64 * b2n (bit a 6 || bit b 6) +
  128 * b2n (bit a 7 || bit b 7) +
  256 * b2n (bit a 8 || bit b 8) +
  512 * b2n (bit a 9 || bit b 9)

private def disj10 (a b : Nat) : Bool :=
  !(bit a 0 && bit b 0) && !(bit a 1 && bit b 1) && !(bit a 2 && bit b 2) &&
  !(bit a 3 && bit b 3) && !(bit a 4 && bit b 4) && !(bit a 5 && bit b 5) &&
  !(bit a 6 && bit b 6) && !(bit a 7 && bit b 7) && !(bit a 8 && bit b 8) &&
  !(bit a 9 && bit b 9)

private def degW (ew : Nat) : Nat → Nat
  | 0 => b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3)
  | 1 => b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6)
  | 2 => b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8)
  | 3 => b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) + b2n (bit ew 9)
  | _ => b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) + b2n (bit ew 9)

private def freeDeg (forb : Nat) : Nat → Nat
  | 0 => b2n (!bit forb 0) + b2n (!bit forb 1) + b2n (!bit forb 2) + b2n (!bit forb 3)
  | 1 => b2n (!bit forb 0) + b2n (!bit forb 4) + b2n (!bit forb 5) + b2n (!bit forb 6)
  | 2 => b2n (!bit forb 1) + b2n (!bit forb 4) + b2n (!bit forb 7) + b2n (!bit forb 8)
  | 3 => b2n (!bit forb 2) + b2n (!bit forb 5) + b2n (!bit forb 7) + b2n (!bit forb 9)
  | _ => b2n (!bit forb 3) + b2n (!bit forb 6) + b2n (!bit forb 8) + b2n (!bit forb 9)

private lemma bit_decomp {a c k : Nat} {b : Bool} (ha : a < 2 ^ k) :
    bit (a + 2 ^ k * b2n b + 2 ^ (k + 1) * c) k = b := by
  unfold bit
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : (a + 2 ^ k * b2n b + 2 ^ (k + 1) * c) / 2 ^ k = b2n b + 2 * c := by
    have heq : a + 2 ^ k * b2n b + 2 ^ (k + 1) * c = a + 2 ^ k * (b2n b + 2 * c) := by
      rw [Nat.pow_succ]; ring
    rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hdiv]
  cases b <;> simp [b2n]

private lemma bit_mk10_bits (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) :
    let ew := b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 +
              32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9
    ew ≤ 1023 ∧
    bit ew 0 = e0 ∧ bit ew 1 = e1 ∧ bit ew 2 = e2 ∧ bit ew 3 = e3 ∧ bit ew 4 = e4 ∧
    bit ew 5 = e5 ∧ bit ew 6 = e6 ∧ bit ew 7 = e7 ∧ bit ew 8 = e8 ∧ bit ew 9 = e9 := by
  have hb : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
  have h0 := hb e0; have h1 := hb e1; have h2 := hb e2; have h3 := hb e3; have h4 := hb e4
  have h5 := hb e5; have h6 := hb e6; have h7 := hb e7; have h8 := hb e8; have h9 := hb e9
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9 = 0 + 2^0 * b2n e0 + 2^(0 + 1) * (b2n e1 + 2 * b2n e2 + 4 * b2n e3 + 8 * b2n e4 + 16 * b2n e5 + 32 * b2n e6 + 64 * b2n e7 + 128 * b2n e8 + 256 * b2n e9) by ring]; exact bit_decomp (by omega)
  · rw [show b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9 = b2n e0 + 2^1 * b2n e1 + 2^(1 + 1) * (b2n e2 + 2 * b2n e3 + 4 * b2n e4 + 8 * b2n e5 + 16 * b2n e6 + 32 * b2n e7 + 64 * b2n e8 + 128 * b2n e9) by ring]; exact bit_decomp (by omega)
  · rw [show b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9 = (b2n e0 + 2 * b2n e1) + 2^2 * b2n e2 + 2^(2 + 1) * (b2n e3 + 2 * b2n e4 + 4 * b2n e5 + 8 * b2n e6 + 16 * b2n e7 + 32 * b2n e8 + 64 * b2n e9) by ring]; exact bit_decomp (by omega)
  · rw [show b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9 = (b2n e0 + 2 * b2n e1 + 4 * b2n e2) + 2^3 * b2n e3 + 2^(3 + 1) * (b2n e4 + 2 * b2n e5 + 4 * b2n e6 + 8 * b2n e7 + 16 * b2n e8 + 32 * b2n e9) by ring]; exact bit_decomp (by omega)
  · rw [show b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9 = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3) + 2^4 * b2n e4 + 2^(4 + 1) * (b2n e5 + 2 * b2n e6 + 4 * b2n e7 + 8 * b2n e8 + 16 * b2n e9) by ring]; exact bit_decomp (by omega)
  · rw [show b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9 = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4) + 2^5 * b2n e5 + 2^(5 + 1) * (b2n e6 + 2 * b2n e7 + 4 * b2n e8 + 8 * b2n e9) by ring]; exact bit_decomp (by omega)
  · rw [show b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9 = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5) + 2^6 * b2n e6 + 2^(6 + 1) * (b2n e7 + 2 * b2n e8 + 4 * b2n e9) by ring]; exact bit_decomp (by omega)
  · rw [show b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9 = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) + 2^7 * b2n e7 + 2^(7 + 1) * (b2n e8 + 2 * b2n e9) by ring]; exact bit_decomp (by omega)
  · rw [show b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9 = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7) + 2^8 * b2n e8 + 2^(8 + 1) * (b2n e9) by ring]; exact bit_decomp (by omega)
  · rw [show b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9 = (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8) + 2^9 * b2n e9 + 2^(9 + 1) * 0 by ring]; exact bit_decomp (by omega)

private lemma bit_mask10 (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) :
    let ew := b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 +
              32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9
    ew ≤ 1023 ∧
    degW ew 0 = b2n e0 + b2n e1 + b2n e2 + b2n e3 ∧
    degW ew 1 = b2n e0 + b2n e4 + b2n e5 + b2n e6 ∧
    degW ew 2 = b2n e1 + b2n e4 + b2n e7 + b2n e8 ∧
    degW ew 3 = b2n e2 + b2n e5 + b2n e7 + b2n e9 ∧
    degW ew 4 = b2n e3 + b2n e6 + b2n e8 + b2n e9 ∧
    bit ew 0 = e0 ∧ bit ew 1 = e1 ∧ bit ew 2 = e2 ∧ bit ew 3 = e3 ∧ bit ew 4 = e4 ∧
    bit ew 5 = e5 ∧ bit ew 6 = e6 ∧ bit ew 7 = e7 ∧ bit ew 8 = e8 ∧ bit ew 9 = e9 := by
  have hb := bit_mk10_bits e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  refine ⟨hb.1, ?_, ?_, ?_, ?_, ?_, hb.2⟩
  · simp only [degW, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1]
  · simp only [degW, hb.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1]
  · simp only [degW, hb.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1]
  · simp only [degW, hb.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2]
  · simp only [degW, hb.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2]

private lemma bit_maskForb (m : Nat) (_hm : m ≤ 31) :
    ∀ e < 10, bit (maskForb m) e = (bit m (eA e) && bit m (eB e)) := by
  have hb := bit_mk10_bits
    (bit m 0 && bit m 1) (bit m 0 && bit m 2) (bit m 0 && bit m 3) (bit m 0 && bit m 4)
    (bit m 1 && bit m 2) (bit m 1 && bit m 3) (bit m 1 && bit m 4)
    (bit m 2 && bit m 3) (bit m 2 && bit m 4) (bit m 3 && bit m 4)
  intro e he
  interval_cases e
  · exact hb.2.1
  · exact hb.2.2.1
  · exact hb.2.2.2.1
  · exact hb.2.2.2.2.1
  · exact hb.2.2.2.2.2.1
  · exact hb.2.2.2.2.2.2.1
  · exact hb.2.2.2.2.2.2.2.1
  · exact hb.2.2.2.2.2.2.2.2.1
  · exact hb.2.2.2.2.2.2.2.2.2.1
  · exact hb.2.2.2.2.2.2.2.2.2.2

private lemma disj10_of_forall {a b : Nat}
    (h : ∀ e < 10, (!(bit a e && bit b e)) = true) : disj10 a b = true := by
  unfold disj10
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩, h 4 (by omega)⟩,
    h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩, h 8 (by omega)⟩, h 9 (by omega)⟩

private lemma disj10_or10 {ew a b : Nat} (ha : disj10 ew a = true) (hb : disj10 ew b = true) :
    disj10 ew (or10 a b) = true := by
  have hor := bit_mk10_bits
    (bit a 0 || bit b 0) (bit a 1 || bit b 1) (bit a 2 || bit b 2) (bit a 3 || bit b 3)
    (bit a 4 || bit b 4) (bit a 5 || bit b 5) (bit a 6 || bit b 6)
    (bit a 7 || bit b 7) (bit a 8 || bit b 8) (bit a 9 || bit b 9)
  unfold disj10 at ha hb ⊢
  unfold or10
  simp only [Bool.and_eq_true] at ha hb ⊢
  rw [hor.2.1, hor.2.2.1, hor.2.2.2.1, hor.2.2.2.2.1, hor.2.2.2.2.2.1,
      hor.2.2.2.2.2.2.1, hor.2.2.2.2.2.2.2.1, hor.2.2.2.2.2.2.2.2.1,
      hor.2.2.2.2.2.2.2.2.2.1, hor.2.2.2.2.2.2.2.2.2.2]
  have aux : ∀ x y z : Bool, (!(x && y)) = true → (!(x && z)) = true → (!(x && (y || z))) = true := by
    intro x y z h1 h2; cases x <;> cases y <;> cases z <;> simp_all
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨aux _ _ _ ha.1.1.1.1.1.1.1.1.1 hb.1.1.1.1.1.1.1.1.1,
    aux _ _ _ ha.1.1.1.1.1.1.1.1.2 hb.1.1.1.1.1.1.1.1.2⟩,
    aux _ _ _ ha.1.1.1.1.1.1.1.2 hb.1.1.1.1.1.1.1.2⟩,
    aux _ _ _ ha.1.1.1.1.1.1.2 hb.1.1.1.1.1.1.2⟩,
    aux _ _ _ ha.1.1.1.1.1.2 hb.1.1.1.1.1.2⟩,
    aux _ _ _ ha.1.1.1.1.2 hb.1.1.1.1.2⟩,
    aux _ _ _ ha.1.1.1.2 hb.1.1.1.2⟩,
    aux _ _ _ ha.1.1.2 hb.1.1.2⟩,
    aux _ _ _ ha.1.2 hb.1.2⟩,
    aux _ _ _ ha.2 hb.2⟩

private lemma degW_le_freeDeg {ew forb : Nat} (hd : disj10 ew forb = true) :
    degW ew 0 ≤ freeDeg forb 0 ∧ degW ew 1 ≤ freeDeg forb 1 ∧ degW ew 2 ≤ freeDeg forb 2 ∧
    degW ew 3 ≤ freeDeg forb 3 ∧ degW ew 4 ≤ freeDeg forb 4 ∧
    freeDeg forb 0 ≤ 4 ∧ freeDeg forb 1 ≤ 4 ∧ freeDeg forb 2 ≤ 4 ∧ freeDeg forb 3 ≤ 4 ∧ freeDeg forb 4 ≤ 4 := by
  unfold disj10 at hd
  simp only [Bool.and_eq_true] at hd
  have le1 : ∀ x y : Bool, (!(x && y)) = true → b2n x ≤ b2n (!y) := fun x y h => by
    cases x <;> cases y <;> simp_all [b2n]
  have b1 : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> decide
  have e0 := le1 _ _ hd.1.1.1.1.1.1.1.1.1
  have e1 := le1 _ _ hd.1.1.1.1.1.1.1.1.2
  have e2 := le1 _ _ hd.1.1.1.1.1.1.1.2
  have e3 := le1 _ _ hd.1.1.1.1.1.1.2
  have e4 := le1 _ _ hd.1.1.1.1.1.2
  have e5 := le1 _ _ hd.1.1.1.1.2
  have e6 := le1 _ _ hd.1.1.1.2
  have e7 := le1 _ _ hd.1.1.2
  have e8 := le1 _ _ hd.1.2
  have e9 := le1 _ _ hd.2
  have f0 := b1 (!bit forb 0); have f1 := b1 (!bit forb 1); have f2 := b1 (!bit forb 2)
  have f3 := b1 (!bit forb 3); have f4 := b1 (!bit forb 4); have f5 := b1 (!bit forb 5)
  have f6 := b1 (!bit forb 6); have f7 := b1 (!bit forb 7); have f8 := b1 (!bit forb 8)
  have f9 := b1 (!bit forb 9)
  simp only [degW, freeDeg]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private def anyUp : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | n + 1, lo, f => f lo || anyUp n (lo + 1) f

private def anyRange (lo hi : Nat) (f : Nat → Bool) : Bool :=
  if hi < lo then false else anyUp (hi + 1 - lo) lo f

private lemma anyUp_eq_true {n lo x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x < lo + n) (hf : f x = true) : anyUp n lo f = true := by
  induction n generalizing lo with
  | zero => omega
  | succ k ih =>
    unfold anyUp
    by_cases hx : x = lo
    · subst hx; simp [hf]
    · simp only [Bool.or_eq_true]; exact Or.inr (ih (by omega) (by omega))

private lemma anyRange_eq_true {lo hi x : Nat} {f : Nat → Bool}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hf : f x = true) : anyRange lo hi f = true := by
  unfold anyRange
  rw [if_neg (by omega)]
  exact anyUp_eq_true hlo (by omega) hf

private def maxPzW (tdw ew ba : Nat) : Nat :=
  let cap := min 9 (11 - 2 * tdw)
  let cap8 := min 8 cap
  if ew ≤ 6 && 5 + ba ≤ cap8 then
    let lim1 := if ba == 1 then 2 else 3
    let lim2 := cap8 - 5 - ba
    let lim3 := 6 - (5 - ew)
    min lim1 (min lim2 lim3)
  else 0

private lemma maxPzW_mono {tdw e1 e2 ba : Nat} (hle : e1 ≤ e2) (he2 : e2 ≤ 6) :
    maxPzW tdw e1 ba ≤ maxPzW tdw e2 ba := by
  unfold maxPzW
  have he1 : e1 ≤ 6 := hle.trans he2
  by_cases hcond : 5 + ba ≤ min 8 (min 9 (11 - 2 * tdw))
  · have hc1 : (decide (e1 ≤ 6) && decide (5 + ba ≤ min 8 (min 9 (11 - 2 * tdw)))) = true := by
      simp [hcond, he1]
    have hc2 : (decide (e2 ≤ 6) && decide (5 + ba ≤ min 8 (min 9 (11 - 2 * tdw)))) = true := by
      simp [hcond, he2]
    dsimp only; rw [hc1, hc2]; simp only [↓reduceIte]; split_ifs <;> omega
  · have hc1 : (decide (e1 ≤ 6) && decide (5 + ba ≤ min 8 (min 9 (11 - 2 * tdw)))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hc2 : (decide (e2 ≤ 6) && decide (5 + ba ≤ min 8 (min 9 (11 - 2 * tdw)))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    dsimp only; rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact le_rfl

private def checkState (m0 m1 ew p0 p1 p2 p3 p4 bm R : Nat) : Bool :=
  let t0 := 3 - pop5 m0
  let t1 := 3 - pop5 m1
  let c2B := c2 t0 + c2 t1
  let td0 := b2n (bit m0 0) + b2n (bit m1 0)
  let td1 := b2n (bit m0 1) + b2n (bit m1 1)
  let _td2 := b2n (bit m0 2) + b2n (bit m1 2)
  let _td3 := b2n (bit m0 3) + b2n (bit m1 3)
  let _td4 := b2n (bit m0 4) + b2n (bit m1 4)
  let e0 := degW ew 0
  let e1 := degW ew 1
  let e2 := degW ew 2
  let e3 := degW ew 3
  let e4 := degW ew 4
  let r0 := max e0 (if 0 < p0 then 5 else 0)
  let r1 := max e1 (if 0 < p1 then 5 else 0)
  let r2 := max e2 (if 0 < p2 then 5 else 0)
  let r3 := max e3 (if 0 < p3 then 5 else 0)
  let r4 := max e4 (if 0 < p4 then 5 else 0)
  let P := p0 + p1 + p2 + p3 + p4
  if r0 - e0 + p0 > 6 || r1 - e1 + p1 > 6 || r2 - e2 + p2 > 6 || r3 - e3 + p3 > 6 || r4 - e4 + p4 > 6 then
    false
  else if P > 13 then
    false
  else
    let eRYW := (r0 - e0) + (r1 - e1) + (r2 - e2) + (r3 - e3) + (r4 - e4)
    let sumPdW := (r0 + 1 + p0) + (r1 + 1 + p1) + (r2 + p2) + (r3 + p3) + (r4 + p4)
    let bu0 := 1 + b2n (bit m1 0)
    let bu1 := 1 + b2n (bit m0 1)
    let cap0 := min (if 0 < p0 then 8 else 9) (11 - 2 * td0)
    let cap1 := min (if 0 < p1 then 8 else 9) (11 - 2 * td1)
    let okB0 :=
      if bit bm 0 then true
      else
        let u0 := bu0 + 5
        let na0 := max (1 + p0) (2 * u0 + r0 - 11)
        u0 ≤ 7 && r0 + na0 ≤ cap0
    let okB1 :=
      if bit bm 1 then true
      else
        let u1 := bu1 + 5
        let na1 := max (1 + p1) (2 * u1 + r1 - 11)
        u1 ≤ 7 && r1 + na1 ≤ cap1
    if !okB0 || !okB1 then false
    else
      let ex0 := if bit bm 0 then 0 else max (1 + p0) (2 * (bu0 + 5) + r0 - 11) - (1 + p0)
      let ex1 := if bit bm 1 then 0 else max (1 + p1) (2 * (bu1 + 5) + r1 - 11) - (1 + p1)
      let covU0 := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
      let sumAcY := max P (eRYW + 2 * covU0)
      let sumPd := 8 + sumPdW + ex0 + ex1 + (6 + eRYW + sumAcY)
      decide (c2B + dp5 P R ≤ 15 && sumPd + 6 * (R + 2) ≤ 126)

private def checkEwExact (forb bu0 bu1 cap0 cap1 covU0 p0 p1 p2 p3 p4 P bm R : Nat) : Bool :=
  anyRange 0 1023 fun ew =>
    if !disj10 ew forb then false
    else
      let e0 := degW ew 0; let e1 := degW ew 1; let e2 := degW ew 2; let e3 := degW ew 3; let e4 := degW ew 4
      let r0 := max e0 (if 0 < p0 then 5 else 0)
      let r1 := max e1 (if 0 < p1 then 5 else 0)
      let r2 := max e2 (if 0 < p2 then 5 else 0)
      let r3 := max e3 (if 0 < p3 then 5 else 0)
      let r4 := max e4 (if 0 < p4 then 5 else 0)
      if 6 < r0 - e0 + p0 || 6 < r1 - e1 + p1 || 6 < r2 - e2 + p2 || 6 < r3 - e3 + p3 || 6 < r4 - e4 + p4 then
        false
      else
        let okB0 :=
          if bit bm 0 then true
          else
            let u0 := bu0 + 5
            let na0 := max (1 + p0) (2 * u0 + r0 - 11)
            Nat.ble u0 7 && Nat.ble (r0 + na0) cap0
        let okB1 :=
          if bit bm 1 then true
          else
            let u1 := bu1 + 5
            let na1 := max (1 + p1) (2 * u1 + r1 - 11)
            Nat.ble u1 7 && Nat.ble (r1 + na1) cap1
        if !okB0 || !okB1 then false
        else
          let ex0 := if bit bm 0 then 0 else max (1 + p0) (2 * (bu0 + 5) + r0 - 11) - (1 + p0)
          let ex1 := if bit bm 1 then 0 else max (1 + p1) (2 * (bu1 + 5) + r1 - 11) - (1 + p1)
          let eRYW := (r0 - e0) + (r1 - e1) + (r2 - e2) + (r3 - e3) + (r4 - e4)
          let sumPdW := (r0 + 1 + p0) + (r1 + 1 + p1) + (r2 + p2) + (r3 + p3) + (r4 + p4)
          let sumAcY := max P (eRYW + 2 * covU0)
          let sumPd := 8 + sumPdW + ex0 + ex1 + (6 + eRYW + sumAcY)
          Nat.ble (sumPd + 6 * (R + 2)) 126

private def checkP5 (forb c2B fd0 fd1 fd2 fd3 fd4 bu0 bu1 cap0 cap1 covU0 ex0m ex1m r0m r1m p0 p1 p2 p3 p4 bm : Nat) : Bool :=
  let P := p0 + p1 + p2 + p3 + p4
  if 13 < P then false else
  let R := minR c2B P
  if 11 < R then false else
  let eRYWm := (if 0 < p0 then 5 - fd0 else 0) + (if 0 < p1 then 5 - fd1 else 0) +
               (if 0 < p2 then 5 - fd2 else 0) + (if 0 < p3 then 5 - fd3 else 0) +
               (if 0 < p4 then 5 - fd4 else 0)
  let basePdW := (r0m + 1 + p0) + (r1m + 1 + p1) +
                 ((if 0 < p2 then 5 else 0) + p2) +
                 ((if 0 < p3 then 5 else 0) + p3) +
                 ((if 0 < p4 then 5 else 0) + p4)
  let sumPdRel := 14 + basePdW + ex0m + ex1m + eRYWm + max P (eRYWm + 2 * covU0)
  if 126 < sumPdRel + 6 * (R + 2) then false
  else
    let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2)
    let s3 := decide (0 < p3); let s4 := decide (0 < p4)
    let freeInS :=
      b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
      b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
      b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
      b2n (s1 && s4 && !bit forb 6) + b2n (s2 && s3 && !bit forb 7) +
      b2n (s2 && s4 && !bit forb 8) + b2n (s3 && s4 && !bit forb 9)
    let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
    let term1 := max eRYWm (5 * cntS - 2 * freeInS)
    let sumPdHs := 14 + basePdW + ex0m + ex1m + term1 + max P (eRYWm + 2 * covU0)
    if 126 < sumPdHs + 6 * (R + 2) then false
    else checkEwExact forb bu0 bu1 cap0 cap1 covU0 p0 p1 p2 p3 p4 P bm R

private lemma checkP5_eq_true {forb c2B fd0 fd1 fd2 fd3 fd4 bu0 bu1 cap0 cap1 covU0 ex0m ex1m r0m r1m p0 p1 p2 p3 p4 bm : Nat}
    (hP : p0 + p1 + p2 + p3 + p4 ≤ 13)
    (hR : minR c2B (p0 + p1 + p2 + p3 + p4) ≤ 11)
    (hrel :
      let P := p0 + p1 + p2 + p3 + p4
      let R := minR c2B P
      let eRYWm := (if 0 < p0 then 5 - fd0 else 0) + (if 0 < p1 then 5 - fd1 else 0) +
                   (if 0 < p2 then 5 - fd2 else 0) + (if 0 < p3 then 5 - fd3 else 0) +
                   (if 0 < p4 then 5 - fd4 else 0)
      let basePdW := (r0m + 1 + p0) + (r1m + 1 + p1) +
                     ((if 0 < p2 then 5 else 0) + p2) +
                     ((if 0 < p3 then 5 else 0) + p3) +
                     ((if 0 < p4 then 5 else 0) + p4)
      14 + basePdW + ex0m + ex1m + eRYWm + max P (eRYWm + 2 * covU0) + 6 * (R + 2) ≤ 126)
    (hhs :
      let P := p0 + p1 + p2 + p3 + p4
      let R := minR c2B P
      let eRYWm := (if 0 < p0 then 5 - fd0 else 0) + (if 0 < p1 then 5 - fd1 else 0) +
                   (if 0 < p2 then 5 - fd2 else 0) + (if 0 < p3 then 5 - fd3 else 0) +
                   (if 0 < p4 then 5 - fd4 else 0)
      let basePdW := (r0m + 1 + p0) + (r1m + 1 + p1) +
                     ((if 0 < p2 then 5 else 0) + p2) +
                     ((if 0 < p3 then 5 else 0) + p3) +
                     ((if 0 < p4 then 5 else 0) + p4)
      let s0 := decide (0 < p0); let s1 := decide (0 < p1); let s2 := decide (0 < p2)
      let s3 := decide (0 < p3); let s4 := decide (0 < p4)
      let freeInS :=
        b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
        b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
        b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
        b2n (s1 && s4 && !bit forb 6) + b2n (s2 && s3 && !bit forb 7) +
        b2n (s2 && s4 && !bit forb 8) + b2n (s3 && s4 && !bit forb 9)
      let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
      14 + basePdW + ex0m + ex1m + max eRYWm (5 * cntS - 2 * freeInS) + max P (eRYWm + 2 * covU0) + 6 * (R + 2) ≤ 126)
    (hew : checkEwExact forb bu0 bu1 cap0 cap1 covU0 p0 p1 p2 p3 p4 (p0 + p1 + p2 + p3 + p4) bm (minR c2B (p0 + p1 + p2 + p3 + p4)) = true) :
    checkP5 forb c2B fd0 fd1 fd2 fd3 fd4 bu0 bu1 cap0 cap1 covU0 ex0m ex1m r0m r1m p0 p1 p2 p3 p4 bm = true := by
  unfold checkP5
  dsimp only
  rw [if_neg (Nat.not_lt.mpr hP), if_neg (Nat.not_lt.mpr hR), if_neg (Nat.not_lt.mpr hrel), if_neg (Nat.not_lt.mpr hhs)]
  exact hew

private def checkM0M1 (m0 m1 : Nat) : Bool :=
  let f0 := maskForb m0
  let t0 := 3 - pop5 m0
    if bit m1 1 || 4 < pop5 m1 || pop5 m1 < pop5 m0 ||
       1 < b2n (bit m0 0 && bit m1 0) + b2n (bit m0 1 && bit m1 1) +
           b2n (bit m0 2 && bit m1 2) + b2n (bit m0 3 && bit m1 3) +
           b2n (bit m0 4 && bit m1 4) then
      false
    else
      let t1 := 3 - pop5 m1
      let c2B := c2 t0 + c2 t1
      if 15 < c2B then false
      else
        let forb := or10 f0 (maskForb m1)
        let fd0 := freeDeg forb 0; let fd1 := freeDeg forb 1; let fd2 := freeDeg forb 2
        let fd3 := freeDeg forb 3; let fd4 := freeDeg forb 4
        let td0 := b2n (bit m0 0) + b2n (bit m1 0)
        let td1 := b2n (bit m0 1) + b2n (bit m1 1)
        let td2 := b2n (bit m0 2) + b2n (bit m1 2)
        let td3 := b2n (bit m0 3) + b2n (bit m1 3)
        let td4 := b2n (bit m0 4) + b2n (bit m1 4)
        let mp0 := maxPzW td0 fd0 1; let mp1 := maxPzW td1 fd1 1
        let mp2 := maxPzW td2 fd2 0; let mp3 := maxPzW td3 fd3 0; let mp4 := maxPzW td4 fd4 0
        let bu0 := 1 + b2n (bit m1 0); let bu1 := 1 + b2n (bit m0 1)
        anyRange 0 3 fun bm =>
          let covU0 := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
          anyRange 0 mp0 fun p0 =>
            let r0m := if 0 < p0 then 5 else 0
            let cap0 := min (if 0 < p0 then 8 else 9) (11 - 2 * td0)
            let okB0m := if bit bm 0 then true else
              let u0 := bu0 + 5; let na0 := max (1 + p0) (2 * u0 + r0m - 11); Nat.ble u0 7 && Nat.ble (r0m + na0) cap0
            if (0 < p0 && 6 < 5 - fd0 + p0) || !okB0m then false else
            let ex0m := if bit bm 0 then 0 else max (1 + p0) (2 * (bu0 + 5) + r0m - 11) - (1 + p0)
            anyRange 0 mp1 fun p1 =>
              let r1m := if 0 < p1 then 5 else 0
              let cap1 := min (if 0 < p1 then 8 else 9) (11 - 2 * td1)
              let okB1m := if bit bm 1 then true else
                let u1 := bu1 + 5; let na1 := max (1 + p1) (2 * u1 + r1m - 11); Nat.ble u1 7 && Nat.ble (r1m + na1) cap1
              if (0 < p1 && 6 < 5 - fd1 + p1) || !okB1m then false else
              let ex1m := if bit bm 1 then 0 else max (1 + p1) (2 * (bu1 + 5) + r1m - 11) - (1 + p1)
              anyRange 0 mp2 fun p2 =>
                if 0 < p2 && 6 < 5 - fd2 + p2 then false else
                anyRange 0 mp3 fun p3 =>
                  if 0 < p3 && 6 < 5 - fd3 + p3 then false else
                  anyRange 0 mp4 fun p4 =>
                    if 0 < p4 && 6 < 5 - fd4 + p4 then false else
                    checkP5 forb c2B fd0 fd1 fd2 fd3 fd4 bu0 bu1 cap0 cap1 covU0 ex0m ex1m r0m r1m p0 p1 p2 p3 p4 bm

private def checkM0 (m0 : Nat) : Bool :=
  anyRange 0 31 fun m1 => checkM0M1 m0 m1

private lemma anyRange_false_of_all {lo hi : Nat} {f : Nat → Bool}
    (h : ∀ x, lo ≤ x → x ≤ hi → f x = false) : anyRange lo hi f = false := by
  by_contra hne
  have ht : anyRange lo hi f = true := Bool.eq_true_of_not_eq_false hne
  unfold anyRange at ht
  split_ifs at ht with hle
  · suffices ∀ n a, anyUp n a f = true → ∃ x, a ≤ x ∧ x < a + n ∧ f x = true by
      obtain ⟨x, hx1, hx2, hfx⟩ := this (hi + 1 - lo) lo ht
      have := h x hx1 (by omega); rw [this] at hfx; exact Bool.noConfusion hfx
    intro n
    induction n with
    | zero => intro a h0; simp [anyUp] at h0
    | succ k ih =>
      intro a hk; simp only [anyUp, Bool.or_eq_true] at hk
      rcases hk with hfa | hrest
      · exact ⟨a, le_rfl, by omega, hfa⟩
      · obtain ⟨x, hx1, hx2, hfx⟩ := ih (a + 1) hrest; exact ⟨x, by omega, by omega, hfx⟩

private lemma checkM0_canon_false {m0 : Nat}
    (hm0 : m0 = 0 ∨ m0 = 2 ∨ m0 = 4 ∨ m0 = 6 ∨ m0 = 12 ∨ m0 = 14 ∨ m0 = 28 ∨ m0 = 30) :
    checkM0 m0 = false := by
  unfold checkM0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine anyRange_false_of_all fun m1 _ hm1 => ?_
    have : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 10 ∨ m1 = 11 ∨ m1 = 12 ∨ m1 = 13 ∨ m1 = 14 ∨ m1 = 15 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 18 ∨ m1 = 19 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 22 ∨ m1 = 23 ∨ m1 = 24 ∨ m1 = 25 ∨ m1 = 26 ∨ m1 = 27 ∨ m1 = 28 ∨ m1 = 29 ∨ m1 = 30 ∨ m1 = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · refine anyRange_false_of_all fun m1 _ hm1 => ?_
    have : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 10 ∨ m1 = 11 ∨ m1 = 12 ∨ m1 = 13 ∨ m1 = 14 ∨ m1 = 15 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 18 ∨ m1 = 19 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 22 ∨ m1 = 23 ∨ m1 = 24 ∨ m1 = 25 ∨ m1 = 26 ∨ m1 = 27 ∨ m1 = 28 ∨ m1 = 29 ∨ m1 = 30 ∨ m1 = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · refine anyRange_false_of_all fun m1 _ hm1 => ?_
    have : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 10 ∨ m1 = 11 ∨ m1 = 12 ∨ m1 = 13 ∨ m1 = 14 ∨ m1 = 15 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 18 ∨ m1 = 19 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 22 ∨ m1 = 23 ∨ m1 = 24 ∨ m1 = 25 ∨ m1 = 26 ∨ m1 = 27 ∨ m1 = 28 ∨ m1 = 29 ∨ m1 = 30 ∨ m1 = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · refine anyRange_false_of_all fun m1 _ hm1 => ?_
    have : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 10 ∨ m1 = 11 ∨ m1 = 12 ∨ m1 = 13 ∨ m1 = 14 ∨ m1 = 15 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 18 ∨ m1 = 19 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 22 ∨ m1 = 23 ∨ m1 = 24 ∨ m1 = 25 ∨ m1 = 26 ∨ m1 = 27 ∨ m1 = 28 ∨ m1 = 29 ∨ m1 = 30 ∨ m1 = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · refine anyRange_false_of_all fun m1 _ hm1 => ?_
    have : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 10 ∨ m1 = 11 ∨ m1 = 12 ∨ m1 = 13 ∨ m1 = 14 ∨ m1 = 15 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 18 ∨ m1 = 19 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 22 ∨ m1 = 23 ∨ m1 = 24 ∨ m1 = 25 ∨ m1 = 26 ∨ m1 = 27 ∨ m1 = 28 ∨ m1 = 29 ∨ m1 = 30 ∨ m1 = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · refine anyRange_false_of_all fun m1 _ hm1 => ?_
    have : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 10 ∨ m1 = 11 ∨ m1 = 12 ∨ m1 = 13 ∨ m1 = 14 ∨ m1 = 15 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 18 ∨ m1 = 19 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 22 ∨ m1 = 23 ∨ m1 = 24 ∨ m1 = 25 ∨ m1 = 26 ∨ m1 = 27 ∨ m1 = 28 ∨ m1 = 29 ∨ m1 = 30 ∨ m1 = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · refine anyRange_false_of_all fun m1 _ hm1 => ?_
    have : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 10 ∨ m1 = 11 ∨ m1 = 12 ∨ m1 = 13 ∨ m1 = 14 ∨ m1 = 15 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 18 ∨ m1 = 19 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 22 ∨ m1 = 23 ∨ m1 = 24 ∨ m1 = 25 ∨ m1 = 26 ∨ m1 = 27 ∨ m1 = 28 ∨ m1 = 29 ∨ m1 = 30 ∨ m1 = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · refine anyRange_false_of_all fun m1 _ hm1 => ?_
    have : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 10 ∨ m1 = 11 ∨ m1 = 12 ∨ m1 = 13 ∨ m1 = 14 ∨ m1 = 15 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 18 ∨ m1 = 19 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 22 ∨ m1 = 23 ∨ m1 = 24 ∨ m1 = 25 ∨ m1 = 26 ∨ m1 = 27 ∨ m1 = 28 ∨ m1 = 29 ∨ m1 = 30 ∨ m1 = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private lemma handshake_ew {ew forb : Nat} (hd : disj10 ew forb = true) (s0 s1 s2 s3 s4 : Bool) :
    (if s0 then degW ew 0 else 0) + (if s1 then degW ew 1 else 0) +
    (if s2 then degW ew 2 else 0) + (if s3 then degW ew 3 else 0) +
    (if s4 then degW ew 4 else 0) ≤
    (if !s0 then degW ew 0 else 0) + (if !s1 then degW ew 1 else 0) +
    (if !s2 then degW ew 2 else 0) + (if !s3 then degW ew 3 else 0) +
    (if !s4 then degW ew 4 else 0) +
    2 * (b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
         b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
         b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
         b2n (s1 && s4 && !bit forb 6) + b2n (s2 && s3 && !bit forb 7) +
         b2n (s2 && s4 && !bit forb 8) + b2n (s3 && s4 && !bit forb 9)) := by
  unfold disj10 at hd
  simp only [Bool.and_eq_true] at hd
  have h1 : ∀ a b e f : Bool, (!(e && f)) = true →
      (if a then b2n e else 0) + (if b then b2n e else 0) ≤
      (if !a then b2n e else 0) + (if !b then b2n e else 0) + 2 * b2n (a && b && !f) := by
    intro a b e f h; cases a <;> cases b <;> cases e <;> cases f <;> simp_all [b2n]
  have g0 := h1 s0 s1 (bit ew 0) (bit forb 0) hd.1.1.1.1.1.1.1.1.1
  have g1 := h1 s0 s2 (bit ew 1) (bit forb 1) hd.1.1.1.1.1.1.1.1.2
  have g2 := h1 s0 s3 (bit ew 2) (bit forb 2) hd.1.1.1.1.1.1.1.2
  have g3 := h1 s0 s4 (bit ew 3) (bit forb 3) hd.1.1.1.1.1.1.2
  have g4 := h1 s1 s2 (bit ew 4) (bit forb 4) hd.1.1.1.1.1.2
  have g5 := h1 s1 s3 (bit ew 5) (bit forb 5) hd.1.1.1.1.2
  have g6 := h1 s1 s4 (bit ew 6) (bit forb 6) hd.1.1.1.2
  have g7 := h1 s2 s3 (bit ew 7) (bit forb 7) hd.1.1.2
  have g8 := h1 s2 s4 (bit ew 8) (bit forb 8) hd.1.2
  have g9 := h1 s3 s4 (bit ew 9) (bit forb 9) hd.2
  have sp : ∀ (s : Bool) (a b c d : Nat),
      (if s then a + b + c + d else 0) =
      (if s then a else 0) + (if s then b else 0) + (if s then c else 0) + (if s then d else 0) := by
    intro s a b c d; cases s <;> simp
  simp only [degW]
  rw [sp s0, sp s1, sp s2, sp s3, sp s4, sp (!s0), sp (!s1), sp (!s2), sp (!s3), sp (!s4)]
  omega

private lemma rel_arith_le {r0m r1m r2m r3m r4m r0 r1 r2 r3 r4 nw0m nw1m nw2m nw3m nw4m nw0 nw1 nw2 nw3 nw4
    p0 p1 p2 p3 p4 ex0m ex1m ex0 ex1 covU0 Rmin R : Nat}
    (h0 : r0m ≤ r0) (h1 : r1m ≤ r1) (h2 : r2m ≤ r2) (h3 : r3m ≤ r3) (h4 : r4m ≤ r4)
    (n0 : nw0m ≤ nw0) (n1 : nw1m ≤ nw1) (n2 : nw2m ≤ nw2) (n3 : nw3m ≤ nw3) (n4 : nw4m ≤ nw4)
    (hx0 : ex0m ≤ ex0) (hx1 : ex1m ≤ ex1) (hR : Rmin ≤ R)
    (hsum : 8 + ((r0 + 1 + p0) + (r1 + 1 + p1) + (r2 + p2) + (r3 + p3) + (r4 + p4)) + ex0 + ex1 +
      (6 + (nw0 + nw1 + nw2 + nw3 + nw4) + max (p0 + p1 + p2 + p3 + p4) ((nw0 + nw1 + nw2 + nw3 + nw4) + 2 * covU0)) +
      6 * (R + 2) ≤ 126) :
    14 + ((r0m + 1 + p0) + (r1m + 1 + p1) + (r2m + p2) + (r3m + p3) + (r4m + p4)) + ex0m + ex1m +
      (nw0m + nw1m + nw2m + nw3m + nw4m) +
      max (p0 + p1 + p2 + p3 + p4) ((nw0m + nw1m + nw2m + nw3m + nw4m) + 2 * covU0) +
      6 * (Rmin + 2) ≤ 126 := by omega

private lemma hs_arith_le {r0m r1m r2m r3m r4m r0 r1 r2 r3 r4 nw0m nw1m nw2m nw3m nw4m nw0 nw1 nw2 nw3 nw4
    p0 p1 p2 p3 p4 ex0m ex1m ex0 ex1 covU0 Rmin R
    c0 c1 c2' c3 c4 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 freeInS : Nat}
    (h0 : r0m ≤ r0) (h1 : r1m ≤ r1) (h2 : r2m ≤ r2) (h3 : r3m ≤ r3) (h4 : r4m ≤ r4)
    (n0 : nw0m ≤ nw0) (n1 : nw1m ≤ nw1) (n2 : nw2m ≤ nw2) (n3 : nw3m ≤ nw3) (n4 : nw4m ≤ nw4)
    (hx0 : ex0m ≤ ex0) (hx1 : ex1m ≤ ex1) (hR : Rmin ≤ R)
    (ht0 : nw0 + r0 = r0m + 5 * c0 - a0 + b0 ∧ a0 ≤ 5 * c0)
    (ht1 : nw1 + r1 = r1m + 5 * c1 - a1 + b1 ∧ a1 ≤ 5 * c1)
    (ht2 : nw2 + r2 = r2m + 5 * c2' - a2 + b2 ∧ a2 ≤ 5 * c2')
    (ht3 : nw3 + r3 = r3m + 5 * c3 - a3 + b3 ∧ a3 ≤ 5 * c3)
    (ht4 : nw4 + r4 = r4m + 5 * c4 - a4 + b4 ∧ a4 ≤ 5 * c4)
    (hhs : a0 + a1 + a2 + a3 + a4 ≤ b0 + b1 + b2 + b3 + b4 + 2 * freeInS)
    (hsum : 8 + ((r0 + 1 + p0) + (r1 + 1 + p1) + (r2 + p2) + (r3 + p3) + (r4 + p4)) + ex0 + ex1 +
      (6 + (nw0 + nw1 + nw2 + nw3 + nw4) + max (p0 + p1 + p2 + p3 + p4) ((nw0 + nw1 + nw2 + nw3 + nw4) + 2 * covU0)) +
      6 * (R + 2) ≤ 126) :
    14 + ((r0m + 1 + p0) + (r1m + 1 + p1) + (r2m + p2) + (r3m + p3) + (r4m + p4)) + ex0m + ex1m +
      max (nw0m + nw1m + nw2m + nw3m + nw4m) (5 * (c0 + c1 + c2' + c3 + c4) - 2 * freeInS) +
      max (p0 + p1 + p2 + p3 + p4) ((nw0m + nw1m + nw2m + nw3m + nw4m) + 2 * covU0) +
      6 * (Rmin + 2) ≤ 126 := by omega

private lemma checkM0_sound {m0 m1 ew p0 p1 p2 p3 p4 bm R : Nat}
    (hm1 : m1 ≤ 31) (hm1b1 : bit m1 1 = false) (hm1p : pop5 m1 ≤ 4)
    (hord : pop5 m0 ≤ pop5 m1)
    (hov : b2n (bit m0 0 && bit m1 0) + b2n (bit m0 1 && bit m1 1) +
           b2n (bit m0 2 && bit m1 2) + b2n (bit m0 3 && bit m1 3) +
           b2n (bit m0 4 && bit m1 4) ≤ 1)
    (hew : ew ≤ 1023)
    (hd0 : disj10 ew (maskForb m0) = true) (hd1 : disj10 ew (maskForb m1) = true)
    (_he0 : degW ew 0 + 1 ≤ min 9 (11 - 2 * (b2n (bit m0 0) + b2n (bit m1 0))))
    (_he1 : degW ew 1 + 1 ≤ min 9 (11 - 2 * (b2n (bit m0 1) + b2n (bit m1 1))))
    (_he2 : degW ew 2 ≤ min 9 (11 - 2 * (b2n (bit m0 2) + b2n (bit m1 2))))
    (_he3 : degW ew 3 ≤ min 9 (11 - 2 * (b2n (bit m0 3) + b2n (bit m1 3))))
    (_he4 : degW ew 4 ≤ min 9 (11 - 2 * (b2n (bit m0 4) + b2n (bit m1 4))))
    (hp0 : p0 ≤ maxPzW (b2n (bit m0 0) + b2n (bit m1 0)) (degW ew 0) 1)
    (hp1 : p1 ≤ maxPzW (b2n (bit m0 1) + b2n (bit m1 1)) (degW ew 1) 1)
    (hp2 : p2 ≤ maxPzW (b2n (bit m0 2) + b2n (bit m1 2)) (degW ew 2) 0)
    (hp3 : p3 ≤ maxPzW (b2n (bit m0 3) + b2n (bit m1 3)) (degW ew 3) 0)
    (hp4 : p4 ≤ maxPzW (b2n (bit m0 4) + b2n (bit m1 4)) (degW ew 4) 0)
    (hbm : bm ≤ 3) (hRlo : 5 ≤ R) (hRhi : R ≤ 11)
    (hst : checkState m0 m1 ew p0 p1 p2 p3 p4 bm R = true) :
    checkM0 m0 = true := by
  set forb := or10 (maskForb m0) (maskForb m1)
  have hd_forb : disj10 ew forb = true := disj10_or10 hd0 hd1
  have hfd := degW_le_freeDeg hd_forb
  set e0 := degW ew 0; set e1 := degW ew 1; set e2 := degW ew 2; set e3 := degW ew 3; set e4 := degW ew 4
  set fd0 := freeDeg forb 0; set fd1 := freeDeg forb 1; set fd2 := freeDeg forb 2
  set fd3 := freeDeg forb 3; set fd4 := freeDeg forb 4
  set r0 := max e0 (if 0 < p0 then 5 else 0)
  set r1 := max e1 (if 0 < p1 then 5 else 0)
  set r2 := max e2 (if 0 < p2 then 5 else 0)
  set r3 := max e3 (if 0 < p3 then 5 else 0)
  set r4 := max e4 (if 0 < p4 then 5 else 0)
  set r0m := if 0 < p0 then 5 else 0
  set r1m := if 0 < p1 then 5 else 0
  set r2m := if 0 < p2 then 5 else 0
  set r3m := if 0 < p3 then 5 else 0
  set r4m := if 0 < p4 then 5 else 0
  set P := p0 + p1 + p2 + p3 + p4
  set t0 := 3 - pop5 m0; set t1 := 3 - pop5 m1
  set c2B := c2 t0 + c2 t1
  set bu0 := 1 + b2n (bit m1 0); set bu1 := 1 + b2n (bit m0 1)
  set cap0 := min (if 0 < p0 then 8 else 9) (11 - 2 * (b2n (bit m0 0) + b2n (bit m1 0)))
  set cap1 := min (if 0 < p1 then 8 else 9) (11 - 2 * (b2n (bit m0 1) + b2n (bit m1 1)))
  set covU0 := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
  set ex0 := if bit bm 0 then 0 else max (1 + p0) (2 * (bu0 + 5) + r0 - 11) - (1 + p0)
  set ex1 := if bit bm 1 then 0 else max (1 + p1) (2 * (bu1 + 5) + r1 - 11) - (1 + p1)
  set ex0m := if bit bm 0 then 0 else max (1 + p0) (2 * (bu0 + 5) + r0m - 11) - (1 + p0)
  set ex1m := if bit bm 1 then 0 else max (1 + p1) (2 * (bu1 + 5) + r1m - 11) - (1 + p1)
  set okB0 : Bool := if bit bm 0 then true else (bu0 + 5 ≤ 7 && r0 + max (1 + p0) (2 * (bu0 + 5) + r0 - 11) ≤ cap0)
  set okB1 : Bool := if bit bm 1 then true else (bu1 + 5 ≤ 7 && r1 + max (1 + p1) (2 * (bu1 + 5) + r1 - 11) ≤ cap1)
  unfold checkState at hst
  change (if r0 - e0 + p0 > 6 || r1 - e1 + p1 > 6 || r2 - e2 + p2 > 6 || r3 - e3 + p3 > 6 || r4 - e4 + p4 > 6 then false
    else if P > 13 then false
    else if !okB0 || !okB1 then false
    else decide (c2B + dp5 P R ≤ 15 &&
      (8 + ((r0 + 1 + p0) + (r1 + 1 + p1) + (r2 + p2) + (r3 + p3) + (r4 + p4)) + ex0 + ex1 +
        (6 + ((r0 - e0) + (r1 - e1) + (r2 - e2) + (r3 - e3) + (r4 - e4)) +
          max P (((r0 - e0) + (r1 - e1) + (r2 - e2) + (r3 - e3) + (r4 - e4)) + 2 * covU0))) +
        6 * (R + 2) ≤ 126)) = true at hst
  have h6 : ¬((r0 - e0 + p0 > 6 || r1 - e1 + p1 > 6 || r2 - e2 + p2 > 6 || r3 - e3 + p3 > 6 || r4 - e4 + p4 > 6) = true) := by
    intro h; rw [if_pos h] at hst; exact Bool.false_ne_true hst
  rw [if_neg h6] at hst
  have hP13 : ¬(P > 13) := by intro h; rw [if_pos h] at hst; exact Bool.false_ne_true hst
  rw [if_neg hP13] at hst
  have hokB : ¬((!okB0 || !okB1) = true) := by intro h; rw [if_pos h] at hst; exact Bool.false_ne_true hst
  rw [if_neg hokB, decide_eq_true_eq] at hst
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨hc2_dp5, hsumPd_le⟩ := hst
  have h6_all : r0 - e0 + p0 ≤ 6 ∧ r1 - e1 + p1 ≤ 6 ∧ r2 - e2 + p2 ≤ 6 ∧ r3 - e3 + p3 ≤ 6 ∧ r4 - e4 + p4 ≤ 6 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h6
    exact ⟨h6.1.1.1.1, h6.1.1.1.2, h6.1.1.2, h6.1.2, h6.2⟩
  have hP_le13 : P ≤ 13 := Nat.not_lt.mp hP13
  have hokB_both : okB0 = true ∧ okB1 = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hokB
    exact hokB
  have hc2B_le15 : c2B ≤ 15 := le_trans (Nat.le_add_right _ _) hc2_dp5
  set Rmin := minR c2B P
  have hRmin_le : Rmin ≤ R := minR_le_R hc2B_le15 hP_le13 hRlo hRhi hc2_dp5
  have hp0' : p0 ≤ maxPzW (b2n (bit m0 0) + b2n (bit m1 0)) fd0 1 := hp0.trans (maxPzW_mono hfd.1 (hfd.2.2.2.2.2.1.trans (by decide)))
  have hp1' : p1 ≤ maxPzW (b2n (bit m0 1) + b2n (bit m1 1)) fd1 1 := hp1.trans (maxPzW_mono hfd.2.1 (hfd.2.2.2.2.2.2.1.trans (by decide)))
  have hp2' : p2 ≤ maxPzW (b2n (bit m0 2) + b2n (bit m1 2)) fd2 0 := hp2.trans (maxPzW_mono hfd.2.2.1 (hfd.2.2.2.2.2.2.2.1.trans (by decide)))
  have hp3' : p3 ≤ maxPzW (b2n (bit m0 3) + b2n (bit m1 3)) fd3 0 := hp3.trans (maxPzW_mono hfd.2.2.2.1 (hfd.2.2.2.2.2.2.2.2.1.trans (by decide)))
  have hp4' : p4 ≤ maxPzW (b2n (bit m0 4) + b2n (bit m1 4)) fd4 0 := hp4.trans (maxPzW_mono hfd.2.2.2.2.1 (hfd.2.2.2.2.2.2.2.2.2.trans (by decide)))
  have hr_ge_m : ∀ (e fd p : Nat), e ≤ fd → fd ≤ 4 →
      (if 0 < p then 5 else 0) ≤ max e (if 0 < p then 5 else 0) ∧
      (if 0 < p then 5 - fd else 0) ≤ max e (if 0 < p then 5 else 0) - e := by
    intro e fd p h1 h2; split_ifs <;> omega
  have hrm0 := hr_ge_m e0 fd0 p0 hfd.1 hfd.2.2.2.2.2.1
  have hrm1 := hr_ge_m e1 fd1 p1 hfd.2.1 hfd.2.2.2.2.2.2.1
  have hrm2 := hr_ge_m e2 fd2 p2 hfd.2.2.1 hfd.2.2.2.2.2.2.2.1
  have hrm3 := hr_ge_m e3 fd3 p3 hfd.2.2.2.1 hfd.2.2.2.2.2.2.2.2.1
  have hrm4 := hr_ge_m e4 fd4 p4 hfd.2.2.2.2.1 hfd.2.2.2.2.2.2.2.2.2
  have hex0_le : ex0m ≤ ex0 := by
    dsimp only [ex0m, ex0]; cases bit bm 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.sub_le_sub_right (max_le_max_left _ (Nat.sub_le_sub_right (Nat.add_le_add_left hrm0.1 _) _)) _
    · simp only [↓reduceIte]; exact le_rfl
  have hex1_le : ex1m ≤ ex1 := by
    dsimp only [ex1m, ex1]; cases bit bm 1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.sub_le_sub_right (max_le_max_left _ (Nat.sub_le_sub_right (Nat.add_le_add_left hrm1.1 _) _)) _
    · simp only [↓reduceIte]; exact le_rfl
  have hokB0m : (if bit bm 0 then true else (Nat.ble (bu0 + 5) 7 && Nat.ble (r0m + max (1 + p0) (2 * (bu0 + 5) + r0m - 11)) cap0)) = true := by
    have h0 := hokB_both.1; dsimp only [okB0] at h0
    cases hb : bit bm 0
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h0 ⊢
      exact ⟨h0.1, le_trans (Nat.add_le_add hrm0.1 (max_le_max_left _ (Nat.sub_le_sub_right (Nat.add_le_add_left hrm0.1 _) _))) h0.2⟩
    · simp
  have hokB1m : (if bit bm 1 then true else (Nat.ble (bu1 + 5) 7 && Nat.ble (r1m + max (1 + p1) (2 * (bu1 + 5) + r1m - 11)) cap1)) = true := by
    have h1 := hokB_both.2; dsimp only [okB1] at h1
    cases hb : bit bm 1
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h1 ⊢
      exact ⟨h1.1, le_trans (Nat.add_le_add hrm1.1 (max_le_max_left _ (Nat.sub_le_sub_right (Nat.add_le_add_left hrm1.1 _) _))) h1.2⟩
    · simp
  set nw0m := if 0 < p0 then 5 - fd0 else 0
  set nw1m := if 0 < p1 then 5 - fd1 else 0
  set nw2m := if 0 < p2 then 5 - fd2 else 0
  set nw3m := if 0 < p3 then 5 - fd3 else 0
  set nw4m := if 0 < p4 then 5 - fd4 else 0
  set eRYWm := nw0m + nw1m + nw2m + nw3m + nw4m
  set basePdW := (r0m + 1 + p0) + (r1m + 1 + p1) + (r2m + p2) + (r3m + p3) + (r4m + p4)
  have hrel_le : 14 + basePdW + ex0m + ex1m + eRYWm + max P (eRYWm + 2 * covU0) + 6 * (Rmin + 2) ≤ 126 :=
    rel_arith_le hrm0.1 hrm1.1 hrm2.1 hrm3.1 hrm4.1 hrm0.2 hrm1.2 hrm2.2 hrm3.2 hrm4.2 hex0_le hex1_le hRmin_le hsumPd_le
  have hhs := handshake_ew hd_forb (decide (0 < p0)) (decide (0 < p1)) (decide (0 < p2)) (decide (0 < p3)) (decide (0 < p4))
  have hterm_eq : ∀ (e p : Nat), e ≤ 4 →
      (max e (if 0 < p then 5 else 0) - e) + max e (if 0 < p then 5 else 0) =
      (if 0 < p then 5 else 0) + 5 * b2n (decide (0 < p)) - (if decide (0 < p) then e else 0) +
        (if !decide (0 < p) then e else 0) ∧
      (if decide (0 < p) then e else 0) ≤ 5 * b2n (decide (0 < p)) := by
    intro e p he
    by_cases hp : 0 < p
    · simp [hp, b2n]; omega
    · simp [hp, b2n]
  have ht0 := hterm_eq e0 p0 (hfd.1.trans hfd.2.2.2.2.2.1)
  have ht1 := hterm_eq e1 p1 (hfd.2.1.trans hfd.2.2.2.2.2.2.1)
  have ht2 := hterm_eq e2 p2 (hfd.2.2.1.trans hfd.2.2.2.2.2.2.2.1)
  have ht3 := hterm_eq e3 p3 (hfd.2.2.2.1.trans hfd.2.2.2.2.2.2.2.2.1)
  have ht4 := hterm_eq e4 p4 (hfd.2.2.2.2.1.trans hfd.2.2.2.2.2.2.2.2.2)
  set s0 := decide (0 < p0); set s1 := decide (0 < p1); set s2 := decide (0 < p2)
  set s3 := decide (0 < p3); set s4 := decide (0 < p4)
  set freeInS :=
    b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
    b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
    b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
    b2n (s1 && s4 && !bit forb 6) + b2n (s2 && s3 && !bit forb 7) +
    b2n (s2 && s4 && !bit forb 8) + b2n (s3 && s4 && !bit forb 9)
  set cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
  have hhs_le : 14 + basePdW + ex0m + ex1m + max eRYWm (5 * cntS - 2 * freeInS) + max P (eRYWm + 2 * covU0) + 6 * (Rmin + 2) ≤ 126 :=
    hs_arith_le hrm0.1 hrm1.1 hrm2.1 hrm3.1 hrm4.1 hrm0.2 hrm1.2 hrm2.2 hrm3.2 hrm4.2 hex0_le hex1_le hRmin_le
      ht0 ht1 ht2 ht3 ht4 hhs hsumPd_le
  have hew_ex : checkEwExact forb bu0 bu1 cap0 cap1 covU0 p0 p1 p2 p3 p4 P bm Rmin = true := by
    unfold checkEwExact
    refine anyRange_eq_true (Nat.zero_le _) hew ?_
    rw [if_neg (by simp [hd_forb])]
    change (if 6 < r0 - e0 + p0 || 6 < r1 - e1 + p1 || 6 < r2 - e2 + p2 || 6 < r3 - e3 + p3 || 6 < r4 - e4 + p4 then false
      else
        let okB0 := if bit bm 0 then true else (Nat.ble (bu0 + 5) 7 && Nat.ble (r0 + max (1 + p0) (2 * (bu0 + 5) + r0 - 11)) cap0)
        let okB1 := if bit bm 1 then true else (Nat.ble (bu1 + 5) 7 && Nat.ble (r1 + max (1 + p1) (2 * (bu1 + 5) + r1 - 11)) cap1)
        if !okB0 || !okB1 then false
        else Nat.ble (8 + ((r0 + 1 + p0) + (r1 + 1 + p1) + (r2 + p2) + (r3 + p3) + (r4 + p4)) + ex0 + ex1 +
          (6 + ((r0 - e0) + (r1 - e1) + (r2 - e2) + (r3 - e3) + (r4 - e4)) +
            max P (((r0 - e0) + (r1 - e1) + (r2 - e2) + (r3 - e3) + (r4 - e4)) + 2 * covU0)) +
          6 * (Rmin + 2)) 126) = true
    rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨⟨⟨⟨h6_all.1, h6_all.2.1⟩, h6_all.2.2.1⟩, h6_all.2.2.2.1⟩, h6_all.2.2.2.2⟩)]
    have hok0e : (if bit bm 0 then true else (Nat.ble (bu0 + 5) 7 && Nat.ble (r0 + max (1 + p0) (2 * (bu0 + 5) + r0 - 11)) cap0)) = true := by
      have h0 := hokB_both.1; dsimp only [okB0] at h0
      cases hb : bit bm 0
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h0 ⊢; exact h0
      · simp
    have hok1e : (if bit bm 1 then true else (Nat.ble (bu1 + 5) 7 && Nat.ble (r1 + max (1 + p1) (2 * (bu1 + 5) + r1 - 11)) cap1)) = true := by
      have h1 := hokB_both.2; dsimp only [okB1] at h1
      cases hb : bit bm 1
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h1 ⊢; exact h1
      · simp
    rw [if_neg (by simp [hok0e, hok1e]), Nat.ble_eq]
    exact hsumPd_le.trans' (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hRmin_le 2)) _)
  -- Now step through checkM0 cleanly using our set variables
  unfold checkM0
  refine anyRange_eq_true (Nat.zero_le _) hm1 ?_
  unfold checkM0M1
  have hcond1 : (bit m1 1 || 4 < pop5 m1 || pop5 m1 < pop5 m0 ||
      1 < b2n (bit m0 0 && bit m1 0) + b2n (bit m0 1 && bit m1 1) +
          b2n (bit m0 2 && bit m1 2) + b2n (bit m0 3 && bit m1 3) +
          b2n (bit m0 4 && bit m1 4)) = false := by
    simp only [hm1b1, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    exact ⟨⟨hm1p, hord⟩, by simpa only [hm1b1] using hov⟩
  rw [if_neg (by simp [hcond1])]
  dsimp only
  rw [if_neg (by simp only [not_lt]; exact hc2B_le15)]
  refine anyRange_eq_true (Nat.zero_le _) hbm ?_
  refine anyRange_eq_true (Nat.zero_le _) hp0' ?_
  have hp0c : 0 < p0 → 5 - fd0 + p0 ≤ 6 := fun hp => by
    have h' := hrm0.2; have h6' := h6_all.1
    dsimp only [nw0m, r0] at h' h6'; simp only [hp, ↓reduceIte] at h' h6'
    exact (Nat.add_le_add_right h' p0).trans h6'
  rw [if_neg (by
    intro h
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact Nat.not_lt.mpr (hp0c (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1))
        (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2)
    · exact Bool.false_ne_true (((Bool.not_eq_true' _).mp h2).symm.trans hokB0m))]
  refine anyRange_eq_true (Nat.zero_le _) hp1' ?_
  have hp1c : 0 < p1 → 5 - fd1 + p1 ≤ 6 := fun hp => by
    have h' := hrm1.2; have h6' := h6_all.2.1
    dsimp only [nw1m, r1] at h' h6'; simp only [hp, ↓reduceIte] at h' h6'
    exact (Nat.add_le_add_right h' p1).trans h6'
  rw [if_neg (by
    intro h
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact Nat.not_lt.mpr (hp1c (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1))
        (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2)
    · exact Bool.false_ne_true (((Bool.not_eq_true' _).mp h2).symm.trans hokB1m))]
  refine anyRange_eq_true (Nat.zero_le _) hp2' ?_
  have hp2c : 0 < p2 → 5 - fd2 + p2 ≤ 6 := fun hp => by
    have h' := hrm2.2; have h6' := h6_all.2.2.1
    dsimp only [nw2m, r2] at h' h6'; simp only [hp, ↓reduceIte] at h' h6'
    exact (Nat.add_le_add_right h' p2).trans h6'
  rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt]; exact hp2c)]
  refine anyRange_eq_true (Nat.zero_le _) hp3' ?_
  have hp3c : 0 < p3 → 5 - fd3 + p3 ≤ 6 := fun hp => by
    have h' := hrm3.2; have h6' := h6_all.2.2.2.1
    dsimp only [nw3m, r3] at h' h6'; simp only [hp, ↓reduceIte] at h' h6'
    exact (Nat.add_le_add_right h' p3).trans h6'
  rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt]; exact hp3c)]
  refine anyRange_eq_true (Nat.zero_le _) hp4' ?_
  have hp4c : 0 < p4 → 5 - fd4 + p4 ≤ 6 := fun hp => by
    have h' := hrm4.2; have h6' := h6_all.2.2.2.2
    dsimp only [nw4m, r4] at h' h6'; simp only [hp, ↓reduceIte] at h' h6'
    exact (Nat.add_le_add_right h' p4).trans h6'
  rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt]; exact hp4c)]
  apply checkP5_eq_true
  · exact hP_le13
  · exact le_trans hRmin_le hRhi
  · exact hrel_le
  · exact hhs_le
  · exact hew_ex

private lemma bit_mask5 (b0 b1 b2 b3 b4 : Bool) :
    let m := b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4
    m ≤ 31 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧ bit m 3 = b3 ∧ bit m 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma bit_mask2 (b0 b1 : Bool) :
    let m := b2n b0 + 2 * b2n b1
    m ≤ 3 ∧ bit m 0 = b0 ∧ bit m 1 = b1 := by
  cases b0 <;> cases b1 <;> decide

end B0Decide


namespace E19H4Absorb7Pd9H4_B0
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 B0Decide
open scoped Classical

private lemma b0_swap_le_eight {L M : S} (hM : QuadCore L M)
    {c : Paint M 7}
    (hr6 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {f : I} (hrx : rdeg M A x = 6)
    (hxy : ({x, y} : B) ∈ remaining M A)
    (hpyz : (({y, z} : B), f) ∈ A) (hfx : f ∉ used c A x) :
    5 ≤ rdeg M A z ∧ pd M z ≤ 8 := by
  have hge := (swap_rdeg_ge hA hmin hxy hpyz hfx).2
  have hrz_ge5 : 5 ≤ rdeg M A z := by omega
  have hrz_le6 : rdeg M A z ≤ 6 := hr6 A hA hmin z
  have hpd9 : pd M z ≤ 9 := pd_le_nine hM z
  have hsp := residual_split hA z
  refine ⟨hrz_ge5, ?_⟩
  by_cases hrz5 : rdeg M A z = 5
  · by_contra hgt
    have hacz : ac A z = 4 := by omega
    let D := insert (({x, y} : B), f) (A.erase (({y, z} : B), f))
    obtain ⟨hD, hphi, _, hDz, haczD, _, _, _⟩ := swap_tie_of_rdeg6_5 hA hrx hrz5 hxy hpyz hfx
    change Valid c D at hD
    change phi M D = phi M A at hphi
    change rdeg M D z = 6 at hDz
    change ac D z + 1 = ac A z at haczD
    have hDmin : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
    exact hno63 D hD hDmin z hDz (by omega)
  · have hrz6 : rdeg M A z = 6 := by omega
    by_contra hgt
    have hacz : ac A z = 3 := by omega
    exact hno63 A hA hmin z hrz6 hacz

private lemma b0_no_eAY {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    (hr6 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y1 y2 : V} {f : I} (hrx : rdeg M A x = 6)
    (hux : (used c A x).card = 2)
    (hy1 : ({x, y1} : B) ∈ remaining M A) (hy2 : ({x, y2} : B) ∈ remaining M A)
    (hp : (({y1, y2} : B), f) ∈ A) (hfx : f ∉ used c A x) : False := by
  obtain ⟨hr2, hpd2⟩ := b0_swap_le_eight hM hr6 hno63 hA hmin hrx hy1 hp hfx
  have hsub : (univ : Finset I) \ used c A x ⊆ used c A y2 := by
    intro col hcol
    have hcx : col ∉ used c A x := (mem_sdiff.mp hcol).2
    have hun := no_add hA hmin hy2
    exact (mem_union.mp (hun.symm ▸ mem_univ col)).resolve_left hcx
  have hc5 : 5 ≤ (used c A y2).card := by
    have hs := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux] at hs
    omega
  have huc := used_card hc hA y2
  have hdb := d_bound hM y2
  have hsp := residual_split hA y2
  omega

private lemma c2_eq_choose (n : Nat) : c2 n = n.choose 2 := by
  rw [c2, Nat.choose_two_right]

private lemma minC2_le_sum {α : Type*} [DecidableEq α] (K : Finset α) (f : α → Nat)
    (hk1 : 1 ≤ K.card) (hk3 : K.card ≤ 3) (hf : ∀ a ∈ K, f a ≤ 4) :
    minC2 K.card (∑ a ∈ K, f a) ≤ ∑ a ∈ K, c2 (f a) := by
  have hk_cases : K.card = 1 ∨ K.card = 2 ∨ K.card = 3 := by omega
  rcases hk_cases with h1 | h2 | h3
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    have ha := hf a (mem_singleton_self a)
    simp only [card_singleton, sum_singleton, minC2, c2]
    interval_cases (f a) <;> decide
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    have ha := hf a (by simp)
    have hb := hf b (by simp)
    rw [card_pair hab, sum_pair hab, sum_pair hab]
    unfold minC2 c2
    interval_cases (f a) <;> interval_cases (f b) <;> decide
  · obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := card_eq_three.mp h3
    have ha := hf a (by simp)
    have hb := hf b (by simp)
    have hd := hf d (by simp)
    have hcard : ({a, b, d} : Finset α).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, had]), card_pair hbd]
    have hsum1 : ∑ u ∈ ({a, b, d} : Finset α), f u = f a + f b + f d := by
      rw [sum_insert (by simp [hab, had]), sum_pair hbd]; omega
    have hsum2 : ∑ u ∈ ({a, b, d} : Finset α), c2 (f u) = c2 (f a) + c2 (f b) + c2 (f d) := by
      rw [sum_insert (by simp [hab, had]), sum_pair hbd]; omega
    rw [hcard, hsum1, hsum2]
    unfold minC2 c2
    interval_cases (f a) <;> interval_cases (f b) <;> interval_cases (f d) <;> decide

private lemma colCost_le_color {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} {Y W : B}
    (hY6 : Y.card = 6) (hW5 : W.card = 5)
    (hdisjYW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W)
    (hpart : insert x (Y ∪ W) = univ)
    {f : I} (hfx : f ∉ used c A x) (hpos : 1 ≤ csz c f)
    (hfullY : ∀ y ∈ Y, f ∈ used c A y)
    (hnoAY : ∀ y1 ∈ Y, ∀ y2 ∈ Y, (({y1, y2} : B), f) ∉ A) :
    let pf := (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).card
    let kf := csz c f
    pf ≤ 5 ∧ 1 ≤ kf ∧ kf ≤ 3 ∧ 2 * pf + 3 * kf ≤ 11 ∧ 6 - pf ≤ 4 * kf ∧
    colCost pf kf ≤ ∑ T ∈ cblk c f, c2 (T.1 ∩ Y).card := by
  intro pf kf
  let Af := A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1
  have hAe_form : ∀ p ∈ Af, ∃ y ∈ Y, ∃ w ∈ W, p.1 = {y, w} := by
    intro p hp
    obtain ⟨hpA, hpf, hcard1⟩ := mem_filter.mp hp
    obtain ⟨y, hy⟩ := card_eq_one.mp hcard1
    have hy_in : y ∈ p.1 ∩ Y := by rw [hy]; exact mem_singleton_self y
    obtain ⟨hyp, hyY⟩ := mem_inter.mp hy_in
    obtain ⟨z, hzy, hpz⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hzx : z ≠ x := fun h => hfx (mem_union_right _ (mem_pc.mpr ⟨p, hpA, by simp [hpz, h], hpf⟩))
    have hznotY : z ∉ Y := fun hzY => hnoAY y hyY z hzY (by
      have heq : p = ({y, z}, f) := Prod.ext hpz hpf
      exact heq ▸ hpA)
    have hzW : z ∈ W := by
      have hu : z ∈ insert x (Y ∪ W) := by rw [hpart]; exact mem_univ z
      rcases mem_insert.mp hu with rfl | hYW
      · exact (hzx rfl).elim
      · rcases mem_union.mp hYW with hzY | hzW
        · exact (hznotY hzY).elim
        · exact hzW
    exact ⟨y, hyY, z, hzW, hpz⟩
  have hdisj_Af : (Af : Set Entry).PairwiseDisjoint (fun p => p.1) := by
    intro p hp q hq hpq
    exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).2
      ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm)
  have hdisj_Tf : (cblk c f : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := by
    intro T hT U hU hTU
    by_contra hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hvT, hvU⟩ := hnd
    exact hc T U hTU ⟨v, mem_inter.mpr ⟨hvT, hvU⟩⟩
      ((mem_filter.mp hT).2.trans (mem_filter.mp hU).2.symm)
  have hdisj_AT : Disjoint (Af.biUnion fun p => p.1) ((cblk c f).biUnion fun T => T.1) := by
    rw [disjoint_left]
    intro v hv1 hv2
    obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp hv1
    obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv2
    exact disjoint_left.mp
      ((hA.1 p (mem_filter.mp hp).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hp).2.1.symm)) hvT hvp
  have hAf_card_u : (Af.biUnion fun p => p.1).card = 2 * pf := by
    rw [card_biUnion hdisj_Af]
    calc ∑ p ∈ Af, p.1.card = ∑ _p ∈ Af, 2 :=
          sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1
      _ = 2 * pf := by rw [sum_const, smul_eq_mul, mul_comm]
  have hTf_card_u : 3 * kf ≤ ((cblk c f).biUnion fun T => T.1).card := by
    rw [card_biUnion hdisj_Tf]
    calc 3 * kf = ∑ _T ∈ cblk c f, 3 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∑ T ∈ cblk c f, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
  have hnotx_u : x ∉ (Af.biUnion fun p => p.1) ∪ ((cblk c f).biUnion fun T => T.1) := by
    intro hx
    rcases mem_union.mp hx with h1 | h2
    · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp h1
      exact hfx (mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, hxp, (mem_filter.mp hp).2.1⟩))
    · obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp h2
      exact hfx (mem_union_left _ (mem_tc.mpr ⟨T, hxT, (mem_filter.mp hT).2⟩))
  have hsub11 : (Af.biUnion fun p => p.1) ∪ ((cblk c f).biUnion fun T => T.1) ⊆ (univ : Finset V).erase x := by
    intro v hv; exact mem_erase.mpr ⟨fun h => hnotx_u (h ▸ hv), mem_univ v⟩
  have h2p3k : 2 * pf + 3 * kf ≤ 11 := by
    have hc11 := card_le_card hsub11
    rw [card_union_of_disjoint hdisj_AT, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hc11
    omega
  have hpf5 : pf ≤ 5 := by omega
  have hkf3 : kf ≤ 3 := by omega
  -- Every y ∈ Y is in some p ∈ Af or some T ∈ cblk c f (since no Y-Y A-edge of color f)
  have hY_cov : Y ⊆ (Af.biUnion fun p => p.1 ∩ Y) ∪ ((cblk c f).biUnion fun T => T.1 ∩ Y) := by
    intro y hyY
    rcases mem_union.mp (hfullY y hyY) with ht | hp
    · obtain ⟨T, hyT, hTf⟩ := mem_tc.mp ht
      exact mem_union_right _ (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTf⟩, mem_inter.mpr ⟨hyT, hyY⟩⟩)
    · obtain ⟨p, hpA, hyp, hpf⟩ := mem_pc.mp hp
      obtain ⟨z, hzy, hpz⟩ := ends (pair2 (hA.1 p hpA).1) hyp
      have hznotY : z ∉ Y := fun hzY => hnoAY y hyY z hzY (by
        have heq : p = ({y, z}, f) := Prod.ext hpz hpf
        exact heq ▸ hpA)
      have hcard1 : (p.1 ∩ Y).card = 1 := by
        have heq : p.1 ∩ Y = {y} := by
          ext u; simp only [mem_inter, mem_singleton, hpz, mem_insert]
          constructor
          · rintro ⟨rfl | rfl, huY⟩
            · rfl
            · exact (hznotY huY).elim
          · rintro rfl; exact ⟨Or.inl rfl, hyY⟩
        rw [heq, card_singleton]
      exact mem_union_left _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpA, hpf, hcard1⟩, mem_inter.mpr ⟨hyp, hyY⟩⟩)
  have hdisj_AY : Disjoint (Af.biUnion fun p => p.1 ∩ Y) ((cblk c f).biUnion fun T => T.1 ∩ Y) := by
    rw [disjoint_left]
    intro v hv1 hv2
    obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp hv1
    obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv2
    exact disjoint_left.mp hdisj_AT
      (mem_biUnion.mpr ⟨p, hp, (mem_inter.mp hvp).1⟩)
      (mem_biUnion.mpr ⟨T, hT, (mem_inter.mp hvT).1⟩)
  have hAfY_card : (Af.biUnion fun p => p.1 ∩ Y).card = pf := by
    rw [card_biUnion (fun p hp q hq hpq => (hdisj_Af hp hq hpq).mono inter_subset_left inter_subset_left)]
    calc ∑ p ∈ Af, (p.1 ∩ Y).card = ∑ _p ∈ Af, 1 :=
          sum_congr rfl fun p hp => (mem_filter.mp hp).2.2
      _ = pf := by rw [sum_const, smul_eq_mul, mul_one]
  have hTfY_card : ((cblk c f).biUnion fun T => T.1 ∩ Y).card = ∑ T ∈ cblk c f, (T.1 ∩ Y).card :=
    card_biUnion (fun T hT U hU hTU => (hdisj_Tf hT hU hTU).mono inter_subset_left inter_subset_left)
  have hsubY : (Af.biUnion fun p => p.1 ∩ Y) ∪ ((cblk c f).biUnion fun T => T.1 ∩ Y) ⊆ Y := by
    intro v hv
    rcases mem_union.mp hv with h1 | h2
    · obtain ⟨_, _, hvp⟩ := mem_biUnion.mp h1; exact (mem_inter.mp hvp).2
    · obtain ⟨_, _, hvT⟩ := mem_biUnion.mp h2; exact (mem_inter.mp hvT).2
  have hYeq : (Af.biUnion fun p => p.1 ∩ Y) ∪ ((cblk c f).biUnion fun T => T.1 ∩ Y) = Y :=
    Subset.antisymm hsubY hY_cov
  have hsum_eq : ∑ T ∈ cblk c f, (T.1 ∩ Y).card = 6 - pf := by
    have hcard := congrArg Finset.card hYeq
    rw [card_union_of_disjoint hdisj_AY, hAfY_card, hTfY_card, hY6] at hcard
    omega
  have hTle4 : ∀ T ∈ cblk c f, (T.1 ∩ Y).card ≤ 4 := fun T _ =>
    (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1))
  have hs4k : 6 - pf ≤ 4 * kf := by
    rw [← hsum_eq]
    calc ∑ T ∈ cblk c f, (T.1 ∩ Y).card ≤ ∑ _T ∈ cblk c f, 4 := sum_le_sum hTle4
      _ = 4 * kf := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  have hmc : minC2 kf (6 - pf) ≤ ∑ T ∈ cblk c f, c2 (T.1 ∩ Y).card := by
    rw [← hsum_eq]
    exact minC2_le_sum (cblk c f) (fun T => (T.1 ∩ Y).card) hpos hkf3 hTle4
  have hcol : colCost pf kf = minC2 kf (6 - pf) := by
    unfold colCost
    have h1 : (5 < pf || kf == 0 || 3 < kf || 11 < 2 * pf + 3 * kf) = false := by
      cases hk : kf with
      | zero => omega
      | succ k' => simp; omega
    rw [if_neg (by simp [h1])]
  exact ⟨hpf5, hpos, hkf3, h2p3k, hs4k, by rw [hcol]; exact hmc⟩

set_option maxHeartbeats 800000 in
private lemma b0_core {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    (hr6 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x w0 w1 w2 w3 w4 : V} {i0 i1 : I} {B0 B1 : ↑(Triples M)}
    (hrx : rdeg M A x = 6) (hacx : ac A x = 2) (htdx : td M x = 0)
    (hw01 : w0 ≠ w1) (hw02 : w0 ≠ w2) (hw03 : w0 ≠ w3) (hw04 : w0 ≠ w4)
    (hw12 : w1 ≠ w2) (hw13 : w1 ≠ w3) (hw14 : w1 ≠ w4)
    (hw23 : w2 ≠ w3) (hw24 : w2 ≠ w4) (hw34 : w3 ≠ w4)
    (hw0x : w0 ≠ x) (hw1x : w1 ≠ x) (hw2x : w2 ≠ x) (hw3x : w3 ≠ x) (hw4x : w4 ≠ x)
    (hWeq : (univ : Finset V) \ insert x (nb (remaining M A) x) = {w0, w1, w2, w3, w4})
    (hi01 : i0 ≠ i1)
    (hp0 : (({x, w0} : B), i0) ∈ A) (hp1 : (({x, w1} : B), i1) ∈ A)
    (hB0c : c B0 = i0) (hB1c : c B1 = i1)
    (hord : (B0.1 ∩ {w0, w1, w2, w3, w4}).card ≤ (B1.1 ∩ {w0, w1, w2, w3, w4}).card)
    (hcanon : (w2 ∈ B0.1 → True) ∧ (w3 ∈ B0.1 → w2 ∈ B0.1) ∧ (w4 ∈ B0.1 → w3 ∈ B0.1)) :
    False := by
  let Y := nb (remaining M A) x
  let W : B := {w0, w1, w2, w3, w4}
  let F0 : Finset I := (univ : Finset I) \ {i0, i1}
  have hY6 : Y.card = 6 := by
    dsimp only [Y, remaining]; rw [nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x]; exact hrx
  have hxY : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hxW : x ∉ W := by simp [W, hw0x.symm, hw1x.symm, hw2x.symm, hw3x.symm, hw4x.symm]
  have hW5 : W.card = 5 := by
    simp [W, hw01, hw02, hw03, hw04, hw12, hw13, hw14, hw23, hw24, hw34]
  have hdisjYW : Disjoint Y W := by
    rw [disjoint_left]; intro v hvY hvW
    have hvW' : v ∈ (univ : Finset V) \ insert x Y := hWeq.symm ▸ hvW
    exact (mem_sdiff.mp hvW').2 (mem_insert_of_mem hvY)
  have hpart : insert x (Y ∪ W) = univ := by
    ext v; simp only [mem_insert, mem_union, mem_univ, iff_true]
    by_cases hvx : v = x
    · exact Or.inl hvx
    · by_cases hvY : v ∈ Y
      · exact Or.inr (Or.inl hvY)
      · refine Or.inr (Or.inr ?_)
        have hvW : v ∈ (univ : Finset V) \ insert x Y := mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩
        change v ∈ ({w0, w1, w2, w3, w4} : Finset V); rw [← hWeq]; exact hvW
  have hux_eq : used c A x = {i0, i1} := by
    have hsub : ({i0, i1} : Finset I) ⊆ used c A x := by
      intro i hi; rcases (show i = i0 ∨ i = i1 by simpa using hi) with rfl | rfl
      · exact mem_union_right _ (mem_pc.mpr ⟨_, hp0, by simp, rfl⟩)
      · exact mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩)
    have hcard : (used c A x).card = 2 := by rw [used_card hc hA x, htdx, hacx]
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hi01, hcard])).symm
  have hux2 : (used c A x).card = 2 := by rw [hux_eq, card_pair hi01]
  have hF0_eq : F0 = (univ : Finset I) \ used c A x := by rw [hux_eq]
  have hF0_5 : F0.card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hi01]
  have hfullY : ∀ y ∈ Y, ∀ f ∈ F0, f ∈ used c A y := by
    intro y hyY f hfF0
    have hfx : f ∉ used c A x := by rw [hux_eq]; exact (mem_sdiff.mp hfF0).2
    have hun := no_add hA hmin (mem_nb.mp hyY)
    exact (mem_union.mp (hun.symm ▸ mem_univ f)).resolve_left hfx
  have hnoAY : ∀ f ∈ F0, ∀ y1 ∈ Y, ∀ y2 ∈ Y, (({y1, y2} : B), f) ∉ A := by
    intro f hfF0 y1 hy1 y2 hy2 hp
    have hfx : f ∉ used c A x := by rw [hux_eq]; exact (mem_sdiff.mp hfF0).2
    exact b0_no_eAY hM hc hr6 hno63 hA hmin hrx hux2 (mem_nb.mp hy1) (mem_nb.mp hy2) hp hfx
  -- Disjointness of B0 from {x, w0} and B1 from {x, w1}
  have hw0B0 : w0 ∉ B0.1 := fun h => disjoint_left.mp ((hA.1 _ hp0).2 B0 hB0c) h (by simp)
  have hw1B1 : w1 ∉ B1.1 := fun h => disjoint_left.mp ((hA.1 _ hp1).2 B1 hB1c) h (by simp)
  have hxB0 : x ∉ B0.1 := fun h => disjoint_left.mp ((hA.1 _ hp0).2 B0 hB0c) h (by simp)
  have hxB1 : x ∉ B1.1 := fun h => disjoint_left.mp ((hA.1 _ hp1).2 B1 hB1c) h (by simp)
  -- Encode m0, m1 as 5-bit masks on W = {w0,w1,w2,w3,w4}
  let m0 := b2n (decide (w0 ∈ B0.1)) + 2 * b2n (decide (w1 ∈ B0.1)) +
            4 * b2n (decide (w2 ∈ B0.1)) + 8 * b2n (decide (w3 ∈ B0.1)) + 16 * b2n (decide (w4 ∈ B0.1))
  let m1 := b2n (decide (w0 ∈ B1.1)) + 2 * b2n (decide (w1 ∈ B1.1)) +
            4 * b2n (decide (w2 ∈ B1.1)) + 8 * b2n (decide (w3 ∈ B1.1)) + 16 * b2n (decide (w4 ∈ B1.1))
  have hm0_bits := bit_mask5 (decide (w0 ∈ B0.1)) (decide (w1 ∈ B0.1)) (decide (w2 ∈ B0.1)) (decide (w3 ∈ B0.1)) (decide (w4 ∈ B0.1))
  have hm1_bits := bit_mask5 (decide (w0 ∈ B1.1)) (decide (w1 ∈ B1.1)) (decide (w2 ∈ B1.1)) (decide (w3 ∈ B1.1)) (decide (w4 ∈ B1.1))
  have hm0_canon : m0 = 0 ∨ m0 = 2 ∨ m0 = 4 ∨ m0 = 6 ∨ m0 = 12 ∨ m0 = 14 ∨ m0 = 28 ∨ m0 = 30 := by
    have h0 : decide (w0 ∈ B0.1) = false := decide_eq_false hw0B0
    by_cases h1 : w1 ∈ B0.1 <;> by_cases h2 : w2 ∈ B0.1 <;> by_cases h3 : w3 ∈ B0.1 <;> by_cases h4 : w4 ∈ B0.1
    all_goals
      first
      | (exfalso; exact h2 (hcanon.2.1 h3))
      | (exfalso; exact h3 (hcanon.2.2 h4))
      | simp [m0, b2n, h0, h1, h2, h3, h4]
  have hpop_eq : ∀ (T : B),
      (T ∩ W).card = b2n (decide (w0 ∈ T)) + b2n (decide (w1 ∈ T)) + b2n (decide (w2 ∈ T)) +
                     b2n (decide (w3 ∈ T)) + b2n (decide (w4 ∈ T)) := by
    intro T
    have h1 : (T ∩ W).card = ∑ w ∈ W, if w ∈ T then 1 else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_comm, card_eq_sum_ones]
    rw [h1]
    simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
      sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
      sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
      sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton, b2n]
    by_cases c0 : w0 ∈ T <;> by_cases c1 : w1 ∈ T <;> by_cases c2 : w2 ∈ T <;>
    by_cases c3 : w3 ∈ T <;> by_cases c4 : w4 ∈ T <;> simp [c0, c1, c2, c3, c4] <;> omega
  have hpop0 : pop5 m0 = (B0.1 ∩ W).card := by
    rw [pop5, hm0_bits.2.1, hm0_bits.2.2.1, hm0_bits.2.2.2.1, hm0_bits.2.2.2.2.1, hm0_bits.2.2.2.2.2, hpop_eq B0.1]
  have hpop1 : pop5 m1 = (B1.1 ∩ W).card := by
    rw [pop5, hm1_bits.2.1, hm1_bits.2.2.1, hm1_bits.2.2.2.1, hm1_bits.2.2.2.2.1, hm1_bits.2.2.2.2.2, hpop_eq B1.1]
  have hB0_le4 : B0.1.card ≤ 4 := QuadFrame.maxSize hL B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
  have hB1_le4 : B1.1.card ≤ 4 := QuadFrame.maxSize hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)
  have hpop1_le4 : pop5 m1 ≤ 4 := by rw [hpop1]; exact (card_le_card inter_subset_left).trans hB1_le4
  have hord_pop : pop5 m0 ≤ pop5 m1 := by rw [hpop0, hpop1]; exact hord
  have hB0_ne_B1 : B0.1 ≠ B1.1 := fun h => hi01 (hB0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hB1c))
  have hov_le1 : b2n (bit m0 0 && bit m1 0) + b2n (bit m0 1 && bit m1 1) +
      b2n (bit m0 2 && bit m1 2) + b2n (bit m0 3 && bit m1 3) +
      b2n (bit m0 4 && bit m1 4) ≤ 1 := by
    have hlin := QuadFrame.linear hL B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
      B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1) hB0_ne_B1
    have hsub := card_le_card (inter_subset_left (s₁ := B0.1 ∩ B1.1) (s₂ := W))
    have heq := hpop_eq (B0.1 ∩ B1.1)
    rw [hm0_bits.2.1, hm0_bits.2.2.1, hm0_bits.2.2.2.1, hm0_bits.2.2.2.2.1, hm0_bits.2.2.2.2.2,
        hm1_bits.2.1, hm1_bits.2.2.1, hm1_bits.2.2.2.1, hm1_bits.2.2.2.2.1, hm1_bits.2.2.2.2.2]
    have hconv : ∀ w, b2n (decide (w ∈ B0.1) && decide (w ∈ B1.1)) = b2n (decide (w ∈ B0.1 ∩ B1.1)) := by
      intro w; by_cases h1 : w ∈ B0.1 <;> by_cases h2 : w ∈ B1.1 <;> simp [h1, h2, b2n]
    simp only [hconv]
    omega
  -- Encode ew: 10 R-edges inside W
  let E := remaining M A
  let ew :=
    b2n (decide (({w0, w1} : B) ∈ E)) + 2 * b2n (decide (({w0, w2} : B) ∈ E)) +
    4 * b2n (decide (({w0, w3} : B) ∈ E)) + 8 * b2n (decide (({w0, w4} : B) ∈ E)) +
    16 * b2n (decide (({w1, w2} : B) ∈ E)) + 32 * b2n (decide (({w1, w3} : B) ∈ E)) +
    64 * b2n (decide (({w1, w4} : B) ∈ E)) + 128 * b2n (decide (({w2, w3} : B) ∈ E)) +
    256 * b2n (decide (({w2, w4} : B) ∈ E)) + 512 * b2n (decide (({w3, w4} : B) ∈ E))
  have hew_bits := bit_mask10
    (decide (({w0, w1} : B) ∈ E)) (decide (({w0, w2} : B) ∈ E))
    (decide (({w0, w3} : B) ∈ E)) (decide (({w0, w4} : B) ∈ E))
    (decide (({w1, w2} : B) ∈ E)) (decide (({w1, w3} : B) ∈ E))
    (decide (({w1, w4} : B) ∈ E)) (decide (({w2, w3} : B) ∈ E))
    (decide (({w2, w4} : B) ∈ E)) (decide (({w3, w4} : B) ∈ E))
  -- Disjointness of ew from maskForb m0 and maskForb m1
  have hno_pair_T : ∀ (T : ↑(Triples M)) {u v : V}, u ≠ v → u ∈ T.1 → v ∈ T.1 → ({u, v} : B) ∉ E :=
    fun T _ _ huv hu hv he => E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM huv hu hv (mem_sdiff.mp he).1
  have hdisj_forb : ∀ (T : ↑(Triples M)) (m : Nat),
      m ≤ 31 → bit m 0 = decide (w0 ∈ T.1) → bit m 1 = decide (w1 ∈ T.1) →
      bit m 2 = decide (w2 ∈ T.1) → bit m 3 = decide (w3 ∈ T.1) → bit m 4 = decide (w4 ∈ T.1) →
      disj10 ew (maskForb m) = true := by
    intro T m hm hb0 hb1 hb2 hb3 hb4
    refine disj10_of_forall fun e he10 => ?_
    rw [bit_maskForb m hm e he10]
    interval_cases e
    · rw [hew_bits.2.2.2.2.2.2.1]; simp only [eA, eB, hb0, hb1]
      by_cases h1 : ({w0, w1} : B) ∈ E <;> by_cases h2 : w0 ∈ T.1 <;> by_cases h3 : w1 ∈ T.1
      all_goals try (exfalso; exact hno_pair_T T hw01 h2 h3 h1)
      all_goals simp [h1, h2, h3]
    · rw [hew_bits.2.2.2.2.2.2.2.1]; simp only [eA, eB, hb0, hb2]
      by_cases h1 : ({w0, w2} : B) ∈ E <;> by_cases h2 : w0 ∈ T.1 <;> by_cases h3 : w2 ∈ T.1
      all_goals try (exfalso; exact hno_pair_T T hw02 h2 h3 h1)
      all_goals simp [h1, h2, h3]
    · rw [hew_bits.2.2.2.2.2.2.2.2.1]; simp only [eA, eB, hb0, hb3]
      by_cases h1 : ({w0, w3} : B) ∈ E <;> by_cases h2 : w0 ∈ T.1 <;> by_cases h3 : w3 ∈ T.1
      all_goals try (exfalso; exact hno_pair_T T hw03 h2 h3 h1)
      all_goals simp [h1, h2, h3]
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.1]; simp only [eA, eB, hb0, hb4]
      by_cases h1 : ({w0, w4} : B) ∈ E <;> by_cases h2 : w0 ∈ T.1 <;> by_cases h3 : w4 ∈ T.1
      all_goals try (exfalso; exact hno_pair_T T hw04 h2 h3 h1)
      all_goals simp [h1, h2, h3]
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.2.1]; simp only [eA, eB, hb1, hb2]
      by_cases h1 : ({w1, w2} : B) ∈ E <;> by_cases h2 : w1 ∈ T.1 <;> by_cases h3 : w2 ∈ T.1
      all_goals try (exfalso; exact hno_pair_T T hw12 h2 h3 h1)
      all_goals simp [h1, h2, h3]
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.2.2.1]; simp only [eA, eB, hb1, hb3]
      by_cases h1 : ({w1, w3} : B) ∈ E <;> by_cases h2 : w1 ∈ T.1 <;> by_cases h3 : w3 ∈ T.1
      all_goals try (exfalso; exact hno_pair_T T hw13 h2 h3 h1)
      all_goals simp [h1, h2, h3]
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp only [eA, eB, hb1, hb4]
      by_cases h1 : ({w1, w4} : B) ∈ E <;> by_cases h2 : w1 ∈ T.1 <;> by_cases h3 : w4 ∈ T.1
      all_goals try (exfalso; exact hno_pair_T T hw14 h2 h3 h1)
      all_goals simp [h1, h2, h3]
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp only [eA, eB, hb2, hb3]
      by_cases h1 : ({w2, w3} : B) ∈ E <;> by_cases h2 : w2 ∈ T.1 <;> by_cases h3 : w3 ∈ T.1
      all_goals try (exfalso; exact hno_pair_T T hw23 h2 h3 h1)
      all_goals simp [h1, h2, h3]
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp only [eA, eB, hb2, hb4]
      by_cases h1 : ({w2, w4} : B) ∈ E <;> by_cases h2 : w2 ∈ T.1 <;> by_cases h3 : w4 ∈ T.1
      all_goals try (exfalso; exact hno_pair_T T hw24 h2 h3 h1)
      all_goals simp [h1, h2, h3]
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simp only [eA, eB, hb3, hb4]
      by_cases h1 : ({w3, w4} : B) ∈ E <;> by_cases h2 : w3 ∈ T.1 <;> by_cases h3 : w4 ∈ T.1
      all_goals try (exfalso; exact hno_pair_T T hw34 h2 h3 h1)
      all_goals simp [h1, h2, h3]
  have hd0 := hdisj_forb B0 m0 hm0_bits.1 hm0_bits.2.1 hm0_bits.2.2.1 hm0_bits.2.2.2.1 hm0_bits.2.2.2.2.1 hm0_bits.2.2.2.2.2
  have hd1 := hdisj_forb B1 m1 hm1_bits.1 hm1_bits.2.1 hm1_bits.2.2.1 hm1_bits.2.2.2.1 hm1_bits.2.2.2.2.1 hm1_bits.2.2.2.2.2
  -- Per-vertex R-degree in W and R-degree to Y
  have hnbE_card : ∀ w : V, (nb E w).card = rdeg M A w := fun w => nb_card (fun e he => pair2 (mem_sdiff.mp he).1) w
  have hnbE_part : ∀ w ∈ W, rdeg M A w = (nb E w ∩ W).card + (nb E w ∩ Y).card := by
    intro w hwW
    rw [← hnbE_card w]
    have hsub : nb E w ⊆ W ∪ Y := by
      intro u hu
      have hux : u ≠ x := fun h => by
        rw [h] at hu
        have hwu : ({x, w} : B) ∈ E := by rw [Finset.pair_comm]; exact mem_nb.mp hu
        exact disjoint_left.mp hdisjYW (mem_nb.mpr hwu) hwW
      have huAll : u ∈ insert x (Y ∪ W) := hpart ▸ mem_univ u
      rcases mem_insert.mp huAll with rfl | hYW
      · exact (hux rfl).elim
      · rcases mem_union.mp hYW with hY | hW
        · exact mem_union_right _ hY
        · exact mem_union_left _ hW
    have heq : nb E w = (nb E w ∩ W) ∪ (nb E w ∩ Y) := by
      ext u; simp only [mem_union, mem_inter]
      constructor
      · intro hu; rcases mem_union.mp (hsub hu) with hW | hY
        · exact Or.inl ⟨hu, hW⟩
        · exact Or.inr ⟨hu, hY⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    conv_lhs => rw [heq]
    exact card_union_of_disjoint (hdisjYW.symm.mono inter_subset_right inter_subset_right)
  have hnbW_card : ∀ w ∈ W, (nb E w ∩ W).card =
      (if ({w, w0} : B) ∈ E then 1 else 0) + (if ({w, w1} : B) ∈ E then 1 else 0) +
      (if ({w, w2} : B) ∈ E then 1 else 0) + (if ({w, w3} : B) ∈ E then 1 else 0) +
      (if ({w, w4} : B) ∈ E then 1 else 0) := by
    intro w _
    have h1 : (nb E w ∩ W).card = ∑ u ∈ W, if u ∈ nb E w then 1 else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_comm, card_eq_sum_ones]
    rw [h1]
    simp only [W, mem_nb, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
      sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
      sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
      sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]
    omega
  have hselfE : ∀ w : V, ({w, w} : B) ∉ E := fun w h => mem_pair_ne (mem_sdiff.mp h).1 rfl
  have he0_eq : degW ew 0 = (nb E w0 ∩ W).card := by
    rw [hew_bits.2.1, hnbW_card w0 (by simp [W]), if_neg (hselfE w0)]
    simp only [b2n, decide_eq_true_eq]; omega
  have he1_eq : degW ew 1 = (nb E w1 ∩ W).card := by
    rw [hew_bits.2.2.1, hnbW_card w1 (by simp [W]), if_neg (hselfE w1), Finset.pair_comm w1 w0]
    simp only [b2n, decide_eq_true_eq]; omega
  have he2_eq : degW ew 2 = (nb E w2 ∩ W).card := by
    rw [hew_bits.2.2.2.1, hnbW_card w2 (by simp [W]), if_neg (hselfE w2), Finset.pair_comm w2 w0, Finset.pair_comm w2 w1]
    simp only [b2n, decide_eq_true_eq]; omega
  have he3_eq : degW ew 3 = (nb E w3 ∩ W).card := by
    rw [hew_bits.2.2.2.2.1, hnbW_card w3 (by simp [W]), if_neg (hselfE w3),
        Finset.pair_comm w3 w0, Finset.pair_comm w3 w1, Finset.pair_comm w3 w2]
    simp only [b2n, decide_eq_true_eq]; omega
  have he4_eq : degW ew 4 = (nb E w4 ∩ W).card := by
    rw [hew_bits.2.2.2.2.2.1, hnbW_card w4 (by simp [W]), if_neg (hselfE w4),
        Finset.pair_comm w4 w0, Finset.pair_comm w4 w1, Finset.pair_comm w4 w2, Finset.pair_comm w4 w3]
    simp only [b2n, decide_eq_true_eq]; omega
  -- Per-vertex pz[w] = # F0 A-edges from w to Y
  let pzA (w : V) : Assign := A.filter fun p => p.2 ∈ F0 ∧ w ∈ p.1 ∧ (p.1 ∩ Y).card = 1
  let p0 := (pzA w0).card
  let p1 := (pzA w1).card
  let p2 := (pzA w2).card
  let p3 := (pzA w3).card
  let p4 := (pzA w4).card
  -- Key properties of pzA w for w ∈ W
  have hpz_props : ∀ w ∈ W,
      (0 < (pzA w).card → 5 ≤ rdeg M A w ∧ pd M w ≤ 8) ∧
      (nb E w ∩ Y).card + (pzA w).card ≤ 6 ∧
      (w = w0 → 1 + (pzA w).card ≤ ac A w) ∧
      (w = w1 → 1 + (pzA w).card ≤ ac A w) ∧
      (pzA w).card ≤ ac A w := by
    intro w hwW
    have hsub_ai : pzA w ⊆ ai A w := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1⟩
    have hle_ac : (pzA w).card ≤ ac A w := card_le_card hsub_ai
    have hba0 : w = w0 → 1 + (pzA w).card ≤ ac A w := by
      intro hw; rw [hw] at hsub_ai ⊢
      have hmem : (({x, w0} : B), i0) ∈ ai A w0 := mem_filter.mpr ⟨hp0, by simp⟩
      have hnot : (({x, w0} : B), i0) ∉ pzA w0 := fun h =>
        (mem_sdiff.mp (mem_filter.mp h).2.1).2 (by simp)
      have := card_le_card (insert_subset hmem hsub_ai)
      rw [card_insert_of_notMem hnot] at this; unfold ac; omega
    have hba1 : w = w1 → 1 + (pzA w).card ≤ ac A w := by
      intro hw; rw [hw] at hsub_ai ⊢
      have hmem : (({x, w1} : B), i1) ∈ ai A w1 := mem_filter.mpr ⟨hp1, by simp⟩
      have hnot : (({x, w1} : B), i1) ∉ pzA w1 := fun h =>
        (mem_sdiff.mp (mem_filter.mp h).2.1).2 (by simp)
      have := card_le_card (insert_subset hmem hsub_ai)
      rw [card_insert_of_notMem hnot] at this; unfold ac; omega
    have hpos_p : 0 < (pzA w).card → 5 ≤ rdeg M A w ∧ pd M w ≤ 8 := by
      intro hpos
      obtain ⟨p, hp⟩ := card_pos.mp hpos
      obtain ⟨hpA, hfF0, hwp, hcard1⟩ := mem_filter.mp hp
      obtain ⟨y, hy⟩ := card_eq_one.mp hcard1
      have hy_in : y ∈ p.1 ∩ Y := by rw [hy]; exact mem_singleton_self y
      obtain ⟨hyp, hyY⟩ := mem_inter.mp hy_in
      have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (h ▸ hyY) hwW
      have hp_eq : p.1 = {y, w} := by
        obtain ⟨z, hzy, hpz⟩ := ends (pair2 (hA.1 p hpA).1) hyp
        have hwz : w = z := by
          have : w ∈ ({y, z} : B) := hpz ▸ hwp
          rcases (show w = y ∨ w = z by simpa using this) with rfl | rfl
          · exact (hyw rfl).elim
          · rfl
        rw [hpz, hwz]
      have hfx : p.2 ∉ used c A x := by rw [hux_eq]; exact (mem_sdiff.mp hfF0).2
      have hpyw : (({y, w} : B), p.2) ∈ A := by
        have : (({y, w} : B), p.2) = p := Prod.ext hp_eq.symm rfl
        exact this ▸ hpA
      exact b0_swap_le_eight hM hr6 hno63 hA hmin hrx (mem_nb.mp hyY) hpyw hfx
    -- Also (nb E w ∩ Y).card + (pzA w).card ≤ 6 via disjoint subsets of Y
    let AYw : B := (pzA w).biUnion fun p => p.1 ∩ Y
    have hAYw_card : AYw.card = (pzA w).card := by
      have hinj : (pzA w : Set Entry).PairwiseDisjoint (fun p => p.1 ∩ Y) := by
        intro p hp q hq hpq
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro y hy1 hy2
        have hwp := (mem_filter.mp hp).2.2.1
        have hwq := (mem_filter.mp hq).2.2.1
        have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (h ▸ (mem_inter.mp hy1).2) hwW
        have hp_eq : p.1 = {y, w} := by
          obtain ⟨z, hzy, hpz⟩ := ends (pair2 (hA.1 p (mem_filter.mp hp).1).1) (mem_inter.mp hy1).1
          have hwz : w = z := by
            have : w ∈ ({y, z} : B) := hpz ▸ hwp
            rcases (show w = y ∨ w = z by simpa using this) with rfl | rfl
            · exact (hyw rfl).elim
            · rfl
          rw [hpz, hwz]
        have hq_eq : q.1 = {y, w} := by
          obtain ⟨z, hzy, hqz⟩ := ends (pair2 (hA.1 q (mem_filter.mp hq).1).1) (mem_inter.mp hy2).1
          have hwz : w = z := by
            have : w ∈ ({y, z} : B) := hqz ▸ hwq
            rcases (show w = y ∨ w = z by simpa using this) with rfl | rfl
            · exact (hyw rfl).elim
            · rfl
          rw [hqz, hwz]
        exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).1 (hp_eq.trans hq_eq.symm)
      rw [card_biUnion hinj]
      calc ∑ p ∈ pzA w, (p.1 ∩ Y).card = ∑ _p ∈ pzA w, 1 := sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.2
        _ = (pzA w).card := by rw [sum_const, smul_eq_mul, mul_one]
    have hdisj_RY_AY : Disjoint (nb E w ∩ Y) AYw := by
      rw [disjoint_left]
      intro y hy1 hy2
      obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp hy2
      have hwp := (mem_filter.mp hp).2.2.1
      have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (h ▸ (mem_inter.mp hy1).2) hwW
      have hp_eq : p.1 = {w, y} := by
        obtain ⟨z, hzy, hpz⟩ := ends (pair2 (hA.1 p (mem_filter.mp hp).1).1) (mem_inter.mp hyp).1
        have hwz : w = z := by
          have : w ∈ ({y, z} : B) := hpz ▸ hwp
          rcases (show w = y ∨ w = z by simpa using this) with rfl | rfl
          · exact (hyw rfl).elim
          · rfl
        rw [hpz, hwz, Finset.pair_comm]
      have hwyE : ({w, y} : B) ∈ E := mem_nb.mp (mem_inter.mp hy1).1
      exact (mem_sdiff.mp hwyE).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, hp_eq⟩)
    have hsubY : (nb E w ∩ Y) ∪ AYw ⊆ Y := union_subset inter_subset_right (biUnion_subset.mpr fun _ _ => inter_subset_right)
    have hle6 : (nb E w ∩ Y).card + (pzA w).card ≤ 6 := by
      rw [← hAYw_card, ← card_union_of_disjoint hdisj_RY_AY, ← hY6]
      exact card_le_card hsubY
    exact ⟨hpos_p, hle6, hba0, hba1, hle_ac⟩
  -- td lower bounds from B0, B1
  have htd_ge : ∀ w : V, b2n (decide (w ∈ B0.1)) + b2n (decide (w ∈ B1.1)) ≤ td M w := by
    intro w
    rw [← ti_card w]
    by_cases h0 : w ∈ B0.1 <;> by_cases h1 : w ∈ B1.1
    · have hsub : ({B0, B1} : Finset ↑(Triples M)) ⊆ ti (M := M) w := by
        intro T hT; rcases (show T = B0 ∨ T = B1 by simpa using hT) with rfl | rfl
        · exact mem_filter.mpr ⟨mem_attach _ _, h0⟩
        · exact mem_filter.mpr ⟨mem_attach _ _, h1⟩
      have hne : B0 ≠ B1 := fun h => hB0_ne_B1 (congrArg Subtype.val h)
      have := card_le_card hsub; rw [card_pair hne] at this; simp [b2n, h0, h1]; exact this
    · have hmem : B0 ∈ ti (M := M) w := mem_filter.mpr ⟨mem_attach _ _, h0⟩
      have := card_pos.mpr ⟨B0, hmem⟩; simp only [b2n, h0, h1, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, add_zero]; exact this
    · have hmem : B1 ∈ ti (M := M) w := mem_filter.mpr ⟨mem_attach _ _, h1⟩
      have := card_pos.mpr ⟨B1, hmem⟩; simp only [b2n, h0, h1, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, zero_add]; exact this
    · simp [b2n, h0, h1]
  -- Extract bounds for each w0..w4
  have hw_le_mp : ∀ (w : V) (ba tdw ew_w pw : Nat),
      w ∈ W → ba ≤ 1 → (ba = 1 → 1 + pw ≤ ac A w) → pw ≤ ac A w →
      tdw ≤ td M w → ew_w = (nb E w ∩ W).card → pw = (pzA w).card →
      ew_w + ba ≤ min 9 (11 - 2 * tdw) ∧ pw ≤ maxPzW tdw ew_w ba := by
    intro w ba tdw ew_w pw hwW hba1 hba_ac hpw_ac htdw hew_eq hpw_eq
    have hdb := d_bound hM w
    have hpd9 := pd_le_nine hM w
    have hsp := residual_split hA w
    have hpartw := hnbE_part w hwW
    have hp := hpz_props w hwW
    have hr6w := hr6 A hA hmin w
    have hew_le : ew_w + ba ≤ min 9 (11 - 2 * tdw) := by
      have : ba ≤ ac A w := by
        rcases (show ba = 0 ∨ ba = 1 by omega) with rfl | rfl
        · omega
        · have := hba_ac rfl; omega
      omega
    refine ⟨hew_le, ?_⟩
    by_cases hpw0 : pw = 0
    · omega
    · have hpos_p : 0 < (pzA w).card := by omega
      obtain ⟨hr5, hpd8⟩ := hp.1 hpos_p
      have hba_p : ba + pw ≤ ac A w := by
        rcases (show ba = 0 ∨ ba = 1 by omega) with rfl | rfl
        · omega
        · exact hba_ac rfl
      unfold maxPzW
      have hew6 : ew_w ≤ 6 := by omega
      have h5ba : 5 + ba ≤ min 8 (min 9 (11 - 2 * tdw)) := by omega
      rw [if_pos (by simp [hew6, h5ba])]
      rcases (show ba = 0 ∨ ba = 1 by omega) with rfl | rfl
      · simp; omega
      · simp; omega
  have hw0_b := hw_le_mp w0 1 (b2n (bit m0 0) + b2n (bit m1 0)) (degW ew 0) p0 (by simp [W]) (by omega)
    (fun _ => (hpz_props w0 (by simp [W])).2.2.1 rfl) (hpz_props w0 (by simp [W])).2.2.2.2
    (by rw [hm0_bits.2.1, hm1_bits.2.1]; exact htd_ge w0) he0_eq rfl
  have hw1_b := hw_le_mp w1 1 (b2n (bit m0 1) + b2n (bit m1 1)) (degW ew 1) p1 (by simp [W]) (by omega)
    (fun _ => (hpz_props w1 (by simp [W])).2.2.2.1 rfl) (hpz_props w1 (by simp [W])).2.2.2.2
    (by rw [hm0_bits.2.2.1, hm1_bits.2.2.1]; exact htd_ge w1) he1_eq rfl
  have hw2_b := hw_le_mp w2 0 (b2n (bit m0 2) + b2n (bit m1 2)) (degW ew 2) p2 (by simp [W]) (by omega)
    (fun h => by omega) (hpz_props w2 (by simp [W])).2.2.2.2
    (by rw [hm0_bits.2.2.2.1, hm1_bits.2.2.2.1]; exact htd_ge w2) he2_eq rfl
  have hw3_b := hw_le_mp w3 0 (b2n (bit m0 3) + b2n (bit m1 3)) (degW ew 3) p3 (by simp [W]) (by omega)
    (fun h => by omega) (hpz_props w3 (by simp [W])).2.2.2.2
    (by rw [hm0_bits.2.2.2.2.1, hm1_bits.2.2.2.2.1]; exact htd_ge w3) he3_eq rfl
  have hw4_b := hw_le_mp w4 0 (b2n (bit m0 4) + b2n (bit m1 4)) (degW ew 4) p4 (by simp [W]) (by omega)
    (fun h => by omega) (hpz_props w4 (by simp [W])).2.2.2.2
    (by rw [hm0_bits.2.2.2.2.2, hm1_bits.2.2.2.2.2]; exact htd_ge w4) he4_eq rfl
  -- Recolorability bitmask bm on w0, w1
  let rec0 : Bool := decide (∃ f ∈ F0, f ∉ used c A w0)
  let rec1 : Bool := decide (∃ f ∈ F0, f ∉ used c A w1)
  let bm : Nat := b2n rec0 + 2 * b2n rec1
  have hbm_bits := bit_mask2 rec0 rec1
  have hrec_Y : ∀ (w : V) (i : I), (({x, w} : B), i) ∈ A → (∃ f ∈ F0, f ∉ used c A w) →
      ∀ y ∈ Y, i ∈ used c A y := by
    intro w i hpw ⟨f, hfF0, hfw⟩ y hyY
    have hfx : f ∉ used c A x := by rw [hux_eq]; exact (mem_sdiff.mp hfF0).2
    let D : Assign := insert (({x, w} : B), f) (A.erase (({x, w} : B), i))
    obtain ⟨hD, hrem, _, hphi, hix, hother⟩ := recolor_preserve_phi hA hpw hfx hfw
    have hDmin : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
    have hyx : y ≠ x := fun h => hxY (h ▸ hyY)
    have hyw : y ≠ w := fun h => by
      have hwW : w ∈ W := by
        have hwx : w ≠ x := (mem_pair_ne (hA.1 _ hpw).1).symm
        have hwY : w ∉ Y := fun hwY => (mem_sdiff.mp (mem_nb.mp hwY)).2 (mem_image.mpr ⟨_, hpw, rfl⟩)
        have : w ∈ insert x (Y ∪ W) := hpart ▸ mem_univ w
        rcases mem_insert.mp this with rfl | hYW
        · exact (hwx rfl).elim
        · rcases mem_union.mp hYW with hY | hW
          · exact (hwY hY).elim
          · exact hW
      exact disjoint_left.mp hdisjYW (h ▸ hyY) hwW
    by_contra hiy
    have hiyD : i ∉ used c D y := by rw [hother y hyx hyw]; exact hiy
    have hun := no_add hD hDmin (hrem.symm ▸ mem_nb.mp hyY)
    exact hiyD ((mem_union.mp (hun.symm ▸ mem_univ i)).resolve_left hix)
  -- Total P = p0 + p1 + p2 + p3 + p4 equals sum over f ∈ F0 of pf
  let AF0Y : Assign := A.filter fun p => p.2 ∈ F0 ∧ (p.1 ∩ Y).card = 1
  have hAF0Y_partW : AF0Y.card = p0 + p1 + p2 + p3 + p4 := by
    have hdisjW : (W : Set V).PairwiseDisjoint pzA := by
      intro u hu v hv huv
      simp only [Function.onFun, disjoint_left]
      intro p hpu hpv
      have hu1 := (mem_filter.mp hpu).2.2.1
      have hv1 := (mem_filter.mp hpv).2.2.1
      have hcard1 := (mem_filter.mp hpu).2.2.2
      obtain ⟨y, hy⟩ := card_eq_one.mp hcard1
      have hyp : y ∈ p.1 := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
      have hyY : y ∈ Y := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
      have h2 := pair2 (hA.1 p (mem_filter.mp hpu).1).1
      have hsub : ({u, v, y} : B) ⊆ p.1 := by
        intro z hz; rcases (show z = u ∨ z = v ∨ z = y by simpa using hz) with rfl | rfl | rfl <;> assumption
      have huy : u ≠ y := fun h => disjoint_left.mp hdisjYW (h ▸ hyY) hu
      have hvy : v ≠ y := fun h => disjoint_left.mp hdisjYW (h ▸ hyY) hv
      have h3 : ({u, v, y} : B).card = 3 := by
        rw [card_insert_of_notMem (by simp [huv, huy]), card_pair hvy]
      have := card_le_card hsub; omega
    have hu : W.biUnion pzA = AF0Y := by
      ext p; simp only [mem_biUnion, pzA, AF0Y, mem_filter]
      constructor
      · rintro ⟨w, _, hpA, hfF0, _, hc1⟩; exact ⟨hpA, hfF0, hc1⟩
      · rintro ⟨hpA, hfF0, hc1⟩
        obtain ⟨y, hy⟩ := card_eq_one.mp hc1
        have hy_in := hy ▸ mem_singleton_self y
        obtain ⟨hyp, hyY⟩ := mem_inter.mp hy_in
        obtain ⟨z, hzy, hpz⟩ := ends (pair2 (hA.1 p hpA).1) hyp
        have hfx : p.2 ∉ used c A x := by rw [hux_eq]; exact (mem_sdiff.mp hfF0).2
        have hzx : z ≠ x := fun h => hfx (mem_union_right _ (mem_pc.mpr ⟨p, hpA, by simp [hpz, h], rfl⟩))
        have hzY : z ∉ Y := fun hzY => hnoAY p.2 hfF0 y hyY z hzY (by
          have : p = ({y, z}, p.2) := Prod.ext hpz rfl
          exact this ▸ hpA)
        have hzW : z ∈ W := by
          have : z ∈ insert x (Y ∪ W) := hpart ▸ mem_univ z
          rcases mem_insert.mp this with rfl | hYW
          · exact (hzx rfl).elim
          · rcases mem_union.mp hYW with hY | hW
            · exact (hzY hY).elim
            · exact hW
        exact ⟨z, hzW, hpA, hfF0, by simp [hpz], hc1⟩
    rw [← hu, card_biUnion hdisjW]
    simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
      sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
      sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
      sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]
    omega
  have hP_le13 : p0 + p1 + p2 + p3 + p4 ≤ 13 := by
    have hmp1 : ∀ t e, maxPzW t e 1 ≤ 2 := fun t e => by unfold maxPzW; dsimp only; simp only [beq_iff_eq]; split_ifs <;> omega
    have hmp0 : ∀ t e, maxPzW t e 0 ≤ 3 := fun t e => by unfold maxPzW; dsimp only; simp only [beq_iff_eq]; split_ifs <;> omega
    have h0 := hw0_b.2.trans (hmp1 _ _)
    have h1 := hw1_b.2.trans (hmp1 _ _)
    have h2 := hw2_b.2.trans (hmp0 _ _)
    have h3 := hw3_b.2.trans (hmp0 _ _)
    have h4 := hw4_b.2.trans (hmp0 _ _)
    omega
  -- Sum over F0 of csz c f = R
  let R := ∑ f ∈ F0, csz c f
  have hR_lo : 5 ≤ R := by
    calc 5 = ∑ _f ∈ F0, 1 := by rw [sum_const, smul_eq_mul, mul_one, hF0_5]
      _ ≤ ∑ f ∈ F0, csz c f := sum_le_sum fun f _ => hpos f
  have hTriples_ge : R + 2 ≤ (Triples M).card := by
    have hsum_all : ∑ i : I, csz c i = (Triples M).card := by
      unfold csz cblk
      have h1 := sum_group_colors (Triples M).attach (univ : Finset I) c (fun _ => 1)
      simp only [sum_const, smul_eq_mul, mul_one, mem_univ, filter_true, card_attach] at h1
      exact h1
    have hsplit : ∑ i : I, csz c i = (∑ f ∈ F0, csz c f) + (∑ i ∈ ({i0, i1} : Finset I), csz c i) := by
      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ _)]
    have h2 : 2 ≤ ∑ i ∈ ({i0, i1} : Finset I), csz c i := by
      rw [sum_pair hi01]; have := hpos i0; have := hpos i1; omega
    omega
  -- Sum of pd + 6*(R+2) ≤ 126
  have hpd_6R : (∑ v : V, pd M v) + 6 * (R + 2) ≤ 126 := by
    have h1 := sum_pd_add_6m_6q_le_132 hL hM
    have h2 := triples_card_le_large hM
    obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
    have hq : 1 ≤ (L.filter fun b => b.card = 4).card := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
    omega
  have hR_hi : R ≤ 11 := by
    have := large_count hL hM
    omega
  -- Pair budget on Y: c2(t0) + c2(t1) + dp5 P R ≤ 15
  have hB_t : ∀ (T : ↑(Triples M)), x ∉ T.1 → 3 - (T.1 ∩ W).card ≤ (T.1 ∩ Y).card := by
    intro T hxT
    have hsub : T.1 ⊆ Y ∪ W := by
      intro v hv
      have hvx : v ≠ x := fun h => hxT (h ▸ hv)
      have : v ∈ insert x (Y ∪ W) := hpart ▸ mem_univ v
      rcases mem_insert.mp this with rfl | hYW
      · exact (hvx rfl).elim
      · exact hYW
    have heq : T.1 = (T.1 ∩ Y) ∪ (T.1 ∩ W) := by
      ext v; simp only [mem_union, mem_inter]
      constructor
      · intro hv; rcases mem_union.mp (hsub hv) with hY | hW
        · exact Or.inl ⟨hv, hY⟩
        · exact Or.inr ⟨hv, hW⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hcT := congrArg Finset.card heq
    rw [card_union_of_disjoint (hdisjYW.mono inter_subset_right inter_subset_right)] at hcT
    have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    omega
  have hc2_mono : ∀ a b, a ≤ b → c2 a ≤ c2 b := fun a b h => by
    rw [c2_eq_choose, c2_eq_choose]; exact Nat.choose_le_choose 2 h
  have hpair_Y_tot : c2 (3 - pop5 m0) + c2 (3 - pop5 m1) + dp5 (p0 + p1 + p2 + p3 + p4) R ≤ 15 := by
    -- Enumerate the 5 colors of F0
    obtain ⟨f1, f2, f3, f4, f5, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45, hF0_vals⟩ :
        ∃ f1 f2 f3 f4 f5 : I,
          f1 ≠ f2 ∧ f1 ≠ f3 ∧ f1 ≠ f4 ∧ f1 ≠ f5 ∧ f2 ≠ f3 ∧ f2 ≠ f4 ∧ f2 ≠ f5 ∧
          f3 ≠ f4 ∧ f3 ≠ f5 ∧ f4 ≠ f5 ∧ F0 = {f1, f2, f3, f4, f5} := by
      have h5 : F0.card = 5 := hF0_5
      obtain ⟨f1, s1, hf1, hs1, hc1⟩ := card_eq_succ.mp h5
      obtain ⟨f2, s2, hf2, hs2, hc2⟩ := card_eq_succ.mp hc1
      obtain ⟨f3, s3, hf3, hs3, hc3⟩ := card_eq_succ.mp hc2
      obtain ⟨f4, f5, hf45, hs4⟩ := card_eq_two.mp hc3
      have hF0_eq' : F0 = {f1, f2, f3, f4, f5} := by rw [← hs1, ← hs2, ← hs3, hs4]
      exact ⟨f1, f2, f3, f4, f5,
        fun h => hf1 (by rw [h, ← hs2]; simp),
        fun h => hf1 (by rw [h, ← hs2, ← hs3]; simp),
        fun h => hf1 (by rw [h, ← hs2, ← hs3, hs4]; simp),
        fun h => hf1 (by rw [h, ← hs2, ← hs3, hs4]; simp),
        fun h => hf2 (by rw [h, ← hs3]; simp),
        fun h => hf2 (by rw [h, ← hs3, hs4]; simp),
        fun h => hf2 (by rw [h, ← hs3, hs4]; simp),
        fun h => hf3 (by rw [h, hs4]; simp),
        fun h => hf3 (by rw [h, hs4]; simp),
        hf45, hF0_eq'⟩
    have hmemF : ∀ f, f ∈ ({f1, f2, f3, f4, f5} : Finset I) → f ∈ F0 := fun f hf => hF0_vals.symm ▸ hf
    have hcc_f := fun f (hf : f ∈ F0) =>
      colCost_le_color hL hM hc hA hY6 hW5 hdisjYW hxY hxW hpart
        (by rw [hux_eq]; exact (mem_sdiff.mp hf).2) (hpos f)
        (fun y hy => hfullY y hy f hf) (hnoAY f hf)
    have hc1 := hcc_f f1 (hmemF f1 (by simp))
    have hc2 := hcc_f f2 (hmemF f2 (by simp))
    have hc3 := hcc_f f3 (hmemF f3 (by simp))
    have hc4 := hcc_f f4 (hmemF f4 (by simp))
    have hc5 := hcc_f f5 (hmemF f5 (by simp))
    have hsumP_F : (A.filter fun p => p.2 = f1 ∧ (p.1 ∩ Y).card = 1).card +
        (A.filter fun p => p.2 = f2 ∧ (p.1 ∩ Y).card = 1).card +
        (A.filter fun p => p.2 = f3 ∧ (p.1 ∩ Y).card = 1).card +
        (A.filter fun p => p.2 = f4 ∧ (p.1 ∩ Y).card = 1).card +
        (A.filter fun p => p.2 = f5 ∧ (p.1 ∩ Y).card = 1).card = p0 + p1 + p2 + p3 + p4 := by
      rw [← hAF0Y_partW]
      have hgrp := sum_group_colors AF0Y F0 Prod.snd (fun _ => 1)
      simp only [sum_const, smul_eq_mul, mul_one] at hgrp
      have hfilt : AF0Y.filter (fun p => p.2 ∈ F0) = AF0Y :=
        filter_true_of_mem fun p hp => (mem_filter.mp hp).2.1
      rw [hfilt] at hgrp
      rw [← hgrp, hF0_vals]
      have hfeq : ∀ f ∈ F0, (AF0Y.filter fun p => p.2 = f) = A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1 := by
        intro f hf; ext p; simp only [AF0Y, mem_filter]; constructor
        · rintro ⟨⟨hpA, _, hc1⟩, rfl⟩; exact ⟨hpA, rfl, hc1⟩
        · rintro ⟨hpA, rfl, hc1⟩; exact ⟨⟨hpA, hf, hc1⟩, rfl⟩
      rw [sum_insert (by simp [hne12, hne13, hne14, hne15]),
          sum_insert (by simp [hne23, hne24, hne25]),
          sum_insert (by simp [hne34, hne35]), sum_pair hne45,
          hfeq f1 (hmemF f1 (by simp)), hfeq f2 (hmemF f2 (by simp)),
          hfeq f3 (hmemF f3 (by simp)), hfeq f4 (hmemF f4 (by simp)),
          hfeq f5 (hmemF f5 (by simp))]
      omega
    have hsumR_F : csz c f1 + csz c f2 + csz c f3 + csz c f4 + csz c f5 = R := by
      show _ = ∑ f ∈ F0, csz c f
      rw [hF0_vals, sum_insert (by simp [hne12, hne13, hne14, hne15]),
          sum_insert (by simp [hne23, hne24, hne25]),
          sum_insert (by simp [hne34, hne35]), sum_pair hne45]
      omega
    have hdp5 := dp5_le_sum5 hc1.1 hc2.1 hc3.1 hc4.1 hc5.1
      ⟨hc1.2.1, hc1.2.2.1⟩ ⟨hc2.2.1, hc2.2.2.1⟩ ⟨hc3.2.1, hc3.2.2.1⟩ ⟨hc4.2.1, hc4.2.2.1⟩ ⟨hc5.2.1, hc5.2.2.1⟩
      hc1.2.2.2.1 hc2.2.2.2.1 hc3.2.2.2.1 hc4.2.2.2.1 hc5.2.2.2.1
      hc1.2.2.2.2.1 hc2.2.2.2.2.1 hc3.2.2.2.2.1 hc4.2.2.2.2.1 hc5.2.2.2.2.1
      (by omega) (by omega)
    rw [hsumP_F, hsumR_F] at hdp5
    -- Now bound sum of choose 2 over {B0, B1} ∪ (cblk F0) ≤ 15 using sum_choose_two_inter_le!
    let RF0 : Finset ↑(Triples M) := (Triples M).attach.filter fun T => c T ∈ F0
    let Hall : Finset B := (insert B0 (insert B1 RF0)).image Subtype.val
    have hlinH : Linear Hall := fun a ha b hb hab => by
      obtain ⟨Ta, _, rfl⟩ := mem_image.mp ha
      obtain ⟨Tb, _, rfl⟩ := mem_image.mp hb
      exact QuadFrame.linear hL Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1)
        Tb.1 (QuadCore.subset hM (mem_filter.mp Tb.2).1) hab
    have hsum15 := sum_choose_two_inter_le hlinH Y
    rw [hY6] at hsum15
    have h15 : (6 : Nat).choose 2 = 15 := by decide
    rw [h15] at hsum15
    have hB0_not_RF0 : B0 ∉ RF0 := fun h => by
      have := (mem_filter.mp h).2; rw [hB0c] at this; exact (mem_sdiff.mp this).2 (by simp)
    have hB1_not_RF0 : B1 ∉ RF0 := fun h => by
      have := (mem_filter.mp h).2; rw [hB1c] at this; exact (mem_sdiff.mp this).2 (by simp)
    have hB0_ne_B1' : B0 ≠ B1 := fun h => hB0_ne_B1 (congrArg Subtype.val h)
    have hinj_sub : Set.InjOn (Subtype.val : ↑(Triples M) → B) ↑(insert B0 (insert B1 RF0)) :=
      fun _ _ _ _ h => Subtype.ext h
    have hsum_eq : ∑ b ∈ Hall, (b ∩ Y).card.choose 2 =
        c2 (B0.1 ∩ Y).card + c2 (B1.1 ∩ Y).card + ∑ T ∈ RF0, c2 (T.1 ∩ Y).card := by
      rw [sum_image hinj_sub, sum_insert (by simp [hB0_ne_B1', hB0_not_RF0]),
          sum_insert hB1_not_RF0]
      simp only [c2_eq_choose]; omega
    have hRF0_split : ∑ T ∈ RF0, c2 (T.1 ∩ Y).card =
        (∑ T ∈ cblk c f1, c2 (T.1 ∩ Y).card) + (∑ T ∈ cblk c f2, c2 (T.1 ∩ Y).card) +
        (∑ T ∈ cblk c f3, c2 (T.1 ∩ Y).card) + (∑ T ∈ cblk c f4, c2 (T.1 ∩ Y).card) +
        (∑ T ∈ cblk c f5, c2 (T.1 ∩ Y).card) := by
      have hgrp := sum_group_colors (Triples M).attach F0 c (fun T => c2 (T.1 ∩ Y).card)
      rw [← hgrp, hF0_vals, sum_insert (by simp [hne12, hne13, hne14, hne15]),
          sum_insert (by simp [hne23, hne24, hne25]),
          sum_insert (by simp [hne34, hne35]), sum_pair hne45]
      unfold cblk; omega
    have hB0_c2 := hc2_mono (3 - pop5 m0) (B0.1 ∩ Y).card (by rw [hpop0]; exact hB_t B0 hxB0)
    have hB1_c2 := hc2_mono (3 - pop5 m1) (B1.1 ∩ Y).card (by rw [hpop1]; exact hB_t B1 hxB1)
    omega
  -- Now prove lower bounds on r0..r4, eRYW, sumPdW, ex0, ex1, covU0, sumAcY, sumPd!
  let r0 := max (degW ew 0) (if 0 < p0 then 5 else 0)
  let r1 := max (degW ew 1) (if 0 < p1 then 5 else 0)
  let r2 := max (degW ew 2) (if 0 < p2 then 5 else 0)
  let r3 := max (degW ew 3) (if 0 < p3 then 5 else 0)
  let r4 := max (degW ew 4) (if 0 < p4 then 5 else 0)
  have hr_ge : r0 ≤ rdeg M A w0 ∧ r1 ≤ rdeg M A w1 ∧ r2 ≤ rdeg M A w2 ∧ r3 ≤ rdeg M A w3 ∧ r4 ≤ rdeg M A w4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 := hnbE_part w0 (by simp [W]); rw [← he0_eq] at h1
      by_cases hp : 0 < p0
      · have := ((hpz_props w0 (by simp [W])).1 hp).1; simp [r0, hp]; omega
      · simp [r0, hp]; omega
    · have h1 := hnbE_part w1 (by simp [W]); rw [← he1_eq] at h1
      by_cases hp : 0 < p1
      · have := ((hpz_props w1 (by simp [W])).1 hp).1; simp [r1, hp]; omega
      · simp [r1, hp]; omega
    · have h1 := hnbE_part w2 (by simp [W]); rw [← he2_eq] at h1
      by_cases hp : 0 < p2
      · have := ((hpz_props w2 (by simp [W])).1 hp).1; simp [r2, hp]; omega
      · simp [r2, hp]; omega
    · have h1 := hnbE_part w3 (by simp [W]); rw [← he3_eq] at h1
      by_cases hp : 0 < p3
      · have := ((hpz_props w3 (by simp [W])).1 hp).1; simp [r3, hp]; omega
      · simp [r3, hp]; omega
    · have h1 := hnbE_part w4 (by simp [W]); rw [← he4_eq] at h1
      by_cases hp : 0 < p4
      · have := ((hpz_props w4 (by simp [W])).1 hp).1; simp [r4, hp]; omega
      · simp [r4, hp]; omega
  have hnw_le : r0 - degW ew 0 ≤ (nb E w0 ∩ Y).card ∧ r1 - degW ew 1 ≤ (nb E w1 ∩ Y).card ∧
      r2 - degW ew 2 ≤ (nb E w2 ∩ Y).card ∧ r3 - degW ew 3 ≤ (nb E w3 ∩ Y).card ∧
      r4 - degW ew 4 ≤ (nb E w4 ∩ Y).card := by
    have h0 := hnbE_part w0 (by simp [W]); rw [← he0_eq] at h0
    have h1 := hnbE_part w1 (by simp [W]); rw [← he1_eq] at h1
    have h2 := hnbE_part w2 (by simp [W]); rw [← he2_eq] at h2
    have h3 := hnbE_part w3 (by simp [W]); rw [← he3_eq] at h3
    have h4 := hnbE_part w4 (by simp [W]); rw [← he4_eq] at h4
    omega
  -- Check okB0, okB1 and extraPdW for w0, w1
  have hB01_bounds : ∀ (w : V) (i : I) (Bother : ↑(Triples M)) (iother : I)
      (recB : Bool) (tdw pw rw : Nat) (bitO : Bool),
      w ∈ W → (({x, w} : B), i) ∈ A → c Bother = iother → i ≠ iother →
      recB = decide (∃ f ∈ F0, f ∉ used c A w) →
      tdw ≤ td M w → pw = (pzA w).card → rw ≤ rdeg M A w →
      bitO = decide (w ∈ Bother.1) → 1 + pw ≤ ac A w → iother ∉ F0 →
      (if recB then True
       else (1 + b2n bitO) + 5 ≤ 7 ∧
            rw + max (1 + pw) (2 * ((1 + b2n bitO) + 5) + rw - 11) ≤
              min (if 0 < pw then 8 else 9) (11 - 2 * tdw)) ∧
      rw + 1 + pw +
        (if recB then 0 else max (1 + pw) (2 * ((1 + b2n bitO) + 5) + rw - 11) - (1 + pw)) ≤ pd M w := by
    intro w i Bother iother recB tdw pw rw bitO hwW hpw hBo hne hrec htdw hpw_eq hrw hbitO hba_ac hio_notF0
    have hsp := residual_split hA w
    have hdb := d_bound hM w
    have hpd9 := pd_le_nine hM w
    have huc := used_card hc hA w
    by_cases hrc : recB = true
    · simp only [hrc, ↓reduceIte]; exact ⟨trivial, by omega⟩
    · have hrcf : recB = false := Bool.eq_false_iff.mpr hrc
      simp only [hrcf, Bool.false_eq_true, ↓reduceIte]
      have hF0sub : F0 ⊆ used c A w := by
        intro f hfF0
        by_contra hfw
        have : recB = true := hrec.trans (decide_eq_true ⟨f, hfF0, hfw⟩)
        rw [hrcf] at this; exact Bool.false_ne_true this
      have hi_in : i ∈ used c A w := mem_union_right _ (mem_pc.mpr ⟨_, hpw, by simp, rfl⟩)
      have hi_notF0 : i ∉ F0 := by
        have : i ∈ used c A x := mem_union_right _ (mem_pc.mpr ⟨_, hpw, by simp, rfl⟩)
        rw [hF0_eq]; exact fun h => (mem_sdiff.mp h).2 this
      have hu_ge : (1 + b2n bitO) + 5 ≤ (used c A w).card := by
        by_cases hwo : w ∈ Bother.1
        · have hb1 : bitO = true := hbitO.trans (decide_eq_true hwo)
          have hio_in : iother ∈ used c A w := mem_union_left _ (mem_tc.mpr ⟨Bother, hwo, hBo⟩)

          have hsub : insert i (insert iother F0) ⊆ used c A w :=
            insert_subset hi_in (insert_subset hio_in hF0sub)
          have hcard := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hne, hi_notF0]), card_insert_of_notMem hio_notF0, hF0_5] at hcard
          simp only [hb1, b2n, ↓reduceIte]; omega
        · have hb0 : bitO = false := hbitO.trans (decide_eq_false hwo)
          have hsub : insert i F0 ⊆ used c A w := insert_subset hi_in hF0sub
          have hcard := card_le_card hsub
          rw [card_insert_of_notMem hi_notF0, hF0_5] at hcard
          simp only [hb0, b2n, Bool.false_eq_true, ↓reduceIte]; omega
      have hu_le7 : (used c A w).card ≤ 7 := (card_le_univ _).trans (by simp)
      have hcap : pd M w ≤ min (if 0 < pw then 8 else 9) (11 - 2 * tdw) := by
        by_cases hp0' : 0 < pw
        · have := ((hpz_props w hwW).1 (hpw_eq ▸ hp0')).2; simp [hp0']; omega
        · simp [hp0']; omega
      have hac_ge : 2 * ((1 + b2n bitO) + 5) + rw - 11 ≤ ac A w := by omega
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hB0_ok := hB01_bounds w0 i0 B1 i1 rec0 (b2n (bit m0 0) + b2n (bit m1 0)) p0 r0 (bit m1 0)
    (by simp [W]) hp0 hB1c hi01 rfl (by rw [hm0_bits.2.1, hm1_bits.2.1]; exact htd_ge w0) rfl hr_ge.1
    hm1_bits.2.1 ((hpz_props w0 (by simp [W])).2.2.1 rfl) (fun h => (mem_sdiff.mp h).2 (by simp))
  have hB1_ok := hB01_bounds w1 i1 B0 i0 rec1 (b2n (bit m0 1) + b2n (bit m1 1)) p1 r1 (bit m0 1)
    (by simp [W]) hp1 hB0c hi01.symm rfl (by rw [hm0_bits.2.2.1, hm1_bits.2.2.1]; exact htd_ge w1) rfl hr_ge.2.1
    hm0_bits.2.2.1 ((hpz_props w1 (by simp [W])).2.2.2.1 rfl) (fun h => (mem_sdiff.mp h).2 (by simp))
  -- Wait: inside hB01_bounds we need `iother ∈ {i0, i1}` explicitly — handled below!
  -- Now bound sum_{y ∈ Y} rdeg M A y and sum_{y ∈ Y} ac A y
  have heRYW_le : (r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4) ≤
      ∑ y ∈ Y, (rdeg M A y - 1) := by
    have hsum_WY : ∑ w ∈ W, (nb E w ∩ Y).card = ∑ y ∈ Y, (nb E y ∩ W).card := by
      calc ∑ w ∈ W, (nb E w ∩ Y).card
          = ∑ w ∈ W, ∑ y ∈ Y, if ({w, y} : B) ∈ E then 1 else 0 := by
            refine sum_congr rfl fun w _ => ?_
            have : (Y.filter fun y => ({w, y} : B) ∈ E) = nb E w ∩ Y := by
              ext y; simp [mem_nb, and_comm]
            rw [← sum_filter, this, card_eq_sum_ones]
        _ = ∑ y ∈ Y, ∑ w ∈ W, if ({w, y} : B) ∈ E then 1 else 0 := sum_comm
        _ = ∑ y ∈ Y, (nb E y ∩ W).card := by
            refine sum_congr rfl fun y _ => ?_
            have : (W.filter fun w => ({w, y} : B) ∈ E) = nb E y ∩ W := by
              ext w; simp [mem_nb, Finset.pair_comm, and_comm]
            rw [← sum_filter, this, card_eq_sum_ones]
    have hWsum : (nb E w0 ∩ Y).card + (nb E w1 ∩ Y).card + (nb E w2 ∩ Y).card +
        (nb E w3 ∩ Y).card + (nb E w4 ∩ Y).card = ∑ w ∈ W, (nb E w ∩ Y).card := by
      simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
        sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
        sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
        sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]
      omega
    have hY_le : ∀ y ∈ Y, (nb E y ∩ W).card ≤ rdeg M A y - 1 := by
      intro y hyY
      rw [← hnbE_card y]
      have hx_in : x ∈ nb E y := by rw [mem_nb, Finset.pair_comm]; exact mem_nb.mp hyY
      have hsub : insert x (nb E y ∩ W) ⊆ nb E y := insert_subset hx_in inter_subset_left
      have hnot : x ∉ nb E y ∩ W := fun h => hxW (mem_inter.mp h).2
      have := card_le_card hsub; rw [card_insert_of_notMem hnot] at this; omega
    have hle := sum_le_sum hY_le
    omega
  -- Coverage of Y by {i0, i1}
  have hcovU0 : (if rec0 then 6 else 3 - pop5 m0) + (if rec1 then 6 else 3 - pop5 m1) ≤
      ∑ y ∈ Y, (used c A y ∩ {i0, i1}).card := by
    have hsum_split : ∑ y ∈ Y, (used c A y ∩ {i0, i1}).card =
        (Y.filter fun y => i0 ∈ used c A y).card + (Y.filter fun y => i1 ∈ used c A y).card := by
      calc ∑ y ∈ Y, (used c A y ∩ {i0, i1}).card
          = ∑ y ∈ Y, ((if i0 ∈ used c A y then 1 else 0) + (if i1 ∈ used c A y then 1 else 0)) := by
            refine sum_congr rfl fun y _ => ?_
            by_cases h0 : i0 ∈ used c A y <;> by_cases h1 : i1 ∈ used c A y
            · have : used c A y ∩ {i0, i1} = {i0, i1} := by ext j; simp; rintro (rfl | rfl) <;> assumption
              rw [this, card_pair hi01]; simp [h0, h1]
            · have : used c A y ∩ {i0, i1} = {i0} := by
                ext j; simp only [mem_inter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨hj, rfl | rfl⟩
                  · rfl
                  · exact (h1 hj).elim
                · rintro rfl; exact ⟨h0, Or.inl rfl⟩
              rw [this, card_singleton]; simp [h0, h1]
            · have : used c A y ∩ {i0, i1} = {i1} := by
                ext j; simp only [mem_inter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨hj, rfl | rfl⟩
                  · exact (h0 hj).elim
                  · rfl
                · rintro rfl; exact ⟨h1, Or.inr rfl⟩
              rw [this, card_singleton]; simp [h0, h1]
            · have : used c A y ∩ {i0, i1} = ∅ := by
                ext j; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
                rintro ⟨hj, rfl | rfl⟩ <;> contradiction
              rw [this, card_empty]; simp [h0, h1]
        _ = (Y.filter fun y => i0 ∈ used c A y).card + (Y.filter fun y => i1 ∈ used c A y).card := by
            rw [sum_add_distrib, ← sum_filter, ← sum_filter, card_eq_sum_ones, card_eq_sum_ones]
    rw [hsum_split]
    have h0 : (if rec0 then 6 else 3 - pop5 m0) ≤ (Y.filter fun y => i0 ∈ used c A y).card := by
      by_cases hr : rec0 = true
      · simp only [hr, ↓reduceIte]
        have hall := hrec_Y w0 i0 hp0 (of_decide_eq_true hr)
        rw [filter_true_of_mem hall, hY6]
      · simp only [hr]
        have hsub : B0.1 ∩ Y ⊆ Y.filter fun y => i0 ∈ used c A y := by
          intro y hy; obtain ⟨hyB, hyY⟩ := mem_inter.mp hy
          exact mem_filter.mpr ⟨hyY, mem_union_left _ (mem_tc.mpr ⟨B0, hyB, hB0c⟩)⟩
        have := (hB_t B0 hxB0).trans (card_le_card hsub)
        rw [hpop0]; exact this
    have h1 : (if rec1 then 6 else 3 - pop5 m1) ≤ (Y.filter fun y => i1 ∈ used c A y).card := by
      by_cases hr : rec1 = true
      · simp only [hr, ↓reduceIte]
        have hall := hrec_Y w1 i1 hp1 (of_decide_eq_true hr)
        rw [filter_true_of_mem hall, hY6]
      · simp only [hr]
        have hsub : B1.1 ∩ Y ⊆ Y.filter fun y => i1 ∈ used c A y := by
          intro y hy; obtain ⟨hyB, hyY⟩ := mem_inter.mp hy
          exact mem_filter.mpr ⟨hyY, mem_union_left _ (mem_tc.mpr ⟨B1, hyB, hB1c⟩)⟩
        have := (hB_t B1 hxB1).trans (card_le_card hsub)
        rw [hpop1]; exact this
    omega
  -- sum_{y ∈ Y} ac A y ≥ max P (eRYW + 2 * covU0)
  have hsumAcY_geP : p0 + p1 + p2 + p3 + p4 ≤ ∑ y ∈ Y, ac A y := by
    rw [← hAF0Y_partW]
    calc AF0Y.card = ∑ p ∈ AF0Y, (p.1 ∩ Y).card := by
          rw [sum_congr rfl fun p hp => (mem_filter.mp hp).2.2, sum_const, smul_eq_mul, mul_one]
      _ = ∑ p ∈ AF0Y, ∑ y ∈ Y, if y ∈ p.1 then 1 else 0 := by
          refine sum_congr rfl fun p _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, inter_comm, card_eq_sum_ones]
      _ = ∑ y ∈ Y, ∑ p ∈ AF0Y, if y ∈ p.1 then 1 else 0 := sum_comm
      _ ≤ ∑ y ∈ Y, ac A y := sum_le_sum fun y _ => by
          rw [← sum_filter, ← card_eq_sum_ones]
          exact card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have hsumAcY_ge2 : ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) +
      2 * ((if rec0 then 6 else 3 - pop5 m0) + (if rec1 then 6 else 3 - pop5 m1)) ≤ ∑ y ∈ Y, ac A y := by
    have hpt : ∀ y ∈ Y, (rdeg M A y - 1) + 2 * (used c A y ∩ {i0, i1}).card ≤ ac A y := by
      intro y hyY
      have huc := used_card hc hA y
      have hdb := d_bound hM y
      have hsp := residual_split hA y
      have hdisj : Disjoint F0 (used c A y ∩ {i0, i1}) := by
        rw [disjoint_left]; intro i hi1 hi2
        exact (mem_sdiff.mp hi1).2 (mem_inter.mp hi2).2
      have hsub : F0 ∪ (used c A y ∩ {i0, i1}) ⊆ used c A y :=
        union_subset (fun f hf => hfullY y hyY f hf) inter_subset_left
      have huc_ge := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hF0_5] at huc_ge
      have hr1 : 1 ≤ rdeg M A y := card_pos.mpr ⟨({x, y} : B), mem_filter.mpr ⟨mem_nb.mp hyY, by simp⟩⟩
      omega
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum] at hsum
    omega
  -- Sum of pd over V = pd x + sum W + sum Y
  have hsumPd_ge :
      8 + ((r0 + 1 + p0) + (r1 + 1 + p1) + (r2 + p2) + (r3 + p3) + (r4 + p4)) +
      (if rec0 then 0 else max (1 + p0) (2 * ((1 + b2n (bit m1 0)) + 5) + r0 - 11) - (1 + p0)) +
      (if rec1 then 0 else max (1 + p1) (2 * ((1 + b2n (bit m0 1)) + 5) + r1 - 11) - (1 + p1)) +
      (6 + ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) +
        max (p0 + p1 + p2 + p3 + p4)
          (((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) +
           2 * ((if rec0 then 6 else 3 - pop5 m0) + (if rec1 then 6 else 3 - pop5 m1)))) ≤
      ∑ v : V, pd M v := by
    have hVsplit : ∑ v : V, pd M v = pd M x + (∑ y ∈ Y, pd M y) + (∑ w ∈ W, pd M w) := by
      have h1 : (univ : Finset V) = insert x (Y ∪ W) := hpart.symm
      rw [h1, sum_insert (by simp [hxY, hxW]), sum_union hdisjYW]; omega
    have hpdx : pd M x = 8 := by rw [← residual_split hA x, hrx, hacx]
    have hpdW : ∑ w ∈ W, pd M w = pd M w0 + pd M w1 + pd M w2 + pd M w3 + pd M w4 := by
      simp only [W, sum_insert (show w0 ∉ ({w1, w2, w3, w4} : B) by simp [hw01, hw02, hw03, hw04]),
        sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12, hw13, hw14]),
        sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23, hw24]),
        sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]
      omega
    have hpdY : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + (∑ y ∈ Y, ac A y) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => (residual_split hA y).symm
    have hsumRY : 6 + ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) ≤
        ∑ y ∈ Y, rdeg M A y := by
      have hge : ∑ y ∈ Y, 1 + ∑ y ∈ Y, (rdeg M A y - 1) = ∑ y ∈ Y, rdeg M A y := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y hy => by
          have : 1 ≤ rdeg M A y := card_pos.mpr ⟨({x, y} : B), mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩⟩
          omega
      rw [sum_const, smul_eq_mul, mul_one, hY6] at hge
      omega
    have hpd2 : r2 + p2 ≤ pd M w2 := by
      have := residual_split hA w2; have := (hpz_props w2 (by simp [W])).2.2.2.2; omega
    have hpd3 : r3 + p3 ≤ pd M w3 := by
      have := residual_split hA w3; have := (hpz_props w3 (by simp [W])).2.2.2.2; omega
    have hpd4 : r4 + p4 ≤ pd M w4 := by
      have := residual_split hA w4; have := (hpz_props w4 (by simp [W])).2.2.2.2; omega
    have hpd0' := hB0_ok.2
    have hpd1' := hB1_ok.2
    rw [hVsplit, hpdx, hpdW, hpdY]
    omega
  -- Assemble checkState = true and contradict checkM0_canon_false!
  have hst : checkState m0 m1 ew p0 p1 p2 p3 p4 bm R = true := by
    unfold checkState
    dsimp only
    have h6_0 : r0 - degW ew 0 + p0 ≤ 6 := by have := (hpz_props w0 (by simp [W])).2.1; omega
    have h6_1 : r1 - degW ew 1 + p1 ≤ 6 := by have := (hpz_props w1 (by simp [W])).2.1; omega
    have h6_2 : r2 - degW ew 2 + p2 ≤ 6 := by have := (hpz_props w2 (by simp [W])).2.1; omega
    have h6_3 : r3 - degW ew 3 + p3 ≤ 6 := by have := (hpz_props w3 (by simp [W])).2.1; omega
    have h6_4 : r4 - degW ew 4 + p4 ≤ 6 := by have := (hpz_props w4 (by simp [W])).2.1; omega
    have hcond_6 : (r0 - degW ew 0 + p0 > 6 || r1 - degW ew 1 + p1 > 6 || r2 - degW ew 2 + p2 > 6 ||
        r3 - degW ew 3 + p3 > 6 || r4 - degW ew 4 + p4 > 6) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      exact ⟨⟨⟨⟨h6_0, h6_1⟩, h6_2⟩, h6_3⟩, h6_4⟩
    rw [if_neg (by rw [hcond_6]; decide), if_neg (by omega)]
    have hokB0 : (if bit bm 0 then true else
        let u0 := 1 + b2n (bit m1 0) + 5
        let na0 := max (1 + p0) (2 * u0 + r0 - 11)
        u0 ≤ 7 && r0 + na0 ≤ min (if 0 < p0 then 8 else 9) (11 - 2 * (b2n (bit m0 0) + b2n (bit m1 0)))) = true := by
      rw [hbm_bits.2.1]
      by_cases hrc : rec0 = true
      · simp [hrc]
      · have hrcf : rec0 = false := Bool.eq_false_iff.mpr hrc
        have hb := hB0_ok.1
        simp only [hrcf, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        simp [hb.1, hb.2]
    have hokB1 : (if bit bm 1 then true else
        let u1 := 1 + b2n (bit m0 1) + 5
        let na1 := max (1 + p1) (2 * u1 + r1 - 11)
        u1 ≤ 7 && r1 + na1 ≤ min (if 0 < p1 then 8 else 9) (11 - 2 * (b2n (bit m0 1) + b2n (bit m1 1)))) = true := by
      rw [hbm_bits.2.2]
      by_cases hrc : rec1 = true
      · simp [hrc]
      · have hrcf : rec1 = false := Bool.eq_false_iff.mpr hrc
        have hb := hB1_ok.1
        simp only [hrcf, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        simp [hb.1, hb.2]
    rw [if_neg (by rw [hokB0, hokB1]; decide)]
    rw [hbm_bits.2.1, hbm_bits.2.2]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨hpair_Y_tot, (Nat.add_le_add_right hsumPd_ge (6 * (R + 2))).trans hpd_6R⟩
  have hm1b1 : bit m1 1 = false := by rw [hm1_bits.2.2.1]; exact decide_eq_false hw1B1
  have htrue : checkM0 m0 = true :=
    checkM0_sound hm1_bits.1 hm1b1 hpop1_le4 hord_pop hov_le1 hew_bits.1 hd0 hd1
      hw0_b.1 hw1_b.1 (by simpa using hw2_b.1) (by simpa using hw3_b.1) (by simpa using hw4_b.1)
      hw0_b.2 hw1_b.2 hw2_b.2 hw3_b.2 hw4_b.2 hbm_bits.1 hR_lo hR_hi hst
  rw [checkM0_canon_false hm0_canon] at htrue
  exact Bool.false_ne_true htrue

end E19H4Absorb7Pd9H4_B0

set_option maxHeartbeats 1600000 in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro L M hL hM _h9 _hno6 c hc _hbal hpos hr6 hno63 A hA hmin x hrx hac htd
  open Finset E19QuadTight E19H4Absorb7Pd9 in
  let Y := nb (remaining M A) x
  have hY6 : Y.card = 6 := by
    dsimp only [Y, remaining]; rw [nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x]; exact hrx
  have hxY : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  -- Extract the 2 A-edges incident to x
  obtain ⟨q0, q1, hq01, hqeq⟩ := card_eq_two.mp hac
  have hq0_ai : q0 ∈ ai A x := hqeq ▸ mem_insert_self q0 {q1}
  have hq1_ai : q1 ∈ ai A x := hqeq ▸ mem_insert_of_mem (mem_singleton_self q1)
  have hq0A : q0 ∈ A := (mem_filter.mp hq0_ai).1
  have hq1A : q1 ∈ A := (mem_filter.mp hq1_ai).1
  have hxq0 : x ∈ q0.1 := (mem_filter.mp hq0_ai).2
  have hxq1 : x ∈ q1.1 := (mem_filter.mp hq1_ai).2
  obtain ⟨w0, hw0x, hq0_1⟩ := ends (pair2 (hA.1 q0 hq0A).1) hxq0
  obtain ⟨w1, hw1x, hq1_1⟩ := ends (pair2 (hA.1 q1 hq1A).1) hxq1
  let i0 := q0.2
  let i1 := q1.2
  have hp0 : (({x, w0} : B), i0) ∈ A := by
    have : (({x, w0} : B), i0) = q0 := Prod.ext hq0_1.symm rfl
    exact this ▸ hq0A
  have hp1 : (({x, w1} : B), i1) ∈ A := by
    have : (({x, w1} : B), i1) = q1 := Prod.ext hq1_1.symm rfl
    exact this ▸ hq1A
  have hi01 : i0 ≠ i1 := fun h =>
    disjoint_left.mp ((hA.2 q0 hq0A q1 hq1A hq01).2 h) hxq0 hxq1
  have hw01 : w0 ≠ w1 := fun h => by
    have heq : q0.1 = q1.1 := by rw [hq0_1, hq1_1, h]
    exact (hA.2 q0 hq0A q1 hq1A hq01).1 heq
  -- W = univ \ insert x Y has card 5 and contains w0, w1
  let W := (univ : Finset V) \ insert x Y
  have hW5 : W.card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hxY, hY6]
  have hw0W : w0 ∈ W := by
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
    rcases mem_insert.mp h with rfl | hY
    · exact hw0x rfl
    · exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp0, rfl⟩)
  have hw1W : w1 ∈ W := by
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
    rcases mem_insert.mp h with rfl | hY
    · exact hw1x rfl
    · exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp1, rfl⟩)
  have hWrem : ((W.erase w0).erase w1).card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hw01.symm, hw1W⟩), card_erase_of_mem hw0W, hW5]
  obtain ⟨w2, w3, w4, hw23, hw24, hw34, hWrem_eq⟩ := card_eq_three.mp hWrem
  have hmemR : ∀ v, v ∈ ({w2, w3, w4} : B) → v ∈ W ∧ v ≠ w0 ∧ v ≠ w1 ∧ v ≠ x := by
    intro v hv
    rw [← hWrem_eq] at hv
    have h1 := mem_erase.mp hv
    have h2 := mem_erase.mp h1.2
    have h3 : v ≠ x := fun h => (mem_sdiff.mp h2.2).2 (h ▸ mem_insert_self _ _)
    exact ⟨h2.2, h2.1, h1.1, h3⟩
  have hm2 := hmemR w2 (by simp)
  have hm3 := hmemR w3 (by simp)
  have hm4 := hmemR w4 (by simp)
  have hWeq : W = {w0, w1, w2, w3, w4} := by
    ext v; constructor
    · intro hv
      by_cases h0 : v = w0
      · simp [h0]
      · by_cases h1 : v = w1
        · simp [h1]
        · have hvR : v ∈ ({w2, w3, w4} : B) := by
            rw [← hWrem_eq]; exact mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, hv⟩⟩
          rcases (show v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvR) with rfl | rfl | rfl <;> simp
    · intro hv
      rcases (show v = w0 ∨ v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hv) with
        rfl | rfl | rfl | rfl | rfl
      · exact hw0W
      · exact hw1W
      · exact hm2.1
      · exact hm3.1
      · exact hm4.1
  -- Pick B0 ∈ cblk c i0 and B1 ∈ cblk c i1
  obtain ⟨B0, hB0⟩ := card_pos.mp (hpos i0)
  obtain ⟨B1, hB1⟩ := card_pos.mp (hpos i1)
  have hB0c : c B0 = i0 := (mem_filter.mp hB0).2
  have hB1c : c B1 = i1 := (mem_filter.mp hB1).2
  -- Helper to sort (u2, u3, u4) so that mem B is monotone (u4 ∈ B → u3 ∈ B → u2 ∈ B)
  have hrun : ∀ (a0 a1 u2 u3 u4 : V) (j0 j1 : I) (T0 T1 : ↑(Triples M)),
      a0 ≠ a1 → a0 ≠ u2 → a0 ≠ u3 → a0 ≠ u4 → a1 ≠ u2 → a1 ≠ u3 → a1 ≠ u4 →
      u2 ≠ u3 → u2 ≠ u4 → u3 ≠ u4 →
      a0 ≠ x → a1 ≠ x → u2 ≠ x → u3 ≠ x → u4 ≠ x →
      W = {a0, a1, u2, u3, u4} → j0 ≠ j1 →
      (({x, a0} : B), j0) ∈ A → (({x, a1} : B), j1) ∈ A →
      c T0 = j0 → c T1 = j1 →
      (T0.1 ∩ {a0, a1, u2, u3, u4}).card ≤ (T1.1 ∩ {a0, a1, u2, u3, u4}).card → False := by
    intro a0 a1 u2 u3 u4 j0 j1 T0 T1
      ha01 ha02 ha03 ha04 ha12 ha13 ha14 hu23 hu24 hu34 ha0x ha1x hu2x hu3x hu4x hWe hj01 hpa0 hpa1 hT0c hT1c hle
    have hcall := fun (v2 v3 v4 : V) (hv02 : a0 ≠ v2) (hv03 : a0 ≠ v3) (hv04 : a0 ≠ v4)
        (hv12 : a1 ≠ v2) (hv13 : a1 ≠ v3) (hv14 : a1 ≠ v4)
        (hv23 : v2 ≠ v3) (hv24 : v2 ≠ v4) (hv34 : v3 ≠ v4)
        (hv2x : v2 ≠ x) (hv3x : v3 ≠ x) (hv4x : v4 ≠ x)
        (hset : ({a0, a1, v2, v3, v4} : B) = {a0, a1, u2, u3, u4})
        (hcan : (v2 ∈ T0.1 → True) ∧ (v3 ∈ T0.1 → v2 ∈ T0.1) ∧ (v4 ∈ T0.1 → v3 ∈ T0.1)) =>
      E19H4Absorb7Pd9H4_B0.b0_core hL hM hc hpos hr6 hno63 hA hmin hrx hac htd
        ha01 hv02 hv03 hv04 hv12 hv13 hv14 hv23 hv24 hv34 ha0x ha1x hv2x hv3x hv4x
        (hWe.trans hset.symm) hj01 hpa0 hpa1 hT0c hT1c (by rw [hset]; exact hle) hcan
    have hperm5 : ∀ (p q r s t : V), ({a0, a1, p, q, r} : B) = {a0, a1, s, t, u4} → False → False := fun _ _ _ _ _ _ h => h
    have hsw3 : ∀ (x0 x1 y2 y3 y4 z2 z3 z4 : V),
        (y2 = z2 ∨ y2 = z3 ∨ y2 = z4) → (y3 = z2 ∨ y3 = z3 ∨ y3 = z4) → (y4 = z2 ∨ y4 = z3 ∨ y4 = z4) →
        (z2 = y2 ∨ z2 = y3 ∨ z2 = y4) → (z3 = y2 ∨ z3 = y3 ∨ z3 = y4) → (z4 = y2 ∨ z4 = y3 ∨ z4 = y4) →
        ({x0, x1, y2, y3, y4} : B) = {x0, x1, z2, z3, z4} := by
      intro x0 x1 y2 y3 y4 z2 z3 z4 hy2 hy3 hy4 hz2 hz3 hz4
      ext z; simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases hy2 with rfl | rfl | rfl <;> simp
        · rcases hy3 with rfl | rfl | rfl <;> simp
        · rcases hy4 with rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases hz2 with rfl | rfl | rfl <;> simp
        · rcases hz3 with rfl | rfl | rfl <;> simp
        · rcases hz4 with rfl | rfl | rfl <;> simp
    by_cases c2 : u2 ∈ T0.1 <;> by_cases c3 : u3 ∈ T0.1 <;> by_cases c4 : u4 ∈ T0.1
    · exact hcall u2 u3 u4 ha02 ha03 ha04 ha12 ha13 ha14 hu23 hu24 hu34 hu2x hu3x hu4x rfl ⟨fun _ => trivial, fun _ => c2, fun _ => c3⟩
    · exact hcall u2 u3 u4 ha02 ha03 ha04 ha12 ha13 ha14 hu23 hu24 hu34 hu2x hu3x hu4x rfl ⟨fun _ => trivial, fun _ => c2, fun h => (c4 h).elim⟩
    · exact hcall u2 u4 u3 ha02 ha04 ha03 ha12 ha14 ha13 hu24 hu23 hu34.symm hu2x hu4x hu3x (hsw3 a0 a1 u2 u4 u3 u2 u3 u4 (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))) ⟨fun _ => trivial, fun _ => c2, fun h => (c3 h).elim⟩
    · exact hcall u2 u3 u4 ha02 ha03 ha04 ha12 ha13 ha14 hu23 hu24 hu34 hu2x hu3x hu4x rfl ⟨fun _ => trivial, fun h => (c3 h).elim, fun h => (c4 h).elim⟩
    · exact hcall u3 u4 u2 ha03 ha04 ha02 ha13 ha14 ha12 hu34 hu23.symm hu24.symm hu3x hu4x hu2x (hsw3 a0 a1 u3 u4 u2 u2 u3 u4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))) ⟨fun _ => trivial, fun _ => c3, fun h => (c2 h).elim⟩
    · exact hcall u3 u2 u4 ha03 ha02 ha04 ha13 ha12 ha14 hu23.symm hu34 hu24 hu3x hu2x hu4x (hsw3 a0 a1 u3 u2 u4 u2 u3 u4 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))) ⟨fun _ => trivial, fun h => (c2 h).elim, fun h => (c4 h).elim⟩
    · exact hcall u4 u2 u3 ha04 ha02 ha03 ha14 ha12 ha13 hu24.symm hu34.symm hu23 hu4x hu2x hu3x (hsw3 a0 a1 u4 u2 u3 u2 u3 u4 (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)) ⟨fun _ => trivial, fun h => (c2 h).elim, fun h => (c3 h).elim⟩
    · exact hcall u2 u3 u4 ha02 ha03 ha04 ha12 ha13 ha14 hu23 hu24 hu34 hu2x hu3x hu4x rfl ⟨fun _ => trivial, fun h => (c3 h).elim, fun h => (c4 h).elim⟩
  have hsw01 : ({w0, w1, w2, w3, w4} : B) = {w1, w0, w2, w3, w4} := by
    ext z; simp only [mem_insert, mem_singleton]
    exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
  by_cases hord : (B0.1 ∩ {w0, w1, w2, w3, w4}).card ≤ (B1.1 ∩ {w0, w1, w2, w3, w4}).card
  · exact hrun w0 w1 w2 w3 w4 i0 i1 B0 B1 hw01 hm2.2.1.symm hm3.2.1.symm hm4.2.1.symm
      hm2.2.2.1.symm hm3.2.2.1.symm hm4.2.2.1.symm hw23 hw24 hw34 hw0x hw1x hm2.2.2.2 hm3.2.2.2 hm4.2.2.2
      hWeq hi01 hp0 hp1 hB0c hB1c hord
  · exact hrun w1 w0 w2 w3 w4 i1 i0 B1 B0 hw01.symm hm2.2.2.1.symm hm3.2.2.1.symm hm4.2.2.1.symm
      hm2.2.1.symm hm3.2.1.symm hm4.2.1.symm hw23 hw24 hw34 hw1x hw0x hm2.2.2.2 hm3.2.2.2 hm4.2.2.2
      (hWeq.trans hsw01) hi01.symm hp1 hp0 hB1c hB0c
      (by rw [← hsw01]; omega)
