import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1
/-! Proof of H4.R1.H3 (B1_4): rdeg(x) = 6, ac(x) = 2, td(x) = 1, qd(x) = 1 is impossible. -/
open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private c2 b2n bit pop3 pop5 minC2 colCost X g13 dp3_0 dp3_1 dp3_2 dp3_3 dp3_4 tbl4_3 dp2_0 dp2_1 dp2_2 dp2_3 dp2_4 tbl4_2 dpe_0 dpe_1 dpe_2 dpe_3 dpe_4 tbl4_e1 eA eB mF degW d10 anyUp aR sub3 or3 and3 diff3 and5 or10 edgeBit sub5 bT2 minR3 fD mpr vrW vW cuF clF ceF stepCheck0 pminCheck0 stepCheck1 pminCheck1 DpB14Ok mp0 cln2 cU cny2 cm01 anyUp_eq_true aR_eq_true if_false_eq_true anyUp_exists aR_exists G1 G2 G3 G4
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1

namespace B14Decide

private lemma sc0e {mc : Nat} {f g : Nat → Nat → Nat} (h : stepCheck0 mc f g = true)
    {P R p k : Nat} (hP : P ≤ 16) (hR : R ≤ 12) (hp : p ≤ 5) (hk : k ≤ mc)
    (hPp : P + p ≤ 16) (hRk : R + k ≤ 12) (hf : f P R < 999) (hc : colCost mc p 0 k < 999) :
    g (P + p) (R + k) ≤ f P R + colCost mc p 0 k := by
  unfold stepCheck0 at h
  simp only [List.all_eq_true,List.mem_range] at h
  have h1 := h P (by omega) R (by omega) p (by omega) k (by omega)
  have hcond : (P + p ≤ 16 && R + k ≤ 12 && f P R < 999 && colCost mc p 0 k < 999) = true := by
    simp [hPp,hRk,hf,hc]
  rw [if_pos hcond,decide_eq_true_eq] at h1
  exact h1
private lemma pm0e {f g : Nat → Nat → Nat} (h : pminCheck0 f g = true)
    {P R1 R2 : Nat} (hP : P ≤ 16) (hR1 : R1 ≤ 12) (hR2 : R2 ≤ 12) (hle : R1 ≤ R2) :
    g P R2 ≤ f P R1 := by
  unfold pminCheck0 at h
  simp only [List.all_eq_true,List.mem_range] at h
  have h1 := h P (by omega) R1 (by omega) R2 (by omega)
  rw [if_pos hle,decide_eq_true_eq] at h1
  exact h1
private lemma sc1e {f g : Nat → Nat → Nat → Nat} (h : stepCheck1 f g = true)
    {P e R p q k : Nat} (hP : P ≤ 16) (he : e ≤ 1) (hR : R ≤ 12) (hp : p ≤ 5) (hq : q ≤ 1) (hk : k ≤ 3)
    (hPp : P + p ≤ 16) (heq : e + q ≤ 1) (hRk : R + k ≤ 12) (hf : f P e R < 999) (hc : colCost 3 p q k < 999) :
    g (P + p) (e + q) (R + k) ≤ f P e R + colCost 3 p q k := by
  unfold stepCheck1 at h
  simp only [List.all_eq_true,List.mem_range] at h
  have h1 := h P (by omega) e (by omega) R (by omega) p (by omega) q (by omega) k (by omega)
  have hcond : (P + p ≤ 16 && e + q ≤ 1 && R + k ≤ 12 && f P e R < 999 && colCost 3 p q k < 999) = true := by
    simp [hPp,heq,hRk,hf,hc]
  rw [if_pos hcond,decide_eq_true_eq] at h1
  exact h1
private lemma pm1e {f : Nat → Nat → Nat → Nat} {g : Nat → Nat → Nat} (h : pminCheck1 f g = true)
    {P R1 R2 : Nat} (hP : P ≤ 16) (hR1 : R1 ≤ 12) (hR2 : R2 ≤ 12) (hle : R1 ≤ R2) :
    g P R2 ≤ f P 1 R1 := by
  unfold pminCheck1 at h
  simp only [List.all_eq_true,List.mem_range] at h
  have h1 := h P (by omega) R1 (by omega) R2 (by omega)
  rw [if_pos hle,decide_eq_true_eq] at h1
  exact h1
private lemma minC2_le_15 {k s : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hs : s ≤ 6) (hs4 : s ≤ 4 * k) :
    minC2 k s ≤ 15 := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;>
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | decide | omega
private lemma colCost_le_15 {mc p q k : Nat} (hp : p ≤ 5) (hq : q ≤ 1) (hs : p + 2 * q ≤ 6)
    (hk1 : 1 ≤ k) (hkm : k ≤ mc) (hb : 2 * p + 2 * q + 3 * k ≤ 11) (hs4 : 6 - p - 2 * q ≤ 4 * k) :
    colCost mc p q k ≤ 15 := by
  unfold colCost
  have h1 : (5 < p || 1 < q || 6 < p + 2 * q || k == 0 || mc < k || 11 < 2 * p + 2 * q + 3 * k) = false := by
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]
    refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  rw [if_neg (by simp [h1])]
  exact minC2_le_15 hk1 (by omega) (by omega) hs4
private lemma te0s {mc : Nat} {d0 d1 d2 d3 d4 tbl : Nat → Nat → Nat}
    (hd0 : d0 0 0 = 0)
    (hs1 : stepCheck0 mc d0 d1 = true) (hs2 : stepCheck0 mc d1 d2 = true)
    (hs3 : stepCheck0 mc d2 d3 = true) (hs4 : stepCheck0 mc d3 d4 = true)
    (hpm : pminCheck0 d4 tbl = true)
    {p1 p2 p3 p4 k1 k2 k3 k4 Rmax : Nat}
    (hp1 : p1 ≤ 5) (hp2 : p2 ≤ 5) (hp3 : p3 ≤ 5) (hp4 : p4 ≤ 5)
    (hk1 : 1 ≤ k1 ∧ k1 ≤ mc) (hk2 : 1 ≤ k2 ∧ k2 ≤ mc) (hk3 : 1 ≤ k3 ∧ k3 ≤ mc) (hk4 : 1 ≤ k4 ∧ k4 ≤ mc)
    (hb1 : 2 * p1 + 3 * k1 ≤ 11) (hb2 : 2 * p2 + 3 * k2 ≤ 11) (hb3 : 2 * p3 + 3 * k3 ≤ 11) (hb4 : 2 * p4 + 3 * k4 ≤ 11)
    (h41 : 6 - p1 ≤ 4 * k1) (h42 : 6 - p2 ≤ 4 * k2) (h43 : 6 - p3 ≤ 4 * k3) (h44 : 6 - p4 ≤ 4 * k4)
    (hP : p1 + p2 + p3 + p4 ≤ 16) (hR : k1 + k2 + k3 + k4 ≤ Rmax) (hRmax : Rmax ≤ 12) :
    tbl (p1 + p2 + p3 + p4) Rmax ≤
      colCost mc p1 0 k1 + colCost mc p2 0 k2 + colCost mc p3 0 k3 + colCost mc p4 0 k4 := by
  have hc1 := colCost_le_15 (q := 0) hp1 (by omega) (by omega) hk1.1 hk1.2 (by omega) (by omega)
  have hc2 := colCost_le_15 (q := 0) hp2 (by omega) (by omega) hk2.1 hk2.2 (by omega) (by omega)
  have hc3 := colCost_le_15 (q := 0) hp3 (by omega) (by omega) hk3.1 hk3.2 (by omega) (by omega)
  have hc4 := colCost_le_15 (q := 0) hp4 (by omega) (by omega) hk4.1 hk4.2 (by omega) (by omega)
  have h1 : d1 p1 k1 ≤ colCost mc p1 0 k1 := by
    have := sc0e hs1 (P := 0) (R := 0) (by omega) (by omega) hp1 hk1.2 (by omega) (by omega)
      (by omega) (by omega)
    simpa [hd0] using this
  have h2 : d2 (p1 + p2) (k1 + k2) ≤ d1 p1 k1 + colCost mc p2 0 k2 :=
    sc0e hs2 (by omega) (by omega) hp2 hk2.2 (by omega) (by omega) (by omega) (by omega)
  have h3 : d3 (p1 + p2 + p3) (k1 + k2 + k3) ≤ d2 (p1 + p2) (k1 + k2) + colCost mc p3 0 k3 :=
    sc0e hs3 (by omega) (by omega) hp3 hk3.2 (by omega) (by omega) (by omega) (by omega)
  have h4 : d4 (p1 + p2 + p3 + p4) (k1 + k2 + k3 + k4) ≤ d3 (p1 + p2 + p3) (k1 + k2 + k3) + colCost mc p4 0 k4 :=
    sc0e hs4 (by omega) (by omega) hp4 hk4.2 (by omega) (by omega) (by omega) (by omega)
  have h5 := pm0e hpm hP (by omega) hRmax hR
  omega
private lemma te1s (hDp : DpB14Ok)
    {p1 p2 p3 p4 q1 q2 q3 q4 k1 k2 k3 k4 Rmax : Nat}
    (hp1 : p1 ≤ 5) (hp2 : p2 ≤ 5) (hp3 : p3 ≤ 5) (hp4 : p4 ≤ 5)
    (hs1 : p1 + 2 * q1 ≤ 6) (hs2 : p2 + 2 * q2 ≤ 6) (hs3 : p3 + 2 * q3 ≤ 6) (hs4 : p4 + 2 * q4 ≤ 6)
    (hk1 : 1 ≤ k1 ∧ k1 ≤ 3) (hk2 : 1 ≤ k2 ∧ k2 ≤ 3) (hk3 : 1 ≤ k3 ∧ k3 ≤ 3) (hk4 : 1 ≤ k4 ∧ k4 ≤ 3)
    (hb1 : 2 * p1 + 2 * q1 + 3 * k1 ≤ 11) (hb2 : 2 * p2 + 2 * q2 + 3 * k2 ≤ 11)
    (hb3 : 2 * p3 + 2 * q3 + 3 * k3 ≤ 11) (hb4 : 2 * p4 + 2 * q4 + 3 * k4 ≤ 11)
    (h41 : 6 - p1 - 2 * q1 ≤ 4 * k1) (h42 : 6 - p2 - 2 * q2 ≤ 4 * k2)
    (h43 : 6 - p3 - 2 * q3 ≤ 4 * k3) (h44 : 6 - p4 - 2 * q4 ≤ 4 * k4)
    (hP : p1 + p2 + p3 + p4 ≤ 16) (hQ : q1 + q2 + q3 + q4 = 1)
    (hR : k1 + k2 + k3 + k4 ≤ Rmax) (hRmax : Rmax ≤ 12) :
    tbl4_e1 (p1 + p2 + p3 + p4) Rmax ≤
      colCost 3 p1 q1 k1 + colCost 3 p2 q2 k2 + colCost 3 p3 q3 k3 + colCost 3 p4 q4 k4 := by
  have hc1 := colCost_le_15 (mc := 3) hp1 (by omega) hs1 hk1.1 hk1.2 hb1 h41
  have hc2 := colCost_le_15 (mc := 3) hp2 (by omega) hs2 hk2.1 hk2.2 hb2 h42
  have hc3 := colCost_le_15 (mc := 3) hp3 (by omega) hs3 hk3.1 hk3.2 hb3 h43
  have hc4 := colCost_le_15 (mc := 3) hp4 (by omega) hs4 hk4.1 hk4.2 hb4 h44
  have h1 : dpe_1 p1 q1 k1 ≤ colCost 3 p1 q1 k1 := by
    have h00 : dpe_0 0 0 0 = 0 := rfl
    have hlt0 : dpe_0 0 0 0 < 999 := by rw [h00];omega
    have hst := sc1e hDp.2.2.2.2.2.2.2.2.2.2.1 (P := 0) (e := 0) (R := 0) (p := p1) (q := q1) (k := k1)
      (by omega) (by omega) (by omega) hp1 (by omega) hk1.2
      (by omega) (by omega) (by omega) hlt0 (by omega)
    rw [Nat.zero_add,Nat.zero_add,Nat.zero_add,h00,Nat.zero_add] at hst
    exact hst
  have h2 : dpe_2 (p1 + p2) (q1 + q2) (k1 + k2) ≤ dpe_1 p1 q1 k1 + colCost 3 p2 q2 k2 :=
    sc1e hDp.2.2.2.2.2.2.2.2.2.2.2.1 (P := p1) (e := q1) (R := k1) (p := p2) (q := q2) (k := k2)
      (by omega) (by omega) (by omega) hp2 (by omega) hk2.2
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 : dpe_3 (p1 + p2 + p3) (q1 + q2 + q3) (k1 + k2 + k3) ≤
      dpe_2 (p1 + p2) (q1 + q2) (k1 + k2) + colCost 3 p3 q3 k3 :=
    sc1e hDp.2.2.2.2.2.2.2.2.2.2.2.2.1 (P := p1 + p2) (e := q1 + q2) (R := k1 + k2) (p := p3) (q := q3) (k := k3)
      (by omega) (by omega) (by omega) hp3 (by omega) hk3.2
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 : dpe_4 (p1 + p2 + p3 + p4) 1 (k1 + k2 + k3 + k4) ≤
      dpe_3 (p1 + p2 + p3) (q1 + q2 + q3) (k1 + k2 + k3) + colCost 3 p4 q4 k4 := by
    have hst := sc1e hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (P := p1 + p2 + p3) (e := q1 + q2 + q3) (R := k1 + k2 + k3)
      (p := p4) (q := q4) (k := k4) (by omega) (by omega) (by omega) hp4 (by omega) hk4.2
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [show q1 + q2 + q3 + q4 = 1 by omega] at hst
  have h5 := pm1e hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hP (by omega) hRmax hR
  omega
private lemma anyUp_eq_false {n lo : Nat} {f : Nat → Bool}
    (hf : ∀ x, lo ≤ x → x < lo + n → f x = false) : anyUp n lo f = false := by
  induction n generalizing lo with
 | zero => rfl
 | succ k ih =>
    unfold anyUp
    rw [hf lo (le_refl _) (by omega),Bool.false_or]
    exact ih (fun x h1 h2 => hf x (by omega) (by omega))
private lemma aR_eq_false {lo hi : Nat} {f : Nat → Bool}
    (hf : ∀ x, lo ≤ x → x ≤ hi → f x = false) : aR lo hi f = false := by
  unfold aR
  split_ifs with h
  · rfl
  · exact anyUp_eq_false (fun x h1 h2 => hf x h1 (by omega))
private lemma bit_mask2 (b0 b1 : Bool) :
    let m := b2n b0 + 2 * b2n b1
    m ≤ 3 ∧ bit m 0 = b0 ∧ bit m 1 = b1 := by
  cases b0 <;> cases b1 <;> decide
private lemma bit_mask3 (b0 b1 b2 : Bool) :
    let m := b2n b0 + 2 * b2n b1 + 4 * b2n b2
    m ≤ 7 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide
private lemma bit_mask5 (b0 b1 b2 b3 b4 : Bool) :
    let m := b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4
    m ≤ 31 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧ bit m 3 = b3 ∧ bit m 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
private lemma bit_and5_eq (a b k : Nat) (hk : k < 5) :
    bit (and5 a b) k = (bit a k && bit b k) := by
  unfold and5
  have h := bit_mask5 (bit a 0 && bit b 0) (bit a 1 && bit b 1) (bit a 2 && bit b 2)
                      (bit a 3 && bit b 3) (bit a 4 && bit b 4)
  have heq : b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) * 2 +
      b2n (bit a 2 && bit b 2) * 4 + b2n (bit a 3 && bit b 3) * 8 +
      b2n (bit a 4 && bit b 4) * 16 =
      b2n (bit a 0 && bit b 0) + 2 * b2n (bit a 1 && bit b 1) +
      4 * b2n (bit a 2 && bit b 2) + 8 * b2n (bit a 3 && bit b 3) +
      16 * b2n (bit a 4 && bit b 4) := by ring
  rw [heq]
  interval_cases k
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2
private lemma pop5_and5 (a b : Nat) :
    pop5 (and5 a b) = b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) +
      b2n (bit a 2 && bit b 2) + b2n (bit a 3 && bit b 3) + b2n (bit a 4 && bit b 4) := by
  unfold pop5
  rw [bit_and5_eq a b 0 (by omega), bit_and5_eq a b 1 (by omega), bit_and5_eq a b 2 (by omega),
      bit_and5_eq a b 3 (by omega), bit_and5_eq a b 4 (by omega)]
private lemma bit_mask7 (e0 e1 e2 e3 e4 e5 e6 : Bool) :
    let ew := b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 +
              32 * b2n e5 + 64 * b2n e6
    ew ≤ 127 ∧
    degW ew 0 = b2n e0 + b2n e1 + b2n e2 + b2n e3 ∧
    degW ew 1 = b2n e0 + b2n e4 + b2n e5 + b2n e6 ∧
    degW ew 2 = b2n e1 + b2n e4 ∧
    degW ew 3 = b2n e2 + b2n e5 ∧
    degW ew 4 = b2n e3 + b2n e6 ∧
    bit ew 0 = e0 ∧ bit ew 1 = e1 ∧ bit ew 2 = e2 ∧ bit ew 3 = e3 ∧ bit ew 4 = e4 ∧
    bit ew 5 = e5 ∧ bit ew 6 = e6 ∧ bit ew 7 = false ∧ bit ew 8 = false ∧ bit ew 9 = false := by
  have hb : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
  have h0 := hb e0;have h1 := hb e1;have h2 := hb e2;have h3 := hb e3
  have h4 := hb e4;have h5 := hb e5;have h6 := hb e6
  dsimp only
  have hbits : bit (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) 0 = e0 ∧
      bit (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) 1 = e1 ∧
      bit (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) 2 = e2 ∧
      bit (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) 3 = e3 ∧
      bit (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) 4 = e4 ∧
      bit (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) 5 = e5 ∧
      bit (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) 6 = e6 ∧
      bit (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) 7 = false ∧
      bit (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) 8 = false ∧
      bit (b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 + 32 * b2n e5 + 64 * b2n e6) 9 = false := by
    unfold bit
    have hbt : b2n true = 1 := rfl;have hbf : b2n false = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases e0 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
    · cases e1 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
    · cases e2 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
    · cases e3 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
    · cases e4 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
    · cases e5 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
    · cases e6 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
    · simp only [beq_eq_false_iff_ne];omega
    · simp only [beq_eq_false_iff_ne];omega
    · simp only [beq_eq_false_iff_ne];omega
  have hbf : b2n false = 0 := rfl
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2.1,
    hbits.2.2.2.2.1, hbits.2.2.2.2.2.1, hbits.2.2.2.2.2.2.1, hbits.2.2.2.2.2.2.2.1,
    hbits.2.2.2.2.2.2.2.2.1, hbits.2.2.2.2.2.2.2.2.2⟩
  · change b2n (bit _ 0) + b2n (bit _ 1) + b2n (bit _ 2) + b2n (bit _ 3) = _;rw [hbits.1,hbits.2.1,hbits.2.2.1,hbits.2.2.2.1]
  · change b2n (bit _ 0) + b2n (bit _ 4) + b2n (bit _ 5) + b2n (bit _ 6) = _;rw [hbits.1,hbits.2.2.2.2.1,hbits.2.2.2.2.2.1,hbits.2.2.2.2.2.2.1]
  · change b2n (bit _ 1) + b2n (bit _ 4) + b2n (bit _ 7) + b2n (bit _ 8) = _;rw [hbits.2.1,hbits.2.2.2.2.1,hbits.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.1,hbf];omega
  · change b2n (bit _ 2) + b2n (bit _ 5) + b2n (bit _ 7) + b2n (bit _ 9) = _;rw [hbits.2.2.1,hbits.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.2,hbf];omega
  · change b2n (bit _ 3) + b2n (bit _ 6) + b2n (bit _ 8) + b2n (bit _ 9) = _;rw [hbits.2.2.2.1,hbits.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.2,hbf];omega
private lemma bit_mask10_val (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) :
    let x := b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4 +
             32 * b2n b5 + 64 * b2n b6 + 128 * b2n b7 + 256 * b2n b8 + 512 * b2n b9
    bit x 0 = b0 ∧ bit x 1 = b1 ∧ bit x 2 = b2 ∧ bit x 3 = b3 ∧ bit x 4 = b4 ∧
    bit x 5 = b5 ∧ bit x 6 = b6 ∧ bit x 7 = b7 ∧ bit x 8 = b8 ∧ bit x 9 = b9 := by
  have hb : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
  have h0 := hb b0;have h1 := hb b1;have h2 := hb b2;have h3 := hb b3;have h4 := hb b4
  have h5 := hb b5;have h6 := hb b6;have h7 := hb b7;have h8 := hb b8;have h9 := hb b9
  dsimp only;unfold bit
  have hbt : b2n true = 1 := rfl;have hbf : b2n false = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases b0 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
  · cases b1 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
  · cases b2 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
  · cases b3 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
  · cases b4 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
  · cases b5 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
  · cases b6 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
  · cases b7 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
  · cases b8 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
  · cases b9 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
private lemma bit_mF (m : Nat) (hm : m ≤ 31) :
    ∀ e < 10, bit (mF m) e = (bit m (eA e) && bit m (eB e)) := by
  have hall : (List.range 32).all (fun m =>
      (List.range 10).all (fun e => bit (mF m) e == (bit m (eA e) && bit m (eB e)))) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at hall
  intro e he
  exact hall m (by omega) e he
private lemma bit_or10_eq (a b : Nat) (_ha : a ≤ 1023) (_hb : b ≤ 1023) (e : Nat) (he : e < 10) :
    bit (or10 a b) e = (bit a e || bit b e) := by
  have h := bit_mask10_val
    (bit a 0 || bit b 0) (bit a 1 || bit b 1) (bit a 2 || bit b 2) (bit a 3 || bit b 3) (bit a 4 || bit b 4)
    (bit a 5 || bit b 5) (bit a 6 || bit b 6) (bit a 7 || bit b 7) (bit a 8 || bit b 8) (bit a 9 || bit b 9)
  have heq : or10 a b =
      b2n (bit a 0 || bit b 0) + 2 * b2n (bit a 1 || bit b 1) + 4 * b2n (bit a 2 || bit b 2) +
      8 * b2n (bit a 3 || bit b 3) + 16 * b2n (bit a 4 || bit b 4) + 32 * b2n (bit a 5 || bit b 5) +
      64 * b2n (bit a 6 || bit b 6) + 128 * b2n (bit a 7 || bit b 7) + 256 * b2n (bit a 8 || bit b 8) +
      512 * b2n (bit a 9 || bit b 9) := by unfold or10;omega
  rw [heq]
  match e with
 | 0 => exact h.1
 | 1 => exact h.2.1
 | 2 => exact h.2.2.1
 | 3 => exact h.2.2.2.1
 | 4 => exact h.2.2.2.2.1
 | 5 => exact h.2.2.2.2.2.1
 | 6 => exact h.2.2.2.2.2.2.1
 | 7 => exact h.2.2.2.2.2.2.2.1
 | 8 => exact h.2.2.2.2.2.2.2.2.1
 | 9 => exact h.2.2.2.2.2.2.2.2.2
 | _ + 10 => omega
private lemma or10_le (a b : Nat) : or10 a b ≤ 1023 := by
  unfold or10
  have h : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> decide
  have h0 := h (bit a 0 || bit b 0);have h1 := h (bit a 1 || bit b 1)
  have h2 := h (bit a 2 || bit b 2);have h3 := h (bit a 3 || bit b 3)
  have h4 := h (bit a 4 || bit b 4);have h5 := h (bit a 5 || bit b 5)
  have h6 := h (bit a 6 || bit b 6);have h7 := h (bit a 7 || bit b 7)
  have h8 := h (bit a 8 || bit b 8);have h9 := h (bit a 9 || bit b 9)
  omega
private lemma d10_iff (a b : Nat) :
    d10 a b = true ↔ ∀ e < 10, (!(bit a e && bit b e)) = true := by
  unfold d10
  constructor
  · intro h e he
    simp only [Bool.and_eq_true] at h
    match e with
    | 0 => exact h.1.1.1.1.1.1.1.1.1
    | 1 => exact h.1.1.1.1.1.1.1.1.2
    | 2 => exact h.1.1.1.1.1.1.1.2
    | 3 => exact h.1.1.1.1.1.1.2
    | 4 => exact h.1.1.1.1.1.2
    | 5 => exact h.1.1.1.1.2
    | 6 => exact h.1.1.1.2
    | 7 => exact h.1.1.2
    | 8 => exact h.1.2
    | 9 => exact h.2
    | _ + 10 => omega
  · intro h
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
      h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩, h 8 (by omega)⟩, h 9 (by omega)⟩
private lemma d10_or10_right {a b c : Nat} (hb : b ≤ 1023) (hc : c ≤ 1023)
    (hab : d10 a b = true) (hac : d10 a c = true) :
    d10 a (or10 b c) = true := by
  rw [d10_iff] at hab hac ⊢
  intro e he
  rw [bit_or10_eq b c hb hc e he]
  have h1 := hab e he;have h2 := hac e he
  cases ha' : bit a e <;> cases hb' : bit b e <;> cases hc' : bit c e <;> simp_all
private lemma mF_le (m : Nat) : mF m ≤ 1023 := by
  unfold mF
  have h : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> decide
  have h0 := h (bit m 0 && bit m 1);have h1 := h (bit m 0 && bit m 2)
  have h2 := h (bit m 0 && bit m 3);have h3 := h (bit m 0 && bit m 4)
  have h4 := h (bit m 1 && bit m 2);have h5 := h (bit m 1 && bit m 3)
  have h6 := h (bit m 1 && bit m 4);have h7 := h (bit m 2 && bit m 3)
  have h8 := h (bit m 2 && bit m 4);have h9 := h (bit m 3 && bit m 4)
  omega
private lemma sub3_of_bits {a b : Nat}
    (h0 : bit a 0 = true → bit b 0 = true)
    (h1 : bit a 1 = true → bit b 1 = true)
    (h2 : bit a 2 = true → bit b 2 = true) : sub3 a b = true := by
  unfold sub3
  cases ha0 : bit a 0 <;> cases ha1 : bit a 1 <;> cases ha2 : bit a 2 <;> simp_all
private lemma sub5_of_bits {a b : Nat}
    (h0 : bit a 0 = true → bit b 0 = true)
    (h1 : bit a 1 = true → bit b 1 = true)
    (h2 : bit a 2 = true → bit b 2 = true)
    (h3 : bit a 3 = true → bit b 3 = true)
    (h4 : bit a 4 = true → bit b 4 = true) : sub5 a b = true := by
  unfold sub5
  cases ha0 : bit a 0 <;> cases ha1 : bit a 1 <;> cases ha2 : bit a 2 <;>
  cases ha3 : bit a 3 <;> cases ha4 : bit a 4 <;> simp_all
private lemma bit_or3 (a b : Nat) :
    bit (or3 a b) 0 = (bit a 0 || bit b 0) ∧
    bit (or3 a b) 1 = (bit a 1 || bit b 1) ∧
    bit (or3 a b) 2 = (bit a 2 || bit b 2) := by
  unfold or3
  have h := bit_mask3 (bit a 0 || bit b 0) (bit a 1 || bit b 1) (bit a 2 || bit b 2)
  have heq : b2n (bit a 0 || bit b 0) + b2n (bit a 1 || bit b 1) * 2 + b2n (bit a 2 || bit b 2) * 4 =
      b2n (bit a 0 || bit b 0) + 2 * b2n (bit a 1 || bit b 1) + 4 * b2n (bit a 2 || bit b 2) := by omega
  rw [heq];exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
private lemma or3_eq_7 {a b : Nat}
    (h0 : (bit a 0 || bit b 0) = true) (h1 : (bit a 1 || bit b 1) = true) (h2 : (bit a 2 || bit b 2) = true) :
    or3 a b = 7 := by
  unfold or3;rw [h0,h1,h2];decide
private lemma bit_and3 (a b : Nat) :
    bit (and3 a b) 0 = (bit a 0 && bit b 0) ∧
    bit (and3 a b) 1 = (bit a 1 && bit b 1) ∧
    bit (and3 a b) 2 = (bit a 2 && bit b 2) := by
  unfold and3
  have h := bit_mask3 (bit a 0 && bit b 0) (bit a 1 && bit b 1) (bit a 2 && bit b 2)
  have heq : b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) * 2 + b2n (bit a 2 && bit b 2) * 4 =
      b2n (bit a 0 && bit b 0) + 2 * b2n (bit a 1 && bit b 1) + 4 * b2n (bit a 2 && bit b 2) := by omega
  rw [heq];exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
private lemma pop3_and3 (a b : Nat) :
    pop3 (and3 a b) = b2n (bit a 0 && bit b 0) + b2n (bit a 1 && bit b 1) + b2n (bit a 2 && bit b 2) := by
  have h := bit_and3 a b;unfold pop3;rw [h.1,h.2.1,h.2.2]
private lemma pop3_diff3_diff3 (a b c : Nat) :
    pop3 (diff3 (diff3 a b) c) =
      b2n (bit a 0 && !bit b 0 && !bit c 0) + b2n (bit a 1 && !bit b 1 && !bit c 1) +
      b2n (bit a 2 && !bit b 2 && !bit c 2) := by
  unfold diff3 pop3
  have h1 := bit_mask3 (bit a 0 && !bit b 0) (bit a 1 && !bit b 1) (bit a 2 && !bit b 2)
  have heq1 : b2n (bit a 0 && !bit b 0) + b2n (bit a 1 && !bit b 1) * 2 + b2n (bit a 2 && !bit b 2) * 4 =
      b2n (bit a 0 && !bit b 0) + 2 * b2n (bit a 1 && !bit b 1) + 4 * b2n (bit a 2 && !bit b 2) := by omega
  rw [heq1,h1.2.1,h1.2.2.1,h1.2.2.2]
  have h2 := bit_mask3 (bit a 0 && !bit b 0 && !bit c 0) (bit a 1 && !bit b 1 && !bit c 1) (bit a 2 && !bit b 2 && !bit c 2)
  have heq2 : b2n (bit a 0 && !bit b 0 && !bit c 0) + b2n (bit a 1 && !bit b 1 && !bit c 1) * 2 +
      b2n (bit a 2 && !bit b 2 && !bit c 2) * 4 =
      b2n (bit a 0 && !bit b 0 && !bit c 0) + 2 * b2n (bit a 1 && !bit b 1 && !bit c 1) +
      4 * b2n (bit a 2 && !bit b 2 && !bit c 2) := by omega
  rw [heq2,h2.2.1,h2.2.2.1,h2.2.2.2]
private lemma degW_le_fD {ew forb : Nat} (hd : d10 ew forb = true) :
    degW ew 0 ≤ fD forb 0 ∧ degW ew 1 ≤ fD forb 1 ∧ degW ew 2 ≤ fD forb 2 ∧
    degW ew 3 ≤ fD forb 3 ∧ degW ew 4 ≤ fD forb 4 := by
  rw [d10_iff] at hd
  have hle (e : Nat) (he : e < 10) : b2n (bit ew e) ≤ b2n (!bit forb e) := by
    have := hd e he;cases h1 : bit ew e <;> cases h2 : bit forb e <;> simp_all [b2n]
  have h0 := hle 0 (by omega);have h1 := hle 1 (by omega);have h2 := hle 2 (by omega)
  have h3 := hle 3 (by omega);have h4 := hle 4 (by omega);have h5 := hle 5 (by omega)
  have h6 := hle 6 (by omega);have h7 := hle 7 (by omega);have h8 := hle 8 (by omega);have h9 := hle 9 (by omega)
  change b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) ≤ b2n (!bit forb 0) + b2n (!bit forb 1) + b2n (!bit forb 2) + b2n (!bit forb 3) ∧
         b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) ≤ b2n (!bit forb 0) + b2n (!bit forb 4) + b2n (!bit forb 5) + b2n (!bit forb 6) ∧
         b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) ≤ b2n (!bit forb 1) + b2n (!bit forb 4) + b2n (!bit forb 7) + b2n (!bit forb 8) ∧
         b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) + b2n (bit ew 9) ≤ b2n (!bit forb 2) + b2n (!bit forb 5) + b2n (!bit forb 7) + b2n (!bit forb 9) ∧
         b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) + b2n (bit ew 9) ≤ b2n (!bit forb 3) + b2n (!bit forb 6) + b2n (!bit forb 8) + b2n (!bit forb 9)
  omega
private lemma mp0_le_mpr (tdw qdw e fd ba : Nat) (he : e ≤ fd) :
    mp0 tdw qdw e ba ≤ mpr tdw qdw fd ba := by
  unfold mp0 mpr;dsimp only
  split_ifs <;> simp_all [Bool.or_eq_true, decide_eq_true_eq] <;> omega
private lemma vrW_of_vW (tdw qdw buPop e fd ba p r : Nat)
    (he : e ≤ fd) (hr : (if 0 < p then 5 else e) ≤ r)
    (hv : vW tdw qdw buPop e ba p r = true) :
    vrW tdw qdw buPop fd ba p = true := by
  unfold vW at hv;unfold vrW
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hv ⊢
  by_cases hp : 0 < p
  · simp only [hp,↓reduceIte,or_true] at hr hv ⊢
    omega
  · have hp0 : p = 0 := by omega
    subst hp0
    simp only [Nat.lt_irrefl,↓reduceIte,or_true,true_and] at hr hv ⊢
    split_ifs at hv <;> omega
private lemma t3l2 (hDp : DpB14Ok) {P R1 R2 : Nat} (hP : P ≤ 16) (hR1 : R1 ≤ 8) (h12 : R1 ≤ R2) (hR2 : R2 ≤ 12) :
    tbl4_3 P R2 ≤ tbl4_2 P R1 := by
  have h := List.all_eq_true.mp hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h R1 (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h R2 (List.mem_range.mpr (by omega))
  rw [if_pos h12,decide_eq_true_eq] at h;exact h
private lemma tea (hDp : DpB14Ok) {P R1 R2 : Nat} (hP : P ≤ 16) (h12 : R1 ≤ R2) (hR2 : R2 ≤ 12) :
    tbl4_e1 P R2 ≤ tbl4_e1 P R1 := by
  have h := List.all_eq_true.mp hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h R1 (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h R2 (List.mem_range.mpr (by omega))
  rw [if_pos h12,decide_eq_true_eq] at h;exact h
private lemma minR3_le (hDp : DpB14Ok) {c2B P R : Nat} (hP : P ≤ 16) (hR4 : 4 ≤ R) (hR12 : R ≤ 12)
    (h15 : c2B + tbl4_3 P R ≤ 15) : minR3 c2B P ≤ R := by
  have h := List.all_eq_true.mp hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c2B (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h P (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h R (List.mem_range.mpr (by omega))
  have hc : (decide (4 ≤ R) && decide (c2B + tbl4_3 P R ≤ 15)) = true := by simp [hR4,h15]
  rw [if_pos hc,decide_eq_true_eq] at h;exact h
private lemma hss {ew forb : Nat} (hew : ew ≤ 127) (hd : d10 ew forb = true)
    (s0 s1 s2 s3 s4 : Bool) :
    let e0 := degW ew 0;let e1 := degW ew 1;let e2 := degW ew 2;let e3 := degW ew 3;let e4 := degW ew 4
    let cntS := b2n s0 + b2n s1 + b2n s2 + b2n s3 + b2n s4
    let freeInS :=
      b2n (s0 && s1 && !bit forb 0) + b2n (s0 && s2 && !bit forb 1) +
      b2n (s0 && s3 && !bit forb 2) + b2n (s0 && s4 && !bit forb 3) +
      b2n (s1 && s2 && !bit forb 4) + b2n (s1 && s3 && !bit forb 5) +
      b2n (s1 && s4 && !bit forb 6)
    10 * cntS - 2 * freeInS ≤
      (if s0 then 10 - e0 else e0) + (if s1 then 10 - e1 else e1) +
      (if s2 then 10 - e2 else e2) + (if s3 then 10 - e3 else e3) + (if s4 then 10 - e4 else e4) := by
  rw [d10_iff] at hd
  have h7 : bit ew 7 = false := by unfold bit;simp only [beq_eq_false_iff_ne];omega
  have h8 : bit ew 8 = false := by unfold bit;simp only [beq_eq_false_iff_ne];omega
  have h9 : bit ew 9 = false := by unfold bit;simp only [beq_eq_false_iff_ne];omega
  have he (k : Nat) (hk : k < 7) : b2n (bit ew k) ≤ b2n (!bit forb k) := by
    have := hd k (by omega);cases h1 : bit ew k <;> cases h2 : bit forb k <;> simp_all [b2n]
  have h0 := he 0 (by omega);have h1 := he 1 (by omega);have h2 := he 2 (by omega)
  have h3 := he 3 (by omega);have h4 := he 4 (by omega);have h5 := he 5 (by omega);have h6 := he 6 (by omega)
  have hb (x : Bool) : b2n x ≤ 1 := by cases x <;> decide
  have ha0 := hb (bit ew 0);have ha1 := hb (bit ew 1);have ha2 := hb (bit ew 2);have ha3 := hb (bit ew 3)
  have ha4 := hb (bit ew 4);have ha5 := hb (bit ew 5);have ha6 := hb (bit ew 6)
  have hd0 : degW ew 0 = b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) := rfl
  have hd1 : degW ew 1 = b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) := rfl
  have hd2 : degW ew 2 = b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) := rfl
  have hd3 : degW ew 3 = b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) + b2n (bit ew 9) := rfl
  have hd4 : degW ew 4 = b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) + b2n (bit ew 9) := rfl
  dsimp only
  rw [hd0,hd1,hd2,hd3,hd4,h7,h8,h9]
  have hbf : b2n false = 0 := rfl
  rw [hbf]
  have hite (b c : Bool) : b2n (b && c) = if b then b2n c else 0 := by cases b <;> simp [b2n]
  rw [hite (s0 && s1),hite (s0 && s2),hite (s0 && s3),hite (s0 && s4),hite (s1 && s2),hite (s1 && s3),hite (s1 && s4)]
  have hedge (su sv : Bool) (a f : Nat) (haf : a ≤ f) :
      (if su then a else 0) + (if sv then a else 0) ≤
      (if su then 0 else a) + (if sv then 0 else a) + 2 * (if su && sv then f else 0) := by
    cases su <;> cases sv <;> simp <;> omega
  have hv (s : Bool) (x0 x1 x2 x3 : Nat) (hx : x0 + x1 + x2 + x3 ≤ 10) :
      10 * b2n s + (if s then 0 else x0) + (if s then 0 else x1) + (if s then 0 else x2) + (if s then 0 else x3) =
      (if s then 10 - (x0 + x1 + x2 + x3) else x0 + x1 + x2 + x3) +
      (if s then x0 else 0) + (if s then x1 else 0) + (if s then x2 else 0) + (if s then x3 else 0) := by
    cases s <;> simp [b2n] <;> omega
  have e01 := hedge s0 s1 _ _ h0;have e02 := hedge s0 s2 _ _ h1;have e03 := hedge s0 s3 _ _ h2
  have e04 := hedge s0 s4 _ _ h3;have e12 := hedge s1 s2 _ _ h4;have e13 := hedge s1 s3 _ _ h5
  have e14 := hedge s1 s4 _ _ h6
  have v0 := hv s0 (b2n (bit ew 0)) (b2n (bit ew 1)) (b2n (bit ew 2)) (b2n (bit ew 3)) (by omega)
  have v1 := hv s1 (b2n (bit ew 0)) (b2n (bit ew 4)) (b2n (bit ew 5)) (b2n (bit ew 6)) (by omega)
  have v2 := hv s2 (b2n (bit ew 1)) (b2n (bit ew 4)) 0 0 (by omega)
  have v3 := hv s3 (b2n (bit ew 2)) (b2n (bit ew 5)) 0 0 (by omega)
  have v4 := hv s4 (b2n (bit ew 3)) (b2n (bit ew 6)) 0 0 (by omega)
  have hsum : ∀ (a b c : Nat), a ≤ b + c → a - c ≤ b := fun _ _ _ h => by omega
  apply hsum
  simp only [ite_self] at v2 v3 v4
  omega
private lemma a_hcomb (f a b c e01 s234 t01 t234 : Nat)
    (hA : 10 * (1 + 1 + a + b + c) - 2 * f ≤ e01 + s234)
    (hB : e01 - 4 ≤ t01) (hC : s234 ≤ t234) :
    16 + (10 * a + 10 * b + 10 * c) - 2 * f ≤ t01 + t234 := by omega
private lemma a_hru (sLo r0' nw0 r1' nw1 r2' nw2 r3' nw3 r4' nw4 b0 b1 b2 b3 b4 p2 p3 p4 tM : Nat)
    (h1 : sLo ≤ (r0' + nw0) + (r1' + nw1) + (r2' + nw2) + (r3' + nw3) + (r4' + nw4))
    (h2 : 39 + tM + ((r0' + b0 + 4 + nw0) + (r1' + b1 + 4 + nw1) +
      (r2' + b2 + p2 + nw2) + (r3' + b3 + p3 + nw3) + (r4' + b4 + p4 + nw4)) ≤ 100) :
    39 + tM + (sLo + (b0 + 4) + (b1 + 4) + b2 + b3 + b4 + (p2 + p3 + p4)) ≤ 100 := by omega
private lemma a_huHi (tdw p r : Nat) (hr : (if 0 < p then 5 else 0) ≤ r) :
    min 7 ((10 - r + (min (if r == 6 || 0 < p then 8 else 9) (10 - 2 * tdw) - r)) / 2) ≤
    min 7 ((10 - (if decide (0 < p) then 5 else 0) +
      (min (if decide (0 < p) then 8 else 9) (10 - 2 * tdw) - (if decide (0 < p) then 5 else 0))) / 2) := by
  by_cases hp : 0 < p
  · simp only [hp,↓reduceIte,decide_true,Bool.or_true] at hr ⊢;omega
  · simp only [hp,↓reduceIte,decide_false,Bool.false_eq_true,Bool.or_false] at hr ⊢
    cases h6 : (r == 6)
    · simp only [Bool.false_eq_true,↓reduceIte];omega
    · simp only [↓reduceIte];omega
private lemma a_min_le (a b c : Nat) (h : b ≤ c) : min a b ≤ min a c := by omega
private lemma a_hrm (p r e : Nat) (hr : (if 0 < p then 5 else e) ≤ r) : (if 0 < p then 5 else 0) ≤ r := by
  by_cases hp : 0 < p <;> simp [hp] at hr ⊢ <;> omega
private lemma a_hrmd (p r e : Nat) (hr : (if 0 < p then 5 else e) ≤ r) : (if decide (0 < p) then 5 else 0) ≤ r := by
  by_cases hp : 0 < p <;> simp [hp] at hr ⊢ <;> omega
private lemma a_hry (u1 u2 w : Nat) (hu : u1 ≤ u2) :
    (if 3 ≤ u1 then min 2 w else 0) ≤ (if 3 ≤ u2 then 2 else 0) := by
  split_ifs <;> omega
private lemma a_hsp (P pdLo pdHi ryLo ryHi : Nat) (hpd : pdLo ≤ pdHi) (hry : ryLo ≤ ryHi) (hry8 : ryHi ≤ 8) :
    14 + pdLo + 2 * (8 - ryHi) + (max (P + 2) (4 + 4 * ((8 - ryHi + 1) / 2) + (8 - ryHi)) - P) ≤
    14 + pdHi + 2 * (8 - ryLo) + (max (P + 2) (4 + 4 * ((8 - ryLo + 1) / 2) + (8 - ryLo)) - P) := by omega
private lemma a_hna (a r1 r2 : Nat) (h : r1 ≤ r2) : max 1 (a + r1 - 11) ≤ max 1 (a + r2 - 11) := by omega
private lemma a_hpd (s1 a1 a2 b1 b2 q2 q3 q4 r2' r3' r4' nw2 nw3 nw4 r0' r1' nw0 nw1 : Nat)
    (hs : s1 ≤ (r0' + nw0) + (r1' + nw1) + (r2' + nw2) + (r3' + nw3) + (r4' + nw4))
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    s1 + a1 + b1 + 2 * (q2 + q3 + q4) ≤
    (r0' + a2 + nw0) + (r1' + b2 + nw1) + (r2' + q2 + nw2 + q2) + (r3' + q3 + nw3 + q3) + (r4' + q4 + nw4 + q4) := by omega
private lemma a_hhb2 (a1 a2 b1 b2 c : Nat) (h1 : a1 ≤ a2) (h2 : b1 ≤ b2) :
    a1 + 2 * b1 + c ≤ a2 + 2 * b2 + c := by omega
private lemma a_hR (P spLo spHi m0 m1 m2 m3 m4 mtHi : Nat) (hsp : spLo ≤ spHi) (hmt : m0 + m1 + m2 + m3 + m4 ≤ mtHi) :
    min (min 13 ((126 - spHi) / 6) - 3) (min ((22 - P + m0 + m1 + m2 + m3 + m4) / 3) 12) ≤
    min (min 13 ((126 - spLo) / 6) - 3) (min ((22 - P + mtHi) / 3) 12) := by omega
private lemma a_hfin (c n1 n2 t1 t2 : Nat) (h1 : n1 ≤ n2) (h2 : t1 ≤ t2) (h3 : c + n2 + 1 + t2 ≤ 15) :
    c + n1 + 1 + t1 ≤ 15 := by omega
private lemma a_hst0 (e fd : Nat) (h : e ≤ fd) : 4 + (4 - fd) ≤ max 4 e + (max 4 e - e) := by omega
private lemma a_hst0b (e fd : Nat) (h : e ≤ fd) : 4 - fd ≤ max 4 e - e := by omega
private lemma a_hst (p r e fd : Nat) (h : e ≤ fd) (hr : (if 0 < p then 5 else e) ≤ r) :
    (if decide (0 < p) then 5 else 0) + (if decide (0 < p) then 5 - fd else 0) ≤ r + (r - e) := by
  by_cases hp : 0 < p <;> simp [hp] at hr ⊢ <;> omega
private lemma a_hstb (p r e fd : Nat) (h : e ≤ fd) (hr : (if 0 < p then 5 else e) ≤ r) :
    (if decide (0 < p) then 5 - fd else 0) ≤ r - e := by
  by_cases hp : 0 < p <;> simp [hp] at hr ⊢ <;> omega
private lemma a_hlin5 (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : Nat)
    (h0 : x0 + y0 ≤ z0) (h1 : x1 + y1 ≤ z1) (h2 : x2 + y2 ≤ z2) (h3 : x3 + y3 ≤ z3) (h4 : x4 + y4 ≤ z4) :
    (x0 + x1) + x2 + x3 + x4 + (y0 + y1 + y2 + y3 + y4) ≤ z0 + z1 + z2 + z3 + z4 := by omega
private lemma a_ite2 (P : Prop) [Decidable P] : (if P then 2 else 0) ≤ 2 := by split_ifs <;> omega
private lemma cny2s (hDp : DpB14Ok) {m0 m1 ew p2 p3 p4 r2 r3 r4 : Nat}
    (hm0 : m0 ≤ 31) (hm1 : m1 ≤ 31) (hm1b1 : bit m1 1 = false) (hm1_28 : pop5 (and5 m1 28) ≤ 1)
    (hm1p : pop5 m1 ≤ 4) (hord : pop5 m0 ≤ pop5 m1) (hov : pop5 (and5 m0 m1) ≤ 1)
    (hew : ew ≤ 127)
    (hdisj : d10 ew (or10 (mF 28) (or10 (mF m0) (mF m1))) = true)
    (hp2 : p2 ≤ mp0 (1 + b2n (bit m0 2) + b2n (bit m1 2)) 1 (degW ew 2) 0)
    (hp3 : p3 ≤ mp0 (1 + b2n (bit m0 3) + b2n (bit m1 3)) 1 (degW ew 3) 0)
    (hp4 : p4 ≤ mp0 (1 + b2n (bit m0 4) + b2n (bit m1 4)) 1 (degW ew 4) 0)
    (hr2 : (if 0 < p2 then 5 else degW ew 2) ≤ r2)
    (hr3 : (if 0 < p3 then 5 else degW ew 3) ≤ r3)
    (hr4 : (if 0 < p4 then 5 else degW ew 4) ≤ r4)
    (hleaf : cln2 m0 m1 ew p2 p3 p4 (max 4 (degW ew 0)) (max 4 (degW ew 1)) r2 r3 r4 = true) :
    cny2 m0 = true := by
  have hfd := degW_le_fD hdisj
  have hP16 : p2 + p3 + p4 ≤ 16 := by
    have hle4 (a b c d : Nat) : mp0 a b c d ≤ 4 := by unfold mp0;dsimp only;split_ifs <;> omega
    have h2 := hle4 (1 + b2n (bit m0 2) + b2n (bit m1 2)) 1 (degW ew 2) 0
    have h3 := hle4 (1 + b2n (bit m0 3) + b2n (bit m1 3)) 1 (degW ew 3) 0
    have h4 := hle4 (1 + b2n (bit m0 4) + b2n (bit m1 4)) 1 (degW ew 4) 0
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_trans hp2 h2) (Nat.le_trans hp3 h3)) (Nat.le_trans hp4 h4)) (by decide)
  have hc2B6 : c2 (3 - pop5 m0) + c2 (3 - pop5 m1) ≤ 6 := by
    have hc (n : Nat) (hn : n ≤ 3) : c2 n ≤ 3 := by unfold c2;match n with | 0|1|2|3 => decide | n+4 => omega
    exact Nat.add_le_add (hc (3 - pop5 m0) (Nat.sub_le _ _)) (hc (3 - pop5 m1) (Nat.sub_le _ _))
  have hhs := hss hew hdisj true true (decide (0 < p2)) (decide (0 < p3)) (decide (0 < p4))
  dsimp only at hhs
  have hsr_le :
      (if decide (0 < p2) then 10 - degW ew 2 else degW ew 2) +
      (if decide (0 < p3) then 10 - degW ew 3 else degW ew 3) +
      (if decide (0 < p4) then 10 - degW ew 4 else degW ew 4) ≤
      (r2 + (r2 - degW ew 2)) + (r3 + (r3 - degW ew 3)) + (r4 + (r4 - degW ew 4)) := by
    have hstep (p r e : Nat) (hr : (if 0 < p then 5 else e) ≤ r) :
        (if decide (0 < p) then 10 - e else e) ≤ r + (r - e) := by
      by_cases hp : 0 < p <;> simp [hp] at hr ⊢ <;> omega
    exact Nat.add_le_add (Nat.add_le_add (hstep p2 r2 _ hr2) (hstep p3 r3 _ hr3)) (hstep p4 r4 _ hr4)
  have hsr01 :
      (10 - degW ew 0) + (10 - degW ew 1) - 4 ≤
      (max 4 (degW ew 0) + (max 4 (degW ew 0) - degW ew 0)) +
      (max 4 (degW ew 1) + (max 4 (degW ew 1) - degW ew 1)) := by
    have h1 (e0 e1 : Nat) : (10 - e0) + (10 - e1) - 4 ≤ (max 4 e0 + (max 4 e0 - e0)) + (max 4 e1 + (max 4 e1 - e1)) := by omega
    exact h1 _ _
  have hsumRNw :
      max (16 + 2 * ((if decide (0 < p2) then 5 else 0) + (if decide (0 < p3) then 5 else 0) + (if decide (0 < p4) then 5 else 0)) -
           2 * (b2n (!bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 0) +
                b2n (decide (0 < p2) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 1) +
                b2n (decide (0 < p3) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 2) +
                b2n (decide (0 < p4) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 3) +
                b2n (decide (0 < p2) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 4) +
                b2n (decide (0 < p3) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 5) +
                b2n (decide (0 < p4) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 6)))
          (8 + (if decide (0 < p2) then 5 else 0) + (if decide (0 < p3) then 5 else 0) + (if decide (0 < p4) then 5 else 0) +
           ((4 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 0) +
            (4 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 1) +
            (if decide (0 < p2) then 5 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 2 else 0) +
            (if decide (0 < p3) then 5 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 3 else 0) +
            (if decide (0 < p4) then 5 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 4 else 0))) ≤
      (max 4 (degW ew 0) + (max 4 (degW ew 0) - degW ew 0)) +
      (max 4 (degW ew 1) + (max 4 (degW ew 1) - degW ew 1)) +
      (r2 + (r2 - degW ew 2)) + (r3 + (r3 - degW ew 3)) + (r4 + (r4 - degW ew 4)) := by
    have h1 :
        16 + 2 * ((if decide (0 < p2) then 5 else 0) + (if decide (0 < p3) then 5 else 0) + (if decide (0 < p4) then 5 else 0)) -
        2 * (b2n (!bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 0) +
             b2n (decide (0 < p2) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 1) +
             b2n (decide (0 < p3) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 2) +
             b2n (decide (0 < p4) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 3) +
             b2n (decide (0 < p2) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 4) +
             b2n (decide (0 < p3) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 5) +
             b2n (decide (0 < p4) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 6)) ≤
        (max 4 (degW ew 0) + (max 4 (degW ew 0) - degW ew 0)) +
        (max 4 (degW ew 1) + (max 4 (degW ew 1) - degW ew 1)) +
        (r2 + (r2 - degW ew 2)) + (r3 + (r3 - degW ew 3)) + (r4 + (r4 - degW ew 4)) := by
      have hbt : b2n true = 1 := rfl
      have h5 (b : Bool) : (if b then 5 else 0) = 5 * b2n b := by cases b <;> decide
      simp only [Bool.true_and,↓reduceIte,hbt] at hhs
      rw [h5 (decide (0 < p2)),h5 (decide (0 < p3)),h5 (decide (0 < p4))]
      have hmul (x y z : Nat) : 16 + 2 * (5 * x + 5 * y + 5 * z) = 16 + (10 * x + 10 * y + 10 * z) := by omega
      rw [hmul]
      have hhs' : 10 * (1 + 1 + b2n (decide (0 < p2)) + b2n (decide (0 < p3)) + b2n (decide (0 < p4))) -
          2 * (b2n (!bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 0) +
               b2n (decide (0 < p2) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 1) +
               b2n (decide (0 < p3) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 2) +
               b2n (decide (0 < p4) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 3) +
               b2n (decide (0 < p2) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 4) +
               b2n (decide (0 < p3) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 5) +
               b2n (decide (0 < p4) && !bit (or10 (mF 28) (or10 (mF m0) (mF m1))) 6)) ≤
          ((10 - degW ew 0) + (10 - degW ew 1)) +
          ((if decide (0 < p2) then 10 - degW ew 2 else degW ew 2) + (if decide (0 < p3) then 10 - degW ew 3 else degW ew 3) + (if decide (0 < p4) then 10 - degW ew 4 else degW ew 4)) := by
        simpa only [Nat.add_assoc] using hhs
      have hres := a_hcomb _ (b2n (decide (0 < p2))) (b2n (decide (0 < p3))) (b2n (decide (0 < p4)))
        ((10 - degW ew 0) + (10 - degW ew 1))
        ((if decide (0 < p2) then 10 - degW ew 2 else degW ew 2) + (if decide (0 < p3) then 10 - degW ew 3 else degW ew 3) + (if decide (0 < p4) then 10 - degW ew 4 else degW ew 4))
        ((max 4 (degW ew 0) + (max 4 (degW ew 0) - degW ew 0)) + (max 4 (degW ew 1) + (max 4 (degW ew 1) - degW ew 1)))
        ((r2 + (r2 - degW ew 2)) + (r3 + (r3 - degW ew 3)) + (r4 + (r4 - degW ew 4)))
        hhs' hsr01 hsr_le
      simpa only [Nat.add_assoc] using hres
    have h2 :
        8 + (if decide (0 < p2) then 5 else 0) + (if decide (0 < p3) then 5 else 0) + (if decide (0 < p4) then 5 else 0) +
        ((4 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 0) +
         (4 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 1) +
         (if decide (0 < p2) then 5 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 2 else 0) +
         (if decide (0 < p3) then 5 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 3 else 0) +
         (if decide (0 < p4) then 5 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 4 else 0)) ≤
        (max 4 (degW ew 0) + (max 4 (degW ew 0) - degW ew 0)) +
        (max 4 (degW ew 1) + (max 4 (degW ew 1) - degW ew 1)) +
        (r2 + (r2 - degW ew 2)) + (r3 + (r3 - degW ew 3)) + (r4 + (r4 - degW ew 4)) :=
      a_hlin5 4 4 _ _ _ _ _ _ _ _ _ _ _ _ _
        (a_hst0 _ _ hfd.1) (a_hst0 _ _ hfd.2.1)
        (a_hst p2 r2 _ _ hfd.2.2.1 hr2) (a_hst p3 r3 _ _ hfd.2.2.2.1 hr3) (a_hst p4 r4 _ _ hfd.2.2.2.2 hr4)
    exact Nat.max_le.mpr ⟨h1, h2⟩
  clear hhs hsr_le hsr01
  unfold cln2 at hleaf
  dsimp only at hleaf
  rw [if_neg (by simp only [Nat.not_lt];exact hc2B6)] at hleaf
  have hru_bad : 39 + (3 - pop5 m0 + (3 - pop5 m1)) +
      ((max 4 (degW ew 0) + (1 + b2n (bit m1 0)) + 4 + (max 4 (degW ew 0) - degW ew 0)) +
       (max 4 (degW ew 1) + (1 + b2n (bit m0 1)) + 4 + (max 4 (degW ew 1) - degW ew 1)) +
       (r2 + (1 + b2n (bit m0 2) + b2n (bit m1 2)) + p2 + (r2 - degW ew 2)) +
       (r3 + (1 + b2n (bit m0 3) + b2n (bit m1 3)) + p3 + (r3 - degW ew 3)) +
       (r4 + (1 + b2n (bit m0 4) + b2n (bit m1 4)) + p4 + (r4 - degW ew 4))) ≤ 100 := by
    by_contra hgt
    rw [if_pos (Nat.lt_of_not_ge hgt)] at hleaf;exact Bool.false_ne_true hleaf
  rw [if_neg (by simp only [Nat.not_lt];exact hru_bad)] at hleaf
  have hsp_bad :
      (14 +
      ((max 4 (degW ew 0) + max 1 (2 * (1 + b2n (bit m1 0) + 4) + max 4 (degW ew 0) - 11) + (max 4 (degW ew 0) - degW ew 0)) +
       (max 4 (degW ew 1) + max 1 (2 * (1 + b2n (bit m0 1) + 4) + max 4 (degW ew 1) - 11) + (max 4 (degW ew 1) - degW ew 1)) +
       (r2 + p2 + (r2 - degW ew 2) + p2) + (r3 + p3 + (r3 - degW ew 3) + p3) + (r4 + p4 + (r4 - degW ew 4) + p4)) +
      2 * (8 - ((if 3 ≤ min 7 ((10 - r2 + (min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 2) + b2n (bit m1 2))) - r2)) / 2) then min 2 (r2 - degW ew 2) else 0) +
                (if 3 ≤ min 7 ((10 - r3 + (min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 3) + b2n (bit m1 3))) - r3)) / 2) then min 2 (r3 - degW ew 3) else 0) +
                (if 3 ≤ min 7 ((10 - r4 + (min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 4) + b2n (bit m1 4))) - r4)) / 2) then min 2 (r4 - degW ew 4) else 0))) +
      (max (p2 + p3 + p4 + 2) (4 + 4 * ((8 - ((if 3 ≤ min 7 ((10 - r2 + (min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 2) + b2n (bit m1 2))) - r2)) / 2) then min 2 (r2 - degW ew 2) else 0) +
                (if 3 ≤ min 7 ((10 - r3 + (min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 3) + b2n (bit m1 3))) - r3)) / 2) then min 2 (r3 - degW ew 3) else 0) +
                (if 3 ≤ min 7 ((10 - r4 + (min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 4) + b2n (bit m1 4))) - r4)) / 2) then min 2 (r4 - degW ew 4) else 0)) + 1) / 2) +
        (8 - ((if 3 ≤ min 7 ((10 - r2 + (min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 2) + b2n (bit m1 2))) - r2)) / 2) then min 2 (r2 - degW ew 2) else 0) +
              (if 3 ≤ min 7 ((10 - r3 + (min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 3) + b2n (bit m1 3))) - r3)) / 2) then min 2 (r3 - degW ew 3) else 0) +
              (if 3 ≤ min 7 ((10 - r4 + (min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 4) + b2n (bit m1 4))) - r4)) / 2) then min 2 (r4 - degW ew 4) else 0)))) - (p2 + p3 + p4)) ≤ 72) ∧
      (((max 4 (degW ew 0) - degW ew 0) + (max 4 (degW ew 1) - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) +
        2 * (8 - ((if 3 ≤ min 7 ((10 - r2 + (min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 2) + b2n (bit m1 2))) - r2)) / 2) then min 2 (r2 - degW ew 2) else 0) +
                  (if 3 ≤ min 7 ((10 - r3 + (min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 3) + b2n (bit m1 3))) - r3)) / 2) then min 2 (r3 - degW ew 3) else 0) +
                  (if 3 ≤ min 7 ((10 - r4 + (min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 4) + b2n (bit m1 4))) - r4)) / 2) then min 2 (r4 - degW ew 4) else 0))) +
        2 * (3 - pop5 m0 + (3 - pop5 m1)) ≤ 14 + (p2 + p3 + p4)) := by
    have hnot : ¬((_ || _) = true) := fun hpos => by rw [if_pos hpos] at hleaf;exact Bool.false_ne_true hleaf
    exact ⟨Nat.le_of_not_lt fun h => hnot (Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true h))),
           Nat.le_of_not_lt fun h => hnot (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true h)))⟩
  rw [if_neg (fun h => by
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · exact Nat.not_lt.mpr hsp_bad.1 (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr hsp_bad.2 (of_decide_eq_true h2))] at hleaf
  have hleaf' := (Bool.and_eq_true _ _).mp (of_decide_eq_true hleaf)
  have hleaf1 : 4 ≤ _ := of_decide_eq_true hleaf'.1
  have hleaf2 : _ ≤ 15 := of_decide_eq_true hleaf'.2
  unfold cny2
  refine aR_eq_true (Nat.zero_le _) hm1 ?_
  have hc1 : (bit m1 1 || 1 < pop5 (and5 m1 28) || 4 < pop5 m1 || pop5 m1 < pop5 m0 || 1 < pop5 (and5 m0 m1)) = false := by
    simp [hm1b1];exact ⟨⟨⟨hm1_28, hm1p⟩, hord⟩, hov⟩
  rw [if_neg (by simp [hc1]), if_neg (by simp only [Nat.not_lt];exact hc2B6)]
  refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp2 (mp0_le_mpr _ _ _ _ _ hfd.2.2.1)) ?_
  refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp3 (mp0_le_mpr _ _ _ _ _ hfd.2.2.2.1)) ?_
  refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp4 (mp0_le_mpr _ _ _ _ _ hfd.2.2.2.2)) ?_
  rw [if_neg (by simp only [Nat.not_lt];exact hP16)]
  have heRYW_le :
      (4 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 0) +
      (4 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 1) +
      (if decide (0 < p2) then 5 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 2 else 0) +
      (if decide (0 < p3) then 5 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 3 else 0) +
      (if decide (0 < p4) then 5 - fD (or10 (mF 28) (or10 (mF m0) (mF m1))) 4 else 0) ≤
      (max 4 (degW ew 0) - degW ew 0) + (max 4 (degW ew 1) - degW ew 1) +
      (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (a_hst0b _ _ hfd.1) (a_hst0b _ _ hfd.2.1)) (a_hstb p2 r2 _ _ hfd.2.2.1 hr2))
      (a_hstb p3 r3 _ _ hfd.2.2.2.1 hr3)) (a_hstb p4 r4 _ _ hfd.2.2.2.2 hr4)
  rw [if_neg (by simp only [Nat.not_lt];exact a_hru _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsumRNw hru_bad)]
  have hu2 := a_huHi (1 + b2n (bit m0 2) + b2n (bit m1 2)) p2 r2 (a_hrm p2 r2 _ hr2)
  have hu3 := a_huHi (1 + b2n (bit m0 3) + b2n (bit m1 3)) p3 r3 (a_hrm p3 r3 _ hr3)
  have hu4 := a_huHi (1 + b2n (bit m0 4) + b2n (bit m1 4)) p4 r4 (a_hrm p4 r4 _ hr4)
  have hmaxRY := Nat.add_le_add (Nat.add_le_add (a_hry _ _ (r2 - degW ew 2) hu2) (a_hry _ _ (r3 - degW ew 3) hu3)) (a_hry _ _ (r4 - degW ew 4) hu4)
  have hna0 := a_hna (2 * (1 + b2n (bit m1 0) + 4)) 4 (max 4 (degW ew 0)) (Nat.le_max_left _ _)
  have hna1 := a_hna (2 * (1 + b2n (bit m0 1) + 4)) 4 (max 4 (degW ew 1)) (Nat.le_max_left _ _)
  have hpd_le := a_hpd _ _ _ _ _ p2 p3 p4 r2 r3 r4 (r2 - degW ew 2) (r3 - degW ew 3) (r4 - degW ew 4)
    (max 4 (degW ew 0)) (max 4 (degW ew 1)) (max 4 (degW ew 0) - degW ew 0) (max 4 (degW ew 1) - degW ew 1)
    hsumRNw hna0 hna1
  have hryHi8 :
      (if 3 ≤ min 7 ((10 - (if decide (0 < p2) then 5 else 0) + (min (if decide (0 < p2) then 8 else 9) (10 - 2 * (1 + b2n (bit m0 2) + b2n (bit m1 2))) - (if decide (0 < p2) then 5 else 0))) / 2) then 2 else 0) +
      (if 3 ≤ min 7 ((10 - (if decide (0 < p3) then 5 else 0) + (min (if decide (0 < p3) then 8 else 9) (10 - 2 * (1 + b2n (bit m0 3) + b2n (bit m1 3))) - (if decide (0 < p3) then 5 else 0))) / 2) then 2 else 0) +
      (if 3 ≤ min 7 ((10 - (if decide (0 < p4) then 5 else 0) + (min (if decide (0 < p4) then 8 else 9) (10 - 2 * (1 + b2n (bit m0 4) + b2n (bit m1 4))) - (if decide (0 < p4) then 5 else 0))) / 2) then 2 else 0) ≤ 8 :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (a_ite2 _) (a_ite2 _)) (a_ite2 _)) (by decide)
  have hsp_ok := a_hsp (p2 + p3 + p4) _ _ _ _ hpd_le hmaxRY hryHi8
  have hneed_le := Nat.sub_le_sub_left hmaxRY 8
  rw [if_neg (fun h => by
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · exact Nat.not_lt.mpr (Nat.le_trans hsp_ok hsp_bad.1) (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr (Nat.le_trans (a_hhb2 _ _ _ _ _ heRYW_le hneed_le) hsp_bad.2) (of_decide_eq_true h2))]
  have hd_sub (a b c d e : Nat) (h : a ≤ b) : (c - b - d - e) / 2 ≤ (c - a - d - e) / 2 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left h c) d) e)
  have hd_sub3 (a b c d e f : Nat) (h : a ≤ b) : (c - b - d - e - f) / 2 ≤ (c - a - d - e - f) / 2 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left h c) d) e) f)
  have hmt_le := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (a_min_le 4 _ _ (hd_sub 4 (max 4 (degW ew 0)) 11 (1 + b2n (bit m1 0)) (b2n (bit m1 0)) (Nat.le_max_left _ _)))
    (a_min_le 4 _ _ (hd_sub 4 (max 4 (degW ew 1)) 11 (1 + b2n (bit m0 1)) (b2n (bit m0 1)) (Nat.le_max_left _ _))))
    (a_min_le (4 - p2) _ _ (hd_sub3 _ r2 10 (1 + b2n (bit m0 2) + b2n (bit m1 2)) (1 + b2n (bit m0 2) + b2n (bit m1 2)) p2 (a_hrmd p2 r2 _ hr2))))
    (a_min_le (4 - p3) _ _ (hd_sub3 _ r3 10 (1 + b2n (bit m0 3) + b2n (bit m1 3)) (1 + b2n (bit m0 3) + b2n (bit m1 3)) p3 (a_hrmd p3 r3 _ hr3))))
    (a_min_le (4 - p4) _ _ (hd_sub3 _ r4 10 (1 + b2n (bit m0 4) + b2n (bit m1 4)) (1 + b2n (bit m0 4) + b2n (bit m1 4)) p4 (a_hrmd p4 r4 _ hr4)))
  have hR_ok := a_hR (p2 + p3 + p4) _ _ _ _ _ _ _ _ hsp_ok hmt_le
  have htbl := tea hDp hP16 hR_ok (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
  dsimp only
  exact decide_eq_true ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Nat.le_trans hleaf1 hR_ok),
    decide_eq_true (a_hfin _ _ _ _ _ hneed_le htbl hleaf2)⟩)
end B14Decide
namespace B14C
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 B14Decide
open scoped Classical
private lemma bna {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D) {x y : V} (he : ({x, y} : B) ∈ remaining M A)
    {col : I} (hx : col ∉ used c A x) (hy : col ∉ used c A y) : False :=
  (mem_union.mp ((no_add hA hmin he).symm ▸ mem_univ col)).elim hx hy
private lemma c2_eq_choose (n : Nat) : c2 n = n.choose 2 := by
  rw [c2,Nat.choose_two_right]
private lemma hc2_mono {a b : Nat} (h : a ≤ b) : c2 a ≤ c2 b := by
  rw [c2_eq_choose,c2_eq_choose];exact Nat.choose_le_choose 2 h
set_option maxHeartbeats 800000 in
private lemma b14_swap_le_eight {L M : S} (hM : QuadCore L M)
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
    obtain ⟨hD, hphi, _, hDz, haczD, _, _, _⟩ := swap_tie_of_rdeg6_5 hA hrx hrz5 hxy hpyz hfx
    let D : Assign := insert (({x, y} : B), f) (A.erase (({y, z} : B), f))
    have hDmin : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
    change ac D z + 1 = ac A z at haczD
    exact hno63 D hD hDmin z hDz (by omega)
  · have hrz6 : rdeg M A z = 6 := by omega
    by_contra hgt
    have hacz : ac A z = 3 := by omega
    exact hno63 A hA hmin z hrz6 hacz
private lemma b14_swap_add_of_rdeg5 {M : S} {c : Paint M 7}
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {f col : I} (hrx : rdeg M A x = 6) (hrz : rdeg M A z = 5)
    (hxy : ({x, y} : B) ∈ remaining M A)
    (hpyz : (({y, z} : B), f) ∈ A) (hfx : f ∉ used c A x)
    (hcz : col ∉ used c A z) : col ∈ used c A y := by
  by_contra hcy
  have hcolf : col ≠ f := fun h => hcy (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hpyz, by simp, rfl⟩))
  obtain ⟨hD, hphi, _, _, _, _, _, _⟩ := swap_tie_of_rdeg6_5 hA hrx hrz hxy hpyz hfx
  let D : Assign := insert (({x, y} : B), f) (A.erase (({y, z} : B), f))
  have hDmin : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
  have hremD := mem_remaining_swap hA hpyz (by rw [Finset.pair_comm];exact hxy)
  have hyzD : ({y, z} : B) ∈ remaining M D := by
    have : D = insert (({y, x} : B), f) (A.erase (({y, z} : B), f)) := by simp [D,Finset.pair_comm]
    rw [this,hremD];exact mem_insert_self _ _
  have hczD : col ∉ used c D z := by
    intro hmem
    rcases mem_union.mp hmem with ht | hp
    · exact hcz (mem_union_left _ ht)
    · obtain ⟨p, hpD, hzp, hpc⟩ := mem_pc.mp hp
      rcases mem_insert.mp hpD with rfl | hpE
      · exact hcolf hpc.symm
      · exact hcz (mem_union_right _ (mem_pc.mpr ⟨p, (mem_erase.mp hpE).2, hzp, hpc⟩))
  have hcyD : col ∉ used c D y := by
    intro hmem
    rcases mem_union.mp hmem with ht | hp
    · exact hcy (mem_union_left _ ht)
    · obtain ⟨p, hpD, hyp, hpc⟩ := mem_pc.mp hp
      rcases mem_insert.mp hpD with rfl | hpE
      · exact hcolf hpc.symm
      · exact hcy (mem_union_right _ (mem_pc.mpr ⟨p, (mem_erase.mp hpE).2, hyp, hpc⟩))
  exact bna hD hDmin hyzD hcyD hczD
private lemma b14_y5_props {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    (hr6 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y1 y2 : V} {f : I} (hrx : rdeg M A x = 6)
    (hux3 : (used c A x).card = 3)
    (hy1 : ({x, y1} : B) ∈ remaining M A) (hy2 : ({x, y2} : B) ∈ remaining M A)
    (hp : (({y1, y2} : B), f) ∈ A) (hfx : f ∉ used c A x) :
    rdeg M A y2 = 5 ∧ pd M y2 ≤ 8 ∧ used c A y2 = (univ : Finset I) \ used c A x ∧
    2 ≤ ac A y2 ∧ 7 ≤ pd M y2 := by
  obtain ⟨hr5, hpd8⟩ := b14_swap_le_eight hM hr6 hno63 hA hmin hrx hy1 hp hfx
  have hsub : (univ : Finset I) \ used c A x ⊆ used c A y2 := by
    intro col hcol
    by_contra hcy
    exact bna hA hmin hy2 (mem_sdiff.mp hcol).2 hcy
  have hF4 : ((univ : Finset I) \ used c A x).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hux3]
  have huc_ge4 : 4 ≤ (used c A y2).card := (by rw [← hF4];exact card_le_card hsub)
  have huc := used_card hc hA y2
  have hdb := d_bound hM y2
  have hsp := residual_split hA y2
  have hr_eq5 : rdeg M A y2 = 5 := by omega
  have huc_eq4 : (used c A y2).card = 4 := by omega
  have hueq : used c A y2 = (univ : Finset I) \ used c A x :=
    (eq_of_subset_of_card_le hsub (by omega)).symm
  exact ⟨hr_eq5, hpd8, hueq, by omega, by omega⟩
private lemma bw01 {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x w y : V} {i : I}
    (hrx : rdeg M A x = 6) (hux3 : (used c A x).card = 3)
    (hpw : (({x, w} : B), i) ∈ A)
    (hxy : ({x, y} : B) ∈ remaining M A)
    (hry : rdeg M A y = 5)
    (huy : used c A y = (univ : Finset I) \ used c A x) :
    (univ : Finset I) \ used c A x ⊆ used c A w ∧
    4 ≤ rdeg M A w ∧ rdeg M A w ≤ 5 ∧ 7 ≤ pd M w ∧
    ({w, y} : B) ∉ remaining M A := by
  let F0 := (univ : Finset I) \ used c A x
  have hF0_4 : F0.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hux3]
  have hi_in_x : i ∈ used c A x := mem_union_right _ (mem_pc.mpr ⟨_, hpw, by simp, rfl⟩)
  have hi_not_y : i ∉ used c A y := by rw [huy];exact fun h => (mem_sdiff.mp h).2 hi_in_x
  have hwy_ne : w ≠ y := fun h => by
    subst h
    exact (mem_sdiff.mp hxy).2 (mem_image.mpr ⟨_, hpw, rfl⟩)
  have hF0sub : F0 ⊆ used c A w := by
    intro f hfF0
    by_contra hfw
    have hfx : f ∉ used c A x := (mem_sdiff.mp hfF0).2
    let D : Assign := insert (({x, w} : B), f) (A.erase (({x, w} : B), i))
    obtain ⟨hD, hrem, _, hphi, hix, hother⟩ := recolor_preserve_phi hA hpw hfx hfw
    have hDmin : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
    have hyx : y ≠ x := (mem_pair_ne (mem_sdiff.mp hxy).1).symm
    have hiyD : i ∉ used c D y := by rw [hother y hyx hwy_ne.symm];exact hi_not_y
    exact bna hD hDmin (hrem.symm ▸ hxy) hix hiyD
  have hr4 : 4 ≤ rdeg M A w := by
    have hxy' : ({y, x} : B) ∈ remaining M A := by rw [Finset.pair_comm];exact hxy
    have hge := (swap_rdeg_ge hA hmin hxy' hpw hi_not_y).2
    omega
  have hi_in_w : i ∈ used c A w := mem_union_right _ (mem_pc.mpr ⟨_, hpw, by simp, rfl⟩)
  have hi_not_F0 : i ∉ F0 := fun h => (mem_sdiff.mp h).2 hi_in_x
  have huw_ge5 : 5 ≤ (used c A w).card := by
    have hs := card_le_card (insert_subset hi_in_w hF0sub)
    rw [card_insert_of_notMem hi_not_F0,hF0_4] at hs;exact hs
  have huc := used_card hc hA w
  have hdb := d_bound hM w
  have hsp := residual_split hA w
  have hpd9 := pd_le_nine hM w
  have hr5 : rdeg M A w ≤ 5 := by omega
  have hpd7 : 7 ≤ pd M w := by omega
  have hnowy : ({w, y} : B) ∉ remaining M A := by
    intro hwyE
    have hunion : used c A w ∪ used c A y = univ := by
      ext col;simp only [mem_union,mem_univ,iff_true]
      by_contra hne;push_neg at hne
      exact bna hA hmin hwyE hne.1 hne.2
    have hsub_u : used c A w ∪ used c A y = used c A w := by
      rw [huy];exact union_eq_left.mpr hF0sub
    have hu7 : (used c A w).card = 7 := by
      rw [← hsub_u,hunion,card_univ,Fintype.card_fin]
    omega
  exact ⟨hF0sub, hr4, hr5, hpd7, hnowy⟩
private lemma bny3 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    (hr6 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x w0 w1 w2 w3 w4 : V} {i0 i1 : I}
    (hrx : rdeg M A x = 6) (hacx : ac A x = 2) (hux3 : (used c A x).card = 3)
    (hw01 : w0 ≠ w1) (hw02 : w0 ≠ w2) (hw03 : w0 ≠ w3) (hw04 : w0 ≠ w4)
    (hw12 : w1 ≠ w2) (hw13 : w1 ≠ w3) (hw14 : w1 ≠ w4)
    (hw23 : w2 ≠ w3) (hw24 : w2 ≠ w4) (hw34 : w3 ≠ w4)
    (hw0x : w0 ≠ x) (hw1x : w1 ≠ x) (hw2x : w2 ≠ x) (hw3x : w3 ≠ x) (hw4x : w4 ≠ x)
    (hWeq : (univ : Finset V) \ insert x (nb (remaining M A) x) = {w0, w1, w2, w3, w4})
    (hp0 : (({x, w0} : B), i0) ∈ A) (hp1 : (({x, w1} : B), i1) ∈ A)
    (hY5_ge3 : 3 ≤ ((nb (remaining M A) x).filter fun y =>
      ∃ f ∈ (univ : Finset I) \ used c A x, ∃ y' ∈ nb (remaining M A) x, (({y, y'} : B), f) ∈ A).card) :
    False := by
  let E := remaining M A
  let Y := nb E x
  let W : B := {w0, w1, w2, w3, w4}
  let F0 : Finset I := (univ : Finset I) \ used c A x
  let Y5 : B := Y.filter fun y => ∃ f ∈ F0, ∃ y' ∈ Y, (({y, y'} : B), f) ∈ A
  have hY6 : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hxY : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hxW : x ∉ W := by simp [W,hw0x.symm,hw1x.symm,hw2x.symm,hw3x.symm,hw4x.symm]
  have hdisjYW : Disjoint Y W := by
    rw [disjoint_left];intro v hvY hvW
    exact (mem_sdiff.mp ((by rw [hWeq];exact hvW))).2 (mem_insert_of_mem hvY)
  have hpart : insert x (Y ∪ W) = univ := by
    ext v;simp only [mem_insert,mem_union,mem_univ,iff_true]
    by_cases hvx : v = x
    · exact Or.inl hvx
    · by_cases hvY : v ∈ Y
      · exact Or.inr (Or.inl hvY)
      · exact Or.inr (Or.inr (by change v ∈ ({w0, w1, w2, w3, w4} : B);rw [← hWeq];exact mem_sdiff.mpr ⟨mem_univ v, by simp only [mem_insert,not_or];exact ⟨hvx, hvY⟩⟩))
  have hF0_4 : F0.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hux3]
  have hY5_sub : Y5 ⊆ Y := filter_subset _ _
  have hY5_p : ∀ y ∈ Y5, rdeg M A y = 5 ∧ pd M y ≤ 8 ∧ used c A y = F0 ∧ 2 ≤ ac A y ∧ 7 ≤ pd M y := by
    intro y hy
    obtain ⟨hyY, f, hfF0, y', hy'Y, hp⟩ := mem_filter.mp hy
    have hp' : (({y', y} : B), f) ∈ A := by rw [Finset.pair_comm];exact hp
    exact b14_y5_props hM hc hr6 hno63 hA hmin hrx hux3 (mem_nb.mp hy'Y) (mem_nb.mp hyY) hp' (mem_sdiff.mp hfF0).2
  have hY5_3 : 3 ≤ Y5.card := hY5_ge3
  obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < Y5.card)
  have hy0p := hY5_p y0 hy0
  have hw0p := bw01 hM hc hA hmin hrx hux3 hp0 (mem_nb.mp (hY5_sub hy0)) hy0p.1 hy0p.2.2.1
  have hw1p := bw01 hM hc hA hmin hrx hux3 hp1 (mem_nb.mp (hY5_sub hy0)) hy0p.1 hy0p.2.2.1
  have hnow0_Y5 : ∀ y ∈ Y5, ({w0, y} : B) ∉ E := fun y hy =>
    (bw01 hM hc hA hmin hrx hux3 hp0 (mem_nb.mp (hY5_sub hy)) (hY5_p y hy).1 (hY5_p y hy).2.2.1).2.2.2.2
  have hnow1_Y5 : ∀ y ∈ Y5, ({w1, y} : B) ∉ E := fun y hy =>
    (bw01 hM hc hA hmin hrx hux3 hp1 (mem_nb.mp (hY5_sub hy)) (hY5_p y hy).1 (hY5_p y hy).2.2.1).2.2.2.2
  have hnoY5_Y5 : ∀ y1 ∈ Y5, ∀ y2 ∈ Y5, ({y1, y2} : B) ∉ E := by
    intro y1 hy1 y2 hy2 hE
    have hu : used c A y1 ∪ used c A y2 = univ := by
      ext col;simp only [mem_union,mem_univ,iff_true]
      by_contra h;push_neg at h;exact bna hA hmin hE h.1 h.2
    rw [(hY5_p y1 hy1).2.2.1,(hY5_p y2 hy2).2.2.1,union_self] at hu
    have := congrArg Finset.card hu
    rw [hF0_4,card_univ,Fintype.card_fin] at this;omega
  let W234 : B := {w2, w3, w4}
  let Yr : B := Y \ Y5
  let Sset : B := Yr ∪ W234
  have hW234_3 : W234.card = 3 := by simp [W234,hw23,hw24,hw34]
  have hdisj_Yr_W234 : Disjoint Yr W234 := hdisjYW.mono sdiff_subset (by intro v hv;rcases (show v = w2 ∨ v = w3 ∨ v = w4 by simpa only [W234, mem_insert, mem_singleton] using hv) with rfl | rfl | rfl <;> simp [W])
  have hnbE_card : ∀ v : V, (nb E v).card = rdeg M A v := fun v => nb_card (fun e he => pair2 (mem_sdiff.mp he).1) v
  have hY5_to_S : ∀ y ∈ Y5, (nb E y ∩ Sset).card = 4 := by
    intro y hy
    have hx_in : x ∈ nb E y := by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp (hY5_sub hy)
    have hsub : nb E y ⊆ insert x Sset := by
      intro u hu
      have huE : ({y, u} : B) ∈ E := mem_nb.mp hu
      have huAll : u ∈ insert x (Y ∪ W) := (by rw [hpart];exact mem_univ u)
      rcases mem_insert.mp huAll with rfl | hYW
      · exact mem_insert_self _ _
      · rcases mem_union.mp hYW with huY | huW
        · by_cases hu5 : u ∈ Y5
          · exact (hnoY5_Y5 y hy u hu5 huE).elim
          · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨huY, hu5⟩))
        · rcases (show u = w0 ∨ u = w1 ∨ u = w2 ∨ u = w3 ∨ u = w4 by simpa [W] using huW) with
            rfl | rfl | rfl | rfl | rfl
          · exact (hnow0_Y5 y hy (by rw [Finset.pair_comm];exact huE)).elim
          · exact (hnow1_Y5 y hy (by rw [Finset.pair_comm];exact huE)).elim
          · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
          · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
          · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
    have hxS : x ∉ Sset := by
      intro hx;rcases mem_union.mp hx with h1 | h2
      · exact hxY (mem_sdiff.mp h1).1
      · rcases (show x = w2 ∨ x = w3 ∨ x = w4 by simpa only [W234, mem_insert, mem_singleton] using h2) with rfl | rfl | rfl <;> exact hxW (by simp [W])
    have heq : nb E y = insert x (nb E y ∩ Sset) := by
      ext u;simp only [mem_insert,mem_inter]
      constructor
      · intro hu;rcases mem_insert.mp (hsub hu) with rfl | hS
        · exact Or.inl rfl
        · exact Or.inr ⟨hu, hS⟩
      · rintro (rfl | ⟨hu, _⟩);exact hx_in;exact hu
    have hc := congrArg Finset.card heq
    rw [hnbE_card y,(hY5_p y hy).1,card_insert_of_notMem (fun h => hxS (mem_inter.mp h).2)] at hc
    omega
  have hw01_to_S : ∀ w ∈ ({w0, w1} : B), (nb E w ∩ Sset).card ≥ 3 := by
    intro w hw
    have hnb_sub : nb E w ⊆ insert w0 (insert w1 Sset) := by
      intro u hu
      have huE : ({w, u} : B) ∈ E := mem_nb.mp hu
      have huAll : u ∈ insert x (Y ∪ W) := (by rw [hpart];exact mem_univ u)
      rcases mem_insert.mp huAll with rfl | hYW
      · exfalso
        have hwW : w ∈ W := by rcases (show w = w0 ∨ w = w1 by simpa using hw) with rfl | rfl <;> simp [W]
        exact disjoint_left.mp hdisjYW (mem_nb.mpr (by rw [Finset.pair_comm];exact huE)) hwW
      · rcases mem_union.mp hYW with huY | huW
        · by_cases hu5 : u ∈ Y5
          · rcases (show w = w0 ∨ w = w1 by simpa using hw) with rfl | rfl
            · exact (hnow0_Y5 u hu5 huE).elim
            · exact (hnow1_Y5 u hu5 huE).elim
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨huY, hu5⟩)))
        · rcases (show u = w0 ∨ u = w1 ∨ u = w2 ∨ u = w3 ∨ u = w4 by simpa [W] using huW) with
            rfl | rfl | rfl | rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (by simp [W234])))
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (by simp [W234])))
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (by simp [W234])))
    have hself : w ∉ nb E w := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp h)).1 rfl
    have hr4 : 4 ≤ (nb E w).card := by
      rw [hnbE_card w]
      rcases (show w = w0 ∨ w = w1 by simpa using hw) with rfl | rfl
      · exact hw0p.2.1
      · exact hw1p.2.1
    have hother : ∃ o : V, nb E w ⊆ insert o (nb E w ∩ Sset) := by
      rcases (show w = w0 ∨ w = w1 by simpa using hw) with rfl | rfl
      · refine ⟨w1, fun u hu => ?_⟩
        rcases mem_insert.mp (hnb_sub hu) with rfl | h1
        · exact (hself hu).elim
        · rcases mem_insert.mp h1 with rfl | hS
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_inter.mpr ⟨hu, hS⟩)
      · refine ⟨w0, fun u hu => ?_⟩
        rcases mem_insert.mp (hnb_sub hu) with rfl | h1
        · exact mem_insert_self _ _
        · rcases mem_insert.mp h1 with rfl | hS
          · exact (hself hu).elim
          · exact mem_insert_of_mem (mem_inter.mpr ⟨hu, hS⟩)
    obtain ⟨o, ho⟩ := hother
    have hle := (card_le_card ho).trans (card_insert_le _ _)
    omega
  let Aset : B := insert x ({w0, w1} ∪ Y5)
  have hdisj_AS : Disjoint Aset Sset := by
    rw [disjoint_left];intro v hvA hvS
    rcases mem_insert.mp hvA with rfl | hv2
    · rcases mem_union.mp hvS with hYr | hW2
      · exact hxY (mem_sdiff.mp hYr).1
      · rcases (show v = w2 ∨ v = w3 ∨ v = w4 by simpa only [W234,mem_insert,mem_singleton] using hW2) with rfl | rfl | rfl
        · exact hw2x rfl
        · exact hw3x rfl
        · exact hw4x rfl
    · rcases mem_union.mp hv2 with hw01m | hy5m
      · rcases mem_union.mp hvS with hYr | hW2
        · have hwW : v ∈ W := by rcases (show v = w0 ∨ v = w1 by simpa using hw01m) with rfl | rfl <;> simp [W]
          exact disjoint_left.mp hdisjYW (mem_sdiff.mp hYr).1 hwW
        · rcases (show v = w0 ∨ v = w1 by simpa using hw01m) with rfl | rfl <;>
            simp [W234,hw02,hw03,hw04,hw12,hw13,hw14] at hW2
      · rcases mem_union.mp hvS with hYr | hW2
        · exact (mem_sdiff.mp hYr).2 hy5m
        · rcases (show v = w2 ∨ v = w3 ∨ v = w4 by simpa only [W234, mem_insert, mem_singleton] using hW2) with rfl | rfl | rfl <;> exact disjoint_left.mp hdisjYW (hY5_sub hy5m) (by simp [W])
  have hsum_AS : ∑ a ∈ Aset, (nb E a ∩ Sset).card = ∑ v ∈ Sset, (nb E v ∩ Aset).card := by
    calc ∑ a ∈ Aset, (nb E a ∩ Sset).card
        = ∑ a ∈ Aset, ∑ v ∈ Sset, if ({a, v} : B) ∈ E then 1 else 0 := by
          refine sum_congr rfl fun a _ => ?_
          have : (Sset.filter fun v => ({a, v} : B) ∈ E) = nb E a ∩ Sset := by
            ext v;simp [mem_nb,and_comm]
          rw [← sum_filter,this,card_eq_sum_ones]
      _ = ∑ v ∈ Sset, ∑ a ∈ Aset, if ({a, v} : B) ∈ E then 1 else 0 := sum_comm
      _ = ∑ v ∈ Sset, (nb E v ∩ Aset).card := by
          refine sum_congr rfl fun v _ => ?_
          have : (Aset.filter fun a => ({a, v} : B) ∈ E) = nb E v ∩ Aset := by
            ext a;simp [mem_nb,Finset.pair_comm,and_comm]
          rw [← sum_filter,this,card_eq_sum_ones]
  have hAset_sum : 3 * Y5.card + 12 ≤ ∑ a ∈ Aset, (nb E a ∩ Sset).card := by
    have hxY5 : x ∉ Y5 := fun h => hxY (hY5_sub h)
    have hx_not : x ∉ ({w0, w1} ∪ Y5 : B) := by
      simp [hw0x.symm,hw1x.symm,hxY5]
    have hdisj_wY5 : Disjoint ({w0, w1} : B) Y5 :=
      hdisjYW.symm.mono (by intro v hv;rcases (show v = w0 ∨ v = w1 by simpa using hv) with rfl | rfl <;> simp [W]) hY5_sub
    rw [show Aset = insert x ({w0,w1} ∪ Y5) from rfl,sum_insert hx_not,sum_union hdisj_wY5,sum_pair hw01]
    have hx_Yr : Yr ⊆ nb E x ∩ Sset := fun v hv => mem_inter.mpr ⟨(mem_sdiff.mp hv).1, mem_union_left _ hv⟩
    have hx_ge : 6 - Y5.card ≤ (nb E x ∩ Sset).card := by
      have hYr_c : Yr.card = 6 - Y5.card := by rw [card_sdiff_of_subset hY5_sub,hY6]
      exact (by rw [← hYr_c];exact card_le_card hx_Yr)
    have hw0_ge := hw01_to_S w0 (by simp)
    have hw1_ge := hw01_to_S w1 (by simp)
    have hY5_eq : ∑ y ∈ Y5, (nb E y ∩ Sset).card = 4 * Y5.card := by
      calc ∑ y ∈ Y5, (nb E y ∩ Sset).card = ∑ _y ∈ Y5, 4 := sum_congr rfl hY5_to_S
        _ = 4 * Y5.card := by rw [sum_const,smul_eq_mul,mul_comm]
    omega
  have hS_rdeg : 3 * Y5.card + 12 ≤ ∑ v ∈ Sset, rdeg M A v := by
    calc 3 * Y5.card + 12 ≤ ∑ a ∈ Aset, (nb E a ∩ Sset).card := hAset_sum
      _ = ∑ v ∈ Sset, (nb E v ∩ Aset).card := hsum_AS
      _ ≤ ∑ v ∈ Sset, rdeg M A v := sum_le_sum fun v _ => (card_le_card inter_subset_left).trans (le_of_eq (hnbE_card v))
  have hY5_S_dc : 4 * Y5.card = (∑ z ∈ Yr, (nb E z ∩ Y5).card) + (∑ w ∈ W234, (nb E w ∩ Y5).card) := by
    have h1 : ∑ y ∈ Y5, (nb E y ∩ Sset).card = ∑ v ∈ Sset, (nb E v ∩ Y5).card := by
      calc ∑ y ∈ Y5, (nb E y ∩ Sset).card
          = ∑ y ∈ Y5, ∑ v ∈ Sset, if ({y, v} : B) ∈ E then 1 else 0 := by
            refine sum_congr rfl fun y _ => ?_
            have : (Sset.filter fun v => ({y, v} : B) ∈ E) = nb E y ∩ Sset := by ext v;simp [mem_nb,and_comm]
            rw [← sum_filter,this,card_eq_sum_ones]
        _ = ∑ v ∈ Sset, ∑ y ∈ Y5, if ({y, v} : B) ∈ E then 1 else 0 := sum_comm
        _ = ∑ v ∈ Sset, (nb E v ∩ Y5).card := by
            refine sum_congr rfl fun v _ => ?_
            have : (Y5.filter fun y => ({y, v} : B) ∈ E) = nb E v ∩ Y5 := by ext y;simp [mem_nb,Finset.pair_comm,and_comm]
            rw [← sum_filter,this,card_eq_sum_ones]
    have hY5_eq : ∑ y ∈ Y5, (nb E y ∩ Sset).card = 4 * Y5.card := by
      calc ∑ y ∈ Y5, (nb E y ∩ Sset).card = ∑ _y ∈ Y5, 4 := sum_congr rfl hY5_to_S
        _ = 4 * Y5.card := by rw [sum_const,smul_eq_mul,mul_comm]
    rw [← hY5_eq,h1,sum_union hdisj_Yr_W234]
  have hW234_le : ∑ w ∈ W234, (nb E w ∩ Y5).card ≤ 3 * Y5.card := by
    calc ∑ w ∈ W234, (nb E w ∩ Y5).card ≤ ∑ _w ∈ W234, Y5.card :=
          sum_le_sum fun w _ => card_le_card inter_subset_right
      _ = 3 * Y5.card := by rw [sum_const,smul_eq_mul,hW234_3]
  have hYr_Y5_ge : Y5.card ≤ ∑ z ∈ Yr, (nb E z ∩ Y5).card := by omega
  let Z : B := Yr.filter fun z => 0 < (nb E z ∩ Y5).card
  have hZ_props : ∀ z ∈ Z, (nb E z ∩ Y5).card ≤ 2 ∧ 4 + (nb E z ∩ Y5).card ≤ ac A z := by
    intro z hz
    obtain ⟨hzYr, hpos⟩ := mem_filter.mp hz
    obtain ⟨y, hy⟩ := card_pos.mp hpos
    obtain ⟨hzyE, hy5⟩ := mem_inter.mp hy
    have hzY : z ∈ Y := (mem_sdiff.mp hzYr).1
    have hF0z : F0 ⊆ used c A z := fun f hf => by
      by_contra hfz;exact bna hA hmin (mem_nb.mp hzY) (mem_sdiff.mp hf).2 hfz
    have hunion : used c A z ∪ used c A y = univ := by
      ext col;simp only [mem_union,mem_univ,iff_true]
      by_contra h;push_neg at h;exact bna hA hmin (mem_nb.mp hzyE) h.1 h.2
    have huz7 : (used c A z).card = 7 := by
      rw [(hY5_p y hy5).2.2.1,union_eq_left.mpr hF0z] at hunion
      rw [hunion,card_univ,Fintype.card_fin]
    have hx_in : x ∈ nb E z := by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp hzY
    have hx_not : x ∉ nb E z ∩ Y5 := fun h => hxY (hY5_sub (mem_inter.mp h).2)
    have hr_ge : 1 + (nb E z ∩ Y5).card ≤ rdeg M A z := by
      rw [← hnbE_card z]
      have hle := card_le_card (insert_subset hx_in inter_subset_left : insert x (nb E z ∩ Y5) ⊆ nb E z)
      rw [card_insert_of_notMem hx_not] at hle;omega
    have huc := used_card hc hA z
    have hdb := d_bound hM z
    have hsp := residual_split hA z
    have hpd9 := pd_le_nine hM z
    omega
  have hYr_sum_Z : ∑ z ∈ Yr, (nb E z ∩ Y5).card = ∑ z ∈ Z, (nb E z ∩ Y5).card := by
    rw [← sum_filter_add_sum_filter_not Yr (fun z => 0 < (nb E z ∩ Y5).card)]
    have h0 : ∑ z ∈ Yr.filter (fun z => ¬ 0 < (nb E z ∩ Y5).card), (nb E z ∩ Y5).card = 0 :=
      sum_eq_zero fun z hz => by have := (mem_filter.mp hz).2;omega
    rw [h0,add_zero]
  have h2Z : Y5.card ≤ 2 * Z.card := by
    calc Y5.card ≤ ∑ z ∈ Z, (nb E z ∩ Y5).card := (by rw [← hYr_sum_Z];exact hYr_Y5_ge)
      _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => (hZ_props z hz).1
      _ = 2 * Z.card := by rw [sum_const,smul_eq_mul,mul_comm]
  have hZ_ac : 4 * Z.card + Y5.card ≤ ∑ z ∈ Z, ac A z := by
    calc 4 * Z.card + Y5.card ≤ (∑ _z ∈ Z, 4) + ∑ z ∈ Z, (nb E z ∩ Y5).card := by
          rw [sum_const,smul_eq_mul,mul_comm];omega
      _ = ∑ z ∈ Z, (4 + (nb E z ∩ Y5).card) := (sum_add_distrib).symm
      _ ≤ ∑ z ∈ Z, ac A z := sum_le_sum fun z hz => (hZ_props z hz).2
  have hS_ac : 11 ≤ ∑ v ∈ Sset, ac A v := by
    have hZsub : Z ⊆ Sset := (filter_subset _ _).trans subset_union_left
    have hle : ∑ z ∈ Z, ac A z ≤ ∑ v ∈ Sset, ac A v := sum_le_sum_of_subset hZsub
    omega
  have huniv : Aset ∪ Sset = univ := by
    ext v;simp only [mem_union,mem_univ,iff_true]
    have hvAll : v ∈ insert x (Y ∪ W) := (by rw [hpart];exact mem_univ v)
    rcases mem_insert.mp hvAll with rfl | hYW
    · exact Or.inl (mem_insert_self _ _)
    · rcases mem_union.mp hYW with hvY | hvW
      · by_cases hv5 : v ∈ Y5
        · exact Or.inl (mem_insert_of_mem (mem_union_right _ hv5))
        · exact Or.inr (mem_union_left _ (mem_sdiff.mpr ⟨hvY, hv5⟩))
      · rcases (show v = w0 ∨ v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa [W] using hvW) with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (mem_insert_of_mem (mem_union_left _ (by simp)))
        · exact Or.inl (mem_insert_of_mem (mem_union_left _ (by simp)))
        · exact Or.inr (mem_union_right _ (by simp [W234]))
        · exact Or.inr (mem_union_right _ (by simp [W234]))
        · exact Or.inr (mem_union_right _ (by simp [W234]))
  have hsum72 := sum_pd_le_72 hL hM
  rw [← huniv,sum_union hdisj_AS] at hsum72
  have hx_not : x ∉ ({w0, w1} ∪ Y5 : B) := by
    simp only [mem_union,mem_insert,mem_singleton,not_or]
    exact ⟨⟨hw0x.symm, hw1x.symm⟩, fun h => hxY (hY5_sub h)⟩
  have hdisj_wY5 : Disjoint ({w0, w1} : B) Y5 :=
    hdisjYW.symm.mono (by intro v hv;rcases (show v = w0 ∨ v = w1 by simpa using hv) with rfl | rfl <;> simp [W]) hY5_sub
  have hA_pd : 22 + 7 * Y5.card ≤ ∑ v ∈ Aset, pd M v := by
    rw [show Aset = insert x ({w0,w1} ∪ Y5) from rfl,sum_insert hx_not,sum_union hdisj_wY5,sum_pair hw01]
    have hpdx : pd M x = 8 := by rw [← residual_split hA x,hrx,hacx]
    have hY5_pd : 7 * Y5.card ≤ ∑ y ∈ Y5, pd M y := by
      calc 7 * Y5.card = ∑ _y ∈ Y5, 7 := by rw [sum_const,smul_eq_mul,mul_comm]
        _ ≤ ∑ y ∈ Y5, pd M y := sum_le_sum fun y hy => (hY5_p y hy).2.2.2.2
    omega
  have hS_pd : 3 * Y5.card + 23 ≤ ∑ v ∈ Sset, pd M v := by
    have hsp : ∑ v ∈ Sset, pd M v = (∑ v ∈ Sset, rdeg M A v) + (∑ v ∈ Sset, ac A v) := by
      rw [← sum_add_distrib];exact sum_congr rfl fun v _ => (residual_split hA v).symm
    omega
  omega
private lemma minC2_le_sum {α : Type*} [DecidableEq α] (K : Finset α) (f : α → Nat)
    (hk1 : 1 ≤ K.card) (hk3 : K.card ≤ 3) (hf : ∀ a ∈ K, f a ≤ 4) :
    minC2 K.card (∑ a ∈ K, f a) ≤ ∑ a ∈ K, c2 (f a) := by
  have hk_cases : K.card = 1 ∨ K.card = 2 ∨ K.card = 3 := by omega
  rcases hk_cases with h1 | h2 | h3
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    have ha := hf a (mem_singleton_self a)
    simp only [card_singleton,sum_singleton,minC2,c2]
    interval_cases (f a) <;> decide
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    have ha := hf a (by simp);have hb := hf b (by simp)
    rw [card_pair hab,sum_pair hab,sum_pair hab]
    unfold minC2 c2
    interval_cases (f a) <;> interval_cases (f b) <;> decide
  · obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := card_eq_three.mp h3
    have ha := hf a (by simp);have hb := hf b (by simp);have hd := hf d (by simp)
    have hcard : ({a, b, d} : Finset α).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab,had]), card_pair hbd]
    have hsum1 : ∑ u ∈ ({a, b, d} : Finset α), f u = f a + f b + f d := by
      rw [sum_insert (by simp [hab,had]), sum_pair hbd];omega
    have hsum2 : ∑ u ∈ ({a, b, d} : Finset α), c2 (f u) = c2 (f a) + c2 (f b) + c2 (f d) := by
      rw [sum_insert (by simp [hab,had]), sum_pair hbd];omega
    rw [hcard,hsum1,hsum2]
    unfold minC2 c2
    interval_cases (f a) <;> interval_cases (f b) <;> interval_cases (f d) <;> decide
private lemma cclg {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} {Y W : B}
    (hY6 : Y.card = 6) (hdisjYW : Disjoint Y W) (hxY : x ∉ Y)
    (hpart : insert x (Y ∪ W) = univ)
    {f : I} (hfx : f ∉ used c A x) (hpos : 1 ≤ csz c f)
    {mc : Nat} (hmc : csz c f ≤ mc) (hmc3 : mc ≤ 3)
    (hfullY : ∀ y ∈ Y, f ∈ used c A y)
    (hq1 : (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 2).card ≤ 1) :
    let pf := (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).card
    let qf := (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 2).card
    let kf := csz c f
    pf ≤ 5 ∧ pf + 2 * qf ≤ 6 ∧ 1 ≤ kf ∧ kf ≤ mc ∧
    2 * pf + 2 * qf + 3 * kf ≤ 11 ∧ 6 - pf - 2 * qf ≤ 4 * kf ∧
    colCost mc pf qf kf ≤ ∑ T ∈ cblk c f, c2 (T.1 ∩ Y).card := by
  intro pf qf kf
  let Af1 := A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1
  let Af2 := A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 2
  let Af := Af1 ∪ Af2
  have hdisj12 : Disjoint Af1 Af2 := by
    rw [disjoint_left];intro p h1 h2
    have c1 := (mem_filter.mp h1).2.2;have c2' := (mem_filter.mp h2).2.2;omega
  have hdisj_Af : (Af : Set Entry).PairwiseDisjoint (fun p => p.1) := by
    intro p hp q hq hpq
    have hp' : p ∈ A ∧ p.2 = f := by
      rcases mem_union.mp hp with h | h <;> exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
    have hq' : q ∈ A ∧ q.2 = f := by
      rcases mem_union.mp hq with h | h <;> exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
    exact (hA.2 p hp'.1 q hq'.1 hpq).2 (hp'.2.trans hq'.2.symm)
  have hdisj_Tf : (cblk c f : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := by
    intro T hT U hU hTU
    by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨v, hvT, hvU⟩ := hnd
    exact hc T U hTU ⟨v, mem_inter.mpr ⟨hvT, hvU⟩⟩ ((mem_filter.mp hT).2.trans (mem_filter.mp hU).2.symm)
  have hdisj_AT : Disjoint (Af.biUnion fun p => p.1) ((cblk c f).biUnion fun T => T.1) := by
    rw [disjoint_left];intro v hv1 hv2
    obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp hv1
    obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv2
    have hp' : p ∈ A ∧ p.2 = f := by
      rcases mem_union.mp hp with h | h <;> exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
    exact disjoint_left.mp ((hA.1 p hp'.1).2 T ((mem_filter.mp hT).2.trans hp'.2.symm)) hvT hvp
  have hAf_card_u : (Af.biUnion fun p => p.1).card = 2 * pf + 2 * qf := by
    rw [card_biUnion hdisj_Af]
    calc ∑ p ∈ Af, p.1.card = ∑ _p ∈ Af, 2 := sum_congr rfl fun p hp => by
            rcases mem_union.mp hp with h | h <;> exact pair2 (hA.1 p (mem_filter.mp h).1).1
      _ = 2 * Af.card := by rw [sum_const,smul_eq_mul,mul_comm]
      _ = 2 * pf + 2 * qf := by
            have hAf : Af.card = pf + qf := card_union_of_disjoint hdisj12
            omega
  have hTf_card_u : 3 * kf ≤ ((cblk c f).biUnion fun T => T.1).card := by
    rw [card_biUnion hdisj_Tf]
    calc 3 * kf = ∑ _T ∈ cblk c f, 3 := by rw [sum_const,smul_eq_mul,mul_comm];rfl
      _ ≤ ∑ T ∈ cblk c f, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
  have hnotx_u : x ∉ (Af.biUnion fun p => p.1) ∪ ((cblk c f).biUnion fun T => T.1) := by
    intro hx;rcases mem_union.mp hx with h1 | h2
    · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp h1
      rcases mem_union.mp hp with h | h <;>
        exact hfx (mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp h).1, hxp, (mem_filter.mp h).2.1⟩))
    · obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp h2
      exact hfx (mem_union_left _ (mem_tc.mpr ⟨T, hxT, (mem_filter.mp hT).2⟩))
  have h2p2q3k : 2 * pf + 2 * qf + 3 * kf ≤ 11 := by
    have hsub : (Af.biUnion fun p => p.1) ∪ ((cblk c f).biUnion fun T => T.1) ⊆ (univ : Finset V).erase x :=
      fun v hv => mem_erase.mpr ⟨fun h => hnotx_u (h ▸ hv), mem_univ v⟩
    have hc11 := card_le_card hsub
    rw [card_union_of_disjoint hdisj_AT,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at hc11
    omega
  have hY_cov : Y ⊆ (Af.biUnion fun p => p.1 ∩ Y) ∪ ((cblk c f).biUnion fun T => T.1 ∩ Y) := by
    intro y hyY
    rcases mem_union.mp (hfullY y hyY) with ht | hp
    · obtain ⟨T, hyT, hTf⟩ := mem_tc.mp ht
      exact mem_union_right _ (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTf⟩, mem_inter.mpr ⟨hyT, hyY⟩⟩)
    · obtain ⟨p, hpA, hyp, hpf⟩ := mem_pc.mp hp
      have hp2 := pair2 (hA.1 p hpA).1
      have hge1 : 1 ≤ (p.1 ∩ Y).card := Finset.one_le_card.mpr ⟨y, mem_inter.mpr ⟨hyp, hyY⟩⟩
      have hle2 : (p.1 ∩ Y).card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq hp2)
      rcases (show (p.1 ∩ Y).card = 1 ∨ (p.1 ∩ Y).card = 2 by omega) with hc1 | hc2
      · exact mem_union_left _ (mem_biUnion.mpr ⟨p, mem_union_left _ (mem_filter.mpr ⟨hpA, hpf, hc1⟩), mem_inter.mpr ⟨hyp, hyY⟩⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨p, mem_union_right _ (mem_filter.mpr ⟨hpA, hpf, hc2⟩), mem_inter.mpr ⟨hyp, hyY⟩⟩)
  have hdisj_AY : Disjoint (Af.biUnion fun p => p.1 ∩ Y) ((cblk c f).biUnion fun T => T.1 ∩ Y) := by
    rw [disjoint_left];intro v hv1 hv2
    obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp hv1
    obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv2
    exact disjoint_left.mp hdisj_AT
      (mem_biUnion.mpr ⟨p, hp, (mem_inter.mp hvp).1⟩)
      (mem_biUnion.mpr ⟨T, hT, (mem_inter.mp hvT).1⟩)
  have hAfY_card : (Af.biUnion fun p => p.1 ∩ Y).card = pf + 2 * qf := by
    rw [card_biUnion (fun p hp q hq hpq => (hdisj_Af hp hq hpq).mono inter_subset_left inter_subset_left),
        sum_union hdisj12]
    have h1 : ∑ p ∈ Af1, (p.1 ∩ Y).card = pf := by
      rw [sum_congr rfl fun p hp => (mem_filter.mp hp).2.2,sum_const,smul_eq_mul,mul_one]
    have h2 : ∑ p ∈ Af2, (p.1 ∩ Y).card = 2 * qf := by
      rw [sum_congr rfl fun p hp => (mem_filter.mp hp).2.2,sum_const,smul_eq_mul,mul_comm]
    omega
  have hTfY_card : ((cblk c f).biUnion fun T => T.1 ∩ Y).card = ∑ T ∈ cblk c f, (T.1 ∩ Y).card :=
    card_biUnion (fun T hT U hU hTU => (hdisj_Tf hT hU hTU).mono inter_subset_left inter_subset_left)
  have hYeq : (Af.biUnion fun p => p.1 ∩ Y) ∪ ((cblk c f).biUnion fun T => T.1 ∩ Y) = Y := by
    refine Subset.antisymm (union_subset (biUnion_subset.mpr fun _ _ => inter_subset_right)
      (biUnion_subset.mpr fun _ _ => inter_subset_right)) hY_cov
  have hsum_eq : ∑ T ∈ cblk c f, (T.1 ∩ Y).card = 6 - pf - 2 * qf ∧ pf + 2 * qf ≤ 6 := by
    have hc' := congrArg Finset.card hYeq
    rw [card_union_of_disjoint hdisj_AY,hAfY_card,hTfY_card,hY6] at hc'
    omega
  have hTle4 : ∀ T ∈ cblk c f, (T.1 ∩ Y).card ≤ 4 := fun T _ =>
    (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1))
  have hs4k : 6 - pf - 2 * qf ≤ 4 * kf := by
    rw [← hsum_eq.1]
    calc ∑ T ∈ cblk c f, (T.1 ∩ Y).card ≤ ∑ _T ∈ cblk c f, 4 := sum_le_sum hTle4
      _ = 4 * kf := by rw [sum_const,smul_eq_mul,mul_comm];rfl
  have hmc_le : minC2 kf (6 - pf - 2 * qf) ≤ ∑ T ∈ cblk c f, c2 (T.1 ∩ Y).card := by
    rw [← hsum_eq.1]
    exact minC2_le_sum (cblk c f) (fun T => (T.1 ∩ Y).card) hpos (hmc.trans hmc3) hTle4
  have hcol : colCost mc pf qf kf = minC2 kf (6 - pf - 2 * qf) := by
    unfold colCost
    have h1 : (5 < pf || 1 < qf || 6 < pf + 2 * qf || kf == 0 || mc < kf || 11 < 2 * pf + 2 * qf + 3 * kf) = false := by
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    rw [if_neg (by simp [h1])]
  exact ⟨by omega, hsum_eq.2, hpos, hmc, h2p2q3k, hs4k, (by rw [hcol];exact hmc_le)⟩
private lemma bal_mc2_of_hit_le2 {M : S} {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {j f : I} {U : ↑(Triples M)} (hcsz1 : csz c j = 1) (hUc : c U = j)
    (hbad : ∀ (S : Finset V), S = U.1.filter (fun v => ∃ T ∈ cblk c f, v ∈ T.1) → S.card ≤ 2) :
    csz c f ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ csz c f := by omega
  have hUonly : ∀ U' ∈ cblk c j, U' = U := by
    intro U' hU'
    have hUin : U ∈ cblk c j := mem_filter.mpr ⟨mem_attach _ _, hUc⟩
    obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
    have h1 : U ∈ ({Z} : Finset ↑(Triples M)) := hZ ▸ hUin
    have h2 : U' ∈ ({Z} : Finset ↑(Triples M)) := hZ ▸ hU'
    simp only [mem_singleton] at h1 h2;rw [h2,h1]
  let S : Finset V := U.1.filter (fun v => ∃ T ∈ cblk c f, v ∈ T.1)
  have hcard : csz c f ≤ S.card := by
    have hhit : ∀ T ∈ cblk c f, ∃ v ∈ U.1, v ∈ T.1 := by
      intro T hT
      have hTf : c T = f := (mem_filter.mp hT).2
      obtain ⟨U', hU', v, hv⟩ := rebalance_one hc hbal (T := T) (j := j) (by rw [hTf];omega)
      rw [hUonly U' hU'] at hv
      exact ⟨v, (mem_inter.mp hv).2, (mem_inter.mp hv).1⟩
    choose g hgU hgT using hhit
    have hinj : ∀ T (hT : T ∈ cblk c f) T' (hT' : T' ∈ cblk c f), g T hT = g T' hT' → T = T' := by
      intro T hT T' hT' heq
      by_contra hne
      exact hc T T' hne ⟨g T hT, mem_inter.mpr ⟨hgT T hT, heq ▸ hgT T' hT'⟩⟩
        ((mem_filter.mp hT).2.trans (mem_filter.mp hT').2.symm)
    have hbij : (cblk c f).attach.card ≤ S.card := by
      refine card_le_card_of_injOn (fun x => g x.1 x.2) ?_ ?_
      · intro x _;exact mem_filter.mpr ⟨hgU x.1 x.2, x.1, x.2, hgT x.1 x.2⟩
      · intro x _ y _ h;exact Subtype.ext (hinj x.1 x.2 y.1 y.2 h)
    rw [card_attach] at hbij;exact hbij
  have := hbad S rfl
  omega
private lemma hpd_w01_aux {r a u t p r0 u0 : Nat}
    (h1 : r + a = p) (h2 : u = t + a) (h3 : p + 2 * t ≤ 11)
    (h4 : u0 ≤ u) (h5 : r0 ≤ r) (h6 : 1 ≤ a) :
    r0 + max 1 (2 * u0 + r0 - 11) ≤ p := by omega
private lemma rf0_ny2_le {R T sp2 P yS wS t0 t1 t2 t3 t4 m0 m1 m2 m3 m4 : Nat}
  (h1 : R + 3 <= T) (h2 : T <= 13) (h3 : sp2 + 6 * T <= 126) (h4 : yS = 22 - P) (h5 : 3 * R <= yS + wS)
  (h6 : wS = t0 + t1 + t2 + t3 + t4) (a0 : t0 <= m0) (a1 : t1 <= m1) (a2 : t2 <= m2) (a3 : t3 <= m3) (a4 : t4 <= m4) :
  R <= min (min 13 ((126 - sp2) / 6) - 3) (min ((22 - P + m0 + m1 + m2 + m3 + m4) / 3) 12) := by omega
private lemma rf0_e0_le {R T mT exT P yS wS t0 t1 t2 t3 t4 m0 m1 m2 m3 m4 : Nat}
  (h1 : R + 3 + exT <= T) (h2 : T <= mT) (h2b : mT <= 13) (h4 : yS = 24 - P) (h5 : 3 * R <= yS + wS)
  (h6 : wS = t0 + t1 + t2 + t3 + t4) (a0 : t0 <= m0) (a1 : t1 <= m1) (a2 : t2 <= m2) (a3 : t3 <= m3) (a4 : t4 <= m4) :
  R <= min (mT - 3 - exT) (min ((24 - P + (m0 + m1 + m2 + m3 + m4)) / 3) 12) := by omega
private lemma b14_m0_canon (b1 b2 : Bool) :
    let m := b2n false + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n false + 16 * b2n false
    m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 := by
  cases b1 <;> cases b2 <;> decide

private lemma b14_ite_dec (P : Prop) [Decidable P] :
    (if P then (1 : Nat) else 0) = if decide P = true then 1 else 0 := by
  by_cases h : P <;> simp [h]

private lemma b14_one_add_ge2 (n : Nat) (h1 : 1 ≤ n) :
    1 + b2n (decide (2 ≤ n)) ≤ n := by
  by_cases h : 2 ≤ n <;> simp [b2n, h] <;> omega

private lemma b14_inter_card_eq_sum {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∩ t).card = ∑ x ∈ t, if x ∈ s then 1 else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, card_eq_sum_ones]

private lemma b14_filter_card_eq_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter, card_eq_sum_ones]


set_option maxHeartbeats 2000000 in
private lemma b14_core (hDp : DpB14Ok) (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i)
    (hr6 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    (hno63 : ∀ D, Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → False)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x w0 w1 w2 w3 w4 : V} {i0 i1 i2 : I} {B0 B1 Tx : ↑(Triples M)}
    (hrx : rdeg M A x = 6) (hacx : ac A x = 2) (htdx : td M x = 1)
    (hw01 : w0 ≠ w1) (hw02 : w0 ≠ w2) (hw03 : w0 ≠ w3) (hw04 : w0 ≠ w4)
    (hw12 : w1 ≠ w2) (hw13 : w1 ≠ w3) (hw14 : w1 ≠ w4)
    (hw23 : w2 ≠ w3) (hw24 : w2 ≠ w4) (hw34 : w3 ≠ w4)
    (hw0x : w0 ≠ x) (hw1x : w1 ≠ x) (hw2x : w2 ≠ x) (hw3x : w3 ≠ x) (hw4x : w4 ≠ x)
    (hWeq : (univ : Finset V) \ insert x (nb (remaining M A) x) = {w0, w1, w2, w3, w4})
    (hi01 : i0 ≠ i1) (hi02 : i0 ≠ i2) (hi12 : i1 ≠ i2)
    (hp0 : (({x, w0} : B), i0) ∈ A) (hp1 : (({x, w1} : B), i1) ∈ A)
    (hTx_eq : Tx.1 = {x, w2, w3, w4}) (hTxc : c Tx = i2)
    (hB0c : c B0 = i0) (hB1c : c B1 = i1)
    (hord : (B0.1 ∩ {w0, w1, w2, w3, w4}).card ≤ (B1.1 ∩ {w0, w1, w2, w3, w4}).card)
    (hw3B0 : w3 ∉ B0.1) (hw4B0 : w4 ∉ B0.1)
    (hw4B1 : w4 ∉ B1.1) (hw3B1 : w2 ∉ B0.1 → w3 ∉ B1.1)
    (hhay : ∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A) :
    False := by
  let E := remaining M A
  let Y := nb E x
  let W : B := {w0, w1, w2, w3, w4}
  let U0 : Finset I := {i0, i1, i2}
  let F0 : Finset I := (univ : Finset I) \ U0
  have hY6 : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hxY : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hxW : x ∉ W := by simp [W,hw0x.symm,hw1x.symm,hw2x.symm,hw3x.symm,hw4x.symm]
  have hW5 : W.card = 5 := by simp [W,hw01,hw02,hw03,hw04,hw12,hw13,hw14,hw23,hw24,hw34]
  have hdisjYW : Disjoint Y W := by
    rw [disjoint_left];intro v hvY hvW
    exact (mem_sdiff.mp ((by rw [hWeq];exact hvW))).2 (mem_insert_of_mem hvY)
  have hpart : insert x (Y ∪ W) = univ := by
    ext v;simp only [mem_insert,mem_union,mem_univ,iff_true]
    by_cases hvx : v = x
    · exact Or.inl hvx
    · by_cases hvY : v ∈ Y
      · exact Or.inr (Or.inl hvY)
      · exact Or.inr (Or.inr (by dsimp only [W];rw [← hWeq];exact mem_sdiff.mpr ⟨mem_univ v, fun h => (mem_insert.mp h).elim hvx hvY⟩))
  have hU0_3 : U0.card = 3 := by simp [U0,hi01,hi02,hi12]
  have hux_eq : used c A x = U0 := by
    have hsub : U0 ⊆ used c A x := by
      intro i hi;rcases (show i = i0 ∨ i = i1 ∨ i = i2 by simpa [U0] using hi) with rfl | rfl | rfl
      · exact mem_union_right _ (mem_pc.mpr ⟨_, hp0, by simp, rfl⟩)
      · exact mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨Tx, by rw [hTx_eq];simp, hTxc⟩)
    have hcard : (used c A x).card = 3 := by rw [used_card hc hA x,htdx,hacx]
    exact (eq_of_subset_of_card_le hsub (by rw [hU0_3,hcard])).symm
  have hux3 : (used c A x).card = 3 := by rw [hux_eq,hU0_3]
  have hF0_eq : F0 = (univ : Finset I) \ used c A x := by rw [hux_eq]
  have hF0_4 : F0.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hU0_3]
  have hfullY : ∀ y ∈ Y, ∀ f ∈ F0, f ∈ used c A y := fun y hyY f hfF0 => by
    by_contra hfy;exact bna hA hmin (mem_nb.mp hyY) (by rw [hux_eq];exact (mem_sdiff.mp hfF0).2) hfy
  have hw0B0 : w0 ∉ B0.1 := fun h => disjoint_left.mp ((hA.1 _ hp0).2 B0 hB0c) h (by simp)
  have hw1B1 : w1 ∉ B1.1 := fun h => disjoint_left.mp ((hA.1 _ hp1).2 B1 hB1c) h (by simp)
  have hxB0 : x ∉ B0.1 := fun h => disjoint_left.mp ((hA.1 _ hp0).2 B0 hB0c) h (by simp)
  have hxB1 : x ∉ B1.1 := fun h => disjoint_left.mp ((hA.1 _ hp1).2 B1 hB1c) h (by simp)
  let m0 := b2n (decide (w0 ∈ B0.1)) + 2 * b2n (decide (w1 ∈ B0.1)) +
            4 * b2n (decide (w2 ∈ B0.1)) + 8 * b2n (decide (w3 ∈ B0.1)) + 16 * b2n (decide (w4 ∈ B0.1))
  let m1 := b2n (decide (w0 ∈ B1.1)) + 2 * b2n (decide (w1 ∈ B1.1)) +
            4 * b2n (decide (w2 ∈ B1.1)) + 8 * b2n (decide (w3 ∈ B1.1)) + 16 * b2n (decide (w4 ∈ B1.1))
  have hm0_bits := bit_mask5 (decide (w0 ∈ B0.1)) (decide (w1 ∈ B0.1)) (decide (w2 ∈ B0.1)) (decide (w3 ∈ B0.1)) (decide (w4 ∈ B0.1))
  have hm1_bits := bit_mask5 (decide (w0 ∈ B1.1)) (decide (w1 ∈ B1.1)) (decide (w2 ∈ B1.1)) (decide (w3 ∈ B1.1)) (decide (w4 ∈ B1.1))
  have hm0_canon : m0 = 0 ∨ m0 = 2 ∨ m0 = 4 ∨ m0 = 6 := by
    dsimp only [m0]; rw [decide_eq_false hw0B0, decide_eq_false hw3B0, decide_eq_false hw4B0]
    exact b14_m0_canon (decide (w1 ∈ B0.1)) (decide (w2 ∈ B0.1))
  have hpop_eq : ∀ (T : B),
      (T ∩ W).card = b2n (decide (w0 ∈ T)) + b2n (decide (w1 ∈ T)) + b2n (decide (w2 ∈ T)) +
                     b2n (decide (w3 ∈ T)) + b2n (decide (w4 ∈ T)) := by
    intro T
    have h1 : (T ∩ W).card = ∑ w ∈ W, if w ∈ T then 1 else 0 := by
      exact b14_inter_card_eq_sum _ _
    rw [h1]
    have hb (p : Prop) [Decidable p] : (if p then 1 else 0) = b2n (decide p) := by by_cases h : p <;> simp [b2n,h]
    simp only [W,sum_insert (show w0 ∉ ({w1,w2,w3,w4} : B) by simp [hw01,hw02,hw03,hw04]),
      sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12,hw13,hw14]),
      sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23,hw24]),
      sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton, hb];ac_rfl
  have hpop0 : pop5 m0 = (B0.1 ∩ W).card := by
    rw [pop5,hm0_bits.2.1,hm0_bits.2.2.1,hm0_bits.2.2.2.1,hm0_bits.2.2.2.2.1,hm0_bits.2.2.2.2.2,hpop_eq B0.1]
  have hpop1 : pop5 m1 = (B1.1 ∩ W).card := by
    rw [pop5,hm1_bits.2.1,hm1_bits.2.2.1,hm1_bits.2.2.2.1,hm1_bits.2.2.2.2.1,hm1_bits.2.2.2.2.2,hpop_eq B1.1]
  have hB0_le4 : B0.1.card ≤ 4 := QuadFrame.maxSize hL B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
  have hB1_le4 : B1.1.card ≤ 4 := QuadFrame.maxSize hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)
  have hpop1_le4 : pop5 m1 ≤ 4 := by rw [hpop1];exact (card_le_card inter_subset_left).trans hB1_le4
  have hord_pop : pop5 m0 ≤ pop5 m1 := by rw [hpop0,hpop1];exact hord
  have hB0_ne_B1 : B0.1 ≠ B1.1 := fun h => hi01 (hB0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hB1c))
  have hB0_ne_Tx : B0.1 ≠ Tx.1 := fun h => hi02 (hB0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
  have hB1_ne_Tx : B1.1 ≠ Tx.1 := fun h => hi12 (hB1c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
  have hov_le1 : pop5 (and5 m0 m1) ≤ 1 := by
    rw [pop5_and5, hm0_bits.2.1, hm0_bits.2.2.1, hm0_bits.2.2.2.1, hm0_bits.2.2.2.2.1, hm0_bits.2.2.2.2.2,
        hm1_bits.2.1, hm1_bits.2.2.1, hm1_bits.2.2.2.1, hm1_bits.2.2.2.2.1, hm1_bits.2.2.2.2.2]
    have hlin := QuadFrame.linear hL B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
      B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1) hB0_ne_B1
    have hsub := card_le_card (inter_subset_left (s₁ := B0.1 ∩ B1.1) (s₂ := W))
    have heq := hpop_eq (B0.1 ∩ B1.1)
    have hconv : ∀ w, b2n (decide (w ∈ B0.1) && decide (w ∈ B1.1)) = b2n (decide (w ∈ B0.1 ∩ B1.1)) := by
      intro w;by_cases h1 : w ∈ B0.1 <;> by_cases h2 : w ∈ B1.1 <;> simp [h1,h2,b2n]
    simp only [hconv]; clear * - hlin hsub heq; omega
  have hm1_28 : pop5 (and5 m1 28) ≤ 1 := by
    rw [pop5_and5,hm1_bits.2.1,hm1_bits.2.2.1,hm1_bits.2.2.2.1,hm1_bits.2.2.2.2.1,hm1_bits.2.2.2.2.2]
    have h28 : bit 28 0 = false ∧ bit 28 1 = false ∧ bit 28 2 = true ∧ bit 28 3 = true ∧ bit 28 4 = true := by decide
    rw [h28.1,h28.2.1,h28.2.2.1,h28.2.2.2.1,h28.2.2.2.2]
    simp only [Bool.and_false,Bool.and_true,b2n,zero_add]
    have hlin := QuadFrame.linear hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)
      Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) hB1_ne_Tx
    have hsub := card_le_card (inter_subset_left (s₁ := B1.1 ∩ Tx.1) (s₂ := W))
    have heq := hpop_eq (B1.1 ∩ Tx.1)
    have hw0T : w0 ∉ Tx.1 := by rw [hTx_eq];simp [hw0x,hw02,hw03,hw04]
    have hw1T : w1 ∉ Tx.1 := by rw [hTx_eq];simp [hw1x,hw12,hw13,hw14]
    have hw2T : w2 ∈ Tx.1 := by rw [hTx_eq];simp
    have hw3T : w3 ∈ Tx.1 := by rw [hTx_eq];simp
    have hw4T : w4 ∈ Tx.1 := by rw [hTx_eq];simp
    simp only [mem_inter,hw0T,hw1T,hw2T,hw3T,hw4T,and_false,and_true,decide_false,b2n] at heq
    clear * - hlin hsub heq; omega
  have hno_pair_T : ∀ (T : ↑(Triples M)) {u v : V}, u ≠ v → u ∈ T.1 → v ∈ T.1 → ({u, v} : B) ∉ E :=
    fun T _ _ huv hu hv he => E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM huv hu hv (mem_sdiff.mp he).1
  have hno23 : ({w2, w3} : B) ∉ E := hno_pair_T Tx hw23 (by rw [hTx_eq];simp) (by rw [hTx_eq];simp)
  have hno24 : ({w2, w4} : B) ∉ E := hno_pair_T Tx hw24 (by rw [hTx_eq];simp) (by rw [hTx_eq];simp)
  have hno34 : ({w3, w4} : B) ∉ E := hno_pair_T Tx hw34 (by rw [hTx_eq];simp) (by rw [hTx_eq];simp)
  let ew :=
    b2n (decide (({w0, w1} : B) ∈ E)) + 2 * b2n (decide (({w0, w2} : B) ∈ E)) +
    4 * b2n (decide (({w0, w3} : B) ∈ E)) + 8 * b2n (decide (({w0, w4} : B) ∈ E)) +
    16 * b2n (decide (({w1, w2} : B) ∈ E)) + 32 * b2n (decide (({w1, w3} : B) ∈ E)) +
    64 * b2n (decide (({w1, w4} : B) ∈ E))
  have hew_bits := bit_mask7
    (decide (({w0, w1} : B) ∈ E)) (decide (({w0, w2} : B) ∈ E))
    (decide (({w0, w3} : B) ∈ E)) (decide (({w0, w4} : B) ∈ E))
    (decide (({w1, w2} : B) ∈ E)) (decide (({w1, w3} : B) ∈ E))
    (decide (({w1, w4} : B) ∈ E))
  have hm0_bits : m0 ≤ 31 ∧ bit m0 0 = decide (w0 ∈ B0.1) ∧ bit m0 1 = decide (w1 ∈ B0.1) ∧ bit m0 2 = decide (w2 ∈ B0.1) ∧ bit m0 3 = decide (w3 ∈ B0.1) ∧ bit m0 4 = decide (w4 ∈ B0.1) := hm0_bits
  have hm1_bits : m1 ≤ 31 ∧ bit m1 0 = decide (w0 ∈ B1.1) ∧ bit m1 1 = decide (w1 ∈ B1.1) ∧ bit m1 2 = decide (w2 ∈ B1.1) ∧ bit m1 3 = decide (w3 ∈ B1.1) ∧ bit m1 4 = decide (w4 ∈ B1.1) := hm1_bits
  have hew_bits : ew ≤ 127 ∧
      degW ew 0 = b2n (decide (({w0, w1} : B) ∈ E)) + b2n (decide (({w0, w2} : B) ∈ E)) + b2n (decide (({w0, w3} : B) ∈ E)) + b2n (decide (({w0, w4} : B) ∈ E)) ∧
      degW ew 1 = b2n (decide (({w0, w1} : B) ∈ E)) + b2n (decide (({w1, w2} : B) ∈ E)) + b2n (decide (({w1, w3} : B) ∈ E)) + b2n (decide (({w1, w4} : B) ∈ E)) ∧
      degW ew 2 = b2n (decide (({w0, w2} : B) ∈ E)) + b2n (decide (({w1, w2} : B) ∈ E)) ∧
      degW ew 3 = b2n (decide (({w0, w3} : B) ∈ E)) + b2n (decide (({w1, w3} : B) ∈ E)) ∧
      degW ew 4 = b2n (decide (({w0, w4} : B) ∈ E)) + b2n (decide (({w1, w4} : B) ∈ E)) ∧
      bit ew 0 = decide (({w0, w1} : B) ∈ E) ∧ bit ew 1 = decide (({w0, w2} : B) ∈ E) ∧ bit ew 2 = decide (({w0, w3} : B) ∈ E) ∧
      bit ew 3 = decide (({w0, w4} : B) ∈ E) ∧ bit ew 4 = decide (({w1, w2} : B) ∈ E) ∧ bit ew 5 = decide (({w1, w3} : B) ∈ E) ∧
      bit ew 6 = decide (({w1, w4} : B) ∈ E) ∧ bit ew 7 = false ∧ bit ew 8 = false ∧ bit ew 9 = false := hew_bits
  clear_value m0 m1 ew
  have hdisj_forb : ∀ (T : ↑(Triples M)) (m : Nat),
      m ≤ 31 → bit m 0 = decide (w0 ∈ T.1) → bit m 1 = decide (w1 ∈ T.1) →
      bit m 2 = decide (w2 ∈ T.1) → bit m 3 = decide (w3 ∈ T.1) → bit m 4 = decide (w4 ∈ T.1) →
      d10 ew (mF m) = true := by
    intro T m hm hb0 hb1 hb2 hb3 hb4
    rw [d10_iff];intro e he10;rw [bit_mF m hm e he10]
    have hchk {u v : V} (huv : u ≠ v) (h1 : bit ew e = decide (({u, v} : B) ∈ E))
        (h2 : bit m (eA e) = decide (u ∈ T.1)) (h3 : bit m (eB e) = decide (v ∈ T.1)) :
        (!(bit ew e && (bit m (eA e) && bit m (eB e)))) = true := by
      rw [h1, h2, h3, Bool.not_eq_true']; by_contra h
      have h' := Bool.eq_true_of_not_eq_false h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      exact hno_pair_T T huv h'.2.1 h'.2.2 h'.1
    interval_cases e
    · exact hchk hw01 hew_bits.2.2.2.2.2.2.1 hb0 hb1
    · exact hchk hw02 hew_bits.2.2.2.2.2.2.2.1 hb0 hb2
    · exact hchk hw03 hew_bits.2.2.2.2.2.2.2.2.1 hb0 hb3
    · exact hchk hw04 hew_bits.2.2.2.2.2.2.2.2.2.1 hb0 hb4
    · exact hchk hw12 hew_bits.2.2.2.2.2.2.2.2.2.2.1 hb1 hb2
    · exact hchk hw13 hew_bits.2.2.2.2.2.2.2.2.2.2.2.1 hb1 hb3
    · exact hchk hw14 hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.1 hb1 hb4
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
  have hd28 : d10 ew (mF 28) = true := by
    have h28 : bit 28 0 = false ∧ bit 28 1 = false ∧ bit 28 2 = true ∧ bit 28 3 = true ∧ bit 28 4 = true := by decide
    have hw0T : w0 ∉ Tx.1 := by rw [hTx_eq];simp [hw0x,hw02,hw03,hw04]
    have hw1T : w1 ∉ Tx.1 := by rw [hTx_eq];simp [hw1x,hw12,hw13,hw14]
    exact hdisj_forb Tx 28 (by decide)
      (by rw [h28.1,decide_eq_false hw0T]) (by rw [h28.2.1,decide_eq_false hw1T])
      (by rw [h28.2.2.1,decide_eq_true (by rw [hTx_eq];simp)])
      (by rw [h28.2.2.2.1,decide_eq_true (by rw [hTx_eq];simp)])
      (by rw [h28.2.2.2.2,decide_eq_true (by rw [hTx_eq];simp)])
  have hd0 := hdisj_forb B0 m0 hm0_bits.1 hm0_bits.2.1 hm0_bits.2.2.1 hm0_bits.2.2.2.1 hm0_bits.2.2.2.2.1 hm0_bits.2.2.2.2.2
  have hd1 := hdisj_forb B1 m1 hm1_bits.1 hm1_bits.2.1 hm1_bits.2.2.1 hm1_bits.2.2.2.1 hm1_bits.2.2.2.2.1 hm1_bits.2.2.2.2.2
  have hdisj_ew : d10 ew (or10 (mF 28) (or10 (mF m0) (mF m1))) = true :=
    d10_or10_right (mF_le 28) (or10_le _ _) hd28
      (d10_or10_right (mF_le m0) (mF_le m1) hd0 hd1)
  have hnbE_card : ∀ w : V, (nb E w).card = rdeg M A w := fun w => nb_card (fun e he => pair2 (mem_sdiff.mp he).1) w
  have hnbE_part : ∀ w ∈ W, rdeg M A w = (nb E w ∩ W).card + (nb E w ∩ Y).card := by
    intro w hwW
    rw [← hnbE_card w]
    have hsub : nb E w ⊆ W ∪ Y := by
      intro u hu
      have hux : u ≠ x := fun h => by
        subst h;exact disjoint_left.mp hdisjYW (mem_nb.mpr (by rw [Finset.pair_comm];exact mem_nb.mp hu)) hwW
      rcases mem_insert.mp ((by rw [hpart];exact mem_univ u)) with rfl | hYW
      · exact (hux rfl).elim
      · rcases mem_union.mp hYW with hY | hW
        · exact mem_union_right _ hY
        · exact mem_union_left _ hW
    have heq : nb E w = (nb E w ∩ W) ∪ (nb E w ∩ Y) := by
      ext u;simp only [mem_union,mem_inter]
      constructor
      · intro hu;rcases mem_union.mp (hsub hu) with hW | hY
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
      exact b14_inter_card_eq_sum _ _
    rw [h1]
    simp only [W,mem_nb,sum_insert (show w0 ∉ ({w1,w2,w3,w4} : B) by simp [hw01,hw02,hw03,hw04]),
      sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12,hw13,hw14]),
      sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23,hw24]),
      sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]
    clear * -; omega
  have hselfE : ∀ w : V, ({w, w} : B) ∉ E := fun w h => mem_pair_ne (mem_sdiff.mp h).1 rfl
  have he0_eq : degW ew 0 = (nb E w0 ∩ W).card := by
    rw [hew_bits.2.1,hnbW_card w0 (by simp [W]), if_neg (hselfE w0)];simp only [b2n,decide_eq_true_eq]; clear * -; omega
  have he1_eq : degW ew 1 = (nb E w1 ∩ W).card := by
    rw [hew_bits.2.2.1,hnbW_card w1 (by simp [W]), if_neg (hselfE w1), Finset.pair_comm w1 w0];simp only [b2n,decide_eq_true_eq]; clear * -; omega
  have he2_eq : degW ew 2 = (nb E w2 ∩ W).card := by
    rw [hew_bits.2.2.2.1,hnbW_card w2 (by simp [W]), if_neg (hselfE w2), Finset.pair_comm w2 w0, Finset.pair_comm w2 w1,
        if_neg hno23, if_neg hno24];simp only [b2n,decide_eq_true_eq]; clear * -; omega
  have he3_eq : degW ew 3 = (nb E w3 ∩ W).card := by
    rw [hew_bits.2.2.2.2.1,hnbW_card w3 (by simp [W]), if_neg (hselfE w3), Finset.pair_comm w3 w0, Finset.pair_comm w3 w1,
        Finset.pair_comm w3 w2, if_neg hno23, if_neg hno34];simp only [b2n,decide_eq_true_eq]; clear * -; omega
  have he4_eq : degW ew 4 = (nb E w4 ∩ W).card := by
    rw [hew_bits.2.2.2.2.2.1,hnbW_card w4 (by simp [W]), if_neg (hselfE w4), Finset.pair_comm w4 w0, Finset.pair_comm w4 w1,
        Finset.pair_comm w4 w2, Finset.pair_comm w4 w3, if_neg hno24, if_neg hno34];simp only [b2n,decide_eq_true_eq]; clear * -; omega
  let pzA (w : V) : Assign := A.filter fun p => p.2 ∈ F0 ∧ w ∈ p.1 ∧ (p.1 ∩ Y).card = 1
  let p0 := (pzA w0).card;let p1 := (pzA w1).card;let p2 := (pzA w2).card;let p3 := (pzA w3).card;let p4 := (pzA w4).card
  have hpz_props : ∀ w ∈ W,
      (0 < (pzA w).card → 5 ≤ rdeg M A w ∧ pd M w ≤ 8) ∧
      (nb E w ∩ Y).card + (pzA w).card ≤ 6 ∧
      (w = w0 → 1 + (pzA w).card ≤ ac A w) ∧
      (w = w1 → 1 + (pzA w).card ≤ ac A w) ∧
      (pzA w).card ≤ ac A w ∧
      (rdeg M A w = 5 → ∀ col : I, col ∉ used c A w →
        (nb E w ∩ Y).card + (pzA w).card ≤ (Y.filter fun y => col ∈ used c A y).card) := by
    intro w hwW
    have hsub_ai : pzA w ⊆ ai A w := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1⟩
    have hle_ac : (pzA w).card ≤ ac A w := card_le_card hsub_ai
    have hba0 : w = w0 → 1 + (pzA w).card ≤ ac A w := by
      rintro rfl
      have hmem : ((({x, w} : B), i0) : Entry) ∈ ai A w := mem_filter.mpr ⟨hp0, by simp⟩
      have hnot : ((({x, w} : B), i0) : Entry) ∉ pzA w := fun h => (mem_sdiff.mp (mem_filter.mp h).2.1).2 (by simp [U0])
      have := card_le_card (insert_subset hmem hsub_ai);rw [card_insert_of_notMem hnot] at this;change (pzA w).card + 1 ≤ ac A w at this;omega
    have hba1 : w = w1 → 1 + (pzA w).card ≤ ac A w := by
      rintro rfl
      have hmem : ((({x, w} : B), i1) : Entry) ∈ ai A w := mem_filter.mpr ⟨hp1, by simp⟩
      have hnot : ((({x, w} : B), i1) : Entry) ∉ pzA w := fun h => (mem_sdiff.mp (mem_filter.mp h).2.1).2 (by simp [U0])
      have := card_le_card (insert_subset hmem hsub_ai);rw [card_insert_of_notMem hnot] at this;change (pzA w).card + 1 ≤ ac A w at this;omega
    have hp_pair : ∀ p ∈ pzA w, ∃ y ∈ Y, p.1 = {y, w} := by
      intro p hp
      obtain ⟨hpA, _, hwp, hcard1⟩ := mem_filter.mp hp
      obtain ⟨y, hy⟩ := card_eq_one.mp hcard1
      obtain ⟨hyp, hyY⟩ := mem_inter.mp ((by rw [hy];exact mem_singleton_self y))
      have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (h ▸ hyY) hwW
      obtain ⟨z, _, hpz⟩ := ends (pair2 (hA.1 p hpA).1) hyp
      have hwz : w = z := by
        rcases (show w = y ∨ w = z by simpa [hpz] using hwp) with rfl | rfl
        · exact (hyw rfl).elim
        · rfl
      exact ⟨y, hyY, hpz.trans (by rw [hwz])⟩
    have hpos_p : 0 < (pzA w).card → 5 ≤ rdeg M A w ∧ pd M w ≤ 8 := by
      intro hpos'
      obtain ⟨p, hp⟩ := card_pos.mp hpos'
      obtain ⟨y, hyY, hp_eq⟩ := hp_pair p hp
      have hfx : p.2 ∉ used c A x := by rw [hux_eq];exact (mem_sdiff.mp (mem_filter.mp hp).2.1).2
      have hpyw : (({y, w} : B), p.2) ∈ A := by
        have : (({y, w} : B), p.2) = p := Prod.ext hp_eq.symm rfl
        exact this ▸ (mem_filter.mp hp).1
      exact b14_swap_le_eight hM hr6 hno63 hA hmin hrx (mem_nb.mp hyY) hpyw hfx
    let AYw : B := (pzA w).biUnion fun p => p.1 ∩ Y
    have hAYw_card : AYw.card = (pzA w).card := by
      have hinj : (pzA w : Set Entry).PairwiseDisjoint (fun p => p.1 ∩ Y) := by
        intro p hp q hq hpq
        change Disjoint _ _;rw [disjoint_left];intro y hy1 hy2
        obtain ⟨yp, _, hpeq⟩ := hp_pair p hp
        obtain ⟨yq, _, hqeq⟩ := hp_pair q hq
        have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (h ▸ (mem_inter.mp hy1).2) hwW
        have h1 : y = yp := by
          rcases (show y = yp ∨ y = w by simpa [hpeq] using (mem_inter.mp hy1).1) with h | h
          · exact h
          · exact (hyw h).elim
        have h2 : y = yq := by
          rcases (show y = yq ∨ y = w by simpa [hqeq] using (mem_inter.mp hy2).1) with h | h
          · exact h
          · exact (hyw h).elim
        exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).1 (by rw [hpeq,hqeq,← h1,← h2])
      rw [card_biUnion hinj]
      calc ∑ p ∈ pzA w, (p.1 ∩ Y).card = ∑ _p ∈ pzA w, 1 := sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.2
        _ = (pzA w).card := by rw [sum_const,smul_eq_mul,mul_one]
    have hdisj_RY_AY : Disjoint (nb E w ∩ Y) AYw := by
      rw [disjoint_left];intro y hy1 hy2
      obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp hy2
      obtain ⟨yp, _, hpeq⟩ := hp_pair p hp
      have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (h ▸ (mem_inter.mp hy1).2) hwW
      have h1 : y = yp := by
        rcases (show y = yp ∨ y = w by simpa [hpeq] using (mem_inter.mp hyp).1) with h | h
        · exact h
        · exact (hyw h).elim
      have hwyE : ({w, y} : B) ∈ E := mem_nb.mp (mem_inter.mp hy1).1
      exact (mem_sdiff.mp hwyE).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, by rw [hpeq,← h1,Finset.pair_comm]⟩)
    have hsubY : (nb E w ∩ Y) ∪ AYw ⊆ Y := union_subset inter_subset_right (biUnion_subset.mpr fun _ _ => inter_subset_right)
    have hle6 : (nb E w ∩ Y).card + (pzA w).card ≤ 6 := by
      rw [← hAYw_card,← card_union_of_disjoint hdisj_RY_AY,← hY6];exact card_le_card hsubY
    have hr5_cov : rdeg M A w = 5 → ∀ col : I, col ∉ used c A w →
        (nb E w ∩ Y).card + (pzA w).card ≤ (Y.filter fun y => col ∈ used c A y).card := by
      intro hr5 col hcw
      rw [← hAYw_card,← card_union_of_disjoint hdisj_RY_AY]
      refine card_le_card fun y hy => ?_
      rcases mem_union.mp hy with h1 | h2
      · obtain ⟨hwy, hyY⟩ := mem_inter.mp h1
        refine mem_filter.mpr ⟨hyY, ?_⟩
        by_contra hcy;exact bna hA hmin (mem_nb.mp hwy) hcw hcy
      · obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp h2
        obtain ⟨yp, hyY, hpeq⟩ := hp_pair p hp
        have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (h ▸ (mem_inter.mp hyp).2) hwW
        have h1 : y = yp := by
          rcases (show y = yp ∨ y = w by simpa [hpeq] using (mem_inter.mp hyp).1) with h | h
          · exact h
          · exact (hyw h).elim
        subst h1
        have hfx : p.2 ∉ used c A x := by rw [hux_eq];exact (mem_sdiff.mp (mem_filter.mp hp).2.1).2
        have hpyw : (({y, w} : B), p.2) ∈ A := by
          have : (({y, w} : B), p.2) = p := Prod.ext hpeq.symm rfl
          exact this ▸ (mem_filter.mp hp).1
        exact mem_filter.mpr ⟨hyY, b14_swap_add_of_rdeg5 hA hmin hrx hr5 (mem_nb.mp hyY) hpyw hfx hcw⟩
    exact ⟨hpos_p, hle6, hba0, hba1, hle_ac, hr5_cov⟩
  have hqd_ge : ∀ w ∈ ({w2, w3, w4} : B), 1 ≤ quadDegree L w := by
    intro w hw
    have hTxL : Tx.1 ∈ L := QuadCore.subset hM (mem_filter.mp Tx.2).1
    have hTx4 : Tx.1.card = 4 := by rw [hTx_eq];simp [hw2x.symm,hw3x.symm,hw4x.symm,hw23,hw24,hw34]
    have hwTx : w ∈ Tx.1 := by rw [hTx_eq];rcases (show w = w2 ∨ w = w3 ∨ w = w4 by simpa using hw) with rfl | rfl | rfl <;> simp
    exact card_pos.mpr ⟨Tx.1, mem_filter.mpr ⟨hTxL, hTx4, hwTx⟩⟩
  have htd_ge0 : b2n (bit m1 0) ≤ td M w0 := by
    rw [hm1_bits.2.1,← ti_card w0]
    by_cases h : w0 ∈ B1.1
    · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B1, mem_filter.mpr ⟨mem_attach _ _, h⟩⟩
    · simp only [b2n,h,decide_false,↓reduceIte];exact Nat.zero_le _
  have htd_ge1 : b2n (bit m0 1) ≤ td M w1 := by
    rw [hm0_bits.2.2.1,← ti_card w1]
    by_cases h : w1 ∈ B0.1
    · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B0, mem_filter.mpr ⟨mem_attach _ _, h⟩⟩
    · simp only [b2n,h,decide_false,↓reduceIte];exact Nat.zero_le _
  have htd_ge234 : ∀ w ∈ ({w2, w3, w4} : B),
      1 + b2n (decide (w ∈ B0.1)) + b2n (decide (w ∈ B1.1)) ≤ td M w := by
    intro w hw
    rw [← ti_card w]
    have hwTx : w ∈ Tx.1 := by rw [hTx_eq];rcases (show w = w2 ∨ w = w3 ∨ w = w4 by simpa using hw) with rfl | rfl | rfl <;> simp
    have hT0 : Tx ≠ B0 := fun h => hB0_ne_Tx (congrArg Subtype.val h.symm)
    have hT1 : Tx ≠ B1 := fun h => hB1_ne_Tx (congrArg Subtype.val h.symm)
    have h01 : B0 ≠ B1 := fun h => hB0_ne_B1 (congrArg Subtype.val h)
    by_cases h0 : w ∈ B0.1 <;> by_cases h1 : w ∈ B1.1
    · have hsub : ({Tx, B0, B1} : Finset ↑(Triples M)) ⊆ ti (M := M) w := by
        intro T hT;rcases (show T = Tx ∨ T = B0 ∨ T = B1 by simpa using hT) with rfl | rfl | rfl <;>
          exact mem_filter.mpr ⟨mem_attach _ _, by assumption⟩
      have := card_le_card hsub;rw [card_insert_of_notMem (by simp [hT0,hT1]), card_pair h01] at this
      simp [b2n,h0,h1];exact this
    · have hsub : ({Tx, B0} : Finset ↑(Triples M)) ⊆ ti (M := M) w := by
        intro T hT;rcases (show T = Tx ∨ T = B0 by simpa using hT) with rfl | rfl <;>
          exact mem_filter.mpr ⟨mem_attach _ _, by assumption⟩
      have := card_le_card hsub;rw [card_pair hT0] at this;simp [b2n,h0,h1];exact this
    · have hsub : ({Tx, B1} : Finset ↑(Triples M)) ⊆ ti (M := M) w := by
        intro T hT;rcases (show T = Tx ∨ T = B1 by simpa using hT) with rfl | rfl <;>
          exact mem_filter.mpr ⟨mem_attach _ _, by assumption⟩
      have := card_le_card hsub;rw [card_pair hT1] at this;simp [b2n,h0,h1];exact this
    · have htx1 : 1 ≤ (ti (M := M) w).card := Finset.one_le_card.mpr ⟨Tx, mem_filter.mpr ⟨mem_attach _ _, hwTx⟩⟩
      simp only [b2n,h0,h1,decide_false,↓reduceIte,Nat.add_zero];exact htx1
  have hvW_of : ∀ (w : V) (tdw qdw buPop ew_w ba pw rw : Nat),
      w ∈ W → ba ≤ 1 → (ba = 1 → 1 + pw ≤ ac A w) → pw ≤ ac A w →
      tdw ≤ td M w → qdw ≤ quadDegree L w → buPop + pw ≤ (used c A w).card →
      ew_w = (nb E w ∩ W).card → pw = (pzA w).card →
      ew_w ≤ rw → rw ≤ rdeg M A w → (0 < pw → rw = rdeg M A w) →
      pw ≤ mp0 tdw qdw ew_w ba ∧ vW tdw qdw buPop ew_w ba pw rw = true := by
    intro w tdw qdw buPop ew_w ba pw rw hwW hba1 hba_ac hpw_ac htdw hqdw hbu hew_eq hpw_eq hrlo hrle hrpos
    have hdb := QuadCore.vertexBudget hM w
    rw [← pd_eq_pairDegree] at hdb
    have htd_L := td_le_largeDegree hM w
    have hpd9 := pd_le_nine hM w
    have hsp := residual_split hA w
    have huc := used_card hc hA w
    have hpartw := hnbE_part w hwW
    have hp := hpz_props w hwW
    have hr6w := hr6 A hA hmin w
    have hba_p : ba + pw ≤ ac A w := by
      rcases (show ba = 0 ∨ ba = 1 by omega) with rfl | rfl
      · omega
      · exact hba_ac rfl
    have hpdCap : pd M w ≤ if rw == 6 || 0 < pw then 8 else 9 := by
      by_cases hp0' : 0 < pw
      · have := (hp.1 (hpw_eq ▸ hp0')).2;simp [hp0'];exact this
      · by_cases hr6' : rw = 6
        · have hrw6 : rdeg M A w = 6 := by have hr6'' := hr6 A hA hmin w; clear * - hr6' hrle hr6''; omega
          have hac2 : ac A w ≤ 2 := by
            by_contra hgt
            have : ac A w = 3 := by omega
            exact hno63 A hA hmin w hrw6 this
          simp [hr6']; clear * - hsp hrw6 hac2; omega
        · simp [hp0',hr6'];exact hpd9
    have hmpz : pw ≤ mp0 tdw qdw ew_w ba := by
      by_cases hp0' : pw = 0
      · omega
      · have hpos' : 0 < (pzA w).card := by omega
        obtain ⟨hr5, hpd8⟩ := hp.1 hpos'
        have hpw4 : pw ≤ 4 := by
          have : (pzA w).card ≤ (used c A w ∩ F0).card := by
            have hsub : (pzA w).image Prod.snd ⊆ used c A w ∩ F0 := by
              intro col hcol;obtain ⟨p, hp', rfl⟩ := mem_image.mp hcol
              exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp').1, (mem_filter.mp hp').2.2.1, rfl⟩),
                (mem_filter.mp hp').2.1⟩
            have hinj : Set.InjOn Prod.snd (pzA w : Set Entry) := by
              intro p hp' q hq' heq
              have hp'' := Finset.mem_coe.mp hp';have hq'' := Finset.mem_coe.mp hq'
              by_contra hne
              exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp'').1 q (mem_filter.mp hq'').1 hne).2 heq)
                (mem_filter.mp hp'').2.2.1 (mem_filter.mp hq'').2.2.1
            rw [← card_image_of_injOn hinj];exact card_le_card hsub
          exact (hpw_eq ▸ this).trans ((card_le_card inter_subset_right).trans hF0_4.le)
        have hnb6 := hp.2.1
        clear * - hdb htd_L hpd9 hsp hpartw hba_p htdw hqdw hew_eq hpw_eq hrlo hrle hr5 hpd8 hpw4 hnb6
        unfold mp0
        have h1 : 2 * tdw + qdw ≤ 11 := by omega
        have h2 : ew_w + ba ≤ min 9 (11 - 2 * tdw - qdw) := by omega
        have h3 : 5 + ba ≤ min 8 (min 9 (11 - 2 * tdw - qdw)) := by omega
        have h4 : 5 - ew_w ≤ 6 := by omega
        have hcond : (11 < 2 * tdw + qdw || min 9 (11 - 2 * tdw - qdw) < ew_w + ba ||
            min 8 (min 9 (11 - 2 * tdw - qdw)) < 5 + ba || 6 < 5 - ew_w) = false := by
          simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
          exact ⟨⟨⟨Nat.not_lt.mpr h1, Nat.not_lt.mpr h2⟩, Nat.not_lt.mpr h3⟩, Nat.not_lt.mpr h4⟩
        rw [if_neg (by rw [hcond]; decide)]
        omega
    refine ⟨hmpz, ?_⟩
    have hu7 : (used c A w).card ≤ 7 := (card_le_univ _).trans (by simp)
    have hnb6 := hp.2.1
    clear * - hdb htd_L hpd9 hsp huc hpartw hba_p hpdCap htdw hqdw hbu hew_eq hpw_eq hrlo hrle hu7 hnb6
    unfold vW
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    set cap := min 9 (11 - 2 * tdw - qdw)
    set pdCap := if rw == 6 || 0 < pw then 8 else 9
    have hpd_cap : pd M w ≤ cap := by omega
    have hpd_min : pd M w ≤ min cap pdCap := Nat.le_min.mpr ⟨hpd_cap, hpdCap⟩
    have h1 : rw + ba + pw ≤ min cap pdCap := by clear * - hsp hrle hba_p hpd_min; omega
    have h2 : rw - ew_w + pw ≤ 6 := by clear * - hpartw hew_eq hpw_eq hrle hnb6; omega
    have hma : ac A w ≤ min pdCap cap - rw := by clear * - hsp hrle hpd_cap hpdCap; omega
    have h3 : buPop + pw ≤ min 7 ((11 - rw - qdw + (min pdCap cap - rw)) / 2) := by
      clear * - hdb htd_L hsp huc htdw hqdw hbu hrle hu7 hma; omega
    have h4 : rw + qdw + buPop + tdw + pw ≤ 11 := by
      clear * - hdb htd_L hsp huc htdw hqdw hbu hrle; omega
    exact ⟨⟨⟨⟨hrlo, h1⟩, h2⟩, h3⟩, h4⟩
  let Y5 : B := Y.filter fun y => ∃ f ∈ F0, ∃ y' ∈ Y, (({y, y'} : B), f) ∈ A
  have hY5_ne1 : Y5.card ≠ 1 := by
    intro h1
    obtain ⟨y, hy⟩ := card_eq_one.mp h1
    have hyin : y ∈ Y5 := (by rw [hy];exact mem_singleton_self y)
    obtain ⟨hyY, f, hfF0, y', hy'Y, hp⟩ := mem_filter.mp hyin
    have hyy' : y ≠ y' := mem_pair_ne (hA.1 _ hp).1
    have hy'in : y' ∈ Y5 := mem_filter.mpr ⟨hy'Y, f, hfF0, y, hyY, by rw [Finset.pair_comm];exact hp⟩
    have : y' = y := mem_singleton.mp (hy ▸ hy'in)
    exact hyy' this.symm
  by_cases hge3 : 3 ≤ Y5.card
  · exact bny3 hL hM hc hr6 hno63 hA hmin hrx hacx hux3
      hw01 hw02 hw03 hw04 hw12 hw13 hw14 hw23 hw24 hw34 hw0x hw1x hw2x hw3x hw4x hWeq hp0 hp1
      (by simpa only [Y5, F0, hux_eq] using hge3)
  obtain ⟨f1, f2, f3, f4, hne12, hne13, hne14, hne23, hne24, hne34, hF0_vals⟩ :
      ∃ f1 f2 f3 f4 : I, f1 ≠ f2 ∧ f1 ≠ f3 ∧ f1 ≠ f4 ∧ f2 ≠ f3 ∧ f2 ≠ f4 ∧ f3 ≠ f4 ∧ F0 = {f1, f2, f3, f4} := by
    obtain ⟨f1, s1, hf1, hs1, hc1⟩ := card_eq_succ.mp hF0_4
    obtain ⟨f2, s2, hf2, hs2, hc2⟩ := card_eq_succ.mp hc1
    obtain ⟨f3, f4, hf34, hs3⟩ := card_eq_two.mp hc2
    rw [← hs2,hs3] at hf1 hs1;rw [hs3] at hf2
    refine ⟨f1, f2, f3, f4, ?_, ?_, ?_, ?_, ?_, hf34, hs1.symm⟩
    · rintro rfl;exact hf1 (by simp)
    · rintro rfl;exact hf1 (by simp)
    · rintro rfl;exact hf1 (by simp)
    · rintro rfl;exact hf2 (by simp)
    · rintro rfl;exact hf2 (by simp)
  have hmemF : ∀ f, f ∈ ({f1, f2, f3, f4} : Finset I) → f ∈ F0 := fun f hf => hF0_vals.symm ▸ hf
  have hbu_w0 : 1 + b2n (bit m1 0) + p0 ≤ (used c A w0).card := by
    have hdisj : Disjoint (used c A w0 ∩ U0) (used c A w0 ∩ F0) := by
      rw [disjoint_left];intro col h1 h2;exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hsub : (used c A w0 ∩ U0) ∪ (used c A w0 ∩ F0) ⊆ used c A w0 := union_subset inter_subset_left inter_subset_left
    have h1 : 1 + b2n (bit m1 0) ≤ (used c A w0 ∩ U0).card := by
      rw [hm1_bits.2.1]
      have hi0_in : i0 ∈ used c A w0 ∩ U0 := mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp0, by simp, rfl⟩), by simp [U0]⟩
      by_cases h : w0 ∈ B1.1
      · have hi1_in : i1 ∈ used c A w0 ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B1, h, hB1c⟩), by simp [U0]⟩
        have := card_le_card (insert_subset hi0_in (singleton_subset_iff.mpr hi1_in))
        rw [card_pair hi01] at this;simp [b2n,h];exact this
      · simp only [b2n,h,decide_false,Nat.add_zero];exact card_pos.mpr ⟨i0, hi0_in⟩
    have h2 : p0 ≤ (used c A w0 ∩ F0).card := by
      have hinj : Set.InjOn Prod.snd (pzA w0 : Set Entry) := fun p hp q hq heq => by
        have hp' := Finset.mem_coe.mp hp;have hq' := Finset.mem_coe.mp hq
        by_contra hne;exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).2 heq)
          (mem_filter.mp hp').2.2.1 (mem_filter.mp hq').2.2.1
      change (pzA w0).card ≤ _;rw [← card_image_of_injOn hinj]
      exact card_le_card fun col hcol => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol
        exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩),
          (mem_filter.mp hp).2.1⟩
    have := card_le_card hsub;rw [card_union_of_disjoint hdisj] at this; clear * - this h1 h2; omega
  have hbu_w1 : 1 + b2n (bit m0 1) + p1 ≤ (used c A w1).card := by
    have hdisj : Disjoint (used c A w1 ∩ U0) (used c A w1 ∩ F0) := by
      rw [disjoint_left];intro col h1 h2;exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hsub : (used c A w1 ∩ U0) ∪ (used c A w1 ∩ F0) ⊆ used c A w1 := union_subset inter_subset_left inter_subset_left
    have h1 : 1 + b2n (bit m0 1) ≤ (used c A w1 ∩ U0).card := by
      rw [hm0_bits.2.2.1]
      have hi1_in : i1 ∈ used c A w1 ∩ U0 := mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩), by simp [U0]⟩
      by_cases h : w1 ∈ B0.1
      · have hi0_in : i0 ∈ used c A w1 ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, h, hB0c⟩), by simp [U0]⟩
        have := card_le_card (insert_subset hi1_in (singleton_subset_iff.mpr hi0_in))
        rw [card_pair hi01.symm] at this;simp [b2n,h];exact this
      · simp only [b2n,h,decide_false,Nat.add_zero];exact card_pos.mpr ⟨i1, hi1_in⟩
    have h2 : p1 ≤ (used c A w1 ∩ F0).card := by
      have hinj : Set.InjOn Prod.snd (pzA w1 : Set Entry) := fun p hp q hq heq => by
        have hp' := Finset.mem_coe.mp hp;have hq' := Finset.mem_coe.mp hq
        by_contra hne;exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).2 heq)
          (mem_filter.mp hp').2.2.1 (mem_filter.mp hq').2.2.1
      change (pzA w1).card ≤ _;rw [← card_image_of_injOn hinj]
      exact card_le_card fun col hcol => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol
        exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩),
          (mem_filter.mp hp).2.1⟩
    have := card_le_card hsub;rw [card_union_of_disjoint hdisj] at this; clear * - this h1 h2; omega
  have hbu_w234 : ∀ w ∈ ({w2, w3, w4} : B),
      1 + b2n (decide (w ∈ B0.1)) + b2n (decide (w ∈ B1.1)) + (pzA w).card ≤ (used c A w).card := by
    intro w hw
    have hdisj : Disjoint (used c A w ∩ U0) (used c A w ∩ F0) := by
      rw [disjoint_left];intro col h1 h2;exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hsub : (used c A w ∩ U0) ∪ (used c A w ∩ F0) ⊆ used c A w := union_subset inter_subset_left inter_subset_left
    have hwTx : w ∈ Tx.1 := by rw [hTx_eq];rcases (show w = w2 ∨ w = w3 ∨ w = w4 by simpa using hw) with rfl | rfl | rfl <;> simp
    have hi2_in : i2 ∈ used c A w ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨Tx, hwTx, hTxc⟩), by simp [U0]⟩
    have h1 : 1 + b2n (decide (w ∈ B0.1)) + b2n (decide (w ∈ B1.1)) ≤ (used c A w ∩ U0).card := by
      by_cases h0 : w ∈ B0.1 <;> by_cases h1 : w ∈ B1.1
      · have hi0_in : i0 ∈ used c A w ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, h0, hB0c⟩), by simp [U0]⟩
        have hi1_in : i1 ∈ used c A w ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B1, h1, hB1c⟩), by simp [U0]⟩
        have := card_le_card (insert_subset hi0_in (insert_subset hi1_in (singleton_subset_iff.mpr hi2_in)))
        rw [card_insert_of_notMem (by simp [hi01,hi02]), card_pair hi12] at this;simp [b2n,h0,h1];exact this
      · have hi0_in : i0 ∈ used c A w ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, h0, hB0c⟩), by simp [U0]⟩
        have := card_le_card (insert_subset hi0_in (singleton_subset_iff.mpr hi2_in))
        rw [card_pair hi02] at this;simp [b2n,h0,h1];exact this
      · have hi1_in : i1 ∈ used c A w ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B1, h1, hB1c⟩), by simp [U0]⟩
        have := card_le_card (insert_subset hi1_in (singleton_subset_iff.mpr hi2_in))
        rw [card_pair hi12] at this;simp [b2n,h0,h1];exact this
      · simp only [b2n,h0,h1,decide_false,Nat.add_zero];exact card_pos.mpr ⟨i2, hi2_in⟩
    have h2 : (pzA w).card ≤ (used c A w ∩ F0).card := by
      have hinj : Set.InjOn Prod.snd (pzA w : Set Entry) := fun p hp q hq heq => by
        have hp' := Finset.mem_coe.mp hp;have hq' := Finset.mem_coe.mp hq
        by_contra hne;exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).2 heq)
          (mem_filter.mp hp').2.2.1 (mem_filter.mp hq').2.2.1
      rw [← card_image_of_injOn hinj]
      exact card_le_card fun col hcol => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol
        exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩),
          (mem_filter.mp hp).2.1⟩
    have := card_le_card hsub;rw [card_union_of_disjoint hdisj] at this; clear * - this h1 h2; omega
  let AF0Y : Assign := A.filter fun p => p.2 ∈ F0 ∧ (p.1 ∩ Y).card = 1
  have hAF0Y_partW : AF0Y.card = p0 + p1 + p2 + p3 + p4 := by
    have hdisjW : (W : Set V).PairwiseDisjoint pzA := by
      intro u hu v hv huv;change Disjoint _ _;rw [disjoint_left];intro p hpu hpv
      obtain ⟨y, hy⟩ := card_eq_one.mp (mem_filter.mp hpu).2.2.2
      obtain ⟨hyp, hyY⟩ := mem_inter.mp ((by rw [hy];exact mem_singleton_self y))
      have h2 := pair2 (hA.1 p (mem_filter.mp hpu).1).1
      have huy : u ≠ y := fun h => disjoint_left.mp hdisjYW (h ▸ hyY) hu
      have hvy : v ≠ y := fun h => disjoint_left.mp hdisjYW (h ▸ hyY) hv
      have hsub : ({u, v, y} : B) ⊆ p.1 := fun z hz => by
        rcases (show z = u ∨ z = v ∨ z = y by simpa using hz) with rfl | rfl | rfl
        · exact (mem_filter.mp hpu).2.2.1
        · exact (mem_filter.mp hpv).2.2.1
        · exact hyp
      have h3 : ({u, v, y} : B).card = 3 := by rw [card_insert_of_notMem (by simp [huv,huy]), card_pair hvy]
      have := card_le_card hsub; clear * - this h3 h2; omega
    have hu : W.biUnion pzA = AF0Y := by
      ext p;simp only [mem_biUnion,pzA,AF0Y,mem_filter]
      constructor
      · rintro ⟨w, _, hpA, hfF0, _, hc1⟩;exact ⟨hpA, hfF0, hc1⟩
      · rintro ⟨hpA, hfF0, hc1⟩
        obtain ⟨y, hy⟩ := card_eq_one.mp hc1
        obtain ⟨hyp, hyY⟩ := mem_inter.mp ((by rw [hy];exact mem_singleton_self y))
        obtain ⟨z, hzy, hpz⟩ := ends (pair2 (hA.1 p hpA).1) hyp
        have hfx : p.2 ∉ used c A x := by rw [hux_eq];exact (mem_sdiff.mp hfF0).2
        have hzx : z ≠ x := fun h => hfx (mem_union_right _ (mem_pc.mpr ⟨p, hpA, by simp [hpz,h], rfl⟩))
        have hzY : z ∉ Y := fun hzY => by
          have : z ∈ p.1 ∩ Y := mem_inter.mpr ⟨by simp [hpz], hzY⟩
          have : z = y := mem_singleton.mp (hy ▸ this)
          exact hzy this
        have hzW : z ∈ W := by
          rcases mem_insert.mp ((by rw [hpart];exact mem_univ z)) with rfl | hYW
          · exact (hzx rfl).elim
          · rcases mem_union.mp hYW with hY | hW
            · exact (hzY hY).elim
            · exact hW
        exact ⟨z, hzW, hpA, hfF0, by simp [hpz], hc1⟩
    rw [← hu,card_biUnion hdisjW]
    simp only [W,sum_insert (show w0 ∉ ({w1,w2,w3,w4} : B) by simp [hw01,hw02,hw03,hw04]),
      sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12,hw13,hw14]),
      sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23,hw24]),
      sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]
    clear * -; omega
  have hsumP_F : (A.filter fun p => p.2 = f1 ∧ (p.1 ∩ Y).card = 1).card +
      (A.filter fun p => p.2 = f2 ∧ (p.1 ∩ Y).card = 1).card +
      (A.filter fun p => p.2 = f3 ∧ (p.1 ∩ Y).card = 1).card +
      (A.filter fun p => p.2 = f4 ∧ (p.1 ∩ Y).card = 1).card = p0 + p1 + p2 + p3 + p4 := by
    rw [← hAF0Y_partW]
    have hgrp := sum_group_colors AF0Y F0 Prod.snd (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at hgrp
    rw [filter_true_of_mem (fun p hp => (mem_filter.mp hp).2.1)] at hgrp
    rw [← hgrp,hF0_vals]
    have hfeq : ∀ f ∈ F0, (AF0Y.filter fun p => p.2 = f) = A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1 := by
      intro f hf;ext p;simp only [AF0Y,mem_filter];constructor
      · rintro ⟨⟨hpA, _, hc1⟩, rfl⟩;exact ⟨hpA, rfl, hc1⟩
      · rintro ⟨hpA, rfl, hc1⟩;exact ⟨⟨hpA, hf, hc1⟩, rfl⟩
    rw [sum_insert (by simp [hne12,hne13,hne14]), sum_insert (by simp [hne23,hne24]), sum_pair hne34,
        hfeq f1 (hmemF f1 (by simp)), hfeq f2 (hmemF f2 (by simp)),
        hfeq f3 (hmemF f3 (by simp)), hfeq f4 (hmemF f4 (by simp))]
    omega
  have hB_t : ∀ (T : ↑(Triples M)), x ∉ T.1 → T.1.card - (T.1 ∩ W).card = (T.1 ∩ Y).card := by
    intro T hxT
    have heq : T.1 = (T.1 ∩ Y) ∪ (T.1 ∩ W) := by
      ext v;simp only [mem_union,mem_inter]
      constructor
      · intro hv
        rcases mem_insert.mp ((by rw [hpart];exact mem_univ v)) with rfl | hYW
        · exact (hxT hv).elim
        · rcases mem_union.mp hYW with hY | hW
          · exact Or.inl ⟨hv, hY⟩
          · exact Or.inr ⟨hv, hW⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hcT := congrArg Finset.card heq
    rw [card_union_of_disjoint (hdisjYW.mono inter_subset_right inter_subset_right)] at hcT; clear * - hcT; omega
  have hsum_WY : ∑ w ∈ W, (nb E w ∩ Y).card = ∑ y ∈ Y, (nb E y ∩ W).card := by
    calc ∑ w ∈ W, (nb E w ∩ Y).card
        = ∑ w ∈ W, ∑ y ∈ Y, if ({w, y} : B) ∈ E then 1 else 0 := by
          refine sum_congr rfl fun w _ => ?_
          have : (Y.filter fun y => ({w, y} : B) ∈ E) = nb E w ∩ Y := by ext y;simp [mem_nb,and_comm]
          rw [← sum_filter,this,card_eq_sum_ones]
      _ = ∑ y ∈ Y, ∑ w ∈ W, if ({w, y} : B) ∈ E then 1 else 0 := sum_comm
      _ = ∑ y ∈ Y, (nb E y ∩ W).card := by
          refine sum_congr rfl fun y _ => ?_
          have : (W.filter fun w => ({w, y} : B) ∈ E) = nb E y ∩ W := by ext w;simp [mem_nb,Finset.pair_comm,and_comm]
          rw [← sum_filter,this,card_eq_sum_ones]
  have hW_nw_sum : (nb E w0 ∩ Y).card + (nb E w1 ∩ Y).card + (nb E w2 ∩ Y).card +
      (nb E w3 ∩ Y).card + (nb E w4 ∩ Y).card = ∑ w ∈ W, (nb E w ∩ Y).card := by
    simp only [W,sum_insert (show w0 ∉ ({w1,w2,w3,w4} : B) by simp [hw01,hw02,hw03,hw04]),
      sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12,hw13,hw14]),
      sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23,hw24]),
      sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton];ac_rfl
  let RF0 : Finset ↑(Triples M) := (Triples M).attach.filter fun T => c T ∈ F0
  have hRF0_card : RF0.card = ∑ f ∈ F0, csz c f := by
    have h1 := sum_group_colors (Triples M).attach F0 c (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at h1;exact h1.symm
  have hR_sum_F : csz c f1 + csz c f2 + csz c f3 + csz c f4 = RF0.card := by
    rw [hRF0_card,hF0_vals,sum_insert (by simp [hne12,hne13,hne14]),
        sum_insert (by simp [hne23,hne24]), sum_pair hne34]; clear * -; omega
  have hR_lo : 4 ≤ RF0.card := by
    have h1 := hpos f1;have h2 := hpos f2;have h3 := hpos f3;have h4 := hpos f4; clear * - hR_sum_F h1 h2 h3 h4; omega
  have htdF_sum : 3 * RF0.card ≤ (∑ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card) +
      (∑ w ∈ W, (RF0.filter fun T => w ∈ T.1).card) := by
    have h1 : ∑ T ∈ RF0, T.1.card = ∑ v : V, (RF0.filter fun T => v ∈ T.1).card := by
      have hi := sum_inter_incidence RF0 Subtype.val (univ : B)
      simpa only [inter_univ] using hi
    have hx0 : (RF0.filter fun T => x ∈ T.1).card = 0 := by
      rw [card_eq_zero,filter_eq_empty_iff];intro T hT hxT
      exact (mem_sdiff.mp (mem_filter.mp hT).2).2 (hux_eq ▸ mem_union_left _ (mem_tc.mpr ⟨T, hxT, rfl⟩))
    have hsplit : ∑ v : V, (RF0.filter fun T => v ∈ T.1).card =
        (∑ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card) + (∑ w ∈ W, (RF0.filter fun T => w ∈ T.1).card) := by
      rw [← hpart,sum_insert (by simp [hxY,hxW]), sum_union hdisjYW, hx0, zero_add]
    have h3 : 3 * RF0.card ≤ ∑ T ∈ RF0, T.1.card := by
      calc 3 * RF0.card = ∑ _T ∈ RF0, 3 := by rw [sum_const,smul_eq_mul,mul_comm]
        _ ≤ ∑ T ∈ RF0, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
    omega
  have htdF_w_le : ∀ (w : V) (tdw qdw u0w pw rw : Nat),
      w ∈ W → tdw ≤ ((Triples M).attach.filter fun T => c T ∈ U0 ∧ w ∈ T.1).card →
      qdw ≤ quadDegree L w → u0w ≤ (used c A w ∩ U0).card →
      pw = (pzA w).card → rw ≤ rdeg M A w →
      (RF0.filter fun T => w ∈ T.1).card ≤ min (4 - pw) ((11 - rw - qdw - u0w - tdw - pw) / 2) := by
    intro w tdw qdw u0w pw rw hwW htdw hqdw hu0w hpw_eq hrw
    let tF := (RF0.filter fun T => w ∈ T.1).card
    have hdb := QuadCore.vertexBudget hM w;rw [← pd_eq_pairDegree] at hdb
    have htd_L := td_le_largeDegree hM w
    have hsp := residual_split hA w
    have huc := used_card hc hA w
    have htd_ge : tdw + tF ≤ td M w := by
      let T_U := (Triples M).attach.filter fun T => c T ∈ U0 ∧ w ∈ T.1
      let T_F := RF0.filter fun T => w ∈ T.1
      have hdisj : Disjoint T_U T_F := by
        rw [disjoint_left];intro T h1 h2
        exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h2).1).2).2 (mem_filter.mp h1).2.1
      have hsub : T_U ∪ T_F ⊆ ti (M := M) w := by
        intro T hT;rcases mem_union.mp hT with h1 | h2
        · exact mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp h1).2.2⟩
        · exact mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp h2).2⟩
      have := card_le_card hsub;rw [card_union_of_disjoint hdisj,ti_card w] at this
      exact le_trans (Nat.add_le_add_right htdw tF) this
    have hF0_ge : tF + pw ≤ (used c A w ∩ F0).card := by
      let cTF : Finset I := (RF0.filter fun T => w ∈ T.1).image c
      let cAF : Finset I := (pzA w).image Prod.snd
      have hcTF : cTF.card = tF := card_image_of_injOn fun T hT U hU heq => by
        by_contra hne
        exact hc T U hne ⟨w, mem_inter.mpr ⟨(mem_filter.mp hT).2, (mem_filter.mp hU).2⟩⟩ heq
      have hcAF : cAF.card = pw := by
        rw [hpw_eq];exact card_image_of_injOn fun p hp q hq heq => by
          by_contra hne;exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).2 heq)
            (mem_filter.mp hp).2.2.1 (mem_filter.mp hq).2.2.1
      have hdisj : Disjoint cTF cAF := by
        rw [disjoint_left];intro col h1 h2
        obtain ⟨T, hT, rfl⟩ := mem_image.mp h1
        obtain ⟨p, hp, hpc⟩ := mem_image.mp h2
        exact disjoint_left.mp ((hA.1 p (mem_filter.mp hp).1).2 T hpc.symm)
          (mem_filter.mp hT).2 (mem_filter.mp hp).2.2.1
      have hsub : cTF ∪ cAF ⊆ used c A w ∩ F0 := by
        intro col hcol;rcases mem_union.mp hcol with h1 | h2
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp h1
          exact mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨T, (mem_filter.mp hT).2, rfl⟩),
            (mem_filter.mp (mem_filter.mp hT).1).2⟩
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
          exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩),
            (mem_filter.mp hp).2.1⟩
      have := card_le_card hsub;rw [card_union_of_disjoint hdisj,hcTF,hcAF] at this; clear * - this; omega
    have hF0_le4 : (used c A w ∩ F0).card ≤ 4 := (card_le_card inter_subset_right).trans (le_of_eq hF0_4)
    have hdisjUF : Disjoint (used c A w ∩ U0) (used c A w ∩ F0) := by
      rw [disjoint_left];intro col h1 h2;exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hu_ge : u0w + tF + pw ≤ (used c A w).card := by
      have := card_le_card (union_subset inter_subset_left inter_subset_left :
        (used c A w ∩ U0) ∪ (used c A w ∩ F0) ⊆ used c A w)
      rw [card_union_of_disjoint hdisjUF] at this; clear * - this hu0w hF0_ge; omega
    change tF ≤ min (4 - pw) ((11 - rw - qdw - u0w - tdw - pw) / 2)
    clear * - hdb htd_L hsp huc htd_ge hu_ge hF0_ge hF0_le4 hqdw hrw
    omega
  have htdU_0 : b2n (bit m1 0) ≤ ((Triples M).attach.filter fun T => c T ∈ U0 ∧ w0 ∈ T.1).card := by
    rw [hm1_bits.2.1];by_cases h : w0 ∈ B1.1
    · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B1, mem_filter.mpr ⟨mem_attach _ _, by rw [hB1c];simp [U0], h⟩⟩
    · simp only [b2n,h,decide_false,↓reduceIte];exact Nat.zero_le _
  have htdU_1 : b2n (bit m0 1) ≤ ((Triples M).attach.filter fun T => c T ∈ U0 ∧ w1 ∈ T.1).card := by
    rw [hm0_bits.2.2.1];by_cases h : w1 ∈ B0.1
    · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B0, mem_filter.mpr ⟨mem_attach _ _, by rw [hB0c];simp [U0], h⟩⟩
    · simp only [b2n,h,decide_false,↓reduceIte];exact Nat.zero_le _
  have htdU_234 : ∀ w ∈ ({w2, w3, w4} : B),
      1 + b2n (decide (w ∈ B0.1)) + b2n (decide (w ∈ B1.1)) ≤
        ((Triples M).attach.filter fun T => c T ∈ U0 ∧ w ∈ T.1).card := by
    intro w hw
    have hwTx : w ∈ Tx.1 := by rw [hTx_eq];rcases (show w = w2 ∨ w = w3 ∨ w = w4 by simpa using hw) with rfl | rfl | rfl <;> simp
    have hT0 : Tx ≠ B0 := fun h => hB0_ne_Tx (congrArg Subtype.val h.symm)
    have hT1 : Tx ≠ B1 := fun h => hB1_ne_Tx (congrArg Subtype.val h.symm)
    have h01 : B0 ≠ B1 := fun h => hB0_ne_B1 (congrArg Subtype.val h)
    by_cases h0 : w ∈ B0.1 <;> by_cases h1 : w ∈ B1.1
    · have hsub : ({Tx, B0, B1} : Finset ↑(Triples M)) ⊆ (Triples M).attach.filter fun T => c T ∈ U0 ∧ w ∈ T.1 := by
        intro T hT;rcases (show T = Tx ∨ T = B0 ∨ T = B1 by simpa using hT) with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_attach _ _, by rw [hTxc];simp [U0], hwTx⟩
        · exact mem_filter.mpr ⟨mem_attach _ _, by rw [hB0c];simp [U0], h0⟩
        · exact mem_filter.mpr ⟨mem_attach _ _, by rw [hB1c];simp [U0], h1⟩
      have := card_le_card hsub;rw [card_insert_of_notMem (by simp [hT0,hT1]), card_pair h01] at this
      simp only [b2n,h0,h1,decide_true,↓reduceIte];exact this
    · have hsub : ({Tx, B0} : Finset ↑(Triples M)) ⊆ (Triples M).attach.filter fun T => c T ∈ U0 ∧ w ∈ T.1 := by
        intro T hT;rcases (show T = Tx ∨ T = B0 by simpa using hT) with rfl | rfl
        · exact mem_filter.mpr ⟨mem_attach _ _, by rw [hTxc];simp [U0], hwTx⟩
        · exact mem_filter.mpr ⟨mem_attach _ _, by rw [hB0c];simp [U0], h0⟩
      have := card_le_card hsub;rw [card_pair hT0] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero];exact this
    · have hsub : ({Tx, B1} : Finset ↑(Triples M)) ⊆ (Triples M).attach.filter fun T => c T ∈ U0 ∧ w ∈ T.1 := by
        intro T hT;rcases (show T = Tx ∨ T = B1 by simpa using hT) with rfl | rfl
        · exact mem_filter.mpr ⟨mem_attach _ _, by rw [hTxc];simp [U0], hwTx⟩
        · exact mem_filter.mpr ⟨mem_attach _ _, by rw [hB1c];simp [U0], h1⟩
      have := card_le_card hsub;rw [card_pair hT1] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero];exact this
    · have htx1 : 1 ≤ ((Triples M).attach.filter fun T => c T ∈ U0 ∧ w ∈ T.1).card :=
        Finset.one_le_card.mpr ⟨Tx, mem_filter.mpr ⟨mem_attach _ _, by rw [hTxc];simp [U0], hwTx⟩⟩
      simp only [b2n,h0,h1,decide_false,↓reduceIte,Nat.add_zero];exact htx1
  rcases (show Y5.card = 2 ∨ Y5.card = 0 by clear * - hge3 hY5_ne1; omega) with hY5_2 | hY5_0
  ·
    obtain ⟨ya, yb, hyab, hY5_eq⟩ := card_eq_two.mp hY5_2
    have hya5 : ya ∈ Y5 := by rw [hY5_eq];exact mem_insert_self _ _
    have hyb5 : yb ∈ Y5 := by rw [hY5_eq];exact mem_insert_of_mem (mem_singleton_self _)
    have hY5_sub : Y5 ⊆ Y := filter_subset _ _
    have hyap : rdeg M A ya = 5 ∧ pd M ya ≤ 8 ∧ used c A ya = F0 ∧ 2 ≤ ac A ya ∧ 7 ≤ pd M ya := by
      obtain ⟨hyY, f, hfF0, y', hy'Y, hp⟩ := mem_filter.mp hya5
      simpa only [F0, hux_eq] using b14_y5_props hM hc hr6 hno63 hA hmin hrx hux3 (mem_nb.mp hy'Y) (mem_nb.mp hyY)
        (by rw [Finset.pair_comm];exact hp) (by rw [hux_eq];exact (mem_sdiff.mp hfF0).2)
    have hybp : rdeg M A yb = 5 ∧ pd M yb ≤ 8 ∧ used c A yb = F0 ∧ 2 ≤ ac A yb ∧ 7 ≤ pd M yb := by
      obtain ⟨hyY, f, hfF0, y', hy'Y, hp⟩ := mem_filter.mp hyb5
      simpa only [F0, hux_eq] using b14_y5_props hM hc hr6 hno63 hA hmin hrx hux3 (mem_nb.mp hy'Y) (mem_nb.mp hyY)
        (by rw [Finset.pair_comm];exact hp) (by rw [hux_eq];exact (mem_sdiff.mp hfF0).2)
    have hw0p := bw01 hM hc hA hmin hrx hux3 hp0 (mem_nb.mp (hY5_sub hya5)) hyap.1 (hF0_eq ▸ hyap.2.2.1)
    have hw1p := bw01 hM hc hA hmin hrx hux3 hp1 (mem_nb.mp (hY5_sub hya5)) hyap.1 (hF0_eq ▸ hyap.2.2.1)
    have hw0pb := bw01 hM hc hA hmin hrx hux3 hp0 (mem_nb.mp (hY5_sub hyb5)) hybp.1 (hF0_eq ▸ hybp.2.2.1)
    have hw1pb := bw01 hM hc hA hmin hrx hux3 hp1 (mem_nb.mp (hY5_sub hyb5)) hybp.1 (hF0_eq ▸ hybp.2.2.1)
    let AY2 : Assign := A.filter fun p => p.2 ∈ F0 ∧ (p.1 ∩ Y).card = 2
    have hAY2_card : AY2.card = 1 := by
      obtain ⟨_, fab, hfab, y', hy'Y, hpab⟩ := mem_filter.mp hya5
      have hy'5 : y' ∈ Y5 := mem_filter.mpr ⟨hy'Y, fab, hfab, ya, hY5_sub hya5, by rw [Finset.pair_comm];exact hpab⟩
      have hy'eq : y' = yb := by
        rcases (show y' = ya ∨ y' = yb by simpa [hY5_eq] using hy'5) with rfl | rfl
        · exact (mem_pair_ne (hA.1 _ hpab).1 rfl).elim
        · rfl
      subst y'
      have hmem : ((({ya, yb} : B), fab) : Entry) ∈ AY2 := mem_filter.mpr ⟨hpab, hfab, by
        have hI : ({ya, yb} : B) ∩ Y = {ya, yb} := inter_eq_left.mpr (insert_subset (hY5_sub hya5) (singleton_subset_iff.mpr (hY5_sub hyb5)))
        rw [hI,card_pair hyab]⟩
      have hsub : AY2 ⊆ {((({ya, yb} : B), fab) : Entry)} := by
        intro p hp
        obtain ⟨hpA, hfF0, hc2⟩ := mem_filter.mp hp
        have hp2 := pair2 (hA.1 p hpA).1
        have hc2' : (p.1 ∩ Y).card = 2 := hc2
        have hpY : p.1 ⊆ Y := eq_of_subset_of_card_le inter_subset_left (by rw [hp2, hc2]) ▸ inter_subset_right
        obtain ⟨u, v, huv, hpuv⟩ := card_eq_two.mp hp2
        have huY : u ∈ Y := hpY ((by rw [hpuv];simp))
        have hvY : v ∈ Y := hpY ((by rw [hpuv];simp))
        have hu5 : u ∈ Y5 := mem_filter.mpr ⟨huY, p.2, hfF0, v, hvY, by
          have : (({u, v} : B), p.2) = p := Prod.ext hpuv.symm rfl;exact this ▸ hpA⟩
        have hv5 : v ∈ Y5 := mem_filter.mpr ⟨hvY, p.2, hfF0, u, huY, by
          have : (({v, u} : B), p.2) = p := Prod.ext (by rw [Finset.pair_comm,hpuv]) rfl;exact this ▸ hpA⟩
        have hp1_eq : p.1 = ({ya, yb} : B) := by
          rw [hpuv];rcases (show u = ya ∨ u = yb by simpa [hY5_eq] using hu5) with hu | hu <;>
            rcases (show v = ya ∨ v = yb by simpa [hY5_eq] using hv5) with hv | hv
          · exact (huv (hu.trans hv.symm)).elim
          · rw [hu,hv]
          · rw [hu,hv,Finset.pair_comm]
          · exact (huv (hu.trans hv.symm)).elim
        have hpeq : p = ((({ya, yb} : B), fab) : Entry) := by
          by_contra hne
          exact (hA.2 p hpA _ hpab hne).1 hp1_eq
        exact mem_singleton.mpr hpeq
      exact le_antisymm ((card_le_card hsub).trans (by simp)) (card_pos.mpr ⟨_, hmem⟩)
    have hp0_zero : p0 = 0 := by
      by_contra hne
      obtain ⟨hr5, hpd8⟩ := (hpz_props w0 (by simp [W])).1 (by clear * - hne; omega)
      have huc := used_card hc hA w0
      have hdb := d_bound hM w0
      have hsp := residual_split hA w0
      have hi0_in : i0 ∈ used c A w0 := mem_union_right _ (mem_pc.mpr ⟨_, hp0, by simp, rfl⟩)
      have hi0_notF0 : i0 ∉ F0 := fun h => (mem_sdiff.mp h).2 (by simp [U0])
      have hu5 : 5 ≤ (used c A w0).card := by
        have := card_le_card (insert_subset hi0_in (hF0_eq.symm ▸ hw0p.1))
        rw [card_insert_of_notMem hi0_notF0,hF0_4] at this;exact this
      clear * - hne hr5 hpd8 huc hdb hsp hu5;omega
    have hp1_zero : p1 = 0 := by
      by_contra hne
      obtain ⟨hr5, hpd8⟩ := (hpz_props w1 (by simp [W])).1 (by clear * - hne; omega)
      have huc := used_card hc hA w1
      have hdb := d_bound hM w1
      have hsp := residual_split hA w1
      have hi1_in : i1 ∈ used c A w1 := mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩)
      have hi1_notF0 : i1 ∉ F0 := fun h => (mem_sdiff.mp h).2 (by simp [U0])
      have hu5 : 5 ≤ (used c A w1).card := by
        have := card_le_card (insert_subset hi1_in (hF0_eq.symm ▸ hw1p.1))
        rw [card_insert_of_notMem hi1_notF0,hF0_4] at this;exact this
      clear * - hne hr5 hpd8 huc hdb hsp hu5;omega
    let r0 := max 4 (degW ew 0)
    let r1 := max 4 (degW ew 1)
    let r2 := if 0 < p2 then rdeg M A w2 else min (rdeg M A w2) (min 6 (degW ew 2 + 2))
    let r3 := if 0 < p3 then rdeg M A w3 else min (rdeg M A w3) (min 6 (degW ew 3 + 2))
    let r4 := if 0 < p4 then rdeg M A w4 else min (rdeg M A w4) (min 6 (degW ew 4 + 2))
    have hr0_le : r0 ≤ rdeg M A w0 := by
      have h1 := hnbE_part w0 (by simp [W]);rw [← he0_eq] at h1;have h2 := hw0p.2.1; clear * - h1 h2; dsimp only [r0]; omega
    have hr1_le : r1 ≤ rdeg M A w1 := by
      have h1 := hnbE_part w1 (by simp [W]);rw [← he1_eq] at h1;have h2 := hw1p.2.1; clear * - h1 h2; dsimp only [r1]; omega
    have hnw0_le4 : (nb E w0 ∩ Y).card ≤ 4 := by
      have hsub : nb E w0 ∩ Y ⊆ Y \ Y5 := fun y hy => by
        refine mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun hy5 => ?_⟩
        rcases (show y = ya ∨ y = yb by simpa [hY5_eq] using hy5) with rfl | rfl
        · exact hw0p.2.2.2.2 (mem_nb.mp (mem_inter.mp hy).1)
        · exact hw0pb.2.2.2.2 (mem_nb.mp (mem_inter.mp hy).1)
      have := card_le_card hsub;rw [card_sdiff_of_subset hY5_sub,hY6,hY5_2] at this;exact this
    have hnw1_le4 : (nb E w1 ∩ Y).card ≤ 4 := by
      have hsub : nb E w1 ∩ Y ⊆ Y \ Y5 := fun y hy => by
        refine mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun hy5 => ?_⟩
        rcases (show y = ya ∨ y = yb by simpa [hY5_eq] using hy5) with rfl | rfl
        · exact hw1p.2.2.2.2 (mem_nb.mp (mem_inter.mp hy).1)
        · exact hw1pb.2.2.2.2 (mem_nb.mp (mem_inter.mp hy).1)
      have := card_le_card hsub;rw [card_sdiff_of_subset hY5_sub,hY6,hY5_2] at this;exact this
    have huw0_ge : (1 + b2n (bit m1 0)) + 4 ≤ (used c A w0).card := by
      have hdisj : Disjoint (used c A w0 ∩ U0) F0 := by
        rw [disjoint_left];intro col h1 h2;exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
      have hsub : (used c A w0 ∩ U0) ∪ F0 ⊆ used c A w0 :=
        union_subset inter_subset_left (hF0_eq.symm ▸ hw0p.1)
      have h1 : 1 + b2n (bit m1 0) ≤ (used c A w0 ∩ U0).card := by
        rw [hm1_bits.2.1]
        have hi0_in : i0 ∈ used c A w0 ∩ U0 := mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp0, by simp, rfl⟩), by simp [U0]⟩
        by_cases h : w0 ∈ B1.1
        · have hi1_in : i1 ∈ used c A w0 ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B1, h, hB1c⟩), by simp [U0]⟩
          have := card_le_card (insert_subset hi0_in (singleton_subset_iff.mpr hi1_in))
          rw [card_pair hi01] at this;simp [b2n,h];exact this
        · simp only [b2n,h,decide_false,↓reduceIte,Nat.add_zero];exact Finset.one_le_card.mpr ⟨i0, hi0_in⟩
      have hcl := card_le_card hsub;rw [card_union_of_disjoint hdisj,hF0_4] at hcl; clear * - hcl h1; omega
    have huw1_ge : (1 + b2n (bit m0 1)) + 4 ≤ (used c A w1).card := by
      have hdisj : Disjoint (used c A w1 ∩ U0) F0 := by
        rw [disjoint_left];intro col h1 h2;exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
      have hsub : (used c A w1 ∩ U0) ∪ F0 ⊆ used c A w1 :=
        union_subset inter_subset_left (hF0_eq.symm ▸ hw1p.1)
      have h1 : 1 + b2n (bit m0 1) ≤ (used c A w1 ∩ U0).card := by
        rw [hm0_bits.2.2.1]
        have hi1_in : i1 ∈ used c A w1 ∩ U0 := mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩), by simp [U0]⟩
        by_cases h : w1 ∈ B0.1
        · have hi0_in : i0 ∈ used c A w1 ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, h, hB0c⟩), by simp [U0]⟩
          have := card_le_card (insert_subset hi1_in (singleton_subset_iff.mpr hi0_in))
          rw [card_pair hi01.symm] at this;simp [b2n,h];exact this
        · simp only [b2n,h,decide_false,↓reduceIte,Nat.add_zero];exact Finset.one_le_card.mpr ⟨i1, hi1_in⟩
      have hcl := card_le_card hsub;rw [card_union_of_disjoint hdisj,hF0_4] at hcl; clear * - hcl h1; omega
    have hok0 : r0 ≤ 5 ∧ r0 - degW ew 0 ≤ 4 ∧
        max 1 (2 * ((1 + b2n (bit m1 0)) + 4) + r0 - 11) ≤ min (9 - r0) (11 - r0 - 2 * b2n (bit m1 0)) ∧
        r0 + (1 + b2n (bit m1 0)) + b2n (bit m1 0) ≤ 11 := by
      have huc := used_card hc hA w0;have hdb := d_bound hM w0;have hsp := residual_split hA w0
      have hpd9 := pd_le_nine hM w0;have hp0_part := hnbE_part w0 (by simp [W]);rw [← he0_eq] at hp0_part
      have hac1 : 1 ≤ ac A w0 := by have h := (hpz_props w0 (by simp [W])).2.2.1 rfl; clear * - h; omega
      have h1 := hw0p.2.2.1; have hnw0 := hnw0_le4; dsimp only [r0] at hr0_le ⊢; clear * - huc hdb hsp hpd9 hp0_part hac1 h1 hnw0 hr0_le huw0_ge htd_ge0; omega
    have hok1 : r1 ≤ 5 ∧ r1 - degW ew 1 ≤ 4 ∧
        max 1 (2 * ((1 + b2n (bit m0 1)) + 4) + r1 - 11) ≤ min (9 - r1) (11 - r1 - 2 * b2n (bit m0 1)) ∧
        r1 + (1 + b2n (bit m0 1)) + b2n (bit m0 1) ≤ 11 := by
      have huc := used_card hc hA w1;have hdb := d_bound hM w1;have hsp := residual_split hA w1
      have hpd9 := pd_le_nine hM w1;have hp1_part := hnbE_part w1 (by simp [W]);rw [← he1_eq] at hp1_part
      have hac1 : 1 ≤ ac A w1 := by have h := (hpz_props w1 (by simp [W])).2.2.2.1 rfl; clear * - h; omega
      have h1 := hw1p.2.2.1; have hnw1 := hnw1_le4; dsimp only [r1] at hr1_le ⊢; clear * - huc hdb hsp hpd9 hp1_part hac1 h1 hnw1 hr1_le huw1_ge htd_ge1; omega
    have hr2_b : (if 0 < p2 then 5 else degW ew 2) ≤ r2 ∧ r2 ≤ (if 0 < p2 then 6 else min 6 (degW ew 2 + 2)) := by
      have hp := hnbE_part w2 (by simp [W]);rw [← he2_eq] at hp;have hr6' := hr6 A hA hmin w2
      by_cases h : 0 < p2
      · have h5 := ((hpz_props w2 (by simp [W])).1 h).1; simp [r2,h]; clear * - h5 hr6'; omega
      · simp [r2,h]; clear * - hp hr6'; omega
    have hr3_b : (if 0 < p3 then 5 else degW ew 3) ≤ r3 ∧ r3 ≤ (if 0 < p3 then 6 else min 6 (degW ew 3 + 2)) := by
      have hp := hnbE_part w3 (by simp [W]);rw [← he3_eq] at hp;have hr6' := hr6 A hA hmin w3
      by_cases h : 0 < p3
      · have h5 := ((hpz_props w3 (by simp [W])).1 h).1; simp [r3,h]; clear * - h5 hr6'; omega
      · simp [r3,h]; clear * - hp hr6'; omega
    have hr4_b : (if 0 < p4 then 5 else degW ew 4) ≤ r4 ∧ r4 ≤ (if 0 < p4 then 6 else min 6 (degW ew 4 + 2)) := by
      have hp := hnbE_part w4 (by simp [W]);rw [← he4_eq] at hp;have hr6' := hr6 A hA hmin w4
      by_cases h : 0 < p4
      · have h5 := ((hpz_props w4 (by simp [W])).1 h).1; simp [r4,h]; clear * - h5 hr6'; omega
      · simp [r4,h]; clear * - hp hr6'; omega
    have hv2 := hvW_of w2 (1 + b2n (bit m0 2) + b2n (bit m1 2)) 1 (1 + b2n (bit m0 2) + b2n (bit m1 2))
      (degW ew 2) 0 p2 r2 (by simp [W]) (by clear * -; omega) (fun h => by clear * - h; omega) (hpz_props w2 (by simp [W])).2.2.2.2.1
      (by rw [hm0_bits.2.2.2.1,hm1_bits.2.2.2.1];exact htd_ge234 w2 (by simp)) (hqd_ge w2 (by simp))
      (by rw [hm0_bits.2.2.2.1,hm1_bits.2.2.2.1];exact hbu_w234 w2 (by simp)) he2_eq rfl
      (by have h1 := hnbE_part w2 (by simp [W]); rw [← he2_eq] at h1; have h2 := hr6 A hA hmin w2; dsimp only [r2]; clear * - h1 h2; split_ifs <;> omega)
      (by by_cases h : 0 < p2 <;> simp [r2,h]) (fun h => by simp [r2,h])
    have hv3 := hvW_of w3 (1 + b2n (bit m0 3) + b2n (bit m1 3)) 1 (1 + b2n (bit m0 3) + b2n (bit m1 3))
      (degW ew 3) 0 p3 r3 (by simp [W]) (by clear * -; omega) (fun h => by clear * - h; omega) (hpz_props w3 (by simp [W])).2.2.2.2.1
      (by rw [hm0_bits.2.2.2.2.1,hm1_bits.2.2.2.2.1];exact htd_ge234 w3 (by simp)) (hqd_ge w3 (by simp))
      (by rw [hm0_bits.2.2.2.2.1,hm1_bits.2.2.2.2.1];exact hbu_w234 w3 (by simp)) he3_eq rfl
      (by have h1 := hnbE_part w3 (by simp [W]); rw [← he3_eq] at h1; have h2 := hr6 A hA hmin w3; dsimp only [r3]; clear * - h1 h2; split_ifs <;> omega)
      (by by_cases h : 0 < p3 <;> simp [r3,h]) (fun h => by simp [r3,h])
    have hv4 := hvW_of w4 (1 + b2n (bit m0 4) + b2n (bit m1 4)) 1 (1 + b2n (bit m0 4) + b2n (bit m1 4))
      (degW ew 4) 0 p4 r4 (by simp [W]) (by clear * -; omega) (fun h => by clear * - h; omega) (hpz_props w4 (by simp [W])).2.2.2.2.1
      (by rw [hm0_bits.2.2.2.2.2,hm1_bits.2.2.2.2.2];exact htd_ge234 w4 (by simp)) (hqd_ge w4 (by simp))
      (by rw [hm0_bits.2.2.2.2.2,hm1_bits.2.2.2.2.2];exact hbu_w234 w4 (by simp)) he4_eq rfl
      (by have h1 := hnbE_part w4 (by simp [W]); rw [← he4_eq] at h1; have h2 := hr6 A hA hmin w4; dsimp only [r4]; clear * - h1 h2; split_ifs <;> omega)
      (by by_cases h : 0 < p4 <;> simp [r4,h]) (fun h => by simp [r4,h])
    let nw0 := r0 - degW ew 0;let nw1 := r1 - degW ew 1
    let nw2 := r2 - degW ew 2;let nw3 := r3 - degW ew 3;let nw4 := r4 - degW ew 4
    let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
    let P := p2 + p3 + p4
    let na0 := max 1 (2 * ((1 + b2n (bit m1 0)) + 4) + r0 - 11)
    let na1 := max 1 (2 * ((1 + b2n (bit m0 1)) + 4) + r1 - 11)
    have hY5_no_ab : ({ya, yb} : B) ∉ E := by
      intro hE
      have hu : used c A ya ∪ used c A yb = univ := by
        ext col;simp only [mem_union,mem_univ,iff_true]
        by_contra h;push_neg at h;exact bna hA hmin hE h.1 h.2
      rw [hyap.2.2.1,hybp.2.2.1,union_self] at hu
      have hc := congrArg Finset.card hu;rw [hF0_4,card_univ,Fintype.card_fin] at hc; clear * - hc; omega
    let Yr : B := Y \ Y5
    let W234 : B := {w2, w3, w4}
    have hY5_e_split : ∀ y ∈ Y5, (nb E y ∩ Yr).card + (nb E y ∩ W234).card = 4 := by
      intro y hy
      have hx_in : x ∈ nb E y := by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp (hY5_sub hy)
      have hsub : nb E y ⊆ insert x (Yr ∪ W234) := by
        intro u hu
        have huE : ({y, u} : B) ∈ E := mem_nb.mp hu
        rcases mem_insert.mp ((by rw [hpart];exact mem_univ u)) with rfl | hYW
        · exact mem_insert_self _ _
        · rcases mem_union.mp hYW with huY | huW
          · by_cases hu5 : u ∈ Y5
            · rcases (show y = ya ∨ y = yb by simpa [hY5_eq] using hy) with hy' | hy' <;>
              rcases (show u = ya ∨ u = yb by simpa [hY5_eq] using hu5) with hu' | hu'
              · rw [hy',hu'] at huE;exact (mem_pair_ne (mem_sdiff.mp huE).1 rfl).elim
              · rw [hy',hu'] at huE;exact (hY5_no_ab huE).elim
              · rw [hy',hu'] at huE;exact (hY5_no_ab (by rw [Finset.pair_comm];exact huE)).elim
              · rw [hy',hu'] at huE;exact (mem_pair_ne (mem_sdiff.mp huE).1 rfl).elim
            · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨huY, hu5⟩))
          · rcases (show u = w0 ∨ u = w1 ∨ u = w2 ∨ u = w3 ∨ u = w4 by simpa [W] using huW) with
              rfl | rfl | rfl | rfl | rfl
            · rcases (show y = ya ∨ y = yb by simpa [hY5_eq] using hy) with rfl | rfl
              · exact (hw0p.2.2.2.2 (by rw [Finset.pair_comm];exact huE)).elim
              · exact (hw0pb.2.2.2.2 (by rw [Finset.pair_comm];exact huE)).elim
            · rcases (show y = ya ∨ y = yb by simpa [hY5_eq] using hy) with rfl | rfl
              · exact (hw1p.2.2.2.2 (by rw [Finset.pair_comm];exact huE)).elim
              · exact (hw1pb.2.2.2.2 (by rw [Finset.pair_comm];exact huE)).elim
            · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
            · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
            · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
      have hx_not : x ∉ Yr ∪ W234 := by
        intro h;rcases mem_union.mp h with h1 | h2
        · exact hxY (mem_sdiff.mp h1).1
        · rcases (show x = w2 ∨ x = w3 ∨ x = w4 by simpa only [W234, mem_insert, mem_singleton] using h2) with rfl | rfl | rfl <;> exact hxW (by simp [W])
      have hdisj : Disjoint (nb E y ∩ Yr) (nb E y ∩ W234) :=
        (hdisjYW.mono sdiff_subset (by intro v hv;rcases (show v = w2 ∨ v = w3 ∨ v = w4 by simpa only [W234, mem_insert, mem_singleton] using hv) with rfl | rfl | rfl <;> simp [W])).mono
          inter_subset_right inter_subset_right
      have heq : nb E y = insert x ((nb E y ∩ Yr) ∪ (nb E y ∩ W234)) := by
        ext u;simp only [mem_insert,mem_union,mem_inter]
        constructor
        · intro hu;rcases mem_insert.mp (hsub hu) with rfl | h2
          · exact Or.inl rfl
          · rcases mem_union.mp h2 with hYr | hW2
            · exact Or.inr (Or.inl ⟨hu, hYr⟩)
            · exact Or.inr (Or.inr ⟨hu, hW2⟩)
        · rintro (rfl | ⟨hu, _⟩ | ⟨hu, _⟩)
          · exact hx_in
          · exact hu
          · exact hu
      have hc' := congrArg Finset.card heq
      rw [hnbE_card y, card_insert_of_notMem (fun h => hx_not ((mem_union.mp h).elim (fun h1 => mem_union_left _ (mem_inter.mp h1).2) (fun h2 => mem_union_right _ (mem_inter.mp h2).2))),
          card_union_of_disjoint hdisj] at hc'
      have hry5 : rdeg M A y = 5 := by
        rcases (show y = ya ∨ y = yb by simpa [hY5_eq] using hy) with rfl | rfl
        · exact hyap.1
        · exact hybp.1
      omega
    have hY5_W_dc : ∑ y ∈ Y5, (nb E y ∩ W234).card = ∑ w ∈ W234, (nb E w ∩ Y5).card := by
      calc ∑ y ∈ Y5, (nb E y ∩ W234).card
          = ∑ y ∈ Y5, ∑ w ∈ W234, if ({y, w} : B) ∈ E then 1 else 0 := by
            refine sum_congr rfl fun y _ => ?_
            have : (W234.filter fun w => ({y, w} : B) ∈ E) = nb E y ∩ W234 := by ext w;simp [mem_nb,and_comm]
            rw [← sum_filter,this,card_eq_sum_ones]
        _ = ∑ w ∈ W234, ∑ y ∈ Y5, if ({y, w} : B) ∈ E then 1 else 0 := sum_comm
        _ = ∑ w ∈ W234, (nb E w ∩ Y5).card := by
            refine sum_congr rfl fun w _ => ?_
            have : (Y5.filter fun y => ({y, w} : B) ∈ E) = nb E w ∩ Y5 := by ext y;simp [mem_nb,Finset.pair_comm,and_comm]
            rw [← sum_filter,this,card_eq_sum_ones]
    have hY5_Yr_dc : ∑ y ∈ Y5, (nb E y ∩ Yr).card = ∑ z ∈ Yr, (nb E z ∩ Y5).card := by
      calc ∑ y ∈ Y5, (nb E y ∩ Yr).card
          = ∑ y ∈ Y5, ∑ z ∈ Yr, if ({y, z} : B) ∈ E then 1 else 0 := by
            refine sum_congr rfl fun y _ => ?_
            have : (Yr.filter fun z => ({y, z} : B) ∈ E) = nb E y ∩ Yr := by ext z;simp [mem_nb,and_comm]
            rw [← sum_filter,this,card_eq_sum_ones]
        _ = ∑ z ∈ Yr, ∑ y ∈ Y5, if ({y, z} : B) ∈ E then 1 else 0 := sum_comm
        _ = ∑ z ∈ Yr, (nb E z ∩ Y5).card := by
            refine sum_congr rfl fun z _ => ?_
            have : (Y5.filter fun y => ({y, z} : B) ∈ E) = nb E z ∩ Y5 := by ext y;simp [mem_nb,Finset.pair_comm,and_comm]
            rw [← sum_filter,this,card_eq_sum_ones]
    have hW_Y5_bound : ∀ (w : V) (tdw pw rw ew_w : Nat),
        w ∈ W234 → tdw ≤ td M w → 1 ≤ quadDegree L w → pw = (pzA w).card →
        ew_w = (nb E w ∩ W).card → rw = (if 0 < pw then rdeg M A w else min (rdeg M A w) (min 6 (ew_w + 2))) →
        (nb E w ∩ Y5).card ≤
          if 3 ≤ min 7 ((10 - rw + (min (if rw == 6 || 0 < pw then 8 else 9) (10 - 2 * tdw) - rw)) / 2)
          then min 2 (rw - ew_w) else 0 := by
      intro w tdw pw rw ew_w hwW htdw hqd hpw_eq hew_eq hrw_eq
      have hsub1 : nb E w ∩ Y5 ⊆ nb E w ∩ Y := inter_subset_inter_left hY5_sub
      have hle_nw : (nb E w ∩ Y5).card ≤ (nb E w ∩ Y).card := card_le_card hsub1
      have hle2 : (nb E w ∩ Y5).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hY5_2)
      have hpartw := hnbE_part w (by rcases (show w = w2 ∨ w = w3 ∨ w = w4 by simpa only [W234, mem_insert, mem_singleton] using hwW) with rfl | rfl | rfl <;> simp [W])
      have hrw_le : rw ≤ rdeg M A w := by clear * - hrw_eq; rw [hrw_eq]; split_ifs <;> omega
      have hmin_eq : min 2 (rw - ew_w) = min 2 (nb E w ∩ Y).card := by
        have hr6' := hr6 A hA hmin w
        clear * - hpartw hew_eq hrw_eq hr6'
        rw [hrw_eq]; split_ifs <;> omega
      by_cases h0 : (nb E w ∩ Y5).card = 0
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨y, hy⟩ := card_pos.mp (by clear * - h0; omega : 0 < (nb E w ∩ Y5).card)
        obtain ⟨hwyE, hy5⟩ := mem_inter.mp hy
        have huyF0 : used c A y = F0 := by
          rcases (show y = ya ∨ y = yb by simpa [hY5_eq] using hy5) with rfl | rfl
          · exact hyap.2.2.1
          · exact hybp.2.2.1
        have hU0sub : U0 ⊆ used c A w := fun col hcol => by
          by_contra hcw
          have hcy : col ∉ used c A y := by rw [huyF0];exact fun h => (mem_sdiff.mp h).2 hcol
          exact bna hA hmin (mem_nb.mp hwyE) hcw hcy
        have hu3 : 3 ≤ (used c A w).card := (by rw [← hU0_3];exact card_le_card hU0sub)
        have hdb := QuadCore.vertexBudget hM w;rw [← pd_eq_pairDegree] at hdb
        have htd_L := td_le_largeDegree hM w
        have hsp := residual_split hA w;have huc := used_card hc hA w;have hpd9 := pd_le_nine hM w
        have hpdCap : pd M w ≤ if rw == 6 || 0 < pw then 8 else 9 := by
          by_cases hp0' : 0 < pw
          · have := ((hpz_props w (by rcases (show w = w2 ∨ w = w3 ∨ w = w4 by simpa only [W234, mem_insert, mem_singleton] using hwW) with rfl | rfl | rfl <;> simp [W])).1
              (hpw_eq ▸ hp0')).2
            simp [hp0'];exact this
          · by_cases hr6' : rw = 6
            · have hrw6 : rdeg M A w = 6 := by have hr6'' := hr6 A hA hmin w; clear * - hr6' hrw_le hr6''; omega
              have hac2 : ac A w ≤ 2 := by
                by_contra hgt;exact hno63 A hA hmin w hrw6 (by clear * - hgt hsp hpd9 hrw6; omega)
              simp [hr6']; clear * - hsp hrw6 hac2; omega
            · simp [hp0',hr6'];exact hpd9
        have huHi_ge3 : 3 ≤ min 7 ((10 - rw + (min (if rw == 6 || 0 < pw then 8 else 9) (10 - 2 * tdw) - rw)) / 2) := by
          generalize (if rw == 6 || 0 < pw then 8 else 9) = pdCap at hpdCap ⊢
          clear * - hdb htd_L hsp huc hpdCap htdw hqd hrw_le hu3; omega
        rw [if_pos huHi_ge3,hmin_eq]
        exact le_min ((card_le_card inter_subset_right).trans_eq hY5_2) (card_le_card (inter_subset_inter_left hY5_sub))
    let cap2 := min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 2) + b2n (bit m1 2)))
    let cap3 := min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 3) + b2n (bit m1 3)))
    let cap4 := min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 4) + b2n (bit m1 4)))
    let uHi2 := min 7 ((10 - r2 + (cap2 - r2)) / 2)
    let uHi3 := min 7 ((10 - r3 + (cap3 - r3)) / 2)
    let uHi4 := min 7 ((10 - r4 + (cap4 - r4)) / 2)
    let maxRY5W := (if 3 ≤ uHi2 then min 2 nw2 else 0) +
                   (if 3 ≤ uHi3 then min 2 nw3 else 0) +
                   (if 3 ≤ uHi4 then min 2 nw4 else 0)
    let need2 := 8 - maxRY5W
    let minZ2 := (need2 + 1) / 2
    let sumAcY2 := max (P + 2) (4 + 4 * minZ2 + need2)
    have hneed2_le : need2 ≤ ∑ z ∈ Yr, (nb E z ∩ Y5).card := by
      have htot : (∑ y ∈ Y5, (nb E y ∩ Yr).card) + (∑ y ∈ Y5, (nb E y ∩ W234).card) = 8 := by
        rw [← sum_add_distrib,sum_congr rfl hY5_e_split,sum_const,smul_eq_mul,hY5_2]
      have hW_sum : ∑ w ∈ W234, (nb E w ∩ Y5).card ≤ maxRY5W := by
        simp only [W234,sum_insert (show w2 ∉ ({w3,w4} : B) by simp [hw23,hw24]),
          sum_pair hw34]
        have h2 := hW_Y5_bound w2 (1 + b2n (bit m0 2) + b2n (bit m1 2)) p2 r2 (degW ew 2) (by simp [W234])
          (by rw [hm0_bits.2.2.2.1,hm1_bits.2.2.2.1];exact htd_ge234 w2 (by simp)) (hqd_ge w2 (by simp)) rfl he2_eq rfl
        have h3 := hW_Y5_bound w3 (1 + b2n (bit m0 3) + b2n (bit m1 3)) p3 r3 (degW ew 3) (by simp [W234])
          (by rw [hm0_bits.2.2.2.2.1,hm1_bits.2.2.2.2.1];exact htd_ge234 w3 (by simp)) (hqd_ge w3 (by simp)) rfl he3_eq rfl
        have h4 := hW_Y5_bound w4 (1 + b2n (bit m0 4) + b2n (bit m1 4)) p4 r4 (degW ew 4) (by simp [W234])
          (by rw [hm0_bits.2.2.2.2.2,hm1_bits.2.2.2.2.2];exact htd_ge234 w4 (by simp)) (hqd_ge w4 (by simp)) rfl he4_eq rfl
        dsimp only [maxRY5W,uHi2,uHi3,uHi4,cap2,cap3,cap4,nw2,nw3,nw4]
        rw [← Nat.add_assoc]; exact Nat.add_le_add (Nat.add_le_add h2 h3) h4
      dsimp only [need2]
      clear * - htot hW_sum hY5_W_dc hY5_Yr_dc
      generalize maxRY5W = _m at hW_sum ⊢; omega
    let E_YY : S := E.filter fun e => e ⊆ Y
    have hEYY_ge : need2 ≤ E_YY.card := by
      have h1 : ∑ z ∈ Yr, (nb E z ∩ Y5).card ≤ E_YY.card := by
        have hsub : Yr.biUnion (fun z => (nb E z ∩ Y5).image fun y => ({z, y} : B)) ⊆ E_YY := by
          intro e he
          obtain ⟨z, hz, hy⟩ := mem_biUnion.mp he
          obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
          exact mem_filter.mpr ⟨mem_nb.mp (mem_inter.mp hy').1,
            insert_subset (mem_sdiff.mp hz).1 (singleton_subset_iff.mpr (hY5_sub (mem_inter.mp hy').2))⟩
        have hdisj : (Yr : Set V).PairwiseDisjoint (fun z => (nb E z ∩ Y5).image fun y => ({z, y} : B)) := by
          intro z1 hz1 z2 hz2 hne;change Disjoint _ _;rw [disjoint_left];intro e h1 h2
          obtain ⟨y1, hy1, rfl⟩ := mem_image.mp h1
          obtain ⟨y2, hy2, heq⟩ := mem_image.mp h2
          have hz1_in : z1 ∈ ({z2, y2} : B) := heq ▸ mem_insert_self _ _
          rcases (show z1 = z2 ∨ z1 = y2 by simpa using hz1_in) with rfl | rfl
          · exact hne rfl
          · exact (mem_sdiff.mp hz1).2 (mem_inter.mp hy2).2
        have hcard := card_le_card hsub
        rw [card_biUnion hdisj] at hcard
        have hci : ∀ z ∈ Yr, ((nb E z ∩ Y5).image fun y => ({z, y} : B)).card = (nb E z ∩ Y5).card := by
          intro z hz
          refine card_image_of_injOn fun y1 hy1 y2 hy2 heq => ?_
          have h1 : y1 ∈ ({z, y2} : B) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
          rcases (show y1 = z ∨ y1 = y2 by simpa using h1) with rfl | rfl
          · exact ((mem_sdiff.mp hz).2 (mem_inter.mp hy1).2).elim
          · rfl
        rw [sum_congr rfl hci] at hcard;exact hcard
      exact hneed2_le.trans h1
    have hsum_rdegY : 6 + eRYW + 2 * need2 ≤ ∑ y ∈ Y, rdeg M A y := by
      have hpt : ∀ y ∈ Y, rdeg M A y = 1 + (nb E y ∩ W).card + (nb E y ∩ Y).card := by
        intro y hyY
        rw [← hnbE_card y]
        have hx_in : x ∈ nb E y := by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp hyY
        have hsub : nb E y ⊆ insert x (W ∪ Y) := fun u hu => by
          rcases mem_insert.mp ((by rw [hpart];exact mem_univ u)) with rfl | hYW
          · exact mem_insert_self _ _
          · rcases mem_union.mp hYW with hY | hW
            · exact mem_insert_of_mem (mem_union_right _ hY)
            · exact mem_insert_of_mem (mem_union_left _ hW)
        have heq : nb E y = insert x ((nb E y ∩ W) ∪ (nb E y ∩ Y)) := by
          ext u;simp only [mem_insert,mem_union,mem_inter]
          constructor
          · intro hu;rcases mem_insert.mp (hsub hu) with rfl | h2
            · exact Or.inl rfl
            · rcases mem_union.mp h2 with hW | hY
              · exact Or.inr (Or.inl ⟨hu, hW⟩)
              · exact Or.inr (Or.inr ⟨hu, hY⟩)
          · rintro (rfl | ⟨hu, _⟩ | ⟨hu, _⟩) <;> assumption
        have hdisj : Disjoint (nb E y ∩ W) (nb E y ∩ Y) := hdisjYW.symm.mono inter_subset_right inter_subset_right
        have hc' := congrArg Finset.card heq
        rw [card_insert_of_notMem (fun h => (mem_union.mp h).elim (fun h1 => hxW (mem_inter.mp h1).2) (fun h2 => hxY (mem_inter.mp h2).2)),
            card_union_of_disjoint hdisj] at hc'
        clear * - hc' hnbE_card; omega
      rw [sum_congr rfl hpt,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hY6,mul_one,← hsum_WY]
      have hEYY_2 : 2 * E_YY.card = ∑ y ∈ Y, (nb E y ∩ Y).card := by
        calc 2 * E_YY.card = ∑ e ∈ E_YY, e.card := by
              rw [show ∑ e ∈ E_YY, e.card = ∑ _e ∈ E_YY, 2 from sum_congr rfl fun e he => pair2 (mem_sdiff.mp (mem_filter.mp he).1).1,sum_const,smul_eq_mul,mul_comm]
          _ = ∑ e ∈ E_YY, ∑ y ∈ Y, if y ∈ e then 1 else 0 := sum_congr rfl fun e he => by
              rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_filter.mp he).2,card_eq_sum_ones]
          _ = ∑ y ∈ Y, ∑ e ∈ E_YY, if y ∈ e then 1 else 0 := sum_comm
          _ = ∑ y ∈ Y, (nb E y ∩ Y).card := sum_congr rfl fun y hyY => by
              rw [← sum_filter,← card_eq_sum_ones]
              symm
              refine card_bij (fun u _ => ({y, u} : B)) ?_ ?_ ?_
              · intro u hu;obtain ⟨hyu, huY⟩ := mem_inter.mp hu
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_nb.mp hyu,insert_subset hyY (singleton_subset_iff.mpr huY)⟩,mem_insert_self _ _⟩
              · intro u1 hu1 u2 hu2 heq
                have hne : u1 ≠ y := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hu1).1)).1).symm
                have : u1 ∈ ({y, u2} : B) := heq ▸ mem_insert_of_mem (mem_singleton_self u1)
                exact (show u1 = y ∨ u1 = u2 by simpa using this).resolve_left hne
              · intro e he;obtain ⟨heY, hye⟩ := mem_filter.mp he
                obtain ⟨u, _, heq⟩ := ends (pair2 (mem_sdiff.mp (mem_filter.mp heY).1).1) hye
                exact ⟨u, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ (mem_filter.mp heY).1),(mem_filter.mp heY).2 (heq ▸ mem_insert_of_mem (mem_singleton_self u))⟩, heq.symm⟩
      have he0 := hnbE_part w0 (by simp [W]);rw [← he0_eq] at he0
      have he1 := hnbE_part w1 (by simp [W]);rw [← he1_eq] at he1
      have he2 := hnbE_part w2 (by simp [W]);rw [← he2_eq] at he2
      have he3 := hnbE_part w3 (by simp [W]);rw [← he3_eq] at he3
      have he4 := hnbE_part w4 (by simp [W]);rw [← he4_eq] at he4
      have hr2_le : r2 ≤ rdeg M A w2 := by by_cases h : 0 < p2 <;> simp [r2,h]
      have hr3_le : r3 ≤ rdeg M A w3 := by by_cases h : 0 < p3 <;> simp [r3,h]
      have hr4_le : r4 ≤ rdeg M A w4 := by by_cases h : 0 < p4 <;> simp [r4,h]
      dsimp only [eRYW,nw0,nw1,nw2,nw3,nw4]
      clear * - hW_nw_sum hEYY_2 hEYY_ge he0 he1 he2 he3 he4 hr0_le hr1_le hr2_le hr3_le hr4_le
      generalize need2 = _n2 at hEYY_ge ⊢; omega
    have hsum_acY : sumAcY2 ≤ ∑ y ∈ Y, ac A y := by
      have hgeP2 : P + 2 ≤ ∑ y ∈ Y, ac A y := by
        have hdisj : Disjoint AF0Y AY2 := by
          rw [disjoint_left];intro p h1 h2
          have c1 := (mem_filter.mp h1).2.2;have c2' := (mem_filter.mp h2).2.2; clear * - c1 c2'; omega
        have h1 : P + 2 = ∑ p ∈ AF0Y ∪ AY2, (p.1 ∩ Y).card := by
          have hs1 : ∑ p ∈ AF0Y, (p.1 ∩ Y).card = ∑ _p ∈ AF0Y, 1 := sum_congr rfl fun p hp => (mem_filter.mp hp).2.2
          have hs2 : ∑ p ∈ AY2, (p.1 ∩ Y).card = ∑ _p ∈ AY2, 2 := sum_congr rfl fun p hp => (mem_filter.mp hp).2.2
          rw [sum_union hdisj,hs1,hs2,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hAF0Y_partW,hAY2_card,hp0_zero,hp1_zero]
          clear * -; dsimp only [P]; omega
        rw [h1]
        calc ∑ p ∈ AF0Y ∪ AY2, (p.1 ∩ Y).card
            = ∑ p ∈ AF0Y ∪ AY2, ∑ y ∈ Y, if y ∈ p.1 then 1 else 0 := sum_congr rfl fun p _ => by
                exact b14_inter_card_eq_sum _ _
          _ = ∑ y ∈ Y, ∑ p ∈ AF0Y ∪ AY2, if y ∈ p.1 then 1 else 0 := sum_comm
          _ ≤ ∑ y ∈ Y, ac A y := sum_le_sum fun y _ => by
                rw [← sum_filter,← card_eq_sum_ones]
                exact card_le_card fun p hp => mem_filter.mpr ⟨by
                  rcases mem_union.mp (mem_filter.mp hp).1 with h | h <;> exact (mem_filter.mp h).1,
                  (mem_filter.mp hp).2⟩
      have hgeZ : 4 + 4 * minZ2 + need2 ≤ ∑ y ∈ Y, ac A y := by
        let Z := Yr.filter fun z => 0 < (nb E z ∩ Y5).card
        have hZ_props : ∀ z ∈ Z, (nb E z ∩ Y5).card ≤ 2 ∧ 4 + (nb E z ∩ Y5).card ≤ ac A z := by
          intro z hz
          obtain ⟨hzYr, hpos'⟩ := mem_filter.mp hz
          obtain ⟨y, hy⟩ := card_pos.mp hpos'
          obtain ⟨hzyE, hy5⟩ := mem_inter.mp hy
          have hzY : z ∈ Y := (mem_sdiff.mp hzYr).1
          have hF0z : F0 ⊆ used c A z := fun f hf => hfullY z hzY f hf
          have huyF0 : used c A y = F0 := by
            rcases (show y = ya ∨ y = yb by simpa [hY5_eq] using hy5) with rfl | rfl
            · exact hyap.2.2.1
            · exact hybp.2.2.1
          have hunion : used c A z ∪ used c A y = univ := by
            ext col;simp only [mem_union,mem_univ,iff_true]
            by_contra h;push_neg at h;exact bna hA hmin (mem_nb.mp hzyE) h.1 h.2
          have huz7 : (used c A z).card = 7 := by
            rw [huyF0,union_eq_left.mpr hF0z] at hunion;rw [hunion,card_univ,Fintype.card_fin]
          have hx_in : x ∈ nb E z := by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp hzY
          have hx_not : x ∉ nb E z ∩ Y5 := fun h => hxY (hY5_sub (mem_inter.mp h).2)
          have hr_ge : 1 + (nb E z ∩ Y5).card ≤ rdeg M A z := by
            rw [← hnbE_card z]
            have hle := card_le_card (insert_subset hx_in inter_subset_left : insert x (nb E z ∩ Y5) ⊆ nb E z)
            rw [card_insert_of_notMem hx_not] at hle; clear * - hle; omega
          have huc := used_card hc hA z;have hdb := d_bound hM z
          have hsp := residual_split hA z;have hpd9 := pd_le_nine hM z; clear * - hr_ge huc hdb hsp hpd9 huz7; omega
        have hYr_sum_Z : ∑ z ∈ Yr, (nb E z ∩ Y5).card = ∑ z ∈ Z, (nb E z ∩ Y5).card := by
          rw [← sum_filter_add_sum_filter_not Yr (fun z => 0 < (nb E z ∩ Y5).card)]
          have h0 : ∑ z ∈ Yr.filter (fun z => ¬ 0 < (nb E z ∩ Y5).card), (nb E z ∩ Y5).card = 0 :=
            sum_eq_zero fun z hz => by have h := (mem_filter.mp hz).2; clear * - h; omega
          rw [h0,add_zero]
        have h2Z : need2 ≤ 2 * Z.card := by
          calc need2 ≤ ∑ z ∈ Z, (nb E z ∩ Y5).card := (by rw [← hYr_sum_Z];exact hneed2_le)
            _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => (hZ_props z hz).1
            _ = 2 * Z.card := by rw [sum_const,smul_eq_mul,mul_comm]
        have hminZ_le : minZ2 ≤ Z.card := by dsimp only [minZ2]; clear * - h2Z; generalize need2 = _n2 at h2Z ⊢; omega
        have hdisj : Disjoint Y5 Z := disjoint_sdiff_self_right.mono_right (filter_subset _ _)
        have hsub : Y5 ∪ Z ⊆ Y := union_subset hY5_sub ((filter_subset _ _).trans sdiff_subset)
        have hle : ∑ y ∈ Y5 ∪ Z, ac A y ≤ ∑ y ∈ Y, ac A y :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        rw [sum_union hdisj,hY5_eq,sum_pair hyab] at hle
        have hZ_sum : 4 * Z.card + need2 ≤ ∑ z ∈ Z, ac A z := by
          calc 4 * Z.card + need2 ≤ (∑ _z ∈ Z, 4) + ∑ z ∈ Z, (nb E z ∩ Y5).card := by
                rw [sum_const,smul_eq_mul,mul_comm]
                clear * - hneed2_le hYr_sum_Z; generalize need2 = _n2 at hneed2_le ⊢; omega
            _ = ∑ z ∈ Z, (4 + (nb E z ∩ Y5).card) := (sum_add_distrib).symm
            _ ≤ ∑ z ∈ Z, ac A z := sum_le_sum fun z hz => (hZ_props z hz).2
        have h1 := hyap.2.2.2.1;have h2 := hybp.2.2.2.1
        clear * - hle hZ_sum h1 h2 hminZ_le
        generalize need2 = _n2 at hZ_sum ⊢; generalize minZ2 = _mz at hminZ_le ⊢; omega
      exact max_le hgeP2 hgeZ
    have hpdW_le : r0 + na0 ≤ pd M w0 ∧ r1 + na1 ≤ pd M w1 ∧
        r2 + p2 ≤ pd M w2 ∧ r3 + p3 ≤ pd M w3 ∧ r4 + p4 ≤ pd M w4 := by
      have hsp0 := residual_split hA w0;have huc0 := used_card hc hA w0;have hdb0 := d_bound hM w0
      have hsp1 := residual_split hA w1;have huc1 := used_card hc hA w1;have hdb1 := d_bound hM w1
      have hsp2 := residual_split hA w2;have hsp3 := residual_split hA w3;have hsp4 := residual_split hA w4
      have hac0 : 1 ≤ ac A w0 := by have h := (hpz_props w0 (by simp [W])).2.2.1 rfl; clear * - h; omega
      have hac1 : 1 ≤ ac A w1 := by have h := (hpz_props w1 (by simp [W])).2.2.2.1 rfl; clear * - h; omega
      have hac2 := (hpz_props w2 (by simp [W])).2.2.2.2.1
      have hac3 := (hpz_props w3 (by simp [W])).2.2.2.2.1
      have hac4 := (hpz_props w4 (by simp [W])).2.2.2.2.1
      have hr2_le : r2 ≤ rdeg M A w2 := by by_cases h : 0 < p2 <;> simp [r2,h]
      have hr3_le : r3 ≤ rdeg M A w3 := by by_cases h : 0 < p3 <;> simp [r3,h]
      have hr4_le : r4 ≤ rdeg M A w4 := by by_cases h : 0 < p4 <;> simp [r4,h]
      exact ⟨hpd_w01_aux hsp0 huc0 hdb0 huw0_ge hr0_le hac0,
             hpd_w01_aux hsp1 huc1 hdb1 huw1_ge hr1_le hac1,
             by rw [← hsp2]; exact Nat.add_le_add hr2_le hac2, by rw [← hsp3]; exact Nat.add_le_add hr3_le hac3, by rw [← hsp4]; exact Nat.add_le_add hr4_le hac4⟩
    let pdA := (r0 + na0 + nw0) + (r1 + na1 + nw1) + (r2 + p2 + nw2 + p2) + (r3 + p3 + nw3 + p3) + (r4 + p4 + nw4 + p4)
    let sp2 := 14 + pdA + 2 * need2 + (sumAcY2 - P)
    have hsp2_le : sp2 ≤ ∑ v : V, pd M v := by
      have hVsplit : ∑ v : V, pd M v = pd M x + (∑ y ∈ Y, pd M y) + (∑ w ∈ W, pd M w) := by
        rw [← hpart,sum_insert (by simp [hxY,hxW]), sum_union hdisjYW, add_assoc]
      have hpdx : pd M x = 8 := by rw [← residual_split hA x,hrx,hacx]
      have hpdW : ∑ w ∈ W, pd M w = pd M w0 + pd M w1 + pd M w2 + pd M w3 + pd M w4 := by
        simp only [W,sum_insert (show w0 ∉ ({w1,w2,w3,w4} : B) by simp [hw01,hw02,hw03,hw04]),
          sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12,hw13,hw14]),
          sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23,hw24]),
          sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton];ac_rfl
      have hpdY : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + (∑ y ∈ Y, ac A y) := by
        rw [← sum_add_distrib];exact sum_congr rfl fun y _ => (residual_split hA y).symm
      have hP_le : P ≤ sumAcY2 := le_trans (Nat.le_add_right P 2) (le_max_left _ _)
      dsimp only [sp2, pdA, eRYW, P] at hsum_rdegY hP_le ⊢
      clear * - hVsplit hpdx hpdW hpdY hP_le hsum_acY hsum_rdegY hpdW_le
      generalize need2 = _n2 at hsum_rdegY ⊢
      generalize sumAcY2 = _sa at hP_le hsum_acY ⊢
      generalize na0 = _na0 at hpdW_le ⊢
      generalize na1 = _na1 at hpdW_le ⊢
      omega
    have hsum72 := sum_pd_le_72 hL hM
    let tMin0 := 3 - pop5 m0;let tMin1 := 3 - pop5 m1
    let ruA := (r0 + (1 + b2n (bit m1 0)) + 4 + nw0) + (r1 + (1 + b2n (bit m0 1)) + 4 + nw1) +
               (r2 + (1 + b2n (bit m0 2) + b2n (bit m1 2)) + p2 + nw2) +
               (r3 + (1 + b2n (bit m0 3) + b2n (bit m1 3)) + p3 + nw3) +
               (r4 + (1 + b2n (bit m0 4) + b2n (bit m1 4)) + p4 + nw4)
    have hru100 : 39 + (tMin0 + tMin1) + ruA ≤ 100 := by
      have h100 := sum_rdeg_add_used_le_100 hL hM hc hA
      have hVsplit : ∑ v : V, (rdeg M A v + (used c A v).card) =
          (rdeg M A x + (used c A x).card) + (∑ y ∈ Y, (rdeg M A y + (used c A y).card)) +
          (∑ w ∈ W, (rdeg M A w + (used c A w).card)) := by
        rw [← hpart,sum_insert (by simp [hxY,hxW]), sum_union hdisjYW]; clear * -; omega
      have hY_used : 24 + (tMin0 + tMin1) ≤ ∑ y ∈ Y, (used c A y).card := by
        have hpt : ∀ y ∈ Y, 4 + (used c A y ∩ {i0, i1}).card ≤ (used c A y).card := fun y hyY => by
          have hdisj : Disjoint F0 (used c A y ∩ {i0, i1}) := by
            rw [disjoint_left];intro col h1 h2
            exact (mem_sdiff.mp h1).2 (by rcases (show col = i0 ∨ col = i1 by simpa using (mem_inter.mp h2).2) with rfl | rfl <;> simp [U0])
          have hsub : F0 ∪ (used c A y ∩ {i0, i1}) ⊆ used c A y := union_subset (hfullY y hyY) inter_subset_left
          have := card_le_card hsub;rw [card_union_of_disjoint hdisj,hF0_4] at this;exact this
        have hsum_u01 : tMin0 + tMin1 ≤ ∑ y ∈ Y, (used c A y ∩ {i0, i1}).card := by
          have hsplit : ∑ y ∈ Y, (used c A y ∩ {i0, i1}).card =
              (Y.filter fun y => i0 ∈ used c A y).card + (Y.filter fun y => i1 ∈ used c A y).card := by
            calc ∑ y ∈ Y, (used c A y ∩ {i0, i1}).card
                = ∑ y ∈ Y, ((if i0 ∈ used c A y then 1 else 0) + (if i1 ∈ used c A y then 1 else 0)) :=
                  sum_congr rfl fun y _ => by
                    by_cases h0 : i0 ∈ used c A y <;> by_cases h1 : i1 ∈ used c A y
                    · have : used c A y ∩ {i0, i1} = {i0, i1} := by ext j;simp;rintro (rfl | rfl) <;> assumption
                      rw [this,card_pair hi01];simp [h0,h1]
                    · have : used c A y ∩ {i0, i1} = {i0} := by
                        ext j;simp only [mem_inter,mem_insert,mem_singleton];constructor
                        · rintro ⟨hj, rfl | rfl⟩
                          · rfl
                          · exact (h1 hj).elim
                        · rintro rfl;exact ⟨h0, Or.inl rfl⟩
                      rw [this,card_singleton];simp [h0,h1]
                    · have : used c A y ∩ {i0, i1} = {i1} := by
                        ext j;simp only [mem_inter,mem_insert,mem_singleton];constructor
                        · rintro ⟨hj, rfl | rfl⟩
                          · exact (h0 hj).elim
                          · rfl
                        · rintro rfl;exact ⟨h1, Or.inr rfl⟩
                      rw [this,card_singleton];simp [h0,h1]
                    · have : used c A y ∩ {i0, i1} = ∅ := by
                        ext j;simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
                        rintro ⟨hj, rfl | rfl⟩;exact h0 hj;exact h1 hj
                      rw [this,card_empty];simp [h0,h1]
              _ = _ := by rw [sum_add_distrib,← sum_filter,← sum_filter,card_eq_sum_ones,card_eq_sum_ones]
          rw [hsplit]
          have h0 : tMin0 ≤ (Y.filter fun y => i0 ∈ used c A y).card := by
            have hsub : B0.1 ∩ Y ⊆ Y.filter fun y => i0 ∈ used c A y := fun y hy =>
              mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B0, (mem_inter.mp hy).1, hB0c⟩)⟩
            have h3 : 3 ≤ B0.1.card := (mem_filter.mp B0.2).2
            have hbt := hB_t B0 hxB0;rw [← hpop0] at hbt;have hcl := card_le_card hsub; clear * - h3 hbt hcl; dsimp only [tMin0]; omega
          have h1 : tMin1 ≤ (Y.filter fun y => i1 ∈ used c A y).card := by
            have hsub : B1.1 ∩ Y ⊆ Y.filter fun y => i1 ∈ used c A y := fun y hy =>
              mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B1, (mem_inter.mp hy).1, hB1c⟩)⟩
            have h3 : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2
            have hbt := hB_t B1 hxB1;rw [← hpop1] at hbt;have hcl := card_le_card hsub; clear * - h3 hbt hcl; dsimp only [tMin1]; omega
          clear * - h0 h1; omega
        have hsum := sum_le_sum hpt
        rw [sum_add_distrib,sum_const,smul_eq_mul,hY6] at hsum; clear * - hsum hsum_u01; omega
      have hW_sum : ∑ w ∈ W, (rdeg M A w + (used c A w).card) =
          (rdeg M A w0 + (used c A w0).card) + (rdeg M A w1 + (used c A w1).card) +
          (rdeg M A w2 + (used c A w2).card) + (rdeg M A w3 + (used c A w3).card) +
          (rdeg M A w4 + (used c A w4).card) := by
        simp only [W,sum_insert (show w0 ∉ ({w1,w2,w3,w4} : B) by simp [hw01,hw02,hw03,hw04]),
          sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12,hw13,hw14]),
          sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23,hw24]),
          sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton];ac_rfl
      have hr2_le : r2 ≤ rdeg M A w2 := by by_cases h : 0 < p2 <;> simp [r2,h]
      have hr3_le : r3 ≤ rdeg M A w3 := by by_cases h : 0 < p3 <;> simp [r3,h]
      have hr4_le : r4 ≤ rdeg M A w4 := by by_cases h : 0 < p4 <;> simp [r4,h]
      have hbu2 := hbu_w234 w2 (by simp);rw [← hm0_bits.2.2.2.1,← hm1_bits.2.2.2.1] at hbu2
      have hbu3 := hbu_w234 w3 (by simp);rw [← hm0_bits.2.2.2.2.1,← hm1_bits.2.2.2.2.1] at hbu3
      have hbu4 := hbu_w234 w4 (by simp);rw [← hm0_bits.2.2.2.2.2,← hm1_bits.2.2.2.2.2] at hbu4
      have hY_tot : ∑ y ∈ Y, (rdeg M A y + (used c A y).card) =
          (∑ y ∈ Y, rdeg M A y) + (∑ y ∈ Y, (used c A y).card) := sum_add_distrib
      rw [sum_add_distrib] at hVsplit
      dsimp only [ruA, eRYW] at hsum_rdegY huw0_ge huw1_ge ⊢
      clear * - h100 hVsplit hrx hux3 hY_used hY_tot hsum_rdegY hW_sum hr0_le hr1_le hr2_le hr3_le hr4_le huw0_ge huw1_ge hbu2 hbu3 hbu4
      generalize need2 = _n2 at hsum_rdegY
      omega
    have hhb14 : eRYW + 2 * need2 + 2 * (tMin0 + tMin1) ≤ 14 + P := by
      have hY_sum_11 : ∑ y ∈ Y, (rdeg M A y + td M y + (used c A y).card) ≤ 66 := by
        calc ∑ y ∈ Y, (rdeg M A y + td M y + (used c A y).card)
            ≤ ∑ _y ∈ Y, 11 := sum_le_sum fun y _ => by
                have hdb := d_bound hM y;have hsp := residual_split hA y;have huc := used_card hc hA y; clear * - hdb hsp huc; omega
          _ = 66 := by rw [sum_const,smul_eq_mul,hY6]
      have htd_Y_ge : (22 - P) + (tMin0 + tMin1) ≤ ∑ y ∈ Y, td M y := by
        have hF0_Y : 22 - P = ∑ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card := by
          have h1 : ∀ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card + ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).card = 4 := by
            intro y hyY
            let cT := (RF0.filter fun T => y ∈ T.1).image c
            let cA := ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).image Prod.snd
            have hcT : cT.card = (RF0.filter fun T => y ∈ T.1).card := card_image_of_injOn fun T hT U hU heq => by
              by_contra hne;exact hc T U hne ⟨y, mem_inter.mpr ⟨(mem_filter.mp hT).2, (mem_filter.mp hU).2⟩⟩ heq
            have hcA : cA.card = ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).card := card_image_of_injOn fun p hp q hq heq => by
              by_contra hne
              have hpA : p ∈ A := by rcases mem_union.mp (mem_filter.mp hp).1 with h | h <;> exact (mem_filter.mp h).1
              have hqA : q ∈ A := by rcases mem_union.mp (mem_filter.mp hq).1 with h | h <;> exact (mem_filter.mp h).1
              exact disjoint_left.mp ((hA.2 p hpA q hqA hne).2 heq) (mem_filter.mp hp).2 (mem_filter.mp hq).2
            have hdisj : Disjoint cT cA := by
              rw [disjoint_left];intro col h1 h2
              obtain ⟨T, hT, rfl⟩ := mem_image.mp h1;obtain ⟨p, hp, hpc⟩ := mem_image.mp h2
              have hpA : p ∈ A := by rcases mem_union.mp (mem_filter.mp hp).1 with h | h <;> exact (mem_filter.mp h).1
              exact disjoint_left.mp ((hA.1 p hpA).2 T hpc.symm) (mem_filter.mp hT).2 (mem_filter.mp hp).2
            have heq : cT ∪ cA = F0 := by
              ext col;constructor
              · intro hcol;rcases mem_union.mp hcol with h1 | h2
                · obtain ⟨T, hT, rfl⟩ := mem_image.mp h1;exact (mem_filter.mp (mem_filter.mp hT).1).2
                · obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
                  rcases mem_union.mp (mem_filter.mp hp).1 with h | h <;> exact (mem_filter.mp h).2.1
              · intro hf
                rcases mem_union.mp (hfullY y hyY col hf) with ht | hp
                · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp ht
                  exact mem_union_left _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTc ▸ hf⟩, hyT⟩, hTc⟩)
                · obtain ⟨p, hpA, hyp, hpc⟩ := mem_pc.mp hp
                  have hge1 : 1 ≤ (p.1 ∩ Y).card := Finset.one_le_card.mpr ⟨y, mem_inter.mpr ⟨hyp, hyY⟩⟩
                  have hle2 : (p.1 ∩ Y).card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq (pair2 (hA.1 p hpA).1))
                  rcases (show (p.1 ∩ Y).card = 1 ∨ (p.1 ∩ Y).card = 2 by clear * - hge1 hle2; omega) with h1 | h2
                  · exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨hpA, hpc ▸ hf, h1⟩), hyp⟩, hpc⟩)
                  · exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hpA, hpc ▸ hf, h2⟩), hyp⟩, hpc⟩)
            have := congrArg Finset.card heq;rw [card_union_of_disjoint hdisj,hcT,hcA,hF0_4] at this;exact this
          have hsum4 : (∑ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card) +
              (∑ y ∈ Y, ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).card) = 24 := by
            rw [← sum_add_distrib,sum_congr rfl h1,sum_const,smul_eq_mul,hY6]
          have hsumA : ∑ y ∈ Y, ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).card = P + 2 := by
            have hdisj : Disjoint AF0Y AY2 := by
              rw [disjoint_left];intro p h1 h2;have c1 := (mem_filter.mp h1).2.2;have c2' := (mem_filter.mp h2).2.2; clear * - c1 c2'; omega
            calc ∑ y ∈ Y, ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).card
                = ∑ y ∈ Y, ∑ p ∈ AF0Y ∪ AY2, if y ∈ p.1 then 1 else 0 := sum_congr rfl fun y _ => b14_filter_card_eq_sum _ _
              _ = ∑ p ∈ AF0Y ∪ AY2, ∑ y ∈ Y, if y ∈ p.1 then 1 else 0 := sum_comm
              _ = ∑ p ∈ AF0Y ∪ AY2, (p.1 ∩ Y).card := sum_congr rfl fun p _ => (b14_inter_card_eq_sum _ _).symm
              _ = P + 2 := by
                  have hs1 : ∑ p ∈ AF0Y, (p.1 ∩ Y).card = ∑ _p ∈ AF0Y, 1 := sum_congr rfl fun p hp => (mem_filter.mp hp).2.2
                  have hs2 : ∑ p ∈ AY2, (p.1 ∩ Y).card = ∑ _p ∈ AY2, 2 := sum_congr rfl fun p hp => (mem_filter.mp hp).2.2
                  rw [sum_union hdisj,hs1,hs2,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hAF0Y_partW,hAY2_card,hp0_zero,hp1_zero]; clear * -; dsimp only [P]; omega
          clear * - hsum4 hsumA; omega
        have hB01_Y : tMin0 + tMin1 ≤ ∑ y ∈ Y, (({B0, B1} : Finset ↑(Triples M)).filter fun T => y ∈ T.1).card := by
          have h1 : ∑ y ∈ Y, (({B0, B1} : Finset ↑(Triples M)).filter fun T => y ∈ T.1).card =
              (B0.1 ∩ Y).card + (B1.1 ∩ Y).card := by
            have hne : B0 ≠ B1 := fun h => hB0_ne_B1 (congrArg Subtype.val h)
            calc ∑ y ∈ Y, (({B0, B1} : Finset ↑(Triples M)).filter fun T => y ∈ T.1).card
                = ∑ y ∈ Y, ∑ T ∈ ({B0, B1} : Finset ↑(Triples M)), if y ∈ T.1 then 1 else 0 :=
                  sum_congr rfl fun y _ => b14_filter_card_eq_sum _ _
              _ = ∑ T ∈ ({B0, B1} : Finset ↑(Triples M)), ∑ y ∈ Y, if y ∈ T.1 then 1 else 0 := sum_comm
              _ = ∑ T ∈ ({B0, B1} : Finset ↑(Triples M)), (T.1 ∩ Y).card :=
                  sum_congr rfl fun T _ => (b14_inter_card_eq_sum _ _).symm
              _ = (B0.1 ∩ Y).card + (B1.1 ∩ Y).card := sum_pair hne
          rw [h1]
          have h0 := hB_t B0 hxB0;have h1' := hB_t B1 hxB1;rw [← hpop0] at h0;rw [← hpop1] at h1'
          have h30 : 3 ≤ B0.1.card := (mem_filter.mp B0.2).2;have h31 : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2
          clear * - h0 h1' h30 h31; omega
        have hpt_td : ∀ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card +
            (({B0, B1} : Finset ↑(Triples M)).filter fun T => y ∈ T.1).card ≤ td M y := by
          intro y _;rw [← ti_card y]
          have hdisj : Disjoint (RF0.filter fun T => y ∈ T.1) (({B0, B1} : Finset ↑(Triples M)).filter fun T => y ∈ T.1) := by
            rw [disjoint_left];intro T h1 h2
            have hcF := (mem_filter.mp (mem_filter.mp h1).1).2
            rcases (show T = B0 ∨ T = B1 by simpa using (mem_filter.mp h2).1) with rfl | rfl
            · exact (mem_sdiff.mp hcF).2 (by rw [hB0c];simp [U0])
            · exact (mem_sdiff.mp hcF).2 (by rw [hB1c];simp [U0])
          have hsub : (RF0.filter fun T => y ∈ T.1) ∪ (({B0, B1} : Finset ↑(Triples M)).filter fun T => y ∈ T.1) ⊆ ti (M := M) y := by
            intro T hT;rcases mem_union.mp hT with h | h <;> exact mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp h).2⟩
          have := card_le_card hsub;rw [card_union_of_disjoint hdisj] at this;exact this
        have hsum_td := sum_le_sum hpt_td
        rw [sum_add_distrib] at hsum_td; clear * - hsum_td hF0_Y hB01_Y; omega
      have hY_used : 24 + (tMin0 + tMin1) ≤ ∑ y ∈ Y, (used c A y).card := by
        have hpt : ∀ y ∈ Y, 4 + (used c A y ∩ {i0, i1}).card ≤ (used c A y).card := fun y hyY => by
          have hdisj : Disjoint F0 (used c A y ∩ {i0, i1}) := by
            rw [disjoint_left];intro col h1 h2
            exact (mem_sdiff.mp h1).2 (by rcases (show col = i0 ∨ col = i1 by simpa using (mem_inter.mp h2).2) with rfl | rfl <;> simp [U0])
          have := card_le_card (union_subset (hfullY y hyY) inter_subset_left : F0 ∪ (used c A y ∩ {i0, i1}) ⊆ used c A y)
          rw [card_union_of_disjoint hdisj,hF0_4] at this;exact this
        have hsum_u01 : tMin0 + tMin1 ≤ ∑ y ∈ Y, (used c A y ∩ {i0, i1}).card := by
          have hsplit : ∑ y ∈ Y, (used c A y ∩ {i0, i1}).card =
              (Y.filter fun y => i0 ∈ used c A y).card + (Y.filter fun y => i1 ∈ used c A y).card := by
            calc ∑ y ∈ Y, (used c A y ∩ {i0, i1}).card
                = ∑ y ∈ Y, ((if i0 ∈ used c A y then 1 else 0) + (if i1 ∈ used c A y then 1 else 0)) :=
                  sum_congr rfl fun y _ => by
                    by_cases h0 : i0 ∈ used c A y <;> by_cases h1 : i1 ∈ used c A y
                    · have : used c A y ∩ {i0, i1} = {i0, i1} := by ext j;simp;rintro (rfl | rfl) <;> assumption
                      rw [this,card_pair hi01];simp [h0,h1]
                    · have : used c A y ∩ {i0, i1} = {i0} := by
                        ext j;simp only [mem_inter,mem_insert,mem_singleton];constructor
                        · rintro ⟨hj, rfl | rfl⟩
                          · rfl
                          · exact (h1 hj).elim
                        · rintro rfl;exact ⟨h0, Or.inl rfl⟩
                      rw [this,card_singleton];simp [h0,h1]
                    · have : used c A y ∩ {i0, i1} = {i1} := by
                        ext j;simp only [mem_inter,mem_insert,mem_singleton];constructor
                        · rintro ⟨hj, rfl | rfl⟩
                          · exact (h0 hj).elim
                          · rfl
                        · rintro rfl;exact ⟨h1, Or.inr rfl⟩
                      rw [this,card_singleton];simp [h0,h1]
                    · have : used c A y ∩ {i0, i1} = ∅ := by
                        ext j;simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
                        rintro ⟨hj, rfl | rfl⟩;exact h0 hj;exact h1 hj
                      rw [this,card_empty];simp [h0,h1]
              _ = _ := by rw [sum_add_distrib,← sum_filter,← sum_filter,card_eq_sum_ones,card_eq_sum_ones]
          rw [hsplit]
          have h0 : tMin0 ≤ (Y.filter fun y => i0 ∈ used c A y).card := by
            have hsub : B0.1 ∩ Y ⊆ Y.filter fun y => i0 ∈ used c A y := fun y hy =>
              mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B0, (mem_inter.mp hy).1, hB0c⟩)⟩
            have h3 : 3 ≤ B0.1.card := (mem_filter.mp B0.2).2
            have hbt := hB_t B0 hxB0;rw [← hpop0] at hbt;have hcl := card_le_card hsub; clear * - h3 hbt hcl; dsimp only [tMin0]; omega
          have h1 : tMin1 ≤ (Y.filter fun y => i1 ∈ used c A y).card := by
            have hsub : B1.1 ∩ Y ⊆ Y.filter fun y => i1 ∈ used c A y := fun y hy =>
              mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B1, (mem_inter.mp hy).1, hB1c⟩)⟩
            have h3 : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2
            have hbt := hB_t B1 hxB1;rw [← hpop1] at hbt;have hcl := card_le_card hsub; clear * - h3 hbt hcl; dsimp only [tMin1]; omega
          clear * - h0 h1; omega
        have hsum := sum_le_sum hpt;rw [sum_add_distrib,sum_const,smul_eq_mul,hY6] at hsum; clear * - hsum hsum_u01; omega
      rw [sum_add_distrib,sum_add_distrib] at hY_sum_11
      clear * - hY_sum_11 hsum_rdegY htd_Y_ge hY_used
      generalize need2 = _n2 at hsum_rdegY ⊢; generalize eRYW = _eR at hsum_rdegY ⊢
      generalize tMin0 = _t0 at htd_Y_ge hY_used ⊢; generalize tMin1 = _t1 at htd_Y_ge hY_used ⊢
      omega
    have hP_le16 : P ≤ 16 := by
      have : P ≤ 12 := by
        have h2 := hv2.1;have h3 := hv3.1;have h4 := hv4.1
        have hle4 : ∀ a b c d, mp0 a b c d ≤ 4 := fun a b c d => by clear * -; unfold mp0; dsimp only; split_ifs <;> omega
        have hm2 := hle4 (1 + b2n (bit m0 2) + b2n (bit m1 2)) 1 (degW ew 2) 0
        have hm3 := hle4 (1 + b2n (bit m0 3) + b2n (bit m1 3)) 1 (degW ew 3) 0
        have hm4 := hle4 (1 + b2n (bit m0 4) + b2n (bit m1 4)) 1 (degW ew 4) 0
        dsimp only [P]; clear * - h2 h3 h4 hm2 hm3 hm4; omega
      clear * - this; omega
    have hRF0_le_maxR2 : RF0.card ≤ min (min 13 ((126 - sp2) / 6) - 3)
        (min ((22 - P +
          min 4 ((11 - r0 - (1 + b2n (bit m1 0)) - b2n (bit m1 0)) / 2) +
          min 4 ((11 - r1 - (1 + b2n (bit m0 1)) - b2n (bit m0 1)) / 2) +
          min (4 - p2) ((10 - r2 - (1 + b2n (bit m0 2) + b2n (bit m1 2)) - (1 + b2n (bit m0 2) + b2n (bit m1 2)) - p2) / 2) +
          min (4 - p3) ((10 - r3 - (1 + b2n (bit m0 3) + b2n (bit m1 3)) - (1 + b2n (bit m0 3) + b2n (bit m1 3)) - p3) / 2) +
          min (4 - p4) ((10 - r4 - (1 + b2n (bit m0 4) + b2n (bit m1 4)) - (1 + b2n (bit m0 4) + b2n (bit m1 4)) - p4) / 2)) / 3) 12) := by
      have hT_ge : RF0.card + 3 ≤ (Triples M).card := by
        have hsum_all : ∑ i : I, csz c i = (Triples M).card := by
          unfold csz cblk
          have h1 := sum_group_colors (Triples M).attach (univ : Finset I) c (fun _ => 1)
          simp only [sum_const,smul_eq_mul,mul_one,mem_univ,filter_true,card_attach] at h1;exact h1
        have hsplit : ∑ i : I, csz c i = (∑ f ∈ F0, csz c f) + (∑ i ∈ U0, csz c i) := by
          rw [← sum_union disjoint_sdiff_self_left,sdiff_union_of_subset (subset_univ _)]
        have hU0_ge3 : 3 ≤ ∑ i ∈ U0, csz c i := by
          simp only [U0,sum_insert (show i0 ∉ ({i1,i2} : Finset I) by simp [hi01,hi02]), sum_pair hi12]
          have h0 := hpos i0;have h1 := hpos i1;have h2 := hpos i2; clear * - h0 h1 h2; omega
        rw [hRF0_card]; clear * - hsum_all hsplit hU0_ge3; omega
      have hT_13 : (Triples M).card ≤ 13 := by
        have hbud : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by convert QuadFrame.budget hL
        obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
        have hq : 1 ≤ (L.filter fun b => b.card = 4).card := Finset.one_le_card.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
        have hle := triples_card_le_large hM; clear * - hbud hq hle; omega
      have hpd_6T : sp2 + 6 * (Triples M).card ≤ 126 := by
        have h1 := sum_pd_add_6m_6q_le_132 hL hM
        have h2 := triples_card_le_large hM
        obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
        have hq : 1 ≤ (L.filter fun b => b.card = 4).card := Finset.one_le_card.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
        clear * - h1 h2 hq hsp2_le; generalize sp2 = _sp2 at hsp2_le ⊢; omega
      have hF0_Y : ∑ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card = 22 - P := by
        have h1 : ∀ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card + ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).card = 4 := by
          intro y hyY
          let cT := (RF0.filter fun T => y ∈ T.1).image c
          let cA := ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).image Prod.snd
          have hcT : cT.card = (RF0.filter fun T => y ∈ T.1).card := card_image_of_injOn fun T hT U hU heq => by
            by_contra hne;exact hc T U hne ⟨y, mem_inter.mpr ⟨(mem_filter.mp hT).2, (mem_filter.mp hU).2⟩⟩ heq
          have hcA : cA.card = ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).card := card_image_of_injOn fun p hp q hq heq => by
            by_contra hne
            have hpA : p ∈ A := by rcases mem_union.mp (mem_filter.mp hp).1 with h | h <;> exact (mem_filter.mp h).1
            have hqA : q ∈ A := by rcases mem_union.mp (mem_filter.mp hq).1 with h | h <;> exact (mem_filter.mp h).1
            exact disjoint_left.mp ((hA.2 p hpA q hqA hne).2 heq) (mem_filter.mp hp).2 (mem_filter.mp hq).2
          have hdisj : Disjoint cT cA := by
            rw [disjoint_left];intro col h1 h2
            obtain ⟨T, hT, rfl⟩ := mem_image.mp h1;obtain ⟨p, hp, hpc⟩ := mem_image.mp h2
            have hpA : p ∈ A := by rcases mem_union.mp (mem_filter.mp hp).1 with h | h <;> exact (mem_filter.mp h).1
            exact disjoint_left.mp ((hA.1 p hpA).2 T hpc.symm) (mem_filter.mp hT).2 (mem_filter.mp hp).2
          have heq : cT ∪ cA = F0 := by
            ext col;constructor
            · intro hcol;rcases mem_union.mp hcol with h1 | h2
              · obtain ⟨T, hT, rfl⟩ := mem_image.mp h1;exact (mem_filter.mp (mem_filter.mp hT).1).2
              · obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
                rcases mem_union.mp (mem_filter.mp hp).1 with h | h <;> exact (mem_filter.mp h).2.1
            · intro hf
              rcases mem_union.mp (hfullY y hyY col hf) with ht | hp
              · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp ht
                exact mem_union_left _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTc ▸ hf⟩, hyT⟩, hTc⟩)
              · obtain ⟨p, hpA, hyp, hpc⟩ := mem_pc.mp hp
                have hge1 : 1 ≤ (p.1 ∩ Y).card := Finset.one_le_card.mpr ⟨y, mem_inter.mpr ⟨hyp, hyY⟩⟩
                have hle2 : (p.1 ∩ Y).card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq (pair2 (hA.1 p hpA).1))
                rcases (show (p.1 ∩ Y).card = 1 ∨ (p.1 ∩ Y).card = 2 by clear * - hge1 hle2; omega) with h1 | h2
                · exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨hpA, hpc ▸ hf, h1⟩), hyp⟩, hpc⟩)
                · exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hpA, hpc ▸ hf, h2⟩), hyp⟩, hpc⟩)
          have := congrArg Finset.card heq;rw [card_union_of_disjoint hdisj,hcT,hcA,hF0_4] at this;exact this
        have hsum4 : (∑ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card) +
            (∑ y ∈ Y, ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).card) = 24 := by
          rw [← sum_add_distrib,sum_congr rfl h1,sum_const,smul_eq_mul,hY6]
        have hsumA : ∑ y ∈ Y, ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).card = P + 2 := by
          have hdisj : Disjoint AF0Y AY2 := by
            rw [disjoint_left];intro p h1 h2;have c1 := (mem_filter.mp h1).2.2;have c2' := (mem_filter.mp h2).2.2; clear * - c1 c2'; omega
          calc ∑ y ∈ Y, ((AF0Y ∪ AY2).filter fun p => y ∈ p.1).card
              = ∑ y ∈ Y, ∑ p ∈ AF0Y ∪ AY2, if y ∈ p.1 then 1 else 0 := sum_congr rfl fun y _ => b14_filter_card_eq_sum _ _
            _ = ∑ p ∈ AF0Y ∪ AY2, ∑ y ∈ Y, if y ∈ p.1 then 1 else 0 := sum_comm
            _ = ∑ p ∈ AF0Y ∪ AY2, (p.1 ∩ Y).card := sum_congr rfl fun p _ => (b14_inter_card_eq_sum _ _).symm
            _ = P + 2 := by
                have hs1 : ∑ p ∈ AF0Y, (p.1 ∩ Y).card = ∑ _p ∈ AF0Y, 1 := sum_congr rfl fun p hp => (mem_filter.mp hp).2.2
                have hs2 : ∑ p ∈ AY2, (p.1 ∩ Y).card = ∑ _p ∈ AY2, 2 := sum_congr rfl fun p hp => (mem_filter.mp hp).2.2
                rw [sum_union hdisj,hs1,hs2,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hAF0Y_partW,hAY2_card,hp0_zero,hp1_zero]; clear * -; dsimp only [P]; omega
        clear * - hsum4 hsumA; omega
      have hu0_0 : 1 + b2n (bit m1 0) ≤ (used c A w0 ∩ U0).card := by
        rw [hm1_bits.2.1]
        have hi0_in : i0 ∈ used c A w0 ∩ U0 := mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp0, by simp, rfl⟩), by simp [U0]⟩
        by_cases h : w0 ∈ B1.1
        · have hi1_in : i1 ∈ used c A w0 ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B1, h, hB1c⟩), by simp [U0]⟩
          have := card_le_card (insert_subset hi0_in (singleton_subset_iff.mpr hi1_in));rw [card_pair hi01] at this;simp [b2n,h];exact this
        · simp only [b2n,h,decide_false,↓reduceIte,Nat.add_zero];exact Finset.one_le_card.mpr ⟨i0, hi0_in⟩
      have hu0_1 : 1 + b2n (bit m0 1) ≤ (used c A w1 ∩ U0).card := by
        rw [hm0_bits.2.2.1]
        have hi1_in : i1 ∈ used c A w1 ∩ U0 := mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩), by simp [U0]⟩
        by_cases h : w1 ∈ B0.1
        · have hi0_in : i0 ∈ used c A w1 ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, h, hB0c⟩), by simp [U0]⟩
          have := card_le_card (insert_subset hi1_in (singleton_subset_iff.mpr hi0_in));rw [card_pair hi01.symm] at this;simp [b2n,h];exact this
        · simp only [b2n,h,decide_false,↓reduceIte,Nat.add_zero];exact Finset.one_le_card.mpr ⟨i1, hi1_in⟩
      have hu0_234 : ∀ w ∈ W234, 1 + b2n (decide (w ∈ B0.1)) + b2n (decide (w ∈ B1.1)) ≤ (used c A w ∩ U0).card := by
        intro w hw
        have hwTx : w ∈ Tx.1 := by rw [hTx_eq];rcases (show w = w2 ∨ w = w3 ∨ w = w4 by simpa [W234] using hw) with rfl | rfl | rfl <;> simp
        have hi2_in : i2 ∈ used c A w ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨Tx, hwTx, hTxc⟩), by simp [U0]⟩
        by_cases h0 : w ∈ B0.1 <;> by_cases h1 : w ∈ B1.1
        · have hi0_in : i0 ∈ used c A w ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, h0, hB0c⟩), by simp [U0]⟩
          have hi1_in : i1 ∈ used c A w ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B1, h1, hB1c⟩), by simp [U0]⟩
          have := card_le_card (insert_subset hi0_in (insert_subset hi1_in (singleton_subset_iff.mpr hi2_in)))
          rw [card_insert_of_notMem (by simp [hi01,hi02]), card_pair hi12] at this;simp [b2n,h0,h1];exact this
        · have hi0_in : i0 ∈ used c A w ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, h0, hB0c⟩), by simp [U0]⟩
          have := card_le_card (insert_subset hi0_in (singleton_subset_iff.mpr hi2_in));rw [card_pair hi02] at this;simp [b2n,h0,h1];exact this
        · have hi1_in : i1 ∈ used c A w ∩ U0 := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B1, h1, hB1c⟩), by simp [U0]⟩
          have := card_le_card (insert_subset hi1_in (singleton_subset_iff.mpr hi2_in));rw [card_pair hi12] at this;simp [b2n,h0,h1];exact this
        · simp only [b2n,h0,h1,decide_false,↓reduceIte,Nat.add_zero];exact Finset.one_le_card.mpr ⟨i2, hi2_in⟩
      have hm0 := htdF_w_le w0 (b2n (bit m1 0)) 0 (1 + b2n (bit m1 0)) 0 r0 (by simp [W]) htdU_0 (Nat.zero_le _) hu0_0 hp0_zero.symm hr0_le
      have hm1 := htdF_w_le w1 (b2n (bit m0 1)) 0 (1 + b2n (bit m0 1)) 0 r1 (by simp [W]) htdU_1 (Nat.zero_le _) hu0_1 hp1_zero.symm hr1_le
      have hm2 := htdF_w_le w2 (1 + b2n (bit m0 2) + b2n (bit m1 2)) 1 (1 + b2n (bit m0 2) + b2n (bit m1 2)) p2 r2
        (by simp [W]) (by rw [hm0_bits.2.2.2.1,hm1_bits.2.2.2.1];exact htdU_234 w2 (by simp)) (hqd_ge w2 (by simp))
        (by rw [hm0_bits.2.2.2.1,hm1_bits.2.2.2.1];exact hu0_234 w2 (by simp [W234])) rfl (by by_cases h : 0 < p2 <;> simp [r2,h])
      have hm3 := htdF_w_le w3 (1 + b2n (bit m0 3) + b2n (bit m1 3)) 1 (1 + b2n (bit m0 3) + b2n (bit m1 3)) p3 r3
        (by simp [W]) (by rw [hm0_bits.2.2.2.2.1,hm1_bits.2.2.2.2.1];exact htdU_234 w3 (by simp)) (hqd_ge w3 (by simp))
        (by rw [hm0_bits.2.2.2.2.1,hm1_bits.2.2.2.2.1];exact hu0_234 w3 (by simp [W234])) rfl (by by_cases h : 0 < p3 <;> simp [r3,h])
      have hm4 := htdF_w_le w4 (1 + b2n (bit m0 4) + b2n (bit m1 4)) 1 (1 + b2n (bit m0 4) + b2n (bit m1 4)) p4 r4
        (by simp [W]) (by rw [hm0_bits.2.2.2.2.2,hm1_bits.2.2.2.2.2];exact htdU_234 w4 (by simp)) (hqd_ge w4 (by simp))
        (by rw [hm0_bits.2.2.2.2.2,hm1_bits.2.2.2.2.2];exact hu0_234 w4 (by simp [W234])) rfl (by by_cases h : 0 < p4 <;> simp [r4,h])
      have hW_tdF : ∑ w ∈ W, (RF0.filter fun T => w ∈ T.1).card =
          (RF0.filter fun T => w0 ∈ T.1).card + (RF0.filter fun T => w1 ∈ T.1).card +
          (RF0.filter fun T => w2 ∈ T.1).card + (RF0.filter fun T => w3 ∈ T.1).card +
          (RF0.filter fun T => w4 ∈ T.1).card := by
        simp only [W,sum_insert (show w0 ∉ ({w1,w2,w3,w4} : B) by simp [hw01,hw02,hw03,hw04]),
          sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12,hw13,hw14]),
          sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23,hw24]),
          sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton];ac_rfl
      exact rf0_ny2_le hT_ge hT_13 hpd_6T hF0_Y htdF_sum hW_tdF hm0 hm1 (hm2.trans (by clear * -; omega)) (hm3.trans (by clear * -; omega)) (hm4.trans (by clear * -; omega))
    let maxR2 := min (min 13 ((126 - sp2) / 6) - 3)
      (min ((22 - P +
        min 4 ((11 - r0 - (1 + b2n (bit m1 0)) - b2n (bit m1 0)) / 2) +
        min 4 ((11 - r1 - (1 + b2n (bit m0 1)) - b2n (bit m0 1)) / 2) +
        min (4 - p2) ((10 - r2 - (1 + b2n (bit m0 2) + b2n (bit m1 2)) - (1 + b2n (bit m0 2) + b2n (bit m1 2)) - p2) / 2) +
        min (4 - p3) ((10 - r3 - (1 + b2n (bit m0 3) + b2n (bit m1 3)) - (1 + b2n (bit m0 3) + b2n (bit m1 3)) - p3) / 2) +
        min (4 - p4) ((10 - r4 - (1 + b2n (bit m0 4) + b2n (bit m1 4)) - (1 + b2n (bit m0 4) + b2n (bit m1 4)) - p4) / 2)) / 3) 12)
    have hpair_Y_ny2 : c2 tMin0 + c2 tMin1 + need2 + 1 + tbl4_e1 P maxR2 ≤ 15 := by
      have hsumQ_F : (A.filter fun p => p.2 = f1 ∧ (p.1 ∩ Y).card = 2).card +
          (A.filter fun p => p.2 = f2 ∧ (p.1 ∩ Y).card = 2).card +
          (A.filter fun p => p.2 = f3 ∧ (p.1 ∩ Y).card = 2).card +
          (A.filter fun p => p.2 = f4 ∧ (p.1 ∩ Y).card = 2).card = 1 := by
        rw [← hAY2_card]
        have hgrp := sum_group_colors AY2 F0 Prod.snd (fun _ => 1)
        simp only [sum_const,smul_eq_mul,mul_one] at hgrp
        rw [filter_true_of_mem (fun p hp => (mem_filter.mp hp).2.1)] at hgrp
        rw [← hgrp,hF0_vals]
        have hfeq : ∀ f ∈ F0, (AY2.filter fun p => p.2 = f) = A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 2 := by
          intro f hf;ext p;simp only [AY2,mem_filter];constructor
          · rintro ⟨⟨hpA, _, hc2⟩, rfl⟩;exact ⟨hpA, rfl, hc2⟩
          · rintro ⟨hpA, rfl, hc2⟩;exact ⟨⟨hpA, hf, hc2⟩, rfl⟩
        rw [sum_insert (by simp [hne12,hne13,hne14]), sum_insert (by simp [hne23,hne24]), sum_pair hne34,
            hfeq f1 (hmemF f1 (by simp)), hfeq f2 (hmemF f2 (by simp)),
            hfeq f3 (hmemF f3 (by simp)), hfeq f4 (hmemF f4 (by simp))]
        clear * -; omega
      have hkf_le3 : ∀ f ∈ F0, csz c f ≤ 3 := fun f hf => by
        have hdisj_Tf : (cblk c f : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := by
          intro T hT U hU hTU;by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨v, hvT, hvU⟩ := hnd
          exact hc T U hTU ⟨v, mem_inter.mpr ⟨hvT, hvU⟩⟩ ((mem_filter.mp hT).2.trans (mem_filter.mp hU).2.symm)
        have h3k : 3 * csz c f ≤ ((cblk c f).biUnion fun T => T.1).card := by
          rw [card_biUnion hdisj_Tf]
          calc 3 * csz c f = ∑ _T ∈ cblk c f, 3 := by rw [sum_const,smul_eq_mul,mul_comm];rfl
            _ ≤ ∑ T ∈ cblk c f, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
        have hxnot : x ∉ (cblk c f).biUnion fun T => T.1 := fun hx => by
          obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp hx
          exact (mem_sdiff.mp hf).2 (hux_eq ▸ mem_union_left _ (mem_tc.mpr ⟨T, hxT, (mem_filter.mp hT).2⟩))
        have hle11 : ((cblk c f).biUnion fun T => T.1).card ≤ 11 := by
          have := card_le_card (fun v hv => mem_erase.mpr ⟨fun h => hxnot (h ▸ hv), mem_univ v⟩ :
            ((cblk c f).biUnion fun T => T.1) ⊆ (univ : Finset V).erase x)
          rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at this;exact this
        clear * - h3k hle11; omega
      have hcc_f := fun f (hf : f ∈ F0) (hq1 : (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 2).card ≤ 1) =>
        cclg hL hM hc hA hY6 hdisjYW hxY hpart
          (by rw [hux_eq];exact (mem_sdiff.mp hf).2) (hpos f) (hkf_le3 f hf) (by clear * -; omega)
          (fun y hy => hfullY y hy f hf) hq1
      have hc1 := hcc_f f1 (hmemF f1 (by simp)) (by clear * - hsumQ_F; omega)
      have hc2 := hcc_f f2 (hmemF f2 (by simp)) (by clear * - hsumQ_F; omega)
      have hc3 := hcc_f f3 (hmemF f3 (by simp)) (by clear * - hsumQ_F; omega)
      have hc4 := hcc_f f4 (hmemF f4 (by simp)) (by clear * - hsumQ_F; omega)
      have htbl := te1s hDp (Rmax := maxR2) hc1.1 hc2.1 hc3.1 hc4.1 hc1.2.1 hc2.2.1 hc3.2.1 hc4.2.1
        ⟨hc1.2.2.1, hc1.2.2.2.1⟩ ⟨hc2.2.2.1, hc2.2.2.2.1⟩ ⟨hc3.2.2.1, hc3.2.2.2.1⟩ ⟨hc4.2.2.1, hc4.2.2.2.1⟩
        hc1.2.2.2.2.1 hc2.2.2.2.2.1 hc3.2.2.2.2.1 hc4.2.2.2.2.1
        hc1.2.2.2.2.2.1 hc2.2.2.2.2.2.1 hc3.2.2.2.2.2.1 hc4.2.2.2.2.2.1
        (by rw [hsumP_F,hp0_zero,hp1_zero,zero_add,zero_add];exact hP_le16) hsumQ_F
        (by rw [hR_sum_F];exact hRF0_le_maxR2) ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))
      rw [hsumP_F,hp0_zero,hp1_zero,zero_add,zero_add] at htbl
      let Hall : Finset B := ((insert B0 (insert B1 RF0)).image Subtype.val) ∪ E_YY ∪ (AY2.image Prod.fst)
      have hlinH : Linear Hall := fun a ha b hb hab => by
        have hmemM : ∀ e ∈ Hall, e ∈ M := fun e he => by
          rcases mem_union.mp he with h1 | hAY
          · rcases mem_union.mp h1 with hT | hE
            · obtain ⟨T, _, rfl⟩ := mem_image.mp hT;exact (mem_filter.mp T.2).1
            · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hE).1).1).1
          · obtain ⟨p, hp, rfl⟩ := mem_image.mp hAY;exact (mem_filter.mp (hA.1 p (mem_filter.mp hp).1).1).1
        exact QuadFrame.linear hL a (QuadCore.subset hM (hmemM a ha)) b (QuadCore.subset hM (hmemM b hb)) hab
      have hsum15 := sum_choose_two_inter_le hlinH Y
      rw [hY6,show (6 : Nat).choose 2 = 15 by decide] at hsum15
      have hdisj_TE : Disjoint ((insert B0 (insert B1 RF0)).image Subtype.val) E_YY := by
        rw [disjoint_left];intro b h1 h2
        obtain ⟨T, _, rfl⟩ := mem_image.mp h1
        have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
        have h2' := pair2 (mem_sdiff.mp (mem_filter.mp h2).1).1; clear * - h3 h2'; omega
      have hdisj_TA : Disjoint (((insert B0 (insert B1 RF0)).image Subtype.val) ∪ E_YY) (AY2.image Prod.fst) := by
        rw [disjoint_left];intro b h1 h2
        obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
        rcases mem_union.mp h1 with hT | hE
        · obtain ⟨T, _, hEq⟩ := mem_image.mp hT
          have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
          have h2' := pair2 (hA.1 p (mem_filter.mp hp).1).1;rw [hEq] at h3; clear * - h3 h2'; omega
        · exact (mem_sdiff.mp (mem_filter.mp hE).1).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, rfl⟩)
      rw [sum_union hdisj_TA,sum_union hdisj_TE] at hsum15
      have hEYY_sum : ∑ e ∈ E_YY, (e ∩ Y).card.choose 2 = E_YY.card := by
        calc ∑ e ∈ E_YY, (e ∩ Y).card.choose 2 = ∑ _e ∈ E_YY, 1 := sum_congr rfl fun e he => by
              rw [inter_eq_left.mpr (mem_filter.mp he).2,pair2 (mem_sdiff.mp (mem_filter.mp he).1).1];decide
          _ = E_YY.card := by rw [sum_const,smul_eq_mul,mul_one]
      have hAY2_sum : ∑ e ∈ AY2.image Prod.fst, (e ∩ Y).card.choose 2 = 1 := by
        have hinj : Set.InjOn Prod.fst (AY2 : Set Entry) := fun p hp q hq heq => by
          have hp' := Finset.mem_coe.mp hp;have hq' := Finset.mem_coe.mp hq
          by_contra hne;exact (hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).1 heq
        rw [sum_image hinj]
        calc ∑ p ∈ AY2, (p.1 ∩ Y).card.choose 2 = ∑ _p ∈ AY2, 1 := sum_congr rfl fun p hp => by
              rw [(mem_filter.mp hp).2.2];decide
          _ = 1 := by rw [sum_const,smul_eq_mul,hAY2_card]
      have hB0_not_RF0 : B0 ∉ RF0 := fun h => (mem_sdiff.mp (mem_filter.mp h).2).2 (by rw [hB0c];simp [U0])
      have hB1_not_RF0 : B1 ∉ RF0 := fun h => (mem_sdiff.mp (mem_filter.mp h).2).2 (by rw [hB1c];simp [U0])
      have hB0_ne_B1' : B0 ≠ B1 := fun h => hB0_ne_B1 (congrArg Subtype.val h)
      have hT_sum : ∑ b ∈ (insert B0 (insert B1 RF0)).image Subtype.val, (b ∩ Y).card.choose 2 =
          c2 (B0.1 ∩ Y).card + c2 (B1.1 ∩ Y).card +
          (∑ T ∈ cblk c f1, c2 (T.1 ∩ Y).card) + (∑ T ∈ cblk c f2, c2 (T.1 ∩ Y).card) +
          (∑ T ∈ cblk c f3, c2 (T.1 ∩ Y).card) + (∑ T ∈ cblk c f4, c2 (T.1 ∩ Y).card) := by
        rw [sum_image (fun _ _ _ _ h => Subtype.ext h),sum_insert (by simp [hB0_ne_B1',hB0_not_RF0]),
            sum_insert hB1_not_RF0]
        simp only [c2_eq_choose]
        have hgrp := sum_group_colors (Triples M).attach F0 c (fun T => (T.1 ∩ Y).card.choose 2)
        rw [← hgrp,hF0_vals,sum_insert (by simp [hne12,hne13,hne14]),
            sum_insert (by simp [hne23,hne24]), sum_pair hne34]
        clear * -; unfold cblk; omega
      have hB0_c2 := hc2_mono (show tMin0 ≤ (B0.1 ∩ Y).card by
        have hbt := hB_t B0 hxB0;rw [← hpop0] at hbt;have h3 : 3 ≤ B0.1.card := (mem_filter.mp B0.2).2; clear * - hbt h3; dsimp only [tMin0]; omega)
      have hB1_c2 := hc2_mono (show tMin1 ≤ (B1.1 ∩ Y).card by
        have hbt := hB_t B1 hxB1;rw [← hpop1] at hbt;have h3 : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2; clear * - hbt h3; dsimp only [tMin1]; omega)
      dsimp only [P] at *; clear * - hsum15 hEYY_sum hAY2_sum hT_sum htbl hc1 hc2 hc3 hc4 hB0_c2 hB1_c2 hEYY_ge; generalize need2 = _n2 at hEYY_ge ⊢; generalize maxR2 = _mr at htbl ⊢; omega
    have hleaf : cln2 m0 m1 ew p2 p3 p4 r0 r1 r2 r3 r4 = true := by
      unfold cln2
      have hc2_3 : ∀ a ≤ 3, c2 a ≤ 3 := fun a ha => by clear * - ha; interval_cases a <;> decide
      rw [if_neg (Nat.not_lt.mpr (Nat.add_le_add (hc2_3 _ (Nat.sub_le _ _)) (hc2_3 _ (Nat.sub_le _ _)))),
        if_neg (Nat.not_lt.mpr hru100),
        if_neg (fun h => (Bool.or_eq_true _ _ |>.mp h).elim (fun h1 => Nat.not_lt.mpr (hsp2_le.trans hsum72) (of_decide_eq_true h1)) (fun h2 => Nat.not_lt.mpr hhb14 (of_decide_eq_true h2)))]
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨hR_lo.trans hRF0_le_maxR2, hpair_Y_ny2⟩
    have htrue := cny2s hDp hm0_bits.1 hm1_bits.1 (by rw [hm1_bits.2.2.1];exact decide_eq_false hw1B1) hm1_28
      hpop1_le4 hord_pop hov_le1 hew_bits.1 hdisj_ew hv2.1 hv3.1 hv4.1 hr2_b.1 hr3_b.1 hr4_b.1 hleaf
    rw [hG1.1 m0 hm0_canon] at htrue
    exact Bool.false_ne_true htrue
  · obtain ⟨f, hfx, y1, hy1, y2, hy2, hp⟩ := hhay
    have hfF0 : f ∈ F0 := mem_sdiff.mpr ⟨mem_univ _, by rw [← hux_eq]; exact hfx⟩
    have hy1_5 : y1 ∈ Y5 := mem_filter.mpr ⟨hy1, f, hfF0, y2, hy2, hp⟩
    have hpos5 : 0 < Y5.card := card_pos.mpr ⟨y1, hy1_5⟩
    clear * - hY5_0 hpos5; omega

end B14C

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 B14Decide B14C
open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro hDp L M hL hM _h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq1 hhay ⟨hG1, hG2, hG3, hG4⟩
  let Y := nb (remaining M A) x
  have hY6 : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hxY : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  obtain ⟨q0, q1, hq01, hqeq⟩ := card_eq_two.mp hac
  have hq0_ai : q0 ∈ ai A x := by rw [hqeq];simp
  have hq1_ai : q1 ∈ ai A x := by rw [hqeq];simp
  have hq0A : q0 ∈ A := (mem_filter.mp hq0_ai).1
  have hq1A : q1 ∈ A := (mem_filter.mp hq1_ai).1
  have hxq0 : x ∈ q0.1 := (mem_filter.mp hq0_ai).2
  have hxq1 : x ∈ q1.1 := (mem_filter.mp hq1_ai).2
  obtain ⟨w0, hw0x, hq0_1⟩ := ends (pair2 (hA.1 q0 hq0A).1) hxq0
  obtain ⟨w1, hw1x, hq1_1⟩ := ends (pair2 (hA.1 q1 hq1A).1) hxq1
  let i0 := q0.2;let i1 := q1.2
  have hp0 : (({x, w0} : B), i0) ∈ A := (Prod.ext hq0_1.symm rfl : ({x, w0}, i0) = q0) ▸ hq0A
  have hp1 : (({x, w1} : B), i1) ∈ A := (Prod.ext hq1_1.symm rfl : ({x, w1}, i1) = q1) ▸ hq1A
  have hi01 : i0 ≠ i1 := fun h => disjoint_left.mp ((hA.2 q0 hq0A q1 hq1A hq01).2 h) hxq0 hxq1
  have hw01 : w0 ≠ w1 := fun h => (hA.2 q0 hq0A q1 hq1A hq01).1 (by rw [hq0_1,hq1_1,h])
  obtain ⟨Txb, hTxb_eq⟩ := card_eq_one.mp hq1
  have hTxb_in : Txb ∈ M.filter fun b => b.card = 4 ∧ x ∈ b := (by rw [hTxb_eq];simp)
  obtain ⟨hTxbM, hTxb4, hxTxb⟩ := mem_filter.mp hTxb_in
  let Tx : ↑(Triples M) := ⟨Txb, mem_filter.mpr ⟨hTxbM, by omega⟩⟩
  let i2 := c Tx
  have hTxc : c Tx = i2 := rfl
  have hi02 : i0 ≠ i2 := fun h => disjoint_left.mp ((hA.1 _ hp0).2 Tx h.symm) hxTxb (by simp)
  have hi12 : i1 ≠ i2 := fun h => disjoint_left.mp ((hA.1 _ hp1).2 Tx h.symm) hxTxb (by simp)
  let W := (univ : Finset V) \ insert x Y
  have hW5 : W.card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_insert_of_notMem hxY,hY6]
  have hw0W : w0 ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun h => by
    rcases mem_insert.mp h with rfl | hY
    · exact hw0x rfl
    · exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp0, rfl⟩)⟩
  have hw1W : w1 ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun h => by
    rcases mem_insert.mp h with rfl | hY
    · exact hw1x rfl
    · exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp1, rfl⟩)⟩
  have hTx_erase : (Txb.erase x).card = 3 := by rw [card_erase_of_mem hxTxb,hTxb4]
  obtain ⟨w2, w3, w4, hw23, hw24, hw34, hTx_er_eq⟩ := card_eq_three.mp hTx_erase
  have hTx_eq : Tx.1 = {x, w2, w3, w4} := by
    show Txb = {x, w2, w3, w4}
    rw [← insert_erase hxTxb,hTx_er_eq]
  have hTx_sub_W : Txb.erase x ⊆ W := fun v hv => by
    obtain ⟨hvx, hvT⟩ := mem_erase.mp hv
    refine mem_sdiff.mpr ⟨mem_univ v, fun h => ?_⟩
    rcases mem_insert.mp h with rfl | hY
    · exact hvx rfl
    · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple (T := Tx) hL hM hvx.symm hxTxb hvT (mem_sdiff.mp (mem_nb.mp hY)).1
  have hTx_disj_w01 : w0 ∉ Txb ∧ w1 ∉ Txb := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple (T := Tx) hL hM hw0x.symm hxTxb h (hA.1 _ hp0).1
    · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple (T := Tx) hL hM hw1x.symm hxTxb h (hA.1 _ hp1).1
  have hw2m : w2 ∈ Txb.erase x := (by rw [hTx_er_eq];simp)
  have hw3m : w3 ∈ Txb.erase x := (by rw [hTx_er_eq];simp)
  have hw4m : w4 ∈ Txb.erase x := (by rw [hTx_er_eq];simp)
  have hw2x : w2 ≠ x := (mem_erase.mp hw2m).1
  have hw3x : w3 ≠ x := (mem_erase.mp hw3m).1
  have hw4x : w4 ≠ x := (mem_erase.mp hw4m).1
  have hw02 : w0 ≠ w2 := fun h => hTx_disj_w01.1 (h ▸ (mem_erase.mp hw2m).2)
  have hw03 : w0 ≠ w3 := fun h => hTx_disj_w01.1 (h ▸ (mem_erase.mp hw3m).2)
  have hw04 : w0 ≠ w4 := fun h => hTx_disj_w01.1 (h ▸ (mem_erase.mp hw4m).2)
  have hw12 : w1 ≠ w2 := fun h => hTx_disj_w01.2 (h ▸ (mem_erase.mp hw2m).2)
  have hw13 : w1 ≠ w3 := fun h => hTx_disj_w01.2 (h ▸ (mem_erase.mp hw3m).2)
  have hw14 : w1 ≠ w4 := fun h => hTx_disj_w01.2 (h ▸ (mem_erase.mp hw4m).2)
  have hWeq : W = {w0, w1, w2, w3, w4} := by
    have hsub : ({w0, w1, w2, w3, w4} : B) ⊆ W := fun v hv => by
      rcases (show v = w0 ∨ v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hv) with rfl | rfl | rfl | rfl | rfl
      · exact hw0W
      · exact hw1W
      · exact hTx_sub_W hw2m
      · exact hTx_sub_W hw3m
      · exact hTx_sub_W hw4m
    have hc5 : ({w0, w1, w2, w3, w4} : B).card = 5 := by
      simp [hw01,hw02,hw03,hw04,hw12,hw13,hw14,hw23,hw24,hw34]
    exact (eq_of_subset_of_card_le hsub (by rw [hc5,hW5])).symm
  obtain ⟨B0, hB0⟩ := card_pos.mp (hpos i0)
  obtain ⟨B1, hB1⟩ := card_pos.mp (hpos i1)
  have hB0c : c B0 = i0 := (mem_filter.mp hB0).2
  have hB1c : c B1 = i1 := (mem_filter.mp hB1).2
  have s5 (a b c d e c' d' e' : V)
      (h1 : c = c' ∨ c = d' ∨ c = e') (h2 : d = c' ∨ d = d' ∨ d = e') (h3 : e = c' ∨ e = d' ∨ e = e')
      (h4 : c' = c ∨ c' = d ∨ c' = e) (h5 : d' = c ∨ d' = d ∨ d' = e) (h6 : e' = c ∨ e' = d ∨ e' = e) :
      ({a, b, c, d, e} : B) = {a, b, c', d', e'} := by
    ext z;simp only [mem_insert,mem_singleton];constructor
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases h1 with rfl|rfl|rfl <;> simp
      · rcases h2 with rfl|rfl|rfl <;> simp
      · rcases h3 with rfl|rfl|rfl <;> simp
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases h4 with rfl|rfl|rfl <;> simp
      · rcases h5 with rfl|rfl|rfl <;> simp
      · rcases h6 with rfl|rfl|rfl <;> simp
  have s4 (a c d e c' d' e' : V)
      (h1 : c = c' ∨ c = d' ∨ c = e') (h2 : d = c' ∨ d = d' ∨ d = e') (h3 : e = c' ∨ e = d' ∨ e = e')
      (h4 : c' = c ∨ c' = d ∨ c' = e) (h5 : d' = c ∨ d' = d ∨ d' = e) (h6 : e' = c ∨ e' = d ∨ e' = e) :
      ({a, c, d, e} : B) = {a, c', d', e'} := by
    ext z;simp only [mem_insert,mem_singleton];constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact Or.inl rfl
      · rcases h1 with rfl|rfl|rfl <;> simp
      · rcases h2 with rfl|rfl|rfl <;> simp
      · rcases h3 with rfl|rfl|rfl <;> simp
    · rintro (rfl|rfl|rfl|rfl)
      · exact Or.inl rfl
      · rcases h4 with rfl|rfl|rfl <;> simp
      · rcases h5 with rfl|rfl|rfl <;> simp
      · rcases h6 with rfl|rfl|rfl <;> simp
  have hsw01 : ({w0, w1, w2, w3, w4} : B) = {w1, w0, w2, w3, w4} := by
    ext z;simp only [mem_insert,mem_singleton]
    exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
  have hrun2 : ∀ (a0 a1 v2 v3 v4 : V) (j0 j1 : I) (T0 T1 : ↑(Triples M)),
      a0 ≠ a1 → a0 ≠ v2 → a0 ≠ v3 → a0 ≠ v4 → a1 ≠ v2 → a1 ≠ v3 → a1 ≠ v4 →
      v2 ≠ v3 → v2 ≠ v4 → v3 ≠ v4 → a0 ≠ x → a1 ≠ x → v2 ≠ x → v3 ≠ x → v4 ≠ x →
      W = {a0, a1, v2, v3, v4} → j0 ≠ j1 → j0 ≠ i2 → j1 ≠ i2 →
      (({x, a0} : B), j0) ∈ A → (({x, a1} : B), j1) ∈ A →
      Tx.1 = {x, v2, v3, v4} → c T0 = j0 → c T1 = j1 →
      (T0.1 ∩ {a0, a1, v2, v3, v4}).card ≤ (T1.1 ∩ {a0, a1, v2, v3, v4}).card →
      v3 ∉ T0.1 → v4 ∉ T0.1 → False := by
    intro a0 a1 v2 v3 v4 j0 j1 T0 T1 ha01 ha02 ha03 ha04 ha12 ha13 ha14 hv23 hv24 hv34
      ha0x ha1x hv2x hv3x hv4x hWe hj01 hj02 hj12 hpa0 hpa1 hTxe hT0c hT1c hle hv30 hv40
    have hT1_ne_Tx : T1.1 ≠ Tx.1 := fun h => hj12 (hT1c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
    have hlin1 := QuadFrame.linear hL T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1)
      Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) hT1_ne_Tx
    have hno2_1 : ∀ {u v : V}, u ≠ v → u ∈ Tx.1 → v ∈ Tx.1 → u ∈ T1.1 → v ∈ T1.1 → False := fun huv huT hvT hu1 hv1 => by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨hu1, huT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1, hvT⟩)))
      rw [card_pair huv] at this;omega
    by_cases hv20 : v2 ∈ T0.1
    · by_cases hv41 : v4 ∈ T1.1
      · have hv31 : v3 ∉ T1.1 := fun h => hno2_1 hv34 (by rw [hTxe];simp) (by rw [hTxe];simp) h hv41
        have hs5 := s5 a0 a1 v2 v3 v4 v2 v4 v3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
        have hs4 := s4 x v2 v3 v4 v2 v4 v3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
        exact B14C.b14_core hDp hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
          ha01 ha02 ha04 ha03 ha12 ha14 ha13 hv24 hv23 hv34.symm ha0x ha1x hv2x hv4x hv3x
          (hWe.trans hs5) hj01 hj02 hj12 hpa0 hpa1 (hTxe.trans hs4) hTxc hT0c hT1c (by rw [← hs5];exact hle)
          hv40 hv30 hv31 (fun h => (h hv20).elim) hhay
      · exact B14C.b14_core hDp hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
          ha01 ha02 ha03 ha04 ha12 ha13 ha14 hv23 hv24 hv34 ha0x ha1x hv2x hv3x hv4x
          hWe hj01 hj02 hj12 hpa0 hpa1 hTxe hTxc hT0c hT1c hle hv30 hv40 hv41 (fun h => (h hv20).elim) hhay
    · by_cases hv31 : v3 ∈ T1.1
      · have hv21 : v2 ∉ T1.1 := fun h => hno2_1 hv23 (by rw [hTxe];simp) (by rw [hTxe];simp) h hv31
        have hv41 : v4 ∉ T1.1 := fun h => hno2_1 hv34 (by rw [hTxe];simp) (by rw [hTxe];simp) hv31 h
        have hs5 := s5 a0 a1 v2 v3 v4 v3 v2 v4 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
        have hs4 := s4 x v2 v3 v4 v3 v2 v4 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
        exact B14C.b14_core hDp hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
          ha01 ha03 ha02 ha04 ha13 ha12 ha14 hv23.symm hv34 hv24 ha0x ha1x hv3x hv2x hv4x
          (hWe.trans hs5) hj01 hj02 hj12 hpa0 hpa1 (hTxe.trans hs4) hTxc hT0c hT1c (by rw [← hs5];exact hle)
          hv20 hv40 hv41 (fun _ => hv21) hhay
      · by_cases hv41 : v4 ∈ T1.1
        · have hv21 : v2 ∉ T1.1 := fun h => hno2_1 hv24 (by rw [hTxe];simp) (by rw [hTxe];simp) h hv41
          have hs5 := s5 a0 a1 v2 v3 v4 v4 v3 v2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
          have hs4 := s4 x v2 v3 v4 v4 v3 v2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
          exact B14C.b14_core hDp hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
            ha01 ha04 ha03 ha02 ha14 ha13 ha12 hv34.symm hv24.symm hv23.symm ha0x ha1x hv4x hv3x hv2x
            (hWe.trans hs5) hj01 hj02 hj12 hpa0 hpa1 (hTxe.trans hs4) hTxc hT0c hT1c (by rw [← hs5];exact hle)
            hv30 hv20 hv21 (fun _ => hv31) hhay
        · exact B14C.b14_core hDp hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
            ha01 ha02 ha03 ha04 ha12 ha13 ha14 hv23 hv24 hv34 ha0x ha1x hv2x hv3x hv4x
            hWe hj01 hj02 hj12 hpa0 hpa1 hTxe hTxc hT0c hT1c hle hv30 hv40 hv41 (fun _ => hv31) hhay
  have hrun : ∀ (a0 a1 : V) (j0 j1 : I) (T0 T1 : ↑(Triples M)),
      a0 ≠ a1 → a0 ≠ w2 → a0 ≠ w3 → a0 ≠ w4 → a1 ≠ w2 → a1 ≠ w3 → a1 ≠ w4 →
      a0 ≠ x → a1 ≠ x → W = {a0, a1, w2, w3, w4} →
      j0 ≠ j1 → j0 ≠ i2 → j1 ≠ i2 →
      (({x, a0} : B), j0) ∈ A → (({x, a1} : B), j1) ∈ A →
      c T0 = j0 → c T1 = j1 →
      (T0.1 ∩ {a0, a1, w2, w3, w4}).card ≤ (T1.1 ∩ {a0, a1, w2, w3, w4}).card → False := by
    intro a0 a1 j0 j1 T0 T1 ha01 ha02 ha03 ha04 ha12 ha13 ha14 ha0x ha1x hWe hj01 hj02 hj12 hpa0 hpa1 hT0c hT1c hle
    have hT0_ne_Tx : T0.1 ≠ Tx.1 := fun h => hj02 (hT0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
    have hlin := QuadFrame.linear hL T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1)
      Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) hT0_ne_Tx
    have hno2 : ∀ {u v : V}, u ≠ v → u ∈ Tx.1 → v ∈ Tx.1 → u ∈ T0.1 → v ∈ T0.1 → False := fun huv huT hvT hu0 hv0 => by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨hu0, huT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0, hvT⟩)))
      rw [card_pair huv] at this;omega
    by_cases c3 : w3 ∈ T0.1
    · have hc2 : w2 ∉ T0.1 := fun h => hno2 hw23 (by rw [hTx_eq];simp) (by rw [hTx_eq];simp) h c3
      have hc4 : w4 ∉ T0.1 := fun h => hno2 hw34 (by rw [hTx_eq];simp) (by rw [hTx_eq];simp) c3 h
      have hs5 := s5 a0 a1 w2 w3 w4 w3 w2 w4 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
      have hs4 := s4 x w2 w3 w4 w3 w2 w4 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
      exact hrun2 a0 a1 w3 w2 w4 j0 j1 T0 T1 ha01 ha03 ha02 ha04 ha13 ha12 ha14 hw23.symm hw34 hw24 ha0x ha1x hw3x hw2x hw4x
        (hWe.trans hs5) hj01 hj02 hj12 hpa0 hpa1 (hTx_eq.trans hs4) hT0c hT1c (by rw [← hs5];exact hle) hc2 hc4
    · by_cases c4 : w4 ∈ T0.1
      · have hc2 : w2 ∉ T0.1 := fun h => hno2 hw24 (by rw [hTx_eq];simp) (by rw [hTx_eq];simp) h c4
        have hs5 := s5 a0 a1 w2 w3 w4 w4 w3 w2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
        have hs4 := s4 x w2 w3 w4 w4 w3 w2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
        exact hrun2 a0 a1 w4 w3 w2 j0 j1 T0 T1 ha01 ha04 ha03 ha02 ha14 ha13 ha12 hw34.symm hw24.symm hw23.symm ha0x ha1x hw4x hw3x hw2x
          (hWe.trans hs5) hj01 hj02 hj12 hpa0 hpa1 (hTx_eq.trans hs4) hT0c hT1c (by rw [← hs5];exact hle) c3 hc2
      · exact hrun2 a0 a1 w2 w3 w4 j0 j1 T0 T1 ha01 ha02 ha03 ha04 ha12 ha13 ha14 hw23 hw24 hw34 ha0x ha1x hw2x hw3x hw4x
          hWe hj01 hj02 hj12 hpa0 hpa1 hTx_eq hT0c hT1c hle c3 c4
  by_cases hord : (B0.1 ∩ {w0, w1, w2, w3, w4}).card ≤ (B1.1 ∩ {w0, w1, w2, w3, w4}).card
  · exact hrun w0 w1 i0 i1 B0 B1 hw01 hw02 hw03 hw04 hw12 hw13 hw14 hw0x hw1x hWeq hi01 hi02 hi12 hp0 hp1 hB0c hB1c hord
  · exact hrun w1 w0 i1 i0 B1 B0 hw01.symm hw12 hw13 hw14 hw02 hw03 hw04 hw1x hw0x (hWeq.trans hsw01)
      hi01.symm hi12 hi02 hp1 hp0 hB1c hB0c (by rw [← hsw01];omega)
