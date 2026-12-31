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
private lemma bt2l (wMask badE S : Nat) (hS : S < 32)
    (hsub : sub5 S wMask = true) (hdisj : d10 (mF S) badE = true)
    (h7 : bit badE 7 = true) (h8 : bit badE 8 = true) (h9 : bit badE 9 = true) :
    bT2 wMask badE ≤ 3 - pop5 S := by
  rw [d10_iff] at hdisj
  have hS01 : bit S 0 = true → bit S 1 = true → bit badE 0 = false := by
    intro h0 h1;have := hdisj 0 (by omega);rw [bit_mF S (by omega) 0 (by omega)] at this
    simp [eA,eB,h0,h1] at this;exact this
  have hS02 : bit S 0 = true → bit S 2 = true → bit badE 1 = false := by
    intro h0 h2;have := hdisj 1 (by omega);rw [bit_mF S (by omega) 1 (by omega)] at this
    simp [eA,eB,h0,h2] at this;exact this
  have hS03 : bit S 0 = true → bit S 3 = true → bit badE 2 = false := by
    intro h0 h3;have := hdisj 2 (by omega);rw [bit_mF S (by omega) 2 (by omega)] at this
    simp [eA,eB,h0,h3] at this;exact this
  have hS04 : bit S 0 = true → bit S 4 = true → bit badE 3 = false := by
    intro h0 h4;have := hdisj 3 (by omega);rw [bit_mF S (by omega) 3 (by omega)] at this
    simp [eA,eB,h0,h4] at this;exact this
  have hS12 : bit S 1 = true → bit S 2 = true → bit badE 4 = false := by
    intro h1 h2;have := hdisj 4 (by omega);rw [bit_mF S (by omega) 4 (by omega)] at this
    simp [eA,eB,h1,h2] at this;exact this
  have hS13 : bit S 1 = true → bit S 3 = true → bit badE 5 = false := by
    intro h1 h3;have := hdisj 5 (by omega);rw [bit_mF S (by omega) 5 (by omega)] at this
    simp [eA,eB,h1,h3] at this;exact this
  have hS14 : bit S 1 = true → bit S 4 = true → bit badE 6 = false := by
    intro h1 h4;have := hdisj 6 (by omega);rw [bit_mF S (by omega) 6 (by omega)] at this
    simp [eA,eB,h1,h4] at this;exact this
  have hS23 : !(bit S 2 && bit S 3) = true := by
    have := hdisj 7 (by omega);rw [bit_mF S (by omega) 7 (by omega)] at this
    simp [eA,eB,h7] at this;simp [this]
  have hS24 : !(bit S 2 && bit S 4) = true := by
    have := hdisj 8 (by omega);rw [bit_mF S (by omega) 8 (by omega)] at this
    simp [eA,eB,h8] at this;simp [this]
  have hS34 : !(bit S 3 && bit S 4) = true := by
    have := hdisj 9 (by omega);rw [bit_mF S (by omega) 9 (by omega)] at this
    simp [eA,eB,h9] at this;simp [this]
  unfold sub5 at hsub;simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at hsub
  unfold bT2 pop5
  dsimp only
  have hbt : b2n true = 1 := rfl;have hbf : b2n false = 0 := rfl
  split_ifs with h0 h3 h2
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at h0
    have hs0 : bit S 0 = false := by cases h : bit S 0 <;> simp_all
    have hs1 : bit S 1 = false := by cases h : bit S 1 <;> simp_all
    have hs2 : bit S 2 = false := by cases h : bit S 2 <;> simp_all
    have hs3 : bit S 3 = false := by cases h : bit S 3 <;> simp_all
    have hs4 : bit S 4 = false := by cases h : bit S 4 <;> simp_all
    rw [hs0,hs1,hs2,hs3,hs4,hbf]
  · exact Nat.zero_le _
  ·
    have hns : ∀ (b0 b1 b2 b3 b4 : Bool),
        bit S 0 = b0 → bit S 1 = b1 → bit S 2 = b2 → bit S 3 = b3 → bit S 4 = b4 →
        b2n b0 + b2n b1 + b2n b2 + b2n b3 + b2n b4 ≤ 2 := by
      intro b0 b1 b2 b3 b4 e0 e1 e2 e3 e4
      by_contra hgt
      have h3ge : 3 ≤ b2n b0 + b2n b1 + b2n b2 + b2n b3 + b2n b4 := by omega
      have h23 : !(b2 && b3) = true := e2 ▸ e3 ▸ hS23
      have h24 : !(b2 && b4) = true := e2 ▸ e4 ▸ hS24
      have h34 : !(b3 && b4) = true := e3 ▸ e4 ▸ hS34
      have h234 : b2n b2 + b2n b3 + b2n b4 ≤ 1 := by
        cases b2 <;> cases b3 <;> cases b4 <;> simp_all [b2n]
      have hb_le (b : Bool) : b2n b ≤ 1 := by cases b <;> decide
      have hb0_1 := hb_le b0;have hb1_1 := hb_le b1
      have hb0 : b0 = true := by cases b0 with | false => simp only [hbf] at h3ge;omega | true => rfl
      have hb1 : b1 = true := by cases b1 with | false => simp only [hbf] at h3ge;omega | true => rfl
      have hb234 : b2 = true ∨ b3 = true ∨ b4 = true := by
        cases b2 <;> cases b3 <;> cases b4 <;> simp [b2n] at h3ge ⊢ <;> omega
      have hw0 : bit wMask 0 = true := by cases h : bit wMask 0 <;> simp_all
      have hw1 : bit wMask 1 = true := by cases h : bit wMask 1 <;> simp_all
      have he01 : bit badE 0 = false := hS01 (e0.trans hb0) (e1.trans hb1)
      rcases hb234 with hb2 | hb3 | hb4
      · have hw2 : bit wMask 2 = true := by cases h : bit wMask 2 <;> simp_all
        have he02 := hS02 (e0.trans hb0) (e2.trans hb2);have he12 := hS12 (e1.trans hb1) (e2.trans hb2)
        simp [hw0,hw1,hw2,he01,he02,he12] at h3
      · have hw3 : bit wMask 3 = true := by cases h : bit wMask 3 <;> simp_all
        have he03 := hS03 (e0.trans hb0) (e3.trans hb3);have he13 := hS13 (e1.trans hb1) (e3.trans hb3)
        simp [hw0,hw1,hw3,he01,he03,he13] at h3
      · have hw4 : bit wMask 4 = true := by cases h : bit wMask 4 <;> simp_all
        have he04 := hS04 (e0.trans hb0) (e4.trans hb4);have he14 := hS14 (e1.trans hb1) (e4.trans hb4)
        simp [hw0,hw1,hw4,he01,he04,he14] at h3
    have := hns _ _ _ _ _ rfl rfl rfl rfl rfl;omega
  ·
    have hns : b2n (bit S 0) + b2n (bit S 1) + b2n (bit S 2) + b2n (bit S 3) + b2n (bit S 4) ≤ 1 := by
      have hw (k : Nat) (hk : bit S k = true) :
          (k = 0 → bit wMask 0 = true) ∧ (k = 1 → bit wMask 1 = true) ∧
          (k = 2 → bit wMask 2 = true) ∧ (k = 3 → bit wMask 3 = true) ∧ (k = 4 → bit wMask 4 = true) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl;simp_all)
      by_contra hgt
      have h01 : !(bit S 0 && bit S 1) = true := by
        cases hs0 : bit S 0 <;> cases hs1 : bit S 1 <;> simp
        have hw0 := (hw 0 hs0).1 rfl;have hw1 := (hw 1 hs1).2.1 rfl
        have he := hS01 hs0 hs1;simp [hw0,hw1,he] at h2
      have h02 : !(bit S 0 && bit S 2) = true := by
        cases hs0 : bit S 0 <;> cases hs2 : bit S 2 <;> simp
        have hw0 := (hw 0 hs0).1 rfl;have hw2 := (hw 2 hs2).2.2.1 rfl
        have he := hS02 hs0 hs2;simp [hw0,hw2,he] at h2
      have h03 : !(bit S 0 && bit S 3) = true := by
        cases hs0 : bit S 0 <;> cases hs3 : bit S 3 <;> simp
        have hw0 := (hw 0 hs0).1 rfl;have hw3 := (hw 3 hs3).2.2.2.1 rfl
        have he := hS03 hs0 hs3;simp [hw0,hw3,he] at h2
      have h04 : !(bit S 0 && bit S 4) = true := by
        cases hs0 : bit S 0 <;> cases hs4 : bit S 4 <;> simp
        have hw0 := (hw 0 hs0).1 rfl;have hw4 := (hw 4 hs4).2.2.2.2 rfl
        have he := hS04 hs0 hs4;simp [hw0,hw4,he] at h2
      have h12 : !(bit S 1 && bit S 2) = true := by
        cases hs1 : bit S 1 <;> cases hs2 : bit S 2 <;> simp
        have hw1 := (hw 1 hs1).2.1 rfl;have hw2 := (hw 2 hs2).2.2.1 rfl
        have he := hS12 hs1 hs2;simp [hw1,hw2,he] at h2
      have h13 : !(bit S 1 && bit S 3) = true := by
        cases hs1 : bit S 1 <;> cases hs3 : bit S 3 <;> simp
        have hw1 := (hw 1 hs1).2.1 rfl;have hw3 := (hw 3 hs3).2.2.2.1 rfl
        have he := hS13 hs1 hs3;simp [hw1,hw3,he] at h2
      have h14 : !(bit S 1 && bit S 4) = true := by
        cases hs1 : bit S 1 <;> cases hs4 : bit S 4 <;> simp
        have hw1 := (hw 1 hs1).2.1 rfl;have hw4 := (hw 4 hs4).2.2.2.2 rfl
        have he := hS14 hs1 hs4;simp [hw1,hw4,he] at h2
      have hpair (a b : Bool) (h : !(a && b) = true) : b2n a + b2n b ≤ 1 := by
        cases a <;> cases b <;> simp_all [b2n]
      have p01 := hpair _ _ h01;have p02 := hpair _ _ h02;have p03 := hpair _ _ h03;have p04 := hpair _ _ h04
      have p12 := hpair _ _ h12;have p13 := hpair _ _ h13;have p14 := hpair _ _ h14
      have p23 := hpair _ _ hS23;have p24 := hpair _ _ hS24;have p34 := hpair _ _ hS34
      omega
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
private lemma t3l2 (hDp : DpB14Ok) {P R1 R2 : Nat} (hP : P ≤ 16) (hR1 : R1 ≤ 8) (h12 : R1 ≤ R2) (hR2 : R2 ≤ 12) :
    tbl4_3 P R2 ≤ tbl4_2 P R1 := by
  have h := List.all_eq_true.mp hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P (List.mem_range.mpr (by omega))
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
private lemma a_min_le (a b c : Nat) (h : b ≤ c) : min a b ≤ min a c := by omega
private lemma a_hrm (p r e : Nat) (hr : (if 0 < p then 5 else e) ≤ r) : (if 0 < p then 5 else 0) ≤ r := by
  by_cases hp : 0 < p <;> simp [hp] at hr ⊢ <;> omega
private lemma a_hrmd (p r e : Nat) (hr : (if 0 < p then 5 else e) ≤ r) : (if decide (0 < p) then 5 else 0) ≤ r := by
  by_cases hp : 0 < p <;> simp [hp] at hr ⊢ <;> omega
private lemma bool_not_false {b : Bool} (h : (!b) = false) : b = true := by cases b <;> simp_all
private lemma sub3_pop3 {a b : Nat} (h : sub3 a b = true) : pop3 a ≤ pop3 b := by
  unfold sub3 at h;unfold pop3
  have aux (x y : Bool) (hxy : (!x || y) = true) : b2n x ≤ b2n y := by
    cases x <;> cases y <;> simp_all [b2n]
  simp only [Bool.and_eq_true] at h
  have h0 := aux _ _ h.1.1;have h1 := aux _ _ h.1.2;have h2 := aux _ _ h.2
  omega
private lemma pop3_le_3 (a : Nat) : pop3 a ≤ 3 := by
  unfold pop3
  have h (x : Bool) : b2n x ≤ 1 := by cases x <;> decide
  have h0 := h (bit a 0);have h1 := h (bit a 1);have h2 := h (bit a 2);omega
private lemma degW_le_4 (ew k : Nat) : degW ew k ≤ 4 := by
  have hb (b : Bool) : b2n b ≤ 1 := by cases b <;> decide
  have h0 := hb (bit ew 0);have h1 := hb (bit ew 1);have h2 := hb (bit ew 2);have h3 := hb (bit ew 3)
  have h4 := hb (bit ew 4);have h5 := hb (bit ew 5);have h6 := hb (bit ew 6);have h7 := hb (bit ew 7)
  have h8 := hb (bit ew 8);have h9 := hb (bit ew 9)
  unfold degW
  split <;> omega
private lemma c2_mono {a b : Nat} (h : a ≤ b) : c2 a ≤ c2 b := by
  unfold c2
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
private lemma e_hhb (bm0 bm1 : Bool) (eRYW P t0 t1 tM0 tM1 e0 e1 e2 req0 req1 c2' : Nat)
    (he : eRYW ≤ 12 + P) (ht0 : tM0 ≤ t0) (ht1 : tM1 ≤ t1)
    (hr0 : (if bm0 then 6 else 0) ≤ req0) (hr1 : (if bm1 then 6 else 0) ≤ req1)
    (h : t0 + t1 + e0 + e1 + e2 + (max req0 (t0 + e0) + max req1 (t1 + e1) + c2') ≤ 12 + P - eRYW) :
    eRYW + (tM0 + tM1) + ((if bm0 then 6 else tM0) + (if bm1 then 6 else tM1)) ≤ 12 + P := by
  cases bm0 <;> cases bm1 <;> simp at hr0 hr1 ⊢ <;> omega
private lemma e_h15 (hDp : DpB14Ok) (mc2 : Bool) (a0 a1 b0 b1 ex P R : Nat)
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (hP : P ≤ 16) (hR : R ≤ 12)
    (hs : b0 + b1 + ex + (if mc2 = true then tbl4_2 P (min R 8) else tbl4_3 P R) ≤ 15) :
    a0 + a1 + tbl4_3 P R ≤ 15 := by
  have hd : tbl4_3 P R ≤ if mc2 = true then tbl4_2 P (min R 8) else tbl4_3 P R := by
    cases mc2
    · simp
    · simp only [↓reduceIte]
      exact t3l2 hDp hP (Nat.min_le_right _ _) (Nat.min_le_left _ _) hR
  omega
private lemma e_hsp_gen (spV exV rMV : Nat) (h1 : spV ≤ 72)
    (h2 : 3 + exV ≤ min 13 ((126 - spV) / 6))
    (h3 : rMV ≤ min 13 ((126 - spV) / 6) - 3 - exV) :
    3 + exV + rMV ≤ 13 ∧ spV ≤ min 72 (126 - 6 * (3 + exV + rMV)) := by omega
private lemma e_req_init (u0 u1 u2 u3 u4 c init a0 a1 a2 a3 a4 : Nat) :
    init ≤ (let r := if !bit u0 c then max init a0 else init
            let r := if !bit u1 c then max r a1 else r
            let r := if !bit u2 c then max r a2 else r
            let r := if !bit u3 c then max r a3 else r
            if !bit u4 c then max r a4 else r) := by
  have hstep (b : Bool) (x y : Nat) : x ≤ if b then max x y else x := by cases b <;> simp
  exact Nat.le_trans (hstep _ _ _) (Nat.le_trans (hstep _ _ _) (Nat.le_trans (hstep _ _ _) (Nat.le_trans (hstep _ _ _) (hstep _ _ _))))
private lemma e_sub_le (e P t c : Nat) (h : e + t + c ≤ 12 + P) : t + c ≤ 12 + P - e := by omega
private lemma e_ru_chain (tM r0 r1 r2 r3 r4 p0 p1 p2 p3 p4 nw0 nw1 nw2 nw3 nw4 b0 b1 b2 b3 b4 u0 u1 u2 u3 u4 : Nat)
    (h0 : b0 ≤ u0) (h1 : b1 ≤ u1) (h2 : b2 ≤ u2) (h3 : b3 ≤ u3) (h4 : b4 ≤ u4)
    (h100 : 39 + tM + (r0 + u0 + p0 + nw0) + (r1 + u1 + p1 + nw1) + (r2 + u2 + p2 + nw2) +
            (r3 + u3 + p3 + nw3) + (r4 + u4 + p4 + nw4) ≤ 100) :
    let ruBase := 39 + tM + (r0 + b0 + p0 + nw0) + (r1 + b1 + p1 + nw1) +
                  (r2 + b2 + p2 + nw2) + (r3 + b3 + p3 + nw3) + (r4 + b4 + p4 + nw4)
    let ru0 := ruBase + (u0 - b0)
    let ru1 := ru0 + (u1 - b1)
    let ru2 := ru1 + (u2 - b2)
    let ru3 := ru2 + (u3 - b3)
    let ru4 := ru3 + (u4 - b4)
    ruBase ≤ 100 ∧ ru0 ≤ 100 ∧ ru1 ≤ 100 ∧ ru2 ≤ 100 ∧ ru3 ≤ 100 ∧ ru4 ≤ 100 := by
  dsimp only;omega
private lemma e_sp_chain (r0 r1 r2 r3 r4 p0 p1 p2 p3 p4 nw0 nw1 nw2 nw3 nw4 na0b na1b na0 na1 na2 na3 na4 : Nat)
    (h0a : 1 + p0 ≤ na0b) (h0b : na0b ≤ na0) (h1a : 1 + p1 ≤ na1b) (h1b : na1b ≤ na1)
    (h2 : p2 ≤ na2) (h3 : p3 ≤ na3) (h4 : p4 ≤ na4) :
    let pdA := (r0 + 1 + p0 + nw0 + p0) + (r1 + 1 + p1 + nw1 + p1) +
               (r2 + p2 + nw2 + p2) + (r3 + p3 + nw3 + p3) + (r4 + p4 + nw4 + p4)
    let spBm := 14 + pdA + (na0b - (1 + p0)) + (na1b - (1 + p1))
    let pdU0 := 14 + pdA + (na0 - (1 + p0))
    let pdU1 := pdU0 + (na1 - (1 + p1))
    let pdU2 := pdU1 + (na2 - p2)
    let pdU3 := pdU2 + (na3 - p3)
    let sp := 14 + (r0 + na0 + nw0 + p0) + (r1 + na1 + nw1 + p1) +
              (r2 + na2 + nw2 + p2) + (r3 + na3 + nw3 + p3) + (r4 + na4 + nw4 + p4)
    14 + pdA ≤ spBm ∧ spBm ≤ pdU1 ∧ pdU0 ≤ sp ∧ pdU1 ≤ sp ∧ pdU2 ≤ sp ∧ pdU3 ≤ sp ∧ pdU3 + (na4 - p4) = sp := by
  dsimp only;omega
private lemma e_maxSp_mono (a b rMin : Nat) (h : a ≤ b) :
    min 72 (126 - 6 * (3 + b + rMin)) ≤ min 72 (126 - 6 * (3 + a + rMin)) := by omega
private lemma e_uh_le_uHi (a b : Nat) : min 7 (min a b) ≤ min 7 b := by omega
private lemma e_u_le_mx (u mf uh uHi : Nat) (hu3 : u ≤ 3) (h1 : u + mf ≤ uh) (h2 : uh ≤ uHi) :
    u ≤ min 3 (uHi - mf) := by omega
private lemma e_edge_uHi (ewB : Bool) (o a uh1 uh2 uHi1 uHi2 : Nat)
    (h1 : uh1 ≤ uHi1) (h2 : uh2 ≤ uHi2)
    (h : (!ewB || (o == 7 && 7 + a ≤ uh1 + uh2)) = true) :
    (ewB && uHi1 + uHi2 < 7) = false ∧ (ewB && o != 7) = false ∧ (ewB && uh1 + uh2 < 7 + a) = false := by
  cases ewB
  · simp
  · simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    simp only [Bool.true_and,bne_iff_ne,decide_eq_false_iff_not,not_lt,ne_eq]
    refine ⟨by omega, ?_, by omega⟩
    rw [h.1];decide
private lemma e_na_mono (a r1 r2 u1 u2 : Nat) (hr : r1 ≤ r2) (hu : u1 ≤ u2) :
    max a (2 * u1 + r1 - 11) ≤ max a (2 * u2 + r2 - 11) := by omega
private lemma e_na_mono_f (a f r u1 u2 : Nat) (hu : u1 ≤ u2) :
    max a (2 * u1 + r - 11) ≤ max (a + f) (2 * u2 + r - 11) := by omega
private lemma e_mt_mono (P rMin p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 td0 td1 td2 td3 td4 b0 b1 b2 b3 b4 u0 u1 u2 u3 u4 : Nat)
    (h0 : b0 ≤ u0) (h1 : b1 ≤ u1) (h2 : b2 ≤ u2) (h3 : b3 ≤ u3) (h4 : b4 ≤ u4)
    (hr : rMin ≤ (24 - P + (min (4 - p0) ((11 - r0 - u0 - td0 - p0) / 2) +
      min (4 - p1) ((11 - r1 - u1 - td1 - p1) / 2) +
      min (4 - p2) ((10 - r2 - u2 - td2 - p2) / 2) +
      min (4 - p3) ((10 - r3 - u3 - td3 - p3) / 2) +
      min (4 - p4) ((10 - r4 - u4 - td4 - p4) / 2))) / 3) :
    rMin ≤ (24 - P + (min (4 - p0) ((11 - r0 - b0 - td0 - p0) / 2) +
      min (4 - p1) ((11 - r1 - b1 - td1 - p1) / 2) +
      min (4 - p2) ((10 - r2 - b2 - td2 - p2) / 2) +
      min (4 - p3) ((10 - r3 - b3 - td3 - p3) / 2) +
      min (4 - p4) ((10 - r4 - b4 - td4 - p4) / 2))) / 3 := by
  have hd (c x y z w : Nat) (hxy : x ≤ y) : (c - y - z - w) / 2 ≤ (c - x - z - w) / 2 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left hxy c) z) w)
  have m0 := a_min_le (4 - p0) _ _ (hd (11 - r0) b0 u0 td0 p0 h0)
  have m1 := a_min_le (4 - p1) _ _ (hd (11 - r1) b1 u1 td1 p1 h1)
  have m2 := a_min_le (4 - p2) _ _ (hd (10 - r2) b2 u2 td2 p2 h2)
  have m3 := a_min_le (4 - p3) _ _ (hd (10 - r3) b3 u3 td3 p3 h3)
  have m4 := a_min_le (4 - p4) _ _ (hd (10 - r4) b4 u4 td4 p4 h4)
  exact Nat.le_trans hr (Nat.div_le_div_right (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m0 m1) m2) m3) m4) _))
private lemma e_mt_mono_r (P rMin p0 p1 p2 p3 p4 r0m r1m r2m r3m r4m r0 r1 r2 r3 r4 td0 td1 td2 td3 td4 b0 b1 b2 b3 b4 : Nat)
    (h0 : r0m ≤ r0) (h1 : r1m ≤ r1) (h2 : r2m ≤ r2) (h3 : r3m ≤ r3) (h4 : r4m ≤ r4)
    (hr : rMin ≤ (24 - P + (min (4 - p0) ((11 - r0 - b0 - td0 - p0) / 2) +
      min (4 - p1) ((11 - r1 - b1 - td1 - p1) / 2) +
      min (4 - p2) ((10 - r2 - b2 - td2 - p2) / 2) +
      min (4 - p3) ((10 - r3 - b3 - td3 - p3) / 2) +
      min (4 - p4) ((10 - r4 - b4 - td4 - p4) / 2))) / 3) :
    rMin ≤ (24 - P + (min (4 - p0) ((11 - r0m - b0 - td0 - p0) / 2) +
      min (4 - p1) ((11 - r1m - b1 - td1 - p1) / 2) +
      min (4 - p2) ((10 - r2m - b2 - td2 - p2) / 2) +
      min (4 - p3) ((10 - r3m - b3 - td3 - p3) / 2) +
      min (4 - p4) ((10 - r4m - b4 - td4 - p4) / 2))) / 3 := by
  have hd (c x y b t p : Nat) (hxy : x ≤ y) : (c - y - b - t - p) / 2 ≤ (c - x - b - t - p) / 2 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left hxy c) b) t) p)
  have m0 := a_min_le (4 - p0) _ _ (hd 11 r0m r0 b0 td0 p0 h0)
  have m1 := a_min_le (4 - p1) _ _ (hd 11 r1m r1 b1 td1 p1 h1)
  have m2 := a_min_le (4 - p2) _ _ (hd 10 r2m r2 b2 td2 p2 h2)
  have m3 := a_min_le (4 - p3) _ _ (hd 10 r3m r3 b3 td3 p3 h3)
  have m4 := a_min_le (4 - p4) _ _ (hd 10 r4m r4 b4 td4 p4 h4)
  exact Nat.le_trans hr (Nat.div_le_div_right (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m0 m1) m2) m3) m4) _))
private lemma e_minExT_le (m0 m1 csz2 : Nat)
    (hbadC : (!bit csz2 2 && ((!bit csz2 0 && pop5 (and5 m0 28) == 0) || (!bit csz2 1 && pop5 (and5 m1 28) == 0))) = false) :
    (if pop5 (and5 m0 28) == 0 && pop5 (and5 m1 28) == 0 then 1
     else if pop5 (and5 m0 28) == 0 || pop5 (and5 m1 28) == 0 then 1 else 0) ≤ pop3 csz2 := by
  unfold pop3
  cases hb0 : bit csz2 0 <;> cases hb1 : bit csz2 1 <;> cases hb2 : bit csz2 2 <;>
    cases hm0 : (pop5 (and5 m0 28) == 0) <;> cases hm1 : (pop5 (and5 m1 28) == 0) <;>
    simp [hb0,hb1,hb2,hm0,hm1,b2n] at hbadC ⊢
private lemma e_vrW_of_vW (tdw qdw buPop e fd ba p r : Nat)
    (he : e ≤ fd) (hr : (if 0 < p then 5 else e) ≤ r) (hv : vW tdw qdw buPop e ba p r = true) :
    vrW tdw qdw buPop fd ba p = true := by
  unfold vW at hv;unfold vrW
  by_cases hp : 0 < p
  · simp only [hp,↓reduceIte,decide_true,Bool.or_true,Bool.and_eq_true,decide_eq_true_eq] at hr hv ⊢
    obtain ⟨⟨⟨⟨he_r, hcap⟩, hnw⟩, hbu⟩, h11⟩ := hv
    have hc_le : min (min 9 (11 - 2 * tdw - qdw)) 8 ≤ min 8 (11 - 2 * tdw - qdw) := by omega
    have hsub : 11 - r - qdw + (min 8 (min 9 (11 - 2 * tdw - qdw)) - r) ≤
        11 - 5 - qdw + (min 8 (11 - 2 * tdw - qdw) - 5) := by omega
    have hdiv := Nat.div_le_div_right (c := 2) hsub
    refine ⟨⟨⟨by omega, ?_⟩, by omega⟩, by omega⟩
    rw [Bool.or_eq_true];exact Or.inr (decide_eq_true (by omega))
  · have hp0 : p = 0 := by omega
    subst hp0
    simp only [Nat.lt_irrefl,↓reduceIte,decide_false,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq] at hr hv ⊢
    obtain ⟨⟨⟨⟨he_r, hcap⟩, hnw⟩, hbu⟩, h11⟩ := hv
    cases h6 : (r == 6) <;> simp only [h6,Bool.false_eq_true,↓reduceIte] at hcap hbu
    · have hsub : 11 - r - qdw + (min 9 (min 9 (11 - 2 * tdw - qdw)) - r) ≤
          11 - 0 - qdw + (min 9 (11 - 2 * tdw - qdw) - 0) := by omega
      have hdiv := Nat.div_le_div_right (c := 2) hsub
      exact ⟨⟨⟨by omega, by simp⟩, by omega⟩, by omega⟩
    · have hsub : 11 - r - qdw + (min 8 (min 9 (11 - 2 * tdw - qdw)) - r) ≤
          11 - 0 - qdw + (min 9 (11 - 2 * tdw - qdw) - 0) := by omega
      have hdiv := Nat.div_le_div_right (c := 2) hsub
      exact ⟨⟨⟨by omega, by simp⟩, by omega⟩, by omega⟩
private lemma e_sr_step (p r e : Nat) (hr : (if 0 < p then 5 else e) ≤ r) :
    (if decide (0 < p) then 10 - e else e) ≤ r + (r - e) ∧
    (if decide (0 < p) then 5 - e else 0) ≤ r - e := by
  by_cases hp : 0 < p <;> simp [hp] at hr ⊢ <;> omega
private lemma e_sr_lo_step (p e fd : Nat) (he : e ≤ fd) (he4 : e ≤ 4) :
    5 * b2n (decide (0 < p)) + (if decide (0 < p) then 5 - fd else 0) ≤
    (if decide (0 < p) then 10 - e else e) ∧
    (if decide (0 < p) then 5 - fd else 0) ≤ (if decide (0 < p) then 5 - e else 0) := by
  by_cases hp : 0 < p <;> simp [hp,b2n] <;> omega
private lemma e_uHi_rel (tdw qdw p r : Nat) (hr : (if 0 < p then 5 else 0) ≤ r) :
    min (if r == 6 || 0 < p then 8 else 9) (11 - qdw - 2 * tdw) - r ≤
    min (if decide (0 < p) then 8 else 9) (11 - qdw - 2 * tdw) - (if decide (0 < p) then 5 else 0) ∧
    min 7 ((11 - qdw - r + (min (if r == 6 || 0 < p then 8 else 9) (11 - qdw - 2 * tdw) - r)) / 2) ≤
    min 7 ((11 - qdw - (if decide (0 < p) then 5 else 0) +
      (min (if decide (0 < p) then 8 else 9) (11 - qdw - 2 * tdw) - (if decide (0 < p) then 5 else 0))) / 2) := by
  by_cases hp : 0 < p
  · simp only [hp,↓reduceIte,decide_true,Bool.or_true] at hr ⊢
    constructor;· omega
    have h1 : 11 - qdw - r + (min 8 (11 - qdw - 2 * tdw) - r) ≤
        11 - qdw - 5 + (min 8 (11 - qdw - 2 * tdw) - 5) := by omega
    have h2 := Nat.div_le_div_right (c := 2) h1;omega
  · simp only [hp,↓reduceIte,decide_false,Bool.false_eq_true,Bool.or_false] at hr ⊢
    cases h6 : (r == 6) <;> simp only [h6,Bool.false_eq_true,↓reduceIte]
    · constructor;· omega
      have h1 : 11 - qdw - r + (min 9 (11 - qdw - 2 * tdw) - r) ≤
          11 - qdw - 0 + (min 9 (11 - qdw - 2 * tdw) - 0) := by omega
      have h2 := Nat.div_le_div_right (c := 2) h1;omega
    · constructor;· omega
      have h1 : 11 - qdw - r + (min 8 (11 - qdw - 2 * tdw) - r) ≤
          11 - qdw - 0 + (min 9 (11 - qdw - 2 * tdw) - 0) := by omega
      have h2 := Nat.div_le_div_right (c := 2) h1;omega
private lemma e_sp_ew (sr r0 nw0 r1 nw1 r2 nw2 r3 nw3 r4 nw4 p0 p1 p2 p3 p4 na0r na1r na0l na1l : Nat)
    (hsr : sr ≤ (r0 + nw0) + (r1 + nw1) + (r2 + nw2) + (r3 + nw3) + (r4 + nw4))
    (h0 : na0r ≤ na0l) (h1 : na1r ≤ na1l) :
    14 + sr + 2 + 2 * (p0 + p1 + p2 + p3 + p4) + ((na0r - (1 + p0)) + (na1r - (1 + p1))) ≤
    14 + ((r0 + 1 + p0 + nw0 + p0) + (r1 + 1 + p1 + nw1 + p1) + (r2 + p2 + nw2 + p2) +
          (r3 + p3 + nw3 + p3) + (r4 + p4 + nw4 + p4)) + (na0l - (1 + p0)) + (na1l - (1 + p1)) := by omega
private lemma e_ru_ew (tM sr r0 nw0 r1 nw1 r2 nw2 r3 nw3 r4 nw4 p0 p1 p2 p3 p4 b0 b1 b2 b3 b4 : Nat)
    (hsr : sr ≤ (r0 + nw0) + (r1 + nw1) + (r2 + nw2) + (r3 + nw3) + (r4 + nw4)) :
    39 + tM + sr + (b0 + b1 + b2 + b3 + b4) + (p0 + p1 + p2 + p3 + p4) ≤
    39 + tM + (r0 + b0 + p0 + nw0) + (r1 + b1 + p1 + nw1) +
    (r2 + b2 + p2 + nw2) + (r3 + b3 + p3 + nw3) + (r4 + b4 + p4 + nw4) := by omega
private lemma e_tt_le_cov (bm0 bm1 : Bool) (t0 t1 : Nat) (h0 : t0 ≤ 6) (h1 : t1 ≤ 6) :
    t0 + t1 ≤ (if bm0 then 6 else t0) + (if bm1 then 6 else t1) := by
  cases bm0 <;> cases bm1 <;> simp <;> omega
private lemma e_sum5_mul5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : Nat)
    (h0 : 5 * a0 + b0 ≤ c0) (h1 : 5 * a1 + b1 ≤ c1) (h2 : 5 * a2 + b2 ≤ c2) (h3 : 5 * a3 + b3 ≤ c3) (h4 : 5 * a4 + b4 ≤ c4) :
    5 * (a0 + a1 + a2 + a3 + a4) + (b0 + b1 + b2 + b3 + b4) ≤ c0 + c1 + c2 + c3 + c4 := by omega
private lemma e_m0_sp_ru (sumRNw sr P tM buPopSum e1 e2 e3 e4 maxSpAll : Nat)
    (hsr : sumRNw ≤ sr) (he : e1 ≤ e2)
    (hsp : 14 + sr + 2 + 2 * P + (e3 + e4) ≤ maxSpAll)
    (hru : 39 + tM + sr + buPopSum + P ≤ 100)
    (hhb : e2 + tM + tM ≤ 12 + P) :
    14 + (sumRNw + 2 + 2 * P) ≤ maxSpAll ∧
    39 + tM + (sumRNw + buPopSum + P) ≤ 100 ∧
    e1 + 2 * tM ≤ 12 + P ∧
    14 + (sumRNw + 2 + 2 * P) + e3 + e4 ≤ maxSpAll := by omega
private lemma cufp (m0 m1 badE bm csz2 P tMin0 tMin1 hb
    p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 nw0 nw1 nw2 nw3 nw4 td0 td1 td2 td3 td4 u0 u1 u2 u3 u4 sp t0 t1 : Nat)
    (hif3 : ¬(min 13 ((126 - sp) / 6) < 7 || min 13 ((126 - sp) / 6) < 3 + pop3 csz2) = true)
    (hif4 : ¬min (min 13 ((126 - sp) / 6) - 3 - pop3 csz2)
      (min ((24 - P + (min (4 - p0) ((11 - r0 - pop3 u0 - td0 - p0) / 2) +
        min (4 - p1) ((11 - r1 - pop3 u1 - td1 - p1) / 2) +
        min (4 - p2) ((10 - r2 - pop3 u2 - td2 - p2) / 2) +
        min (4 - p3) ((10 - r3 - pop3 u3 - td3 - p3) / 2) +
        min (4 - p4) ((10 - r4 - pop3 u4 - td4 - p4) / 2))) / 3) 12) < 4)
    (ht0_lo : tMin0 ≤ t0) (ht0_hi : t0 ≤ 4 - pop5 m0)
    (ht1_lo : tMin1 ≤ t1) (ht1_hi : t1 ≤ 4 - pop5 m1)
    (hu_used : c2 t0 + c2 t1 +
      (c2 (if bit csz2 0 = true then bT2 (b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 0 && bit u0 0 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 1 && bit u1 0 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 2 && bit u2 0 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 3 && bit u3 0 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 4 && bit u4 0 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0) +
       c2 (if bit csz2 1 = true then bT2 (b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 0 && bit u0 1 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 1 && bit u1 1 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 2 && bit u2 1 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 3 && bit u3 1 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 4 && bit u4 1 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0) +
       c2 (if bit csz2 2 = true then bT2 (b2n (!bit 28 0 && bit u0 2 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit 28 1 && bit u1 2 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit 28 2 && bit u2 2 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit 28 3 && bit u3 2 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit 28 4 && bit u4 2 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0)) +
      (if ((!bit csz2 0 && pop5 m0 + t0 - pop5 (and5 m0 (b2n (min (4 - p0) ((11 - r0 - pop3 u0 - td0 - p0) / 2) == 0) + b2n (min (4 - p1) ((11 - r1 - pop3 u1 - td1 - p1) / 2) == 0) * 2 + b2n (min (4 - p2) ((10 - r2 - pop3 u2 - td2 - p2) / 2) == 0) * 4 + b2n (min (4 - p3) ((10 - r3 - pop3 u3 - td3 - p3) / 2) == 0) * 8 + b2n (min (4 - p4) ((10 - r4 - pop3 u4 - td4 - p4) / 2) == 0) * 16)) ≤ 2) ||
           (!bit csz2 1 && pop5 m1 + t1 - pop5 (and5 m1 (b2n (min (4 - p0) ((11 - r0 - pop3 u0 - td0 - p0) / 2) == 0) + b2n (min (4 - p1) ((11 - r1 - pop3 u1 - td1 - p1) / 2) == 0) * 2 + b2n (min (4 - p2) ((10 - r2 - pop3 u2 - td2 - p2) / 2) == 0) * 4 + b2n (min (4 - p3) ((10 - r3 - pop3 u3 - td3 - p3) / 2) == 0) * 8 + b2n (min (4 - p4) ((10 - r4 - pop3 u4 - td4 - p4) / 2) == 0) * 16)) ≤ 2) ||
           (!bit csz2 2 && 0 < pop5 (and5 28 (b2n (min (4 - p0) ((11 - r0 - pop3 u0 - td0 - p0) / 2) == 0) + b2n (min (4 - p1) ((11 - r1 - pop3 u1 - td1 - p1) / 2) == 0) * 2 + b2n (min (4 - p2) ((10 - r2 - pop3 u2 - td2 - p2) / 2) == 0) * 4 + b2n (min (4 - p3) ((10 - r3 - pop3 u3 - td3 - p3) / 2) == 0) * 8 + b2n (min (4 - p4) ((10 - r4 - pop3 u4 - td4 - p4) / 2) == 0) * 16)))) = true
       then tbl4_2 P (min (min (min 13 ((126 - sp) / 6) - 3 - pop3 csz2) (min ((24 - P + (min (4 - p0) ((11 - r0 - pop3 u0 - td0 - p0) / 2) + min (4 - p1) ((11 - r1 - pop3 u1 - td1 - p1) / 2) + min (4 - p2) ((10 - r2 - pop3 u2 - td2 - p2) / 2) + min (4 - p3) ((10 - r3 - pop3 u3 - td3 - p3) / 2) + min (4 - p4) ((10 - r4 - pop3 u4 - td4 - p4) / 2))) / 3) 12)) 8)
       else tbl4_3 P (min (min 13 ((126 - sp) / 6) - 3 - pop3 csz2) (min ((24 - P + (min (4 - p0) ((11 - r0 - pop3 u0 - td0 - p0) / 2) + min (4 - p1) ((11 - r1 - pop3 u1 - td1 - p1) / 2) + min (4 - p2) ((10 - r2 - pop3 u2 - td2 - p2) / 2) + min (4 - p3) ((10 - r3 - pop3 u3 - td3 - p3) / 2) + min (4 - p4) ((10 - r4 - pop3 u4 - td4 - p4) / 2))) / 3) 12))) ≤ 15)
    (hu_c0 : max (let r := if !bit u0 0 then max (if bit bm 0 then 6 else 0) (nw0 + if r0 == 5 then p0 else 0) else if bit bm 0 then 6 else 0
                  let r := if !bit u1 0 then max r (nw1 + if r1 == 5 then p1 else 0) else r
                  let r := if !bit u2 0 then max r (nw2 + if r2 == 5 then p2 else 0) else r
                  let r := if !bit u3 0 then max r (nw3 + if r3 == 5 then p3 else 0) else r
                  if !bit u4 0 then max r (nw4 + if r4 == 5 then p4 else 0) else r)
                 (t0 + if bit csz2 0 = true then bT2 (b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 0 && bit u0 0 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 1 && bit u1 0 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 2 && bit u2 0 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 3 && bit u3 0 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 4 && bit u4 0 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0) ≤ 6)
    (hu_c1 : max (let r := if !bit u0 1 then max (if bit bm 1 then 6 else 0) (nw0 + if r0 == 5 then p0 else 0) else if bit bm 1 then 6 else 0
                  let r := if !bit u1 1 then max r (nw1 + if r1 == 5 then p1 else 0) else r
                  let r := if !bit u2 1 then max r (nw2 + if r2 == 5 then p2 else 0) else r
                  let r := if !bit u3 1 then max r (nw3 + if r3 == 5 then p3 else 0) else r
                  if !bit u4 1 then max r (nw4 + if r4 == 5 then p4 else 0) else r)
                 (t1 + if bit csz2 1 = true then bT2 (b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 0 && bit u0 1 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 1 && bit u1 1 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 2 && bit u2 1 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 3 && bit u3 1 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 4 && bit u4 1 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0) ≤ 6)
    (hu_c2 : max (let r := if !bit u0 2 then max 0 (nw0 + if r0 == 5 then p0 else 0) else 0
                  let r := if !bit u1 2 then max r (nw1 + if r1 == 5 then p1 else 0) else r
                  let r := if !bit u2 2 then max r (nw2 + if r2 == 5 then p2 else 0) else r
                  let r := if !bit u3 2 then max r (nw3 + if r3 == 5 then p3 else 0) else r
                  if !bit u4 2 then max r (nw4 + if r4 == 5 then p4 else 0) else r)
                 (if bit csz2 2 = true then bT2 (b2n (!bit 28 0 && bit u0 2 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit 28 1 && bit u1 2 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit 28 2 && bit u2 2 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit 28 3 && bit u3 2 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit 28 4 && bit u4 2 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0) ≤ 6)
    (hu_hb : t0 + t1 +
      (if bit csz2 0 = true then bT2 (b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 0 && bit u0 0 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 1 && bit u1 0 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 2 && bit u2 0 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 3 && bit u3 0 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 4 && bit u4 0 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0) +
      (if bit csz2 1 = true then bT2 (b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 0 && bit u0 1 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 1 && bit u1 1 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 2 && bit u2 1 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 3 && bit u3 1 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 4 && bit u4 1 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0) +
      (if bit csz2 2 = true then bT2 (b2n (!bit 28 0 && bit u0 2 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit 28 1 && bit u1 2 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit 28 2 && bit u2 2 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit 28 3 && bit u3 2 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit 28 4 && bit u4 2 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0) +
      (max (let r := if !bit u0 0 then max (if bit bm 0 then 6 else 0) (nw0 + if r0 == 5 then p0 else 0) else if bit bm 0 then 6 else 0
            let r := if !bit u1 0 then max r (nw1 + if r1 == 5 then p1 else 0) else r
            let r := if !bit u2 0 then max r (nw2 + if r2 == 5 then p2 else 0) else r
            let r := if !bit u3 0 then max r (nw3 + if r3 == 5 then p3 else 0) else r
            if !bit u4 0 then max r (nw4 + if r4 == 5 then p4 else 0) else r)
           (t0 + if bit csz2 0 = true then bT2 (b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 0 && bit u0 0 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 1 && bit u1 0 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 2 && bit u2 0 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 3 && bit u3 0 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit (m0 + if bit m0 0 = true then 0 else 1) 4 && bit u4 0 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0) +
       max (let r := if !bit u0 1 then max (if bit bm 1 then 6 else 0) (nw0 + if r0 == 5 then p0 else 0) else if bit bm 1 then 6 else 0
            let r := if !bit u1 1 then max r (nw1 + if r1 == 5 then p1 else 0) else r
            let r := if !bit u2 1 then max r (nw2 + if r2 == 5 then p2 else 0) else r
            let r := if !bit u3 1 then max r (nw3 + if r3 == 5 then p3 else 0) else r
            if !bit u4 1 then max r (nw4 + if r4 == 5 then p4 else 0) else r)
           (t1 + if bit csz2 1 = true then bT2 (b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 0 && bit u0 1 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 1 && bit u1 1 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 2 && bit u2 1 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 3 && bit u3 1 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit (m1 + if bit m1 1 = true then 0 else 2) 4 && bit u4 1 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0) +
       max (let r := if !bit u0 2 then max 0 (nw0 + if r0 == 5 then p0 else 0) else 0
            let r := if !bit u1 2 then max r (nw1 + if r1 == 5 then p1 else 0) else r
            let r := if !bit u2 2 then max r (nw2 + if r2 == 5 then p2 else 0) else r
            let r := if !bit u3 2 then max r (nw3 + if r3 == 5 then p3 else 0) else r
            if !bit u4 2 then max r (nw4 + if r4 == 5 then p4 else 0) else r)
           (if bit csz2 2 = true then bT2 (b2n (!bit 28 0 && bit u0 2 && 1 ≤ 11 - r0 - pop3 u0 - td0 - p0) + b2n (!bit 28 1 && bit u1 2 && 1 ≤ 11 - r1 - pop3 u1 - td1 - p1) * 2 + b2n (!bit 28 2 && bit u2 2 && 1 ≤ 10 - r2 - pop3 u2 - td2 - p2) * 4 + b2n (!bit 28 3 && bit u3 2 && 1 ≤ 10 - r3 - pop3 u3 - td3 - p3) * 8 + b2n (!bit 28 4 && bit u4 2 && 1 ≤ 10 - r4 - pop3 u4 - td4 - p4) * 16) badE else 0)) ≤ hb) :
    cuF m0 m1 badE bm csz2 (pop3 csz2) P tMin0 tMin1 hb
      p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 nw0 nw1 nw2 nw3 nw4 td0 td1 td2 td3 td4 u0 u1 u2 u3 u4 sp = true := by
  unfold cuF
  dsimp only
  rw [if_neg hif3,if_neg hif4]
  have hreq0 : _ ≤ 6 := Nat.le_trans (Nat.le_max_left _ _) hu_c0
  have hreq1 : _ ≤ 6 := Nat.le_trans (Nat.le_max_left _ _) hu_c1
  have hreq2 : _ ≤ 6 := Nat.le_trans (Nat.le_max_left _ _) hu_c2
  rw [if_neg (fun h => by
    rcases (Bool.or_eq_true _ _).mp h with h12 | h3
    · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
      · exact Nat.not_lt.mpr hreq0 (of_decide_eq_true h1)
      · exact Nat.not_lt.mpr hreq1 (of_decide_eq_true h2)
    · exact Nat.not_lt.mpr hreq2 (of_decide_eq_true h3))]
  refine aR_eq_true ht0_lo ht0_hi ?_
  refine aR_eq_true ht1_lo ht1_hi ?_
  have hnf {a b : Nat} (h : a ≤ b) : (!(decide (b < a))) = true := by
    rw [decide_eq_false (Nat.not_lt.mpr h)];rfl
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hnf hu_used, hnf hu_c0⟩, hnf hu_c1⟩, hnf hu_c2⟩, hnf hu_hb⟩
private lemma cue (hDp : DpB14Ok) {m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 : Nat}
    (hP16 : p0 + p1 + p2 + p3 + p4 ≤ 16)
    (heRYW_le : (r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4) ≤
      12 + (p0 + p1 + p2 + p3 + p4))
    (hUm : cU m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 = true) :
    let td0 := b2n (bit m1 0);let td1 := b2n (bit m0 1)
    let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
    let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
    let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
    let bu0 := 1 + b2n (bit m1 0) * 2
    let bu1 := 2 + b2n (bit m0 1)
    let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
    let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
    let bu4 := 4 + b2n (bit m0 4) + b2n (bit m1 4) * 2
    let mf0 := if !bit bm 0 then 4 else p0
    let mf1 := if !bit bm 1 then 4 else p1
    let cap0 := min (if r0 == 6 || 0 < p0 then 8 else 9) (11 - 2 * td0)
    let cap1 := min (if r1 == 6 || 0 < p1 then 8 else 9) (11 - 2 * td1)
    let cap2 := min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * td2)
    let cap3 := min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * td3)
    let cap4 := min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * td4)
    let ma0 := cap0 - r0;let ma1 := cap1 - r1;let ma2 := cap2 - r2;let ma3 := cap3 - r3;let ma4 := cap4 - r4
    let na0 := max (1 + p0 + pop3 (diff3 (diff3 u0 bu0) csz2)) (2 * (pop3 u0 + mf0) + r0 - 11)
    let na1 := max (1 + p1 + pop3 (diff3 (diff3 u1 bu1) csz2)) (2 * (pop3 u1 + mf1) + r1 - 11)
    let na2 := max (p2 + pop3 (diff3 (diff3 u2 bu2) csz2)) (2 * (pop3 u2 + p2) + r2 + 1 - 11)
    let na3 := max (p3 + pop3 (diff3 (diff3 u3 bu3) csz2)) (2 * (pop3 u3 + p3) + r3 + 1 - 11)
    let na4 := max (p4 + pop3 (diff3 (diff3 u4 bu4) csz2)) (2 * (pop3 u4 + p4) + r4 + 1 - 11)
    let uh0 := min 7 (min (4 + pop3 u0) ((11 - r0 + ma0) / 2))
    let uh1 := min 7 (min (4 + pop3 u1) ((11 - r1 + ma1) / 2))
    let uh2 := min 7 (min (4 + pop3 u2) ((10 - r2 + ma2) / 2))
    let uh3 := min 7 (min (4 + pop3 u3) ((10 - r3 + ma3) / 2))
    let uh4 := min 7 (min (4 + pop3 u4) ((10 - r4 + ma4) / 2))
    let e0 := degW ew 0;let e1 := degW ew 1;let e2 := degW ew 2;let e3 := degW ew 3;let e4 := degW ew 4
    let nw0 := r0 - e0;let nw1 := r1 - e1;let nw2 := r2 - e2;let nw3 := r3 - e3;let nw4 := r4 - e4
    let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
    let P := p0 + p1 + p2 + p3 + p4
    let sp := 14 + (r0 + na0 + nw0 + p0) + (r1 + na1 + nw1 + p1) + (r2 + na2 + nw2 + p2) +
                   (r3 + na3 + nw3 + p3) + (r4 + na4 + nw4 + p4)
    let tMin0 := 3 - pop5 m0;let tMin1 := 3 - pop5 m1
    let c2B := c2 tMin0 + c2 tMin1
    let rMin := minR3 c2B P
    let exT := pop3 csz2
    let covBm := (if bit bm 0 then 6 else tMin0) + (if bit bm 1 then 6 else tMin1)
    let rem0 := 11 - r0 - pop3 u0 - td0 - p0
    let rem1 := 11 - r1 - pop3 u1 - td1 - p1
    let rem2 := 10 - r2 - pop3 u2 - td2 - p2
    let rem3 := 10 - r3 - pop3 u3 - td3 - p3
    let rem4 := 10 - r4 - pop3 u4 - td4 - p4
    let sumMt := min (4 - p0) (rem0 / 2) + min (4 - p1) (rem1 / 2) +
      min (4 - p2) (rem2 / 2) + min (4 - p3) (rem3 / 2) + min (4 - p4) (rem4 / 2)
    (sub3 bu0 u0 = true ∧ sub3 bu1 u1 = true ∧ sub3 bu2 u2 = true ∧ sub3 bu3 u3 = true ∧ sub3 bu4 u4 = true ∧
     na0 ≤ ma0 ∧ na1 ≤ ma1 ∧ na2 ≤ ma2 ∧ na3 ≤ ma3 ∧ na4 ≤ ma4 ∧
     pop3 u0 + mf0 ≤ uh0 ∧ pop3 u1 + mf1 ≤ uh1 ∧ pop3 u2 + p2 ≤ uh2 ∧ pop3 u3 + p3 ≤ uh3 ∧ pop3 u4 + p4 ≤ uh4 ∧
     r0 + pop3 u0 + td0 + p0 ≤ 11 ∧ r1 + pop3 u1 + td1 + p1 ≤ 11 ∧
     r2 + 1 + pop3 u2 + td2 + p2 ≤ 11 ∧ r3 + 1 + pop3 u3 + td3 + p3 ≤ 11 ∧ r4 + 1 + pop3 u4 + td4 + p4 ≤ 11) ∧
    ((!bit ew 0 || (or3 u0 u1 == 7 && 7 + pop3 (and3 u0 u1) ≤ uh0 + uh1)) = true ∧
     (!bit ew 1 || (or3 u0 u2 == 7 && 7 + pop3 (and3 u0 u2) ≤ uh0 + uh2)) = true ∧
     (!bit ew 2 || (or3 u0 u3 == 7 && 7 + pop3 (and3 u0 u3) ≤ uh0 + uh3)) = true ∧
     (!bit ew 3 || (or3 u0 u4 == 7 && 7 + pop3 (and3 u0 u4) ≤ uh0 + uh4)) = true ∧
     (!bit ew 4 || (or3 u1 u2 == 7 && 7 + pop3 (and3 u1 u2) ≤ uh1 + uh2)) = true ∧
     (!bit ew 5 || (or3 u1 u3 == 7 && 7 + pop3 (and3 u1 u3) ≤ uh1 + uh3)) = true ∧
     (!bit ew 6 || (or3 u1 u4 == 7 && 7 + pop3 (and3 u1 u4) ≤ uh1 + uh4)) = true) ∧
    (3 + exT + rMin ≤ 13 ∧ sp ≤ min 72 (126 - 6 * (3 + exT + rMin)) ∧
     rMin ≤ (24 - P + sumMt) / 3 ∧ eRYW + (tMin0 + tMin1) + covBm ≤ 12 + P) ∧
    cuF m0 m1 badE bm csz2 exT P tMin0 tMin1 (12 + P - eRYW)
      p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 nw0 nw1 nw2 nw3 nw4 td0 td1 td2 td3 td4 u0 u1 u2 u3 u4 sp = true := by
  unfold cU at hUm
  dsimp only at hUm ⊢
  obtain ⟨hif1, hUm⟩ := if_false_eq_true hUm
  obtain ⟨hif2, hUm⟩ := if_false_eq_true hUm
  obtain ⟨hif3, hUm⟩ := if_false_eq_true hUm
  obtain ⟨hif4, hUm⟩ := if_false_eq_true hUm
  have hok_pair := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hif1)
  have hokU_raw := bool_not_false hok_pair.1
  have hokE_raw := bool_not_false hok_pair.2
  have hsp72 := Nat.le_of_not_lt hif2
  have hif3' := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hif3)
  have hmaxT_lo := Nat.le_of_not_lt (decide_eq_false_iff_not.mp hif3'.2)
  have hmaxR_4 := Nat.le_of_not_lt hif4
  have hokU :
      sub3 (1 + b2n (bit m1 0) * 2) u0 = true ∧ sub3 (2 + b2n (bit m0 1)) u1 = true ∧
      sub3 (4 + b2n (bit m0 2) + b2n (bit m1 2) * 2) u2 = true ∧
      sub3 (4 + b2n (bit m0 3) + b2n (bit m1 3) * 2) u3 = true ∧
      sub3 (4 + b2n (bit m0 4) + b2n (bit m1 4) * 2) u4 = true ∧
      max (1 + p0 + pop3 (diff3 (diff3 u0 (1 + b2n (bit m1 0) * 2)) csz2)) (2 * (pop3 u0 + (if !bit bm 0 then 4 else p0)) + r0 - 11) ≤
        min (if r0 == 6 || 0 < p0 then 8 else 9) (11 - 2 * b2n (bit m1 0)) - r0 ∧
      max (1 + p1 + pop3 (diff3 (diff3 u1 (2 + b2n (bit m0 1))) csz2)) (2 * (pop3 u1 + (if !bit bm 1 then 4 else p1)) + r1 - 11) ≤
        min (if r1 == 6 || 0 < p1 then 8 else 9) (11 - 2 * b2n (bit m0 1)) - r1 ∧
      max (p2 + pop3 (diff3 (diff3 u2 (4 + b2n (bit m0 2) + b2n (bit m1 2) * 2)) csz2)) (2 * (pop3 u2 + p2) + r2 + 1 - 11) ≤
        min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 2) + b2n (bit m1 2))) - r2 ∧
      max (p3 + pop3 (diff3 (diff3 u3 (4 + b2n (bit m0 3) + b2n (bit m1 3) * 2)) csz2)) (2 * (pop3 u3 + p3) + r3 + 1 - 11) ≤
        min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 3) + b2n (bit m1 3))) - r3 ∧
      max (p4 + pop3 (diff3 (diff3 u4 (4 + b2n (bit m0 4) + b2n (bit m1 4) * 2)) csz2)) (2 * (pop3 u4 + p4) + r4 + 1 - 11) ≤
        min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 4) + b2n (bit m1 4))) - r4 ∧
      pop3 u0 + (if !bit bm 0 then 4 else p0) ≤ min 7 (min (4 + pop3 u0) ((11 - r0 + (min (if r0 == 6 || 0 < p0 then 8 else 9) (11 - 2 * b2n (bit m1 0)) - r0)) / 2)) ∧
      pop3 u1 + (if !bit bm 1 then 4 else p1) ≤ min 7 (min (4 + pop3 u1) ((11 - r1 + (min (if r1 == 6 || 0 < p1 then 8 else 9) (11 - 2 * b2n (bit m0 1)) - r1)) / 2)) ∧
      pop3 u2 + p2 ≤ min 7 (min (4 + pop3 u2) ((10 - r2 + (min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 2) + b2n (bit m1 2))) - r2)) / 2)) ∧
      pop3 u3 + p3 ≤ min 7 (min (4 + pop3 u3) ((10 - r3 + (min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 3) + b2n (bit m1 3))) - r3)) / 2)) ∧
      pop3 u4 + p4 ≤ min 7 (min (4 + pop3 u4) ((10 - r4 + (min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 4) + b2n (bit m1 4))) - r4)) / 2)) ∧
      r0 + pop3 u0 + b2n (bit m1 0) + p0 ≤ 11 ∧
      r1 + pop3 u1 + b2n (bit m0 1) + p1 ≤ 11 ∧
      r2 + 1 + pop3 u2 + (1 + b2n (bit m0 2) + b2n (bit m1 2)) + p2 ≤ 11 ∧
      r3 + 1 + pop3 u3 + (1 + b2n (bit m0 3) + b2n (bit m1 3)) + p3 ≤ 11 ∧
      r4 + 1 + pop3 u4 + (1 + b2n (bit m0 4) + b2n (bit m1 4)) + p4 ≤ 11 := by
    have h1 := hokU_raw
    repeat (rw [Bool.and_eq_true] at h1)
    exact ⟨h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.1.1.1.2, of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.1.1.2,
      of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.1.2, of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.2,
      of_decide_eq_true h1.1.1.1.1.1.1.1.1.2, of_decide_eq_true h1.1.1.1.1.1.1.1.2,
      of_decide_eq_true h1.1.1.1.1.1.1.2, of_decide_eq_true h1.1.1.1.1.1.2,
      of_decide_eq_true h1.1.1.1.1.2, of_decide_eq_true h1.1.1.1.2,
      of_decide_eq_true h1.1.1.2, of_decide_eq_true h1.1.2, of_decide_eq_true h1.2⟩
  have hokE := hokE_raw
  simp only [Bool.and_eq_true] at hokE
  obtain ⟨t0, ht0_lo, ht0_hi, hUm1⟩ := aR_exists hUm
  obtain ⟨t1, ht1_lo, ht1_hi, hUm2⟩ := aR_exists hUm1
  have hUm2' := of_decide_eq_true hUm2
  repeat (rw [Bool.and_eq_true] at hUm2')
  have hu_used : _ ≤ 15 := of_decide_eq_true hUm2'.1.1.1.1
  have hu_c0 : _ ≤ 6 := of_decide_eq_true hUm2'.1.1.1.2
  have hu_c1 : _ ≤ 6 := of_decide_eq_true hUm2'.1.1.2
  have hu_c2 : _ ≤ 6 := of_decide_eq_true hUm2'.1.2
  have hu_hb : _ ≤ _ := of_decide_eq_true hUm2'.2
  have hi0 := e_req_init u0 u1 u2 u3 u4 0 (if bit bm 0 then 6 else 0)
    (r0 - degW ew 0 + if r0 == 5 then p0 else 0) (r1 - degW ew 1 + if r1 == 5 then p1 else 0)
    (r2 - degW ew 2 + if r2 == 5 then p2 else 0) (r3 - degW ew 3 + if r3 == 5 then p3 else 0)
    (r4 - degW ew 4 + if r4 == 5 then p4 else 0)
  have hi1 := e_req_init u0 u1 u2 u3 u4 1 (if bit bm 1 then 6 else 0)
    (r0 - degW ew 0 + if r0 == 5 then p0 else 0) (r1 - degW ew 1 + if r1 == 5 then p1 else 0)
    (r2 - degW ew 2 + if r2 == 5 then p2 else 0) (r3 - degW ew 3 + if r3 == 5 then p3 else 0)
    (r4 - degW ew 4 + if r4 == 5 then p4 else 0)
  have hhb_ok := e_hhb (bit bm 0) (bit bm 1) _ _ t0 t1 (3 - pop5 m0) (3 - pop5 m1) _ _ _ _ _ _ heRYW_le ht0_lo ht1_lo hi0 hi1 hu_hb
  have h15 := e_h15 hDp _ _ _ _ _ _ (p0 + p1 + p2 + p3 + p4) _ (c2_mono ht0_lo) (c2_mono ht1_lo) hP16 (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)) hu_used
  have hrMin_le := minR3_le hDp hP16 hmaxR_4 (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)) h15
  have hm1 := Nat.le_trans hrMin_le (Nat.min_le_left _ _)
  have hm2 := Nat.le_trans hrMin_le (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
  have hg := e_hsp_gen _ _ _ hsp72 hmaxT_lo hm1
  have hfast := cufp m0 m1 badE bm csz2 (p0 + p1 + p2 + p3 + p4) (3 - pop5 m0) (3 - pop5 m1)
    (12 + (p0 + p1 + p2 + p3 + p4) - ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)))
    p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 (r0 - degW ew 0) (r1 - degW ew 1) (r2 - degW ew 2) (r3 - degW ew 3) (r4 - degW ew 4)
    (b2n (bit m1 0)) (b2n (bit m0 1)) (1 + b2n (bit m0 2) + b2n (bit m1 2)) (1 + b2n (bit m0 3) + b2n (bit m1 3)) (1 + b2n (bit m0 4) + b2n (bit m1 4))
    u0 u1 u2 u3 u4 _ t0 t1 hif3 hif4 ht0_lo ht0_hi ht1_lo ht1_hi hu_used hu_c0 hu_c1 hu_c2 hu_hb
  exact ⟨hokU, ⟨hokE.1.1.1.1.1.1.1.1.1, hokE.1.1.1.1.1.1.1.1.2, hokE.1.1.1.1.1.1.1.2,
    hokE.1.1.1.1.1.1.2, hokE.1.1.1.1.1.2, hokE.1.1.1.1.2, hokE.1.1.1.2⟩,
    ⟨hg.1, hg.2, hm2, hhb_ok⟩, hfast⟩
private lemma cutl (hDp : DpB14Ok)
    {m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 : Nat}
    (hP16 : p0 + p1 + p2 + p3 + p4 ≤ 16)
    (heRYW_le : (r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4) ≤
      12 + (p0 + p1 + p2 + p3 + p4))
    (hru_u4 : 39 + (3 - pop5 m0 + (3 - pop5 m1)) +
      (r0 + pop3 u0 + p0 + (r0 - degW ew 0)) + (r1 + pop3 u1 + p1 + (r1 - degW ew 1)) +
      (r2 + pop3 u2 + p2 + (r2 - degW ew 2)) + (r3 + pop3 u3 + p3 + (r3 - degW ew 3)) +
      (r4 + pop3 u4 + p4 + (r4 - degW ew 4)) ≤ 100)
    (hcsz2 : csz2 ≤ 7)
    (hbadC : (!bit csz2 2 && ((!bit csz2 0 && pop5 (and5 m0 28) == 0) || (!bit csz2 1 && pop5 (and5 m1 28) == 0))) = false)
    (hu0 : u0 ≤ 7) (hu1 : u1 ≤ 7) (hu2 : u2 ≤ 7) (hu3 : u3 ≤ 7) (hu4 : u4 ≤ 7)
    (hUm : cU m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 = true) :
    let t0 := 3 - pop5 m0;let t1 := 3 - pop5 m1
    let P := p0 + p1 + p2 + p3 + p4
    let c2B := c2 t0 + c2 t1
    let rMin := minR3 c2B P
    let covBm := (if bit bm 0 then 6 else t0) + (if bit bm 1 then 6 else t1)
    clF m0 m1 ew badE bm P t0 t1 (t0 + t1) c2B covBm rMin
      (b2n (bit m1 0)) (b2n (bit m0 1)) (1 + b2n (bit m0 2) + b2n (bit m1 2))
      (1 + b2n (bit m0 3) + b2n (bit m1 3)) (1 + b2n (bit m0 4) + b2n (bit m1 4))
      (1 + b2n (bit m1 0) * 2) (2 + b2n (bit m0 1))
      (4 + b2n (bit m0 2) + b2n (bit m1 2) * 2) (4 + b2n (bit m0 3) + b2n (bit m1 3) * 2)
      (4 + b2n (bit m0 4) + b2n (bit m1 4) * 2)
      p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 (degW ew 0) (degW ew 1) (degW ew 2) (degW ew 3) (degW ew 4) = true := by
  have ⟨hokU, hokE, hrb, hfast⟩ := cue hDp hP16 heRYW_le hUm
  obtain ⟨hsb0, hsb1, hsb2, hsb3, hsb4, hna0, hna1, hna2, hna3, hna4,
          huh0, huh1, huh2, huh3, huh4, h11_0, h11_1, h11_2, h11_3, h11_4⟩ := hokU
  obtain ⟨he01, he02, he03, he04, he12, he13, he14⟩ := hokE
  obtain ⟨h13, hsp_le, hrMin_mt, hhb_ok⟩ := hrb
  have hb0 := sub3_pop3 hsb0;have hb1 := sub3_pop3 hsb1;have hb2 := sub3_pop3 hsb2
  have hb3 := sub3_pop3 hsb3;have hb4 := sub3_pop3 hsb4
  have hru := e_ru_chain _ r0 r1 r2 r3 r4 p0 p1 p2 p3 p4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 hru_u4
  have hna0b_le := e_na_mono_f (1 + p0) (pop3 (diff3 (diff3 u0 (1 + b2n (bit m1 0) * 2)) csz2)) r0 _ _
    (Nat.add_le_add_right hb0 (if !bit bm 0 then 4 else p0))
  have hna1b_le := e_na_mono_f (1 + p1) (pop3 (diff3 (diff3 u1 (2 + b2n (bit m0 1))) csz2)) r1 _ _
    (Nat.add_le_add_right hb1 (if !bit bm 1 then 4 else p1))
  have hsp_ch := e_sp_chain r0 r1 r2 r3 r4 p0 p1 p2 p3 p4
    (r0 - degW ew 0) (r1 - degW ew 1) (r2 - degW ew 2) (r3 - degW ew 3) (r4 - degW ew 4)
    _ _ _ _
    (max (p2 + pop3 (diff3 (diff3 u2 (4 + b2n (bit m0 2) + b2n (bit m1 2) * 2)) csz2)) (2 * (pop3 u2 + p2) + r2 + 1 - 11))
    (max (p3 + pop3 (diff3 (diff3 u3 (4 + b2n (bit m0 3) + b2n (bit m1 3) * 2)) csz2)) (2 * (pop3 u3 + p3) + r3 + 1 - 11))
    (max (p4 + pop3 (diff3 (diff3 u4 (4 + b2n (bit m0 4) + b2n (bit m1 4) * 2)) csz2)) (2 * (pop3 u4 + p4) + r4 + 1 - 11))
    (Nat.le_max_left _ _) hna0b_le (Nat.le_max_left _ _) hna1b_le
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
  have hmaxSp_le0 := e_maxSp_mono 0 (pop3 csz2) (minR3 (c2 (3 - pop5 m0) + c2 (3 - pop5 m1)) (p0 + p1 + p2 + p3 + p4)) (Nat.zero_le _)
  have huHi0 := e_uh_le_uHi (4 + pop3 u0) ((11 - r0 + (min (if r0 == 6 || 0 < p0 then 8 else 9) (11 - 2 * b2n (bit m1 0)) - r0)) / 2)
  have huHi1 := e_uh_le_uHi (4 + pop3 u1) ((11 - r1 + (min (if r1 == 6 || 0 < p1 then 8 else 9) (11 - 2 * b2n (bit m0 1)) - r1)) / 2)
  have huHi2 := e_uh_le_uHi (4 + pop3 u2) ((10 - r2 + (min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 2) + b2n (bit m1 2))) - r2)) / 2)
  have huHi3 := e_uh_le_uHi (4 + pop3 u3) ((10 - r3 + (min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 3) + b2n (bit m1 3))) - r3)) / 2)
  have huHi4 := e_uh_le_uHi (4 + pop3 u4) ((10 - r4 + (min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * (1 + b2n (bit m0 4) + b2n (bit m1 4))) - r4)) / 2)
  have he01' := e_edge_uHi _ _ _ _ _ _ _ huHi0 huHi1 he01
  have he02' := e_edge_uHi _ _ _ _ _ _ _ huHi0 huHi2 he02
  have he03' := e_edge_uHi _ _ _ _ _ _ _ huHi0 huHi3 he03
  have he04' := e_edge_uHi _ _ _ _ _ _ _ huHi0 huHi4 he04
  have he12' := e_edge_uHi _ _ _ _ _ _ _ huHi1 huHi2 he12
  have he13' := e_edge_uHi _ _ _ _ _ _ _ huHi1 huHi3 he13
  have he14' := e_edge_uHi _ _ _ _ _ _ _ huHi1 huHi4 he14
  have hmt0 := e_mt_mono _ _ p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 hrMin_mt
  unfold clF
  dsimp only
  rw [if_neg (Nat.not_lt.mpr (e_sub_le _ _ _ _ hhb_ok))]
  rw [if_neg (fun h => by
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · exact Nat.not_lt.mpr (Nat.le_trans hsp_ch.1 (Nat.le_trans hsp_ch.2.1 (Nat.le_trans hsp_ch.2.2.2.1 (Nat.le_trans hsp_le hmaxSp_le0)))) (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr hru.1 (of_decide_eq_true h2))]
  rw [if_neg (fun h => by
    repeat (rw [Bool.or_eq_true] at h)
    rcases h with (((h0 | h1) | h2) | h3) | h4
    · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb0 _) (Nat.le_trans huh0 huHi0)) (of_decide_eq_true h0)
    · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb1 _) (Nat.le_trans huh1 huHi1)) (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb2 _) (Nat.le_trans huh2 huHi2)) (of_decide_eq_true h2)
    · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb3 _) (Nat.le_trans huh3 huHi3)) (of_decide_eq_true h3)
    · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb4 _) (Nat.le_trans huh4 huHi4)) (of_decide_eq_true h4))]
  rw [if_neg (by simp only [he01'.1,he02'.1,he03'.1,he04'.1,he12'.1,he13'.1,he14'.1,Bool.or_false];exact Bool.false_ne_true)]
  rw [if_neg (fun h => by
    repeat (rw [Bool.or_eq_true] at h)
    rcases h with (h0 | h1) | h2
    · exact Nat.not_lt.mpr (Nat.le_trans hna0b_le hna0) (of_decide_eq_true h0)
    · exact Nat.not_lt.mpr (Nat.le_trans hna1b_le hna1) (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr (Nat.le_trans hsp_ch.2.1 (Nat.le_trans hsp_ch.2.2.2.1 (Nat.le_trans hsp_le hmaxSp_le0))) (of_decide_eq_true h2))]
  rw [if_neg (Nat.not_lt.mpr hmt0)]
  refine aR_eq_true (Nat.zero_le _) hcsz2 ?_
  rw [if_neg (by rw [hbadC,Bool.false_or];exact fun h => Nat.not_lt.mpr h13 (of_decide_eq_true h))]
  rw [if_neg (Nat.not_lt.mpr (Nat.le_trans hsp_ch.2.1 (Nat.le_trans hsp_ch.2.2.2.1 hsp_le)))]
  refine aR_eq_true (Nat.zero_le _) hu0 ?_
  rw [if_neg (by rw [hsb0,Bool.not_true,Bool.false_or];exact fun h => Nat.not_lt.mpr (e_u_le_mx _ _ _ _ (pop3_le_3 u0) huh0 huHi0) (of_decide_eq_true h))]
  rw [if_neg (Nat.not_lt.mpr hru.2.1)]
  rw [if_neg (fun h => by
    repeat (rw [Bool.or_eq_true] at h)
    rcases h with (h0 | h1) | h2
    · exact Nat.not_lt.mpr hna0 (of_decide_eq_true h0)
    · exact Nat.not_lt.mpr huh0 (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr h11_0 (of_decide_eq_true h2))]
  rw [if_neg (Nat.not_lt.mpr (Nat.le_trans hsp_ch.2.2.1 hsp_le))]
  refine aR_eq_true (Nat.zero_le _) hu1 ?_
  rw [if_neg (by rw [hsb1,Bool.not_true,Bool.false_or,he01'.2.1,Bool.or_false];exact fun h => Nat.not_lt.mpr (e_u_le_mx _ _ _ _ (pop3_le_3 u1) huh1 huHi1) (of_decide_eq_true h))]
  rw [if_neg (Nat.not_lt.mpr hru.2.2.1)]
  rw [if_neg (fun h => by
    rw [he01'.2.2,Bool.or_false] at h
    repeat (rw [Bool.or_eq_true] at h)
    rcases h with (h0 | h1) | h2
    · exact Nat.not_lt.mpr hna1 (of_decide_eq_true h0)
    · exact Nat.not_lt.mpr huh1 (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr h11_1 (of_decide_eq_true h2))]
  rw [if_neg (Nat.not_lt.mpr (Nat.le_trans hsp_ch.2.2.2.1 hsp_le))]
  refine aR_eq_true (Nat.zero_le _) hu2 ?_
  rw [if_neg (by rw [hsb2,Bool.not_true,Bool.false_or,he02'.2.1,he12'.2.1,Bool.or_false,Bool.or_false];exact fun h => Nat.not_lt.mpr (e_u_le_mx _ _ _ _ (pop3_le_3 u2) huh2 huHi2) (of_decide_eq_true h))]
  rw [if_neg (Nat.not_lt.mpr hru.2.2.2.1)]
  rw [if_neg (fun h => by
    rw [he02'.2.2,he12'.2.2,Bool.or_false,Bool.or_false] at h
    repeat (rw [Bool.or_eq_true] at h)
    rcases h with (h0 | h1) | h2
    · exact Nat.not_lt.mpr hna2 (of_decide_eq_true h0)
    · exact Nat.not_lt.mpr huh2 (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr h11_2 (of_decide_eq_true h2))]
  rw [if_neg (Nat.not_lt.mpr (Nat.le_trans hsp_ch.2.2.2.2.1 hsp_le))]
  refine aR_eq_true (Nat.zero_le _) hu3 ?_
  rw [if_neg (by rw [hsb3,Bool.not_true,Bool.false_or,he03'.2.1,he13'.2.1,Bool.or_false,Bool.or_false];exact fun h => Nat.not_lt.mpr (e_u_le_mx _ _ _ _ (pop3_le_3 u3) huh3 huHi3) (of_decide_eq_true h))]
  rw [if_neg (Nat.not_lt.mpr hru.2.2.2.2.1)]
  rw [if_neg (fun h => by
    rw [he03'.2.2,he13'.2.2,Bool.or_false,Bool.or_false] at h
    repeat (rw [Bool.or_eq_true] at h)
    rcases h with (h0 | h1) | h2
    · exact Nat.not_lt.mpr hna3 (of_decide_eq_true h0)
    · exact Nat.not_lt.mpr huh3 (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr h11_3 (of_decide_eq_true h2))]
  rw [if_neg (Nat.not_lt.mpr (Nat.le_trans hsp_ch.2.2.2.2.2.1 hsp_le))]
  refine aR_eq_true (Nat.zero_le _) hu4 ?_
  rw [if_neg (by rw [hsb4,Bool.not_true,Bool.false_or,he04'.2.1,he14'.2.1,Bool.or_false,Bool.or_false];exact fun h => Nat.not_lt.mpr (e_u_le_mx _ _ _ _ (pop3_le_3 u4) huh4 huHi4) (of_decide_eq_true h))]
  rw [if_neg (Nat.not_lt.mpr hru.2.2.2.2.2)]
  rw [if_neg (fun h => by
    rw [he04'.2.2,he14'.2.2,Bool.or_false,Bool.or_false] at h
    repeat (rw [Bool.or_eq_true] at h)
    rcases h with (h0 | h1) | h2
    · exact Nat.not_lt.mpr hna4 (of_decide_eq_true h0)
    · exact Nat.not_lt.mpr huh4 (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr h11_4 (of_decide_eq_true h2))]
  rw [hsp_ch.2.2.2.2.2.2,if_neg (Nat.not_lt.mpr hsp_le)]
  exact hfast
private lemma cutm (hDp : DpB14Ok)
    {m0 m1 ew bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 : Nat}
    (hew : ew ≤ 127)
    (hdisj : d10 ew (or10 (mF 28) (or10 (mF m0) (mF m1))) = true)
    (hP16 : p0 + p1 + p2 + p3 + p4 ≤ 16)
    (hp0 : p0 ≤ mp0 (b2n (bit m1 0)) 0 (degW ew 0) 1)
    (hp1 : p1 ≤ mp0 (b2n (bit m0 1)) 0 (degW ew 1) 1)
    (hp2 : p2 ≤ mp0 (1 + b2n (bit m0 2) + b2n (bit m1 2)) 1 (degW ew 2) 0)
    (hp3 : p3 ≤ mp0 (1 + b2n (bit m0 3) + b2n (bit m1 3)) 1 (degW ew 3) 0)
    (hp4 : p4 ≤ mp0 (1 + b2n (bit m0 4) + b2n (bit m1 4)) 1 (degW ew 4) 0)
    (hr0 : (if 0 < p0 then 5 else degW ew 0) ≤ r0 ∧ r0 ≤ (if 0 < p0 then 6 else degW ew 0))
    (hr1 : (if 0 < p1 then 5 else degW ew 1) ≤ r1 ∧ r1 ≤ (if 0 < p1 then 6 else degW ew 1))
    (hr2 : (if 0 < p2 then 5 else degW ew 2) ≤ r2 ∧ r2 ≤ (if 0 < p2 then 6 else degW ew 2))
    (hr3 : (if 0 < p3 then 5 else degW ew 3) ≤ r3 ∧ r3 ≤ (if 0 < p3 then 6 else degW ew 3))
    (hr4 : (if 0 < p4 then 5 else degW ew 4) ≤ r4 ∧ r4 ≤ (if 0 < p4 then 6 else degW ew 4))
    (hv0 : vW (b2n (bit m1 0)) 0 (pop3 (1 + b2n (bit m1 0) * 2)) (degW ew 0) 1 p0 r0 = true)
    (hv1 : vW (b2n (bit m0 1)) 0 (pop3 (2 + b2n (bit m0 1))) (degW ew 1) 1 p1 r1 = true)
    (hv2 : vW (1 + b2n (bit m0 2) + b2n (bit m1 2)) 1 (pop3 (4 + b2n (bit m0 2) + b2n (bit m1 2) * 2)) (degW ew 2) 0 p2 r2 = true)
    (hv3 : vW (1 + b2n (bit m0 3) + b2n (bit m1 3)) 1 (pop3 (4 + b2n (bit m0 3) + b2n (bit m1 3) * 2)) (degW ew 3) 0 p3 r3 = true)
    (hv4 : vW (1 + b2n (bit m0 4) + b2n (bit m1 4)) 1 (pop3 (4 + b2n (bit m0 4) + b2n (bit m1 4) * 2)) (degW ew 4) 0 p4 r4 = true)
    (heRYW_le : (r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4) ≤
      12 + (p0 + p1 + p2 + p3 + p4))
    (hru_u4 : 39 + (3 - pop5 m0 + (3 - pop5 m1)) +
      (r0 + pop3 u0 + p0 + (r0 - degW ew 0)) + (r1 + pop3 u1 + p1 + (r1 - degW ew 1)) +
      (r2 + pop3 u2 + p2 + (r2 - degW ew 2)) + (r3 + pop3 u3 + p3 + (r3 - degW ew 3)) +
      (r4 + pop3 u4 + p4 + (r4 - degW ew 4)) ≤ 100)
    (hbm : bm ≤ 3) (hcsz2 : csz2 ≤ 7)
    (hbadC : (!bit csz2 2 && ((!bit csz2 0 && pop5 (and5 m0 28) == 0) || (!bit csz2 1 && pop5 (and5 m1 28) == 0))) = false)
    (hu0 : u0 ≤ 7) (hu1 : u1 ≤ 7) (hu2 : u2 ≤ 7) (hu3 : u3 ≤ 7) (hu4 : u4 ≤ 7)
    (hUm : cU m0 m1 ew (or10 ew (or10 (mF 28) (or10 (mF m0) (mF m1)))) bm csz2
      p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 = true) :
    cm01 m0 m1 p0 p1 = true := by
  have hfd := degW_le_fD hdisj
  have ⟨hokU, _, hrb, _⟩ := cue hDp hP16 heRYW_le hUm
  obtain ⟨hsb0, hsb1, hsb2, hsb3, hsb4, hna0, hna1, hna2, hna3, hna4, huh0, huh1, _, _, _, _, _, _, _, _⟩ := hokU
  obtain ⟨h13, hsp_le, hrMin_mt, hhb_ok⟩ := hrb
  have hb0 := sub3_pop3 hsb0;have hb1 := sub3_pop3 hsb1;have hb2 := sub3_pop3 hsb2
  have hb3 := sub3_pop3 hsb3;have hb4 := sub3_pop3 hsb4
  have hru := e_ru_chain _ r0 r1 r2 r3 r4 p0 p1 p2 p3 p4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 hru_u4
  have hminEx := e_minExT_le m0 m1 csz2 hbadC
  have h13_all : 3 + (if pop5 (and5 m0 28) == 0 && pop5 (and5 m1 28) == 0 then 1 else if pop5 (and5 m0 28) == 0 || pop5 (and5 m1 28) == 0 then 1 else 0) +
      minR3 (c2 (3 - pop5 m0) + c2 (3 - pop5 m1)) (p0 + p1 + p2 + p3 + p4) ≤ 13 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hminEx 3) _) h13
  have hmaxSp_leAll := e_maxSp_mono _ (pop3 csz2) (minR3 (c2 (3 - pop5 m0) + c2 (3 - pop5 m1)) (p0 + p1 + p2 + p3 + p4)) hminEx
  have hleaf := cutl hDp hP16 heRYW_le hru_u4 hcsz2 hbadC hu0 hu1 hu2 hu3 hu4 hUm
  have hvr0 := e_vrW_of_vW _ 0 _ _ _ 1 p0 r0 hfd.1 hr0.1 hv0
  have hvr1 := e_vrW_of_vW _ 0 _ _ _ 1 p1 r1 hfd.2.1 hr1.1 hv1
  have hvr2 := e_vrW_of_vW _ 1 _ _ _ 0 p2 r2 hfd.2.2.1 hr2.1 hv2
  have hvr3 := e_vrW_of_vW _ 1 _ _ _ 0 p3 r3 hfd.2.2.2.1 hr3.1 hv3
  have hvr4 := e_vrW_of_vW _ 1 _ _ _ 0 p4 r4 hfd.2.2.2.2 hr4.1 hv4
  have hsr0 := e_sr_step p0 r0 (degW ew 0) hr0.1
  have hsr1 := e_sr_step p1 r1 (degW ew 1) hr1.1
  have hsr2 := e_sr_step p2 r2 (degW ew 2) hr2.1
  have hsr3 := e_sr_step p3 r3 (degW ew 3) hr3.1
  have hsr4 := e_sr_step p4 r4 (degW ew 4) hr4.1
  have hsr_le := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsr0.1 hsr1.1) hsr2.1) hsr3.1) hsr4.1
  have heRYW_ew := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsr0.2 hsr1.2) hsr2.2) hsr3.2) hsr4.2
  have hlo0 := e_sr_lo_step p0 _ _ hfd.1 (degW_le_4 ew 0)
  have hlo1 := e_sr_lo_step p1 _ _ hfd.2.1 (degW_le_4 ew 1)
  have hlo2 := e_sr_lo_step p2 _ _ hfd.2.2.1 (degW_le_4 ew 2)
  have hlo3 := e_sr_lo_step p3 _ _ hfd.2.2.2.1 (degW_le_4 ew 3)
  have hlo4 := e_sr_lo_step p4 _ _ hfd.2.2.2.2 (degW_le_4 ew 4)
  have hhs := hss hew hdisj (decide (0 < p0)) (decide (0 < p1)) (decide (0 < p2)) (decide (0 < p3)) (decide (0 < p4))
  have hsumRNw_le : max _ _ ≤ _ := Nat.max_le.mpr ⟨hhs,
    e_sum5_mul5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlo0.1 hlo1.1 hlo2.1 hlo3.1 hlo4.1⟩
  have heRYW_lo_le := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hlo0.2 hlo1.2) hlo2.2) hlo3.2) hlo4.2
  have hrm0 := a_hrmd p0 r0 _ hr0.1;have hrm1 := a_hrmd p1 r1 _ hr1.1
  have hrm2 := a_hrmd p2 r2 _ hr2.1;have hrm3 := a_hrmd p3 r3 _ hr3.1;have hrm4 := a_hrmd p4 r4 _ hr4.1
  have hna0r_le := e_na_mono (1 + p0) (if decide (0 < p0) then 5 else 0) r0
    (pop3 (1 + b2n (bit m1 0) * 2) + (if !bit bm 0 then 4 else p0))
    (pop3 (1 + b2n (bit m1 0) * 2) + (if !bit bm 0 then 4 else p0)) hrm0 (Nat.le_refl _)
  have hna1r_le := e_na_mono (1 + p1) (if decide (0 < p1) then 5 else 0) r1
    (pop3 (2 + b2n (bit m0 1)) + (if !bit bm 1 then 4 else p1))
    (pop3 (2 + b2n (bit m0 1)) + (if !bit bm 1 then 4 else p1)) hrm1 (Nat.le_refl _)
  have hna0b_le := e_na_mono_f (1 + p0) (pop3 (diff3 (diff3 u0 (1 + b2n (bit m1 0) * 2)) csz2)) r0 _ _
    (Nat.add_le_add_right hb0 (if !bit bm 0 then 4 else p0))
  have hna1b_le := e_na_mono_f (1 + p1) (pop3 (diff3 (diff3 u1 (2 + b2n (bit m0 1))) csz2)) r1 _ _
    (Nat.add_le_add_right hb1 (if !bit bm 1 then 4 else p1))
  have hsp_ch := e_sp_chain r0 r1 r2 r3 r4 p0 p1 p2 p3 p4
    (r0 - degW ew 0) (r1 - degW ew 1) (r2 - degW ew 2) (r3 - degW ew 3) (r4 - degW ew 4)
    _ _ _ _
    (max (p2 + pop3 (diff3 (diff3 u2 (4 + b2n (bit m0 2) + b2n (bit m1 2) * 2)) csz2)) (2 * (pop3 u2 + p2) + r2 + 1 - 11))
    (max (p3 + pop3 (diff3 (diff3 u3 (4 + b2n (bit m0 3) + b2n (bit m1 3) * 2)) csz2)) (2 * (pop3 u3 + p3) + r3 + 1 - 11))
    (max (p4 + pop3 (diff3 (diff3 u4 (4 + b2n (bit m0 4) + b2n (bit m1 4) * 2)) csz2)) (2 * (pop3 u4 + p4) + r4 + 1 - 11))
    (Nat.le_max_left _ _) hna0b_le (Nat.le_max_left _ _) hna1b_le
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
  have hsp_ew_le := Nat.le_trans (e_sp_ew _ r0 _ r1 _ r2 _ r3 _ r4 _ p0 p1 p2 p3 p4 _ _ _ _ hsr_le hna0r_le hna1r_le)
    (Nat.le_trans hsp_ch.2.1 (Nat.le_trans hsp_ch.2.2.2.1 (Nat.le_trans hsp_le hmaxSp_leAll)))
  have hru_ew_le := Nat.le_trans (e_ru_ew _ _ r0 _ r1 _ r2 _ r3 _ r4 _ p0 p1 p2 p3 p4 _ _ _ _ _ hsr_le) hru.1
  have hhb_ew_le := Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right heRYW_ew _) _) hhb_ok
  have hhb_tt_le := Nat.le_trans (Nat.add_le_add_left (e_tt_le_cov (bit bm 0) (bit bm 1) (3 - pop5 m0) (3 - pop5 m1) (Nat.le_trans (Nat.sub_le _ _) (by decide)) (Nat.le_trans (Nat.sub_le _ _) (by decide))) _) hhb_ew_le
  have hm0_chk := e_m0_sp_ru _ _ (p0 + p1 + p2 + p3 + p4) (3 - pop5 m0 + (3 - pop5 m1)) _ _ _ _ _ _
    hsumRNw_le heRYW_lo_le hsp_ew_le hru_ew_le hhb_tt_le
  have hmt_rel := e_mt_mono_r _ _ p0 p1 p2 p3 p4 _ _ _ _ _ r0 r1 r2 r3 r4 _ _ _ _ _ _ _ _ _ _
    hrm0 hrm1 hrm2 hrm3 hrm4
    (e_mt_mono _ _ p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 hrMin_mt)
  have huHi_r0 := e_uHi_rel (b2n (bit m1 0)) 0 p0 r0 (a_hrm p0 r0 _ hr0.1)
  have huHi_r1 := e_uHi_rel (b2n (bit m0 1)) 0 p1 r1 (a_hrm p1 r1 _ hr1.1)
  unfold cm01
  dsimp only
  rw [if_neg (Nat.not_lt.mpr (Nat.le_trans hp0 (mp0_le_mpr _ _ _ _ _ hfd.1)))]
  rw [hvr0,Bool.not_true,if_neg Bool.false_ne_true]
  rw [if_neg (Nat.not_lt.mpr (Nat.le_trans hp1 (mp0_le_mpr _ _ _ _ _ hfd.2.1)))]
  rw [hvr1,Bool.not_true,if_neg Bool.false_ne_true]
  refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp2 (mp0_le_mpr _ _ _ _ _ hfd.2.2.1)) ?_
  rw [hvr2,Bool.not_true,if_neg Bool.false_ne_true]
  refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp3 (mp0_le_mpr _ _ _ _ _ hfd.2.2.2.1)) ?_
  rw [hvr3,Bool.not_true,if_neg Bool.false_ne_true]
  refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp4 (mp0_le_mpr _ _ _ _ _ hfd.2.2.2.2)) ?_
  rw [hvr4,Bool.not_true,if_neg Bool.false_ne_true]
  rw [if_neg (Nat.not_lt.mpr hP16)]
  rw [if_neg (Nat.not_lt.mpr h13_all)]
  rw [if_neg (fun h => by
    repeat (rw [Bool.or_eq_true] at h)
    rcases h with (h1 | h2) | h3
    · exact Nat.not_lt.mpr hm0_chk.1 (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr hm0_chk.2.1 (of_decide_eq_true h2)
    · exact Nat.not_lt.mpr hm0_chk.2.2.1 (of_decide_eq_true h3))]
  rw [if_neg (Nat.not_lt.mpr hmt_rel)]
  refine aR_eq_true (Nat.zero_le _) hbm ?_
  rw [if_neg (fun h => by
    rcases (Bool.or_eq_true _ _).mp h with h0 | h1
    · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb0 _) (Nat.le_trans huh0 (Nat.le_trans (e_uh_le_uHi _ _) huHi_r0.2))) (of_decide_eq_true h0)
    · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb1 _) (Nat.le_trans huh1 (Nat.le_trans (e_uh_le_uHi _ _) huHi_r1.2))) (of_decide_eq_true h1))]
  rw [if_neg (fun h => by
    repeat (rw [Bool.or_eq_true] at h)
    rcases h with ((h0 | h1) | h2) | h3
    · exact Nat.not_lt.mpr (Nat.le_trans hna0r_le (Nat.le_trans hna0b_le (Nat.le_trans hna0 huHi_r0.1))) (of_decide_eq_true h0)
    · exact Nat.not_lt.mpr (Nat.le_trans hna1r_le (Nat.le_trans hna1b_le (Nat.le_trans hna1 huHi_r1.1))) (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right heRYW_lo_le _) _) hhb_ew_le) (of_decide_eq_true h2)
    · exact Nat.not_lt.mpr hm0_chk.2.2.2 (of_decide_eq_true h3))]
  unfold ceF
  dsimp only
  refine aR_eq_true (Nat.zero_le _) hew ?_
  rw [hdisj,Bool.not_true,if_neg Bool.false_ne_true]
  rw [if_neg (fun h => by
    repeat (rw [Bool.or_eq_true] at h)
    rcases h with (h1 | h2) | h3
    · exact Nat.not_lt.mpr hsp_ew_le (of_decide_eq_true h1)
    · exact Nat.not_lt.mpr hru_ew_le (of_decide_eq_true h2)
    · exact Nat.not_lt.mpr hhb_ew_le (of_decide_eq_true h3))]
  have hifd (p a b : Nat) : (if decide (0 < p) = true then a else b) = (if 0 < p then a else b) := by
    by_cases h : 0 < p <;> simp [h]
  refine aR_eq_true (x := r0) (by rw [hifd];exact hr0.1) (by rw [hifd];exact hr0.2) ?_
  rw [hv0,Bool.not_true,if_neg Bool.false_ne_true]
  refine aR_eq_true (x := r1) (by rw [hifd];exact hr1.1) (by rw [hifd];exact hr1.2) ?_
  rw [hv1,Bool.not_true,if_neg Bool.false_ne_true]
  refine aR_eq_true (x := r2) (by rw [hifd];exact hr2.1) (by rw [hifd];exact hr2.2) ?_
  rw [hv2,Bool.not_true,if_neg Bool.false_ne_true]
  refine aR_eq_true (x := r3) (by rw [hifd];exact hr3.1) (by rw [hifd];exact hr3.2) ?_
  rw [hv3,Bool.not_true,if_neg Bool.false_ne_true]
  refine aR_eq_true (x := r4) (by rw [hifd];exact hr4.1) (by rw [hifd];exact hr4.2) ?_
  rw [hv4,Bool.not_true,if_neg Bool.false_ne_true]
  exact hleaf
private lemma canon_pairs_14 {m0 m1 : Nat}
    (hm0 : m0 = 0 ∨ m0 = 2 ∨ m0 = 4 ∨ m0 = 6)
    (hm1 : m1 ≤ 31) (hb1 : bit m1 1 = false) (hb4 : bit m1 4 = false)
    (hb3 : bit m0 2 = false → bit m1 3 = false)
    (h28 : pop5 (and5 m1 28) ≤ 1) (hord : pop5 m0 ≤ pop5 m1) (hov : pop5 (and5 m0 m1) ≤ 1) :
    (m0 = 0 ∧ (m1 = 0 ∨ m1 = 1 ∨ m1 = 4 ∨ m1 = 5)) ∨
    (m0 = 2 ∧ (m1 = 1 ∨ m1 = 4 ∨ m1 = 5)) ∨
    (m0 = 4 ∧ (m1 = 1 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 8 ∨ m1 = 9)) ∨
    (m0 = 6 ∧ (m1 = 5 ∨ m1 = 9)) := by
  have hall : ((List.range 32).all fun k =>
      if !bit k 1 && !bit k 4 && pop5 (and5 k 28) ≤ 1 then
        (!(!bit k 3) || (k == 0 || k == 1 || k == 4 || k == 5)) &&
        (!(!bit k 3 && 1 ≤ pop5 k && pop5 (and5 2 k) ≤ 1) || (k == 1 || k == 4 || k == 5)) &&
        (!(1 ≤ pop5 k && pop5 (and5 4 k) ≤ 1) || (k == 1 || k == 4 || k == 5 || k == 8 || k == 9)) &&
        (!(2 ≤ pop5 k && pop5 (and5 6 k) ≤ 1) || (k == 5 || k == 9))
      else true) = true := by decide
  rw [List.all_eq_true] at hall
  have hk := hall m1 (List.mem_range.mpr (by omega))
  have hcond : (!bit m1 1 && !bit m1 4 && pop5 (and5 m1 28) ≤ 1) = true := by
    simp [hb1,hb4,h28]
  rw [if_pos hcond] at hk
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq] at hk
  rcases hm0 with rfl | rfl | rfl | rfl
  · have h3 := hb3 rfl;left;refine ⟨rfl, ?_⟩
    rcases hk.1.1.1 with h | h
    · simp [h3] at h
    · simpa [or_assoc] using h
  · have h3 := hb3 rfl;right;left;refine ⟨rfl, ?_⟩
    have hp1 : 1 ≤ pop5 m1 := hord
    rcases hk.1.1.2 with h | h
    · simp [h3,hp1,hov] at h
    · simpa [or_assoc] using h
  · right;right;left;refine ⟨rfl, ?_⟩
    have hp1 : 1 ≤ pop5 m1 := hord
    rcases hk.1.2 with h | h
    · simp [hp1,hov] at h
    · simpa [or_assoc] using h
  · right;right;right;refine ⟨rfl, ?_⟩
    have hp2 : 2 ≤ pop5 m1 := hord
    rcases hk.2 with h | h
    · simp [hp2,hov] at h
    · exact h
private lemma mp0_ba1_le_2 (tdw e : Nat) : mp0 tdw 0 e 1 ≤ 2 := by
  unfold mp0;dsimp only;split_ifs <;> omega
private lemma cmcf (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4) {m0 m1 p0 p1 : Nat}
    (hm0 : m0 = 0 ∨ m0 = 2 ∨ m0 = 4 ∨ m0 = 6)
    (hm1 : m1 ≤ 31) (hb1 : bit m1 1 = false) (hb4 : bit m1 4 = false)
    (hb3 : bit m0 2 = false → bit m1 3 = false)
    (h28 : pop5 (and5 m1 28) ≤ 1) (hord : pop5 m0 ≤ pop5 m1) (hov : pop5 (and5 m0 m1) ≤ 1)
    (hp0 : p0 ≤ 2) (hp1 : p1 ≤ 2) :
    cm01 m0 m1 p0 p1 = false := by
  rcases canon_pairs_14 hm0 hm1 hb1 hb4 hb3 h28 hord hov with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact hG1.2 m1 p0 p1 h hp0 hp1
  · exact hG2 m1 p0 p1 h hp0 hp1
  · exact hG3 m1 p0 p1 h hp0 hp1
  · exact hG4 m1 p0 p1 h hp0 hp1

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
private lemma rf0_e0_le {R T mT exT P yS wS t0 t1 t2 t3 t4 m0 m1 m2 m3 m4 : Nat}
  (h1 : R + 3 + exT <= T) (h2 : T <= mT) (h2b : mT <= 13) (h4 : yS = 24 - P) (h5 : 3 * R <= yS + wS)
  (h6 : wS = t0 + t1 + t2 + t3 + t4) (a0 : t0 <= m0) (a1 : t1 <= m1) (a2 : t2 <= m2) (a3 : t3 <= m3) (a4 : t4 <= m4) :
  R <= min (mT - 3 - exT) (min ((24 - P + (m0 + m1 + m2 + m3 + m4)) / 3) 12) := by omega
private lemma b14_m0_canon (b1 b2 : Bool) :
    let m := b2n false + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n false + 16 * b2n false
    m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 := by
  cases b1 <;> cases b2 <;> decide

private lemma b14_one_add_ge2 (n : Nat) (h1 : 1 ≤ n) :
    1 + b2n (decide (2 ≤ n)) ≤ n := by
  by_cases h : 2 ≤ n <;> simp [b2n, h] <;> omega

private lemma b14_inter_card_eq_sum {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∩ t).card = ∑ x ∈ t, if x ∈ s then 1 else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, card_eq_sum_ones]

private lemma b14_filter_card_eq_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter, card_eq_sum_ones]


private lemma b14_mask5_eq_bits (m : Nat) (hm : m ≤ 31) :
    m = b2n (bit m 0) + 2 * b2n (bit m 1) + 4 * b2n (bit m 2) + 8 * b2n (bit m 3) + 16 * b2n (bit m 4) := by
  interval_cases m <;> decide

private lemma or3_eq_seven {a b : Nat} (h0 : bit a 0 = true ∨ bit b 0 = true)
    (h1 : bit a 1 = true ∨ bit b 1 = true) (h2 : bit a 2 = true ∨ bit b 2 = true) :
    or3 a b = 7 := by
  unfold or3
  rcases h0 with h | h <;> simp [h] <;> rcases h1 with h' | h' <;> simp [h'] <;> rcases h2 with h'' | h'' <;> simp [h'', b2n]

set_option maxHeartbeats 3000000 in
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
    (hnoay : ¬ ∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A) :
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
      have := card_le_card (insert_subset hmem hsub_ai);rw [card_insert_of_notMem hnot] at this;change (pzA w).card + 1 ≤ ac A w at this; clear * - this; omega
    have hba1 : w = w1 → 1 + (pzA w).card ≤ ac A w := by
      rintro rfl
      have hmem : ((({x, w} : B), i1) : Entry) ∈ ai A w := mem_filter.mpr ⟨hp1, by simp⟩
      have hnot : ((({x, w} : B), i1) : Entry) ∉ pzA w := fun h => (mem_sdiff.mp (mem_filter.mp h).2.1).2 (by simp [U0])
      have := card_le_card (insert_subset hmem hsub_ai);rw [card_insert_of_notMem hnot] at this;change (pzA w).card + 1 ≤ ac A w at this; clear * - this; omega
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
      rcases (show ba = 0 ∨ ba = 1 by clear * - hba1; omega) with rfl | rfl
      · clear * - hpw_eq hp; have := hp.2.2.2.1; omega
      · exact hba_ac rfl
    have hpdCap : pd M w ≤ if rw == 6 || 0 < pw then 8 else 9 := by
      by_cases hp0' : 0 < pw
      · have := (hp.1 (hpw_eq ▸ hp0')).2;simp [hp0'];exact this
      · by_cases hr6' : rw = 6
        · have hrw6 : rdeg M A w = 6 := by have hr6'' := hr6 A hA hmin w; clear * - hr6' hrle hr6''; omega
          have hac2 : ac A w ≤ 2 := by
            by_contra hgt
            have : ac A w = 3 := by clear * - hgt hsp hpd9 hrw6; omega
            exact hno63 A hA hmin w hrw6 this
          simp [hr6']; clear * - hsp hrw6 hac2; omega
        · simp [hp0',hr6'];exact hpd9
    have hmpz : pw ≤ mp0 tdw qdw ew_w ba := by
      by_cases hp0' : pw = 0
      · clear * - hp0'; omega
      · have hpos' : 0 < (pzA w).card := by clear * - hp0' hpw_eq; omega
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
  have hY5_0 : Y5.card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro y1 hy1_5
    obtain ⟨hy1, f, hfF0, y2, hy2, hp⟩ := mem_filter.mp hy1_5
    exact hnoay ⟨f, by rw [hux_eq]; exact (mem_sdiff.mp hfF0).2, y1, hy1, y2, hy2, hp⟩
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
    clear * -; omega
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
    clear * - h1 hsplit h3; omega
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
  by_cases _hf : False
  · exact _hf.elim
  ·
    have hnoAY : ∀ f ∈ F0, ∀ y1 ∈ Y, ∀ y2 ∈ Y, (({y1, y2} : B), f) ∉ A := by
      intro f hfF0 y1 hy1 y2 hy2 hp
      have hy1_5 : y1 ∈ Y5 := mem_filter.mpr ⟨hy1, f, hfF0, y2, hy2, hp⟩
      have hpos5 := card_pos.mpr ⟨y1, hy1_5⟩; clear * - hpos5 hY5_0; omega
    let r0 := if 0 < p0 then rdeg M A w0 else degW ew 0
    let r1 := if 0 < p1 then rdeg M A w1 else degW ew 1
    let r2 := if 0 < p2 then rdeg M A w2 else degW ew 2
    let r3 := if 0 < p3 then rdeg M A w3 else degW ew 3
    let r4 := if 0 < p4 then rdeg M A w4 else degW ew 4
    have hr_le : r0 ≤ rdeg M A w0 ∧ r1 ≤ rdeg M A w1 ∧ r2 ≤ rdeg M A w2 ∧ r3 ≤ rdeg M A w3 ∧ r4 ≤ rdeg M A w4 := by
      have h0 := hnbE_part w0 (by simp [W]);rw [← he0_eq] at h0
      have h1 := hnbE_part w1 (by simp [W]);rw [← he1_eq] at h1
      have h2 := hnbE_part w2 (by simp [W]);rw [← he2_eq] at h2
      have h3 := hnbE_part w3 (by simp [W]);rw [← he3_eq] at h3
      have h4 := hnbE_part w4 (by simp [W]);rw [← he4_eq] at h4
      refine ⟨by clear * - h0; dsimp only [r0]; split_ifs <;> omega,
              by clear * - h1; dsimp only [r1]; split_ifs <;> omega,
              by clear * - h2; dsimp only [r2]; split_ifs <;> omega,
              by clear * - h3; dsimp only [r3]; split_ifs <;> omega,
              by clear * - h4; dsimp only [r4]; split_ifs <;> omega⟩
    have hr_rng :
        ((if 0 < p0 then 5 else degW ew 0) ≤ r0 ∧ r0 ≤ (if 0 < p0 then 6 else degW ew 0)) ∧
        ((if 0 < p1 then 5 else degW ew 1) ≤ r1 ∧ r1 ≤ (if 0 < p1 then 6 else degW ew 1)) ∧
        ((if 0 < p2 then 5 else degW ew 2) ≤ r2 ∧ r2 ≤ (if 0 < p2 then 6 else degW ew 2)) ∧
        ((if 0 < p3 then 5 else degW ew 3) ≤ r3 ∧ r3 ≤ (if 0 < p3 then 6 else degW ew 3)) ∧
        ((if 0 < p4 then 5 else degW ew 4) ≤ r4 ∧ r4 ≤ (if 0 < p4 then 6 else degW ew 4)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · by_cases h : 0 < p0
        · have h5 := ((hpz_props w0 (by simp [W])).1 h).1;have h6 := hr6 A hA hmin w0;clear * - h5 h6 h;simp [r0,h];omega
        · simp [r0,h]
      · by_cases h : 0 < p1
        · have h5 := ((hpz_props w1 (by simp [W])).1 h).1;have h6 := hr6 A hA hmin w1;clear * - h5 h6 h;simp [r1,h];omega
        · simp [r1,h]
      · by_cases h : 0 < p2
        · have h5 := ((hpz_props w2 (by simp [W])).1 h).1;have h6 := hr6 A hA hmin w2;clear * - h5 h6 h;simp [r2,h];omega
        · simp [r2,h]
      · by_cases h : 0 < p3
        · have h5 := ((hpz_props w3 (by simp [W])).1 h).1;have h6 := hr6 A hA hmin w3;clear * - h5 h6 h;simp [r3,h];omega
        · simp [r3,h]
      · by_cases h : 0 < p4
        · have h5 := ((hpz_props w4 (by simp [W])).1 h).1;have h6 := hr6 A hA hmin w4;clear * - h5 h6 h;simp [r4,h];omega
        · simp [r4,h]
    have hv0 := hvW_of w0 (b2n (bit m1 0)) 0 (1 + b2n (bit m1 0)) (degW ew 0) 1 p0 r0
      (by simp [W]) (Nat.le_refl _) (fun _ => (hpz_props w0 (by simp [W])).2.2.1 rfl) (hpz_props w0 (by simp [W])).2.2.2.2.1
      htd_ge0 (Nat.zero_le _) hbu_w0 he0_eq rfl
      (by have h := hnbE_part w0 (by simp [W]);rw [← he0_eq] at h;clear * - h;by_cases hp : 0 < p0 <;> simp [r0,hp] <;> omega)
      hr_le.1 (fun h => by simp [r0,h])
    have hv1 := hvW_of w1 (b2n (bit m0 1)) 0 (1 + b2n (bit m0 1)) (degW ew 1) 1 p1 r1
      (by simp [W]) (Nat.le_refl _) (fun _ => (hpz_props w1 (by simp [W])).2.2.2.1 rfl) (hpz_props w1 (by simp [W])).2.2.2.2.1
      htd_ge1 (Nat.zero_le _) hbu_w1 he1_eq rfl
      (by have h := hnbE_part w1 (by simp [W]);rw [← he1_eq] at h;clear * - h;by_cases hp : 0 < p1 <;> simp [r1,hp] <;> omega)
      hr_le.2.1 (fun h => by simp [r1,h])
    have hv2 := hvW_of w2 (1 + b2n (bit m0 2) + b2n (bit m1 2)) 1 (1 + b2n (bit m0 2) + b2n (bit m1 2))
      (degW ew 2) 0 p2 r2 (by simp [W]) (by clear * -; omega) (fun h => by clear * - h; omega) (hpz_props w2 (by simp [W])).2.2.2.2.1
      (by rw [hm0_bits.2.2.2.1,hm1_bits.2.2.2.1];exact htd_ge234 w2 (by simp)) (hqd_ge w2 (by simp))
      (by rw [hm0_bits.2.2.2.1,hm1_bits.2.2.2.1];exact hbu_w234 w2 (by simp)) he2_eq rfl
      (by have h := hnbE_part w2 (by simp [W]);rw [← he2_eq] at h;clear * - h;by_cases hp : 0 < p2 <;> simp [r2,hp] <;> omega)
      hr_le.2.2.1 (fun h => by simp [r2,h])
    have hv3 := hvW_of w3 (1 + b2n (bit m0 3) + b2n (bit m1 3)) 1 (1 + b2n (bit m0 3) + b2n (bit m1 3))
      (degW ew 3) 0 p3 r3 (by simp [W]) (by clear * -; omega) (fun h => by clear * - h; omega) (hpz_props w3 (by simp [W])).2.2.2.2.1
      (by rw [hm0_bits.2.2.2.2.1,hm1_bits.2.2.2.2.1];exact htd_ge234 w3 (by simp)) (hqd_ge w3 (by simp))
      (by rw [hm0_bits.2.2.2.2.1,hm1_bits.2.2.2.2.1];exact hbu_w234 w3 (by simp)) he3_eq rfl
      (by have h := hnbE_part w3 (by simp [W]);rw [← he3_eq] at h;clear * - h;by_cases hp : 0 < p3 <;> simp [r3,hp] <;> omega)
      hr_le.2.2.2.1 (fun h => by simp [r3,h])
    have hv4 := hvW_of w4 (1 + b2n (bit m0 4) + b2n (bit m1 4)) 1 (1 + b2n (bit m0 4) + b2n (bit m1 4))
      (degW ew 4) 0 p4 r4 (by simp [W]) (by clear * -; omega) (fun h => by clear * - h; omega) (hpz_props w4 (by simp [W])).2.2.2.2.1
      (by rw [hm0_bits.2.2.2.2.2,hm1_bits.2.2.2.2.2];exact htd_ge234 w4 (by simp)) (hqd_ge w4 (by simp))
      (by rw [hm0_bits.2.2.2.2.2,hm1_bits.2.2.2.2.2];exact hbu_w234 w4 (by simp)) he4_eq rfl
      (by have h := hnbE_part w4 (by simp [W]);rw [← he4_eq] at h;clear * - h;by_cases hp : 0 < p4 <;> simp [r4,hp] <;> omega)
      hr_le.2.2.2.2 (fun h => by simp [r4,h])
    let rec0 : Bool := decide (∃ f ∈ F0, f ∉ used c A w0)
    let rec1 : Bool := decide (∃ f ∈ F0, f ∉ used c A w1)
    let bm := b2n rec0 + 2 * b2n rec1
    have hbm_bits := bit_mask2 rec0 rec1
    let csz2 := b2n (decide (2 ≤ csz c i0)) + 2 * b2n (decide (2 ≤ csz c i1)) + 4 * b2n (decide (2 ≤ csz c i2))
    have hcsz2_bits := bit_mask3 (decide (2 ≤ csz c i0)) (decide (2 ≤ csz c i1)) (decide (2 ≤ csz c i2))
    let uMask (w : V) : Nat :=
      b2n (decide (i0 ∈ used c A w)) + 2 * b2n (decide (i1 ∈ used c A w)) + 4 * b2n (decide (i2 ∈ used c A w))
    let u0 := uMask w0;let u1 := uMask w1;let u2 := uMask w2;let u3 := uMask w3;let u4 := uMask w4
    have hu0_bits := bit_mask3 (decide (i0 ∈ used c A w0)) (decide (i1 ∈ used c A w0)) (decide (i2 ∈ used c A w0))
    have hu1_bits := bit_mask3 (decide (i0 ∈ used c A w1)) (decide (i1 ∈ used c A w1)) (decide (i2 ∈ used c A w1))
    have hu2_bits := bit_mask3 (decide (i0 ∈ used c A w2)) (decide (i1 ∈ used c A w2)) (decide (i2 ∈ used c A w2))
    have hu3_bits := bit_mask3 (decide (i0 ∈ used c A w3)) (decide (i1 ∈ used c A w3)) (decide (i2 ∈ used c A w3))
    have hu4_bits := bit_mask3 (decide (i0 ∈ used c A w4)) (decide (i1 ∈ used c A w4)) (decide (i2 ∈ used c A w4))
    have hpop3_u : ∀ w : V, pop3 (uMask w) = (used c A w ∩ U0).card := by
      intro w
      have hb := bit_mask3 (decide (i0 ∈ used c A w)) (decide (i1 ∈ used c A w)) (decide (i2 ∈ used c A w))
      rw [pop3,hb.2.1,hb.2.2.1,hb.2.2.2]
      have h1 : (used c A w ∩ U0).card = ∑ j ∈ U0, if j ∈ used c A w then 1 else 0 := by
        exact b14_inter_card_eq_sum _ _
      rw [h1]
      simp only [U0,sum_insert (show i0 ∉ ({i1,i2} : Finset I) by simp [hi01,hi02]), sum_pair hi12, b2n]
      by_cases h0 : i0 ∈ used c A w <;> by_cases h1 : i1 ∈ used c A w <;> by_cases h2 : i2 ∈ used c A w <;> simp [h0, h1, h2]
    let bu0 := 1 + b2n (bit m1 0) * 2
    let bu1 := 2 + b2n (bit m0 1)
    let bu2 := 4 + b2n (bit m0 2) + b2n (bit m1 2) * 2
    let bu3 := 4 + b2n (bit m0 3) + b2n (bit m1 3) * 2
    let bu4 := 4 + b2n (bit m0 4) + b2n (bit m1 4) * 2
    have hbu0_bits : bit bu0 0 = true ∧ bit bu0 1 = bit m1 0 ∧ bit bu0 2 = false := by
      have := bit_mask3 true (bit m1 0) false
      have heq : bu0 = b2n true + 2 * b2n (bit m1 0) + 4 * b2n false := by dsimp only [bu0]; cases bit m1 0 <;> simp [b2n]
      rw [heq];exact this.2
    have hbu1_bits : bit bu1 0 = bit m0 1 ∧ bit bu1 1 = true ∧ bit bu1 2 = false := by
      have := bit_mask3 (bit m0 1) true false
      have heq : bu1 = b2n (bit m0 1) + 2 * b2n true + 4 * b2n false := by dsimp only [bu1]; cases bit m0 1 <;> simp [b2n]
      rw [heq];exact this.2
    have hbu2_bits : bit bu2 0 = bit m0 2 ∧ bit bu2 1 = bit m1 2 ∧ bit bu2 2 = true := by
      have := bit_mask3 (bit m0 2) (bit m1 2) true
      have heq : bu2 = b2n (bit m0 2) + 2 * b2n (bit m1 2) + 4 * b2n true := by dsimp only [bu2]; cases bit m0 2 <;> cases bit m1 2 <;> simp [b2n]
      rw [heq];exact this.2
    have hbu3_bits : bit bu3 0 = bit m0 3 ∧ bit bu3 1 = bit m1 3 ∧ bit bu3 2 = true := by
      have := bit_mask3 (bit m0 3) (bit m1 3) true
      have heq : bu3 = b2n (bit m0 3) + 2 * b2n (bit m1 3) + 4 * b2n true := by dsimp only [bu3]; cases bit m0 3 <;> cases bit m1 3 <;> simp [b2n]
      rw [heq];exact this.2
    have hbu4_bits : bit bu4 0 = bit m0 4 ∧ bit bu4 1 = bit m1 4 ∧ bit bu4 2 = true := by
      have := bit_mask3 (bit m0 4) (bit m1 4) true
      have heq : bu4 = b2n (bit m0 4) + 2 * b2n (bit m1 4) + 4 * b2n true := by dsimp only [bu4]; cases bit m0 4 <;> cases bit m1 4 <;> simp [b2n]
      rw [heq];exact this.2
    have hsub_u0 : sub3 bu0 u0 = true := sub3_of_bits
      (fun _ => by rw [hu0_bits.2.1];exact decide_eq_true (mem_union_right _ (mem_pc.mpr ⟨_, hp0, by simp, rfl⟩)))
      (fun h => by rw [hbu0_bits.2.1,hm1_bits.2.1] at h;rw [hu0_bits.2.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B1, of_decide_eq_true h, hB1c⟩)))
      (fun h => by rw [hbu0_bits.2.2] at h;exact Bool.false_ne_true h |>.elim)
    have hsub_u1 : sub3 bu1 u1 = true := sub3_of_bits
      (fun h => by rw [hbu1_bits.1,hm0_bits.2.2.1] at h;rw [hu1_bits.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B0, of_decide_eq_true h, hB0c⟩)))
      (fun _ => by rw [hu1_bits.2.2.1];exact decide_eq_true (mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩)))
      (fun h => by rw [hbu1_bits.2.2] at h;exact Bool.false_ne_true h |>.elim)
    have hsub_u2 : sub3 bu2 u2 = true := sub3_of_bits
      (fun h => by rw [hbu2_bits.1,hm0_bits.2.2.2.1] at h;rw [hu2_bits.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B0, of_decide_eq_true h, hB0c⟩)))
      (fun h => by rw [hbu2_bits.2.1,hm1_bits.2.2.2.1] at h;rw [hu2_bits.2.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B1, of_decide_eq_true h, hB1c⟩)))
      (fun _ => by rw [hu2_bits.2.2.2];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨Tx, by rw [hTx_eq];simp, hTxc⟩)))
    have hsub_u3 : sub3 bu3 u3 = true := sub3_of_bits
      (fun h => by rw [hbu3_bits.1,hm0_bits.2.2.2.2.1] at h;rw [hu3_bits.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B0, of_decide_eq_true h, hB0c⟩)))
      (fun h => by rw [hbu3_bits.2.1,hm1_bits.2.2.2.2.1] at h;rw [hu3_bits.2.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B1, of_decide_eq_true h, hB1c⟩)))
      (fun _ => by rw [hu3_bits.2.2.2];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨Tx, by rw [hTx_eq];simp, hTxc⟩)))
    have hsub_u4 : sub3 bu4 u4 = true := sub3_of_bits
      (fun h => by rw [hbu4_bits.1,hm0_bits.2.2.2.2.2] at h;rw [hu4_bits.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B0, of_decide_eq_true h, hB0c⟩)))
      (fun h => by rw [hbu4_bits.2.1,hm1_bits.2.2.2.2.2] at h;rw [hu4_bits.2.2.1];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨B1, of_decide_eq_true h, hB1c⟩)))
      (fun _ => by rw [hu4_bits.2.2.2];exact decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨Tx, by rw [hTx_eq];simp, hTxc⟩)))
    have hfA_le : ∀ (w : V) (buw ba pw : Nat),
        w ∈ W → ba ≤ 1 → (ba = 1 → w = w0 ∨ w = w1) →
        (bit buw 0 = false → (w = w0 → False) ∧ w ∉ B0.1) →
        (bit buw 1 = false → (w = w1 → False) ∧ w ∉ B1.1) →
        (bit buw 2 = false → w ∉ Tx.1) →
        pw = (pzA w).card →
        ba + pw + pop3 (diff3 (diff3 (uMask w) buw) csz2) ≤ ac A w := by
      intro w buw ba pw hwW hba1 hbaW hb0 hb1 hb2 hpw_eq
      rw [pop3_diff3_diff3]
      let fSet : Finset I :=
        (if bit (uMask w) 0 && !bit buw 0 && !bit csz2 0 then {i0} else ∅) ∪
        (if bit (uMask w) 1 && !bit buw 1 && !bit csz2 1 then {i1} else ∅) ∪
        (if bit (uMask w) 2 && !bit buw 2 && !bit csz2 2 then {i2} else ∅)
      have hfSet_card : fSet.card =
          b2n (bit (uMask w) 0 && !bit buw 0 && !bit csz2 0) +
          b2n (bit (uMask w) 1 && !bit buw 1 && !bit csz2 1) +
          b2n (bit (uMask w) 2 && !bit buw 2 && !bit csz2 2) := by
        by_cases c0 : (bit (uMask w) 0 && !bit buw 0 && !bit csz2 0) = true <;>
        by_cases c1 : (bit (uMask w) 1 && !bit buw 1 && !bit csz2 1) = true <;>
        by_cases c2 : (bit (uMask w) 2 && !bit buw 2 && !bit csz2 2) = true <;>
        simp [fSet,b2n,c0,c1,c2,hi01,hi01.symm,hi02,hi02.symm,hi12,hi12.symm]
      have hfSet_pc : fSet ⊆ pc A w := by
        intro col hcol
        have hbu_w := bit_mask3 (decide (i0 ∈ used c A w)) (decide (i1 ∈ used c A w)) (decide (i2 ∈ used c A w))
        have hcsz1_pc : ∀ (j : I) (Tj : ↑(Triples M)), j ∈ used c A w → c Tj = j → w ∉ Tj.1 → csz c j = 1 → j ∈ pc A w := by
          intro j Tj hjw hTjc hwTj h1
          rcases mem_union.mp hjw with ht | hp
          · obtain ⟨T, hwT, hTc⟩ := mem_tc.mp ht
            obtain ⟨Z, hZ⟩ := card_eq_one.mp h1
            have h1' : T = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTc⟩)
            have h2' : Tj = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTjc⟩)
            exact (hwTj ((h1'.trans h2'.symm) ▸ hwT)).elim
          · exact hp
        rcases mem_union.mp hcol with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · split_ifs at h0 with hc0
            · have hcol_eq := mem_singleton.mp h0; subst col
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc0
              have huin : i0 ∈ used c A w := of_decide_eq_true (hbu_w.2.1 ▸ hc0.1.1)
              have hc1' : csz c i0 = 1 := by
                have h1 := hpos i0;have hno : ¬ 2 ≤ csz c i0 := of_decide_eq_false (hcsz2_bits.2.1 ▸ hc0.2);clear * - h1 hno;omega
              exact hcsz1_pc i0 B0 huin hB0c (hb0 hc0.1.2).2 hc1'
            · simp at h0
          · split_ifs at h1 with hc1
            · have hcol_eq := mem_singleton.mp h1; subst col
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc1
              have huin : i1 ∈ used c A w := of_decide_eq_true (hbu_w.2.2.1 ▸ hc1.1.1)
              have hc1' : csz c i1 = 1 := by
                have h1 := hpos i1;have hno : ¬ 2 ≤ csz c i1 := of_decide_eq_false (hcsz2_bits.2.2.1 ▸ hc1.2);clear * - h1 hno;omega
              exact hcsz1_pc i1 B1 huin hB1c (hb1 hc1.1.2).2 hc1'
            · simp at h1
        · split_ifs at h2 with hc2
          · have hcol_eq := mem_singleton.mp h2; subst col
            simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc2
            have huin : i2 ∈ used c A w := of_decide_eq_true (hbu_w.2.2.2 ▸ hc2.1.1)
            have hc1' : csz c i2 = 1 := by
              have h1 := hpos i2;have hno : ¬ 2 ≤ csz c i2 := of_decide_eq_false (hcsz2_bits.2.2.2 ▸ hc2.2);clear * - h1 hno;omega
            exact hcsz1_pc i2 Tx huin hTxc (hb2 hc2.1.2) hc1'
          · simp at h2
      have hfSet_sub_U0 : fSet ⊆ U0 := by
        intro col hcol;rcases mem_union.mp hcol with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · split_ifs at h0
            · rcases mem_singleton.mp h0 with rfl;simp [U0]
            · simp at h0
          · split_ifs at h1
            · rcases mem_singleton.mp h1 with rfl;simp [U0]
            · simp at h1
        · split_ifs at h2
          · rcases mem_singleton.mp h2 with rfl;simp [U0]
          · simp at h2
      let pSet : Finset I := (pzA w).image Prod.snd
      have hpSet_card : pSet.card = pw := by
        rw [hpw_eq];exact card_image_of_injOn fun p hp q hq heq => by
          by_contra hne;exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).2 heq)
            (mem_filter.mp hp).2.2.1 (mem_filter.mp hq).2.2.1
      have hpSet_pc : pSet ⊆ pc A w := fun col hcol => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol
        exact mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩
      have hpSet_F0 : pSet ⊆ F0 := fun col hcol => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol;exact (mem_filter.mp hp).2.1
      have hdisj_fp : Disjoint fSet pSet := by
        rw [disjoint_left];intro col h1 h2;exact (mem_sdiff.mp (hpSet_F0 h2)).2 (hfSet_sub_U0 h1)
      have hpc_le_ac : (pc A w).card ≤ ac A w := by
        unfold pc ac;exact card_image_le
      rcases (show ba = 0 ∨ ba = 1 by clear * - hba1; omega) with rfl | rfl
      · have hle := (card_le_card (union_subset hfSet_pc hpSet_pc)).trans hpc_le_ac
        rw [card_union_of_disjoint hdisj_fp,hfSet_card,hpSet_card] at hle;clear * - hle;omega
      · rcases hbaW rfl with hw_eq | hw_eq
        · subst w; have hi0_pc : i0 ∈ pc A w0 := mem_pc.mpr ⟨_, hp0, by simp, rfl⟩
          have hi0_not_f : i0 ∉ fSet := fun h => by
            rcases mem_union.mp h with h01 | h2
            · rcases mem_union.mp h01 with h0 | h1
              · split_ifs at h0 with hc0
                · simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc0;exact (hb0 hc0.1.2).1 rfl
                · simp at h0
              · split_ifs at h1
                · exact hi01 (mem_singleton.mp h1)
                · simp at h1
            · split_ifs at h2
              · exact hi02 (mem_singleton.mp h2)
              · simp at h2
          have hi0_not_p : i0 ∉ pSet := fun h => (mem_sdiff.mp (hpSet_F0 h)).2 (by simp [U0])
          have hle := (card_le_card (insert_subset hi0_pc (union_subset hfSet_pc hpSet_pc))).trans hpc_le_ac
          rw [card_insert_of_notMem (by simp [hi0_not_f,hi0_not_p]), card_union_of_disjoint hdisj_fp,
              hfSet_card, hpSet_card] at hle;clear * - hle;omega
        · subst w; have hi1_pc : i1 ∈ pc A w1 := mem_pc.mpr ⟨_, hp1, by simp, rfl⟩
          have hi1_not_f : i1 ∉ fSet := fun h => by
            rcases mem_union.mp h with h01 | h2
            · rcases mem_union.mp h01 with h0 | h1
              · split_ifs at h0
                · exact hi01.symm (mem_singleton.mp h0)
                · simp at h0
              · split_ifs at h1 with hc1
                · simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc1;exact (hb1 hc1.1.2).1 rfl
                · simp at h1
            · split_ifs at h2
              · exact hi12 (mem_singleton.mp h2)
              · simp at h2
          have hi1_not_p : i1 ∉ pSet := fun h => (mem_sdiff.mp (hpSet_F0 h)).2 (by simp [U0])
          have hle := (card_le_card (insert_subset hi1_pc (union_subset hfSet_pc hpSet_pc))).trans hpc_le_ac
          rw [card_insert_of_notMem (by simp [hi1_not_f,hi1_not_p]), card_union_of_disjoint hdisj_fp,
              hfSet_card, hpSet_card] at hle;clear * - hle;omega
    have hF0_ge_mf : (if !bit bm 0 then 4 else p0) ≤ (used c A w0 ∩ F0).card ∧
        (if !bit bm 1 then 4 else p1) ≤ (used c A w1 ∩ F0).card ∧
        p2 ≤ (used c A w2 ∩ F0).card ∧ p3 ≤ (used c A w3 ∩ F0).card ∧ p4 ≤ (used c A w4 ∩ F0).card := by
      have hp_F0 : ∀ w : V, (pzA w).card ≤ (used c A w ∩ F0).card := fun w => by
        have hinj : Set.InjOn Prod.snd (pzA w : Set Entry) := fun p hp q hq heq => by
          by_contra hne;exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).2 heq)
            (mem_filter.mp hp).2.2.1 (mem_filter.mp hq).2.2.1
        rw [← card_image_of_injOn hinj]
        exact card_le_card fun col hcol => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol
          exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩),
            (mem_filter.mp hp).2.1⟩
      refine ⟨?_, ?_, hp_F0 w2, hp_F0 w3, hp_F0 w4⟩
      · rw [hbm_bits.2.1];by_cases h : rec0 = true
        · simp [h];exact hp_F0 w0
        · simp [h]
          have hsub : F0 ⊆ used c A w0 ∩ F0 := fun f hf => mem_inter.mpr ⟨by
            by_contra hfw;exact h (decide_eq_true ⟨f, hf, hfw⟩), hf⟩
          exact (by rw [← hF0_4];exact card_le_card hsub)
      · rw [hbm_bits.2.2];by_cases h : rec1 = true
        · simp [h];exact hp_F0 w1
        · simp [h]
          have hsub : F0 ⊆ used c A w1 ∩ F0 := fun f hf => mem_inter.mpr ⟨by
            by_contra hfw;exact h (decide_eq_true ⟨f, hf, hfw⟩), hf⟩
          exact (by rw [← hF0_4];exact card_le_card hsub)
    have hused_split : ∀ w : V, (used c A w).card = pop3 (uMask w) + (used c A w ∩ F0).card := by
      intro w;rw [hpop3_u w]
      have hdisj : Disjoint (used c A w ∩ U0) (used c A w ∩ F0) := by
        rw [disjoint_left];intro col h1 h2;exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      have heq : (used c A w ∩ U0) ∪ (used c A w ∩ F0) = used c A w := by
        ext col;simp only [mem_union,mem_inter,F0,mem_sdiff,mem_univ,true_and];exact ⟨fun h => h.elim And.left And.left, fun h => if hu : col ∈ U0 then Or.inl ⟨h, hu⟩ else Or.inr ⟨h, hu⟩⟩
      rw [← card_union_of_disjoint hdisj,heq]
    have hrec_Y : ∀ (w : V) (i : I), w ∈ W → (({x, w} : B), i) ∈ A → (∃ f ∈ F0, f ∉ used c A w) →
        ∀ y ∈ Y, i ∈ used c A y := by
      intro w i hwW hpw ⟨f, hfF0, hfw⟩ y hyY
      have hfx : f ∉ used c A x := by rw [hux_eq];exact (mem_sdiff.mp hfF0).2
      let D : Assign := insert (({x, w} : B), f) (A.erase (({x, w} : B), i))
      obtain ⟨hD, hrem, _, hphi, hix, hother⟩ := recolor_preserve_phi hA hpw hfx hfw
      have hDmin : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
      have hyx : y ≠ x := fun h => hxY (h ▸ hyY)
      have hyw : y ≠ w := fun h => disjoint_left.mp hdisjYW (h ▸ hyY) hwW
      by_contra hiy
      exact bna hD hDmin (hrem.symm ▸ (mem_nb.mp hyY : ({x, y} : B) ∈ remaining M A)) hix (by rw [hother y hyx hyw];exact hiy)
    have hnot_badC : (!bit csz2 2 && ((!bit csz2 0 && pop5 (and5 m0 28) == 0) || (!bit csz2 1 && pop5 (and5 m1 28) == 0))) = false := by
      by_contra h
      have htrue : (!bit csz2 2 && ((!bit csz2 0 && pop5 (and5 m0 28) == 0) || (!bit csz2 1 && pop5 (and5 m1 28) == 0))) = true := by
        exact Bool.eq_true_of_not_eq_false h
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at htrue
      have hc2_1 : csz c i2 = 1 := by
        have h1 := hpos i2;have hno : ¬ 2 ≤ csz c i2 := of_decide_eq_false (hcsz2_bits.2.2.2 ▸ htrue.1);clear * - h1 hno;omega
      have hcov2 : cover c i2 = Tx.1 := by
        ext v;rw [mem_cover_iff,mem_tc];constructor
        · rintro ⟨T, hvT, hTc⟩
          obtain ⟨Z, hZ⟩ := card_eq_one.mp hc2_1
          have h1 : T = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTc⟩)
          have h2 : Tx = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTxc⟩)
          exact (h1.trans h2.symm) ▸ hvT
        · intro hv;exact ⟨Tx, hv, hTxc⟩
      rcases htrue.2 with ⟨hc0_f, hdisj0⟩ | ⟨hc1_f, hdisj1⟩
      · have hc0_1 : csz c i0 = 1 := by
          have h1 := hpos i0;have hno : ¬ 2 ≤ csz c i0 := of_decide_eq_false (hcsz2_bits.2.1 ▸ hc0_f);clear * - h1 hno;omega
        have hcov0 : cover c i0 = B0.1 := by
          ext v;rw [mem_cover_iff,mem_tc];constructor
          · rintro ⟨T, hvT, hTc⟩
            obtain ⟨Z, hZ⟩ := card_eq_one.mp hc0_1
            have h1 : T = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTc⟩)
            have h2 : B0 = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hB0c⟩)
            exact (h1.trans h2.symm) ▸ hvT
          · intro hv;exact ⟨B0, hv, hB0c⟩
        obtain ⟨v, hv⟩ := k7_color_adj_of_no6 hc hno6 i0 i2 hi02
        rw [hcov0,hcov2] at hv;obtain ⟨hvB, hvT⟩ := mem_inter.mp hv
        rw [pop5_and5,hm0_bits.2.1,hm0_bits.2.2.1,hm0_bits.2.2.2.1,hm0_bits.2.2.2.2.1,hm0_bits.2.2.2.2.2] at hdisj0
        have h28 : bit 28 0 = false ∧ bit 28 1 = false ∧ bit 28 2 = true ∧ bit 28 3 = true ∧ bit 28 4 = true := by decide
        rw [h28.1,h28.2.1,h28.2.2.1,h28.2.2.2.1,h28.2.2.2.2] at hdisj0
        rw [hTx_eq] at hvT
        rcases (show v = x ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvT) with rfl | rfl | rfl | rfl
        · exact hxB0 hvB
        · simp [b2n,hvB] at hdisj0
        · exact hw3B0 hvB
        · exact hw4B0 hvB
      · have hc1_1 : csz c i1 = 1 := by
          have h1 := hpos i1;have hno : ¬ 2 ≤ csz c i1 := of_decide_eq_false (hcsz2_bits.2.2.1 ▸ hc1_f);clear * - h1 hno;omega
        have hcov1 : cover c i1 = B1.1 := by
          ext v;rw [mem_cover_iff,mem_tc];constructor
          · rintro ⟨T, hvT, hTc⟩
            obtain ⟨Z, hZ⟩ := card_eq_one.mp hc1_1
            have h1 : T = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hTc⟩)
            have h2 : B1 = Z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hB1c⟩)
            exact (h1.trans h2.symm) ▸ hvT
          · intro hv;exact ⟨B1, hv, hB1c⟩
        obtain ⟨v, hv⟩ := k7_color_adj_of_no6 hc hno6 i1 i2 hi12
        rw [hcov1,hcov2] at hv;obtain ⟨hvB, hvT⟩ := mem_inter.mp hv
        rw [pop5_and5,hm1_bits.2.1,hm1_bits.2.2.1,hm1_bits.2.2.2.1,hm1_bits.2.2.2.2.1,hm1_bits.2.2.2.2.2] at hdisj1
        have h28 : bit 28 0 = false ∧ bit 28 1 = false ∧ bit 28 2 = true ∧ bit 28 3 = true ∧ bit 28 4 = true := by decide
        rw [h28.1,h28.2.1,h28.2.2.1,h28.2.2.2.1,h28.2.2.2.2] at hdisj1
        rw [hTx_eq] at hvT
        rcases (show v = x ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvT) with rfl | rfl | rfl | rfl
        · exact hxB1 hvB
        · simp [b2n,hvB] at hdisj1
        · simp [b2n,hvB] at hdisj1
        · simp [b2n,hvB] at hdisj1
    let t0 := (B0.1 ∩ Y).card
    let t1 := (B1.1 ∩ Y).card
    have ht0_rng : 3 - pop5 m0 ≤ t0 ∧ t0 ≤ 4 - pop5 m0 := by
      have hbt := hB_t B0 hxB0;rw [← hpop0] at hbt;have h3 : 3 ≤ B0.1.card := (mem_filter.mp B0.2).2;have h4 := hB0_le4;clear * - hbt h3 h4;omega
    have ht1_rng : 3 - pop5 m1 ≤ t1 ∧ t1 ≤ 4 - pop5 m1 := by
      have hbt := hB_t B1 hxB1;rw [← hpop1] at hbt;have h3 : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2;have h4 := hB1_le4;clear * - hbt h3 h4;omega
    let badE := or10 ew (or10 (mF 28) (or10 (mF m0) (mF m1)))
    have hdisj_badE : ∀ (T : ↑(Triples M)) (S : Nat),
        T ≠ B0 → T ≠ B1 → T ≠ Tx →
        S = b2n (decide (w0 ∈ T.1)) + 2 * b2n (decide (w1 ∈ T.1)) + 4 * b2n (decide (w2 ∈ T.1)) +
            8 * b2n (decide (w3 ∈ T.1)) + 16 * b2n (decide (w4 ∈ T.1)) →
        d10 (mF S) badE = true := by
      intro T S hT0 hT1 hTx hSeq
      have hS := bit_mask5 (decide (w0 ∈ T.1)) (decide (w1 ∈ T.1)) (decide (w2 ∈ T.1)) (decide (w3 ∈ T.1)) (decide (w4 ∈ T.1))
      rw [← hSeq] at hS
      have hlin_disj : ∀ (U : ↑(Triples M)) (mU : Nat),
          T ≠ U → mU ≤ 31 →
          bit mU 0 = decide (w0 ∈ U.1) → bit mU 1 = decide (w1 ∈ U.1) →
          bit mU 2 = decide (w2 ∈ U.1) → bit mU 3 = decide (w3 ∈ U.1) → bit mU 4 = decide (w4 ∈ U.1) →
          d10 (mF S) (mF mU) = true := by
        intro U mU hTU hmU hb0 hb1 hb2 hb3 hb4
        have hTU' : T.1 ≠ U.1 := fun h => hTU (Subtype.ext h)
        have hlin := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
          U.1 (QuadCore.subset hM (mem_filter.mp U.2).1) hTU'
        have hno2 : ∀ {a b : V}, a ≠ b → a ∈ T.1 → b ∈ T.1 → a ∈ U.1 → b ∈ U.1 → False := fun hab haT hbT haU hbU => by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨haT, haU⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbT, hbU⟩)))
          rw [card_pair hab] at this;clear * - this hlin;omega
        rw [d10_iff];intro e he10
        rw [bit_mF S hS.1 e he10,bit_mF mU hmU e he10]
        have hpair : ∀ {a b : V}, a ≠ b →
            (!((decide (a ∈ T.1) && decide (b ∈ T.1)) && (decide (a ∈ U.1) && decide (b ∈ U.1)))) = true := by
          intro a b hab
          by_cases h : a ∈ T.1 ∧ b ∈ T.1 ∧ a ∈ U.1 ∧ b ∈ U.1
          · exact False.elim (hno2 hab h.1 h.2.1 h.2.2.1 h.2.2.2)
          · simp only [Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not];exact if haT : a ∈ T.1 then (if hbT : b ∈ T.1 then (if haU : a ∈ U.1 then Or.inr (Or.inr fun hbU => h ⟨haT, hbT, haU, hbU⟩) else Or.inr (Or.inl haU)) else Or.inl (Or.inr hbT)) else Or.inl (Or.inl haT)
        interval_cases e
        · simp only [eA,eB,hS.2.1,hS.2.2.1,hb0,hb1];exact hpair hw01
        · simp only [eA,eB,hS.2.1,hS.2.2.2.1,hb0,hb2];exact hpair hw02
        · simp only [eA,eB,hS.2.1,hS.2.2.2.2.1,hb0,hb3];exact hpair hw03
        · simp only [eA,eB,hS.2.1,hS.2.2.2.2.2,hb0,hb4];exact hpair hw04
        · simp only [eA,eB,hS.2.2.1,hS.2.2.2.1,hb1,hb2];exact hpair hw12
        · simp only [eA,eB,hS.2.2.1,hS.2.2.2.2.1,hb1,hb3];exact hpair hw13
        · simp only [eA,eB,hS.2.2.1,hS.2.2.2.2.2,hb1,hb4];exact hpair hw14
        · simp only [eA,eB,hS.2.2.2.1,hS.2.2.2.2.1,hb2,hb3];exact hpair hw23
        · simp only [eA,eB,hS.2.2.2.1,hS.2.2.2.2.2,hb2,hb4];exact hpair hw24
        · simp only [eA,eB,hS.2.2.2.2.1,hS.2.2.2.2.2,hb3,hb4];exact hpair hw34
      have hd_ew : d10 (mF S) ew = true := by
        have hsym := hdisj_forb T S hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2
        rw [d10_iff] at hsym ⊢;intro e he;simpa [Bool.and_comm] using hsym e he
      have h28 : bit 28 0 = false ∧ bit 28 1 = false ∧ bit 28 2 = true ∧ bit 28 3 = true ∧ bit 28 4 = true := by decide
      have hd_Tx : d10 (mF S) (mF 28) = true := hlin_disj Tx 28 hTx (by decide)
        (by rw [h28.1,decide_eq_false (by rw [hTx_eq];simp [hw0x,hw02,hw03,hw04])])
        (by rw [h28.2.1,decide_eq_false (by rw [hTx_eq];simp [hw1x,hw12,hw13,hw14])])
        (by rw [h28.2.2.1,decide_eq_true (by rw [hTx_eq];simp)])
        (by rw [h28.2.2.2.1,decide_eq_true (by rw [hTx_eq];simp)])
        (by rw [h28.2.2.2.2,decide_eq_true (by rw [hTx_eq];simp)])
      have hd_B0 : d10 (mF S) (mF m0) = true :=
        hlin_disj B0 m0 hT0 hm0_bits.1 hm0_bits.2.1 hm0_bits.2.2.1 hm0_bits.2.2.2.1 hm0_bits.2.2.2.2.1 hm0_bits.2.2.2.2.2
      have hd_B1 : d10 (mF S) (mF m1) = true :=
        hlin_disj B1 m1 hT1 hm1_bits.1 hm1_bits.2.1 hm1_bits.2.2.1 hm1_bits.2.2.2.1 hm1_bits.2.2.2.2.1 hm1_bits.2.2.2.2.2
      exact d10_or10_right (by clear * - hew_bits; omega) (or10_le _ _) hd_ew
        (d10_or10_right (mF_le 28) (or10_le _ _) hd_Tx
          (d10_or10_right (mF_le m0) (mF_le m1) hd_B0 hd_B1))
    have hcU :
        ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4) ≤ 12 + (p0 + p1 + p2 + p3 + p4)) ∧
        (pop3 u0 + p0 ≤ (used c A w0).card ∧ pop3 u1 + p1 ≤ (used c A w1).card ∧
         pop3 u2 + p2 ≤ (used c A w2).card ∧ pop3 u3 + p3 ≤ (used c A w3).card ∧
         pop3 u4 + p4 ≤ (used c A w4).card) ∧
        cU m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 = true := by
      clear hG1 hG2 hG3 hG4 hnoay hY5_0 hpop1_le4 hord_pop hov_le1 hm0_canon hm1_28 hdisj_ew hnbW_card hW5 hU0_3 hux3 hF0_eq hB0_le4 hB1_le4 hpop0 hpop1
      let td0 := b2n (bit m1 0);let td1 := b2n (bit m0 1)
      let td2 := 1 + b2n (bit m0 2) + b2n (bit m1 2)
      let td3 := 1 + b2n (bit m0 3) + b2n (bit m1 3)
      let td4 := 1 + b2n (bit m0 4) + b2n (bit m1 4)
      let mf0 := if !bit bm 0 then 4 else p0
      let mf1 := if !bit bm 1 then 4 else p1
      let cap0 := min (if r0 == 6 || 0 < p0 then 8 else 9) (11 - 2 * td0)
      let cap1 := min (if r1 == 6 || 0 < p1 then 8 else 9) (11 - 2 * td1)
      let cap2 := min (if r2 == 6 || 0 < p2 then 8 else 9) (10 - 2 * td2)
      let cap3 := min (if r3 == 6 || 0 < p3 then 8 else 9) (10 - 2 * td3)
      let cap4 := min (if r4 == 6 || 0 < p4 then 8 else 9) (10 - 2 * td4)
      let ma0 := cap0 - r0;let ma1 := cap1 - r1;let ma2 := cap2 - r2;let ma3 := cap3 - r3;let ma4 := cap4 - r4
      let fA0 := pop3 (diff3 (diff3 u0 bu0) csz2)
      let fA1 := pop3 (diff3 (diff3 u1 bu1) csz2)
      let fA2 := pop3 (diff3 (diff3 u2 bu2) csz2)
      let fA3 := pop3 (diff3 (diff3 u3 bu3) csz2)
      let fA4 := pop3 (diff3 (diff3 u4 bu4) csz2)
      let uM0 := pop3 u0 + mf0;let uM1 := pop3 u1 + mf1
      let uM2 := pop3 u2 + p2;let uM3 := pop3 u3 + p3;let uM4 := pop3 u4 + p4
      let na0 := max (1 + p0 + fA0) (2 * uM0 + r0 - 11)
      let na1 := max (1 + p1 + fA1) (2 * uM1 + r1 - 11)
      let na2 := max (p2 + fA2) (2 * uM2 + r2 + 1 - 11)
      let na3 := max (p3 + fA3) (2 * uM3 + r3 + 1 - 11)
      let na4 := max (p4 + fA4) (2 * uM4 + r4 + 1 - 11)
      let uh0 := min 7 (min (4 + pop3 u0) ((11 - r0 + ma0) / 2))
      let uh1 := min 7 (min (4 + pop3 u1) ((11 - r1 + ma1) / 2))
      let uh2 := min 7 (min (4 + pop3 u2) ((10 - r2 + ma2) / 2))
      let uh3 := min 7 (min (4 + pop3 u3) ((10 - r3 + ma3) / 2))
      let uh4 := min 7 (min (4 + pop3 u4) ((10 - r4 + ma4) / 2))
      have hw_stat : ∀ (w : V) (buw tdw qdw ba pw rw mfw : Nat),
          w ∈ W → ba ≤ 1 → (ba = 1 → w = w0 ∨ w = w1) →
          (bit buw 0 = false → (w = w0 → False) ∧ w ∉ B0.1) →
          (bit buw 1 = false → (w = w1 → False) ∧ w ∉ B1.1) →
          (bit buw 2 = false → w ∉ Tx.1) →
          tdw ≤ td M w → qdw ≤ quadDegree L w → pw = (pzA w).card →
          rw ≤ rdeg M A w → (rw = 6 → rdeg M A w = 6) →
          mfw ≤ (used c A w ∩ F0).card →
          let cap := min (if rw == 6 || 0 < pw then 8 else 9) (11 - qdw - 2 * tdw)
          let ma := cap - rw
          let fA := pop3 (diff3 (diff3 (uMask w) buw) csz2)
          let uM := pop3 (uMask w) + mfw
          let na := max (ba + pw + fA) (2 * uM + rw + qdw - 11)
          let uh := min 7 (min (4 + pop3 (uMask w)) ((11 - qdw - rw + ma) / 2))
          pd M w ≤ cap ∧ na ≤ ac A w ∧ ac A w ≤ ma ∧ uM ≤ (used c A w).card ∧ (used c A w).card ≤ uh ∧
          rw + qdw + pop3 (uMask w) + tdw + pw ≤ 11 := by
        intro w buw tdw qdw ba pw rw mfw hwW hba1 hbaW hb0 hb1 hb2 htdw hqdw hpw_eq hrw hrw6 hmfw
        have hdb := QuadCore.vertexBudget hM w;rw [← pd_eq_pairDegree] at hdb
        have htd_L := td_le_largeDegree hM w;have hpd9 := pd_le_nine hM w
        have hsp := residual_split hA w;have huc := used_card hc hA w
        have hus := hused_split w
        have hF0_le4 : (used c A w ∩ F0).card ≤ 4 := (card_le_card inter_subset_right).trans (le_of_eq hF0_4)
        have hu7 : (used c A w).card ≤ 7 := (card_le_univ _).trans (by simp)
        have hfA := hfA_le w buw ba pw hwW hba1 hbaW hb0 hb1 hb2 hpw_eq
        have hp_le_F0 : pw ≤ (used c A w ∩ F0).card := by
          rw [hpw_eq];have hinj : Set.InjOn Prod.snd (pzA w : Set Entry) := fun p hp q hq heq => by
            have hp' := Finset.mem_coe.mp hp;have hq' := Finset.mem_coe.mp hq
            by_contra hne;exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).2 heq)
              (mem_filter.mp hp').2.2.1 (mem_filter.mp hq').2.2.1
          rw [← card_image_of_injOn hinj]
          exact card_le_card fun col hcol => by
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol
            exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩),
              (mem_filter.mp hp).2.1⟩
        have hpd_cap : pd M w ≤ min (if rw == 6 || 0 < pw then 8 else 9) (11 - qdw - 2 * tdw) := by
          have h89 : pd M w ≤ if rw == 6 || 0 < pw then 8 else 9 := by
            by_cases hp0' : 0 < pw
            · have := ((hpz_props w hwW).1 (hpw_eq ▸ hp0')).2;simp [hp0'];exact this
            · by_cases hr6' : rw = 6
              · have hrw6' := hrw6 hr6'
                have hac2 : ac A w ≤ 2 := by by_contra hgt;exact hno63 A hA hmin w hrw6' (by clear * - hgt hsp hpd9 hrw6'; omega)
                simp [hr6']; clear * - hsp hrw6' hac2; omega
              · simp [hp0',hr6'];exact hpd9
          clear * - hdb htd_L htdw hqdw h89; omega
        clear * - hdb htd_L hsp huc hus hF0_le4 hu7 hfA hp_le_F0 hpd_cap htdw hqdw hrw hmfw
        exact ⟨hpd_cap, by omega, by omega, by omega, by omega, by omega⟩
      have hb2n1 : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
      have hs0 := hw_stat w0 bu0 td0 0 1 p0 r0 mf0 (by simp [W]) (Nat.le_refl _) (fun _ => Or.inl rfl)
        (fun h => by rw [hbu0_bits.1] at h;exact nomatch h)
        (fun h => ⟨hw01, by rw [hbu0_bits.2.1,hm1_bits.2.1] at h;exact of_decide_eq_false h⟩)
        (fun _ => by rw [hTx_eq];simp [hw0x,hw02,hw03,hw04])
        htd_ge0 (Nat.zero_le _) rfl hr_le.1 (fun h6 => by
          by_cases hp : 0 < p0
          · simp [r0,hp] at h6;exact h6
          · have hle4 : degW ew 0 ≤ 4 := by rw [hew_bits.2.1];have h1 := hb2n1 (decide ({w0, w1} ∈ E));have h2 := hb2n1 (decide ({w0, w2} ∈ E));have h3 := hb2n1 (decide ({w0, w3} ∈ E));have h4 := hb2n1 (decide ({w0, w4} ∈ E));clear * - h1 h2 h3 h4;omega
            simp [r0,hp] at h6;clear * - h6 hle4;omega)
        hF0_ge_mf.1
      have hs1 := hw_stat w1 bu1 td1 0 1 p1 r1 mf1 (by simp [W]) (Nat.le_refl _) (fun _ => Or.inr rfl)
        (fun h => ⟨hw01.symm, by rw [hbu1_bits.1,hm0_bits.2.2.1] at h;exact of_decide_eq_false h⟩)
        (fun h => by rw [hbu1_bits.2.1] at h;exact nomatch h)
        (fun _ => by rw [hTx_eq];simp [hw1x,hw12,hw13,hw14])
        htd_ge1 (Nat.zero_le _) rfl hr_le.2.1 (fun h6 => by
          by_cases hp : 0 < p1
          · simp [r1,hp] at h6;exact h6
          · have hle4 : degW ew 1 ≤ 4 := by rw [hew_bits.2.2.1];have h1 := hb2n1 (decide ({w0, w1} ∈ E));have h2 := hb2n1 (decide ({w1, w2} ∈ E));have h3 := hb2n1 (decide ({w1, w3} ∈ E));have h4 := hb2n1 (decide ({w1, w4} ∈ E));clear * - h1 h2 h3 h4;omega
            simp [r1,hp] at h6;clear * - h6 hle4;omega)
        hF0_ge_mf.2.1
      have hs2 := hw_stat w2 bu2 td2 1 0 p2 r2 p2 (by simp [W]) (Nat.zero_le _) (fun h => absurd h (by decide))
        (fun h => ⟨hw02.symm, by rw [hbu2_bits.1,hm0_bits.2.2.2.1] at h;exact of_decide_eq_false h⟩)
        (fun h => ⟨hw12.symm, by rw [hbu2_bits.2.1,hm1_bits.2.2.2.1] at h;exact of_decide_eq_false h⟩)
        (fun h => by rw [hbu2_bits.2.2] at h;exact nomatch h)
        (by dsimp only [td2]; rw [hm0_bits.2.2.2.1,hm1_bits.2.2.2.1];exact htd_ge234 w2 (by simp)) (hqd_ge w2 (by simp)) rfl hr_le.2.2.1
        (fun h6 => by
          by_cases hp : 0 < p2
          · simp [r2,hp] at h6;exact h6
          · have hle2 : degW ew 2 ≤ 2 := by rw [hew_bits.2.2.2.1];have h1 := hb2n1 (decide ({w0, w2} ∈ E));have h2 := hb2n1 (decide ({w1, w2} ∈ E));clear * - h1 h2;omega
            simp [r2,hp] at h6;clear * - h6 hle2;omega)
        hF0_ge_mf.2.2.1
      have hs3 := hw_stat w3 bu3 td3 1 0 p3 r3 p3 (by simp [W]) (Nat.zero_le _) (fun h => absurd h (by decide))
        (fun h => ⟨hw03.symm, by rw [hbu3_bits.1,hm0_bits.2.2.2.2.1] at h;exact of_decide_eq_false h⟩)
        (fun h => ⟨hw13.symm, by rw [hbu3_bits.2.1,hm1_bits.2.2.2.2.1] at h;exact of_decide_eq_false h⟩)
        (fun h => by rw [hbu3_bits.2.2] at h;exact nomatch h)
        (by dsimp only [td3]; rw [hm0_bits.2.2.2.2.1,hm1_bits.2.2.2.2.1];exact htd_ge234 w3 (by simp)) (hqd_ge w3 (by simp)) rfl hr_le.2.2.2.1
        (fun h6 => by
          by_cases hp : 0 < p3
          · simp [r3,hp] at h6;exact h6
          · have hle2 : degW ew 3 ≤ 2 := by rw [hew_bits.2.2.2.2.1];have h1 := hb2n1 (decide ({w0, w3} ∈ E));have h2 := hb2n1 (decide ({w1, w3} ∈ E));clear * - h1 h2;omega
            simp [r3,hp] at h6;clear * - h6 hle2;omega)
        hF0_ge_mf.2.2.2.1
      have hs4 := hw_stat w4 bu4 td4 1 0 p4 r4 p4 (by simp [W]) (Nat.zero_le _) (fun h => absurd h (by decide))
        (fun h => ⟨hw04.symm, by rw [hbu4_bits.1,hm0_bits.2.2.2.2.2] at h;exact of_decide_eq_false h⟩)
        (fun h => ⟨hw14.symm, by rw [hbu4_bits.2.1,hm1_bits.2.2.2.2.2] at h;exact of_decide_eq_false h⟩)
        (fun h => by rw [hbu4_bits.2.2] at h;exact nomatch h)
        (by dsimp only [td4]; rw [hm0_bits.2.2.2.2.2,hm1_bits.2.2.2.2.2];exact htd_ge234 w4 (by simp)) (hqd_ge w4 (by simp)) rfl hr_le.2.2.2.2
        (fun h6 => by
          by_cases hp : 0 < p4
          · simp [r4,hp] at h6;exact h6
          · have hle2 : degW ew 4 ≤ 2 := by rw [hew_bits.2.2.2.2.2.1];have h1 := hb2n1 (decide ({w0, w4} ∈ E));have h2 := hb2n1 (decide ({w1, w4} ∈ E));clear * - h1 h2;omega
            simp [r4,hp] at h6;clear * - h6 hle2;omega)
        hF0_ge_mf.2.2.2.2
      have hedge_ok : ∀ (a b : V) (uha uhb : Nat),
          ({a, b} : B) ∈ E → (used c A a).card ≤ uha → (used c A b).card ≤ uhb →
          or3 (uMask a) (uMask b) = 7 ∧ 7 + pop3 (and3 (uMask a) (uMask b)) ≤ uha + uhb := by
        intro a b uha uhb habE ha hb
        have hunion : used c A a ∪ used c A b = univ := by
          ext col;simp only [mem_union,mem_univ,iff_true]
          by_contra h;push_neg at h;exact bna hA hmin habE h.1 h.2
        have hba := bit_mask3 (decide (i0 ∈ used c A a)) (decide (i1 ∈ used c A a)) (decide (i2 ∈ used c A a))
        have hbb := bit_mask3 (decide (i0 ∈ used c A b)) (decide (i1 ∈ used c A b)) (decide (i2 ∈ used c A b))
        have hor : or3 (uMask a) (uMask b) = 7 := or3_eq_seven
          (by rw [hba.2.1,hbb.2.1];exact (mem_union.mp (hunion.symm ▸ mem_univ i0)).elim (fun h => Or.inl (decide_eq_true h)) (fun h => Or.inr (decide_eq_true h)))
          (by rw [hba.2.2.1,hbb.2.2.1];exact (mem_union.mp (hunion.symm ▸ mem_univ i1)).elim (fun h => Or.inl (decide_eq_true h)) (fun h => Or.inr (decide_eq_true h)))
          (by rw [hba.2.2.2,hbb.2.2.2];exact (mem_union.mp (hunion.symm ▸ mem_univ i2)).elim (fun h => Or.inl (decide_eq_true h)) (fun h => Or.inr (decide_eq_true h)))
        have hand : pop3 (and3 (uMask a) (uMask b)) ≤ (used c A a ∩ used c A b).card := by
          rw [pop3_and3,hba.2.1,hba.2.2.1,hba.2.2.2,hbb.2.1,hbb.2.2.1,hbb.2.2.2]
          have h1 : (used c A a ∩ used c A b ∩ U0).card ≤ (used c A a ∩ used c A b).card := card_le_card inter_subset_left
          have h2 : (used c A a ∩ used c A b ∩ U0).card =
              ∑ j ∈ U0, if j ∈ used c A a ∩ used c A b then 1 else 0 := by
            exact b14_inter_card_eq_sum _ _
          rw [h2] at h1
          simp only [U0,sum_insert (show i0 ∉ ({i1,i2} : Finset I) by simp [hi01,hi02]), sum_pair hi12, mem_inter] at h1
          have ht : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
              b2n (decide P && decide Q) = if P ∧ Q then 1 else 0 := by
            intro P Q _ _;by_cases hP : P <;> by_cases hQ : Q <;> simp [b2n,hP,hQ]
          rw [ht,ht,ht];clear * - h1;omega
        have hcu := card_union_add_card_inter (used c A a) (used c A b)
        rw [hunion,card_univ,Fintype.card_fin] at hcu
        exact ⟨hor, by clear * - hcu hand ha hb; omega⟩
      have hokE_pair : ∀ (e : Nat) (a b : V) (uha uhb : Nat),
          bit ew e = decide (({a, b} : B) ∈ E) → (used c A a).card ≤ uha → (used c A b).card ≤ uhb →
          (!bit ew e || (or3 (uMask a) (uMask b) == 7 && 7 + pop3 (and3 (uMask a) (uMask b)) ≤ uha + uhb)) = true := by
        intro e a b uha uhb he ha hb
        rw [he];by_cases hE : ({a, b} : B) ∈ E
        · have ⟨h1, h2⟩ := hedge_ok a b uha uhb hE ha hb
          simp [hE,h1,h2]
        · simp [hE]
      have hokU : (sub3 bu0 u0 && sub3 bu1 u1 && sub3 bu2 u2 && sub3 bu3 u3 && sub3 bu4 u4 &&
          na0 ≤ ma0 && na1 ≤ ma1 && na2 ≤ ma2 && na3 ≤ ma3 && na4 ≤ ma4 &&
          uM0 ≤ uh0 && uM1 ≤ uh1 && uM2 ≤ uh2 && uM3 ≤ uh3 && uM4 ≤ uh4 &&
          r0 + pop3 u0 + td0 + p0 ≤ 11 && r1 + pop3 u1 + td1 + p1 ≤ 11 &&
          r2 + 1 + pop3 u2 + td2 + p2 ≤ 11 && r3 + 1 + pop3 u3 + td3 + p3 ≤ 11 &&
          r4 + 1 + pop3 u4 + td4 + p4 ≤ 11) = true := by
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub_u0, hsub_u1⟩, hsub_u2⟩, hsub_u3⟩, hsub_u4⟩,
          hs0.2.1.trans hs0.2.2.1⟩, hs1.2.1.trans hs1.2.2.1⟩,
          by have h := hs2.2.1.trans hs2.2.2.1; rw [Nat.zero_add] at h; exact h⟩,
          by have h := hs3.2.1.trans hs3.2.2.1; rw [Nat.zero_add] at h; exact h⟩,
          by have h := hs4.2.1.trans hs4.2.2.1; rw [Nat.zero_add] at h; exact h⟩,
          hs0.2.2.2.1.trans hs0.2.2.2.2.1⟩, hs1.2.2.2.1.trans hs1.2.2.2.2.1⟩,
          hs2.2.2.2.1.trans hs2.2.2.2.2.1⟩, hs3.2.2.2.1.trans hs3.2.2.2.2.1⟩,
          hs4.2.2.2.1.trans hs4.2.2.2.2.1⟩,
          by have := hs0.2.2.2.2.2; clear * - this; omega⟩,
          by have := hs1.2.2.2.2.2; clear * - this; omega⟩,
          hs2.2.2.2.2.2⟩, hs3.2.2.2.2.2⟩, hs4.2.2.2.2.2⟩
      have hokE : ((!bit ew 0 || (or3 u0 u1 == 7 && 7 + pop3 (and3 u0 u1) ≤ uh0 + uh1)) &&
          (!bit ew 1 || (or3 u0 u2 == 7 && 7 + pop3 (and3 u0 u2) ≤ uh0 + uh2)) &&
          (!bit ew 2 || (or3 u0 u3 == 7 && 7 + pop3 (and3 u0 u3) ≤ uh0 + uh3)) &&
          (!bit ew 3 || (or3 u0 u4 == 7 && 7 + pop3 (and3 u0 u4) ≤ uh0 + uh4)) &&
          (!bit ew 4 || (or3 u1 u2 == 7 && 7 + pop3 (and3 u1 u2) ≤ uh1 + uh2)) &&
          (!bit ew 5 || (or3 u1 u3 == 7 && 7 + pop3 (and3 u1 u3) ≤ uh1 + uh3)) &&
          (!bit ew 6 || (or3 u1 u4 == 7 && 7 + pop3 (and3 u1 u4) ≤ uh1 + uh4)) &&
          (!bit ew 7 || (or3 u2 u3 == 7 && 7 + pop3 (and3 u2 u3) ≤ uh2 + uh3)) &&
          (!bit ew 8 || (or3 u2 u4 == 7 && 7 + pop3 (and3 u2 u4) ≤ uh2 + uh4)) &&
          (!bit ew 9 || (or3 u3 u4 == 7 && 7 + pop3 (and3 u3 u4) ≤ uh3 + uh4))) = true := by
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · exact hokE_pair 0 w0 w1 uh0 uh1 hew_bits.2.2.2.2.2.2.1 hs0.2.2.2.2.1 hs1.2.2.2.2.1
        · exact hokE_pair 1 w0 w2 uh0 uh2 hew_bits.2.2.2.2.2.2.2.1 hs0.2.2.2.2.1 hs2.2.2.2.2.1
        · exact hokE_pair 2 w0 w3 uh0 uh3 hew_bits.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.1 hs3.2.2.2.2.1
        · exact hokE_pair 3 w0 w4 uh0 uh4 hew_bits.2.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.1 hs4.2.2.2.2.1
        · exact hokE_pair 4 w1 w2 uh1 uh2 hew_bits.2.2.2.2.2.2.2.2.2.2.1 hs1.2.2.2.2.1 hs2.2.2.2.2.1
        · exact hokE_pair 5 w1 w3 uh1 uh3 hew_bits.2.2.2.2.2.2.2.2.2.2.2.1 hs1.2.2.2.2.1 hs3.2.2.2.2.1
        · exact hokE_pair 6 w1 w4 uh1 uh4 hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.1 hs1.2.2.2.2.1 hs4.2.2.2.2.1
        · simp [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        · simp [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        · simp [hew_bits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      let nw0 := r0 - degW ew 0;let nw1 := r1 - degW ew 1
      let nw2 := r2 - degW ew 2;let nw3 := r3 - degW ew 3;let nw4 := r4 - degW ew 4
      let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
      let P := p0 + p1 + p2 + p3 + p4
      let sp := 14 + (r0 + na0 + nw0 + p0) + (r1 + na1 + nw1 + p1) + (r2 + na2 + nw2 + p2) +
                     (r3 + na3 + nw3 + p3) + (r4 + na4 + nw4 + p4)
      have heRYW_le : eRYW ≤ ∑ y ∈ Y, (rdeg M A y - 1) := by
        have hY_le : ∀ y ∈ Y, (nb E y ∩ W).card ≤ rdeg M A y - 1 := fun y hyY => by
          rw [← hnbE_card y]
          have hx_in : x ∈ nb E y := by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp hyY
          have := card_le_card (insert_subset hx_in inter_subset_left : insert x (nb E y ∩ W) ⊆ nb E y)
          rw [card_insert_of_notMem (fun h => hxW (mem_inter.mp h).2)] at this; clear * - this; omega
        have h0 := hnbE_part w0 (by simp [W]);rw [← he0_eq] at h0
        have h1 := hnbE_part w1 (by simp [W]);rw [← he1_eq] at h1
        have h2 := hnbE_part w2 (by simp [W]);rw [← he2_eq] at h2
        have h3 := hnbE_part w3 (by simp [W]);rw [← he3_eq] at h3
        have h4 := hnbE_part w4 (by simp [W]);rw [← he4_eq] at h4
        have hsum := sum_le_sum hY_le;dsimp only [eRYW, nw0, nw1, nw2, nw3, nw4];clear * - hsum hsum_WY hW_nw_sum h0 h1 h2 h3 h4 hr_le;omega
      have hsumAcY_geP : P ≤ ∑ y ∈ Y, ac A y := by
        dsimp only [P]; rw [← hAF0Y_partW]
        calc AF0Y.card = ∑ p ∈ AF0Y, (p.1 ∩ Y).card := by
              rw [sum_congr rfl fun p hp => (mem_filter.mp hp).2.2,sum_const,smul_eq_mul,mul_one]
          _ = ∑ p ∈ AF0Y, ∑ y ∈ Y, if y ∈ p.1 then 1 else 0 := sum_congr rfl fun p _ => by
              exact b14_inter_card_eq_sum _ _
          _ = ∑ y ∈ Y, ∑ p ∈ AF0Y, if y ∈ p.1 then 1 else 0 := sum_comm
          _ ≤ ∑ y ∈ Y, ac A y := sum_le_sum fun y _ => by
              rw [← sum_filter,← card_eq_sum_ones]
              exact card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
      have hsp_le : sp ≤ ∑ v : V, pd M v := by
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
        have hY_r : 6 + eRYW ≤ ∑ y ∈ Y, rdeg M A y := by
          have h1 : ∑ y ∈ Y, rdeg M A y = (∑ y ∈ Y, (rdeg M A y - 1)) + 6 := by
            have hpt : ∀ y ∈ Y, rdeg M A y = (rdeg M A y - 1) + 1 := fun y hy => by
              have h1' : 1 ≤ rdeg M A y := Finset.one_le_card.mpr ⟨({x, y} : B), mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩⟩; clear * - h1'; omega
            rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,hY6,mul_one]
          clear * - h1 heRYW_le; generalize eRYW = _eR at heRYW_le ⊢; omega
        have h0 := residual_split hA w0;have h1 := residual_split hA w1
        have h2 := residual_split hA w2;have h3 := residual_split hA w3;have h4 := residual_split hA w4
        have ha0 : na0 ≤ ac A w0 := hs0.2.1
        have ha1 : na1 ≤ ac A w1 := hs1.2.1
        have ha2 : na2 ≤ ac A w2 := by have h := hs2.2.1; rw [Nat.zero_add] at h; exact h
        have ha3 : na3 ≤ ac A w3 := by have h := hs3.2.1; rw [Nat.zero_add] at h; exact h
        have ha4 : na4 ≤ ac A w4 := by have h := hs4.2.1; rw [Nat.zero_add] at h; exact h
        dsimp only [sp, eRYW, P] at hY_r hsumAcY_geP ⊢
        clear * - hVsplit hpdx hpdW hpdY hY_r hsumAcY_geP h0 h1 h2 h3 h4 hr_le ha0 ha1 ha2 ha3 ha4
        generalize na0 = _na0 at ha0 ⊢; generalize na1 = _na1 at ha1 ⊢; generalize na2 = _na2 at ha2 ⊢
        generalize na3 = _na3 at ha3 ⊢; generalize na4 = _na4 at ha4 ⊢
        omega
      have hsum72 := sum_pd_le_72 hL hM
      let rem0 := 11 - r0 - pop3 u0 - td0 - p0;let rem1 := 11 - r1 - pop3 u1 - td1 - p1
      let rem2 := 10 - r2 - pop3 u2 - td2 - p2;let rem3 := 10 - r3 - pop3 u3 - td3 - p3;let rem4 := 10 - r4 - pop3 u4 - td4 - p4
      let mt0 := min (4 - p0) (rem0 / 2);let mt1 := min (4 - p1) (rem1 / 2)
      let mt2 := min (4 - p2) (rem2 / 2);let mt3 := min (4 - p3) (rem3 / 2);let mt4 := min (4 - p4) (rem4 / 2)
      let blkW := b2n (mt0 == 0) + b2n (mt1 == 0) * 2 + b2n (mt2 == 0) * 4 + b2n (mt3 == 0) * 8 + b2n (mt4 == 0) * 16
      have hblk_bits : bit blkW 0 = (mt0 == 0) ∧ bit blkW 1 = (mt1 == 0) ∧ bit blkW 2 = (mt2 == 0) ∧
          bit blkW 3 = (mt3 == 0) ∧ bit blkW 4 = (mt4 == 0) := by
        have h := bit_mask5 (mt0 == 0) (mt1 == 0) (mt2 == 0) (mt3 == 0) (mt4 == 0)
        have heq : blkW = b2n (mt0 == 0) + 2 * b2n (mt1 == 0) + 4 * b2n (mt2 == 0) + 8 * b2n (mt3 == 0) + 16 * b2n (mt4 == 0) := by
          simp only [blkW];ring
        rw [heq];exact h.2
      have hmt0 : (RF0.filter fun T => w0 ∈ T.1).card ≤ mt0 :=
        htdF_w_le w0 td0 0 (pop3 u0) p0 r0 (by simp [W]) htdU_0 (Nat.zero_le _) (le_of_eq (hpop3_u w0)) rfl hr_le.1
      have hmt1 : (RF0.filter fun T => w1 ∈ T.1).card ≤ mt1 :=
        htdF_w_le w1 td1 0 (pop3 u1) p1 r1 (by simp [W]) htdU_1 (Nat.zero_le _) (le_of_eq (hpop3_u w1)) rfl hr_le.2.1
      have hmt2 : (RF0.filter fun T => w2 ∈ T.1).card ≤ mt2 := by
        have h := htdF_w_le w2 td2 1 (pop3 u2) p2 r2 (by simp [W]) (by dsimp only [td2]; rw [hm0_bits.2.2.2.1,hm1_bits.2.2.2.1];exact htdU_234 w2 (by simp))
          (hqd_ge w2 (by simp)) (le_of_eq (hpop3_u w2)) rfl hr_le.2.2.1
        rw [Nat.sub_right_comm 11 r2 1] at h; exact h
      have hmt3 : (RF0.filter fun T => w3 ∈ T.1).card ≤ mt3 := by
        have h := htdF_w_le w3 td3 1 (pop3 u3) p3 r3 (by simp [W]) (by dsimp only [td3]; rw [hm0_bits.2.2.2.2.1,hm1_bits.2.2.2.2.1];exact htdU_234 w3 (by simp))
          (hqd_ge w3 (by simp)) (le_of_eq (hpop3_u w3)) rfl hr_le.2.2.2.1
        rw [Nat.sub_right_comm 11 r3 1] at h; exact h
      have hmt4 : (RF0.filter fun T => w4 ∈ T.1).card ≤ mt4 := by
        have h := htdF_w_le w4 td4 1 (pop3 u4) p4 r4 (by simp [W]) (by dsimp only [td4]; rw [hm0_bits.2.2.2.2.2,hm1_bits.2.2.2.2.2];exact htdU_234 w4 (by simp))
          (hqd_ge w4 (by simp)) (le_of_eq (hpop3_u w4)) rfl hr_le.2.2.2.2
        rw [Nat.sub_right_comm 11 r4 1] at h; exact h
      let wm := fun c_idx excl =>
        b2n (!bit excl 0 && bit u0 c_idx && 1 ≤ rem0) +
        b2n (!bit excl 1 && bit u1 c_idx && 1 ≤ rem1) * 2 +
        b2n (!bit excl 2 && bit u2 c_idx && 1 ≤ rem2) * 4 +
        b2n (!bit excl 3 && bit u3 c_idx && 1 ≤ rem3) * 8 +
        b2n (!bit excl 4 && bit u4 c_idx && 1 ≤ rem4) * 16
      have hsecond_blk : ∀ (c_idx : Nat) (col : I) (Bfirst : ↑(Triples M)) (excl : Nat),
          c_idx < 3 → c Bfirst = col → 2 ≤ csz c col →
          (col = i0 → c_idx = 0 ∧ Bfirst = B0 ∧ bit excl 0 = true ∧ bit excl 1 = bit m0 1 ∧ bit excl 2 = bit m0 2 ∧ bit excl 3 = bit m0 3 ∧ bit excl 4 = bit m0 4) →
          (col = i1 → c_idx = 1 ∧ Bfirst = B1 ∧ bit excl 0 = bit m1 0 ∧ bit excl 1 = true ∧ bit excl 2 = bit m1 2 ∧ bit excl 3 = bit m1 3 ∧ bit excl 4 = bit m1 4) →
          (col = i2 → c_idx = 2 ∧ Bfirst = Tx ∧ bit excl 0 = false ∧ bit excl 1 = false ∧ bit excl 2 = true ∧ bit excl 3 = true ∧ bit excl 4 = true) →
          (col = i0 ∨ col = i1 ∨ col = i2) →
          ∃ B' : ↑(Triples M), c B' = col ∧ B' ≠ Bfirst ∧ x ∉ B'.1 ∧
            bT2 (wm c_idx excl) badE ≤ (B'.1 ∩ Y).card := by
        intro c_idx col Bfirst excl hc3 hBf hcsz2 h0 h1 h2 hcol_or
        have hBf_in : Bfirst ∈ cblk c col := mem_filter.mpr ⟨mem_attach _ _, hBf⟩
        have herase_pos : 0 < ((cblk c col).erase Bfirst).card := by
          rw [card_erase_of_mem hBf_in];unfold csz at hcsz2;clear * - hcsz2;omega
        obtain ⟨B', hB'e⟩ := card_pos.mp herase_pos
        have hB'ne : B' ≠ Bfirst := (mem_erase.mp hB'e).1
        have hB'c : c B' = col := (mem_filter.mp (mem_erase.mp hB'e).2).2
        have hxB' : x ∉ B'.1 := by
          rcases hcol_or with rfl | rfl | rfl
          · exact fun hx => disjoint_left.mp ((hA.1 _ hp0).2 B' hB'c) hx (by simp)
          · exact fun hx => disjoint_left.mp ((hA.1 _ hp1).2 B' hB'c) hx (by simp)
          · exact fun hx => hc B' Tx (by rw [← (h2 rfl).2.1];exact hB'ne) ⟨x, mem_inter.mpr ⟨hx, by rw [hTx_eq];simp⟩⟩ (hB'c.trans hTxc.symm)
        have hB'0 : B' ≠ B0 := fun heq => by
          rcases hcol_or with rfl | rfl | rfl
          · exact hB'ne (heq.trans (h0 rfl).2.1.symm)
          · exact hi01 (hB0c.symm.trans (congrArg c heq.symm |>.trans hB'c))
          · exact hi02 (hB0c.symm.trans (congrArg c heq.symm |>.trans hB'c))
        have hB'1 : B' ≠ B1 := fun heq => by
          rcases hcol_or with rfl | rfl | rfl
          · exact hi01 (hB'c.symm.trans (congrArg c heq |>.trans hB1c))
          · exact hB'ne (heq.trans (h1 rfl).2.1.symm)
          · exact hi12 (hB1c.symm.trans (congrArg c heq.symm |>.trans hB'c))
        have hB'T : B' ≠ Tx := fun heq => by
          rcases hcol_or with rfl | rfl | rfl
          · exact hi02 (hB'c.symm.trans (congrArg c heq |>.trans hTxc))
          · exact hi12 (hB'c.symm.trans (congrArg c heq |>.trans hTxc))
          · exact hB'ne (heq.trans (h2 rfl).2.1.symm)
        let S := b2n (decide (w0 ∈ B'.1)) + 2 * b2n (decide (w1 ∈ B'.1)) + 4 * b2n (decide (w2 ∈ B'.1)) +
                 8 * b2n (decide (w3 ∈ B'.1)) + 16 * b2n (decide (w4 ∈ B'.1))
        have hS := bit_mask5 (decide (w0 ∈ B'.1)) (decide (w1 ∈ B'.1)) (decide (w2 ∈ B'.1)) (decide (w3 ∈ B'.1)) (decide (w4 ∈ B'.1))
        have hpopS : pop5 S = (B'.1 ∩ W).card := by
          rw [pop5,hS.2.1,hS.2.2.1,hS.2.2.2.1,hS.2.2.2.2.1,hS.2.2.2.2.2,hpop_eq B'.1]
        have hwm_bits :
            bit (wm c_idx excl) 0 = (!bit excl 0 && bit u0 c_idx && 1 ≤ rem0) ∧
            bit (wm c_idx excl) 1 = (!bit excl 1 && bit u1 c_idx && 1 ≤ rem1) ∧
            bit (wm c_idx excl) 2 = (!bit excl 2 && bit u2 c_idx && 1 ≤ rem2) ∧
            bit (wm c_idx excl) 3 = (!bit excl 3 && bit u3 c_idx && 1 ≤ rem3) ∧
            bit (wm c_idx excl) 4 = (!bit excl 4 && bit u4 c_idx && 1 ≤ rem4) := by
          have hb := bit_mask5 (!bit excl 0 && bit u0 c_idx && 1 ≤ rem0) (!bit excl 1 && bit u1 c_idx && 1 ≤ rem1)
            (!bit excl 2 && bit u2 c_idx && 1 ≤ rem2) (!bit excl 3 && bit u3 c_idx && 1 ≤ rem3)
            (!bit excl 4 && bit u4 c_idx && 1 ≤ rem4)
          have heq : wm c_idx excl = b2n (!bit excl 0 && bit u0 c_idx && 1 ≤ rem0) +
              2 * b2n (!bit excl 1 && bit u1 c_idx && 1 ≤ rem1) + 4 * b2n (!bit excl 2 && bit u2 c_idx && 1 ≤ rem2) +
              8 * b2n (!bit excl 3 && bit u3 c_idx && 1 ≤ rem3) + 16 * b2n (!bit excl 4 && bit u4 c_idx && 1 ≤ rem4) := by
            simp only [wm];ring
          rw [heq];exact hb.2
        have hrem_w : ∀ (w : V) (tdw qdw pw rw : Nat),
            w ∈ B'.1 → w ∈ W → qdw ≤ quadDegree L w → pw = (pzA w).card → rw ≤ rdeg M A w →
            (w = w0 → tdw = td0) → (w = w1 → tdw = td1) →
            (w = w2 → tdw = td2) → (w = w3 → tdw = td3) → (w = w4 → tdw = td4) →
            1 ≤ 11 - qdw - rw - pop3 (uMask w) - tdw - pw := by
          intro w tdw qdw pw rw hwB' hwW hqdw hpw_eq hrw hw0' hw1' hw2' hw3' hw4'
          have htd_plus1 : tdw + 1 ≤ td M w := by
            rw [← ti_card w]
            have hB'in : B' ∈ ti (M := M) w := mem_filter.mpr ⟨mem_attach _ _, hwB'⟩
            have h234_aux : ∀ (v : V), v ∈ B'.1 → v ∈ Tx.1 →
                1 + b2n (decide (v ∈ B0.1)) + b2n (decide (v ∈ B1.1)) + 1 ≤ (ti (M := M) v).card := by
              intro v hvB' hvTx
              have hT0 : Tx ≠ B0 := fun h => hB0_ne_Tx (congrArg Subtype.val h.symm)
              have hT1 : Tx ≠ B1 := fun h => hB1_ne_Tx (congrArg Subtype.val h.symm)
              have h01 : B0 ≠ B1 := fun h => hB0_ne_B1 (congrArg Subtype.val h)
              by_cases h0' : v ∈ B0.1 <;> by_cases h1' : v ∈ B1.1
              · have hsub : ({B', Tx, B0, B1} : Finset ↑(Triples M)) ⊆ ti (M := M) v := by
                  intro T hT; rcases (show T = B' ∨ T = Tx ∨ T = B0 ∨ T = B1 by simpa using hT) with h | h | h | h
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ hvB'⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ hvTx⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ h0'⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ h1'⟩
                have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hB'T,hB'0,hB'1]),
                  card_insert_of_notMem (by simp [hT0,hT1]), card_pair h01] at this; simp [b2n,h0',h1']; exact this
              · have hsub : ({B', Tx, B0} : Finset ↑(Triples M)) ⊆ ti (M := M) v := by
                  intro T hT; rcases (show T = B' ∨ T = Tx ∨ T = B0 by simpa using hT) with h | h | h
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ hvB'⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ hvTx⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ h0'⟩
                have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hB'T,hB'0]), card_pair hT0] at this; simp [b2n,h0',h1']; exact this
              · have hsub : ({B', Tx, B1} : Finset ↑(Triples M)) ⊆ ti (M := M) v := by
                  intro T hT; rcases (show T = B' ∨ T = Tx ∨ T = B1 by simpa using hT) with h | h | h
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ hvB'⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ hvTx⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ h1'⟩
                have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hB'T,hB'1]), card_pair hT1] at this; simp [b2n,h0',h1']; exact this
              · have hsub : ({B', Tx} : Finset ↑(Triples M)) ⊆ ti (M := M) v := by
                  intro T hT; rcases (show T = B' ∨ T = Tx by simpa using hT) with h | h
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ hvB'⟩
                  · exact mem_filter.mpr ⟨mem_attach _ _, h ▸ hvTx⟩
                have := card_le_card hsub; rw [card_pair hB'T] at this; simp [b2n,h0',h1']; exact this
            rcases (show w = w0 ∨ w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4 by simpa [W] using hwW) with
              hw_eq | hw_eq | hw_eq | hw_eq | hw_eq
            · subst w; rw [hw0' rfl, show td0 = b2n (bit m1 0) from rfl, hm1_bits.2.1]
              by_cases h : w0 ∈ B1.1
              · have := card_le_card (insert_subset hB'in (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_attach _ _, h⟩)))
                rw [card_pair hB'1] at this; simp [b2n,h]; exact this
              · simp only [b2n,h,decide_false,↓reduceIte,Nat.zero_add]; exact Finset.one_le_card.mpr ⟨B', hB'in⟩
            · subst w; rw [hw1' rfl, show td1 = b2n (bit m0 1) from rfl, hm0_bits.2.2.1]
              by_cases h : w1 ∈ B0.1
              · have := card_le_card (insert_subset hB'in (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_attach _ _, h⟩)))
                rw [card_pair hB'0] at this; simp [b2n,h]; exact this
              · simp only [b2n,h,decide_false,↓reduceIte,Nat.zero_add]; exact Finset.one_le_card.mpr ⟨B', hB'in⟩
            · subst w; rw [hw2' rfl, show td2 = 1 + b2n (bit m0 2) + b2n (bit m1 2) from rfl, hm0_bits.2.2.2.1, hm1_bits.2.2.2.1]
              exact h234_aux w2 hwB' (by rw [hTx_eq]; simp)
            · subst w; rw [hw3' rfl, show td3 = 1 + b2n (bit m0 3) + b2n (bit m1 3) from rfl, hm0_bits.2.2.2.2.1, hm1_bits.2.2.2.2.1]
              exact h234_aux w3 hwB' (by rw [hTx_eq]; simp)
            · subst w; rw [hw4' rfl, show td4 = 1 + b2n (bit m0 4) + b2n (bit m1 4) from rfl, hm0_bits.2.2.2.2.2, hm1_bits.2.2.2.2.2]
              exact h234_aux w4 hwB' (by rw [hTx_eq]; simp)
          have hdb := QuadCore.vertexBudget hM w;rw [← pd_eq_pairDegree] at hdb
          have htd_L := td_le_largeDegree hM w;have hsp := residual_split hA w;have huc := used_card hc hA w
          have hus := hused_split w
          have hp_F0 : pw ≤ (used c A w ∩ F0).card := by
            rw [hpw_eq];have hinj : Set.InjOn Prod.snd (pzA w : Set Entry) := fun p hp q hq heq => by
              have hp' := Finset.mem_coe.mp hp;have hq' := Finset.mem_coe.mp hq
              by_contra hne;exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hne).2 heq)
                (mem_filter.mp hp').2.2.1 (mem_filter.mp hq').2.2.1
            rw [← card_image_of_injOn hinj]
            exact card_le_card fun col hcol => by
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hcol
              exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩),
                (mem_filter.mp hp).2.1⟩
          clear * - htd_plus1 hdb htd_L hsp huc hus hp_F0 hqdw hrw; omega
        have hbit_u_true : ∀ w : V, w ∈ B'.1 → bit (uMask w) c_idx = true := fun w hwB' => by
          have hb := bit_mask3 (decide (i0 ∈ used c A w)) (decide (i1 ∈ used c A w)) (decide (i2 ∈ used c A w))
          have hcol_in : col ∈ used c A w := mem_union_left _ (mem_tc.mpr ⟨B', hwB', hB'c⟩)
          rcases hcol_or with rfl | rfl | rfl
          · rw [(h0 rfl).1,hb.2.1];exact decide_eq_true hcol_in
          · rw [(h1 rfl).1,hb.2.2.1];exact decide_eq_true hcol_in
          · rw [(h2 rfl).1,hb.2.2.2];exact decide_eq_true hcol_in
        have hsub_wm : sub5 S (wm c_idx excl) = true := sub5_of_bits
          (fun h => by
            rw [hS.2.1] at h;have hw := of_decide_eq_true h
            rw [hwm_bits.1];simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
            refine ⟨⟨?_, hbit_u_true w0 hw⟩, hrem_w w0 td0 0 p0 r0 hw (by simp [W]) (Nat.zero_le _) rfl hr_le.1 (fun _ => rfl) (fun h' => (hw01 h').elim) (fun h' => (hw02 h').elim) (fun h' => (hw03 h').elim) (fun h' => (hw04 h').elim)⟩
            rcases hcol_or with rfl | rfl | rfl
            · exact (disjoint_left.mp ((hA.1 _ hp0).2 B' hB'c) hw (by simp)).elim
            · rw [(h1 rfl).2.2.1,hm1_bits.2.1];exact decide_eq_false (fun h1' => hc B' B1 hB'1 ⟨w0, mem_inter.mpr ⟨hw, h1'⟩⟩ (hB'c.trans hB1c.symm))
            · exact (h2 rfl).2.2.1)
          (fun h => by
            rw [hS.2.2.1] at h;have hw := of_decide_eq_true h
            rw [hwm_bits.2.1];simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
            refine ⟨⟨?_, hbit_u_true w1 hw⟩, hrem_w w1 td1 0 p1 r1 hw (by simp [W]) (Nat.zero_le _) rfl hr_le.2.1 (fun h' => (hw01 h'.symm).elim) (fun _ => rfl) (fun h' => (hw12 h').elim) (fun h' => (hw13 h').elim) (fun h' => (hw14 h').elim)⟩
            rcases hcol_or with rfl | rfl | rfl
            · rw [(h0 rfl).2.2.2.1,hm0_bits.2.2.1];exact decide_eq_false (fun h0' => hc B' B0 hB'0 ⟨w1, mem_inter.mpr ⟨hw, h0'⟩⟩ (hB'c.trans hB0c.symm))
            · exact (disjoint_left.mp ((hA.1 _ hp1).2 B' hB'c) hw (by simp)).elim
            · exact (h2 rfl).2.2.2.1)
          (fun h => by
            rw [hS.2.2.2.1] at h;have hw := of_decide_eq_true h
            rw [hwm_bits.2.2.1];simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
            refine ⟨⟨?_, hbit_u_true w2 hw⟩, hrem_w w2 td2 1 p2 r2 hw (by simp [W]) (hqd_ge w2 (by simp)) rfl hr_le.2.2.1 (fun h' => (hw02 h'.symm).elim) (fun h' => (hw12 h'.symm).elim) (fun _ => rfl) (fun h' => (hw23 h').elim) (fun h' => (hw24 h').elim)⟩
            rcases hcol_or with rfl | rfl | rfl
            · rw [(h0 rfl).2.2.2.2.1,hm0_bits.2.2.2.1];exact decide_eq_false (fun h0' => hc B' B0 hB'0 ⟨w2, mem_inter.mpr ⟨hw, h0'⟩⟩ (hB'c.trans hB0c.symm))
            · rw [(h1 rfl).2.2.2.2.1,hm1_bits.2.2.2.1];exact decide_eq_false (fun h1' => hc B' B1 hB'1 ⟨w2, mem_inter.mpr ⟨hw, h1'⟩⟩ (hB'c.trans hB1c.symm))
            · exact (hc B' Tx hB'T ⟨w2, mem_inter.mpr ⟨hw, by rw [hTx_eq];simp⟩⟩ (hB'c.trans hTxc.symm)).elim)
          (fun h => by
            rw [hS.2.2.2.2.1] at h;have hw := of_decide_eq_true h
            rw [hwm_bits.2.2.2.1];simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
            refine ⟨⟨?_, hbit_u_true w3 hw⟩, hrem_w w3 td3 1 p3 r3 hw (by simp [W]) (hqd_ge w3 (by simp)) rfl hr_le.2.2.2.1 (fun h' => (hw03 h'.symm).elim) (fun h' => (hw13 h'.symm).elim) (fun h' => (hw23 h'.symm).elim) (fun _ => rfl) (fun h' => (hw34 h').elim)⟩
            rcases hcol_or with rfl | rfl | rfl
            · rw [(h0 rfl).2.2.2.2.2.1,hm0_bits.2.2.2.2.1];exact decide_eq_false (fun h0' => hc B' B0 hB'0 ⟨w3, mem_inter.mpr ⟨hw, h0'⟩⟩ (hB'c.trans hB0c.symm))
            · rw [(h1 rfl).2.2.2.2.2.1,hm1_bits.2.2.2.2.1];exact decide_eq_false (fun h1' => hc B' B1 hB'1 ⟨w3, mem_inter.mpr ⟨hw, h1'⟩⟩ (hB'c.trans hB1c.symm))
            · exact (hc B' Tx hB'T ⟨w3, mem_inter.mpr ⟨hw, by rw [hTx_eq];simp⟩⟩ (hB'c.trans hTxc.symm)).elim)
          (fun h => by
            rw [hS.2.2.2.2.2] at h;have hw := of_decide_eq_true h
            rw [hwm_bits.2.2.2.2];simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
            refine ⟨⟨?_, hbit_u_true w4 hw⟩, hrem_w w4 td4 1 p4 r4 hw (by simp [W]) (hqd_ge w4 (by simp)) rfl hr_le.2.2.2.2 (fun h' => (hw04 h'.symm).elim) (fun h' => (hw14 h'.symm).elim) (fun h' => (hw24 h'.symm).elim) (fun h' => (hw34 h'.symm).elim) (fun _ => rfl)⟩
            rcases hcol_or with rfl | rfl | rfl
            · rw [(h0 rfl).2.2.2.2.2.2,hm0_bits.2.2.2.2.2];exact decide_eq_false (fun h0' => hc B' B0 hB'0 ⟨w4, mem_inter.mpr ⟨hw, h0'⟩⟩ (hB'c.trans hB0c.symm))
            · rw [(h1 rfl).2.2.2.2.2.2,hm1_bits.2.2.2.2.2];exact decide_eq_false (fun h1' => hc B' B1 hB'1 ⟨w4, mem_inter.mpr ⟨hw, h1'⟩⟩ (hB'c.trans hB1c.symm))
            · exact (hc B' Tx hB'T ⟨w4, mem_inter.mpr ⟨hw, by rw [hTx_eq];simp⟩⟩ (hB'c.trans hTxc.symm)).elim)
        have hbad789 : bit badE 7 = true ∧ bit badE 8 = true ∧ bit badE 9 = true := by
          have h1 : bit (mF 28) 7 = true ∧ bit (mF 28) 8 = true ∧ bit (mF 28) 9 = true := by decide
          have hm : ∀ e, e < 10 → bit (mF 28) e = true → bit badE e = true := fun e he h28 => by
            dsimp only [badE]
            rw [bit_or10_eq _ _ (by clear * - hew_bits; omega) (or10_le _ _) e he,
                bit_or10_eq _ _ (mF_le 28) (or10_le _ _) e he, h28]; simp
          exact ⟨hm 7 (by decide) h1.1, hm 8 (by decide) h1.2.1, hm 9 (by decide) h1.2.2⟩
        have hbt := bt2l (wm c_idx excl) badE S (by clear * - hS; omega) hsub_wm (hdisj_badE B' S hB'0 hB'1 hB'T rfl) hbad789.1 hbad789.2.1 hbad789.2.2
        have h3 : 3 ≤ B'.1.card := (mem_filter.mp B'.2).2
        have hBt := hB_t B' hxB'
        exact ⟨B', hB'c, hB'ne, hxB', by clear * - hbt hBt hpopS h3; omega⟩
      let excl0 := m0 + (if bit m0 0 then 0 else 1)
      let excl1 := m1 + (if bit m1 1 then 0 else 2)
      have hexcl0_bits : bit excl0 0 = true ∧ bit excl0 1 = bit m0 1 ∧ bit excl0 2 = bit m0 2 ∧ bit excl0 3 = bit m0 3 ∧ bit excl0 4 = bit m0 4 := by
        have h0f : bit m0 0 = false := by rw [hm0_bits.2.1];exact decide_eq_false hw0B0
        have heq : excl0 = b2n true + 2 * b2n (bit m0 1) + 4 * b2n (bit m0 2) + 8 * b2n (bit m0 3) + 16 * b2n (bit m0 4) := by
          have hm0e := b14_mask5_eq_bits m0 hm0_bits.1
          dsimp only [excl0]; rw [h0f] at hm0e ⊢; simp only [Bool.false_eq_true, ↓reduceIte, b2n] at hm0e ⊢; clear * - hm0e; omega
        rw [heq];exact (bit_mask5 true (bit m0 1) (bit m0 2) (bit m0 3) (bit m0 4)).2
      have hexcl1_bits : bit excl1 0 = bit m1 0 ∧ bit excl1 1 = true ∧ bit excl1 2 = bit m1 2 ∧ bit excl1 3 = bit m1 3 ∧ bit excl1 4 = bit m1 4 := by
        have h1f : bit m1 1 = false := by rw [hm1_bits.2.2.1];exact decide_eq_false hw1B1
        have heq : excl1 = b2n (bit m1 0) + 2 * b2n true + 4 * b2n (bit m1 2) + 8 * b2n (bit m1 3) + 16 * b2n (bit m1 4) := by
          have hm1e := b14_mask5_eq_bits m1 hm1_bits.1
          dsimp only [excl1]; rw [h1f] at hm1e ⊢; simp only [Bool.false_eq_true, ↓reduceIte, b2n] at hm1e ⊢; clear * - hm1e; omega
        rw [heq];exact (bit_mask5 (bit m1 0) true (bit m1 2) (bit m1 3) (bit m1 4)).2
      let t2_0 := if bit csz2 0 then bT2 (wm 0 excl0) badE else 0
      let t2_1 := if bit csz2 1 then bT2 (wm 1 excl1) badE else 0
      let t2_2 := if bit csz2 2 then bT2 (wm 2 28) badE else 0
      have hEx_exists : ∃ (S0 S1 S2 : Finset ↑(Triples M)),
          (∀ T ∈ S0, c T = i0 ∧ T ≠ B0) ∧ (∀ T ∈ S1, c T = i1 ∧ T ≠ B1) ∧ (∀ T ∈ S2, c T = i2 ∧ T ≠ Tx) ∧
          S0.card = b2n (bit csz2 0) ∧ S1.card = b2n (bit csz2 1) ∧ S2.card = b2n (bit csz2 2) ∧
          t2_0 ≤ ∑ T ∈ S0, (T.1 ∩ Y).card ∧ t2_1 ≤ ∑ T ∈ S1, (T.1 ∩ Y).card ∧ t2_2 ≤ ∑ T ∈ S2, (T.1 ∩ Y).card ∧
          c2 t2_0 ≤ ∑ T ∈ S0, c2 (T.1 ∩ Y).card ∧ c2 t2_1 ≤ ∑ T ∈ S1, c2 (T.1 ∩ Y).card ∧ c2 t2_2 ≤ ∑ T ∈ S2, c2 (T.1 ∩ Y).card := by
        have h0_ex : ∃ S0 : Finset ↑(Triples M), (∀ T ∈ S0, c T = i0 ∧ T ≠ B0) ∧ S0.card = b2n (bit csz2 0) ∧
            t2_0 ≤ ∑ T ∈ S0, (T.1 ∩ Y).card ∧ c2 t2_0 ≤ ∑ T ∈ S0, c2 (T.1 ∩ Y).card := by
          by_cases h : bit csz2 0 = true
          · have hc2 : 2 ≤ csz c i0 := of_decide_eq_true (hcsz2_bits.2.1 ▸ h)
            obtain ⟨B', hB'c, hB'ne, _, hle⟩ := hsecond_blk 0 i0 B0 excl0 (by decide) hB0c hc2
              (fun _ => ⟨rfl, rfl, hexcl0_bits⟩) (fun heq => (hi01 heq).elim) (fun heq => (hi02 heq).elim) (Or.inl rfl)
            refine ⟨{B'}, fun T hT => by rcases mem_singleton.mp hT with rfl;exact ⟨hB'c, hB'ne⟩,
              by simp [b2n,h], by simp [t2_0,h];exact hle, by simp [t2_0,h];exact hc2_mono hle⟩
          · have hf : bit csz2 0 = false := Bool.eq_false_iff.mpr h
            exact ⟨∅, fun _ h' => by simp at h', by simp [b2n,hf], by simp [t2_0,hf], by simp [t2_0,hf,c2]⟩
        have h1_ex : ∃ S1 : Finset ↑(Triples M), (∀ T ∈ S1, c T = i1 ∧ T ≠ B1) ∧ S1.card = b2n (bit csz2 1) ∧
            t2_1 ≤ ∑ T ∈ S1, (T.1 ∩ Y).card ∧ c2 t2_1 ≤ ∑ T ∈ S1, c2 (T.1 ∩ Y).card := by
          by_cases h : bit csz2 1 = true
          · have hc2 : 2 ≤ csz c i1 := of_decide_eq_true (hcsz2_bits.2.2.1 ▸ h)
            obtain ⟨B', hB'c, hB'ne, _, hle⟩ := hsecond_blk 1 i1 B1 excl1 (by decide) hB1c hc2
              (fun heq => (hi01 heq.symm).elim) (fun _ => ⟨rfl, rfl, hexcl1_bits⟩) (fun heq => (hi12 heq).elim) (Or.inr (Or.inl rfl))
            refine ⟨{B'}, fun T hT => by rcases mem_singleton.mp hT with rfl;exact ⟨hB'c, hB'ne⟩,
              by simp [b2n,h], by simp [t2_1,h];exact hle, by simp [t2_1,h];exact hc2_mono hle⟩
          · have hf : bit csz2 1 = false := Bool.eq_false_iff.mpr h
            exact ⟨∅, fun _ h' => by simp at h', by simp [b2n,hf], by simp [t2_1,hf], by simp [t2_1,hf,c2]⟩
        have h2_ex : ∃ S2 : Finset ↑(Triples M), (∀ T ∈ S2, c T = i2 ∧ T ≠ Tx) ∧ S2.card = b2n (bit csz2 2) ∧
            t2_2 ≤ ∑ T ∈ S2, (T.1 ∩ Y).card ∧ c2 t2_2 ≤ ∑ T ∈ S2, c2 (T.1 ∩ Y).card := by
          by_cases h : bit csz2 2 = true
          · have hc2 : 2 ≤ csz c i2 := of_decide_eq_true (hcsz2_bits.2.2.2 ▸ h)
            have h28 : bit 28 0 = false ∧ bit 28 1 = false ∧ bit 28 2 = true ∧ bit 28 3 = true ∧ bit 28 4 = true := by decide
            obtain ⟨B', hB'c, hB'ne, _, hle⟩ := hsecond_blk 2 i2 Tx 28 (by decide) hTxc hc2
              (fun heq => (hi02 heq.symm).elim) (fun heq => (hi12 heq.symm).elim) (fun _ => ⟨rfl, rfl, h28⟩) (Or.inr (Or.inr rfl))
            refine ⟨{B'}, fun T hT => by rcases mem_singleton.mp hT with rfl;exact ⟨hB'c, hB'ne⟩,
              by simp [b2n,h], by simp [t2_2,h];exact hle, by simp [t2_2,h];exact hc2_mono hle⟩
          · have hf : bit csz2 2 = false := Bool.eq_false_iff.mpr h
            exact ⟨∅, fun _ h' => by simp at h', by simp [b2n,hf], by simp [t2_2,hf], by simp [t2_2,hf,c2]⟩
        obtain ⟨S0, h0a, h0b, h0c, h0d⟩ := h0_ex
        obtain ⟨S1, h1a, h1b, h1c, h1d⟩ := h1_ex
        obtain ⟨S2, h2a, h2b, h2c, h2d⟩ := h2_ex
        exact ⟨S0, S1, S2, h0a, h1a, h2a, h0b, h1b, h2b, h0c, h1c, h2c, h0d, h1d, h2d⟩
      obtain ⟨S0, S1, S2, hS0c, hS1c, hS2c, hS0n, hS1n, hS2n, hS0y, hS1y, hS2y, hS0c2, hS1c2, hS2c2⟩ := hEx_exists
      let exT := pop3 csz2
      let maxT2 := min 13 ((126 - sp) / 6)
      let maxR2 := min (maxT2 - 3 - exT) (min ((24 - P + (mt0 + mt1 + mt2 + mt3 + mt4)) / 3) 12)
      have hTriples_ge : RF0.card + 3 + exT ≤ (Triples M).card := by
        have hsum_all : ∑ i : I, csz c i = (Triples M).card := by
          unfold csz cblk
          have h1 := sum_group_colors (Triples M).attach (univ : Finset I) c (fun _ => 1)
          simp only [sum_const,smul_eq_mul,mul_one,mem_univ,filter_true,card_attach] at h1;exact h1
        have hsplit : ∑ i : I, csz c i = (∑ f ∈ F0, csz c f) + (∑ i ∈ U0, csz c i) := by
          rw [← sum_union disjoint_sdiff_self_left,sdiff_union_of_subset (subset_univ _)]
        have hU0_ge : 3 + exT ≤ ∑ i ∈ U0, csz c i := by
          simp only [U0,sum_insert (show i0 ∉ ({i1,i2} : Finset I) by simp [hi01,hi02]), sum_pair hi12]
          dsimp only [exT, pop3]; rw [hcsz2_bits.2.1, hcsz2_bits.2.2.1, hcsz2_bits.2.2.2]
          have h0 := b14_one_add_ge2 _ (hpos i0); have h1 := b14_one_add_ge2 _ (hpos i1); have h2 := b14_one_add_ge2 _ (hpos i2); clear * - h0 h1 h2; omega
        rw [hRF0_card]; clear * - hsum_all hsplit hU0_ge; generalize exT = _ex at hU0_ge ⊢; omega
      have hT_le_maxT2 : (Triples M).card ≤ maxT2 := by
        have hbud : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by convert QuadFrame.budget hL
        have h1 := sum_pd_add_6m_6q_le_132 hL hM
        have h2 := triples_card_le_large hM
        obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
        have hq : 1 ≤ (L.filter fun b => b.card = 4).card := Finset.one_le_card.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
        dsimp only [maxT2]; clear * - hbud h1 h2 hq hsp_le; generalize sp = _sp at hsp_le ⊢; omega
      have hF0_Y_e0 : ∑ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card = 24 - P := by
        have h1 : ∀ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card + (AF0Y.filter fun p => y ∈ p.1).card = 4 := by
          intro y hyY
          let cT := (RF0.filter fun T => y ∈ T.1).image c
          let cA := (AF0Y.filter fun p => y ∈ p.1).image Prod.snd
          have hcT : cT.card = (RF0.filter fun T => y ∈ T.1).card := card_image_of_injOn fun T hT U hU heq => by
            by_contra hne;exact hc T U hne ⟨y, mem_inter.mpr ⟨(mem_filter.mp hT).2, (mem_filter.mp hU).2⟩⟩ heq
          have hcA : cA.card = (AF0Y.filter fun p => y ∈ p.1).card := card_image_of_injOn fun p hp q hq heq => by
            by_contra hne;exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 heq)
              (mem_filter.mp hp).2 (mem_filter.mp hq).2
          have hdisj : Disjoint cT cA := by
            rw [disjoint_left];intro col h1 h2
            obtain ⟨T, hT, rfl⟩ := mem_image.mp h1;obtain ⟨p, hp, hpc⟩ := mem_image.mp h2
            exact disjoint_left.mp ((hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).2 T hpc.symm)
              (mem_filter.mp hT).2 (mem_filter.mp hp).2
          have heq : cT ∪ cA = F0 := by
            ext col;constructor
            · intro hcol;rcases mem_union.mp hcol with h1 | h2
              · obtain ⟨T, hT, rfl⟩ := mem_image.mp h1;exact (mem_filter.mp (mem_filter.mp hT).1).2
              · obtain ⟨p, hp, rfl⟩ := mem_image.mp h2;exact (mem_filter.mp (mem_filter.mp hp).1).2.1
            · intro hf
              rcases mem_union.mp (hfullY y hyY col hf) with ht | hp
              · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp ht
                exact mem_union_left _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTc ▸ hf⟩, hyT⟩, hTc⟩)
              · obtain ⟨p, hpA, hyp, hpc⟩ := mem_pc.mp hp
                obtain ⟨z, hzy, hpz⟩ := ends (pair2 (hA.1 p hpA).1) hyp
                have hzY : z ∉ Y := fun hzY => hnoAY col hf y hyY z hzY (by have : (({y, z} : B), col) = p := Prod.ext hpz.symm hpc.symm;exact this ▸ hpA)
                have hc1 : (p.1 ∩ Y).card = 1 := by
                  have : p.1 ∩ Y = {y} := by
                    ext u;simp only [mem_inter,mem_singleton,hpz,mem_insert];constructor
                    · rintro ⟨rfl | rfl, huY⟩;rfl;exact (hzY huY).elim
                    · rintro rfl;exact ⟨Or.inl rfl, hyY⟩
                  rw [this,card_singleton]
                exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpc ▸ hf, hc1⟩, hyp⟩, hpc⟩)
          have := congrArg Finset.card heq;rw [card_union_of_disjoint hdisj,hcT,hcA,hF0_4] at this;exact this
        have hsum4 : (∑ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card) + (∑ y ∈ Y, (AF0Y.filter fun p => y ∈ p.1).card) = 24 := by
          rw [← sum_add_distrib,sum_congr rfl h1,sum_const,smul_eq_mul,hY6]
        have hsumA : ∑ y ∈ Y, (AF0Y.filter fun p => y ∈ p.1).card = P := by
          calc ∑ y ∈ Y, (AF0Y.filter fun p => y ∈ p.1).card
              = ∑ y ∈ Y, ∑ p ∈ AF0Y, if y ∈ p.1 then 1 else 0 := sum_congr rfl fun y _ => b14_filter_card_eq_sum _ _
            _ = ∑ p ∈ AF0Y, ∑ y ∈ Y, if y ∈ p.1 then 1 else 0 := sum_comm
            _ = ∑ p ∈ AF0Y, (p.1 ∩ Y).card := sum_congr rfl fun p _ => (b14_inter_card_eq_sum _ _).symm
            _ = P := by rw [sum_congr rfl fun p hp => (mem_filter.mp hp).2.2,sum_const,smul_eq_mul,mul_one,hAF0Y_partW]
        clear * - hsum4 hsumA; omega
      have hRF0_le_maxR2 : RF0.card ≤ maxR2 := by
        have hW_tdF : ∑ w ∈ W, (RF0.filter fun T => w ∈ T.1).card =
            (RF0.filter fun T => w0 ∈ T.1).card + (RF0.filter fun T => w1 ∈ T.1).card +
            (RF0.filter fun T => w2 ∈ T.1).card + (RF0.filter fun T => w3 ∈ T.1).card +
            (RF0.filter fun T => w4 ∈ T.1).card := by
          simp only [W,sum_insert (show w0 ∉ ({w1,w2,w3,w4} : B) by simp [hw01,hw02,hw03,hw04]),
            sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12,hw13,hw14]),
            sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23,hw24]),
            sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton];ac_rfl
        exact rf0_e0_le hTriples_ge hT_le_maxT2 (Nat.min_le_left _ _) hF0_Y_e0 htdF_sum hW_tdF hmt0 hmt1 hmt2 hmt3 hmt4
      let mc2 :=
        (!bit csz2 0 && pop5 m0 + t0 - pop5 (and5 m0 blkW) ≤ 2) ||
        (!bit csz2 1 && pop5 m1 + t1 - pop5 (and5 m1 blkW) ≤ 2) ||
        (!bit csz2 2 && 0 < pop5 (and5 28 blkW))
      have hmc2_ok : mc2 = true → ∀ f ∈ F0, csz c f ≤ 2 := by
        intro hmc2 f hfF0
        have hblk_zero : ∀ w ∈ W,
            (w = w0 → bit blkW 0 = true → ∀ T ∈ cblk c f, w0 ∉ T.1) ∧
            (w = w1 → bit blkW 1 = true → ∀ T ∈ cblk c f, w1 ∉ T.1) ∧
            (w = w2 → bit blkW 2 = true → ∀ T ∈ cblk c f, w2 ∉ T.1) ∧
            (w = w3 → bit blkW 3 = true → ∀ T ∈ cblk c f, w3 ∉ T.1) ∧
            (w = w4 → bit blkW 4 = true → ∀ T ∈ cblk c f, w4 ∉ T.1) := by
          intro w _
          have hzero : ∀ (v : V) (mtv : Nat), (RF0.filter fun T => v ∈ T.1).card ≤ mtv → mtv = 0 →
              ∀ T ∈ cblk c f, v ∉ T.1 := fun v mtv hle h0 T hT hvT => by
            have hpos' : 0 < (RF0.filter fun T => v ∈ T.1).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2 ▸ hfF0⟩, hvT⟩⟩
            clear * - hpos' hle h0; omega
          refine ⟨fun _ h => hzero w0 mt0 hmt0 (by rw [hblk_bits.1,beq_iff_eq] at h;exact h),
                  fun _ h => hzero w1 mt1 hmt1 (by rw [hblk_bits.2.1,beq_iff_eq] at h;exact h),
                  fun _ h => hzero w2 mt2 hmt2 (by rw [hblk_bits.2.2.1,beq_iff_eq] at h;exact h),
                  fun _ h => hzero w3 mt3 hmt3 (by rw [hblk_bits.2.2.2.1,beq_iff_eq] at h;exact h),
                  fun _ h => hzero w4 mt4 hmt4 (by rw [hblk_bits.2.2.2.2,beq_iff_eq] at h;exact h)⟩
        have hB_hit_le : ∀ (Bj : ↑(Triples M)) (mj : Nat),
            x ∉ Bj.1 → mj ≤ 31 →
            bit mj 0 = decide (w0 ∈ Bj.1) → bit mj 1 = decide (w1 ∈ Bj.1) → bit mj 2 = decide (w2 ∈ Bj.1) →
            bit mj 3 = decide (w3 ∈ Bj.1) → bit mj 4 = decide (w4 ∈ Bj.1) →
            (Bj.1.filter fun v => ∃ T ∈ cblk c f, v ∈ T.1).card ≤
              pop5 mj + (Bj.1 ∩ Y).card - pop5 (and5 mj blkW) := by
          intro Bj mj hxB hmj hb0 hb1 hb2 hb3 hb4
          let Hit := Bj.1.filter fun v => ∃ T ∈ cblk c f, v ∈ T.1
          let Blk := W.filter fun v => v ∈ Bj.1 ∧
            ((v = w0 ∧ bit blkW 0 = true) ∨ (v = w1 ∧ bit blkW 1 = true) ∨ (v = w2 ∧ bit blkW 2 = true) ∨
             (v = w3 ∧ bit blkW 3 = true) ∨ (v = w4 ∧ bit blkW 4 = true))
          have hdisj : Disjoint Hit Blk := by
            rw [disjoint_left];intro v h1 h2
            obtain ⟨_, T, hT, hvT⟩ := mem_filter.mp h1
            obtain ⟨hwW, _, hor⟩ := mem_filter.mp h2
            rcases hor with ⟨hv, hb⟩ | ⟨hv, hb⟩ | ⟨hv, hb⟩ | ⟨hv, hb⟩ | ⟨hv, hb⟩
            · subst v; exact (hblk_zero w0 hwW).1 rfl hb T hT hvT
            · subst v; exact (hblk_zero w1 hwW).2.1 rfl hb T hT hvT
            · subst v; exact (hblk_zero w2 hwW).2.2.1 rfl hb T hT hvT
            · subst v; exact (hblk_zero w3 hwW).2.2.2.1 rfl hb T hT hvT
            · subst v; exact (hblk_zero w4 hwW).2.2.2.2 rfl hb T hT hvT
          have hsub : Hit ∪ Blk ⊆ Bj.1 := union_subset (filter_subset _ _) (fun v hv => (mem_filter.mp hv).2.1)
          have hBlk_card : Blk.card = pop5 (and5 mj blkW) := by
            rw [pop5_and5,hb0,hb1,hb2,hb3,hb4]
            have h1 : Blk.card = ∑ v ∈ W, if v ∈ Blk then 1 else 0 := by
              rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _),card_eq_sum_ones]
            rw [h1]
            simp only [W,sum_insert (show w0 ∉ ({w1,w2,w3,w4} : B) by simp [hw01,hw02,hw03,hw04]),
              sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12,hw13,hw14]),
              sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23,hw24]),
              sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton]
            have ht0 : (if w0 ∈ Blk then 1 else 0) = b2n (decide (w0 ∈ Bj.1) && bit blkW 0) := by
              by_cases a : w0 ∈ Bj.1 <;> cases b : bit blkW 0 <;> simp [Blk,W,b2n,a,b,hw01,hw02,hw03,hw04]
            have ht1 : (if w1 ∈ Blk then 1 else 0) = b2n (decide (w1 ∈ Bj.1) && bit blkW 1) := by
              by_cases a : w1 ∈ Bj.1 <;> cases b : bit blkW 1 <;> simp [Blk,W,b2n,a,b,hw01.symm,hw12,hw13,hw14]
            have ht2 : (if w2 ∈ Blk then 1 else 0) = b2n (decide (w2 ∈ Bj.1) && bit blkW 2) := by
              by_cases a : w2 ∈ Bj.1 <;> cases b : bit blkW 2 <;> simp [Blk,W,b2n,a,b,hw02.symm,hw12.symm,hw23,hw24]
            have ht3 : (if w3 ∈ Blk then 1 else 0) = b2n (decide (w3 ∈ Bj.1) && bit blkW 3) := by
              by_cases a : w3 ∈ Bj.1 <;> cases b : bit blkW 3 <;> simp [Blk,W,b2n,a,b,hw03.symm,hw13.symm,hw23.symm,hw34]
            have ht4 : (if w4 ∈ Blk then 1 else 0) = b2n (decide (w4 ∈ Bj.1) && bit blkW 4) := by
              by_cases a : w4 ∈ Bj.1 <;> cases b : bit blkW 4 <;> simp [Blk,W,b2n,a,b,hw04.symm,hw14.symm,hw24.symm,hw34.symm]
            rw [ht0,ht1,ht2,ht3,ht4];clear * -;omega
          have hBj_card : Bj.1.card = pop5 mj + (Bj.1 ∩ Y).card := by
            have := hB_t Bj hxB;have hpm : pop5 mj = (Bj.1 ∩ W).card := by
              rw [pop5,hb0,hb1,hb2,hb3,hb4,hpop_eq Bj.1]
            have hle : (Bj.1 ∩ W).card ≤ Bj.1.card := card_le_card inter_subset_left
            clear * - this hpm hle; omega
          have hcard := card_le_card hsub;rw [card_union_of_disjoint hdisj,hBlk_card,hBj_card] at hcard;dsimp only [Hit] at hcard;clear * - hcard;omega
        simp only [mc2,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hmc2
        rcases hmc2 with (⟨hc0, hle2⟩ | ⟨hc1, hle2⟩) | ⟨hc2, hpos28⟩
        · have hc0_1 : csz c i0 = 1 := by
            have h1 := hpos i0;have hno : ¬ 2 ≤ csz c i0 := of_decide_eq_false (hcsz2_bits.2.1 ▸ hc0);clear * - h1 hno;omega
          refine bal_mc2_of_hit_le2 hc hbal hc0_1 hB0c fun S hS => ?_
          rw [hS];exact (hB_hit_le B0 m0 hxB0 hm0_bits.1 hm0_bits.2.1 hm0_bits.2.2.1 hm0_bits.2.2.2.1 hm0_bits.2.2.2.2.1 hm0_bits.2.2.2.2.2).trans hle2
        · have hc1_1 : csz c i1 = 1 := by
            have h1 := hpos i1;have hno : ¬ 2 ≤ csz c i1 := of_decide_eq_false (hcsz2_bits.2.2.1 ▸ hc1);clear * - h1 hno;omega
          refine bal_mc2_of_hit_le2 hc hbal hc1_1 hB1c fun S hS => ?_
          rw [hS];exact (hB_hit_le B1 m1 hxB1 hm1_bits.1 hm1_bits.2.1 hm1_bits.2.2.1 hm1_bits.2.2.2.1 hm1_bits.2.2.2.2.1 hm1_bits.2.2.2.2.2).trans hle2
        · have hc2_1 : csz c i2 = 1 := by
            have h1 := hpos i2;have hno : ¬ 2 ≤ csz c i2 := of_decide_eq_false (hcsz2_bits.2.2.2 ▸ hc2);clear * - h1 hno;omega
          refine bal_mc2_of_hit_le2 hc hbal hc2_1 hTxc fun S hS => ?_
          rw [hS]
          have hx_not_hit : x ∉ Tx.1.filter (fun v => ∃ T ∈ cblk c f, v ∈ T.1) := fun h => by
            obtain ⟨_, T, hT, hxT⟩ := mem_filter.mp h
            exact (mem_sdiff.mp hfF0).2 (hux_eq ▸ mem_union_left _ (mem_tc.mpr ⟨T, hxT, (mem_filter.mp hT).2⟩))
          rw [pop5_and5] at hpos28
          have h28 : bit 28 0 = false ∧ bit 28 1 = false ∧ bit 28 2 = true ∧ bit 28 3 = true ∧ bit 28 4 = true := by decide
          rw [h28.1,h28.2.1,h28.2.2.1,h28.2.2.2.1,h28.2.2.2.2] at hpos28
          have hor : bit blkW 2 = true ∨ bit blkW 3 = true ∨ bit blkW 4 = true := by
            cases b2 : bit blkW 2 <;> cases b3 : bit blkW 3 <;> cases b4 : bit blkW 4 <;> simp [b2n,b2,b3,b4] at hpos28 ⊢
          have hsub_le2 : ∃ w ∈ ({w2, w3, w4} : B), w ∉ Tx.1.filter (fun v => ∃ T ∈ cblk c f, v ∈ T.1) := by
            rcases hor with hb | hb | hb
            · exact ⟨w2, by simp, fun h => by obtain ⟨_, T, hT, hvT⟩ := mem_filter.mp h;exact (hblk_zero w2 (by simp [W])).2.2.1 rfl hb T hT hvT⟩
            · exact ⟨w3, by simp, fun h => by obtain ⟨_, T, hT, hvT⟩ := mem_filter.mp h;exact (hblk_zero w3 (by simp [W])).2.2.2.1 rfl hb T hT hvT⟩
            · exact ⟨w4, by simp, fun h => by obtain ⟨_, T, hT, hvT⟩ := mem_filter.mp h;exact (hblk_zero w4 (by simp [W])).2.2.2.2 rfl hb T hT hvT⟩
          obtain ⟨wb, hwb, hwb_not⟩ := hsub_le2
          have hwbx : wb ≠ x := by
            rcases (show wb = w2 ∨ wb = w3 ∨ wb = w4 by simpa using hwb) with h | h | h
            · exact h ▸ hw2x
            · exact h ▸ hw3x
            · exact h ▸ hw4x
          have hwbTx : wb ∈ Tx.1 := by
            rw [hTx_eq]; rcases (show wb = w2 ∨ wb = w3 ∨ wb = w4 by simpa using hwb) with h | h | h <;> simp [h]
          have hsub2 : Tx.1.filter (fun v => ∃ T ∈ cblk c f, v ∈ T.1) ⊆ (Tx.1.erase x).erase wb := fun v hv =>
            mem_erase.mpr ⟨fun h => hwb_not (h ▸ hv), mem_erase.mpr ⟨fun h => hx_not_hit (h ▸ hv), (mem_filter.mp hv).1⟩⟩
          have hTx4 : Tx.1.card = 4 := by rw [hTx_eq];simp [hw2x.symm,hw3x.symm,hw4x.symm,hw23,hw24,hw34]
          have hle := card_le_card hsub2
          rw [card_erase_of_mem (mem_erase.mpr ⟨hwbx,hwbTx⟩),card_erase_of_mem (by rw [hTx_eq];simp), hTx4] at hle
          exact hle
      have hP_le16 : P ≤ 16 := by
        have hle4 : ∀ a b c d, mp0 a b c d ≤ 4 := fun a b c d => by clear * -; unfold mp0; dsimp only; split_ifs <;> omega
        have := hv0.1;have := hv1.1;have := hv2.1;have := hv3.1;have := hv4.1
        have := hle4 td0 0 (degW ew 0) 1;have := hle4 td1 0 (degW ew 1) 1
        have := hle4 td2 1 (degW ew 2) 0;have := hle4 td3 1 (degW ew 3) 0;have := hle4 td4 1 (degW ew 4) 0
        have hpf4 : ∀ f ∈ F0, (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).card ≤ 4 := fun f hf => by
          have hq0 : (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 2).card = 0 := by
            rw [card_eq_zero,filter_eq_empty_iff];intro p hp ⟨hpf, hc2⟩
            have hp2 := pair2 (hA.1 p hp).1
            have hpY : p.1 ⊆ Y := eq_of_subset_of_card_le inter_subset_left (by rw [hp2, hc2]) ▸ inter_subset_right
            obtain ⟨u, v, _, hpuv⟩ := card_eq_two.mp hp2
            exact hnoAY f hf u (hpY (hpuv ▸ by simp)) v (hpY (hpuv ▸ by simp)) (by have : (({u, v} : B), f) = p := Prod.ext hpuv.symm hpf.symm;exact this ▸ hp)
          have hkf3 : csz c f ≤ 3 := by
            have hdisj_Tf : (cblk c f : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := by
              intro T hT U hU hTU;by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨v, hvT, hvU⟩ := hnd
              exact hc T U hTU ⟨v, mem_inter.mpr ⟨hvT, hvU⟩⟩ ((mem_filter.mp hT).2.trans (mem_filter.mp hU).2.symm)
            have h3k : 3 * csz c f ≤ ((cblk c f).biUnion fun T => T.1).card := by
              rw [card_biUnion hdisj_Tf];calc 3 * csz c f = ∑ _T ∈ cblk c f, 3 := by rw [sum_const,smul_eq_mul,mul_comm];rfl
                _ ≤ ∑ T ∈ cblk c f, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
            have hxnot : x ∉ (cblk c f).biUnion fun T => T.1 := fun hx => by
              obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp hx;exact (mem_sdiff.mp hf).2 (hux_eq ▸ mem_union_left _ (mem_tc.mpr ⟨T, hxT, (mem_filter.mp hT).2⟩))
            have hle11 : ((cblk c f).biUnion fun T => T.1).card ≤ 11 := by
              have := card_le_card (fun v hv => mem_erase.mpr ⟨fun h => hxnot (h ▸ hv), mem_univ v⟩ :
                ((cblk c f).biUnion fun T => T.1) ⊆ (univ : Finset V).erase x)
              rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at this;exact this
            clear * - h3k hle11; omega
          have hc' := cclg hL hM hc hA hY6 hdisjYW hxY hpart
            (by rw [hux_eq];exact (mem_sdiff.mp hf).2) (hpos f) hkf3 (by clear * -; omega) (fun y hy => hfullY y hy f hf) (by rw [hq0]; exact Nat.zero_le _)
          clear * - hc'; omega
        have h1 := hpf4 f1 (hmemF f1 (by simp));have h2 := hpf4 f2 (hmemF f2 (by simp))
        have h3 := hpf4 f3 (hmemF f3 (by simp));have h4 := hpf4 f4 (hmemF f4 (by simp))
        clear * - h1 h2 h3 h4 hsumP_F; dsimp only [P]; omega
      let dpv := if mc2 then tbl4_2 P (min maxR2 8) else tbl4_3 P maxR2
      have hpair_Y_e0 : c2 t0 + c2 t1 + (c2 t2_0 + c2 t2_1 + c2 t2_2) + dpv ≤ 15 := by
        have hq0_f : ∀ f ∈ F0, (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 2).card = 0 := fun f hf => by
          rw [card_eq_zero,filter_eq_empty_iff];intro p hp ⟨hpf, hc2⟩
          have hp2 := pair2 (hA.1 p hp).1
          have hpY : p.1 ⊆ Y := eq_of_subset_of_card_le inter_subset_left (by rw [hp2, hc2]) ▸ inter_subset_right
          obtain ⟨u, v, _, hpuv⟩ := card_eq_two.mp hp2
          exact hnoAY f hf u (hpY (hpuv ▸ by simp)) v (hpY (hpuv ▸ by simp)) (by have : (({u, v} : B), f) = p := Prod.ext hpuv.symm hpf.symm;exact this ▸ hp)
        have hkf3_f : ∀ f ∈ F0, csz c f ≤ 3 := fun f hf => by
          have hdisj_Tf : (cblk c f : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := by
            intro T hT U hU hTU;by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨v, hvT, hvU⟩ := hnd
            exact hc T U hTU ⟨v, mem_inter.mpr ⟨hvT, hvU⟩⟩ ((mem_filter.mp hT).2.trans (mem_filter.mp hU).2.symm)
          have h3k : 3 * csz c f ≤ ((cblk c f).biUnion fun T => T.1).card := by
            rw [card_biUnion hdisj_Tf];calc 3 * csz c f = ∑ _T ∈ cblk c f, 3 := by rw [sum_const,smul_eq_mul,mul_comm];rfl
              _ ≤ ∑ T ∈ cblk c f, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
          have hxnot : x ∉ (cblk c f).biUnion fun T => T.1 := fun hx => by
            obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp hx;exact (mem_sdiff.mp hf).2 (hux_eq ▸ mem_union_left _ (mem_tc.mpr ⟨T, hxT, (mem_filter.mp hT).2⟩))
          have hle11 : ((cblk c f).biUnion fun T => T.1).card ≤ 11 := by
            have := card_le_card (fun v hv => mem_erase.mpr ⟨fun h => hxnot (h ▸ hv), mem_univ v⟩ :
              ((cblk c f).biUnion fun T => T.1) ⊆ (univ : Finset V).erase x)
            rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at this;exact this
          clear * - h3k hle11; omega
        have hdpv_le : dpv ≤ (∑ T ∈ cblk c f1, c2 (T.1 ∩ Y).card) + (∑ T ∈ cblk c f2, c2 (T.1 ∩ Y).card) +
            (∑ T ∈ cblk c f3, c2 (T.1 ∩ Y).card) + (∑ T ∈ cblk c f4, c2 (T.1 ∩ Y).card) := by
          by_cases hm : mc2 = true
          · simp only [dpv,hm,↓reduceIte]
            have hcc := fun f (hf : f ∈ F0) => cclg hL hM hc hA hY6 hdisjYW hxY hpart
              (by rw [hux_eq];exact (mem_sdiff.mp hf).2) (hpos f) (hmc2_ok hm f hf) (by clear * -; omega)
              (fun y hy => hfullY y hy f hf) (by rw [hq0_f f hf]; exact Nat.zero_le _)
            have hc1 := hcc f1 (hmemF f1 (by simp));have hc2 := hcc f2 (hmemF f2 (by simp))
            have hc3 := hcc f3 (hmemF f3 (by simp));have hc4 := hcc f4 (hmemF f4 (by simp))
            rw [hq0_f f1 (hmemF f1 (by simp))] at hc1;rw [hq0_f f2 (hmemF f2 (by simp))] at hc2
            rw [hq0_f f3 (hmemF f3 (by simp))] at hc3;rw [hq0_f f4 (hmemF f4 (by simp))] at hc4
            have hf1_2 := hmc2_ok hm f1 (hmemF f1 (by simp))
            have hf2_2 := hmc2_ok hm f2 (hmemF f2 (by simp))
            have hf3_2 := hmc2_ok hm f3 (hmemF f3 (by simp))
            have hf4_2 := hmc2_ok hm f4 (hmemF f4 (by simp))
            have hp1_1 := hpos f1; have hp2_1 := hpos f2; have hp3_1 := hpos f3; have hp4_1 := hpos f4
            clear * - hDp hc1 hc2 hc3 hc4 hf1_2 hf2_2 hf3_2 hf4_2 hp1_1 hp2_1 hp3_1 hp4_1 hsumP_F hP_le16 hR_sum_F hRF0_le_maxR2
            generalize maxR2 = _mr at hRF0_le_maxR2 ⊢
            have htbl := te0s (mc := 2) (d0 := dp2_0) (d1 := dp2_1) (d2 := dp2_2) (d3 := dp2_3) (d4 := dp2_4) (tbl := tbl4_2)
              (by decide) hDp.2.2.2.2.2.1 hDp.2.2.2.2.2.2.1 hDp.2.2.2.2.2.2.2.1 hDp.2.2.2.2.2.2.2.2.1 hDp.2.2.2.2.2.2.2.2.2.1 (Rmax := min _mr 8)
              hc1.1 hc2.1 hc3.1 hc4.1 ⟨hc1.2.2.1, hc1.2.2.2.1⟩ ⟨hc2.2.2.1, hc2.2.2.2.1⟩ ⟨hc3.2.2.1, hc3.2.2.2.1⟩ ⟨hc4.2.2.1, hc4.2.2.2.1⟩
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
            dsimp only [P]; rw [hsumP_F] at htbl; omega
          · simp only [dpv, if_neg hm]
            have hcc := fun f (hf : f ∈ F0) => cclg hL hM hc hA hY6 hdisjYW hxY hpart
              (by rw [hux_eq];exact (mem_sdiff.mp hf).2) (hpos f) (hkf3_f f hf) (by clear * -; omega)
              (fun y hy => hfullY y hy f hf) (by rw [hq0_f f hf]; exact Nat.zero_le _)
            have hc1 := hcc f1 (hmemF f1 (by simp));have hc2 := hcc f2 (hmemF f2 (by simp))
            have hc3 := hcc f3 (hmemF f3 (by simp));have hc4 := hcc f4 (hmemF f4 (by simp))
            rw [hq0_f f1 (hmemF f1 (by simp))] at hc1;rw [hq0_f f2 (hmemF f2 (by simp))] at hc2
            rw [hq0_f f3 (hmemF f3 (by simp))] at hc3;rw [hq0_f f4 (hmemF f4 (by simp))] at hc4
            have hf1_3 := hkf3_f f1 (hmemF f1 (by simp))
            have hf2_3 := hkf3_f f2 (hmemF f2 (by simp))
            have hf3_3 := hkf3_f f3 (hmemF f3 (by simp))
            have hf4_3 := hkf3_f f4 (hmemF f4 (by simp))
            have hp1_1 := hpos f1; have hp2_1 := hpos f2; have hp3_1 := hpos f3; have hp4_1 := hpos f4
            have hmax12 : maxR2 ≤ 12 := (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
            clear * - hDp hc1 hc2 hc3 hc4 hf1_3 hf2_3 hf3_3 hf4_3 hp1_1 hp2_1 hp3_1 hp4_1 hsumP_F hP_le16 hR_sum_F hRF0_le_maxR2 hmax12
            generalize maxR2 = _mr at hRF0_le_maxR2 hmax12 ⊢
            have htbl := te0s (mc := 3) (d0 := dp3_0) (d1 := dp3_1) (d2 := dp3_2) (d3 := dp3_3) (d4 := dp3_4) (tbl := tbl4_3)
              (by decide) hDp.1 hDp.2.1 hDp.2.2.1 hDp.2.2.2.1 hDp.2.2.2.2.1 (Rmax := _mr)
              hc1.1 hc2.1 hc3.1 hc4.1 ⟨hc1.2.2.1, hc1.2.2.2.1⟩ ⟨hc2.2.2.1, hc2.2.2.2.1⟩ ⟨hc3.2.2.1, hc3.2.2.2.1⟩ ⟨hc4.2.2.1, hc4.2.2.2.1⟩
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
            dsimp only [P]; rw [hsumP_F] at htbl; omega
        let Tset : Finset ↑(Triples M) := insert B0 (insert B1 (S0 ∪ S1 ∪ S2 ∪ RF0))
        let Hall : Finset B := Tset.image Subtype.val
        have hlinH : Linear Hall := fun a ha b hb hab => by
          obtain ⟨Ta, _, rfl⟩ := mem_image.mp ha;obtain ⟨Tb, _, rfl⟩ := mem_image.mp hb
          exact QuadFrame.linear hL Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1)
            Tb.1 (QuadCore.subset hM (mem_filter.mp Tb.2).1) hab
        have hsum15 := sum_choose_two_inter_le hlinH Y
        rw [hY6,show (6 : Nat).choose 2 = 15 by decide,sum_image (fun _ _ _ _ h => Subtype.ext h)] at hsum15
        have hdisj_01 : Disjoint S0 S1 := by rw [disjoint_left];intro T h1 h2;exact hi01 ((hS0c T h1).1.symm.trans (hS1c T h2).1)
        have hdisj_012 : Disjoint (S0 ∪ S1) S2 := by
          rw [disjoint_left];intro T h1 h2;rcases mem_union.mp h1 with h | h
          · exact hi02 ((hS0c T h).1.symm.trans (hS2c T h2).1)
          · exact hi12 ((hS1c T h).1.symm.trans (hS2c T h2).1)
        have hdisj_SF : Disjoint (S0 ∪ S1 ∪ S2) RF0 := by
          rw [disjoint_left];intro T h1 h2
          have hF := (mem_filter.mp h2).2
          rcases mem_union.mp h1 with h01 | h2'
          · rcases mem_union.mp h01 with h0' | h1'
            · exact (mem_sdiff.mp hF).2 (by rw [(hS0c T h0').1];simp [U0])
            · exact (mem_sdiff.mp hF).2 (by rw [(hS1c T h1').1];simp [U0])
          · exact (mem_sdiff.mp hF).2 (by rw [(hS2c T h2').1];simp [U0])
        have hB0_not : B0 ∉ insert B1 (S0 ∪ S1 ∪ S2 ∪ RF0) := by
          intro h;rcases mem_insert.mp h with h1 | h2
          · exact hB0_ne_B1 (congrArg Subtype.val h1)
          · rcases mem_union.mp h2 with hS | hF
            · rcases mem_union.mp hS with h01 | h2'
              · rcases mem_union.mp h01 with h0' | h1'
                · exact (hS0c B0 h0').2 rfl
                · exact hi01 (hB0c.symm.trans (hS1c B0 h1').1)
              · exact hi02 (hB0c.symm.trans (hS2c B0 h2').1)
            · exact (mem_sdiff.mp (mem_filter.mp hF).2).2 (by rw [hB0c];simp [U0])
        have hB1_not : B1 ∉ S0 ∪ S1 ∪ S2 ∪ RF0 := by
          intro h;rcases mem_union.mp h with hS | hF
          · rcases mem_union.mp hS with h01 | h2'
            · rcases mem_union.mp h01 with h0' | h1'
              · exact hi01 ((hS0c B1 h0').1.symm.trans hB1c)
              · exact (hS1c B1 h1').2 rfl
            · exact hi12 (hB1c.symm.trans (hS2c B1 h2').1)
          · exact (mem_sdiff.mp (mem_filter.mp hF).2).2 (by rw [hB1c];simp [U0])
        rw [show Tset = insert B0 (insert B1 (S0 ∪ S1 ∪ S2 ∪ RF0)) from rfl,
            sum_insert hB0_not, sum_insert hB1_not, sum_union hdisj_SF, sum_union hdisj_012, sum_union hdisj_01] at hsum15
        simp only [← c2_eq_choose] at hsum15
        have hRF0_split : ∑ T ∈ RF0, c2 (T.1 ∩ Y).card =
            (∑ T ∈ cblk c f1, c2 (T.1 ∩ Y).card) + (∑ T ∈ cblk c f2, c2 (T.1 ∩ Y).card) +
            (∑ T ∈ cblk c f3, c2 (T.1 ∩ Y).card) + (∑ T ∈ cblk c f4, c2 (T.1 ∩ Y).card) := by
          have hgrp := sum_group_colors (Triples M).attach F0 c (fun T => c2 (T.1 ∩ Y).card)
          rw [← hgrp,hF0_vals,sum_insert (by simp [hne12,hne13,hne14]),
              sum_insert (by simp [hne23,hne24]), sum_pair hne34]
          clear * -; unfold cblk; omega
        clear * - hsum15 hRF0_split hdpv_le hS0c2 hS1c2 hS2c2
        generalize dpv = _dp at hdpv_le ⊢
        generalize t2_0 = _t20 at hS0c2 ⊢; generalize t2_1 = _t21 at hS1c2 ⊢; generalize t2_2 = _t22 at hS2c2 ⊢
        dsimp only [t0, t1]; omega
      let nv0 := nw0 + (if r0 == 5 then p0 else 0);let nv1 := nw1 + (if r1 == 5 then p1 else 0)
      let nv2 := nw2 + (if r2 == 5 then p2 else 0);let nv3 := nw3 + (if r3 == 5 then p3 else 0);let nv4 := nw4 + (if r4 == 5 then p4 else 0)
      have hcov_nv : ∀ (w : V) (c_idx : Nat) (col : I) (pw rw nvw : Nat),
          w ∈ W → pw = (pzA w).card → rw ≤ rdeg M A w → (0 < pw → rw = rdeg M A w) →
          nvw = (rw - (nb E w ∩ W).card) + (if rw == 5 then pw else 0) →
          (c_idx = 0 ∧ col = i0 ∨ c_idx = 1 ∧ col = i1 ∨ c_idx = 2 ∧ col = i2) →
          bit (uMask w) c_idx = false →
          nvw ≤ (Y.filter fun y => col ∈ used c A y).card := by
        intro w c_idx col pw rw nvw hwW hpw_eq hrw hrpos hnvw hci hbf
        have hbw := bit_mask3 (decide (i0 ∈ used c A w)) (decide (i1 ∈ used c A w)) (decide (i2 ∈ used c A w))
        have hcw : col ∉ used c A w := by
          rcases hci with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hbw.2.1] at hbf;exact of_decide_eq_false hbf
          · rw [hbw.2.2.1] at hbf;exact of_decide_eq_false hbf
          · rw [hbw.2.2.2] at hbf;exact of_decide_eq_false hbf
        have hpartw := hnbE_part w hwW
        by_cases h5 : rw = 5 ∧ 0 < pw
        · have hr5 : rdeg M A w = 5 := (hrpos h5.2).symm.trans h5.1
          have h1 := (hpz_props w hwW).2.2.2.2.2 hr5 col hcw
          rw [hnvw,if_pos (by simp [h5.1])]; clear * - h1 h5 hpartw hrw hpw_eq; omega
        · have hsub : nb E w ∩ Y ⊆ Y.filter fun y => col ∈ used c A y := fun y hy =>
            mem_filter.mpr ⟨(mem_inter.mp hy).2, by by_contra hcy;exact bna hA hmin (mem_nb.mp (mem_inter.mp hy).1) hcw hcy⟩
          have h1 := card_le_card hsub
          rw [hnvw];by_cases hp : 0 < pw
          · have hne5 : (rw == 5) = false := beq_false_of_ne (fun h => h5 ⟨h, hp⟩)
            rw [if_neg (by simp [hne5])]; clear * - h1 hpartw hrw; omega
          · have hp0' : pw = 0 := by clear * - hp; omega
            rw [hp0']; clear * - h1 hpartw hrw; split_ifs <;> omega
      let req := fun c_idx init =>
        let r := init
        let r := if !bit u0 c_idx then max r nv0 else r
        let r := if !bit u1 c_idx then max r nv1 else r
        let r := if !bit u2 c_idx then max r nv2 else r
        let r := if !bit u3 c_idx then max r nv3 else r
        if !bit u4 c_idx then max r nv4 else r
      have hreq_le : ∀ (c_idx : Nat) (col : I) (init : Nat),
          (c_idx = 0 ∧ col = i0 ∨ c_idx = 1 ∧ col = i1 ∨ c_idx = 2 ∧ col = i2) →
          init ≤ (Y.filter fun y => col ∈ used c A y).card →
          req c_idx init ≤ (Y.filter fun y => col ∈ used c A y).card := by
        intro c_idx col init hci hinit
        dsimp only [req]
        have hstep : ∀ (w : V) (pw rw nvw r : Nat),
            w ∈ W → pw = (pzA w).card → rw ≤ rdeg M A w → (0 < pw → rw = rdeg M A w) →
            nvw = (rw - (nb E w ∩ W).card) + (if rw == 5 then pw else 0) →
            r ≤ (Y.filter fun y => col ∈ used c A y).card →
            (if !bit (uMask w) c_idx then max r nvw else r) ≤ (Y.filter fun y => col ∈ used c A y).card := by
          intro w pw rw nvw r hwW hpw hrw hrpos hnvw hr
          by_cases hb : bit (uMask w) c_idx = true
          · simp [hb];exact hr
          · have hbf : bit (uMask w) c_idx = false := Bool.eq_false_iff.mpr hb
            simp [hbf];exact ⟨hr, hcov_nv w c_idx col pw rw nvw hwW hpw hrw hrpos hnvw hci hbf⟩
        exact hstep w4 p4 r4 nv4 _ (by simp [W]) rfl hr_le.2.2.2.2 (fun h => by simp [r4,h]) (by rw [← he4_eq]) <|
          hstep w3 p3 r3 nv3 _ (by simp [W]) rfl hr_le.2.2.2.1 (fun h => by simp [r3,h]) (by rw [← he3_eq]) <|
          hstep w2 p2 r2 nv2 _ (by simp [W]) rfl hr_le.2.2.1 (fun h => by simp [r2,h]) (by rw [← he2_eq]) <|
          hstep w1 p1 r1 nv1 _ (by simp [W]) rfl hr_le.2.1 (fun h => by simp [r1,h]) (by rw [← he1_eq]) <|
          hstep w0 p0 r0 nv0 _ (by simp [W]) rfl hr_le.1 (fun h => by simp [r0,h]) (by rw [← he0_eq]) hinit
      have hcov0_le : max (req 0 (if bit bm 0 then 6 else 0)) (t0 + t2_0) ≤ (Y.filter fun y => i0 ∈ used c A y).card := by
        refine max_le (hreq_le 0 i0 _ (Or.inl ⟨rfl, rfl⟩) ?_) ?_
        · rw [hbm_bits.2.1];by_cases hr : rec0 = true
          · simp [hr];rw [filter_true_of_mem (hrec_Y w0 i0 (by simp [W]) hp0 (of_decide_eq_true hr)), hY6]
          · simp [hr]
        · have hdisj : Disjoint (B0.1 ∩ Y) (S0.biUnion fun T => T.1 ∩ Y) := by
            rw [disjoint_left];intro y h1 h2
            obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp h2
            exact hc T B0 (hS0c T hT).2 ⟨y, mem_inter.mpr ⟨(mem_inter.mp hyT).1, (mem_inter.mp h1).1⟩⟩
              ((hS0c T hT).1.trans hB0c.symm)
          have hsub : (B0.1 ∩ Y) ∪ (S0.biUnion fun T => T.1 ∩ Y) ⊆ Y.filter fun y => i0 ∈ used c A y := by
            intro y hy;rcases mem_union.mp hy with h1 | h2
            · exact mem_filter.mpr ⟨(mem_inter.mp h1).2, mem_union_left _ (mem_tc.mpr ⟨B0, (mem_inter.mp h1).1, hB0c⟩)⟩
            · obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp h2
              exact mem_filter.mpr ⟨(mem_inter.mp hyT).2, mem_union_left _ (mem_tc.mpr ⟨T, (mem_inter.mp hyT).1, (hS0c T hT).1⟩)⟩
          have hdisjS : (S0 : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1 ∩ Y) := fun T hT U hU hTU => by
            change Disjoint _ _;rw [disjoint_left];intro y h1 h2
            exact hc T U hTU ⟨y, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩ ((hS0c T hT).1.trans (hS0c U hU).1.symm)
          have hcard := card_le_card hsub
          rw [card_union_of_disjoint hdisj,card_biUnion hdisjS] at hcard; clear * - hcard hS0y hS1y; generalize t2_0 = _t20 at hS0y ⊢; generalize t2_1 = _t21 at hS1y ⊢; omega
      have hcov1_le : max (req 1 (if bit bm 1 then 6 else 0)) (t1 + t2_1) ≤ (Y.filter fun y => i1 ∈ used c A y).card := by
        refine max_le (hreq_le 1 i1 _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_) ?_
        · rw [hbm_bits.2.2];by_cases hr : rec1 = true
          · simp [hr];rw [filter_true_of_mem (hrec_Y w1 i1 (by simp [W]) hp1 (of_decide_eq_true hr)), hY6]
          · simp [hr]
        · have hdisj : Disjoint (B1.1 ∩ Y) (S1.biUnion fun T => T.1 ∩ Y) := by
            rw [disjoint_left];intro y h1 h2
            obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp h2
            exact hc T B1 (hS1c T hT).2 ⟨y, mem_inter.mpr ⟨(mem_inter.mp hyT).1, (mem_inter.mp h1).1⟩⟩
              ((hS1c T hT).1.trans hB1c.symm)
          have hsub : (B1.1 ∩ Y) ∪ (S1.biUnion fun T => T.1 ∩ Y) ⊆ Y.filter fun y => i1 ∈ used c A y := by
            intro y hy;rcases mem_union.mp hy with h1 | h2
            · exact mem_filter.mpr ⟨(mem_inter.mp h1).2, mem_union_left _ (mem_tc.mpr ⟨B1, (mem_inter.mp h1).1, hB1c⟩)⟩
            · obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp h2
              exact mem_filter.mpr ⟨(mem_inter.mp hyT).2, mem_union_left _ (mem_tc.mpr ⟨T, (mem_inter.mp hyT).1, (hS1c T hT).1⟩)⟩
          have hdisjS : (S1 : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1 ∩ Y) := fun T hT U hU hTU => by
            change Disjoint _ _;rw [disjoint_left];intro y h1 h2
            exact hc T U hTU ⟨y, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩ ((hS1c T hT).1.trans (hS1c U hU).1.symm)
          have hcard := card_le_card hsub
          rw [card_union_of_disjoint hdisj,card_biUnion hdisjS] at hcard; clear * - hcard hS0y hS1y; generalize t2_0 = _t20 at hS0y ⊢; generalize t2_1 = _t21 at hS1y ⊢; omega
      have hcov2_le : max (req 2 0) t2_2 ≤ (Y.filter fun y => i2 ∈ used c A y).card := by
        refine max_le (hreq_le 2 i2 0 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Nat.zero_le _)) ?_
        have hsub : S2.biUnion (fun T => T.1 ∩ Y) ⊆ Y.filter fun y => i2 ∈ used c A y := fun y hy => by
          obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp hy
          exact mem_filter.mpr ⟨(mem_inter.mp hyT).2, mem_union_left _ (mem_tc.mpr ⟨T, (mem_inter.mp hyT).1, (hS2c T hT).1⟩)⟩
        have hdisjS : (S2 : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1 ∩ Y) := fun T hT U hU hTU => by
          change Disjoint _ _;rw [disjoint_left];intro y h1 h2
          exact hc T U hTU ⟨y, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩ ((hS2c T hT).1.trans (hS2c U hU).1.symm)
        have hcard := card_le_card hsub;rw [card_biUnion hdisjS] at hcard; clear * - hcard hS2y; generalize t2_2 = _t22 at hS2y ⊢; omega
      have hc0_6 : max (req 0 (if bit bm 0 then 6 else 0)) (t0 + t2_0) ≤ 6 := hcov0_le.trans (by rw [← hY6];exact card_le_card (filter_subset _ _))
      have hc1_6 : max (req 1 (if bit bm 1 then 6 else 0)) (t1 + t2_1) ≤ 6 := hcov1_le.trans (by rw [← hY6];exact card_le_card (filter_subset _ _))
      have hc2_6 : max (req 2 0) t2_2 ≤ 6 := hcov2_le.trans (by rw [← hY6];exact card_le_card (filter_subset _ _))
      have hhb_both : eRYW ≤ 12 + P ∧ (t0 + t1 + t2_0 + t2_1 + t2_2) +
          (max (req 0 (if bit bm 0 then 6 else 0)) (t0 + t2_0) +
           max (req 1 (if bit bm 1 then 6 else 0)) (t1 + t2_1) +
           max (req 2 0) t2_2) ≤ 12 + P - eRYW := by
        have hY_sum_11 : ∑ y ∈ Y, (rdeg M A y + td M y + (used c A y).card) ≤ 66 := by
          calc ∑ y ∈ Y, (rdeg M A y + td M y + (used c A y).card)
              ≤ ∑ _y ∈ Y, 11 := sum_le_sum fun y _ => by
                  have hdb := d_bound hM y;have hsp := residual_split hA y;have huc := used_card hc hA y; clear * - hdb hsp huc; omega
            _ = 66 := by rw [sum_const,smul_eq_mul,hY6]
        have hY_r : 6 + eRYW ≤ ∑ y ∈ Y, rdeg M A y := by
          have h1 : ∑ y ∈ Y, rdeg M A y = (∑ y ∈ Y, (rdeg M A y - 1)) + 6 := by
            have hpt : ∀ y ∈ Y, rdeg M A y = (rdeg M A y - 1) + 1 := fun y hy => by
              have h1' : 1 ≤ rdeg M A y := Finset.one_le_card.mpr ⟨({x, y} : B), mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩⟩; clear * - h1'; omega
            rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,hY6,mul_one]
          clear * - h1 heRYW_le; generalize eRYW = _eR at heRYW_le ⊢; omega
        have hY_used : 24 + (Y.filter fun y => i0 ∈ used c A y).card +
            (Y.filter fun y => i1 ∈ used c A y).card + (Y.filter fun y => i2 ∈ used c A y).card ≤
            ∑ y ∈ Y, (used c A y).card := by
          have hpt : ∀ y ∈ Y, 4 + (used c A y ∩ U0).card ≤ (used c A y).card := fun y hy => by
            have hdisj : Disjoint F0 (used c A y ∩ U0) := by
              rw [disjoint_left];intro col h1 h2;exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
            have := card_le_card (union_subset (hfullY y hy) inter_subset_left : F0 ∪ (used c A y ∩ U0) ⊆ used c A y)
            rw [card_union_of_disjoint hdisj,hF0_4] at this;exact this
          have hU0_sum : ∑ y ∈ Y, (used c A y ∩ U0).card =
              (Y.filter fun y => i0 ∈ used c A y).card + (Y.filter fun y => i1 ∈ used c A y).card +
              (Y.filter fun y => i2 ∈ used c A y).card := by
            calc ∑ y ∈ Y, (used c A y ∩ U0).card
                = ∑ y ∈ Y, ∑ j ∈ U0, if j ∈ used c A y then 1 else 0 := sum_congr rfl fun y _ => by
                    exact b14_inter_card_eq_sum _ _
              _ = ∑ j ∈ U0, ∑ y ∈ Y, if j ∈ used c A y then 1 else 0 := sum_comm
              _ = ∑ j ∈ U0, (Y.filter fun y => j ∈ used c A y).card := sum_congr rfl fun j _ => by
                    rw [← sum_filter,card_eq_sum_ones]
              _ = _ := by
                    simp only [U0,sum_insert (show i0 ∉ ({i1,i2} : Finset I) by simp [hi01,hi02]), sum_pair hi12]; clear * -; omega
          have hsum := sum_le_sum hpt
          rw [sum_add_distrib,sum_const,smul_eq_mul,hY6,hU0_sum] at hsum; clear * - hsum; omega
        have hY_td : (24 - P) + (t0 + t1 + t2_0 + t2_1 + t2_2) ≤ ∑ y ∈ Y, td M y := by
          let Ublks : Finset ↑(Triples M) := insert B0 (insert B1 (S0 ∪ S1 ∪ S2))
          have hdisj_UF : Disjoint Ublks RF0 := by
            rw [disjoint_left];intro T h1 h2
            have hF := (mem_filter.mp h2).2
            rcases mem_insert.mp h1 with rfl | h1'
            · exact (mem_sdiff.mp hF).2 (by rw [hB0c];simp [U0])
            · rcases mem_insert.mp h1' with rfl | hS
              · exact (mem_sdiff.mp hF).2 (by rw [hB1c];simp [U0])
              · rcases mem_union.mp hS with h01 | h2'
                · rcases mem_union.mp h01 with h0' | h1''
                  · exact (mem_sdiff.mp hF).2 (by rw [(hS0c T h0').1];simp [U0])
                  · exact (mem_sdiff.mp hF).2 (by rw [(hS1c T h1'').1];simp [U0])
                · exact (mem_sdiff.mp hF).2 (by rw [(hS2c T h2').1];simp [U0])
          have hpt_td : ∀ y ∈ Y, (RF0.filter fun T => y ∈ T.1).card + (Ublks.filter fun T => y ∈ T.1).card ≤ td M y := by
            intro y _;rw [← ti_card y]
            have hsub : (RF0.filter fun T => y ∈ T.1) ∪ (Ublks.filter fun T => y ∈ T.1) ⊆ ti (M := M) y := by
              intro T hT;rcases mem_union.mp hT with h | h <;> exact mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp h).2⟩
            have := card_le_card hsub;rw [card_union_of_disjoint (hdisj_UF.symm.mono (filter_subset _ _) (filter_subset _ _))] at this;exact this
          have hUblks_sum : t0 + t1 + t2_0 + t2_1 + t2_2 ≤ ∑ y ∈ Y, (Ublks.filter fun T => y ∈ T.1).card := by
            have h1 : ∑ y ∈ Y, (Ublks.filter fun T => y ∈ T.1).card = ∑ T ∈ Ublks, (T.1 ∩ Y).card := by
              calc ∑ y ∈ Y, (Ublks.filter fun T => y ∈ T.1).card
                  = ∑ y ∈ Y, ∑ T ∈ Ublks, if y ∈ T.1 then 1 else 0 := sum_congr rfl fun y _ => b14_filter_card_eq_sum _ _
                _ = ∑ T ∈ Ublks, ∑ y ∈ Y, if y ∈ T.1 then 1 else 0 := sum_comm
                _ = ∑ T ∈ Ublks, (T.1 ∩ Y).card := sum_congr rfl fun T _ => (b14_inter_card_eq_sum _ _).symm
            rw [h1]
            have hdisj_01 : Disjoint S0 S1 := by rw [disjoint_left];intro T h1 h2;exact hi01 ((hS0c T h1).1.symm.trans (hS1c T h2).1)
            have hdisj_012 : Disjoint (S0 ∪ S1) S2 := by
              rw [disjoint_left];intro T h1 h2;rcases mem_union.mp h1 with h | h
              · exact hi02 ((hS0c T h).1.symm.trans (hS2c T h2).1)
              · exact hi12 ((hS1c T h).1.symm.trans (hS2c T h2).1)
            have hB0_not : B0 ∉ insert B1 (S0 ∪ S1 ∪ S2) := by
              intro h;rcases mem_insert.mp h with h1' | hS
              · exact hB0_ne_B1 (congrArg Subtype.val h1')
              · rcases mem_union.mp hS with h01 | h2'
                · rcases mem_union.mp h01 with h0' | h1''
                  · exact (hS0c B0 h0').2 rfl
                  · exact hi01 (hB0c.symm.trans (hS1c B0 h1'').1)
                · exact hi02 (hB0c.symm.trans (hS2c B0 h2').1)
            have hB1_not : B1 ∉ S0 ∪ S1 ∪ S2 := by
              intro h;rcases mem_union.mp h with h01 | h2'
              · rcases mem_union.mp h01 with h0' | h1''
                · exact hi01 ((hS0c B1 h0').1.symm.trans hB1c)
                · exact (hS1c B1 h1'').2 rfl
              · exact hi12 (hB1c.symm.trans (hS2c B1 h2').1)
            rw [show Ublks = insert B0 (insert B1 (S0 ∪ S1 ∪ S2)) from rfl,
                sum_insert hB0_not, sum_insert hB1_not, sum_union hdisj_012, sum_union hdisj_01]
            clear * - hS0y hS1y hS2y; generalize t2_0 = _t20 at hS0y ⊢; generalize t2_1 = _t21 at hS1y ⊢; generalize t2_2 = _t22 at hS2y ⊢; omega
          have hsum := sum_le_sum hpt_td;rw [sum_add_distrib,hF0_Y_e0] at hsum
          clear * - hsum hUblks_sum; generalize t2_0 = _t20 at hUblks_sum ⊢; generalize t2_1 = _t21 at hUblks_sum ⊢; generalize t2_2 = _t22 at hUblks_sum ⊢; omega
        rw [sum_add_distrib,sum_add_distrib] at hY_sum_11
        clear * - hY_sum_11 hY_r hY_used hY_td hcov0_le hcov1_le hcov2_le hP_le16
        generalize max (req 0 (if bit bm 0 then 6 else 0)) (t0 + t2_0) = _c0 at hcov0_le ⊢
        generalize max (req 1 (if bit bm 1 then 6 else 0)) (t1 + t2_1) = _c1 at hcov1_le ⊢
        generalize max (req 2 0) t2_2 = _c2 at hcov2_le ⊢
        generalize t2_0 = _t20 at hY_td ⊢; generalize t2_1 = _t21 at hY_td ⊢; generalize t2_2 = _t22 at hY_td ⊢
        generalize eRYW = _eR at hY_r ⊢
        exact ⟨by omega, by omega⟩
      have hp0_le4 : p0 ≤ 4 := hv0.1.trans (Nat.le_trans (mp0_ba1_le_2 _ _) (by decide))
      have hp1_le4 : p1 ≤ 4 := hv1.1.trans (Nat.le_trans (mp0_ba1_le_2 _ _) (by decide))
      have hu_used_5 : pop3 u0 + p0 ≤ (used c A w0).card ∧ pop3 u1 + p1 ≤ (used c A w1).card ∧
          pop3 u2 + p2 ≤ (used c A w2).card ∧ pop3 u3 + p3 ≤ (used c A w3).card ∧
          pop3 u4 + p4 ≤ (used c A w4).card := by
        refine ⟨?_, ?_, hs2.2.2.2.1, hs3.2.2.2.1, hs4.2.2.2.1⟩
        · have := hs0.2.2.2.1;dsimp only [mf0, u0] at this ⊢; clear * - this hp0_le4; split_ifs at this <;> omega
        · have := hs1.2.2.2.1;dsimp only [mf1, u1] at this ⊢; clear * - this hp1_le4; split_ifs at this <;> omega
      refine ⟨hhb_both.1, hu_used_5, ?_⟩
      have hsp72 : sp ≤ 72 := hsp_le.trans hsum72
      have hT7 : 7 ≤ maxT2 := by clear * - hR_lo hTriples_ge hT_le_maxT2; generalize maxT2 = _mt at hT_le_maxT2 ⊢; generalize exT = _ex at hTriples_ge; omega
      have hTex : 3 + exT ≤ maxT2 := by clear * - hR_lo hTriples_ge hT_le_maxT2; generalize maxT2 = _mt at hT_le_maxT2 ⊢; generalize exT = _ex at hTriples_ge ⊢; omega
      have hR4 : 4 ≤ maxR2 := hR_lo.trans hRF0_le_maxR2
      clear * - hokU hokE hsp72 hT7 hTex hR4 ht0_rng ht1_rng hpair_Y_e0 hc0_6 hc1_6 hc2_6 hhb_both
      clear_value p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4 badE bm csz2 t0 t1
      unfold cU
      rw [if_neg (fun h => (Bool.or_eq_true _ _ |>.mp h).elim (fun h1 => Bool.false_ne_true (((Bool.not_eq_true' _).mp h1).symm.trans hokU)) (fun h2 => Bool.false_ne_true (((Bool.not_eq_true' _).mp h2).symm.trans hokE))),
          if_neg (Nat.not_lt.mpr hsp72),
          if_neg (fun h => (Bool.or_eq_true _ _ |>.mp h).elim (fun h1 => Nat.not_lt.mpr hT7 (of_decide_eq_true h1)) (fun h2 => Nat.not_lt.mpr hTex (of_decide_eq_true h2))),
          if_neg (Nat.not_lt.mpr hR4)]
      refine aR_eq_true ht0_rng.1 ht0_rng.2 <| aR_eq_true ht1_rng.1 ht1_rng.2 ?_
      exact decide_eq_true (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨hpair_Y_e0, hc0_6⟩, hc1_6⟩, hc2_6⟩, hhb_both.2⟩)
    have hpop3_bu : pop3 bu0 = 1 + b2n (bit m1 0) ∧ pop3 bu1 = 1 + b2n (bit m0 1) ∧
        pop3 bu2 = 1 + b2n (bit m0 2) + b2n (bit m1 2) ∧
        pop3 bu3 = 1 + b2n (bit m0 3) + b2n (bit m1 3) ∧
        pop3 bu4 = 1 + b2n (bit m0 4) + b2n (bit m1 4) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold pop3;rw [hbu0_bits.1,hbu0_bits.2.1,hbu0_bits.2.2];simp [b2n]
      · unfold pop3;rw [hbu1_bits.1,hbu1_bits.2.1,hbu1_bits.2.2];simp [b2n]; clear * -; omega
      · unfold pop3;rw [hbu2_bits.1,hbu2_bits.2.1,hbu2_bits.2.2];simp [b2n]; clear * -; omega
      · unfold pop3;rw [hbu3_bits.1,hbu3_bits.2.1,hbu3_bits.2.2];simp [b2n]; clear * -; omega
      · unfold pop3;rw [hbu4_bits.1,hbu4_bits.2.1,hbu4_bits.2.2];simp [b2n]; clear * -; omega
    have hP_le16' : p0 + p1 + p2 + p3 + p4 ≤ 16 := by
      have hpf4 : ∀ f ∈ F0, (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).card ≤ 4 := fun f hf => by
        have hdisj_Af : ((A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1) : Set Entry).PairwiseDisjoint (fun p => p.1) := by
          intro p hp q hq hpq;exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).2
            ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm)
        obtain ⟨T, hT⟩ := card_pos.mp (hpos f)
        have hTc : c T = f := (mem_filter.mp hT).2
        have hdisj_T : Disjoint ((A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).biUnion fun p => p.1) T.1 := by
          rw [disjoint_left];intro v h1 h2;obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp h1
          exact disjoint_left.mp ((hA.1 p (mem_filter.mp hp).1).2 T (hTc.trans (mem_filter.mp hp).2.1.symm)) h2 hvp
        have hnotx : x ∉ ((A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).biUnion fun p => p.1) ∪ T.1 := by
          intro hx;rcases mem_union.mp hx with h1 | h2
          · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp h1
            exact (mem_sdiff.mp hf).2 (by rw [← hux_eq];exact mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, hxp, (mem_filter.mp hp).2.1⟩))
          · exact (mem_sdiff.mp hf).2 (by rw [← hux_eq];exact mem_union_left _ (mem_tc.mpr ⟨T, h2, hTc⟩))
        have hcard_u : ((A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).biUnion fun p => p.1).card =
            2 * (A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).card := by
          rw [card_biUnion hdisj_Af,sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1,sum_const,smul_eq_mul,mul_comm]
        have hsub : (((A.filter fun p => p.2 = f ∧ (p.1 ∩ Y).card = 1).biUnion fun p => p.1) ∪ T.1) ⊆ (univ : Finset V).erase x :=
          fun v hv => mem_erase.mpr ⟨fun h => hnotx (h ▸ hv), mem_univ v⟩
        have hc11 := card_le_card hsub
        rw [card_union_of_disjoint hdisj_T,hcard_u,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at hc11
        have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2; clear * - hc11 h3; omega
      have h1 := hpf4 f1 (hmemF f1 (by simp));have h2 := hpf4 f2 (hmemF f2 (by simp))
      have h3 := hpf4 f3 (hmemF f3 (by simp));have h4 := hpf4 f4 (hmemF f4 (by simp))
      clear * - h1 h2 h3 h4 hsumP_F; omega
    have hru_u4 : 39 + (3 - pop5 m0 + (3 - pop5 m1)) +
        (r0 + pop3 u0 + p0 + (r0 - degW ew 0)) + (r1 + pop3 u1 + p1 + (r1 - degW ew 1)) +
        (r2 + pop3 u2 + p2 + (r2 - degW ew 2)) + (r3 + pop3 u3 + p3 + (r3 - degW ew 3)) +
        (r4 + pop3 u4 + p4 + (r4 - degW ew 4)) ≤ 100 := by
      have h100 := sum_rdeg_add_used_le_100 hL hM hc hA
      have hVsplit : ∑ v : V, (rdeg M A v + (used c A v).card) =
          (rdeg M A x + (used c A x).card) + (∑ y ∈ Y, (rdeg M A y + (used c A y).card)) +
          (∑ w ∈ W, (rdeg M A w + (used c A w).card)) := by
        rw [← hpart,sum_insert (by simp [hxY,hxW]), sum_union hdisjYW]; clear * -; omega
      have hY_r : 6 + ((r0 - degW ew 0) + (r1 - degW ew 1) + (r2 - degW ew 2) + (r3 - degW ew 3) + (r4 - degW ew 4)) ≤ ∑ y ∈ Y, rdeg M A y := by
        have h1 : ∑ y ∈ Y, rdeg M A y = (∑ y ∈ Y, (rdeg M A y - 1)) + 6 := by
          have hpt : ∀ y ∈ Y, rdeg M A y = (rdeg M A y - 1) + 1 := fun y hy => by
            have h1' : 1 ≤ rdeg M A y := Finset.one_le_card.mpr ⟨({x, y} : B), mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩⟩; clear * - h1'; omega
          rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,hY6,mul_one]
        have hY_le : ∀ y ∈ Y, (nb E y ∩ W).card ≤ rdeg M A y - 1 := fun y hyY => by
          rw [← hnbE_card y]
          have hx_in : x ∈ nb E y := by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp hyY
          have := card_le_card (insert_subset hx_in inter_subset_left : insert x (nb E y ∩ W) ⊆ nb E y)
          rw [card_insert_of_notMem (fun h => hxW (mem_inter.mp h).2)] at this; clear * - this; omega
        have h0 := hnbE_part w0 (by simp [W]);rw [← he0_eq] at h0
        have h1' := hnbE_part w1 (by simp [W]);rw [← he1_eq] at h1'
        have h2 := hnbE_part w2 (by simp [W]);rw [← he2_eq] at h2
        have h3 := hnbE_part w3 (by simp [W]);rw [← he3_eq] at h3
        have h4 := hnbE_part w4 (by simp [W]);rw [← he4_eq] at h4
        have hsum := sum_le_sum hY_le;clear * - h1 hsum hsum_WY hW_nw_sum h0 h1' h2 h3 h4 hr_le;omega
      have hY_used : 24 + (3 - pop5 m0 + (3 - pop5 m1)) ≤ ∑ y ∈ Y, (used c A y).card := by
        have hpt : ∀ y ∈ Y, 4 + (used c A y ∩ {i0, i1}).card ≤ (used c A y).card := fun y hyY => by
          have hdisj : Disjoint F0 (used c A y ∩ {i0, i1}) := by
            rw [disjoint_left];intro col h1 h2
            exact (mem_sdiff.mp h1).2 (by rcases (show col = i0 ∨ col = i1 by simpa using (mem_inter.mp h2).2) with rfl | rfl <;> simp [U0])
          have := card_le_card (union_subset (hfullY y hyY) inter_subset_left : F0 ∪ (used c A y ∩ {i0, i1}) ⊆ used c A y)
          rw [card_union_of_disjoint hdisj,hF0_4] at this;exact this
        have hsum_u01 : (3 - pop5 m0) + (3 - pop5 m1) ≤ ∑ y ∈ Y, (used c A y ∩ {i0, i1}).card := by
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
          have h0 : 3 - pop5 m0 ≤ (Y.filter fun y => i0 ∈ used c A y).card := by
            have hsub : B0.1 ∩ Y ⊆ Y.filter fun y => i0 ∈ used c A y := fun y hy =>
              mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B0, (mem_inter.mp hy).1, hB0c⟩)⟩
            have h3 : 3 ≤ B0.1.card := (mem_filter.mp B0.2).2;have ht := hB_t B0 hxB0
            have hc' := card_le_card hsub;clear * - h3 ht hc' hpop0;omega
          have h1 : 3 - pop5 m1 ≤ (Y.filter fun y => i1 ∈ used c A y).card := by
            have hsub : B1.1 ∩ Y ⊆ Y.filter fun y => i1 ∈ used c A y := fun y hy =>
              mem_filter.mpr ⟨(mem_inter.mp hy).2, mem_union_left _ (mem_tc.mpr ⟨B1, (mem_inter.mp hy).1, hB1c⟩)⟩
            have h3 : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2;have ht := hB_t B1 hxB1
            have hc' := card_le_card hsub;clear * - h3 ht hc' hpop1;omega
          clear * - h0 h1;omega
        have hsum := sum_le_sum hpt;rw [sum_add_distrib,sum_const,smul_eq_mul,hY6] at hsum;clear * - hsum hsum_u01;omega
      have hW_sum : ∑ w ∈ W, (rdeg M A w + (used c A w).card) =
          (rdeg M A w0 + (used c A w0).card) + (rdeg M A w1 + (used c A w1).card) +
          (rdeg M A w2 + (used c A w2).card) + (rdeg M A w3 + (used c A w3).card) +
          (rdeg M A w4 + (used c A w4).card) := by
        simp only [W,sum_insert (show w0 ∉ ({w1,w2,w3,w4} : B) by simp [hw01,hw02,hw03,hw04]),
          sum_insert (show w1 ∉ ({w2, w3, w4} : B) by simp [hw12,hw13,hw14]),
          sum_insert (show w2 ∉ ({w3, w4} : B) by simp [hw23,hw24]),
          sum_insert (show w3 ∉ ({w4} : B) by simp [hw34]), sum_singleton];ac_rfl
      have hY_tot : ∑ y ∈ Y, (rdeg M A y + (used c A y).card) =
          (∑ y ∈ Y, rdeg M A y) + (∑ y ∈ Y, (used c A y).card) := sum_add_distrib
      have huu := hcU.2.1
      rw [sum_add_distrib] at hVsplit
      clear * - h100 hVsplit hrx hux3 hY_r hY_used hY_tot hW_sum hr_le huu
      omega
    have htrue := cutm hDp hew_bits.1 hdisj_ew hP_le16'
      hv0.1 hv1.1 hv2.1 hv3.1 hv4.1
      hr_rng.1 hr_rng.2.1 hr_rng.2.2.1 hr_rng.2.2.2.1 hr_rng.2.2.2.2
      (by rw [hpop3_bu.1];exact hv0.2) (by rw [hpop3_bu.2.1];exact hv1.2)
      (by rw [hpop3_bu.2.2.1];exact hv2.2) (by rw [hpop3_bu.2.2.2.1];exact hv3.2)
      (by rw [hpop3_bu.2.2.2.2];exact hv4.2)
      hcU.1 hru_u4 hbm_bits.1 hcsz2_bits.1 hnot_badC
      hu0_bits.1 hu1_bits.1 hu2_bits.1 hu3_bits.1 hu4_bits.1 hcU.2.2
    have hfalse := cmcf hG1 hG2 hG3 hG4 hm0_canon hm1_bits.1
      (by rw [hm1_bits.2.2.1];exact decide_eq_false hw1B1)
      (by rw [hm1_bits.2.2.2.2.2];exact decide_eq_false hw4B1)
      (fun h => by
        rw [hm0_bits.2.2.2.1] at h
        rw [hm1_bits.2.2.2.2.1]
        exact decide_eq_false (hw3B1 (of_decide_eq_false h)))
      hm1_28 hord_pop hov_le1
      (hv0.1.trans (mp0_ba1_le_2 _ _)) (hv1.1.trans (mp0_ba1_le_2 _ _))
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue

end B14C

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 B14Decide B14C
open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro hDp L M hL hM _h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq1 hnoay ⟨hG1, hG2, hG3, hG4⟩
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
          hv40 hv30 hv31 (fun h => (h hv20).elim) hnoay
      · exact B14C.b14_core hDp hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
          ha01 ha02 ha03 ha04 ha12 ha13 ha14 hv23 hv24 hv34 ha0x ha1x hv2x hv3x hv4x
          hWe hj01 hj02 hj12 hpa0 hpa1 hTxe hTxc hT0c hT1c hle hv30 hv40 hv41 (fun h => (h hv20).elim) hnoay
    · by_cases hv31 : v3 ∈ T1.1
      · have hv21 : v2 ∉ T1.1 := fun h => hno2_1 hv23 (by rw [hTxe];simp) (by rw [hTxe];simp) h hv31
        have hv41 : v4 ∉ T1.1 := fun h => hno2_1 hv34 (by rw [hTxe];simp) (by rw [hTxe];simp) hv31 h
        have hs5 := s5 a0 a1 v2 v3 v4 v3 v2 v4 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
        have hs4 := s4 x v2 v3 v4 v3 v2 v4 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
        exact B14C.b14_core hDp hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
          ha01 ha03 ha02 ha04 ha13 ha12 ha14 hv23.symm hv34 hv24 ha0x ha1x hv3x hv2x hv4x
          (hWe.trans hs5) hj01 hj02 hj12 hpa0 hpa1 (hTxe.trans hs4) hTxc hT0c hT1c (by rw [← hs5];exact hle)
          hv20 hv40 hv41 (fun _ => hv21) hnoay
      · by_cases hv41 : v4 ∈ T1.1
        · have hv21 : v2 ∉ T1.1 := fun h => hno2_1 hv24 (by rw [hTxe];simp) (by rw [hTxe];simp) h hv41
          have hs5 := s5 a0 a1 v2 v3 v4 v4 v3 v2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
          have hs4 := s4 x v2 v3 v4 v4 v3 v2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
          exact B14C.b14_core hDp hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
            ha01 ha04 ha03 ha02 ha14 ha13 ha12 hv34.symm hv24.symm hv23.symm ha0x ha1x hv4x hv3x hv2x
            (hWe.trans hs5) hj01 hj02 hj12 hpa0 hpa1 (hTxe.trans hs4) hTxc hT0c hT1c (by rw [← hs5];exact hle)
            hv30 hv20 hv21 (fun _ => hv31) hnoay
        · exact B14C.b14_core hDp hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
            ha01 ha02 ha03 ha04 ha12 ha13 ha14 hv23 hv24 hv34 ha0x ha1x hv2x hv3x hv4x
            hWe hj01 hj02 hj12 hpa0 hpa1 hTxe hTxc hT0c hT1c hle hv30 hv40 hv41 (fun _ => hv31) hnoay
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
