import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1


namespace E19Farkas70

private def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allRange n p && p n

private lemma allRange_spec (n : Nat) (p : Nat → Bool) (h : allRange n p = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro k hk
    by_cases hlt : k < m
    · exact ih h.1 k hlt
    · have hk_eq : k = m := by omega
      subst hk_eq; exact h.2

private structure W70 where
  e0 : Int
  e1 : Int
  e2 : Int
  u0 : Int
  u1 : Int
  u2 : Int
  u3 : Int
  u4 : Int
  u5 : Int
  u6 : Int
  u7 : Int
  u8 : Int
  u9 : Int
  u10 : Int
  u11 : Int

private def w70 (i : Nat) : W70 :=
(if i < 1 then ⟨1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0⟩ else (if i < 2 then ⟨0, (-4), 4, 4, 4, 0, 0, 0, 2, 4, 0, 2, 0, 0, 1⟩ else ⟨(-2), 2, 0, 2, 2, 0, 0, 2, 1, 4, 1, 0, 1, 0, 3⟩))

private def w70Nonneg (w : W70) : Bool :=
  0 ≤ w.u0 && 0 ≤ w.u1 && 0 ≤ w.u2 && 0 ≤ w.u3 && 0 ≤ w.u4 && 0 ≤ w.u5 &&
  0 ≤ w.u6 && 0 ≤ w.u7 && 0 ≤ w.u8 && 0 ≤ w.u9 && 0 ≤ w.u10 && 0 ≤ w.u11

private def dot70 (w : W70) (gi tdF pF t5 a5 t6 a6 crit : Nat) : Int :=
  let td := tdF + t5 + t6
  let ac := pF + a5 + a6
  let in5 := t5 + a5
  let in6 := t6 + a6
  let is5N : Int := if gi == 0 && td == 5 then 1 else 0
  let c2R : Int := if gi != 0 && crit == 1 && ac >= 2 then 1 else 0
  let t6_R5 : Int := if gi == 1 then Int.ofNat t6 else 0
  let t5_R6 : Int := if gi == 2 then Int.ofNat t5 else 0
  let a5c : Int := if crit == 1 then Int.ofNat a5 else 0
  let a6c : Int := if crit == 1 then Int.ofNat a6 else 0
  let pm0 : Int := if gi == 0 then Int.ofNat pF else if crit == 0 then Int.ofNat pF else -(Int.ofNat pF)
  let h5 : Int := if gi == 0 then (if in5 == 0 then Int.ofNat pF else 0) else (if crit == 1 && in5 == 1 then -(Int.ofNat pF) else 0)
  let h6 : Int := if gi == 0 then (if in6 == 0 then Int.ofNat pF else 0) else (if crit == 1 && in6 == 1 then -(Int.ofNat pF) else 0)
  let h56 : Int := if gi == 0 then (if in5 == 0 && in6 == 0 then Int.ofNat pF else 0) else (if crit == 1 && in5 == 1 && in6 == 1 then -(Int.ofNat pF) else 0)
  let ntd : Int := if gi == 0 then Int.ofNat (2 * td) else 0
  let ntdF : Int := if gi == 0 then Int.ofNat (2 * tdF) else 0
  w.e0 * Int.ofNat tdF + w.e1 * Int.ofNat t5 + w.e2 * Int.ofNat t6 +
  w.u0 * is5N + w.u1 * c2R + w.u2 * t6_R5 + w.u3 * t5_R6 +
  w.u4 * (Int.ofNat a5 - 2 * a5c) + w.u5 * (Int.ofNat a6 - 2 * a6c) +
  w.u6 * pm0 + w.u7 * h5 + w.u8 * h6 + w.u9 * h56 + w.u10 * ntd + w.u11 * ntdF

private def rhs70 (w : W70) (dm mF m5 m6 : Nat) : Int :=
  let K := mF + m5 + m6
  let is5cap : Int := if dm == 0 then 1 else if dm == 1 then 2 else 7
  let c2cap : Int := if dm == 0 then 4 else if dm == 1 then 1 else 0
  w.e0 * Int.ofNat (3 * mF) + w.e1 * Int.ofNat (3 * m5 - 1) + w.e2 * Int.ofNat (3 * m6 - 1) +
  w.u0 * is5cap + w.u1 * c2cap + w.u2 * Int.ofNat (m6 - 1) + w.u3 * Int.ofNat (m5 - 1) +
  w.u10 * Int.ofNat (21 + 3 * (K - 2)) + w.u11 * Int.ofNat (21 + 3 * mF)

private def check70Group (w : W70) (gi dm : Nat) (mval : Int) : Bool :=
  allRange 6 fun tdF =>
  allRange 6 fun pF =>
    if (gi == 0 && tdF + pF != 5) || tdF + pF > 5 then true
    else
      allRange 2 fun t5 => allRange 2 fun a5 =>
        if (gi == 1 && (t5 != 1 || a5 != 0)) || t5 + a5 > 1 then true
        else
          allRange 2 fun t6 => allRange 2 fun a6 =>
            if (gi == 2 && (t6 != 1 || a6 != 0)) || t6 + a6 > 1 then true
            else
              let td := tdF + t5 + t6
              let ac := pF + a5 + a6
              if !(2 ≤ td && td ≤ 5 && td + ac ≤ 7 && 2 * td + ac ≤ 11) then true
              else if gi == 0 && 2 * td + 1 + ac > 11 then true
              else
                allRange 2 fun crit =>
                  if crit == 1 && !(td == 2 && ac ≤ 2) then true
                  else if crit == 1 && gi != 0 && ac >= 2 && dm == 2 then true
                  else decide (mval ≤ dot70 w gi tdF pF t5 a5 t6 a6 crit)

private def lookup70 (k : Nat) : Nat × Nat × Int × Int × Int :=
(if k < 546 then (if k < 263 then (if k < 238 then (if k < 217 then (if k < 209 then (if k < 197 then (if k == 189 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 197 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0))) else (if k < 213 then (if k == 209 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 214 then (if k == 213 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 214 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0))))) else (if k < 233 then (if k < 221 then (if k == 217 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 222 then (if k == 221 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 222 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0)))) else (if k < 234 then (if k == 233 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 237 then (if k == 234 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 237 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0)))))) else (if k < 247 then (if k < 241 then (if k < 239 then (if k == 238 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 239 then (0, 0, 5, (-1), 0) else (0, 0, 0, 0, 0))) else (if k < 242 then (if k == 241 then (1, 3, 14, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k < 246 then (if k == 242 then (1, 3, 14, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k == 246 then (1, 3, 14, (-8), (-8)) else (0, 0, 0, 0, 0))))) else (if k < 259 then (if k < 257 then (if k == 247 then (1, 3, 14, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k < 258 then (if k == 257 then (2, 6, 22, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k == 258 then (2, 6, 22, (-8), (-8)) else (0, 0, 0, 0, 0)))) else (if k < 261 then (if k == 259 then (2, 6, 22, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k < 262 then (if k == 261 then (1, 3, 14, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k == 262 then (2, 6, 22, (-8), (-8)) else (0, 0, 0, 0, 0))))))) else (if k < 513 then (if k < 282 then (if k < 267 then (if k < 266 then (if k == 263 then (2, 6, 22, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k == 266 then (1, 3, 14, (-8), (-8)) else (0, 0, 0, 0, 0))) else (if k < 271 then (if k == 267 then (1, 3, 14, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k < 281 then (if k == 271 then (1, 3, 14, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k == 281 then (2, 6, 22, (-8), (-8)) else (0, 0, 0, 0, 0))))) else (if k < 489 then (if k < 286 then (if k == 282 then (2, 6, 22, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k < 287 then (if k == 286 then (1, 3, 14, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k == 287 then (2, 6, 22, (-8), (-8)) else (0, 0, 0, 0, 0)))) else (if k < 497 then (if k == 489 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 509 then (if k == 497 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 509 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)))))) else (if k < 534 then (if k < 521 then (if k < 514 then (if k == 513 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 517 then (if k == 514 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 517 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)))) else (if k < 522 then (if k == 521 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 533 then (if k == 522 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 533 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0))))) else (if k < 539 then (if k < 537 then (if k == 534 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 538 then (if k == 537 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 538 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)))) else (if k < 541 then (if k == 539 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 542 then (if k == 541 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 542 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)))))))) else (if k < 822 then (if k < 581 then (if k < 561 then (if k < 557 then (if k < 547 then (if k == 546 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 547 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0))) else (if k < 558 then (if k == 557 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 559 then (if k == 558 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 559 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0))))) else (if k < 566 then (if k < 562 then (if k == 561 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 563 then (if k == 562 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 563 then (0, 1, 5, (-1), 0) else (0, 0, 0, 0, 0)))) else (if k < 567 then (if k == 566 then (1, 4, 14, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k < 571 then (if k == 567 then (1, 4, 14, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k == 571 then (1, 4, 14, (-8), (-8)) else (0, 0, 0, 0, 0)))))) else (if k < 797 then (if k < 586 then (if k < 582 then (if k == 581 then (2, 7, 22, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k == 582 then (2, 7, 22, (-8), (-8)) else (0, 0, 0, 0, 0))) else (if k < 587 then (if k == 586 then (1, 4, 14, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k < 789 then (if k == 587 then (2, 7, 22, (-8), (-8)) else (0, 0, 0, 0, 0)) else (if k == 789 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0))))) else (if k < 814 then (if k < 809 then (if k == 797 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 813 then (if k == 809 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 813 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)))) else (if k < 817 then (if k == 814 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 821 then (if k == 817 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 821 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0))))))) else (if k < 858 then (if k < 839 then (if k < 834 then (if k < 833 then (if k == 822 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 833 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0))) else (if k < 837 then (if k == 834 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 838 then (if k == 837 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 838 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0))))) else (if k < 846 then (if k < 841 then (if k == 839 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 842 then (if k == 841 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 842 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)))) else (if k < 847 then (if k == 846 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 857 then (if k == 847 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 857 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)))))) else (if k < 867 then (if k < 862 then (if k < 859 then (if k == 858 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 861 then (if k == 859 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 861 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)))) else (if k < 863 then (if k == 862 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 866 then (if k == 863 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k == 866 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0))))) else (if k < 882 then (if k < 871 then (if k == 867 then (0, 2, 5, (-1), 0) else (0, 0, 0, 0, 0)) else (if k < 881 then (if k == 871 then (1, 5, 14, (-8), (-6)) else (0, 0, 0, 0, 0)) else (if k == 881 then (2, 8, 22, (-6), (-8)) else (0, 0, 0, 0, 0)))) else (if k < 886 then (if k == 882 then (2, 8, 22, (-6), (-8)) else (0, 0, 0, 0, 0)) else (if k < 887 then (if k == 886 then (2, 8, 22, (-6), (-8)) else (0, 0, 0, 0, 0)) else (if k == 887 then (2, 8, 22, (-6), (-8)) else (0, 0, 0, 0, 0)))))))))

private def udm70 (i : Nat) : Nat × Nat × Int × Int × Int :=
(if i < 4 then (if i < 2 then (if i < 1 then (0, 0, 5, (-1), 0) else (0, 1, 5, (-1), 0)) else (if i < 3 then (0, 2, 5, (-1), 0) else (1, 0, 14, (-8), (-8)))) else (if i < 6 then (if i < 5 then (1, 1, 14, (-8), (-8)) else (1, 2, 14, (-8), (-6))) else (if i < 7 then (2, 0, 22, (-8), (-8)) else (if i < 8 then (2, 1, 22, (-8), (-8)) else (2, 2, 22, (-6), (-8))))))

private def check70MinItem (i : Nat) : Bool :=
  let (wi, dm, m0, m1, m2) := udm70 i
  check70Group (w70 wi) 0 dm m0 && check70Group (w70 wi) 1 dm m1 && check70Group (w70 wi) 2 dm m2

private theorem ok_w70_nonneg : allRange 3 (fun i => w70Nonneg (w70 i)) = true := by decide
private theorem ok_mins70 : allRange 9 check70MinItem = true := by decide
private def check70Case (dm mF m5 m6 : Nat) : Bool :=
  let K := mF + m5 + m6
  if !(13 ≤ K && K ≤ 15) then true
  else if (if mF > 10 then 1 else 0) + (if m5 > 2 then 1 else 0) + (if m6 > 2 then 1 else 0) > 1 then true
  else
    let k := ((dm * 12 + mF) * 5 + m5) * 5 + m6
    let (wi, ui, m0, m1, m2) := lookup70 k
    decide (wi < 3 && ui < 9 && udm70 ui == (wi, dm, m0, m1, m2) &&
            rhs70 (w70 wi) dm mF m5 m6 < 7 * m0 + 2 * m1 + 2 * m2)

private theorem ok_cases70 :
    allRange 3 (fun dm => allRange 12 (fun mF => allRange 4 (fun m5' => allRange 4 (fun m6' =>
      check70Case dm mF (m5' + 1) (m6' + 1))))) = true := by decide

end E19Farkas70

namespace E19Farkas60
private def allRange : Nat → (Nat → Bool) → Bool | 0, _ => true | n + 1, f => allRange n f && f n
private structure W60 where
  e0 : Int
  e1 : Int
  e2 : Int
  e3 : Int
  e4 : Int
  u0 : Int
  u1 : Int
  u2 : Int
  u3 : Int
  u4 : Int
  u5 : Int
  u6 : Int
  u7 : Int
  u8 : Int
  u9 : Int
  u10 : Int
private def W60.zero : W60 := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
private def W60.nonneg (w : W60) : Bool := decide (0 ≤ w.u0) && decide (0 ≤ w.u1) && decide (0 ≤ w.u2) && decide (0 ≤ w.u3) && decide (0 ≤ w.u4) && decide (0 ≤ w.u5) && decide (0 ≤ w.u6) && decide (0 ≤ w.u7) && decide (0 ≤ w.u8) && decide (0 ≤ w.u9) && decide (0 ≤ w.u10)
private def getW60 (i : Nat) : W60 :=
  (if i<17 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then ⟨0,0,0,0,2,0,0,2,0,0,2,0,0,0,1,0⟩ else
  ⟨0,(-2),(-2),0,(-2),0,0,0,0,0,1,0,0,0,0,0⟩) else (if i<3 then ⟨(-4),(-4),(-4),0,0,0,0,0,0,0,6,0,0,0,3,2⟩ else
  ⟨0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0⟩)) else (if i<6 then (if i<5 then ⟨(-1),4,(-4),3,3,0,6,0,0,0,3,0,0,0,0,2⟩ else
  ⟨(-2),5,0,1,(-2),0,0,0,4,0,3,0,0,1,3,0⟩) else (if i<7 then ⟨(-16),64,(-16),0,0,0,12,0,18,6,24,0,0,6,12,11⟩ else
  ⟨(-1),2,(-4),(-3),3,0,0,0,0,0,3,0,0,0,0,2⟩))) else (if i<12 then (if i<10 then (if i<9 then ⟨(-4),16,(-4),(-6),(-12),6,0,0,6,3,0,3,0,3,0,2⟩ else
  ⟨0,(-2),4,2,(-2),0,0,0,0,0,2,0,0,0,0,1⟩) else (if i<11 then ⟨(-1),(-4),2,3,3,0,0,6,0,0,3,0,0,0,0,2⟩ else
  ⟨(-16),(-16),64,0,0,0,0,12,6,18,24,0,0,6,12,11⟩)) else (if i<14 then (if i<13 then ⟨(-1),(-4),10,3,(-3),0,0,0,0,0,3,0,0,0,0,2⟩ else
  ⟨(-4),(-4),16,(-12),(-6),6,0,0,3,6,0,0,3,3,0,2⟩) else (if i<15 then ⟨(-4),16,16,0,0,0,0,0,12,12,12,0,0,6,11,0⟩ else
  (if i<16 then ⟨(-4),16,22,0,(-6),6,0,0,6,0,6,0,0,6,0,5⟩ else ⟨(-4),22,2,(-6),0,6,0,0,0,6,6,0,0,6,0,5⟩))))) else
  (if i<25 then (if i<21 then (if i<19 then (if i<18 then ⟨(-4),16,16,(-4),(-4),2,0,0,4,4,4,0,0,4,0,5⟩ else
  ⟨(-6),24,(-4),0,(-2),0,0,0,14,2,16,2,0,2,10,3⟩) else (if i<20 then ⟨(-3),12,(-4),1,1,4,6,0,2,0,5,0,0,2,3,0⟩ else
  ⟨(-3),16,(-4),(-3),1,8,6,0,0,4,5,0,0,4,2,0⟩)) else (if i<23 then (if i<22 then ⟨(-5),20,(-8),(-9),(-9),6,6,0,6,6,3,0,0,6,0,4⟩ else
  ⟨(-14),(-14),56,(-70),(-20),0,0,0,20,68,20,0,2,20,11,17⟩) else (if i<24 then ⟨(-3),(-4),16,1,(-3),8,0,6,4,0,5,0,0,4,2,0⟩ else
  ⟨(-3),(-4),2,1,1,4,0,6,0,2,5,0,0,2,3,0⟩))) else (if i<29 then (if i<27 then (if i<26 then ⟨(-5),(-8),20,(-9),(-9),6,0,6,6,6,3,0,0,6,0,4⟩ else
  ⟨(-4),(-4),(-4),0,0,0,0,0,0,0,12,0,0,0,7,0⟩) else (if i<28 then ⟨(-4),(-4),(-4),0,0,4,0,0,0,0,5,0,0,1,3,0⟩ else
  ⟨(-16),(-20),(-30),0,(-20),30,14,4,10,0,14,0,0,10,5,0⟩)) else (if i<31 then (if i<30 then ⟨(-4),(-4),(-10),0,(-6),10,6,0,3,0,3,0,0,3,0,0⟩ else
  ⟨(-16),(-30),(-20),(-20),0,30,4,14,0,10,14,0,0,10,5,0⟩) else (if i<32 then ⟨(-16),(-17),(-17),(-26),(-26),30,1,1,13,13,11,0,0,13,5,0⟩ else
  (if i<33 then ⟨(-4),(-4),(-5),(-8),(-6),10,1,0,3,4,2,0,1,3,0,0⟩ else ⟨(-4),(-10),(-4),(-6),0,10,0,6,0,3,3,0,3,0,0,0⟩))))))
private def dot60N (w : W60) (n10 n01 tdF t5 a5 t6 a6 : Nat) : Int :=
  let pF := 5 - tdF; let td := tdF + t5 + t6; let in5 := t5 + a5; let in6 := t6 + a6
  let is5 : Nat := if td == 5 then 1 else 0
  let pn5 : Nat := if in5 == 0 then pF else 0
  let pn6 : Nat := if in6 == 0 then pF else 0
  let ov : Nat := if in5 == 0 && in6 == 0 then pF else if in5 == 0 && in6 == 1 then pF - n10 else if in5 == 1 && in6 == 0 then pF - n01 else 0
  w.e0 * tdF + w.e1 * t5 + w.e2 * t6 + w.u0 * is5 + w.u3 * a5 + w.u4 * a6 + w.u5 * pF + w.u6 * pn5 + w.u7 * pn6 + w.u8 * ov + w.u9 * (2 * tdF) + w.u10 * (2 * td)
private def dot60R (w : W60) (kind tdF pF t5 a5 t6 a6 : Nat) (crit : Bool) : Int :=
  let in5 := t5 + a5; let in6 := t6 + a6
  let r10 : Nat := if crit && in5 == 1 && in6 == 0 && decide (1 ≤ pF) then 1 else 0
  let r01 : Nat := if crit && in5 == 0 && in6 == 1 && decide (1 ≤ pF) then 1 else 0
  let pFc : Int := if crit then pF else 0
  let pR5 : Int := if crit && in5 == 1 then pF else 0
  let pR6 : Int := if crit && in6 == 1 then pF else 0
  let pR11 : Int := if crit && in5 == 1 && in6 == 1 then pF else 0
  let a5c : Int := if crit then a5 else 0
  let a6c : Int := if crit then a6 else 0
  w.e0 * tdF + w.e1 * t5 + w.e2 * t6 + w.e3 * r10 + w.e4 * r01 +
  w.u1 * (if kind == 1 then (t6 : Int) else 0) + w.u2 * (if kind == 2 then (t5 : Int) else 0) +
  w.u3 * ((a5 : Int) - 2 * a5c) + w.u4 * ((a6 : Int) - 2 * a6c) -
  w.u5 * pFc - w.u6 * pR5 - w.u7 * pR6 - w.u8 * pR11
private def rhs60 (w : W60) (n10 n01 mF m5 m6 : Nat) (d1 : Bool) : Int :=
  w.e0 * (3 * mF) + w.e1 * ((3 * m5 : Int) - 1) + w.e2 * ((3 * m6 : Int) - 1) + w.e3 * n10 + w.e4 * n01 +
  w.u0 * (if d1 then 2 else 6) + w.u1 * ((m6 : Int) - 1) + w.u2 * ((m5 : Int) - 1) +
  w.u9 * (15 + 3 * mF) + w.u10 * (9 + 3 * (mF + m5 + m6))
private def check60N (w : W60) (n10 n01 : Nat) (cN : Int) : Bool :=
  allRange 6 fun tdF => let pF := 5 - tdF; allRange 2 fun t5 => allRange 2 fun a5 =>
    if t5 + a5 > 1 then true else allRange 2 fun t6 => allRange 2 fun a6 =>
      if t6 + a6 > 1 then true else let td := tdF + t5 + t6; let ac := pF + a5 + a6
      if !(2 ≤ td && td ≤ 5 && td + ac ≤ 7 && 2 * td + 1 + ac ≤ 11) then true else
      decide (cN ≤ dot60N w n10 n01 tdF t5 a5 t6 a6)
private def check60R (w : W60) (kind : Nat) (d1 : Bool) (cR : Int) : Bool :=
  allRange 6 fun tdF => allRange 6 fun pF => allRange 2 fun t5 => allRange 2 fun a5 =>
    if t5 + a5 > 1 || (kind == 1 && (t5 != 1 || a5 != 0)) then true else
    allRange 2 fun t6 => allRange 2 fun a6 =>
      if t6 + a6 > 1 || (kind == 2 && (t6 != 1 || a6 != 0)) then true else
      let td := tdF + t5 + t6; let ac := pF + a5 + a6
      if !(2 ≤ td && td ≤ 5 && td + ac ≤ 7 && 2 * td + ac ≤ 11) then true else
      decide (cR ≤ dot60R w kind tdF pF t5 a5 t6 a6 false) &&
      (if !(td == 2 && ac ≤ 2) || ((kind == 1 || kind == 2) && 2 ≤ ac && !d1) then true
       else decide (cR ≤ dot60R w kind tdF pF t5 a5 t6 a6 true))
private def getN60 (i : Nat) : Nat × Nat × Nat × Int :=
  (if i<87 then (if i<43 then (if i<21 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then (0,0,0,10) else (0,0,1,10)) else
  (if i<3 then (0,0,2,10) else (if i<4 then (0,0,3,10) else (0,0,4,10)))) else (if i<7 then (if i<6 then (0,0,5,10) else (0,1,0,10)) else
  (if i<8 then (0,1,1,10) else (if i<9 then (0,1,2,10) else (0,1,3,10))))) else (if i<15 then (if i<12 then (if i<11 then (0,1,4,10) else
  (0,2,0,10)) else (if i<13 then (0,2,1,10) else (if i<14 then (0,2,2,10) else (0,2,3,10)))) else (if i<18 then (if i<16 then (0,3,0,10) else
  (if i<17 then (0,3,1,10) else (0,3,2,10))) else (if i<19 then (0,4,0,10) else (if i<20 then (0,4,1,10) else (0,5,0,10)))))) else
  (if i<32 then (if i<26 then (if i<23 then (if i<22 then (1,0,0,0) else (1,0,1,0)) else (if i<24 then (1,0,2,0) else (if i<25 then (1,0,3,0) else
  (1,0,4,0)))) else (if i<29 then (if i<27 then (1,0,5,0) else (if i<28 then (1,1,0,0) else (1,1,1,0))) else (if i<30 then (1,1,2,0) else
  (if i<31 then (1,1,3,0) else (1,1,4,0))))) else (if i<37 then (if i<34 then (if i<33 then (1,2,0,0) else (1,2,1,0)) else (if i<35 then (1,2,2,0) else
  (if i<36 then (1,2,3,0) else (1,3,0,0)))) else (if i<40 then (if i<38 then (1,3,1,0) else (if i<39 then (1,3,2,0) else (1,4,0,0))) else
  (if i<41 then (1,4,1,0) else (if i<42 then (1,5,0,0) else (2,0,0,30))))))) else
  (if i<65 then (if i<54 then (if i<48 then (if i<45 then (if i<44 then (2,0,1,30) else (2,0,2,30)) else (if i<46 then (2,0,3,30) else
  (if i<47 then (2,0,4,30) else (2,0,5,30)))) else (if i<51 then (if i<49 then (2,1,0,30) else (if i<50 then (2,1,1,30) else (2,1,2,30))) else
  (if i<52 then (2,1,3,30) else (if i<53 then (2,1,4,30) else (2,2,0,30))))) else (if i<59 then (if i<56 then (if i<55 then (2,2,1,30) else
  (2,2,2,30)) else (if i<57 then (2,2,3,30) else (if i<58 then (2,3,0,30) else (2,3,1,30)))) else (if i<62 then (if i<60 then (2,3,2,30) else
  (if i<61 then (2,4,0,30) else (2,4,1,30))) else (if i<63 then (2,5,0,30) else (if i<64 then (3,0,4,0) else (3,0,5,0)))))) else
  (if i<76 then (if i<70 then (if i<67 then (if i<66 then (3,1,4,0) else (4,0,0,15)) else (if i<68 then (4,0,1,15) else (if i<69 then (4,1,0,15) else
  (5,0,2,20)))) else (if i<73 then (if i<71 then (5,0,3,20) else (if i<72 then (6,1,1,150) else (6,1,2,150))) else (if i<74 then (6,1,3,150) else
  (if i<75 then (7,2,0,15) else (7,2,1,15))))) else (if i<81 then (if i<78 then (if i<77 then (7,2,2,15) else (7,3,0,15)) else
  (if i<79 then (7,3,1,15) else (if i<80 then (7,3,2,15) else (7,4,0,15)))) else (if i<84 then (if i<82 then (7,4,1,15) else
  (if i<83 then (7,5,0,15) else (8,0,2,6))) else (if i<85 then (8,1,2,6) else (if i<86 then (8,1,3,6) else (8,2,1,6)))))))) else
  (if i<130 then (if i<108 then (if i<97 then (if i<92 then (if i<89 then (if i<88 then (8,2,2,6) else (8,2,3,6)) else (if i<90 then (8,3,1,6) else
  (if i<91 then (8,3,2,6) else (8,4,1,6)))) else (if i<94 then (if i<93 then (9,0,1,10) else (9,0,2,10)) else (if i<95 then (9,0,3,10) else
  (if i<96 then (9,1,1,10) else (9,1,2,10))))) else (if i<102 then (if i<99 then (if i<98 then (9,1,3,10) else (9,2,1,10)) else
  (if i<100 then (9,2,2,10) else (if i<101 then (9,2,3,10) else (9,3,2,10)))) else (if i<105 then (if i<103 then (10,0,0,15) else
  (if i<104 then (10,0,1,15) else (10,1,0,15))) else (if i<106 then (11,1,1,150) else (if i<107 then (11,2,0,150) else (11,2,1,150)))))) else
  (if i<119 then (if i<113 then (if i<110 then (if i<109 then (11,3,0,150) else (11,3,1,150)) else (if i<111 then (11,4,0,150) else
  (if i<112 then (11,4,1,150) else (11,5,0,150)))) else (if i<116 then (if i<114 then (12,0,2,15) else (if i<115 then (12,1,2,15) else
  (12,1,3,15))) else (if i<117 then (12,2,3,15) else (if i<118 then (13,1,2,6) else (13,2,0,6))))) else
  (if i<124 then (if i<121 then (if i<120 then (13,2,1,6) else (13,2,2,6)) else (if i<122 then (13,2,3,6) else (if i<123 then (13,3,0,6) else
  (13,3,1,6)))) else (if i<127 then (if i<125 then (13,3,2,6) else (if i<126 then (13,4,0,6) else (13,4,1,6))) else (if i<128 then (13,5,0,6) else
  (if i<129 then (14,2,2,90) else (14,3,2,84))))))) else (if i<152 then (if i<141 then (if i<135 then (if i<132 then (if i<131 then (15,0,1,36) else
  (15,0,2,36)) else (if i<133 then (16,1,0,36) else (if i<134 then (16,2,0,36) else (17,1,1,32)))) else (if i<138 then (if i<136 then (18,1,2,100) else
  (if i<137 then (18,1,3,100) else (19,0,1,19))) else (if i<139 then (20,1,0,13) else (if i<140 then (21,1,1,21) else (22,3,1,210))))) else
  (if i<146 then (if i<143 then (if i<142 then (23,0,1,13) else (24,1,0,19)) else (if i<144 then (25,1,1,21) else (if i<145 then (26,0,1,50) else
  (26,0,2,50)))) else (if i<149 then (if i<147 then (26,0,3,50) else (if i<148 then (26,1,1,50) else (26,1,2,50))) else (if i<150 then (26,1,3,50) else
  (if i<151 then (26,2,1,50) else (26,2,2,50)))))) else (if i<163 then (if i<157 then (if i<154 then (if i<153 then (26,2,3,50) else (26,3,1,50)) else
  (if i<155 then (26,3,2,50) else (if i<156 then (26,4,1,50) else (27,0,0,14)))) else (if i<160 then (if i<158 then (28,0,1,0) else
  (if i<159 then (28,0,3,(-10)) else (28,1,3,(-10)))) else (if i<161 then (29,0,2,(-10)) else (if i<162 then (30,1,0,0) else (30,3,0,(-10)))))) else
  (if i<168 then (if i<165 then (if i<164 then (30,3,1,(-10)) else (30,4,0,(-10))) else (if i<166 then (30,4,1,(-10)) else
  (if i<167 then (30,5,0,(-10)) else (31,1,1,0)))) else (if i<171 then (if i<169 then (31,2,2,(-13)) else (if i<170 then (31,2,3,(-13)) else
  (31,3,2,(-13)))) else (if i<172 then (32,1,2,(-10)) else (if i<173 then (33,2,0,(-10)) else (33,2,1,(-10))))))))))
private def getR60 (i : Nat) : Nat × Bool × Int × Int × Int :=
  (if i<21 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then (0,false,(-4),(-2),0) else (0,true,(-4),(-4),(-2))) else
  (if i<3 then (1,false,(-6),(-5),(-5)) else (if i<4 then (1,true,(-6),(-6),(-6)) else (2,false,(-20),(-20),(-20))))) else
  (if i<7 then (if i<6 then (2,true,(-20),(-20),(-20)) else (3,false,(-1),0,(-1))) else (if i<8 then (3,true,(-1),0,(-1)) else
  (if i<9 then (4,true,(-8),0,(-8)) else (5,false,(-10),(-3),(-8)))))) else (if i<15 then (if i<12 then (if i<11 then (5,true,(-10),(-3),(-10)) else
  (6,true,(-80),0,(-80))) else (if i<13 then (7,false,(-8),(-5),(-8)) else (if i<14 then (7,true,(-8),(-8),(-8)) else (8,false,(-23),0,(-20))))) else
  (if i<18 then (if i<16 then (8,true,(-23),0,(-20)) else (if i<17 then (9,false,(-4),(-2),0) else (9,true,(-4),(-4),(-2)))) else
  (if i<19 then (10,true,(-8),(-8),(-2)) else (if i<20 then (11,true,(-80),(-80),0) else (12,true,(-8),(-8),0)))))) else
  (if i<32 then (if i<26 then (if i<23 then (if i<22 then (13,false,(-23),(-20),0) else (13,true,(-23),(-20),0)) else
  (if i<24 then (14,false,(-32),0,0) else (if i<25 then (15,true,(-20),0,0) else (16,true,(-20),0,(-14))))) else
  (if i<29 then (if i<27 then (17,true,(-20),0,0) else (if i<28 then (18,false,(-44),0,(-28)) else (19,true,(-16),0,(-16)))) else
  (if i<30 then (20,true,(-16),0,(-16)) else (if i<31 then (21,true,(-28),0,(-28)) else (22,false,(-138),(-118),0))))) else
  (if i<37 then (if i<34 then (if i<33 then (23,true,(-16),(-16),0) else (24,true,(-16),(-16),(-10))) else (if i<35 then (25,true,(-28),(-28),0) else
  (if i<36 then (26,false,(-32),(-20),(-20)) else (27,true,(-20),(-20),(-20))))) else (if i<40 then (if i<38 then (28,true,(-98),(-84),(-94)) else
  (if i<39 then (29,true,(-26),(-20),(-26)) else (30,true,(-98),(-94),(-84)))) else (if i<41 then (31,true,(-82),(-81),(-81)) else
  (if i<42 then (32,true,(-21),(-20),(-21)) else (33,true,(-26),(-26),(-20))))))))
private def getLut60 (i : Nat) : Nat × Nat :=
  (if i<630 then (if i<315 then (if i<157 then (if i<78 then (if i<39 then (if i<19 then (if i<9 then (if i<4 then (if i<2 then (if i<1 then (0,0) else
  (1,0)) else (if i<3 then (2,0) else (3,0))) else (if i<6 then (if i<5 then (4,0) else (5,0)) else (if i<7 then (6,0) else (if i<8 then (7,0) else
  (8,0))))) else (if i<14 then (if i<11 then (if i<10 then (9,0) else (10,0)) else (if i<12 then (11,0) else (if i<13 then (12,0) else (13,0)))) else
  (if i<16 then (if i<15 then (14,0) else (15,0)) else (if i<17 then (16,0) else (if i<18 then (17,0) else (18,0)))))) else
  (if i<29 then (if i<24 then (if i<21 then (if i<20 then (19,0) else (20,0)) else (if i<22 then (0,1) else (if i<23 then (1,1) else (2,1)))) else
  (if i<26 then (if i<25 then (24,3) else (25,3)) else (if i<27 then (26,3) else (if i<28 then (6,1) else (7,1))))) else
  (if i<34 then (if i<31 then (if i<30 then (8,1) else (30,3)) else (if i<32 then (31,3) else (if i<33 then (11,1) else (12,1)))) else
  (if i<36 then (if i<35 then (13,1) else (35,3)) else (if i<37 then (15,1) else (if i<38 then (16,1) else (17,1))))))) else
  (if i<58 then (if i<48 then (if i<43 then (if i<41 then (if i<40 then (18,1) else (19,1)) else (if i<42 then (20,1) else (0,0))) else
  (if i<45 then (if i<44 then (1,0) else (2,0)) else (if i<46 then (3,0) else (if i<47 then (4,0) else (26,2))))) else
  (if i<53 then (if i<50 then (if i<49 then (6,0) else (7,0)) else (if i<51 then (8,0) else (if i<52 then (9,0) else (10,0)))) else
  (if i<55 then (if i<54 then (11,0) else (12,0)) else (if i<56 then (13,0) else (if i<57 then (14,0) else (15,0)))))) else
  (if i<68 then (if i<63 then (if i<60 then (if i<59 then (16,0) else (17,0)) else (if i<61 then (18,0) else (if i<62 then (19,0) else (20,0)))) else
  (if i<65 then (if i<64 then (0,1) else (22,3)) else (if i<66 then (23,3) else (if i<67 then (24,3) else (25,3))))) else
  (if i<73 then (if i<70 then (if i<69 then (26,3) else (6,1)) else (if i<71 then (28,3) else (if i<72 then (29,3) else (30,3)))) else
  (if i<75 then (if i<74 then (31,3) else (11,1)) else (if i<76 then (33,3) else (if i<77 then (34,3) else (35,3)))))))) else
  (if i<117 then (if i<97 then (if i<87 then (if i<82 then (if i<80 then (if i<79 then (15,1) else (37,3)) else (if i<81 then (38,3) else (18,1))) else
  (if i<84 then (if i<83 then (40,3) else (20,1)) else (if i<85 then (0,0) else (if i<86 then (1,0) else (2,0))))) else
  (if i<92 then (if i<89 then (if i<88 then (3,0) else (4,0)) else (if i<90 then (5,0) else (if i<91 then (6,0) else (7,0)))) else
  (if i<94 then (if i<93 then (8,0) else (9,0)) else (if i<95 then (10,0) else (if i<96 then (11,0) else (12,0)))))) else
  (if i<107 then (if i<102 then (if i<99 then (if i<98 then (13,0) else (14,0)) else (if i<100 then (15,0) else (if i<101 then (16,0) else
  (17,0)))) else (if i<104 then (if i<103 then (18,0) else (19,0)) else (if i<105 then (20,0) else (if i<106 then (0,1) else (1,1))))) else
  (if i<112 then (if i<109 then (if i<108 then (2,1) else (24,3)) else (if i<110 then (25,3) else (if i<111 then (26,3) else (6,1)))) else
  (if i<114 then (if i<113 then (7,1) else (8,1)) else (if i<115 then (30,3) else (if i<116 then (31,3) else (11,1))))))) else
  (if i<137 then (if i<127 then (if i<122 then (if i<119 then (if i<118 then (12,1) else (13,1)) else (if i<120 then (35,3) else
  (if i<121 then (15,1) else (16,1)))) else (if i<124 then (if i<123 then (17,1) else (18,1)) else (if i<125 then (19,1) else
  (if i<126 then (20,1) else (0,0))))) else (if i<132 then (if i<129 then (if i<128 then (1,0) else (2,0)) else (if i<130 then (3,0) else
  (if i<131 then (4,0) else (5,0)))) else (if i<134 then (if i<133 then (6,0) else (7,0)) else (if i<135 then (8,0) else (if i<136 then (9,0) else
  (10,0)))))) else (if i<147 then (if i<142 then (if i<139 then (if i<138 then (11,0) else (12,0)) else (if i<140 then (13,0) else
  (if i<141 then (14,0) else (15,0)))) else (if i<144 then (if i<143 then (16,0) else (17,0)) else (if i<145 then (18,0) else
  (if i<146 then (19,0) else (20,0))))) else (if i<152 then (if i<149 then (if i<148 then (0,1) else (1,1)) else (if i<150 then (44,5) else
  (if i<151 then (24,3) else (25,3)))) else (if i<154 then (if i<153 then (26,3) else (6,1)) else (if i<155 then (7,1) else (if i<156 then (50,5) else
  (30,3))))))))) else (if i<236 then (if i<196 then (if i<176 then (if i<166 then (if i<161 then (if i<159 then (if i<158 then (31,3) else (11,1)) else
  (if i<160 then (12,1) else (55,5))) else (if i<163 then (if i<162 then (35,3) else (15,1)) else (if i<164 then (16,1) else (if i<165 then (59,5) else
  (18,1))))) else (if i<171 then (if i<168 then (if i<167 then (19,1) else (20,1)) else (if i<169 then (0,0) else (if i<170 then (1,0) else
  (2,0)))) else (if i<173 then (if i<172 then (3,0) else (4,0)) else (if i<174 then (5,0) else (if i<175 then (6,0) else (7,0)))))) else
  (if i<186 then (if i<181 then (if i<178 then (if i<177 then (8,0) else (9,0)) else (if i<179 then (10,0) else (if i<180 then (11,0) else
  (12,0)))) else (if i<183 then (if i<182 then (13,0) else (14,0)) else (if i<184 then (15,0) else (if i<185 then (16,0) else (17,0))))) else
  (if i<191 then (if i<188 then (if i<187 then (18,0) else (19,0)) else (if i<189 then (20,0) else (if i<190 then (0,1) else (1,1)))) else
  (if i<193 then (if i<192 then (23,3) else (24,3)) else (if i<194 then (25,3) else (if i<195 then (26,3) else (6,1))))))) else
  (if i<216 then (if i<206 then (if i<201 then (if i<198 then (if i<197 then (7,1) else (29,3)) else (if i<199 then (30,3) else
  (if i<200 then (31,3) else (11,1)))) else (if i<203 then (if i<202 then (12,1) else (34,3)) else (if i<204 then (35,3) else
  (if i<205 then (15,1) else (16,1))))) else (if i<211 then (if i<208 then (if i<207 then (38,3) else (18,1)) else (if i<209 then (19,1) else
  (if i<210 then (20,1) else (0,0)))) else (if i<213 then (if i<212 then (1,0) else (2,0)) else (if i<214 then (3,0) else (if i<215 then (4,0) else
  (26,2)))))) else (if i<226 then (if i<221 then (if i<218 then (if i<217 then (6,0) else (7,0)) else (if i<219 then (8,0) else
  (if i<220 then (9,0) else (10,0)))) else (if i<223 then (if i<222 then (11,0) else (12,0)) else (if i<224 then (13,0) else (if i<225 then (14,0) else
  (15,0))))) else (if i<231 then (if i<228 then (if i<227 then (16,0) else (17,0)) else (if i<229 then (18,0) else (if i<230 then (19,0) else
  (20,0)))) else (if i<233 then (if i<232 then (0,1) else (43,5)) else (if i<234 then (44,5) else (if i<235 then (24,3) else (25,3)))))))) else
  (if i<275 then (if i<255 then (if i<245 then (if i<240 then (if i<238 then (if i<237 then (26,3) else (6,1)) else (if i<239 then (49,5) else
  (50,5))) else (if i<242 then (if i<241 then (30,3) else (31,3)) else (if i<243 then (11,1) else (if i<244 then (54,5) else (55,5))))) else
  (if i<250 then (if i<247 then (if i<246 then (35,3) else (15,1)) else (if i<248 then (58,5) else (if i<249 then (59,5) else (18,1)))) else
  (if i<252 then (if i<251 then (61,5) else (20,1)) else (if i<253 then (0,0) else (if i<254 then (1,0) else (2,0)))))) else
  (if i<265 then (if i<260 then (if i<257 then (if i<256 then (3,0) else (25,2)) else (if i<258 then (26,2) else (if i<259 then (6,0) else
  (7,0)))) else (if i<262 then (if i<261 then (8,0) else (9,0)) else (if i<263 then (31,2) else (if i<264 then (11,0) else (12,0))))) else
  (if i<270 then (if i<267 then (if i<266 then (13,0) else (14,0)) else (if i<268 then (15,0) else (if i<269 then (16,0) else (17,0)))) else
  (if i<272 then (if i<271 then (18,0) else (19,0)) else (if i<273 then (20,0) else (if i<274 then (42,5) else (43,5))))))) else
  (if i<295 then (if i<285 then (if i<280 then (if i<277 then (if i<276 then (44,5) else (24,3)) else (if i<278 then (25,3) else
  (if i<279 then (26,3) else (48,5)))) else (if i<282 then (if i<281 then (49,5) else (50,5)) else (if i<283 then (30,3) else
  (if i<284 then (31,3) else (53,5))))) else (if i<290 then (if i<287 then (if i<286 then (54,5) else (55,5)) else (if i<288 then (35,3) else
  (if i<289 then (57,5) else (58,5)))) else (if i<292 then (if i<291 then (59,5) else (60,5)) else (if i<293 then (61,5) else
  (if i<294 then (62,5) else (0,0)))))) else (if i<305 then (if i<300 then (if i<297 then (if i<296 then (1,0) else (2,0)) else
  (if i<298 then (3,0) else (if i<299 then (25,2) else (26,2)))) else (if i<302 then (if i<301 then (6,0) else (7,0)) else (if i<303 then (8,0) else
  (if i<304 then (9,0) else (31,2))))) else (if i<310 then (if i<307 then (if i<306 then (11,0) else (12,0)) else (if i<308 then (13,0) else
  (if i<309 then (14,0) else (15,0)))) else (if i<312 then (if i<311 then (16,0) else (17,0)) else (if i<313 then (18,0) else
  (if i<314 then (19,0) else (20,0)))))))))) else
  (if i<472 then (if i<393 then (if i<354 then (if i<334 then (if i<324 then (if i<319 then (if i<317 then (if i<316 then (21,3) else (22,3)) else
  (if i<318 then (23,3) else (24,3))) else (if i<321 then (if i<320 then (25,3) else (26,3)) else (if i<322 then (27,3) else (if i<323 then (28,3) else
  (29,3))))) else (if i<329 then (if i<326 then (if i<325 then (30,3) else (31,3)) else (if i<327 then (32,3) else (if i<328 then (33,3) else
  (34,3)))) else (if i<331 then (if i<330 then (35,3) else (36,3)) else (if i<332 then (37,3) else (if i<333 then (38,3) else (39,3)))))) else
  (if i<344 then (if i<339 then (if i<336 then (if i<335 then (40,3) else (41,3)) else (if i<337 then (0,0) else (if i<338 then (1,0) else
  (2,0)))) else (if i<341 then (if i<340 then (3,0) else (4,0)) else (if i<342 then (26,2) else (if i<343 then (6,0) else (7,0))))) else
  (if i<349 then (if i<346 then (if i<345 then (8,0) else (9,0)) else (if i<347 then (10,0) else (if i<348 then (11,0) else (12,0)))) else
  (if i<351 then (if i<350 then (13,0) else (14,0)) else (if i<352 then (15,0) else (if i<353 then (16,0) else (17,0))))))) else
  (if i<373 then (if i<363 then (if i<358 then (if i<356 then (if i<355 then (18,0) else (19,0)) else (if i<357 then (20,0) else (0,1))) else
  (if i<360 then (if i<359 then (43,5) else (44,5)) else (if i<361 then (45,5) else (if i<362 then (46,5) else (47,5))))) else
  (if i<368 then (if i<365 then (if i<364 then (6,1) else (49,5)) else (if i<366 then (50,5) else (if i<367 then (51,5) else (52,5)))) else
  (if i<370 then (if i<369 then (11,1) else (54,5)) else (if i<371 then (55,5) else (if i<372 then (56,5) else (15,1)))))) else
  (if i<383 then (if i<378 then (if i<375 then (if i<374 then (58,5) else (59,5)) else (if i<376 then (18,1) else (if i<377 then (61,5) else
  (20,1)))) else (if i<380 then (if i<379 then (0,0) else (1,0)) else (if i<381 then (2,0) else (if i<382 then (3,0) else (4,0))))) else
  (if i<388 then (if i<385 then (if i<384 then (26,2) else (6,0)) else (if i<386 then (7,0) else (if i<387 then (8,0) else (9,0)))) else
  (if i<390 then (if i<389 then (10,0) else (11,0)) else (if i<391 then (12,0) else (if i<392 then (13,0) else (14,0)))))))) else
  (if i<432 then (if i<412 then (if i<402 then (if i<397 then (if i<395 then (if i<394 then (15,0) else (16,0)) else (if i<396 then (17,0) else
  (18,0))) else (if i<399 then (if i<398 then (19,0) else (20,0)) else (if i<400 then (0,1) else (if i<401 then (43,5) else (44,5))))) else
  (if i<407 then (if i<404 then (if i<403 then (24,3) else (25,3)) else (if i<405 then (26,3) else (if i<406 then (6,1) else (49,5)))) else
  (if i<409 then (if i<408 then (50,5) else (30,3)) else (if i<410 then (31,3) else (if i<411 then (11,1) else (54,5)))))) else
  (if i<422 then (if i<417 then (if i<414 then (if i<413 then (55,5) else (35,3)) else (if i<415 then (15,1) else (if i<416 then (58,5) else
  (59,5)))) else (if i<419 then (if i<418 then (18,1) else (61,5)) else (if i<420 then (20,1) else (if i<421 then (0,0) else (1,0))))) else
  (if i<427 then (if i<424 then (if i<423 then (2,0) else (3,0)) else (if i<425 then (25,2) else (if i<426 then (26,2) else (6,0)))) else
  (if i<429 then (if i<428 then (7,0) else (8,0)) else (if i<430 then (9,0) else (if i<431 then (31,2) else (11,0))))))) else
  (if i<452 then (if i<442 then (if i<437 then (if i<434 then (if i<433 then (12,0) else (13,0)) else (if i<435 then (14,0) else
  (if i<436 then (15,0) else (16,0)))) else (if i<439 then (if i<438 then (17,0) else (18,0)) else (if i<440 then (19,0) else
  (if i<441 then (20,0) else (42,5))))) else (if i<447 then (if i<444 then (if i<443 then (43,5) else (44,5)) else (if i<445 then (45,5) else
  (if i<446 then (46,5) else (47,5)))) else (if i<449 then (if i<448 then (48,5) else (49,5)) else (if i<450 then (50,5) else
  (if i<451 then (51,5) else (52,5)))))) else (if i<462 then (if i<457 then (if i<454 then (if i<453 then (53,5) else (54,5)) else
  (if i<455 then (55,5) else (if i<456 then (56,5) else (57,5)))) else (if i<459 then (if i<458 then (58,5) else (59,5)) else
  (if i<460 then (60,5) else (if i<461 then (61,5) else (62,5))))) else (if i<467 then (if i<464 then (if i<463 then (0,0) else (1,0)) else
  (if i<465 then (2,0) else (if i<466 then (3,0) else (25,2)))) else (if i<469 then (if i<468 then (26,2) else (6,0)) else (if i<470 then (7,0) else
  (if i<471 then (8,0) else (9,0))))))))) else
  (if i<551 then (if i<511 then (if i<491 then (if i<481 then (if i<476 then (if i<474 then (if i<473 then (31,2) else (11,0)) else
  (if i<475 then (12,0) else (13,0))) else (if i<478 then (if i<477 then (14,0) else (15,0)) else (if i<479 then (16,0) else (if i<480 then (17,0) else
  (18,0))))) else (if i<486 then (if i<483 then (if i<482 then (19,0) else (20,0)) else (if i<484 then (42,5) else (if i<485 then (43,5) else
  (44,5)))) else (if i<488 then (if i<487 then (24,3) else (25,3)) else (if i<489 then (26,3) else (if i<490 then (48,5) else (49,5)))))) else
  (if i<501 then (if i<496 then (if i<493 then (if i<492 then (50,5) else (30,3)) else (if i<494 then (31,3) else (if i<495 then (53,5) else
  (54,5)))) else (if i<498 then (if i<497 then (55,5) else (35,3)) else (if i<499 then (57,5) else (if i<500 then (58,5) else (59,5))))) else
  (if i<506 then (if i<503 then (if i<502 then (60,5) else (61,5)) else (if i<504 then (62,5) else (if i<505 then (0,0) else (1,0)))) else
  (if i<508 then (if i<507 then (2,0) else (3,0)) else (if i<509 then (25,2) else (if i<510 then (26,2) else (6,0))))))) else
  (if i<531 then (if i<521 then (if i<516 then (if i<513 then (if i<512 then (7,0) else (8,0)) else (if i<514 then (9,0) else
  (if i<515 then (31,2) else (11,0)))) else (if i<518 then (if i<517 then (12,0) else (13,0)) else (if i<519 then (14,0) else
  (if i<520 then (15,0) else (16,0))))) else (if i<526 then (if i<523 then (if i<522 then (17,0) else (18,0)) else (if i<524 then (19,0) else
  (if i<525 then (20,0) else (21,3)))) else (if i<528 then (if i<527 then (22,3) else (23,3)) else (if i<529 then (24,3) else
  (if i<530 then (25,3) else (26,3)))))) else (if i<541 then (if i<536 then (if i<533 then (if i<532 then (27,3) else (28,3)) else
  (if i<534 then (29,3) else (if i<535 then (30,3) else (31,3)))) else (if i<538 then (if i<537 then (32,3) else (33,3)) else
  (if i<539 then (34,3) else (if i<540 then (35,3) else (36,3))))) else (if i<546 then (if i<543 then (if i<542 then (37,3) else (38,3)) else
  (if i<544 then (39,3) else (if i<545 then (40,3) else (41,3)))) else (if i<548 then (if i<547 then (0,0) else (1,0)) else (if i<549 then (2,0) else
  (if i<550 then (45,4) else (25,2)))))))) else (if i<590 then (if i<570 then (if i<560 then (if i<555 then (if i<553 then (if i<552 then (26,2) else
  (6,0)) else (if i<554 then (7,0) else (8,0))) else (if i<557 then (if i<556 then (51,4) else (31,2)) else (if i<558 then (11,0) else
  (if i<559 then (12,0) else (13,0))))) else (if i<565 then (if i<562 then (if i<561 then (56,4) else (15,0)) else (if i<563 then (16,0) else
  (if i<564 then (17,0) else (18,0)))) else (if i<567 then (if i<566 then (19,0) else (20,0)) else (if i<568 then (42,5) else
  (if i<569 then (43,5) else (44,5)))))) else (if i<580 then (if i<575 then (if i<572 then (if i<571 then (45,5) else (46,5)) else
  (if i<573 then (47,5) else (if i<574 then (48,5) else (49,5)))) else (if i<577 then (if i<576 then (50,5) else (51,5)) else
  (if i<578 then (52,5) else (if i<579 then (53,5) else (54,5))))) else (if i<585 then (if i<582 then (if i<581 then (55,5) else (56,5)) else
  (if i<583 then (57,5) else (if i<584 then (58,5) else (59,5)))) else (if i<587 then (if i<586 then (60,5) else (61,5)) else
  (if i<588 then (62,5) else (if i<589 then (0,0) else (1,0))))))) else
  (if i<610 then (if i<600 then (if i<595 then (if i<592 then (if i<591 then (2,0) else (24,2)) else (if i<593 then (25,2) else
  (if i<594 then (26,2) else (6,0)))) else (if i<597 then (if i<596 then (7,0) else (8,0)) else (if i<598 then (30,2) else (if i<599 then (31,2) else
  (11,0))))) else (if i<605 then (if i<602 then (if i<601 then (12,0) else (13,0)) else (if i<603 then (35,2) else (if i<604 then (15,0) else
  (16,0)))) else (if i<607 then (if i<606 then (17,0) else (18,0)) else (if i<608 then (19,0) else (if i<609 then (20,0) else (42,5)))))) else
  (if i<620 then (if i<615 then (if i<612 then (if i<611 then (43,5) else (44,5)) else (if i<613 then (24,3) else (if i<614 then (25,3) else
  (26,3)))) else (if i<617 then (if i<616 then (48,5) else (49,5)) else (if i<618 then (50,5) else (if i<619 then (30,3) else (31,3))))) else
  (if i<625 then (if i<622 then (if i<621 then (53,5) else (54,5)) else (if i<623 then (55,5) else (if i<624 then (35,3) else (57,5)))) else
  (if i<627 then (if i<626 then (58,5) else (59,5)) else (if i<628 then (60,5) else (if i<629 then (61,5) else (62,5))))))))))) else
  (if i<945 then (if i<787 then (if i<708 then (if i<669 then (if i<649 then (if i<639 then (if i<634 then (if i<632 then (if i<631 then (0,0) else
  (1,0)) else (if i<633 then (23,2) else (24,2))) else (if i<636 then (if i<635 then (25,2) else (26,2)) else (if i<637 then (6,0) else
  (if i<638 then (7,0) else (29,2))))) else (if i<644 then (if i<641 then (if i<640 then (30,2) else (31,2)) else (if i<642 then (11,0) else
  (if i<643 then (12,0) else (34,2)))) else (if i<646 then (if i<645 then (35,2) else (15,0)) else (if i<647 then (16,0) else
  (if i<648 then (38,2) else (18,0)))))) else (if i<659 then (if i<654 then (if i<651 then (if i<650 then (19,0) else (20,0)) else
  (if i<652 then (42,5) else (if i<653 then (43,5) else (44,5)))) else (if i<656 then (if i<655 then (24,3) else (25,3)) else
  (if i<657 then (26,3) else (if i<658 then (48,5) else (49,5))))) else (if i<664 then (if i<661 then (if i<660 then (50,5) else (30,3)) else
  (if i<662 then (31,3) else (if i<663 then (53,5) else (54,5)))) else (if i<666 then (if i<665 then (55,5) else (35,3)) else
  (if i<667 then (57,5) else (if i<668 then (58,5) else (59,5))))))) else
  (if i<688 then (if i<678 then (if i<673 then (if i<671 then (if i<670 then (60,5) else (61,5)) else (if i<672 then (62,5) else (0,0))) else
  (if i<675 then (if i<674 then (1,0) else (23,2)) else (if i<676 then (24,2) else (if i<677 then (25,2) else (26,2))))) else
  (if i<683 then (if i<680 then (if i<679 then (6,0) else (7,0)) else (if i<681 then (29,2) else (if i<682 then (30,2) else (31,2)))) else
  (if i<685 then (if i<684 then (11,0) else (12,0)) else (if i<686 then (34,2) else (if i<687 then (35,2) else (15,0)))))) else
  (if i<698 then (if i<693 then (if i<690 then (if i<689 then (16,0) else (38,2)) else (if i<691 then (18,0) else (if i<692 then (19,0) else
  (20,0)))) else (if i<695 then (if i<694 then (21,3) else (22,3)) else (if i<696 then (23,3) else (if i<697 then (24,3) else (25,3))))) else
  (if i<703 then (if i<700 then (if i<699 then (26,3) else (27,3)) else (if i<701 then (28,3) else (if i<702 then (29,3) else (30,3)))) else
  (if i<705 then (if i<704 then (31,3) else (32,3)) else (if i<706 then (33,3) else (if i<707 then (34,3) else (35,3)))))))) else
  (if i<747 then (if i<727 then (if i<717 then (if i<712 then (if i<710 then (if i<709 then (36,3) else (37,3)) else (if i<711 then (38,3) else
  (39,3))) else (if i<714 then (if i<713 then (40,3) else (41,3)) else (if i<715 then (0,0) else (if i<716 then (1,0) else (2,0))))) else
  (if i<722 then (if i<719 then (if i<718 then (3,0) else (63,6)) else (if i<720 then (64,6) else (if i<721 then (6,0) else (7,0)))) else
  (if i<724 then (if i<723 then (8,0) else (9,0)) else (if i<725 then (65,6) else (if i<726 then (11,0) else (12,0)))))) else
  (if i<737 then (if i<732 then (if i<729 then (if i<728 then (13,0) else (14,0)) else (if i<730 then (15,0) else (if i<731 then (16,0) else
  (17,0)))) else (if i<734 then (if i<733 then (18,0) else (19,0)) else (if i<735 then (20,0) else (if i<736 then (66,8) else (67,8))))) else
  (if i<742 then (if i<739 then (if i<738 then (69,10) else (70,10)) else (if i<740 then (63,7) else (if i<741 then (64,7) else (68,8)))) else
  (if i<744 then (if i<743 then (71,11) else (72,11)) else (if i<745 then (73,11) else (if i<746 then (65,7) else (74,13))))))) else
  (if i<767 then (if i<757 then (if i<752 then (if i<749 then (if i<748 then (75,13) else (87,15)) else (if i<750 then (88,15) else
  (if i<751 then (77,13) else (78,13)))) else (if i<754 then (if i<753 then (79,13) else (80,13)) else (if i<755 then (81,13) else
  (if i<756 then (82,13) else (0,0))))) else (if i<762 then (if i<759 then (if i<758 then (1,0) else (2,0)) else (if i<760 then (3,0) else
  (if i<761 then (25,2) else (26,2)))) else (if i<764 then (if i<763 then (6,0) else (7,0)) else (if i<765 then (8,0) else (if i<766 then (9,0) else
  (31,2)))))) else (if i<777 then (if i<772 then (if i<769 then (if i<768 then (11,0) else (12,0)) else (if i<770 then (13,0) else
  (if i<771 then (14,0) else (15,0)))) else (if i<774 then (if i<773 then (16,0) else (17,0)) else (if i<775 then (18,0) else
  (if i<776 then (19,0) else (20,0))))) else (if i<782 then (if i<779 then (if i<778 then (42,5) else (43,5)) else (if i<780 then (44,5) else
  (if i<781 then (45,5) else (46,5)))) else (if i<784 then (if i<783 then (47,5) else (48,5)) else (if i<785 then (49,5) else
  (if i<786 then (50,5) else (51,5))))))))) else
  (if i<866 then (if i<826 then (if i<806 then (if i<796 then (if i<791 then (if i<789 then (if i<788 then (52,5) else (53,5)) else
  (if i<790 then (54,5) else (55,5))) else (if i<793 then (if i<792 then (56,5) else (57,5)) else (if i<794 then (58,5) else (if i<795 then (59,5) else
  (60,5))))) else (if i<801 then (if i<798 then (if i<797 then (61,5) else (62,5)) else (if i<799 then (0,0) else (if i<800 then (1,0) else
  (2,0)))) else (if i<803 then (if i<802 then (3,0) else (25,2)) else (if i<804 then (26,2) else (if i<805 then (6,0) else (7,0)))))) else
  (if i<816 then (if i<811 then (if i<808 then (if i<807 then (8,0) else (9,0)) else (if i<809 then (31,2) else (if i<810 then (11,0) else
  (12,0)))) else (if i<813 then (if i<812 then (13,0) else (14,0)) else (if i<814 then (15,0) else (if i<815 then (16,0) else (17,0))))) else
  (if i<821 then (if i<818 then (if i<817 then (18,0) else (19,0)) else (if i<819 then (20,0) else (if i<820 then (42,5) else (43,5)))) else
  (if i<823 then (if i<822 then (44,5) else (24,3)) else (if i<824 then (25,3) else (if i<825 then (26,3) else (48,5))))))) else
  (if i<846 then (if i<836 then (if i<831 then (if i<828 then (if i<827 then (49,5) else (50,5)) else (if i<829 then (30,3) else
  (if i<830 then (31,3) else (53,5)))) else (if i<833 then (if i<832 then (54,5) else (55,5)) else (if i<834 then (35,3) else
  (if i<835 then (57,5) else (58,5))))) else (if i<841 then (if i<838 then (if i<837 then (59,5) else (60,5)) else (if i<839 then (61,5) else
  (if i<840 then (62,5) else (0,0)))) else (if i<843 then (if i<842 then (1,0) else (2,0)) else (if i<844 then (94,16) else (if i<845 then (63,6) else
  (64,6)))))) else (if i<856 then (if i<851 then (if i<848 then (if i<847 then (6,0) else (7,0)) else (if i<849 then (8,0) else
  (if i<850 then (97,16) else (65,6)))) else (if i<853 then (if i<852 then (11,0) else (12,0)) else (if i<854 then (13,0) else
  (if i<855 then (100,16) else (15,0))))) else (if i<861 then (if i<858 then (if i<857 then (16,0) else (17,0)) else (if i<859 then (18,0) else
  (if i<860 then (19,0) else (20,0)))) else (if i<863 then (if i<862 then (102,18) else (103,18)) else (if i<864 then (93,17) else
  (if i<865 then (94,17) else (63,7)))))))) else (if i<905 then (if i<885 then (if i<875 then (if i<870 then (if i<868 then (if i<867 then (64,7) else
  (104,18)) else (if i<869 then (105,19) else (114,20))) else (if i<872 then (if i<871 then (97,17) else (65,7)) else (if i<873 then (106,19) else
  (if i<874 then (107,19) else (120,22))))) else (if i<880 then (if i<877 then (if i<876 then (116,20) else (108,19)) else (if i<878 then (109,19) else
  (if i<879 then (124,22) else (110,19)))) else (if i<882 then (if i<881 then (111,19) else (112,19)) else (if i<883 then (0,0) else
  (if i<884 then (1,0) else (2,0)))))) else (if i<895 then (if i<890 then (if i<887 then (if i<886 then (45,4) else (25,2)) else
  (if i<888 then (26,2) else (if i<889 then (6,0) else (7,0)))) else (if i<892 then (if i<891 then (8,0) else (51,4)) else (if i<893 then (31,2) else
  (if i<894 then (11,0) else (12,0))))) else (if i<900 then (if i<897 then (if i<896 then (13,0) else (56,4)) else (if i<898 then (15,0) else
  (if i<899 then (16,0) else (17,0)))) else (if i<902 then (if i<901 then (18,0) else (19,0)) else (if i<903 then (20,0) else
  (if i<904 then (42,5) else (43,5))))))) else (if i<925 then (if i<915 then (if i<910 then (if i<907 then (if i<906 then (44,5) else (45,5)) else
  (if i<908 then (46,5) else (if i<909 then (47,5) else (48,5)))) else (if i<912 then (if i<911 then (49,5) else (50,5)) else
  (if i<913 then (51,5) else (if i<914 then (52,5) else (53,5))))) else (if i<920 then (if i<917 then (if i<916 then (54,5) else (55,5)) else
  (if i<918 then (56,5) else (if i<919 then (57,5) else (58,5)))) else (if i<922 then (if i<921 then (59,5) else (60,5)) else
  (if i<923 then (61,5) else (if i<924 then (62,5) else (0,0)))))) else (if i<935 then (if i<930 then (if i<927 then (if i<926 then (1,0) else
  (2,0)) else (if i<928 then (24,2) else (if i<929 then (25,2) else (26,2)))) else (if i<932 then (if i<931 then (6,0) else (7,0)) else
  (if i<933 then (8,0) else (if i<934 then (30,2) else (31,2))))) else (if i<940 then (if i<937 then (if i<936 then (11,0) else (12,0)) else
  (if i<938 then (13,0) else (if i<939 then (35,2) else (15,0)))) else (if i<942 then (if i<941 then (16,0) else (17,0)) else
  (if i<943 then (18,0) else (if i<944 then (19,0) else (20,0)))))))))) else
  (if i<1102 then (if i<1023 then (if i<984 then (if i<964 then (if i<954 then (if i<949 then (if i<947 then (if i<946 then (42,5) else (43,5)) else
  (if i<948 then (44,5) else (24,3))) else (if i<951 then (if i<950 then (25,3) else (26,3)) else (if i<952 then (48,5) else (if i<953 then (49,5) else
  (50,5))))) else (if i<959 then (if i<956 then (if i<955 then (30,3) else (31,3)) else (if i<957 then (53,5) else (if i<958 then (54,5) else
  (55,5)))) else (if i<961 then (if i<960 then (35,3) else (57,5)) else (if i<962 then (58,5) else (if i<963 then (59,5) else (60,5)))))) else
  (if i<974 then (if i<969 then (if i<966 then (if i<965 then (61,5) else (62,5)) else (if i<967 then (0,0) else (if i<968 then (1,0) else
  (44,4)))) else (if i<971 then (if i<970 then (45,4) else (25,2)) else (if i<972 then (26,2) else (if i<973 then (6,0) else (7,0))))) else
  (if i<979 then (if i<976 then (if i<975 then (50,4) else (51,4)) else (if i<977 then (31,2) else (if i<978 then (11,0) else (12,0)))) else
  (if i<981 then (if i<980 then (55,4) else (56,4)) else (if i<982 then (15,0) else (if i<983 then (16,0) else (59,4))))))) else
  (if i<1003 then (if i<993 then (if i<988 then (if i<986 then (if i<985 then (18,0) else (19,0)) else (if i<987 then (20,0) else (42,5))) else
  (if i<990 then (if i<989 then (43,5) else (44,5)) else (if i<991 then (45,5) else (if i<992 then (46,5) else (47,5))))) else
  (if i<998 then (if i<995 then (if i<994 then (48,5) else (49,5)) else (if i<996 then (50,5) else (if i<997 then (51,5) else (52,5)))) else
  (if i<1000 then (if i<999 then (53,5) else (54,5)) else (if i<1001 then (55,5) else (if i<1002 then (56,5) else (57,5)))))) else
  (if i<1013 then (if i<1008 then (if i<1005 then (if i<1004 then (58,5) else (59,5)) else (if i<1006 then (60,5) else (if i<1007 then (61,5) else
  (62,5)))) else (if i<1010 then (if i<1009 then (0,0) else (1,0)) else (if i<1011 then (23,2) else (if i<1012 then (24,2) else (25,2))))) else
  (if i<1018 then (if i<1015 then (if i<1014 then (26,2) else (6,0)) else (if i<1016 then (7,0) else (if i<1017 then (29,2) else (30,2)))) else
  (if i<1020 then (if i<1019 then (31,2) else (11,0)) else (if i<1021 then (12,0) else (if i<1022 then (34,2) else (35,2)))))))) else
  (if i<1062 then (if i<1042 then (if i<1032 then (if i<1027 then (if i<1025 then (if i<1024 then (15,0) else (16,0)) else (if i<1026 then (38,2) else
  (18,0))) else (if i<1029 then (if i<1028 then (19,0) else (20,0)) else (if i<1030 then (42,5) else (if i<1031 then (43,5) else (44,5))))) else
  (if i<1037 then (if i<1034 then (if i<1033 then (24,3) else (25,3)) else (if i<1035 then (26,3) else (if i<1036 then (48,5) else (49,5)))) else
  (if i<1039 then (if i<1038 then (50,5) else (30,3)) else (if i<1040 then (31,3) else (if i<1041 then (53,5) else (54,5)))))) else
  (if i<1052 then (if i<1047 then (if i<1044 then (if i<1043 then (55,5) else (35,3)) else (if i<1045 then (57,5) else (if i<1046 then (58,5) else
  (59,5)))) else (if i<1049 then (if i<1048 then (60,5) else (61,5)) else (if i<1050 then (62,5) else (if i<1051 then (0,0) else (22,2))))) else
  (if i<1057 then (if i<1054 then (if i<1053 then (23,2) else (24,2)) else (if i<1055 then (25,2) else (if i<1056 then (26,2) else (6,0)))) else
  (if i<1059 then (if i<1058 then (28,2) else (29,2)) else (if i<1060 then (30,2) else (if i<1061 then (31,2) else (11,0))))))) else
  (if i<1082 then (if i<1072 then (if i<1067 then (if i<1064 then (if i<1063 then (33,2) else (34,2)) else (if i<1065 then (35,2) else
  (if i<1066 then (15,0) else (37,2)))) else (if i<1069 then (if i<1068 then (38,2) else (18,0)) else (if i<1070 then (40,2) else
  (if i<1071 then (20,0) else (42,5))))) else (if i<1077 then (if i<1074 then (if i<1073 then (43,5) else (44,5)) else (if i<1075 then (24,3) else
  (if i<1076 then (25,3) else (26,3)))) else (if i<1079 then (if i<1078 then (48,5) else (49,5)) else (if i<1080 then (50,5) else
  (if i<1081 then (30,3) else (31,3)))))) else (if i<1092 then (if i<1087 then (if i<1084 then (if i<1083 then (53,5) else (54,5)) else
  (if i<1085 then (55,5) else (if i<1086 then (35,3) else (57,5)))) else (if i<1089 then (if i<1088 then (58,5) else (59,5)) else
  (if i<1090 then (60,5) else (if i<1091 then (61,5) else (62,5))))) else (if i<1097 then (if i<1094 then (if i<1093 then (0,0) else (1,0)) else
  (if i<1095 then (69,9) else (if i<1096 then (70,9) else (63,6)))) else (if i<1099 then (if i<1098 then (64,6) else (6,0)) else
  (if i<1100 then (7,0) else (if i<1101 then (96,16) else (97,16))))))))) else
  (if i<1181 then (if i<1141 then (if i<1121 then (if i<1111 then (if i<1106 then (if i<1104 then (if i<1103 then (65,6) else (11,0)) else
  (if i<1105 then (12,0) else (128,23))) else (if i<1108 then (if i<1107 then (100,16) else (15,0)) else (if i<1109 then (16,0) else
  (if i<1110 then (129,23) else (18,0))))) else (if i<1116 then (if i<1113 then (if i<1112 then (19,0) else (20,0)) else (if i<1114 then (66,8) else
  (if i<1115 then (130,24) else (131,24)))) else (if i<1118 then (if i<1117 then (70,10) else (63,7)) else (if i<1119 then (64,7) else
  (if i<1120 then (132,25) else (134,26)))))) else (if i<1131 then (if i<1126 then (if i<1123 then (if i<1122 then (84,15) else (85,15)) else
  (if i<1124 then (65,7) else (if i<1125 then (133,25) else (119,22)))) else (if i<1128 then (if i<1127 then (87,15) else (88,15)) else
  (if i<1129 then (122,22) else (if i<1130 then (89,15) else (90,15))))) else (if i<1136 then (if i<1133 then (if i<1132 then (80,13) else
  (91,15)) else (if i<1134 then (82,13) else (if i<1135 then (0,0) else (1,0)))) else (if i<1138 then (if i<1137 then (69,9) else (70,9)) else
  (if i<1139 then (63,6) else (if i<1140 then (64,6) else (6,0))))))) else
  (if i<1161 then (if i<1151 then (if i<1146 then (if i<1143 then (if i<1142 then (7,0) else (135,27)) else (if i<1144 then (136,27) else
  (if i<1145 then (65,6) else (11,0)))) else (if i<1148 then (if i<1147 then (12,0) else (76,12)) else (if i<1149 then (88,14) else
  (if i<1150 then (15,0) else (16,0))))) else (if i<1156 then (if i<1153 then (if i<1152 then (79,12) else (18,0)) else (if i<1154 then (19,0) else
  (if i<1155 then (20,0) else (66,8)))) else (if i<1158 then (if i<1157 then (137,28) else (83,15)) else (if i<1159 then (70,10) else
  (if i<1160 then (63,7) else (64,7)))))) else (if i<1171 then (if i<1166 then (if i<1163 then (if i<1162 then (138,29) else (139,30)) else
  (if i<1164 then (84,15) else (if i<1165 then (85,15) else (65,7)))) else (if i<1168 then (if i<1167 then (74,13) else (86,15)) else
  (if i<1169 then (87,15) else (if i<1170 then (88,15) else (77,13))))) else (if i<1176 then (if i<1173 then (if i<1172 then (78,13) else (90,15)) else
  (if i<1174 then (80,13) else (if i<1175 then (81,13) else (82,13)))) else (if i<1178 then (if i<1177 then (0,0) else (92,16)) else
  (if i<1179 then (93,16) else (if i<1180 then (94,16) else (63,6)))))))) else
  (if i<1220 then (if i<1200 then (if i<1190 then (if i<1185 then (if i<1183 then (if i<1182 then (64,6) else (6,0)) else (if i<1184 then (95,16) else
  (96,16))) else (if i<1187 then (if i<1186 then (97,16) else (65,6)) else (if i<1188 then (11,0) else (if i<1189 then (98,16) else (99,16))))) else
  (if i<1195 then (if i<1192 then (if i<1191 then (100,16) else (15,0)) else (if i<1193 then (140,31) else (if i<1194 then (101,16) else (18,0)))) else
  (if i<1197 then (if i<1196 then (126,21) else (20,0)) else (if i<1198 then (102,18) else (if i<1199 then (141,32) else (113,20)))))) else
  (if i<1210 then (if i<1205 then (if i<1202 then (if i<1201 then (94,17) else (63,7)) else (if i<1203 then (64,7) else (if i<1204 then (142,33) else
  (143,34)))) else (if i<1207 then (if i<1206 then (117,22) else (115,20)) else (if i<1208 then (65,7) else (if i<1209 then (118,22) else
  (119,22))))) else (if i<1215 then (if i<1212 then (if i<1211 then (120,22) else (121,22)) else (if i<1213 then (122,22) else
  (if i<1214 then (123,22) else (124,22)))) else (if i<1217 then (if i<1216 then (125,22) else (126,22)) else (if i<1218 then (127,22) else
  (if i<1219 then (0,0) else (144,35))))))) else (if i<1240 then (if i<1230 then (if i<1225 then (if i<1222 then (if i<1221 then (145,35) else
  (146,35)) else (if i<1223 then (25,2) else (if i<1224 then (26,2) else (6,0)))) else (if i<1227 then (if i<1226 then (147,35) else (148,35)) else
  (if i<1228 then (149,35) else (if i<1229 then (31,2) else (11,0))))) else (if i<1235 then (if i<1232 then (if i<1231 then (150,35) else
  (151,35)) else (if i<1233 then (152,35) else (if i<1234 then (15,0) else (153,35)))) else (if i<1237 then (if i<1236 then (154,35) else (18,0)) else
  (if i<1238 then (155,35) else (if i<1239 then (20,0) else (156,36)))))) else
  (if i<1250 then (if i<1245 then (if i<1242 then (if i<1241 then (157,37) else (160,38)) else (if i<1243 then (158,37) else
  (if i<1244 then (63,7) else (64,7)))) else (if i<1247 then (if i<1246 then (161,39) else (167,40)) else (if i<1248 then (171,41) else
  (if i<1249 then (159,37) else (65,7))))) else (if i<1255 then (if i<1252 then (if i<1251 then (172,42) else (173,42)) else
  (if i<1253 then (168,40) else (if i<1254 then (169,40) else (162,39)))) else (if i<1257 then (if i<1256 then (163,39) else (170,40)) else
  (if i<1258 then (164,39) else (if i<1259 then (165,39) else (166,39))))))))))))
private def mIdx60 (mF m5 m6 : Nat) : Nat := if mF==7&&m5==2&&m6==4 then 0 else if mF==7&&m5==4&&m6==2 then 1 else if mF==8&&m5==1&&m6==4 then 2 else if mF==8&&m5==2&&m6==3 then 3 else if mF==8&&m5==2&&m6==4 then 4 else if mF==8&&m5==3&&m6==2 then 5 else if mF==8&&m5==4&&m6==1 then 6 else if mF==8&&m5==4&&m6==2 then 7 else if mF==9&&m5==1&&m6==3 then 8 else if mF==9&&m5==1&&m6==4 then 9 else if mF==9&&m5==2&&m6==2 then 10 else if mF==9&&m5==2&&m6==3 then 11 else if mF==9&&m5==2&&m6==4 then 12 else if mF==9&&m5==3&&m6==1 then 13 else if mF==9&&m5==3&&m6==2 then 14 else if mF==9&&m5==4&&m6==1 then 15 else if mF==9&&m5==4&&m6==2 then 16 else if mF==10&&m5==1&&m6==2 then 17 else if mF==10&&m5==1&&m6==3 then 18 else if mF==10&&m5==1&&m6==4 then 19 else if mF==10&&m5==2&&m6==1 then 20 else if mF==10&&m5==2&&m6==2 then 21 else if mF==10&&m5==2&&m6==3 then 22 else if mF==10&&m5==3&&m6==1 then 23 else if mF==10&&m5==3&&m6==2 then 24 else if mF==10&&m5==4&&m6==1 then 25 else if mF==11&&m5==1&&m6==1 then 26 else if mF==11&&m5==1&&m6==2 then 27 else if mF==11&&m5==2&&m6==1 then 28 else if mF==11&&m5==2&&m6==2 then 29 else 99
private def npIdx60 (n10 n01 : Nat) : Nat := if n10==0&&n01==0 then 0 else if n10==0&&n01==1 then 1 else if n10==0&&n01==2 then 2 else if n10==0&&n01==3 then 3 else if n10==0&&n01==4 then 4 else if n10==0&&n01==5 then 5 else if n10==1&&n01==0 then 6 else if n10==1&&n01==1 then 7 else if n10==1&&n01==2 then 8 else if n10==1&&n01==3 then 9 else if n10==1&&n01==4 then 10 else if n10==2&&n01==0 then 11 else if n10==2&&n01==1 then 12 else if n10==2&&n01==2 then 13 else if n10==2&&n01==3 then 14 else if n10==3&&n01==0 then 15 else if n10==3&&n01==1 then 16 else if n10==3&&n01==2 then 17 else if n10==4&&n01==0 then 18 else if n10==4&&n01==1 then 19 else if n10==5&&n01==0 then 20 else 99
private def checkOneCase60 (n10 n01 mF m5 m6 : Nat) (d1 : Bool) : Bool :=
  let (ni, ri) := getLut60 ((mIdx60 mF m5 m6 * 2 + if d1 then 1 else 0) * 21 + npIdx60 n10 n01)
  let (wiN, n10', n01', cN) := getN60 ni
  let (wiR, d1', c7, c89, c1011) := getR60 ri
  wiN == wiR && n10' == n10 && n01' == n01 && d1' == d1 &&
  decide (ni < 174) && decide (ri < 43) && decide (wiN < 34) &&
  decide (rhs60 (getW60 wiN) n10 n01 mF m5 m6 d1 < 6 * cN + c7 + 2 * c89 + 2 * c1011)
private def allCases60 : Bool :=
  allRange 12 fun mF => allRange 5 fun m5 => allRange 5 fun m6 =>
    if m5 == 0 || m6 == 0 || !(13 ≤ mF + m5 + m6 && mF + m5 + m6 ≤ 15) then true else
    if (if mF > 10 then 1 else 0) + (if m5 > 2 then 1 else 0) + (if m6 > 2 then 1 else 0) > 1 then true else
    allRange 6 fun n10 => allRange 6 fun n01 =>
      if n10 + n01 > 5 then true else checkOneCase60 n10 n01 mF m5 m6 false && checkOneCase60 n10 n01 mF m5 m6 true
private theorem ok_w60_nonneg : allRange 34 (fun i => (getW60 i).nonneg) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem ok_N60 : allRange 174 (fun i => let p := getN60 i; check60N (getW60 p.1) p.2.1 p.2.2.1 p.2.2.2) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem ok_R60 : allRange 43 (fun i => let p := getR60 i; let w := getW60 p.1; check60R w 0 p.2.1 p.2.2.1 && check60R w 1 p.2.1 p.2.2.2.1 && check60R w 2 p.2.1 p.2.2.2.2) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem ok_cases60 : allCases60 = true := by decide
end E19Farkas60

open Finset
open scoped Classical

namespace E19H4R1H3

private abbrev Pt := Fin 12
private abbrev Blk := Finset Pt
private abbrev Spc := Finset Blk

/-! ## Section 1: Basic `Fin 7` Absorption Definitions and Helpers -/

private def td (K : Spc) (v : Pt) : ℕ := (K.filter fun a => v ∈ a).card
private def pd (L2 : Spc) (v : Pt) : ℕ := (L2.filter fun e => v ∈ e).card
private def ac (L2 : Spc) (f : ↑L2 → Option (Fin 7)) (v : Pt) : ℕ :=
  (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).card
private def absCount (L2 : Spc) (f : ↑L2 → Option (Fin 7)) : ℕ :=
  (univ.filter fun e : ↑L2 => (f e).isSome).card

private def ValidC3 (K : Spc) (c3 : ↑K → Fin 7) : Prop :=
  ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

private def ValidF (K L2 : Spc) (c3 : ↑K → Fin 7) (f : ↑L2 → Option (Fin 7)) : Prop :=
  (∀ e1 e2 : ↑L2, e1 ≠ e2 → ∀ c : Fin 7, f e1 = some c → f e2 = some c → Disjoint e1.1 e2.1) ∧
  (∀ A : ↑K, ∀ e : ↑L2, f e = some (c3 A) → Disjoint A.1 e.1)

private def tCols (K : Spc) (c3 : ↑K → Fin 7) (v : Pt) : Finset (Fin 7) :=
  (univ.filter fun A : ↑K => v ∈ A.1).image c3

private def pCols (L2 : Spc) (f : ↑L2 → Option (Fin 7)) (v : Pt) : Finset (Fin 7) :=
  univ.filter fun c : Fin 7 => ∃ e : ↑L2, v ∈ e.1 ∧ f e = some c

private def usedCols (K L2 : Spc) (c3 : ↑K → Fin 7) (f : ↑L2 → Option (Fin 7)) (v : Pt) : Finset (Fin 7) :=
  tCols K c3 v ∪ pCols L2 f v

private lemma mem_tCols_iff {K : Spc} {c3 : ↑K → Fin 7} {v : Pt} {c : Fin 7} :
    c ∈ tCols K c3 v ↔ ∃ A : ↑K, v ∈ A.1 ∧ c3 A = c := by
  simp [tCols]

private lemma mem_pCols_iff {L2 : Spc} {f : ↑L2 → Option (Fin 7)} {v : Pt} {c : Fin 7} :
    c ∈ pCols L2 f v ↔ ∃ e : ↑L2, v ∈ e.1 ∧ f e = some c := by
  simp [pCols]

private lemma mem_usedCols_iff {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)} {v : Pt} {c : Fin 7} :
    c ∈ usedCols K L2 c3 f v ↔
      (∃ A : ↑K, v ∈ A.1 ∧ c3 A = c) ∨ (∃ e : ↑L2, v ∈ e.1 ∧ f e = some c) := by
  simp [usedCols, mem_tCols_iff, mem_pCols_iff]

private lemma card_tCols {K : Spc} {c3 : ↑K → Fin 7} (hc3 : ValidC3 K c3) (v : Pt) :
    (tCols K c3 v).card = td K v := by
  unfold tCols td
  rw [card_image_of_injOn]
  · refine card_bij (fun (A : ↑K) _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩)
  · intro A hA B hB hAB
    by_contra hne
    exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hAB

private lemma card_pCols {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (v : Pt) : (pCols L2 f v).card = ac L2 f v := by
  unfold pCols ac
  refine (card_bij (fun (e : ↑L2) (he : e ∈ univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome) =>
    (f e).get (mem_filter.mp he).2.2) ?_ ?_ ?_).symm
  · intro e he
    obtain ⟨_, hv, hsome⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, e, hv, (Option.some_get hsome).symm⟩
  · intro e1 h1 e2 h2 heq
    obtain ⟨_, hv1, hs1⟩ := mem_filter.mp h1; obtain ⟨_, hv2, hs2⟩ := mem_filter.mp h2
    by_contra hne
    exact disjoint_left.mp (hf.1 e1 e2 hne _ (Option.some_get hs1).symm (heq ▸ (Option.some_get hs2).symm)) hv1 hv2
  · intro c hc
    obtain ⟨_, e, hv, hfe⟩ := mem_filter.mp hc
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, hv, by simp [hfe]⟩, by simp [hfe]⟩

private lemma disjoint_tCols_pCols {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (v : Pt) : Disjoint (tCols K c3 v) (pCols L2 f v) := by
  rw [disjoint_left]; intro c ht hp
  obtain ⟨A, hvA, hAc⟩ := mem_tCols_iff.mp ht
  obtain ⟨e, hve, hfe⟩ := mem_pCols_iff.mp hp
  exact disjoint_left.mp (hf.2 A e (hAc.symm ▸ hfe)) hvA hve

private lemma card_usedCols {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hc3 : ValidC3 K c3) (hf : ValidF K L2 c3 f) (v : Pt) :
    (usedCols K L2 c3 f v).card = td K v + ac L2 f v := by
  rw [usedCols, card_union_of_disjoint (disjoint_tCols_pCols hf v), card_tCols hc3 v, card_pCols hf v]

private lemma validF_setSome {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) (c : Fin 7)
    (hfree : ∀ x ∈ e₀.1, c ∉ usedCols K L2 c3 f x) :
    ValidF K L2 c3 (Function.update f e₀ (some c)) := by
  refine ⟨?_, ?_⟩
  · intro e1 e2 hne d h1 h2
    by_cases he1 : e1 = e₀
    · subst he1
      rw [Function.update_self] at h1; rw [Function.update_of_ne hne.symm] at h2
      have hdc : c = d := Option.some.inj h1; subst hdc
      rw [disjoint_left]; intro x hx1 hx2
      exact hfree x hx1 (mem_usedCols_iff.mpr (Or.inr ⟨e2, hx2, h2⟩))
    · by_cases he2 : e2 = e₀
      · subst he2
        rw [Function.update_of_ne he1] at h1; rw [Function.update_self] at h2
        have hdc : c = d := Option.some.inj h2; subst hdc
        rw [disjoint_left]; intro x hx1 hx2
        exact hfree x hx2 (mem_usedCols_iff.mpr (Or.inr ⟨e1, hx1, h1⟩))
      · rw [Function.update_of_ne he1] at h1; rw [Function.update_of_ne he2] at h2
        exact hf.1 e1 e2 hne d h1 h2
  · intro A e hfe
    by_cases he : e = e₀
    · subst he; rw [Function.update_self] at hfe
      have hce : c = c3 A := Option.some.inj hfe
      rw [disjoint_left]; intro x hxA hxe
      exact hfree x hxe (mem_usedCols_iff.mpr (Or.inl ⟨A, hxA, hce.symm⟩))
    · rw [Function.update_of_ne he] at hfe; exact hf.2 A e hfe

private lemma validF_setNone {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) : ValidF K L2 c3 (Function.update f e₀ none) := by
  refine ⟨?_, ?_⟩
  · intro e1 e2 hne d h1 h2
    by_cases he1 : e1 = e₀
    · subst he1; simp at h1
    · by_cases he2 : e2 = e₀
      · subst he2; simp at h2
      · rw [Function.update_of_ne he1] at h1; rw [Function.update_of_ne he2] at h2
        exact hf.1 e1 e2 hne d h1 h2
  · intro A e hfe
    by_cases he : e = e₀
    · subst he; simp at hfe
    · rw [Function.update_of_ne he] at hfe; exact hf.2 A e hfe

private lemma usedCols_setNone_subset {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (e₀ : ↑L2) (v : Pt) :
    usedCols K L2 c3 (Function.update f e₀ none) v ⊆ usedCols K L2 c3 f v := by
  intro c hc
  rcases mem_usedCols_iff.mp hc with h | ⟨e, hv, hfe⟩
  · exact mem_usedCols_iff.mpr (Or.inl h)
  · by_cases he : e = e₀
    · subst he; simp at hfe
    · rw [Function.update_of_ne he] at hfe; exact mem_usedCols_iff.mpr (Or.inr ⟨e, hv, hfe⟩)

private lemma not_mem_usedCols_setNone_self {K L2 : Spc} {c3 : ↑K → Fin 7} {f : ↑L2 → Option (Fin 7)}
    (hf : ValidF K L2 c3 f) (e₀ : ↑L2) (c : Fin 7) (hfe₀ : f e₀ = some c) (v : Pt) (hv : v ∈ e₀.1) :
    c ∉ usedCols K L2 c3 (Function.update f e₀ none) v := by
  intro hc
  rcases mem_usedCols_iff.mp hc with ⟨A, hvA, hAc⟩ | ⟨e, hve, hfe⟩
  · exact disjoint_left.mp (hf.2 A e₀ (hAc.symm ▸ hfe₀)) hvA hv
  · by_cases he : e = e₀
    · subst he; simp at hfe
    · rw [Function.update_of_ne he] at hfe
      exact disjoint_left.mp (hf.1 e e₀ he c hfe hfe₀) hve hv

private lemma ac_setSome {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2) (c : Fin 7)
    (hnone : f e₀ = none) (v : Pt) :
    ac L2 (Function.update f e₀ (some c)) v = ac L2 f v + if v ∈ e₀.1 then 1 else 0 := by
  unfold ac
  by_cases hv : v ∈ e₀.1
  · rw [if_pos hv]
    have hset : (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (Function.update f e₀ (some c) e).isSome) =
        insert e₀ (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome) := by
      ext e; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases he : e = e₀
      · subst he; simp [hv, hnone]
      · simp [he]
    rw [hset, card_insert_of_notMem (by simp [hnone])]
  · rw [if_neg hv, add_zero]
    congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
    by_cases he : e = e₀
    · subst he; simp [hv]
    · simp [Function.update_of_ne he]

private lemma ac_setNone {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2)
    (hsome : (f e₀).isSome) (v : Pt) :
    ac L2 (Function.update f e₀ none) v = ac L2 f v - if v ∈ e₀.1 then 1 else 0 := by
  unfold ac
  by_cases hv : v ∈ e₀.1
  · rw [if_pos hv]
    have hset : (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (Function.update f e₀ none e).isSome) =
        (univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).erase e₀ := by
      ext e; simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases he : e = e₀
      · subst he; simp
      · simp [he]
    rw [hset, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hv, hsome⟩)]
  · rw [if_neg hv, Nat.sub_zero]
    congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
    by_cases he : e = e₀
    · subst he; simp [hv]
    · simp [Function.update_of_ne he]

private lemma absCount_setSome {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2) (c : Fin 7)
    (hnone : f e₀ = none) : absCount L2 (Function.update f e₀ (some c)) = absCount L2 f + 1 := by
  unfold absCount
  have hset : (univ.filter fun e : ↑L2 => (Function.update f e₀ (some c) e).isSome) =
      insert e₀ (univ.filter fun e : ↑L2 => (f e).isSome) := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases he : e = e₀
    · subst he; simp [hnone]
    · simp [he]
  rw [hset, card_insert_of_notMem (by simp [hnone])]

private lemma absCount_setNone {L2 : Spc} (f : ↑L2 → Option (Fin 7)) (e₀ : ↑L2)
    (hsome : (f e₀).isSome) : absCount L2 (Function.update f e₀ none) = absCount L2 f - 1 := by
  unfold absCount
  have hset : (univ.filter fun e : ↑L2 => (Function.update f e₀ none e).isSome) =
      (univ.filter fun e : ↑L2 => (f e).isSome).erase e₀ := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases he : e = e₀
    · subst he; simp
    · simp [he]
  have hm : e₀ ∈ univ.filter (fun e : ↑L2 => (f e).isSome) := mem_filter.mpr ⟨mem_univ _, hsome⟩
  rw [hset, card_erase_of_mem hm]

private lemma pair_other {e : Blk} (h2 : e.card = 2) {x : Pt} (hx : x ∈ e) :
    ∃ y : Pt, y ≠ x ∧ e = {x, y} := by
  have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hx, h2]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hymem : y ∈ e.erase x := by rw [hy]; exact mem_singleton_self y
  obtain ⟨hyx, hye⟩ := mem_erase.mp hymem
  refine ⟨y, hyx, ?_⟩
  ext z; simp only [mem_insert, mem_singleton]
  constructor
  · intro hz
    by_cases hzx : z = x
    · exact Or.inl hzx
    · have : z ∈ e.erase x := mem_erase.mpr ⟨hzx, hz⟩
      rw [hy] at this; exact Or.inr (mem_singleton.mp this)
  · rintro (rfl | rfl); exact hx; exact hye

/-! ## Section 2: `HasW9Split` is Always 6-Colorable -/

private lemma color6_of_w9_split {K C0_big C0 C1 C2 C3 : Spc}
    (hK15 : K.card = 15)
    (h3 : ∀ a ∈ K, a.card = 3)
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (hC0b_sub : C0_big ⊆ K) (hC0b_c : C0_big.card = 3)
    (hC0b_disj : ∀ a ∈ C0_big, ∀ b ∈ C0_big, a ≠ b → Disjoint a b)
    (hC0_sub : C0 ⊆ K \ C0_big) (hC1_sub : C1 ⊆ K \ C0_big)
    (hC2_sub : C2 ⊆ K \ C0_big) (hC3_sub : C3 ⊆ K \ C0_big)
    (hC0_c : C0.card = 1) (hC1_c : C1.card = 3) (hC2_c : C2.card = 3) (hC3_c : C3.card = 3)
    (hd01 : Disjoint C0 C1) (hd02 : Disjoint C0 C2) (hd03 : Disjoint C0 C3)
    (hd12 : Disjoint C1 C2) (hd13 : Disjoint C1 C3) (hd23 : Disjoint C2 C3)
    (hC1_disj : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → Disjoint a b)
    (hC2_disj : ∀ a ∈ C2, ∀ b ∈ C2, a ≠ b → Disjoint a b)
    (hC3_disj : ∀ a ∈ C3, ∀ b ∈ C3, a ≠ b → Disjoint a b)
    (hm01 : ∀ a ∈ C0, ∀ b ∈ C1, (a ∩ b).Nonempty)
    (hm02 : ∀ a ∈ C0, ∀ b ∈ C2, (a ∩ b).Nonempty)
    (hm03 : ∀ a ∈ C0, ∀ b ∈ C3, (a ∩ b).Nonempty)
    (hm12 : ∀ a ∈ C1, ∀ b ∈ C2, (a ∩ b).Nonempty)
    (hm13 : ∀ a ∈ C1, ∀ b ∈ C3, (a ∩ b).Nonempty)
    (_hm23 : ∀ a ∈ C2, ∀ b ∈ C3, (a ∩ b).Nonempty) :
    ∃ c : ↑K → Fin 6, ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hC0K : C0 ⊆ K := hC0_sub.trans sdiff_subset
  have hC1K : C1 ⊆ K := hC1_sub.trans sdiff_subset
  have hC2K : C2 ⊆ K := hC2_sub.trans sdiff_subset
  have hC3K : C3 ⊆ K := hC3_sub.trans sdiff_subset
  obtain ⟨t0, ht0eq⟩ := card_eq_one.mp hC0_c
  have ht0C0 : t0 ∈ C0 := ht0eq ▸ mem_singleton_self t0
  have ht0K : t0 ∈ K := hC0K ht0C0
  let W9 : Blk := C1.biUnion id
  have hW9_card : W9.card = 9 := by
    dsimp only [W9]
    rw [card_biUnion (t := id) (fun a ha b hb hne => hC1_disj a ha b hb hne)]
    dsimp only [id]
    calc ∑ a ∈ C1, a.card = ∑ _ ∈ C1, 3 := sum_congr rfl fun a ha => h3 a (hC1K ha)
      _ = 9 := by rw [sum_const, smul_eq_mul, hC1_c]
  -- Every block meeting all 3 blocks of C1 (card 3) is contained in W9
  have hsub_W9_of_hitC1 : ∀ a ∈ K, (∀ b ∈ C1, (a ∩ b).Nonempty) → a ⊆ W9 := fun a ha hhit => by
    have hdisj_inter : (C1 : Set Blk).PairwiseDisjoint fun b => a ∩ b := fun b1 h1 b2 h2 hne => by
      change Disjoint (a ∩ b1) (a ∩ b2)
      rw [disjoint_left]; intro x hx1 hx2
      exact disjoint_left.mp (hC1_disj b1 h1 b2 h2 hne) (mem_inter.mp hx1).2 (mem_inter.mp hx2).2
    have hsub : C1.biUnion (fun b => a ∩ b) ⊆ a := biUnion_subset.mpr fun _ _ => inter_subset_left
    have hge3 : 3 ≤ (C1.biUnion fun b => a ∩ b).card := by
      rw [card_biUnion hdisj_inter]
      calc 3 = ∑ _ ∈ C1, 1 := by rw [sum_const, smul_eq_mul, hC1_c, mul_one]
        _ ≤ ∑ b ∈ C1, (a ∩ b).card := sum_le_sum fun b hb => card_pos.mpr (hhit b hb)
    have heq := eq_of_subset_of_card_le hsub (by rw [h3 a ha]; exact hge3)
    intro x hx; rw [← heq] at hx
    obtain ⟨b, hbC1, hxb⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨b, hbC1, (mem_inter.mp hxb).2⟩
  have ht0_sub : t0 ⊆ W9 := hsub_W9_of_hitC1 t0 ht0K (hm01 t0 ht0C0)
  have hC2_subW9 : ∀ b ∈ C2, b ⊆ W9 := fun b hb =>
    hsub_W9_of_hitC1 b (hC2K hb) (fun a ha => by rw [inter_comm]; exact hm12 a ha b hb)
  have hC3_subW9 : ∀ b ∈ C3, b ⊆ W9 := fun b hb =>
    hsub_W9_of_hitC1 b (hC3K hb) (fun a ha => by rw [inter_comm]; exact hm13 a ha b hb)
  -- Every block B ∈ {C1, C2, C3} covers W9 (since each has 3 disjoint 3-blocks inside W9)
  have hcov_W9 : ∀ S : Spc, S ⊆ K → S.card = 3 → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a b) →
      (∀ a ∈ S, a ⊆ W9) → ∀ x ∈ W9, ∃ a ∈ S, x ∈ a := fun S hSK hSc hSdisj hSW9 x hx => by
    have hsub : S.biUnion id ⊆ W9 := biUnion_subset.mpr hSW9
    have hcard : (S.biUnion id).card = 9 := by
      rw [card_biUnion (t := id) (fun a ha b hb hne => hSdisj a ha b hb hne)]
      dsimp only [id]
      calc ∑ a ∈ S, a.card = ∑ _ ∈ S, 3 := sum_congr rfl fun a ha => h3 a (hSK ha)
        _ = 9 := by rw [sum_const, smul_eq_mul, hSc]
    have heq := eq_of_subset_of_card_le hsub (by rw [hW9_card, hcard])
    exact mem_biUnion.mp (heq.symm ▸ hx)
  -- Every pair {x, y} with x ∈ t0 and y ∈ W9 \ t0 is covered by C1 ∪ C2 ∪ C3!
  have hpair_W9_cov : ∀ x ∈ t0, ∀ y ∈ W9 \ t0, ∃ B ∈ C1 ∪ C2 ∪ C3, x ∈ B ∧ y ∈ B := by
    intro x hxt0 y hy
    let U := (C1 ∪ C2 ∪ C3).filter fun B => x ∈ B
    have hxW9 : x ∈ W9 := ht0_sub hxt0
    obtain ⟨B1, hB1C1, hxB1⟩ := hcov_W9 C1 hC1K hC1_c hC1_disj (fun a ha z hz => mem_biUnion.mpr ⟨a, ha, hz⟩) x hxW9
    obtain ⟨B2, hB2C2, hxB2⟩ := hcov_W9 C2 hC2K hC2_c hC2_disj hC2_subW9 x hxW9
    obtain ⟨B3, hB3C3, hxB3⟩ := hcov_W9 C3 hC3K hC3_c hC3_disj hC3_subW9 x hxW9
    have hB12 : B1 ≠ B2 := fun h => disjoint_left.mp hd12 hB1C1 (h ▸ hB2C2)
    have hB13 : B1 ≠ B3 := fun h => disjoint_left.mp hd13 hB1C1 (h ▸ hB3C3)
    have hB23 : B2 ≠ B3 := fun h => disjoint_left.mp hd23 hB2C2 (h ▸ hB3C3)
    have h3inU : ({B1, B2, B3} : Spc) ⊆ U := by
      intro B hB; rcases mem_insert.mp hB with rfl | hB'
      · exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ hB1C1), hxB1⟩
      · rcases mem_insert.mp hB' with rfl | hB''
        · exact mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ hB2C2), hxB2⟩
        · rw [mem_singleton.mp hB'']; exact mem_filter.mpr ⟨mem_union_right _ hB3C3, hxB3⟩
    have hU_subK : ∀ B ∈ U, B ∈ K ∧ B ≠ t0 ∧ B ⊆ W9 := fun B hB => by
      have hBu := (mem_filter.mp hB).1
      rcases mem_union.mp hBu with h12 | h3'
      · rcases mem_union.mp h12 with h1 | h2
        · exact ⟨hC1K h1, fun h => disjoint_left.mp hd01 ht0C0 (h ▸ h1), fun z hz => mem_biUnion.mpr ⟨B, h1, hz⟩⟩
        · exact ⟨hC2K h2, fun h => disjoint_left.mp hd02 ht0C0 (h ▸ h2), hC2_subW9 B h2⟩
      · exact ⟨hC3K h3', fun h => disjoint_left.mp hd03 ht0C0 (h ▸ h3'), hC3_subW9 B h3'⟩
    have hsub_sdiff : U.biUnion (fun B => B.erase x) ⊆ W9 \ t0 := by
      intro z hz; obtain ⟨B, hBU, hzB⟩ := mem_biUnion.mp hz
      obtain ⟨hBK, hBne, hBW9⟩ := hU_subK B hBU
      refine mem_sdiff.mpr ⟨hBW9 (mem_erase.mp hzB).2, fun hzt0 => ?_⟩
      have hsub2 : ({x, z} : Blk) ⊆ B ∩ t0 := fun q hq => by
        rcases mem_insert.mp hq with rfl | hq'
        · exact mem_inter.mpr ⟨(mem_filter.mp hBU).2, hxt0⟩
        · rw [mem_singleton.mp hq']; exact mem_inter.mpr ⟨(mem_erase.mp hzB).2, hzt0⟩
      have hc2 := card_le_card hsub2; rw [card_pair (mem_erase.mp hzB).1.symm] at hc2
      have := hlin B hBK t0 ht0K hBne; omega
    have hpw : (({B1, B2, B3} : Spc) : Set Blk).PairwiseDisjoint fun B => B.erase x := by
      intro a ha b hb hab; change Disjoint (a.erase x) (b.erase x)
      rw [disjoint_left]; intro z hz1 hz2
      have haU := h3inU ha; have hbU := h3inU hb
      have hsub2 : ({x, z} : Blk) ⊆ a ∩ b := fun q hq => by
        rcases mem_insert.mp hq with rfl | hq'
        · exact mem_inter.mpr ⟨(mem_filter.mp haU).2, (mem_filter.mp hbU).2⟩
        · rw [mem_singleton.mp hq']; exact mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩
      have hc2 := card_le_card hsub2; rw [card_pair (mem_erase.mp hz1).1.symm] at hc2
      have := hlin a (hU_subK a haU).1 b (hU_subK b hbU).1 hab; omega
    have hge6 : 6 ≤ (U.biUnion fun B => B.erase x).card := by
      calc 6 = ∑ _ ∈ ({B1, B2, B3} : Spc), 2 := by
              rw [sum_const, smul_eq_mul, card_insert_of_notMem (by simp [hB12, hB13]), card_pair hB23]
        _ = ∑ B ∈ ({B1, B2, B3} : Spc), (B.erase x).card := sum_congr rfl fun B hB => by
              rw [card_erase_of_mem (mem_filter.mp (h3inU hB)).2, h3 B (hU_subK B (h3inU hB)).1]
        _ = (({B1, B2, B3} : Spc).biUnion fun B => B.erase x).card := (card_biUnion hpw).symm
        _ ≤ (U.biUnion fun B => B.erase x).card := card_le_card (biUnion_subset_biUnion_of_subset_left _ h3inU)
    have hsd6 : (W9 \ t0).card = 6 := by rw [card_sdiff_of_subset ht0_sub, hW9_card, h3 t0 ht0K]
    have heq := eq_of_subset_of_card_le hsub_sdiff (by omega)
    obtain ⟨B, hBU, hyB⟩ := mem_biUnion.mp (heq.symm ▸ hy)
    exact ⟨B, (mem_filter.mp hBU).1, (mem_filter.mp hBU).2, (mem_erase.mp hyB).2⟩
  -- Let Rem = K \ (C0_big ∪ C0 ∪ C1 ∪ C2 ∪ C3), card = 2
  let Base := C0_big ∪ C0 ∪ C1 ∪ C2 ∪ C3
  have hBase_sub : Base ⊆ K := union_subset (union_subset (union_subset (union_subset hC0b_sub hC0K) hC1K) hC2K) hC3K
  have hdisj_b : ∀ S : Spc, S ⊆ K \ C0_big → Disjoint C0_big S := fun S hS =>
    disjoint_left.mpr fun a ha1 ha2 => (mem_sdiff.mp (hS ha2)).2 ha1
  have hBase_card : Base.card = 13 := by
    dsimp only [Base]
    have h0 : Disjoint C0_big C0 := hdisj_b C0 hC0_sub
    have h1 : Disjoint (C0_big ∪ C0) C1 := disjoint_union_left.mpr ⟨hdisj_b C1 hC1_sub, hd01⟩
    have h2 : Disjoint (C0_big ∪ C0 ∪ C1) C2 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_b C2 hC2_sub, hd02⟩, hd12⟩
    have h3' : Disjoint (C0_big ∪ C0 ∪ C1 ∪ C2) C3 :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_b C3 hC3_sub, hd03⟩, hd13⟩, hd23⟩
    rw [card_union_of_disjoint h3', card_union_of_disjoint h2, card_union_of_disjoint h1,
      card_union_of_disjoint h0, hC0b_c, hC0_c, hC1_c, hC2_c, hC3_c]
  have hRem_card : (K \ Base).card = 2 := by rw [card_sdiff_of_subset hBase_sub, hK15, hBase_card]
  obtain ⟨R1, R2, hR12, hRem_eq⟩ := card_eq_two.mp hRem_card
  have hR1_in : R1 ∈ K \ Base := hRem_eq ▸ mem_insert_self R1 {R2}
  have hR2_in : R2 ∈ K \ Base := hRem_eq ▸ mem_insert_of_mem (mem_singleton_self R2)
  -- Helper: build a 6-coloring from 6 covering pairwise-disjoint classes
  have hmk6 : ∀ (S0 S1 S2 S3 S4 S5 : Spc),
      K ⊆ S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 →
      (∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → Disjoint a b) →
      (∀ a ∈ S1, ∀ b ∈ S1, a ≠ b → Disjoint a b) →
      (∀ a ∈ S2, ∀ b ∈ S2, a ≠ b → Disjoint a b) →
      (∀ a ∈ S3, ∀ b ∈ S3, a ≠ b → Disjoint a b) →
      (∀ a ∈ S4, ∀ b ∈ S4, a ≠ b → Disjoint a b) →
      (∀ a ∈ S5, ∀ b ∈ S5, a ≠ b → Disjoint a b) →
      ∃ c : ↑K → Fin 6, ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro S0 S1 S2 S3 S4 S5 hcov d0 d1 d2 d3 d4 d5
    let col : Blk → Fin 6 := fun a =>
      if a ∈ S0 then 0 else if a ∈ S1 then 1 else if a ∈ S2 then 2
      else if a ∈ S3 then 3 else if a ∈ S4 then 4 else 5
    refine ⟨fun A => col A.1, fun A B hne hmeet hEq => ?_⟩
    have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    have hnotd : ¬ Disjoint A.1 B.1 := fun hd => by
      obtain ⟨x, hx⟩ := hmeet; exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
    have hA := hcov A.2; have hB := hcov B.2
    have hcol_eq : ∀ x ∈ K,
        (col x = 0 → x ∈ S0) ∧ (col x = 1 → x ∈ S1) ∧ (col x = 2 → x ∈ S2) ∧
        (col x = 3 → x ∈ S3) ∧ (col x = 4 → x ∈ S4) ∧ (col x = 5 → x ∈ S5) := fun x hx => by
      have hxc := hcov hx
      dsimp only [col]
      split_ifs with h0 h1 h2 h3' h4
      · exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2,
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => h3', fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => h4, fun h => absurd h (by decide)⟩
      · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
        simp only [mem_union] at hxc
        rcases hxc with ((((h | h) | h) | h) | h) | h
        · exact absurd h h0
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd h h3'
        · exact absurd h h4
        · exact h
    have hcA := hcol_eq A.1 A.2; have hcB := hcol_eq B.1 B.2
    have hEq' : col A.1 = col B.1 := hEq
    generalize hc : col A.1 = c at hEq' hcA
    have hEqB : col B.1 = c := hEq'.symm
    fin_cases c
    · exact hnotd (d0 A.1 (hcA.1 rfl) B.1 (hcB.1 hEqB) hAB)
    · exact hnotd (d1 A.1 (hcA.2.1 rfl) B.1 (hcB.2.1 hEqB) hAB)
    · exact hnotd (d2 A.1 (hcA.2.2.1 rfl) B.1 (hcB.2.2.1 hEqB) hAB)
    · exact hnotd (d3 A.1 (hcA.2.2.2.1 rfl) B.1 (hcB.2.2.2.1 hEqB) hAB)
    · exact hnotd (d4 A.1 (hcA.2.2.2.2.1 rfl) B.1 (hcB.2.2.2.2.1 hEqB) hAB)
    · exact hnotd (d5 A.1 (hcA.2.2.2.2.2 rfl) B.1 (hcB.2.2.2.2.2 hEqB) hAB)
  have hK_part : ∀ a ∈ K, a ∈ C0_big ∨ a ∈ C0 ∨ a ∈ C1 ∨ a ∈ C2 ∨ a ∈ C3 ∨ a = R1 ∨ a = R2 := fun a ha => by
    by_cases hB : a ∈ Base
    · simp only [Base, mem_union] at hB
      rcases hB with (((h | h) | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · have haRem : a ∈ K \ Base := mem_sdiff.mpr ⟨ha, hB⟩
      rw [hRem_eq] at haRem; rcases mem_insert.mp haRem with rfl | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp h2))))))
  have hsing_disj : ∀ x : Blk, ∀ a ∈ ({x} : Spc), ∀ b ∈ ({x} : Spc), a ≠ b → Disjoint a b := fun x a ha b hb hne =>
    absurd ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm) hne
  have hpair_disj : ∀ x y : Blk, Disjoint x y → ∀ a ∈ ({x, y} : Spc), ∀ b ∈ ({x, y} : Spc), a ≠ b → Disjoint a b :=
    fun x y hxy a ha b hb hne => by
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hne
      · rw [mem_singleton.mp hb']; exact hxy
      · rw [mem_singleton.mp ha']; exact hxy.symm
      · exact absurd ((mem_singleton.mp ha').trans (mem_singleton.mp hb').symm) hne
  -- Easy cases: R1 disjoint R2, or R1 disjoint t0, or R2 disjoint t0
  by_cases hdR12 : Disjoint R1 R2
  · exact hmk6 C0_big C0 C1 C2 C3 {R1, R2}
      (fun a ha => by
        simp only [mem_union, mem_insert, mem_singleton]
        rcases hK_part a ha with h | h | h | h | h | rfl | rfl
        · simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
        · simp
        · simp)
      hC0b_disj (ht0eq ▸ hsing_disj t0) hC1_disj hC2_disj hC3_disj (hpair_disj R1 R2 hdR12)
  by_cases hdR1t0 : Disjoint R1 t0
  · exact hmk6 C0_big {t0, R1} C1 C2 C3 {R2}
      (fun a ha => by
        simp only [mem_union, mem_insert, mem_singleton]
        rcases hK_part a ha with h | h | h | h | h | rfl | rfl
        · simp [h]
        · rw [ht0eq, mem_singleton] at h; simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
        · simp
        · simp)
      hC0b_disj (hpair_disj t0 R1 hdR1t0.symm) hC1_disj hC2_disj hC3_disj (hsing_disj R2)
  by_cases hdR2t0 : Disjoint R2 t0
  · exact hmk6 C0_big {t0, R2} C1 C2 C3 {R1}
      (fun a ha => by
        simp only [mem_union, mem_insert, mem_singleton]
        rcases hK_part a ha with h | h | h | h | h | rfl | rfl
        · simp [h]
        · rw [ht0eq, mem_singleton] at h; simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
        · simp
        · simp)
      hC0b_disj (hpair_disj t0 R2 hdR2t0.symm) hC1_disj hC2_disj hC3_disj (hsing_disj R1)
  -- Hard case: R1 meets t0 at a1, R2 meets t0 at a2, so R_i ∩ W9 = {a_i}, |R_i \ W9| = 2 in V3 (size 3)
  have hR_inter_W9 : ∀ R ∈ K \ Base, ¬ Disjoint R t0 →
      ∃ a ∈ t0, R ∩ W9 = {a} ∧ (R \ W9).card = 2 := by
    intro R hR hnd
    have hRK : R ∈ K := (mem_sdiff.mp hR).1
    have hRnotB : R ∉ Base := (mem_sdiff.mp hR).2
    have hne : (R ∩ t0).Nonempty := by
      by_contra hemp; exact hnd (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hemp))
    obtain ⟨a, ha⟩ := hne
    have haR := (mem_inter.mp ha).1; have hat0 := (mem_inter.mp ha).2
    have hRne_t0 : R ≠ t0 := fun h => hRnotB (by simp only [Base, mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr (h ▸ ht0C0)))))
    have hRW9 : R ∩ W9 = {a} := by
      ext y; simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hyR, hyW9⟩
        by_contra hya
        by_cases hyt0 : y ∈ t0
        · have hsub2 : ({a, y} : Blk) ⊆ R ∩ t0 := fun q hq => by
            rcases mem_insert.mp hq with rfl | hq'
            · exact mem_inter.mpr ⟨haR, hat0⟩
            · rw [mem_singleton.mp hq']; exact mem_inter.mpr ⟨hyR, hyt0⟩
          have hc2 := card_le_card hsub2; rw [card_pair (Ne.symm hya)] at hc2
          have := hlin R hRK t0 ht0K hRne_t0; omega
        · obtain ⟨B, hBu, haB, hyB⟩ := hpair_W9_cov a hat0 y (mem_sdiff.mpr ⟨hyW9, hyt0⟩)
          have hBK : B ∈ K := by
            rcases mem_union.mp hBu with h12 | h3'
            · rcases mem_union.mp h12 with h1 | h2; exact hC1K h1; exact hC2K h2
            · exact hC3K h3'
          have hRneB : R ≠ B := fun h => hRnotB (by
            simp only [Base, mem_union]; rcases mem_union.mp hBu with h12 | h3'
            · rcases mem_union.mp h12 with h1 | h2; exact Or.inl (Or.inl (Or.inr (h ▸ h1))); exact Or.inl (Or.inr (h ▸ h2))
            · exact Or.inr (h ▸ h3'))
          have hsub2 : ({a, y} : Blk) ⊆ R ∩ B := fun q hq => by
            rcases mem_insert.mp hq with rfl | hq'
            · exact mem_inter.mpr ⟨haR, haB⟩
            · rw [mem_singleton.mp hq']; exact mem_inter.mpr ⟨hyR, hyB⟩
          have hc2 := card_le_card hsub2; rw [card_pair (Ne.symm hya)] at hc2
          have := hlin R hRK B hBK hRneB; omega
      · intro h; rw [h]; exact ⟨haR, ht0_sub hat0⟩
    have hsd2 : (R \ W9).card = 2 := by
      have hs := card_sdiff_add_card_inter R W9
      rw [hRW9, card_singleton, h3 R hRK] at hs; omega
    exact ⟨a, hat0, hRW9, hsd2⟩
  obtain ⟨a1, ha1t0, hR1W9, hR1out⟩ := hR_inter_W9 R1 hR1_in hdR1t0
  obtain ⟨a2, ha2t0, hR2W9, hR2out⟩ := hR_inter_W9 R2 hR2_in hdR2t0
  -- R1 \ W9 and R2 \ W9 both have card 2 inside univ \ W9 (card 3), so they intersect!
  have hout_meet : ((R1 \ W9) ∩ (R2 \ W9)).Nonempty := card_pos.mp (by
    have hsub : (R1 \ W9) ∪ (R2 \ W9) ⊆ univ \ W9 := union_subset (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
      (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
    have hle3 : ((R1 \ W9) ∪ (R2 \ W9)).card ≤ 3 :=
      (card_le_card hsub).trans (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hW9_card])
    have hu := card_union_add_card_inter (R1 \ W9) (R2 \ W9)
    omega)
  obtain ⟨z0, hz0⟩ := hout_meet
  have hz0_notW9 : z0 ∉ W9 := (mem_sdiff.mp (mem_inter.mp hz0).1).2
  have ha12 : a1 ≠ a2 := fun h => by
    have ha1_in : a1 ∈ R1 ∩ R2 := mem_inter.mpr ⟨(mem_inter.mp (hR1W9.symm ▸ mem_singleton_self a1)).1,
      (mem_inter.mp (by rw [h, hR2W9]; exact mem_singleton_self a2)).1⟩
    have hz0_in : z0 ∈ R1 ∩ R2 := mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz0).1).1,
      (mem_sdiff.mp (mem_inter.mp hz0).2).1⟩
    have ha1z0 : a1 ≠ z0 := fun h' => hz0_notW9 (h' ▸ ht0_sub ha1t0)
    have hsub2 : ({a1, z0} : Blk) ⊆ R1 ∩ R2 := fun q hq => by
      rcases mem_insert.mp hq with rfl | hq'; exact ha1_in; rw [mem_singleton.mp hq']; exact hz0_in
    have hc2 := card_le_card hsub2; rw [card_pair ha1z0] at hc2
    have := hlin R1 (mem_sdiff.mp hR1_in).1 R2 (mem_sdiff.mp hR2_in).1 hR12; omega
  -- Pick B2 ∈ C1 containing a2: then R1 disjoint B2, and R2 disjoint every B ∈ C1.erase B2!
  obtain ⟨B2, hB2C1, ha2B2⟩ := hcov_W9 C1 hC1K hC1_c hC1_disj (fun a ha z hz => mem_biUnion.mpr ⟨a, ha, hz⟩) a2 (ht0_sub ha2t0)
  have hR1_disj_B2 : Disjoint R1 B2 := by
    rw [disjoint_left]; intro x hxR1 hxB2
    have hxW9 : x ∈ W9 := mem_biUnion.mpr ⟨B2, hB2C1, hxB2⟩
    have hxa1 : x = a1 := mem_singleton.mp (hR1W9 ▸ mem_inter.mpr ⟨hxR1, hxW9⟩)
    have hsub2 : ({a1, a2} : Blk) ⊆ B2 ∩ t0 := fun q hq => by
      rcases mem_insert.mp hq with rfl | hq'
      · exact mem_inter.mpr ⟨hxa1 ▸ hxB2, ha1t0⟩
      · rw [mem_singleton.mp hq']; exact mem_inter.mpr ⟨ha2B2, ha2t0⟩
    have hc2 := card_le_card hsub2; rw [card_pair ha12] at hc2
    have hB2ne : B2 ≠ t0 := fun h => disjoint_left.mp hd01 ht0C0 (h ▸ hB2C1)
    have := hlin B2 (hC1K hB2C1) t0 ht0K hB2ne; omega
  have hR2_disj_er : ∀ B ∈ C1.erase B2, Disjoint R2 B := fun B hB => by
    rw [disjoint_left]; intro x hxR2 hxB
    have hBC1 : B ∈ C1 := (mem_erase.mp hB).2
    have hBne : B ≠ B2 := (mem_erase.mp hB).1
    have hxW9 : x ∈ W9 := mem_biUnion.mpr ⟨B, hBC1, hxB⟩
    have hxa2 : x = a2 := mem_singleton.mp (hR2W9 ▸ mem_inter.mpr ⟨hxR2, hxW9⟩)
    exact disjoint_left.mp (hC1_disj B hBC1 B2 hB2C1 hBne) (hxa2 ▸ hxB) ha2B2
  exact hmk6 C0_big C0 C2 C3 {R1, B2} (insert R2 (C1.erase B2))
    (fun a ha => by
      simp only [mem_union, mem_insert, mem_singleton, mem_erase]
      rcases hK_part a ha with h | h | h | h | h | rfl | rfl
      · simp [h]
      · simp [h]
      · by_cases hB2eq : a = B2 <;> simp [h, hB2eq]
      · simp [h]
      · simp [h]
      · simp
      · simp)
    hC0b_disj (ht0eq ▸ hsing_disj t0) hC2_disj hC3_disj (hpair_disj R1 B2 hR1_disj_B2)
    (fun a ha b hb hne => by
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact hR2_disj_er b hb'
      · exact (hR2_disj_er a ha').symm
      · exact hC1_disj a (mem_erase.mp ha').2 b (mem_erase.mp hb').2 hne)

/-! ## Section 3: Phase 2 — No Tight Cycle when `13 ≤ K.card` -/


private lemma allRange60_spec (n : Nat) (p : Nat → Bool) (h : E19Farkas60.allRange n p = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [E19Farkas60.allRange, Bool.and_eq_true] at h
    intro k hk
    by_cases hlt : k < m
    · exact ih h.1 k hlt
    · have hk_eq : k = m := by omega
      subst hk_eq; exact h.2

/-- Pair-counting bound: for any `S : Finset Pt` and `K' ⊆ K` of 3-sets with pairwise intersection ≤ 1,
`2 * ∑ v ∈ S, (K'.filter (v ∈ ·)).card ≤ S.card.choose 2 + 3 * K'.card`. -/
theorem pair_bound_subset {K K' : Finset (Finset (Fin 12))} (hK' : K' ⊆ K)
    (h3 : ∀ a ∈ K, a.card = 3) (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (S : Finset Pt) :
    2 * (∑ v ∈ S, (K'.filter fun T => v ∈ T).card) ≤ S.card.choose 2 + 3 * K'.card := by
  have hswap : ∑ v ∈ S, (K'.filter fun T => v ∈ T).card = ∑ T ∈ K', (T ∩ S).card := by
    calc ∑ v ∈ S, (K'.filter fun T => v ∈ T).card
        = ∑ v ∈ S, ∑ T ∈ K', if v ∈ T then 1 else 0 := sum_congr rfl fun _ _ => by rw [← card_filter]
      _ = ∑ T ∈ K', ∑ v ∈ S, if v ∈ T then 1 else 0 := sum_comm
      _ = ∑ T ∈ K', (T ∩ S).card := sum_congr rfl fun T _ => by
          rw [← card_filter]; congr 1; ext v; simp [mem_filter, mem_inter, and_comm]
  have hperT : ∀ T ∈ K', 2 * (T ∩ S).card ≤ ((T ∩ S).powersetCard 2).card + 3 := fun T hT => by
    rw [card_powersetCard]
    have hle3 : (T ∩ S).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [h3 T (hK' hT)])
    set a := (T ∩ S).card
    interval_cases a <;> decide
  have hdisj : Set.PairwiseDisjoint (K' : Set Blk) (fun T => (T ∩ S).powersetCard 2) := by
    intro T1 hT1 T2 hT2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨hp1s, hp1c⟩ := mem_powersetCard.mp hp1
    obtain ⟨hp2s, _⟩ := mem_powersetCard.mp hp2
    have hsub : p ⊆ T1 ∩ T2 := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp (hp1s hx)).1, (mem_inter.mp (hp2s hx)).1⟩
    have hle1 := hlin T1 (hK' hT1) T2 (hK' hT2) hne
    have hge2 : 2 ≤ (T1 ∩ T2).card := hp1c ▸ card_le_card hsub
    omega
  have hbi_sub : K'.biUnion (fun T => (T ∩ S).powersetCard 2) ⊆ S.powersetCard 2 := by
    intro p hp; obtain ⟨T, _, hpT⟩ := mem_biUnion.mp hp
    obtain ⟨hps, hpc⟩ := mem_powersetCard.mp hpT
    exact mem_powersetCard.mpr ⟨hps.trans inter_subset_right, hpc⟩
  have hsum_pairs : ∑ T ∈ K', ((T ∩ S).powersetCard 2).card ≤ S.card.choose 2 := by
    rw [← card_biUnion hdisj, ← card_powersetCard]
    exact card_le_card hbi_sub
  rw [hswap, mul_sum]
  calc ∑ T ∈ K', 2 * (T ∩ S).card
      ≤ ∑ T ∈ K', (((T ∩ S).powersetCard 2).card + 3) := sum_le_sum hperT
    _ = (∑ T ∈ K', ((T ∩ S).powersetCard 2).card) + 3 * K'.card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    _ ≤ S.card.choose 2 + 3 * K'.card := by omega

theorem int_mul_le {w a b : ℤ} (hw : 0 ≤ w) (hab : a ≤ b) : w * a ≤ w * b :=
  mul_le_mul_of_nonneg_left hab hw

/- ### Farkas Bridge 1: Case `(7, 0)` -/
theorem farkas70_contra
    (N R5 R6 : Finset (Fin 12))
    (hN_card : N.card = 7) (hR5_card : R5.card = 2) (hR6_card : R6.card = 2)
    (hdN5 : Disjoint N R5) (hdN6 : Disjoint N R6) (hd56 : Disjoint R5 R6)
    (tdF pF t5 a5 t6 a6 crit : Fin 12 → ℕ)
    (dm mF m5 m6 : ℕ)
    (hdm : dm < 3) (hmF : mF < 12) (hm5_lo : 1 ≤ m5) (hm5_hi : m5 ≤ 4) (hm6_lo : 1 ≤ m6) (hm6_hi : m6 ≤ 4)
    (hK13 : 13 ≤ mF + m5 + m6) (hK15 : mF + m5 + m6 ≤ 15)
    (hbal : (if mF > 10 then 1 else 0) + (if m5 > 2 then 1 else 0) + (if m6 > 2 then 1 else 0) ≤ 1)
    (hvalid : ∀ (gi : ℕ) (S : Finset (Fin 12)),
      (gi = 0 ∧ S = N) ∨ (gi = 1 ∧ S = R5) ∨ (gi = 2 ∧ S = R6) →
      ∀ v ∈ S,
        tdF v ≤ 5 ∧ pF v ≤ 5 ∧ (gi = 0 → tdF v + pF v = 5) ∧ tdF v + pF v ≤ 5 ∧
        t5 v ≤ 1 ∧ a5 v ≤ 1 ∧ t5 v + a5 v ≤ 1 ∧ (gi = 1 → t5 v = 1 ∧ a5 v = 0) ∧
        t6 v ≤ 1 ∧ a6 v ≤ 1 ∧ t6 v + a6 v ≤ 1 ∧ (gi = 2 → t6 v = 1 ∧ a6 v = 0) ∧
        2 ≤ tdF v + t5 v + t6 v ∧ tdF v + t5 v + t6 v ≤ 5 ∧
        (tdF v + t5 v + t6 v) + (pF v + a5 v + a6 v) ≤ 7 ∧
        2 * (tdF v + t5 v + t6 v) + (pF v + a5 v + a6 v) ≤ 11 ∧
        (gi = 0 → 2 * (tdF v + t5 v + t6 v) + 1 + (pF v + a5 v + a6 v) ≤ 11) ∧
        crit v ≤ 1 ∧ (crit v = 1 → tdF v + t5 v + t6 v = 2 ∧ pF v + a5 v + a6 v ≤ 2) ∧
        (crit v = 1 → gi ≠ 0 → 2 ≤ pF v + a5 v + a6 v → dm ≠ 2))
    (heq_tdF : ∑ v ∈ N ∪ (R5 ∪ R6), tdF v = 3 * mF)
    (heq_t5 : ∑ v ∈ N ∪ (R5 ∪ R6), t5 v = 3 * m5 - 1)
    (heq_t6 : ∑ v ∈ N ∪ (R5 ∪ R6), t6 v = 3 * m6 - 1)
    (hub_is5 : ∑ v ∈ N, (if tdF v + t5 v + t6 v = 5 then (1 : ℤ) else 0) ≤
      if dm = 0 then 1 else if dm = 1 then 2 else 7)
    (hub_c2 : ∑ v ∈ R5 ∪ R6, (if crit v = 1 ∧ 2 ≤ pF v + a5 v + a6 v then (1 : ℤ) else 0) ≤
      if dm = 0 then 4 else if dm = 1 then 1 else 0)
    (hub_t6R5 : ∑ v ∈ R5, (t6 v : ℤ) ≤ (m6 : ℤ) - 1)
    (hub_t5R6 : ∑ v ∈ R6, (t5 v : ℤ) ≤ (m5 : ℤ) - 1)
    (hub_a5 : ∑ v ∈ N ∪ (R5 ∪ R6), ((a5 v : ℤ) - 2 * if crit v = 1 then (a5 v : ℤ) else 0) ≤ 0)
    (hub_a6 : ∑ v ∈ N ∪ (R5 ∪ R6), ((a6 v : ℤ) - 2 * if crit v = 1 then (a6 v : ℤ) else 0) ≤ 0)
    (hub_pm0 : (∑ v ∈ N, (pF v : ℤ)) +
      (∑ v ∈ R5 ∪ R6, if crit v = 0 then (pF v : ℤ) else -(pF v : ℤ)) ≤ 0)
    (hub_h5 : (∑ v ∈ N, if t5 v + a5 v = 0 then (pF v : ℤ) else 0) +
      (∑ v ∈ R5 ∪ R6, if crit v = 1 ∧ t5 v + a5 v = 1 then -(pF v : ℤ) else 0) ≤ 0)
    (hub_h6 : (∑ v ∈ N, if t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
      (∑ v ∈ R5 ∪ R6, if crit v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) ≤ 0)
    (hub_h56 : (∑ v ∈ N, if t5 v + a5 v = 0 ∧ t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
      (∑ v ∈ R5 ∪ R6, if crit v = 1 ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) ≤ 0)
    (hub_ntd : ∑ v ∈ N, (2 * (tdF v + t5 v + t6 v) : ℤ) ≤ (21 + 3 * (mF + m5 + m6 - 2) : ℤ))
    (hub_ntdF : ∑ v ∈ N, (2 * tdF v : ℤ) ≤ (21 + 3 * mF : ℤ)) :
    False := by
  have hcase := E19Farkas70.allRange_spec 3 _ E19Farkas70.ok_cases70 dm hdm
  have hcase := E19Farkas70.allRange_spec 12 _ hcase mF hmF
  have hcase := E19Farkas70.allRange_spec 4 _ hcase (m5 - 1) (by omega)
  have hcase := E19Farkas70.allRange_spec 4 _ hcase (m6 - 1) (by omega)
  have hm5eq : m5 - 1 + 1 = m5 := by omega
  have hm6eq : m6 - 1 + 1 = m6 := by omega
  rw [hm5eq, hm6eq] at hcase
  unfold E19Farkas70.check70Case at hcase
  dsimp only at hcase
  rw [if_neg (by intro h; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; omega),
      if_neg (by omega)] at hcase
  set k := ((dm * 12 + mF) * 5 + m5) * 5 + m6
  rcases hlu : E19Farkas70.lookup70 k with ⟨wi, ui, m0, m1, m2⟩
  rw [hlu] at hcase
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hcase
  obtain ⟨⟨⟨hwi_lt, hui_lt⟩, hudm_eq⟩, hrhs_lt⟩ := hcase
  set w := E19Farkas70.w70 wi
  have hnn := E19Farkas70.allRange_spec 3 _ E19Farkas70.ok_w70_nonneg wi hwi_lt
  simp only [E19Farkas70.w70Nonneg, Bool.and_eq_true, decide_eq_true_eq] at hnn
  have hmin_item := E19Farkas70.allRange_spec 9 _ E19Farkas70.ok_mins70 ui hui_lt
  simp only [E19Farkas70.check70MinItem, hudm_eq, Bool.and_eq_true] at hmin_item
  have hdot_ge : ∀ (gi : ℕ) (S : Finset Pt) (mv : ℤ),
      ((gi = 0 ∧ S = N ∧ mv = m0) ∨ (gi = 1 ∧ S = R5 ∧ mv = m1) ∨ (gi = 2 ∧ S = R6 ∧ mv = m2)) →
      ∀ v ∈ S, mv ≤ E19Farkas70.dot70 w gi (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
    intro gi S mv hS v hv
    have hchk : E19Farkas70.check70Group w gi dm mv = true := by
      rcases hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hmin_item.1.1
      · exact hmin_item.1.2
      · exact hmin_item.2
    have hval := hvalid gi S (by rcases hS with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp) v hv
    unfold E19Farkas70.check70Group at hchk
    have h1 := E19Farkas70.allRange_spec 6 _ hchk (tdF v) (by omega)
    have h2 := E19Farkas70.allRange_spec 6 _ h1 (pF v) (by omega)
    have hc1 : ((gi == 0 && tdF v + pF v != 5) || tdF v + pF v > 5) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_false_iff_not]
      exact ⟨by by_cases hg : gi = 0; exact Or.inr (hval.2.2.1 hg); exact Or.inl hg, by omega⟩
    rw [if_neg (by simp [hc1])] at h2
    have h3 := E19Farkas70.allRange_spec 2 _ h2 (t5 v) (by omega)
    have h4 := E19Farkas70.allRange_spec 2 _ h3 (a5 v) (by omega)
    have hc2 : ((gi == 1 && (t5 v != 1 || a5 v != 0)) || t5 v + a5 v > 1) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_false_iff_not]
      exact ⟨by by_cases hg : gi = 1; exact Or.inr (hval.2.2.2.2.2.2.2.1 hg); exact Or.inl hg, by omega⟩
    rw [if_neg (by simp [hc2])] at h4
    have h5 := E19Farkas70.allRange_spec 2 _ h4 (t6 v) (by omega)
    have h6 := E19Farkas70.allRange_spec 2 _ h5 (a6 v) (by omega)
    have hc3 : ((gi == 2 && (t6 v != 1 || a6 v != 0)) || t6 v + a6 v > 1) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_false_iff_not]
      exact ⟨by by_cases hg : gi = 2; exact Or.inr (hval.2.2.2.2.2.2.2.2.2.2.2.1 hg); exact Or.inl hg, by omega⟩
    rw [if_neg (by simp [hc3])] at h6
    rw [if_neg (by intro h; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; omega)] at h6
    have hc5 : (gi == 0 && 2 * (tdF v + t5 v + t6 v) + 1 + (pF v + a5 v + a6 v) > 11) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      by_cases hg : gi = 0; exact Or.inr (by have := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hg; omega); exact Or.inl hg
    rw [if_neg (by simp [hc5])] at h6
    have h7 := E19Farkas70.allRange_spec 2 _ h6 (crit v) (by omega)
    rw [if_neg (by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      intro ⟨hc, hbad⟩; have := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc; rcases hbad with h' | h' <;> omega)] at h7
    rw [if_neg (by
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
      intro ⟨⟨⟨hc, hg⟩, ha⟩, hdm2⟩; exact hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hc hg ha hdm2)] at h7
    exact of_decide_eq_true h7
  have hsum_lo : 7 * m0 + 2 * m1 + 2 * m2 ≤
      (∑ v ∈ N, E19Farkas70.dot70 w 0 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R5, E19Farkas70.dot70 w 1 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R6, E19Farkas70.dot70 w 2 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) := by
    have h0 : 7 * m0 ≤ ∑ v ∈ N, E19Farkas70.dot70 w 0 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
      calc 7 * m0 = ∑ _ ∈ N, m0 := by rw [sum_const, hN_card]; norm_num
        _ ≤ _ := sum_le_sum fun v hv => hdot_ge 0 N m0 (Or.inl ⟨rfl, rfl, rfl⟩) v hv
    have h1 : 2 * m1 ≤ ∑ v ∈ R5, E19Farkas70.dot70 w 1 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
      calc 2 * m1 = ∑ _ ∈ R5, m1 := by rw [sum_const, hR5_card]; norm_num
        _ ≤ _ := sum_le_sum fun v hv => hdot_ge 1 R5 m1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) v hv
    have h2 : 2 * m2 ≤ ∑ v ∈ R6, E19Farkas70.dot70 w 2 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
      calc 2 * m2 = ∑ _ ∈ R6, m2 := by rw [sum_const, hR6_card]; norm_num
        _ ≤ _ := sum_le_sum fun v hv => hdot_ge 2 R6 m2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) v hv
    omega
  have hdN56 : Disjoint N (R5 ∪ R6) := disjoint_union_right.mpr ⟨hdN5, hdN6⟩
  have hU_split : ∀ g : Pt → ℤ, (∑ v ∈ N, g v) + (∑ v ∈ R5, g v) + (∑ v ∈ R6, g v) = ∑ v ∈ N ∪ (R5 ∪ R6), g v := fun g => by
    rw [sum_union hdN56, sum_union hd56]; ring
  have hR_split : ∀ g : Pt → ℤ, (∑ v ∈ R5, g v) + (∑ v ∈ R6, g v) = ∑ v ∈ R5 ∪ R6, g v := fun g => by
    rw [sum_union hd56]
  have hsum_hi :
      (∑ v ∈ N, E19Farkas70.dot70 w 0 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R5, E19Farkas70.dot70 w 1 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R6, E19Farkas70.dot70 w 2 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) ≤
      E19Farkas70.rhs70 w dm mF m5 m6 := by
    have hb01 : (0 == 1) = false := rfl; have hb02 : (0 == 2) = false := rfl
    have hb10 : (1 == 0) = false := rfl; have hb12 : (1 == 2) = false := rfl
    have hb20 : (2 == 0) = false := rfl; have hb21 : (2 == 1) = false := rfl
    have hn00 : (0 != 0) = false := rfl; have hn10 : (1 != 0) = true := rfl; have hn20 : (2 != 0) = true := rfl
    simp only [E19Farkas70.dot70, E19Farkas70.rhs70, Int.ofNat_eq_coe,
      hb01, hb02, hb10, hb12, hb20, hb21, hn00, hn10, hn20,
      beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      sum_add_distrib, ← mul_sum, sum_const_zero, mul_zero, add_zero, zero_add]
    have he0 : ∑ v ∈ N, (tdF v : ℤ) + ∑ v ∈ R5, (tdF v : ℤ) + ∑ v ∈ R6, (tdF v : ℤ) = (3 * mF : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_tdF
    have he1 : ∑ v ∈ N, (t5 v : ℤ) + ∑ v ∈ R5, (t5 v : ℤ) + ∑ v ∈ R6, (t5 v : ℤ) = ((3 * m5 - 1 : ℕ) : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_t5
    have he2 : ∑ v ∈ N, (t6 v : ℤ) + ∑ v ∈ R5, (t6 v : ℤ) + ∑ v ∈ R6, (t6 v : ℤ) = ((3 * m6 - 1 : ℕ) : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_t6
    have hu0 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.1 hub_is5
    have hu1 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1.2 hub_c2
    have hu2 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.2 hub_t6R5
    have hu3 := int_mul_le hnn.1.1.1.1.1.1.1.1.2 hub_t5R6
    have hu4 := int_mul_le hnn.1.1.1.1.1.1.1.2 hub_a5
    have hu5 := int_mul_le hnn.1.1.1.1.1.1.2 hub_a6
    have hu6 := int_mul_le hnn.1.1.1.1.1.2 hub_pm0
    have hu7 := int_mul_le hnn.1.1.1.1.2 hub_h5
    have hu8 := int_mul_le hnn.1.1.1.2 hub_h6
    have hu9 := int_mul_le hnn.1.1.2 hub_h56
    have hu10 := int_mul_le hnn.1.2 hub_ntd
    have hu11 := int_mul_le hnn.2 hub_ntdF
    have hnorm_is5 : ∑ v ∈ N, (if (tdF v + t5 v + t6 v == 5) = true then (1 : ℤ) else 0) =
        ∑ v ∈ N, if tdF v + t5 v + t6 v = 5 then (1 : ℤ) else 0 :=
      sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hnorm_c2 : (∑ v ∈ R5, if (crit v == 1 && decide (pF v + a5 v + a6 v ≥ 2)) = true then (1 : ℤ) else 0) +
        (∑ v ∈ R6, if (crit v == 1 && decide (pF v + a5 v + a6 v ≥ 2)) = true then (1 : ℤ) else 0) =
        ∑ v ∈ R5 ∪ R6, if crit v = 1 ∧ 2 ≤ pF v + a5 v + a6 v then (1 : ℤ) else 0 := by
      rw [hR_split]; exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
    have hnorm_a5 : (∑ v ∈ N, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) +
        (∑ v ∈ R5, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) +
        (∑ v ∈ R6, ((a5 v : ℤ) - 2 * if (crit v == 1) = true then (a5 v : ℤ) else 0)) =
        ∑ v ∈ N ∪ (R5 ∪ R6), ((a5 v : ℤ) - 2 * if crit v = 1 then (a5 v : ℤ) else 0) := by
      rw [hU_split]; exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hnorm_a6 : (∑ v ∈ N, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) +
        (∑ v ∈ R5, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) +
        (∑ v ∈ R6, ((a6 v : ℤ) - 2 * if (crit v == 1) = true then (a6 v : ℤ) else 0)) =
        ∑ v ∈ N ∪ (R5 ∪ R6), ((a6 v : ℤ) - 2 * if crit v = 1 then (a6 v : ℤ) else 0) := by
      rw [hU_split]; exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hnorm_pm0 : (∑ v ∈ R5, if (crit v == 0) = true then (pF v : ℤ) else -(pF v : ℤ)) +
        (∑ v ∈ R6, if (crit v == 0) = true then (pF v : ℤ) else -(pF v : ℤ)) =
        ∑ v ∈ R5 ∪ R6, if crit v = 0 then (pF v : ℤ) else -(pF v : ℤ) := by
      rw [hR_split]; exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hnorm_h5 : (∑ v ∈ N, if (t5 v + a5 v == 0) = true then (pF v : ℤ) else 0) +
        (∑ v ∈ R5, if (crit v == 1 && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) +
        (∑ v ∈ R6, if (crit v == 1 && (t5 v + a5 v == 1)) = true then -(pF v : ℤ) else 0) =
        (∑ v ∈ N, if t5 v + a5 v = 0 then (pF v : ℤ) else 0) +
        (∑ v ∈ R5 ∪ R6, if crit v = 1 ∧ t5 v + a5 v = 1 then -(pF v : ℤ) else 0) := by
      rw [add_assoc, hR_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
    have hnorm_h6 : (∑ v ∈ N, if (t6 v + a6 v == 0) = true then (pF v : ℤ) else 0) +
        (∑ v ∈ R5, if (crit v == 1 && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
        (∑ v ∈ R6, if (crit v == 1 && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) =
        (∑ v ∈ N, if t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
        (∑ v ∈ R5 ∪ R6, if crit v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) := by
      rw [add_assoc, hR_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [beq_iff_eq]
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
    have hnorm_h56 : (∑ v ∈ N, if ((t5 v + a5 v == 0) && (t6 v + a6 v == 0)) = true then (pF v : ℤ) else 0) +
        (∑ v ∈ R5, if (crit v == 1 && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) +
        (∑ v ∈ R6, if (crit v == 1 && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then -(pF v : ℤ) else 0) =
        (∑ v ∈ N, if t5 v + a5 v = 0 ∧ t6 v + a6 v = 0 then (pF v : ℤ) else 0) +
        (∑ v ∈ R5 ∪ R6, if crit v = 1 ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then -(pF v : ℤ) else 0) := by
      rw [add_assoc, hR_split]; congr 1
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
      · exact sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    have hdm_c1 : (if (dm == 0) = true then (1 : ℤ) else if (dm == 1) = true then 2 else 7) =
        (if dm = 0 then 1 else if dm = 1 then 2 else 7) := by simp [beq_iff_eq]
    have hdm_c2 : (if (dm == 0) = true then (4 : ℤ) else if (dm == 1) = true then 1 else 0) =
        (if dm = 0 then 4 else if dm = 1 then 1 else 0) := by simp [beq_iff_eq]
    have hm5s : ((m5 - 1 : ℕ) : ℤ) = (m5 : ℤ) - 1 := by omega
    have hm6s : ((m6 - 1 : ℕ) : ℤ) = (m6 : ℤ) - 1 := by omega
    have hntd_eq : ∑ v ∈ N, ((2 * (tdF v + t5 v + t6 v) : ℕ) : ℤ) = ∑ v ∈ N, (2 * (tdF v + t5 v + t6 v) : ℤ) :=
      sum_congr rfl fun _ _ => by push_cast; ring
    have hntdF_eq : ∑ v ∈ N, ((2 * tdF v : ℕ) : ℤ) = ∑ v ∈ N, (2 * tdF v : ℤ) :=
      sum_congr rfl fun _ _ => by push_cast; ring
    have hrhs1 : ((21 + 3 * (mF + m5 + m6 - 2) : ℕ) : ℤ) = (21 + 3 * (mF + m5 + m6 - 2) : ℤ) := by omega
    have hrhs2 : ((21 + 3 * mF : ℕ) : ℤ) = (21 + 3 * mF : ℤ) := by omega
    have h3mF : ((3 * mF : ℕ) : ℤ) = 3 * (mF : ℤ) := by push_cast; ring
    rw [hdm_c1, hdm_c2, hm5s, hm6s, hntd_eq, hntdF_eq, hrhs1, hrhs2, h3mF, hnorm_is5]
    have hce0 : w.e0 * (∑ i ∈ N, (tdF i : ℤ)) + w.e0 * (∑ i ∈ R5, (tdF i : ℤ)) + w.e0 * (∑ i ∈ R6, (tdF i : ℤ)) = w.e0 * (3 * (mF : ℤ)) := by
      rw [← mul_add, ← mul_add, he0]
    have hce1 : w.e1 * (∑ i ∈ N, (t5 i : ℤ)) + w.e1 * (∑ i ∈ R5, (t5 i : ℤ)) + w.e1 * (∑ i ∈ R6, (t5 i : ℤ)) = w.e1 * ((3 * m5 - 1 : ℕ) : ℤ) := by
      rw [← mul_add, ← mul_add, he1]
    have hce2 : w.e2 * (∑ i ∈ N, (t6 i : ℤ)) + w.e2 * (∑ i ∈ R5, (t6 i : ℤ)) + w.e2 * (∑ i ∈ R6, (t6 i : ℤ)) = w.e2 * ((3 * m6 - 1 : ℕ) : ℤ) := by
      rw [← mul_add, ← mul_add, he2]
    have hcu1 : w.u1 * (∑ i ∈ R5, if (crit i == 1 && decide (pF i + a5 i + a6 i ≥ 2)) = true then (1 : ℤ) else 0) +
        w.u1 * (∑ i ∈ R6, if (crit i == 1 && decide (pF i + a5 i + a6 i ≥ 2)) = true then (1 : ℤ) else 0) ≤
        w.u1 * (if dm = 0 then 4 else if dm = 1 then 1 else 0) := by
      rw [← mul_add, hnorm_c2]; exact hu1
    have hcu4 : w.u4 * (∑ i ∈ N, ((a5 i : ℤ) - 2 * if (crit i == 1) = true then (a5 i : ℤ) else 0)) +
        w.u4 * (∑ i ∈ R5, ((a5 i : ℤ) - 2 * if (crit i == 1) = true then (a5 i : ℤ) else 0)) +
        w.u4 * (∑ i ∈ R6, ((a5 i : ℤ) - 2 * if (crit i == 1) = true then (a5 i : ℤ) else 0)) ≤ 0 := by
      rw [← mul_add, ← mul_add, hnorm_a5]; linarith [hu4]
    have hcu5 : w.u5 * (∑ i ∈ N, ((a6 i : ℤ) - 2 * if (crit i == 1) = true then (a6 i : ℤ) else 0)) +
        w.u5 * (∑ i ∈ R5, ((a6 i : ℤ) - 2 * if (crit i == 1) = true then (a6 i : ℤ) else 0)) +
        w.u5 * (∑ i ∈ R6, ((a6 i : ℤ) - 2 * if (crit i == 1) = true then (a6 i : ℤ) else 0)) ≤ 0 := by
      rw [← mul_add, ← mul_add, hnorm_a6]; linarith [hu5]
    have hcu6 : w.u6 * (∑ i ∈ N, (pF i : ℤ)) +
        w.u6 * (∑ i ∈ R5, if (crit i == 0) = true then (pF i : ℤ) else -(pF i : ℤ)) +
        w.u6 * (∑ i ∈ R6, if (crit i == 0) = true then (pF i : ℤ) else -(pF i : ℤ)) ≤ 0 := by
      rw [← mul_add, ← mul_add, add_assoc, hnorm_pm0]; linarith [hu6]
    have hcu7 : w.u7 * (∑ i ∈ N, if (t5 i + a5 i == 0) = true then (pF i : ℤ) else 0) +
        w.u7 * (∑ i ∈ R5, if (crit i == 1 && (t5 i + a5 i == 1)) = true then -(pF i : ℤ) else 0) +
        w.u7 * (∑ i ∈ R6, if (crit i == 1 && (t5 i + a5 i == 1)) = true then -(pF i : ℤ) else 0) ≤ 0 := by
      rw [← mul_add, ← mul_add, hnorm_h5]; linarith [hu7]
    have hcu8 : w.u8 * (∑ i ∈ N, if (t6 i + a6 i == 0) = true then (pF i : ℤ) else 0) +
        w.u8 * (∑ i ∈ R5, if (crit i == 1 && (t6 i + a6 i == 1)) = true then -(pF i : ℤ) else 0) +
        w.u8 * (∑ i ∈ R6, if (crit i == 1 && (t6 i + a6 i == 1)) = true then -(pF i : ℤ) else 0) ≤ 0 := by
      rw [← mul_add, ← mul_add, hnorm_h6]; linarith [hu8]
    have hcu9 : w.u9 * (∑ i ∈ N, if ((t5 i + a5 i == 0) && (t6 i + a6 i == 0)) = true then (pF i : ℤ) else 0) +
        w.u9 * (∑ i ∈ R5, if (crit i == 1 && (t5 i + a5 i == 1) && (t6 i + a6 i == 1)) = true then -(pF i : ℤ) else 0) +
        w.u9 * (∑ i ∈ R6, if (crit i == 1 && (t5 i + a5 i == 1) && (t6 i + a6 i == 1)) = true then -(pF i : ℤ) else 0) ≤ 0 := by
      rw [← mul_add, ← mul_add, hnorm_h56]; linarith [hu9]
    have hsum_all :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        hce0.le hce1.le) hce2.le) hu0) hcu1) hu2) hu3) hcu4) hcu5) hcu6) hcu7) hcu8) hcu9) hu10) hu11
    linarith [hsum_all]
  omega

/- ### Farkas Bridge 2: Case `(6, 0)` -/
theorem farkas60_contra
    (N R7 R5 R6 : Finset (Fin 12))
    (hN_card : N.card = 6) (hR7_card : R7.card = 1) (hR5_card : R5.card = 2) (hR6_card : R6.card = 2)
    (hdN7 : Disjoint N R7) (hdN5 : Disjoint N R5) (hdN6 : Disjoint N R6)
    (hd75 : Disjoint R7 R5) (hd76 : Disjoint R7 R6) (hd56 : Disjoint R5 R6)
    (tdF pF t5 a5 t6 a6 : Fin 12 → ℕ) (crit : Fin 12 → Bool)
    (n10 n01 mF m5 m6 : ℕ) (d1 : Bool)
    (hn10_hi : n10 ≤ 5) (hn01_hi : n01 ≤ 5) (hn_sum : n10 + n01 ≤ 5)
    (hmF : mF < 12) (hm5_lo : 1 ≤ m5) (hm5_hi : m5 ≤ 4) (hm6_lo : 1 ≤ m6) (hm6_hi : m6 ≤ 4)
    (hK13 : 13 ≤ mF + m5 + m6) (hK15 : mF + m5 + m6 ≤ 15)
    (hbal : (if mF > 10 then 1 else 0) + (if m5 > 2 then 1 else 0) + (if m6 > 2 then 1 else 0) ≤ 1)
    (hvalidN : ∀ v ∈ N,
      tdF v ≤ 5 ∧ pF v = 5 - tdF v ∧ t5 v ≤ 1 ∧ a5 v ≤ 1 ∧ t5 v + a5 v ≤ 1 ∧
      t6 v ≤ 1 ∧ a6 v ≤ 1 ∧ t6 v + a6 v ≤ 1 ∧
      2 ≤ tdF v + t5 v + t6 v ∧ tdF v + t5 v + t6 v ≤ 5 ∧
      (tdF v + t5 v + t6 v) + (pF v + a5 v + a6 v) ≤ 7 ∧
      2 * (tdF v + t5 v + t6 v) + 1 + (pF v + a5 v + a6 v) ≤ 11)
    (hvalidR : ∀ (kind : ℕ) (S : Finset (Fin 12)),
      (kind = 0 ∧ S = R7) ∨ (kind = 1 ∧ S = R5) ∨ (kind = 2 ∧ S = R6) →
      ∀ v ∈ S,
        tdF v ≤ 5 ∧ pF v ≤ 5 ∧ t5 v ≤ 1 ∧ a5 v ≤ 1 ∧ t5 v + a5 v ≤ 1 ∧
        (kind = 1 → t5 v = 1 ∧ a5 v = 0) ∧
        t6 v ≤ 1 ∧ a6 v ≤ 1 ∧ t6 v + a6 v ≤ 1 ∧
        (kind = 2 → t6 v = 1 ∧ a6 v = 0) ∧
        2 ≤ tdF v + t5 v + t6 v ∧ tdF v + t5 v + t6 v ≤ 5 ∧
        (tdF v + t5 v + t6 v) + (pF v + a5 v + a6 v) ≤ 7 ∧
        2 * (tdF v + t5 v + t6 v) + (pF v + a5 v + a6 v) ≤ 11 ∧
        (crit v = true → tdF v + t5 v + t6 v = 2 ∧ pF v + a5 v + a6 v ≤ 2) ∧
        (crit v = true → (kind = 1 ∨ kind = 2) → 2 ≤ pF v + a5 v + a6 v → d1 = true))
    (heq_tdF : ∑ v ∈ N ∪ (R7 ∪ (R5 ∪ R6)), tdF v = 3 * mF)
    (heq_t5 : ∑ v ∈ N ∪ (R7 ∪ (R5 ∪ R6)), t5 v = 3 * m5 - 1)
    (heq_t6 : ∑ v ∈ N ∪ (R7 ∪ (R5 ∪ R6)), t6 v = 3 * m6 - 1)
    (heq_r10 : ∑ v ∈ R7 ∪ (R5 ∪ R6), (if crit v = true ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 0 ∧ 1 ≤ pF v then (1 : ℕ) else 0) = n10)
    (heq_r01 : ∑ v ∈ R7 ∪ (R5 ∪ R6), (if crit v = true ∧ t5 v + a5 v = 0 ∧ t6 v + a6 v = 1 ∧ 1 ≤ pF v then (1 : ℕ) else 0) = n01)
    (hub_is5 : ∑ v ∈ N, (if tdF v + t5 v + t6 v = 5 then (1 : ℤ) else 0) ≤ if d1 then 2 else 6)
    (hub_t6R5 : ∑ v ∈ R5, (t6 v : ℤ) ≤ (m6 : ℤ) - 1)
    (hub_t5R6 : ∑ v ∈ R6, (t5 v : ℤ) ≤ (m5 : ℤ) - 1)
    (hub_a5 : (∑ v ∈ N, (a5 v : ℤ)) + (∑ v ∈ R7 ∪ (R5 ∪ R6), ((a5 v : ℤ) - 2 * if crit v then (a5 v : ℤ) else 0)) ≤ 0)
    (hub_a6 : (∑ v ∈ N, (a6 v : ℤ)) + (∑ v ∈ R7 ∪ (R5 ∪ R6), ((a6 v : ℤ) - 2 * if crit v then (a6 v : ℤ) else 0)) ≤ 0)
    (hub_pF : (∑ v ∈ N, (pF v : ℤ)) - (∑ v ∈ R7 ∪ (R5 ∪ R6), if crit v then (pF v : ℤ) else 0) ≤ 0)
    (hub_p5 : (∑ v ∈ N, if t5 v + a5 v = 0 then (pF v : ℤ) else 0) -
      (∑ v ∈ R7 ∪ (R5 ∪ R6), if crit v = true ∧ t5 v + a5 v = 1 then (pF v : ℤ) else 0) ≤ 0)
    (hub_p6 : (∑ v ∈ N, if t6 v + a6 v = 0 then (pF v : ℤ) else 0) -
      (∑ v ∈ R7 ∪ (R5 ∪ R6), if crit v = true ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0) ≤ 0)
    (hub_ov : (∑ v ∈ N, ((if t5 v + a5 v = 0 ∧ t6 v + a6 v = 0 then pF v
        else if t5 v + a5 v = 0 ∧ t6 v + a6 v = 1 then pF v - n10
        else if t5 v + a5 v = 1 ∧ t6 v + a6 v = 0 then pF v - n01 else 0 : ℕ) : ℤ)) -
      (∑ v ∈ R7 ∪ (R5 ∪ R6), if crit v = true ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0) ≤ 0)
    (hub_ntdF : ∑ v ∈ N, (2 * tdF v : ℤ) ≤ (15 + 3 * mF : ℤ))
    (hub_ntd : ∑ v ∈ N, (2 * (tdF v + t5 v + t6 v) : ℤ) ≤ (9 + 3 * (mF + m5 + m6) : ℤ)) :
    False := by
  have hcase := allRange60_spec 12 _ E19Farkas60.ok_cases60 mF hmF
  have hcase := allRange60_spec 5 _ hcase m5 (by omega)
  have hcase := allRange60_spec 5 _ hcase m6 (by omega)
  rw [if_neg (by intro h; simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; omega),
      if_neg (by omega)] at hcase
  have hcase := allRange60_spec 6 _ hcase n10 (by omega)
  have hcase := allRange60_spec 6 _ hcase n01 (by omega)
  rw [if_neg (by omega)] at hcase
  simp only [Bool.and_eq_true] at hcase
  have hone : E19Farkas60.checkOneCase60 n10 n01 mF m5 m6 d1 = true := by cases d1; exact hcase.1; exact hcase.2
  unfold E19Farkas60.checkOneCase60 at hone
  dsimp only at hone
  rcases hlut : E19Farkas60.getLut60 ((E19Farkas60.mIdx60 mF m5 m6 * 2 + if d1 then 1 else 0) * 21 + E19Farkas60.npIdx60 n10 n01) with ⟨ni, ri⟩
  rw [hlut] at hone
  rcases hgn : E19Farkas60.getN60 ni with ⟨wiN, n10', n01', cN⟩
  rcases hgr : E19Farkas60.getR60 ri with ⟨wiR, d1', c7, c89, c1011⟩
  rw [hgn, hgr] at hone
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hone
  obtain ⟨⟨⟨⟨⟨⟨⟨hwi_eq, hn10_eq⟩, hn01_eq⟩, hd1_eq⟩, hni_lt⟩, hri_lt⟩, hwi_lt⟩, hrhs_lt⟩ := hone
  subst hwi_eq; rw [hn10_eq, hn01_eq] at hgn; rw [hd1_eq] at hgr
  set w := E19Farkas60.getW60 wiN
  have hnn := allRange60_spec 34 _ E19Farkas60.ok_w60_nonneg wiN hwi_lt
  simp only [E19Farkas60.W60.nonneg, Bool.and_eq_true, decide_eq_true_eq] at hnn
  have hNchk := allRange60_spec 174 _ E19Farkas60.ok_N60 ni hni_lt
  dsimp only at hNchk; rw [hgn] at hNchk
  have hRchk := allRange60_spec 43 _ E19Farkas60.ok_R60 ri hri_lt
  dsimp only at hRchk; rw [hgr] at hRchk
  simp only [Bool.and_eq_true] at hRchk
  have hdotN_ge : ∀ v ∈ N, cN ≤ E19Farkas60.dot60N w n10 n01 (tdF v) (t5 v) (a5 v) (t6 v) (a6 v) := fun v hv => by
    have hval := hvalidN v hv
    have hNchk' := hNchk; unfold E19Farkas60.check60N at hNchk'
    have h1 := allRange60_spec 6 _ hNchk' (tdF v) (by omega)
    have h2 := allRange60_spec 2 _ h1 (t5 v) (by omega)
    have h3 := allRange60_spec 2 _ h2 (a5 v) (by omega)
    rw [if_neg (by omega)] at h3
    have h4 := allRange60_spec 2 _ h3 (t6 v) (by omega)
    have h5 := allRange60_spec 2 _ h4 (a6 v) (by omega)
    rw [if_neg (by omega)] at h5
    rw [if_neg (by intro h; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; omega)] at h5
    exact of_decide_eq_true h5
  have hdotR_ge : ∀ (kind : ℕ) (S : Finset Pt) (cR : ℤ),
      ((kind = 0 ∧ S = R7 ∧ cR = c7) ∨ (kind = 1 ∧ S = R5 ∧ cR = c89) ∨ (kind = 2 ∧ S = R6 ∧ cR = c1011)) →
      ∀ v ∈ S, cR ≤ E19Farkas60.dot60R w kind (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
    intro kind S cR hS v hv
    have hchk : E19Farkas60.check60R w kind d1 cR = true := by
      rcases hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hRchk.1.1
      · exact hRchk.1.2
      · exact hRchk.2
    have hval := hvalidR kind S (by rcases hS with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp) v hv
    unfold E19Farkas60.check60R at hchk
    have h1 := allRange60_spec 6 _ hchk (tdF v) (by omega)
    have h2 := allRange60_spec 6 _ h1 (pF v) (by omega)
    have h3 := allRange60_spec 2 _ h2 (t5 v) (by omega)
    have h4 := allRange60_spec 2 _ h3 (a5 v) (by omega)
    rw [if_neg (by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      rintro (h' | ⟨hk, h'⟩); omega
      have := hval.2.2.2.2.2.1 hk; rcases h' with h' | h' <;> omega)] at h4
    have h5 := allRange60_spec 2 _ h4 (t6 v) (by omega)
    have h6 := allRange60_spec 2 _ h5 (a6 v) (by omega)
    rw [if_neg (by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      rintro (h' | ⟨hk, h'⟩); omega
      have := hval.2.2.2.2.2.2.2.2.2.1 hk; rcases h' with h' | h' <;> omega)] at h6
    rw [if_neg (by intro h; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; omega)] at h6
    simp only [Bool.and_eq_true] at h6
    cases hcv : crit v
    · exact of_decide_eq_true h6.1
    · have h2' := h6.2
      rw [if_neg (by
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
          Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_false']
        rintro ((h' | h') | ⟨⟨hk, ha⟩, hd⟩)
        · have := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcv; omega
        · have := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcv; omega
        · have := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hcv hk ha; simp [this] at hd)] at h2'
      exact of_decide_eq_true h2'
  have hsum_lo : 6 * cN + c7 + 2 * c89 + 2 * c1011 ≤
      (∑ v ∈ N, E19Farkas60.dot60N w n10 n01 (tdF v) (t5 v) (a5 v) (t6 v) (a6 v)) +
      (∑ v ∈ R7, E19Farkas60.dot60R w 0 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R5, E19Farkas60.dot60R w 1 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R6, E19Farkas60.dot60R w 2 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) := by
    have h0 : 6 * cN ≤ ∑ v ∈ N, E19Farkas60.dot60N w n10 n01 (tdF v) (t5 v) (a5 v) (t6 v) (a6 v) := by
      calc 6 * cN = ∑ _ ∈ N, cN := by rw [sum_const, hN_card]; norm_num
        _ ≤ _ := sum_le_sum hdotN_ge
    have h1 : c7 ≤ ∑ v ∈ R7, E19Farkas60.dot60R w 0 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
      calc c7 = ∑ _ ∈ R7, c7 := by rw [sum_const, hR7_card]; norm_num
        _ ≤ _ := sum_le_sum fun v hv => hdotR_ge 0 R7 c7 (Or.inl ⟨rfl, rfl, rfl⟩) v hv
    have h2 : 2 * c89 ≤ ∑ v ∈ R5, E19Farkas60.dot60R w 1 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
      calc 2 * c89 = ∑ _ ∈ R5, c89 := by rw [sum_const, hR5_card]; norm_num
        _ ≤ _ := sum_le_sum fun v hv => hdotR_ge 1 R5 c89 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) v hv
    have h3 : 2 * c1011 ≤ ∑ v ∈ R6, E19Farkas60.dot60R w 2 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v) := by
      calc 2 * c1011 = ∑ _ ∈ R6, c1011 := by rw [sum_const, hR6_card]; norm_num
        _ ≤ _ := sum_le_sum fun v hv => hdotR_ge 2 R6 c1011 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) v hv
    omega
  have hd756 : Disjoint R7 (R5 ∪ R6) := disjoint_union_right.mpr ⟨hd75, hd76⟩
  have hdNR : Disjoint N (R7 ∪ (R5 ∪ R6)) := disjoint_union_right.mpr ⟨hdN7, disjoint_union_right.mpr ⟨hdN5, hdN6⟩⟩
  have hR_split : ∀ g : Pt → ℤ, (∑ v ∈ R7, g v) + (∑ v ∈ R5, g v) + (∑ v ∈ R6, g v) = ∑ v ∈ R7 ∪ (R5 ∪ R6), g v := fun g => by
    rw [sum_union hd756, sum_union hd56]; ring
  have hU_split : ∀ g : Pt → ℤ, (∑ v ∈ N, g v) + (∑ v ∈ R7, g v) + (∑ v ∈ R5, g v) + (∑ v ∈ R6, g v) =
      ∑ v ∈ N ∪ (R7 ∪ (R5 ∪ R6)), g v := fun g => by
    rw [sum_union hdNR, sum_union hd756, sum_union hd56]; ring
  have hsum_hi :
      (∑ v ∈ N, E19Farkas60.dot60N w n10 n01 (tdF v) (t5 v) (a5 v) (t6 v) (a6 v)) +
      (∑ v ∈ R7, E19Farkas60.dot60R w 0 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R5, E19Farkas60.dot60R w 1 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) +
      (∑ v ∈ R6, E19Farkas60.dot60R w 2 (tdF v) (pF v) (t5 v) (a5 v) (t6 v) (a6 v) (crit v)) ≤
      E19Farkas60.rhs60 w n10 n01 mF m5 m6 d1 := by
    have hb01 : (0 == 1) = false := rfl; have hb02 : (0 == 2) = false := rfl
    have hb12 : (1 == 2) = false := rfl; have hb21 : (2 == 1) = false := rfl
    simp only [E19Farkas60.dot60N, E19Farkas60.dot60R, E19Farkas60.rhs60,
      hb01, hb02, hb12, hb21, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const_zero, mul_zero, add_zero, zero_add]
    have he0 : ∑ v ∈ N, (tdF v : ℤ) + ∑ v ∈ R7, (tdF v : ℤ) + ∑ v ∈ R5, (tdF v : ℤ) + ∑ v ∈ R6, (tdF v : ℤ) = (3 * mF : ℤ) := by
      rw [hU_split]; exact_mod_cast heq_tdF
    have he1 : ∑ v ∈ N, (t5 v : ℤ) + ∑ v ∈ R7, (t5 v : ℤ) + ∑ v ∈ R5, (t5 v : ℤ) + ∑ v ∈ R6, (t5 v : ℤ) = (3 * m5 : ℤ) - 1 := by
      rw [hU_split]; have : ((3 * m5 - 1 : ℕ) : ℤ) = (3 * m5 : ℤ) - 1 := by omega
      rw [← this]; exact_mod_cast heq_t5
    have he2 : ∑ v ∈ N, (t6 v : ℤ) + ∑ v ∈ R7, (t6 v : ℤ) + ∑ v ∈ R5, (t6 v : ℤ) + ∑ v ∈ R6, (t6 v : ℤ) = (3 * m6 : ℤ) - 1 := by
      rw [hU_split]; have : ((3 * m6 - 1 : ℕ) : ℤ) = (3 * m6 : ℤ) - 1 := by omega
      rw [← this]; exact_mod_cast heq_t6
    have he3 : (∑ v ∈ R7, ((if crit v = true ∧ (t5 v + a5 v == 1) = true ∧ (t6 v + a6 v == 0) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) +
        (∑ v ∈ R5, ((if crit v = true ∧ (t5 v + a5 v == 1) = true ∧ (t6 v + a6 v == 0) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) +
        (∑ v ∈ R6, ((if crit v = true ∧ (t5 v + a5 v == 1) = true ∧ (t6 v + a6 v == 0) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) = (n10 : ℤ) := by
      rw [hR_split]
      have h' : ∑ v ∈ R7 ∪ (R5 ∪ R6), ((if crit v = true ∧ (t5 v + a5 v == 1) = true ∧ (t6 v + a6 v == 0) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ) =
          ∑ v ∈ R7 ∪ (R5 ∪ R6), ((if crit v = true ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 0 ∧ 1 ≤ pF v then 1 else 0 : ℕ) : ℤ) :=
        sum_congr rfl fun v _ => by simp [beq_iff_eq]
      rw [h']; exact_mod_cast heq_r10
    have he4 : (∑ v ∈ R7, ((if crit v = true ∧ (t5 v + a5 v == 0) = true ∧ (t6 v + a6 v == 1) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) +
        (∑ v ∈ R5, ((if crit v = true ∧ (t5 v + a5 v == 0) = true ∧ (t6 v + a6 v == 1) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) +
        (∑ v ∈ R6, ((if crit v = true ∧ (t5 v + a5 v == 0) = true ∧ (t6 v + a6 v == 1) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) = (n01 : ℤ) := by
      rw [hR_split]
      have h' : ∑ v ∈ R7 ∪ (R5 ∪ R6), ((if crit v = true ∧ (t5 v + a5 v == 0) = true ∧ (t6 v + a6 v == 1) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ) =
          ∑ v ∈ R7 ∪ (R5 ∪ R6), ((if crit v = true ∧ t5 v + a5 v = 0 ∧ t6 v + a6 v = 1 ∧ 1 ≤ pF v then 1 else 0 : ℕ) : ℤ) :=
        sum_congr rfl fun v _ => by simp [beq_iff_eq]
      rw [h']; exact_mod_cast heq_r01
    have hu0 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.1 hub_is5
    have hu1 := int_mul_le hnn.1.1.1.1.1.1.1.1.1.2 hub_t6R5
    have hu2 := int_mul_le hnn.1.1.1.1.1.1.1.1.2 hub_t5R6
    have hu3 := int_mul_le hnn.1.1.1.1.1.1.1.2 hub_a5
    have hu4 := int_mul_le hnn.1.1.1.1.1.1.2 hub_a6
    have hu5 := int_mul_le hnn.1.1.1.1.1.2 hub_pF
    have hu6 := int_mul_le hnn.1.1.1.1.2 hub_p5
    have hu7 := int_mul_le hnn.1.1.1.2 hub_p6
    have hu8 := int_mul_le hnn.1.1.2 hub_ov
    have hu9 := int_mul_le hnn.1.2 hub_ntdF
    have hu10 := int_mul_le hnn.2 hub_ntd
    have hn_pF : ∀ v ∈ N, 5 - tdF v = pF v := fun v hv => (hvalidN v hv).2.1.symm
    have hnorm_is5 : ∑ v ∈ N, ((if (tdF v + t5 v + t6 v == 5) = true then 1 else 0 : ℕ) : ℤ) =
        ∑ v ∈ N, if tdF v + t5 v + t6 v = 5 then (1 : ℤ) else 0 :=
      sum_congr rfl fun v _ => by simp [beq_iff_eq]
    have hnorm_pF : ∑ v ∈ N, ((5 - tdF v : ℕ) : ℤ) = ∑ v ∈ N, (pF v : ℤ) :=
      sum_congr rfl fun v hv => by rw [hn_pF v hv]
    have hnorm_pn5 : ∑ v ∈ N, ((if (t5 v + a5 v == 0) = true then 5 - tdF v else 0 : ℕ) : ℤ) =
        ∑ v ∈ N, if t5 v + a5 v = 0 then (pF v : ℤ) else 0 :=
      sum_congr rfl fun v hv => by rw [hn_pF v hv]; simp [beq_iff_eq]
    have hnorm_pn6 : ∑ v ∈ N, ((if (t6 v + a6 v == 0) = true then 5 - tdF v else 0 : ℕ) : ℤ) =
        ∑ v ∈ N, if t6 v + a6 v = 0 then (pF v : ℤ) else 0 :=
      sum_congr rfl fun v hv => by rw [hn_pF v hv]; simp [beq_iff_eq]
    have hnorm_ov : ∑ v ∈ N, ((if ((t5 v + a5 v == 0) && (t6 v + a6 v == 0)) = true then 5 - tdF v
        else if ((t5 v + a5 v == 0) && (t6 v + a6 v == 1)) = true then 5 - tdF v - n10
        else if ((t5 v + a5 v == 1) && (t6 v + a6 v == 0)) = true then 5 - tdF v - n01 else 0 : ℕ) : ℤ) =
        ∑ v ∈ N, ((if t5 v + a5 v = 0 ∧ t6 v + a6 v = 0 then pF v
        else if t5 v + a5 v = 0 ∧ t6 v + a6 v = 1 then pF v - n10
        else if t5 v + a5 v = 1 ∧ t6 v + a6 v = 0 then pF v - n01 else 0 : ℕ) : ℤ) :=
      sum_congr rfl fun v hv => by rw [hn_pF v hv]; simp [Bool.and_eq_true, beq_iff_eq]
    have hnorm_r10 : ∀ S : Finset Pt, ∑ v ∈ S, ((if (crit v && (t5 v + a5 v == 1) && (t6 v + a6 v == 0) && decide (1 ≤ pF v)) = true then 1 else 0 : ℕ) : ℤ) =
        ∑ v ∈ S, ((if crit v = true ∧ (t5 v + a5 v == 1) = true ∧ (t6 v + a6 v == 0) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ) :=
      fun S => sum_congr rfl fun v _ => by simp [Bool.and_eq_true, and_assoc]
    have hnorm_r01 : ∀ S : Finset Pt, ∑ v ∈ S, ((if (crit v && (t5 v + a5 v == 0) && (t6 v + a6 v == 1) && decide (1 ≤ pF v)) = true then 1 else 0 : ℕ) : ℤ) =
        ∑ v ∈ S, ((if crit v = true ∧ (t5 v + a5 v == 0) = true ∧ (t6 v + a6 v == 1) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ) :=
      fun S => sum_congr rfl fun v _ => by simp [Bool.and_eq_true, and_assoc]
    have hnorm_p5R : ∀ S : Finset Pt, ∑ v ∈ S, (if (crit v && (t5 v + a5 v == 1)) = true then (pF v : ℤ) else 0) =
        ∑ v ∈ S, if crit v = true ∧ t5 v + a5 v = 1 then (pF v : ℤ) else 0 :=
      fun S => sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
    have hnorm_p6R : ∀ S : Finset Pt, ∑ v ∈ S, (if (crit v && (t6 v + a6 v == 1)) = true then (pF v : ℤ) else 0) =
        ∑ v ∈ S, if crit v = true ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0 :=
      fun S => sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq]
    have hnorm_p11R : ∀ S : Finset Pt, ∑ v ∈ S, (if (crit v && (t5 v + a5 v == 1) && (t6 v + a6 v == 1)) = true then (pF v : ℤ) else 0) =
        ∑ v ∈ S, if crit v = true ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0 :=
      fun S => sum_congr rfl fun v _ => by simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    have hnorm_ntdF : 2 * ∑ i ∈ N, (tdF i : ℤ) = ∑ v ∈ N, (2 * tdF v : ℤ) := by
      rw [mul_sum]
    have hnorm_ntd : 2 * ∑ i ∈ N, ((tdF i + t5 i + t6 i : ℕ) : ℤ) = ∑ v ∈ N, (2 * (tdF v + t5 v + t6 v) : ℤ) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; ring
    have hc_rhs1 : ((3 * mF : ℕ) : ℤ) = 3 * (mF : ℤ) := by push_cast; ring
    have hc_rhs2 : ((15 + 3 * mF : ℕ) : ℤ) = 15 + 3 * (mF : ℤ) := by push_cast; ring
    have hc_rhs3 : ((9 + 3 * (mF + m5 + m6) : ℕ) : ℤ) = 9 + 3 * ((mF : ℤ) + (m5 : ℤ) + (m6 : ℤ)) := by push_cast; ring
    rw [hnorm_is5, hnorm_pF, hnorm_pn5, hnorm_pn6, hnorm_ov, hnorm_ntdF, hnorm_ntd,
        hnorm_r10 R7, hnorm_r10 R5, hnorm_r10 R6, hnorm_r01 R7, hnorm_r01 R5, hnorm_r01 R6,
        hnorm_p5R R7, hnorm_p5R R5, hnorm_p5R R6, hnorm_p6R R7, hnorm_p6R R5, hnorm_p6R R6,
        hnorm_p11R R7, hnorm_p11R R5, hnorm_p11R R6]
    have hs_a5 := hR_split (fun v => (a5 v : ℤ) - 2 * if crit v = true then (a5 v : ℤ) else 0)
    have hs_a6 := hR_split (fun v => (a6 v : ℤ) - 2 * if crit v = true then (a6 v : ℤ) else 0)
    have hs_pF := hR_split (fun v => if crit v = true then (pF v : ℤ) else 0)
    have hs_p5 := hR_split (fun v => if crit v = true ∧ t5 v + a5 v = 1 then (pF v : ℤ) else 0)
    have hs_p6 := hR_split (fun v => if crit v = true ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0)
    have hs_p11 := hR_split (fun v => if crit v = true ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0)
    have hce0 : w.e0 * (∑ v ∈ N, (tdF v : ℤ)) + w.e0 * (∑ v ∈ R7, (tdF v : ℤ)) + w.e0 * (∑ v ∈ R5, (tdF v : ℤ)) + w.e0 * (∑ v ∈ R6, (tdF v : ℤ)) = w.e0 * (3 * (mF : ℤ)) := by
      rw [← mul_add, ← mul_add, ← mul_add, he0]
    have hce1 : w.e1 * (∑ v ∈ N, (t5 v : ℤ)) + w.e1 * (∑ v ∈ R7, (t5 v : ℤ)) + w.e1 * (∑ v ∈ R5, (t5 v : ℤ)) + w.e1 * (∑ v ∈ R6, (t5 v : ℤ)) = w.e1 * (3 * (m5 : ℤ) - 1) := by
      rw [← mul_add, ← mul_add, ← mul_add, he1]
    have hce2 : w.e2 * (∑ v ∈ N, (t6 v : ℤ)) + w.e2 * (∑ v ∈ R7, (t6 v : ℤ)) + w.e2 * (∑ v ∈ R5, (t6 v : ℤ)) + w.e2 * (∑ v ∈ R6, (t6 v : ℤ)) = w.e2 * (3 * (m6 : ℤ) - 1) := by
      rw [← mul_add, ← mul_add, ← mul_add, he2]
    have hce3 : w.e3 * (∑ v ∈ R7, ((if crit v = true ∧ (t5 v + a5 v == 1) = true ∧ (t6 v + a6 v == 0) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) +
        w.e3 * (∑ v ∈ R5, ((if crit v = true ∧ (t5 v + a5 v == 1) = true ∧ (t6 v + a6 v == 0) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) +
        w.e3 * (∑ v ∈ R6, ((if crit v = true ∧ (t5 v + a5 v == 1) = true ∧ (t6 v + a6 v == 0) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) = w.e3 * (n10 : ℤ) := by
      rw [← mul_add, ← mul_add, he3]
    have hce4 : w.e4 * (∑ v ∈ R7, ((if crit v = true ∧ (t5 v + a5 v == 0) = true ∧ (t6 v + a6 v == 1) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) +
        w.e4 * (∑ v ∈ R5, ((if crit v = true ∧ (t5 v + a5 v == 0) = true ∧ (t6 v + a6 v == 1) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) +
        w.e4 * (∑ v ∈ R6, ((if crit v = true ∧ (t5 v + a5 v == 0) = true ∧ (t6 v + a6 v == 1) = true ∧ decide (1 ≤ pF v) = true then 1 else 0 : ℕ) : ℤ)) = w.e4 * (n01 : ℤ) := by
      rw [← mul_add, ← mul_add, he4]
    have hcu3 : w.u3 * (∑ v ∈ N, (a5 v : ℤ)) +
        w.u3 * ((∑ v ∈ R7, (a5 v : ℤ)) - 2 * (∑ v ∈ R7, if crit v = true then (a5 v : ℤ) else 0)) +
        w.u3 * ((∑ v ∈ R5, (a5 v : ℤ)) - 2 * (∑ v ∈ R5, if crit v = true then (a5 v : ℤ) else 0)) +
        w.u3 * ((∑ v ∈ R6, (a5 v : ℤ)) - 2 * (∑ v ∈ R6, if crit v = true then (a5 v : ℤ) else 0)) ≤ 0 := by
      have : w.u3 * ((∑ v ∈ N, (a5 v : ℤ)) + (∑ v ∈ R7 ∪ (R5 ∪ R6), ((a5 v : ℤ) - 2 * if crit v = true then (a5 v : ℤ) else 0))) ≤ 0 := by simpa only [mul_zero] using hu3
      rw [← hs_a5] at this; simp only [sum_sub_distrib, ← mul_sum] at this; linarith only [this]
    have hcu4 : w.u4 * (∑ v ∈ N, (a6 v : ℤ)) +
        w.u4 * ((∑ v ∈ R7, (a6 v : ℤ)) - 2 * (∑ v ∈ R7, if crit v = true then (a6 v : ℤ) else 0)) +
        w.u4 * ((∑ v ∈ R5, (a6 v : ℤ)) - 2 * (∑ v ∈ R5, if crit v = true then (a6 v : ℤ) else 0)) +
        w.u4 * ((∑ v ∈ R6, (a6 v : ℤ)) - 2 * (∑ v ∈ R6, if crit v = true then (a6 v : ℤ) else 0)) ≤ 0 := by
      have : w.u4 * ((∑ v ∈ N, (a6 v : ℤ)) + (∑ v ∈ R7 ∪ (R5 ∪ R6), ((a6 v : ℤ) - 2 * if crit v = true then (a6 v : ℤ) else 0))) ≤ 0 := by simpa only [mul_zero] using hu4
      rw [← hs_a6] at this; simp only [sum_sub_distrib, ← mul_sum] at this; linarith only [this]
    have hcu5 : w.u5 * (∑ v ∈ N, (pF v : ℤ)) - w.u5 * (∑ v ∈ R7, if crit v = true then (pF v : ℤ) else 0) -
        w.u5 * (∑ v ∈ R5, if crit v = true then (pF v : ℤ) else 0) -
        w.u5 * (∑ v ∈ R6, if crit v = true then (pF v : ℤ) else 0) ≤ 0 := by
      have : w.u5 * ((∑ v ∈ N, (pF v : ℤ)) - (∑ v ∈ R7 ∪ (R5 ∪ R6), if crit v = true then (pF v : ℤ) else 0)) ≤ 0 := by simpa only [mul_zero] using hu5
      rw [← hs_pF] at this; linarith only [this]
    have hcu6 : w.u6 * (∑ v ∈ N, if t5 v + a5 v = 0 then (pF v : ℤ) else 0) -
        w.u6 * (∑ v ∈ R7, if crit v = true ∧ t5 v + a5 v = 1 then (pF v : ℤ) else 0) -
        w.u6 * (∑ v ∈ R5, if crit v = true ∧ t5 v + a5 v = 1 then (pF v : ℤ) else 0) -
        w.u6 * (∑ v ∈ R6, if crit v = true ∧ t5 v + a5 v = 1 then (pF v : ℤ) else 0) ≤ 0 := by
      have : w.u6 * ((∑ v ∈ N, if t5 v + a5 v = 0 then (pF v : ℤ) else 0) - (∑ v ∈ R7 ∪ (R5 ∪ R6), if crit v = true ∧ t5 v + a5 v = 1 then (pF v : ℤ) else 0)) ≤ 0 := by simpa only [mul_zero] using hu6
      rw [← hs_p5] at this; linarith only [this]
    have hcu7 : w.u7 * (∑ v ∈ N, if t6 v + a6 v = 0 then (pF v : ℤ) else 0) -
        w.u7 * (∑ v ∈ R7, if crit v = true ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0) -
        w.u7 * (∑ v ∈ R5, if crit v = true ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0) -
        w.u7 * (∑ v ∈ R6, if crit v = true ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0) ≤ 0 := by
      have : w.u7 * ((∑ v ∈ N, if t6 v + a6 v = 0 then (pF v : ℤ) else 0) - (∑ v ∈ R7 ∪ (R5 ∪ R6), if crit v = true ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0)) ≤ 0 := by simpa only [mul_zero] using hu7
      rw [← hs_p6] at this; linarith only [this]
    have hcu8 : w.u8 * (∑ v ∈ N, ((if t5 v + a5 v = 0 ∧ t6 v + a6 v = 0 then pF v else if t5 v + a5 v = 0 ∧ t6 v + a6 v = 1 then pF v - n10 else if t5 v + a5 v = 1 ∧ t6 v + a6 v = 0 then pF v - n01 else 0 : ℕ) : ℤ)) -
        w.u8 * (∑ v ∈ R7, if crit v = true ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0) -
        w.u8 * (∑ v ∈ R5, if crit v = true ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0) -
        w.u8 * (∑ v ∈ R6, if crit v = true ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0) ≤ 0 := by
      have : w.u8 * ((∑ v ∈ N, ((if t5 v + a5 v = 0 ∧ t6 v + a6 v = 0 then pF v else if t5 v + a5 v = 0 ∧ t6 v + a6 v = 1 then pF v - n10 else if t5 v + a5 v = 1 ∧ t6 v + a6 v = 0 then pF v - n01 else 0 : ℕ) : ℤ)) -
        (∑ v ∈ R7 ∪ (R5 ∪ R6), if crit v = true ∧ t5 v + a5 v = 1 ∧ t6 v + a6 v = 1 then (pF v : ℤ) else 0)) ≤ 0 := by simpa only [mul_zero] using hu8
      rw [← hs_p11] at this; linarith only [this]
    have hsum_all :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add hce0.le hce1.le) hce2.le) hce3.le) hce4.le) hu0) hu1) hu2) hcu3) hcu4) hcu5)
        hcu6) hcu7) hcu8) hu9) hu10
    linarith only [hsum_all]
  omega


end E19H4R1H3

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

open E19H4Absorb E19H4R1H3

/-- Phase 1: for `13 ≤ |K| ≤ 15` with a balanced 7-coloring, achieve unabsorbed pair degree `≤ 5`. -/
def H1 : Prop := ∀ {K L2 : Finset (Finset (Fin 12))},
  13 ≤ K.card → K.card ≤ 15 →
  (∀ a ∈ K, a.card = 3) → (∀ e ∈ L2, e.card = 2) →
  (∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ e ∈ L2, ∀ T ∈ K, (e ∩ T).card ≤ 1) →
  (∀ x : Fin 12, (L2.filter fun e => x ∈ e).card + 2 * (K.filter fun a => x ∈ a).card ≤ 11) →
  (∀ x : Fin 12, 2 ≤ (K.filter fun a => x ∈ a).card) →
  ∀ (c3₀ : ↑K → Fin 7),
    (∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3₀ A ≠ c3₀ B) →
    (∃ γ0 : Fin 7, ∀ γ : Fin 7, γ ≠ γ0 → (Finset.univ.filter fun A : ↑K => c3₀ A = γ).card ≤ 2) →
  ∃ (c3 : ↑K → Fin 7) (f : ↑L2 → Option (Fin 7)),
    (∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    ((∀ e1 e2 : ↑L2, e1 ≠ e2 → ∀ c : Fin 7, f e1 = some c → f e2 = some c → Disjoint e1.1 e2.1) ∧
     (∀ A : ↑K, ∀ e : ↑L2, f e = some (c3 A) → Disjoint A.1 e.1)) ∧
    ∀ v : Fin 12, (L2.filter fun e => v ∈ e).card -
      (Finset.univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).card ≤ 5

/-- Phase 2: eliminate tight unabsorbed cycles while maintaining unabsorbed pair degree `≤ 5`. -/
def H2 : Prop := ∀ {K L2 : Finset (Finset (Fin 12))} {c3 : ↑K → Fin 7},
  13 ≤ K.card →
  (∀ a ∈ K, a.card = 3) → (∀ e ∈ L2, e.card = 2) →
  (∀ v : Fin 12, (L2.filter fun e => v ∈ e).card + 2 * (K.filter fun a => v ∈ a).card ≤ 11) →
  (∀ v : Fin 12, 2 ≤ (K.filter fun a => v ∈ a).card) →
  (∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ f : ↑L2 → Option (Fin 7),
    ((∀ e1 e2 : ↑L2, e1 ≠ e2 → ∀ c : Fin 7, f e1 = some c → f e2 = some c → Disjoint e1.1 e2.1) ∧
     (∀ A : ↑K, ∀ e : ↑L2, f e = some (c3 A) → Disjoint A.1 e.1)) ∧
    ∀ v : Fin 12, (L2.filter fun e => v ∈ e).card -
      (Finset.univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).card ≤ 5) →
  ∃ f : ↑L2 → Option (Fin 7),
    ((∀ e1 e2 : ↑L2, e1 ≠ e2 → ∀ c : Fin 7, f e1 = some c → f e2 = some c → Disjoint e1.1 e2.1) ∧
     (∀ A : ↑K, ∀ e : ↑L2, f e = some (c3 A) → Disjoint A.1 e.1)) ∧
    (∀ v : Fin 12, (L2.filter fun e => v ∈ e).card -
      (Finset.univ.filter fun e : ↑L2 => v ∈ e.1 ∧ (f e).isSome).card ≤ 5) ∧
    (∀ (m : ℕ) (_hm : 3 ≤ m) (v : Fin m → Fin 12),
      Function.Injective v →
      (∀ i : Fin m, (L2.filter fun e => v i ∈ e).card -
        (Finset.univ.filter fun e : ↑L2 => v i ∈ e.1 ∧ (f e).isSome).card = 5) →
      (∀ i : Fin m, ∃ he : ({v i, v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 12)) ∈ L2,
        f ⟨_, he⟩ = none) → False)

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 L M h _hdeg7 hge13 hnot6
  rcases h with ⟨hsize, hlin, hcov, hupper, _h10, h15, _hsup, h7, _hn5, hML, _hML3, _hpeel⟩
  let K : Finset (Finset (Fin 12)) := L.filter fun a => 3 ≤ a.card
  let L2 : Finset (Finset (Fin 12)) := M.filter fun e => e.card = 2
  have h3 : ∀ a ∈ K, a.card = 3 := fun a ha => by
    have h1' := (Finset.mem_filter.mp ha).2
    have h2' := hupper a (Finset.mem_filter.mp ha).1; omega
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hlinK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  have hL2_noK : ∀ e ∈ L2, ∀ T ∈ K, (e ∩ T).card ≤ 1 := fun e he T hT => by
    have heL : e ∈ L := hML (Finset.mem_filter.mp he).1
    have hTL : T ∈ L := (Finset.mem_filter.mp hT).1
    have hne : e ≠ T := fun heq => by
      have h2' := h2L2 e he; have h3' := h3 T hT; rw [heq] at h2'; omega
    exact hlin e heL T hTL hne
  have hbud : ∀ v : Fin 12, (L2.filter fun e => v ∈ e).card + 2 * (K.filter fun a => v ∈ a).card ≤ 11 := fun v => by
    have hrel := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov hupper v
    have hle : (L2.filter fun e => v ∈ e).card ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
      refine Finset.card_le_card fun e he => ?_
      obtain ⟨heL2, hve⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hML (Finset.mem_filter.mp heL2).1, (Finset.mem_filter.mp heL2).2, hve⟩
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * (K.filter fun a => v ∈ a).card = 11 at hrel
    omega
  have htd2 : ∀ v : Fin 12, 2 ≤ (K.filter fun a => v ∈ a).card := fun v => by
    have hrel := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov hupper v
    have hv := h7 v
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * (K.filter fun a => v ∈ a).card = 11 at hrel
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7 at hv
    omega
  have hK13 : 13 ≤ K.card := hge13
  have hK15 : K.card ≤ 15 := h15
  rcases E19Seven15.seven_coloring_15_structured hK15 h3 hlinK htd2 hnot6 with
    ⟨c3₀, hc3₀, γ0, hbal₀⟩ |
    ⟨hKeq15, C0_big, C0, C1, C2, C3, hC0b_sub, hC0b_c, hC0b_disj,
      hC0_sub, hC1_sub, hC2_sub, hC3_sub, hC0_c, hC1_c, hC2_c, hC3_c,
      hd01, hd02, hd03, hd12, hd13, hd23, hC1_disj, hC2_disj, hC3_disj,
      hm01, hm02, hm03, hm12, hm13, hm23⟩
  · have hbal₀' : ∃ γ0 : Fin 7, ∀ γ : Fin 7, γ ≠ γ0 → (Finset.univ.filter fun A : ↑K => c3₀ A = γ).card ≤ 2 :=
      ⟨γ0, fun γ hγ => by
        have heq : (Finset.univ.filter fun A : ↑K => c3₀ A = γ) = K.attach.filter fun A => c3₀ A = γ := by
          ext A; simp
        rw [heq]; exact hbal₀ γ hγ⟩
    obtain ⟨c3, f₀, hc3, hf₀, hcap₀⟩ := h1 hK13 hK15 h3 h2L2 hlinK hL2_noK hbud htd2 c3₀ hc3₀ hbal₀'
    obtain ⟨f, hf, hcap, hno_cyc⟩ := h2 hK13 h3 h2L2 hbud htd2 hc3 ⟨f₀, hf₀, hcap₀⟩
    exact E19H4Absorb.color_of_fournier_no_cycle_pub hsize hML rfl rfl (by decide : 7 ≤ 12) c3 hc3 f hf.1 hf.2 hcap hno_cyc
  · exfalso
    exact hnot6 (color6_of_w9_split hKeq15 h3 hlinK hC0b_sub hC0b_c hC0b_disj
      hC0_sub hC1_sub hC2_sub hC3_sub hC0_c hC1_c hC2_c hC3_c
      hd01 hd02 hd03 hd12 hd13 hd23 hC1_disj hC2_disj hC3_disj
      hm01 hm02 hm03 hm12 hm13 hm23)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
