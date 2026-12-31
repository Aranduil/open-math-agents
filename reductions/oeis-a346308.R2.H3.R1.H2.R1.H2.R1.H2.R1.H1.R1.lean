import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset Real OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1 OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1 OMA.R_oeis_a346308_R2_H3_R1
open scoped Classical

/-!
A finite census of record heights

For positive q, let p be the nearest integer to q/√d. The reciprocal
of the distance to p is (q√d + dp)/|q² - dp²|. Its numerator is
irrational, so integer division after taking the floor is exact for
the strict return test. Take the smaller height for d = 2, 3.
If H is a new height above the preceding maximum P (starting at 1024),
the complete interval of radii for this return is precisely (P,H].
Ending at the largest height through N ensures the last interval is complete.
The number of records tends to infinity by simultaneous approximation.

The sign is tested by a single sum over common jumps,
with multiplicity q-1-i for the jump at i. H1 asks for an unweighted
count. H2 concerns only the association of this mark with clearing
a fixed fraction of the available height. Its centered count vanishes
when the same proportion of records is marked in both classes.
In particular H2 needs no particular limiting frequency for the mark.

For each of 4096 thresholds, the error term linear in the record count
can be absorbed eventually. At the endpoints given by H1 the signed
excess at any threshold is then at most 3/4096 of the record count.
Summing the threshold indicators recovers each score divided by four
and rounded down. This gives 12 units per record plus at most 3 from
rounding. Both statistical estimates are open.

Uses sqrt_floor, nearest_dvd, near_sqrt and joint of @MonMothma1ABY
from the imported reductions.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/408765
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8087534b50e07b7fb45a84b7900bf060decd4113/reductions/oeis-a346308.R2.H3.R1.lean#L109-L125 (via LTS Wiki)

def H1 : Prop :=
  let height := fun d q : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d) + 1)/2
    (Nat.sqrt (q^2*d) + d*p) / Nat.dist (q^2) (d*p^2)
  let H := fun q => min (height 2 q) (height 3 q)
  let P := fun q => max 1024 ((Ico 1 q).sup H)
  let R := fun N => (Ioc 0 N).filter fun q => P q < H q
  let hit := fun i : ℕ => Nat.sqrt (i^2/2) < Nat.sqrt ((i+1)^2/2) ∧
    Nat.sqrt (i^2/3) < Nat.sqrt ((i+1)^2/3)
  let low := fun q : ℕ =>
    6 * (2 * (∑ i ∈ range q, if hit i then q-1-i else 0))^2 ≤ (q*(q-1))^2
  ∀ B : ℕ, ∃ N > B, 8192 * ((R N).filter low).card ≤ 4097 * (R N).card

def H2 : Prop :=
  let height := fun d q : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d) + 1)/2
    (Nat.sqrt (q^2*d) + d*p) / Nat.dist (q^2) (d*p^2)
  let H := fun q => min (height 2 q) (height 3 q)
  let P := fun q => max 1024 ((Ico 1 q).sup H)
  let R := fun N => (Ioc 0 N).filter fun q => P q < H q
  let hit := fun i : ℕ => Nat.sqrt (i^2/2) < Nat.sqrt ((i+1)^2/2) ∧
    Nat.sqrt (i^2/3) < Nat.sqrt ((i+1)^2/3)
  let low := fun q : ℕ =>
    6 * (2 * (∑ i ∈ range q, if hit i then q-1-i else 0))^2 ≤ (q*(q-1))^2
  ∀ t ∈ Ioc 0 4096, ∃ C : ℕ, ∀ N : ℕ,
    let S := fun q => 4096*(P q+1) ≤ (4096-t)*(H q+1)
    let A := R N
    8192 * ((A.filter low).filter S).card * A.card ≤
      8192 * (A.filter low).card * (A.filter S).card + A.card*A.card + C*A.card

lemma intDistCast (u v : ℕ) : (Nat.dist u v : ℝ) = |(u:ℝ)-v| := by
  unfold Nat.dist
  rcases le_total u v with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

lemma pellRound (d q : ℕ) (hd : 0 < d)
    (hf : Nat.sqrt ((2*q)^2/d) = ⌊((2*q:ℕ):ℝ)/√d⌋₊) :
    ⌊(q:ℝ)*(1/√d)+1/2⌋ = (((Nat.sqrt ((2*q)^2/d) + 1)/2 : ℕ) : ℤ) := by
  let x := ((2*q:ℕ):ℝ)/√d
  let n := ⌊x⌋₊
  let p := (n+1)/2
  rw [hf]
  change ⌊(q:ℝ)*(1/√d)+1/2⌋ = (p:ℤ)
  have e : x = 2*((q:ℝ)*(1/√d)) := by unfold x; push_cast; ring
  have h1 : (n:ℝ) ≤ x := Nat.floor_le (by unfold x; positivity)
  have h2 : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : 2*(p:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 2*p ≤ n+1 by omega)
  have hb : (n:ℝ) ≤ 2*(p:ℝ) := by exact_mod_cast (show n ≤ 2*p by omega)
  rw [Int.floor_eq_iff,Int.cast_natCast]
  constructor <;> linarith

lemma pellReal (d q p : ℕ) (hd : 0 < d) (hq : 0 < q) (hi : Irrational (√(d:ℝ))) :
    let E := Nat.dist (q^2) (d*p^2)
    0 < E ∧ (E:ℝ) = |(q:ℝ)*(1/√d)-p| * (q*√(d:ℝ) + d*p) := by
  intro E
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  have qr : 0 < (q:ℝ) := by exact_mod_cast hq
  have h : (q:ℝ)*(1/√d) ≠ p := by
    rw [← mul_div_assoc,mul_one]
    exact (hi.natCast_div hq.ne').ne_nat p
  have t : 0 < (q:ℝ)*√(d:ℝ) + d*p := by positivity
  have e : (E:ℝ) = |(q:ℝ)*(1/√d)-p| * (q*√(d:ℝ) + d*p) := by
    unfold E
    rw [intDistCast]
    push_cast
    have hsq := Real.sq_sqrt dr.le
    have aux : (q:ℝ)^2-d*p^2 = ((q:ℝ)*(1/√d)-p) * (q*√(d:ℝ) + d*p) := by
      field_simp
      linear_combination ((q:ℝ)*p) * hsq
    rw [aux,abs_mul,abs_of_pos t]
  have u : (0:ℝ) < E := e.symm ▸ mul_pos (abs_pos.mpr (sub_ne_zero.mpr h)) t
  exact ⟨by exact_mod_cast u,e⟩

lemma pellFloor (d q : ℕ) (hq : 0 < q) (hi : Irrational (√(d:ℝ))) :
    let s := Nat.sqrt (q^2*d)
    (s:ℝ) < q*√(d:ℝ) ∧ (q:ℝ)*√(d:ℝ) < s+1 := by
  intro s
  have h1 : (s:ℝ)*s ≤ (q:ℝ)^2*d := by exact_mod_cast Nat.sqrt_le (q^2*d)
  have h2 : (q:ℝ)^2*d < ((s:ℝ)+1)*(s+1) := by
    exact_mod_cast Nat.lt_succ_sqrt (q^2*d)
  have sq : ((q:ℝ)*√(d:ℝ))^2 = (q:ℝ)^2*d := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨lt_of_le_of_ne ?_ ((hi.natCast_mul hq.ne').ne_nat s).symm,?_⟩
  · nlinarith [show 0 ≤ (q:ℝ)*√(d:ℝ) by positivity]
  · nlinarith [Nat.cast_nonneg (α:=ℝ) s]

lemma pellIff (d q p k : ℕ) (hd : 0 < d) (hq : 0 < q) (hk : 0 < k)
    (hi : Irrational (√(d:ℝ))) :
    |(q:ℝ)*(1/√d)-p| < 1/(k:ℝ) ↔
    k ≤ (Nat.sqrt (q^2*d) + d*p) / Nat.dist (q^2) (d*p^2) := by
  obtain ⟨hp,he⟩ := pellReal d q p hd hq hi
  let E := Nat.dist (q^2) (d*p^2)
  let s := Nat.sqrt (q^2*d)
  have t : 0 < (q:ℝ)*√(d:ℝ) + d*p := by positivity
  rw [lt_div_iff₀ (by positivity), mul_comm, ← mul_lt_mul_iff_left₀ t, mul_assoc,
    ← he, one_mul, Nat.le_div_iff_mul_le hp]
  obtain ⟨lo,up⟩ := pellFloor d q hq hi
  constructor
  · intro h
    have h' : (k:ℝ)*E < (s:ℝ)+d*p+1 := by
      change (k:ℝ)*E < _ at h
      change (q:ℝ)*√(d:ℝ) < (s:ℝ)+1 at up
      linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  · intro h
    have h' : (k:ℝ)*E ≤ (s:ℝ)+d*p := by exact_mod_cast h
    exact lt_of_le_of_lt h' (add_lt_add_left lo _)


lemma nearPell (d q k : ℕ) (hd : 0 < d) (hq : 0 < q) (hk : 0 < k)
    (hi : Irrational (√(d:ℝ))) :
    let p := (Nat.sqrt ((2*q)^2/d) + 1)/2
    (k ∣ Nat.sqrt ((k*q)^2/d) ∨ k ∣ Nat.sqrt ((k*q)^2/d)+1) ↔
      k ≤ (Nat.sqrt (q^2*d) + d*p) / Nat.dist (q^2) (d*p^2) := by
  intro p
  have hv := nearest_dvd d q k hd hq hk hi
  dsimp only at hv
  rw [← hv]
  have e : ⌊(q:ℝ)*(1/√d)+1/2⌋ = (p:ℤ) := pellRound d q hd (sqrt_floor _ _ hd)
  rw [e,Int.cast_natCast]
  exact pellIff d q p k hd hq hk hi

lemma arithHeight :
  let near := fun d q k : ℕ =>
    let n := Nat.sqrt ((k*q)^2/d)
    k ∣ n ∨ k ∣ n+1
  let Q := fun k => sInf {q : ℕ | 0 < q ∧ 0 < k ∧ near 2 q k ∧ near 3 q k}
  let height := fun d q : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d) + 1)/2
    (Nat.sqrt (q^2*d) + d*p) / Nat.dist (q^2) (d*p^2)
  let H := fun q => min (height 2 q) (height 3 q)
  (∀ k, 1024 < k → Q k = sInf {q : ℕ | 0 < q ∧ k ≤ H q}) ∧
    (∀ k, 1024 < k → ∃ j, 0 < j ∧ k ≤ H j) := by
  intro near Q height H
  have same (k : ℕ) (hk : 0 < k) (q : ℕ) (hq : 0 < q) :
      near 2 q k ∧ near 3 q k ↔ k ≤ H q := by
    unfold H
    rw [le_min_iff]
    exact and_congr
      (nearPell _ _ _ (by decide) hq hk (irrational_sqrt_natCast_iff.mpr (by decide +kernel)))
      (nearPell _ _ _ (by decide) hq hk (irrational_sqrt_natCast_iff.mpr (by decide +kernel)))
  constructor
  · intro k hk
    have kp : 0 < k := by omega
    unfold Q
    apply congrArg sInf
    ext q
    simp only [Set.mem_ofPred_eq, kp, true_and]
    exact and_congr_right fun hq => same k kp q hq
  intro k hk
  have kp : 0 < k := by omega
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  obtain ⟨q,hq,_,h₂,h₃⟩ := joint a b k kp
  refine ⟨q,hq,(same k kp q hq).mp ⟨?_,?_⟩⟩
  · apply (near_sqrt 2 q k (by decide) hq kp (irrational_sqrt_natCast_iff.mpr (by decide +kernel))).mp
    simpa only [Nat.cast_ofNat,a] using h₂
  · apply (near_sqrt 3 q k (by decide) hq kp (irrational_sqrt_natCast_iff.mpr (by decide +kernel))).mp
    simpa only [Nat.cast_ofNat,b] using h₃


lemma recordPair (H : ℕ → ℕ) (q k : ℕ) (hq : 0 < q) (hk : 1024 < k)
    (hne : ∃ j, 0 < j ∧ k ≤ H j) :
    sInf {i : ℕ | 0 < i ∧ k ≤ H i} = q ↔
      max 1024 ((Ico 1 q).sup H) < k ∧ k ≤ H q := by
  let A := {i : ℕ | 0 < i ∧ k ≤ H i}
  have hb : A.Nonempty := hne
  have hh : 0 < sInf A ∧ k ≤ H (sInf A) := Nat.sInf_mem hb
  constructor
  · intro e
    change sInf A = q at e
    refine ⟨max_lt hk ?_, e ▸ hh.2⟩
    have h : (Ico 1 q).sup H ≤ k-1 := by
      refine Finset.sup_le fun i hi => ?_
      obtain ⟨hp,lt⟩ := mem_Ico.mp hi
      by_contra! hu
      have he : sInf A ≤ i := Nat.sInf_le ⟨hp,by omega⟩
      omega
    omega
  · rintro ⟨hl,hu⟩
    refine le_antisymm (Nat.sInf_le ⟨hq,hu⟩) ?_
    by_contra! h
    have hm : sInf A ∈ Ico 1 q := mem_Ico.mpr ⟨hh.1,h⟩
    exact hl.not_ge (hh.2.trans ((le_sup (f:=H) hm).trans (le_max_right _ _)))

lemma recordFibers (H : ℕ → ℕ) (hne : ∀ k, 1024 < k → ∃ j, 0 < j ∧ k ≤ H j)
    (N : ℕ) :
    let P := fun q => max 1024 ((Ico 1 q).sup H)
    let K := (Ioc 0 N).sup H
    let Q := fun k => sInf {i : ℕ | 0 < i ∧ k ≤ H i}
    let R := (Ioc 0 N).filter fun q => P q < H q
    ((Ioc 1024 K).image Q = R) ∧
    ∀ q ∈ R, ((Ioc 1024 K).filter fun k => Q k = q) = Ioc (P q) (H q) := by
  intro P K Q R
  have hk (q : ℕ) (hq : q ∈ Ioc 0 N) : H q ≤ K := le_sup (f:=H) hq
  have hp (q : ℕ) : 1024 ≤ P q := le_max_left _ _
  constructor
  · ext q
    rw [mem_image]
    constructor
    · rintro ⟨k,hi,rfl⟩
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      have hh : 0 < Q k ∧ k ≤ H (Q k) := Nat.sInf_mem (hne k hl)
      have hN : Q k ≤ N := by
        by_contra! h
        have hsub : Ioc 0 N ⊆ Ico 1 (Q k) := by
          intro i hm
          rw [mem_Ioc] at hm
          exact mem_Ico.mpr ⟨hm.1,by omega⟩
        have hle : K ≤ P (Q k) :=
          (Finset.sup_le fun i hi => le_sup (f:=H) (hsub hi)).trans (le_max_right _ _)
        exact ((recordPair H (Q k) k hh.1 hl (hne k hl)).mp rfl).1.not_ge (hu.trans hle)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.1,hN⟩,
        lt_of_lt_of_le ((recordPair H (Q k) k hh.1 hl (hne k hl)).mp rfl).1 hh.2⟩
    · intro h
      obtain ⟨hm,hs⟩ := mem_filter.mp h
      have hl := lt_of_le_of_lt (hp q) hs
      exact ⟨H q,mem_Ioc.mpr ⟨hl,hk q hm⟩,
        (recordPair H q (H q) (mem_Ioc.mp hm).1 hl (hne _ hl)).mpr ⟨hs,le_rfl⟩⟩
  · intro q hq
    obtain ⟨hm,hs⟩ := mem_filter.mp hq
    have hqp := (mem_Ioc.mp hm).1
    ext k
    rw [mem_filter,mem_Ioc,mem_Ioc]
    constructor
    · rintro ⟨⟨hl,_⟩,he⟩
      exact (recordPair H q k hqp hl (hne _ hl)).mp he
    · rintro ⟨hl,hu⟩
      have hp' := (hp q).trans_lt hl
      exact ⟨⟨hp',hu.trans (hk _ hm)⟩,(recordPair H q k hqp hp' (hne _ hp')).mpr ⟨hl,hu⟩⟩

lemma scoreFiber (p e : ℕ) (h : p < e) :
    let J := Ioc p e
    16384 * J.card / (J.sup id + 1) = 16384 * (e-p) / (e+1) := by
  intro J
  have he : J.sup id = e :=
    le_antisymm (Finset.sup_le fun i hi => (mem_Ioc.mp hi).2)
      (le_sup (f:=id) (show e ∈ J from mem_Ioc.mpr ⟨h,le_rfl⟩))
  rw [he,Nat.card_Ioc]


lemma manyRecords (H : ℕ → ℕ) (hne : ∀ k, 1024 < k → ∃ j, 0 < j ∧ k ≤ H j) :
    let P := fun q => max 1024 ((Ico 1 q).sup H)
    let R := fun N => (Ioc 0 N).filter fun q => P q < H q
    ∀ c : ℕ, ∃ M : ℕ, ∀ N ≥ M, c ≤ (R N).card := by
  intro P R c
  induction c with
  | zero => exact ⟨0,fun N _ => Nat.zero_le _⟩
  | succ c ih =>
    obtain ⟨M,hM⟩ := ih
    let k := max 1024 ((Ioc 0 M).sup H) + 1
    have hk : 1024 < k := Nat.lt_succ_of_le (le_max_left _ _)
    let q := sInf {i : ℕ | 0 < i ∧ k ≤ H i}
    have hh : 0 < q ∧ k ≤ H q := Nat.sInf_mem (hne k hk)
    have hl : M < q := by
      by_contra! h
      have he : H q ≤ (Ioc 0 M).sup H :=
        le_sup (f:=H) (show q ∈ Ioc 0 M from mem_Ioc.mpr ⟨hh.1,h⟩)
      exact (Nat.lt_succ_self _).not_ge (hh.2.trans (he.trans (le_max_right _ _)))
    have hp : P q < H q :=
      ((recordPair H q k hh.1 hk (hne k hk)).mp rfl).1.trans_le hh.2
    refine ⟨q,fun N hN => Nat.succ_le_of_lt ((hM M le_rfl).trans_lt (card_lt_card ?_))⟩
    constructor
    · intro i hi
      obtain ⟨hm,hp'⟩ := mem_filter.mp hi
      rw [mem_Ioc] at hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm.1,by omega⟩,hp'⟩
    · intro hs
      have hq : q ∈ R N := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.1,hN⟩,hp⟩
      exact hl.not_ge (mem_Ioc.mp (mem_filter.mp (hs hq)).1).2

lemma uniformThresholds (R : ℕ → Finset ℕ) (bad : ℕ → Prop) [DecidablePred bad]
    (strong : ℕ → ℕ → Prop) [∀ q, DecidablePred (strong q)]
    (grow : ∀ c : ℕ, ∃ M : ℕ, ∀ N ≥ M, c ≤ (R N).card)
    (hd : ∀ t ∈ Ioc 0 4096, ∃ C : ℕ, ∀ N : ℕ,
      let S := fun q => strong q t
      let A := R N
      8192 * ((A.filter bad).filter S).card * A.card ≤
        8192 * (A.filter bad).card * (A.filter S).card + A.card*A.card + C*A.card) :
    ∃ M : ℕ, ∀ N ≥ M, ∀ t ∈ Ioc 0 4096,
      let S := fun q => strong q t
      let A := R N
      4096 * ((A.filter bad).filter S).card * A.card ≤
        4096 * (A.filter bad).card * (A.filter S).card + A.card*A.card := by
  choose! C hC using hd
  obtain ⟨M,hM⟩ := grow ((Ioc 0 4096).sup C)
  refine ⟨M,?_⟩
  intro N hN t ht S A
  have hl : C t ≤ A.card := (le_sup (f:=C) ht).trans (hM _ hN)
  have hc : 8192 * ((A.filter bad).filter S).card * A.card ≤
      8192 * (A.filter bad).card * (A.filter S).card + A.card*A.card + C t*A.card :=
    hC t ht N
  linarith only [hc,Nat.mul_le_mul_right A.card hl]


lemma key_count (P : ℕ → Prop) [DecidablePred P] (q : ℕ) :
    (∑ i ∈ range q, Nat.count P i) =
      ∑ i ∈ range q, if P i then q-1-i else 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih, Nat.count_eq_card_filter_range, sum_range_succ _ q]
    simp only [Nat.succ_sub_one, Nat.sub_self, ite_self, add_zero]
    have h : ((range q).filter P).card = ∑ i ∈ range q, if P i then 1 else 0 := by
      simp only [sum_boole, Nat.cast_id]
    rw [h]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    split <;> omega


lemma by_area (h : ℕ → Prop) [DecidablePred h] (q : ℕ) :
    2 * (∑ i ∈ range q, Nat.count h i) ≤ Nat.sqrt ((q*(q-1))^2/6) ↔
    6 * (2 * (∑ i ∈ range q, if h i then q-1-i else 0))^2 ≤ (q*(q-1))^2 := by
  rw [key_count, Nat.le_sqrt, Nat.le_div_iff_mul_le (by decide), ← sq, Nat.mul_comm _ 6]


lemma jumpBins (p e : ℕ) (h : p < e) :
    let T := (Ioc 0 4096).filter (fun t : ℕ => 4096*(p+1) ≤ (4096-t)*(e+1))
    4*T.card ≤ 16384*(e-p)/(e+1) ∧ 16384*(e-p)/(e+1) ≤ 4*T.card+3 := by
  intro T
  let n := 4096*(e-p)/(e+1)
  have hpos : 0 < e+1 := by omega
  have hlt : n < 4096 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  have he : T = Ioc 0 n := by
    ext t
    simp only [T,mem_filter,mem_Ioc]
    have ht : t ≤ n ↔ t*(e+1) ≤ 4096*(e-p) := Nat.le_div_iff_mul_le hpos
    rw [Nat.mul_sub_right_distrib]
    omega
  rw [he,Nat.card_Ioc,Nat.sub_zero]
  have hl : n*(e+1) ≤ 4096*(e-p) := (Nat.le_div_iff_mul_le hpos).mp le_rfl
  have hu : 4096*(e-p) < (e+1)*(n+1) := Nat.lt_mul_div_succ _ hpos
  constructor
  · rw [Nat.le_div_iff_mul_le hpos,Nat.mul_assoc]
    omega
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hpos]
    nlinarith


lemma conditionalCard (n b a c : ℕ) (ha : a ≤ n) (hc : c ≤ a)
    (hu : 8192*b ≤ 4097*n) (hv : 4096*c*n ≤ 4096*b*a + n*n) :
    8192*c ≤ 4096*a + 3*n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · omega
  apply Nat.le_of_mul_le_mul_right _ hn
  nlinarith only [hv, Nat.mul_le_mul_right a hu, Nat.mul_le_mul_right n ha]

lemma cardSums (R T : Finset ℕ) (A : ℕ → ℕ → Prop) [∀ i, DecidablePred (A i)] :
    (∑ i ∈ R, (T.filter (A i)).card) =
      ∑ t ∈ T, (R.filter (fun i => A i t)).card := by
  have e (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
      (s.filter P).card = (∑ i ∈ s, if P i then (1:ℕ) else 0) := by
    simp only [sum_boole,Nat.cast_id]
  simp_rw [e]
  rw [sum_comm]

lemma aggregate (R : Finset ℕ) (bad : ℕ → Prop) [DecidablePred bad]
    (strong : ℕ → ℕ → Prop) [∀ i, DecidablePred (strong i)]
    (hu : 8192 * (R.filter bad).card ≤ 4097 * R.card)
    (hv : ∀ t ∈ Ioc 0 4096,
      4096 * ((R.filter bad).filter (fun q => strong q t)).card * R.card ≤
        4096 * (R.filter bad).card * (R.filter (fun q => strong q t)).card + R.card*R.card) :
    let A := fun q => ((Ioc 0 4096).filter (strong q)).card
    2 * (∑ q ∈ R.filter bad, A q) ≤ (∑ q ∈ R, A q) + 3 * R.card := by
  intro A
  have h (t : ℕ) (ht : t ∈ Ioc 0 4096) :
      8192 * ((R.filter bad).filter (fun q => strong q t)).card ≤
        4096 * (R.filter (fun q => strong q t)).card + 3 * R.card := by
    have sub : (R.filter bad).filter (fun q => strong q t) ⊆
        R.filter (fun q => strong q t) := by
      intro i hi
      obtain ⟨hb,hs⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,hs⟩
    exact conditionalCard _ _ _ _ (card_filter_le _ _) (card_le_card sub) hu (hv _ ht)
  have sum := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,
    smul_eq_mul] at sum
  unfold A
  rw [cardSums (R.filter bad) _ strong, cardSums R _ strong]
  omega

lemma fromQuantized (R : Finset ℕ) (bad : ℕ → Prop) [DecidablePred bad]
    (W A : ℕ → ℕ)
    (hw : ∀ q ∈ R, 4*A q ≤ W q ∧ W q ≤ 4*A q + 3)
    (ha : 2 * (∑ q ∈ R.filter bad, A q) ≤ (∑ q ∈ R, A q) + 3 * R.card) :
    (∑ q ∈ R, if bad q then W q else 0) ≤
      (∑ q ∈ R, if bad q then 0 else W q) + 16 * R.card := by
  have hb := sum_le_sum (s := R.filter bad)
    (fun q hq => (hw q (mem_filter.mp hq).1).2)
  have hg := sum_le_sum (s := R.filter (fun q => ¬bad q))
    (fun q hq => (hw q (mem_filter.mp hq).1).1)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hb
  rw [← mul_sum] at hg
  rw [← sum_filter,show (∑ q ∈ R, if bad q then 0 else W q) =
      (∑ q ∈ R.filter (fun q => ¬bad q), W q) by rw [sum_filter]; simp only [ite_not]]
  rw [← sum_filter_add_sum_filter_not R bad A] at ha
  have hb' := card_filter_le R bad
  linarith only [hb, hg, ha, hb']


set_option maxHeartbeats 800000 in
lemma endpointScore (H : ℕ → ℕ) (hne : ∀ k, 1024 < k → ∃ j, 0 < j ∧ k ≤ H j)
    (bad : ℕ → Prop) [DecidablePred bad] (N : ℕ) :
    let P := fun q => max 1024 ((Ico 1 q).sup H)
    let K := (Ioc 0 N).sup H
    let Q := fun k => sInf {i : ℕ | 0 < i ∧ k ≤ H i}
    let R := (Ioc 0 N).filter fun q => P q < H q
    let I := Ioc 1024 K
    let W := fun q =>
      let J := I.filter fun k => Q k = q
      16384 * J.card / (J.sup id + 1)
    let strong := fun q (t : ℕ) => 4096*(P q+1) ≤ (4096-t)*(H q+1)
    8192 * (R.filter bad).card ≤ 4097 * R.card →
    (∀ t ∈ Ioc 0 4096,
      4096 * ((R.filter bad).filter (fun q => strong q t)).card * R.card ≤
        4096 * (R.filter bad).card * (R.filter (fun q => strong q t)).card + R.card*R.card) →
    (∑ q ∈ I.image Q, if bad q then W q else 0) ≤
      (∑ q ∈ I.image Q, if bad q then 0 else W q) + 16 * (I.image Q).card := by
  intro P K Q R I W strong h₁ h₂
  obtain ⟨he,hj⟩ := recordFibers H hne N
  change I.image Q = R at he
  rw [he]
  apply fromQuantized R bad W _ _ (aggregate R bad strong h₁ h₂)
  intro q hq
  have hp : P q < H q := (mem_filter.mp hq).2
  have hw : W q = 16384 * (H q-P q) / (H q+1) := by
    have hf : I.filter (fun k => Q k = q) = Ioc (P q) (H q) := hj q hq
    unfold W
    rw [hf]
    exact scoreFiber _ _ hp
  rw [hw]
  exact jumpBins _ _ hp

lemma lastAbove (H : ℕ → ℕ) (hne : ∀ k, 1024 < k → ∃ j, 0 < j ∧ k ≤ H j)
    (B : ℕ) :
    ∃ j : ℕ, ∀ N : ℕ, j < N → B < (Ioc 0 N).sup H := by
  obtain ⟨j,hj,he⟩ := hne (B+1025) (by omega)
  exact ⟨j,fun N hn => (show B < B+1025 by omega).trans_le
    (he.trans (le_sup (f:=H) (show j ∈ Ioc 0 N from mem_Ioc.mpr ⟨hj,hn.le⟩)))⟩


set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂
  let height := fun d q : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d) + 1)/2
    (Nat.sqrt (q^2*d) + d*p) / Nat.dist (q^2) (d*p^2)
  let H := fun q => min (height 2 q) (height 3 q)
  let P := fun q => max 1024 ((Ico 1 q).sup H)
  let R := fun N => (Ioc 0 N).filter fun q => P q < H q
  let hit := fun i : ℕ => Nat.sqrt (i^2/2) < Nat.sqrt ((i+1)^2/2) ∧
    Nat.sqrt (i^2/3) < Nat.sqrt ((i+1)^2/3)
  let low := fun q : ℕ =>
    6 * (2 * (∑ i ∈ range q, if hit i then q-1-i else 0))^2 ≤ (q*(q-1))^2
  unfold OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1
  intro near Q hit' V F B
  obtain ⟨e,hn⟩ := arithHeight
  obtain ⟨j,hj⟩ := lastAbove H hn B
  let strong := fun q (t : ℕ) => 4096*(P q+1) ≤ (4096-t)*(H q+1)
  obtain ⟨M,hm⟩ := uniformThresholds R low strong (manyRecords H hn) h₂
  obtain ⟨N,hN,hu⟩ := h₁ (max M j)
  obtain ⟨hM,hl⟩ := max_lt_iff.mp hN
  let K := (Ioc 0 N).sup H
  let Q' := fun k => sInf {q : ℕ | 0 < q ∧ k ≤ H q}
  refine ⟨K,hj N hl,?_⟩
  intro I R' W
  have eq (i : ℕ) (hi : i ∈ I) : Q i = Q' i := e i (mem_Ioc.mp hi).1
  have er : R' = I.image Q' := image_congr eq
  have ew : W = fun q =>
      let J := I.filter fun k => Q' k = q
      16384 * J.card / (J.sup id + 1) := by
    funext q
    have hf : I.filter (fun k => Q k = q) = I.filter (fun k => Q' k = q) :=
      filter_congr (fun k hk => by rw [eq k hk])
    unfold W
    rw [hf]
  have hb (q : ℕ) : V q ≤ F q ↔ low q := by_area hit q
  rw [er,ew]
  simp only [hb]
  exact endpointScore H hn low N hu (hm N hM.le)

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
